//! Inserts the plan `RadWriteSets` planned. Runs after `StateTransform`, which has turned
//! each suspension into a write of the coroutine's state followed by a return.

use rustc_abi::VariantIdx;
use rustc_data_structures::thin_vec::ThinVec;
use rustc_index::IndexVec;
use rustc_middle::mir::interpret::{GlobalAlloc, Scalar};
use rustc_middle::mir::*;
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{self, CoroutineArgs, CoroutineArgsExt, GenericArg, Ty, TyCtxt};
use rustc_span::{Span, Spanned, sym};

use super::rad_protected::locate_stmts::{Locations, ResolvedLocations};
use super::rad_protected::logger::Logger;
use super::rad_protected::regions::RegionTable;
use super::rad_protected::runtime_items::{RegionsFn, RuntimeItems};
use super::rad_protected::suspend_site::{SuspendSite, suspend_sites};
use crate::PassPolicy;
use crate::rad_protected::regions::Region;
use crate::rad_protected::restore_site::generate_starting_restore_site;

pub(super) struct RadAddCheckpoints;

impl<'tcx> crate::MirPass<'tcx> for RadAddCheckpoints {
    fn policy(&self, _ctx: &crate::PassCtx<'_>) -> PassPolicy {
        // Bodies without `#[rad::checkpoint]` are skipped in `run_pass`
        PassPolicy::optional(true)
    }

    fn run_pass(&self, tcx: TyCtxt<'tcx>, body: &mut Body<'tcx>) {
        let Some(runtime) = RuntimeItems::new(tcx) else {
            return;
        };

        // Taking the table keeps it out of optimized MIR and crate metadata.
        let Some(table) = body.coroutine.as_mut().and_then(|info| info.rad_checkpoints.take())
        else {
            return;
        };

        // Group entries by the ending `.await`
        let mut groups: Vec<Vec<_>> = Vec::new();
        for (&(from, to), plan) in &table.intervals {
            let to = match to {
                IntervalEnd::Await(to) => to,
                // TODO: Emit the compare and rollback before the return
                IntervalEnd::Return => continue,
            };
            if groups.len() <= to {
                groups.resize_with(to + 1, Vec::new);
            }
            groups[to].push((from, plan));
        }
        let Some(firsts) = groups
            .iter()
            .map(|group| group.first().map(|&(_, plan)| plan))
            .collect::<Option<Vec<_>>>()
        else {
            Logger::error("an `.await` has no interval in the checkpoint table");
            return;
        };

        let locations = match Locations::resolve(&firsts, body) {
            Ok(l) => l,
            Err(err_msg) => {
                Logger::error(&format!("Failed to resolve locations: {err_msg}"));
                return;
            }
        };

        let sites = suspend_sites(body);

        // Make sure that the sites match the actual number of plan
        assert_eq!(sites.len(), groups.len(), "suspensions don't match the plan");

        // Allocate every region's ID once, and checkpoints will select from specific roots
        let (entry_site, this) = generate_starting_restore_site(body);
        let plans = table.intervals.values().flat_map(|plan| {
            [&plan.interval_writes[..], &plan.restore_writes[..], &plan.effects[..]]
        });
        
        let all_objects = std::iter::once(&table.entry[..])
            .chain(plans)
            .flatten()
            .copied()
            .collect();

        let regions = match RegionTable::build(tcx, body, this, all_objects) {
            Ok(r) => r,
            Err(err_msg) => {
                Logger::error(&format!("checkpoints skipped: {err_msg}"));
                Logger::report(tcx);
                return;
            }
        };

        let entry = match emit_entry(tcx, body, entry_site, &regions, &runtime, &table.entry) {
            Ok(s) => s,
            Err(err_msg) => {
                Logger::error(&format!("entry skipped: {err_msg}"));
                Logger::report(tcx);
                return;
            }
        };

        // Populate restore_sites with the entry and end of each `.await`
        let mut restore_sites = vec![entry];
        for (index, (&site, group)) in sites.iter().zip(&groups).enumerate() {
            assert_eq!(site.state.as_usize(), CoroutineArgs::RESERVED_VARIANTS + index);

            let result: Result<BasicBlock, String> = try {
                let this = RegionTable::coroutine_place(body, site.block)?;
                let &(_, plan) =
                    group.first().ok_or_else(|| "no interval ends at this `.await`".to_string())?;
                let agree = group.iter().all(|(_, other)| {
                    other.effects == plan.effects
                        && other.loop_head == plan.loop_head
                        && other.ends == plan.ends
                });
                if !agree {
                    Err(String::from(
                        "the intervals of this `.await` disagree on `effects`, `loop_head` or `ends`",
                    ))?;
                }

                // TODO: We assume there's only a single restore point, which may not always be true
                let ends = &locations.get(index).ends;
                assert_eq!(ends.len(), 1);
                let end = ends.last().unwrap();
                split_at(tcx, body, end);

                let end_site = site.new_block(end.block);
                emit_restore_site(tcx, body, end_site, this, &regions, &runtime, &plan.effects)?
            };

            match result {
                Ok(s) => restore_sites.push(s),
                Err(err_msg) => {
                    Logger::error(&format!("state {} skipped: {}", site.state.as_usize(), err_msg));
                    Logger::report(tcx);
                    return;
                }
            }
        }

        // Build checkpoint and restore sites for each of the awaits we just built in restore_sites
        for (index, (site, group)) in sites.into_iter().zip(&groups).enumerate() {
            let locations = locations.get(index);
            let result = emit_await(tcx, body, site, group, locations, &regions, &runtime, &restore_sites);

            if let Err(err_msg) = result {
                Logger::error(&format!("state {} skipped: {}", site.state.as_usize(), err_msg));
                break;
            }
        }

        Logger::report(tcx);
    }
}

/// Emit a checkpoint when the function starts.
fn emit_entry<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut Body<'tcx>,
    site: SuspendSite,
    regions: &RegionTable<'tcx>,
    runtime: &RuntimeItems<'tcx>,
    objects: &[(CheckpointObject, Depth)],
) -> Result<BasicBlock, String> {
    if objects.is_empty() {
        // A rollback to the function entry has nothing to restore when the function has no args
        return Ok(site.block);
    }
    emit_restore_site(tcx, body, site, regions.this, regions, runtime, objects)
}

/// Emit the checkpoint and rollback of an `.await`. Since an `.await` can be reached from multiple
/// earlier `.await`s, we create unique rollbacks for each interval and pick the branch by the
/// coroutine state that the last restore site wrote.
///
/// Before:
///
///     head: ...; goto -> poll loop
///
/// After, for an `.await` whose intervals start at A and B:
///
///     head: ...; _d = discriminant(this); switchInt(copy _d)
///       |-- state(A) --> ok = checkpoint(site, writes(A -> site)) --+
///       |-- state(B) --> ok = checkpoint(site, writes(B -> site)) --+
///       '-- otherwise -> bad_state(site)                            |
///                                                                   v
///     join: switchInt(move ok)
///       |-- true ---> accepted: goto -> poll loop
///       '-- false --> rollback: switchInt(move _d)
///                       |-- state(A) --> restore(state(A), future, size) --> restore site A
///                       |-- state(B) --> restore(state(B), future, size) --> restore site B
///                       '-- otherwise -> bad_state(site)
fn emit_await<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut Body<'tcx>,
    site: SuspendSite,
    group: &[(IntervalStart, &AwaitCheckpoints)],
    locations: &ResolvedLocations,
    regions: &RegionTable<'tcx>,
    runtime: &RuntimeItems<'tcx>,
    restore_sites: &[BasicBlock],
) -> Result<(), String> {
    let this = RegionTable::coroutine_place(body, site.block)?;

    let span = body.span;
    let source_info = SourceInfo::outermost(span);
    let goto = |target| Terminator {
        source_info,
        kind: TerminatorKind::Goto { target, loop_hint_attrs: ThinVec::new() },
        id: None,
    };

    // Move the jump into the poll loop to its own block, so that every interval's handler can end there
    let head = locations.loop_head.unwrap().block;
    let blocks = body.basic_blocks_mut();
    let join = blocks.next_index();
    let into_loop = std::mem::replace(&mut blocks[head].terminator, goto(join));
    blocks.push(BasicBlockData::new(into_loop, false));
    let ok = body.local_decls.push(LocalDecl::new(tcx.types.bool, span));

    // Throw an error when no interval of this `.await` starts at the current state
    let site_arg =
        Operand::const_from_scalar(tcx, tcx.types.u32, Scalar::from_u32(site.state.as_u32()), span);
    let never = body.local_decls.push(LocalDecl::new(tcx.types.never, span));
    let bad_state = body.basic_blocks_mut().push(BasicBlockData::new(
        Terminator {
            source_info,
            kind: TerminatorKind::Call {
                func: Operand::function_handle(tcx, runtime.bad_state, &[], span),
                args: Box::new([Spanned { node: site_arg, span }]),
                destination: never.into(),
                target: None,
                unwind: UnwindAction::Continue,
                call_source: CallSource::Misc,
                fn_span: span,
            },
            id: None,
        },
        false,
    ));

    // Pick the interval that ran by the state its restore site wrote
    let mut compares = Vec::new();
    let mut intervals = Vec::new();
    for &(from, plan) in group {
        let arm = body.basic_blocks_mut().push(BasicBlockData::new(goto(join), false));
        // Emit the compare checkpoint that sends this interval's writes to the other core
        let compare_call = emit_regions_call(
            tcx,
            body,
            site.new_block(arm),
            this,
            regions,
            &runtime.checkpoint,
            site.state,
            &plan.interval_writes,
        )?;

        let verdict = Rvalue::Use(Operand::Move(compare_call.dest.into()), WithRetag::No);
        let verdict = StatementKind::Assign(Box::new((ok.into(), verdict)));
        body.basic_blocks_mut()[compare_call.target]
            .statements
            .insert(0, Statement::new(source_info, verdict));

        compares.push((from.state().as_u32().into(), arm));
        intervals.push((from, plan));
    }

    // Read the state once, so that the rollback picks the same interval as the compare
    let discr_ty = this.ty(&body.local_decls, tcx).ty.discriminant_ty(tcx);
    let discr = body.local_decls.push(LocalDecl::new(discr_ty, span));
    let read = StatementKind::Assign(Box::new((discr.into(), Rvalue::Discriminant(this))));
    let blocks = body.basic_blocks_mut();
    blocks[head].statements.push(Statement::new(source_info, read));
    blocks[head].terminator = Terminator {
        source_info,
        kind: TerminatorKind::SwitchInt {
            discr: Operand::Copy(discr.into()),
            targets: SwitchTargets::new(compares.into_iter(), bad_state),
        },
        id: None,
    };

    // Make the rollback block that calls the restore runtime function
    let mut rollbacks = Vec::new();
    for (from, plan) in intervals {
        let state = from.state();
        let restore_site = match from {
            IntervalStart::Entry => restore_sites[0],
            IntervalStart::Await(index) => restore_sites[index + 1],
        };

        let mut arm = BasicBlockData::new(goto(restore_site), false);
        for &(object, _) in &plan.restore_writes {
            if let CheckpointObject::Stack(local) = object {
                // We need to keep the local alive so we can restore to it
                arm.statements.push(Statement::new(source_info, StatementKind::StorageLive(local)));
            }
        }

        let arm = body.basic_blocks_mut().push(arm);
        emit_regions_call(
            tcx,
            body,
            SuspendSite { block: arm, state },
            this,
            regions,
            &runtime.restore,
            state,
            &plan.restore_writes,
        )?;
        rollbacks.push((state.as_u32().into(), arm));
    }

    // Add the rollback block to the MIR body
    let rollback = body.basic_blocks_mut().push(BasicBlockData::new(
        Terminator {
            source_info,
            kind: TerminatorKind::SwitchInt {
                discr: Operand::Move(discr.into()),
                targets: SwitchTargets::new(rollbacks.into_iter(), bad_state),
            },
            id: None,
        },
        false,
    ));

    // Change the join block to either roll back when the other core rejects the interval, or go on into the poll loop otherwise
    let blocks = body.basic_blocks_mut();
    let accepted = blocks.next_index();
    let into_loop = std::mem::replace(
        &mut blocks[join].terminator,
        Terminator {
            source_info,
            kind: TerminatorKind::SwitchInt {
                discr: Operand::Move(ok.into()),
                targets: SwitchTargets::new([(0, rollback)].into_iter(), accepted),
            },
            id: None,
        },
    );
    blocks.push(BasicBlockData::new(into_loop, false));
    Ok(())
}

/// Emit a checkpoint for the side effects of an await and return the site restored by a later rollback.
fn emit_restore_site<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut Body<'tcx>,
    site: SuspendSite,
    this: Place<'tcx>,
    regions: &RegionTable<'tcx>,
    runtime: &RuntimeItems<'tcx>,
    objects: &[(CheckpointObject, Depth)],
) -> Result<BasicBlock, String> {
    let commit_call =
        emit_regions_call(tcx, body, site, this, regions, &runtime.await_effects, site.state, objects)?;

    // Mark this site as the last one that ran, even when the `.await` did not suspend
    let mark = StatementKind::SetDiscriminant { place: Box::new(this), variant_index: site.state };
    let source_info = SourceInfo::outermost(body.span);
    body.basic_blocks_mut()[commit_call.target]
        .statements
        .insert(0, Statement::new(source_info, mark));
    Ok(commit_call.target)
}

fn split_at<'tcx>(_tcx: TyCtxt<'tcx>, body: &mut Body<'tcx>, location: &Location) {
    let blocks = body.basic_blocks_mut();
    let tail = blocks.next_index();
    let head = &mut blocks[location.block];
    let tail_statements = head.statements.split_off(location.statement_index);
    let is_cleanup = head.is_cleanup;
    let source_info = head.terminator.source_info;
    let old_terminator = std::mem::replace(
        &mut head.terminator,
        Terminator {
            source_info,
            kind: TerminatorKind::Goto { target: tail, loop_hint_attrs: ThinVec::new() },
            id: None,
        },
    );

    blocks.push(BasicBlockData::new_stmts(tail_statements, old_terminator, is_cleanup));
}

struct RegionsCall {
    target: BasicBlock,
    dest: Local,
}

fn emit_regions_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut Body<'tcx>,
    site: SuspendSite,
    this: Place<'tcx>,
    table: &RegionTable<'tcx>,
    func: &RegionsFn<'tcx>,
    state: VariantIdx,
    objects: &[(CheckpointObject, Depth)],
) -> Result<RegionsCall, String> {
    let span = body.span;
    let source_info = SourceInfo::outermost(span);

    assert_eq!(this, table.this, "The coroutine is reached through different places");
    let regions = table.select(objects);

    let n = regions.len() as u64;
    let total_bytes: u64 = regions.iter().map(|r| r.size).sum();

    Logger::info(&format!(
        "state {} ({:?}) {}: {n} regions, {total_bytes} bytes",
        site.state.as_usize(),
        site.block,
        func.name
    ));

    let (slice_ref, mut stmts) = build_regions(tcx, body, &regions);

    let usize_const = |v: u64| {
        let scalar = Scalar::from_target_usize(v, &tcx);
        Operand::const_from_scalar(tcx, tcx.types.usize, scalar, span)
    };
    let has_refs = regions.iter().any(|r| r.is_ref);
    let flash_constant = if has_refs { find_flash_anchor(tcx, body) } else { None };
    let (future_addr, future_size, flash_addr, size_of_call) = if has_refs {
        let future_ty = this.ty(&body.local_decls, tcx).ty;

        let mut assign = |place: Place<'tcx>, rvalue: Rvalue<'tcx>| {
            let kind = StatementKind::Assign(Box::new((place, rvalue)));
            stmts.push(Statement::new(source_info, kind));
        };

        // future = &raw mut this as usize;
        let raw = body
            .local_decls
            .push(LocalDecl::new(Ty::new_ptr(tcx, future_ty, Mutability::Mut), span));
        let addr = body.local_decls.push(LocalDecl::new(tcx.types.usize, span));
        assign(raw.into(), Rvalue::RawPtr(RawPtrKind::Mut, this));
        assign(
            addr.into(),
            Rvalue::Cast(
                CastKind::PointerExposeProvenance,
                Operand::Move(raw.into()),
                tcx.types.usize,
            ),
        );

        // flash = &raw const *CONSTANT as usize;
        let flash = match flash_constant {
            Some(constant) => {
                let ref_ty = constant.const_.ty();
                let pointee = ref_ty.builtin_deref(true).unwrap();
                let constant_ref = body.local_decls.push(LocalDecl::new(ref_ty, span));
                let raw = body
                    .local_decls
                    .push(LocalDecl::new(Ty::new_ptr(tcx, pointee, Mutability::Not), span));
                let flash = body.local_decls.push(LocalDecl::new(tcx.types.usize, span));
                assign(
                    constant_ref.into(),
                    Rvalue::Use(Operand::Constant(Box::new(constant)), WithRetag::No),
                );
                assign(
                    raw.into(),
                    Rvalue::RawPtr(
                        RawPtrKind::Const,
                        Place::from(constant_ref).project_deeper(&[PlaceElem::Deref], tcx),
                    ),
                );
                assign(
                    flash.into(),
                    Rvalue::Cast(
                        CastKind::PointerExposeProvenance,
                        Operand::Move(raw.into()),
                        tcx.types.usize,
                    ),
                );
                Operand::Move(flash.into())
            }
            None => usize_const(0),
        };

        let size_of_def = tcx
            .get_diagnostic_item(sym::mem_size_of)
            .ok_or("`core::mem::size_of` has no diagnostic item")?;
        let size = body.local_decls.push(LocalDecl::new(tcx.types.usize, span));

        (
            Operand::Move(addr.into()),
            Operand::Copy(size.into()),
            flash,
            Some((size_of_def, future_ty, size)),
        )
    } else {
        (usize_const(0), usize_const(0), usize_const(0), None)
    };

    let dest = body.local_decls.push(LocalDecl::new(func.ret_ty, span));
    let site_arg =
        Operand::const_from_scalar(tcx, tcx.types.u32, Scalar::from_u32(state.as_u32()), span);

    let args: Box<[Spanned<Operand<'tcx>>]> = Box::new([
        Spanned { node: site_arg, span },
        Spanned { node: future_addr, span },
        Spanned { node: future_size, span },
        Spanned { node: flash_addr, span },
        Spanned { node: Operand::Move(slice_ref.into()), span },
    ]);

    let blocks = body.basic_blocks_mut();
    // A block's terminator is no longer optional, so the site's return is swapped out for a
    // placeholder and moved into `after`, where it runs once the runtime call returns
    let placeholder = Terminator { source_info, kind: TerminatorKind::Unreachable, id: None };
    let old_return = std::mem::replace(&mut blocks[site.block].terminator, placeholder);
    let after = blocks.push(BasicBlockData::new(old_return, false));
    let runtime_call = Terminator {
        source_info,
        kind: TerminatorKind::Call {
            func: Operand::function_handle(tcx, func.def_id, &[], span),
            args,
            destination: dest.into(),
            target: Some(after),
            unwind: UnwindAction::Continue,
            call_source: CallSource::Misc,
            fn_span: span,
        },
        id: None,
    };

    match size_of_call {
        None => {
            blocks[site.block].statements.extend(stmts);
            blocks[site.block].terminator = runtime_call;
        }
        // site -> `size_of::<Self>()` -> build the list and call the runtime
        Some((size_of_def, future_ty, size)) => {
            let mut build = BasicBlockData::new(runtime_call, false);
            build.statements = stmts.into();
            let build = blocks.push(build);

            blocks[site.block].terminator = Terminator {
                source_info,
                kind: TerminatorKind::Call {
                    func: Operand::function_handle(
                        tcx,
                        size_of_def,
                        &[GenericArg::from(future_ty)],
                        span,
                    ),
                    args: Box::new([]),
                    destination: size.into(),
                    target: Some(build),
                    unwind: UnwindAction::Continue,
                    call_source: CallSource::Misc,
                    fn_span: span,
                },
                id: None,
            };
        }
    }

    Ok(RegionsCall { target: after, dest })
}

// TODO: This is a bit messy. Consider improving this with better anchoring, a dedicated linker region, or generating a compile-time const table 
fn find_flash_anchor<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<ConstOperand<'tcx>> {
    let typing_env = body.typing_env(tcx);

    for statement in body.basic_blocks.iter().flat_map(|bb| &bb.statements) {
        let StatementKind::Assign((_, Rvalue::Use(Operand::Constant(c), _))) = &statement.kind
        else {
            continue;
        };

        let ty::Ref(_, pointee, Mutability::Not) = *c.const_.ty().kind() else {
            continue;
        };

        let scope = &body.source_scopes[statement.source_info.scope];
        if scope.inlined.is_some() || scope.inlined_parent_scope.is_some() {
            continue;
        }

        let Ok(layout) = tcx.layout_of(typing_env.as_query_input(pointee)) else {
            continue;
        };
        if !layout.is_sized() || layout.is_zst() || !pointee.is_freeze(tcx, typing_env) {
            continue;
        }

        let Ok(ConstValue::Scalar(Scalar::Ptr(ptr, _))) =
            c.const_.eval(tcx, typing_env, c.span)
        else {
            continue;
        };

        let GlobalAlloc::Static(def_id) = tcx.global_alloc(ptr.provenance.alloc_id()) else {
            continue;
        };

        if tcx.static_mutability(def_id) != Some(Mutability::Not)
            || tcx.codegen_fn_attrs(def_id).link_section.is_some()
            || tcx.is_foreign_item(def_id)
        {
            continue;
        }

        return Some((**c).clone());
    }

    None
}

fn build_regions<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut Body<'tcx>,
    regions: &Vec<Region<'tcx>>,
) -> (Local, Vec<Statement<'tcx>>) {
    let span = body.span;
    let source_info = SourceInfo::outermost(span);
    let n = regions.len() as u64;

    let mut stmts: Vec<Statement<'tcx>> = Vec::new();
    let mut assign = |place: Place<'tcx>, rvalue: Rvalue<'tcx>| {
        let kind = StatementKind::Assign(Box::new((place, rvalue)));
        stmts.push(Statement::new(source_info, kind));
    };
    let new_local = |body: &mut Body<'tcx>, ty: Ty<'tcx>| -> Local {
        body.local_decls.push(LocalDecl::new(ty, span))
    };
    let usize_const = |v: u64| {
        let scalar = Scalar::from_target_usize(v, &tcx);
        Operand::const_from_scalar(tcx, tcx.types.usize, scalar, span)
    };
    let u32_const = |v: u32| {
        let scalar = Scalar::from_u32(v);
        Operand::const_from_scalar(tcx, tcx.types.u32, scalar, span)
    };

    // let regions: [(*mut u8, usize, u32); n];
    let u8_ptr = Ty::new_ptr(tcx, tcx.types.u8, Mutability::Mut);
    let pair_ty = Ty::new_tup(tcx, &[u8_ptr, tcx.types.usize, tcx.types.u32]);
    let array_ty = Ty::new_array(tcx, pair_ty, n);
    let array = new_local(body, array_ty);

    for (i, region) in regions.iter().enumerate() {
        // _1 = &raw mut field;
        let raw = new_local(body, Ty::new_ptr(tcx, region.ty, Mutability::Mut));
        let place = deref_region(tcx, body, span, region.place, &mut assign);
        assign(raw.into(), Rvalue::RawPtr(RawPtrKind::Mut, place));
        //  _2 = _1 as *mut u8;
        let ptr = new_local(body, u8_ptr);
        assign(ptr.into(), Rvalue::Cast(CastKind::PtrToPtr, Operand::Move(raw.into()), u8_ptr));

        // regions[i] = (_2, size, tag);
        let pair = new_local(body, pair_ty);
        let fields: IndexVec<_, _> = IndexVec::from_raw(vec![
            Operand::Move(ptr.into()),
            usize_const(region.size),
            u32_const(region.tag()),
        ]);
        assign(pair.into(), Rvalue::Aggregate(Box::new(AggregateKind::Tuple), fields));
        let element = Place::from(array).project_deeper(
            &[ProjectionElem::ConstantIndex { offset: i as u64, min_length: n, from_end: false }],
            tcx,
        );
        assign(element, Rvalue::Use(Operand::Move(pair.into()), WithRetag::No));
    }

    // &[_; n] -> &[_]
    let array_ref = new_local(body, Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, array_ty));
    assign(
        array_ref.into(),
        Rvalue::Ref(tcx.lifetimes.re_erased, BorrowKind::Shared, array.into()),
    );
    let slice_ref_ty = Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, Ty::new_slice(tcx, pair_ty));
    let slice_ref = new_local(body, slice_ref_ty);
    assign(
        slice_ref.into(),
        Rvalue::Cast(
            CastKind::PointerCoercion(PointerCoercion::Unsize, CoercionSource::Implicit),
            Operand::Move(array_ref.into()),
            slice_ref_ty,
        ),
    );

    (slice_ref, stmts)
}

fn deref_region<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut Body<'tcx>,
    span: Span,
    mut place: Place<'tcx>,
    assign: &mut impl FnMut(Place<'tcx>, Rvalue<'tcx>),
) -> Place<'tcx> {
    while let Some(i) =
        place.projection.iter().skip(1).position(|elem| matches!(elem, PlaceElem::Deref))
    {
        let i = i + 1;

        let prefix =
            Place { local: place.local, projection: tcx.mk_place_elems(&place.projection[..i]) };
        let ref_ty = prefix.ty(&body.local_decls, tcx).ty;

        let tmp = body.local_decls.push(LocalDecl::new(ref_ty, span));
        assign(tmp.into(), Rvalue::Use(Operand::Copy(prefix), WithRetag::No));

        place = Place { local: tmp, projection: tcx.mk_place_elems(&place.projection[i..]) };
    }

    place
}
