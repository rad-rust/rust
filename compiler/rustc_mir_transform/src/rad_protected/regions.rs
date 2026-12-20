use rustc_abi::FieldIdx;
use rustc_middle::mir::{
    BasicBlock, Body, CheckpointObject, CoroutineLayout, Depth, Place, PlaceElem, StatementKind,
};
use rustc_middle::ty::{self, Ty, TyCtxt, TypingEnv};

use super::logger::Logger;
use super::suspend_site::SuspendSite;

/// The size of the runtime's snapshot table
/// Must match the runtime's MAX_IDS const
const MAX_IDS: u32 = 512;

/// Packed into a tag to when it is a reference slot
const REF_TAG: u32 = 1 << 31;

pub(crate) struct Region<'tcx> {
    pub place: Place<'tcx>,
    pub ty: Ty<'tcx>,
    pub size: u64,
    pub id: u32,
    pub is_ref: bool,
}

impl Region<'_> {
    pub(crate) fn tag(&self) -> u32 {
        self.id | if self.is_ref { REF_TAG } else { 0 }
    }
}

pub(crate) struct Env<'tcx, 'a> {
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    site: SuspendSite,
    objects: &'a [(CheckpointObject, Depth)],
    typing_env: TypingEnv<'tcx>,

    head_ty: Option<Ty<'tcx>>,
    regions: Vec<Region<'tcx>>,

    next_id: u32,
    emit: bool,
}

const MAX_UNROLL: u64 = 16;
const MAX_DEPTH: u8 = 6;

const SKIP_CHECKPOINT_MSG: &'static str = "the data it points to will not be checkpointed";

impl<'tcx, 'a> Env<'tcx, 'a> {
    pub(crate) fn new(
        tcx: TyCtxt<'tcx>,
        body: &'a Body<'tcx>,
        site: SuspendSite,
        objects: &'a [(CheckpointObject, Depth)],
    ) -> Self {
        let typing_env = body.typing_env(tcx);

        Self {
            tcx,
            body,
            site,
            objects,
            typing_env,
            head_ty: None,
            regions: vec![],
            next_id: 0,
            emit: false,
        }
    }

    pub(crate) fn coroutine_place(
        body: &Body<'tcx>,
        block: BasicBlock,
    ) -> Result<Place<'tcx>, String> {
        let Some(StatementKind::SetDiscriminant { place: this, .. }) =
            body[block].statements.last().map(|statement| &statement.kind)
        else {
            return Err("suspend block doesn't end with SetDiscriminant".into());
        };

        Ok(**this)
    }

    pub(crate) fn get_regions(mut self, this: Place<'tcx>) -> Result<Vec<Region<'tcx>>, String> {
        let body = self.body;

        let ty::Coroutine(_, args) = *this.ty(&body.local_decls, self.tcx).ty.kind() else {
            return Err("the state is not written through a coroutine".into());
        };

        let upvar_tys: Vec<Ty<'tcx>> = args.as_coroutine().upvar_tys().iter().collect();

        let Some(layout) = body.coroutine.as_ref().and_then(|c| c.coroutine_layout.as_ref()) else {
            return Err("StateTransform left no coroutine layout".into());
        };

        self.collect_regions(layout, this, &upvar_tys);

        if self.next_id > MAX_IDS {
            return Err(format!(
                "Requested {} IDs, exceeding the maximum in the runtime's table ({MAX_IDS})",
                self.next_id
            ));
        }

        Ok(self.regions)
    }

    fn collect_regions(
        &mut self,
        layout: &CoroutineLayout<'tcx>,
        this: Place<'tcx>,
        upvar_tys: &[Ty<'tcx>],
    ) {
        let objects = self.objects;

        // TODO: This is inefficient:
        //      1. Every call recomputes Regions from scratch
        //      2. Every slot is kept for the whole run (never reused)
        // In the future, we will share computation across calls and use liveness-aware ID allocation
        for (i, &ty) in upvar_tys.iter().enumerate() {
            let depth = objects
                .iter()
                .filter_map(|&(object, depth)| match object {
                    CheckpointObject::Upvar(None) => Some(depth),
                    CheckpointObject::Upvar(Some(f)) if f.as_usize() == i => Some(depth),
                    _ => None,
                })
                .max();

            self.head_ty = Some(ty);
            self.emit = depth.is_some();
            self.field(this, i, ty, depth == Some(Depth::Deep), 0);
        }

        for (slot, saved) in layout.field_tys.iter_enumerated() {
            let ty = saved.ty;
            let depth = objects
                .iter()
                .filter_map(|&(object, depth)| match object {
                    CheckpointObject::Saved(_, s) if s == slot => Some(depth),
                    _ => None,
                })
                .max();

            self.head_ty = Some(ty);

            // A PSRAM write after an `.await` or a rollback can write to a Place that doesn't
            // exist in the current state, so we need to search all variants to find the correct
            // slot for it. Unchosen slots still walk `regions` so their IDs stay stable.
            let mut place = this;
            let mut emit = depth.is_some();
            if emit {
                let state = self.site.state;
                let found = std::iter::once(state)
                    .chain(layout.variant_fields.indices())
                    .find_map(|variant| {
                        let fields = layout.variant_fields[variant].iter_enumerated();
                        let (field, _) = fields.into_iter().find(|&(_, &s)| s == slot)?;
                        Some((variant, field))
                    });

                match found {
                    Some((variant, field)) => {
                        place = this.project_deeper(
                            &[PlaceElem::Downcast(None, variant), PlaceElem::Field(field, ty)],
                            self.tcx,
                        );
                    }
                    None => {
                        Logger::error(&format!(
                            "state {}: no variant stores slot {slot:?}",
                            state.as_usize()
                        ));
                        emit = false;
                    }
                }
            }

            self.emit = emit;
            self.regions(place, ty, depth == Some(Depth::Deep), 0);
        }

        // Stack locals take the IDs after the saved slots, in local order. Every local up to the
        // highest chosen one is walked (emitting only the chosen ones), so a local gets the same
        // IDs whichever objects a call asks for.
        let body = self.body;
        let last = objects
            .iter()
            .filter_map(|&(object, _)| match object {
                CheckpointObject::Stack(local) => Some(local),
                _ => None,
            })
            .max();

        if let Some(last) = last {
            for local in body.local_decls.indices().take_while(|&local| local <= last) {
                let depth = objects
                    .iter()
                    .filter_map(|&(object, depth)| match object {
                        CheckpointObject::Stack(l) if l == local => Some(depth),
                        _ => None,
                    })
                    .max();

                let ty = body.local_decls[local].ty;
                self.head_ty = Some(ty);
                self.emit = depth.is_some();
                self.regions(local.into(), ty, depth == Some(Depth::Deep), 0);
            }
        }

        // `CheckpointObject::Outside` lives outside the coroutine and is never checkpointed
    }

    fn regions(&mut self, place: Place<'tcx>, ty: Ty<'tcx>, deep: bool, depth: u8) {
        if self.next_id > MAX_IDS {
            return;
        }

        let ty = self.norm(ty);
        let size = match self.size_of(ty) {
            Err(err) => {
                self.warn(ty, &err);
                return;
            }
            Ok(0) => {
                return;
            }
            Ok(s) => s,
        };

        match *ty.kind() {
            // Primitive datatypes, treat as opaque data
            ty::Bool
            | ty::Char
            | ty::Int(_)
            | ty::Uint(_)
            | ty::Float(_)
            | ty::FnPtr(..)
            | ty::Pat(..) => {
                self.opaque(place, ty, size, false);
            }

            // Unsized, size of 0, or no layout: early exit above
            ty::Str
            | ty::Slice(_)
            | ty::View(..)
            | ty::Dynamic(..)
            | ty::Foreign(_)
            | ty::Never
            | ty::FnDef(..)
            | ty::Alias(..)
            | ty::Param(_)
            | ty::Bound(..)
            | ty::Placeholder(..)
            | ty::Infer(..)
            | ty::Error(_) => {
                unreachable!()
            }

            // Opaque, always a ptr
            ty::RawPtr(..) => {
                self.opaque_ptr(place, ty, size);
            }

            ty::Adt(adt_def, args) => {
                match adt_def.adt_kind() {
                    ty::AdtKind::Struct => {
                        for (i, field) in adt_def.all_fields().enumerate() {
                            let field_ty = field.ty(self.tcx, args).skip_normalization();
                            self.field(place, i, field_ty, deep, depth);
                        }
                    }
                    // Opaque with possibility for pointer
                    ty::AdtKind::Union | ty::AdtKind::Enum => {
                        self.opaque_maybe_ptr(place, ty, size);
                    }
                }
            }

            ty::Tuple(tys) => {
                for (i, field_ty) in tys.iter().enumerate() {
                    self.field(place, i, field_ty, deep, depth);
                }
            }

            ty::Array(elem, len) => match len.try_to_target_usize(self.tcx) {
                _ if self.is_primitive(elem) => self.opaque(place, ty, size, false),
                Some(count) if count <= MAX_UNROLL => {
                    for offset in 0..count {
                        let element = place.project_deeper(
                            &[PlaceElem::ConstantIndex {
                                offset,
                                min_length: count,
                                from_end: false,
                            }],
                            self.tcx,
                        );
                        self.regions(element, elem, deep, depth);
                    }
                }
                _ => self.opaque_maybe_ptr(place, ty, size),
            },

            ty::Ref(_, pointee, _) => {
                self.opaque(place, ty, size, true);

                if depth >= MAX_DEPTH {
                    if deep {
                        self.warn(
                            ty,
                            &format!("exceeds {MAX_DEPTH} nested references: {SKIP_CHECKPOINT_MSG}"),
                        );
                    }
                    return;
                }

                if !pointee.is_sized(self.tcx, self.typing_env) {
                    self.error(ty, &format!("points to unsized data: {SKIP_CHECKPOINT_MSG}"));
                    return;
                }

                let emit = self.emit;
                self.emit = emit && deep;
                let target = place.project_deeper(&[PlaceElem::Deref], self.tcx);
                self.regions(target, pointee, deep, depth + 1);
                self.emit = emit;
            }

            // Opaque that might contain a ptr
            ty::UnsafeBinder(_)
            | ty::Closure(..)
            | ty::CoroutineClosure(..)
            | ty::Coroutine(..)
            | ty::CoroutineWitness(..) => {
                self.opaque_maybe_ptr(place, ty, size);
            }
        }
    }

    fn opaque(&mut self, place: Place<'tcx>, ty: Ty<'tcx>, size: u64, is_ref: bool) {
        let id = self.next_id;
        self.next_id += 1;

        if self.emit {
            self.regions.push(Region { place, ty, size, id, is_ref });
        }
    }

    fn opaque_ptr(&mut self, place: Place<'tcx>, ty: Ty<'tcx>, size: u64) {
        self.error(ty, &format!("holds a pointer: {SKIP_CHECKPOINT_MSG}"));
        self.opaque(place, ty, size, true);
    }

    fn opaque_maybe_ptr(&mut self, place: Place<'tcx>, ty: Ty<'tcx>, size: u64) {
        self.warn(ty, &format!("may hold a pointer: {SKIP_CHECKPOINT_MSG}"));
        self.opaque(place, ty, size, true);
    }

    fn warn(&self, ty: Ty<'tcx>, message: &str) {
        self.report(ty, message, false);
    }

    fn error(&self, ty: Ty<'tcx>, message: &str) {
        self.report(ty, message, true);
    }

    fn report(&self, ty: Ty<'tcx>, message: &str, error: bool) {
        if !self.emit {
            return;
        }

        let message = match self.head_ty {
            Some(head) if self.norm(head) != ty => {
                format!("'{ty}' within '{head}' {message}")
            }
            _ => format!("'{ty}' {message}"),
        };

        if error {
            Logger::error(&message);
        } else {
            Logger::warn(&message);
        }
    }

    fn is_primitive(&self, ty: Ty<'tcx>) -> bool {
        matches!(
            ty.kind(),
            ty::Bool
                | ty::Char
                | ty::Int(_)
                | ty::Uint(_)
                | ty::Float(_)
                | ty::Pat(..)
        )
    }

    fn field(&mut self, place: Place<'tcx>, i: usize, ty: Ty<'tcx>, deep: bool, depth: u8) {
        let ty = self.norm(ty);

        let place =
            place.project_deeper(&[PlaceElem::Field(FieldIdx::from_usize(i), ty)], self.tcx);

        self.regions(place, ty, deep, depth)
    }

    fn norm(&self, ty: Ty<'tcx>) -> Ty<'tcx> {
        self.tcx.normalize_erasing_regions(self.typing_env, ty::Unnormalized::new(ty))
    }

    fn size_of(&self, ty: Ty<'tcx>) -> Result<u64, String> {
        self.tcx
            .layout_of(self.typing_env.as_query_input(ty))
            .map(|layout| layout.size.bytes())
            .map_err(|_| format!("size of '{ty}' is unknown"))
    }
}
