//! Finds the regions of a coroutine's state: the pieces of memory that a checkpoint saves

use rustc_abi::FieldIdx;
use rustc_data_structures::fx::FxIndexMap;
use rustc_middle::mir::{
    Body, CheckpointObject, CoroutineLayout, CoroutineSavedLocal, Depth, Place, PlaceElem,
};
use rustc_middle::ty::{self, Ty, TyCtxt, TypingEnv};

use super::logger::Logger;

/// Packed into a tag to when it is a reference slot
const REF_TAG: u32 = 1 << 31;

const MAX_UNROLL: u64 = 16;
const MAX_DEPTH: u8 = 6;

const SKIP_CHECKPOINT_MSG: &'static str = "the data it points to will not be checkpointed";
const WIDE_PTR_MSG: &'static str = "points to unsized data, so it will not be checkpointed";

/// The maximum depth a checkpoint call asks for each CheckpointObject
#[derive(Default)]
pub(super) struct Request(FxIndexMap<CheckpointObject, Depth>);

impl Request {
    pub(super) fn new(objects: &[(CheckpointObject, Depth)]) -> Self {
        let mut request = Self::default();
        for (object, depth) in objects.iter().copied() {
            let asked = request.0.entry(object).or_insert(depth);
            *asked = (*asked).max(depth);
        }
        request
    }

    /// The depth of a specific root, if it exists
    pub(super) fn depth(&self, root: CheckpointObject) -> Option<Depth> {
        let depth = self.0.get(&root).copied();

        // In the case of Upvar(Some(_)), we may also ask for all Upvars at a specific depth
        match root {
            CheckpointObject::Upvar(Some(_)) => {
                depth.max(self.0.get(&CheckpointObject::Upvar(None)).copied())
            }
            _ => depth,
        }
    }

    /// Whether a region of a root is asked for, where 'deep_only' is behind a reference
    pub(super) fn selects(&self, root: CheckpointObject, deep_only: bool) -> bool {
        self.depth(root).is_some_and(|depth| !deep_only || depth == Depth::Deep)
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Region<'tcx> {
    pub place: Place<'tcx>,
    pub ty: Ty<'tcx>,
    pub size: u64,
    pub id: u32,
    pub is_ref: bool,
    pub(super) root: CheckpointObject,
    pub(super) deep_only: bool,
}

impl Region<'_> {
    pub(crate) fn tag(&self) -> u32 {
        self.id | if self.is_ref { REF_TAG } else { 0 }
    }

    /// The CoroutineSavedLocal of the region, if it may share its ID
    pub(super) fn shared_local(&self) -> Option<CoroutineSavedLocal> {
        match self.root {
            CheckpointObject::Saved(local) if !self.deep_only => Some(local),
            _ => None,
        }
    }
}

/// Finds every region of the coroutine
pub(super) fn walk<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    this: Place<'tcx>,
    layout: &CoroutineLayout<'tcx>,
    asked: &Request,
) -> Result<Vec<Region<'tcx>>, String> {
    let ty::Coroutine(_, args) = *this.ty(&body.local_decls, tcx).ty.kind() else {
        return Err("the state is not written through a coroutine".into());
    };

    let mut walker = Walker {
        tcx,
        typing_env: body.typing_env(tcx),
        // Temp value, replaced by root arg in start
        root: CheckpointObject::Discriminant,
        head_ty: None,
        deep: false,
        asked,
        regions: vec![],
    };

    for (i, ty) in args.as_coroutine().upvar_tys().iter().enumerate() {
        if walker.start(CheckpointObject::Upvar(Some(FieldIdx::from_usize(i))), ty) {
            walker.field(this, i, ty, 0);
        }
    }

    for (slot, saved) in layout.field_tys.iter_enumerated() {
        let ty = saved.ty;
        if !walker.start(CheckpointObject::Saved(slot), ty) {
            continue;
        }

        // A saved local has the same offset in every variant that stores it, so the first one serves every state
        let found = layout.variant_fields.iter_enumerated().find_map(|(variant, fields)| {
            let (field, _) = fields.iter_enumerated().find(|&(_, &s)| s == slot)?;
            Some((variant, field))
        });

        let Some((variant, field)) = found else {
            walker.error(ty, "is not stored by any variant, so it will not be checkpointed");
            continue;
        };

        let place = this.project_deeper(
            &[PlaceElem::Downcast(None, variant), PlaceElem::Field(field, ty)],
            tcx,
        );
        walker.regions(place, ty, 0);
    }

    for local in body.local_decls.indices() {
        let ty = body.local_decls[local].ty;
        if walker.start(CheckpointObject::Stack(local), ty) {
            walker.regions(local.into(), ty, 0);
        }
    }

    // 'CheckpointObject::Outside' lives outside the coroutine and is never checkpointed

    Ok(walker.regions)
}

struct Walker<'tcx, 'a> {
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,

    root: CheckpointObject,
    head_ty: Option<Ty<'tcx>>,
    
    deep: bool,
    asked: &'a Request,

    regions: Vec<Region<'tcx>>,
}

impl<'tcx> Walker<'tcx, '_> {
    /// Begins walking root (if a call asks for it)
    fn start(&mut self, root: CheckpointObject, ty: Ty<'tcx>) -> bool {
        let Some(depth) = self.asked.depth(root) else {
            return false;
        };

        self.root = root;
        self.head_ty = Some(ty);
        self.deep = depth == Depth::Deep;
        true
    }

    fn regions(&mut self, place: Place<'tcx>, ty: Ty<'tcx>, depth: u8) {
        let ty = self.norm(ty);
        let size = match self.size_of(ty) {
            Err(err) => {
                self.error(ty, &err);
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
                self.opaque(place, ty, size, false, depth);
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
            ty::RawPtr(pointee, _) => {
                if !pointee.is_sized(self.tcx, self.typing_env) {
                    self.error(ty, WIDE_PTR_MSG);
                    return;
                }

                self.error(ty, &format!("holds a pointer: {SKIP_CHECKPOINT_MSG}"));
                self.opaque(place, ty, size, true, depth);
            }

            ty::Adt(adt_def, args) => {
                match adt_def.adt_kind() {
                    ty::AdtKind::Struct => {
                        for (i, field) in adt_def.all_fields().enumerate() {
                            let field_ty = field.ty(self.tcx, args).skip_normalization();
                            self.field(place, i, field_ty, depth);
                        }
                    }
                    // Opaque with possibility for pointer
                    ty::AdtKind::Union | ty::AdtKind::Enum => {
                        self.opaque_maybe_ptr(place, ty, size, depth);
                    }
                }
            }

            ty::Tuple(tys) => {
                for (i, field_ty) in tys.iter().enumerate() {
                    self.field(place, i, field_ty, depth);
                }
            }

            ty::Array(elem, len) => match len.try_to_target_usize(self.tcx) {
                _ if self.is_primitive(elem) => self.opaque(place, ty, size, false, depth),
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
                        self.regions(element, elem, depth);
                    }
                }
                _ => self.opaque_maybe_ptr(place, ty, size, depth),
            },

            ty::Ref(_, pointee, _) => {
                // The runtime only supports references that are a single address
                if !pointee.is_sized(self.tcx, self.typing_env) {
                    self.error(ty, WIDE_PTR_MSG);
                    return;
                }

                self.opaque(place, ty, size, true, depth);

                if !self.deep {
                    return;
                }

                if depth >= MAX_DEPTH {
                    let message =
                        format!("exceeds {MAX_DEPTH} nested references: {SKIP_CHECKPOINT_MSG}");
                    self.warn(ty, &message);
                    return;
                }

                let target = place.project_deeper(&[PlaceElem::Deref], self.tcx);
                self.regions(target, pointee, depth + 1);
            }

            // Opaque that might contain a ptr
            ty::UnsafeBinder(_)
            | ty::Closure(..)
            | ty::CoroutineClosure(..)
            | ty::Coroutine(..)
            | ty::CoroutineWitness(..) => {
                self.opaque_maybe_ptr(place, ty, size, depth);
            }
        }
    }

    fn opaque(&mut self, place: Place<'tcx>, ty: Ty<'tcx>, size: u64, is_ref: bool, depth: u8) {
        self.regions.push(Region {
            place,
            ty,
            size,
            id: 0,
            is_ref,
            root: self.root,
            deep_only: depth > 0,
        });
    }

    fn opaque_maybe_ptr(&mut self, place: Place<'tcx>, ty: Ty<'tcx>, size: u64, depth: u8) {
        if !self.may_hold_ptr(ty, 0) {
            self.opaque(place, ty, size, false, depth);
        } else if size == self.tcx.data_layout.pointer_size().bytes() {
            // Such as 'Option<&T>', where the whole value is the address
            self.warn(ty, &format!("may hold a pointer: {SKIP_CHECKPOINT_MSG}"));
            self.opaque(place, ty, size, true, depth);
        } else {
            let message = "holds a pointer among other data, so it will not be checkpointed";
            self.error(ty, message);
        }
    }

    fn may_hold_ptr(&self, ty: Ty<'tcx>, nesting: u8) -> bool {
        if nesting > MAX_DEPTH {
            return true;
        }

        let holds = |ty| self.may_hold_ptr(self.norm(ty), nesting + 1);
        match *ty.kind() {
            ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) => false,
            ty::Pat(base, _) => holds(base),
            ty::Array(elem, _) => holds(elem),
            ty::Tuple(tys) => tys.iter().any(holds),
            ty::Closure(_, args) => args.as_closure().upvar_tys().iter().any(holds),
            ty::Adt(def, args) => {
                def.all_fields().any(|f| holds(f.ty(self.tcx, args).skip_normalization()))
            }
            _ => true,
        }
    }

    fn warn(&mut self, ty: Ty<'tcx>, message: &str) {
        self.report(ty, message, false);
    }

    fn error(&mut self, ty: Ty<'tcx>, message: &str) {
        self.report(ty, message, true);
    }

    fn report(&mut self, ty: Ty<'tcx>, message: &str, error: bool) {
        let message = match self.head_ty {
            Some(head) if self.norm(head) != ty => format!("'{ty}' within '{head}' {message}"),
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
            ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Pat(..)
        )
    }

    fn field(&mut self, place: Place<'tcx>, i: usize, ty: Ty<'tcx>, depth: u8) {
        let ty = self.norm(ty);

        let place =
            place.project_deeper(&[PlaceElem::Field(FieldIdx::from_usize(i), ty)], self.tcx);

        self.regions(place, ty, depth)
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
