use rustc_hir::def_id::DefId;
use rustc_middle::ty::{Ty, TyCtxt};
use rustc_span::sym;

pub(crate) struct RuntimeItems<'tcx> {
    pub checkpoint: CheckpointFn<'tcx>,
    pub await_effects: CheckpointFn<'tcx>,
    pub restore: DefId,
}

impl<'tcx> RuntimeItems<'tcx> {
    pub(crate) fn new(tcx: TyCtxt<'tcx>) -> Option<Self> {
        Some(Self {
            checkpoint: CheckpointFn {
                def_id: tcx.get_diagnostic_item(sym::checkpoint)?,
                name: "checkpoint".into(),
                ret_ty: tcx.types.bool,
                copy: false,
            },
            await_effects: CheckpointFn {
                def_id: tcx.get_diagnostic_item(sym::await_effects)?,
                name: "await effects".into(),
                ret_ty: tcx.types.unit,
                copy: true,
            },
            restore: tcx.get_diagnostic_item(sym::restore)?,
        })
    }
}

pub(crate) struct CheckpointFn<'tcx> {
    pub def_id: DefId,
    pub name: String,
    pub ret_ty: Ty<'tcx>,
    pub copy: bool,
}
