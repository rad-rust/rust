use rustc_hir::def_id::DefId;
use rustc_middle::ty::{Ty, TyCtxt};
use rustc_span::sym;

pub(crate) struct RuntimeItems<'tcx> {
    pub checkpoint: RegionsFn<'tcx>,
    pub await_effects: RegionsFn<'tcx>,
    pub restore: RegionsFn<'tcx>,
    pub bad_state: DefId,
}

impl<'tcx> RuntimeItems<'tcx> {
    pub(crate) fn new(tcx: TyCtxt<'tcx>) -> Option<Self> {
        Some(Self {
            checkpoint: RegionsFn {
                def_id: tcx.get_diagnostic_item(sym::checkpoint)?,
                name: "checkpoint".into(),
                ret_ty: tcx.types.bool,
            },
            await_effects: RegionsFn {
                def_id: tcx.get_diagnostic_item(sym::await_effects)?,
                name: "await effects".into(),
                ret_ty: tcx.types.unit,
            },
            restore: RegionsFn {
                def_id: tcx.get_diagnostic_item(sym::restore)?,
                name: "restore".into(),
                ret_ty: tcx.types.unit,
            },
            bad_state: tcx.get_diagnostic_item(sym::bad_state)?,
        })
    }
}

pub(crate) struct RegionsFn<'tcx> {
    pub def_id: DefId,
    pub name: String,
    pub ret_ty: Ty<'tcx>,
}
