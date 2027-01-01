use rustc_index::bit_set::DenseBitSet;
use rustc_middle::mir::{
    BasicBlock, Body, CheckpointObject, Depth, Place, StatementKind,
};
use rustc_middle::ty::TyCtxt;

use super::logger::Logger;
use super::coloring;
use super::walker::{self, Request};

pub(crate) use super::walker::Region;

/// The size of the runtime's snapshot table per task
/// Must match the runtime's MAX_IDS const
const MAX_IDS: u32 = 64;

/// Every region of a coroutine and its ID, computed once per body. Each runtime call then
/// selects the regions it needs
pub(crate) struct RegionTable<'tcx> {
    /// The place of the coroutine that the regions are projected from
    pub this: Place<'tcx>,
    regions: Vec<Region<'tcx>>,
}

impl<'tcx> RegionTable<'tcx> {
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

    pub(crate) fn build(
        tcx: TyCtxt<'tcx>,
        body: &Body<'tcx>,
        this: Place<'tcx>,
        all_objects: Vec<(CheckpointObject, Depth)>,
    ) -> Result<Self, String> {
        let Some(layout) = body.coroutine.as_ref().and_then(|c| c.coroutine_layout.as_ref()) else {
            return Err("StateTransform left no coroutine layout".into());
        };

        // The walk goes as deep as any call asks
        let asked = Request::new(&all_objects);
        let mut regions = walker::walk(tcx, body, this, layout, &asked)?;

        let ids = coloring::assign_ids(&mut regions, layout);

        if ids > MAX_IDS {
            return Err(format!(
                "Requested {ids} IDs, exceeding the maximum in the runtime's table ({MAX_IDS})"
            ));
        }

        Ok(Self { this, regions })
    }

    /// The regions used from the objects for a specific call
    pub(crate) fn select(&self, objects: &[(CheckpointObject, Depth)]) -> Vec<Region<'tcx>> {
        let objects = Request::new(objects);
        let mut taken = DenseBitSet::new_empty(MAX_IDS as usize);

        let regions = self.regions
            .iter()
            .filter(|r| {
                objects.selects(r.root, r.deep_only)
            })
            .inspect(|r| {
                if !taken.insert(r.id as usize) {
                    Logger::error(&format!("Two live regions share ID {}", r.id));
                }
            });
            
        regions.copied().collect()
    }
}
