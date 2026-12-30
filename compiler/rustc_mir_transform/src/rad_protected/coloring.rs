//! Graph coloring for allocating IDs via greedy first-fit
//! In the future, a different algorithm (such as DSATUR) may be preferred

use rustc_index::bit_set::DenseBitSet;
use rustc_middle::mir::{CoroutineLayout, CoroutineSavedLocal};
use super::walker::Region;

fn conflicts<'tcx>(a: CoroutineSavedLocal, b: CoroutineSavedLocal, layout: &CoroutineLayout<'tcx>) -> bool {
    a == b || 
        layout.storage_conflicts.contains(a, b) || 
        layout.storage_conflicts.contains(b, a)
}

/// Assigns each region a unique ID and returns the number of IDs
pub(super) fn assign_ids<'tcx>(regions: &mut [Region<'_>], layout: &CoroutineLayout<'tcx>) -> u32 {
    let total = regions.len();

    // The local and ID of every shared region placed so far
    let mut placed: Vec<(CoroutineSavedLocal, usize)> = vec![];
    let mut count = 0;

    for region in regions.iter_mut() {
        let Some(local) = region.shared_local() else { continue };

        let mut taken = DenseBitSet::new_empty(total);
        for &(other, id) in &placed {
            // A local's own regions always conflict
            if conflicts(local, other, layout) {
                taken.insert(id);
            }
        }

        // Fewer than 'total' regions are placed, so an ID is always free
        let id = (0..total).find(|&id| !taken.contains(id)).unwrap();
        region.id = id as u32;
        placed.push((local, id));
        count = count.max(region.id + 1);
    }

    for region in regions.iter_mut().filter(|r| r.shared_local().is_none()) {
        region.id = count;
        count += 1;
    }

    count
}
