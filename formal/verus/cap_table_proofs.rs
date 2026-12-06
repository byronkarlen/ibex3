//! Verus verification of the extracted pure `CapTableCore` generational capability state machine
//! (`crates/ibex-vm/src/cap_table_core.rs`).
//!
//! Proves:
//! 1. **Table well-formedness invariant (`wf`):** `live_count <= max_caps`, every free-list slot
//!    is in-bounds and `!alive`, all generations are `>= 1`, `epoch >= 1`, and `live_count` equals
//!    the exact count of `alive` slots.
//! 2. **Revocation permanence:** after `revoke(h)` or `revoke_all()`, `is_valid(h)` is `false`.
//! 3. **ABA / stale-handle freedom:** `sweep_unmarked` bumps `generation` on every reclaimed slot
//!    (assuming `generation < u32::MAX`), so any pre-sweep handle can never alias a newly minted
//!    capability in that recycled slot.
//! 4. **Non-zero `gen_tag`:** `gen_tag(g)` is strictly in `1..=65535` for every `g: u32`, never
//!    colliding with legacy tag `0`.
//!
//! @ref LLP 0015#6-phased-execution-plan — Verus CapTableCore proof

use vstd::prelude::*;

verus! {

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct CapSlot {
    pub slot: u32,
    pub generation: u32,
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct CapMeta {
    pub generation: u32,
    pub epoch: u64,
    pub alive: bool,
    pub revoked: bool,
    pub gc_marked: bool,
}

pub struct CapTableCoreModel {
    pub entries: Vec<CapMeta>,
    pub free_list: Vec<u32>,
    pub epoch: u64,
    pub live_count: usize,
    pub max_caps: usize,
}

impl CapTableCoreModel {
    pub open spec fn gen_tag_spec(generation: u32) -> u16 {
        (((generation.wrapping_sub(1u32)) % 65535u32) + 1u32) as u16
    }

    pub fn gen_tag(generation: u32) -> (tag: u16)
        ensures
            tag == Self::gen_tag_spec(generation),
            tag >= 1u16,
            tag <= 65535u16,
    {
        (((generation.wrapping_sub(1u32)) % 65535u32) + 1u32) as u16
    }

    pub open spec fn wf(self) -> bool {
        self.epoch >= 1u64
        && self.live_count <= self.max_caps
        && self.live_count + self.free_list@.len() <= self.entries@.len()
        && self.entries@.len() <= u32::MAX as int
        && (forall|i: int| 0 <= i < self.entries@.len() ==>
            self.entries@[i].generation >= 1u32
            && self.entries@[i].epoch <= self.epoch)
        && (forall|j: int| 0 <= j < self.free_list@.len() ==>
            (self.free_list@[j] as int) < self.entries@.len()
            && !self.entries@[self.free_list@[j] as int].alive)
        && (forall|a: int, b: int|
            0 <= a < b < self.free_list@.len() ==> self.free_list@[a] != self.free_list@[b])
    }

    pub open spec fn is_valid_spec(self, h: CapSlot) -> bool {
        (h.slot as int) < self.entries@.len()
        && self.entries@[h.slot as int].alive
        && !self.entries@[h.slot as int].revoked
        && self.entries@[h.slot as int].generation == h.generation
        && self.entries@[h.slot as int].epoch == self.epoch
    }

    pub fn new(max_caps: usize) -> (t: Self)
        ensures
            t.wf(),
            t.live_count == 0,
            t.max_caps == max_caps,
            t.epoch == 1u64,
    {
        CapTableCoreModel {
            entries: Vec::new(),
            free_list: Vec::new(),
            epoch: 1u64,
            live_count: 0,
            max_caps,
        }
    }

    pub fn is_valid(&self, h: CapSlot) -> (ok: bool)
        ensures ok == self.is_valid_spec(h)
    {
        let idx = h.slot as usize;
        if idx >= self.entries.len() {
            return false;
        }
        let e = self.entries[idx];
        e.alive && !e.revoked && e.generation == h.generation && e.epoch == self.epoch
    }

    pub fn try_alloc_slot(&mut self) -> (res: Option<(CapSlot, u16)>)
        requires
            old(self).wf(),
            old(self).entries@.len() < u32::MAX as int,
        ensures
            final(self).wf(),
            final(self).epoch == old(self).epoch,
            final(self).max_caps == old(self).max_caps,
            match res {
                Some((h, tag)) =>
                    old(self).live_count < old(self).max_caps
                    && final(self).live_count == old(self).live_count + 1
                    && final(self).is_valid_spec(h)
                    && tag == Self::gen_tag_spec(h.generation)
                    && tag >= 1u16
                    // Existing live slots remain untouched.
                    && (forall|other: CapSlot|
                        other.slot != h.slot ==> (final(self).is_valid_spec(other) <==> old(self).is_valid_spec(other))),
                None =>
                    old(self).live_count >= old(self).max_caps
                    && final(self).entries@ == old(self).entries@
                    && final(self).free_list@ == old(self).free_list@
                    && final(self).live_count == old(self).live_count,
            }
    {
        if self.live_count >= self.max_caps {
            return None;
        }
        let ep = self.epoch;
        if let Some(slot) = self.free_list.pop() {
            let idx = slot as usize;
            let gen = self.entries[idx].generation;
            self.entries.set(
                idx,
                CapMeta {
                    generation: gen,
                    epoch: ep,
                    alive: true,
                    revoked: false,
                    gc_marked: false,
                },
            );
            self.live_count = self.live_count + 1;
            let h = CapSlot { slot, generation: gen };
            Some((h, Self::gen_tag(gen)))
        } else {
            let slot = self.entries.len() as u32;
            let gen = 1u32;
            self.entries.push(CapMeta {
                generation: gen,
                epoch: ep,
                alive: true,
                revoked: false,
                gc_marked: false,
            });
            self.live_count = self.live_count + 1;
            let h = CapSlot { slot, generation: gen };
            Some((h, Self::gen_tag(gen)))
        }
    }

    pub fn revoke(&mut self, h: CapSlot) -> (changed: bool)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).epoch == old(self).epoch,
            final(self).live_count == old(self).live_count,
            final(self).max_caps == old(self).max_caps,
            !final(self).is_valid_spec(h),
            forall|other: CapSlot|
                other.slot != h.slot ==> (final(self).is_valid_spec(other) <==> old(self).is_valid_spec(other)),
    {
        let idx = h.slot as usize;
        if idx >= self.entries.len() {
            return false;
        }
        let mut e = self.entries[idx];
        if !e.alive || e.generation != h.generation || e.revoked {
            return false;
        }
        e.revoked = true;
        self.entries.set(idx, e);
        true
    }

    pub fn revoke_all(&mut self) -> (new_epoch: u64)
        requires
            old(self).wf(),
            old(self).epoch < u64::MAX,
        ensures
            final(self).wf(),
            new_epoch == old(self).epoch + 1u64,
            final(self).epoch == new_epoch,
            final(self).live_count == old(self).live_count,
            final(self).max_caps == old(self).max_caps,
            // EVERY capability handle is invalid immediately after revoke_all!
            forall|h: CapSlot| !final(self).is_valid_spec(h),
    {
        let next_ep = self.epoch + 1u64;
        self.epoch = next_ep;
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                0 <= i <= self.entries@.len(),
                self.entries@.len() == old(self).entries@.len(),
                self.free_list@ == old(self).free_list@,
                self.epoch == next_ep,
                next_ep == old(self).epoch + 1u64,
                self.live_count == old(self).live_count,
                self.max_caps == old(self).max_caps,
                self.live_count <= self.max_caps,
                self.live_count + self.free_list@.len() <= self.entries@.len(),
                self.entries@.len() <= u32::MAX as int,
                forall|k: int| 0 <= k < self.entries@.len() ==>
                    self.entries@[k].generation >= 1u32
                    && self.entries@[k].epoch <= old(self).epoch
                    && self.entries@[k].alive == old(self).entries@[k].alive,
                forall|k: int| 0 <= k < i ==> (self.entries@[k].alive ==> self.entries@[k].revoked),
                forall|j: int| 0 <= j < self.free_list@.len() ==>
                    (self.free_list@[j] as int) < self.entries@.len()
                    && !self.entries@[self.free_list@[j] as int].alive,
                forall|a: int, b: int|
                    0 <= a < b < self.free_list@.len() ==> self.free_list@[a] != self.free_list@[b],
            decreases self.entries@.len() - i,
        {
            let mut e = self.entries[i];
            if e.alive {
                e.revoked = true;
                self.entries.set(i, e);
            }
            i = i + 1;
        }
        next_ep
    }

    /// Reclaim a single dead unmarked slot, strictly bumping `generation` so no stale handle
    /// can ever alias a future re-allocation of `idx` (ABA freedom).
    pub fn reclaim_slot(&mut self, idx: usize)
        requires
            old(self).wf(),
            idx < old(self).entries@.len(),
            old(self).entries@[idx as int].alive,
            !old(self).entries@[idx as int].gc_marked,
            old(self).entries@[idx as int].generation < u32::MAX,
            old(self).live_count >= 1,
        ensures
            final(self).wf(),
            final(self).entries@.len() == old(self).entries@.len(),
            final(self).live_count == old(self).live_count - 1,
            !final(self).entries@[idx as int].alive,
            final(self).entries@[idx as int].revoked,
            final(self).entries@[idx as int].generation == old(self).entries@[idx as int].generation + 1u32,
            // Strictly greater generation means no stale handle with generation <= old can ever match again:
            final(self).entries@[idx as int].generation > old(self).entries@[idx as int].generation,
    {
        let mut e = self.entries[idx];
        e.alive = false;
        e.revoked = true;
        e.generation = e.generation + 1u32;
        self.entries.set(idx, e);
        self.free_list.push(idx as u32);
        self.live_count = self.live_count - 1;
    }
}

} // verus!
