//! Pure, callback-free generational capability table state machine (`CapTableCore`).
//!
//! Single-source types, constants, and transition/authorization functions are shared directly
//! between production `ibex-vm` and the Verus proof suite (`formal/verus/cap_table_proofs.rs`)
//! via `#[path]`, with zero Cargo dependencies and zero `assume`/`external_body`.
//!
//! @ref LLP 0006.005#3-unforgeable-attenuated-revocable-hostcap--generational-captable — generational CapTable core
//! @ref LLP 0015#6-phased-execution-plan — single-source Verus CapTableCore state machine

#![allow(unexpected_cfgs)]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
macro_rules! verus_items {
    ($($tt:tt)*) => { $($tt)* };
}

#[cfg(verus_keep_ghost)]
use vstd::prelude::verus as verus_items;

verus_items! {

/// Monotonic revocation epoch bumped by [`CapTableCore::revoke_all`].
#[derive(Copy, Clone, Eq, PartialEq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Default, Ord, PartialOrd, Hash))]
pub struct RevocationEpoch(pub u64);

/// Generational capability handle owned by the Rust host.
/// Never exposed as a raw integer or pointer to guest JavaScript.
#[derive(Copy, Clone, Eq, PartialEq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Hash))]
pub struct CapSlot {
    pub slot: u32,
    pub generation: u32,
}

/// Default maximum number of GC-live `HostCap` slots permitted per `CapTable`.
///
/// @ref LLP 0013#5-concrete-ibex3-gaps-closed-under-this-rfc — CapTable max_caps ceiling
pub const DEFAULT_MAX_CAPS: usize = 4096;

/// Maximum reusable 16-bit `gen_tag` generation (`65_535`); reclaiming at this generation
/// permanently retires the slot (`generation = u32::MAX`) so 16-bit tags never wrap.
pub const MAX_REUSABLE_GEN: u32 = 65_535;

/// Pure per-slot metadata maintained in lockstep with `CapTable::callbacks`.
#[derive(Copy, Clone, Eq, PartialEq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct CapMeta {
    pub generation: u32,
    pub epoch: RevocationEpoch,
    pub alive: bool,
    pub revoked: bool,
    pub gc_marked: bool,
}

} // verus_items!

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn cap_gen_tag_spec(generation: u32) -> u16 {
    (((generation.wrapping_sub(1u32)) % 65535u32) + 1u32) as u16
}

pub open spec fn cap_is_retired_spec(e: CapMeta) -> bool {
    e.generation == u32::MAX
}

pub open spec fn cap_entry_is_valid_spec(e: CapMeta, handle_gen: u32, cur_epoch: u64) -> bool {
    e.alive && !e.revoked && e.generation == handle_gen && e.epoch.0 == cur_epoch
}

} // verus!

/// Compact non-zero 16-bit generation tag (`1..=65_535`) stored in `NativeFnCell.header.aux`.
#[cfg_attr(verus_keep_ghost, verus_spec(tag =>
    ensures
        tag == cap_gen_tag_spec(generation),
        tag >= 1u16,
        tag <= 65535u16,
))]
#[inline(always)]
pub const fn cap_gen_tag(generation: u32) -> u16 {
    ((generation.wrapping_sub(1) % 65_535) + 1) as u16
}

/// Returns `true` iff a capability slot has been permanently retired (`generation == u32::MAX`).
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == cap_is_retired_spec(e)
))]
#[inline(always)]
pub const fn cap_is_retired(e: CapMeta) -> bool {
    e.generation == u32::MAX
}

/// Monotonically advance revocation epoch (never returning `0`).
#[cfg_attr(verus_keep_ghost, verus_spec(next =>
    ensures
        next >= 1u64,
        epoch < u64::MAX ==> next == epoch + 1u64,
))]
#[inline(always)]
pub const fn cap_next_epoch(epoch: u64) -> u64 {
    let n = epoch.wrapping_add(1);
    if n == 0 { 1 } else { n }
}

/// Capacity gate for `try_alloc_slot`: enforces `max_caps` and the `4 * max_caps` retired-slot ceiling.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures
        ok == !(live_count >= max_caps
            || (free_len == 0 && entries_len >= max_caps.saturating_mul(4))),
))]
#[inline(always)]
pub const fn cap_can_alloc_slot(
    live_count: usize,
    max_caps: usize,
    free_len: usize,
    entries_len: usize,
) -> bool {
    !(live_count >= max_caps || (free_len == 0 && entries_len >= max_caps.saturating_mul(4)))
}

/// Entry validity check for `CapTableCore::is_valid`.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == cap_entry_is_valid_spec(e, handle_gen, cur_epoch)
))]
#[inline(always)]
pub const fn cap_entry_is_valid(e: CapMeta, handle_gen: u32, cur_epoch: u64) -> bool {
    e.alive && !e.revoked && e.generation == handle_gen && e.epoch.0 == cur_epoch
}

/// Authorize invocation by `(slot, gen_tag)` against a single `CapMeta` entry.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(h) =>
                h.slot == slot
                && h.generation == e.generation
                && cap_entry_is_valid_spec(e, h.generation, cur_epoch)
                && cap_gen_tag_spec(h.generation) == gen_tag,
            None =>
                !e.alive || e.revoked || e.epoch.0 != cur_epoch
                || cap_gen_tag_spec(e.generation) != gen_tag,
        }
))]
#[inline(always)]
pub const fn cap_entry_authorize_invoke(
    e: CapMeta,
    slot: u32,
    gen_tag: u16,
    cur_epoch: u64,
) -> Option<CapSlot> {
    if !e.alive || e.revoked || e.epoch.0 != cur_epoch || cap_gen_tag(e.generation) != gen_tag {
        return None;
    }
    Some(CapSlot {
        slot,
        generation: e.generation,
    })
}

/// Construct a freshly activated `CapMeta` with `(generation, cur_epoch)`.
#[cfg_attr(verus_keep_ghost, verus_spec(m =>
    ensures
        m.generation == generation,
        m.epoch.0 == cur_epoch,
        m.alive,
        !m.revoked,
        !m.gc_marked,
))]
#[inline(always)]
pub const fn cap_meta_active(generation: u32, cur_epoch: u64) -> CapMeta {
    CapMeta {
        generation,
        epoch: RevocationEpoch(cur_epoch),
        alive: true,
        revoked: false,
        gc_marked: false,
    }
}

/// Construct a dead reusable gap `CapMeta` (used by `bind_prelude_meta` when extending `entries`).
#[cfg_attr(verus_keep_ghost, verus_spec(m =>
    ensures
        m.generation == 1u32,
        m.epoch.0 == cur_epoch,
        !m.alive,
        m.revoked,
        !m.gc_marked,
))]
#[inline(always)]
pub const fn cap_meta_dead_gap(cur_epoch: u64) -> CapMeta {
    CapMeta {
        generation: 1,
        epoch: RevocationEpoch(cur_epoch),
        alive: false,
        revoked: true,
        gc_marked: false,
    }
}

/// Single-slot revocation transition; returns `(updated_meta, transitioned_from_active)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.0.generation == e.generation,
        res.0.epoch == e.epoch,
        res.0.alive == e.alive,
        res.0.gc_marked == e.gc_marked,
        res.1 == (e.alive && e.generation == handle_gen && !e.revoked),
        res.1 ==> res.0.revoked,
        !res.1 ==> res.0 == e,
        !(res.0.alive && !res.0.revoked && res.0.generation == handle_gen),
))]
#[inline(always)]
pub const fn cap_meta_on_revoke(e: CapMeta, handle_gen: u32) -> (CapMeta, bool) {
    if !e.alive || e.generation != handle_gen || e.revoked {
        return (e, false);
    }
    (
        CapMeta {
            generation: e.generation,
            epoch: e.epoch,
            alive: e.alive,
            revoked: true,
            gc_marked: e.gc_marked,
        },
        true,
    )
}

/// Per-entry transition during `revoke_all`.
#[cfg_attr(verus_keep_ghost, verus_spec(m =>
    ensures
        m.generation == e.generation,
        m.epoch == e.epoch,
        m.alive == e.alive,
        m.gc_marked == e.gc_marked,
        e.alive ==> m.revoked,
        e.revoked ==> m.revoked,
        !e.alive ==> m == e,
))]
#[inline(always)]
pub const fn cap_meta_on_revoke_all(e: CapMeta) -> CapMeta {
    if e.alive {
        CapMeta {
            generation: e.generation,
            epoch: e.epoch,
            alive: e.alive,
            revoked: true,
            gc_marked: e.gc_marked,
        }
    } else {
        e
    }
}

/// Per-entry reclaim transition for an alive slot (used by both GC sweep and `clear`):
/// returns `(updated_meta, push_to_free_list)`.
/// - If `e.generation < MAX_REUSABLE_GEN`: increments `generation` and returns `push_to_free_list = true`.
/// - Otherwise: permanently retires (`generation = u32::MAX`) and returns `push_to_free_list = false`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        e.alive,
        1u32 <= e.generation <= MAX_REUSABLE_GEN,
    ensures
        !res.0.alive,
        res.0.revoked,
        !res.0.gc_marked,
        res.0.epoch == e.epoch,
        res.0.generation > e.generation,
        (e.generation < MAX_REUSABLE_GEN) ==> (
            res.1
            && res.0.generation == e.generation + 1u32
            && 1u32 <= res.0.generation <= MAX_REUSABLE_GEN
            && !cap_is_retired_spec(res.0)
        ),
        (e.generation == MAX_REUSABLE_GEN) ==> (
            !res.1
            && cap_is_retired_spec(res.0)
        ),
))]
#[inline(always)]
pub const fn cap_meta_on_reclaim(e: CapMeta) -> (CapMeta, bool) {
    if e.generation < MAX_REUSABLE_GEN {
        (
            CapMeta {
                generation: e.generation + 1,
                epoch: e.epoch,
                alive: false,
                revoked: true,
                gc_marked: false,
            },
            true,
        )
    } else {
        (
            CapMeta {
                generation: u32::MAX,
                epoch: e.epoch,
                alive: false,
                revoked: true,
                gc_marked: false,
            },
            false,
        )
    }
}

/// Validation gate for `bind_prelude_meta`:
/// `0 = ok`, `1 = bad_gen`, `2 = slot_oob`, `3 = oom`, `4 = duplicate`.
#[cfg_attr(verus_keep_ghost, verus_spec(code =>
    ensures
        (code == 0u8) <==> (
            1u32 <= handle_gen <= MAX_REUSABLE_GEN
            && (slot as usize) < max_caps
            && live_count < max_caps
            && !already_alive
        ),
        (code == 1u8) ==> (handle_gen == 0u32 || handle_gen > MAX_REUSABLE_GEN),
        (code == 2u8) ==> ((slot as usize) >= max_caps),
        (code == 3u8) ==> (live_count >= max_caps),
        (code == 4u8) ==> already_alive,
))]
#[inline(always)]
pub const fn cap_bind_prelude_validate(
    handle_gen: u32,
    slot: u32,
    live_count: usize,
    max_caps: usize,
    already_alive: bool,
) -> u8 {
    if handle_gen == 0 || handle_gen > MAX_REUSABLE_GEN {
        return 1;
    }
    if (slot as usize) >= max_caps {
        return 2;
    }
    if live_count >= max_caps {
        return 3;
    }
    if already_alive {
        return 4;
    }
    0
}

/// Pure generational slot, revocation, and GC mark-sweep state machine.
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug)]
pub struct CapTableCore {
    pub(crate) entries: Vec<CapMeta>,
    pub(crate) free_list: Vec<u32>,
    pub(crate) epoch: RevocationEpoch,
    pub(crate) live_count: usize,
    pub(crate) max_caps: usize,
}

#[cfg(not(verus_keep_ghost))]
impl Default for CapTableCore {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(not(verus_keep_ghost))]
impl CapTableCore {
    pub fn new() -> Self {
        Self {
            entries: Vec::new(),
            free_list: Vec::new(),
            epoch: RevocationEpoch(1),
            live_count: 0,
            max_caps: DEFAULT_MAX_CAPS,
        }
    }

    #[inline]
    pub const fn gen_tag(generation: u32) -> u16 {
        cap_gen_tag(generation)
    }

    #[inline]
    pub fn max_caps(&self) -> usize {
        self.max_caps
    }

    #[inline]
    pub fn set_max_caps(&mut self, max_caps: usize) {
        self.max_caps = max_caps;
    }

    #[inline]
    pub fn epoch(&self) -> RevocationEpoch {
        self.epoch
    }

    #[inline]
    pub fn live_count(&self) -> usize {
        self.live_count
    }

    pub fn active_count(&self) -> usize {
        let ep = self.epoch.0;
        self.entries
            .iter()
            .filter(|e| e.alive && !e.revoked && e.epoch.0 == ep)
            .count()
    }

    /// Allocate a slot respecting `max_caps`. Returns `(handle, gen_tag, is_new_slot)`.
    pub fn try_alloc_slot(&mut self) -> Option<(CapSlot, u16, bool)> {
        if !cap_can_alloc_slot(
            self.live_count,
            self.max_caps,
            self.free_list.len(),
            self.entries.len(),
        ) {
            return None;
        }
        Some(self.alloc_slot_unchecked())
    }

    /// Allocate a slot without checking `max_caps` (used by infallible `mint`).
    pub fn alloc_slot_unchecked(&mut self) -> (CapSlot, u16, bool) {
        let ep = self.epoch.0;
        if let Some(slot) = self.free_list.pop() {
            let prev = self.entries[slot as usize];
            debug_assert!(!prev.alive);
            let generation = prev.generation;
            self.entries[slot as usize] = cap_meta_active(generation, ep);
            self.live_count += 1;
            let handle = CapSlot { slot, generation };
            (handle, Self::gen_tag(generation), false)
        } else {
            let slot = self.entries.len() as u32;
            let generation = 1u32;
            self.entries.push(cap_meta_active(generation, ep));
            self.live_count += 1;
            (CapSlot { slot, generation }, Self::gen_tag(generation), true)
        }
    }

    /// Synchronously revoke `handle`; returns `true` iff it transitioned from active to revoked.
    pub fn revoke(&mut self, handle: CapSlot) -> bool {
        let Some(e) = self.entries.get_mut(handle.slot as usize) else {
            return false;
        };
        let (updated, changed) = cap_meta_on_revoke(*e, handle.generation);
        *e = updated;
        changed
    }

    /// Revoke all live slots and advance the revocation epoch monotonically.
    pub fn revoke_all(&mut self) -> RevocationEpoch {
        self.epoch = RevocationEpoch(cap_next_epoch(self.epoch.0));
        for e in &mut self.entries {
            *e = cap_meta_on_revoke_all(*e);
        }
        self.epoch
    }

    #[inline]
    pub fn is_valid(&self, handle: CapSlot) -> bool {
        self.entries
            .get(handle.slot as usize)
            .is_some_and(|e| cap_entry_is_valid(*e, handle.generation, self.epoch.0))
    }

    /// Authorize invocation by `(slot, gen_tag)` and return the full `CapSlot` handle if active.
    #[inline]
    pub fn authorize_invoke(&self, slot: u32, gen_tag: u16) -> Option<CapSlot> {
        let e = *self.entries.get(slot as usize)?;
        cap_entry_authorize_invoke(e, slot, gen_tag, self.epoch.0)
    }

    pub fn begin_gc_mark(&mut self) {
        for e in &mut self.entries {
            e.gc_marked = false;
        }
    }

    #[inline]
    pub fn mark_live(&mut self, slot: u32, gen_tag: u16) {
        let Some(e) = self.entries.get_mut(slot as usize) else {
            return;
        };
        if e.alive && Self::gen_tag(e.generation) == gen_tag {
            e.gc_marked = true;
        }
    }

    /// Sweep all unmarked live entries, retiring slots at `generation == 65_535` so 16-bit
    /// `gen_tag` never wraps, and invoking `on_reclaim(idx)` so `CapTable` drops its paired callback.
    pub fn sweep_unmarked_with(&mut self, mut on_reclaim: impl FnMut(usize)) -> usize {
        let mut reclaimed = 0usize;
        for (idx, e) in self.entries.iter_mut().enumerate() {
            if e.alive && !e.gc_marked {
                let (updated, push_free) = cap_meta_on_reclaim(*e);
                *e = updated;
                if push_free {
                    self.free_list.push(idx as u32);
                }
                self.live_count -= 1;
                on_reclaim(idx);
                reclaimed += 1;
            }
        }
        reclaimed
    }

    pub fn clear(&mut self) {
        self.epoch = RevocationEpoch(cap_next_epoch(self.epoch.0));
        self.free_list.clear();
        for (idx, e) in self.entries.iter_mut().enumerate() {
            if e.alive {
                let (updated, push_free) = cap_meta_on_reclaim(*e);
                *e = updated;
                if push_free {
                    self.free_list.push(idx as u32);
                }
            } else if !cap_is_retired(*e) {
                self.free_list.push(idx as u32);
            }
        }
        self.live_count = 0;
    }

    /// Reserve an exact `(slot, generation)` for a `RealmTemplate` prelude capability.
    /// Returns `Ok(new_len)` so `CapTable` can resize `callbacks` to match.
    pub fn bind_prelude_meta(&mut self, handle: CapSlot) -> Result<usize, &'static str> {
        let idx = handle.slot as usize;
        let already_alive = idx < self.entries.len() && self.entries[idx].alive;
        match cap_bind_prelude_validate(
            handle.generation,
            handle.slot,
            self.live_count,
            self.max_caps,
            already_alive,
        ) {
            0 => {}
            1 => return Err("bad_gen"),
            2 => return Err("slot_oob"),
            3 => return Err("oom"),
            _ => return Err("duplicate"),
        }
        if idx >= self.entries.len() {
            let old_len = self.entries.len();
            self.entries
                .resize(idx + 1, cap_meta_dead_gap(self.epoch.0));
            for gap in old_len..idx {
                self.free_list.push(gap as u32);
            }
        } else {
            self.free_list.retain(|&s| s != handle.slot);
        }
        self.entries[idx] = cap_meta_active(handle.generation, self.epoch.0);
        self.live_count += 1;
        Ok(self.entries.len())
    }
}
