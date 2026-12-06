//! Pure, callback-free generational capability table state machine (`CapTableCore`).
//!
//! Decoupled from `Box<dyn FnMut>` and `Vm` so the slot/generation/epoch/revocation/GC-sweep
//! invariants are directly verified by Verus (`formal/verus/cap_table_proofs.rs`) while `CapTable`
//! attaches `Option<CapHandler>` callbacks in lockstep by slot index.
//!
//! @ref LLP 0006.005#3-unforgeable-attenuated-revocable-hostcap--generational-captable — generational CapTable core
//! @ref LLP 0015#6-phased-execution-plan — extracted pure CapTableCore state machine

/// Monotonic revocation epoch bumped by [`CapTableCore::revoke_all`].
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct RevocationEpoch(pub u64);

/// Generational capability handle owned by the Rust host.
/// Never exposed as a raw integer or pointer to guest JavaScript.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct CapSlot {
    pub slot: u32,
    pub generation: u32,
}

/// Default maximum number of GC-live `HostCap` slots permitted per `CapTable`.
///
/// @ref LLP 0013#5-concrete-ibex3-gaps-closed-under-this-rfc — CapTable max_caps ceiling
pub const DEFAULT_MAX_CAPS: usize = 4096;

/// Pure per-slot metadata maintained in lockstep with `CapTable::callbacks`.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct CapMeta {
    pub generation: u32,
    pub epoch: RevocationEpoch,
    pub alive: bool,
    pub revoked: bool,
    pub gc_marked: bool,
}

/// Pure generational slot, revocation, and GC mark-sweep state machine.
#[derive(Clone, Debug)]
pub struct CapTableCore {
    pub(crate) entries: Vec<CapMeta>,
    pub(crate) free_list: Vec<u32>,
    pub(crate) epoch: RevocationEpoch,
    pub(crate) live_count: usize,
    pub(crate) max_caps: usize,
}

impl Default for CapTableCore {
    fn default() -> Self {
        Self::new()
    }
}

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
        ((generation.wrapping_sub(1) % 65_535) + 1) as u16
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
        let ep = self.epoch;
        self.entries
            .iter()
            .filter(|e| e.alive && !e.revoked && e.epoch == ep)
            .count()
    }

    /// Allocate a slot respecting `max_caps`. Returns `(handle, gen_tag, is_new_slot)`.
    pub fn try_alloc_slot(&mut self) -> Option<(CapSlot, u16, bool)> {
        if self.live_count >= self.max_caps
            || (self.free_list.is_empty() && self.entries.len() >= self.max_caps.saturating_mul(4))
        {
            return None;
        }
        Some(self.alloc_slot_unchecked())
    }

    /// Allocate a slot without checking `max_caps` (used by infallible `mint`).
    pub fn alloc_slot_unchecked(&mut self) -> (CapSlot, u16, bool) {
        let ep = self.epoch;
        if let Some(slot) = self.free_list.pop() {
            let e = &mut self.entries[slot as usize];
            debug_assert!(!e.alive);
            e.epoch = ep;
            e.alive = true;
            e.revoked = false;
            e.gc_marked = false;
            self.live_count += 1;
            let handle = CapSlot {
                slot,
                generation: e.generation,
            };
            (handle, Self::gen_tag(e.generation), false)
        } else {
            let slot = self.entries.len() as u32;
            let generation = 1u32;
            self.entries.push(CapMeta {
                generation,
                epoch: ep,
                alive: true,
                revoked: false,
                gc_marked: false,
            });
            self.live_count += 1;
            (CapSlot { slot, generation }, Self::gen_tag(generation), true)
        }
    }

    /// Synchronously revoke `handle`; returns `true` iff it transitioned from active to revoked.
    pub fn revoke(&mut self, handle: CapSlot) -> bool {
        let Some(e) = self.entries.get_mut(handle.slot as usize) else {
            return false;
        };
        if !e.alive || e.generation != handle.generation || e.revoked {
            return false;
        }
        e.revoked = true;
        true
    }

    /// Revoke all live slots and advance the revocation epoch monotonically.
    pub fn revoke_all(&mut self) -> RevocationEpoch {
        self.epoch = RevocationEpoch(self.epoch.0.wrapping_add(1).max(1));
        for e in &mut self.entries {
            if e.alive {
                e.revoked = true;
            }
        }
        self.epoch
    }

    #[inline]
    pub fn is_valid(&self, handle: CapSlot) -> bool {
        self.entries.get(handle.slot as usize).is_some_and(|e| {
            e.alive && !e.revoked && e.generation == handle.generation && e.epoch == self.epoch
        })
    }

    /// Authorize invocation by `(slot, gen_tag)` and return the full `CapSlot` handle if active.
    #[inline]
    pub fn authorize_invoke(&self, slot: u32, gen_tag: u16) -> Option<CapSlot> {
        let ep = self.epoch;
        let e = self.entries.get(slot as usize)?;
        if !e.alive || e.revoked || e.epoch != ep || Self::gen_tag(e.generation) != gen_tag {
            return None;
        }
        Some(CapSlot {
            slot,
            generation: e.generation,
        })
    }

    pub fn begin_gc_mark(&mut self) {
        for e in &mut self.entries {
            e.gc_marked = false;
        }
    }

    #[inline]
    pub fn mark_live(&mut self, slot: u32, gen_tag: u16) {
        if let Some(e) = self.entries.get_mut(slot as usize)
            && e.alive
            && Self::gen_tag(e.generation) == gen_tag
        {
            e.gc_marked = true;
        }
    }

    /// Sweep all unmarked live entries, retiring slots at `generation == 65_535` so 16-bit
    /// `gen_tag` never wraps, and invoking `on_reclaim(idx)` so `CapTable` drops its paired callback.
    pub fn sweep_unmarked_with(&mut self, mut on_reclaim: impl FnMut(usize)) -> usize {
        let mut reclaimed = 0usize;
        for (idx, e) in self.entries.iter_mut().enumerate() {
            if e.alive && !e.gc_marked {
                e.alive = false;
                e.revoked = true;
                if e.generation < 65_535 {
                    e.generation += 1;
                    self.free_list.push(idx as u32);
                } else {
                    e.generation = u32::MAX;
                }
                self.live_count -= 1;
                on_reclaim(idx);
                reclaimed += 1;
            }
        }
        reclaimed
    }

    pub fn clear(&mut self) {
        self.epoch = RevocationEpoch(self.epoch.0.wrapping_add(1).max(1));
        self.free_list.clear();
        for (idx, e) in self.entries.iter_mut().enumerate() {
            if e.alive {
                e.alive = false;
                e.revoked = true;
                e.gc_marked = false;
                if e.generation < 65_535 {
                    e.generation += 1;
                    self.free_list.push(idx as u32);
                } else {
                    e.generation = u32::MAX;
                }
            } else if e.generation <= 65_535 {
                self.free_list.push(idx as u32);
            }
        }
        self.live_count = 0;
    }

    /// Reserve an exact `(slot, generation)` for a `RealmTemplate` prelude capability.
    /// Returns `Ok(new_len)` so `CapTable` can resize `callbacks` to match.
    pub fn bind_prelude_meta(&mut self, handle: CapSlot) -> Result<usize, &'static str> {
        if handle.generation == 0 || handle.generation > 65_535 {
            return Err("bad_gen");
        }
        let idx = handle.slot as usize;
        if idx >= self.max_caps {
            return Err("slot_oob");
        }
        if self.live_count >= self.max_caps {
            return Err("oom");
        }
        if idx < self.entries.len() && self.entries[idx].alive {
            return Err("duplicate");
        }
        if idx >= self.entries.len() {
            let old_len = self.entries.len();
            self.entries.resize(
                idx + 1,
                CapMeta {
                    generation: 1,
                    epoch: self.epoch,
                    alive: false,
                    revoked: true,
                    gc_marked: false,
                },
            );
            for gap in old_len..idx {
                self.free_list.push(gap as u32);
            }
        } else {
            self.free_list.retain(|&s| s != handle.slot);
        }
        let e = &mut self.entries[idx];
        e.generation = handle.generation;
        e.epoch = self.epoch;
        e.alive = true;
        e.revoked = false;
        e.gc_marked = false;
        self.live_count += 1;
        Ok(self.entries.len())
    }
}
