//! Verus verification of the extracted pure `CapTableCore` generational capability state machine
//! (`crates/ibex-vm/src/cap_table_core.rs`).
//!
//! Proves:
//! 1. **Table well-formedness invariant (`wf`):** `live_count <= max_caps`, exact 3-way slot
//!    partition (`live_count + free_list.len() + count_retired == entries.len()`), every active
//!    and reusable slot has `1 <= generation <= 65_535`, retired slots have `generation == u32::MAX`
//!    with `!alive && revoked` and never appear in `free_list`, `epoch >= 1`, and `free_list`
//!    entries are unique.
//! 2. **16-bit `gen_tag` non-wraparound & injectivity:** `gen_tag(g)` is strictly in `1..=65_535`
//!    and injective across `[1, 65_535]`; because `reclaim_slot` and `clear` permanently retire
//!    slots at `generation == 65_535`, a 16-bit `gen_tag` stored in `NativeFnCell.header.aux`
//!    can NEVER wrap or collide with a prior generation of the same slot.
//! 3. **Revocation permanence & invocation soundness:** after `revoke(h)` or `revoke_all()`,
//!    `is_valid(h)` is `false`; `authorize_invoke(slot, tag)` succeeds iff the slot is live,
//!    unrevoked, in the current epoch, and matches `gen_tag(generation)` (never accepting retired
//!    slots).
//! 4. **ABA / stale-handle freedom across GC reclaim & `RealmTemplate` reset (`clear`):** both
//!    `reclaim_slot` and `clear` strictly advance `generation` on every previously alive slot
//!    (or retire at `65_535`), and `clear` monotonically bumps `epoch` and invalidates every handle.
//! 5. **Bounded `try_alloc_slot` & safe `bind_prelude_meta`:** enforces `max_caps` and the
//!    `4 * max_caps` retired-slot ceiling, rejects out-of-range prelude generations / OOB slots /
//!    duplicate live bindings without corrupting `wf`, and preserves exact table invariants.
//!
//! @ref LLP 0015#6-phased-execution-plan — Verus CapTableCore proof

use vstd::prelude::*;

verus! {

pub const MAX_REUSABLE_GEN: u32 = 65_535u32;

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

pub open spec fn is_retired(e: CapMeta) -> bool {
    e.generation == u32::MAX
}

pub open spec fn count_retired_prefix(entries: Seq<CapMeta>, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0nat
    } else {
        count_retired_prefix(entries, n - 1)
            + if is_retired(entries[n - 1]) { 1nat } else { 0nat }
    }
}

pub open spec fn count_retired(entries: Seq<CapMeta>) -> nat {
    count_retired_prefix(entries, entries.len() as int)
}

proof fn lemma_count_retired_update(
    s: Seq<CapMeta>,
    idx: int,
    new_e: CapMeta,
    n: int,
)
    requires
        0 <= idx < s.len(),
        0 <= n <= s.len(),
    ensures
        n <= idx ==> count_retired_prefix(s.update(idx, new_e), n) == count_retired_prefix(s, n),
        n > idx ==> (
            count_retired_prefix(s.update(idx, new_e), n)
                + (if is_retired(s[idx]) { 1nat } else { 0nat })
            == count_retired_prefix(s, n)
                + (if is_retired(new_e) { 1nat } else { 0nat })
        ),
    decreases n,
{
    if n > 0 {
        lemma_count_retired_update(s, idx, new_e, n - 1);
    }
}

proof fn lemma_count_retired_push(s: Seq<CapMeta>, e: CapMeta, n: int)
    requires
        0 <= n <= s.len(),
    ensures
        count_retired_prefix(s.push(e), n) == count_retired_prefix(s, n),
    decreases n,
{
    if n > 0 {
        lemma_count_retired_push(s, e, n - 1);
    }
}

proof fn lemma_count_retired_same_status(s1: Seq<CapMeta>, s2: Seq<CapMeta>, n: int)
    requires
        0 <= n <= s1.len(),
        s1.len() == s2.len(),
        forall|k: int| 0 <= k < n ==> (is_retired(s1[k]) <==> is_retired(s2[k])),
    ensures
        count_retired_prefix(s1, n) == count_retired_prefix(s2, n),
    decreases n,
{
    if n > 0 {
        lemma_count_retired_same_status(s1, s2, n - 1);
    }
}

proof fn lemma_count_retired_bound(s: Seq<CapMeta>, n: int)
    requires
        0 <= n <= s.len(),
    ensures
        count_retired_prefix(s, n) <= n as nat,
    decreases n,
{
    if n > 0 {
        lemma_count_retired_bound(s, n - 1);
    }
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

    /// On the active/reusable generation domain `1..=65_535`, `gen_tag` is the exact identity
    /// (`gen_tag(g) as u32 == g`) and strictly injective — proving 16-bit tag collisions are
    /// impossible before slot retirement.
    pub proof fn lemma_gen_tag_injective_on_active_range(g1: u32, g2: u32)
        requires
            1u32 <= g1 <= MAX_REUSABLE_GEN,
            1u32 <= g2 <= MAX_REUSABLE_GEN,
        ensures
            Self::gen_tag_spec(g1) as u32 == g1,
            Self::gen_tag_spec(g2) as u32 == g2,
            Self::gen_tag_spec(g1) == Self::gen_tag_spec(g2) ==> g1 == g2,
    {
    }

    pub open spec fn wf(self) -> bool {
        self.epoch >= 1u64
        && self.live_count <= self.max_caps
        && self.live_count + self.free_list@.len() + count_retired(self.entries@)
            == self.entries@.len()
        && self.entries@.len() <= u32::MAX as int
        && (forall|i: int| 0 <= i < self.entries@.len() ==> {
            let e = #[trigger] self.entries@[i];
            e.epoch <= self.epoch
            && (if is_retired(e) {
                !e.alive && e.revoked
            } else {
                1u32 <= e.generation <= MAX_REUSABLE_GEN
            })
            && (!e.alive && !is_retired(e) ==> exists|j: int|
                0 <= j < self.free_list@.len() && #[trigger] self.free_list@[j] as int == i)
        })
        && (forall|j: int| 0 <= j < self.free_list@.len() ==> {
            let idx = #[trigger] self.free_list@[j] as int;
            0 <= idx < self.entries@.len()
            && !self.entries@[idx].alive
            && 1u32 <= self.entries@[idx].generation <= MAX_REUSABLE_GEN
        })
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

    /// Authorize an invocation by `(slot, gen_tag)` from a frozen `NativeFnCell`.
    /// Proves that retired slots can NEVER be authorized and that authorization uniquely identifies
    /// the exact full 32-bit `CapSlot` generation.
    pub fn authorize_invoke(&self, slot: u32, gen_tag: u16) -> (res: Option<CapSlot>)
        requires
            self.wf(),
        ensures
            match res {
                Some(h) =>
                    h.slot == slot
                    && self.is_valid_spec(h)
                    && 1u32 <= h.generation <= MAX_REUSABLE_GEN
                    && Self::gen_tag_spec(h.generation) == gen_tag
                    && !is_retired(self.entries@[slot as int]),
                None =>
                    forall|h: CapSlot|
                        h.slot == slot && Self::gen_tag_spec(h.generation) == gen_tag
                            ==> !self.is_valid_spec(h),
            }
    {
        let idx = slot as usize;
        if idx >= self.entries.len() {
            return None;
        }
        let e = self.entries[idx];
        if !e.alive || e.revoked || e.epoch != self.epoch || Self::gen_tag(e.generation) != gen_tag
        {
            return None;
        }
        Some(CapSlot {
            slot,
            generation: e.generation,
        })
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
                    && 1u32 <= h.generation <= MAX_REUSABLE_GEN
                    && tag == Self::gen_tag_spec(h.generation)
                    && tag >= 1u16
                    && (forall|other: CapSlot|
                        other.slot != h.slot ==> (final(self).is_valid_spec(other) <==> old(self).is_valid_spec(other))),
                None =>
                    (old(self).live_count >= old(self).max_caps
                        || (old(self).free_list@.len() == 0
                            && old(self).entries@.len() >= old(self).max_caps.saturating_mul(4)))
                    && final(self).entries@ == old(self).entries@
                    && final(self).free_list@ == old(self).free_list@
                    && final(self).live_count == old(self).live_count,
            }
    {
        if self.live_count >= self.max_caps
            || (self.free_list.is_empty() && self.entries.len() >= self.max_caps.saturating_mul(4))
        {
            return None;
        }
        let ep = self.epoch;
        if let Some(slot) = self.free_list.pop() {
            let idx = slot as usize;
            let old_entries = Ghost(self.entries@);
            let gen = self.entries[idx].generation;
            let new_e = CapMeta {
                generation: gen,
                epoch: ep,
                alive: true,
                revoked: false,
                gc_marked: false,
            };
            self.entries.set(idx, new_e);
            self.live_count = self.live_count + 1;
            proof {
                lemma_count_retired_update(
                    old_entries@,
                    idx as int,
                    new_e,
                    old_entries@.len() as int,
                );
                assert forall|i: int|
                    0 <= i < self.entries@.len() && !self.entries@[i].alive && !is_retired(self.entries@[i])
                    implies exists|j: int| 0 <= j < self.free_list@.len() && #[trigger] self.free_list@[j] as int == i
                by {
                    assert(i != idx as int);
                    assert(old(self).entries@[i] == self.entries@[i]);
                    let j = choose|j: int|
                        0 <= j < old(self).free_list@.len() && old(self).free_list@[j] as int == i;
                    assert(j != old(self).free_list@.len() - 1);
                    assert(self.free_list@[j] == old(self).free_list@[j]);
                };
            }
            let h = CapSlot { slot, generation: gen };
            Some((h, Self::gen_tag(gen)))
        } else {
            let slot = self.entries.len() as u32;
            let gen = 1u32;
            let old_entries = Ghost(self.entries@);
            let new_e = CapMeta {
                generation: gen,
                epoch: ep,
                alive: true,
                revoked: false,
                gc_marked: false,
            };
            self.entries.push(new_e);
            self.live_count = self.live_count + 1;
            proof {
                lemma_count_retired_push(old_entries@, new_e, old_entries@.len() as int);
            }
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
        let old_entries = Ghost(self.entries@);
        let mut e = self.entries[idx];
        if !e.alive || e.generation != h.generation || e.revoked {
            return false;
        }
        e.revoked = true;
        self.entries.set(idx, e);
        proof {
            lemma_count_retired_update(old_entries@, idx as int, e, old_entries@.len() as int);
            assert forall|i: int|
                0 <= i < self.entries@.len() && !self.entries@[i].alive && !is_retired(self.entries@[i])
                implies exists|j: int| 0 <= j < self.free_list@.len() && #[trigger] self.free_list@[j] as int == i
            by {
                assert(i != idx as int);
                assert(old(self).entries@[i] == self.entries@[i]);
                let j = choose|j: int|
                    0 <= j < old(self).free_list@.len() && old(self).free_list@[j] as int == i;
                assert(self.free_list@[j] as int == i);
            };
        }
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
                self.entries@.len() <= u32::MAX as int,
                old(self).wf(),
                forall|k: int| 0 <= k < self.entries@.len() ==> {
                    let e = #[trigger] self.entries@[k];
                    let oe = old(self).entries@[k];
                    e.generation == oe.generation
                    && e.epoch == oe.epoch
                    && e.alive == oe.alive
                    && (oe.revoked ==> e.revoked)
                },
                forall|k: int| 0 <= k < i ==> (self.entries@[k].alive ==> self.entries@[k].revoked),
            decreases self.entries@.len() - i,
        {
            let mut e = self.entries[i];
            if e.alive {
                e.revoked = true;
                self.entries.set(i, e);
            }
            i = i + 1;
        }
        proof {
            lemma_count_retired_same_status(
                old(self).entries@,
                self.entries@,
                self.entries@.len() as int,
            );
        }
        next_ep
    }

    /// Reclaim a single dead unmarked slot.
    /// - If `generation < 65_535`, increments `generation` by 1 and pushes `idx` onto `free_list`.
    /// - If `generation == 65_535`, permanently retires the slot (`generation = u32::MAX`) without
    ///   returning it to `free_list`, guaranteeing 16-bit `gen_tag` NEVER wraps.
    pub fn reclaim_slot(&mut self, idx: usize)
        requires
            old(self).wf(),
            idx < old(self).entries@.len(),
            old(self).entries@[idx as int].alive,
            !old(self).entries@[idx as int].gc_marked,
            old(self).live_count >= 1,
        ensures
            final(self).wf(),
            final(self).entries@.len() == old(self).entries@.len(),
            final(self).live_count == old(self).live_count - 1,
            !final(self).entries@[idx as int].alive,
            final(self).entries@[idx as int].revoked,
            final(self).entries@[idx as int].generation > old(self).entries@[idx as int].generation,
            old(self).entries@[idx as int].generation < MAX_REUSABLE_GEN ==> (
                final(self).entries@[idx as int].generation == old(self).entries@[idx as int].generation + 1u32
                && !is_retired(final(self).entries@[idx as int])
            ),
            old(self).entries@[idx as int].generation == MAX_REUSABLE_GEN ==> (
                is_retired(final(self).entries@[idx as int])
                && forall|j: int| 0 <= j < final(self).free_list@.len() ==> final(self).free_list@[j] as int != idx as int
            ),
    {
        let old_entries = Ghost(self.entries@);
        let mut e = self.entries[idx];
        e.alive = false;
        e.revoked = true;
        if e.generation < MAX_REUSABLE_GEN {
            e.generation = e.generation + 1u32;
            self.entries.set(idx, e);
            self.free_list.push(idx as u32);
            self.live_count = self.live_count - 1;
            proof {
                lemma_count_retired_update(
                    old_entries@,
                    idx as int,
                    e,
                    old_entries@.len() as int,
                );
                assert forall|i: int|
                    0 <= i < self.entries@.len() && !self.entries@[i].alive && !is_retired(self.entries@[i])
                    implies exists|j: int| 0 <= j < self.free_list@.len() && self.free_list@[j] as int == i
                by {
                    if i == idx as int {
                        let j = (self.free_list@.len() - 1) as int;
                        assert(self.free_list@[j] as int == i);
                    } else {
                        let j = choose|j: int|
                            0 <= j < old(self).free_list@.len() && old(self).free_list@[j] as int == i;
                        assert(self.free_list@[j] as int == i);
                    }
                };
            }
        } else {
            e.generation = u32::MAX;
            self.entries.set(idx, e);
            self.live_count = self.live_count - 1;
            proof {
                lemma_count_retired_update(
                    old_entries@,
                    idx as int,
                    e,
                    old_entries@.len() as int,
                );
                assert forall|i: int|
                    0 <= i < self.entries@.len() && !self.entries@[i].alive && !is_retired(self.entries@[i])
                    implies exists|j: int| 0 <= j < self.free_list@.len() && self.free_list@[j] as int == i
                by {
                    assert(i != idx as int);
                    let j = choose|j: int|
                        0 <= j < old(self).free_list@.len() && old(self).free_list@[j] as int == i;
                    assert(self.free_list@[j] as int == i);
                };
            }
        }
    }

    /// Clear all active entries on `RealmTemplate` reset: monotonically bump `epoch`, invalidate
    /// every prior handle, strictly advance `generation` (or retire at `65_535`) on every
    /// previously alive slot, and rebuild `free_list` cleanly.
    pub fn clear(&mut self) -> (new_epoch: u64)
        requires
            old(self).wf(),
            old(self).epoch < u64::MAX,
        ensures
            final(self).wf(),
            new_epoch == old(self).epoch + 1u64,
            final(self).epoch == new_epoch,
            final(self).live_count == 0,
            final(self).max_caps == old(self).max_caps,
            final(self).entries@.len() == old(self).entries@.len(),
            forall|h: CapSlot| !final(self).is_valid_spec(h),
            forall|i: int| 0 <= i < old(self).entries@.len() && old(self).entries@[i].alive ==>
                final(self).entries@[i].generation > old(self).entries@[i].generation,
    {
        let next_ep = self.epoch + 1u64;
        self.epoch = next_ep;
        self.free_list.clear();
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                0 <= i <= self.entries@.len(),
                self.entries@.len() == old(self).entries@.len(),
                self.entries@.len() <= u32::MAX as int,
                self.epoch == next_ep,
                next_ep == old(self).epoch + 1u64,
                self.max_caps == old(self).max_caps,
                old(self).wf(),
                self.free_list@.len() + count_retired_prefix(self.entries@, i as int) == i as nat,
                forall|k: int| i <= k < self.entries@.len() ==> self.entries@[k] == old(self).entries@[k],
                forall|k: int| 0 <= k < i ==> {
                    let e = #[trigger] self.entries@[k];
                    let oe = old(self).entries@[k];
                    !e.alive
                    && e.epoch <= self.epoch
                    && (oe.alive ==> e.generation > oe.generation)
                    && (if is_retired(e) {
                        e.revoked
                    } else {
                        1u32 <= e.generation <= MAX_REUSABLE_GEN
                    })
                    && (!is_retired(e) ==> exists|j: int|
                        0 <= j < self.free_list@.len() && #[trigger] self.free_list@[j] as int == k)
                },
                forall|j: int| 0 <= j < self.free_list@.len() ==> {
                    let idx = #[trigger] self.free_list@[j] as int;
                    0 <= idx < i as int
                    && !self.entries@[idx].alive
                    && 1u32 <= self.entries@[idx].generation <= MAX_REUSABLE_GEN
                },
                forall|a: int, b: int|
                    0 <= a < b < self.free_list@.len() ==> self.free_list@[a] != self.free_list@[b],
            decreases self.entries@.len() - i,
        {
            let prev_entries = Ghost(self.entries@);
            let prev_free = Ghost(self.free_list@);
            let mut e = self.entries[i];
            if e.alive {
                e.alive = false;
                e.revoked = true;
                e.gc_marked = false;
                if e.generation < MAX_REUSABLE_GEN {
                    e.generation = e.generation + 1u32;
                    self.entries.set(i, e);
                    self.free_list.push(i as u32);
                } else {
                    e.generation = u32::MAX;
                    self.entries.set(i, e);
                }
            } else if e.generation <= MAX_REUSABLE_GEN {
                self.free_list.push(i as u32);
            }
            proof {
                lemma_count_retired_update(
                    prev_entries@,
                    i as int,
                    self.entries@[i as int],
                    i as int,
                );
                assert(count_retired_prefix(self.entries@, (i + 1) as int)
                    == count_retired_prefix(self.entries@, i as int)
                        + if is_retired(self.entries@[i as int]) { 1nat } else { 0nat });
                assert forall|k: int|
                    0 <= k < (i + 1) as int && !is_retired(self.entries@[k])
                    implies exists|j: int| 0 <= j < self.free_list@.len() && #[trigger] self.free_list@[j] as int == k
                by {
                    if k == i as int {
                        let j = (self.free_list@.len() - 1) as int;
                        assert(self.free_list@[j] as int == k);
                    } else {
                        assert(prev_entries@[k] == self.entries@[k]);
                        let j = choose|j: int|
                            0 <= j < prev_free@.len() && prev_free@[j] as int == k;
                        assert(self.free_list@[j] == prev_free@[j]);
                    }
                };
            }
            i = i + 1;
        }
        self.live_count = 0;
        next_ep
    }

    fn bind_prelude_extend(&mut self, handle: CapSlot) -> (new_len: usize)
        requires
            old(self).wf(),
            old(self).max_caps <= u32::MAX as usize,
            1u32 <= handle.generation <= MAX_REUSABLE_GEN,
            (handle.slot as usize) < old(self).max_caps,
            old(self).live_count < old(self).max_caps,
            (handle.slot as usize) >= old(self).entries@.len(),
        ensures
            final(self).wf(),
            final(self).epoch == old(self).epoch,
            final(self).max_caps == old(self).max_caps,
            new_len == final(self).entries@.len(),
            final(self).live_count == old(self).live_count + 1,
            final(self).is_valid_spec(handle),
            forall|other: CapSlot|
                other.slot != handle.slot ==> (final(self).is_valid_spec(other) <==> old(self).is_valid_spec(other)),
    {
        let idx = handle.slot as usize;
        let ep = self.epoch;
        while self.entries.len() < idx
            invariant
                self.wf(),
                self.epoch == ep,
                self.max_caps == old(self).max_caps,
                self.live_count == old(self).live_count,
                self.entries@.len() <= idx,
                idx < self.max_caps,
                self.max_caps <= u32::MAX as usize,
                self.entries@.len() >= old(self).entries@.len(),
                forall|k: int| 0 <= k < old(self).entries@.len() ==> self.entries@[k] == old(self).entries@[k],
                forall|k: int| old(self).entries@.len() <= k < self.entries@.len() ==> !self.entries@[k].alive,
            decreases idx - self.entries@.len(),
        {
            let gap = self.entries.len() as u32;
            let prev_entries = Ghost(self.entries@);
            let prev_free = Ghost(self.free_list@);
            let dead = CapMeta {
                generation: 1u32,
                epoch: ep,
                alive: false,
                revoked: true,
                gc_marked: false,
            };
            self.entries.push(dead);
            self.free_list.push(gap);
            proof {
                lemma_count_retired_push(prev_entries@, dead, prev_entries@.len() as int);
                assert forall|i: int|
                    0 <= i < self.entries@.len() && !self.entries@[i].alive && !is_retired(self.entries@[i])
                    implies exists|j: int| 0 <= j < self.free_list@.len() && #[trigger] self.free_list@[j] as int == i
                by {
                    if i == gap as int {
                        let j = (self.free_list@.len() - 1) as int;
                        assert(self.free_list@[j] as int == i);
                    } else {
                        assert(prev_entries@[i] == self.entries@[i]);
                        let j = choose|j: int|
                            0 <= j < prev_free@.len() && prev_free@[j] as int == i;
                        assert(self.free_list@[j] == prev_free@[j]);
                    }
                };
            }
        }
        let prev_entries = Ghost(self.entries@);
        let prev_free = Ghost(self.free_list@);
        let live = CapMeta {
            generation: handle.generation,
            epoch: ep,
            alive: true,
            revoked: false,
            gc_marked: false,
        };
        self.entries.push(live);
        self.live_count = self.live_count + 1;
        proof {
            lemma_count_retired_push(prev_entries@, live, prev_entries@.len() as int);
            assert forall|i: int|
                0 <= i < self.entries@.len() && !self.entries@[i].alive && !is_retired(self.entries@[i])
                implies exists|j: int| 0 <= j < self.free_list@.len() && #[trigger] self.free_list@[j] as int == i
            by {
                assert(i < prev_entries@.len());
                assert(prev_entries@[i] == self.entries@[i]);
                let j = choose|j: int|
                    0 <= j < prev_free@.len() && prev_free@[j] as int == i;
                assert(self.free_list@[j] == prev_free@[j]);
            };
        }
        self.entries.len()
    }

    fn remove_from_free_list(free_list: &Vec<u32>, target: u32) -> (res: (Vec<u32>, bool))
        requires
            forall|a: int, b: int|
                0 <= a < b < free_list@.len() ==> free_list@[a] != free_list@[b],
        ensures
            res.1 <==> free_list@.contains(target),
            res.0@.len() + (if res.1 { 1nat } else { 0nat }) == free_list@.len(),
            forall|p: int| 0 <= p < res.0@.len() ==>
                (#[trigger] res.0@[p] != target && free_list@.contains(res.0@[p])),
            forall|m: int| 0 <= m < free_list@.len() && #[trigger] free_list@[m] != target ==>
                res.0@.contains(free_list@[m]),
            forall|a: int, b: int|
                0 <= a < b < res.0@.len() ==> res.0@[a] != res.0@[b],
    {
        let mut new_free: Vec<u32> = Vec::new();
        let mut removed: bool = false;
        let mut j: usize = 0;
        while j < free_list.len()
            invariant
                0 <= j <= free_list@.len(),
                forall|a: int, b: int|
                    0 <= a < b < free_list@.len() ==> free_list@[a] != free_list@[b],
                removed <==> free_list@.subrange(0, j as int).contains(target),
                new_free@.len() + (if removed { 1nat } else { 0nat }) == j as nat,
                forall|p: int| 0 <= p < new_free@.len() ==>
                    (#[trigger] new_free@[p] != target && free_list@.subrange(0, j as int).contains(new_free@[p])),
                forall|m: int| 0 <= m < j && #[trigger] free_list@[m] != target ==>
                    new_free@.contains(free_list@[m]),
                forall|a: int, b: int|
                    0 <= a < b < new_free@.len() ==> new_free@[a] != new_free@[b],
            decreases free_list@.len() - j,
        {
            let prev_new_free = Ghost(new_free@);
            let s = free_list[j];
            if s == target {
                proof {
                    if removed {
                        let m0 = choose|m: int| 0 <= m < j && #[trigger] free_list@.subrange(0, j as int)[m] == target;
                        assert(free_list@[m0] == free_list@[j as int]);
                        assert(false);
                    }
                    assert(free_list@.subrange(0, (j + 1) as int)[j as int] == target);
                    assert forall|p: int|
                        0 <= p < new_free@.len()
                        implies (
                            #[trigger] new_free@[p] != target
                            && free_list@.subrange(0, (j + 1) as int).contains(new_free@[p])
                        )
                    by {
                        let m = choose|m: int|
                            0 <= m < j && #[trigger] free_list@.subrange(0, j as int)[m] == new_free@[p];
                        assert(free_list@.subrange(0, (j + 1) as int)[m] == new_free@[p]);
                    };
                }
                removed = true;
            } else {
                new_free.push(s);
                proof {
                    if removed {
                        let m0 = choose|m: int| 0 <= m < j && #[trigger] free_list@.subrange(0, j as int)[m] == target;
                        assert(free_list@.subrange(0, (j + 1) as int)[m0] == target);
                    } else if free_list@.subrange(0, (j + 1) as int).contains(target) {
                        let m0 = choose|m: int|
                            0 <= m < (j + 1) as int && #[trigger] free_list@.subrange(0, (j + 1) as int)[m] == target;
                        assert(m0 < j as int);
                        assert(free_list@.subrange(0, j as int)[m0] == target);
                        assert(false);
                    }
                    assert forall|a: int, b: int|
                        0 <= a < b < new_free@.len()
                        implies new_free@[a] != new_free@[b]
                    by {
                        if b == prev_new_free@.len() {
                            let ma = choose|m: int|
                                0 <= m < j && #[trigger] free_list@.subrange(0, j as int)[m] == prev_new_free@[a];
                            assert(free_list@[ma] != free_list@[j as int]);
                        }
                    };
                    assert forall|p: int|
                        0 <= p < new_free@.len()
                        implies (
                            #[trigger] new_free@[p] != target
                            && free_list@.subrange(0, (j + 1) as int).contains(new_free@[p])
                        )
                    by {
                        if p == prev_new_free@.len() {
                            assert(free_list@.subrange(0, (j + 1) as int)[j as int] == new_free@[p]);
                        } else {
                            let m = choose|m: int|
                                0 <= m < j && #[trigger] free_list@.subrange(0, j as int)[m] == prev_new_free@[p];
                            assert(free_list@.subrange(0, (j + 1) as int)[m] == new_free@[p]);
                        }
                    };
                    assert forall|m: int|
                        0 <= m < (j + 1) as int && #[trigger] free_list@[m] != target
                        implies new_free@.contains(free_list@[m])
                    by {
                        if m == j as int {
                            assert(new_free@[prev_new_free@.len() as int] == free_list@[m]);
                        } else {
                            let p = choose|p: int|
                                0 <= p < prev_new_free@.len() && prev_new_free@[p] == free_list@[m];
                            assert(new_free@[p] == free_list@[m]);
                        }
                    };
                }
            }
            j = j + 1;
        }
        proof {
            assert(free_list@.subrange(0, free_list@.len() as int) =~= free_list@);
        }
        (new_free, removed)
    }

    fn bind_prelude_reuse(&mut self, handle: CapSlot) -> (new_len: usize)
        requires
            old(self).wf(),
            old(self).max_caps <= u32::MAX as usize,
            1u32 <= handle.generation <= MAX_REUSABLE_GEN,
            (handle.slot as usize) < old(self).max_caps,
            old(self).live_count < old(self).max_caps,
            (handle.slot as usize) < old(self).entries@.len(),
            !old(self).entries@[handle.slot as int].alive,
        ensures
            final(self).wf(),
            final(self).epoch == old(self).epoch,
            final(self).max_caps == old(self).max_caps,
            new_len == final(self).entries@.len(),
            final(self).live_count == old(self).live_count + 1,
            final(self).is_valid_spec(handle),
            forall|other: CapSlot|
                other.slot != handle.slot ==> (final(self).is_valid_spec(other) <==> old(self).is_valid_spec(other)),
    {
        let idx = handle.slot as usize;
        let ep = self.epoch;
        let old_entries = Ghost(self.entries@);
        let old_free = Ghost(self.free_list@);
        let was_retired = Ghost(is_retired(self.entries@[idx as int]));
        let (new_free, removed) = Self::remove_from_free_list(&self.free_list, handle.slot);
        self.free_list = new_free;
        let live = CapMeta {
            generation: handle.generation,
            epoch: ep,
            alive: true,
            revoked: false,
            gc_marked: false,
        };
        self.entries.set(idx, live);
        self.live_count = self.live_count + 1;
        proof {
            lemma_count_retired_update(
                old_entries@,
                idx as int,
                live,
                old_entries@.len() as int,
            );
            if was_retired@ {
                if removed {
                    let m = choose|m: int| 0 <= m < old_free@.len() && old_free@[m] == handle.slot;
                    assert(1u32 <= old_entries@[old_free@[m] as int].generation <= MAX_REUSABLE_GEN);
                    assert(false);
                }
                assert(!removed);
            } else {
                assert(old_entries@[idx as int].generation <= MAX_REUSABLE_GEN);
                let w = choose|w: int|
                    0 <= w < old_free@.len() && old_free@[w] as int == idx as int;
                assert(old_free@[w] == handle.slot);
                assert(old_free@.contains(handle.slot));
                assert(removed);
            }
            assert forall|j: int|
                0 <= j < self.free_list@.len()
                implies {
                    let fidx = #[trigger] self.free_list@[j] as int;
                    0 <= fidx < self.entries@.len()
                    && !self.entries@[fidx].alive
                    && 1u32 <= self.entries@[fidx].generation <= MAX_REUSABLE_GEN
                }
            by {
                let s = self.free_list@[j];
                assert(s != handle.slot);
                let m = choose|m: int| 0 <= m < old_free@.len() && old_free@[m] == s;
                assert(old_free@[m] as int != idx as int);
                assert(self.entries@[s as int] == old_entries@[old_free@[m] as int]);
            };
            assert forall|i: int|
                0 <= i < self.entries@.len() && !self.entries@[i].alive && !is_retired(self.entries@[i])
                implies exists|k: int| 0 <= k < self.free_list@.len() && #[trigger] self.free_list@[k] as int == i
            by {
                assert(i != idx as int);
                assert(old_entries@[i] == self.entries@[i]);
                let m = choose|m: int|
                    0 <= m < old_free@.len() && old_free@[m] as int == i;
                assert(old_free@[m] != handle.slot);
                assert(self.free_list@.contains(old_free@[m]));
                let p = choose|p: int|
                    0 <= p < self.free_list@.len() && self.free_list@[p] == old_free@[m];
                assert(self.free_list@[p] as int == i);
            };
        }
        self.entries.len()
    }

    /// Reserve an exact `(slot, generation)` for a `RealmTemplate` prelude capability.
    /// Rejects invalid generations (`0` or `> 65_535`), OOB slots (`>= max_caps`), capacity
    /// exhaustion, and duplicate live bindings cleanly without breaking `wf`.
    pub fn bind_prelude_meta(&mut self, handle: CapSlot) -> (res: Result<usize, u8>)
        requires
            old(self).wf(),
            old(self).max_caps <= u32::MAX as usize,
        ensures
            final(self).wf(),
            final(self).epoch == old(self).epoch,
            final(self).max_caps == old(self).max_caps,
            match res {
                Ok(new_len) =>
                    1u32 <= handle.generation <= MAX_REUSABLE_GEN
                    && (handle.slot as usize) < old(self).max_caps
                    && old(self).live_count < old(self).max_caps
                    && new_len == final(self).entries@.len()
                    && final(self).live_count == old(self).live_count + 1
                    && final(self).is_valid_spec(handle)
                    && (forall|other: CapSlot|
                        other.slot != handle.slot ==> (final(self).is_valid_spec(other) <==> old(self).is_valid_spec(other))),
                Err(_) =>
                    final(self).entries@ == old(self).entries@
                    && final(self).free_list@ == old(self).free_list@
                    && final(self).live_count == old(self).live_count,
            }
    {
        if handle.generation == 0u32 || handle.generation > MAX_REUSABLE_GEN {
            return Err(1u8);
        }
        let idx = handle.slot as usize;
        if idx >= self.max_caps {
            return Err(2u8);
        }
        if self.live_count >= self.max_caps {
            return Err(3u8);
        }
        if idx < self.entries.len() && self.entries[idx].alive {
            return Err(4u8);
        }
        if idx >= self.entries.len() {
            Ok(self.bind_prelude_extend(handle))
        } else {
            Ok(self.bind_prelude_reuse(handle))
        }
    }
}

} // verus!
