//! Verus verification of the kernel-owned External Pointer Table (`crates/ibex-heap/src/ept_core.rs`
//! and `crates/ibex-heap/src/ept.rs`).
//!
//! Directly compiles and verifies the literal production `crates/ibex-heap/src/ept_core.rs`
//! source file via `#[path = "../../crates/ibex-heap/src/ept_core.rs"]` (zero mirror copy of
//! handle bit-packing, generation advance, kind/RO validation, or checked subslice bounds).
//!
//! Proves `T1b` in-cage attacker containment: for ANY arbitrary attacker-controlled `u32`
//! handle, `cage_byte_offset`, and `cage_byte_len` read from a corrupted guest cage cell,
//! `resolve_subslice` either rejects (`None`) or returns a live entry of the exact
//! `expected_kind` and matching non-zero 8-bit `generation` whose `[start, start + len)`
//! lies strictly inside `[0, entry.byte_len)`. Also proves fail-closed read-only
//! `EPT_KIND_BUFFER_RO` write rejection, borrowed arena invalidation on GC, and
//! strict generation-tag ABA rejection on slot recycling.
//!
//! @ref LLP 0015#41-t1b-in-cage-attacker-sandbox-model-primary-host-boundary — single-source EPT containment proof

use vstd::prelude::*;

#[path = "../../crates/ibex-heap/src/ept_core.rs"]
pub mod ept_core;

use ept_core::*;

verus! {

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct EptEntryModel {
    pub ptr_non_null: bool,
    pub byte_len: u32,
    /// Low 8 bits = `EPT_KIND_*`; bit 8 = `EPT_FLAG_BORROWED`; bits 16..24 = 8-bit generation (`1..=255`).
    pub tag_flags: u32,
}

impl EptEntryModel {
    pub open spec fn kind_spec(self) -> u32 {
        ept_entry_kind_spec(self.tag_flags)
    }

    pub open spec fn gen_spec(self) -> u32 {
        ept_entry_generation_spec(self.tag_flags)
    }

    pub open spec fn is_borrowed_spec(self) -> bool {
        ept_entry_is_borrowed_spec(self.tag_flags)
    }

    pub open spec fn is_live_kind_spec(self, expected_kind: u32) -> bool {
        ept_entry_is_live_kind_spec(self.ptr_non_null, self.tag_flags, expected_kind)
    }

    pub open spec fn is_live_gc_spec(self, expected_kind: u32, expected_gen: u32) -> bool {
        self.is_live_kind_spec(expected_kind) && expected_gen != 0u32 && self.gen_spec() == expected_gen
    }

    pub fn is_live_kind(self, expected_kind: u32) -> (ok: bool)
        ensures ok == self.is_live_kind_spec(expected_kind)
    {
        ept_entry_is_live_kind(self.ptr_non_null, self.tag_flags, expected_kind)
    }

    pub fn generation(self) -> (g: u32)
        ensures g == self.gen_spec()
    {
        ept_entry_generation(self.tag_flags)
    }
}

pub open spec fn gc_handle_idx_spec(handle: u32) -> usize {
    ept_gc_handle_idx_spec(handle)
}

pub open spec fn gc_handle_gen_spec(handle: u32) -> u32 {
    ept_gc_handle_gen_spec(handle)
}

pub open spec fn next_nonzero_gen_spec(prev_tag_flags: u32) -> u32 {
    ept_next_nonzero_gen_spec(prev_tag_flags)
}

/// Verify the literal production `ept_core::ept_next_nonzero_gen` returns `1..=255` and strictly advances.
pub fn next_nonzero_gen(prev_tag_flags: u32) -> (g: u32)
    ensures
        g == next_nonzero_gen_spec(prev_tag_flags),
        1u32 <= g && g <= 255u32,
        g != ept_entry_generation_spec(prev_tag_flags),
{
    let g = ept_next_nonzero_gen(prev_tag_flags);
    proof {
        lemma_next_nonzero_gen_properties(prev_tag_flags);
    }
    g
}

/// Verify the literal production `ept_core::ept_gc_handle` packs `(ext_id, generation)` losslessly.
pub fn make_gc_handle(ext_id: u32, generation: u32) -> (h: u32)
    requires
        ext_id <= EPT_INDEX_MASK,
        1u32 <= generation && generation <= 255u32,
    ensures
        h != 0u32,
        (h & EPT_ARENA_BIT) == 0u32,
        (h & EPT_INDEX_MASK) == ext_id,
        ((h >> EPT_GEN_SHIFT) & EPT_GEN_MASK) == generation,
{
    let h = ept_gc_handle(ext_id, generation);
    proof {
        lemma_gc_handle_roundtrip(ext_id, generation);
    }
    h
}

/// Verify the literal production `ept_core::ept_arena_handle` sets `EPT_ARENA_BIT` and round-trips `idx`.
pub fn make_arena_handle(idx: u32) -> (h: u32)
    requires
        (idx & EPT_ARENA_BIT) == 0u32,
    ensures
        h != 0u32,
        (h & EPT_ARENA_BIT) != 0u32,
        (h & !EPT_ARENA_BIT) == idx,
{
    let h = ept_arena_handle(idx);
    proof {
        lemma_arena_handle_roundtrip(idx);
    }
    h
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct ResolvedSlice {
    pub is_arena: bool,
    pub index: usize,
    pub start: usize,
    pub len: usize,
    pub entry_byte_len: usize,
}

pub struct EptModel {
    pub gc_entries: Vec<EptEntryModel>,
    pub arena_entries: Vec<EptEntryModel>,
}

impl EptModel {
    pub open spec fn entry_at(self, is_arena: bool, idx: int) -> EptEntryModel {
        if is_arena { self.arena_entries@[idx] } else { self.gc_entries@[idx] }
    }

    pub open spec fn table_len(self, is_arena: bool) -> int {
        if is_arena { self.arena_entries@.len() as int } else { self.gc_entries@.len() as int }
    }

    /// Resolve a cage-supplied `handle` against `expected_kind` via the literal production
    /// `ept_core::ept_decode_handle` and `ept_core::ept_validate_slot`.
    pub fn resolve(&self, handle: u32, expected_kind: u32) -> (res: Option<(bool, usize, u32)>)
        ensures
            match res {
                Some((is_arena, idx, blen)) =>
                    handle != 0u32
                    && (idx as int) < self.table_len(is_arena)
                    && self.entry_at(is_arena, idx as int).is_live_kind_spec(expected_kind)
                    && (!is_arena ==> self.entry_at(false, idx as int).is_live_gc_spec(expected_kind, gc_handle_gen_spec(handle)))
                    && blen == self.entry_at(is_arena, idx as int).byte_len,
                None =>
                    handle == 0u32
                    || ((handle & EPT_ARENA_BIT) == 0u32 && (
                        gc_handle_gen_spec(handle) == 0u32
                        || gc_handle_idx_spec(handle) >= self.gc_entries@.len()
                        || !self.gc_entries@[gc_handle_idx_spec(handle) as int].is_live_gc_spec(expected_kind, gc_handle_gen_spec(handle))
                    ))
                    || ((handle & EPT_ARENA_BIT) != 0u32 && (
                        ((handle & !EPT_ARENA_BIT) as usize) >= self.arena_entries@.len()
                        || !self.arena_entries@[(handle & !EPT_ARENA_BIT) as int].is_live_kind_spec(expected_kind)
                    )),
            }
    {
        let (is_arena, idx, hgen) = match ept_decode_handle(handle) {
            Some(v) => v,
            None => return None,
        };
        let e = if is_arena {
            if idx >= self.arena_entries.len() {
                return None;
            }
            self.arena_entries[idx]
        } else {
            if idx >= self.gc_entries.len() {
                return None;
            }
            self.gc_entries[idx]
        };
        if !ept_validate_slot(is_arena, hgen, e.ptr_non_null, e.tag_flags, expected_kind) {
            return None;
        }
        Some((is_arena, idx, e.byte_len))
    }

    /// Resolve a checked subslice `[byte_offset .. byte_offset + byte_len)` for arbitrary
    /// untrusted `T1b` cage-resident handle, offset, and length values via production
    /// `ept_core::ept_check_subslice_bounds`.
    pub fn resolve_subslice(
        &self,
        handle: u32,
        expected_kind: u32,
        byte_offset: usize,
        byte_len: usize,
    ) -> (res: Option<ResolvedSlice>)
        ensures
            match res {
                Some(r) =>
                    handle != 0u32
                    && (r.index as int) < self.table_len(r.is_arena)
                    && self.entry_at(r.is_arena, r.index as int).is_live_kind_spec(expected_kind)
                    && (!r.is_arena ==> self.entry_at(false, r.index as int).is_live_gc_spec(expected_kind, gc_handle_gen_spec(handle)))
                    && r.entry_byte_len == self.entry_at(r.is_arena, r.index as int).byte_len as usize
                    && r.start == byte_offset
                    && r.len == byte_len
                    && (r.start as int) + (r.len as int) <= (r.entry_byte_len as int),
                None => true,
            }
    {
        let (is_arena, idx, total_u32) = match self.resolve(handle, expected_kind) {
            Some(v) => v,
            None => return None,
        };
        let total_len: usize = total_u32 as usize;
        match ept_check_subslice_bounds(byte_offset, byte_len, total_len) {
            Some(_end) => {}
            None => return None,
        }
        Some(ResolvedSlice {
            is_arena,
            index: idx,
            start: byte_offset,
            len: byte_len,
            entry_byte_len: total_len,
        })
    }

    /// Resolve a read-only buffer handle (accepts both `EPT_KIND_BUFFER` and `EPT_KIND_BUFFER_RO`;
    /// strictly rejects `EPT_KIND_BUFFER_SHARED`) via production `ept_core::ept_decode_handle` and
    /// `ept_core::ept_validate_buffer_ro_slot`.
    pub fn resolve_buffer_ro(&self, handle: u32) -> (res: Option<(bool, usize, u32)>)
        ensures
            match res {
                Some((is_arena, idx, blen)) =>
                    handle != 0u32
                    && (idx as int) < self.table_len(is_arena)
                    && (self.entry_at(is_arena, idx as int).is_live_kind_spec(EPT_KIND_BUFFER)
                        || self.entry_at(is_arena, idx as int).is_live_kind_spec(EPT_KIND_BUFFER_RO))
                    && !self.entry_at(is_arena, idx as int).is_live_kind_spec(EPT_KIND_BUFFER_SHARED)
                    && (!is_arena ==> (
                        self.entry_at(false, idx as int).is_live_gc_spec(EPT_KIND_BUFFER, gc_handle_gen_spec(handle))
                        || self.entry_at(false, idx as int).is_live_gc_spec(EPT_KIND_BUFFER_RO, gc_handle_gen_spec(handle))
                    ))
                    && blen == self.entry_at(is_arena, idx as int).byte_len,
                None => true,
            }
    {
        let (is_arena, idx, hgen) = match ept_decode_handle(handle) {
            Some(v) => v,
            None => return None,
        };
        let e = if is_arena {
            if idx >= self.arena_entries.len() {
                return None;
            }
            self.arena_entries[idx]
        } else {
            if idx >= self.gc_entries.len() {
                return None;
            }
            self.gc_entries[idx]
        };
        if !ept_validate_buffer_ro_slot(is_arena, hgen, e.ptr_non_null, e.tag_flags) {
            return None;
        }
        Some((is_arena, idx, e.byte_len))
    }

    /// Resolve a writable buffer handle — strictly accepts `EPT_KIND_BUFFER` and rejects
    /// read-only `EPT_KIND_BUFFER_RO` and atomic shared `EPT_KIND_BUFFER_SHARED` buffers.
    pub fn resolve_buffer_rw(&self, handle: u32) -> (res: Option<(bool, usize, u32)>)
        ensures
            match res {
                Some((is_arena, idx, blen)) =>
                    handle != 0u32
                    && (idx as int) < self.table_len(is_arena)
                    && self.entry_at(is_arena, idx as int).is_live_kind_spec(EPT_KIND_BUFFER)
                    && !self.entry_at(is_arena, idx as int).is_live_kind_spec(EPT_KIND_BUFFER_RO)
                    && !self.entry_at(is_arena, idx as int).is_live_kind_spec(EPT_KIND_BUFFER_SHARED)
                    && blen == self.entry_at(is_arena, idx as int).byte_len,
                None => true,
            }
    {
        self.resolve(handle, EPT_KIND_BUFFER)
    }

    /// Resolve an immutable Rust byte subslice for arbitrary `expected_kind` via production
    /// `ept_core::ept_validate_slice_kind`: strictly rejects `EPT_KIND_BUFFER_SHARED` and
    /// `EPT_KIND_EMPTY` so concurrent shared memory can never be aliased as `&[u8]` (`LLP 0012`).
    pub fn resolve_subslice_ro_any(
        &self,
        handle: u32,
        expected_kind: u32,
        byte_offset: usize,
        byte_len: usize,
    ) -> (res: Option<ResolvedSlice>)
        ensures
            match res {
                Some(r) =>
                    handle != 0u32
                    && expected_kind != EPT_KIND_EMPTY
                    && expected_kind != EPT_KIND_BUFFER_SHARED
                    && (r.index as int) < self.table_len(r.is_arena)
                    && !self.entry_at(r.is_arena, r.index as int).is_live_kind_spec(EPT_KIND_BUFFER_SHARED)
                    && (r.start as int) + (r.len as int) <= (r.entry_byte_len as int),
                None => true,
            }
    {
        if !ept_validate_slice_kind(expected_kind) {
            return None;
        }
        if expected_kind == EPT_KIND_BUFFER {
            let (is_arena, idx, total_u32) = match self.resolve_buffer_ro(handle) {
                Some(v) => v,
                None => return None,
            };
            let total_len: usize = total_u32 as usize;
            match ept_check_subslice_bounds(byte_offset, byte_len, total_len) {
                Some(_end) => {}
                None => return None,
            }
            Some(ResolvedSlice {
                is_arena,
                index: idx,
                start: byte_offset,
                len: byte_len,
                entry_byte_len: total_len,
            })
        } else {
            self.resolve_subslice(handle, expected_kind, byte_offset, byte_len)
        }
    }

    /// Resolve a mutable subslice `[byte_offset .. byte_offset + byte_len)` for arbitrary
    /// `expected_kind` via production `ept_core::ept_validate_mut_kind`: strictly rejects
    /// `EPT_KIND_BUFFER_RO`, `EPT_KIND_BUFFER_SHARED`, and `EPT_KIND_EMPTY`.
    pub fn resolve_subslice_mut_any(
        &self,
        handle: u32,
        expected_kind: u32,
        byte_offset: usize,
        byte_len: usize,
    ) -> (res: Option<ResolvedSlice>)
        ensures
            match res {
                Some(r) =>
                    handle != 0u32
                    && expected_kind != EPT_KIND_BUFFER_RO
                    && expected_kind != EPT_KIND_BUFFER_SHARED
                    && expected_kind != EPT_KIND_EMPTY
                    && (r.index as int) < self.table_len(r.is_arena)
                    && self.entry_at(r.is_arena, r.index as int).is_live_kind_spec(expected_kind)
                    && !self.entry_at(r.is_arena, r.index as int).is_live_kind_spec(EPT_KIND_BUFFER_RO)
                    && !self.entry_at(r.is_arena, r.index as int).is_live_kind_spec(EPT_KIND_BUFFER_SHARED)
                    && (r.start as int) + (r.len as int) <= (r.entry_byte_len as int),
                None => true,
            }
    {
        if !ept_validate_mut_kind(expected_kind) {
            return None;
        }
        self.resolve_subslice(handle, expected_kind, byte_offset, byte_len)
    }

    /// Resolve a mutable buffer subslice `[byte_offset .. byte_offset + byte_len)` strictly
    /// rejecting `EPT_KIND_BUFFER_RO` read-only shared buffers.
    pub fn resolve_subslice_mut(
        &self,
        handle: u32,
        byte_offset: usize,
        byte_len: usize,
    ) -> (res: Option<ResolvedSlice>)
        ensures
            match res {
                Some(r) =>
                    handle != 0u32
                    && (r.index as int) < self.table_len(r.is_arena)
                    && self.entry_at(r.is_arena, r.index as int).is_live_kind_spec(EPT_KIND_BUFFER)
                    && !self.entry_at(r.is_arena, r.index as int).is_live_kind_spec(EPT_KIND_BUFFER_RO)
                    && (r.start as int) + (r.len as int) <= (r.entry_byte_len as int),
                None => true,
            }
    {
        self.resolve_subslice_mut_any(handle, EPT_KIND_BUFFER, byte_offset, byte_len)
    }

    /// Set or recycle a GC slot using production `ept_core::{ept_next_nonzero_gen, ept_pack_gc_tag_flags, ept_gc_handle}`.
    /// Proves the returned handle resolves immediately while any immediately-prior generation is strictly rejected.
    pub fn set_gc_entry(
        &mut self,
        ext_id: u32,
        byte_len: u32,
        kind: u32,
    ) -> (h: u32)
        requires
            ext_id <= EPT_INDEX_MASK,
            (ext_id as int) < old(self).gc_entries@.len(),
            kind <= 0xffu32,
        ensures
            final(self).gc_entries@.len() == old(self).gc_entries@.len(),
            final(self).arena_entries@ == old(self).arena_entries@,
            h != 0u32,
            (h & EPT_ARENA_BIT) == 0u32,
            gc_handle_idx_spec(h) == ext_id as usize,
            1u32 <= gc_handle_gen_spec(h) && gc_handle_gen_spec(h) <= 255u32,
            final(self).gc_entries@[ext_id as int].is_live_gc_spec(kind, gc_handle_gen_spec(h)),
            gc_handle_gen_spec(h) != old(self).gc_entries@[ext_id as int].gen_spec(),
            !final(self).gc_entries@[ext_id as int].is_live_gc_spec(
                kind,
                old(self).gc_entries@[ext_id as int].gen_spec(),
            ),
    {
        let idx = ext_id as usize;
        let prev_tf = self.gc_entries[idx].tag_flags;
        let next_gen = next_nonzero_gen(prev_tf);
        let packed_tf = ept_pack_gc_tag_flags(kind, next_gen);
        proof {
            lemma_pack_gc_tag_flags_roundtrip(kind, next_gen);
        }
        self.gc_entries.set(
            idx,
            EptEntryModel {
                ptr_non_null: true,
                byte_len,
                tag_flags: packed_tf,
            },
        );
        make_gc_handle(ext_id, next_gen)
    }

    /// Clear a GC slot (detach / sweep), advancing its 8-bit generation via production
    /// `ept_core::{ept_next_nonzero_gen, ept_pack_clear_tag_flags}` and setting `EPT_KIND_EMPTY` + null.
    pub fn clear_gc_entry(&mut self, ext_id: u32)
        ensures
            final(self).gc_entries@.len() == old(self).gc_entries@.len(),
            final(self).arena_entries@ == old(self).arena_entries@,
            (ext_id as int) < final(self).gc_entries@.len() ==> (
                !final(self).gc_entries@[ext_id as int].is_live_kind_spec(EPT_KIND_STRING)
                && !final(self).gc_entries@[ext_id as int].is_live_kind_spec(EPT_KIND_BUFFER)
                && !final(self).gc_entries@[ext_id as int].is_live_kind_spec(EPT_KIND_BIGINT)
                && !final(self).gc_entries@[ext_id as int].is_live_kind_spec(EPT_KIND_BUFFER_RO)
                && !final(self).gc_entries@[ext_id as int].is_live_kind_spec(EPT_KIND_BUFFER_SHARED)
                && final(self).gc_entries@[ext_id as int].gen_spec()
                    != old(self).gc_entries@[ext_id as int].gen_spec()
            ),
    {
        let idx = ext_id as usize;
        if idx < self.gc_entries.len() {
            let prev_tf = self.gc_entries[idx].tag_flags;
            let next_gen = next_nonzero_gen(prev_tf);
            let cleared_tf = ept_pack_clear_tag_flags(next_gen);
            proof {
                lemma_pack_gc_tag_flags_roundtrip(EPT_KIND_EMPTY, next_gen);
            }
            self.gc_entries.set(
                idx,
                EptEntryModel {
                    ptr_non_null: false,
                    byte_len: 0u32,
                    tag_flags: cleared_tf,
                },
            );
        }
    }

    /// Invalidate all borrowed arena entries at the end of an evacuating GC using production
    /// `ept_core::ept_entry_is_borrowed`.
    pub fn clear_borrowed_arena(&mut self)
        ensures
            final(self).gc_entries@ == old(self).gc_entries@,
            final(self).arena_entries@.len() == old(self).arena_entries@.len(),
            forall|i: int| 0 <= i < final(self).arena_entries@.len() ==> (
                old(self).arena_entries@[i].is_borrowed_spec() ==> !final(self).arena_entries@[i].ptr_non_null
            ),
            forall|i: int| 0 <= i < final(self).arena_entries@.len() ==> (
                !old(self).arena_entries@[i].is_borrowed_spec() ==> final(self).arena_entries@[i] == old(self).arena_entries@[i]
            ),
    {
        let n = self.arena_entries.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == self.arena_entries@.len(),
                n == old(self).arena_entries@.len(),
                self.gc_entries@ == old(self).gc_entries@,
                forall|j: int| 0 <= j < i as int ==> (
                    old(self).arena_entries@[j].is_borrowed_spec() ==> !self.arena_entries@[j].ptr_non_null
                ),
                forall|j: int| 0 <= j < i as int ==> (
                    !old(self).arena_entries@[j].is_borrowed_spec() ==> self.arena_entries@[j] == old(self).arena_entries@[j]
                ),
                forall|j: int| i as int <= j < n as int ==> self.arena_entries@[j] == old(self).arena_entries@[j],
            decreases n - i,
        {
            if ept_entry_is_borrowed(self.arena_entries[i].tag_flags) {
                self.arena_entries.set(
                    i,
                    EptEntryModel {
                        ptr_non_null: false,
                        byte_len: 0u32,
                        tag_flags: EPT_KIND_EMPTY,
                    },
                );
            }
            i += 1;
        }
    }

    /// O(1) arena reset invalidates every arena handle simultaneously.
    pub fn clear_arena(&mut self)
        ensures
            final(self).arena_entries@.len() == 0,
            final(self).gc_entries@ == old(self).gc_entries@,
    {
        self.arena_entries.clear();
    }
}

/// Theorem: Cross-kind confusion is impossible — an entry live for `k1` can NEVER resolve for `k2 != k1`.
pub proof fn lemma_ept_cross_kind_impossible(e: EptEntryModel, k1: u32, k2: u32)
    requires
        e.is_live_kind_spec(k1),
        k1 != k2,
    ensures
        !e.is_live_kind_spec(k2),
{}

/// Theorem: Generation mismatch prevents stale-handle ABA on recycled GC slots.
pub proof fn lemma_ept_stale_gen_rejected(e: EptEntryModel, k: u32, old_gen: u32, cur_gen: u32)
    requires
        e.gen_spec() == cur_gen,
        old_gen != cur_gen,
    ensures
        !e.is_live_gc_spec(k, old_gen),
{}

} // verus!
