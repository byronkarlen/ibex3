//! Verus verification of the kernel-owned External Pointer Table (`ibex-heap/src/ept.rs`).
//!
//! Proves `T1b` in-cage attacker containment: for ANY arbitrary attacker-controlled `u32`
//! handle, `cage_byte_offset`, and `cage_byte_len` read from a corrupted guest cage cell,
//! `resolve_subslice` either rejects (`None`) or returns a live entry of the exact
//! `expected_kind` and matching non-zero 8-bit `generation` whose `[start, start + len)`
//! lies strictly inside `[0, entry.byte_len)`. Also proves borrowed arena invalidation on GC
//! and generation-tag ABA rejection on slot recycling.
//!
//! @ref LLP 0015#41-t1b-in-cage-attacker-sandbox-model-primary-host-boundary — EPT containment proof

use vstd::prelude::*;

verus! {

pub const EPT_KIND_EMPTY: u32 = 0u32;
pub const EPT_KIND_STRING: u32 = 1u32;
pub const EPT_KIND_BUFFER: u32 = 2u32;
pub const EPT_KIND_BIGINT: u32 = 3u32;
pub const EPT_KIND_BUFFER_RO: u32 = 4u32;
pub const EPT_FLAG_BORROWED: u32 = 256u32; // 1 << 8
pub const EPT_ARENA_BIT: u32 = 0x8000_0000u32;
pub const EPT_INDEX_MASK: u32 = 0x007f_ffffu32;
pub const EPT_GEN_SHIFT: u32 = 23u32;
pub const EPT_GEN_MASK: u32 = 0xffu32;

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct EptEntryModel {
    pub ptr_non_null: bool,
    pub byte_len: u32,
    /// Low 8 bits = `EPT_KIND_*`; bit 8 = `EPT_FLAG_BORROWED`; bits 16..24 = 8-bit generation (`1..=255`).
    pub tag_flags: u32,
}

impl EptEntryModel {
    pub open spec fn kind_spec(self) -> u32 {
        self.tag_flags & 0xffu32
    }

    pub open spec fn gen_spec(self) -> u32 {
        (self.tag_flags >> 16u32) & EPT_GEN_MASK
    }

    pub open spec fn is_borrowed_spec(self) -> bool {
        (self.tag_flags & EPT_FLAG_BORROWED) != 0u32
    }

    pub open spec fn is_live_kind_spec(self, expected_kind: u32) -> bool {
        self.ptr_non_null && self.kind_spec() == expected_kind
    }

    pub open spec fn is_live_gc_spec(self, expected_kind: u32, expected_gen: u32) -> bool {
        self.is_live_kind_spec(expected_kind) && expected_gen != 0u32 && self.gen_spec() == expected_gen
    }

    pub fn is_live_kind(self, expected_kind: u32) -> (ok: bool)
        ensures ok == self.is_live_kind_spec(expected_kind)
    {
        self.ptr_non_null && (self.tag_flags & 0xffu32) == expected_kind
    }

    pub fn generation(self) -> (g: u32)
        ensures g == self.gen_spec()
    {
        (self.tag_flags >> 16u32) & EPT_GEN_MASK
    }
}

pub open spec fn gc_handle_idx_spec(handle: u32) -> usize {
    (handle & EPT_INDEX_MASK) as usize
}

pub open spec fn gc_handle_gen_spec(handle: u32) -> u32 {
    (handle >> EPT_GEN_SHIFT) & EPT_GEN_MASK
}

pub open spec fn next_nonzero_gen_spec(prev_tag_flags: u32) -> u32 {
    let g = ((prev_tag_flags >> 16u32).wrapping_add(1u32)) & EPT_GEN_MASK;
    if g == 0u32 { 1u32 } else { g }
}

pub fn next_nonzero_gen(prev_tag_flags: u32) -> (g: u32)
    ensures
        g == next_nonzero_gen_spec(prev_tag_flags),
        1u32 <= g && g <= 255u32,
{
    let raw = ((prev_tag_flags >> 16u32).wrapping_add(1u32)) & EPT_GEN_MASK;
    assert(raw <= 255u32) by (bit_vector)
        requires raw == (((prev_tag_flags >> 16u32).wrapping_add(1u32)) & 0xffu32);
    if raw == 0u32 { 1u32 } else { raw }
}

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
    let h: u32 = ((generation & EPT_GEN_MASK) << EPT_GEN_SHIFT) | (ext_id & EPT_INDEX_MASK);
    assert(
        h != 0u32
        && (h & 0x8000_0000u32) == 0u32
        && (h & 0x007f_ffffu32) == ext_id
        && ((h >> 23u32) & 0xffu32) == generation
    ) by (bit_vector)
        requires
            ext_id <= 0x007f_ffffu32,
            1u32 <= generation && generation <= 255u32,
            h == (((generation & 0xffu32) << 23u32) | (ext_id & 0x007f_ffffu32));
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

    /// Resolve a cage-supplied `handle` against `expected_kind` (matches `ept.rs::resolve` and
    /// `dispatch_abi.h::ept_resolve` bit-for-bit, including 8-bit generation validation).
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
        if handle == 0u32 {
            return None;
        }
        if (handle & EPT_ARENA_BIT) == 0u32 {
            let idx: usize = (handle & EPT_INDEX_MASK) as usize;
            let hgen: u32 = (handle >> EPT_GEN_SHIFT) & EPT_GEN_MASK;
            if hgen == 0u32 || idx >= self.gc_entries.len() {
                return None;
            }
            let e = self.gc_entries[idx];
            if !e.is_live_kind(expected_kind) || e.generation() != hgen {
                return None;
            }
            Some((false, idx, e.byte_len))
        } else {
            let idx: usize = (handle & !EPT_ARENA_BIT) as usize;
            if idx >= self.arena_entries.len() {
                return None;
            }
            let e = self.arena_entries[idx];
            if !e.is_live_kind(expected_kind) {
                return None;
            }
            Some((true, idx, e.byte_len))
        }
    }

    /// Resolve a checked subslice `[byte_offset .. byte_offset + byte_len)` for arbitrary
    /// untrusted `T1b` cage-resident handle, offset, and length values.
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
        let end = match byte_offset.checked_add(byte_len) {
            Some(e) => e,
            None => return None,
        };
        if end > total_len {
            return None;
        }
        Some(ResolvedSlice {
            is_arena,
            index: idx,
            start: byte_offset,
            len: byte_len,
            entry_byte_len: total_len,
        })
    }

    /// Resolve a read-only buffer handle (accepts both `EPT_KIND_BUFFER` and `EPT_KIND_BUFFER_RO`).
    pub fn resolve_buffer_ro(&self, handle: u32) -> (res: Option<(bool, usize, u32)>)
        ensures
            match res {
                Some((is_arena, idx, blen)) =>
                    handle != 0u32
                    && (idx as int) < self.table_len(is_arena)
                    && (self.entry_at(is_arena, idx as int).is_live_kind_spec(EPT_KIND_BUFFER)
                        || self.entry_at(is_arena, idx as int).is_live_kind_spec(EPT_KIND_BUFFER_RO))
                    && blen == self.entry_at(is_arena, idx as int).byte_len,
                None => true,
            }
    {
        match self.resolve(handle, EPT_KIND_BUFFER) {
            Some(v) => Some(v),
            None => self.resolve(handle, EPT_KIND_BUFFER_RO),
        }
    }

    /// Resolve a writable buffer handle — strictly accepts `EPT_KIND_BUFFER` and rejects
    /// read-only `EPT_KIND_BUFFER_RO` shared host buffers (`LLP 0007.001`).
    pub fn resolve_buffer_rw(&self, handle: u32) -> (res: Option<(bool, usize, u32)>)
        ensures
            match res {
                Some((is_arena, idx, blen)) =>
                    handle != 0u32
                    && (idx as int) < self.table_len(is_arena)
                    && self.entry_at(is_arena, idx as int).is_live_kind_spec(EPT_KIND_BUFFER)
                    && !self.entry_at(is_arena, idx as int).is_live_kind_spec(EPT_KIND_BUFFER_RO)
                    && blen == self.entry_at(is_arena, idx as int).byte_len,
                None => true,
            }
    {
        self.resolve(handle, EPT_KIND_BUFFER)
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
        self.resolve_subslice(handle, EPT_KIND_BUFFER, byte_offset, byte_len)
    }

    /// Clear a GC slot (detach / sweep), advancing its 8-bit generation and setting `EPT_KIND_EMPTY` + null.
    pub fn clear_gc_entry(&mut self, ext_id: u32)
        ensures
            final(self).gc_entries@.len() == old(self).gc_entries@.len(),
            final(self).arena_entries@ == old(self).arena_entries@,
            (ext_id as int) < final(self).gc_entries@.len() ==> (
                !final(self).gc_entries@[ext_id as int].is_live_kind_spec(EPT_KIND_STRING)
                && !final(self).gc_entries@[ext_id as int].is_live_kind_spec(EPT_KIND_BUFFER)
                && !final(self).gc_entries@[ext_id as int].is_live_kind_spec(EPT_KIND_BIGINT)
                && !final(self).gc_entries@[ext_id as int].is_live_kind_spec(EPT_KIND_BUFFER_RO)
            ),
    {
        let idx = ext_id as usize;
        if idx < self.gc_entries.len() {
            let next_gen = next_nonzero_gen(self.gc_entries[idx].tag_flags);
            self.gc_entries.set(
                idx,
                EptEntryModel {
                    ptr_non_null: false,
                    byte_len: 0u32,
                    tag_flags: EPT_KIND_EMPTY | (next_gen << 16u32),
                },
            );
        }
    }

    /// Invalidate all borrowed arena entries at the end of an evacuating GC.
    pub fn clear_borrowed_arena(&mut self)
        ensures
            final(self).gc_entries@ == old(self).gc_entries@,
            final(self).arena_entries@.len() == old(self).arena_entries@.len(),
            forall|i: int| 0 <= i < final(self).arena_entries@.len() ==> (
                old(self).arena_entries@[i].is_borrowed_spec() ==> !final(self).arena_entries@[i].ptr_non_null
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
                forall|j: int| i as int <= j < n as int ==> self.arena_entries@[j] == old(self).arena_entries@[j],
            decreases n - i,
        {
            if (self.arena_entries[i].tag_flags & EPT_FLAG_BORROWED) != 0u32 {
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
