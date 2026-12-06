//! Single-source pure External Pointer Table (EPT) logic shared directly between
//! production `ibex-heap` (`crates/ibex-heap/src/ept.rs`) and the Verus proof suite
//! (`formal/verus/ept_proofs.rs`).
//!
//! Zero runtime dependencies: under normal `rustc` builds `cfg(verus_keep_ghost)` is
//! unset and every `verus_spec` attribute evaporates, leaving pure `#[inline(always)]`
//! Rust. Under `verus`, the exact same compiled function bodies are verified directly
//! against their contracts with zero mirror duplication and zero `assume`/`external_body`.
//!
//! @ref LLP 0015#41-t1b-in-cage-attacker-sandbox-model-primary-host-boundary — single-source EPT core
//! @ref LLP 0007.001#12-design-fail-closed-ept_kind_buffer_ro--strict-read-only-buffers — fail-closed read-only buffer kind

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

pub const EPT_KIND_EMPTY: u32 = 0;
pub const EPT_KIND_STRING: u32 = 1;
pub const EPT_KIND_BUFFER: u32 = 2;
pub const EPT_KIND_BIGINT: u32 = 3;
/// Fail-closed read-only host-shared buffer kind (`SharedBytes` `Arc<[u8]>`).
pub const EPT_KIND_BUFFER_RO: u32 = 4;
/// Opt-in cross-thread atomic shared memory (`SharedArrayBuffer`, `LLP 0012`).
/// Strictly forbidden in every slice-producing EPT resolver (`resolve_slice*`, `resolve_subslice*`)
/// and in non-atomic buffer resolvers (`resolve_buffer_ro`, `resolve_buffer_rw`).
///
/// @ref LLP 0012#41-reusing-arraybuffercell--narrow-waist-ept-segregation — fail-closed shared-memory EPT kind
pub const EPT_KIND_BUFFER_SHARED: u32 = 5;

/// Flag bit on arena EPT entries marking host-borrowed slices invalidated at the next GC (`1 << 8`).
pub const EPT_FLAG_BORROWED: u32 = 256;

/// High bit selects the O(1)-reset turn-local arena EPT (`ibex-seam` zero-copy `HostArena` strings).
pub const EPT_ARENA_BIT: u32 = 0x8000_0000;
/// Low 23 bits of a GC-managed handle hold the 0-based `gc_entries` slot index (up to 8,388,607).
pub const EPT_INDEX_MASK: u32 = 0x007f_ffff;
/// Bits 23..31 of a GC-managed handle hold the 8-bit non-zero generation tag (`1..=255`).
pub const EPT_GEN_SHIFT: u32 = 23;
pub const EPT_GEN_MASK: u32 = 0xff;

} // verus_items!

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn ept_entry_kind_spec(tag_flags: u32) -> u32 {
    tag_flags & 0xffu32
}

pub open spec fn ept_entry_generation_spec(tag_flags: u32) -> u32 {
    (tag_flags >> 16u32) & EPT_GEN_MASK
}

pub open spec fn ept_entry_is_borrowed_spec(tag_flags: u32) -> bool {
    (tag_flags & EPT_FLAG_BORROWED) != 0u32
}

pub open spec fn ept_entry_is_live_kind_spec(
    ptr_non_null: bool,
    tag_flags: u32,
    expected_kind: u32,
) -> bool {
    ptr_non_null && ept_entry_kind_spec(tag_flags) == expected_kind
}

pub open spec fn ept_entry_is_live_buffer_ro_spec(
    ptr_non_null: bool,
    tag_flags: u32,
) -> bool {
    ptr_non_null
        && (ept_entry_kind_spec(tag_flags) == EPT_KIND_BUFFER
            || ept_entry_kind_spec(tag_flags) == EPT_KIND_BUFFER_RO)
}

pub open spec fn ept_entry_is_live_buffer_any_spec(
    ptr_non_null: bool,
    tag_flags: u32,
) -> bool {
    ptr_non_null
        && (ept_entry_kind_spec(tag_flags) == EPT_KIND_BUFFER
            || ept_entry_kind_spec(tag_flags) == EPT_KIND_BUFFER_RO
            || ept_entry_kind_spec(tag_flags) == EPT_KIND_BUFFER_SHARED)
}

pub open spec fn ept_gc_handle_idx_spec(handle: u32) -> usize {
    (handle & EPT_INDEX_MASK) as usize
}

pub open spec fn ept_gc_handle_gen_spec(handle: u32) -> u32 {
    (handle >> EPT_GEN_SHIFT) & EPT_GEN_MASK
}

pub open spec fn ept_next_nonzero_gen_spec(prev_tag_flags: u32) -> u32 {
    let g = ((prev_tag_flags >> 16u32).wrapping_add(1u32)) & EPT_GEN_MASK;
    if g == 0u32 { 1u32 } else { g }
}

pub open spec fn ept_gc_handle_spec(ext_id: u32, generation: u32) -> u32 {
    ((generation & EPT_GEN_MASK) << EPT_GEN_SHIFT) | (ext_id & EPT_INDEX_MASK)
}

pub open spec fn ept_pack_gc_tag_flags_spec(kind: u32, generation: u32) -> u32 {
    (kind & 0xffu32) | ((generation & EPT_GEN_MASK) << 16u32)
}

pub open spec fn ept_pack_clear_tag_flags_spec(next_gen: u32) -> u32 {
    ept_pack_gc_tag_flags_spec(EPT_KIND_EMPTY, next_gen)
}

pub open spec fn ept_pack_arena_tag_flags_spec(kind: u32, borrowed: bool) -> u32 {
    if borrowed {
        (kind & 0xffu32) | EPT_FLAG_BORROWED
    } else {
        kind & 0xffu32
    }
}

pub open spec fn ept_arena_handle_spec(idx: u32) -> u32 {
    EPT_ARENA_BIT | (idx & !EPT_ARENA_BIT)
}

pub open spec fn ept_validate_slot_spec(
    is_arena: bool,
    hgen: u32,
    ptr_non_null: bool,
    tag_flags: u32,
    expected_kind: u32,
) -> bool {
    ept_entry_is_live_kind_spec(ptr_non_null, tag_flags, expected_kind)
        && (is_arena || (hgen != 0u32 && ept_entry_generation_spec(tag_flags) == hgen))
}

pub open spec fn ept_validate_buffer_ro_slot_spec(
    is_arena: bool,
    hgen: u32,
    ptr_non_null: bool,
    tag_flags: u32,
) -> bool {
    ept_entry_is_live_buffer_ro_spec(ptr_non_null, tag_flags)
        && (is_arena || (hgen != 0u32 && ept_entry_generation_spec(tag_flags) == hgen))
}

pub open spec fn ept_validate_buffer_any_slot_spec(
    is_arena: bool,
    hgen: u32,
    ptr_non_null: bool,
    tag_flags: u32,
) -> bool {
    ept_entry_is_live_buffer_any_spec(ptr_non_null, tag_flags)
        && (is_arena || (hgen != 0u32 && ept_entry_generation_spec(tag_flags) == hgen))
}

/// Bit-vector proof: `ept_next_nonzero_gen_spec` always produces a generation in `1..=255`
/// that strictly differs from the previous 8-bit generation (preventing immediate ABA reuse).
pub proof fn lemma_next_nonzero_gen_properties(prev_tag_flags: u32)
    ensures
        1u32 <= ept_next_nonzero_gen_spec(prev_tag_flags)
            && ept_next_nonzero_gen_spec(prev_tag_flags) <= 255u32,
        ept_next_nonzero_gen_spec(prev_tag_flags) != ept_entry_generation_spec(prev_tag_flags),
{
    let prev_g = (prev_tag_flags >> 16u32) & 0xffu32;
    let raw = ((prev_tag_flags >> 16u32).wrapping_add(1u32)) & 0xffu32;
    assert(
        raw <= 255u32
        && (if raw == 0u32 { 1u32 } else { raw }) >= 1u32
        && (if raw == 0u32 { 1u32 } else { raw }) <= 255u32
        && (if raw == 0u32 { 1u32 } else { raw }) != prev_g
    ) by (bit_vector)
        requires
            prev_g == ((prev_tag_flags >> 16u32) & 0xffu32),
            raw == (((prev_tag_flags >> 16u32).wrapping_add(1u32)) & 0xffu32);
}

/// Bit-vector proof: packing a GC handle preserves `ext_id`, `generation`, non-zero handle, and arena bit clear.
pub proof fn lemma_gc_handle_roundtrip(ext_id: u32, generation: u32)
    requires
        ext_id <= EPT_INDEX_MASK,
        1u32 <= generation && generation <= 255u32,
    ensures
        ept_gc_handle_spec(ext_id, generation) != 0u32,
        (ept_gc_handle_spec(ext_id, generation) & EPT_ARENA_BIT) == 0u32,
        (ept_gc_handle_spec(ext_id, generation) & EPT_INDEX_MASK) == ext_id,
        ept_gc_handle_gen_spec(ept_gc_handle_spec(ext_id, generation)) == generation,
{
    let h = ((generation & 0xffu32) << 23u32) | (ext_id & 0x007f_ffffu32);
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
}

/// Bit-vector proof: packing GC entry `tag_flags` preserves `kind` and `generation` with `borrowed == false`.
pub proof fn lemma_pack_gc_tag_flags_roundtrip(kind: u32, generation: u32)
    requires
        kind <= 0xffu32,
        1u32 <= generation && generation <= 255u32,
    ensures
        ept_entry_kind_spec(ept_pack_gc_tag_flags_spec(kind, generation)) == kind,
        ept_entry_generation_spec(ept_pack_gc_tag_flags_spec(kind, generation)) == generation,
        !ept_entry_is_borrowed_spec(ept_pack_gc_tag_flags_spec(kind, generation)),
{
    let tf = (kind & 0xffu32) | ((generation & 0xffu32) << 16u32);
    assert(
        (tf & 0xffu32) == kind
        && ((tf >> 16u32) & 0xffu32) == generation
        && (tf & 256u32) == 0u32
    ) by (bit_vector)
        requires
            kind <= 0xffu32,
            1u32 <= generation && generation <= 255u32,
            tf == ((kind & 0xffu32) | ((generation & 0xffu32) << 16u32));
}

/// Bit-vector proof: packing arena `tag_flags` preserves `kind` and `borrowed` flag independently.
pub proof fn lemma_pack_arena_tag_flags_roundtrip(kind: u32, borrowed: bool)
    requires
        kind <= 0xffu32,
    ensures
        ept_entry_kind_spec(ept_pack_arena_tag_flags_spec(kind, borrowed)) == kind,
        ept_entry_is_borrowed_spec(ept_pack_arena_tag_flags_spec(kind, borrowed)) == borrowed,
{
    if borrowed {
        let tf = (kind & 0xffu32) | 256u32;
        assert((tf & 0xffu32) == kind && (tf & 256u32) != 0u32) by (bit_vector)
            requires
                kind <= 0xffu32,
                tf == ((kind & 0xffu32) | 256u32);
    } else {
        let tf = kind & 0xffu32;
        assert((tf & 0xffu32) == kind && (tf & 256u32) == 0u32) by (bit_vector)
            requires
                kind <= 0xffu32,
                tf == (kind & 0xffu32);
    }
}

/// Bit-vector proof: arena handle always sets `EPT_ARENA_BIT` and round-trips `idx < EPT_ARENA_BIT`.
pub proof fn lemma_arena_handle_roundtrip(idx: u32)
    requires
        (idx & EPT_ARENA_BIT) == 0u32,
    ensures
        ept_arena_handle_spec(idx) != 0u32,
        (ept_arena_handle_spec(idx) & EPT_ARENA_BIT) != 0u32,
        (ept_arena_handle_spec(idx) & !EPT_ARENA_BIT) == idx,
{
    let h = 0x8000_0000u32 | (idx & !0x8000_0000u32);
    assert(
        h != 0u32
        && (h & 0x8000_0000u32) != 0u32
        && (h & !0x8000_0000u32) == idx
    ) by (bit_vector)
        requires
            (idx & 0x8000_0000u32) == 0u32,
            h == (0x8000_0000u32 | (idx & !0x8000_0000u32));
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(k =>
    ensures k == ept_entry_kind_spec(tag_flags)
))]
#[inline(always)]
pub const fn ept_entry_kind(tag_flags: u32) -> u32 {
    tag_flags & 0xff
}

#[cfg_attr(verus_keep_ghost, verus_spec(g =>
    ensures g == ept_entry_generation_spec(tag_flags)
))]
#[inline(always)]
pub const fn ept_entry_generation(tag_flags: u32) -> u32 {
    (tag_flags >> 16) & EPT_GEN_MASK
}

#[cfg_attr(verus_keep_ghost, verus_spec(b =>
    ensures b == ept_entry_is_borrowed_spec(tag_flags)
))]
#[inline(always)]
pub const fn ept_entry_is_borrowed(tag_flags: u32) -> bool {
    (tag_flags & EPT_FLAG_BORROWED) != 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == ept_entry_is_live_kind_spec(ptr_non_null, tag_flags, expected_kind)
))]
#[inline(always)]
pub const fn ept_entry_is_live_kind(
    ptr_non_null: bool,
    tag_flags: u32,
    expected_kind: u32,
) -> bool {
    ptr_non_null && ept_entry_kind(tag_flags) == expected_kind
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == ept_entry_is_live_buffer_ro_spec(ptr_non_null, tag_flags)
))]
#[inline(always)]
pub const fn ept_entry_is_live_buffer_ro(ptr_non_null: bool, tag_flags: u32) -> bool {
    let k = ept_entry_kind(tag_flags);
    ptr_non_null && (k == EPT_KIND_BUFFER || k == EPT_KIND_BUFFER_RO)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == ept_entry_is_live_buffer_any_spec(ptr_non_null, tag_flags)
))]
#[inline(always)]
pub const fn ept_entry_is_live_buffer_any(ptr_non_null: bool, tag_flags: u32) -> bool {
    let k = ept_entry_kind(tag_flags);
    ptr_non_null
        && (k == EPT_KIND_BUFFER || k == EPT_KIND_BUFFER_RO || k == EPT_KIND_BUFFER_SHARED)
}

#[cfg_attr(verus_keep_ghost, verus_spec(g =>
    ensures g == ept_next_nonzero_gen_spec(prev_tag_flags)
))]
#[inline(always)]
pub const fn ept_next_nonzero_gen(prev_tag_flags: u32) -> u32 {
    let raw = ((prev_tag_flags >> 16).wrapping_add(1)) & EPT_GEN_MASK;
    if raw == 0 { 1 } else { raw }
}

#[cfg_attr(verus_keep_ghost, verus_spec(h =>
    ensures h == ept_gc_handle_spec(ext_id, generation)
))]
#[inline(always)]
pub const fn ept_gc_handle(ext_id: u32, generation: u32) -> u32 {
    ((generation & EPT_GEN_MASK) << EPT_GEN_SHIFT) | (ext_id & EPT_INDEX_MASK)
}

#[cfg_attr(verus_keep_ghost, verus_spec(tf =>
    ensures tf == ept_pack_gc_tag_flags_spec(kind, generation)
))]
#[inline(always)]
pub const fn ept_pack_gc_tag_flags(kind: u32, generation: u32) -> u32 {
    (kind & 0xff) | ((generation & EPT_GEN_MASK) << 16)
}

#[cfg_attr(verus_keep_ghost, verus_spec(tf =>
    ensures tf == ept_pack_clear_tag_flags_spec(next_gen)
))]
#[inline(always)]
pub const fn ept_pack_clear_tag_flags(next_gen: u32) -> u32 {
    ept_pack_gc_tag_flags(EPT_KIND_EMPTY, next_gen)
}

#[cfg_attr(verus_keep_ghost, verus_spec(tf =>
    ensures tf == ept_pack_arena_tag_flags_spec(kind, borrowed)
))]
#[inline(always)]
pub const fn ept_pack_arena_tag_flags(kind: u32, borrowed: bool) -> u32 {
    if borrowed {
        (kind & 0xff) | EPT_FLAG_BORROWED
    } else {
        kind & 0xff
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(h =>
    ensures h == ept_arena_handle_spec(idx)
))]
#[inline(always)]
pub const fn ept_arena_handle(idx: u32) -> u32 {
    EPT_ARENA_BIT | (idx & !EPT_ARENA_BIT)
}

/// Decode a cage-supplied `handle` into `(is_arena, table_index, expected_gc_gen)`.
/// Returns `None` for null handles (`0`) and GC handles with a zero generation tag.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some((is_arena, idx, hgen)) =>
                handle != 0u32
                && is_arena == ((handle & EPT_ARENA_BIT) != 0u32)
                && (if is_arena {
                    idx == ((handle & !EPT_ARENA_BIT) as usize) && hgen == 0u32
                } else {
                    idx == ept_gc_handle_idx_spec(handle)
                    && hgen == ept_gc_handle_gen_spec(handle)
                    && hgen != 0u32
                }),
            None =>
                handle == 0u32
                || ((handle & EPT_ARENA_BIT) == 0u32 && ept_gc_handle_gen_spec(handle) == 0u32),
        }
))]
#[inline(always)]
pub const fn ept_decode_handle(handle: u32) -> Option<(bool, usize, u32)> {
    if handle == 0 {
        return None;
    }
    if (handle & EPT_ARENA_BIT) == 0 {
        let idx = (handle & EPT_INDEX_MASK) as usize;
        let hgen = (handle >> EPT_GEN_SHIFT) & EPT_GEN_MASK;
        if hgen == 0 {
            return None;
        }
        Some((false, idx, hgen))
    } else {
        let idx = (handle & !EPT_ARENA_BIT) as usize;
        Some((true, idx, 0))
    }
}

/// Validate a looked-up EPT slot against `expected_kind` and (for GC slots) non-zero `hgen`.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == ept_validate_slot_spec(is_arena, hgen, ptr_non_null, tag_flags, expected_kind)
))]
#[inline(always)]
pub const fn ept_validate_slot(
    is_arena: bool,
    hgen: u32,
    ptr_non_null: bool,
    tag_flags: u32,
    expected_kind: u32,
) -> bool {
    if !ept_entry_is_live_kind(ptr_non_null, tag_flags, expected_kind) {
        return false;
    }
    if !is_arena && (hgen == 0 || ept_entry_generation(tag_flags) != hgen) {
        return false;
    }
    true
}

/// Validate a looked-up EPT slot for read-only buffer access (`EPT_KIND_BUFFER` or `EPT_KIND_BUFFER_RO`).
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == ept_validate_buffer_ro_slot_spec(is_arena, hgen, ptr_non_null, tag_flags)
))]
#[inline(always)]
pub const fn ept_validate_buffer_ro_slot(
    is_arena: bool,
    hgen: u32,
    ptr_non_null: bool,
    tag_flags: u32,
) -> bool {
    if !ept_entry_is_live_buffer_ro(ptr_non_null, tag_flags) {
        return false;
    }
    if !is_arena && (hgen == 0 || ept_entry_generation(tag_flags) != hgen) {
        return false;
    }
    true
}

/// Validate a looked-up EPT slot for buffer liveness / attachment checks ONLY
/// (`EPT_KIND_BUFFER`, `EPT_KIND_BUFFER_RO`, or `EPT_KIND_BUFFER_SHARED`).
/// Never used to mint `&[u8]` or `&mut [u8]` slices.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == ept_validate_buffer_any_slot_spec(is_arena, hgen, ptr_non_null, tag_flags)
))]
#[inline(always)]
pub const fn ept_validate_buffer_any_slot(
    is_arena: bool,
    hgen: u32,
    ptr_non_null: bool,
    tag_flags: u32,
) -> bool {
    if !ept_entry_is_live_buffer_any(ptr_non_null, tag_flags) {
        return false;
    }
    if !is_arena && (hgen == 0 || ept_entry_generation(tag_flags) != hgen) {
        return false;
    }
    true
}

/// Fail-closed gate for immutable Rust-slice EPT resolvers (`resolve_slice`, `resolve_subslice`):
/// strictly rejects `EPT_KIND_EMPTY` and `EPT_KIND_BUFFER_SHARED` so shared atomic memory can
/// never be aliased as `&[u8]`.
///
/// @ref LLP 0012#41-reusing-arraybuffercell--narrow-waist-ept-segregation — slice exclusion gate
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures
        ok == (expected_kind != EPT_KIND_EMPTY && expected_kind != EPT_KIND_BUFFER_SHARED),
        ok ==> expected_kind != EPT_KIND_EMPTY,
        ok ==> expected_kind != EPT_KIND_BUFFER_SHARED,
))]
#[inline(always)]
pub const fn ept_validate_slice_kind(expected_kind: u32) -> bool {
    expected_kind != EPT_KIND_EMPTY && expected_kind != EPT_KIND_BUFFER_SHARED
}

/// Fail-closed gate for mutable EPT resolvers: strictly rejects `EPT_KIND_BUFFER_RO`,
/// `EPT_KIND_BUFFER_SHARED`, and `EPT_KIND_EMPTY`.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures
        ok == (expected_kind != EPT_KIND_BUFFER_RO
            && expected_kind != EPT_KIND_BUFFER_SHARED
            && expected_kind != EPT_KIND_EMPTY),
        ok ==> expected_kind != EPT_KIND_BUFFER_RO,
        ok ==> expected_kind != EPT_KIND_BUFFER_SHARED,
        ok ==> expected_kind != EPT_KIND_EMPTY,
))]
#[inline(always)]
pub const fn ept_validate_mut_kind(expected_kind: u32) -> bool {
    expected_kind != EPT_KIND_BUFFER_RO
        && expected_kind != EPT_KIND_BUFFER_SHARED
        && expected_kind != EPT_KIND_EMPTY
}

/// Overflow-safe subslice bounds check against kernel-owned `total_len`.
/// Returns `Some(byte_offset + byte_len)` iff `byte_offset + byte_len <= total_len` without overflow.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(end) =>
                (byte_offset as int) + (byte_len as int) == (end as int)
                && (end as int) <= (total_len as int),
            None =>
                (byte_offset as int) + (byte_len as int) > (total_len as int),
        }
))]
#[inline(always)]
pub const fn ept_check_subslice_bounds(
    byte_offset: usize,
    byte_len: usize,
    total_len: usize,
) -> Option<usize> {
    match byte_offset.checked_add(byte_len) {
        Some(end) => {
            if end <= total_len {
                Some(end)
            } else {
                None
            }
        }
        None => None,
    }
}
