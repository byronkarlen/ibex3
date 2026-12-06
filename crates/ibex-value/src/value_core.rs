//! Single-source pure bit-level NaN-boxed `Value`, 32-bit `SmallValue`, and 8-byte-aligned
//! `HeapPtr32` encoding/decoding core shared directly between production `ibex-value`
//! (`crates/ibex-value/src/lib.rs`) and the Verus proof suite (`formal/verus/value_proofs.rs`).
//!
//! Zero runtime dependencies: under normal `rustc` builds `cfg(verus_keep_ghost)` is unset
//! and every `verus_spec` evaporates into pure `#[inline(always)] pub const fn` Rust. Under
//! `verus`, the exact same compiled function bodies are verified directly against their
//! bit-level specifications with zero mirror copies and zero `assume`/`external_body`.
//!
//! @ref LLP 0001#31-value-representation-64-bit-register-value-32-bit-heap-smallvalue — single-source value bit layout
//! @ref LLP 0015#6-phased-execution-plan — Verus ibex-value single-source core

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

/// Canonical quiet NaN returned for all NaN arithmetic results.
pub const CANONICAL_NAN_BITS: u64 = 0x7ff8_0000_0000_0000;

/// Threshold separating IEEE-754 doubles (`raw < FIRST_TAG_BITS`) from tagged non-numbers.
pub const FIRST_TAG_BITS: u64 = 0xfff9_0000_0000_0000;

/// 16-bit high tags in `[0xfff9..=0xffff]`.
pub const TAG_SHIFT: u32 = 48;
pub const PAYLOAD_MASK_32: u64 = 0x0000_0000_ffff_ffff;

/// Extended 17-bit immediate tags (occupying bits 63..47).
pub const ETAG_EMPTY: u64 = 0xfff9_0000_0000_0000;
pub const ETAG_UNDEFINED: u64 = 0xfff9_8000_0000_0000;
pub const ETAG_NULL: u64 = 0xfffa_0000_0000_0000;
pub const ETAG_BOOL: u64 = 0xfffa_8000_0000_0000;
pub const ETAG_SYMBOL: u64 = 0xfffb_0000_0000_0000;
pub const ETAG_HOST_CAP: u64 = 0xfffb_8000_0000_0000;
pub const ETAG_MASK: u64 = 0xffff_8000_0000_0000;

/// 16-bit pointer tags (occupying bits 63..48); low 32 bits are 8-byte aligned `HeapPtr32`.
pub const PTAG_STRING: u64 = 0xfffc_0000_0000_0000;
pub const PTAG_BIGINT: u64 = 0xfffd_0000_0000_0000;
pub const PTAG_OBJECT: u64 = 0xfffe_0000_0000_0000;
pub const PTAG_CELL: u64 = 0xffff_0000_0000_0000;
pub const PTAG_MASK: u64 = 0xffff_0000_0000_0000;
pub const FIRST_PTR_BITS: u64 = PTAG_STRING;

/// 32-bit `SmallValue` 3-bit low tags.
pub const STAG_MASK: u32 = 0b111;
pub const STAG_OBJECT: u32 = 0;
pub const STAG_STRING: u32 = 1;
pub const STAG_BIGINT: u32 = 2;
pub const STAG_BOXED_DOUBLE: u32 = 3;
pub const STAG_SMI: u32 = 4;
pub const STAG_CELL: u32 = 5;
pub const STAG_SYM_OR_CAP: u32 = 6;
pub const STAG_IMMEDIATE: u32 = 7;

pub const SMI_MIN: i32 = -268_435_456;
pub const SMI_MAX: i32 = 268_435_455;
pub const MAX_SMALL_ID: u32 = 268_435_455;

} // verus_items!

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn heap_ptr_aligned_spec(offset: u32) -> bool {
    (offset & 7u32) == 0u32
}

pub open spec fn val_is_number_spec(bits: u64) -> bool { bits < FIRST_TAG_BITS }
pub open spec fn val_is_empty_spec(bits: u64) -> bool { bits == ETAG_EMPTY }
pub open spec fn val_is_undefined_spec(bits: u64) -> bool { bits == ETAG_UNDEFINED }
pub open spec fn val_is_null_spec(bits: u64) -> bool { bits == ETAG_NULL }
pub open spec fn val_is_bool_spec(bits: u64) -> bool { (bits & ETAG_MASK) == ETAG_BOOL }
pub open spec fn val_is_symbol_spec(bits: u64) -> bool { (bits & ETAG_MASK) == ETAG_SYMBOL }
pub open spec fn val_is_host_cap_spec(bits: u64) -> bool { (bits & ETAG_MASK) == ETAG_HOST_CAP }
pub open spec fn val_is_pointer_spec(bits: u64) -> bool { bits >= FIRST_PTR_BITS }
pub open spec fn val_is_string_spec(bits: u64) -> bool { (bits & PTAG_MASK) == PTAG_STRING }
pub open spec fn val_is_bigint_spec(bits: u64) -> bool { (bits & PTAG_MASK) == PTAG_BIGINT }
pub open spec fn val_is_object_spec(bits: u64) -> bool { (bits & PTAG_MASK) == PTAG_OBJECT }
pub open spec fn val_is_cell_spec(bits: u64) -> bool { (bits & PTAG_MASK) == PTAG_CELL }

pub open spec fn val_from_bool_bits_spec(b: bool) -> u64 {
    ETAG_BOOL | if b { 1u64 } else { 0u64 }
}

pub open spec fn val_from_symbol_bits_spec(sym_id: u32) -> u64 {
    ETAG_SYMBOL | (sym_id as u64)
}

pub open spec fn val_from_host_cap_bits_spec(cap_id: u32) -> u64 {
    ETAG_HOST_CAP | (cap_id as u64)
}

pub open spec fn val_from_string_bits_spec(offset: u32) -> u64 {
    PTAG_STRING | (offset as u64)
}

pub open spec fn val_from_bigint_bits_spec(offset: u32) -> u64 {
    PTAG_BIGINT | (offset as u64)
}

pub open spec fn val_from_object_bits_spec(offset: u32) -> u64 {
    PTAG_OBJECT | (offset as u64)
}

pub open spec fn val_from_cell_bits_spec(offset: u32) -> u64 {
    PTAG_CELL | (offset as u64)
}

pub open spec fn sv_tag_spec(raw: u32) -> u32 {
    raw & STAG_MASK
}

pub open spec fn sv_is_canonical_spec(raw: u32) -> bool {
    sv_tag_spec(raw) != STAG_IMMEDIATE || (raw >> 3u32) <= 4u32
}

pub open spec fn sv_is_pointer_spec(raw: u32) -> bool {
    sv_tag_spec(raw) <= STAG_BOXED_DOUBLE || sv_tag_spec(raw) == STAG_CELL
}

pub open spec fn sv_from_smi_raw_spec(n: i32) -> u32 {
    ((n as u32) << 3u32) | STAG_SMI
}

pub open spec fn sv_from_symbol_raw_spec(sym_id: u32) -> u32 {
    (sym_id << 4u32) | STAG_SYM_OR_CAP
}

pub open spec fn sv_from_host_cap_raw_spec(cap_id: u32) -> u32 {
    (cap_id << 4u32) | 0b1000u32 | STAG_SYM_OR_CAP
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == heap_ptr_aligned_spec(offset)
))]
#[inline(always)]
pub const fn heap_ptr_is_aligned(offset: u32) -> bool {
    (offset & 7) == 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(off) => off == offset && heap_ptr_aligned_spec(off),
            None => !heap_ptr_aligned_spec(offset),
        }
))]
#[inline(always)]
pub const fn heap_ptr_try_offset(offset: u32) -> Option<u32> {
    if (offset & 7) == 0 {
        Some(offset)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(bits =>
    ensures bits == val_from_bool_bits_spec(b)
))]
#[inline(always)]
pub const fn val_from_bool_bits(b: bool) -> u64 {
    ETAG_BOOL | if b { 1 } else { 0 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(bits =>
    ensures bits == val_from_symbol_bits_spec(sym_id)
))]
#[inline(always)]
pub const fn val_from_symbol_bits(sym_id: u32) -> u64 {
    ETAG_SYMBOL | (sym_id as u64)
}

#[cfg_attr(verus_keep_ghost, verus_spec(bits =>
    ensures bits == val_from_host_cap_bits_spec(cap_id)
))]
#[inline(always)]
pub const fn val_from_host_cap_bits(cap_id: u32) -> u64 {
    ETAG_HOST_CAP | (cap_id as u64)
}

#[cfg_attr(verus_keep_ghost, verus_spec(bits =>
    ensures bits == val_from_string_bits_spec(offset)
))]
#[inline(always)]
pub const fn val_from_string_bits(offset: u32) -> u64 {
    PTAG_STRING | (offset as u64)
}

#[cfg_attr(verus_keep_ghost, verus_spec(bits =>
    ensures bits == val_from_bigint_bits_spec(offset)
))]
#[inline(always)]
pub const fn val_from_bigint_bits(offset: u32) -> u64 {
    PTAG_BIGINT | (offset as u64)
}

#[cfg_attr(verus_keep_ghost, verus_spec(bits =>
    ensures bits == val_from_object_bits_spec(offset)
))]
#[inline(always)]
pub const fn val_from_object_bits(offset: u32) -> u64 {
    PTAG_OBJECT | (offset as u64)
}

#[cfg_attr(verus_keep_ghost, verus_spec(bits =>
    ensures bits == val_from_cell_bits_spec(offset)
))]
#[inline(always)]
pub const fn val_from_cell_bits(offset: u32) -> u64 {
    PTAG_CELL | (offset as u64)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == val_is_number_spec(bits)
))]
#[inline(always)]
pub const fn val_is_number(bits: u64) -> bool {
    bits < FIRST_TAG_BITS
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == val_is_empty_spec(bits)
))]
#[inline(always)]
pub const fn val_is_empty(bits: u64) -> bool {
    bits == ETAG_EMPTY
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == val_is_undefined_spec(bits)
))]
#[inline(always)]
pub const fn val_is_undefined(bits: u64) -> bool {
    bits == ETAG_UNDEFINED
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == val_is_null_spec(bits)
))]
#[inline(always)]
pub const fn val_is_null(bits: u64) -> bool {
    bits == ETAG_NULL
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == val_is_bool_spec(bits)
))]
#[inline(always)]
pub const fn val_is_bool(bits: u64) -> bool {
    (bits & ETAG_MASK) == ETAG_BOOL
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(b) => val_is_bool_spec(bits) && b == ((bits & 1u64) != 0u64),
            None => !val_is_bool_spec(bits),
        }
))]
#[inline(always)]
pub const fn val_as_bool(bits: u64) -> Option<bool> {
    if val_is_bool(bits) {
        Some((bits & 1) != 0)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == val_is_symbol_spec(bits)
))]
#[inline(always)]
pub const fn val_is_symbol(bits: u64) -> bool {
    (bits & ETAG_MASK) == ETAG_SYMBOL
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(id) => val_is_symbol_spec(bits) && id == ((bits & PAYLOAD_MASK_32) as u32),
            None => !val_is_symbol_spec(bits),
        }
))]
#[inline(always)]
pub const fn val_as_symbol(bits: u64) -> Option<u32> {
    if val_is_symbol(bits) {
        Some((bits & PAYLOAD_MASK_32) as u32)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == val_is_host_cap_spec(bits)
))]
#[inline(always)]
pub const fn val_is_host_cap(bits: u64) -> bool {
    (bits & ETAG_MASK) == ETAG_HOST_CAP
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(id) => val_is_host_cap_spec(bits) && id == ((bits & PAYLOAD_MASK_32) as u32),
            None => !val_is_host_cap_spec(bits),
        }
))]
#[inline(always)]
pub const fn val_as_host_cap(bits: u64) -> Option<u32> {
    if val_is_host_cap(bits) {
        Some((bits & PAYLOAD_MASK_32) as u32)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == val_is_pointer_spec(bits)
))]
#[inline(always)]
pub const fn val_is_pointer(bits: u64) -> bool {
    bits >= FIRST_PTR_BITS
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == val_is_string_spec(bits)
))]
#[inline(always)]
pub const fn val_is_string(bits: u64) -> bool {
    (bits & PTAG_MASK) == PTAG_STRING
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == val_is_bigint_spec(bits)
))]
#[inline(always)]
pub const fn val_is_bigint(bits: u64) -> bool {
    (bits & PTAG_MASK) == PTAG_BIGINT
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == val_is_object_spec(bits)
))]
#[inline(always)]
pub const fn val_is_object(bits: u64) -> bool {
    (bits & PTAG_MASK) == PTAG_OBJECT
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == val_is_cell_spec(bits)
))]
#[inline(always)]
pub const fn val_is_cell(bits: u64) -> bool {
    (bits & PTAG_MASK) == PTAG_CELL
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(off) =>
                val_is_pointer_spec(bits)
                && heap_ptr_aligned_spec(off)
                && off == ((bits & PAYLOAD_MASK_32) as u32),
            None =>
                !val_is_pointer_spec(bits)
                || !heap_ptr_aligned_spec((bits & PAYLOAD_MASK_32) as u32),
        }
))]
#[inline(always)]
pub const fn val_as_ptr_offset(bits: u64) -> Option<u32> {
    if val_is_pointer(bits) {
        heap_ptr_try_offset((bits & PAYLOAD_MASK_32) as u32)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(t =>
    ensures t == sv_tag_spec(raw)
))]
#[inline(always)]
pub const fn sv_tag(raw: u32) -> u32 {
    raw & STAG_MASK
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == sv_is_canonical_spec(raw)
))]
#[inline(always)]
pub const fn sv_is_canonical(raw: u32) -> bool {
    sv_tag(raw) != STAG_IMMEDIATE || (raw >> 3) <= 4
}

#[cfg_attr(verus_keep_ghost, verus_spec(raw =>
    ensures raw == (offset | STAG_OBJECT)
))]
#[inline(always)]
pub const fn sv_from_object_raw(offset: u32) -> u32 {
    offset | STAG_OBJECT
}

#[cfg_attr(verus_keep_ghost, verus_spec(raw =>
    ensures raw == (offset | STAG_STRING)
))]
#[inline(always)]
pub const fn sv_from_string_raw(offset: u32) -> u32 {
    offset | STAG_STRING
}

#[cfg_attr(verus_keep_ghost, verus_spec(raw =>
    ensures raw == (offset | STAG_BIGINT)
))]
#[inline(always)]
pub const fn sv_from_bigint_raw(offset: u32) -> u32 {
    offset | STAG_BIGINT
}

#[cfg_attr(verus_keep_ghost, verus_spec(raw =>
    ensures raw == (offset | STAG_BOXED_DOUBLE)
))]
#[inline(always)]
pub const fn sv_from_boxed_double_raw(offset: u32) -> u32 {
    offset | STAG_BOXED_DOUBLE
}

#[cfg_attr(verus_keep_ghost, verus_spec(raw =>
    ensures raw == (offset | STAG_CELL)
))]
#[inline(always)]
pub const fn sv_from_cell_raw(offset: u32) -> u32 {
    offset | STAG_CELL
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(raw) => n >= SMI_MIN && n <= SMI_MAX && raw == sv_from_smi_raw_spec(n),
            None => n < SMI_MIN || n > SMI_MAX,
        }
))]
#[inline(always)]
pub const fn sv_from_smi_raw(n: i32) -> Option<u32> {
    if n >= SMI_MIN && n <= SMI_MAX {
        Some(((n as u32) << 3) | STAG_SMI)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(raw =>
    ensures raw == sv_from_symbol_raw_spec(sym_id)
))]
#[inline(always)]
pub const fn sv_from_symbol_raw(sym_id: u32) -> u32 {
    (sym_id << 4) | STAG_SYM_OR_CAP
}

#[cfg_attr(verus_keep_ghost, verus_spec(raw =>
    ensures raw == sv_from_host_cap_raw_spec(cap_id)
))]
#[inline(always)]
pub const fn sv_from_host_cap_raw(cap_id: u32) -> u32 {
    (cap_id << 4) | 0b1000 | STAG_SYM_OR_CAP
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == sv_is_pointer_spec(raw)
))]
#[inline(always)]
pub const fn sv_is_pointer(raw: u32) -> bool {
    let t = sv_tag(raw);
    t <= STAG_BOXED_DOUBLE || t == STAG_CELL
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == (sv_tag_spec(raw) == STAG_BOXED_DOUBLE)
))]
#[inline(always)]
pub const fn sv_is_boxed_double(raw: u32) -> bool {
    sv_tag(raw) == STAG_BOXED_DOUBLE
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == (sv_tag_spec(raw) == STAG_SYM_OR_CAP && (raw & 0b1000u32) == 0u32)
))]
#[inline(always)]
pub const fn sv_is_symbol(raw: u32) -> bool {
    sv_tag(raw) == STAG_SYM_OR_CAP && (raw & 0b1000) == 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == (sv_tag_spec(raw) == STAG_SYM_OR_CAP && (raw & 0b1000u32) != 0u32)
))]
#[inline(always)]
pub const fn sv_is_host_cap(raw: u32) -> bool {
    sv_tag(raw) == STAG_SYM_OR_CAP && (raw & 0b1000) != 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(off) => sv_is_pointer_spec(raw) && off == (raw & !STAG_MASK),
            None => !sv_is_pointer_spec(raw),
        }
))]
#[inline(always)]
pub const fn sv_as_ptr_offset(raw: u32) -> Option<u32> {
    if sv_is_pointer(raw) {
        Some(raw & !STAG_MASK)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(n) => sv_tag_spec(raw) == STAG_SMI && n == ((raw as i32) >> 3i32),
            None => sv_tag_spec(raw) != STAG_SMI,
        }
))]
#[inline(always)]
pub const fn sv_as_smi(raw: u32) -> Option<i32> {
    if sv_tag(raw) == STAG_SMI {
        Some((raw as i32) >> 3)
    } else {
        None
    }
}
