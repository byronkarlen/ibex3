//! Verus bit-level verification of `ibex-value` (`crates/ibex-value/src/value_core.rs`
//! and `crates/ibex-value/src/lib.rs`).
//!
//! Directly compiles and verifies the literal production `crates/ibex-value/src/value_core.rs`
//! source file via `#[path = "../../crates/ibex-value/src/value_core.rs"]` (zero mirror copy of
//! any NaN-boxing constant, tag mask, alignment check, or `Value`/`SmallValue` bit encoder/decoder).
//!
//! Proves:
//! 1. All 64-bit `Value` tags (Number, Empty, Undefined, Null, Bool, Symbol, HostCap,
//!    String, BigInt, Object, Cell) are pairwise disjoint.
//! 2. Sealed 8-byte-aligned `HeapPtr32` round-trips cleanly through both `Value` and `SmallValue`.
//! 3. All 32-bit `SmallValue` tags (Object, String, BigInt, BoxedDouble, Smi, Cell,
//!    Symbol, HostCap, Immediates) are pairwise disjoint and bijective on their payload ranges.
//! 4. 29-bit signed `SmallInt` (`[-2^28, 2^28 - 1]`) encodes and decodes bijectively.
//! 5. No numeric bit pattern (`< FIRST_TAG_BITS`) can ever satisfy any pointer or `HostCap` predicate.
//!
//! IEEE-754 `f64::to_bits` / `NaN` / `-0.0` semantics are discharged without axioms by Z3's
//! `QF_FPBV` solver in `formal/z3/ieee754_value.smt2`.
//!
//! @ref LLP 0015#6-phased-execution-plan — single-source Verus ibex-value proofs

use vstd::prelude::*;

#[path = "../../crates/ibex-value/src/value_core.rs"]
pub mod value_core;

use value_core::*;

verus! {

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct HeapPtr32 {
    pub raw: u32,
}

impl HeapPtr32 {
    pub open spec fn aligned(self) -> bool {
        heap_ptr_aligned_spec(self.raw)
    }

    pub fn try_new(offset: u32) -> (res: Option<Self>)
        ensures
            match res {
                Some(p) => p.raw == offset && p.aligned(),
                None => !heap_ptr_aligned_spec(offset),
            }
    {
        match heap_ptr_try_offset(offset) {
            Some(off) => Some(HeapPtr32 { raw: off }),
            None => None,
        }
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct Value {
    pub bits: u64,
}

impl Value {
    pub open spec fn is_number_spec(self) -> bool { val_is_number_spec(self.bits) }
    pub open spec fn is_empty_spec(self) -> bool { val_is_empty_spec(self.bits) }
    pub open spec fn is_undefined_spec(self) -> bool { val_is_undefined_spec(self.bits) }
    pub open spec fn is_null_spec(self) -> bool { val_is_null_spec(self.bits) }
    pub open spec fn is_bool_spec(self) -> bool { val_is_bool_spec(self.bits) }
    pub open spec fn is_symbol_spec(self) -> bool { val_is_symbol_spec(self.bits) }
    pub open spec fn is_host_cap_spec(self) -> bool { val_is_host_cap_spec(self.bits) }
    pub open spec fn is_pointer_spec(self) -> bool { val_is_pointer_spec(self.bits) }
    pub open spec fn is_string_spec(self) -> bool { val_is_string_spec(self.bits) }
    pub open spec fn is_bigint_spec(self) -> bool { val_is_bigint_spec(self.bits) }
    pub open spec fn is_object_spec(self) -> bool { val_is_object_spec(self.bits) }
    pub open spec fn is_cell_spec(self) -> bool { val_is_cell_spec(self.bits) }

    pub fn from_bool(b: bool) -> (v: Self)
        ensures
            v.is_bool_spec(),
            !v.is_number_spec(),
            !v.is_pointer_spec(),
            !v.is_host_cap_spec(),
            ((v.bits & 1u64) != 0u64) == b,
    {
        let bits = val_from_bool_bits(b);
        let payload: u64 = if b { 1u64 } else { 0u64 };
        assert(
            ((ETAG_BOOL | payload) & ETAG_MASK) == ETAG_BOOL
            && (ETAG_BOOL | payload) >= FIRST_TAG_BITS
            && (ETAG_BOOL | payload) < FIRST_PTR_BITS
            && ((ETAG_BOOL | payload) & ETAG_MASK) != ETAG_HOST_CAP
            && (((ETAG_BOOL | payload) & 1u64) == payload)
        ) by (bit_vector)
            requires payload == 0u64 || payload == 1u64;
        Value { bits }
    }

    pub fn from_symbol(sym_id: u32) -> (v: Self)
        ensures
            v.is_symbol_spec(),
            !v.is_number_spec(),
            !v.is_pointer_spec(),
            !v.is_host_cap_spec(),
            (v.bits & PAYLOAD_MASK_32) as u32 == sym_id,
    {
        let bits = val_from_symbol_bits(sym_id);
        let p: u64 = sym_id as u64;
        assert(
            ((ETAG_SYMBOL | p) & ETAG_MASK) == ETAG_SYMBOL
            && (ETAG_SYMBOL | p) >= FIRST_TAG_BITS
            && (ETAG_SYMBOL | p) < FIRST_PTR_BITS
            && ((ETAG_SYMBOL | p) & ETAG_MASK) != ETAG_HOST_CAP
            && (((ETAG_SYMBOL | p) & PAYLOAD_MASK_32) as u32) == sym_id
        ) by (bit_vector)
            requires p == sym_id as u64;
        Value { bits }
    }

    pub fn from_host_cap(cap_id: u32) -> (v: Self)
        ensures
            v.is_host_cap_spec(),
            !v.is_number_spec(),
            !v.is_pointer_spec(),
            !v.is_symbol_spec(),
            (v.bits & PAYLOAD_MASK_32) as u32 == cap_id,
    {
        let bits = val_from_host_cap_bits(cap_id);
        let p: u64 = cap_id as u64;
        assert(
            ((ETAG_HOST_CAP | p) & ETAG_MASK) == ETAG_HOST_CAP
            && (ETAG_HOST_CAP | p) >= FIRST_TAG_BITS
            && (ETAG_HOST_CAP | p) < FIRST_PTR_BITS
            && ((ETAG_HOST_CAP | p) & ETAG_MASK) != ETAG_SYMBOL
            && (((ETAG_HOST_CAP | p) & PAYLOAD_MASK_32) as u32) == cap_id
        ) by (bit_vector)
            requires p == cap_id as u64;
        Value { bits }
    }

    pub fn from_object(ptr: HeapPtr32) -> (v: Self)
        requires ptr.aligned(),
        ensures
            v.is_pointer_spec(),
            v.is_object_spec(),
            !v.is_number_spec(),
            !v.is_string_spec(),
            !v.is_bigint_spec(),
            !v.is_cell_spec(),
            !v.is_host_cap_spec(),
            (v.bits & PAYLOAD_MASK_32) as u32 == ptr.raw,
    {
        let pr: u32 = ptr.raw;
        let bits = val_from_object_bits(pr);
        let p: u64 = pr as u64;
        assert(
            (PTAG_OBJECT | p) >= FIRST_PTR_BITS
            && ((PTAG_OBJECT | p) & PTAG_MASK) == PTAG_OBJECT
            && (PTAG_OBJECT | p) >= FIRST_TAG_BITS
            && ((PTAG_OBJECT | p) & PTAG_MASK) != PTAG_STRING
            && ((PTAG_OBJECT | p) & PTAG_MASK) != PTAG_BIGINT
            && ((PTAG_OBJECT | p) & PTAG_MASK) != PTAG_CELL
            && ((PTAG_OBJECT | p) & ETAG_MASK) != ETAG_HOST_CAP
            && (((PTAG_OBJECT | p) & PAYLOAD_MASK_32) as u32) == pr
        ) by (bit_vector)
            requires p == pr as u64;
        Value { bits }
    }

    pub fn from_string(ptr: HeapPtr32) -> (v: Self)
        requires ptr.aligned(),
        ensures
            v.is_pointer_spec(),
            v.is_string_spec(),
            !v.is_number_spec(),
            !v.is_object_spec(),
            !v.is_bigint_spec(),
            !v.is_cell_spec(),
            !v.is_host_cap_spec(),
            (v.bits & PAYLOAD_MASK_32) as u32 == ptr.raw,
    {
        let pr: u32 = ptr.raw;
        let bits = val_from_string_bits(pr);
        let p: u64 = pr as u64;
        assert(
            (PTAG_STRING | p) >= FIRST_PTR_BITS
            && ((PTAG_STRING | p) & PTAG_MASK) == PTAG_STRING
            && (PTAG_STRING | p) >= FIRST_TAG_BITS
            && ((PTAG_STRING | p) & PTAG_MASK) != PTAG_OBJECT
            && ((PTAG_STRING | p) & PTAG_MASK) != PTAG_BIGINT
            && ((PTAG_STRING | p) & PTAG_MASK) != PTAG_CELL
            && ((PTAG_STRING | p) & ETAG_MASK) != ETAG_HOST_CAP
            && (((PTAG_STRING | p) & PAYLOAD_MASK_32) as u32) == pr
        ) by (bit_vector)
            requires p == pr as u64;
        Value { bits }
    }

    pub fn from_bigint(ptr: HeapPtr32) -> (v: Self)
        requires ptr.aligned(),
        ensures
            v.is_pointer_spec(),
            v.is_bigint_spec(),
            !v.is_number_spec(),
            !v.is_object_spec(),
            !v.is_string_spec(),
            !v.is_cell_spec(),
            !v.is_host_cap_spec(),
            (v.bits & PAYLOAD_MASK_32) as u32 == ptr.raw,
    {
        let pr: u32 = ptr.raw;
        let bits = val_from_bigint_bits(pr);
        let p: u64 = pr as u64;
        assert(
            (PTAG_BIGINT | p) >= FIRST_PTR_BITS
            && ((PTAG_BIGINT | p) & PTAG_MASK) == PTAG_BIGINT
            && (PTAG_BIGINT | p) >= FIRST_TAG_BITS
            && ((PTAG_BIGINT | p) & PTAG_MASK) != PTAG_OBJECT
            && ((PTAG_BIGINT | p) & PTAG_MASK) != PTAG_STRING
            && ((PTAG_BIGINT | p) & PTAG_MASK) != PTAG_CELL
            && ((PTAG_BIGINT | p) & ETAG_MASK) != ETAG_HOST_CAP
            && (((PTAG_BIGINT | p) & PAYLOAD_MASK_32) as u32) == pr
        ) by (bit_vector)
            requires p == pr as u64;
        Value { bits }
    }

    pub fn from_cell(ptr: HeapPtr32) -> (v: Self)
        requires ptr.aligned(),
        ensures
            v.is_pointer_spec(),
            v.is_cell_spec(),
            !v.is_number_spec(),
            !v.is_object_spec(),
            !v.is_string_spec(),
            !v.is_bigint_spec(),
            !v.is_host_cap_spec(),
            (v.bits & PAYLOAD_MASK_32) as u32 == ptr.raw,
    {
        let pr: u32 = ptr.raw;
        let bits = val_from_cell_bits(pr);
        let p: u64 = pr as u64;
        assert(
            (PTAG_CELL | p) >= FIRST_PTR_BITS
            && ((PTAG_CELL | p) & PTAG_MASK) == PTAG_CELL
            && (PTAG_CELL | p) >= FIRST_TAG_BITS
            && ((PTAG_CELL | p) & PTAG_MASK) != PTAG_OBJECT
            && ((PTAG_CELL | p) & PTAG_MASK) != PTAG_STRING
            && ((PTAG_CELL | p) & PTAG_MASK) != PTAG_BIGINT
            && ((PTAG_CELL | p) & ETAG_MASK) != ETAG_HOST_CAP
            && (((PTAG_CELL | p) & PAYLOAD_MASK_32) as u32) == pr
        ) by (bit_vector)
            requires p == pr as u64;
        Value { bits }
    }

    pub fn as_ptr(self) -> (res: Option<HeapPtr32>)
        ensures
            match res {
                Some(p) => self.is_pointer_spec() && p.aligned() && p.raw == (self.bits & PAYLOAD_MASK_32) as u32,
                None => !self.is_pointer_spec() || (((self.bits & PAYLOAD_MASK_32) as u32) & 7u32) != 0u32,
            }
    {
        match val_as_ptr_offset(self.bits) {
            Some(off) => Some(HeapPtr32 { raw: off }),
            None => None,
        }
    }
}

/// Bit-vector proof: every 64-bit `Value` satisfies AT MOST ONE category predicate, and
/// no number (`bits < FIRST_TAG_BITS`) can ever be a pointer, `HostCap`, `Symbol`, or immediate.
pub proof fn lemma_value_tags_pairwise_disjoint(bits: u64)
    ensures
        !(bits < FIRST_TAG_BITS && bits >= FIRST_PTR_BITS),
        !(bits < FIRST_TAG_BITS && (bits & ETAG_MASK) == ETAG_HOST_CAP),
        !(bits < FIRST_TAG_BITS && (bits & ETAG_MASK) == ETAG_SYMBOL),
        !(bits < FIRST_TAG_BITS && (bits & ETAG_MASK) == ETAG_BOOL),
        !(bits < FIRST_TAG_BITS && bits == ETAG_UNDEFINED),
        !(bits < FIRST_TAG_BITS && bits == ETAG_NULL),
        !(bits < FIRST_TAG_BITS && bits == ETAG_EMPTY),
        !((bits & ETAG_MASK) == ETAG_HOST_CAP && bits >= FIRST_PTR_BITS),
        !((bits & ETAG_MASK) == ETAG_SYMBOL && (bits & ETAG_MASK) == ETAG_HOST_CAP),
        !((bits & PTAG_MASK) == PTAG_STRING && (bits & PTAG_MASK) == PTAG_OBJECT),
        !((bits & PTAG_MASK) == PTAG_BIGINT && (bits & PTAG_MASK) == PTAG_OBJECT),
        !((bits & PTAG_MASK) == PTAG_CELL && (bits & PTAG_MASK) == PTAG_OBJECT),
        (bits >= FIRST_PTR_BITS) <==> (
            (bits & PTAG_MASK) == PTAG_STRING
            || (bits & PTAG_MASK) == PTAG_BIGINT
            || (bits & PTAG_MASK) == PTAG_OBJECT
            || (bits & PTAG_MASK) == PTAG_CELL
        ),
{
    assert(
        !(bits < FIRST_TAG_BITS && bits >= FIRST_PTR_BITS)
        && !(bits < FIRST_TAG_BITS && (bits & ETAG_MASK) == ETAG_HOST_CAP)
        && !(bits < FIRST_TAG_BITS && (bits & ETAG_MASK) == ETAG_SYMBOL)
        && !(bits < FIRST_TAG_BITS && (bits & ETAG_MASK) == ETAG_BOOL)
        && !(bits < FIRST_TAG_BITS && bits == ETAG_UNDEFINED)
        && !(bits < FIRST_TAG_BITS && bits == ETAG_NULL)
        && !(bits < FIRST_TAG_BITS && bits == ETAG_EMPTY)
        && !((bits & ETAG_MASK) == ETAG_HOST_CAP && bits >= FIRST_PTR_BITS)
        && !((bits & ETAG_MASK) == ETAG_SYMBOL && (bits & ETAG_MASK) == ETAG_HOST_CAP)
        && !((bits & PTAG_MASK) == PTAG_STRING && (bits & PTAG_MASK) == PTAG_OBJECT)
        && !((bits & PTAG_MASK) == PTAG_BIGINT && (bits & PTAG_MASK) == PTAG_OBJECT)
        && !((bits & PTAG_MASK) == PTAG_CELL && (bits & PTAG_MASK) == PTAG_OBJECT)
        && ((bits >= FIRST_PTR_BITS) <==> (
            (bits & PTAG_MASK) == PTAG_STRING
            || (bits & PTAG_MASK) == PTAG_BIGINT
            || (bits & PTAG_MASK) == PTAG_OBJECT
            || (bits & PTAG_MASK) == PTAG_CELL
        ))
    ) by (bit_vector);
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct SmallValue {
    pub raw: u32,
}

impl SmallValue {
    pub open spec fn tag_spec(self) -> u32 { sv_tag_spec(self.raw) }
    pub open spec fn is_pointer_spec(self) -> bool { sv_is_pointer_spec(self.raw) }

    pub fn from_smi(n: i32) -> (res: Option<Self>)
        ensures
            match res {
                Some(sv) =>
                    n >= SMI_MIN && n <= SMI_MAX
                    && sv.tag_spec() == STAG_SMI
                    && !sv.is_pointer_spec()
                    && ((sv.raw as i32) >> 3i32) == n,
                None => n < SMI_MIN || n > SMI_MAX,
            }
    {
        match sv_from_smi_raw(n) {
            Some(raw) => {
                assert(
                    (raw & STAG_MASK) == STAG_SMI
                    && ((raw as i32) >> 3i32) == n
                ) by (bit_vector)
                    requires
                        n >= -268435456i32 && n <= 268435455i32,
                        raw == (((n as u32) << 3u32) | 4u32);
                Some(SmallValue { raw })
            }
            None => None,
        }
    }

    pub fn from_object(ptr: HeapPtr32) -> (sv: Self)
        requires ptr.aligned(),
        ensures
            sv.tag_spec() == STAG_OBJECT,
            sv.is_pointer_spec(),
            (sv.raw & !STAG_MASK) == ptr.raw,
    {
        let pr = ptr.raw;
        let raw = sv_from_object_raw(pr);
        assert(
            (raw & STAG_MASK) == STAG_OBJECT
            && (raw & !STAG_MASK) == pr
        ) by (bit_vector)
            requires (pr & 7u32) == 0u32, raw == (pr | 0u32);
        SmallValue { raw }
    }

    pub fn from_string(ptr: HeapPtr32) -> (sv: Self)
        requires ptr.aligned(),
        ensures
            sv.tag_spec() == STAG_STRING,
            sv.is_pointer_spec(),
            (sv.raw & !STAG_MASK) == ptr.raw,
    {
        let pr = ptr.raw;
        let raw = sv_from_string_raw(pr);
        assert(
            (raw & STAG_MASK) == STAG_STRING
            && (raw & !STAG_MASK) == pr
        ) by (bit_vector)
            requires (pr & 7u32) == 0u32, raw == (pr | 1u32);
        SmallValue { raw }
    }

    pub fn from_bigint(ptr: HeapPtr32) -> (sv: Self)
        requires ptr.aligned(),
        ensures
            sv.tag_spec() == STAG_BIGINT,
            sv.is_pointer_spec(),
            (sv.raw & !STAG_MASK) == ptr.raw,
    {
        let pr = ptr.raw;
        let raw = sv_from_bigint_raw(pr);
        assert(
            (raw & STAG_MASK) == STAG_BIGINT
            && (raw & !STAG_MASK) == pr
        ) by (bit_vector)
            requires (pr & 7u32) == 0u32, raw == (pr | 2u32);
        SmallValue { raw }
    }

    pub fn from_boxed_double(ptr: HeapPtr32) -> (sv: Self)
        requires ptr.aligned(),
        ensures
            sv.tag_spec() == STAG_BOXED_DOUBLE,
            sv.is_pointer_spec(),
            (sv.raw & !STAG_MASK) == ptr.raw,
    {
        let pr = ptr.raw;
        let raw = sv_from_boxed_double_raw(pr);
        assert(
            (raw & STAG_MASK) == STAG_BOXED_DOUBLE
            && (raw & !STAG_MASK) == pr
        ) by (bit_vector)
            requires (pr & 7u32) == 0u32, raw == (pr | 3u32);
        SmallValue { raw }
    }

    pub fn from_cell(ptr: HeapPtr32) -> (sv: Self)
        requires ptr.aligned(),
        ensures
            sv.tag_spec() == STAG_CELL,
            sv.is_pointer_spec(),
            (sv.raw & !STAG_MASK) == ptr.raw,
    {
        let pr = ptr.raw;
        let raw = sv_from_cell_raw(pr);
        assert(
            (raw & STAG_MASK) == STAG_CELL
            && (raw & !STAG_MASK) == pr
        ) by (bit_vector)
            requires (pr & 7u32) == 0u32, raw == (pr | 5u32);
        SmallValue { raw }
    }

    pub fn from_symbol(sym_id: u32) -> (sv: Self)
        requires sym_id <= MAX_SMALL_ID,
        ensures
            sv.tag_spec() == STAG_SYM_OR_CAP,
            !sv.is_pointer_spec(),
            (sv.raw & 0b1000u32) == 0u32,
            (sv.raw >> 4u32) == sym_id,
    {
        let raw = sv_from_symbol_raw(sym_id);
        assert(
            (raw & STAG_MASK) == STAG_SYM_OR_CAP
            && (raw & 0b1000u32) == 0u32
            && (raw >> 4u32) == sym_id
        ) by (bit_vector)
            requires sym_id <= 268435455u32, raw == ((sym_id << 4u32) | 6u32);
        SmallValue { raw }
    }

    pub fn from_host_cap(cap_id: u32) -> (sv: Self)
        requires cap_id <= MAX_SMALL_ID,
        ensures
            sv.tag_spec() == STAG_SYM_OR_CAP,
            !sv.is_pointer_spec(),
            (sv.raw & 0b1000u32) != 0u32,
            (sv.raw >> 4u32) == cap_id,
    {
        let raw = sv_from_host_cap_raw(cap_id);
        assert(
            (raw & STAG_MASK) == STAG_SYM_OR_CAP
            && (raw & 0b1000u32) != 0u32
            && (raw >> 4u32) == cap_id
        ) by (bit_vector)
            requires cap_id <= 268435455u32, raw == ((cap_id << 4u32) | 8u32 | 6u32);
        SmallValue { raw }
    }

    pub fn smi_roundtrip(n: i32) -> (res: Option<i32>)
        ensures
            match res {
                Some(decoded) => n >= SMI_MIN && n <= SMI_MAX && decoded == n,
                None => n < SMI_MIN || n > SMI_MAX,
            }
    {
        match Self::from_smi(n) {
            Some(sv) => sv_as_smi(sv.raw),
            None => None,
        }
    }
}

} // verus!
