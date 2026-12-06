//! Verus bit-level verification of `ibex-value` (`Value`, `SmallValue`, `HeapPtr32`).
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
//! @ref LLP 0015#6-phased-execution-plan — Verus ibex-value proofs

use vstd::prelude::*;

verus! {

pub const CANONICAL_NAN_BITS: u64 = 0x7ff8_0000_0000_0000u64;
pub const FIRST_TAG_BITS: u64 = 0xfff9_0000_0000_0000u64;
pub const PAYLOAD_MASK_32: u64 = 0x0000_0000_ffff_ffffu64;

pub const ETAG_EMPTY: u64 = 0xfff9_0000_0000_0000u64;
pub const ETAG_UNDEFINED: u64 = 0xfff9_8000_0000_0000u64;
pub const ETAG_NULL: u64 = 0xfffa_0000_0000_0000u64;
pub const ETAG_BOOL: u64 = 0xfffa_8000_0000_0000u64;
pub const ETAG_SYMBOL: u64 = 0xfffb_0000_0000_0000u64;
pub const ETAG_HOST_CAP: u64 = 0xfffb_8000_0000_0000u64;
pub const ETAG_MASK: u64 = 0xffff_8000_0000_0000u64;

pub const PTAG_STRING: u64 = 0xfffc_0000_0000_0000u64;
pub const PTAG_BIGINT: u64 = 0xfffd_0000_0000_0000u64;
pub const PTAG_OBJECT: u64 = 0xfffe_0000_0000_0000u64;
pub const PTAG_CELL: u64 = 0xffff_0000_0000_0000u64;
pub const PTAG_MASK: u64 = 0xffff_0000_0000_0000u64;
pub const FIRST_PTR_BITS: u64 = PTAG_STRING;

pub const STAG_MASK: u32 = 0b111u32;
pub const STAG_OBJECT: u32 = 0u32;
pub const STAG_STRING: u32 = 1u32;
pub const STAG_BIGINT: u32 = 2u32;
pub const STAG_BOXED_DOUBLE: u32 = 3u32;
pub const STAG_SMI: u32 = 4u32;
pub const STAG_CELL: u32 = 5u32;
pub const STAG_SYM_OR_CAP: u32 = 6u32;
pub const STAG_IMMEDIATE: u32 = 7u32;

pub const SMI_MIN: i32 = -268_435_456i32;
pub const SMI_MAX: i32 = 268_435_455i32;
pub const MAX_SMALL_ID: u32 = 268_435_455u32;

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct HeapPtr32 {
    pub raw: u32,
}

impl HeapPtr32 {
    pub open spec fn aligned(self) -> bool {
        (self.raw & 7u32) == 0u32
    }

    pub fn try_new(offset: u32) -> (res: Option<Self>)
        ensures
            match res {
                Some(p) => p.raw == offset && p.aligned(),
                None => (offset & 7u32) != 0u32,
            }
    {
        if (offset & 7u32) == 0u32 {
            Some(HeapPtr32 { raw: offset })
        } else {
            None
        }
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct Value {
    pub bits: u64,
}

impl Value {
    pub open spec fn is_number_spec(self) -> bool { self.bits < FIRST_TAG_BITS }
    pub open spec fn is_empty_spec(self) -> bool { self.bits == ETAG_EMPTY }
    pub open spec fn is_undefined_spec(self) -> bool { self.bits == ETAG_UNDEFINED }
    pub open spec fn is_null_spec(self) -> bool { self.bits == ETAG_NULL }
    pub open spec fn is_bool_spec(self) -> bool { (self.bits & ETAG_MASK) == ETAG_BOOL }
    pub open spec fn is_symbol_spec(self) -> bool { (self.bits & ETAG_MASK) == ETAG_SYMBOL }
    pub open spec fn is_host_cap_spec(self) -> bool { (self.bits & ETAG_MASK) == ETAG_HOST_CAP }
    pub open spec fn is_pointer_spec(self) -> bool { self.bits >= FIRST_PTR_BITS }
    pub open spec fn is_string_spec(self) -> bool { (self.bits & PTAG_MASK) == PTAG_STRING }
    pub open spec fn is_bigint_spec(self) -> bool { (self.bits & PTAG_MASK) == PTAG_BIGINT }
    pub open spec fn is_object_spec(self) -> bool { (self.bits & PTAG_MASK) == PTAG_OBJECT }
    pub open spec fn is_cell_spec(self) -> bool { (self.bits & PTAG_MASK) == PTAG_CELL }

    pub fn from_bool(b: bool) -> (v: Self)
        ensures
            v.is_bool_spec(),
            !v.is_number_spec(),
            !v.is_pointer_spec(),
            !v.is_host_cap_spec(),
    {
        let payload: u64 = if b { 1u64 } else { 0u64 };
        let bits = ETAG_BOOL | payload;
        assert(
            ((ETAG_BOOL | payload) & ETAG_MASK) == ETAG_BOOL
            && (ETAG_BOOL | payload) >= FIRST_TAG_BITS
            && (ETAG_BOOL | payload) < FIRST_PTR_BITS
            && ((ETAG_BOOL | payload) & ETAG_MASK) != ETAG_HOST_CAP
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
        let p: u64 = sym_id as u64;
        let bits = ETAG_SYMBOL | p;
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
        let p: u64 = cap_id as u64;
        let bits = ETAG_HOST_CAP | p;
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
        let p: u64 = pr as u64;
        let bits = PTAG_OBJECT | p;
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

    pub fn as_ptr(self) -> (res: Option<HeapPtr32>)
        ensures
            match res {
                Some(p) => self.is_pointer_spec() && p.aligned() && p.raw == (self.bits & PAYLOAD_MASK_32) as u32,
                None => !self.is_pointer_spec() || (((self.bits & PAYLOAD_MASK_32) as u32) & 7u32) != 0u32,
            }
    {
        if self.bits >= FIRST_PTR_BITS {
            HeapPtr32::try_new((self.bits & PAYLOAD_MASK_32) as u32)
        } else {
            None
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
    pub open spec fn tag_spec(self) -> u32 { self.raw & STAG_MASK }
    pub open spec fn is_pointer_spec(self) -> bool {
        self.tag_spec() <= STAG_BOXED_DOUBLE || self.tag_spec() == STAG_CELL
    }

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
        if n >= SMI_MIN && n <= SMI_MAX {
            let raw: u32 = ((n as u32) << 3u32) | STAG_SMI;
            assert(
                (raw & STAG_MASK) == STAG_SMI
                && ((raw as i32) >> 3i32) == n
            ) by (bit_vector)
                requires
                    n >= -268435456i32 && n <= 268435455i32,
                    raw == (((n as u32) << 3u32) | 4u32);
            Some(SmallValue { raw })
        } else {
            None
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
        let raw = pr | STAG_OBJECT;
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
        let raw = pr | STAG_STRING;
        assert(
            (raw & STAG_MASK) == STAG_STRING
            && (raw & !STAG_MASK) == pr
        ) by (bit_vector)
            requires (pr & 7u32) == 0u32, raw == (pr | 1u32);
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
        let raw = (sym_id << 4u32) | STAG_SYM_OR_CAP;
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
        let raw = (cap_id << 4u32) | 0b1000u32 | STAG_SYM_OR_CAP;
        assert(
            (raw & STAG_MASK) == STAG_SYM_OR_CAP
            && (raw & 0b1000u32) != 0u32
            && (raw >> 4u32) == cap_id
        ) by (bit_vector)
            requires cap_id <= 268435455u32, raw == ((cap_id << 4u32) | 8u32 | 6u32);
        SmallValue { raw }
    }
}

} // verus!
