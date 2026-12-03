//! 64-bit NaN-boxed register `Value` and 32-bit heap-slot `SmallValue`.
//!
//! @ref LLP 0001#31-value-representation-64-bit-register-value-32-bit-heap-smallvalue — register & heap value layouts
//! @ref LLP 0002#1-core-principle-verify-what-justifies-unsafe-and-security-not-the-entire-js-library — Target 1 bit-level disjointness

/// Canonical quiet NaN returned for all NaN arithmetic results.
pub const CANONICAL_NAN_BITS: u64 = 0x7ff8_0000_0000_0000;

/// Threshold separating IEEE-754 doubles (`raw < FIRST_TAG_BITS`) from tagged non-numbers.
///
/// Positive/negative finite numbers, ±0, ±Inf, and canonical quiet NaN (`0x7ff8_0000_0000_0000`)
/// all satisfy `raw < 0xfff9_0000_0000_0000`.
pub const FIRST_TAG_BITS: u64 = 0xfff9_0000_0000_0000;

/// 16-bit high tags in `[0xfff9..=0xffff]` (7 primary tags; 0xfff9..=0xfffb split into
/// 17-bit extended immediate tags, 0xfffc..=0xffff hold 32-bit compressed heap offsets).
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

/// 32-bit compressed byte offset inside a realm's contiguous heap cage (8-byte aligned).
///
/// The inner `u32` is private so unaligned heap offsets cannot be constructed in safe Rust.
///
/// @ref LLP 0005.006#3-sealed-heapptr32-invariant--async-code-level-assurance — sealed 8-byte aligned HeapPtr32
#[repr(transparent)]
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct HeapPtr32(u32);

impl HeapPtr32 {
    pub const NULL: Self = Self(0);

    /// Construct an 8-byte-aligned `HeapPtr32`, panicking in both debug and release builds
    /// if `offset` is not 8-byte aligned.
    #[inline(always)]
    pub const fn new(offset: u32) -> Self {
        assert!((offset & 7) == 0, "HeapPtr32 offset must be 8-byte aligned");
        Self(offset)
    }

    /// Checked constructor returning `None` if `offset` is not 8-byte aligned.
    #[inline(always)]
    pub const fn try_new(offset: u32) -> Option<Self> {
        if (offset & 7) == 0 {
            Some(Self(offset))
        } else {
            None
        }
    }

    /// Unchecked constructor for hot allocator bump sites that mathematically maintain
    /// 8-byte alignment.
    ///
    /// # Safety
    /// Caller must guarantee `(offset & 7) == 0`.
    #[inline(always)]
    pub const unsafe fn new_unchecked(offset: u32) -> Self {
        debug_assert!((offset & 7) == 0, "HeapPtr32 offset must be 8-byte aligned");
        Self(offset)
    }

    #[inline(always)]
    pub const fn is_aligned(self) -> bool {
        (self.0 & 7) == 0
    }

    #[inline(always)]
    pub const fn raw(self) -> u32 {
        self.0
    }

    #[inline(always)]
    pub const fn offset(self) -> u32 {
        self.0
    }

    #[inline(always)]
    pub const fn is_null(self) -> bool {
        self.0 == 0
    }
}

/// Unforgeable 32-bit host capability identifier owned by the Rust host.
#[repr(transparent)]
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct HostCap(pub u32);

/// 32-bit interned symbol / property atom identifier.
#[repr(transparent)]
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct SymbolId(pub u32);

/// 64-bit NaN-boxed JS register value.
#[repr(transparent)]
#[derive(Copy, Clone, Eq, PartialEq, Hash)]
pub struct Value(pub u64);

impl Value {
    pub const EMPTY: Self = Self(ETAG_EMPTY);
    pub const UNDEFINED: Self = Self(ETAG_UNDEFINED);
    pub const NULL: Self = Self(ETAG_NULL);
    pub const FALSE: Self = Self(ETAG_BOOL);
    pub const TRUE: Self = Self(ETAG_BOOL | 1);
    pub const NAN: Self = Self(CANONICAL_NAN_BITS);

    /// Encode any `f64`, canonicalizing all NaNs to `CANONICAL_NAN_BITS` so a double can
    /// never collide with any tagged value (`raw < FIRST_TAG_BITS`).
    #[inline(always)]
    pub fn from_f64(n: f64) -> Self {
        if n.is_nan() {
            Self(CANONICAL_NAN_BITS)
        } else {
            Self(n.to_bits())
        }
    }

    /// Encode a known non-NaN `f64` without a NaN branch.
    #[inline(always)]
    pub const fn from_i32(n: i32) -> Self {
        Self((n as f64).to_bits())
    }

    #[inline(always)]
    pub const fn from_bool(b: bool) -> Self {
        Self(ETAG_BOOL | (b as u64))
    }

    #[inline(always)]
    pub const fn from_symbol(sym: SymbolId) -> Self {
        Self(ETAG_SYMBOL | (sym.0 as u64))
    }

    #[inline(always)]
    pub const fn from_host_cap(cap: HostCap) -> Self {
        Self(ETAG_HOST_CAP | (cap.0 as u64))
    }

    #[inline(always)]
    pub const fn from_string(ptr: HeapPtr32) -> Self {
        Self(PTAG_STRING | (ptr.0 as u64))
    }

    #[inline(always)]
    pub const fn from_bigint(ptr: HeapPtr32) -> Self {
        Self(PTAG_BIGINT | (ptr.0 as u64))
    }

    #[inline(always)]
    pub const fn from_object(ptr: HeapPtr32) -> Self {
        Self(PTAG_OBJECT | (ptr.0 as u64))
    }

    #[inline(always)]
    pub const fn from_cell(ptr: HeapPtr32) -> Self {
        Self(PTAG_CELL | (ptr.0 as u64))
    }

    #[inline(always)]
    pub const fn raw(self) -> u64 {
        self.0
    }

    #[inline(always)]
    pub const fn is_number(self) -> bool {
        self.0 < FIRST_TAG_BITS
    }

    #[inline(always)]
    pub fn as_f64(self) -> Option<f64> {
        if self.is_number() {
            Some(f64::from_bits(self.0))
        } else {
            None
        }
    }

    #[inline(always)]
    pub fn as_f64_unchecked(self) -> f64 {
        debug_assert!(self.is_number());
        f64::from_bits(self.0)
    }

    #[inline(always)]
    pub const fn is_empty(self) -> bool {
        self.0 == ETAG_EMPTY
    }

    #[inline(always)]
    pub const fn is_undefined(self) -> bool {
        self.0 == ETAG_UNDEFINED
    }

    #[inline(always)]
    pub const fn is_null(self) -> bool {
        self.0 == ETAG_NULL
    }

    #[inline(always)]
    pub const fn is_bool(self) -> bool {
        (self.0 & ETAG_MASK) == ETAG_BOOL
    }

    #[inline(always)]
    pub const fn as_bool(self) -> Option<bool> {
        if self.is_bool() {
            Some((self.0 & 1) != 0)
        } else {
            None
        }
    }

    #[inline(always)]
    pub const fn is_symbol(self) -> bool {
        (self.0 & ETAG_MASK) == ETAG_SYMBOL
    }

    #[inline(always)]
    pub const fn as_symbol(self) -> Option<SymbolId> {
        if self.is_symbol() {
            Some(SymbolId((self.0 & PAYLOAD_MASK_32) as u32))
        } else {
            None
        }
    }

    #[inline(always)]
    pub const fn is_host_cap(self) -> bool {
        (self.0 & ETAG_MASK) == ETAG_HOST_CAP
    }

    #[inline(always)]
    pub const fn as_host_cap(self) -> Option<HostCap> {
        if self.is_host_cap() {
            Some(HostCap((self.0 & PAYLOAD_MASK_32) as u32))
        } else {
            None
        }
    }

    #[inline(always)]
    pub const fn is_pointer(self) -> bool {
        self.0 >= FIRST_PTR_BITS
    }

    #[inline(always)]
    pub const fn is_string(self) -> bool {
        (self.0 & PTAG_MASK) == PTAG_STRING
    }

    #[inline(always)]
    pub const fn is_bigint(self) -> bool {
        (self.0 & PTAG_MASK) == PTAG_BIGINT
    }

    #[inline(always)]
    pub const fn is_object(self) -> bool {
        (self.0 & PTAG_MASK) == PTAG_OBJECT
    }

    #[inline(always)]
    pub const fn is_cell(self) -> bool {
        (self.0 & PTAG_MASK) == PTAG_CELL
    }

    #[inline(always)]
    pub const fn as_ptr(self) -> Option<HeapPtr32> {
        if self.is_pointer() {
            HeapPtr32::try_new((self.0 & PAYLOAD_MASK_32) as u32)
        } else {
            None
        }
    }
}

impl core::fmt::Debug for Value {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        if let Some(n) = self.as_f64() {
            write!(f, "Number({n})")
        } else if self.is_undefined() {
            write!(f, "Undefined")
        } else if self.is_null() {
            write!(f, "Null")
        } else if self.is_empty() {
            write!(f, "Empty")
        } else if let Some(b) = self.as_bool() {
            write!(f, "Bool({b})")
        } else if let Some(s) = self.as_symbol() {
            write!(f, "Symbol({})", s.0)
        } else if let Some(c) = self.as_host_cap() {
            write!(f, "HostCap({})", c.0)
        } else if self.is_string() {
            write!(f, "String(0x{:x})", self.0 as u32)
        } else if self.is_bigint() {
            write!(f, "BigInt(0x{:x})", self.0 as u32)
        } else if self.is_object() {
            write!(f, "Object(0x{:x})", self.0 as u32)
        } else {
            write!(f, "Cell(0x{:x})", self.0 as u32)
        }
    }
}

/// 32-bit compressed heap-slot value (Hermes `HermesValue32`-style).
///
/// Low 3 bits encode the primary tag (free because all heap offsets are 8-byte aligned):
/// - `0b000` (0): `Object(HeapPtr32)`
/// - `0b001` (1): `String(HeapPtr32)`
/// - `0b010` (2): `BigInt(HeapPtr32)`
/// - `0b011` (3): `BoxedDouble(HeapPtr32)`
/// - `0b100` (4): `SmallInt(i32)` — signed 29-bit integer in bits `31..3` (`[-2^28, 2^28 - 1]`)
/// - `0b101` (5): `Cell(HeapPtr32)` — internal heap record (env/shape/etc.)
/// - `0b110` (6): `Symbol(u28)` if bit 3 == 0, `HostCap(u28)` if bit 3 == 1
/// - `0b111` (7): `Immediate`: `0 = Empty`, `1 = Undefined`, `2 = Null`, `3 = False`, `4 = True`
#[repr(transparent)]
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct SmallValue(pub u32);

pub const STAG_MASK: u32 = 0b111;
pub const STAG_OBJECT: u32 = 0;
pub const STAG_STRING: u32 = 1;
pub const STAG_BIGINT: u32 = 2;
pub const STAG_BOXED_DOUBLE: u32 = 3;
pub const STAG_SMI: u32 = 4;
pub const STAG_CELL: u32 = 5;
pub const STAG_SYM_OR_CAP: u32 = 6;
pub const STAG_IMMEDIATE: u32 = 7;

pub const SMI_MIN: i32 = -(1 << 28);
pub const SMI_MAX: i32 = (1 << 28) - 1;
pub const MAX_SMALL_ID: u32 = (1 << 28) - 1;

impl SmallValue {
    pub const EMPTY: Self = Self(STAG_IMMEDIATE);
    pub const UNDEFINED: Self = Self((1 << 3) | STAG_IMMEDIATE);
    pub const NULL: Self = Self((2 << 3) | STAG_IMMEDIATE);
    pub const FALSE: Self = Self((3 << 3) | STAG_IMMEDIATE);
    pub const TRUE: Self = Self((4 << 3) | STAG_IMMEDIATE);

    #[inline(always)]
    pub const fn tag(self) -> u32 {
        self.0 & STAG_MASK
    }

    /// Returns `true` iff this `SmallValue` uses a canonical encoding (i.e. non-Immediate, or one
    /// of the five defined immediates `EMPTY..=TRUE`). Verified by Aristotle (`ibex3-value-encoding`).
    #[inline(always)]
    pub const fn is_canonical(self) -> bool {
        self.tag() != STAG_IMMEDIATE || (self.0 >> 3) <= 4
    }

    #[inline(always)]
    pub const fn from_object(ptr: HeapPtr32) -> Self {
        debug_assert!((ptr.0 & 7) == 0);
        Self(ptr.0 | STAG_OBJECT)
    }

    #[inline(always)]
    pub const fn from_string(ptr: HeapPtr32) -> Self {
        debug_assert!((ptr.0 & 7) == 0);
        Self(ptr.0 | STAG_STRING)
    }

    #[inline(always)]
    pub const fn from_bigint(ptr: HeapPtr32) -> Self {
        debug_assert!((ptr.0 & 7) == 0);
        Self(ptr.0 | STAG_BIGINT)
    }

    #[inline(always)]
    pub const fn from_boxed_double(ptr: HeapPtr32) -> Self {
        debug_assert!((ptr.0 & 7) == 0);
        Self(ptr.0 | STAG_BOXED_DOUBLE)
    }

    #[inline(always)]
    pub const fn from_cell(ptr: HeapPtr32) -> Self {
        debug_assert!((ptr.0 & 7) == 0);
        Self(ptr.0 | STAG_CELL)
    }

    #[inline(always)]
    pub const fn from_smi(n: i32) -> Option<Self> {
        if n >= SMI_MIN && n <= SMI_MAX {
            Some(Self(((n as u32) << 3) | STAG_SMI))
        } else {
            None
        }
    }

    /// Try encoding an `f64` as a 29-bit `SmallInt` (rejecting `-0.0`, NaN, Inf, fractions, and out-of-range).
    #[inline(always)]
    pub fn try_from_f64_smi(n: f64) -> Option<Self> {
        let i = n as i32;
        if (i as f64) == n && !(i == 0 && n.is_sign_negative()) {
            Self::from_smi(i)
        } else {
            None
        }
    }

    #[inline(always)]
    pub const fn from_symbol(sym: SymbolId) -> Self {
        debug_assert!(sym.0 <= MAX_SMALL_ID);
        Self((sym.0 << 4) | STAG_SYM_OR_CAP)
    }

    #[inline(always)]
    pub const fn from_host_cap(cap: HostCap) -> Self {
        debug_assert!(cap.0 <= MAX_SMALL_ID);
        Self((cap.0 << 4) | 0b1000 | STAG_SYM_OR_CAP)
    }

    #[inline(always)]
    pub const fn is_pointer(self) -> bool {
        let t = self.tag();
        t <= STAG_BOXED_DOUBLE || t == STAG_CELL
    }

    #[inline(always)]
    pub const fn is_boxed_double(self) -> bool {
        self.tag() == STAG_BOXED_DOUBLE
    }

    #[inline(always)]
    pub const fn is_symbol(self) -> bool {
        self.tag() == STAG_SYM_OR_CAP && (self.0 & 0b1000) == 0
    }

    #[inline(always)]
    pub const fn as_ptr(self) -> Option<HeapPtr32> {
        if self.is_pointer() {
            Some(HeapPtr32(self.0 & !STAG_MASK))
        } else {
            None
        }
    }

    #[inline(always)]
    pub const fn as_smi(self) -> Option<i32> {
        if self.tag() == STAG_SMI {
            Some((self.0 as i32) >> 3)
        } else {
            None
        }
    }

    /// Unpack a non-`BoxedDouble` `SmallValue` directly into a 64-bit register `Value`.
    /// Returns `Err(HeapPtr32)` when the slot holds a `BoxedDouble` that must be read from the cage.
    #[inline(always)]
    pub fn unpack_inline(self) -> Result<Value, HeapPtr32> {
        match self.tag() {
            STAG_OBJECT => Ok(Value::from_object(HeapPtr32(self.0 & !STAG_MASK))),
            STAG_STRING => Ok(Value::from_string(HeapPtr32(self.0 & !STAG_MASK))),
            STAG_BIGINT => Ok(Value::from_bigint(HeapPtr32(self.0 & !STAG_MASK))),
            STAG_BOXED_DOUBLE => Err(HeapPtr32(self.0 & !STAG_MASK)),
            STAG_SMI => Ok(Value::from_i32((self.0 as i32) >> 3)),
            STAG_CELL => Ok(Value::from_cell(HeapPtr32(self.0 & !STAG_MASK))),
            STAG_SYM_OR_CAP => {
                let id = self.0 >> 4;
                if (self.0 & 0b1000) == 0 {
                    Ok(Value::from_symbol(SymbolId(id)))
                } else {
                    Ok(Value::from_host_cap(HostCap(id)))
                }
            }
            _ => match self.0 >> 3 {
                0 => Ok(Value::EMPTY),
                1 => Ok(Value::UNDEFINED),
                2 => Ok(Value::NULL),
                3 => Ok(Value::FALSE),
                _ => Ok(Value::TRUE),
            },
        }
    }

    /// Pack a `Value` into a `SmallValue` if it does not require allocating a `BoxedDouble`.
    /// Returns `Err(f64)` when the caller must allocate a `BoxedDouble` cell on the heap (GC safepoint!).
    #[inline(always)]
    pub fn try_pack_inline(v: Value) -> Result<Self, f64> {
        if v.is_number() {
            let n = v.as_f64_unchecked();
            if let Some(sv) = Self::try_from_f64_smi(n) {
                Ok(sv)
            } else {
                Err(n)
            }
        } else if v.is_object() {
            Ok(Self::from_object(HeapPtr32::new(v.0 as u32)))
        } else if v.is_string() {
            Ok(Self::from_string(HeapPtr32::new(v.0 as u32)))
        } else if v.is_bigint() {
            Ok(Self::from_bigint(HeapPtr32::new(v.0 as u32)))
        } else if v.is_cell() {
            Ok(Self::from_cell(HeapPtr32::new(v.0 as u32)))
        } else if v.is_undefined() {
            Ok(Self::UNDEFINED)
        } else if v.is_null() {
            Ok(Self::NULL)
        } else if v.is_empty() {
            Ok(Self::EMPTY)
        } else if let Some(b) = v.as_bool() {
            Ok(if b { Self::TRUE } else { Self::FALSE })
        } else if let Some(sym) = v.as_symbol() {
            Ok(Self::from_symbol(sym))
        } else if let Some(cap) = v.as_host_cap() {
            Ok(Self::from_host_cap(cap))
        } else {
            Ok(Self::UNDEFINED)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nan_box_numbers_and_specials() {
        for n in [
            0.0,
            -0.0,
            1.0,
            -1.0,
            42.5,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::MAX,
            f64::MIN,
            f64::MIN_POSITIVE,
            f64::from_bits(1),
        ] {
            let v = Value::from_f64(n);
            assert!(v.is_number(), "expected number for {n}");
            assert!(!v.is_pointer());
            assert!(!v.is_host_cap());
            assert_eq!(v.as_f64().unwrap().to_bits(), n.to_bits());
        }

        // Signaling & negative NaNs canonicalize below FIRST_TAG_BITS
        for raw_nan in [
            0x7ff8_0000_0000_0001u64,
            0x7ff0_0000_0000_0001u64,
            0xffff_ffff_ffff_ffffu64,
            0xfff9_1234_5678_9abcu64,
        ] {
            let v = Value::from_f64(f64::from_bits(raw_nan));
            assert!(v.is_number());
            assert!(!v.is_host_cap());
            assert!(!v.is_pointer());
            assert_eq!(v.raw(), CANONICAL_NAN_BITS);
        }
    }

    #[test]
    fn all_value_tags_are_disjoint() {
        let samples = [
            Value::from_f64(0.0),
            Value::from_f64(-0.0),
            Value::NAN,
            Value::EMPTY,
            Value::UNDEFINED,
            Value::NULL,
            Value::FALSE,
            Value::TRUE,
            Value::from_symbol(SymbolId(7)),
            Value::from_host_cap(HostCap(99)),
            Value::from_string(HeapPtr32::new(16)),
            Value::from_bigint(HeapPtr32::new(24)),
            Value::from_object(HeapPtr32::new(32)),
            Value::from_cell(HeapPtr32::new(40)),
        ];
        for (i, &a) in samples.iter().enumerate() {
            for (j, &b) in samples.iter().enumerate() {
                if i != j {
                    assert_ne!(a, b);
                }
            }
        }
        assert_eq!(Value::from_host_cap(HostCap(99)).as_host_cap(), Some(HostCap(99)));
        assert_eq!(Value::from_symbol(SymbolId(7)).as_symbol(), Some(SymbolId(7)));
        assert_eq!(Value::from_object(HeapPtr32::new(32)).as_ptr(), Some(HeapPtr32::new(32)));
    }

    #[test]
    fn small_value_round_trip_and_neg_zero_boxes() {
        for n in [0, 1, -1, 42, SMI_MIN, SMI_MAX] {
            let v = Value::from_i32(n);
            let sv = SmallValue::try_pack_inline(v).expect("fits in smi");
            assert_eq!(sv.as_smi(), Some(n));
            assert_eq!(sv.unpack_inline().unwrap(), v);
        }
        // -0.0, fractions, NaN, out-of-range ints must require BoxedDouble
        for n in [-0.0, 1.5, f64::NAN, f64::INFINITY, (SMI_MAX as f64) + 1.0, (SMI_MIN as f64) - 1.0] {
            assert!(SmallValue::try_pack_inline(Value::from_f64(n)).is_err());
        }
        // Immediates, symbols, HostCap, and heap pointers round-trip inline
        for v in [
            Value::EMPTY,
            Value::UNDEFINED,
            Value::NULL,
            Value::FALSE,
            Value::TRUE,
            Value::from_symbol(SymbolId(12345)),
            Value::from_host_cap(HostCap(54321)),
            Value::from_object(HeapPtr32::new(0x12340)),
            Value::from_string(HeapPtr32::new(0x23450)),
            Value::from_bigint(HeapPtr32::new(0x34560)),
            Value::from_cell(HeapPtr32::new(0x45670)),
        ] {
            let sv = SmallValue::try_pack_inline(v).expect("inline");
            assert_eq!(sv.unpack_inline().unwrap(), v);
        }
        let bd = SmallValue::from_boxed_double(HeapPtr32::new(0x880));
        assert!(bd.is_pointer());
        assert!(bd.is_boxed_double());
        assert_eq!(bd.unpack_inline(), Err(HeapPtr32::new(0x880)));
    }

    #[test]
    fn aristotle_canonical_immediate_and_alignment_hardening() {
        // Non-canonical immediate slot (Aristotle counterexample SmallValue(47)):
        let non_canon = SmallValue(47);
        assert_eq!(non_canon.tag(), STAG_IMMEDIATE);
        assert!(!non_canon.is_canonical());
        for canon in [
            SmallValue::EMPTY,
            SmallValue::UNDEFINED,
            SmallValue::NULL,
            SmallValue::FALSE,
            SmallValue::TRUE,
        ] {
            assert!(canon.is_canonical());
            let unpacked = canon.unpack_inline().unwrap();
            assert_eq!(SmallValue::try_pack_inline(unpacked).unwrap(), canon);
        }
        assert!(HeapPtr32::try_new(1).is_none());
        assert!(HeapPtr32::try_new(7).is_none());
        let p16 = HeapPtr32::try_new(16).expect("16 is 8-byte aligned");
        assert_eq!(p16, HeapPtr32::new(16));
        assert_eq!(p16.raw(), 16);
        assert_eq!(p16.offset(), 16);
        assert!(p16.is_aligned());
        assert_eq!(unsafe { HeapPtr32::new_unchecked(24) }, HeapPtr32::new(24));

        // Forged unaligned pointer Value is rejected by Value::as_ptr.
        assert!(Value(PTAG_OBJECT | 1).as_ptr().is_none());

        // Valid aligned object Value packs and round-trips cleanly.
        let raw_obj = Value(PTAG_OBJECT | 16);
        let packed = SmallValue::try_pack_inline(raw_obj).unwrap();
        assert_eq!(packed.tag(), STAG_OBJECT);
        assert_eq!(packed.unpack_inline().unwrap(), raw_obj);
    }

    #[test]
    #[should_panic(expected = "HeapPtr32 offset must be 8-byte aligned")]
    fn heap_ptr32_new_panics_on_unaligned() {
        let _ = HeapPtr32::new(1);
    }

    #[test]
    #[should_panic(expected = "HeapPtr32 offset must be 8-byte aligned")]
    fn try_pack_inline_panics_on_forged_unaligned_pointer() {
        let _ = SmallValue::try_pack_inline(Value(PTAG_OBJECT | 1));
    }
}
