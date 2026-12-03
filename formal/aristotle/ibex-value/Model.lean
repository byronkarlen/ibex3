module

public import Mathlib

/-!
# Mathematical vocabulary for `crates/ibex-value/src/lib.rs`

Independent definitions, written from the Rust source, that the public contracts in
`Spec.IbexValue.Properties` are stated with. A `Value(pub u64)` is described by its raw bits
`raw : ℕ` with `raw < 2 ^ 64`, a `SmallValue(pub u32)` by its raw bits `raw < 2 ^ 32`, and an
`f64` by its IEEE-754 binary64 bit pattern `bits < 2 ^ 64` (what `f64::to_bits` returns).
-/

@[expose] public section
namespace Spec.IbexValue

/-! ## Constants of `lib.rs` -/

/-- `CANONICAL_NAN_BITS` -/
def CANONICAL_NAN_BITS : ℕ := 0x7ff8000000000000
/-- `FIRST_TAG_BITS`: every `Value` with `raw < FIRST_TAG_BITS` is a number. -/
def FIRST_TAG_BITS : ℕ := 0xfff9000000000000
/-- `ETAG_EMPTY` (= `Value::EMPTY.0`) -/
def ETAG_EMPTY : ℕ := 0xfff9000000000000
/-- `ETAG_UNDEFINED` (= `Value::UNDEFINED.0`) -/
def ETAG_UNDEFINED : ℕ := 0xfff9800000000000
/-- `ETAG_NULL` (= `Value::NULL.0`) -/
def ETAG_NULL : ℕ := 0xfffa000000000000
/-- `ETAG_BOOL` (= `Value::FALSE.0`; `Value::TRUE.0` is `ETAG_BOOL + 1`) -/
def ETAG_BOOL : ℕ := 0xfffa800000000000
/-- `ETAG_SYMBOL` -/
def ETAG_SYMBOL : ℕ := 0xfffb000000000000
/-- `ETAG_HOST_CAP` -/
def ETAG_HOST_CAP : ℕ := 0xfffb800000000000
/-- `PTAG_STRING` -/
def PTAG_STRING : ℕ := 0xfffc000000000000
/-- `PTAG_BIGINT` -/
def PTAG_BIGINT : ℕ := 0xfffd000000000000
/-- `PTAG_OBJECT` -/
def PTAG_OBJECT : ℕ := 0xfffe000000000000
/-- `PTAG_CELL` -/
def PTAG_CELL : ℕ := 0xffff000000000000
/-- `SMI_MIN` -/
def SMI_MIN : ℤ := -(2 ^ 28)
/-- `SMI_MAX` -/
def SMI_MAX : ℤ := 2 ^ 28 - 1
/-- `MAX_SMALL_ID` -/
def MAX_SMALL_ID : ℕ := 2 ^ 28 - 1
/-- `STAG_BOXED_DOUBLE` -/
def STAG_BOXED_DOUBLE : ℕ := 3

/-! ## IEEE-754 binary64 bit patterns -/

/-- The `f64` with bit pattern `bits` is a NaN (any sign, quiet bit and payload): its exponent
field is all ones and its significand field is not zero. -/
def f64IsNaN (bits : ℕ) : Prop := 0x7ff0000000000000 < bits % 2 ^ 63

instance (bits : ℕ) : Decidable (f64IsNaN bits) := inferInstanceAs (Decidable (_ < _))

/-- The `f64` with bit pattern `bits` is `+∞` or `-∞`. -/
def f64IsInfinite (bits : ℕ) : Prop := bits % 2 ^ 63 = 0x7ff0000000000000

instance (bits : ℕ) : Decidable (f64IsInfinite bits) := inferInstanceAs (Decidable (_ = _))

/-- The bit pattern of `-0.0`. -/
def f64NegZero : ℕ := 2 ^ 63

/-- The bit pattern of the `f64` whose value is exactly the integer `k`, for `|k| < 2 ^ 53`
(every such integer is exactly representable): `0` for `k = 0`; otherwise the sign bit, the
biased exponent `⌊log₂ |k|⌋ + 1023` and the bits of `|k|` below its leading one as the
significand field. This is `(k as f64).to_bits()`. -/
def f64BitsOfInt (k : ℤ) : ℕ :=
  if k = 0 then 0 else
    (if k < 0 then 2 ^ 63 else 0) + (Nat.log2 k.natAbs + 1023) * 2 ^ 52 +
      (k.natAbs - 2 ^ Nat.log2 k.natAbs) * 2 ^ (52 - Nat.log2 k.natAbs)

/-! ## `SmallValue` encodings -/

/-- The raw bits of `SmallValue::from_smi(n)` for `n` in `[SMI_MIN, SMI_MAX]`:
`((n as u32) << 3) | STAG_SMI`, i.e. `8 * n + 4` modulo `2 ^ 32`. -/
def smiBits (n : ℤ) : ℕ := ((8 * n + 4) % 2 ^ 32).toNat

/-- The integer a `SmallInt` slot holds: `(raw as i32) >> 3`, the signed 29-bit value in
bits `31..3`. -/
def smallIntPayload (raw : ℕ) : ℤ :=
  (if raw < 2 ^ 31 then (raw : ℤ) else (raw : ℤ) - 2 ^ 32) / 8

/-- The tag classes of a `SmallValue`, as documented on the type: the primary tag in the low
three bits (`tag()`), with tag `6` split by bit 3 into `Symbol` and `HostCap`. -/
inductive SmallTagClass
  | object | string | bigint | boxedDouble | smallInt | cell | symbol | hostCap | immediate
  deriving DecidableEq, Repr

/-- The tag class of the `SmallValue` with raw bits `raw`. Being a function of `raw`, it puts
every `SmallValue` in exactly one class. -/
def smallTagClass (raw : ℕ) : SmallTagClass :=
  match raw % 8 with
  | 0 => .object
  | 1 => .string
  | 2 => .bigint
  | 3 => .boxedDouble
  | 4 => .smallInt
  | 5 => .cell
  | 6 => if raw / 8 % 2 = 0 then .symbol else .hostCap
  | _ => .immediate

/-- A `SmallValue` is a canonical encoding: an `Immediate` slot holds one of the five defined
immediates (`0 = Empty` … `4 = True`, i.e. `raw >> 3 ≤ 4`); every other class is canonical. -/
def SmallCanonical (raw : ℕ) : Prop :=
  smallTagClass raw = .immediate → raw / 8 ≤ 4

/-! ## Register values that fit a `SmallValue` slot without boxing -/

/-- A register `Value` as its public constructors build it, for the kinds a `SmallValue` slot
stores without allocating a `BoxedDouble`. -/
inductive InlineValue
  /-- `Value::EMPTY` -/
  | empty
  /-- `Value::UNDEFINED` -/
  | undefined
  /-- `Value::NULL` -/
  | null
  /-- `Value::from_bool(b)` (`Value::FALSE` / `Value::TRUE`) -/
  | bool (b : Bool)
  /-- `Value::from_symbol(SymbolId(id))` -/
  | symbol (id : ℕ)
  /-- `Value::from_host_cap(HostCap(id))` -/
  | hostCap (id : ℕ)
  /-- `Value::from_string(HeapPtr32(ptr))` -/
  | string (ptr : ℕ)
  /-- `Value::from_bigint(HeapPtr32(ptr))` -/
  | bigint (ptr : ℕ)
  /-- `Value::from_object(HeapPtr32(ptr))` -/
  | object (ptr : ℕ)
  /-- `Value::from_cell(HeapPtr32(ptr))` -/
  | cell (ptr : ℕ)
  /-- `Value::from_i32(n)`, equivalently `Value::from_f64(n as f64)` -/
  | smallInt (n : ℤ)

/-- The payload fits the `SmallValue` encoding: identifiers are at most `MAX_SMALL_ID`, heap
offsets are 8-byte aligned `u32`s (as `HeapPtr32::new` requires), and integers lie in
`[SMI_MIN, SMI_MAX]`. -/
def InlineValue.Valid : InlineValue → Prop
  | .empty | .undefined | .null | .bool _ => True
  | .symbol id | .hostCap id => id ≤ MAX_SMALL_ID
  | .string p | .bigint p | .object p | .cell p => p < 2 ^ 32 ∧ p % 8 = 0
  | .smallInt n => SMI_MIN ≤ n ∧ n ≤ SMI_MAX

/-- The raw bits of the register `Value` built by the constructor. -/
def InlineValue.bits : InlineValue → ℕ
  | .empty => ETAG_EMPTY
  | .undefined => ETAG_UNDEFINED
  | .null => ETAG_NULL
  | .bool b => ETAG_BOOL + if b then 1 else 0
  | .symbol id => ETAG_SYMBOL + id
  | .hostCap id => ETAG_HOST_CAP + id
  | .string p => PTAG_STRING + p
  | .bigint p => PTAG_BIGINT + p
  | .object p => PTAG_OBJECT + p
  | .cell p => PTAG_CELL + p
  | .smallInt n => f64BitsOfInt n

end Spec.IbexValue
