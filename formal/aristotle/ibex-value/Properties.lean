module

public import Spec.Rust
public import SepLogic.Public
public import Spec.IbexValue.Model

/-!
# Public contracts for `crates/ibex-value/src/lib.rs`

Each contract is a `Property` of the compiled crate (release profile, x86-64). Calls are
partial-correctness claims: a call has no undefined behaviour, does not panic, and, if it
returns, its result satisfies the stated condition.
-/

@[expose] public section
namespace Spec.IbexValue
open Iris Iris.BI Rust2Lean.Public
open scoped MiniRust.SepLogic

section Values
variable {PROP : Type} [BI PROP] (S : Vocab PROP)

/-- A one-field struct holding the integer `n`: `Value(n)`, `SmallValue(n)`, `HeapPtr32(n)`,
`SymbolId(n)` or `HostCap(n)`. -/
def structVal (n : ℕ) : S.Value := S.tupleVal [S.intVal n]

/-- `None` -/
def optNone : S.Value := S.variantVal 0 S.unitVal

/-- `Some(v)` -/
def optSome (v : S.Value) : S.Value := S.variantVal 1 (S.tupleVal [v])

/-- `Ok(v)` -/
def resOk (v : S.Value) : S.Value := S.variantVal 0 (S.tupleVal [v])

end Values

/-! ## (1) The tag predicates of `Value` are pairwise disjoint -/

/-- The eleven tag predicates of `Value`. -/
inductive ValueTagPredicate
  | is_number | is_empty | is_undefined | is_null | is_bool | as_symbol | as_host_cap
  | is_string | is_bigint | is_object | is_cell
  deriving DecidableEq, Repr

/-- The Rust method of each predicate. -/
def ValueTagPredicate.fn : ValueTagPredicate → RustFn
  | .is_number => Mir.Fn.«ibex_value::Value::is_number»
  | .is_empty => Mir.Fn.«ibex_value::Value::is_empty»
  | .is_undefined => Mir.Fn.«ibex_value::Value::is_undefined»
  | .is_null => Mir.Fn.«ibex_value::Value::is_null»
  | .is_bool => Mir.Fn.«ibex_value::Value::is_bool»
  | .as_symbol => Mir.Fn.«ibex_value::Value::as_symbol»
  | .as_host_cap => Mir.Fn.«ibex_value::Value::as_host_cap»
  | .is_string => Mir.Fn.«ibex_value::Value::is_string»
  | .is_bigint => Mir.Fn.«ibex_value::Value::is_bigint»
  | .is_object => Mir.Fn.«ibex_value::Value::is_object»
  | .is_cell => Mir.Fn.«ibex_value::Value::is_cell»

/-- What a predicate returns when it does not recognise its argument: `false`, or `None` for
`as_symbol` and `as_host_cap`. -/
def ValueTagPredicate.rejected {PROP : Type} [BI PROP] (S : Vocab PROP) :
    ValueTagPredicate → S.Value
  | .as_symbol | .as_host_cap => optNone S
  | _ => S.boolVal false

/--
For every raw `Value`, no two different tag predicates both recognise it: calling one predicate
and then another on the same `Value(raw)` never returns a positive answer (`true`, or `Some(_)`
for `as_symbol` / `as_host_cap`) from both.
-/
def value_tag_predicates_disjoint : Property := fun S =>
  -- For any two different predicates `p` and `q`
  ∀ (p q : ValueTagPredicate), p ≠ q →
  -- and any raw bits of a `Value`,
  ∀ (raw : ℕ), raw < 2 ^ 64 →
    -- PRECONDITIONS
    -- (none: no memory is involved)
    -- calling `p` on `Value(raw)` does not panic; on return with `a`,
    ⊢ S.call p.fn [(structVal S raw, S.argTy p.fn 0)] (S.returns fun a =>
      -- calling `q` on the same `Value(raw)` does not panic; on return with `b`,
      S.call q.fn [(structVal S raw, S.argTy q.fn 0)] (S.returns fun b =>
        -- POSTCONDITIONS
        -- at least one of the two answers is negative.
        ⌊a = p.rejected S ∨ b = q.rejected S⌋))

/-! ## (2) `Value::from_f64` canonicalises NaNs and never builds a tagged value -/

/--
`Value::from_f64(n)` maps every NaN to `CANONICAL_NAN_BITS` and every other `f64` to its own
bits. The result is always below `FIRST_TAG_BITS` (so `is_number()` holds), and `is_pointer()`,
`is_symbol()` and `is_host_cap()` all return `false` on it.
-/
def value_from_f64_canonical : Property := fun S =>
  -- For any `f64` bit pattern `bits`,
  ∀ (bits : ℕ), bits < 2 ^ 64 →
    -- PRECONDITIONS
    -- (none)
    -- `Value::from_f64` does not panic; on return with `v`,
    ⊢ S.call Mir.Fn.«ibex_value::Value::from_f64»
        [(S.floatVal bits, S.argTy Mir.Fn.«ibex_value::Value::from_f64» 0)] (S.returns fun v => iprop(
      -- POSTCONDITIONS
      -- `v` is `Value(raw)` for some `raw`
      ∃ raw : ℕ, ⌊v = structVal S raw⌋ ∗
        -- that is `CANONICAL_NAN_BITS` when `bits` is any NaN,
        ⌊f64IsNaN bits → raw = CANONICAL_NAN_BITS⌋ ∗
        -- that is `bits` itself otherwise,
        ⌊¬ f64IsNaN bits → raw = bits⌋ ∗
        -- and that lies below `FIRST_TAG_BITS`;
        ⌊raw < FIRST_TAG_BITS⌋ ∗
        -- `v.is_pointer()` does not panic and returns `false`,
        S.call Mir.Fn.«ibex_value::Value::is_pointer»
          [(v, S.argTy Mir.Fn.«ibex_value::Value::is_pointer» 0)]
          (S.returns fun a => ⌊a = S.boolVal false⌋) ∗
        -- `v.is_symbol()` does not panic and returns `false`,
        S.call Mir.Fn.«ibex_value::Value::is_symbol»
          [(v, S.argTy Mir.Fn.«ibex_value::Value::is_symbol» 0)]
          (S.returns fun a => ⌊a = S.boolVal false⌋) ∗
        -- and `v.is_host_cap()` does not panic and returns `false`.
        S.call Mir.Fn.«ibex_value::Value::is_host_cap»
          [(v, S.argTy Mir.Fn.«ibex_value::Value::is_host_cap» 0)]
          (S.returns fun a => ⌊a = S.boolVal false⌋)))

/-! ## (3a) The tag classes of `SmallValue` are pairwise disjoint -/

/--
Every `SmallValue` lies in exactly one tag class (`smallTagClass`), and the methods that
classify a slot agree with it: `tag()` returns the low three bits, `is_boxed_double()` and
`is_symbol()` recognise exactly their class, `is_pointer()` recognises exactly the heap-offset
classes `Object`, `String`, `BigInt`, `BoxedDouble` and `Cell`, and `as_smi()` returns
`Some(_)` exactly for the `SmallInt` class.
-/
def small_value_tag_classes_disjoint : Property := fun S =>
  -- For any raw bits of a `SmallValue`,
  ∀ (raw : ℕ), raw < 2 ^ 32 →
    -- PRECONDITIONS
    -- (none)
    -- `tag()` does not panic and returns `raw & 7`,
    ⊢ iprop(S.call Mir.Fn.«ibex_value::SmallValue::tag»
        [(structVal S raw, S.argTy Mir.Fn.«ibex_value::SmallValue::tag» 0)]
        (S.returns fun v => ⌊v = S.intVal (raw % 8)⌋) ∗
      -- `is_boxed_double()` does not panic and returns whether the class is `BoxedDouble`,
      S.call Mir.Fn.«ibex_value::SmallValue::is_boxed_double»
        [(structVal S raw, S.argTy Mir.Fn.«ibex_value::SmallValue::is_boxed_double» 0)]
        (S.returns fun v =>
          ⌊v = S.boolVal (decide (smallTagClass raw = .boxedDouble))⌋) ∗
      -- `is_symbol()` does not panic and returns whether the class is `Symbol`,
      S.call Mir.Fn.«ibex_value::SmallValue::is_symbol»
        [(structVal S raw, S.argTy Mir.Fn.«ibex_value::SmallValue::is_symbol» 0)]
        (S.returns fun v => ⌊v = S.boolVal (decide (smallTagClass raw = .symbol))⌋) ∗
      -- `is_pointer()` does not panic and returns whether the class holds a heap offset,
      S.call Mir.Fn.«ibex_value::SmallValue::is_pointer»
        [(structVal S raw, S.argTy Mir.Fn.«ibex_value::SmallValue::is_pointer» 0)]
        (S.returns fun v => ⌊v = S.boolVal (decide (smallTagClass raw ∈
          [.object, .string, .bigint, .boxedDouble, .cell]))⌋) ∗
      -- and `as_smi()` does not panic and returns `Some((raw as i32) >> 3)` exactly when
      -- the class is `SmallInt`, and `None` otherwise.
      S.call Mir.Fn.«ibex_value::SmallValue::as_smi»
        [(structVal S raw, S.argTy Mir.Fn.«ibex_value::SmallValue::as_smi» 0)]
        (S.returns fun v => ⌊v = if smallTagClass raw = .smallInt
          then optSome S (S.intVal (smallIntPayload raw)) else optNone S⌋))

/-! ## (3b) `SmallValue::try_from_f64_smi` -/

/--
`SmallValue::try_from_f64_smi(n)` returns `None` for every NaN, both infinities, `-0.0` and
every `f64` that is not exactly an integer in `[SMI_MIN, SMI_MAX]`. For every such integer `n`
it returns `Some(SmallValue(smiBits n))`, and `unpack_inline` of that slot returns
`Ok(Value((n as f64).to_bits()))`, i.e. `Ok(Value::from_i32(n))`.
-/
def try_from_f64_smi_rejects_and_round_trips : Property := fun S =>
  -- Rejection: for any `f64` bit pattern `bits`,
  (∀ (bits : ℕ), bits < 2 ^ 64 →
    -- PRECONDITIONS
    -- (none)
    -- `try_from_f64_smi` does not panic; on return with `v`,
    ⊢ S.call Mir.Fn.«ibex_value::SmallValue::try_from_f64_smi»
        [(S.floatVal bits, S.argTy Mir.Fn.«ibex_value::SmallValue::try_from_f64_smi» 0)]
        (S.returns fun v => iprop(
          -- POSTCONDITIONS
          -- a NaN gives `None`,
          ⌊f64IsNaN bits → v = optNone S⌋ ∗
          -- an infinity gives `None`,
          ⌊f64IsInfinite bits → v = optNone S⌋ ∗
          -- `-0.0` gives `None`,
          ⌊bits = f64NegZero → v = optNone S⌋ ∗
          -- and so does anything that is not exactly an integer in `[SMI_MIN, SMI_MAX]`.
          ⌊(¬ ∃ n : ℤ, SMI_MIN ≤ n ∧ n ≤ SMI_MAX ∧ bits = f64BitsOfInt n) →
            v = optNone S⌋))) ∧
  -- Round trip: for any integer `n` in `[SMI_MIN, SMI_MAX]`,
  (∀ (n : ℤ), SMI_MIN ≤ n → n ≤ SMI_MAX →
    -- PRECONDITIONS
    -- (none)
    -- `try_from_f64_smi(n as f64)` does not panic; on return with `v`,
    ⊢ S.call Mir.Fn.«ibex_value::SmallValue::try_from_f64_smi»
        [(S.floatVal (f64BitsOfInt n),
          S.argTy Mir.Fn.«ibex_value::SmallValue::try_from_f64_smi» 0)]
        (S.returns fun v => iprop(
          -- POSTCONDITIONS
          -- `v` is `Some(SmallValue(smiBits n))`,
          ⌊v = optSome S (structVal S (smiBits n))⌋ ∗
          -- and `unpack_inline` of that slot does not panic and returns
          -- `Ok(Value((n as f64).to_bits()))`.
          S.call Mir.Fn.«ibex_value::SmallValue::unpack_inline»
            [(structVal S (smiBits n),
              S.argTy Mir.Fn.«ibex_value::SmallValue::unpack_inline» 0)]
            (S.returns fun r => ⌊r = resOk S (structVal S (f64BitsOfInt n))⌋))))

/-! ## (3c) Round trips through a `SmallValue` slot -/

/--
Every register `Value` that a `SmallValue` slot can hold without a `BoxedDouble` — the
immediates, symbols and host capabilities with identifiers up to `MAX_SMALL_ID`, strings,
BigInts, objects and cells at 8-byte-aligned offsets, and the numbers `n as f64` for integers
`n` in `[SMI_MIN, SMI_MAX]` — is packed by `try_pack_inline` into a non-`BoxedDouble` slot that
`unpack_inline` turns back into exactly the same `Value`.
-/
def small_value_pack_unpack_round_trip : Property := fun S =>
  -- For any register value `w` built by a constructor with a payload that fits a slot,
  ∀ (w : InlineValue), w.Valid →
    -- PRECONDITIONS
    -- (none)
    -- `try_pack_inline(Value(w.bits))` does not panic; on return with `r`,
    ⊢ S.call Mir.Fn.«ibex_value::SmallValue::try_pack_inline»
        [(structVal S w.bits, S.argTy Mir.Fn.«ibex_value::SmallValue::try_pack_inline» 0)]
        (S.returns fun r => iprop(
          -- POSTCONDITIONS
          -- `r` is `Ok(SmallValue(raw))` for some `raw`
          ∃ raw : ℕ, ⌊r = resOk S (structVal S raw)⌋ ∗
            -- whose tag is not `STAG_BOXED_DOUBLE`,
            ⌊raw % 8 ≠ STAG_BOXED_DOUBLE⌋ ∗
            -- and `unpack_inline` of that slot does not panic and returns `Ok(Value(w.bits))`.
            S.call Mir.Fn.«ibex_value::SmallValue::unpack_inline»
              [(structVal S raw, S.argTy Mir.Fn.«ibex_value::SmallValue::unpack_inline» 0)]
              (S.returns fun u => ⌊u = resOk S (structVal S w.bits)⌋)))

/--
The slot-side round trip for every non-`BoxedDouble` `SmallValue`: `unpack_inline` returns
`Ok(Value(bits))`, and `try_pack_inline` of that `Value` returns `Ok` of the original slot.
(This statement is refuted: an `Immediate` slot with `raw >> 3 ≥ 5`, such as `SmallValue(47)`,
unpacks to `Value::TRUE`, which packs back to `SmallValue::TRUE = SmallValue(39)`.)
-/
def small_value_unpack_pack_round_trip : Property := fun S =>
  -- For any raw bits of a `SmallValue` whose class is not `BoxedDouble`,
  ∀ (raw : ℕ), raw < 2 ^ 32 → smallTagClass raw ≠ .boxedDouble →
    -- PRECONDITIONS
    -- (none)
    -- `unpack_inline` does not panic; on return with `r`,
    ⊢ S.call Mir.Fn.«ibex_value::SmallValue::unpack_inline»
        [(structVal S raw, S.argTy Mir.Fn.«ibex_value::SmallValue::unpack_inline» 0)]
        (S.returns fun r => iprop(
          -- POSTCONDITIONS
          -- `r` is `Ok(Value(bits))` for some `bits`,
          ∃ bits : ℕ, ⌊r = resOk S (structVal S bits)⌋ ∗
            -- and `try_pack_inline(Value(bits))` does not panic and returns
            -- `Ok(SmallValue(raw))`.
            S.call Mir.Fn.«ibex_value::SmallValue::try_pack_inline»
              [(structVal S bits, S.argTy Mir.Fn.«ibex_value::SmallValue::try_pack_inline» 0)]
              (S.returns fun r' => ⌊r' = resOk S (structVal S raw)⌋)))

/--
The slot-side round trip for every canonical non-`BoxedDouble` `SmallValue` (an `Immediate`
slot must hold one of the five defined immediates, `raw >> 3 ≤ 4`): `unpack_inline` returns
`Ok(Value(bits))`, and `try_pack_inline` of that `Value` returns `Ok` of the original slot.
-/
def small_value_canonical_unpack_pack_round_trip : Property := fun S =>
  -- For any raw bits of a canonical `SmallValue` whose class is not `BoxedDouble`,
  ∀ (raw : ℕ), raw < 2 ^ 32 → smallTagClass raw ≠ .boxedDouble → SmallCanonical raw →
    -- PRECONDITIONS
    -- (none)
    -- `unpack_inline` does not panic; on return with `r`,
    ⊢ S.call Mir.Fn.«ibex_value::SmallValue::unpack_inline»
        [(structVal S raw, S.argTy Mir.Fn.«ibex_value::SmallValue::unpack_inline» 0)]
        (S.returns fun r => iprop(
          -- POSTCONDITIONS
          -- `r` is `Ok(Value(bits))` for some `bits`,
          ∃ bits : ℕ, ⌊r = resOk S (structVal S bits)⌋ ∗
            -- and `try_pack_inline(Value(bits))` does not panic and returns
            -- `Ok(SmallValue(raw))`.
            S.call Mir.Fn.«ibex_value::SmallValue::try_pack_inline»
              [(structVal S bits, S.argTy Mir.Fn.«ibex_value::SmallValue::try_pack_inline» 0)]
              (S.returns fun r' => ⌊r' = resOk S (structVal S raw)⌋)))

end Spec.IbexValue
