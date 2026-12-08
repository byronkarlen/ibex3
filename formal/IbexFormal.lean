/-
  Formal specification and machine-checked proofs for LLP 0002 Target 1:
  64-bit NaN-boxed `Value` and 32-bit `SmallValue` tag disjointness,
  round-trip soundness, and `HostCap` unforgeability.

  @ref LLP 0002#1-core-principle-verify-what-justifies-unsafe-and-security-not-the-entire-js-library — Target 1
-/

import IbexFormal.Verifier
import IbexFormal.Gc
import IbexFormal.CapSec
import IbexFormal.ShapePic
import IbexFormal.CoreIsa
import IbexFormal.IbexTsSoundness
import IbexFormal.FarkasChecker

namespace IbexFormal

private theorem nat_mul_two_pow_or (a b k : Nat) (hb : b < 2 ^ k) :
    (2 ^ k * a) ||| b = 2 ^ k * a + b := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul_add a hb, Nat.mul_comm (2 ^ k) a,
    Nat.testBit_mul_two_pow]
  by_cases hj : j < k
  · have hnot : ¬(k ≤ j) := by omega
    simp [hj, hnot]
  · have hle : k ≤ j := by omega
    have hlt : b < 2 ^ j := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hle)
    simp [hj, hle, Nat.testBit_lt_two_pow hlt]

private theorem nat_mul_two_pow_add_and_high (a b m k : Nat) (hb : b < 2 ^ k) :
    (2 ^ k * a + b) &&& (2 ^ k * m) = 2 ^ k * (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add a hb, Nat.mul_comm (2 ^ k) m,
    Nat.testBit_mul_two_pow, Nat.mul_comm (2 ^ k) (a &&& m), Nat.testBit_mul_two_pow]
  by_cases hj : j < k
  · have hnot : ¬(k ≤ j) := by omega
    simp [hj, hnot]
  · have hle : k ≤ j := by omega
    simp [hj, hle, Nat.testBit_and]

private theorem u64_tag_or_toNat (tag : UInt64) (a : Nat) (x : UInt32)
    (htag : tag.toNat = 2 ^ 32 * a) :
    (tag ||| x.toUInt64).toNat = 2 ^ 32 * a + x.toNat := by
  rw [UInt64.toNat_or, htag, UInt32.toNat_toUInt64]
  exact nat_mul_two_pow_or a x.toNat 32 x.toNat_lt

private theorem u64_tag_or_and_high (tag mask : UInt64) (a m : Nat) (x : UInt32)
    (htag : tag.toNat = 2 ^ 32 * a) (hmask : mask.toNat = 2 ^ 32 * m) :
    ((tag ||| x.toUInt64) &&& mask).toNat = 2 ^ 32 * (a &&& m) := by
  rw [UInt64.toNat_and, u64_tag_or_toNat tag a x htag, hmask]
  exact nat_mul_two_pow_add_and_high a x.toNat m 32 x.toNat_lt

private theorem u64_tag_or_payload32 (tag : UInt64) (a : Nat) (x : UInt32)
    (htag : tag.toNat = 2 ^ 32 * a) :
    ((tag ||| x.toUInt64) &&& (0x00000000ffffffff : UInt64)).toUInt32 = x := by
  apply UInt32.toNat_inj.mp
  have hlo : ((tag ||| x.toUInt64) &&& (0x00000000ffffffff : UInt64)).toNat = x.toNat := by
    rw [UInt64.toNat_and, u64_tag_or_toNat tag a x htag]
    have hm : (0x00000000ffffffff : UInt64).toNat = 2 ^ 32 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    have hx := x.toNat_lt
    omega
  rw [UInt64.toNat_toUInt32, hlo]
  exact Nat.mod_eq_of_lt x.toNat_lt

def CANONICAL_NAN_BITS : UInt64 := 0x7ff8000000000000
def FIRST_TAG_BITS     : UInt64 := 0xfff9000000000000
def PAYLOAD_MASK_32    : UInt64 := 0x00000000ffffffff

def ETAG_EMPTY         : UInt64 := 0xfff9000000000000
def ETAG_UNDEFINED     : UInt64 := 0xfff9800000000000
def ETAG_NULL          : UInt64 := 0xfffa000000000000
def ETAG_BOOL          : UInt64 := 0xfffa800000000000
def ETAG_SYMBOL        : UInt64 := 0xfffb000000000000
def ETAG_HOST_CAP      : UInt64 := 0xfffb800000000000
def ETAG_MASK          : UInt64 := 0xffff800000000000

def PTAG_STRING        : UInt64 := 0xfffc000000000000
def PTAG_BIGINT        : UInt64 := 0xfffd000000000000
def PTAG_OBJECT        : UInt64 := 0xfffe000000000000
def PTAG_CELL          : UInt64 := 0xffff000000000000
def PTAG_MASK          : UInt64 := 0xffff000000000000
def FIRST_PTR_BITS     : UInt64 := PTAG_STRING

def isNumber  (v : UInt64) : Bool := v < FIRST_TAG_BITS
def isHostCap (v : UInt64) : Bool := (v &&& ETAG_MASK) == ETAG_HOST_CAP
def isSymbol  (v : UInt64) : Bool := (v &&& ETAG_MASK) == ETAG_SYMBOL
def isPointer (v : UInt64) : Bool := v >= FIRST_PTR_BITS
def isObject  (v : UInt64) : Bool := (v &&& PTAG_MASK) == PTAG_OBJECT
def isString  (v : UInt64) : Bool := (v &&& PTAG_MASK) == PTAG_STRING

def mkHostCap (id : UInt32) : UInt64 := ETAG_HOST_CAP ||| id.toUInt64
def mkSymbol  (id : UInt32) : UInt64 := ETAG_SYMBOL   ||| id.toUInt64
def mkObject  (off : UInt32) : UInt64 := PTAG_OBJECT  ||| off.toUInt64
def mkString  (off : UInt32) : UInt64 := PTAG_STRING  ||| off.toUInt64
def getPayload32 (v : UInt64) : UInt32 := (v &&& PAYLOAD_MASK_32).toUInt32

/-- Canonical NaN is recognized as a number, never as a pointer or capability. -/
theorem canonical_nan_is_number :
    isNumber CANONICAL_NAN_BITS = true ∧
    isHostCap CANONICAL_NAN_BITS = false ∧
    isPointer CANONICAL_NAN_BITS = false := by
  decide

/-- No number value (`v < FIRST_TAG_BITS`) can ever forge a `HostCap` or heap pointer. -/
theorem number_cannot_forge_host_cap (v : UInt64) (h : isNumber v = true) :
    isHostCap v = false ∧ isPointer v = false := by
  unfold isNumber isHostCap isPointer FIRST_TAG_BITS ETAG_MASK ETAG_HOST_CAP FIRST_PTR_BITS PTAG_STRING at *
  have hv : v.toNat < (0xfff9000000000000 : UInt64).toNat := by simpa [UInt64.lt_iff_toNat_lt] using h
  have hle : (v &&& (0xffff800000000000 : UInt64)).toNat ≤ v.toNat := by
    rw [UInt64.toNat_and]; exact Nat.and_le_left
  refine ⟨?_, ?_⟩
  · apply beq_false_of_ne
    intro heq
    have := congrArg UInt64.toNat heq
    have hc1 : (0xfff9000000000000 : UInt64).toNat = 0xfff9000000000000 := rfl
    have hc2 : (0xfffb800000000000 : UInt64).toNat = 0xfffb800000000000 := rfl
    omega
  · simp only [decide_eq_false_iff_not, ge_iff_le, UInt64.le_iff_toNat_le]
    have hc1 : (0xfff9000000000000 : UInt64).toNat = 0xfff9000000000000 := rfl
    have hc2 : (0xfffc000000000000 : UInt64).toNat = 0xfffc000000000000 := rfl
    omega

/-- `mkHostCap` always produces a `HostCap` that is disjoint from numbers, symbols, and pointers,
    and preserves its 32-bit capability ID losslessly. -/
theorem host_cap_sound (id : UInt32) :
    isHostCap (mkHostCap id) = true ∧
    isNumber (mkHostCap id) = false ∧
    isSymbol (mkHostCap id) = false ∧
    isPointer (mkHostCap id) = false ∧
    getPayload32 (mkHostCap id) = id := by
  unfold isHostCap isNumber isSymbol isPointer mkHostCap getPayload32
    ETAG_MASK ETAG_HOST_CAP ETAG_SYMBOL FIRST_TAG_BITS FIRST_PTR_BITS PTAG_STRING PAYLOAD_MASK_32
  have hto := u64_tag_or_toNat 0xfffb800000000000 0xfffb8000 id (by decide)
  have hand := u64_tag_or_and_high 0xfffb800000000000 0xffff800000000000 0xfffb8000 0xffff8000 id (by decide) (by decide)
  have hlt := id.toNat_lt
  refine ⟨?_, ?_, ?_, ?_, u64_tag_or_payload32 0xfffb800000000000 0xfffb8000 id (by decide)⟩
  · apply beq_iff_eq.mpr
    apply UInt64.toNat_inj.mp
    rw [hand]; decide
  · simp only [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, hto]
    have hc : (0xfff9000000000000 : UInt64).toNat = 0xfff9000000000000 := rfl
    omega
  · apply beq_false_of_ne
    intro heq
    have hEq := congrArg UInt64.toNat heq
    rw [hand] at hEq
    exact absurd hEq (by decide)
  · simp only [decide_eq_false_iff_not, ge_iff_le, UInt64.le_iff_toNat_le, hto]
    have hc : (0xfffc000000000000 : UInt64).toNat = 0xfffc000000000000 := rfl
    omega

/-- `mkObject` and `mkString` are disjoint from each other, from numbers, and from `HostCap`. -/
theorem ptr_tags_disjoint (a b : UInt32) :
    isObject (mkObject a) = true ∧
    isString (mkObject a) = false ∧
    isHostCap (mkObject a) = false ∧
    isNumber (mkObject a) = false ∧
    mkObject a ≠ mkString b ∧
    getPayload32 (mkObject a) = a := by
  unfold isObject isString isHostCap isNumber mkObject mkString getPayload32
    PTAG_MASK PTAG_OBJECT PTAG_STRING ETAG_MASK ETAG_HOST_CAP FIRST_TAG_BITS PAYLOAD_MASK_32
  have hobj := u64_tag_or_toNat 0xfffe000000000000 0xfffe0000 a (by decide)
  have hstr := u64_tag_or_toNat 0xfffc000000000000 0xfffc0000 b (by decide)
  have hptag := u64_tag_or_and_high 0xfffe000000000000 0xffff000000000000 0xfffe0000 0xffff0000 a (by decide) (by decide)
  have hetag := u64_tag_or_and_high 0xfffe000000000000 0xffff800000000000 0xfffe0000 0xffff8000 a (by decide) (by decide)
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  refine ⟨?_, ?_, ?_, ?_, ?_, u64_tag_or_payload32 0xfffe000000000000 0xfffe0000 a (by decide)⟩
  · apply beq_iff_eq.mpr
    apply UInt64.toNat_inj.mp
    rw [hptag]; decide
  · apply beq_false_of_ne
    intro heq
    have hEq := congrArg UInt64.toNat heq
    rw [hptag] at hEq
    exact absurd hEq (by decide)
  · apply beq_false_of_ne
    intro heq
    have hEq := congrArg UInt64.toNat heq
    rw [hetag] at hEq
    exact absurd hEq (by decide)
  · simp only [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, hobj]
    have hc : (0xfff9000000000000 : UInt64).toNat = 0xfff9000000000000 := rfl
    omega
  · intro heq
    have hEq := congrArg UInt64.toNat heq
    rw [hobj, hstr] at hEq
    omega

-- 32-bit SmallValue tags
def STAG_MASK        : UInt32 := 7
def STAG_OBJECT      : UInt32 := 0
def STAG_STRING      : UInt32 := 1
def STAG_BIGINT      : UInt32 := 2
def STAG_BOXED_DBL   : UInt32 := 3
def STAG_SMI         : UInt32 := 4
def STAG_CELL        : UInt32 := 5
def STAG_SYM_OR_CAP  : UInt32 := 6
def STAG_IMMEDIATE   : UInt32 := 7

def svMkHostCap (id : UInt32) : UInt32 := (id <<< 4) ||| 8 ||| STAG_SYM_OR_CAP
def svMkSymbol  (id : UInt32) : UInt32 := (id <<< 4) ||| STAG_SYM_OR_CAP
def svMkSmi     (n  : UInt32) : UInt32 := (n  <<< 3) ||| STAG_SMI
def svMkObject  (off : UInt32) : UInt32 := off ||| STAG_OBJECT

/-- In 32-bit `SmallValue`, `HostCap`, `Symbol`, `Smi`, and 8-byte-aligned `Object` are pairwise disjoint,
    and 28-bit `HostCap` IDs round-trip losslessly. -/
theorem small_value_host_cap_disjoint (cap sym n off : UInt32)
    (hcap : cap < ((1 : UInt32) <<< 28)) (hoff : (off &&& 7) = 0) :
    svMkHostCap cap ≠ svMkSymbol sym ∧
    svMkHostCap cap ≠ svMkSmi n ∧
    svMkHostCap cap ≠ svMkObject off ∧
    (svMkHostCap cap >>> 4) = cap := by
  unfold svMkHostCap svMkSymbol svMkSmi svMkObject STAG_SYM_OR_CAP STAG_SMI STAG_OBJECT
  have hcap_lt : cap.toNat < 2 ^ 28 := by
    have : cap.toNat < ((1 : UInt32) <<< 28).toNat := by simpa [UInt32.lt_iff_toNat_lt] using hcap
    simpa [UInt32.toNat_shiftLeft] using this
  have hcap_shl : (cap <<< 4).toNat = 2 ^ 4 * cap.toNat := by
    rw [UInt32.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
  have hhc_toNat : ((cap <<< 4) ||| 8 ||| 6).toNat = 2 ^ 4 * cap.toNat + 14 := by
    have h1 : ((cap <<< 4) ||| 8).toNat = 2 ^ 4 * cap.toNat + 8 := by
      rw [UInt32.toNat_or, hcap_shl]
      exact nat_mul_two_pow_or cap.toNat (8 : UInt32).toNat 4 (by decide)
    rw [UInt32.toNat_or, h1]
    have hmul : 2 ^ 4 * cap.toNat + 8 = 2 ^ 3 * (2 * cap.toNat + 1) := by omega
    rw [hmul, nat_mul_two_pow_or (2 * cap.toNat + 1) (6 : UInt32).toNat 3 (by decide)]
    have h6 : (6 : UInt32).toNat = 6 := rfl
    omega
  have hsym_shl : (sym <<< 4).toNat = 2 ^ 4 * (sym.toNat % 2 ^ 28) := by
    rw [UInt32.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
  have hsym_toNat : ((sym <<< 4) ||| 6).toNat = 2 ^ 4 * (sym.toNat % 2 ^ 28) + 6 := by
    rw [UInt32.toNat_or, hsym_shl]; exact nat_mul_two_pow_or _ 6 4 (by omega)
  have hsmi_shl : (n <<< 3).toNat = 2 ^ 3 * (n.toNat % 2 ^ 29) := by
    rw [UInt32.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
  have hsmi_toNat : ((n <<< 3) ||| 4).toNat = 2 ^ 3 * (n.toNat % 2 ^ 29) + 4 := by
    rw [UInt32.toNat_or, hsmi_shl]; exact nat_mul_two_pow_or _ 4 3 (by omega)
  have hoff_mod : off.toNat % 8 = 0 := by
    have h0 := congrArg UInt32.toNat hoff
    rw [UInt32.toNat_and] at h0
    have h7 : (7 : UInt32).toNat = 2 ^ 3 - 1 := by decide
    rw [h7, Nat.and_two_pow_sub_one_eq_mod] at h0
    simpa using h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq; have hEq := congrArg UInt32.toNat heq; rw [hhc_toNat, hsym_toNat] at hEq; omega
  · intro heq; have hEq := congrArg UInt32.toNat heq; rw [hhc_toNat, hsmi_toNat] at hEq; omega
  · intro heq
    have hEq := congrArg UInt32.toNat heq
    rw [hhc_toNat, UInt32.toNat_or] at hEq
    have : off.toNat ||| (0 : UInt32).toNat = off.toNat := by simp
    rw [this] at hEq; omega
  · apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight, hhc_toNat]
    simp [Nat.shiftRight_eq_div_pow]; omega

end IbexFormal
