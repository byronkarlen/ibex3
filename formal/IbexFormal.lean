/-
  Formal specification and machine-checked proofs for LLP 0002 Target 1:
  64-bit NaN-boxed `Value` and 32-bit `SmallValue` tag disjointness,
  round-trip soundness, and `HostCap` unforgeability.

  @ref LLP 0002#1-core-principle-verify-what-justifies-unsafe-and-security-not-the-entire-js-library — Target 1
-/

import Std.Tactic.BVDecide
import IbexFormal.Verifier
import IbexFormal.Gc
import IbexFormal.CapSec
import IbexFormal.ShapePic
import IbexFormal.CoreIsa
import IbexFormal.IbexTsSoundness
import IbexFormal.FarkasChecker

namespace IbexFormal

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
  bv_decide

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
  bv_decide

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
  bv_decide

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
  bv_decide

end IbexFormal
