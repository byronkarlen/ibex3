module

public import GenNumeric.Public
public import C2lean.Public
public import Spec.AotLoopModel

open scoped C2lean

@[expose] public section

/-!
# Public contract of `ibex_aot_fn_0` in `repro/generated/numeric.c`

`ibex_aot_fn_0(vm, fp, out_ret)` is the C code `ibex-aot` emits for the bytecode loop

```
loop_top: MulN r3, r0, r0 ; AddN r2, r2, r3 ; IncAndJLessN r0, r1 -> loop_top ; Ret r2
```

(registers `r0 = i`, `r1 = lim`, `r2 = s`, `r3 = t`).  The contract below says: when the
function is called on a VM whose fuel budget is positive, with number-valued `i`, `lim`, `s`,
it executes without undefined behaviour and, if it returns, its result is exactly what the
step-by-step reference semantics `RunsTo numericBody` (one fuel unit per taken backedge, refills
from the runtime) produces: either a normal exit (`DISPATCH_OK`, the result `s` in `*out_ret`, the
remaining budget in `vm->fuel_budget_left`) or an OutOfFuel pause (`DISPATCH_BUDGET`, the
registers spilled to `fp->regs`, `vm->cur_ip = fm->code + 0`, `vm->fuel_budget_left = 0`).
-/

open Iris Iris.BI C2lean.Public Ctype
open integerBaseType integerType basicType ctype
open object_value loaded_value pointer_value

namespace IbexAotSpec.GenNumeric

/-- `uint32_t` -/
abbrev tU32 : ctype := Basic (Integer (Unsigned Int_))
/-- `uint64_t` -/
abbrev tU64 : ctype := Basic (Integer (Unsigned Long))
/-- `uint8_t *` -/
abbrev tU8p : ctype := Pointer (Basic (Integer (Unsigned Ichar)))
/-- `uint64_t *` -/
abbrev tU64p : ctype := Pointer (Basic (Integer (Unsigned Long)))
/-- `FuncExecMeta *` -/
abbrev tFmp : ctype := Pointer (Struct "__cerb.FuncExecMeta")
/-- `CallFrame *` -/
abbrev tFramep : ctype := Pointer (Struct "CallFrame")
/-- `Pic4 *` -/
abbrev tPicp : ctype := Pointer (Struct "__cerb.Pic4")

/-- A stored `uint64_t` / `uint32_t` value. -/
abbrev intVal (n : ℤ) : loaded_value := LVspecified (OVinteger n)
/-- A stored pointer value. -/
abbrev ptrVal (p : pointer_value) : loaded_value := LVspecified (OVpointer p)

/-- The loop state denoted by the four registers on entry (NaN-boxed doubles). -/
def initState (r0 r1 r2 r3 : UInt64) : NumericState :=
  ⟨Float.ofBits r0, Float.ofBits r1, Float.ofBits r2, Float.ofBits r3⟩

/-- The four registers `fp->regs[0..3]`, an owned array of `uint64_t`. -/
def regsArray {PROP : Type} [BI PROP] (S : Vocab PROP) (regs : location)
    (xs : List UInt64) : PROP :=
  S.array regs tU64 f_LVspecified_OVinteger 1 (xs.map fun x => (x.toNat : ℤ))

/-- Read-only resources the function borrows and always gives back unchanged:
`vm->funcs` (= `fm`), `vm->cage_base`, `fm->code`, `fm->ics`, `fp->regs`. -/
def borrowed {PROP : Type} [BI PROP] (S : Vocab PROP) (vm fp fm code regs : location)
    (ics cage : pointer_value) (qv qm qr : ℚ) : PROP :=
  iprop(S.points_to (S.member_shift vm "VmState" "funcs") tFmp qv (ptrVal fm) ∗
    S.points_to (S.member_shift vm "VmState" "cage_base") tU8p qv (ptrVal cage) ∗
    S.points_to (S.member_shift fm "__cerb.FuncExecMeta" "code") tU8p qm (ptrVal code) ∗
    S.points_to (S.member_shift fm "__cerb.FuncExecMeta" "ics") tPicp qm (ptrVal ics) ∗
    S.points_to (S.member_shift fp "CallFrame" "regs") tU64p qr (ptrVal regs))

/-- What the caller gets back on a normal exit with final state `st` and fuel `f`:
`*out_ret = canonBits st.s`, `vm->fuel_budget_left = f.budget`, the refill oracle advanced to
`f.refills`, and everything else unchanged. -/
def doneRes {PROP : Type} [BI PROP] (S : Vocab PROP) (Oracle : ℕ → PROP)
    (vm fp out_ret fm code regs : location) (ics cage : pointer_value) (qv qm qr : ℚ)
    (vfp vip vpr vpi : loaded_value) (r0 r1 r2 r3 : UInt64)
    (st : NumericState) (f : Fuel) : PROP :=
  iprop(S.points_to (S.member_shift vm "VmState" "fuel_budget_left") tU32 1 (intVal f.budget) ∗
    S.points_to out_ret tU64 1 (intVal (canonBits st.s).toNat) ∗
    Oracle f.refills ∗
    regsArray S regs [r0, r1, r2, r3] ∗
    S.points_to (S.member_shift vm "VmState" "fp") tFramep 1 vfp ∗
    S.points_to (S.member_shift vm "VmState" "cur_ip") tU8p 1 vip ∗
    S.points_to (S.member_shift vm "VmState" "paused_regs") tU64p 1 vpr ∗
    S.points_to (S.member_shift vm "VmState" "paused_ics") tPicp 1 vpi ∗
    borrowed S vm fp fm code regs ics cage qv qm qr)

/-- What the caller gets back on an OutOfFuel pause with loop-top state `st` after `k` refill
requests: the registers spilled into `fp->regs` (`r1` unchanged), `vm->fp = fp`,
`vm->cur_ip = fm->code + 0`, `vm->paused_regs = fp->regs`, `vm->paused_ics = fm->ics`,
`vm->fuel_budget_left = 0`, `*out_ret` unchanged. -/
def pausedRes {PROP : Type} [BI PROP] (S : Vocab PROP) (Oracle : ℕ → PROP)
    (vm fp out_ret fm code regs : location) (ics cage : pointer_value) (qv qm qr : ℚ)
    (out0 : loaded_value) (r1 : UInt64) (st : NumericState) (k : ℕ) : PROP :=
  iprop(S.points_to (S.member_shift vm "VmState" "fuel_budget_left") tU32 1 (intVal 0) ∗
    S.points_to out_ret tU64 1 out0 ∗
    Oracle k ∗
    regsArray S regs [canonBits st.i, r1, canonBits st.s, canonBits st.t] ∗
    S.points_to (S.member_shift vm "VmState" "fp") tFramep 1 (ptrVal fp) ∗
    S.points_to (S.member_shift vm "VmState" "cur_ip") tU8p 1 (ptrVal code) ∗
    S.points_to (S.member_shift vm "VmState" "paused_regs") tU64p 1 (ptrVal regs) ∗
    S.points_to (S.member_shift vm "VmState" "paused_ics") tPicp 1 (ptrVal ics) ∗
    borrowed S vm fp fm code regs ics cage qv qm qr)

/-- The postcondition: the returned value `ret` and final memory are those of the unique
outcome `o` of the reference semantics from the initial registers and fuel `⟨b0, k0⟩`. -/
def post {PROP : Type} [BI PROP] (S : Vocab PROP) (σ : ℕ → UInt32) (Oracle : ℕ → PROP)
    (vm fp out_ret fm code regs : location) (ics cage : pointer_value) (qv qm qr : ℚ)
    (vfp vip vpr vpi out0 : loaded_value) (r0 r1 r2 r3 : UInt64) (b0 k0 : ℕ)
    (ret : value) : PROP :=
  iprop(∃ o : Outcome NumericState,
    ⌊RunsTo numericBody σ (initState r0 r1 r2 r3) ⟨b0, k0⟩ o⌋ ∗
    match o with
    | .done st f => ⌊ret = ((0 : ℤ) : value)⌋ ∗
        doneRes S Oracle vm fp out_ret fm code regs ics cage qv qm qr vfp vip vpr vpi
          r0 r1 r2 r3 st f
    | .paused st k => ⌊ret = ((3 : ℤ) : value)⌋ ∗
        pausedRes S Oracle vm fp out_ret fm code regs ics cage qv qm qr out0 r1 st k)

/-- **Contract of `ibex_aot_fn_0`.**

PRECONDITIONS (C terms):
* `vm` points to a `VmState` of which the function owns `fuel_budget_left` (holding `b0`, with
  `1 ≤ b0`), `fp`, `cur_ip`, `paused_regs`, `paused_ics` (any contents), and reads `funcs`
  (pointing to `fm`) and `cage_base` (fraction `qv`);
* `fm->code` is a pointer to an object (`code`) and `fm->ics` some pointer (read fraction `qm`);
* `fp->regs` (read fraction `qr`) points to 4 owned `uint64_t` registers `r0 r1 r2 r3`, where
  `r0`, `r1`, `r2` are numbers (`< FIRST_TAG_BITS`);
* `out_ret` points to an owned `uint64_t`;
* external contract of the runtime: the `k`-th call `ibex_slow_budget(vm)` returns `σ k` and only
  advances the abstract runtime state `Oracle k` to `Oracle (k+1)`; the caller holds `Oracle k0`.

POSTCONDITION (if the call returns): `post` — the result, the registers, `*out_ret`, the fuel
fields and the pause state are those of the reference-semantics outcome. All ownership is
returned. -/
def publicSpec {PROP : Type} [BI PROP] (S : Vocab PROP) (_hProp : LibCSpecs S) : Prop :=
  ∀ (vm fp out_ret fm code regs : location) (ics cage : pointer_value)
    (σ : ℕ → UInt32) (Oracle : ℕ → PROP) (k0 b0 : ℕ) (r0 r1 r2 r3 : UInt64)
    (qv qm qr : ℚ) (vfp vip vpr vpi out0 : loaded_value) (Q : value → PROP),
    -- EXTERNAL CONTRACT: `ibex_slow_budget(vm)`, called in runtime state `Oracle k`, returns
    -- `σ k` and moves the runtime state to `Oracle (k + 1)`.
    (∀ k : ℕ, ⊢ Oracle k -∗ S.call _root_.GenNumeric.Fn.ibex_slow_budget [(vm : value)]
      (fun r => iprop(⌊r = (((σ k).toNat : ℤ) : value)⌋ ∗ Oracle (k + 1)))) →
    -- PRECONDITIONS
    1 ≤ b0 → b0 < 2 ^ 32 →
    IsNumberBits r0 → IsNumberBits r1 → IsNumberBits r2 →
    ⊢ Oracle k0 -∗
      S.points_to (S.member_shift vm "VmState" "fuel_budget_left") tU32 1 (intVal b0) -∗
      S.points_to (S.member_shift vm "VmState" "fp") tFramep 1 vfp -∗
      S.points_to (S.member_shift vm "VmState" "cur_ip") tU8p 1 vip -∗
      S.points_to (S.member_shift vm "VmState" "paused_regs") tU64p 1 vpr -∗
      S.points_to (S.member_shift vm "VmState" "paused_ics") tPicp 1 vpi -∗
      borrowed S vm fp fm code regs ics cage qv qm qr -∗
      regsArray S regs [r0, r1, r2, r3] -∗
      S.points_to out_ret tU64 1 out0 -∗
      -- POSTCONDITIONS
      (∀ ret : value, post S σ Oracle vm fp out_ret fm code regs ics cage qv qm qr
          vfp vip vpr vpi out0 r0 r1 r2 r3 b0 k0 ret -∗ Q ret) -∗
      S.call _root_.GenNumeric.Fn.«GenNumeric#ibex_aot_fn_0» [(vm : value), (fp : value), (out_ret : value)] Q

end IbexAotSpec.GenNumeric
