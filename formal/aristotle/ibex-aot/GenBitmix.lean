module

public import GenBitmix.Public
public import C2lean.Public
public import C2lean.Public.Resources
public import Spec.AotLoopModel

open scoped C2lean

@[expose] public section

/-!
# Public contract of the AOT code generated for the `bitmix` loop

`repro/generated/bitmix.c` contains `static int32_t ibex_aot_fn_0(VmState *vm, CallFrame *fp,
uint64_t *out_ret)`, the code `ibex-aot` emits for the bytecode loop (registers `r0 = i`,
`r1 = lim`, `r2 = s`, `r3 = x`, `r4 = t`, `r5 = u`)

```
loop_top: BitAndI8N r4, r0, 7 ; MulN r5, r4, r3 ; AddN r2, r2, r5 ; AddI8N r0, r0, 1 ;
          IncAndJLessN r0, r1 -> loop_top ; Ret r2
```

The contract says: when the four registers the loop reads hold numbers, a call of
`ibex_aot_fn_0` has no undefined behaviour and, if it returns, it has done exactly what
step-by-step execution of the loop (`IbexAotSpec.RunsTo IbexAotSpec.bitmixBody`, one unit of fuel
per taken backedge) does: either the loop exited (`DISPATCH_OK`, the result `s` stored in
`*out_ret`) or it ran out of fuel at a taken backedge (`DISPATCH_BUDGET`, registers spilled to
`fp->regs`, `vm->cur_ip = fm->code + 0`, `vm->fuel_budget_left = 0`).
-/

open Iris Iris.BI C2lean.Public Ctype
open integerBaseType integerType basicType ctype
open object_value loaded_value value

namespace IbexAotSpec.GenBitmix



/-- `uint64_t`, the type of a register. -/
abbrev u64 : ctype := Basic (Integer (Unsigned Long))
/-- `uint32_t`. -/
abbrev u32 : ctype := Basic (Integer (Unsigned Int_))
/-- `uint8_t *`. -/
abbrev u8ptr : ctype := Pointer (Basic (Integer (Unsigned Ichar)))

/-- The value a register (`uint64_t`) holds. -/
abbrev regVal (r : UInt64) : loaded_value := LVspecified (OVinteger (r.toNat : ℤ))

/-- The members of `*vm` that `ibex_aot_fn_0` reads or writes, each fully owned:
`vm->fuel_budget_left = budget`, `vm->funcs = fm`, `vm->cage_base = cage` and the members
`vm->fp`, `vm->cur_ip`, `vm->paused_regs`, `vm->paused_ics`, which it may overwrite. -/
def vmCells {PROP : Type} [BI PROP] (S : Vocab PROP) (vm fm : location) (cage : object_value)
    (budget : ℤ) (vfp vcur_ip vpaused_regs vpaused_ics : loaded_value) : PROP :=
  iprop(
    S.points_to (S.member_shift vm "VmState" "fuel_budget_left") u32 1
      (LVspecified (OVinteger budget)) ∗
    S.points_to (S.member_shift vm "VmState" "funcs") (Pointer (Struct "__cerb.FuncExecMeta")) 1
      (LVspecified (OVpointer (pointer_value.PVloc fm))) ∗
    S.points_to (S.member_shift vm "VmState" "cage_base") u8ptr 1 (LVspecified cage) ∗
    S.points_to (S.member_shift vm "VmState" "fp") (Pointer (Struct "CallFrame")) 1 vfp ∗
    S.points_to (S.member_shift vm "VmState" "cur_ip") u8ptr 1 vcur_ip ∗
    S.points_to (S.member_shift vm "VmState" "paused_regs") (Pointer u64) 1 vpaused_regs ∗
    S.points_to (S.member_shift vm "VmState" "paused_ics") (Pointer (Struct "__cerb.Pic4")) 1
      vpaused_ics)

/-- Read access (fraction `qfm`) to `fm->code` and `fm->ics` of the `FuncExecMeta` `fm`, and
(fraction `qfp`) to `fp->regs` of the `CallFrame` `fp`. -/
def metaCells {PROP : Type} [BI PROP] (S : Vocab PROP) (fm fp regs : location)
    (code ics : object_value) (qfm qfp : ℚ) : PROP :=
  iprop(
    S.points_to (S.member_shift fm "__cerb.FuncExecMeta" "code") u8ptr qfm (LVspecified code) ∗
    S.points_to (S.member_shift fm "__cerb.FuncExecMeta" "ics") (Pointer (Struct "__cerb.Pic4"))
      qfm (LVspecified ics) ∗
    S.points_to (S.member_shift fp "CallFrame" "regs") (Pointer u64) qfp
      (LVspecified (OVpointer (pointer_value.PVloc regs))))

/-- The six registers `fp->regs[0..5]`, fully owned. -/
def regCells {PROP : Type} [BI PROP] (S : Vocab PROP) (regs : location) (rs : List UInt64) :
    PROP :=
  S.array regs u64 regVal 1 rs

/-- The loop state that the registers `r0, …, r5` denote. -/
def initState (r0 r1 r2 r3 r4 r5 : UInt64) : BitmixState :=
  ⟨Float.ofBits r0, Float.ofBits r1, Float.ofBits r2, Float.ofBits r3, Float.ofBits r4,
    Float.ofBits r5⟩

/-- The C return value of an outcome: `DISPATCH_OK` (0) or `DISPATCH_BUDGET` (3). -/
def retCode : Outcome BitmixState → ℤ
  | .done _ _ => 0
  | .paused _ _ => 3

/-- The memory and runtime state after `ibex_aot_fn_0` returns with outcome `o`.
* Exit (`done st f`): `*out_ret = canonBits st.s`, `vm->fuel_budget_left = f.budget`, the
  registers and all other members unchanged, `f.refills` refill requests made.
* Out of fuel (`paused st k`): registers spilled, `fp->regs = [canonBits st.i, r1,
  canonBits st.s, r3, canonBits st.t, canonBits st.u]`, `vm->fp = fp`,
  `vm->cur_ip = fm->code + 0`, `vm->paused_regs = fp->regs`, `vm->paused_ics = fm->ics`,
  `vm->fuel_budget_left = 0`, `*out_ret` unchanged, `k` refill requests made. -/
def finalState {PROP : Type} [BI PROP] (S : Vocab PROP) (Oracle : ℕ → PROP)
    (vm fp out_ret fm regs : location) (code ics cage : object_value)
    (vfp vcur_ip vpaused_regs vpaused_ics old_ret : loaded_value) (qfm qfp : ℚ)
    (r0 r1 r2 r3 r4 r5 : UInt64) : Outcome BitmixState → PROP
  | .done st f => iprop(
      vmCells S vm fm cage f.budget vfp vcur_ip vpaused_regs vpaused_ics ∗
      metaCells S fm fp regs code ics qfm qfp ∗
      regCells S regs [r0, r1, r2, r3, r4, r5] ∗
      S.points_to out_ret u64 1 (regVal (canonBits st.s)) ∗
      Oracle f.refills ∗ S.errno)
  | .paused st k => iprop(
      vmCells S vm fm cage 0 (LVspecified (OVpointer (pointer_value.PVloc fp))) (LVspecified code)
        (LVspecified (OVpointer (pointer_value.PVloc regs))) (LVspecified ics) ∗
      metaCells S fm fp regs code ics qfm qfp ∗
      regCells S regs [canonBits st.i, r1, canonBits st.s, r3, canonBits st.t, canonBits st.u] ∗
      S.points_to out_ret u64 1 old_ret ∗
      Oracle k ∗ S.errno)

/-- **Contract of `ibex_aot_fn_0`.**

PRECONDITIONS
* `vm`, `fp`, `out_ret`: the members of `*vm` listed in `vmCells` are owned, with
  `vm->fuel_budget_left = b0 ≥ 1` (the runtime invariant on entry) and `vm->funcs = fm`;
  `fm->code`, `fm->ics` and `fp->regs = regs` are readable; the six registers
  `regs[0..5] = r0, …, r5` and `*out_ret` are owned; the current thread's `errno` is owned
  (the out-of-range `ToInt32` path calls `fmod`).
* `r0`, `r1`, `r2`, `r3` hold numbers (`IsNumberBits`, i.e. `< FIRST_TAG_BITS`); `r4`, `r5` are
  arbitrary.
* External contract of the runtime: the `k`-th call `ibex_slow_budget(vm)` returns `σ k` and
  touches none of the memory above; `Oracle k` is the runtime's token for "the next refill
  request is the `k`-th", held at `k0` on entry.
* The C library functions (`memcpy`, `trunc`, `fmod`) behave as specified (`LibCSpecs`).

POSTCONDITIONS (if the call returns)
* There is an outcome `o` of step-by-step execution of the loop from the registers' state with
  fuel `⟨b0, k0⟩`, the function returns `retCode o` and the memory is `finalState … o`; all
  ownership is handed back. -/
def publicSpec {PROP : Type} [BI PROP] (S : Vocab PROP) (_hProp : LibCSpecs S) : Prop :=
  ∀ (vm fp out_ret fm regs : location) (code ics cage : object_value)
    (vfp vcur_ip vpaused_regs vpaused_ics old_ret : loaded_value) (qfm qfp : ℚ)
    (b0 : ℕ) (r0 r1 r2 r3 r4 r5 : UInt64) (σ : ℕ → UInt32) (Oracle : ℕ → PROP) (k0 : ℕ)
    (Q : value → PROP),
    -- PRECONDITIONS
    1 ≤ b0 →
    IsNumberBits r0 → IsNumberBits r1 → IsNumberBits r2 → IsNumberBits r3 →
    ⊢ □ (∀ (k : ℕ), Oracle k -∗
          S.call _root_.GenBitmix.Fn.ibex_slow_budget [Vobject (OVpointer (pointer_value.PVloc vm))]
            (fun r => iprop(⌊r = Vobject (OVinteger ((σ k).toNat : ℤ))⌋ ∗ Oracle (k + 1)))) -∗
      Oracle k0 -∗
      S.errno -∗
      vmCells S vm fm cage b0 vfp vcur_ip vpaused_regs vpaused_ics -∗
      metaCells S fm fp regs code ics qfm qfp -∗
      regCells S regs [r0, r1, r2, r3, r4, r5] -∗
      S.points_to out_ret u64 1 old_ret -∗
      -- POSTCONDITIONS
      (∀ (o : Outcome BitmixState),
        ⌊RunsTo bitmixBody σ (initState r0 r1 r2 r3 r4 r5) ⟨b0, k0⟩ o⌋ -∗
        finalState S Oracle vm fp out_ret fm regs code ics cage vfp vcur_ip vpaused_regs
          vpaused_ics old_ret qfm qfp r0 r1 r2 r3 r4 r5 o -∗
        Q (Vobject (OVinteger (retCode o)))) -∗
      S.call _root_.GenBitmix.Fn.«GenBitmix#ibex_aot_fn_0»
        [Vobject (OVpointer (pointer_value.PVloc vm)), Vobject (OVpointer (pointer_value.PVloc fp)),
          Vobject (OVpointer (pointer_value.PVloc out_ret))] Q

end IbexAotSpec.GenBitmix
