module

public import GenU8Sum.Public
public import C2lean.Public
public import C2lean.Public.Resources
public import Spec.AotLoopModel

open scoped C2lean

@[expose] public section

/-!
# Public contract of the AOT code generated for the `Uint8Array` sum loop

`repro/generated/u8sum.c` contains `static int32_t ibex_aot_fn_0(VmState *vm, CallFrame *fp,
uint64_t *out_ret)`, the code `ibex-aot` emits for the bytecode loop (registers `r0 = obj`,
`r1 = i`, `r2 = lim`, `r3 = acc`, `r4 = elem`)

```
loop_top: GetByVal r4, r0, r1 ; AddN r3, r3, r4 ; IncAndJLessN r1, r2 -> loop_top ; Ret r3
```

specialised for a `Uint8Array` `obj`: when its guards hold, the loop top sums the bytes in
fuel-sized chunks with integer arithmetic; otherwise the generic per-instruction code runs one
iteration.

The contract says: for a typed-array object of kind `Uint8` with `len` data bytes `data`, an
in-range integer index `i0 < len`, an integer limit `lim ≤ len`, and any number in the
accumulator register, a call of `ibex_aot_fn_0` has no undefined behaviour and, if it returns,
it has done exactly what step-by-step execution of the loop (`IbexAotSpec.RunsTo
(IbexAotSpec.u8sumBody data)`, one unit of fuel per taken backedge) does: either the loop exited
(`DISPATCH_OK`, the accumulator stored in `*out_ret`) or it ran out of fuel at a taken backedge
(`DISPATCH_BUDGET`, registers spilled to `fp->regs`, `vm->cur_ip = fm->code + 0`,
`vm->fuel_budget_left = 0`).
-/

open Iris Iris.BI C2lean.Public Ctype
open integerBaseType integerType basicType ctype
open object_value loaded_value value

namespace IbexAotSpec.GenU8Sum

/-- `uint64_t`, the type of a register. -/
abbrev u64 : ctype := Basic (Integer (Unsigned Long))
/-- `uint32_t`. -/
abbrev u32 : ctype := Basic (Integer (Unsigned Int_))
/-- `uint8_t`. -/
abbrev u8 : ctype := Basic (Integer (Unsigned Ichar))
/-- `uint8_t *`. -/
abbrev u8ptr : ctype := Pointer u8

/-- The value a register (`uint64_t`) holds. -/
abbrev regVal (r : UInt64) : loaded_value := LVspecified (OVinteger (r.toNat : ℤ))
/-- The value a data byte (`uint8_t`) holds. -/
abbrev byteVal (d : UInt8) : loaded_value := LVspecified (OVinteger (d.toNat : ℤ))
/-- A pointer value as a C value. -/
abbrev ptrVal (p : pointer_value) : loaded_value := LVspecified (OVpointer p)

/-- `PTAG_OBJECT`: the NaN-box tag of an object reference; the low 32 bits are the object's
offset in the cage. -/
def PTAG_OBJECT : ℕ := 0xfffe000000000000

/-- The members of `*vm` that `ibex_aot_fn_0` reads or writes: read access (fraction `qvm`) to
`vm->funcs = fm` and `vm->cage_base = cage`, full ownership of `vm->fuel_budget_left = budget`
and of `vm->fp`, `vm->cur_ip`, `vm->paused_regs`, `vm->paused_ics`, which it may overwrite. -/
def vmCells {PROP : Type} [BI PROP] (S : Vocab PROP) (vm fm cage : pointer_value) (qvm : ℚ)
    (budget : ℤ) (vfp vcur_ip vpaused_regs vpaused_ics : loaded_value) : PROP :=
  iprop(
    S.points_to (S.member_shift (OVpointer vm) "VmState" "fuel_budget_left") u32 1
      (LVspecified (OVinteger budget)) ∗
    S.points_to (S.member_shift (OVpointer vm) "VmState" "funcs")
      (Pointer (Struct "__cerb.FuncExecMeta")) qvm (ptrVal fm) ∗
    S.points_to (S.member_shift (OVpointer vm) "VmState" "cage_base") u8ptr qvm (ptrVal cage) ∗
    S.points_to (S.member_shift (OVpointer vm) "VmState" "fp") (Pointer (Struct "CallFrame")) 1
      vfp ∗
    S.points_to (S.member_shift (OVpointer vm) "VmState" "cur_ip") u8ptr 1 vcur_ip ∗
    S.points_to (S.member_shift (OVpointer vm) "VmState" "paused_regs") (Pointer u64) 1
      vpaused_regs ∗
    S.points_to (S.member_shift (OVpointer vm) "VmState" "paused_ics")
      (Pointer (Struct "__cerb.Pic4")) 1 vpaused_ics)

/-- Read access (fraction `qfm`) to `fm->code = code` and `fm->ics = ics` of the
`FuncExecMeta` `fm`, to the byte `*code` (fraction `qcode`, so that `fm->code + 0` is a valid
pointer), and (fraction `qfp`) to `fp->regs = regs` of the `CallFrame` `fp`. -/
def metaCells {PROP : Type} [BI PROP] (S : Vocab PROP) (fm fp regs code ics : pointer_value)
    (codeByte : loaded_value) (qfm qcode qfp : ℚ) : PROP :=
  iprop(
    S.points_to (S.member_shift (OVpointer fm) "__cerb.FuncExecMeta" "code") u8ptr qfm
      (ptrVal code) ∗
    S.points_to (S.member_shift (OVpointer fm) "__cerb.FuncExecMeta" "ics")
      (Pointer (Struct "__cerb.Pic4")) qfm (ptrVal ics) ∗
    S.points_to (OVpointer code) u8 qcode codeByte ∗
    S.points_to (S.member_shift (OVpointer fp) "CallFrame" "regs") (Pointer u64) qfp
      (ptrVal regs))

/-- The typed-array object at `cage + off`, readable with fraction `qhdr`: the `uint32_t` cell
header `cellMeta` at offset 0, the `uint32_t` length `len` at offset 4 and the data pointer `dp`
(stored with its provenance) at offset 24; and the `len` data bytes `data` at `dp`, readable with
fraction `qdata`. -/
def arrayCells {PROP : Type} [BI PROP] (S : Vocab PROP) (cage dp : pointer_value)
    (off cellMeta len : ℕ) (data : List UInt8) (qhdr qdata : ℚ) : PROP :=
  iprop(
    S.points_to (S.array_shift (OVpointer cage) u8 (OVinteger (off : ℤ))) u32 qhdr
      (LVspecified (OVinteger (cellMeta : ℤ))) ∗
    S.points_to (S.array_shift (OVpointer cage) u8 (OVinteger ((off + 4 : ℕ) : ℤ))) u32 qhdr
      (LVspecified (OVinteger (len : ℤ))) ∗
    S.points_to (S.array_shift (OVpointer cage) u8 (OVinteger ((off + 24 : ℕ) : ℤ))) u8ptr qhdr
      (ptrVal dp) ∗
    S.array (OVpointer dp) u8 byteVal qdata data)

/-- The five registers `fp->regs[0..4]`, fully owned. -/
def regCells {PROP : Type} [BI PROP] (S : Vocab PROP) (regs : pointer_value) (rs : List UInt64) :
    PROP :=
  S.array (OVpointer regs) u64 regVal 1 rs

/-- The loop state that the registers `r1, r2, r3, r4` denote. -/
def initState (r1 r2 r3 r4 : UInt64) : U8SumState :=
  ⟨Float.ofBits r1, Float.ofBits r2, Float.ofBits r3, Float.ofBits r4⟩

/-- The C return value of an outcome: `DISPATCH_OK` (0) or `DISPATCH_BUDGET` (3). -/
def retCode : Outcome U8SumState → ℤ
  | .done _ _ => 0
  | .paused _ _ => 3

/-- The memory and runtime state after `ibex_aot_fn_0` returns with outcome `o`. All read-only
memory (`vm->funcs`, `vm->cage_base`, `fm->code`, `fm->ics`, `*code`, `fp->regs`, the typed-array
header and data) is handed back unchanged.
* Exit (`done st f`): `*out_ret = canonBits st.acc`, `vm->fuel_budget_left = f.budget`, the
  registers and `vm->fp`, `vm->cur_ip`, `vm->paused_regs`, `vm->paused_ics` unchanged,
  `f.refills` refill requests made.
* Out of fuel (`paused st k`): registers spilled, `fp->regs = [r0, canonBits st.i, r2,
  canonBits st.acc, canonBits st.elem]`, `vm->fp = fp`, `vm->cur_ip = fm->code + 0`,
  `vm->paused_regs = fp->regs`, `vm->paused_ics = fm->ics`, `vm->fuel_budget_left = 0`,
  `*out_ret` unchanged, `k` refill requests made. -/
def finalState {PROP : Type} [BI PROP] (S : Vocab PROP) (Oracle : ℕ → PROP)
    (vm fp out_ret fm regs cage code ics dp : pointer_value) (off cellMeta len : ℕ)
    (data : List UInt8) (qvm qfm qcode qfp qhdr qdata : ℚ)
    (codeByte vfp vcur_ip vpaused_regs vpaused_ics old_ret : loaded_value)
    (r0 r1 r2 r3 r4 : UInt64) : Outcome U8SumState → PROP
  | .done st f => iprop(
      vmCells S vm fm cage qvm f.budget vfp vcur_ip vpaused_regs vpaused_ics ∗
      metaCells S fm fp regs code ics codeByte qfm qcode qfp ∗
      arrayCells S cage dp off cellMeta len data qhdr qdata ∗
      regCells S regs [r0, r1, r2, r3, r4] ∗
      S.points_to (OVpointer out_ret) u64 1 (regVal (canonBits st.acc)) ∗
      Oracle f.refills)
  | .paused st k => iprop(
      vmCells S vm fm cage qvm 0 (ptrVal fp)
        (LVspecified (S.array_shift (OVpointer code) u8 (OVinteger 0))) (ptrVal regs)
        (ptrVal ics) ∗
      metaCells S fm fp regs code ics codeByte qfm qcode qfp ∗
      arrayCells S cage dp off cellMeta len data qhdr qdata ∗
      regCells S regs [r0, canonBits st.i, r2, canonBits st.acc, canonBits st.elem] ∗
      S.points_to (OVpointer out_ret) u64 1 old_ret ∗
      Oracle k)

/-- **Contract of `ibex_aot_fn_0`.**

PRECONDITIONS
* `vm`, `fp`, `out_ret`: the members of `*vm` listed in `vmCells` are accessible, with
  `vm->fuel_budget_left = b0 ≥ 1` (the runtime invariant on entry), `vm->funcs = fm`,
  `vm->cage_base = cage`; `fm->code`, `fm->ics`, `*fm->code` and `fp->regs = regs` are readable
  (`metaCells`); the five registers `regs[0..4] = r0, …, r4` and `*out_ret` are owned.
* `r0 = PTAG_OBJECT | off` (an object reference with cage offset `off < 2^32`); at `cage + off`
  there is a typed-array object (`arrayCells`): header `cellMeta` whose low byte is `12`
  (`CELL_TYPED_ARRAY`) and whose high 16 bits are `0` (`Uint8`), length `len`, data pointer `dp`
  to the `len` bytes `data`.
* `r1 = (double)i0` and `r2 = (double)lim` for naturals `i0 < len`, `i0 ≤ 2147483647`,
  `lim ≤ len`, `lim ≤ 2147483647` (an index above `INT32_MAX` would send the generic `GetByVal`
  code to the runtime's slow path `ibex_slow_get_by_val`, for which no contract is assumed); `r3` holds any number (`IsNumberBits`); `r4` is arbitrary.
* External contract of the runtime: the `k`-th call `ibex_slow_budget(vm)` returns `σ k` and
  touches none of the memory above; `Oracle k` is the runtime's token for "the next refill
  request is the `k`-th", held at `k0` on entry.
* The C library functions (`memcpy`, `floor`, `fabs`) behave as specified (`LibCSpecs`).

POSTCONDITIONS (if the call returns)
* There is an outcome `o` of step-by-step execution of the loop from the registers' state with
  fuel `⟨b0, k0⟩`, the function returns `retCode o` and the memory is `finalState … o`; all
  ownership is handed back. -/
def publicSpec {PROP : Type} [BI PROP] (S : Vocab PROP) (_hProp : LibCSpecs S) : Prop :=
  ∀ (vm fp out_ret fm regs cage code ics dp : pointer_value) (off cellMeta len i0 lim : ℕ)
    (data : List UInt8) (qvm qfm qcode qfp qhdr qdata : ℚ)
    (codeByte vfp vcur_ip vpaused_regs vpaused_ics old_ret : loaded_value)
    (b0 : ℕ) (r0 r1 r2 r3 r4 : UInt64) (σ : ℕ → UInt32) (Oracle : ℕ → PROP) (k0 : ℕ)
    (Q : value → PROP),
    -- PRECONDITIONS
    r0.toNat = PTAG_OBJECT + off → off < 2 ^ 32 →
    cellMeta % 256 = 12 → cellMeta / 65536 = 0 → data.length = len →
    i0 < len → i0 ≤ 2147483647 → lim ≤ len → lim ≤ 2147483647 →
    r1 = (Float.ofNat i0).toBits → r2 = (Float.ofNat lim).toBits → IsNumberBits r3 →
    1 ≤ b0 →
    ⊢ □ (∀ (k : ℕ), Oracle k -∗
          S.call _root_.GenU8Sum.Fn.ibex_slow_budget [Vobject (OVpointer vm)]
            (fun r => iprop(⌊r = Vobject (OVinteger ((σ k).toNat : ℤ))⌋ ∗ Oracle (k + 1)))) -∗
      Oracle k0 -∗
      vmCells S vm fm cage qvm b0 vfp vcur_ip vpaused_regs vpaused_ics -∗
      metaCells S fm fp regs code ics codeByte qfm qcode qfp -∗
      arrayCells S cage dp off cellMeta len data qhdr qdata -∗
      regCells S regs [r0, r1, r2, r3, r4] -∗
      S.points_to (OVpointer out_ret) u64 1 old_ret -∗
      -- POSTCONDITIONS
      (∀ (o : Outcome U8SumState),
        ⌊RunsTo (u8sumBody data) σ (initState r1 r2 r3 r4) ⟨b0, k0⟩ o⌋ -∗
        finalState S Oracle vm fp out_ret fm regs cage code ics dp off cellMeta len data
          qvm qfm qcode qfp qhdr qdata codeByte vfp vcur_ip vpaused_regs vpaused_ics old_ret
          r0 r1 r2 r3 r4 o -∗
        Q (Vobject (OVinteger (retCode o)))) -∗
      S.call _root_.GenU8Sum.Fn.«GenU8Sum#ibex_aot_fn_0»
        [Vobject (OVpointer vm), Vobject (OVpointer fp), Vobject (OVpointer out_ret)] Q

end IbexAotSpec.GenU8Sum
