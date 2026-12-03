module

@[expose] public section

/-!
# Step-by-step reference semantics for the counted loops specialised by `ibex-aot`

This file is an independent model of what the bytecode loops mean when executed one instruction
at a time, with one unit of fuel charged per taken backedge.  It uses Lean's IEEE-754 binary64
`Float` (whose arithmetic is round-to-nearest-even and does not distinguish NaN payloads) and
ordinary natural numbers.  It does not refer to the generated C code.

* `canonBits f` is how a JS number is stored in a NaN-boxed register (`f64_to_u64`): every NaN
  becomes the canonical quiet NaN `0x7ff8000000000000`.
* `chargeBackedge` is the fuel rule of a taken backedge: decrement the budget; when it reaches
  zero ask the runtime for a refill (`ibex_slow_budget`); a refill of zero means OutOfFuel.
  The runtime's refills are modelled by a stream `σ : ℕ → UInt32`, `σ k` being the value the
  `k`-th refill request returns.
* `RunsTo body σ s f o`: starting at the loop top in state `s` with fuel `f`, step-by-step
  execution reaches outcome `o` — either a normal exit through the not-taken `IncAndJLessN`
  (`done`) or an OutOfFuel pause at a taken backedge (`paused`, with the state the registers hold
  at the loop top when the pause happens).
-/

namespace IbexAotSpec

/-- `f64_to_u64`: NaN-boxing of a number; all NaNs are canonicalised. -/
def canonBits (f : Float) : UInt64 :=
  if f.isNaN then 0x7ff8000000000000 else f.toBits

/-- Register values below this bound are numbers (NaN-boxed doubles); `FIRST_TAG_BITS`. -/
def FIRST_TAG_BITS : UInt64 := 0xfff9000000000000

/-- The register holds a number. -/
def IsNumberBits (r : UInt64) : Prop := r < FIRST_TAG_BITS

/-- ECMAScript `ToInt32` on a number: NaN and ±∞ give 0, otherwise truncate toward zero and
reduce modulo `2^32` into the signed 32-bit range. -/
def jsToInt32 (x : Float) : Int32 :=
  if x.isFinite then Int32.ofInt (x.toModel.unpack.toInt 0 0) else 0

/-- Fuel state: the remaining budget of the current slice and how many refills were requested. -/
structure Fuel where
  budget : Nat
  refills : Nat
deriving DecidableEq, Repr

/-- Result of charging a taken backedge. -/
inductive Charge where
  /-- Execution continues with the given fuel state. -/
  | ok (f : Fuel)
  /-- The budget reached zero and the refill (request number `refills - 1`) returned zero. -/
  | outOfFuel (refills : Nat)
deriving DecidableEq, Repr

/-- One unit of fuel per taken backedge (`AOT_BACKEDGE`): `--budget`; on reaching zero ask for a
refill; a zero refill is OutOfFuel.  The budget is always at least one between backedges. -/
def chargeBackedge (σ : Nat → UInt32) (f : Fuel) : Charge :=
  if f.budget - 1 = 0 then
    if (σ f.refills).toNat = 0 then .outOfFuel (f.refills + 1)
    else .ok ⟨(σ f.refills).toNat, f.refills + 1⟩
  else .ok ⟨f.budget - 1, f.refills⟩

/-- Outcome of running a loop from its top. -/
inductive Outcome (S : Type) where
  /-- The closing `IncAndJLessN` was not taken: the loop exited with this state and fuel. -/
  | done (s : S) (f : Fuel)
  /-- OutOfFuel at a taken backedge: the registers hold `s` at the loop top, `refills` refill
  requests were made in total. -/
  | paused (s : S) (refills : Nat)

/-- Step-by-step execution.  `body s = (s', taken)` runs one full iteration of the loop body and
the closing `IncAndJLessN`; `taken` says whether its backedge is taken. -/
inductive RunsTo {S : Type} (body : S → S × Bool) (σ : Nat → UInt32) :
    S → Fuel → Outcome S → Prop where
  | exit {s f} : (body s).2 = false → RunsTo body σ s f (.done (body s).1 f)
  | pause {s f k} : (body s).2 = true → chargeBackedge σ f = .outOfFuel k →
      RunsTo body σ s f (.paused (body s).1 k)
  | step {s f f' o} : (body s).2 = true → chargeBackedge σ f = .ok f' →
      RunsTo body σ (body s).1 f' o → RunsTo body σ s f o

/-! ## The three loops checked against the C code `ibex-aot` generates for them -/

/-- Registers of the `Uint8Array` sum loop: index `i` (`ra`), limit `lim` (`rb`), accumulator
`acc` and element `elem`. -/
structure U8SumState where
  i : Float
  lim : Float
  acc : Float
  elem : Float

/-- `GetByVal elem, obj, i; AddN acc, acc, elem; IncAndJLessN i, lim` over the bytes `data` of a
`Uint8Array`, for an index that is an in-range integer. -/
def u8sumBody (data : List UInt8) (s : U8SumState) : U8SumState × Bool :=
  let elem := (data.getD s.i.toUInt32.toNat 0).toFloat
  let acc := s.acc + elem
  let i := s.i + 1.0
  (⟨i, s.lim, acc, elem⟩, decide (i < s.lim))

/-- Registers of the `numeric` loop: `i` (`ra`), `lim` (`rb`), `s`, `t`. -/
structure NumericState where
  i : Float
  lim : Float
  s : Float
  t : Float

/-- `MulN t, i, i; AddN s, s, t; IncAndJLessN i, lim`. -/
def numericBody (st : NumericState) : NumericState × Bool :=
  let t := st.i * st.i
  let s := st.s + t
  let i := st.i + 1.0
  (⟨i, st.lim, s, t⟩, decide (i < st.lim))

/-- Registers of the `bitmix` loop: `i` (`ra`), `lim` (`rb`), `s`, `x`, `t`, `u`. -/
structure BitmixState where
  i : Float
  lim : Float
  s : Float
  x : Float
  t : Float
  u : Float

/-- `BitAndI8N t, i, 7; MulN u, t, x; AddN s, s, u; AddI8N i, i, 1; IncAndJLessN i, lim`. -/
def bitmixBody (st : BitmixState) : BitmixState × Bool :=
  let t := Float.ofInt ((jsToInt32 st.i) &&& 7).toInt
  let u := t * st.x
  let s := st.s + u
  let i := st.i + 1.0 + 1.0
  (⟨i, st.lim, s, st.x, t, u⟩, decide (i < st.lim))

end IbexAotSpec
