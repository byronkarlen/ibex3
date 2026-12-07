/-
  Formal specification, executable small-step semantics, and machine-checked
  soundness proofs for LLP 0002 Target 6:
  Executable Lean 4 Core `.ibc` ISA semantics & differential oracle.

  Matches the authoritative `.ibc` opcode table in `crates/ibex-bc/src/opcode.rs`
  and the dispatch kernel in `crates/ibex-vm/src/dispatch.c`.

  @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — register bytecode ISA
  @ref LLP 0002#1-core-principle-verify-what-justifies-unsafe-and-security-not-the-entire-js-library — Target 6
-/

import IbexFormal.Verifier

namespace IbexFormal.CoreIsa

open IbexFormal.Verifier

/-! ### Core Value Domain & Semantic Operations -/

/-- Executable core value domain for `.ibc` register-machine semantics.
    Uses kernel-reducible `Int` rather than opaque `Float` so all execution traces
    and differential witness tests are checked directly by the Lean 4 kernel (`decide`)
    with zero custom axioms. -/
inductive CoreVal where
  | undef
  | null
  | bool (b : Bool)
  | num (n : Int)
  | nan
  | closure (fnId : Nat)
  deriving DecidableEq, Repr

/-- Format a `CoreVal` in the canonical single-line differential oracle format. -/
def CoreVal.format : CoreVal → String
  | .undef => "undef"
  | .null => "null"
  | .bool true => "bool true"
  | .bool false => "bool false"
  | .num n => s!"num {n}"
  | .nan => "nan"
  | .closure id => s!"closure {id}"

/-- ECMAScript `ToNumber` over `CoreVal`; returns `none` for `NaN`. -/
def CoreVal.toNum : CoreVal → Option Int
  | .num n => some n
  | .bool true => some 1
  | .bool false => some 0
  | .null => some 0
  | .undef | .nan | .closure _ => none

/-- ECMAScript `ToBoolean` matching `inline_truthy` in `dispatch_abi.h`. -/
def CoreVal.isTruthy : CoreVal → Bool
  | .undef | .null | .nan => false
  | .bool b => b
  | .num n => n != 0
  | .closure _ => true

/-- ECMAScript `ToInt32` matching `js_to_i32` in `dispatch_abi.h`. -/
def CoreVal.toInt32 (v : CoreVal) : Int32 :=
  match v.toNum with
  | some n => Int32.ofInt n
  | none => 0

/-- Decode a little-endian unsigned 16-bit immediate from `code` at `off`. -/
def readU16 (code : Array UInt8) (off : Nat) : Nat :=
  byteAt code off + byteAt code (off + 1) * 256

/-- Evaluate `JTypeOf` tag matching over `CoreVal` (matching `inline_typeof_matches`). -/
def evalTypeOfMatches (v : CoreVal) (tag : Nat) : Bool :=
  let raw := tag % 128
  let neg := tag ≥ 128
  let hit := match raw with
    | 0 => match v with | .undef => true | _ => false
    | 1 => match v with | .null => true | _ => false
    | 2 => match v with | .bool _ => true | _ => false
    | 3 => match v with | .num _ | .nan => true | _ => false
    | 7 => match v with | .closure _ => true | _ => false
    | 8 => match v with | .closure _ => true | _ => false
    | _ => false
  if neg then !hit else hit

def evalAdd (a b : CoreVal) : CoreVal :=
  match a.toNum, b.toNum with
  | some x, some y => .num (x + y)
  | _, _ => .nan

def evalSub (a b : CoreVal) : CoreVal :=
  match a.toNum, b.toNum with
  | some x, some y => .num (x - y)
  | _, _ => .nan

def evalMul (a b : CoreVal) : CoreVal :=
  match a.toNum, b.toNum with
  | some x, some y => .num (x * y)
  | _, _ => .nan

def evalDiv (a b : CoreVal) : CoreVal :=
  match a.toNum, b.toNum with
  | some x, some y => if y == 0 then .nan else .num (Int.tdiv x y)
  | _, _ => .nan

def evalMod (a b : CoreVal) : CoreVal :=
  match a.toNum, b.toNum with
  | some x, some y => if y == 0 then .nan else .num (Int.tmod x y)
  | _, _ => .nan

def evalNeg (a : CoreVal) : CoreVal :=
  match a.toNum with
  | some x => .num (-x)
  | none => .nan

def evalBitAnd (a b : CoreVal) : CoreVal :=
  .num (a.toInt32 &&& b.toInt32).toInt

def evalBitOr (a b : CoreVal) : CoreVal :=
  .num (a.toInt32 ||| b.toInt32).toInt

def evalBitXor (a b : CoreVal) : CoreVal :=
  .num (a.toInt32 ^^^ b.toInt32).toInt

def evalBitNot (a : CoreVal) : CoreVal :=
  .num (~~~a.toInt32).toInt

def evalShl (a b : CoreVal) : CoreVal :=
  let sh : UInt32 := b.toInt32.toUInt32 &&& 31
  .num (a.toInt32.toUInt32 <<< sh).toInt32.toInt

def evalShr (a b : CoreVal) : CoreVal :=
  let sh : Int32 := b.toInt32 &&& 31
  .num (a.toInt32 >>> sh).toInt

def evalUShr (a b : CoreVal) : CoreVal :=
  let sh : UInt32 := b.toInt32.toUInt32 &&& 31
  .num (Int.ofNat (a.toInt32.toUInt32 >>> sh).toNat)

def evalAddI8N (a : CoreVal) (imm : Int) : CoreVal :=
  match a.toNum with
  | some x => .num (x + imm)
  | none => .nan

def evalBitAndI8N (a : CoreVal) (imm : Int) : CoreVal :=
  .num (a.toInt32 &&& Int32.ofInt imm).toInt

def evalStrictEq : CoreVal → CoreVal → Bool
  | .undef, .undef => true
  | .null, .null => true
  | .bool x, .bool y => x == y
  | .num x, .num y => x == y
  | .closure x, .closure y => x == y
  | _, _ => false

def evalAbstractEq : CoreVal → CoreVal → Bool
  | .undef, .null => true
  | .null, .undef => true
  | .bool x, .num y => (if x then 1 else 0) == y
  | .num x, .bool y => x == (if y then 1 else 0)
  | x, y => evalStrictEq x y

def evalLt (a b : CoreVal) : Bool :=
  match a.toNum, b.toNum with
  | some x, some y => x < y
  | _, _ => false

def evalLe (a b : CoreVal) : Bool :=
  match a.toNum, b.toNum with
  | some x, some y => x ≤ y
  | _, _ => false

def evalGt (a b : CoreVal) : Bool := evalLt b a
def evalGe (a b : CoreVal) : Bool := evalLe b a

/-! ### Machine State & Results -/

/-- A single `.ibc` function in the executable core ISA model. -/
structure CoreFunc where
  code : Array UInt8
  numRegs : Nat
  consts : Array CoreVal := #[]
  deriving DecidableEq, Repr

/-- Saved caller frame pushed by `Call` and restored by `Ret`/`RetUndef`. -/
structure SavedFrame where
  fnId : Nat
  returnPc : Int
  regs : Array CoreVal
  thisVal : CoreVal
  dstReg : Nat
  deriving DecidableEq, Repr

/-- Complete small-step machine state for the core `.ibc` register VM. -/
structure CoreState where
  funcs : Array CoreFunc
  fnId : Nat
  pc : Int
  regs : Array CoreVal
  thisVal : CoreVal := .undef
  callStack : List SavedFrame := []
  deriving DecidableEq, Repr

/-- Runtime, fetch, and bounds faults distinguished by soundness proofs and the CLI oracle. -/
inductive EvalError where
  | oobPc (pc : Int)
  | oobReg (reg : Nat)
  | invalidOpcode (byte : UInt8)
  | truncatedInst (pc : Nat) (op : Opcode)
  | unsupportedOpcode (op : Opcode)
  | invalidFn (fnId : Nat)
  | invalidConst (idx : Nat)
  | typeError (msg : String)
  deriving DecidableEq, Repr

/-- Format an `EvalError` in canonical single-line oracle output format. -/
def EvalError.format : EvalError → String
  | .oobPc pc => s!"oob_pc {pc}"
  | .oobReg r => s!"oob_reg {r}"
  | .invalidOpcode b => s!"invalid_opcode {b.toNat}"
  | .truncatedInst pc _ => s!"truncated_inst {pc}"
  | .unsupportedOpcode op => s!"unsupported_opcode {repr op}"
  | .invalidFn id => s!"invalid_fn {id}"
  | .invalidConst idx => s!"invalid_const {idx}"
  | .typeError msg => s!"type_error {msg}"

/-- Outcome of a single small-step instruction transition. -/
inductive StepResult where
  | cont (st : CoreState)
  | returned (val : CoreVal)
  | thrown (val : CoreVal)
  | error (err : EvalError)
  deriving DecidableEq, Repr

/-- Outcome of fuel-bounded multi-step execution. -/
inductive EvalResult where
  | returned (val : CoreVal)
  | thrown (val : CoreVal)
  | outOfFuel (st : CoreState)
  | error (err : EvalError)
  deriving DecidableEq, Repr

/-- Format an `EvalResult` for differential testing. -/
def EvalResult.format : EvalResult → String
  | .returned v => s!"OK {v.format}"
  | .thrown v => s!"THROW {v.format}"
  | .outOfFuel _ => "OUT_OF_FUEL"
  | .error e => s!"ERR {e.format}"

/-! ### Checked Register Access Helpers -/

def readReg (regs : Array CoreVal) (r : Nat) : Except EvalError CoreVal :=
  if h : r < regs.size then .ok regs[r] else .error (.oobReg r)

def writeReg (regs : Array CoreVal) (r : Nat) (v : CoreVal) : Except EvalError (Array CoreVal) :=
  if h : r < regs.size then .ok (regs.set r v h) else .error (.oobReg r)

def readRegSlice (regs : Array CoreVal) (start : Nat) : Nat → Except EvalError (List CoreVal)
  | 0 => .ok []
  | n + 1 =>
    match readReg regs start, readRegSlice regs (start + 1) n with
    | .ok v, .ok vs => .ok (v :: vs)
    | .error e, _ => .error e
    | _, .error e => .error e

def initCalleeRegs (args : List CoreVal) (numRegs : Nat) : Array CoreVal :=
  let argArr := args.toArray
  Array.ofFn (n := numRegs) fun i => argArr.getD i.val .undef

/-! ### Instruction Shape Combinators -/

def execLoad (st : CoreState) (code : Array UInt8) (pcNat len : Nat) (v : CoreVal) : StepResult :=
  let dst := byteAt code (pcNat + 1)
  match writeReg st.regs dst v with
  | .ok regs' => .cont { st with pc := st.pc + len, regs := regs' }
  | .error e => .error e

def execUnary (st : CoreState) (code : Array UInt8) (pcNat len : Nat)
    (f : CoreVal → CoreVal) : StepResult :=
  let dst := byteAt code (pcNat + 1)
  let src := byteAt code (pcNat + 2)
  match readReg st.regs src with
  | .error e => .error e
  | .ok v =>
    match writeReg st.regs dst (f v) with
    | .ok regs' => .cont { st with pc := st.pc + len, regs := regs' }
    | .error e => .error e

def execBinary (st : CoreState) (code : Array UInt8) (pcNat len : Nat)
    (f : CoreVal → CoreVal → CoreVal) : StepResult :=
  let dst := byteAt code (pcNat + 1)
  let lhs := byteAt code (pcNat + 2)
  let rhs := byteAt code (pcNat + 3)
  match readReg st.regs lhs with
  | .error e => .error e
  | .ok va =>
    match readReg st.regs rhs with
    | .error e => .error e
    | .ok vb =>
      match writeReg st.regs dst (f va vb) with
      | .ok regs' => .cont { st with pc := st.pc + len, regs := regs' }
      | .error e => .error e

def execCondJump1 (st : CoreState) (code : Array UInt8) (pcNat len : Nat) (tgt : Int)
    (pred : CoreVal → Bool) : StepResult :=
  let r := byteAt code (pcNat + 1)
  match readReg st.regs r with
  | .error e => .error e
  | .ok v =>
    let nextPc := if pred v then tgt else st.pc + len
    .cont { st with pc := nextPc }

def execCondJump2 (st : CoreState) (code : Array UInt8) (pcNat len : Nat) (tgt : Int)
    (pred : CoreVal → CoreVal → Bool) : StepResult :=
  let ra := byteAt code (pcNat + 1)
  let rb := byteAt code (pcNat + 2)
  match readReg st.regs ra with
  | .error e => .error e
  | .ok va =>
    match readReg st.regs rb with
    | .error e => .error e
    | .ok vb =>
      let nextPc := if pred va vb then tgt else st.pc + len
      .cont { st with pc := nextPc }

def execReturnVal (st : CoreState) (v : CoreVal) : StepResult :=
  match st.callStack with
  | [] => .returned v
  | saved :: rest =>
    match writeReg saved.regs saved.dstReg v with
    | .error e => .error e
    | .ok callerRegs' =>
      .cont {
        st with
        fnId := saved.fnId
        pc := saved.returnPc
        regs := callerRegs'
        thisVal := saved.thisVal
        callStack := rest
      }

/-! ### Small-Step Core `.ibc` Interpreter -/

/-- Execute one `.ibc` instruction from `st`. -/
def evalStep (st : CoreState) : StepResult :=
  if hfn : st.fnId < st.funcs.size then
    let fn := st.funcs[st.fnId]
    if 0 ≤ st.pc then
      let pcNat := st.pc.toNat
      if hpc : pcNat < fn.code.size then
        let opByte := fn.code[pcNat]
        match Opcode.fromUInt8 opByte with
        | none => .error (.invalidOpcode opByte)
        | some op =>
          if pcNat + op.byteLen ≤ fn.code.size then
            match op with
            -- Returns & moves
            | .ret =>
              let r := byteAt fn.code (pcNat + 1)
              match readReg st.regs r with
              | .error e => .error e
              | .ok v => execReturnVal st v
            | .retUndef =>
              execReturnVal st .undef
            | .mov =>
              execUnary st fn.code pcNat 3 id
            | .loadUndef =>
              execLoad st fn.code pcNat 2 .undef
            | .loadNull =>
              execLoad st fn.code pcNat 2 .null
            | .loadTrue =>
              execLoad st fn.code pcNat 2 (.bool true)
            | .loadFalse =>
              execLoad st fn.code pcNat 2 (.bool false)
            | .loadZero =>
              execLoad st fn.code pcNat 2 (.num 0)
            | .loadOne =>
              execLoad st fn.code pcNat 2 (.num 1)
            | .loadI8 =>
              execLoad st fn.code pcNat 3 (.num (readI8 fn.code (pcNat + 2)))
            | .loadI16 =>
              execLoad st fn.code pcNat 4 (.num (readI16 fn.code (pcNat + 2)))
            | .loadI32 =>
              execLoad st fn.code pcNat 6 (.num (readI32 fn.code (pcNat + 2)))
            | .loadConstF64 =>
              let idx := readU16 fn.code (pcNat + 2)
              if hidx : idx < fn.consts.size then
                execLoad st fn.code pcNat 4 fn.consts[idx]
              else
                .error (.invalidConst idx)
            | .loadThis =>
              execLoad st fn.code pcNat 2 st.thisVal

            -- Arithmetic & unary
            | .add | .addN =>
              execBinary st fn.code pcNat 4 evalAdd
            | .sub | .subN =>
              execBinary st fn.code pcNat 4 evalSub
            | .mul | .mulN =>
              execBinary st fn.code pcNat 4 evalMul
            | .div | .divN =>
              execBinary st fn.code pcNat 4 evalDiv
            | .mod =>
              execBinary st fn.code pcNat 4 evalMod
            | .neg =>
              execUnary st fn.code pcNat 3 evalNeg
            | .bitAnd =>
              execBinary st fn.code pcNat 4 evalBitAnd
            | .bitOr =>
              execBinary st fn.code pcNat 4 evalBitOr
            | .bitXor =>
              execBinary st fn.code pcNat 4 evalBitXor
            | .bitNot =>
              execUnary st fn.code pcNat 3 evalBitNot
            | .shl =>
              execBinary st fn.code pcNat 4 evalShl
            | .shr =>
              execBinary st fn.code pcNat 4 evalShr
            | .ushr =>
              execBinary st fn.code pcNat 4 evalUShr
            | .not =>
              execUnary st fn.code pcNat 3 (fun v => .bool (!v.isTruthy))
            | .addI8N =>
              let imm := readI8 fn.code (pcNat + 3)
              execUnary st fn.code pcNat 4 (fun v => evalAddI8N v imm)
            | .bitAndI8N =>
              let imm := readI8 fn.code (pcNat + 3)
              execUnary st fn.code pcNat 4 (fun v => evalBitAndI8N v imm)
            | .shlI8 =>
              let imm := Int.ofNat (byteAt fn.code (pcNat + 3))
              execUnary st fn.code pcNat 4 (fun v => evalShl v (.num imm))
            | .shrI8 =>
              let imm := Int.ofNat (byteAt fn.code (pcNat + 3))
              execUnary st fn.code pcNat 4 (fun v => evalShr v (.num imm))
            | .ushrI8 =>
              let imm := Int.ofNat (byteAt fn.code (pcNat + 3))
              execUnary st fn.code pcNat 4 (fun v => evalUShr v (.num imm))
            | .bitAndU16N =>
              let imm := Int.ofNat (byteAt fn.code (pcNat + 3) + byteAt fn.code (pcNat + 4) * 256)
              execUnary st fn.code pcNat 5 (fun v => evalBitAndI8N v imm)

            -- Comparisons
            | .eq =>
              execBinary st fn.code pcNat 4 (fun a b => .bool (evalAbstractEq a b))
            | .neq =>
              execBinary st fn.code pcNat 4 (fun a b => .bool (!evalAbstractEq a b))
            | .strictEq =>
              execBinary st fn.code pcNat 4 (fun a b => .bool (evalStrictEq a b))
            | .strictNeq =>
              execBinary st fn.code pcNat 4 (fun a b => .bool (!evalStrictEq a b))
            | .lt =>
              execBinary st fn.code pcNat 4 (fun a b => .bool (evalLt a b))
            | .le =>
              execBinary st fn.code pcNat 4 (fun a b => .bool (evalLe a b))
            | .gt =>
              execBinary st fn.code pcNat 4 (fun a b => .bool (evalGt a b))
            | .ge =>
              execBinary st fn.code pcNat 4 (fun a b => .bool (evalGe a b))

            -- Control flow
            | .jmp =>
              let tgt := st.pc + readI16 fn.code (pcNat + 1)
              .cont { st with pc := tgt }
            | .jmp8 =>
              let tgt := st.pc + readI8 fn.code (pcNat + 1)
              .cont { st with pc := tgt }
            | .jmp32 =>
              let tgt := st.pc + readI32 fn.code (pcNat + 1)
              .cont { st with pc := tgt }
            | .jtrue =>
              let tgt := st.pc + readI16 fn.code (pcNat + 2)
              execCondJump1 st fn.code pcNat 4 tgt CoreVal.isTruthy
            | .jtrue8 =>
              let tgt := st.pc + readI8 fn.code (pcNat + 2)
              execCondJump1 st fn.code pcNat 3 tgt CoreVal.isTruthy
            | .jfalse =>
              let tgt := st.pc + readI16 fn.code (pcNat + 2)
              execCondJump1 st fn.code pcNat 4 tgt (fun v => !v.isTruthy)
            | .jfalse8 =>
              let tgt := st.pc + readI8 fn.code (pcNat + 2)
              execCondJump1 st fn.code pcNat 3 tgt (fun v => !v.isTruthy)
            | .jNullish =>
              let tgt := st.pc + readI16 fn.code (pcNat + 2)
              execCondJump1 st fn.code pcNat 4 tgt (fun v => v == .undef || v == .null)
            | .jNullish8 =>
              let tgt := st.pc + readI8 fn.code (pcNat + 2)
              execCondJump1 st fn.code pcNat 3 tgt (fun v => v == .undef || v == .null)
            | .jNotNullish =>
              let tgt := st.pc + readI16 fn.code (pcNat + 2)
              execCondJump1 st fn.code pcNat 4 tgt (fun v => v != .undef && v != .null)
            | .jNotNullish8 =>
              let tgt := st.pc + readI8 fn.code (pcNat + 2)
              execCondJump1 st fn.code pcNat 3 tgt (fun v => v != .undef && v != .null)
            | .jless | .jlessN =>
              let tgt := st.pc + readI16 fn.code (pcNat + 3)
              execCondJump2 st fn.code pcNat 5 tgt evalLt
            | .jless8 | .jlessN8 =>
              let tgt := st.pc + readI8 fn.code (pcNat + 3)
              execCondJump2 st fn.code pcNat 4 tgt evalLt
            | .jleN =>
              let tgt := st.pc + readI16 fn.code (pcNat + 3)
              execCondJump2 st fn.code pcNat 5 tgt evalLe
            | .jleN8 =>
              let tgt := st.pc + readI8 fn.code (pcNat + 3)
              execCondJump2 st fn.code pcNat 4 tgt evalLe
            | .jstrictEq =>
              let tgt := st.pc + readI16 fn.code (pcNat + 3)
              execCondJump2 st fn.code pcNat 5 tgt evalStrictEq
            | .jstrictEq8 =>
              let tgt := st.pc + readI8 fn.code (pcNat + 3)
              execCondJump2 st fn.code pcNat 4 tgt evalStrictEq
            | .jstrictNeq =>
              let tgt := st.pc + readI16 fn.code (pcNat + 3)
              execCondJump2 st fn.code pcNat 5 tgt (fun a b => !evalStrictEq a b)
            | .jstrictNeq8 =>
              let tgt := st.pc + readI8 fn.code (pcNat + 3)
              execCondJump2 st fn.code pcNat 4 tgt (fun a b => !evalStrictEq a b)
            | .jstrictEqI8 =>
              let imm := readI8 fn.code (pcNat + 2)
              let tgt := st.pc + readI16 fn.code (pcNat + 3)
              execCondJump1 st fn.code pcNat 5 tgt (fun v => evalStrictEq v (.num imm))
            | .jstrictEqI8_8 =>
              let imm := readI8 fn.code (pcNat + 2)
              let tgt := st.pc + readI8 fn.code (pcNat + 3)
              execCondJump1 st fn.code pcNat 4 tgt (fun v => evalStrictEq v (.num imm))
            | .jstrictNeqI8 =>
              let imm := readI8 fn.code (pcNat + 2)
              let tgt := st.pc + readI16 fn.code (pcNat + 3)
              execCondJump1 st fn.code pcNat 5 tgt (fun v => !evalStrictEq v (.num imm))
            | .jstrictNeqI8_8 =>
              let imm := readI8 fn.code (pcNat + 2)
              let tgt := st.pc + readI8 fn.code (pcNat + 3)
              execCondJump1 st fn.code pcNat 4 tgt (fun v => !evalStrictEq v (.num imm))
            | .jTypeOf =>
              let tag := byteAt fn.code (pcNat + 2)
              let tgt := st.pc + readI16 fn.code (pcNat + 3)
              execCondJump1 st fn.code pcNat 5 tgt (fun v => evalTypeOfMatches v tag)
            | .jTypeOf8 =>
              let tag := byteAt fn.code (pcNat + 2)
              let tgt := st.pc + readI8 fn.code (pcNat + 3)
              execCondJump1 st fn.code pcNat 4 tgt (fun v => evalTypeOfMatches v tag)
            | .incAndJLessN =>
              let ra := byteAt fn.code (pcNat + 1)
              let rb := byteAt fn.code (pcNat + 2)
              let tgt := st.pc + readI16 fn.code (pcNat + 3)
              match readReg st.regs ra with
              | .error e => .error e
              | .ok va =>
                match readReg st.regs rb with
                | .error e => .error e
                | .ok vb =>
                  let va' := evalAddI8N va 1
                  match writeReg st.regs ra va' with
                  | .error e => .error e
                  | .ok regs' =>
                    let nextPc := if evalLt va' vb then tgt else st.pc + 5
                    .cont { st with pc := nextPc, regs := regs' }
            | .incAndJLessN8 =>
              let ra := byteAt fn.code (pcNat + 1)
              let rb := byteAt fn.code (pcNat + 2)
              let tgt := st.pc + readI8 fn.code (pcNat + 3)
              match readReg st.regs ra with
              | .error e => .error e
              | .ok va =>
                match readReg st.regs rb with
                | .error e => .error e
                | .ok vb =>
                  let va' := evalAddI8N va 1
                  match writeReg st.regs ra va' with
                  | .error e => .error e
                  | .ok regs' =>
                    let nextPc := if evalLt va' vb then tgt else st.pc + 4
                    .cont { st with pc := nextPc, regs := regs' }

            -- Closures & calls across frames
            | .newClosure =>
              let targetFnId := readU16 fn.code (pcNat + 2)
              execLoad st fn.code pcNat 5 (.closure targetFnId)
            | .call =>
              let dst := byteAt fn.code (pcNat + 1)
              let base := byteAt fn.code (pcNat + 2)
              let argc := byteAt fn.code (pcNat + 3)
              if dst < st.regs.size then
                match readReg st.regs base with
                | .error e => .error e
                | .ok callee =>
                  match readReg st.regs (base + 1) with
                  | .error e => .error e
                  | .ok argThis =>
                    match readRegSlice st.regs (base + 2) argc with
                    | .error e => .error e
                    | .ok args =>
                      match callee with
                      | .closure targetFnId =>
                        if htarget : targetFnId < st.funcs.size then
                          let calleeFn := st.funcs[targetFnId]
                          let newRegs := initCalleeRegs args calleeFn.numRegs
                          let saved : SavedFrame := {
                            fnId := st.fnId
                            returnPc := st.pc + 4
                            regs := st.regs
                            thisVal := st.thisVal
                            dstReg := dst
                          }
                          .cont {
                            st with
                            fnId := targetFnId
                            pc := 0
                            regs := newRegs
                            thisVal := argThis
                            callStack := saved :: st.callStack
                          }
                        else
                          .error (.invalidFn targetFnId)
                      | _ => .error (.typeError "call target is not a closure")
              else
                .error (.oobReg dst)

            -- Exceptions
            | .throw =>
              let r := byteAt fn.code (pcNat + 1)
              match readReg st.regs r with
              | .error e => .error e
              | .ok v => .thrown v

            -- Heap/object/PIC opcodes outside the pure core ISA subset
            | op => .error (.unsupportedOpcode op)
          else
            .error (.truncatedInst pcNat op)
      else
        .error (.oobPc st.pc)
    else
      .error (.oobPc st.pc)
  else
    .error (.invalidFn st.fnId)

/-- Fuel-bounded multi-step evaluator. -/
def evalFuel : Nat → CoreState → EvalResult
  | 0, st => .outOfFuel st
  | fuel + 1, st =>
    match evalStep st with
    | .cont st' => evalFuel fuel st'
    | .returned v => .returned v
    | .thrown v => .thrown v
    | .error e => .error e

/-- Execute a multi-function `.ibc` program starting at `entryFnId`. -/
def evalProgram (funcs : Array CoreFunc) (entryFnId : Nat := 0) (fuel : Nat := 10000) : EvalResult :=
  if h : entryFnId < funcs.size then
    let entry := funcs[entryFnId]
    let initRegs := Array.replicate entry.numRegs CoreVal.undef
    evalFuel fuel { funcs, fnId := entryFnId, pc := 0, regs := initRegs }
  else
    .error (.invalidFn entryFnId)

/-- Execute a single `.ibc` function stream starting at PC 0 with `numRegs` registers. -/
def evalCore (code : Array UInt8) (numRegs : Nat) (fuel : Nat)
    (consts : Array CoreVal := #[]) : EvalResult :=
  evalProgram #[{ code, numRegs, consts }] 0 fuel

/-! ### Machine-Checked Soundness: Verified Streams Never Trap OOB -/

/-- A single frame is valid when `fnId` is in bounds, `regs.size` matches `numRegs`,
    and `pc` is reachable in the function's bytecode stream. -/
def FrameValid (funcs : Array CoreFunc) (fnId : Nat) (pc : Int) (regs : Array CoreVal) : Prop :=
  ∃ (hfn : fnId < funcs.size),
    regs.size = funcs[fnId].numRegs ∧
    ReachablePC funcs[fnId].code pc

/-- Every saved caller frame on the call stack has a valid return frame and in-bounds `dstReg`. -/
def StackValid (funcs : Array CoreFunc) (stack : List SavedFrame) : Prop :=
  ∀ sf ∈ stack,
    FrameValid funcs sf.fnId sf.returnPc sf.regs ∧
    sf.dstReg < sf.regs.size

/-- Full machine invariant preserved across `evalStep` for verified `.ibc` programs. -/
def StateValid (st : CoreState) : Prop :=
  (∀ (i : Nat) (hi : i < st.funcs.size),
    verifyStream st.funcs[i].code st.funcs[i].numRegs = true) ∧
  FrameValid st.funcs st.fnId st.pc st.regs ∧
  StackValid st.funcs st.callStack

/-- Predicate characterizing fetch and bounds errors that verified bytecode cannot trigger. -/
def EvalError.isOobOrFetch : EvalError → Prop
  | .oobPc _ => True
  | .oobReg _ => True
  | .invalidOpcode _ => True
  | .truncatedInst _ _ => True
  | _ => False

/-- Outcome predicate: neither an OOB/fetch fault, and if continuing, preserves `StateValid`. -/
def StepSafe (res : StepResult) : Prop :=
  (∀ e, res = .error e → ¬ e.isOobOrFetch) ∧
  (∀ st', res = .cont st' → StateValid st')

private theorem readReg_ok (regs : Array CoreVal) (r : Nat) (h : r < regs.size) :
    readReg regs r = .ok regs[r] := by
  simp [readReg, h]

private theorem writeReg_ok (regs : Array CoreVal) (r : Nat) (v : CoreVal) (h : r < regs.size) :
    writeReg regs r v = .ok (regs.set r v h) := by
  simp [writeReg, h]

private theorem readRegSlice_ok (regs : Array CoreVal) (start count : Nat)
    (h : start + count ≤ regs.size) :
    ∃ vs, readRegSlice regs start count = .ok vs := by
  induction count generalizing start with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    have hlt : start < regs.size := by omega
    have hrec : (start + 1) + n ≤ regs.size := by omega
    obtain ⟨vs, hvs⟩ := ih (start + 1) hrec
    exact ⟨regs[start] :: vs, by simp [readRegSlice, readReg, hlt, hvs]⟩

private theorem execLoad_safe (st : CoreState) (hfn : st.fnId < st.funcs.size)
    (hver : ∀ (i : Nat) (hi : i < st.funcs.size), verifyStream st.funcs[i].code st.funcs[i].numRegs = true)
    (hsz : st.regs.size = st.funcs[st.fnId].numRegs)
    (hstack : StackValid st.funcs st.callStack)
    (pcNat len : Nat) (v : CoreVal)
    (hdst : byteAt st.funcs[st.fnId].code (pcNat + 1) < st.regs.size)
    (hreach' : ReachablePC st.funcs[st.fnId].code (st.pc + len)) :
    StepSafe (execLoad st st.funcs[st.fnId].code pcNat len v) := by
  simp only [execLoad, writeReg_ok st.regs _ v hdst]
  refine ⟨(by intro e h; cases h), ?_⟩
  intro st' h
  injection h with heq
  subst heq
  exact ⟨hver, ⟨hfn, by simp [hsz], hreach'⟩, hstack⟩

private theorem execUnary_safe (st : CoreState) (hfn : st.fnId < st.funcs.size)
    (hver : ∀ (i : Nat) (hi : i < st.funcs.size), verifyStream st.funcs[i].code st.funcs[i].numRegs = true)
    (hsz : st.regs.size = st.funcs[st.fnId].numRegs)
    (hstack : StackValid st.funcs st.callStack)
    (pcNat len : Nat) (f : CoreVal → CoreVal)
    (hdst : byteAt st.funcs[st.fnId].code (pcNat + 1) < st.regs.size)
    (hsrc : byteAt st.funcs[st.fnId].code (pcNat + 2) < st.regs.size)
    (hreach' : ReachablePC st.funcs[st.fnId].code (st.pc + len)) :
    StepSafe (execUnary st st.funcs[st.fnId].code pcNat len f) := by
  simp only [execUnary, readReg_ok st.regs _ hsrc, writeReg_ok st.regs _ _ hdst]
  refine ⟨(by intro e h; cases h), ?_⟩
  intro st' h
  injection h with heq
  subst heq
  exact ⟨hver, ⟨hfn, by simp [hsz], hreach'⟩, hstack⟩

private theorem execBinary_safe (st : CoreState) (hfn : st.fnId < st.funcs.size)
    (hver : ∀ (i : Nat) (hi : i < st.funcs.size), verifyStream st.funcs[i].code st.funcs[i].numRegs = true)
    (hsz : st.regs.size = st.funcs[st.fnId].numRegs)
    (hstack : StackValid st.funcs st.callStack)
    (pcNat len : Nat) (f : CoreVal → CoreVal → CoreVal)
    (hdst : byteAt st.funcs[st.fnId].code (pcNat + 1) < st.regs.size)
    (hlhs : byteAt st.funcs[st.fnId].code (pcNat + 2) < st.regs.size)
    (hrhs : byteAt st.funcs[st.fnId].code (pcNat + 3) < st.regs.size)
    (hreach' : ReachablePC st.funcs[st.fnId].code (st.pc + len)) :
    StepSafe (execBinary st st.funcs[st.fnId].code pcNat len f) := by
  simp only [execBinary, readReg_ok st.regs _ hlhs, readReg_ok st.regs _ hrhs,
    writeReg_ok st.regs _ _ hdst]
  refine ⟨(by intro e h; cases h), ?_⟩
  intro st' h
  injection h with heq
  subst heq
  exact ⟨hver, ⟨hfn, by simp [hsz], hreach'⟩, hstack⟩

private theorem execCondJump1_safe (st : CoreState) (hfn : st.fnId < st.funcs.size)
    (hver : ∀ (i : Nat) (hi : i < st.funcs.size), verifyStream st.funcs[i].code st.funcs[i].numRegs = true)
    (hsz : st.regs.size = st.funcs[st.fnId].numRegs)
    (hstack : StackValid st.funcs st.callStack)
    (pcNat len : Nat) (tgt : Int) (pred : CoreVal → Bool)
    (hr : byteAt st.funcs[st.fnId].code (pcNat + 1) < st.regs.size)
    (hreachTgt : ReachablePC st.funcs[st.fnId].code tgt)
    (hreachFall : ReachablePC st.funcs[st.fnId].code (st.pc + len)) :
    StepSafe (execCondJump1 st st.funcs[st.fnId].code pcNat len tgt pred) := by
  simp only [execCondJump1, readReg_ok st.regs _ hr]
  refine ⟨(by intro e h; cases h), ?_⟩
  intro st' h
  injection h with heq
  subst heq
  refine ⟨hver, ⟨hfn, hsz, ?_⟩, hstack⟩
  split
  · exact hreachTgt
  · exact hreachFall

private theorem execCondJump2_safe (st : CoreState) (hfn : st.fnId < st.funcs.size)
    (hver : ∀ (i : Nat) (hi : i < st.funcs.size), verifyStream st.funcs[i].code st.funcs[i].numRegs = true)
    (hsz : st.regs.size = st.funcs[st.fnId].numRegs)
    (hstack : StackValid st.funcs st.callStack)
    (pcNat len : Nat) (tgt : Int) (pred : CoreVal → CoreVal → Bool)
    (hra : byteAt st.funcs[st.fnId].code (pcNat + 1) < st.regs.size)
    (hrb : byteAt st.funcs[st.fnId].code (pcNat + 2) < st.regs.size)
    (hreachTgt : ReachablePC st.funcs[st.fnId].code tgt)
    (hreachFall : ReachablePC st.funcs[st.fnId].code (st.pc + len)) :
    StepSafe (execCondJump2 st st.funcs[st.fnId].code pcNat len tgt pred) := by
  simp only [execCondJump2, readReg_ok st.regs _ hra, readReg_ok st.regs _ hrb]
  refine ⟨(by intro e h; cases h), ?_⟩
  intro st' h
  injection h with heq
  subst heq
  refine ⟨hver, ⟨hfn, hsz, ?_⟩, hstack⟩
  split
  · exact hreachTgt
  · exact hreachFall

private theorem execReturnVal_safe (st : CoreState)
    (hver : ∀ (i : Nat) (hi : i < st.funcs.size), verifyStream st.funcs[i].code st.funcs[i].numRegs = true)
    (hstack : StackValid st.funcs st.callStack)
    (v : CoreVal) :
    StepSafe (execReturnVal st v) := by
  unfold execReturnVal
  cases hcs : st.callStack with
  | nil =>
    exact ⟨(by intro e h; cases h), (by intro st' h; cases h)⟩
  | cons saved rest =>
    have hsf := hstack saved (by rw [hcs]; exact List.mem_cons_self)
    obtain ⟨⟨hfnS, hszS, hreachS⟩, hdstS⟩ := hsf
    simp only [writeReg_ok saved.regs saved.dstReg v hdstS]
    refine ⟨(by intro e h; cases h), ?_⟩
    intro st' h
    injection h with heq
    subst heq
    refine ⟨hver, ⟨hfnS, by simp [hszS], hreachS⟩, ?_⟩
    intro sf hmem
    exact hstack sf (by rw [hcs]; exact List.mem_cons_of_mem saved hmem)

private theorem nonOobError_safe (e : EvalError) (hne : ¬ e.isOobOrFetch) :
    StepSafe (.error e) := by
  refine ⟨?_, (by intro st' h; cases h)⟩
  intro e' h
  injection h with heq
  subst heq
  exact hne

private theorem thrown_safe (v : CoreVal) : StepSafe (.thrown v) :=
  ⟨(by intro e h; cases h), (by intro st' h; cases h)⟩

/-- Single-step preservation & OOB-trap freedom for any valid verified machine state. -/
theorem evalStep_safe (st : CoreState) (hvalid : StateValid st) :
    StepSafe (evalStep st) := by
  obtain ⟨hver, ⟨hfn, hsz, hreach⟩, hstack⟩ := hvalid
  have hv := hver st.fnId hfn
  obtain ⟨hnn, hlt, _⟩ := verifyStream_reachable_boundary _ _ hv st.pc hreach
  obtain ⟨_, op, hop, hlen, hregs⟩ := verifyStream_reachable_regs_in_bounds _ _ hv st.pc hreach
  have hreg_lt : ∀ r ∈ decodedRegs st.funcs[st.fnId].code st.pc.toNat op, r < st.regs.size := by
    intro r hr
    rw [hsz]
    exact hregs r hr
  have hfall : op.isTerminator = false →
      ReachablePC st.funcs[st.fnId].code (st.pc + op.byteLen) := by
    intro hnt
    exact ReachablePC.step hreach (StepOutcome.fallthrough st.pc hnn hlt op hop hlen hnt)
  have hjump : ∀ tgt, jumpTarget? st.funcs[st.fnId].code st.pc.toNat op = some tgt →
      ReachablePC st.funcs[st.fnId].code tgt := by
    intro tgt htgt
    exact ReachablePC.step hreach (StepOutcome.jump st.pc hnn hlt op hop hlen tgt htgt)
  unfold evalStep
  simp only [hfn, ↓reduceDIte, hnn, ↓reduceIte, hlt, hop, hlen]
  cases op with
  | ret =>
    have hr : byteAt st.funcs[st.fnId].code (st.pc.toNat + 1) < st.regs.size :=
      hreg_lt _ (by simp [decodedRegs, Opcode.regPattern])
    simp only [readReg_ok st.regs _ hr]
    exact execReturnVal_safe st hver hstack _
  | retUndef =>
    exact execReturnVal_safe st hver hstack .undef
  | mov =>
    exact execUnary_safe st hfn hver hsz hstack st.pc.toNat 3 id
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hfall rfl)
  | loadUndef | loadNull | loadTrue | loadFalse | loadZero | loadOne | loadThis =>
    exact execLoad_safe st hfn hver hsz hstack st.pc.toNat 2 _
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hfall rfl)
  | loadI8 =>
    exact execLoad_safe st hfn hver hsz hstack st.pc.toNat 3 _
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hfall rfl)
  | loadI16 =>
    exact execLoad_safe st hfn hver hsz hstack st.pc.toNat 4 _
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hfall rfl)
  | loadI32 =>
    exact execLoad_safe st hfn hver hsz hstack st.pc.toNat 6 _
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hfall rfl)
  | loadConstF64 =>
    dsimp only
    split
    · exact execLoad_safe st hfn hver hsz hstack st.pc.toNat 4 _
        (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
        (hfall rfl)
    · exact nonOobError_safe _ (by simp [EvalError.isOobOrFetch])
  | add | addN | sub | subN | mul | mulN | div | divN | mod
  | bitAnd | bitOr | bitXor | shl | shr | ushr
  | eq | neq | strictEq | strictNeq | lt | le | gt | ge =>
    exact execBinary_safe st hfn hver hsz hstack st.pc.toNat 4 _
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hfall rfl)
  | neg | bitNot | not =>
    exact execUnary_safe st hfn hver hsz hstack st.pc.toNat 3 _
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hfall rfl)
  | addI8N | bitAndI8N | shlI8 | shrI8 | ushrI8 =>
    exact execUnary_safe st hfn hver hsz hstack st.pc.toNat 4 _
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hfall rfl)
  | bitAndU16N =>
    exact execUnary_safe st hfn hver hsz hstack st.pc.toNat 5 _
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hfall rfl)
  | jmp =>
    refine ⟨(by intro e h; cases h), ?_⟩
    intro st' h
    injection h with heq
    subst heq
    have htgt : jumpTarget? st.funcs[st.fnId].code st.pc.toNat .jmp =
        some ((st.pc.toNat : Int) + readI16 st.funcs[st.fnId].code (st.pc.toNat + 1)) := rfl
    have hpcEq : (st.pc.toNat : Int) = st.pc := by omega
    rw [hpcEq] at htgt
    exact ⟨hver, ⟨hfn, hsz, hjump _ htgt⟩, hstack⟩
  | jmp8 =>
    refine ⟨(by intro e h; cases h), ?_⟩
    intro st' h
    injection h with heq
    subst heq
    have htgt : jumpTarget? st.funcs[st.fnId].code st.pc.toNat .jmp8 =
        some ((st.pc.toNat : Int) + readI8 st.funcs[st.fnId].code (st.pc.toNat + 1)) := rfl
    have hpcEq : (st.pc.toNat : Int) = st.pc := by omega
    rw [hpcEq] at htgt
    exact ⟨hver, ⟨hfn, hsz, hjump _ htgt⟩, hstack⟩
  | jmp32 =>
    refine ⟨(by intro e h; cases h), ?_⟩
    intro st' h
    injection h with heq
    subst heq
    have htgt : jumpTarget? st.funcs[st.fnId].code st.pc.toNat .jmp32 =
        some ((st.pc.toNat : Int) + readI32 st.funcs[st.fnId].code (st.pc.toNat + 1)) := rfl
    have hpcEq : (st.pc.toNat : Int) = st.pc := by omega
    rw [hpcEq] at htgt
    exact ⟨hver, ⟨hfn, hsz, hjump _ htgt⟩, hstack⟩
  | jtrue | jfalse | jNullish | jNotNullish =>
    have hpcEq : (st.pc.toNat : Int) = st.pc := by omega
    exact execCondJump1_safe st hfn hver hsz hstack st.pc.toNat 4 _ _
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hjump _ (by simp [jumpTarget?, hpcEq]))
      (hfall rfl)
  | jtrue8 | jfalse8 | jNullish8 | jNotNullish8 =>
    have hpcEq : (st.pc.toNat : Int) = st.pc := by omega
    exact execCondJump1_safe st hfn hver hsz hstack st.pc.toNat 3 _ _
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hjump _ (by simp [jumpTarget?, hpcEq]))
      (hfall rfl)
  | jstrictEqI8 | jstrictNeqI8 | jTypeOf =>
    have hpcEq : (st.pc.toNat : Int) = st.pc := by omega
    exact execCondJump1_safe st hfn hver hsz hstack st.pc.toNat 5 _ _
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hjump _ (by simp [jumpTarget?, hpcEq]))
      (hfall rfl)
  | jstrictEqI8_8 | jstrictNeqI8_8 | jTypeOf8 =>
    have hpcEq : (st.pc.toNat : Int) = st.pc := by omega
    exact execCondJump1_safe st hfn hver hsz hstack st.pc.toNat 4 _ _
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hjump _ (by simp [jumpTarget?, hpcEq]))
      (hfall rfl)
  | jless | jlessN | jleN | jstrictEq | jstrictNeq =>
    have hpcEq : (st.pc.toNat : Int) = st.pc := by omega
    exact execCondJump2_safe st hfn hver hsz hstack st.pc.toNat 5 _ _
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hjump _ (by simp [jumpTarget?, hpcEq]))
      (hfall rfl)
  | jless8 | jlessN8 | jleN8 | jstrictEq8 | jstrictNeq8 =>
    have hpcEq : (st.pc.toNat : Int) = st.pc := by omega
    exact execCondJump2_safe st hfn hver hsz hstack st.pc.toNat 4 _ _
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hjump _ (by simp [jumpTarget?, hpcEq]))
      (hfall rfl)
  | incAndJLessN =>
    have hra : byteAt st.funcs[st.fnId].code (st.pc.toNat + 1) < st.regs.size :=
      hreg_lt _ (by simp [decodedRegs, Opcode.regPattern])
    have hrb : byteAt st.funcs[st.fnId].code (st.pc.toNat + 2) < st.regs.size :=
      hreg_lt _ (by simp [decodedRegs, Opcode.regPattern])
    have htgt : jumpTarget? st.funcs[st.fnId].code st.pc.toNat .incAndJLessN =
        some ((st.pc.toNat : Int) + readI16 st.funcs[st.fnId].code (st.pc.toNat + 3)) := rfl
    have hpcEq : (st.pc.toNat : Int) = st.pc := by omega
    rw [hpcEq] at htgt
    simp only [readReg_ok st.regs _ hra, readReg_ok st.regs _ hrb, writeReg_ok st.regs _ _ hra]
    refine ⟨(by intro e h; cases h), ?_⟩
    intro st' h
    injection h with heq
    subst heq
    refine ⟨hver, ⟨hfn, by simp [hsz], ?_⟩, hstack⟩
    split
    · exact hjump _ htgt
    · exact hfall rfl
  | incAndJLessN8 =>
    have hra : byteAt st.funcs[st.fnId].code (st.pc.toNat + 1) < st.regs.size :=
      hreg_lt _ (by simp [decodedRegs, Opcode.regPattern])
    have hrb : byteAt st.funcs[st.fnId].code (st.pc.toNat + 2) < st.regs.size :=
      hreg_lt _ (by simp [decodedRegs, Opcode.regPattern])
    have htgt : jumpTarget? st.funcs[st.fnId].code st.pc.toNat .incAndJLessN8 =
        some ((st.pc.toNat : Int) + readI8 st.funcs[st.fnId].code (st.pc.toNat + 3)) := rfl
    have hpcEq : (st.pc.toNat : Int) = st.pc := by omega
    rw [hpcEq] at htgt
    simp only [readReg_ok st.regs _ hra, readReg_ok st.regs _ hrb, writeReg_ok st.regs _ _ hra]
    refine ⟨(by intro e h; cases h), ?_⟩
    intro st' h
    injection h with heq
    subst heq
    refine ⟨hver, ⟨hfn, by simp [hsz], ?_⟩, hstack⟩
    split
    · exact hjump _ htgt
    · exact hfall rfl
  | newClosure =>
    exact execLoad_safe st hfn hver hsz hstack st.pc.toNat 5 _
      (hreg_lt _ (by simp [decodedRegs, Opcode.regPattern]))
      (hfall rfl)
  | call =>
    have hdst : byteAt st.funcs[st.fnId].code (st.pc.toNat + 1) < st.regs.size :=
      hreg_lt _ (by simp [decodedRegs, Opcode.regPattern])
    have hbase : byteAt st.funcs[st.fnId].code (st.pc.toNat + 2) < st.regs.size := by
      apply hreg_lt
      simp only [decodedRegs, Opcode.regPattern, List.mem_cons, List.mem_map, List.mem_range]
      exact Or.inr ⟨0, by omega, by omega⟩
    have hthis : byteAt st.funcs[st.fnId].code (st.pc.toNat + 2) + 1 < st.regs.size := by
      apply hreg_lt
      simp only [decodedRegs, Opcode.regPattern, List.mem_cons, List.mem_map, List.mem_range]
      exact Or.inr ⟨1, by omega, by omega⟩
    have hwin : byteAt st.funcs[st.fnId].code (st.pc.toNat + 2) + 2 +
        byteAt st.funcs[st.fnId].code (st.pc.toNat + 3) ≤ st.regs.size := by
      cases hargc : byteAt st.funcs[st.fnId].code (st.pc.toNat + 3) with
      | zero => omega
      | succ k =>
        have hlast : byteAt st.funcs[st.fnId].code (st.pc.toNat + 2) + (2 + k) < st.regs.size := by
          apply hreg_lt
          simp only [decodedRegs, Opcode.regPattern, List.mem_cons, List.mem_map, List.mem_range]
          exact Or.inr ⟨2 + k, by omega, rfl⟩
        omega
    obtain ⟨args, hargs⟩ := readRegSlice_ok st.regs _ _ hwin
    simp only [hdst, ↓reduceIte, readReg_ok st.regs _ hbase, readReg_ok st.regs _ hthis, hargs]
    cases hcal : st.regs[byteAt st.funcs[st.fnId].code (st.pc.toNat + 2)] with
    | closure targetFnId =>
      dsimp only
      split
      · rename_i htarget
        refine ⟨(by intro e h; cases h), ?_⟩
        intro st' h
        injection h with heq
        subst heq
        refine ⟨hver, ⟨htarget, by simp [initCalleeRegs], ReachablePC.entry⟩, ?_⟩
        intro sf hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact ⟨⟨hfn, hsz, hfall rfl⟩, hdst⟩
        · exact hstack sf hmem'
      · exact nonOobError_safe _ (by simp [EvalError.isOobOrFetch])
    | undef | null | bool _ | num _ | nan =>
      exact nonOobError_safe _ (by simp [EvalError.isOobOrFetch])
  | throw =>
    have hr : byteAt st.funcs[st.fnId].code (st.pc.toNat + 1) < st.regs.size :=
      hreg_lt _ (by simp [decodedRegs, Opcode.regPattern])
    simp only [readReg_ok st.regs _ hr]
    exact thrown_safe _
  | loadStr | loadStr8 | loadStr16 | loadGlobal | typeOf
  | newObject | newObjectWithBuffer | newObjectWithBuffer8
  | getById | getById8 | putById | putById8
  | getGlobalById | getGlobalById8 | putGlobalById | putGlobalById8
  | getByVal | putByVal | getByIdx | getByIdx16 | putByIdx | putByIdx16
  | newArray | newArray8 | newArrayWithBuffer | newArrayWithBuffer8 | arrayPush | getLength
  | putOwnBySlot | newObjectWithProto | deleteById | deleteByVal
  | newClosure0 | newClosure0_8 | newClosure8 | newClosure1 | newClosure1_8
  | setClosureUpval | getUpval | getUpvals | newCell | loadCell | storeCell
  | construct | callBuiltin | call0 | call1 | call2 | call3
  | callThis0 | callThis1 | callThis2
  | callProp0 | callProp0_8 | callProp1 | callProp1_8 | callProp2 | callProp2_8 | newRestArray
  | throwError | throwError8 | iterOpen | iterNext | iterNext8 | iterClose
  | requireObject | defineOwn
  | instanceOf | inOp =>
    exact nonOobError_safe _ (by simp [EvalError.isOobOrFetch])

/-- Multi-step OOB and fetch-fault freedom for any valid verified state. -/
theorem evalFuel_valid_never_traps_oob (fuel : Nat) :
    ∀ st, StateValid st →
      ∀ e, evalFuel fuel st = .error e → ¬ e.isOobOrFetch := by
  induction fuel with
  | zero =>
    intro st _ e he
    cases he
  | succ fuel ih =>
    intro st hvalid e he
    have hsafe := evalStep_safe st hvalid
    unfold evalFuel at he
    cases hstep : evalStep st with
    | cont st' =>
      rw [hstep] at he
      exact ih st' (hsafe.2 st' hstep) e he
    | returned _ =>
      rw [hstep] at he; cases he
    | thrown _ =>
      rw [hstep] at he; cases he
    | error e' =>
      rw [hstep] at he
      injection he with heq
      subst heq
      exact hsafe.1 e' hstep

/-- Multi-function theorem: executing any verified `.ibc` program (including `Call`/`Ret`
    across frames) never triggers an OOB-PC, OOB-register, invalid-opcode, or truncation fault. -/
theorem evalProgram_verified_never_traps_oob (funcs : Array CoreFunc) (entryFnId fuel : Nat)
    (hentry : entryFnId < funcs.size)
    (hv : ∀ (i : Nat) (hi : i < funcs.size), verifyStream funcs[i].code funcs[i].numRegs = true) :
    (∀ pc, evalProgram funcs entryFnId fuel ≠ .error (.oobPc pc)) ∧
    (∀ r, evalProgram funcs entryFnId fuel ≠ .error (.oobReg r)) ∧
    (∀ b, evalProgram funcs entryFnId fuel ≠ .error (.invalidOpcode b)) ∧
    (∀ pc op, evalProgram funcs entryFnId fuel ≠ .error (.truncatedInst pc op)) := by
  have hvalid : StateValid {
      funcs := funcs
      fnId := entryFnId
      pc := 0
      regs := Array.replicate funcs[entryFnId].numRegs CoreVal.undef
    } := by
    refine ⟨hv, ⟨hentry, by simp, ReachablePC.entry⟩, ?_⟩
    intro sf hmem; cases hmem
  have hno := evalFuel_valid_never_traps_oob fuel _ hvalid
  have hprog : evalProgram funcs entryFnId fuel =
      evalFuel fuel {
        funcs := funcs
        fnId := entryFnId
        pc := 0
        regs := Array.replicate funcs[entryFnId].numRegs CoreVal.undef
      } := by
    simp [evalProgram, hentry]
  rw [hprog]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pc h; exact hno (.oobPc pc) h trivial
  · intro r h; exact hno (.oobReg r) h trivial
  · intro b h; exact hno (.invalidOpcode b) h trivial
  · intro pc op h; exact hno (.truncatedInst pc op) h trivial

/-- Headline Target 6 theorem: for any single-function `.ibc` bytecode stream accepted
    by `IbexFormal.Verifier.verifyStream`, `evalCore` never returns an OOB-PC, OOB-register,
    invalid-opcode, or truncated-instruction fault. -/
theorem evalCore_verified_never_traps_oob (code : Array UInt8) (numRegs fuel : Nat)
    (consts : Array CoreVal := #[])
    (hv : verifyStream code numRegs = true) :
    (∀ pc, evalCore code numRegs fuel consts ≠ .error (.oobPc pc)) ∧
    (∀ r, evalCore code numRegs fuel consts ≠ .error (.oobReg r)) ∧
    (∀ b, evalCore code numRegs fuel consts ≠ .error (.invalidOpcode b)) ∧
    (∀ pc op, evalCore code numRegs fuel consts ≠ .error (.truncatedInst pc op)) := by
  apply evalProgram_verified_never_traps_oob #[{ code, numRegs, consts }] 0 fuel (by simp)
  intro i hi
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  exact hv

/-! ### Kernel-Checked Executable Tests (`decide`, non-vacuity witnesses) -/

/-- Sum 1..10 = 55 using `IncAndJLessN`:
    0:  LoadZero r0               (sum = 0)
    2:  LoadI8 r1, 1              (i = 1)
    5:  LoadI8 r2, 11             (limit = 11)
    8:  AddN r0, r0, r1           (sum += i)
    12: IncAndJLessN r1, r2, -4   (++i < 11 -> PC 8; -4 = 0xFC, 0xFF)
    17: Ret r0 -/
def sampleSumLoop : Array UInt8 :=
  #[0x07, 0x00,
    0x08, 0x01, 0x01,
    0x08, 0x02, 0x0B,
    0x11, 0x00, 0x00, 0x01,
    0x39, 0x01, 0x02, 0xFC, 0xFF,
    0x00, 0x00]

/-- Factorial of 5 = 120 using `Mul`, `AddI8N`, and `JLessN`:
    0:  LoadI8 r0, 1              (acc = 1)
    3:  LoadI8 r1, 5              (n = 5)
    6:  LoadI8 r2, 1              (one = 1)
    9:  JLeN r1, r2, 13           (if n <= 1 goto PC 22)
    14: Mul r0, r0, r1            (acc *= n)
    18: AddI8N r1, r1, -1         (n += -1; -1 = 0xFF)
    22: JLessN r2, r1, -8         (if 1 < n goto PC 14; -8 = 0xF8, 0xFF)
    27: Ret r0 -/
def sampleFactorial5 : Array UInt8 :=
  #[0x08, 0x00, 0x01,
    0x08, 0x01, 0x05,
    0x08, 0x02, 0x01,
    0x36, 0x01, 0x02, 0x0D, 0x00,
    0x14, 0x00, 0x00, 0x01,
    0x23, 0x01, 0x01, 0xFF,
    0x35, 0x02, 0x01, 0xF8, 0xFF,
    0x00, 0x00]

/-- Bitwise + branching sample:
    `(((0x5A & 0x0F) | 0x30) ^ 0x05) = ((10 | 48) ^ 5) = (58 ^ 5) = 63`
    0:  LoadI8 r0, 90             (0x5A)
    3:  BitAndI8N r0, r0, 15      (0x0F -> 10)
    7:  LoadI8 r1, 48             (0x30)
    10: BitOr r0, r0, r1          (58)
    14: LoadI8 r2, 5
    17: BitXor r0, r0, r2         (63)
    21: LoadI8 r1, 63
    24: StrictEq r2, r0, r1       (true)
    28: JFalse r2, 6              (not taken; target PC 34)
    32: Ret r0                    (returns 63)
    34: RetUndef -/
def sampleBitwiseBranch : Array UInt8 :=
  #[0x08, 0x00, 0x5A,
    0x24, 0x00, 0x00, 0x0F,
    0x08, 0x01, 0x30,
    0x1B, 0x00, 0x00, 0x01,
    0x08, 0x02, 0x05,
    0x1C, 0x00, 0x00, 0x02,
    0x08, 0x01, 0x3F,
    0x2A, 0x02, 0x00, 0x01,
    0x33, 0x02, 0x06, 0x00,
    0x00, 0x00,
    0x01]

/-- Helper function `fn1(x, y) = x * 2 + y`:
    0: AddN r2, r0, r0
    4: AddN r2, r2, r1
    8: Ret r2 -/
def sampleCalleeFn : CoreFunc :=
  { code := #[0x11, 0x02, 0x00, 0x00,
              0x11, 0x02, 0x02, 0x01,
              0x00, 0x02],
    numRegs := 3 }

/-- Caller function `fn0() = fn1(10, 7) = 27`:
    0:  NewClosure r1, fn1, 0     (callee in r1)
    5:  LoadUndef r2              (this in r2)
    7:  LoadI8 r3, 10             (arg0 in r3)
    10: LoadI8 r4, 7              (arg1 in r4)
    13: Call dst=r0, base=r1, argc=2
    17: Ret r0 -/
def sampleCallerFn : CoreFunc :=
  { code := #[0x50, 0x01, 0x01, 0x00, 0x00,
              0x03, 0x02,
              0x08, 0x03, 0x0A,
              0x08, 0x04, 0x07,
              0x56, 0x00, 0x01, 0x02,
              0x00, 0x00],
    numRegs := 5 }

/-- Exception throw sample:
    0: LoadI8 r0, 42
    3: Throw r0 -/
def sampleThrow42 : Array UInt8 :=
  #[0x08, 0x00, 0x2A, 0x60, 0x00]

/-- Kernel-checked execution of verified `.ibc` programs (all verified + evaluated via `decide`). -/
theorem sample_core_isa_executions :
    verifyStream sampleValidLoop 2 = true ∧
    evalCore sampleValidLoop 2 100 = .returned (.num 10) ∧
    verifyStream sampleSumLoop 3 = true ∧
    evalCore sampleSumLoop 3 200 = .returned (.num 55) ∧
    verifyStream sampleFactorial5 3 = true ∧
    evalCore sampleFactorial5 3 200 = .returned (.num 120) ∧
    verifyStream sampleBitwiseBranch 3 = true ∧
    evalCore sampleBitwiseBranch 3 100 = .returned (.num 63) ∧
    verifyStream sampleCallerFn.code sampleCallerFn.numRegs = true ∧
    verifyStream sampleCalleeFn.code sampleCalleeFn.numRegs = true ∧
    evalProgram #[sampleCallerFn, sampleCalleeFn] 0 100 = .returned (.num 27) ∧
    verifyStream sampleThrow42 1 = true ∧
    evalCore sampleThrow42 1 100 = .thrown (.num 42) := by
  decide

/-- Non-vacuity witness: unverified bytecode genuinely triggers OOB-PC, OOB-register,
    invalid-opcode, and truncated-instruction faults in `evalCore`. -/
theorem unverified_can_trap_oob :
    evalCore #[0x07, 0x00] 1 10 = .error (.oobPc 2) ∧
    evalCore #[0x07, 0x05, 0x00, 0x00] 2 10 = .error (.oobReg 5) ∧
    evalCore #[0xFF] 1 10 = .error (.invalidOpcode 0xFF) ∧
    evalCore #[0x08, 0x00] 1 10 = .error (.truncatedInst 0 .loadI8) := by
  decide

end IbexFormal.CoreIsa
