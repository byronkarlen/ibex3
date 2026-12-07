/-
  Formal specification and machine-checked proofs for LLP 0002 Target 2:
  `.ibc` bytecode verifier soundness.

  Matches the authoritative opcode table in `crates/ibex-bc/src/opcode.rs`
  and the per-function verifier in `crates/ibex-bc/src/verify.rs`.

  @ref LLP 0002#1-core-principle-verify-what-justifies-unsafe-and-security-not-the-entire-js-library — Target 2
-/

namespace IbexFormal.Verifier

/-- Complete `.ibc` opcode enumeration matching `crates/ibex-bc/src/opcode.rs`. -/
inductive Opcode where
  -- Returns & moves (0x00..0x0D)
  | ret
  | retUndef
  | mov
  | loadUndef
  | loadNull
  | loadTrue
  | loadFalse
  | loadZero
  | loadI8
  | loadI32
  | loadConstF64
  | loadStr
  | loadGlobal
  | loadThis
  -- Arithmetic & unary (0x10..0x24)
  | add
  | addN
  | sub
  | subN
  | mul
  | mulN
  | div
  | divN
  | mod
  | neg
  | bitAnd
  | bitOr
  | bitXor
  | bitNot
  | shl
  | shr
  | ushr
  | not
  | typeOf
  | addI8N
  | bitAndI8N
  | shlI8
  | shrI8
  | ushrI8
  -- Comparisons (0x28..0x2F)
  | eq
  | neq
  | strictEq
  | strictNeq
  | lt
  | le
  | gt
  | ge
  -- Control flow (0x30..0x39)
  | jmp
  | jmp32
  | jtrue
  | jfalse
  | jless
  | jlessN
  | jleN
  | jstrictEq
  | jstrictNeq
  | incAndJLessN
  | jstrictEqI8
  | jstrictNeqI8
  -- Objects, shapes, arrays & PICs (0x40..0x4F)
  | newObject
  | newObjectWithBuffer
  | getById
  | putById
  | getGlobalById
  | putGlobalById
  | getByVal
  | putByVal
  | newArray
  | newArrayWithBuffer
  | arrayPush
  | getLength
  | putOwnBySlot
  | newObjectWithProto
  | deleteById
  | deleteByVal
  -- Closures, cells, calls (0x50..0x5E)
  | newClosure
  | setClosureUpval
  | getUpval
  | newCell
  | loadCell
  | storeCell
  | call
  | construct
  | callBuiltin
  | newClosure1
  | call0
  | call1
  | call2
  | call3
  | callProp0
  | newRestArray
  -- Exceptions & misc operators (0x60..0x65)
  | throw
  | instanceOf
  | inOp
  | bitAndU16N
  | callProp1
  | callProp2
  -- Compact narrow encodings & fused density opcodes (IBC v2, 0x70..=0xA2)
  | loadOne
  | loadI16
  | loadStr8
  | loadStr16
  | jmp8
  | jtrue8
  | jfalse8
  | jless8
  | jlessN8
  | jleN8
  | jstrictEq8
  | jstrictNeq8
  | incAndJLessN8
  | jstrictEqI8_8
  | jstrictNeqI8_8
  | getById8
  | putById8
  | getGlobalById8
  | putGlobalById8
  | callProp0_8
  | callProp1_8
  | callProp2_8
  | newObjectWithBuffer8
  | newArrayWithBuffer8
  | newArray8
  | newClosure0
  | newClosure0_8
  | newClosure8
  | newClosure1_8
  | getUpvals
  | jTypeOf
  | jTypeOf8
  | throwError
  | throwError8
  | iterOpen
  | iterNext
  | iterNext8
  | iterClose
  | requireObject
  | getByIdx
  | getByIdx16
  | putByIdx
  | putByIdx16
  | jNullish
  | jNullish8
  | jNotNullish
  | jNotNullish8
  | callThis0
  | callThis1
  | callThis2
  | defineOwn
  deriving DecidableEq, Repr

/-- Exact byte-to-opcode decoding matching `Opcode::from_u8`. -/
def Opcode.fromUInt8 (b : UInt8) : Option Opcode :=
  match b with
  | 0x00 => some .ret
  | 0x01 => some .retUndef
  | 0x02 => some .mov
  | 0x03 => some .loadUndef
  | 0x04 => some .loadNull
  | 0x05 => some .loadTrue
  | 0x06 => some .loadFalse
  | 0x07 => some .loadZero
  | 0x08 => some .loadI8
  | 0x09 => some .loadI32
  | 0x0A => some .loadConstF64
  | 0x0B => some .loadStr
  | 0x0C => some .loadGlobal
  | 0x0D => some .loadThis
  | 0x10 => some .add
  | 0x11 => some .addN
  | 0x12 => some .sub
  | 0x13 => some .subN
  | 0x14 => some .mul
  | 0x15 => some .mulN
  | 0x16 => some .div
  | 0x17 => some .divN
  | 0x18 => some .mod
  | 0x19 => some .neg
  | 0x1A => some .bitAnd
  | 0x1B => some .bitOr
  | 0x1C => some .bitXor
  | 0x1D => some .bitNot
  | 0x1E => some .shl
  | 0x1F => some .shr
  | 0x20 => some .ushr
  | 0x21 => some .not
  | 0x22 => some .typeOf
  | 0x23 => some .addI8N
  | 0x24 => some .bitAndI8N
  | 0x25 => some .shlI8
  | 0x26 => some .shrI8
  | 0x27 => some .ushrI8
  | 0x28 => some .eq
  | 0x29 => some .neq
  | 0x2A => some .strictEq
  | 0x2B => some .strictNeq
  | 0x2C => some .lt
  | 0x2D => some .le
  | 0x2E => some .gt
  | 0x2F => some .ge
  | 0x30 => some .jmp
  | 0x31 => some .jmp32
  | 0x32 => some .jtrue
  | 0x33 => some .jfalse
  | 0x34 => some .jless
  | 0x35 => some .jlessN
  | 0x36 => some .jleN
  | 0x37 => some .jstrictEq
  | 0x38 => some .jstrictNeq
  | 0x39 => some .incAndJLessN
  | 0x3A => some .jstrictEqI8
  | 0x3B => some .jstrictNeqI8
  | 0x40 => some .newObject
  | 0x41 => some .newObjectWithBuffer
  | 0x42 => some .getById
  | 0x43 => some .putById
  | 0x44 => some .getGlobalById
  | 0x45 => some .putGlobalById
  | 0x46 => some .getByVal
  | 0x47 => some .putByVal
  | 0x48 => some .newArray
  | 0x49 => some .newArrayWithBuffer
  | 0x4A => some .arrayPush
  | 0x4B => some .getLength
  | 0x4C => some .putOwnBySlot
  | 0x4D => some .newObjectWithProto
  | 0x4E => some .deleteById
  | 0x4F => some .deleteByVal
  | 0x50 => some .newClosure
  | 0x51 => some .setClosureUpval
  | 0x52 => some .getUpval
  | 0x53 => some .newCell
  | 0x54 => some .loadCell
  | 0x55 => some .storeCell
  | 0x56 => some .call
  | 0x57 => some .construct
  | 0x58 => some .callBuiltin
  | 0x59 => some .newClosure1
  | 0x5A => some .call0
  | 0x5B => some .call1
  | 0x5C => some .call2
  | 0x5D => some .call3
  | 0x5E => some .callProp0
  | 0x5F => some .newRestArray
  | 0x60 => some .throw
  | 0x61 => some .instanceOf
  | 0x62 => some .inOp
  | 0x63 => some .bitAndU16N
  | 0x64 => some .callProp1
  | 0x65 => some .callProp2
  | 0x70 => some .loadOne
  | 0x71 => some .loadI16
  | 0x72 => some .loadStr8
  | 0x73 => some .loadStr16
  | 0x74 => some .jmp8
  | 0x75 => some .jtrue8
  | 0x76 => some .jfalse8
  | 0x77 => some .jless8
  | 0x78 => some .jlessN8
  | 0x79 => some .jleN8
  | 0x7A => some .jstrictEq8
  | 0x7B => some .jstrictNeq8
  | 0x7C => some .incAndJLessN8
  | 0x7D => some .jstrictEqI8_8
  | 0x7E => some .jstrictNeqI8_8
  | 0x7F => some .getById8
  | 0x80 => some .putById8
  | 0x81 => some .getGlobalById8
  | 0x82 => some .putGlobalById8
  | 0x83 => some .callProp0_8
  | 0x84 => some .callProp1_8
  | 0x85 => some .callProp2_8
  | 0x86 => some .newObjectWithBuffer8
  | 0x87 => some .newArrayWithBuffer8
  | 0x88 => some .newArray8
  | 0x89 => some .newClosure0
  | 0x8A => some .newClosure0_8
  | 0x8B => some .newClosure8
  | 0x8C => some .newClosure1_8
  | 0x8D => some .getUpvals
  | 0x8E => some .jTypeOf
  | 0x8F => some .jTypeOf8
  | 0x90 => some .throwError
  | 0x91 => some .throwError8
  | 0x92 => some .iterOpen
  | 0x93 => some .iterNext
  | 0x94 => some .iterNext8
  | 0x95 => some .iterClose
  | 0x96 => some .requireObject
  | 0x97 => some .getByIdx
  | 0x98 => some .getByIdx16
  | 0x99 => some .putByIdx
  | 0x9A => some .putByIdx16
  | 0x9B => some .jNullish
  | 0x9C => some .jNullish8
  | 0x9D => some .jNotNullish
  | 0x9E => some .jNotNullish8
  | 0x9F => some .callThis0
  | 0xA0 => some .callThis1
  | 0xA1 => some .callThis2
  | 0xA2 => some .defineOwn
  | _ => none

/-- Exact encoded byte width (including 1-byte opcode), matching `Opcode::byte_len`. -/
def Opcode.byteLen : Opcode → Nat
  | .retUndef => 1
  | .ret | .loadUndef | .loadNull | .loadTrue | .loadFalse | .loadZero | .loadOne
  | .loadGlobal | .loadThis | .throw | .jmp8 | .requireObject => 2
  | .mov | .loadI8 | .loadStr8 | .neg | .bitNot | .not | .typeOf | .jmp | .newObject
  | .jtrue8 | .jfalse8 | .jNullish8 | .jNotNullish8
  | .newObjectWithBuffer8 | .newArrayWithBuffer8 | .newArray8 | .newClosure0_8
  | .throwError8 | .iterOpen | .iterClose
  | .arrayPush | .getLength | .getUpval | .newCell | .loadCell | .storeCell
  | .call0 | .newRestArray => 3
  | .loadI16 | .loadStr16 | .loadConstF64 | .add | .addN | .sub | .subN | .mul | .mulN | .div | .divN
  | .mod | .bitAnd | .bitOr | .bitXor | .shl | .shr | .ushr | .addI8N
  | .bitAndI8N | .shlI8 | .shrI8 | .ushrI8 | .eq | .neq | .strictEq | .strictNeq | .lt | .le | .gt | .ge
  | .jtrue | .jfalse | .jNullish | .jNotNullish
  | .jless8 | .jlessN8 | .jleN8 | .jstrictEq8 | .jstrictNeq8 | .incAndJLessN8
  | .jstrictEqI8_8 | .jstrictNeqI8_8 | .jTypeOf8
  | .getGlobalById8 | .putGlobalById8
  | .newObjectWithBuffer | .getByVal | .putByVal | .getByIdx | .putByIdx | .newArray
  | .newArrayWithBuffer | .putOwnBySlot | .newObjectWithProto | .deleteByVal
  | .newClosure0 | .newClosure8 | .newClosure1_8 | .getUpvals | .throwError
  | .setClosureUpval | .call | .call1 | .callThis0 | .construct | .instanceOf | .inOp => 4
  | .jmp32 | .jless | .jlessN | .jleN | .jstrictEq | .jstrictNeq | .incAndJLessN
  | .jstrictEqI8 | .jstrictNeqI8 | .jTypeOf | .iterNext8 | .bitAndU16N
  | .getById8 | .putById8 | .callProp0_8 | .getByIdx16 | .putByIdx16 | .defineOwn
  | .getGlobalById | .putGlobalById | .deleteById | .newClosure
  | .newClosure1 | .call2 | .callThis1 => 5
  | .loadI32 | .loadStr | .getById | .putById | .callBuiltin
  | .call3 | .callThis2 | .callProp0 | .callProp1_8 | .iterNext => 6
  | .callProp1 | .callProp2_8 => 7
  | .callProp2 => 8

/-- Instructions that do not fall through to `pc + op.byteLen`. -/
def Opcode.isTerminator : Opcode → Bool
  | .ret | .retUndef | .throw | .throwError | .throwError8 | .jmp | .jmp8 | .jmp32 => true
  | _ => false

theorem Opcode.byteLen_pos (op : Opcode) : 0 < op.byteLen := by
  cases op <;> decide

theorem Opcode.byteLen_le_eight (op : Opcode) : op.byteLen ≤ 8 := by
  cases op <;> decide

/-- Register operand layout classification matching `verify_function` in `verify.rs`. -/
inductive RegPattern where
  | none
  | r1
  | r12
  | r13
  | r14
  | r123
  | r1234
  | r12345
  | callWin
  | builtinWin
  | rangeWin
  deriving DecidableEq, Repr

def Opcode.regPattern : Opcode → RegPattern
  | .retUndef | .jmp | .jmp8 | .jmp32 | .throwError | .throwError8 => .none
  | .ret | .loadUndef | .loadNull | .loadTrue | .loadFalse | .loadZero | .loadOne
  | .loadGlobal | .loadThis | .throw | .requireObject | .iterClose
  | .loadI8 | .loadI16 | .newObject | .loadI32
  | .loadConstF64 | .loadStr | .loadStr8 | .loadStr16
  | .jtrue | .jtrue8 | .jfalse | .jfalse8 | .jNullish | .jNullish8 | .jNotNullish | .jNotNullish8
  | .jstrictEqI8 | .jstrictEqI8_8 | .jstrictNeqI8 | .jstrictNeqI8_8 | .jTypeOf | .jTypeOf8
  | .newObjectWithBuffer | .newObjectWithBuffer8 | .newArray | .newArray8
  | .newArrayWithBuffer | .newArrayWithBuffer8
  | .getGlobalById | .getGlobalById8 | .putGlobalById | .putGlobalById8
  | .newClosure | .newClosure8 | .newClosure0 | .newClosure0_8 | .getUpval | .newRestArray => .r1
  | .mov | .neg | .bitNot | .not | .typeOf | .arrayPush | .getLength | .iterOpen
  | .newCell | .loadCell | .storeCell | .addI8N | .bitAndI8N | .shlI8 | .shrI8 | .ushrI8 | .bitAndU16N
  | .jless | .jless8 | .jlessN | .jlessN8 | .jleN | .jleN8
  | .jstrictEq | .jstrictEq8 | .jstrictNeq | .jstrictNeq8 | .incAndJLessN | .incAndJLessN8
  | .getById | .getById8 | .putById | .putById8
  | .getByIdx | .getByIdx16 | .putByIdx | .putByIdx16
  | .newObjectWithProto | .deleteById
  | .call0 | .callProp0 | .callProp0_8 => .r12
  | .putOwnBySlot | .setClosureUpval | .newClosure1_8 => .r13
  | .newClosure1 => .r14
  | .add | .addN | .sub | .subN | .mul | .mulN | .div | .divN | .mod
  | .bitAnd | .bitOr | .bitXor | .shl | .shr | .ushr
  | .eq | .neq | .strictEq | .strictNeq | .lt | .le | .gt | .ge
  | .getByVal | .putByVal | .deleteByVal | .instanceOf | .inOp
  | .iterNext | .iterNext8 | .defineOwn
  | .call1 | .callThis0 | .callProp1 | .callProp1_8 => .r123
  | .call2 | .callThis1 | .callProp2 | .callProp2_8 => .r1234
  | .call3 | .callThis2 => .r12345
  | .call | .construct => .callWin
  | .callBuiltin => .builtinWin
  | .getUpvals => .rangeWin

/-- Read byte at `idx` as `Nat`, returning `0` if out of bounds. -/
def byteAt (code : Array UInt8) (idx : Nat) : Nat :=
  (code.getD idx 0).toNat

/-- Decode signed 8-bit integer at `off` in `code`. -/
def readI8 (code : Array UInt8) (off : Nat) : Int :=
  let b := byteAt code off
  if b < 128 then (b : Int) else (b : Int) - 256

/-- Decode little-endian signed 16-bit integer at `off` in `code`. -/
def readI16 (code : Array UInt8) (off : Nat) : Int :=
  let lo := byteAt code off
  let hi := byteAt code (off + 1)
  let raw := lo + hi * 256
  if raw < 32768 then (raw : Int) else (raw : Int) - 65536

/-- Decode little-endian signed 32-bit integer at `off` in `code`. -/
def readI32 (code : Array UInt8) (off : Nat) : Int :=
  let b0 := byteAt code off
  let b1 := byteAt code (off + 1)
  let b2 := byteAt code (off + 2)
  let b3 := byteAt code (off + 3)
  let raw := b0 + b1 * 256 + b2 * 65536 + b3 * 16777216
  if raw < 2147483648 then (raw : Int) else (raw : Int) - 4294967296

/-- Every register operand accessed by instruction `op` at `pc`, including
    call-frame argument windows for `Call`, `Construct`, and `CallBuiltin`. -/
def decodedRegs (code : Array UInt8) (pc : Nat) (op : Opcode) : List Nat :=
  match op.regPattern with
  | .none => []
  | .r1 => [byteAt code (pc + 1)]
  | .r12 => [byteAt code (pc + 1), byteAt code (pc + 2)]
  | .r13 => [byteAt code (pc + 1), byteAt code (pc + 3)]
  | .r14 => [byteAt code (pc + 1), byteAt code (pc + 4)]
  | .r123 => [byteAt code (pc + 1), byteAt code (pc + 2), byteAt code (pc + 3)]
  | .r1234 =>
      [byteAt code (pc + 1), byteAt code (pc + 2), byteAt code (pc + 3), byteAt code (pc + 4)]
  | .r12345 =>
      [byteAt code (pc + 1), byteAt code (pc + 2), byteAt code (pc + 3),
       byteAt code (pc + 4), byteAt code (pc + 5)]
  | .callWin =>
      let dst := byteAt code (pc + 1)
      let base := byteAt code (pc + 2)
      let argc := byteAt code (pc + 3)
      dst :: (List.range (2 + argc)).map (base + ·)
  | .builtinWin =>
      let dst := byteAt code (pc + 1)
      let base := byteAt code (pc + 4)
      let argc := byteAt code (pc + 5)
      dst :: (List.range argc).map (base + ·)
  | .rangeWin =>
      let dst := byteAt code (pc + 1)
      let count := byteAt code (pc + 3)
      dst :: (List.range count).map (dst + ·)

/-- O(1) per-instruction register bounds check matching `verify_function` in `verify.rs`. -/
def checkInstRegs (code : Array UInt8) (pc : Nat) (op : Opcode) (numRegs : Nat) : Bool :=
  match op.regPattern with
  | .none => true
  | .r1 => byteAt code (pc + 1) < numRegs
  | .r12 => byteAt code (pc + 1) < numRegs && byteAt code (pc + 2) < numRegs
  | .r13 => byteAt code (pc + 1) < numRegs && byteAt code (pc + 3) < numRegs
  | .r14 => byteAt code (pc + 1) < numRegs && byteAt code (pc + 4) < numRegs
  | .r123 =>
      byteAt code (pc + 1) < numRegs &&
      byteAt code (pc + 2) < numRegs &&
      byteAt code (pc + 3) < numRegs
  | .r1234 =>
      byteAt code (pc + 1) < numRegs &&
      byteAt code (pc + 2) < numRegs &&
      byteAt code (pc + 3) < numRegs &&
      byteAt code (pc + 4) < numRegs
  | .r12345 =>
      byteAt code (pc + 1) < numRegs &&
      byteAt code (pc + 2) < numRegs &&
      byteAt code (pc + 3) < numRegs &&
      byteAt code (pc + 4) < numRegs &&
      byteAt code (pc + 5) < numRegs
  | .callWin =>
      byteAt code (pc + 1) < numRegs &&
      byteAt code (pc + 2) + 2 + byteAt code (pc + 3) ≤ numRegs
  | .builtinWin =>
      byteAt code (pc + 1) < numRegs &&
      byteAt code (pc + 4) + byteAt code (pc + 5) ≤ numRegs
  | .rangeWin =>
      byteAt code (pc + 1) < numRegs &&
      0 < byteAt code (pc + 3) &&
      byteAt code (pc + 1) + byteAt code (pc + 3) ≤ numRegs

/-- Soundness of the O(1) register check: every decoded register (including call windows) is `< numRegs`. -/
theorem checkInstRegs_sound (code : Array UInt8) (pc : Nat) (op : Opcode) (numRegs : Nat)
    (h : checkInstRegs code pc op numRegs = true) :
    ∀ r ∈ decodedRegs code pc op, r < numRegs := by
  revert h
  unfold checkInstRegs decodedRegs
  cases op.regPattern with
  | none =>
    intro _ r hr; cases hr
  | r1 =>
    intro h r hr
    simp only [decide_eq_true_eq] at h
    simp only [List.mem_singleton] at hr
    omega
  | r12 =>
    intro h r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> omega
  | r13 =>
    intro h r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> omega
  | r14 =>
    intro h r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> omega
  | r123 =>
    intro h r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> omega
  | r1234 =>
    intro h r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> omega
  | r12345 =>
    intro h r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega
  | callWin =>
    intro h r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hr
    rcases hr with rfl | ⟨i, hi, rfl⟩ <;> omega
  | builtinWin =>
    intro h r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hr
    rcases hr with rfl | ⟨i, hi, rfl⟩ <;> omega
  | rangeWin =>
    intro h r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hr
    rcases hr with rfl | ⟨i, hi, rfl⟩ <;> omega

/-- Decoded jump target (relative to instruction start `pc`), matching `verify.rs`. -/
def jumpTarget? (code : Array UInt8) (pc : Nat) (op : Opcode) : Option Int :=
  match op with
  | .jmp => some ((pc : Int) + readI16 code (pc + 1))
  | .jmp8 => some ((pc : Int) + readI8 code (pc + 1))
  | .jmp32 => some ((pc : Int) + readI32 code (pc + 1))
  | .jtrue | .jfalse | .jNullish | .jNotNullish => some ((pc : Int) + readI16 code (pc + 2))
  | .jtrue8 | .jfalse8 | .jNullish8 | .jNotNullish8 => some ((pc : Int) + readI8 code (pc + 2))
  | .jless | .jlessN | .jleN | .jstrictEq | .jstrictNeq | .incAndJLessN
  | .jstrictEqI8 | .jstrictNeqI8 | .jTypeOf =>
      some ((pc : Int) + readI16 code (pc + 3))
  | .jless8 | .jlessN8 | .jleN8 | .jstrictEq8 | .jstrictNeq8 | .incAndJLessN8
  | .jstrictEqI8_8 | .jstrictNeqI8_8 | .jTypeOf8 =>
      some ((pc : Int) + readI8 code (pc + 3))
  | .iterNext => some ((pc : Int) + readI16 code (pc + 4))
  | .iterNext8 => some ((pc : Int) + readI8 code (pc + 4))
  | _ => none

/-- Structurally recursive linear instruction-stream boundary decoder.
    With `fuel ≥ code.size - pc`, returns `some bounds` iff `code[pc..]` partitions
    cleanly into valid, non-truncated `.ibc` instructions ending at `code.size`. -/
def decodeBoundariesFuel (code : Array UInt8) : Nat → Nat → Option (List Nat)
  | 0, pc =>
      if pc = code.size then some [] else none
  | fuel + 1, pc =>
      if hlt : pc < code.size then
        match Opcode.fromUInt8 code[pc] with
        | none => none
        | some op =>
          let nextPc := pc + op.byteLen
          if nextPc ≤ code.size then
            match decodeBoundariesFuel code fuel nextPc with
            | none => none
            | some rest => some (pc :: rest)
          else none
      else if pc = code.size then
        some []
      else
        none

/-- Decode all instruction boundary offsets of `code` starting from PC 0. -/
def decodeBoundaries (code : Array UInt8) : Option (List Nat) :=
  decodeBoundariesFuel code code.size 0

/-- `pc` is a valid decoded instruction boundary of `code`. -/
def IsBoundary (code : Array UInt8) (pc : Nat) : Prop :=
  ∃ bounds, decodeBoundaries code = some bounds ∧ pc ∈ bounds

/-- Check that every boundary in `bounds` has a valid jump target (if it is a jump). -/
def checkJumpAt (code : Array UInt8) (bounds : List Nat) (pc : Nat) : Bool :=
  if hlt : pc < code.size then
    match Opcode.fromUInt8 code[pc] with
    | none => false
    | some op =>
      match jumpTarget? code pc op with
      | none => true
      | some tgt => decide (0 ≤ tgt) && bounds.contains tgt.toNat
  else false

/-- Check that a boundary `pc` has valid register operands `< numRegs`. -/
def checkRegsAt (code : Array UInt8) (numRegs : Nat) (pc : Nat) : Bool :=
  if hlt : pc < code.size then
    match Opcode.fromUInt8 code[pc] with
    | none => false
    | some op => checkInstRegs code pc op numRegs
  else false

/-- Exact 35-entry `(bid, argc)` non-privileged `CallBuiltin` allowlist matching
    `crates/ibex-bc/src/verify.rs::is_allowed_call_builtin` and `formal/verus/verifier_proofs.rs`.
    Excludes all privileged host/ambient builtins (`InvokeHostCap=7`, `InvokeExternalNative=459`,
    `BoundCallback=160`, `Print=1`, `NowMs=2`, `Eval=333`, `PromiseCapExecutor=555`, `WebApi=566`). -/
def isAllowedCallBuiltin (bid argc : Nat) : Bool :=
  match bid with
  | 14 => argc ≥ 1
  | 16 => argc == 1
  | 98 => argc == 2
  | 170 => argc ≤ 2
  | 180 => argc == 1
  | 256 => argc == 1
  | 261 => argc == 2
  | 262 => argc == 3
  | 400 => argc == 0
  | 401 | 402 | 403 => argc == 2
  | 404 => argc == 1
  | 405 => argc == 2
  | 406 => argc == 1
  | 407 => argc ≥ 1
  | 408 => argc == 1 || argc == 2
  | 410 => argc == 3
  | 411 => argc == 2
  | 412 => argc ≥ 2
  | 413 => argc == 3
  | 414 => argc == 0
  | 415 => argc == 2
  | 462 => argc == 0
  | 502 | 503 | 549 => argc == 1
  | 550 => argc == 2
  | 563 => argc == 3
  | 565 => argc == 1 || argc == 2
  | 568 => argc == 1
  | 570 => argc == 1
  | 571 => argc == 3
  | 572 => argc == 2 || argc == 3
  | 574 => argc == 2
  | 575 => argc == 2
  | _ => false

/-- Check that any `CallBuiltin` instruction at boundary `pc` targets an allowlisted `(bid, argc)`,
    and that `JTypeOf`/`ThrowError`/`IterClose`/`DefineOwn` immediate tags/flags are in range. -/
def checkBuiltinAt (code : Array UInt8) (pc : Nat) : Bool :=
  if hlt : pc < code.size then
    match Opcode.fromUInt8 code[pc] with
    | none => false
    | some .callBuiltin =>
      isAllowedCallBuiltin
        (byteAt code (pc + 2) + byteAt code (pc + 3) * 256)
        (byteAt code (pc + 5))
    | some .jTypeOf | some .jTypeOf8 => byteAt code (pc + 2) % 128 ≤ 8
    | some .throwError | some .throwError8 => byteAt code (pc + 1) < 5
    | some .iterClose => byteAt code (pc + 2) ≤ 1
    | some .defineOwn => byteAt code (pc + 4) < 64 && byteAt code (pc + 4) % 4 != 3
    | some _ => true
  else false

/-- Check that the last boundary in `bounds` is a terminating instruction (`Ret`, `RetUndef`, `Throw`, `Jmp`, `Jmp32`). -/
def checkLastTerminator (code : Array UInt8) (bounds : List Nat) : Bool :=
  match bounds.getLast? with
  | none => false
  | some lastPc =>
    if hlt : lastPc < code.size then
      match Opcode.fromUInt8 code[lastPc] with
      | none => false
      | some op => op.isTerminator
    else false

/-- Full two-pass `.ibc` function stream verifier matching `verify_function` in `verify.rs`:
    - `1 ≤ numRegs ≤ 256` and `code.size > 0`
    - Pass 1: linear boundary decoding (valid opcodes, no truncation) + register bounds check
    - CallBuiltin `(bid, argc)` allowlist check
    - End-of-stream terminator check (cannot fall off end)
    - Pass 2: every jump target lands on a valid instruction boundary inside `code` -/
def verifyStream (code : Array UInt8) (numRegs : Nat) : Bool :=
  if numRegs == 0 || numRegs > 256 then false
  else if code.isEmpty then false
  else
    match decodeBoundaries code with
    | none => false
    | some bounds =>
      checkLastTerminator code bounds &&
      bounds.all (checkRegsAt code numRegs) &&
      bounds.all (checkBuiltinAt code) &&
      bounds.all (checkJumpAt code bounds)

/-- Exception handler record matching `crates/ibex-bc/src/format.rs`. -/
structure ExcHandler where
  tryStart : Nat
  tryEnd : Nat
  handlerPc : Nat
  excReg : Nat
  deriving DecidableEq, Repr

/-- Pass 3 check for an exception handler against verified stream boundaries. -/
def verifyExcHandler (code : Array UInt8) (numRegs : Nat) (bounds : List Nat) (h : ExcHandler) : Bool :=
  decide (h.tryStart < h.tryEnd) &&
  decide (h.tryEnd ≤ code.size) &&
  decide (h.handlerPc < code.size) &&
  bounds.contains h.tryStart &&
  bounds.contains h.handlerPc &&
  decide (h.excReg < numRegs)

/-! ### Structural lemmas about `decodeBoundariesFuel` -/

private theorem decodeBoundariesFuel_mem_bounds (code : Array UInt8) :
    ∀ fuel pc bounds,
      decodeBoundariesFuel code fuel pc = some bounds →
      ∀ b ∈ bounds, pc ≤ b ∧ b < code.size := by
  intro fuel
  induction fuel with
  | zero =>
    intro pc bounds hdec
    unfold decodeBoundariesFuel at hdec
    split at hdec
    · injection hdec with heq
      subst heq
      intro _ hb; cases hb
    · cases hdec
  | succ fuel ih =>
    intro pc bounds hdec
    unfold decodeBoundariesFuel at hdec
    split at hdec
    · rename_i hlt
      cases hop : Opcode.fromUInt8 code[pc] with
      | none => simp [hop] at hdec
      | some op =>
        simp only [hop] at hdec
        split at hdec
        · cases hrest : decodeBoundariesFuel code fuel (pc + op.byteLen) with
          | none => simp [hrest] at hdec
          | some rest =>
            simp only [hrest, Option.some.injEq] at hdec
            subst hdec
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact ⟨Nat.le_refl _, hlt⟩
            · have hpos := op.byteLen_pos
              have hrec := ih (pc + op.byteLen) rest hrest b hb'
              omega
        · simp at hdec
    · split at hdec
      · injection hdec with heq
        subst heq
        intro _ hb; cases hb
      · cases hdec

private theorem decodeBoundariesFuel_head (code : Array UInt8) :
    ∀ fuel pc bounds,
      pc < code.size →
      decodeBoundariesFuel code fuel pc = some bounds →
      pc ∈ bounds := by
  intro fuel pc bounds hlt hdec
  cases fuel with
  | zero =>
    unfold decodeBoundariesFuel at hdec
    have hne : pc ≠ code.size := by omega
    simp [hne] at hdec
  | succ fuel =>
    unfold decodeBoundariesFuel at hdec
    simp only [hlt, ↓reduceDIte] at hdec
    cases hop : Opcode.fromUInt8 code[pc] with
    | none => simp [hop] at hdec
    | some op =>
      simp only [hop] at hdec
      split at hdec
      · cases hrest : decodeBoundariesFuel code fuel (pc + op.byteLen) with
        | none => simp [hrest] at hdec
        | some rest =>
          simp only [hrest, Option.some.injEq] at hdec
          subst hdec
          exact List.mem_cons_self
      · simp at hdec

private theorem decodeBoundariesFuel_at_end (code : Array UInt8) :
    ∀ fuel bounds,
      decodeBoundariesFuel code fuel code.size = some bounds →
      bounds = [] := by
  intro fuel bounds hdec
  cases fuel with
  | zero =>
    unfold decodeBoundariesFuel at hdec
    simp only [↓reduceIte, Option.some.injEq] at hdec
    exact hdec.symm
  | succ fuel =>
    unfold decodeBoundariesFuel at hdec
    simp only [Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hdec
    exact hdec.symm

/-- Key structural invariant of decoded instruction boundaries:
    Every boundary `b ∈ bounds` decodes a valid opcode `op` with `b + op.byteLen ≤ code.size`,
    and either `b + op.byteLen ∈ bounds` (next instruction) or `b` is the last boundary and
    `b + op.byteLen = code.size`. -/
private theorem decodeBoundariesFuel_spec (code : Array UInt8) :
    ∀ fuel pc bounds,
      decodeBoundariesFuel code fuel pc = some bounds →
      ∀ b ∈ bounds,
        ∃ (hlt : b < code.size) (op : Opcode),
          Opcode.fromUInt8 code[b] = some op ∧
          b + op.byteLen ≤ code.size ∧
          ((b + op.byteLen ∈ bounds) ∨ (b + op.byteLen = code.size ∧ bounds.getLast? = some b)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pc bounds hdec
    unfold decodeBoundariesFuel at hdec
    split at hdec
    · injection hdec with heq
      subst heq
      intro _ hb; cases hb
    · cases hdec
  | succ fuel ih =>
    intro pc bounds hdec
    unfold decodeBoundariesFuel at hdec
    split at hdec
    · rename_i hlt
      cases hop : Opcode.fromUInt8 code[pc] with
      | none => simp [hop] at hdec
      | some op =>
        simp only [hop] at hdec
        split at hdec
        · rename_i hle
          cases hrest : decodeBoundariesFuel code fuel (pc + op.byteLen) with
          | none => simp [hrest] at hdec
          | some rest =>
            simp only [hrest, Option.some.injEq] at hdec
            subst hdec
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb'
            · refine ⟨hlt, op, hop, hle, ?_⟩
              by_cases hltNext : b + op.byteLen < code.size
              · have hmem := decodeBoundariesFuel_head code fuel (b + op.byteLen) rest hltNext hrest
                exact Or.inl (List.mem_cons_of_mem b hmem)
              · have heq : b + op.byteLen = code.size := by omega
                rw [heq] at hrest
                have hnil := decodeBoundariesFuel_at_end code fuel rest hrest
                subst hnil
                exact Or.inr ⟨heq, rfl⟩
            · obtain ⟨hltb, opb, hopb, hleb, hnext⟩ := ih (pc + op.byteLen) rest hrest b hb'
              refine ⟨hltb, opb, hopb, hleb, ?_⟩
              rcases hnext with hmem | ⟨heq, hlast⟩
              · exact Or.inl (List.mem_cons_of_mem pc hmem)
              · refine Or.inr ⟨heq, ?_⟩
                cases rest with
                | nil => cases hb'
                | cons r rs => simpa using hlast
        · simp at hdec
    · split at hdec
      · injection hdec with heq
        subst heq
        intro _ hb; cases hb
      · cases hdec

/-! ### Abstract VM Control-Flow Semantics & Reachability -/

/-- Possible control-flow outcomes of executing a single instruction at `pc`. -/
inductive ExecOutcome where
  /-- Control transfers to `nextPc` (may be out of bounds if unverified). -/
  | next (nextPc : Int)
  /-- Execution cleanly terminates the frame (`Ret`, `RetUndef`, `Throw`). -/
  | halt
  /-- Invalid fetch: `pc` out of bounds, invalid opcode, or truncated instruction. -/
  | fault
  deriving DecidableEq, Repr

/-- Small-step control-flow relation over raw bytecode `code`, without assuming verification. -/
inductive StepOutcome (code : Array UInt8) : Int → ExecOutcome → Prop where
  | fault_oob (pc : Int) (hoob : pc < 0 ∨ code.size ≤ pc.toNat) :
      StepOutcome code pc .fault
  | fault_invalid_op (pc : Int) (hnn : 0 ≤ pc) (hlt : pc.toNat < code.size)
      (hnone : Opcode.fromUInt8 code[pc.toNat] = none) :
      StepOutcome code pc .fault
  | fault_truncated (pc : Int) (hnn : 0 ≤ pc) (hlt : pc.toNat < code.size) (op : Opcode)
      (hop : Opcode.fromUInt8 code[pc.toNat] = some op)
      (htrunc : code.size < pc.toNat + op.byteLen) :
      StepOutcome code pc .fault
  | fallthrough (pc : Int) (hnn : 0 ≤ pc) (hlt : pc.toNat < code.size) (op : Opcode)
      (hop : Opcode.fromUInt8 code[pc.toNat] = some op)
      (hle : pc.toNat + op.byteLen ≤ code.size)
      (hnonterm : op.isTerminator = false) :
      StepOutcome code pc (.next (pc + op.byteLen))
  | jump (pc : Int) (hnn : 0 ≤ pc) (hlt : pc.toNat < code.size) (op : Opcode)
      (hop : Opcode.fromUInt8 code[pc.toNat] = some op)
      (hle : pc.toNat + op.byteLen ≤ code.size)
      (tgt : Int) (htgt : jumpTarget? code pc.toNat op = some tgt) :
      StepOutcome code pc (.next tgt)
  | halt (pc : Int) (hnn : 0 ≤ pc) (hlt : pc.toNat < code.size) (op : Opcode)
      (hop : Opcode.fromUInt8 code[pc.toNat] = some op)
      (hle : pc.toNat + op.byteLen ≤ code.size)
      (hterm : op.isTerminator = true)
      (hnojump : jumpTarget? code pc.toNat op = none) :
      StepOutcome code pc .halt

/-- Program counters reachable from function entry (`pc = 0`). -/
inductive ReachablePC (code : Array UInt8) : Int → Prop where
  | entry : ReachablePC code 0
  | step {pc pc' : Int} :
      ReachablePC code pc →
      StepOutcome code pc (.next pc') →
      ReachablePC code pc'

/-! ### Verifier Soundness Theorems (LLP 0002 Target 2) -/

/-- Unpack `verifyStream = true` into its verified structural witnesses. -/
theorem verifyStream_elim (code : Array UInt8) (numRegs : Nat)
    (hv : verifyStream code numRegs = true) :
    ∃ bounds,
      1 ≤ numRegs ∧
      numRegs ≤ 256 ∧
      0 < code.size ∧
      decodeBoundaries code = some bounds ∧
      checkLastTerminator code bounds = true ∧
      (∀ b ∈ bounds, checkRegsAt code numRegs b = true) ∧
      (∀ b ∈ bounds, checkBuiltinAt code b = true) ∧
      (∀ b ∈ bounds, checkJumpAt code bounds b = true) := by
  unfold verifyStream at hv
  split at hv
  · simp at hv
  · rename_i hnr
    split at hv
    · simp at hv
    · rename_i hne
      cases hdec : decodeBoundaries code with
      | none => simp [hdec] at hv
      | some bounds =>
        simp only [hdec, Bool.and_eq_true, List.all_eq_true] at hv
        rcases hv with ⟨⟨⟨hlast, hregs⟩, hbuiltins⟩, hjumps⟩
        have hnr' : ¬(numRegs == 0 || numRegs > 256) = true := hnr
        have hne' : ¬code.isEmpty = true := hne
        refine ⟨bounds, ?_, ?_, ?_, rfl, hlast, hregs, hbuiltins, hjumps⟩
        · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hnr'
          omega
        · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hnr'
          omega
        · cases hsz : code.size with
          | zero =>
            exfalso
            apply hne'
            simp [Array.isEmpty, hsz]
          | succ _ => omega

/-- Any step from a valid boundary in a verified stream either halts cleanly or lands on
    another valid boundary strictly inside `code.size` (never faults, never steps past `code.size`). -/
theorem verifyStream_step_preserves_boundary (code : Array UInt8)
    (bounds : List Nat)
    (hdec : decodeBoundaries code = some bounds)
    (hlast : checkLastTerminator code bounds = true)
    (hjumps : ∀ b ∈ bounds, checkJumpAt code bounds b = true)
    (pc : Int) (hnn : 0 ≤ pc) (hmem : pc.toNat ∈ bounds) :
    (¬ StepOutcome code pc .fault) ∧
    (∀ pc', StepOutcome code pc (.next pc') → 0 ≤ pc' ∧ pc'.toNat ∈ bounds ∧ pc'.toNat < code.size) := by
  have hspec := decodeBoundariesFuel_spec code code.size 0 bounds hdec pc.toNat hmem
  obtain ⟨hlt, op, hop, hle, hnext⟩ := hspec
  constructor
  · intro hfault
    cases hfault with
    | fault_oob hoob => omega
    | fault_invalid_op _ _ hnone =>
      rw [hop] at hnone
      cases hnone
    | fault_truncated _ _ op' hop' htrunc =>
      rw [hop] at hop'
      injection hop' with heq
      subst heq
      omega
  · intro pc' hstep
    cases hstep with
    | fallthrough _ _ op' hop' _ hnonterm =>
      rw [hop] at hop'
      injection hop' with heq
      subst heq
      have hpc'_nn : 0 ≤ pc + op.byteLen := by omega
      have htoNat : (pc + op.byteLen).toNat = pc.toNat + op.byteLen := by omega
      rcases hnext with hnextMem | ⟨heqSize, hlastEq⟩
      · have hbounds := decodeBoundariesFuel_mem_bounds code code.size 0 bounds hdec
          (pc.toNat + op.byteLen) hnextMem
        rw [htoNat]
        exact ⟨hpc'_nn, hnextMem, hbounds.2⟩
      · unfold checkLastTerminator at hlast
        rw [hlastEq] at hlast
        simp only [hlt, ↓reduceDIte, hop] at hlast
        rw [hlast] at hnonterm
        cases hnonterm
    | jump _ _ op' hop' _ _ htgt =>
      rw [hop] at hop'
      injection hop' with heq
      subst heq
      have hchk := hjumps pc.toNat hmem
      unfold checkJumpAt at hchk
      simp only [hlt, ↓reduceDIte, hop, htgt, Bool.and_eq_true, decide_eq_true_eq,
        List.contains_iff_mem] at hchk
      rcases hchk with ⟨htgt_nn, htgt_mem⟩
      have hbounds := decodeBoundariesFuel_mem_bounds code code.size 0 bounds hdec
        pc'.toNat htgt_mem
      exact ⟨htgt_nn, htgt_mem, hbounds.2⟩

/-- (a) Every reachable PC in a verified `.ibc` stream is non-negative, strictly inside `code.size`,
    and lands on a valid decoded instruction boundary. -/
theorem verifyStream_reachable_boundary (code : Array UInt8) (numRegs : Nat)
    (hv : verifyStream code numRegs = true) :
    ∀ pc, ReachablePC code pc →
      0 ≤ pc ∧ pc.toNat < code.size ∧ IsBoundary code pc.toNat := by
  obtain ⟨bounds, _, _, hpos, hdec, hlast, _, _, hjumps⟩ := verifyStream_elim code numRegs hv
  have haux : ∀ pc, ReachablePC code pc → 0 ≤ pc ∧ pc.toNat ∈ bounds ∧ pc.toNat < code.size := by
    intro pc hreach
    induction hreach with
    | entry =>
      have h0mem := decodeBoundariesFuel_head code code.size 0 bounds hpos hdec
      exact ⟨Int.le_refl 0, h0mem, hpos⟩
    | step _ hstep ih =>
      obtain ⟨hnn, hmem, _⟩ := ih
      exact (verifyStream_step_preserves_boundary code bounds hdec hlast hjumps _ hnn hmem).2 _ hstep
  intro pc hreach
  obtain ⟨hnn, hmem, hlt⟩ := haux pc hreach
  exact ⟨hnn, hlt, ⟨bounds, hdec, hmem⟩⟩

/-- (b) Every instruction at a reachable PC in a verified stream decodes cleanly, does not truncate,
    and every register operand it accesses (including call windows) is `< numRegs`. -/
theorem verifyStream_reachable_regs_in_bounds (code : Array UInt8) (numRegs : Nat)
    (hv : verifyStream code numRegs = true) :
    ∀ pc, ReachablePC code pc →
      ∃ (hlt : pc.toNat < code.size) (op : Opcode),
        Opcode.fromUInt8 code[pc.toNat] = some op ∧
        pc.toNat + op.byteLen ≤ code.size ∧
        ∀ r ∈ decodedRegs code pc.toNat op, r < numRegs := by
  obtain ⟨bounds, _, _, _, hdec, _, hregs, _, _⟩ := verifyStream_elim code numRegs hv
  intro pc hreach
  obtain ⟨_, _, ⟨bounds', hdec', hmem'⟩⟩ := verifyStream_reachable_boundary code numRegs hv pc hreach
  rw [hdec] at hdec'
  injection hdec' with heq
  subst heq
  obtain ⟨hlt, op, hop, hle, _⟩ :=
    decodeBoundariesFuel_spec code code.size 0 bounds hdec pc.toNat hmem'
  have hregChk := hregs pc.toNat hmem'
  unfold checkRegsAt at hregChk
  simp only [hlt, ↓reduceDIte, hop] at hregChk
  exact ⟨hlt, op, hop, hle, checkInstRegs_sound code pc.toNat op numRegs hregChk⟩

/-- (c) Execution from any reachable PC in a verified stream can never fault and can never step
    below `0` or past/at `code.size`. -/
theorem verifyStream_never_steps_oob (code : Array UInt8) (numRegs : Nat)
    (hv : verifyStream code numRegs = true) :
    ∀ pc, ReachablePC code pc →
      (¬ StepOutcome code pc .fault) ∧
      (∀ pc', StepOutcome code pc (.next pc') →
        0 ≤ pc' ∧ pc'.toNat < code.size ∧ IsBoundary code pc'.toNat) := by
  obtain ⟨bounds, _, _, _, hdec, hlast, _, _, hjumps⟩ := verifyStream_elim code numRegs hv
  intro pc hreach
  obtain ⟨hnn, _, ⟨bounds', hdec', hmem'⟩⟩ := verifyStream_reachable_boundary code numRegs hv pc hreach
  rw [hdec] at hdec'
  injection hdec' with heq
  subst heq
  have hpres := verifyStream_step_preserves_boundary code bounds hdec hlast hjumps pc hnn hmem'
  refine ⟨hpres.1, fun pc' hstep => ?_⟩
  obtain ⟨hnn', hmem', hlt'⟩ := hpres.2 pc' hstep
  exact ⟨hnn', hlt', ⟨bounds, hdec, hmem'⟩⟩

/-- (d) Every reachable `CallBuiltin` instruction in a verified `.ibc` stream targets an allowlisted
    non-privileged `(bid, argc)` pair (never `InvokeHostCap=7`, `InvokeExternalNative=459`,
    `BoundCallback=160`, `Print=1`, `Eval=333`, or `WebApi=566`). (`LLP 0015` Phase 0 #1.) -/
theorem verifyStream_callBuiltin_allowlisted (code : Array UInt8) (numRegs : Nat)
    (hv : verifyStream code numRegs = true) :
    ∀ pc, ReachablePC code pc →
      ∀ (hlt : pc.toNat < code.size),
        Opcode.fromUInt8 code[pc.toNat] = some .callBuiltin →
        isAllowedCallBuiltin
          (byteAt code (pc.toNat + 2) + byteAt code (pc.toNat + 3) * 256)
          (byteAt code (pc.toNat + 5)) = true := by
  obtain ⟨bounds, _, _, _, hdec, _, _, hbuiltins, _⟩ := verifyStream_elim code numRegs hv
  intro pc hreach hlt hop
  obtain ⟨_, _, ⟨bounds', hdec', hmem'⟩⟩ := verifyStream_reachable_boundary code numRegs hv pc hreach
  rw [hdec] at hdec'
  injection hdec' with heq
  subst heq
  have hchk := hbuiltins pc.toNat hmem'
  unfold checkBuiltinAt at hchk
  simp only [hlt, ↓reduceDIte, hop] at hchk
  exact hchk

/-- Privileged host builtins are explicitly excluded from the `CallBuiltin` allowlist for all `argc`. -/
theorem privileged_builtins_forbidden (argc : Nat) :
    isAllowedCallBuiltin 0 argc = false ∧
    isAllowedCallBuiltin 1 argc = false ∧
    isAllowedCallBuiltin 2 argc = false ∧
    isAllowedCallBuiltin 7 argc = false ∧
    isAllowedCallBuiltin 160 argc = false ∧
    isAllowedCallBuiltin 333 argc = false ∧
    isAllowedCallBuiltin 459 argc = false ∧
    isAllowedCallBuiltin 555 argc = false ∧
    isAllowedCallBuiltin 566 argc = false := by
  simp [isAllowedCallBuiltin]

/-- Combined headline theorem for LLP 0002 Target 2 (`.ibc` bytecode verifier soundness). -/
theorem verifyStream_sound (code : Array UInt8) (numRegs : Nat)
    (hv : verifyStream code numRegs = true) :
    (∀ pc, ReachablePC code pc →
      0 ≤ pc ∧ pc.toNat < code.size ∧ IsBoundary code pc.toNat) ∧
    (∀ pc, ReachablePC code pc →
      ∃ (hlt : pc.toNat < code.size) (op : Opcode),
        Opcode.fromUInt8 code[pc.toNat] = some op ∧
        pc.toNat + op.byteLen ≤ code.size ∧
        ∀ r ∈ decodedRegs code pc.toNat op, r < numRegs) ∧
    (∀ pc, ReachablePC code pc →
      ¬ StepOutcome code pc .fault ∧
      ∀ pc', StepOutcome code pc (.next pc') →
        0 ≤ pc' ∧ pc'.toNat < code.size ∧ IsBoundary code pc'.toNat) :=
  ⟨verifyStream_reachable_boundary code numRegs hv,
   verifyStream_reachable_regs_in_bounds code numRegs hv,
   verifyStream_never_steps_oob code numRegs hv⟩

/-- Pass 3 soundness: any verified exception handler transfers control to a valid
    instruction boundary inside `code.size` and writes the exception into a register `< numRegs`. -/
theorem verifyExcHandler_sound (code : Array UInt8) (numRegs : Nat) (bounds : List Nat)
    (hdec : decodeBoundaries code = some bounds)
    (h : ExcHandler) (hchk : verifyExcHandler code numRegs bounds h = true) :
    h.tryStart < h.tryEnd ∧
    h.tryEnd ≤ code.size ∧
    h.handlerPc < code.size ∧
    IsBoundary code h.tryStart ∧
    IsBoundary code h.handlerPc ∧
    h.excReg < numRegs := by
  unfold verifyExcHandler at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact ⟨h1, h2, h3, ⟨bounds, hdec, h4⟩, ⟨bounds, hdec, h5⟩, h6⟩

/-! ### Executable sanity checks (non-vacuity witnesses) -/

/-- Valid loop function:
    0: LoadZero r0             (0x07, 0x00)
    2: LoadI8 r1, 10           (0x08, 0x01, 0x0A)
    5: IncAndJLessN r0, r1, 0  (0x39, 0x00, 0x01, 0x00, 0x00)  -- loops to PC 5
    10: Ret r0                 (0x00, 0x00) -/
def sampleValidLoop : Array UInt8 :=
  #[0x07, 0x00, 0x08, 0x01, 0x0A, 0x39, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00]

/-- Missing terminator: `LoadZero r0` falls off end. -/
def sampleMissingTerminator : Array UInt8 :=
  #[0x07, 0x00]

/-- Invalid jump landing mid-instruction (PC 1 inside 2-byte `LoadZero`). -/
def sampleMidInstructionJump : Array UInt8 :=
  #[0x07, 0x00, 0x30, 0xFF, 0xFF]

/-- Out-of-bounds call window: `Call dst=r0, base=r1, argc=1` needs 4 regs (`base+2+argc = 4`), given 3. -/
def sampleCallWindowOverflow : Array UInt8 :=
  #[0x56, 0x00, 0x01, 0x01, 0x01]

/-- Compact call and closure opcodes (`NewClosure1`, `Call0`..`Call3`, `CallProp0`). -/
def sampleCompactCall0 : Array UInt8 :=
  #[0x5A, 0x01, 0x00, 0x00, 0x01]

def sampleCompactAll : Array UInt8 :=
  #[0x59, 0x01, 0x00, 0x00, 0x00,             -- NewClosure1 r1, fn0, r0
    0x5A, 0x01, 0x00,                         -- Call0 r1, r0
    0x5B, 0x01, 0x00, 0x02,                   -- Call1 r1, r0, r2
    0x5C, 0x01, 0x00, 0x02, 0x03,             -- Call2 r1, r0, r2, r3
    0x5D, 0x01, 0x00, 0x02, 0x03, 0x04,       -- Call3 r1, r0, r2, r3, r4
    0x5E, 0x01, 0x00, 0x00, 0x00, 0x00,       -- CallProp0 r1, r0, atom0, ic0
    0x00, 0x01]                               -- Ret r1

theorem sample_verifier_checks :
    verifyStream sampleValidLoop 2 = true ∧
    verifyStream sampleValidLoop 1 = false ∧
    verifyStream sampleMissingTerminator 2 = false ∧
    verifyStream sampleMidInstructionJump 2 = false ∧
    verifyStream sampleCallWindowOverflow 3 = false ∧
    verifyStream sampleCallWindowOverflow 4 = true ∧
    verifyStream sampleCompactCall0 2 = true ∧
    verifyStream sampleCompactCall0 1 = false ∧
    verifyStream sampleCompactAll 5 = true ∧
    verifyStream sampleCompactAll 4 = false := by
  decide

end IbexFormal.Verifier
