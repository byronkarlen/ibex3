//! Single typed `.ibc` instruction decoder shared by `disasm`, `ibex-aot`, and `ibex-compile`.
//!
//! @ref LLP 0005.002#step-1--const-rust-isa-descriptor-table--unified-decodeencode-in-cratesibex-bc — unified typed decoder

use crate::format::{rd_u16, rd_u32};
use crate::opcode::Opcode;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum DecodeError {
    EndOfStream { pc: usize },
    UnknownOpcode { pc: usize, byte: u8 },
    Truncated { pc: usize, op: Opcode },
}

impl core::fmt::Display for DecodeError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            Self::EndOfStream { pc } => write!(f, "pc {pc}: unexpected end of bytecode stream"),
            Self::UnknownOpcode { pc, byte } => {
                write!(f, "pc {pc}: unknown opcode 0x{byte:02x}")
            }
            Self::Truncated { pc, op } => write!(f, "pc {pc}: {op:?} truncated"),
        }
    }
}

impl std::error::Error for DecodeError {}

/// One decoded `.ibc` instruction at byte offset `pc`.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct DecodedInst {
    pub pc: usize,
    pub len: usize,
    pub opcode: Opcode,
    pub op: DecodedOp,
}

/// Typed decoded operand representation for every valid `.ibc` opcode.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum DecodedOp {
    Ret(u8),
    RetUndef,
    Mov { dst: u8, src: u8 },
    LoadUndef(u8),
    LoadNull(u8),
    LoadTrue(u8),
    LoadFalse(u8),
    LoadZero(u8),
    LoadI8 { dst: u8, imm: i8 },
    LoadI32 { dst: u8, imm: i32 },
    LoadConstF64 { dst: u8, idx: u16 },
    LoadStr { dst: u8, sid: u32 },
    LoadGlobal(u8),
    LoadThis(u8),

    Add { dst: u8, a: u8, b: u8 },
    AddN { dst: u8, a: u8, b: u8 },
    Sub { dst: u8, a: u8, b: u8 },
    SubN { dst: u8, a: u8, b: u8 },
    Mul { dst: u8, a: u8, b: u8 },
    MulN { dst: u8, a: u8, b: u8 },
    Div { dst: u8, a: u8, b: u8 },
    DivN { dst: u8, a: u8, b: u8 },
    Mod { dst: u8, a: u8, b: u8 },
    Neg { dst: u8, src: u8 },
    BitAnd { dst: u8, a: u8, b: u8 },
    BitOr { dst: u8, a: u8, b: u8 },
    BitXor { dst: u8, a: u8, b: u8 },
    BitNot { dst: u8, src: u8 },
    Shl { dst: u8, a: u8, b: u8 },
    Shr { dst: u8, a: u8, b: u8 },
    UShr { dst: u8, a: u8, b: u8 },
    Not { dst: u8, src: u8 },
    TypeOf { dst: u8, src: u8 },
    AddI8N { dst: u8, src: u8, imm: i8 },
    BitAndI8N { dst: u8, src: u8, imm: i8 },
    ShlI8 { dst: u8, src: u8, imm: u8 },
    ShrI8 { dst: u8, src: u8, imm: u8 },
    UShrI8 { dst: u8, src: u8, imm: u8 },
    BitAndU16N { dst: u8, src: u8, imm: u16 },

    Eq { dst: u8, a: u8, b: u8 },
    Neq { dst: u8, a: u8, b: u8 },
    StrictEq { dst: u8, a: u8, b: u8 },
    StrictNeq { dst: u8, a: u8, b: u8 },
    Lt { dst: u8, a: u8, b: u8 },
    Le { dst: u8, a: u8, b: u8 },
    Gt { dst: u8, a: u8, b: u8 },
    Ge { dst: u8, a: u8, b: u8 },

    Jmp { target: usize },
    Jmp32 { target: usize },
    JTrue { cond: u8, target: usize },
    JFalse { cond: u8, target: usize },
    JLess { a: u8, b: u8, target: usize },
    JLessN { a: u8, b: u8, target: usize },
    JLeN { a: u8, b: u8, target: usize },
    JStrictEq { a: u8, b: u8, target: usize },
    JStrictNeq { a: u8, b: u8, target: usize },
    IncAndJLessN { ra: u8, rb: u8, target: usize },
    JStrictEqI8 { a: u8, imm: i8, target: usize },
    JStrictNeqI8 { a: u8, imm: i8, target: usize },

    NewObject { dst: u8, cap: u8 },
    NewObjectWithBuffer { dst: u8, tid: u16 },
    GetById { dst: u8, obj: u8, atom: u16, ic: u8 },
    PutById { obj: u8, val: u8, atom: u16, ic: u8 },
    GetGlobalById { dst: u8, atom: u16, ic: u8 },
    PutGlobalById { val: u8, atom: u16, ic: u8 },
    GetByVal { dst: u8, obj: u8, key: u8 },
    PutByVal { obj: u8, key: u8, val: u8 },
    NewArray { dst: u8, cap: u16 },
    NewArrayWithBuffer { dst: u8, tid: u16 },
    ArrayPush { arr: u8, val: u8 },
    GetLength { dst: u8, obj: u8 },
    PutOwnBySlot { obj: u8, slot: u8, val: u8 },
    NewObjectWithProto { dst: u8, proto: u8, cap: u8 },
    DeleteById { dst: u8, obj: u8, atom: u16 },
    DeleteByVal { dst: u8, obj: u8, key: u8 },

    NewClosure { dst: u8, fn_id: u16, nuv: u8 },
    SetClosureUpval { cl: u8, idx: u8, val: u8 },
    GetUpval { dst: u8, idx: u8 },
    NewCell { dst: u8, src: u8 },
    LoadCell { dst: u8, cell: u8 },
    StoreCell { cell: u8, val: u8 },
    Call { dst: u8, base: u8, argc: u8 },
    Construct { dst: u8, base: u8, argc: u8 },
    CallBuiltin { dst: u8, bid: u16, base: u8, argc: u8 },
    NewClosure1 { dst: u8, fn_id: u16, uv: u8 },
    Call0 { dst: u8, callee: u8 },
    Call1 { dst: u8, callee: u8, a0: u8 },
    Call2 { dst: u8, callee: u8, a0: u8, a1: u8 },
    Call3 { dst: u8, callee: u8, a0: u8, a1: u8, a2: u8 },
    CallProp0 { dst: u8, obj: u8, atom: u16, ic: u8 },
    CallProp1 { dst: u8, obj: u8, a0: u8, atom: u16, ic: u8 },
    CallProp2 { dst: u8, obj: u8, a0: u8, a1: u8, atom: u16, ic: u8 },
    NewRestArray { dst: u8, start: u8 },

    Throw(u8),
    InstanceOf { dst: u8, lhs: u8, rhs: u8 },
    In { dst: u8, key: u8, obj: u8 },

    // Fused density opcodes (IBC v2; narrow wire variants decode to canonical variants above)
    GetUpvals { dst: u8, start: u8, count: u8 },
    JTypeOf { src: u8, tag: u8, target: usize },
    ThrowError { kind: u8, msg: u16 },
    IterOpen { dst: u8, src: u8 },
    IterNext { dst: u8, iter: u8, next: u8, target: usize },
    IterClose { iter: u8, flags: u8 },
    RequireObject { src: u8 },
    GetByIdx { dst: u8, obj: u8, idx: u16 },
    PutByIdx { obj: u8, val: u8, idx: u16 },
    JNullish { cond: u8, target: usize },
    JNotNullish { cond: u8, target: usize },
    CallThis0 { dst: u8, callee: u8, this_r: u8 },
    CallThis1 { dst: u8, callee: u8, this_r: u8, a0: u8 },
    CallThis2 { dst: u8, callee: u8, this_r: u8, a0: u8, a1: u8 },
    DefineOwn { obj: u8, key: u8, val: u8, flags: u8 },
}

impl DecodedOp {
    /// Return the resolved absolute jump target PC if this instruction is a branch.
    #[inline]
    pub const fn jump_target(self) -> Option<usize> {
        match self {
            Self::Jmp { target }
            | Self::Jmp32 { target }
            | Self::JTrue { target, .. }
            | Self::JFalse { target, .. }
            | Self::JLess { target, .. }
            | Self::JLessN { target, .. }
            | Self::JLeN { target, .. }
            | Self::JStrictEq { target, .. }
            | Self::JStrictNeq { target, .. }
            | Self::IncAndJLessN { target, .. }
            | Self::JStrictEqI8 { target, .. }
            | Self::JStrictNeqI8 { target, .. }
            | Self::JTypeOf { target, .. }
            | Self::IterNext { target, .. }
            | Self::JNullish { target, .. }
            | Self::JNotNullish { target, .. } => Some(target),
            Self::Ret(_)
            | Self::RetUndef
            | Self::Mov { .. }
            | Self::LoadUndef(_)
            | Self::LoadNull(_)
            | Self::LoadTrue(_)
            | Self::LoadFalse(_)
            | Self::LoadZero(_)
            | Self::LoadI8 { .. }
            | Self::LoadI32 { .. }
            | Self::LoadConstF64 { .. }
            | Self::LoadStr { .. }
            | Self::LoadGlobal(_)
            | Self::LoadThis(_)
            | Self::Add { .. }
            | Self::AddN { .. }
            | Self::Sub { .. }
            | Self::SubN { .. }
            | Self::Mul { .. }
            | Self::MulN { .. }
            | Self::Div { .. }
            | Self::DivN { .. }
            | Self::Mod { .. }
            | Self::Neg { .. }
            | Self::BitAnd { .. }
            | Self::BitOr { .. }
            | Self::BitXor { .. }
            | Self::BitNot { .. }
            | Self::Shl { .. }
            | Self::Shr { .. }
            | Self::UShr { .. }
            | Self::Not { .. }
            | Self::TypeOf { .. }
            | Self::AddI8N { .. }
            | Self::BitAndI8N { .. }
            | Self::ShlI8 { .. }
            | Self::ShrI8 { .. }
            | Self::UShrI8 { .. }
            | Self::BitAndU16N { .. }
            | Self::Eq { .. }
            | Self::Neq { .. }
            | Self::StrictEq { .. }
            | Self::StrictNeq { .. }
            | Self::Lt { .. }
            | Self::Le { .. }
            | Self::Gt { .. }
            | Self::Ge { .. }
            | Self::NewObject { .. }
            | Self::NewObjectWithBuffer { .. }
            | Self::GetById { .. }
            | Self::PutById { .. }
            | Self::GetGlobalById { .. }
            | Self::PutGlobalById { .. }
            | Self::GetByVal { .. }
            | Self::PutByVal { .. }
            | Self::NewArray { .. }
            | Self::NewArrayWithBuffer { .. }
            | Self::ArrayPush { .. }
            | Self::GetLength { .. }
            | Self::PutOwnBySlot { .. }
            | Self::NewObjectWithProto { .. }
            | Self::DeleteById { .. }
            | Self::DeleteByVal { .. }
            | Self::NewClosure { .. }
            | Self::SetClosureUpval { .. }
            | Self::GetUpval { .. }
            | Self::NewCell { .. }
            | Self::LoadCell { .. }
            | Self::StoreCell { .. }
            | Self::Call { .. }
            | Self::Construct { .. }
            | Self::CallBuiltin { .. }
            | Self::NewClosure1 { .. }
            | Self::Call0 { .. }
            | Self::Call1 { .. }
            | Self::Call2 { .. }
            | Self::Call3 { .. }
            | Self::CallProp0 { .. }
            | Self::CallProp1 { .. }
            | Self::CallProp2 { .. }
            | Self::NewRestArray { .. }
            | Self::Throw(_)
            | Self::InstanceOf { .. }
            | Self::In { .. }
            | Self::GetUpvals { .. }
            | Self::ThrowError { .. }
            | Self::IterOpen { .. }
            | Self::IterClose { .. }
            | Self::RequireObject { .. }
            | Self::GetByIdx { .. }
            | Self::PutByIdx { .. }
            | Self::CallThis0 { .. }
            | Self::CallThis1 { .. }
            | Self::CallThis2 { .. }
            | Self::DefineOwn { .. } => None,
        }
    }
}

#[inline]
fn rd_i16(b: &[u8], off: usize) -> i16 {
    i16::from_le_bytes([b[off], b[off + 1]])
}

#[inline]
fn rd_i32(b: &[u8], off: usize) -> i32 {
    i32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

/// Decode one instruction at byte offset `pc` within `code`.
pub fn decode_inst(code: &[u8], pc: usize) -> Result<DecodedInst, DecodeError> {
    let Some(&byte) = code.get(pc) else {
        return Err(DecodeError::EndOfStream { pc });
    };
    let opcode = Opcode::from_u8(byte).ok_or(DecodeError::UnknownOpcode { pc, byte })?;
    let len = opcode.byte_len();
    let Some(ins) = code.get(pc..pc + len) else {
        return Err(DecodeError::Truncated { pc, op: opcode });
    };
    let tgt8 = |off: usize| -> usize { ((pc as isize).wrapping_add((ins[off] as i8) as isize)) as usize };
    let tgt16 = |off: usize| -> usize { ((pc as isize).wrapping_add(rd_i16(ins, off) as isize)) as usize };
    let tgt32 = |off: usize| -> usize { ((pc as isize).wrapping_add(rd_i32(ins, off) as isize)) as usize };

    let op = match opcode {
        Opcode::Ret => DecodedOp::Ret(ins[1]),
        Opcode::RetUndef => DecodedOp::RetUndef,
        Opcode::Mov => DecodedOp::Mov { dst: ins[1], src: ins[2] },
        Opcode::LoadUndef => DecodedOp::LoadUndef(ins[1]),
        Opcode::LoadNull => DecodedOp::LoadNull(ins[1]),
        Opcode::LoadTrue => DecodedOp::LoadTrue(ins[1]),
        Opcode::LoadFalse => DecodedOp::LoadFalse(ins[1]),
        Opcode::LoadZero => DecodedOp::LoadZero(ins[1]),
        Opcode::LoadI8 => DecodedOp::LoadI8 { dst: ins[1], imm: ins[2] as i8 },
        Opcode::LoadI32 => DecodedOp::LoadI32 { dst: ins[1], imm: rd_i32(ins, 2) },
        Opcode::LoadConstF64 => DecodedOp::LoadConstF64 { dst: ins[1], idx: rd_u16(ins, 2) },
        Opcode::LoadStr => DecodedOp::LoadStr { dst: ins[1], sid: rd_u32(ins, 2) },
        Opcode::LoadGlobal => DecodedOp::LoadGlobal(ins[1]),
        Opcode::LoadThis => DecodedOp::LoadThis(ins[1]),

        Opcode::Add => DecodedOp::Add { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::AddN => DecodedOp::AddN { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::Sub => DecodedOp::Sub { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::SubN => DecodedOp::SubN { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::Mul => DecodedOp::Mul { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::MulN => DecodedOp::MulN { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::Div => DecodedOp::Div { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::DivN => DecodedOp::DivN { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::Mod => DecodedOp::Mod { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::Neg => DecodedOp::Neg { dst: ins[1], src: ins[2] },
        Opcode::BitAnd => DecodedOp::BitAnd { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::BitOr => DecodedOp::BitOr { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::BitXor => DecodedOp::BitXor { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::BitNot => DecodedOp::BitNot { dst: ins[1], src: ins[2] },
        Opcode::Shl => DecodedOp::Shl { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::Shr => DecodedOp::Shr { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::UShr => DecodedOp::UShr { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::Not => DecodedOp::Not { dst: ins[1], src: ins[2] },
        Opcode::TypeOf => DecodedOp::TypeOf { dst: ins[1], src: ins[2] },
        Opcode::AddI8N => DecodedOp::AddI8N { dst: ins[1], src: ins[2], imm: ins[3] as i8 },
        Opcode::BitAndI8N => DecodedOp::BitAndI8N { dst: ins[1], src: ins[2], imm: ins[3] as i8 },
        Opcode::ShlI8 => DecodedOp::ShlI8 { dst: ins[1], src: ins[2], imm: ins[3] },
        Opcode::ShrI8 => DecodedOp::ShrI8 { dst: ins[1], src: ins[2], imm: ins[3] },
        Opcode::UShrI8 => DecodedOp::UShrI8 { dst: ins[1], src: ins[2], imm: ins[3] },
        Opcode::BitAndU16N => DecodedOp::BitAndU16N { dst: ins[1], src: ins[2], imm: rd_u16(ins, 3) },

        Opcode::Eq => DecodedOp::Eq { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::Neq => DecodedOp::Neq { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::StrictEq => DecodedOp::StrictEq { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::StrictNeq => DecodedOp::StrictNeq { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::Lt => DecodedOp::Lt { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::Le => DecodedOp::Le { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::Gt => DecodedOp::Gt { dst: ins[1], a: ins[2], b: ins[3] },
        Opcode::Ge => DecodedOp::Ge { dst: ins[1], a: ins[2], b: ins[3] },

        Opcode::Jmp => DecodedOp::Jmp { target: tgt16(1) },
        Opcode::Jmp32 => DecodedOp::Jmp32 { target: tgt32(1) },
        Opcode::JTrue => DecodedOp::JTrue { cond: ins[1], target: tgt16(2) },
        Opcode::JFalse => DecodedOp::JFalse { cond: ins[1], target: tgt16(2) },
        Opcode::JLess => DecodedOp::JLess { a: ins[1], b: ins[2], target: tgt16(3) },
        Opcode::JLessN => DecodedOp::JLessN { a: ins[1], b: ins[2], target: tgt16(3) },
        Opcode::JLeN => DecodedOp::JLeN { a: ins[1], b: ins[2], target: tgt16(3) },
        Opcode::JStrictEq => DecodedOp::JStrictEq { a: ins[1], b: ins[2], target: tgt16(3) },
        Opcode::JStrictNeq => DecodedOp::JStrictNeq { a: ins[1], b: ins[2], target: tgt16(3) },
        Opcode::IncAndJLessN => DecodedOp::IncAndJLessN { ra: ins[1], rb: ins[2], target: tgt16(3) },
        Opcode::JStrictEqI8 => DecodedOp::JStrictEqI8 { a: ins[1], imm: ins[2] as i8, target: tgt16(3) },
        Opcode::JStrictNeqI8 => DecodedOp::JStrictNeqI8 { a: ins[1], imm: ins[2] as i8, target: tgt16(3) },

        Opcode::NewObject => DecodedOp::NewObject { dst: ins[1], cap: ins[2] },
        Opcode::NewObjectWithBuffer => DecodedOp::NewObjectWithBuffer { dst: ins[1], tid: rd_u16(ins, 2) },
        Opcode::GetById => DecodedOp::GetById { dst: ins[1], obj: ins[2], atom: rd_u16(ins, 3), ic: ins[5] },
        Opcode::PutById => DecodedOp::PutById { obj: ins[1], val: ins[2], atom: rd_u16(ins, 3), ic: ins[5] },
        Opcode::GetGlobalById => DecodedOp::GetGlobalById { dst: ins[1], atom: rd_u16(ins, 2), ic: ins[4] },
        Opcode::PutGlobalById => DecodedOp::PutGlobalById { val: ins[1], atom: rd_u16(ins, 2), ic: ins[4] },
        Opcode::GetByVal => DecodedOp::GetByVal { dst: ins[1], obj: ins[2], key: ins[3] },
        Opcode::PutByVal => DecodedOp::PutByVal { obj: ins[1], key: ins[2], val: ins[3] },
        Opcode::NewArray => DecodedOp::NewArray { dst: ins[1], cap: rd_u16(ins, 2) },
        Opcode::NewArrayWithBuffer => DecodedOp::NewArrayWithBuffer { dst: ins[1], tid: rd_u16(ins, 2) },
        Opcode::ArrayPush => DecodedOp::ArrayPush { arr: ins[1], val: ins[2] },
        Opcode::GetLength => DecodedOp::GetLength { dst: ins[1], obj: ins[2] },
        Opcode::PutOwnBySlot => DecodedOp::PutOwnBySlot { obj: ins[1], slot: ins[2], val: ins[3] },
        Opcode::NewObjectWithProto => DecodedOp::NewObjectWithProto { dst: ins[1], proto: ins[2], cap: ins[3] },
        Opcode::DeleteById => DecodedOp::DeleteById { dst: ins[1], obj: ins[2], atom: rd_u16(ins, 3) },
        Opcode::DeleteByVal => DecodedOp::DeleteByVal { dst: ins[1], obj: ins[2], key: ins[3] },

        Opcode::NewClosure => DecodedOp::NewClosure { dst: ins[1], fn_id: rd_u16(ins, 2), nuv: ins[4] },
        Opcode::SetClosureUpval => DecodedOp::SetClosureUpval { cl: ins[1], idx: ins[2], val: ins[3] },
        Opcode::GetUpval => DecodedOp::GetUpval { dst: ins[1], idx: ins[2] },
        Opcode::NewCell => DecodedOp::NewCell { dst: ins[1], src: ins[2] },
        Opcode::LoadCell => DecodedOp::LoadCell { dst: ins[1], cell: ins[2] },
        Opcode::StoreCell => DecodedOp::StoreCell { cell: ins[1], val: ins[2] },
        Opcode::Call => DecodedOp::Call { dst: ins[1], base: ins[2], argc: ins[3] },
        Opcode::Construct => DecodedOp::Construct { dst: ins[1], base: ins[2], argc: ins[3] },
        Opcode::CallBuiltin => DecodedOp::CallBuiltin { dst: ins[1], bid: rd_u16(ins, 2), base: ins[4], argc: ins[5] },
        Opcode::NewClosure1 => DecodedOp::NewClosure1 { dst: ins[1], fn_id: rd_u16(ins, 2), uv: ins[4] },
        Opcode::Call0 => DecodedOp::Call0 { dst: ins[1], callee: ins[2] },
        Opcode::Call1 => DecodedOp::Call1 { dst: ins[1], callee: ins[2], a0: ins[3] },
        Opcode::Call2 => DecodedOp::Call2 { dst: ins[1], callee: ins[2], a0: ins[3], a1: ins[4] },
        Opcode::Call3 => DecodedOp::Call3 { dst: ins[1], callee: ins[2], a0: ins[3], a1: ins[4], a2: ins[5] },
        Opcode::CallProp0 => DecodedOp::CallProp0 { dst: ins[1], obj: ins[2], atom: rd_u16(ins, 3), ic: ins[5] },
        Opcode::CallProp1 => DecodedOp::CallProp1 { dst: ins[1], obj: ins[2], a0: ins[3], atom: rd_u16(ins, 4), ic: ins[6] },
        Opcode::CallProp2 => DecodedOp::CallProp2 { dst: ins[1], obj: ins[2], a0: ins[3], a1: ins[4], atom: rd_u16(ins, 5), ic: ins[7] },
        Opcode::NewRestArray => DecodedOp::NewRestArray { dst: ins[1], start: ins[2] },

        Opcode::Throw => DecodedOp::Throw(ins[1]),
        Opcode::InstanceOf => DecodedOp::InstanceOf { dst: ins[1], lhs: ins[2], rhs: ins[3] },
        Opcode::In => DecodedOp::In { dst: ins[1], key: ins[2], obj: ins[3] },

        // Compact narrow wire variants -> canonical DecodedOp
        Opcode::LoadOne => DecodedOp::LoadI8 { dst: ins[1], imm: 1 },
        Opcode::LoadI16 => DecodedOp::LoadI32 { dst: ins[1], imm: rd_i16(ins, 2) as i32 },
        Opcode::LoadStr8 => DecodedOp::LoadStr { dst: ins[1], sid: ins[2] as u32 },
        Opcode::LoadStr16 => DecodedOp::LoadStr { dst: ins[1], sid: rd_u16(ins, 2) as u32 },
        Opcode::Jmp8 => DecodedOp::Jmp { target: tgt8(1) },
        Opcode::JTrue8 => DecodedOp::JTrue { cond: ins[1], target: tgt8(2) },
        Opcode::JFalse8 => DecodedOp::JFalse { cond: ins[1], target: tgt8(2) },
        Opcode::JLess8 => DecodedOp::JLess { a: ins[1], b: ins[2], target: tgt8(3) },
        Opcode::JLessN8 => DecodedOp::JLessN { a: ins[1], b: ins[2], target: tgt8(3) },
        Opcode::JLeN8 => DecodedOp::JLeN { a: ins[1], b: ins[2], target: tgt8(3) },
        Opcode::JStrictEq8 => DecodedOp::JStrictEq { a: ins[1], b: ins[2], target: tgt8(3) },
        Opcode::JStrictNeq8 => DecodedOp::JStrictNeq { a: ins[1], b: ins[2], target: tgt8(3) },
        Opcode::IncAndJLessN8 => DecodedOp::IncAndJLessN { ra: ins[1], rb: ins[2], target: tgt8(3) },
        Opcode::JStrictEqI8_8 => DecodedOp::JStrictEqI8 { a: ins[1], imm: ins[2] as i8, target: tgt8(3) },
        Opcode::JStrictNeqI8_8 => DecodedOp::JStrictNeqI8 { a: ins[1], imm: ins[2] as i8, target: tgt8(3) },
        Opcode::GetById8 => DecodedOp::GetById { dst: ins[1], obj: ins[2], atom: ins[3] as u16, ic: ins[4] },
        Opcode::PutById8 => DecodedOp::PutById { obj: ins[1], val: ins[2], atom: ins[3] as u16, ic: ins[4] },
        Opcode::GetGlobalById8 => DecodedOp::GetGlobalById { dst: ins[1], atom: ins[2] as u16, ic: ins[3] },
        Opcode::PutGlobalById8 => DecodedOp::PutGlobalById { val: ins[1], atom: ins[2] as u16, ic: ins[3] },
        Opcode::CallProp0_8 => DecodedOp::CallProp0 { dst: ins[1], obj: ins[2], atom: ins[3] as u16, ic: ins[4] },
        Opcode::CallProp1_8 => DecodedOp::CallProp1 { dst: ins[1], obj: ins[2], a0: ins[3], atom: ins[4] as u16, ic: ins[5] },
        Opcode::CallProp2_8 => DecodedOp::CallProp2 { dst: ins[1], obj: ins[2], a0: ins[3], a1: ins[4], atom: ins[5] as u16, ic: ins[6] },
        Opcode::NewObjectWithBuffer8 => DecodedOp::NewObjectWithBuffer { dst: ins[1], tid: ins[2] as u16 },
        Opcode::NewArrayWithBuffer8 => DecodedOp::NewArrayWithBuffer { dst: ins[1], tid: ins[2] as u16 },
        Opcode::NewArray8 => DecodedOp::NewArray { dst: ins[1], cap: ins[2] as u16 },
        Opcode::NewClosure0 => DecodedOp::NewClosure { dst: ins[1], fn_id: rd_u16(ins, 2), nuv: 0 },
        Opcode::NewClosure0_8 => DecodedOp::NewClosure { dst: ins[1], fn_id: ins[2] as u16, nuv: 0 },
        Opcode::NewClosure8 => DecodedOp::NewClosure { dst: ins[1], fn_id: ins[2] as u16, nuv: ins[3] },
        Opcode::NewClosure1_8 => DecodedOp::NewClosure1 { dst: ins[1], fn_id: ins[2] as u16, uv: ins[3] },
        // Fused density opcodes
        Opcode::GetUpvals => DecodedOp::GetUpvals { dst: ins[1], start: ins[2], count: ins[3] },
        Opcode::JTypeOf => DecodedOp::JTypeOf { src: ins[1], tag: ins[2], target: tgt16(3) },
        Opcode::JTypeOf8 => DecodedOp::JTypeOf { src: ins[1], tag: ins[2], target: tgt8(3) },
        Opcode::ThrowError => DecodedOp::ThrowError { kind: ins[1], msg: rd_u16(ins, 2) },
        Opcode::ThrowError8 => DecodedOp::ThrowError { kind: ins[1], msg: ins[2] as u16 },
        Opcode::IterOpen => DecodedOp::IterOpen { dst: ins[1], src: ins[2] },
        Opcode::IterNext => DecodedOp::IterNext { dst: ins[1], iter: ins[2], next: ins[3], target: tgt16(4) },
        Opcode::IterNext8 => DecodedOp::IterNext { dst: ins[1], iter: ins[2], next: ins[3], target: tgt8(4) },
        Opcode::IterClose => DecodedOp::IterClose { iter: ins[1], flags: ins[2] },
        Opcode::RequireObject => DecodedOp::RequireObject { src: ins[1] },
        Opcode::GetByIdx => DecodedOp::GetByIdx { dst: ins[1], obj: ins[2], idx: ins[3] as u16 },
        Opcode::GetByIdx16 => DecodedOp::GetByIdx { dst: ins[1], obj: ins[2], idx: rd_u16(ins, 3) },
        Opcode::PutByIdx => DecodedOp::PutByIdx { obj: ins[1], val: ins[2], idx: ins[3] as u16 },
        Opcode::PutByIdx16 => DecodedOp::PutByIdx { obj: ins[1], val: ins[2], idx: rd_u16(ins, 3) },
        Opcode::JNullish => DecodedOp::JNullish { cond: ins[1], target: tgt16(2) },
        Opcode::JNullish8 => DecodedOp::JNullish { cond: ins[1], target: tgt8(2) },
        Opcode::JNotNullish => DecodedOp::JNotNullish { cond: ins[1], target: tgt16(2) },
        Opcode::JNotNullish8 => DecodedOp::JNotNullish { cond: ins[1], target: tgt8(2) },
        Opcode::CallThis0 => DecodedOp::CallThis0 { dst: ins[1], callee: ins[2], this_r: ins[3] },
        Opcode::CallThis1 => DecodedOp::CallThis1 { dst: ins[1], callee: ins[2], this_r: ins[3], a0: ins[4] },
        Opcode::CallThis2 => DecodedOp::CallThis2 { dst: ins[1], callee: ins[2], this_r: ins[3], a0: ins[4], a1: ins[5] },
        Opcode::DefineOwn => DecodedOp::DefineOwn { obj: ins[1], key: ins[2], val: ins[3], flags: ins[4] },
    };

    Ok(DecodedInst {
        pc,
        len,
        opcode,
        op,
    })
}

/// Decode an entire bytecode buffer into a `Vec<DecodedInst>`.
pub fn decode_all(code: &[u8]) -> Result<Vec<DecodedInst>, DecodeError> {
    let mut out = Vec::new();
    let mut pc = 0usize;
    while pc < code.len() {
        let inst = decode_inst(code, pc)?;
        pc += inst.len;
        out.push(inst);
    }
    Ok(out)
}
