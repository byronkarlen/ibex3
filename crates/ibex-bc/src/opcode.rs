//! Single authoritative `.ibc` bytecode opcode table.
//!
//! Keep opcode numbers and byte widths in exact lockstep with `crates/ibex-vm/src/dispatch.c`.
//!
//! @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — register bytecode ISA

#[repr(u8)]
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub enum Opcode {
    // Returns & moves
    Ret = 0x00,
    RetUndef = 0x01,
    Mov = 0x02,
    LoadUndef = 0x03,
    LoadNull = 0x04,
    LoadTrue = 0x05,
    LoadFalse = 0x06,
    LoadZero = 0x07,
    LoadI8 = 0x08,
    LoadI32 = 0x09,
    LoadConstF64 = 0x0A,
    LoadStr = 0x0B,
    LoadGlobal = 0x0C,
    LoadThis = 0x0D,

    // Arithmetic & unary
    Add = 0x10,
    AddN = 0x11,
    Sub = 0x12,
    SubN = 0x13,
    Mul = 0x14,
    MulN = 0x15,
    Div = 0x16,
    DivN = 0x17,
    Mod = 0x18,
    Neg = 0x19,
    BitAnd = 0x1A,
    BitOr = 0x1B,
    BitXor = 0x1C,
    BitNot = 0x1D,
    Shl = 0x1E,
    Shr = 0x1F,
    UShr = 0x20,
    Not = 0x21,
    TypeOf = 0x22,
    AddI8N = 0x23,
    BitAndI8N = 0x24,

    // Comparisons
    Eq = 0x28,
    Neq = 0x29,
    StrictEq = 0x2A,
    StrictNeq = 0x2B,
    Lt = 0x2C,
    Le = 0x2D,
    Gt = 0x2E,
    Ge = 0x2F,

    // Control flow
    Jmp = 0x30,
    Jmp32 = 0x31,
    JTrue = 0x32,
    JFalse = 0x33,
    JLess = 0x34,
    JLessN = 0x35,
    JLeN = 0x36,
    JStrictEq = 0x37,
    JStrictNeq = 0x38,
    IncAndJLessN = 0x39,

    // Objects, shapes, arrays & PICs
    NewObject = 0x40,
    NewObjectWithBuffer = 0x41,
    GetById = 0x42,
    PutById = 0x43,
    GetGlobalById = 0x44,
    PutGlobalById = 0x45,
    GetByVal = 0x46,
    PutByVal = 0x47,
    NewArray = 0x48,
    NewArrayWithBuffer = 0x49,
    ArrayPush = 0x4A,
    GetLength = 0x4B,
    PutOwnBySlot = 0x4C,
    NewObjectWithProto = 0x4D,
    DeleteById = 0x4E,
    DeleteByVal = 0x4F,

    // Closures, cells, calls
    NewClosure = 0x50,
    SetClosureUpval = 0x51,
    GetUpval = 0x52,
    NewCell = 0x53,
    LoadCell = 0x54,
    StoreCell = 0x55,
    Call = 0x56,
    Construct = 0x57,
    CallBuiltin = 0x58,
    NewClosure1 = 0x59,
    Call0 = 0x5A,
    Call1 = 0x5B,
    Call2 = 0x5C,
    Call3 = 0x5D,
    CallProp0 = 0x5E,

    // Exceptions & misc operators
    Throw = 0x60,
    InstanceOf = 0x61,
    In = 0x62,
}

impl Opcode {
    #[inline]
    pub const fn from_u8(b: u8) -> Option<Self> {
        match b {
            0x00 => Some(Self::Ret),
            0x01 => Some(Self::RetUndef),
            0x02 => Some(Self::Mov),
            0x03 => Some(Self::LoadUndef),
            0x04 => Some(Self::LoadNull),
            0x05 => Some(Self::LoadTrue),
            0x06 => Some(Self::LoadFalse),
            0x07 => Some(Self::LoadZero),
            0x08 => Some(Self::LoadI8),
            0x09 => Some(Self::LoadI32),
            0x0A => Some(Self::LoadConstF64),
            0x0B => Some(Self::LoadStr),
            0x0C => Some(Self::LoadGlobal),
            0x0D => Some(Self::LoadThis),
            0x10 => Some(Self::Add),
            0x11 => Some(Self::AddN),
            0x12 => Some(Self::Sub),
            0x13 => Some(Self::SubN),
            0x14 => Some(Self::Mul),
            0x15 => Some(Self::MulN),
            0x16 => Some(Self::Div),
            0x17 => Some(Self::DivN),
            0x18 => Some(Self::Mod),
            0x19 => Some(Self::Neg),
            0x1A => Some(Self::BitAnd),
            0x1B => Some(Self::BitOr),
            0x1C => Some(Self::BitXor),
            0x1D => Some(Self::BitNot),
            0x1E => Some(Self::Shl),
            0x1F => Some(Self::Shr),
            0x20 => Some(Self::UShr),
            0x21 => Some(Self::Not),
            0x22 => Some(Self::TypeOf),
            0x23 => Some(Self::AddI8N),
            0x24 => Some(Self::BitAndI8N),
            0x28 => Some(Self::Eq),
            0x29 => Some(Self::Neq),
            0x2A => Some(Self::StrictEq),
            0x2B => Some(Self::StrictNeq),
            0x2C => Some(Self::Lt),
            0x2D => Some(Self::Le),
            0x2E => Some(Self::Gt),
            0x2F => Some(Self::Ge),
            0x30 => Some(Self::Jmp),
            0x31 => Some(Self::Jmp32),
            0x32 => Some(Self::JTrue),
            0x33 => Some(Self::JFalse),
            0x34 => Some(Self::JLess),
            0x35 => Some(Self::JLessN),
            0x36 => Some(Self::JLeN),
            0x37 => Some(Self::JStrictEq),
            0x38 => Some(Self::JStrictNeq),
            0x39 => Some(Self::IncAndJLessN),
            0x40 => Some(Self::NewObject),
            0x41 => Some(Self::NewObjectWithBuffer),
            0x42 => Some(Self::GetById),
            0x43 => Some(Self::PutById),
            0x44 => Some(Self::GetGlobalById),
            0x45 => Some(Self::PutGlobalById),
            0x46 => Some(Self::GetByVal),
            0x47 => Some(Self::PutByVal),
            0x48 => Some(Self::NewArray),
            0x49 => Some(Self::NewArrayWithBuffer),
            0x4A => Some(Self::ArrayPush),
            0x4B => Some(Self::GetLength),
            0x4C => Some(Self::PutOwnBySlot),
            0x4D => Some(Self::NewObjectWithProto),
            0x4E => Some(Self::DeleteById),
            0x4F => Some(Self::DeleteByVal),
            0x50 => Some(Self::NewClosure),
            0x51 => Some(Self::SetClosureUpval),
            0x52 => Some(Self::GetUpval),
            0x53 => Some(Self::NewCell),
            0x54 => Some(Self::LoadCell),
            0x55 => Some(Self::StoreCell),
            0x56 => Some(Self::Call),
            0x57 => Some(Self::Construct),
            0x58 => Some(Self::CallBuiltin),
            0x59 => Some(Self::NewClosure1),
            0x5A => Some(Self::Call0),
            0x5B => Some(Self::Call1),
            0x5C => Some(Self::Call2),
            0x5D => Some(Self::Call3),
            0x5E => Some(Self::CallProp0),
            0x60 => Some(Self::Throw),
            0x61 => Some(Self::InstanceOf),
            0x62 => Some(Self::In),
            _ => None,
        }
    }

    /// Exact encoded byte width including the 1-byte opcode.
    #[inline]
    pub const fn byte_len(self) -> usize {
        match self {
            Self::RetUndef => 1,
            Self::Ret
            | Self::LoadUndef
            | Self::LoadNull
            | Self::LoadTrue
            | Self::LoadFalse
            | Self::LoadZero
            | Self::LoadGlobal
            | Self::LoadThis
            | Self::Throw => 2,
            Self::Mov
            | Self::LoadI8
            | Self::Neg
            | Self::BitNot
            | Self::Not
            | Self::TypeOf
            | Self::Jmp
            | Self::NewObject
            | Self::ArrayPush
            | Self::GetLength
            | Self::GetUpval
            | Self::NewCell
            | Self::LoadCell
            | Self::StoreCell
            | Self::Call0 => 3,
            Self::LoadConstF64
            | Self::Add
            | Self::AddN
            | Self::Sub
            | Self::SubN
            | Self::Mul
            | Self::MulN
            | Self::Div
            | Self::DivN
            | Self::Mod
            | Self::BitAnd
            | Self::BitOr
            | Self::BitXor
            | Self::Shl
            | Self::Shr
            | Self::UShr
            | Self::AddI8N
            | Self::BitAndI8N
            | Self::Eq
            | Self::Neq
            | Self::StrictEq
            | Self::StrictNeq
            | Self::Lt
            | Self::Le
            | Self::Gt
            | Self::Ge
            | Self::JTrue
            | Self::JFalse
            | Self::NewObjectWithBuffer
            | Self::GetByVal
            | Self::PutByVal
            | Self::NewArray
            | Self::NewArrayWithBuffer
            | Self::PutOwnBySlot
            | Self::NewObjectWithProto
            | Self::DeleteByVal
            | Self::SetClosureUpval
            | Self::Call
            | Self::Call1
            | Self::Construct
            | Self::InstanceOf
            | Self::In => 4,
            Self::Jmp32
            | Self::JLess
            | Self::JLessN
            | Self::JLeN
            | Self::JStrictEq
            | Self::JStrictNeq
            | Self::IncAndJLessN
            | Self::GetGlobalById
            | Self::PutGlobalById
            | Self::DeleteById
            | Self::NewClosure
            | Self::NewClosure1
            | Self::Call2 => 5,
            Self::LoadI32
            | Self::LoadStr
            | Self::GetById
            | Self::PutById
            | Self::CallBuiltin
            | Self::Call3
            | Self::CallProp0 => 6,
        }
    }
}
