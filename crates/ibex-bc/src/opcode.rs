//! Single authoritative `.ibc` bytecode opcode enum.
//!
//! All metadata (`from_u8`, `byte_len`, `name`, `is_terminator`, operands, C labels)
//! derives from [`crate::spec::OPCODE_SPECS`].
//!
//! @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — register bytecode ISA
//! @ref LLP 0005.002#step-1--const-rust-isa-descriptor-table--unified-decodeencode-in-cratesibex-bc — single-source ISA table

use crate::spec::{OpcodeSpec, spec_for_byte, spec_for_op};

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
    ShlI8 = 0x25,
    ShrI8 = 0x26,
    UShrI8 = 0x27,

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
    JStrictEqI8 = 0x3A,
    JStrictNeqI8 = 0x3B,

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
    NewRestArray = 0x5F,

    // Exceptions & misc operators
    Throw = 0x60,
    InstanceOf = 0x61,
    In = 0x62,
    BitAndU16N = 0x63,
    CallProp1 = 0x64,
    CallProp2 = 0x65,

    // Compact narrow encodings & fused density opcodes (IBC v2, 0x70..=0xA2)
    LoadOne = 0x70,
    LoadI16 = 0x71,
    LoadStr8 = 0x72,
    LoadStr16 = 0x73,
    Jmp8 = 0x74,
    JTrue8 = 0x75,
    JFalse8 = 0x76,
    JLess8 = 0x77,
    JLessN8 = 0x78,
    JLeN8 = 0x79,
    JStrictEq8 = 0x7A,
    JStrictNeq8 = 0x7B,
    IncAndJLessN8 = 0x7C,
    JStrictEqI8_8 = 0x7D,
    JStrictNeqI8_8 = 0x7E,
    GetById8 = 0x7F,
    PutById8 = 0x80,
    GetGlobalById8 = 0x81,
    PutGlobalById8 = 0x82,
    CallProp0_8 = 0x83,
    CallProp1_8 = 0x84,
    CallProp2_8 = 0x85,
    NewObjectWithBuffer8 = 0x86,
    NewArrayWithBuffer8 = 0x87,
    NewArray8 = 0x88,
    NewClosure0 = 0x89,
    NewClosure0_8 = 0x8A,
    NewClosure8 = 0x8B,
    NewClosure1_8 = 0x8C,
    GetUpvals = 0x8D,
    JTypeOf = 0x8E,
    JTypeOf8 = 0x8F,
    ThrowError = 0x90,
    ThrowError8 = 0x91,
    IterOpen = 0x92,
    IterNext = 0x93,
    IterNext8 = 0x94,
    IterClose = 0x95,
    RequireObject = 0x96,
    GetByIdx = 0x97,
    GetByIdx16 = 0x98,
    PutByIdx = 0x99,
    PutByIdx16 = 0x9A,
    JNullish = 0x9B,
    JNullish8 = 0x9C,
    JNotNullish = 0x9D,
    JNotNullish8 = 0x9E,
    CallThis0 = 0x9F,
    CallThis1 = 0xA0,
    CallThis2 = 0xA1,
    DefineOwn = 0xA2,
}

impl Opcode {
    /// Decode a wire opcode byte using [`crate::spec::OPCODE_SPECS`].
    #[inline]
    pub const fn from_u8(b: u8) -> Option<Self> {
        match spec_for_byte(b) {
            Some(spec) => Some(spec.op),
            None => None,
        }
    }

    /// Return the authoritative [`OpcodeSpec`] for this opcode.
    #[inline]
    pub const fn spec(self) -> &'static OpcodeSpec {
        spec_for_op(self)
    }

    /// Exact encoded byte width including the 1-byte opcode.
    #[inline]
    pub const fn byte_len(self) -> usize {
        self.spec().byte_len as usize
    }

    /// Canonical mnemonic name of this opcode.
    #[inline]
    pub const fn name(self) -> &'static str {
        self.spec().name
    }

    /// True if execution cannot fall through to `pc + self.byte_len()`.
    #[inline]
    pub const fn is_terminator(self) -> bool {
        self.spec().flags.terminator
    }
}
