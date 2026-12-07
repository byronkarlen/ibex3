//! Single-source declarative `.ibc` ISA descriptor table.
//!
//! Drives `Opcode` metadata (`from_u8`, `byte_len`, `name`, `is_terminator`),
//! `verify.rs` Pass-1/Pass-2 operand bounds checks, unified bytecode decoding
//! (`crate::decode`), `ibex-compile` register def/use liveness, `ibex-aot` analysis,
//! `ibex-vm/build.rs` (`OUT_DIR/ibex_isa_gen.h`), and boundary differential tests
//! against the independent Lean 4 verifier.
//!
//! @ref LLP 0005.002#step-1--const-rust-isa-descriptor-table--unified-decodeencode-in-cratesibex-bc — single-source ISA table

use crate::opcode::Opcode;

/// Declarative classification of a single `.ibc` instruction operand.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum OperandKind {
    /// Destination register (`u8`, `< num_regs`).
    RegDst,
    /// Source register (`u8`, `< num_regs`).
    RegSrc,
    /// Read-modify-write register (`u8`, `< num_regs`, e.g. `IncAndJLessN`).
    RegInOut,
    /// Verified `UpvalCell` register (`u8`, `< num_regs`).
    RegCell,
    /// Verified `Closure` register (`u8`, `< num_regs`).
    RegClosure,
    /// Base register of a `Call`/`Construct` register window (`base + 2 + argc <= num_regs`).
    CallBase,
    /// Base register of a `CallBuiltin` register window (`base + argc <= num_regs`).
    BuiltinBase,
    /// Unsigned 8-bit immediate (`cap`, `slot`, `idx`, `nuv`, `argc`).
    U8,
    /// Signed 8-bit immediate (`LoadI8`, `AddI8N`, `BitAndI8N`).
    I8,
    /// Unsigned 16-bit immediate (`cap` in `NewArray`, `bid` in `CallBuiltin`).
    U16,
    /// Signed 16-bit immediate (`LoadI16`).
    I16,
    /// Signed 32-bit immediate (`LoadI32`).
    I32,
    /// 8-bit string table index (`LoadStr8`, `ThrowError8`, `< header.num_strings`).
    StrU8,
    /// 16-bit string table index (`LoadStr16`, `ThrowError`, `< header.num_strings`).
    StrU16,
    /// 32-bit string table index (`LoadStr`, `< header.num_strings`).
    StrU32,
    /// 8-bit string/property atom index (`< header.num_strings`).
    AtomU8,
    /// 16-bit string/property atom index (`< header.num_strings`).
    AtomU16,
    /// 16-bit f64 constant pool index (`< header.num_consts`).
    ConstU16,
    /// 8-bit object literal template index (`< header.num_obj_tmpls`).
    ObjTmplU8,
    /// 16-bit object literal template index (`< header.num_obj_tmpls`).
    ObjTmplU16,
    /// 8-bit array literal template index (`< header.num_arr_tmpls`).
    ArrTmplU8,
    /// 16-bit array literal template index (`< header.num_arr_tmpls`).
    ArrTmplU16,
    /// 8-bit function table index (`< header.num_functions`).
    FuncU8,
    /// 16-bit function table index (`< header.num_functions`).
    FuncU16,
    /// 8-bit per-function IC slot index (`< meta.num_ics`).
    IcU8,
    /// 8-bit per-function upvalue index (`< meta.num_upvalues`).
    UpvalU8,
    /// Signed 8-bit PC-relative branch offset.
    Rel8,
    /// Signed 16-bit PC-relative branch offset.
    Rel16,
    /// Signed 32-bit PC-relative branch offset.
    Rel32,
}

impl OperandKind {
    /// Byte width of this operand in the encoded `.ibc` instruction stream.
    #[inline]
    pub const fn byte_width(self) -> u8 {
        match self {
            Self::RegDst
            | Self::RegSrc
            | Self::RegInOut
            | Self::RegCell
            | Self::RegClosure
            | Self::CallBase
            | Self::BuiltinBase
            | Self::U8
            | Self::I8
            | Self::StrU8
            | Self::AtomU8
            | Self::ObjTmplU8
            | Self::ArrTmplU8
            | Self::FuncU8
            | Self::IcU8
            | Self::UpvalU8
            | Self::Rel8 => 1,
            Self::U16
            | Self::I16
            | Self::StrU16
            | Self::AtomU16
            | Self::ConstU16
            | Self::ObjTmplU16
            | Self::ArrTmplU16
            | Self::FuncU16
            | Self::Rel16 => 2,
            Self::I32 | Self::StrU32 | Self::Rel32 => 4,
        }
    }

    /// True if this operand reads a register index directly (for liveness/forwarding).
    #[inline]
    pub const fn is_reg_read(self) -> bool {
        matches!(
            self,
            Self::RegSrc | Self::RegInOut | Self::RegCell | Self::RegClosure | Self::CallBase
        )
    }

    /// True if this operand writes a register index (for liveness/forwarding).
    #[inline]
    pub const fn is_reg_write(self) -> bool {
        matches!(self, Self::RegDst | Self::RegInOut)
    }

    /// True if this operand is a single register validated with `reg < num_regs`.
    #[inline]
    pub const fn is_single_reg(self) -> bool {
        matches!(
            self,
            Self::RegDst | Self::RegSrc | Self::RegInOut | Self::RegCell | Self::RegClosure
        )
    }
}

/// Descriptor for a single operand within an `.ibc` instruction.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct OperandSpec {
    pub name: &'static str,
    pub kind: OperandKind,
    pub byte_offset: u8,
}

const fn opnd(name: &'static str, kind: OperandKind, byte_offset: u8) -> OperandSpec {
    OperandSpec {
        name,
        kind,
        byte_offset,
    }
}

/// Behavioral flags for an `.ibc` opcode.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct OpcodeFlags {
    pub terminator: bool,
    pub has_fuel_check: bool,
    pub may_throw: bool,
    pub may_gc: bool,
    pub call_width: Option<u8>,
}

impl OpcodeFlags {
    pub const NONE: Self = Self {
        terminator: false,
        has_fuel_check: false,
        may_throw: false,
        may_gc: false,
        call_width: None,
    };
    pub const fn terminator(mut self) -> Self { self.terminator = true; self }
    pub const fn fuel(mut self) -> Self { self.has_fuel_check = true; self }
    pub const fn may_throw(mut self) -> Self { self.may_throw = true; self }
    pub const fn may_gc(mut self) -> Self { self.may_gc = true; self }
    pub const fn call_width(mut self, w: u8) -> Self { self.call_width = Some(w); self }
}

/// Complete declarative specification of one `.ibc` opcode.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct OpcodeSpec {
    pub op: Opcode,
    pub byte: u8,
    pub name: &'static str,
    /// Uppercase C identifier suffix for `#define OP_<C_CONST>` / `OP_LEN_<C_CONST>`.
    pub c_const: &'static str,
    /// Computed-goto label name in `dispatch*.inc.c` (may alias another opcode, e.g. `L_sub`).
    pub c_label: &'static str,
    pub byte_len: u8,
    pub operands: &'static [OperandSpec],
    pub flags: OpcodeFlags,
}

#[allow(clippy::too_many_arguments)]
const fn spec(
    op: Opcode,
    byte: u8,
    name: &'static str,
    c_const: &'static str,
    c_label: &'static str,
    byte_len: u8,
    operands: &'static [OperandSpec],
    flags: OpcodeFlags,
) -> OpcodeSpec {
    OpcodeSpec { op, byte, name, c_const, c_label, byte_len, operands, flags }
}

const F_NONE: OpcodeFlags = OpcodeFlags::NONE;
const F_TERM: OpcodeFlags = OpcodeFlags::NONE.terminator();
const F_GC: OpcodeFlags = OpcodeFlags::NONE.may_gc();
const F_THROW_GC: OpcodeFlags = OpcodeFlags::NONE.may_throw().may_gc();
const F_FUEL: OpcodeFlags = OpcodeFlags::NONE.fuel();
const F_TERM_FUEL: OpcodeFlags = OpcodeFlags::NONE.terminator().fuel();
const F_FUEL_THROW_GC: OpcodeFlags = OpcodeFlags::NONE.fuel().may_throw().may_gc();

const BINOP_OPS: &[OperandSpec] = &[
    opnd("dst", OperandKind::RegDst, 1),
    opnd("a", OperandKind::RegSrc, 2),
    opnd("b", OperandKind::RegSrc, 3),
];
const UNOP_OPS: &[OperandSpec] = &[
    opnd("dst", OperandKind::RegDst, 1),
    opnd("src", OperandKind::RegSrc, 2),
];
const DST_ONLY_OPS: &[OperandSpec] = &[opnd("dst", OperandKind::RegDst, 1)];
const IMM8_BINOP_OPS: &[OperandSpec] = &[
    opnd("dst", OperandKind::RegDst, 1),
    opnd("src", OperandKind::RegSrc, 2),
    opnd("imm", OperandKind::I8, 3),
];
const JCOND1_OPS: &[OperandSpec] = &[
    opnd("cond", OperandKind::RegSrc, 1),
    opnd("rel", OperandKind::Rel16, 2),
];
const JCOND1_8_OPS: &[OperandSpec] = &[
    opnd("cond", OperandKind::RegSrc, 1),
    opnd("rel", OperandKind::Rel8, 2),
];
const JCOND2_OPS: &[OperandSpec] = &[
    opnd("a", OperandKind::RegSrc, 1),
    opnd("b", OperandKind::RegSrc, 2),
    opnd("rel", OperandKind::Rel16, 3),
];
const JCOND2_8_OPS: &[OperandSpec] = &[
    opnd("a", OperandKind::RegSrc, 1),
    opnd("b", OperandKind::RegSrc, 2),
    opnd("rel", OperandKind::Rel8, 3),
];
const CALL_WIN_OPS: &[OperandSpec] = &[
    opnd("dst", OperandKind::RegDst, 1),
    opnd("base", OperandKind::CallBase, 2),
    opnd("argc", OperandKind::U8, 3),
];

/// Authoritative table of all 147 valid `.ibc` opcodes.
pub const OPCODE_SPECS: &[OpcodeSpec] = &[
    // Returns & moves (0x00..0x0D)
    spec(Opcode::Ret, 0x00, "Ret", "RET", "L_ret", 2, &[opnd("val", OperandKind::RegSrc, 1)], F_TERM),
    spec(Opcode::RetUndef, 0x01, "RetUndef", "RET_UNDEF", "L_ret_undef", 1, &[], F_TERM),
    spec(Opcode::Mov, 0x02, "Mov", "MOV", "L_mov", 3, UNOP_OPS, F_NONE),
    spec(Opcode::LoadUndef, 0x03, "LoadUndef", "LOAD_UNDEF", "L_load_undef", 2, DST_ONLY_OPS, F_NONE),
    spec(Opcode::LoadNull, 0x04, "LoadNull", "LOAD_NULL", "L_load_null", 2, DST_ONLY_OPS, F_NONE),
    spec(Opcode::LoadTrue, 0x05, "LoadTrue", "LOAD_TRUE", "L_load_true", 2, DST_ONLY_OPS, F_NONE),
    spec(Opcode::LoadFalse, 0x06, "LoadFalse", "LOAD_FALSE", "L_load_false", 2, DST_ONLY_OPS, F_NONE),
    spec(Opcode::LoadZero, 0x07, "LoadZero", "LOAD_ZERO", "L_load_zero", 2, DST_ONLY_OPS, F_NONE),
    spec(Opcode::LoadI8, 0x08, "LoadI8", "LOAD_I8", "L_load_i8", 3, &[opnd("dst", OperandKind::RegDst, 1), opnd("imm", OperandKind::I8, 2)], F_NONE),
    spec(Opcode::LoadI32, 0x09, "LoadI32", "LOAD_I32", "L_load_i32", 6, &[opnd("dst", OperandKind::RegDst, 1), opnd("imm", OperandKind::I32, 2)], F_NONE),
    spec(Opcode::LoadConstF64, 0x0A, "LoadConstF64", "LOAD_CONST_F64", "L_load_const_f64", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("idx", OperandKind::ConstU16, 2)], F_NONE),
    spec(Opcode::LoadStr, 0x0B, "LoadStr", "LOAD_STR", "L_load_str", 6, &[opnd("dst", OperandKind::RegDst, 1), opnd("sid", OperandKind::StrU32, 2)], F_GC),
    spec(Opcode::LoadGlobal, 0x0C, "LoadGlobal", "LOAD_GLOBAL", "L_load_global", 2, DST_ONLY_OPS, F_NONE),
    spec(Opcode::LoadThis, 0x0D, "LoadThis", "LOAD_THIS", "L_load_this", 2, DST_ONLY_OPS, F_NONE),
    // Arithmetic & unary (0x10..0x24)
    spec(Opcode::Add, 0x10, "Add", "ADD", "L_add", 4, BINOP_OPS, F_THROW_GC),
    spec(Opcode::AddN, 0x11, "AddN", "ADD_N", "L_add_n", 4, BINOP_OPS, F_THROW_GC),
    spec(Opcode::Sub, 0x12, "Sub", "SUB", "L_sub", 4, BINOP_OPS, F_THROW_GC),
    spec(Opcode::SubN, 0x13, "SubN", "SUB_N", "L_sub", 4, BINOP_OPS, F_THROW_GC),
    spec(Opcode::Mul, 0x14, "Mul", "MUL", "L_mul", 4, BINOP_OPS, F_THROW_GC),
    spec(Opcode::MulN, 0x15, "MulN", "MUL_N", "L_mul", 4, BINOP_OPS, F_THROW_GC),
    spec(Opcode::Div, 0x16, "Div", "DIV", "L_div", 4, BINOP_OPS, F_THROW_GC),
    spec(Opcode::DivN, 0x17, "DivN", "DIV_N", "L_div", 4, BINOP_OPS, F_THROW_GC),
    spec(Opcode::Mod, 0x18, "Mod", "MOD", "L_mod", 4, BINOP_OPS, F_THROW_GC),
    spec(Opcode::Neg, 0x19, "Neg", "NEG", "L_neg", 3, UNOP_OPS, F_THROW_GC),
    spec(Opcode::BitAnd, 0x1A, "BitAnd", "BIT_AND", "L_bit_and", 4, BINOP_OPS, F_THROW_GC),
    spec(Opcode::BitOr, 0x1B, "BitOr", "BIT_OR", "L_bit_or", 4, BINOP_OPS, F_THROW_GC),
    spec(Opcode::BitXor, 0x1C, "BitXor", "BIT_XOR", "L_bit_xor", 4, BINOP_OPS, F_THROW_GC),
    spec(Opcode::BitNot, 0x1D, "BitNot", "BIT_NOT", "L_bit_not", 3, UNOP_OPS, F_THROW_GC),
    spec(Opcode::Shl, 0x1E, "Shl", "SHL", "L_shl", 4, BINOP_OPS, F_THROW_GC),
    spec(Opcode::Shr, 0x1F, "Shr", "SHR", "L_shr", 4, BINOP_OPS, F_THROW_GC),
    spec(Opcode::UShr, 0x20, "UShr", "USHR", "L_ushr", 4, BINOP_OPS, F_THROW_GC),
    spec(Opcode::Not, 0x21, "Not", "NOT", "L_not_op", 3, UNOP_OPS, F_NONE),
    spec(Opcode::TypeOf, 0x22, "TypeOf", "TYPEOF", "L_typeof_op", 3, UNOP_OPS, F_NONE),
    spec(Opcode::AddI8N, 0x23, "AddI8N", "ADD_I8_N", "L_add_i8_n", 4, IMM8_BINOP_OPS, F_THROW_GC),
    spec(Opcode::BitAndI8N, 0x24, "BitAndI8N", "BIT_AND_I8_N", "L_bit_and_i8_n", 4, IMM8_BINOP_OPS, F_THROW_GC),
    // Comparisons (0x28..0x2F)
    spec(Opcode::Eq, 0x28, "Eq", "EQ", "L_eq", 4, BINOP_OPS, F_THROW_GC),
    spec(Opcode::Neq, 0x29, "Neq", "NEQ", "L_neq", 4, BINOP_OPS, F_THROW_GC),
    spec(Opcode::StrictEq, 0x2A, "StrictEq", "STRICT_EQ", "L_strict_eq", 4, BINOP_OPS, F_NONE),
    spec(Opcode::StrictNeq, 0x2B, "StrictNeq", "STRICT_NEQ", "L_strict_neq", 4, BINOP_OPS, F_NONE),
    spec(Opcode::Lt, 0x2C, "Lt", "LT", "L_lt", 4, BINOP_OPS, F_THROW_GC),
    spec(Opcode::Le, 0x2D, "Le", "LE", "L_le", 4, BINOP_OPS, F_THROW_GC),
    spec(Opcode::Gt, 0x2E, "Gt", "GT", "L_gt", 4, BINOP_OPS, F_THROW_GC),
    spec(Opcode::Ge, 0x2F, "Ge", "GE", "L_ge", 4, BINOP_OPS, F_THROW_GC),
    // Control flow (0x30..0x39)
    spec(Opcode::Jmp, 0x30, "Jmp", "JMP", "L_jmp", 3, &[opnd("rel", OperandKind::Rel16, 1)], F_TERM_FUEL),
    spec(Opcode::Jmp32, 0x31, "Jmp32", "JMP32", "L_jmp32", 5, &[opnd("rel", OperandKind::Rel32, 1)], F_TERM_FUEL),
    spec(Opcode::JTrue, 0x32, "JTrue", "JTRUE", "L_jtrue", 4, JCOND1_OPS, F_FUEL),
    spec(Opcode::JFalse, 0x33, "JFalse", "JFALSE", "L_jfalse", 4, JCOND1_OPS, F_FUEL),
    spec(Opcode::JLess, 0x34, "JLess", "JLESS", "L_jless", 5, JCOND2_OPS, F_FUEL_THROW_GC),
    spec(Opcode::JLessN, 0x35, "JLessN", "JLESS_N", "L_jless", 5, JCOND2_OPS, F_FUEL_THROW_GC),
    spec(Opcode::JLeN, 0x36, "JLeN", "JLE_N", "L_jle_n", 5, JCOND2_OPS, F_FUEL_THROW_GC),
    spec(Opcode::JStrictEq, 0x37, "JStrictEq", "JSTRICT_EQ", "L_jstrict_eq", 5, JCOND2_OPS, F_FUEL),
    spec(Opcode::JStrictNeq, 0x38, "JStrictNeq", "JSTRICT_NEQ", "L_jstrict_neq", 5, JCOND2_OPS, F_FUEL),
    spec(Opcode::IncAndJLessN, 0x39, "IncAndJLessN", "INC_AND_JLESS_N", "L_inc_and_jless_n", 5, &[opnd("ra", OperandKind::RegInOut, 1), opnd("rb", OperandKind::RegSrc, 2), opnd("rel", OperandKind::Rel16, 3)], F_FUEL_THROW_GC),
    // Objects, shapes, arrays & PICs (0x40..0x4F)
    spec(Opcode::NewObject, 0x40, "NewObject", "NEW_OBJECT", "L_new_object", 3, &[opnd("dst", OperandKind::RegDst, 1), opnd("cap", OperandKind::U8, 2)], F_GC),
    spec(Opcode::NewObjectWithBuffer, 0x41, "NewObjectWithBuffer", "NEW_OBJECT_WITH_BUFFER", "L_new_object_buf", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("tid", OperandKind::ObjTmplU16, 2)], F_GC),
    spec(Opcode::GetById, 0x42, "GetById", "GET_BY_ID", "L_get_by_id", 6, &[opnd("dst", OperandKind::RegDst, 1), opnd("obj", OperandKind::RegSrc, 2), opnd("atom", OperandKind::AtomU16, 3), opnd("ic", OperandKind::IcU8, 5)], F_THROW_GC),
    spec(Opcode::PutById, 0x43, "PutById", "PUT_BY_ID", "L_put_by_id", 6, &[opnd("obj", OperandKind::RegSrc, 1), opnd("val", OperandKind::RegSrc, 2), opnd("atom", OperandKind::AtomU16, 3), opnd("ic", OperandKind::IcU8, 5)], F_THROW_GC),
    spec(Opcode::GetGlobalById, 0x44, "GetGlobalById", "GET_GLOBAL_BY_ID", "L_get_global_by_id", 5, &[opnd("dst", OperandKind::RegDst, 1), opnd("atom", OperandKind::AtomU16, 2), opnd("ic", OperandKind::IcU8, 4)], F_THROW_GC),
    spec(Opcode::PutGlobalById, 0x45, "PutGlobalById", "PUT_GLOBAL_BY_ID", "L_put_global_by_id", 5, &[opnd("val", OperandKind::RegSrc, 1), opnd("atom", OperandKind::AtomU16, 2), opnd("ic", OperandKind::IcU8, 4)], F_THROW_GC),
    spec(Opcode::GetByVal, 0x46, "GetByVal", "GET_BY_VAL", "L_get_by_val", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("obj", OperandKind::RegSrc, 2), opnd("key", OperandKind::RegSrc, 3)], F_THROW_GC),
    spec(Opcode::PutByVal, 0x47, "PutByVal", "PUT_BY_VAL", "L_put_by_val", 4, &[opnd("obj", OperandKind::RegSrc, 1), opnd("key", OperandKind::RegSrc, 2), opnd("val", OperandKind::RegSrc, 3)], F_THROW_GC),
    spec(Opcode::NewArray, 0x48, "NewArray", "NEW_ARRAY", "L_new_array", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("cap", OperandKind::U16, 2)], F_GC),
    spec(Opcode::NewArrayWithBuffer, 0x49, "NewArrayWithBuffer", "NEW_ARRAY_WITH_BUFFER", "L_new_array_buf", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("tid", OperandKind::ArrTmplU16, 2)], F_GC),
    spec(Opcode::ArrayPush, 0x4A, "ArrayPush", "ARRAY_PUSH", "L_array_push", 3, &[opnd("arr", OperandKind::RegSrc, 1), opnd("val", OperandKind::RegSrc, 2)], F_THROW_GC),
    spec(Opcode::GetLength, 0x4B, "GetLength", "GET_LENGTH", "L_get_length", 3, &[opnd("dst", OperandKind::RegDst, 1), opnd("obj", OperandKind::RegSrc, 2)], F_THROW_GC),
    spec(Opcode::PutOwnBySlot, 0x4C, "PutOwnBySlot", "PUT_OWN_BY_SLOT", "L_put_own_slot", 4, &[opnd("obj", OperandKind::RegSrc, 1), opnd("slot", OperandKind::U8, 2), opnd("val", OperandKind::RegSrc, 3)], F_GC),
    spec(Opcode::NewObjectWithProto, 0x4D, "NewObjectWithProto", "NEW_OBJECT_WITH_PROTO", "L_new_object_proto", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("proto", OperandKind::RegSrc, 2), opnd("cap", OperandKind::U8, 3)], F_THROW_GC),
    spec(Opcode::DeleteById, 0x4E, "DeleteById", "DELETE_BY_ID", "L_delete_by_id", 5, &[opnd("dst", OperandKind::RegDst, 1), opnd("obj", OperandKind::RegSrc, 2), opnd("atom", OperandKind::AtomU16, 3)], F_THROW_GC),
    spec(Opcode::DeleteByVal, 0x4F, "DeleteByVal", "DELETE_BY_VAL", "L_delete_by_val", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("obj", OperandKind::RegSrc, 2), opnd("key", OperandKind::RegSrc, 3)], F_THROW_GC),
    // Closures, cells, calls (0x50..0x5E)
    spec(Opcode::NewClosure, 0x50, "NewClosure", "NEW_CLOSURE", "L_new_closure", 5, &[opnd("dst", OperandKind::RegDst, 1), opnd("fn_id", OperandKind::FuncU16, 2), opnd("nuv", OperandKind::U8, 4)], F_GC),
    spec(Opcode::SetClosureUpval, 0x51, "SetClosureUpval", "SET_CLOSURE_UPVAL", "L_set_closure_upval", 4, &[opnd("cl", OperandKind::RegClosure, 1), opnd("idx", OperandKind::U8, 2), opnd("val", OperandKind::RegSrc, 3)], F_GC),
    spec(Opcode::GetUpval, 0x52, "GetUpval", "GET_UPVAL", "L_get_upval", 3, &[opnd("dst", OperandKind::RegDst, 1), opnd("idx", OperandKind::UpvalU8, 2)], F_NONE),
    spec(Opcode::NewCell, 0x53, "NewCell", "NEW_CELL", "L_new_cell", 3, UNOP_OPS, F_GC),
    spec(Opcode::LoadCell, 0x54, "LoadCell", "LOAD_CELL", "L_load_cell", 3, &[opnd("dst", OperandKind::RegDst, 1), opnd("cell", OperandKind::RegCell, 2)], F_NONE),
    spec(Opcode::StoreCell, 0x55, "StoreCell", "STORE_CELL", "L_store_cell", 3, &[opnd("cell", OperandKind::RegCell, 1), opnd("val", OperandKind::RegSrc, 2)], F_GC),
    spec(Opcode::Call, 0x56, "Call", "CALL", "L_call", 4, CALL_WIN_OPS, F_FUEL_THROW_GC),
    spec(Opcode::Construct, 0x57, "Construct", "CONSTRUCT", "L_construct", 4, CALL_WIN_OPS, F_FUEL_THROW_GC),
    spec(Opcode::CallBuiltin, 0x58, "CallBuiltin", "CALL_BUILTIN", "L_call_builtin", 6, &[opnd("dst", OperandKind::RegDst, 1), opnd("bid", OperandKind::U16, 2), opnd("base", OperandKind::BuiltinBase, 4), opnd("argc", OperandKind::U8, 5)], F_FUEL_THROW_GC),
    spec(Opcode::NewClosure1, 0x59, "NewClosure1", "NEW_CLOSURE1", "L_new_closure1", 5, &[opnd("dst", OperandKind::RegDst, 1), opnd("fn_id", OperandKind::FuncU16, 2), opnd("uv", OperandKind::RegSrc, 4)], F_GC),
    spec(Opcode::Call0, 0x5A, "Call0", "CALL0", "L_call0", 3, &[opnd("dst", OperandKind::RegDst, 1), opnd("callee", OperandKind::RegSrc, 2)], F_FUEL_THROW_GC.call_width(0)),
    spec(Opcode::Call1, 0x5B, "Call1", "CALL1", "L_call1", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("callee", OperandKind::RegSrc, 2), opnd("a0", OperandKind::RegSrc, 3)], F_FUEL_THROW_GC.call_width(1)),
    spec(Opcode::Call2, 0x5C, "Call2", "CALL2", "L_call2", 5, &[opnd("dst", OperandKind::RegDst, 1), opnd("callee", OperandKind::RegSrc, 2), opnd("a0", OperandKind::RegSrc, 3), opnd("a1", OperandKind::RegSrc, 4)], F_FUEL_THROW_GC.call_width(2)),
    spec(Opcode::Call3, 0x5D, "Call3", "CALL3", "L_call3", 6, &[opnd("dst", OperandKind::RegDst, 1), opnd("callee", OperandKind::RegSrc, 2), opnd("a0", OperandKind::RegSrc, 3), opnd("a1", OperandKind::RegSrc, 4), opnd("a2", OperandKind::RegSrc, 5)], F_FUEL_THROW_GC.call_width(3)),
    spec(Opcode::CallProp0, 0x5E, "CallProp0", "CALL_PROP0", "L_call_prop0", 6, &[opnd("dst", OperandKind::RegDst, 1), opnd("obj", OperandKind::RegSrc, 2), opnd("atom", OperandKind::AtomU16, 3), opnd("ic", OperandKind::IcU8, 5)], F_FUEL_THROW_GC.call_width(0)),
    spec(Opcode::NewRestArray, 0x5F, "NewRestArray", "NEW_REST_ARRAY", "L_new_rest_array", 3, &[opnd("dst", OperandKind::RegDst, 1), opnd("start", OperandKind::U8, 2)], F_GC),
    // Exceptions & misc operators (0x60..0x62)
    spec(Opcode::Throw, 0x60, "Throw", "THROW", "L_throw_op", 2, &[opnd("val", OperandKind::RegSrc, 1)], F_TERM.may_throw()),
    spec(Opcode::InstanceOf, 0x61, "InstanceOf", "INSTANCE_OF", "L_instanceof_op", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("lhs", OperandKind::RegSrc, 2), opnd("rhs", OperandKind::RegSrc, 3)], F_THROW_GC),
    spec(Opcode::In, 0x62, "In", "IN", "L_in_op", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("key", OperandKind::RegSrc, 2), opnd("obj", OperandKind::RegSrc, 3)], F_THROW_GC),
    // Immediate bitwise shifts & 16-bit mask (0x25..0x27, 0x63)
    spec(Opcode::ShlI8, 0x25, "ShlI8", "SHL_I8", "L_shl_i8", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("src", OperandKind::RegSrc, 2), opnd("imm", OperandKind::U8, 3)], F_THROW_GC),
    spec(Opcode::ShrI8, 0x26, "ShrI8", "SHR_I8", "L_shr_i8", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("src", OperandKind::RegSrc, 2), opnd("imm", OperandKind::U8, 3)], F_THROW_GC),
    spec(Opcode::UShrI8, 0x27, "UShrI8", "USHR_I8", "L_ushr_i8", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("src", OperandKind::RegSrc, 2), opnd("imm", OperandKind::U8, 3)], F_THROW_GC),
    spec(Opcode::BitAndU16N, 0x63, "BitAndU16N", "BIT_AND_U16_N", "L_bit_and_u16_n", 5, &[opnd("dst", OperandKind::RegDst, 1), opnd("src", OperandKind::RegSrc, 2), opnd("imm", OperandKind::U16, 3)], F_THROW_GC),
    // Fused small-int strict-equality branches & 1/2-arg property calls (0x3A..0x3B, 0x64..0x65)
    spec(Opcode::JStrictEqI8, 0x3A, "JStrictEqI8", "JSTRICT_EQ_I8", "L_jstrict_eq_i8", 5, &[opnd("a", OperandKind::RegSrc, 1), opnd("imm", OperandKind::I8, 2), opnd("rel", OperandKind::Rel16, 3)], F_FUEL),
    spec(Opcode::JStrictNeqI8, 0x3B, "JStrictNeqI8", "JSTRICT_NEQ_I8", "L_jstrict_neq_i8", 5, &[opnd("a", OperandKind::RegSrc, 1), opnd("imm", OperandKind::I8, 2), opnd("rel", OperandKind::Rel16, 3)], F_FUEL),
    spec(Opcode::CallProp1, 0x64, "CallProp1", "CALL_PROP1", "L_call_prop1", 7, &[opnd("dst", OperandKind::RegDst, 1), opnd("obj", OperandKind::RegSrc, 2), opnd("a0", OperandKind::RegSrc, 3), opnd("atom", OperandKind::AtomU16, 4), opnd("ic", OperandKind::IcU8, 6)], F_FUEL_THROW_GC.call_width(1)),
    spec(Opcode::CallProp2, 0x65, "CallProp2", "CALL_PROP2", "L_call_prop2", 8, &[opnd("dst", OperandKind::RegDst, 1), opnd("obj", OperandKind::RegSrc, 2), opnd("a0", OperandKind::RegSrc, 3), opnd("a1", OperandKind::RegSrc, 4), opnd("atom", OperandKind::AtomU16, 5), opnd("ic", OperandKind::IcU8, 7)], F_FUEL_THROW_GC.call_width(2)),
    // Compact narrow & fused density opcodes (IBC v2, 0x70..=0xA2)
    spec(Opcode::LoadOne, 0x70, "LoadOne", "LOAD_ONE", "L_load_one", 2, DST_ONLY_OPS, F_NONE),
    spec(Opcode::LoadI16, 0x71, "LoadI16", "LOAD_I16", "L_load_i16", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("imm", OperandKind::I16, 2)], F_NONE),
    spec(Opcode::LoadStr8, 0x72, "LoadStr8", "LOAD_STR8", "L_load_str8", 3, &[opnd("dst", OperandKind::RegDst, 1), opnd("sid", OperandKind::StrU8, 2)], F_GC),
    spec(Opcode::LoadStr16, 0x73, "LoadStr16", "LOAD_STR16", "L_load_str16", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("sid", OperandKind::StrU16, 2)], F_GC),
    spec(Opcode::Jmp8, 0x74, "Jmp8", "JMP8", "L_jmp8", 2, &[opnd("rel", OperandKind::Rel8, 1)], F_TERM_FUEL),
    spec(Opcode::JTrue8, 0x75, "JTrue8", "JTRUE8", "L_jtrue8", 3, JCOND1_8_OPS, F_FUEL),
    spec(Opcode::JFalse8, 0x76, "JFalse8", "JFALSE8", "L_jfalse8", 3, JCOND1_8_OPS, F_FUEL),
    spec(Opcode::JLess8, 0x77, "JLess8", "JLESS8", "L_jless8", 4, JCOND2_8_OPS, F_FUEL_THROW_GC),
    spec(Opcode::JLessN8, 0x78, "JLessN8", "JLESS_N8", "L_jless8", 4, JCOND2_8_OPS, F_FUEL_THROW_GC),
    spec(Opcode::JLeN8, 0x79, "JLeN8", "JLE_N8", "L_jle_n8", 4, JCOND2_8_OPS, F_FUEL_THROW_GC),
    spec(Opcode::JStrictEq8, 0x7A, "JStrictEq8", "JSTRICT_EQ8", "L_jstrict_eq8", 4, JCOND2_8_OPS, F_FUEL),
    spec(Opcode::JStrictNeq8, 0x7B, "JStrictNeq8", "JSTRICT_NEQ8", "L_jstrict_neq8", 4, JCOND2_8_OPS, F_FUEL),
    spec(Opcode::IncAndJLessN8, 0x7C, "IncAndJLessN8", "INC_AND_JLESS_N8", "L_inc_and_jless_n8", 4, &[opnd("ra", OperandKind::RegInOut, 1), opnd("rb", OperandKind::RegSrc, 2), opnd("rel", OperandKind::Rel8, 3)], F_FUEL_THROW_GC),
    spec(Opcode::JStrictEqI8_8, 0x7D, "JStrictEqI8_8", "JSTRICT_EQ_I8_8", "L_jstrict_eq_i8_8", 4, &[opnd("a", OperandKind::RegSrc, 1), opnd("imm", OperandKind::I8, 2), opnd("rel", OperandKind::Rel8, 3)], F_FUEL),
    spec(Opcode::JStrictNeqI8_8, 0x7E, "JStrictNeqI8_8", "JSTRICT_NEQ_I8_8", "L_jstrict_neq_i8_8", 4, &[opnd("a", OperandKind::RegSrc, 1), opnd("imm", OperandKind::I8, 2), opnd("rel", OperandKind::Rel8, 3)], F_FUEL),
    spec(Opcode::GetById8, 0x7F, "GetById8", "GET_BY_ID8", "L_get_by_id8", 5, &[opnd("dst", OperandKind::RegDst, 1), opnd("obj", OperandKind::RegSrc, 2), opnd("atom", OperandKind::AtomU8, 3), opnd("ic", OperandKind::IcU8, 4)], F_THROW_GC),
    spec(Opcode::PutById8, 0x80, "PutById8", "PUT_BY_ID8", "L_put_by_id8", 5, &[opnd("obj", OperandKind::RegSrc, 1), opnd("val", OperandKind::RegSrc, 2), opnd("atom", OperandKind::AtomU8, 3), opnd("ic", OperandKind::IcU8, 4)], F_THROW_GC),
    spec(Opcode::GetGlobalById8, 0x81, "GetGlobalById8", "GET_GLOBAL_BY_ID8", "L_get_global_by_id8", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("atom", OperandKind::AtomU8, 2), opnd("ic", OperandKind::IcU8, 3)], F_THROW_GC),
    spec(Opcode::PutGlobalById8, 0x82, "PutGlobalById8", "PUT_GLOBAL_BY_ID8", "L_put_global_by_id8", 4, &[opnd("val", OperandKind::RegSrc, 1), opnd("atom", OperandKind::AtomU8, 2), opnd("ic", OperandKind::IcU8, 3)], F_THROW_GC),
    spec(Opcode::CallProp0_8, 0x83, "CallProp0_8", "CALL_PROP0_8", "L_call_prop0_8", 5, &[opnd("dst", OperandKind::RegDst, 1), opnd("obj", OperandKind::RegSrc, 2), opnd("atom", OperandKind::AtomU8, 3), opnd("ic", OperandKind::IcU8, 4)], F_FUEL_THROW_GC.call_width(0)),
    spec(Opcode::CallProp1_8, 0x84, "CallProp1_8", "CALL_PROP1_8", "L_call_prop1_8", 6, &[opnd("dst", OperandKind::RegDst, 1), opnd("obj", OperandKind::RegSrc, 2), opnd("a0", OperandKind::RegSrc, 3), opnd("atom", OperandKind::AtomU8, 4), opnd("ic", OperandKind::IcU8, 5)], F_FUEL_THROW_GC.call_width(1)),
    spec(Opcode::CallProp2_8, 0x85, "CallProp2_8", "CALL_PROP2_8", "L_call_prop2_8", 7, &[opnd("dst", OperandKind::RegDst, 1), opnd("obj", OperandKind::RegSrc, 2), opnd("a0", OperandKind::RegSrc, 3), opnd("a1", OperandKind::RegSrc, 4), opnd("atom", OperandKind::AtomU8, 5), opnd("ic", OperandKind::IcU8, 6)], F_FUEL_THROW_GC.call_width(2)),
    spec(Opcode::NewObjectWithBuffer8, 0x86, "NewObjectWithBuffer8", "NEW_OBJECT_WITH_BUFFER8", "L_new_object_buf8", 3, &[opnd("dst", OperandKind::RegDst, 1), opnd("tid", OperandKind::ObjTmplU8, 2)], F_GC),
    spec(Opcode::NewArrayWithBuffer8, 0x87, "NewArrayWithBuffer8", "NEW_ARRAY_WITH_BUFFER8", "L_new_array_buf8", 3, &[opnd("dst", OperandKind::RegDst, 1), opnd("tid", OperandKind::ArrTmplU8, 2)], F_GC),
    spec(Opcode::NewArray8, 0x88, "NewArray8", "NEW_ARRAY8", "L_new_array8", 3, &[opnd("dst", OperandKind::RegDst, 1), opnd("cap", OperandKind::U8, 2)], F_GC),
    spec(Opcode::NewClosure0, 0x89, "NewClosure0", "NEW_CLOSURE0", "L_new_closure0", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("fn_id", OperandKind::FuncU16, 2)], F_GC),
    spec(Opcode::NewClosure0_8, 0x8A, "NewClosure0_8", "NEW_CLOSURE0_8", "L_new_closure0_8", 3, &[opnd("dst", OperandKind::RegDst, 1), opnd("fn_id", OperandKind::FuncU8, 2)], F_GC),
    spec(Opcode::NewClosure8, 0x8B, "NewClosure8", "NEW_CLOSURE8", "L_new_closure8", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("fn_id", OperandKind::FuncU8, 2), opnd("nuv", OperandKind::U8, 3)], F_GC),
    spec(Opcode::NewClosure1_8, 0x8C, "NewClosure1_8", "NEW_CLOSURE1_8", "L_new_closure1_8", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("fn_id", OperandKind::FuncU8, 2), opnd("uv", OperandKind::RegSrc, 3)], F_GC),
    spec(Opcode::GetUpvals, 0x8D, "GetUpvals", "GET_UPVALS", "L_get_upvals", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("start", OperandKind::UpvalU8, 2), opnd("count", OperandKind::U8, 3)], F_NONE),
    spec(Opcode::JTypeOf, 0x8E, "JTypeOf", "JTYPEOF", "L_jtypeof", 5, &[opnd("src", OperandKind::RegSrc, 1), opnd("tag", OperandKind::U8, 2), opnd("rel", OperandKind::Rel16, 3)], F_FUEL),
    spec(Opcode::JTypeOf8, 0x8F, "JTypeOf8", "JTYPEOF8", "L_jtypeof8", 4, &[opnd("src", OperandKind::RegSrc, 1), opnd("tag", OperandKind::U8, 2), opnd("rel", OperandKind::Rel8, 3)], F_FUEL),
    spec(Opcode::ThrowError, 0x90, "ThrowError", "THROW_ERROR", "L_throw_error", 4, &[opnd("kind", OperandKind::U8, 1), opnd("msg", OperandKind::StrU16, 2)], F_TERM.may_throw().may_gc()),
    spec(Opcode::ThrowError8, 0x91, "ThrowError8", "THROW_ERROR8", "L_throw_error8", 3, &[opnd("kind", OperandKind::U8, 1), opnd("msg", OperandKind::StrU8, 2)], F_TERM.may_throw().may_gc()),
    spec(Opcode::IterOpen, 0x92, "IterOpen", "ITER_OPEN", "L_iter_open", 3, &[opnd("dst", OperandKind::RegDst, 1), opnd("src", OperandKind::RegSrc, 2)], F_THROW_GC),
    spec(Opcode::IterNext, 0x93, "IterNext", "ITER_NEXT", "L_iter_next", 6, &[opnd("dst", OperandKind::RegDst, 1), opnd("iter", OperandKind::RegSrc, 2), opnd("next", OperandKind::RegSrc, 3), opnd("rel", OperandKind::Rel16, 4)], F_FUEL_THROW_GC),
    spec(Opcode::IterNext8, 0x94, "IterNext8", "ITER_NEXT8", "L_iter_next8", 5, &[opnd("dst", OperandKind::RegDst, 1), opnd("iter", OperandKind::RegSrc, 2), opnd("next", OperandKind::RegSrc, 3), opnd("rel", OperandKind::Rel8, 4)], F_FUEL_THROW_GC),
    spec(Opcode::IterClose, 0x95, "IterClose", "ITER_CLOSE", "L_iter_close", 3, &[opnd("iter", OperandKind::RegSrc, 1), opnd("flags", OperandKind::U8, 2)], F_THROW_GC),
    spec(Opcode::RequireObject, 0x96, "RequireObject", "REQUIRE_OBJECT", "L_require_object", 2, &[opnd("src", OperandKind::RegSrc, 1)], F_THROW_GC),
    spec(Opcode::GetByIdx, 0x97, "GetByIdx", "GET_BY_IDX", "L_get_by_idx", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("obj", OperandKind::RegSrc, 2), opnd("idx", OperandKind::U8, 3)], F_THROW_GC),
    spec(Opcode::GetByIdx16, 0x98, "GetByIdx16", "GET_BY_IDX16", "L_get_by_idx16", 5, &[opnd("dst", OperandKind::RegDst, 1), opnd("obj", OperandKind::RegSrc, 2), opnd("idx", OperandKind::U16, 3)], F_THROW_GC),
    spec(Opcode::PutByIdx, 0x99, "PutByIdx", "PUT_BY_IDX", "L_put_by_idx", 4, &[opnd("obj", OperandKind::RegSrc, 1), opnd("val", OperandKind::RegSrc, 2), opnd("idx", OperandKind::U8, 3)], F_THROW_GC),
    spec(Opcode::PutByIdx16, 0x9A, "PutByIdx16", "PUT_BY_IDX16", "L_put_by_idx16", 5, &[opnd("obj", OperandKind::RegSrc, 1), opnd("val", OperandKind::RegSrc, 2), opnd("idx", OperandKind::U16, 3)], F_THROW_GC),
    spec(Opcode::JNullish, 0x9B, "JNullish", "JNULLISH", "L_jnullish", 4, JCOND1_OPS, F_FUEL),
    spec(Opcode::JNullish8, 0x9C, "JNullish8", "JNULLISH8", "L_jnullish8", 3, JCOND1_8_OPS, F_FUEL),
    spec(Opcode::JNotNullish, 0x9D, "JNotNullish", "JNOT_NULLISH", "L_jnot_nullish", 4, JCOND1_OPS, F_FUEL),
    spec(Opcode::JNotNullish8, 0x9E, "JNotNullish8", "JNOT_NULLISH8", "L_jnot_nullish8", 3, JCOND1_8_OPS, F_FUEL),
    spec(Opcode::CallThis0, 0x9F, "CallThis0", "CALL_THIS0", "L_call_this0", 4, &[opnd("dst", OperandKind::RegDst, 1), opnd("callee", OperandKind::RegSrc, 2), opnd("this_r", OperandKind::RegSrc, 3)], F_FUEL_THROW_GC.call_width(0)),
    spec(Opcode::CallThis1, 0xA0, "CallThis1", "CALL_THIS1", "L_call_this1", 5, &[opnd("dst", OperandKind::RegDst, 1), opnd("callee", OperandKind::RegSrc, 2), opnd("this_r", OperandKind::RegSrc, 3), opnd("a0", OperandKind::RegSrc, 4)], F_FUEL_THROW_GC.call_width(1)),
    spec(Opcode::CallThis2, 0xA1, "CallThis2", "CALL_THIS2", "L_call_this2", 6, &[opnd("dst", OperandKind::RegDst, 1), opnd("callee", OperandKind::RegSrc, 2), opnd("this_r", OperandKind::RegSrc, 3), opnd("a0", OperandKind::RegSrc, 4), opnd("a1", OperandKind::RegSrc, 5)], F_FUEL_THROW_GC.call_width(2)),
    spec(Opcode::DefineOwn, 0xA2, "DefineOwn", "DEFINE_OWN", "L_define_own", 5, &[opnd("obj", OperandKind::RegSrc, 1), opnd("key", OperandKind::RegSrc, 2), opnd("val", OperandKind::RegSrc, 3), opnd("flags", OperandKind::U8, 4)], F_THROW_GC),
];

/// `JTypeOf` tags: the `typeof` result index (matching VM `typeof_strs` order)...
pub const TYPEOF_TAG_UNDEFINED: u8 = 0;
pub const TYPEOF_TAG_OBJECT: u8 = 1;
pub const TYPEOF_TAG_BOOLEAN: u8 = 2;
pub const TYPEOF_TAG_NUMBER: u8 = 3;
pub const TYPEOF_TAG_STRING: u8 = 4;
pub const TYPEOF_TAG_SYMBOL: u8 = 5;
pub const TYPEOF_TAG_BIGINT: u8 = 6;
pub const TYPEOF_TAG_FUNCTION: u8 = 7;
/// ...or "is an Object" (`typeof` is `"object"` and not `null`, or `"function"`).
pub const TYPEOF_TAG_IS_OBJECT: u8 = 8;
/// Bit set on a `JTypeOf` tag to jump when the test fails instead.
pub const TYPEOF_TAG_NEGATE: u8 = 0x80;

/// `ThrowError` kinds: the intrinsic constructor used.
pub const ERROR_KIND_ERROR: u8 = 0;
pub const ERROR_KIND_TYPE: u8 = 1;
pub const ERROR_KIND_RANGE: u8 = 2;
pub const ERROR_KIND_REFERENCE: u8 = 3;
pub const ERROR_KIND_SYNTAX: u8 = 4;
pub const ERROR_KIND_COUNT: u8 = 5;

/// `DefineOwn` flags: descriptor kind (`value`, `get`, `set`) in the low two bits.
pub const DEFINE_KIND_MASK: u8 = 0x03;
pub const DEFINE_KIND_VALUE: u8 = 0;
pub const DEFINE_KIND_GET: u8 = 1;
pub const DEFINE_KIND_SET: u8 = 2;
/// `enumerable: true` (otherwise `false`).
pub const DEFINE_ENUMERABLE: u8 = 0x04;
/// The descriptor carries `writable`, whose value is [`DEFINE_WRITABLE`].
pub const DEFINE_HAS_WRITABLE: u8 = 0x08;
pub const DEFINE_WRITABLE: u8 = 0x10;
/// `configurable: false` (default when unset is `configurable: true`).
pub const DEFINE_NON_CONFIGURABLE: u8 = 0x20;
/// Valid `DefineOwn` flags are below this bound and never use kind 3.
pub const DEFINE_FLAGS_END: u8 = 0x40;

/// Map a `typeof` result string to its `JTypeOf` tag.
pub fn typeof_tag(name: &str) -> Option<u8> {
    Some(match name {
        "undefined" => TYPEOF_TAG_UNDEFINED,
        "object" => TYPEOF_TAG_OBJECT,
        "boolean" => TYPEOF_TAG_BOOLEAN,
        "number" => TYPEOF_TAG_NUMBER,
        "string" => TYPEOF_TAG_STRING,
        "symbol" => TYPEOF_TAG_SYMBOL,
        "bigint" => TYPEOF_TAG_BIGINT,
        "function" => TYPEOF_TAG_FUNCTION,
        _ => return None,
    })
}

/// Map an intrinsic error constructor name to its `ThrowError` kind.
pub fn error_kind(name: &str) -> Option<u8> {
    Some(match name {
        "Error" => ERROR_KIND_ERROR,
        "TypeError" => ERROR_KIND_TYPE,
        "RangeError" => ERROR_KIND_RANGE,
        "ReferenceError" => ERROR_KIND_REFERENCE,
        "SyntaxError" => ERROR_KIND_SYNTAX,
        _ => return None,
    })
}

/// Exhaustive index mapping guaranteeing at compile time that every `Opcode`
/// enum variant is registered in `OPCODE_SPECS`.
const fn opcode_spec_index(op: Opcode) -> usize {
    match op {
        Opcode::Ret => 0,
        Opcode::RetUndef => 1,
        Opcode::Mov => 2,
        Opcode::LoadUndef => 3,
        Opcode::LoadNull => 4,
        Opcode::LoadTrue => 5,
        Opcode::LoadFalse => 6,
        Opcode::LoadZero => 7,
        Opcode::LoadI8 => 8,
        Opcode::LoadI32 => 9,
        Opcode::LoadConstF64 => 10,
        Opcode::LoadStr => 11,
        Opcode::LoadGlobal => 12,
        Opcode::LoadThis => 13,
        Opcode::Add => 14,
        Opcode::AddN => 15,
        Opcode::Sub => 16,
        Opcode::SubN => 17,
        Opcode::Mul => 18,
        Opcode::MulN => 19,
        Opcode::Div => 20,
        Opcode::DivN => 21,
        Opcode::Mod => 22,
        Opcode::Neg => 23,
        Opcode::BitAnd => 24,
        Opcode::BitOr => 25,
        Opcode::BitXor => 26,
        Opcode::BitNot => 27,
        Opcode::Shl => 28,
        Opcode::Shr => 29,
        Opcode::UShr => 30,
        Opcode::Not => 31,
        Opcode::TypeOf => 32,
        Opcode::AddI8N => 33,
        Opcode::BitAndI8N => 34,
        Opcode::Eq => 35,
        Opcode::Neq => 36,
        Opcode::StrictEq => 37,
        Opcode::StrictNeq => 38,
        Opcode::Lt => 39,
        Opcode::Le => 40,
        Opcode::Gt => 41,
        Opcode::Ge => 42,
        Opcode::Jmp => 43,
        Opcode::Jmp32 => 44,
        Opcode::JTrue => 45,
        Opcode::JFalse => 46,
        Opcode::JLess => 47,
        Opcode::JLessN => 48,
        Opcode::JLeN => 49,
        Opcode::JStrictEq => 50,
        Opcode::JStrictNeq => 51,
        Opcode::IncAndJLessN => 52,
        Opcode::NewObject => 53,
        Opcode::NewObjectWithBuffer => 54,
        Opcode::GetById => 55,
        Opcode::PutById => 56,
        Opcode::GetGlobalById => 57,
        Opcode::PutGlobalById => 58,
        Opcode::GetByVal => 59,
        Opcode::PutByVal => 60,
        Opcode::NewArray => 61,
        Opcode::NewArrayWithBuffer => 62,
        Opcode::ArrayPush => 63,
        Opcode::GetLength => 64,
        Opcode::PutOwnBySlot => 65,
        Opcode::NewObjectWithProto => 66,
        Opcode::DeleteById => 67,
        Opcode::DeleteByVal => 68,
        Opcode::NewClosure => 69,
        Opcode::SetClosureUpval => 70,
        Opcode::GetUpval => 71,
        Opcode::NewCell => 72,
        Opcode::LoadCell => 73,
        Opcode::StoreCell => 74,
        Opcode::Call => 75,
        Opcode::Construct => 76,
        Opcode::CallBuiltin => 77,
        Opcode::NewClosure1 => 78,
        Opcode::Call0 => 79,
        Opcode::Call1 => 80,
        Opcode::Call2 => 81,
        Opcode::Call3 => 82,
        Opcode::CallProp0 => 83,
        Opcode::NewRestArray => 84,
        Opcode::Throw => 85,
        Opcode::InstanceOf => 86,
        Opcode::In => 87,
        Opcode::ShlI8 => 88,
        Opcode::ShrI8 => 89,
        Opcode::UShrI8 => 90,
        Opcode::BitAndU16N => 91,
        Opcode::JStrictEqI8 => 92,
        Opcode::JStrictNeqI8 => 93,
        Opcode::CallProp1 => 94,
        Opcode::CallProp2 => 95,
        Opcode::LoadOne => 96,
        Opcode::LoadI16 => 97,
        Opcode::LoadStr8 => 98,
        Opcode::LoadStr16 => 99,
        Opcode::Jmp8 => 100,
        Opcode::JTrue8 => 101,
        Opcode::JFalse8 => 102,
        Opcode::JLess8 => 103,
        Opcode::JLessN8 => 104,
        Opcode::JLeN8 => 105,
        Opcode::JStrictEq8 => 106,
        Opcode::JStrictNeq8 => 107,
        Opcode::IncAndJLessN8 => 108,
        Opcode::JStrictEqI8_8 => 109,
        Opcode::JStrictNeqI8_8 => 110,
        Opcode::GetById8 => 111,
        Opcode::PutById8 => 112,
        Opcode::GetGlobalById8 => 113,
        Opcode::PutGlobalById8 => 114,
        Opcode::CallProp0_8 => 115,
        Opcode::CallProp1_8 => 116,
        Opcode::CallProp2_8 => 117,
        Opcode::NewObjectWithBuffer8 => 118,
        Opcode::NewArrayWithBuffer8 => 119,
        Opcode::NewArray8 => 120,
        Opcode::NewClosure0 => 121,
        Opcode::NewClosure0_8 => 122,
        Opcode::NewClosure8 => 123,
        Opcode::NewClosure1_8 => 124,
        Opcode::GetUpvals => 125,
        Opcode::JTypeOf => 126,
        Opcode::JTypeOf8 => 127,
        Opcode::ThrowError => 128,
        Opcode::ThrowError8 => 129,
        Opcode::IterOpen => 130,
        Opcode::IterNext => 131,
        Opcode::IterNext8 => 132,
        Opcode::IterClose => 133,
        Opcode::RequireObject => 134,
        Opcode::GetByIdx => 135,
        Opcode::GetByIdx16 => 136,
        Opcode::PutByIdx => 137,
        Opcode::PutByIdx16 => 138,
        Opcode::JNullish => 139,
        Opcode::JNullish8 => 140,
        Opcode::JNotNullish => 141,
        Opcode::JNotNullish8 => 142,
        Opcode::CallThis0 => 143,
        Opcode::CallThis1 => 144,
        Opcode::CallThis2 => 145,
        Opcode::DefineOwn => 146,
    }
}

const fn build_by_byte() -> [Option<&'static OpcodeSpec>; 256] {
    let mut table: [Option<&'static OpcodeSpec>; 256] = [None; 256];
    let mut i = 0;
    while i < OPCODE_SPECS.len() {
        let s = &OPCODE_SPECS[i];
        assert!(s.byte == s.op as u8, "OpcodeSpec byte != Opcode discriminant");
        assert!(opcode_spec_index(s.op) == i, "OpcodeSpec index mismatch");
        assert!(table[s.byte as usize].is_none(), "Duplicate opcode byte");
        let mut off = 1u8;
        let mut j = 0;
        while j < s.operands.len() {
            let o = &s.operands[j];
            assert!(o.byte_offset == off, "Operand byte_offset not contiguous");
            off += o.kind.byte_width();
            j += 1;
        }
        assert!(off == s.byte_len, "OpcodeSpec byte_len != 1 + sum(operand widths)");
        table[s.byte as usize] = Some(s);
        i += 1;
    }
    assert!(OPCODE_SPECS.len() == 147, "Update OPCODE_SPECS count when adding/removing opcodes");
    table
}

const BY_BYTE: [Option<&'static OpcodeSpec>; 256] = build_by_byte();

/// Precomputed register-operand byte offsets (reads and optional write) for O(1) liveness.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
struct RegOffsets {
    reads: [usize; 4],
    read_len: usize,
    write: Option<usize>,
}

const fn build_reg_offsets() -> [RegOffsets; 256] {
    let empty = RegOffsets { reads: [0; 4], read_len: 0, write: None };
    let mut table = [empty; 256];
    let mut i = 0;
    while i < OPCODE_SPECS.len() {
        let s = &OPCODE_SPECS[i];
        let mut reads = [0usize; 4];
        let mut read_len = 0usize;
        let mut write = None;
        let mut j = 0;
        while j < s.operands.len() {
            let o = &s.operands[j];
            let pos = o.byte_offset as usize;
            if o.kind.is_reg_read() {
                assert!(read_len < 4, "More than 4 read registers in opcode");
                reads[read_len] = pos;
                read_len += 1;
            }
            if o.kind.is_reg_write() {
                assert!(write.is_none(), "More than 1 write register in opcode");
                write = Some(pos);
            }
            j += 1;
        }
        table[s.byte as usize] = RegOffsets { reads, read_len, write };
        i += 1;
    }
    table
}

static REG_OFFSETS: [RegOffsets; 256] = build_reg_offsets();

/// Look up an `OpcodeSpec` by its wire opcode byte.
#[inline]
pub const fn spec_for_byte(b: u8) -> Option<&'static OpcodeSpec> {
    BY_BYTE[b as usize]
}

/// Look up the `OpcodeSpec` for a known `Opcode` in O(1).
#[inline]
pub const fn spec_for_op(op: Opcode) -> &'static OpcodeSpec {
    &OPCODE_SPECS[opcode_spec_index(op)]
}

/// Return `(read_byte_offsets, write_byte_offset)` for register operands of `op`,
/// derived directly from `OPCODE_SPECS`.
///
/// Note: for `Call`/`Construct` and `CallBuiltin`, the caller still accounts for the
/// contiguous register window (`base..base+2+argc` or `base..base+argc`).
#[inline]
pub fn reg_offsets(op: Opcode) -> (&'static [usize], Option<usize>) {
    let entry = &REG_OFFSETS[op as usize];
    (&entry.reads[..entry.read_len], entry.write)
}
