//! Two-stage `.ibc` bytecode verifier:
//!   1. `verify_module_header` — O(1) eager file-structure & table bounds check at load.
//!   2. `verify_function` — lazy per-function instruction stream check on first call.
//!
//! @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — two-stage verifier
//! @ref LLP 0002#1-core-principle-verify-what-justifies-unsafe-and-security-not-the-entire-js-library — Target 2 verifier soundness

use crate::format::{
    EXC_SIZE, FUNC_META_SIZE, HEADER_SIZE, IBC_MAGIC, IBC_VERSION, IbcHeader, ModuleView, rd_u16,
    rd_u32,
};
use crate::opcode::Opcode;

#[derive(Debug, Clone, Eq, PartialEq)]
pub struct VerifyError {
    pub kind: &'static str,
    pub detail: String,
}

impl VerifyError {
    fn new(kind: &'static str, detail: impl Into<String>) -> Self {
        Self {
            kind,
            detail: detail.into(),
        }
    }
}

impl core::fmt::Display for VerifyError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "ibc verify ({}): {}", self.kind, self.detail)
    }
}

impl std::error::Error for VerifyError {}

/// Stage 1: O(1) eager header and section bounds verification at module load.
pub fn verify_module_header(bytes: &[u8]) -> Result<ModuleView<'_>, VerifyError> {
    if bytes.len() < HEADER_SIZE {
        return Err(VerifyError::new("header.truncated", "artifact smaller than header"));
    }
    let magic: [u8; 4] = bytes[0..4].try_into().unwrap();
    if magic != IBC_MAGIC {
        return Err(VerifyError::new("header.magic", "invalid IBC magic"));
    }
    let version = rd_u16(bytes, 4);
    if version != IBC_VERSION {
        return Err(VerifyError::new(
            "header.version",
            format!("unsupported IBC version {version}"),
        ));
    }
    let header = IbcHeader {
        magic,
        version,
        flags: rd_u16(bytes, 6),
        num_functions: rd_u32(bytes, 8),
        entry_func: rd_u32(bytes, 12),
        strings_off: rd_u32(bytes, 16),
        num_strings: rd_u32(bytes, 20),
        consts_off: rd_u32(bytes, 24),
        num_consts: rd_u32(bytes, 28),
        obj_tmpls_off: rd_u32(bytes, 32),
        num_obj_tmpls: rd_u32(bytes, 36),
        arr_tmpls_off: rd_u32(bytes, 40),
        num_arr_tmpls: rd_u32(bytes, 44),
        funcs_off: rd_u32(bytes, 48),
        code_off: rd_u32(bytes, 52),
        code_len: rd_u32(bytes, 56),
        exc_off: rd_u32(bytes, 60),
        num_exc: rd_u32(bytes, 64),
    };

    if header.num_functions == 0 || header.entry_func >= header.num_functions {
        return Err(VerifyError::new("header.entry", "entry_func out of bounds"));
    }
    check_range(bytes.len(), header.strings_off, header.num_strings, 16, "strings")?;
    check_range(bytes.len(), header.consts_off, header.num_consts, 8, "consts")?;
    check_range(bytes.len(), header.obj_tmpls_off, header.num_obj_tmpls, 4, "obj_tmpls")?;
    check_range(bytes.len(), header.arr_tmpls_off, header.num_arr_tmpls, 4, "arr_tmpls")?;
    check_range(bytes.len(), header.funcs_off, header.num_functions, FUNC_META_SIZE, "funcs")?;
    check_range(bytes.len(), header.code_off, header.code_len, 1, "code")?;
    check_range(bytes.len(), header.exc_off, header.num_exc, EXC_SIZE, "exc")?;

    Ok(ModuleView { bytes, header })
}

fn check_range(
    total: usize,
    off: u32,
    count: u32,
    stride: usize,
    name: &'static str,
) -> Result<(), VerifyError> {
    let span = (count as usize)
        .checked_mul(stride)
        .ok_or_else(|| VerifyError::new("header.overflow", format!("{name} size overflow")))?;
    let end = (off as usize)
        .checked_add(span)
        .ok_or_else(|| VerifyError::new("header.overflow", format!("{name} end overflow")))?;
    if end > total {
        return Err(VerifyError::new(
            "header.bounds",
            format!("{name} table exceeds file length"),
        ));
    }
    Ok(())
}

/// Stage 2: Lazy per-function instruction verification called on first invocation of `func_id`.
///
/// Guarantees:
/// - Every opcode is valid and ends inside `code`.
/// - Every register index is `< num_regs` (and call argument windows stay in bounds).
/// - Every jump target lands on a valid instruction boundary inside `code`.
/// - Every string/const/template/function/IC/upvalue index is in bounds.
/// - The last instruction terminates control flow (`Ret`, `RetUndef`, `Throw`, `Jmp`, `Jmp32`).
pub fn verify_function(module: &ModuleView<'_>, func_id: u32) -> Result<(), VerifyError> {
    let meta = module
        .function_meta(func_id)
        .ok_or_else(|| VerifyError::new("func.id", format!("bad function id {func_id}")))?;
    if meta.num_regs == 0 || meta.num_regs > 256 {
        return Err(VerifyError::new("func.regs", "num_regs must be in 1..=256"));
    }
    if meta.num_params > meta.num_regs {
        return Err(VerifyError::new("func.params", "num_params exceeds num_regs"));
    }
    let code = module
        .function_code(&meta)
        .ok_or_else(|| VerifyError::new("func.code", "code range out of bounds"))?;
    if code.is_empty() {
        return Err(VerifyError::new("func.empty", "empty function code"));
    }

    // Pass 1: record valid instruction boundaries and verify operands.
    let mut is_boundary = vec![false; code.len()];
    let mut jumps: Vec<(usize, isize)> = Vec::new();
    let mut pc = 0usize;
    let mut last_op = Opcode::RetUndef;
    let nr = meta.num_regs as usize;

    let chk_reg = |r: u8, pc: usize| -> Result<(), VerifyError> {
        if (r as usize) >= nr {
            Err(VerifyError::new(
                "inst.reg",
                format!("fn {func_id} pc {pc}: reg r{r} >= num_regs {nr}"),
            ))
        } else {
            Ok(())
        }
    };

    while pc < code.len() {
        is_boundary[pc] = true;
        let op = Opcode::from_u8(code[pc]).ok_or_else(|| {
            VerifyError::new(
                "inst.opcode",
                format!("fn {func_id} pc {pc}: unknown opcode 0x{:02x}", code[pc]),
            )
        })?;
        let len = op.byte_len();
        if pc + len > code.len() {
            return Err(VerifyError::new(
                "inst.truncated",
                format!("fn {func_id} pc {pc}: {op:?} truncated"),
            ));
        }
        let ins = &code[pc..pc + len];
        match op {
            Opcode::RetUndef => {}
            Opcode::Ret
            | Opcode::LoadUndef
            | Opcode::LoadNull
            | Opcode::LoadTrue
            | Opcode::LoadFalse
            | Opcode::LoadZero
            | Opcode::LoadGlobal
            | Opcode::LoadThis
            | Opcode::Throw => chk_reg(ins[1], pc)?,

            Opcode::Mov
            | Opcode::Neg
            | Opcode::BitNot
            | Opcode::Not
            | Opcode::TypeOf
            | Opcode::ArrayPush
            | Opcode::GetLength
            | Opcode::NewCell
            | Opcode::LoadCell
            | Opcode::StoreCell => {
                chk_reg(ins[1], pc)?;
                chk_reg(ins[2], pc)?;
            }
            Opcode::LoadI8 | Opcode::NewObject => chk_reg(ins[1], pc)?,
            Opcode::LoadI32 => chk_reg(ins[1], pc)?,
            Opcode::LoadConstF64 => {
                chk_reg(ins[1], pc)?;
                let idx = rd_u16(ins, 2) as u32;
                if idx >= module.header.num_consts {
                    return Err(VerifyError::new("inst.const", "f64 const out of bounds"));
                }
            }
            Opcode::LoadStr => {
                chk_reg(ins[1], pc)?;
                let id = rd_u32(ins, 2);
                if id >= module.header.num_strings {
                    return Err(VerifyError::new("inst.str", "string id out of bounds"));
                }
            }
            Opcode::Add
            | Opcode::AddN
            | Opcode::Sub
            | Opcode::SubN
            | Opcode::Mul
            | Opcode::MulN
            | Opcode::Div
            | Opcode::DivN
            | Opcode::Mod
            | Opcode::BitAnd
            | Opcode::BitOr
            | Opcode::BitXor
            | Opcode::Shl
            | Opcode::Shr
            | Opcode::UShr
            | Opcode::Eq
            | Opcode::Neq
            | Opcode::StrictEq
            | Opcode::StrictNeq
            | Opcode::Lt
            | Opcode::Le
            | Opcode::Gt
            | Opcode::Ge
            | Opcode::GetByVal
            | Opcode::PutByVal
            | Opcode::DeleteByVal
            | Opcode::InstanceOf
            | Opcode::In => {
                chk_reg(ins[1], pc)?;
                chk_reg(ins[2], pc)?;
                chk_reg(ins[3], pc)?;
            }
            Opcode::AddI8N | Opcode::BitAndI8N => {
                chk_reg(ins[1], pc)?;
                chk_reg(ins[2], pc)?;
            }
            Opcode::Jmp => {
                let rel = i16::from_le_bytes([ins[1], ins[2]]) as isize;
                jumps.push((pc, rel));
            }
            Opcode::Jmp32 => {
                let rel = i32::from_le_bytes([ins[1], ins[2], ins[3], ins[4]]) as isize;
                jumps.push((pc, rel));
            }
            Opcode::JTrue | Opcode::JFalse => {
                chk_reg(ins[1], pc)?;
                let rel = i16::from_le_bytes([ins[2], ins[3]]) as isize;
                jumps.push((pc, rel));
            }
            Opcode::JLess
            | Opcode::JLessN
            | Opcode::JLeN
            | Opcode::JStrictEq
            | Opcode::JStrictNeq
            | Opcode::IncAndJLessN => {
                chk_reg(ins[1], pc)?;
                chk_reg(ins[2], pc)?;
                let rel = i16::from_le_bytes([ins[3], ins[4]]) as isize;
                jumps.push((pc, rel));
            }
            Opcode::NewObjectWithBuffer => {
                chk_reg(ins[1], pc)?;
                if (rd_u16(ins, 2) as u32) >= module.header.num_obj_tmpls {
                    return Err(VerifyError::new("inst.obj_tmpl", "obj template out of bounds"));
                }
            }
            Opcode::NewArray => chk_reg(ins[1], pc)?,
            Opcode::NewArrayWithBuffer => {
                chk_reg(ins[1], pc)?;
                if (rd_u16(ins, 2) as u32) >= module.header.num_arr_tmpls {
                    return Err(VerifyError::new("inst.arr_tmpl", "arr template out of bounds"));
                }
            }
            Opcode::GetById | Opcode::PutById => {
                chk_reg(ins[1], pc)?;
                chk_reg(ins[2], pc)?;
                if (rd_u16(ins, 3) as u32) >= module.header.num_strings {
                    return Err(VerifyError::new("inst.atom", "property atom out of bounds"));
                }
                if (ins[5] as u16) >= meta.num_ics {
                    return Err(VerifyError::new("inst.ic", "IC slot out of bounds"));
                }
            }
            Opcode::GetGlobalById | Opcode::PutGlobalById => {
                chk_reg(ins[1], pc)?;
                if (rd_u16(ins, 2) as u32) >= module.header.num_strings {
                    return Err(VerifyError::new("inst.atom", "global atom out of bounds"));
                }
                if (ins[4] as u16) >= meta.num_ics {
                    return Err(VerifyError::new("inst.ic", "global IC slot out of bounds"));
                }
            }
            Opcode::PutOwnBySlot => {
                chk_reg(ins[1], pc)?;
                chk_reg(ins[3], pc)?;
            }
            Opcode::NewObjectWithProto => {
                chk_reg(ins[1], pc)?;
                chk_reg(ins[2], pc)?;
            }
            Opcode::DeleteById => {
                chk_reg(ins[1], pc)?;
                chk_reg(ins[2], pc)?;
                if (rd_u16(ins, 3) as u32) >= module.header.num_strings {
                    return Err(VerifyError::new("inst.atom", "delete atom out of bounds"));
                }
            }
            Opcode::NewClosure => {
                chk_reg(ins[1], pc)?;
                let target_fn = rd_u16(ins, 2) as u32;
                if target_fn >= module.header.num_functions {
                    return Err(VerifyError::new("inst.fn", "closure function id out of bounds"));
                }
            }
            Opcode::NewClosure1 => {
                chk_reg(ins[1], pc)?;
                chk_reg(ins[4], pc)?;
                let target_fn = rd_u16(ins, 2) as u32;
                let target_meta = module.function_meta(target_fn).ok_or_else(|| {
                    VerifyError::new("inst.fn", "closure function id out of bounds")
                })?;
                if target_meta.num_upvalues > 1 {
                    return Err(VerifyError::new(
                        "inst.upval",
                        "NewClosure1 target requires more than 1 upvalue",
                    ));
                }
            }
            Opcode::SetClosureUpval => {
                chk_reg(ins[1], pc)?;
                chk_reg(ins[3], pc)?;
            }
            Opcode::GetUpval => {
                chk_reg(ins[1], pc)?;
                if (ins[2] as u16) >= meta.num_upvalues {
                    return Err(VerifyError::new("inst.upval", "upvalue index out of bounds"));
                }
            }
            Opcode::Call | Opcode::Construct => {
                chk_reg(ins[1], pc)?;
                let base = ins[2] as usize;
                let argc = ins[3] as usize;
                // Call window uses base (callee), base+1 (this), base+2..base+2+argc (args)
                if base + 2 + argc > nr {
                    return Err(VerifyError::new(
                        "inst.call_window",
                        format!("fn {func_id} pc {pc}: call window overflows num_regs {nr}"),
                    ));
                }
            }
            Opcode::Call0 => {
                chk_reg(ins[1], pc)?;
                chk_reg(ins[2], pc)?;
            }
            Opcode::Call1 => {
                chk_reg(ins[1], pc)?;
                chk_reg(ins[2], pc)?;
                chk_reg(ins[3], pc)?;
            }
            Opcode::Call2 => {
                chk_reg(ins[1], pc)?;
                chk_reg(ins[2], pc)?;
                chk_reg(ins[3], pc)?;
                chk_reg(ins[4], pc)?;
            }
            Opcode::Call3 => {
                chk_reg(ins[1], pc)?;
                chk_reg(ins[2], pc)?;
                chk_reg(ins[3], pc)?;
                chk_reg(ins[4], pc)?;
                chk_reg(ins[5], pc)?;
            }
            Opcode::CallProp0 => {
                chk_reg(ins[1], pc)?;
                chk_reg(ins[2], pc)?;
                if (rd_u16(ins, 3) as u32) >= module.header.num_strings {
                    return Err(VerifyError::new("inst.atom", "property atom out of bounds"));
                }
                if (ins[5] as u16) >= meta.num_ics {
                    return Err(VerifyError::new("inst.ic", "IC slot out of bounds"));
                }
            }
            Opcode::CallBuiltin => {
                chk_reg(ins[1], pc)?;
                let base = ins[4] as usize;
                let argc = ins[5] as usize;
                if base + argc > nr {
                    return Err(VerifyError::new("inst.builtin_window", "builtin args overflow"));
                }
            }
        }
        last_op = op;
        pc += len;
    }

    // Check function ends in a terminating instruction so dispatch cannot fall off end.
    if !matches!(
        last_op,
        Opcode::Ret | Opcode::RetUndef | Opcode::Throw | Opcode::Jmp | Opcode::Jmp32
    ) {
        return Err(VerifyError::new(
            "func.fallthrough",
            format!("fn {func_id} falls off end without terminator"),
        ));
    }

    // Pass 2: verify every jump target lands on an instruction boundary.
    for (src, rel) in jumps {
        let tgt = (src as isize) + rel;
        if tgt < 0 || (tgt as usize) >= code.len() || !is_boundary[tgt as usize] {
            return Err(VerifyError::new(
                "inst.jump_target",
                format!("fn {func_id} pc {src}: invalid jump target {tgt}"),
            ));
        }
    }

    // Pass 3: verify exception handlers.
    let exc_end = (meta.exc_start as u64) + (meta.exc_count as u64);
    if exc_end > (module.header.num_exc as u64) {
        return Err(VerifyError::new("func.exc", "exception handler range out of bounds"));
    }
    for i in 0..meta.exc_count {
        let h = module
            .exception_handler(meta.exc_start + (i as u32))
            .ok_or_else(|| VerifyError::new("func.exc", "missing handler"))?;
        let s = h.try_start as usize;
        let e = h.try_end as usize;
        let hp = h.handler_pc as usize;
        if s >= e || e > code.len() || hp >= code.len() || !is_boundary[s] || !is_boundary[hp] {
            return Err(VerifyError::new("func.exc", "invalid exception handler offsets"));
        }
        if (h.exc_reg as usize) >= nr {
            return Err(VerifyError::new("func.exc", "exception register out of bounds"));
        }
    }

    Ok(())
}
