//! Two-stage `.ibc` bytecode verifier:
//!   1. `verify_module_header` — O(1) eager file-structure & table bounds check at load.
//!   2. `verify_function` — lazy per-function instruction stream check on first call.
//!
//! @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — two-stage verifier
//! @ref LLP 0002#1-core-principle-verify-what-justifies-unsafe-and-security-not-the-entire-js-library — Target 2 verifier soundness

use crate::format::{
    HEADER_SIZE, IBC_FLAG_DEBUG_FUNC_FILE, IBC_FLAG_FUNC_PACKAGES, IBC_FLAG_HAS_DEBUG, IBC_MAGIC,
    IBC_VERSION, IbcHeader, ModuleView, rd_u16, rd_u32,
};
use crate::manifest::{IBC_FLAG_CAP_MANIFEST, verify_cap_manifest};
use crate::opcode::Opcode;
use crate::spec::OperandKind;
use std::collections::{HashMap, VecDeque};

#[derive(Debug, Clone, Eq, PartialEq)]
pub struct VerifyError {
    pub kind: &'static str,
    pub detail: String,
}

impl VerifyError {
    pub(crate) fn new(kind: &'static str, detail: impl Into<String>) -> Self {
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
        return Err(VerifyError::new(
            "header.truncated",
            "artifact smaller than header",
        ));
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

    let known_flags = IBC_FLAG_HAS_DEBUG
        | IBC_FLAG_DEBUG_FUNC_FILE
        | IBC_FLAG_CAP_MANIFEST
        | IBC_FLAG_FUNC_PACKAGES;
    if (header.flags & !known_flags) != 0 {
        return Err(VerifyError::new(
            "header.flags",
            format!("unknown header flags 0x{:04x}", header.flags),
        ));
    }
    if header.num_functions == 0 || header.entry_func >= header.num_functions {
        return Err(VerifyError::new("header.entry", "entry_func out of bounds"));
    }
    if header.num_consts > 65536 || header.num_obj_tmpls > 65536 || header.num_arr_tmpls > 65536 {
        return Err(VerifyError::new(
            "header.pool_limit",
            "constant or template pool count exceeds u16 index space",
        ));
    }
    crate::pack::verify_strings(bytes, &header)?;
    check_range(
        bytes.len(),
        header.consts_off,
        header.num_consts,
        8,
        "consts",
    )?;
    check_range(bytes.len(), header.code_off, header.code_len, 1, "code")?;
    crate::pack::verify_exc(bytes, &header)?;
    let funcs_end = crate::pack::verify_funcs(bytes, &header)?;

    let has_debug = (header.flags & IBC_FLAG_HAS_DEBUG) != 0;
    let has_func_file = (header.flags & IBC_FLAG_DEBUG_FUNC_FILE) != 0;
    let has_cap_manifest = (header.flags & IBC_FLAG_CAP_MANIFEST) != 0;
    if has_func_file && !has_debug {
        return Err(VerifyError::new(
            "debug.flags",
            "IBC_FLAG_DEBUG_FUNC_FILE requires IBC_FLAG_HAS_DEBUG",
        ));
    }
    let mut section_end = funcs_end;
    if has_debug {
        section_end = crate::pack::verify_debug(bytes, &header, funcs_end)?;
    }
    if has_cap_manifest {
        verify_cap_manifest(bytes, section_end)?;
    }

    let view = ModuleView { bytes, header };
    for oid in 0..header.num_obj_tmpls {
        let oid16 = u16::try_from(oid)
            .map_err(|_| VerifyError::new("obj_tmpls.count", "num_obj_tmpls exceeds u16::MAX"))?;
        let Some(entries) = view.obj_template(oid16) else {
            return Err(VerifyError::new(
                "obj_tmpls.entry",
                format!("object template {oid} out of bounds"),
            ));
        };
        for (key_id, val) in entries {
            if key_id >= header.num_strings {
                return Err(VerifyError::new(
                    "obj_tmpls.key",
                    format!("object template {oid} key string {key_id} out of bounds"),
                ));
            }
            if let crate::format::LiteralConst::Str(sid) = val
                && sid >= header.num_strings
            {
                return Err(VerifyError::new(
                    "obj_tmpls.str",
                    format!("object template {oid} value string {sid} out of bounds"),
                ));
            }
        }
    }
    for aid in 0..header.num_arr_tmpls {
        let aid16 = u16::try_from(aid)
            .map_err(|_| VerifyError::new("arr_tmpls.count", "num_arr_tmpls exceeds u16::MAX"))?;
        let Some(elems) = view.arr_template(aid16) else {
            return Err(VerifyError::new(
                "arr_tmpls.entry",
                format!("array template {aid} out of bounds"),
            ));
        };
        for val in elems {
            if let crate::format::LiteralConst::Str(sid) = val
                && sid >= header.num_strings
            {
                return Err(VerifyError::new(
                    "arr_tmpls.str",
                    format!("array template {aid} value string {sid} out of bounds"),
                ));
            }
        }
    }

    Ok(view)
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
/// - Every typed heap operand (`LoadCell`, `StoreCell`, `SetClosureUpval`, `PutOwnBySlot`)
///   receives a statically proved cell/closure/object operand and matching capture layout.
/// - The last instruction terminates control flow (`Ret`, `RetUndef`, `Throw`, `Jmp`, `Jmp32`).
pub fn verify_function(module: &ModuleView<'_>, func_id: u32) -> Result<(), VerifyError> {
    let decoded = verify_function_structure(module, func_id)?;
    verify_heap_operands(module, func_id, &decoded)?;
    Ok(())
}

struct DecodedFunction {
    num_regs: usize,
    num_upvalues: u16,
    inst_pcs: Vec<usize>,
    pc_to_idx: Vec<u32>,
    is_leader: Vec<bool>,
    closure_targets: Vec<u32>,
    handlers: Vec<(usize, usize, usize, u8)>, // (try_start, try_end, handler_idx, exc_reg)
}

fn verify_function_structure(
    module: &ModuleView<'_>,
    func_id: u32,
) -> Result<DecodedFunction, VerifyError> {
    let meta = module
        .function_meta(func_id)
        .ok_or_else(|| VerifyError::new("func.id", format!("bad function id {func_id}")))?;
    if meta.name_str >= module.header.num_strings {
        return Err(VerifyError::new(
            "func.name_str",
            format!(
                "function name_str {} out of bounds (num_strings={})",
                meta.name_str, module.header.num_strings
            ),
        ));
    }
    if meta.package_str != u32::MAX && meta.package_str >= module.header.num_strings {
        return Err(VerifyError::new(
            "func.package_str",
            format!(
                "function package_str {} out of bounds (num_strings={})",
                meta.package_str, module.header.num_strings
            ),
        ));
    }
    if meta.num_regs == 0 || meta.num_regs > 256 {
        return Err(VerifyError::new("func.regs", "num_regs must be in 1..=256"));
    }
    if meta.num_params > meta.num_regs {
        return Err(VerifyError::new(
            "func.params",
            "num_params exceeds num_regs",
        ));
    }
    if func_id == module.header.entry_func && meta.num_upvalues != 0 {
        return Err(VerifyError::new(
            "func.entry_upvals",
            "entry function cannot declare upvalues",
        ));
    }
    let code = module
        .function_code(&meta)
        .ok_or_else(|| VerifyError::new("func.code", "code range out of bounds"))?;
    if code.is_empty() {
        return Err(VerifyError::new("func.empty", "empty function code"));
    }

    // Pass 1: record valid instruction boundaries and verify operands.
    let mut pc_to_idx = vec![u32::MAX; code.len()];
    let mut inst_pcs = Vec::with_capacity(code.len() / 3 + 1);
    let mut closure_targets = Vec::new();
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
        pc_to_idx[pc] = inst_pcs.len() as u32;
        inst_pcs.push(pc);
        let op = Opcode::from_u8(code[pc]).ok_or_else(|| {
            VerifyError::new(
                "inst.opcode",
                format!("fn {func_id} pc {pc}: unknown opcode 0x{:02x}", code[pc]),
            )
        })?;
        let spec = op.spec();
        let len = spec.byte_len as usize;
        if pc + len > code.len() {
            return Err(VerifyError::new(
                "inst.truncated",
                format!("fn {func_id} pc {pc}: {op:?} truncated"),
            ));
        }
        let ins = &code[pc..pc + len];
        // @ref LLP 0005.002#step-1--const-rust-isa-descriptor-table--unified-decodeencode-in-cratesibex-bc — spec-driven Pass 1 bounds checks
        for operand in spec.operands {
            let off = operand.byte_offset as usize;
            match operand.kind {
                OperandKind::RegDst
                | OperandKind::RegSrc
                | OperandKind::RegInOut
                | OperandKind::RegCell
                | OperandKind::RegClosure => {
                    chk_reg(ins[off], pc)?;
                }
                OperandKind::CallBase => {
                    let base = ins[off] as usize;
                    let argc = ins[off + 1] as usize;
                    // Call window uses base (callee), base+1 (this), base+2..base+2+argc (args)
                    if base + 2 + argc > nr {
                        return Err(VerifyError::new(
                            "inst.call_window",
                            format!("fn {func_id} pc {pc}: call window overflows num_regs {nr}"),
                        ));
                    }
                }
                OperandKind::BuiltinBase => {
                    let base = ins[off] as usize;
                    let argc = ins[off + 1] as usize;
                    if base + argc > nr {
                        return Err(VerifyError::new(
                            "inst.builtin_window",
                            "builtin args overflow",
                        ));
                    }
                }
                OperandKind::ConstU16 => {
                    if (rd_u16(ins, off) as u32) >= module.header.num_consts {
                        return Err(VerifyError::new("inst.const", "f64 const out of bounds"));
                    }
                }
                OperandKind::StrU8 => {
                    if (ins[off] as u32) >= module.header.num_strings {
                        return Err(VerifyError::new("inst.str", "string id out of bounds"));
                    }
                }
                OperandKind::StrU16 => {
                    if (rd_u16(ins, off) as u32) >= module.header.num_strings {
                        return Err(VerifyError::new("inst.str", "string id out of bounds"));
                    }
                }
                OperandKind::StrU32 => {
                    if rd_u32(ins, off) >= module.header.num_strings {
                        return Err(VerifyError::new("inst.str", "string id out of bounds"));
                    }
                }
                OperandKind::AtomU8 => {
                    if (ins[off] as u32) >= module.header.num_strings {
                        return Err(VerifyError::new("inst.atom", "property atom out of bounds"));
                    }
                }
                OperandKind::AtomU16 => {
                    if (rd_u16(ins, off) as u32) >= module.header.num_strings {
                        return Err(VerifyError::new("inst.atom", "property atom out of bounds"));
                    }
                }
                OperandKind::ObjTmplU8 => {
                    if (ins[off] as u32) >= module.header.num_obj_tmpls {
                        return Err(VerifyError::new(
                            "inst.obj_tmpl",
                            "obj template out of bounds",
                        ));
                    }
                }
                OperandKind::ObjTmplU16 => {
                    if (rd_u16(ins, off) as u32) >= module.header.num_obj_tmpls {
                        return Err(VerifyError::new(
                            "inst.obj_tmpl",
                            "obj template out of bounds",
                        ));
                    }
                }
                OperandKind::ArrTmplU8 => {
                    if (ins[off] as u32) >= module.header.num_arr_tmpls {
                        return Err(VerifyError::new(
                            "inst.arr_tmpl",
                            "arr template out of bounds",
                        ));
                    }
                }
                OperandKind::ArrTmplU16 => {
                    if (rd_u16(ins, off) as u32) >= module.header.num_arr_tmpls {
                        return Err(VerifyError::new(
                            "inst.arr_tmpl",
                            "arr template out of bounds",
                        ));
                    }
                }
                OperandKind::FuncU8 | OperandKind::FuncU16 => {
                    let target_fn = if operand.kind == OperandKind::FuncU8 {
                        ins[off] as u32
                    } else {
                        rd_u16(ins, off) as u32
                    };
                    let target_meta = module.function_meta(target_fn).ok_or_else(|| {
                        VerifyError::new("inst.fn", "closure function id out of bounds")
                    })?;
                    match op {
                        Opcode::NewClosure if (ins[off + 2] as u16) < target_meta.num_upvalues => {
                            return Err(VerifyError::new(
                                "inst.upval",
                                "NewClosure allocates fewer upvalues than target requires",
                            ));
                        }
                        Opcode::NewClosure8 if (ins[off + 1] as u16) < target_meta.num_upvalues => {
                            return Err(VerifyError::new(
                                "inst.upval",
                                "NewClosure8 allocates fewer upvalues than target requires",
                            ));
                        }
                        Opcode::NewClosure0 | Opcode::NewClosure0_8 if target_meta.num_upvalues > 0 => {
                            return Err(VerifyError::new(
                                "inst.upval",
                                "NewClosure0 target requires upvalues",
                            ));
                        }
                        Opcode::NewClosure1 | Opcode::NewClosure1_8 if target_meta.num_upvalues > 1 => {
                            return Err(VerifyError::new(
                                "inst.upval",
                                "NewClosure1 target requires more than 1 upvalue",
                            ));
                        }
                        _ => {}
                    }
                    if target_meta.num_upvalues > 0 {
                        closure_targets.push(target_fn);
                    }
                }
                OperandKind::IcU8 => {
                    if (ins[off] as u16) >= meta.num_ics {
                        return Err(VerifyError::new("inst.ic", "IC slot out of bounds"));
                    }
                }
                OperandKind::UpvalU8 => {
                    if (ins[off] as u16) >= meta.num_upvalues {
                        return Err(VerifyError::new(
                            "inst.upval",
                            "upvalue index out of bounds",
                        ));
                    }
                }
                OperandKind::Rel8 => {
                    jumps.push((pc, (ins[off] as i8) as isize));
                }
                OperandKind::Rel16 => {
                    let rel = i16::from_le_bytes([ins[off], ins[off + 1]]) as isize;
                    jumps.push((pc, rel));
                }
                OperandKind::Rel32 => {
                    let rel =
                        i32::from_le_bytes([ins[off], ins[off + 1], ins[off + 2], ins[off + 3]])
                            as isize;
                    jumps.push((pc, rel));
                }
                OperandKind::U8
                | OperandKind::I8
                | OperandKind::I16
                | OperandKind::U16
                | OperandKind::I32 => {}
            }
        }
        // @ref LLP 0015#6-phased-execution-plan — Pass-1 CallBuiltin (bid, argc) allowlist across all decoded instructions
        if op == Opcode::CallBuiltin {
            let bid = rd_u16(ins, 2);
            let argc = ins[5];
            if !is_allowed_call_builtin(bid, argc) {
                return Err(VerifyError::new(
                    "inst.forbidden_builtin",
                    format!("fn {func_id} pc {pc}: forbidden CallBuiltin id {bid} argc {argc}"),
                ));
            }
        }
        last_op = op;
        pc += len;
    }

    // Check function ends in a terminating instruction so dispatch cannot fall off end.
    if !last_op.is_terminator() {
        return Err(VerifyError::new(
            "func.fallthrough",
            format!("fn {func_id} falls off end without terminator"),
        ));
    }

    let mut is_leader = vec![false; inst_pcs.len()];
    if !is_leader.is_empty() {
        is_leader[0] = true;
    }

    // Pass 2: verify every jump target lands on an instruction boundary.
    for (src, rel) in jumps {
        let tgt = (src as isize) + rel;
        if tgt < 0 || (tgt as usize) >= code.len() || pc_to_idx[tgt as usize] == u32::MAX {
            return Err(VerifyError::new(
                "inst.jump_target",
                format!("fn {func_id} pc {src}: invalid jump target {tgt}"),
            ));
        }
        is_leader[pc_to_idx[tgt as usize] as usize] = true;
    }

    // Pass 3: verify exception handlers.
    let raw_handlers = module
        .function_handlers(func_id)
        .ok_or_else(|| VerifyError::new("func.exc", "missing handler"))?;
    let mut handlers = Vec::with_capacity(raw_handlers.len());
    for h in raw_handlers {
        let s = h.try_start as usize;
        let e = h.try_end as usize;
        let hp = h.handler_pc as usize;
        if s >= e
            || e > code.len()
            || hp >= code.len()
            || pc_to_idx[s] == u32::MAX
            || (e < code.len() && pc_to_idx[e] == u32::MAX)
            || pc_to_idx[hp] == u32::MAX
        {
            return Err(VerifyError::new(
                "func.exc",
                "invalid exception handler offsets",
            ));
        }
        if (h.exc_reg as usize) >= nr {
            return Err(VerifyError::new(
                "func.exc",
                "exception register out of bounds",
            ));
        }
        let hidx = pc_to_idx[hp] as usize;
        is_leader[hidx] = true;
        handlers.push((s, e, hidx, h.exc_reg as u8));
    }

    Ok(DecodedFunction {
        num_regs: nr,
        num_upvalues: meta.num_upvalues,
        inst_pcs,
        pc_to_idx,
        is_leader,
        closure_targets,
        handlers,
    })
}

/// Explicit compiler-emitted `Opcode::CallBuiltin` allowlist (ID + arity).
///
/// Only compiler-generated helper IDs are permitted in bytecode `CallBuiltin` instructions;
/// all other `BuiltinId` variants (including host-bound dispatchers and internal Promise
/// executor/combinator callbacks) must only be invoked through host/VM-minted `NativeFnCell`s.
pub const fn is_allowed_call_builtin(bid: u16, argc: u8) -> bool {
    match bid {
        14 => argc >= 1,               // ObjectAssign
        16 => argc == 1,               // ObjectFreeze
        170 => argc <= 2,              // RegExpCtor
        256 => argc == 1,              // ReflectOwnKeys
        261 => argc == 2,              // ObjectSetProto
        262 => argc == 3,              // ObjectDefineProp
        400 => argc == 0,              // PrivateBrandNew
        401..=403 => argc == 2,        // PrivateBrandInit / Get / Has
        404 => argc == 1,              // InternalThrowTypeError
        405 => argc == 2,              // HostCapResolve
        406 => argc == 1,              // InternalBytesFromHex
        407 => argc >= 1,              // ObjectRest
        408 => argc == 1 || argc == 2, // IsFastArray
        410 => argc == 3,              // RegExpLitTest
        411 => argc == 2,              // ArrayAppendIterable
        412 => argc >= 2,              // CallSuper
        413 => argc == 3,              // CallSuperSpread
        414 => argc == 0,              // CallArgc
        415 => argc == 2,              // CallSuperForward
        462 => argc == 0,              // GetNewTarget
        502 | 503 | 549 => argc == 1,  // TagArgumentsObj / SetGeneratorProto / ToPropertyKey
        550 => argc == 2,              // UpdateNumeric
        563 => argc == 3,              // SetFunctionName
        565 => argc == 1 || argc == 2, // GetTemplateObject
        568 => argc == 1,              // ForInKeys
        570 => argc == 1,              // HardenExportGraph
        571 => argc == 0,              // AsyncAllocPromise
        572 | 573 => argc == 2,        // AsyncResolveTryFast / AsyncReject
        574 => argc == 3,              // AsyncAwaitTryFast
        575 | 577 | 578 => argc == 1,  // IterOpen / IterClose / IterCloseSuppress
        576 | 579 => argc == 2,        // IterStep / IterRest
        580 => argc == 4,              // DefinePropFast
        581 => argc == 1,              // CheckNotNullish
        _ => false,
    }
}

#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
struct UpvalMask([u64; 4]);

impl UpvalMask {
    #[inline]
    fn set(&mut self, idx: u8) {
        self.0[(idx as usize) >> 6] |= 1u64 << ((idx as usize) & 63);
    }
    #[inline]
    fn contains(self, idx: u8) -> bool {
        (self.0[(idx as usize) >> 6] & (1u64 << ((idx as usize) & 63))) != 0
    }
    #[inline]
    fn is_subset_of(self, other: Self) -> bool {
        (self.0[0] & !other.0[0]) == 0
            && (self.0[1] & !other.0[1]) == 0
            && (self.0[2] & !other.0[2]) == 0
            && (self.0[3] & !other.0[3]) == 0
    }
    #[inline]
    fn bitand(self, other: Self) -> Self {
        Self([
            self.0[0] & other.0[0],
            self.0[1] & other.0[1],
            self.0[2] & other.0[2],
            self.0[3] & other.0[3],
        ])
    }
    #[inline]
    fn bitor(self, other: Self) -> Self {
        Self([
            self.0[0] | other.0[0],
            self.0[1] | other.0[1],
            self.0[2] | other.0[2],
            self.0[3] | other.0[3],
        ])
    }
}

#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
struct UpvalDemands {
    cell: UpvalMask,
    value: UpvalMask,
}

impl UpvalDemands {
    fn union(self, other: Self) -> Self {
        Self {
            cell: self.cell.bitor(other.cell),
            value: self.value.bitor(other.value),
        }
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
enum RegType {
    Any,
    ConstStr(u32),
    Cell,
    Upval(u8),
    Object,
    Closure {
        fn_id: u32,
        nuv: u8,
        cell_init: UpvalMask,
    },
    UninitClosure,
}

fn is_closure_initialized(
    fn_id: u32,
    cell_init: UpvalMask,
    child_demands: &HashMap<u32, UpvalDemands>,
) -> bool {
    let req = child_demands.get(&fn_id).copied().unwrap_or_default().cell;
    req.is_subset_of(cell_init)
}

fn join_reg_type(a: RegType, b: RegType, child_demands: &HashMap<u32, UpvalDemands>) -> RegType {
    if a == b {
        return a;
    }
    match (a, b) {
        (RegType::UninitClosure, _) | (_, RegType::UninitClosure) => RegType::UninitClosure,
        (
            RegType::Closure {
                fn_id: f1,
                nuv: n1,
                cell_init: c1,
            },
            RegType::Closure {
                fn_id: f2,
                nuv: n2,
                cell_init: c2,
            },
        ) => {
            if f1 == f2 && n1 == n2 {
                RegType::Closure {
                    fn_id: f1,
                    nuv: n1,
                    cell_init: c1.bitand(c2),
                }
            } else if is_closure_initialized(f1, c1, child_demands)
                && is_closure_initialized(f2, c2, child_demands)
            {
                RegType::Any
            } else {
                RegType::UninitClosure
            }
        }
        (
            RegType::Closure {
                fn_id, cell_init, ..
            },
            RegType::Object,
        )
        | (
            RegType::Object,
            RegType::Closure {
                fn_id, cell_init, ..
            },
        ) => {
            if is_closure_initialized(fn_id, cell_init, child_demands) {
                RegType::Any
            } else {
                RegType::UninitClosure
            }
        }
        (
            RegType::Closure {
                fn_id, cell_init, ..
            },
            _,
        )
        | (
            _,
            RegType::Closure {
                fn_id, cell_init, ..
            },
        ) => {
            if is_closure_initialized(fn_id, cell_init, child_demands) {
                RegType::Any
            } else {
                RegType::UninitClosure
            }
        }
        _ => RegType::Any,
    }
}

fn op_can_throw_catchable(op: Opcode) -> bool {
    !matches!(
        op,
        Opcode::LoadUndef
            | Opcode::LoadNull
            | Opcode::LoadTrue
            | Opcode::LoadFalse
            | Opcode::LoadZero
            | Opcode::LoadOne
            | Opcode::LoadThis
            | Opcode::LoadArgCount
            | Opcode::LoadI8
            | Opcode::LoadI16
            | Opcode::LoadI32
            | Opcode::LoadConstF64
            | Opcode::LoadStr
            | Opcode::LoadStr8
            | Opcode::LoadStr16
            | Opcode::LoadGlobal
            | Opcode::Mov
            | Opcode::Jmp
            | Opcode::Jmp8
            | Opcode::Jmp32
            | Opcode::JTrue
            | Opcode::JTrue8
            | Opcode::JFalse
            | Opcode::JFalse8
            | Opcode::Ret
            | Opcode::RetUndef
            | Opcode::LoadCell
            | Opcode::StoreCell
            | Opcode::GetUpval
            | Opcode::SetClosureUpval
            | Opcode::NewCell
            | Opcode::NewClosure
            | Opcode::NewClosure0
            | Opcode::NewClosure0_8
            | Opcode::NewClosure8
            | Opcode::NewClosure1
            | Opcode::NewClosure1_8
    )
}

/// Pass 4: Prove heap-operand and closure-layout invariants across all reachable paths.
fn verify_heap_operands(
    module: &ModuleView<'_>,
    func_id: u32,
    decoded: &DecodedFunction,
) -> Result<(), VerifyError> {
    let mut child_demands: HashMap<u32, UpvalDemands> = HashMap::new();
    if !decoded.closure_targets.is_empty() {
        // Discover reachable closure targets that declare upvalues and compute their
        // upvalue-kind demands to a monotone fixpoint.
        let mut target_decoded: HashMap<u32, DecodedFunction> = HashMap::new();
        let mut queue: VecDeque<u32> = decoded
            .closure_targets
            .iter()
            .copied()
            .filter(|&tid| {
                module
                    .function_meta(tid)
                    .is_some_and(|m| m.num_upvalues > 0)
            })
            .collect();
        while let Some(tid) = queue.pop_front() {
            if tid == func_id || target_decoded.contains_key(&tid) {
                continue;
            }
            let td = verify_function_structure(module, tid)?;
            for &sub in &td.closure_targets {
                if sub != func_id
                    && !target_decoded.contains_key(&sub)
                    && module
                        .function_meta(sub)
                        .is_some_and(|m| m.num_upvalues > 0)
                {
                    queue.push_back(sub);
                }
            }
            target_decoded.insert(tid, td);
        }

        // Fixed-point propagation of UpvalDemands across target functions (and func_id if recursive).
        let mut ids: Vec<u32> = target_decoded.keys().copied().collect();
        ids.sort_unstable();
        if decoded.num_upvalues > 0 {
            ids.push(func_id);
        }
        loop {
            let mut changed = false;
            for &id in &ids {
                let d = if id == func_id {
                    decoded
                } else {
                    &target_decoded[&id]
                };
                let cur = analyze_fn_types(module, id, d, &child_demands, false)?;
                let prev = child_demands.get(&id).copied().unwrap_or_default();
                let next = prev.union(cur);
                if next != prev {
                    child_demands.insert(id, next);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    let _ = analyze_fn_types(module, func_id, decoded, &child_demands, true)?;
    Ok(())
}

fn analyze_fn_types(
    module: &ModuleView<'_>,
    func_id: u32,
    decoded: &DecodedFunction,
    child_demands: &HashMap<u32, UpvalDemands>,
    enforce_complete: bool,
) -> Result<UpvalDemands, VerifyError> {
    let meta = module
        .function_meta(func_id)
        .ok_or_else(|| VerifyError::new("func.id", format!("bad function id {func_id}")))?;
    let code = module
        .function_code(&meta)
        .ok_or_else(|| VerifyError::new("func.code", "code range out of bounds"))?;

    let n_insts = decoded.inst_pcs.len();
    let mut in_states: Vec<Option<Vec<RegType>>> = vec![None; n_insts];
    in_states[0] = Some(vec![RegType::Any; decoded.num_regs]);
    let mut worklist = VecDeque::new();
    worklist.push_back(0usize);
    let mut my_demands = UpvalDemands::default();
    let mut state: Vec<RegType> = Vec::with_capacity(decoded.num_regs);

    let join_into = |target_idx: usize,
                     incoming: &[RegType],
                     in_states: &mut [Option<Vec<RegType>>],
                     worklist: &mut VecDeque<usize>| {
        match &mut in_states[target_idx] {
            None => {
                in_states[target_idx] = Some(incoming.to_vec());
                worklist.push_back(target_idx);
            }
            Some(existing) => {
                let mut changed = false;
                for (slot, &inc) in existing.iter_mut().zip(incoming.iter()) {
                    let joined = join_reg_type(*slot, inc, child_demands);
                    if joined != *slot {
                        *slot = joined;
                        changed = true;
                    }
                }
                if changed {
                    worklist.push_back(target_idx);
                }
            }
        }
    };

    while let Some(mut idx) = worklist.pop_front() {
        state.clear();
        state.extend_from_slice(in_states[idx].as_ref().unwrap());
        loop {
            let pc = decoded.inst_pcs[idx];
            let op = Opcode::from_u8(code[pc]).unwrap();
            let len = op.byte_len();
            let ins = &code[pc..pc + len];

            // Propagate exception edges from pre-instruction state for instructions that can
            // throw a catchable JS exception. Strictly infallible opcodes (e.g. GetUpval,
            // SetClosureUpval, Mov, Load*, Jmp*) cannot enter a catch handler mid-initialization.
            if !decoded.handlers.is_empty() && op_can_throw_catchable(op) {
                for &(ts, te, hidx, exc_reg) in &decoded.handlers {
                    if pc >= ts && pc < te {
                        let prev = state[exc_reg as usize];
                        state[exc_reg as usize] = RegType::Any;
                        join_into(hidx, &state, &mut in_states, &mut worklist);
                        state[exc_reg as usize] = prev;
                    }
                }
            }

            let check_js_val = |ty: RegType,
                                demands: &mut UpvalDemands|
             -> Result<(), VerifyError> {
                match ty {
                    RegType::Any | RegType::Object | RegType::ConstStr(_) => Ok(()),
                    RegType::Upval(u) => {
                        demands.value.set(u);
                        if demands.cell.contains(u) {
                            return Err(VerifyError::new(
                                "inst.upval_type",
                                format!(
                                    "fn {func_id} pc {pc}: upval {u} used as both cell and value"
                                ),
                            ));
                        }
                        Ok(())
                    }
                    RegType::Cell => Err(VerifyError::new(
                        "inst.cell_escape",
                        format!("fn {func_id} pc {pc}: UpvalCell cannot be used as a JS value"),
                    )),
                    RegType::UninitClosure => Err(VerifyError::new(
                        "inst.closure_uninit",
                        format!("fn {func_id} pc {pc}: uninitialized closure escaped"),
                    )),
                    RegType::Closure {
                        fn_id: cfn,
                        cell_init,
                        ..
                    } => {
                        if enforce_complete
                            && !is_closure_initialized(cfn, cell_init, child_demands)
                        {
                            return Err(VerifyError::new(
                                "inst.closure_uninit",
                                format!(
                                    "fn {func_id} pc {pc}: closure for fn {cfn} missing cell upvalues"
                                ),
                            ));
                        }
                        Ok(())
                    }
                }
            };

            let check_cell = |ty: RegType, demands: &mut UpvalDemands| -> Result<(), VerifyError> {
                match ty {
                    RegType::Cell => Ok(()),
                    RegType::Upval(u) => {
                        demands.cell.set(u);
                        if demands.value.contains(u) {
                            return Err(VerifyError::new(
                                "inst.upval_type",
                                format!(
                                    "fn {func_id} pc {pc}: upval {u} used as both cell and value"
                                ),
                            ));
                        }
                        Ok(())
                    }
                    _ => Err(VerifyError::new(
                        "inst.cell_type",
                        format!("fn {func_id} pc {pc}: expected UpvalCell operand"),
                    )),
                }
            };

            let check_not_uninit = |ty: RegType| -> Result<(), VerifyError> {
                match ty {
                    RegType::UninitClosure => Err(VerifyError::new(
                        "inst.closure_uninit",
                        format!("fn {func_id} pc {pc}: uninitialized closure escaped"),
                    )),
                    RegType::Closure {
                        fn_id: cfn,
                        cell_init,
                        ..
                    } if enforce_complete
                        && !is_closure_initialized(cfn, cell_init, child_demands) =>
                    {
                        Err(VerifyError::new(
                            "inst.closure_uninit",
                            format!(
                                "fn {func_id} pc {pc}: closure for fn {cfn} missing cell upvalues"
                            ),
                        ))
                    }
                    _ => Ok(()),
                }
            };

            let mut jump_target: Option<usize> = None;
            let mut falls_through = true;

            match op {
                Opcode::RetUndef => {
                    falls_through = false;
                }
                Opcode::Ret | Opcode::Throw => {
                    check_js_val(state[ins[1] as usize], &mut my_demands)?;
                    falls_through = false;
                }
                Opcode::LoadUndef
                | Opcode::LoadNull
                | Opcode::LoadTrue
                | Opcode::LoadFalse
                | Opcode::LoadZero
                | Opcode::LoadOne
                | Opcode::LoadThis
                | Opcode::LoadArgCount
                | Opcode::LoadI8
                | Opcode::LoadI16
                | Opcode::LoadI32
                | Opcode::LoadConstF64
                | Opcode::GetGlobalById
                | Opcode::GetGlobalById8 => {
                    state[ins[1] as usize] = RegType::Any;
                }
                Opcode::LoadStr => {
                    state[ins[1] as usize] = RegType::ConstStr(rd_u32(ins, 2));
                }
                Opcode::LoadStr8 => {
                    state[ins[1] as usize] = RegType::ConstStr(ins[2] as u32);
                }
                Opcode::LoadStr16 => {
                    state[ins[1] as usize] = RegType::ConstStr(rd_u16(ins, 2) as u32);
                }
                Opcode::LoadGlobal
                | Opcode::NewArray
                | Opcode::NewArray8
                | Opcode::NewArrayWithBuffer
                | Opcode::NewArrayWithBuffer8 => {
                    state[ins[1] as usize] = RegType::Any;
                }
                Opcode::NewRestArray => {
                    // NewRestArray reads incoming frame slots `fp->regs[start..fp->argc]`, where
                    // `argc` can exceed `num_params` and reach any frame register >= `start`.
                    // Prove no `UpvalCell` or uninitialized closure can leak into the rest array.
                    let start = (ins[2] as usize).min(decoded.num_regs);
                    for &ty in &state[start..decoded.num_regs] {
                        check_js_val(ty, &mut my_demands)?;
                    }
                    state[ins[1] as usize] = RegType::Any;
                }
                Opcode::NewObject | Opcode::NewObjectWithBuffer | Opcode::NewObjectWithBuffer8 => {
                    state[ins[1] as usize] = RegType::Object;
                }
                Opcode::NewObjectWithProto => {
                    check_js_val(state[ins[2] as usize], &mut my_demands)?;
                    state[ins[1] as usize] = RegType::Object;
                }
                Opcode::Mov => {
                    let src_ty = state[ins[2] as usize];
                    state[ins[1] as usize] = src_ty;
                }
                Opcode::Neg
                | Opcode::BitNot
                | Opcode::Not
                | Opcode::TypeOf
                | Opcode::GetLength
                | Opcode::AddI8N
                | Opcode::BitAndI8N
                | Opcode::GetById
                | Opcode::GetById8
                | Opcode::DeleteById => {
                    check_js_val(state[ins[2] as usize], &mut my_demands)?;
                    state[ins[1] as usize] = RegType::Any;
                }
                Opcode::ArrayPush
                | Opcode::PutById
                | Opcode::PutById8
                | Opcode::DefineOwnById
                | Opcode::DefineOwnById8 => {
                    check_js_val(state[ins[1] as usize], &mut my_demands)?;
                    check_js_val(state[ins[2] as usize], &mut my_demands)?;
                }
                Opcode::PutGlobalById | Opcode::PutGlobalById8 => {
                    check_js_val(state[ins[1] as usize], &mut my_demands)?;
                }
                Opcode::PutOwnBySlot => {
                    let obj_ty = state[ins[1] as usize];
                    if !matches!(obj_ty, RegType::Object) {
                        return Err(VerifyError::new(
                            "inst.object_type",
                            format!(
                                "fn {func_id} pc {pc}: PutOwnBySlot requires verified ordinary object"
                            ),
                        ));
                    }
                    check_js_val(state[ins[3] as usize], &mut my_demands)?;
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
                | Opcode::DeleteByVal
                | Opcode::InstanceOf
                | Opcode::In => {
                    check_js_val(state[ins[2] as usize], &mut my_demands)?;
                    check_js_val(state[ins[3] as usize], &mut my_demands)?;
                    state[ins[1] as usize] = RegType::Any;
                }
                Opcode::PutByVal => {
                    check_js_val(state[ins[1] as usize], &mut my_demands)?;
                    check_js_val(state[ins[2] as usize], &mut my_demands)?;
                    check_js_val(state[ins[3] as usize], &mut my_demands)?;
                }
                Opcode::Jmp8 => {
                    let tgt = ((pc as isize) + (ins[1] as i8) as isize) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                    falls_through = false;
                }
                Opcode::Jmp => {
                    let rel = i16::from_le_bytes([ins[1], ins[2]]) as isize;
                    let tgt = ((pc as isize) + rel) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                    falls_through = false;
                }
                Opcode::Jmp32 => {
                    let rel = i32::from_le_bytes([ins[1], ins[2], ins[3], ins[4]]) as isize;
                    let tgt = ((pc as isize) + rel) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                    falls_through = false;
                }
                Opcode::JTrue8 | Opcode::JFalse8 => {
                    check_js_val(state[ins[1] as usize], &mut my_demands)?;
                    let tgt = ((pc as isize) + (ins[2] as i8) as isize) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                }
                Opcode::JTrue | Opcode::JFalse => {
                    check_js_val(state[ins[1] as usize], &mut my_demands)?;
                    let rel = i16::from_le_bytes([ins[2], ins[3]]) as isize;
                    let tgt = ((pc as isize) + rel) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                }
                Opcode::JLess8
                | Opcode::JLessN8
                | Opcode::JLeN8
                | Opcode::JStrictEq8
                | Opcode::JStrictNeq8 => {
                    check_js_val(state[ins[1] as usize], &mut my_demands)?;
                    check_js_val(state[ins[2] as usize], &mut my_demands)?;
                    let tgt = ((pc as isize) + (ins[3] as i8) as isize) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                }
                Opcode::JLess
                | Opcode::JLessN
                | Opcode::JLeN
                | Opcode::JStrictEq
                | Opcode::JStrictNeq => {
                    check_js_val(state[ins[1] as usize], &mut my_demands)?;
                    check_js_val(state[ins[2] as usize], &mut my_demands)?;
                    let rel = i16::from_le_bytes([ins[3], ins[4]]) as isize;
                    let tgt = ((pc as isize) + rel) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                }
                Opcode::IncAndJLessN8 => {
                    check_js_val(state[ins[1] as usize], &mut my_demands)?;
                    check_js_val(state[ins[2] as usize], &mut my_demands)?;
                    state[ins[1] as usize] = RegType::Any;
                    let tgt = ((pc as isize) + (ins[3] as i8) as isize) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                }
                Opcode::IncAndJLessN => {
                    check_js_val(state[ins[1] as usize], &mut my_demands)?;
                    check_js_val(state[ins[2] as usize], &mut my_demands)?;
                    state[ins[1] as usize] = RegType::Any;
                    let rel = i16::from_le_bytes([ins[3], ins[4]]) as isize;
                    let tgt = ((pc as isize) + rel) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                }
                Opcode::NewCell => {
                    check_js_val(state[ins[2] as usize], &mut my_demands)?;
                    state[ins[1] as usize] = RegType::Cell;
                }
                Opcode::LoadCell => {
                    check_cell(state[ins[2] as usize], &mut my_demands)?;
                    state[ins[1] as usize] = RegType::Any;
                }
                Opcode::StoreCell => {
                    check_cell(state[ins[1] as usize], &mut my_demands)?;
                    check_js_val(state[ins[2] as usize], &mut my_demands)?;
                }
                Opcode::GetUpval => {
                    state[ins[1] as usize] = RegType::Upval(ins[2]);
                }
                Opcode::NewClosure | Opcode::NewClosure8 | Opcode::NewClosure0 | Opcode::NewClosure0_8 => {
                    let (target_fn, nuv) = match op {
                        Opcode::NewClosure => (rd_u16(ins, 2) as u32, ins[4]),
                        Opcode::NewClosure8 => (ins[2] as u32, ins[3]),
                        Opcode::NewClosure0 => (rd_u16(ins, 2) as u32, 0),
                        Opcode::NewClosure0_8 => (ins[2] as u32, 0),
                        _ => unreachable!(),
                    };
                    state[ins[1] as usize] = RegType::Closure {
                        fn_id: target_fn,
                        nuv,
                        cell_init: UpvalMask::default(),
                    };
                }
                Opcode::NewClosure1 | Opcode::NewClosure1_8 => {
                    let (target_fn, uv_off) = if op == Opcode::NewClosure1 {
                        (rd_u16(ins, 2) as u32, 4usize)
                    } else {
                        (ins[2] as u32, 3usize)
                    };
                    let uv_ty = state[ins[uv_off] as usize];
                    let req = child_demands.get(&target_fn).copied().unwrap_or_default();
                    let mut cell_init = UpvalMask::default();
                    if req.cell.contains(0) {
                        check_cell(uv_ty, &mut my_demands)?;
                        cell_init.set(0);
                    } else if req.value.contains(0) {
                        check_js_val(uv_ty, &mut my_demands)?;
                    } else {
                        check_not_uninit(uv_ty)?;
                        if matches!(uv_ty, RegType::Cell) {
                            cell_init.set(0);
                        }
                    }
                    state[ins[1] as usize] = RegType::Closure {
                        fn_id: target_fn,
                        nuv: 1,
                        cell_init,
                    };
                }
                Opcode::SetClosureUpval => {
                    let cl_r = ins[1] as usize;
                    let uv_idx = ins[2];
                    let val_ty = state[ins[3] as usize];
                    match state[cl_r] {
                        RegType::Closure {
                            fn_id: target_fn,
                            nuv,
                            mut cell_init,
                        } => {
                            if uv_idx >= nuv {
                                return Err(VerifyError::new(
                                    "inst.upval",
                                    format!(
                                        "fn {func_id} pc {pc}: SetClosureUpval slot {uv_idx} >= closure upvals {nuv}"
                                    ),
                                ));
                            }
                            let req = child_demands.get(&target_fn).copied().unwrap_or_default();
                            if req.cell.contains(uv_idx) {
                                check_cell(val_ty, &mut my_demands)?;
                                cell_init.set(uv_idx);
                            } else if req.value.contains(uv_idx) {
                                check_js_val(val_ty, &mut my_demands)?;
                            } else {
                                check_not_uninit(val_ty)?;
                                if matches!(val_ty, RegType::Cell) {
                                    cell_init.set(uv_idx);
                                }
                            }
                            state[cl_r] = RegType::Closure {
                                fn_id: target_fn,
                                nuv,
                                cell_init,
                            };
                        }
                        _ => {
                            return Err(VerifyError::new(
                                "inst.closure_type",
                                format!(
                                    "fn {func_id} pc {pc}: SetClosureUpval requires verified closure"
                                ),
                            ));
                        }
                    }
                }
                Opcode::Call | Opcode::Construct => {
                    let base = ins[2] as usize;
                    let argc = ins[3] as usize;
                    for &ty in &state[base..base + 2 + argc] {
                        check_js_val(ty, &mut my_demands)?;
                    }
                    state[ins[1] as usize] = RegType::Any;
                }
                Opcode::Call0 => {
                    check_js_val(state[ins[2] as usize], &mut my_demands)?;
                    state[ins[1] as usize] = RegType::Any;
                }
                Opcode::Call1 => {
                    check_js_val(state[ins[2] as usize], &mut my_demands)?;
                    check_js_val(state[ins[3] as usize], &mut my_demands)?;
                    state[ins[1] as usize] = RegType::Any;
                }
                Opcode::Call2 => {
                    check_js_val(state[ins[2] as usize], &mut my_demands)?;
                    check_js_val(state[ins[3] as usize], &mut my_demands)?;
                    check_js_val(state[ins[4] as usize], &mut my_demands)?;
                    state[ins[1] as usize] = RegType::Any;
                }
                Opcode::Call3 => {
                    check_js_val(state[ins[2] as usize], &mut my_demands)?;
                    check_js_val(state[ins[3] as usize], &mut my_demands)?;
                    check_js_val(state[ins[4] as usize], &mut my_demands)?;
                    check_js_val(state[ins[5] as usize], &mut my_demands)?;
                    state[ins[1] as usize] = RegType::Any;
                }
                Opcode::CallProp0 | Opcode::CallProp0_8 => {
                    check_js_val(state[ins[2] as usize], &mut my_demands)?;
                    state[ins[1] as usize] = RegType::Any;
                }
                Opcode::CallBuiltin => {
                    let bid = u16::from_le_bytes([ins[2], ins[3]]);
                    let base = ins[4] as usize;
                    let argc = ins[5] as usize;
                    // Enforce the explicit compiler-emitted CallBuiltin allowlist (ID + arity).
                    if !is_allowed_call_builtin(bid, argc as u8) {
                        return Err(VerifyError::new(
                            "inst.forbidden_builtin",
                            format!("fn {func_id} pc {pc}: forbidden CallBuiltin id {bid} argc {argc}"),
                        ));
                    }
                    if bid == 405 {
                        // HostCapResolve(pkg_id, cap_spec): operands MUST be static string constants
                        // matching `meta.package_str` (when attributed) and declared in `CapManifest`.
                        let (RegType::ConstStr(pkg_sid), RegType::ConstStr(cap_sid)) =
                            (state[base], state[base + 1])
                        else {
                            return Err(VerifyError::new(
                                "inst.cap_operand",
                                format!(
                                    "fn {func_id} pc {pc}: HostCapResolve requires constant string operands"
                                ),
                            ));
                        };
                        if meta.package_str != u32::MAX && pkg_sid != meta.package_str {
                            return Err(VerifyError::new(
                                "inst.cap_package",
                                format!(
                                    "fn {func_id} pc {pc}: HostCapResolve package_str {pkg_sid} does not match function package_str {}",
                                    meta.package_str
                                ),
                            ));
                        }
                        let pkg_s = module.string_to_rust(pkg_sid).ok_or_else(|| {
                            VerifyError::new("inst.cap_operand", "invalid HostCapResolve package string")
                        })?;
                        let cap_s = module.string_to_rust(cap_sid).ok_or_else(|| {
                            VerifyError::new("inst.cap_operand", "invalid HostCapResolve capability string")
                        })?;
                        let declared = module
                            .cap_manifest()
                            .is_some_and(|m| m.capabilities.iter().any(|(p, c)| p == &pkg_s && c == &cap_s));
                        if !declared {
                            return Err(VerifyError::new(
                                "inst.cap_undeclared",
                                format!(
                                    "fn {func_id} pc {pc}: HostCapResolve({pkg_s:?}, {cap_s:?}) not declared in CapManifest"
                                ),
                            ));
                        }
                    }
                    if bid == 415 {
                        // CallSuperForward reads `fp->regs[0..fp->argc]`; prove every frame register
                        // holds a valid JS value (no UpvalCell or uninitialized closure).
                        for &ty in &state[0..decoded.num_regs] {
                            check_js_val(ty, &mut my_demands)?;
                        }
                    }
                    for &ty in &state[base..base + argc] {
                        check_js_val(ty, &mut my_demands)?;
                    }
                    state[ins[1] as usize] = RegType::Any;
                }
            }

            if let Some(tidx) = jump_target {
                join_into(tidx, &state, &mut in_states, &mut worklist);
            }
            if falls_through && idx + 1 < n_insts {
                let next_idx = idx + 1;
                if decoded.is_leader[next_idx] {
                    join_into(next_idx, &state, &mut in_states, &mut worklist);
                    break;
                }
                idx = next_idx;
            } else {
                break;
            }
        }
    }

    Ok(my_demands)
}

#[cfg(test)]
#[path = "verify_tests.rs"]
mod tests;
