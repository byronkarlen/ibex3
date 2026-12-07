//! Two-stage `.ibc` bytecode verifier:
//!   1. `verify_module_header` — O(1) eager file-structure & table bounds check at load.
//!   2. `verify_function` — lazy per-function instruction stream check on first call.
//!
//! @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — two-stage verifier
//! @ref LLP 0002#1-core-principle-verify-what-justifies-unsafe-and-security-not-the-entire-js-library — Target 2 verifier soundness

use crate::format::{
    EXC_SIZE, FUNC_DEBUG_ENTRY_SIZE, FUNC_META_SIZE, HEADER_SIZE, IBC_FLAG_DEBUG_FUNC_FILE,
    IBC_FLAG_HAS_DEBUG, IBC_MAGIC, IBC_VERSION, IbcHeader, LEGACY_FUNC_DEBUG_ENTRY_SIZE,
    LINE_ENTRY_SIZE, ModuleView, rd_u16, rd_u32,
};
use crate::manifest::{IBC_FLAG_CAP_MANIFEST, verify_cap_manifest};
use crate::opcode::Opcode;
use crate::spec::OperandKind;
pub use crate::verify_core::is_allowed_call_builtin;
use crate::verify_core::{
    CellCheckResult, JsValCheckResult, RegType, UpvalDemands, UpvalMask, check_builtin_window,
    check_call_window, check_cell_operand_kind, check_exc_handler_bounds, check_js_val_operand_kind,
    check_jump_target_in_bounds, check_num_regs_and_params, check_reg_in_bounds, check_table_range,
    is_valid_put_own_by_slot_obj, join_reg_type_core,
};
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

    let known_flags = IBC_FLAG_HAS_DEBUG | IBC_FLAG_DEBUG_FUNC_FILE | IBC_FLAG_CAP_MANIFEST;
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
    check_range(
        bytes.len(),
        header.strings_off,
        header.num_strings,
        16,
        "strings",
    )?;
    check_range(
        bytes.len(),
        header.consts_off,
        header.num_consts,
        8,
        "consts",
    )?;
    check_range(
        bytes.len(),
        header.obj_tmpls_off,
        header.num_obj_tmpls,
        4,
        "obj_tmpls",
    )?;
    check_range(
        bytes.len(),
        header.arr_tmpls_off,
        header.num_arr_tmpls,
        4,
        "arr_tmpls",
    )?;
    check_range(
        bytes.len(),
        header.funcs_off,
        header.num_functions,
        FUNC_META_SIZE,
        "funcs",
    )?;
    check_range(bytes.len(), header.code_off, header.code_len, 1, "code")?;
    check_range(bytes.len(), header.exc_off, header.num_exc, EXC_SIZE, "exc")?;

    let has_debug = (header.flags & IBC_FLAG_HAS_DEBUG) != 0;
    let has_func_file = (header.flags & IBC_FLAG_DEBUG_FUNC_FILE) != 0;
    let has_cap_manifest = (header.flags & IBC_FLAG_CAP_MANIFEST) != 0;
    if has_func_file && !has_debug {
        return Err(VerifyError::new(
            "debug.flags",
            "IBC_FLAG_DEBUG_FUNC_FILE requires IBC_FLAG_HAS_DEBUG",
        ));
    }
    let funcs_end = (header.funcs_off as usize)
        .checked_add(
            (header.num_functions as usize)
                .checked_mul(FUNC_META_SIZE)
                .ok_or_else(|| VerifyError::new("debug.overflow", "debug offset overflow"))?,
        )
        .ok_or_else(|| VerifyError::new("debug.overflow", "debug offset overflow"))?;
    let mut section_end = funcs_end;
    if has_debug {
        let debug_off = funcs_end;
        let debug_hdr = bytes
            .get(debug_off..debug_off.saturating_add(8))
            .ok_or_else(|| {
                VerifyError::new("debug.truncated", "debug header exceeds file length")
            })?;
        let src_id = rd_u32(debug_hdr, 0);
        let num_entries = rd_u32(debug_hdr, 4);
        if src_id != u32::MAX && src_id >= header.num_strings {
            return Err(VerifyError::new(
                "debug.source_file",
                "debug source file string id out of bounds",
            ));
        }
        let stride = if has_func_file {
            FUNC_DEBUG_ENTRY_SIZE
        } else {
            LEGACY_FUNC_DEBUG_ENTRY_SIZE
        };
        let idx_off = debug_off + 8;
        let idx_len = (header.num_functions as usize)
            .checked_mul(stride)
            .ok_or_else(|| VerifyError::new("debug.overflow", "debug index size overflow"))?;
        let entries_off = idx_off
            .checked_add(idx_len)
            .ok_or_else(|| VerifyError::new("debug.overflow", "debug entries offset overflow"))?;
        let entries_len = (num_entries as usize)
            .checked_mul(LINE_ENTRY_SIZE)
            .ok_or_else(|| VerifyError::new("debug.overflow", "debug entries size overflow"))?;
        let debug_end = entries_off
            .checked_add(entries_len)
            .ok_or_else(|| VerifyError::new("debug.overflow", "debug section end overflow"))?;
        if debug_end > bytes.len() {
            return Err(VerifyError::new(
                "debug.bounds",
                "debug line table exceeds file length",
            ));
        }
        if has_func_file {
            for fn_id in 0..header.num_functions as usize {
                let entry_off = idx_off + fn_id * FUNC_DEBUG_ENTRY_SIZE;
                let raw_src = rd_u32(bytes, entry_off + 8);
                if raw_src > header.num_strings {
                    return Err(VerifyError::new(
                        "debug.func_source_file",
                        "debug per-function source file string id out of bounds",
                    ));
                }
            }
        }
        section_end = debug_end;
    }
    if has_cap_manifest {
        verify_cap_manifest(bytes, section_end)?;
    }

    let view = ModuleView { bytes, header };
    for sid in 0..header.num_strings {
        let se = view.string_entry(sid).ok_or_else(|| {
            VerifyError::new(
                "strings.entry",
                format!("string table entry {sid} out of bounds or invalid"),
            )
        })?;
        if se.is_two_byte && !se.raw.len().is_multiple_of(2) {
            return Err(VerifyError::new(
                "strings.utf16_align",
                format!("UTF-16 string #{sid} has odd byte length"),
            ));
        }
    }
    for oid in 0..header.num_obj_tmpls {
        let oid16 = u16::try_from(oid)
            .map_err(|_| VerifyError::new("obj_tmpls.count", "num_obj_tmpls exceeds u16::MAX"))?;
        view.validate_obj_template(oid16)
            .map_err(|kind| VerifyError::new(kind, format!("object template {oid} invalid")))?;
    }
    for aid in 0..header.num_arr_tmpls {
        let aid16 = u16::try_from(aid)
            .map_err(|_| VerifyError::new("arr_tmpls.count", "num_arr_tmpls exceeds u16::MAX"))?;
        view.validate_arr_template(aid16)
            .map_err(|kind| VerifyError::new(kind, format!("array template {aid} invalid")))?;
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
    if check_table_range(total, off, count, stride).is_none() {
        let overflow = (count as usize)
            .checked_mul(stride)
            .and_then(|span| (off as usize).checked_add(span))
            .is_none();
        if overflow {
            return Err(VerifyError::new(
                "header.overflow",
                format!("{name} size overflow"),
            ));
        }
        return Err(VerifyError::new(
            "header.bounds",
            format!("{name} table exceeds file length"),
        ));
    }
    Ok(())
}

/// Per-module memoization cache for converged child `UpvalDemands` across repeated
/// `verify_function_cached` calls on the same immutable `.ibc` module.
///
/// @ref LLP 0007.012#23-per-module-upvaldemands-cache--sparse-bitset-dataflow-verifyrs-modules_rtrs — per-module UpvalDemands cache & sparse RegState
#[derive(Debug, Default, Clone)]
pub struct VerifyCache {
    demands: Vec<Option<UpvalDemands>>,
}

impl VerifyCache {
    pub fn new(num_functions: usize) -> Self {
        Self {
            demands: vec![None; num_functions],
        }
    }

    #[inline]
    fn get(&self, fn_id: u32) -> Option<UpvalDemands> {
        self.demands.get(fn_id as usize).copied().flatten()
    }

    #[inline]
    fn set(&mut self, fn_id: u32, d: UpvalDemands) {
        let idx = fn_id as usize;
        if idx >= self.demands.len() {
            self.demands.resize(idx + 1, None);
        }
        self.demands[idx] = Some(d);
    }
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
    verify_heap_operands(module, func_id, &decoded, None)?;
    Ok(())
}

/// Like [`verify_function`], but reuses converged child-closure `UpvalDemands` in `cache`
/// across functions within the same immutable `.ibc` module (eliminating O(depth * N)
/// re-decoding of nested closures while preserving identical accept/reject semantics).
pub fn verify_function_cached(
    module: &ModuleView<'_>,
    func_id: u32,
    cache: &mut VerifyCache,
) -> Result<(), VerifyError> {
    let decoded = verify_function_structure(module, func_id)?;
    verify_heap_operands(module, func_id, &decoded, Some(cache))?;
    Ok(())
}

struct DecodedFunction {
    num_regs: usize,
    num_upvalues: u16,
    needs_type_analysis: bool,
    has_jumps: bool,
    num_leaders: usize,
    inst_pcs: Vec<u32>,
    pc_to_idx: Vec<u32>,
    leader_id: Vec<u32>,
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
    if !check_num_regs_and_params(meta.num_regs, meta.num_params) {
        if meta.num_regs == 0 || meta.num_regs > 256 {
            return Err(VerifyError::new("func.regs", "num_regs must be in 1..=256"));
        }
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
    let mut inst_pcs: Vec<u32> = Vec::with_capacity(code.len() / 3 + 1);
    let mut closure_targets = Vec::new();
    let mut jumps: Vec<(usize, isize)> = Vec::new();
    let mut pc = 0usize;
    let mut last_op = Opcode::RetUndef;
    let mut needs_type_analysis = false;
    let nr = meta.num_regs as usize;

    let chk_reg = |r: u8, pc: usize| -> Result<(), VerifyError> {
        if check_reg_in_bounds(r, nr) { Ok(()) } else {
            Err(VerifyError::new("inst.reg", format!("fn {func_id} pc {pc}: reg r{r} >= num_regs {nr}")))
        }
    };

    while pc < code.len() {
        pc_to_idx[pc] = inst_pcs.len() as u32;
        inst_pcs.push(pc as u32);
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
                    // Call window uses base (callee), base+1 (this), base+2..base+2+argc (args)
                    if !check_call_window(ins[off], ins[off + 1], nr) {
                        return Err(VerifyError::new(
                            "inst.call_window",
                            format!("fn {func_id} pc {pc}: call window overflows num_regs {nr}"),
                        ));
                    }
                }
                OperandKind::BuiltinBase => {
                    if !check_builtin_window(ins[off], ins[off + 1], nr) {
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
                OperandKind::StrU32 => {
                    if rd_u32(ins, off) >= module.header.num_strings {
                        return Err(VerifyError::new("inst.str", "string id out of bounds"));
                    }
                }
                OperandKind::AtomU16 => {
                    if (rd_u16(ins, off) as u32) >= module.header.num_strings {
                        return Err(VerifyError::new("inst.atom", "property atom out of bounds"));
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
                OperandKind::ArrTmplU16 => {
                    if (rd_u16(ins, off) as u32) >= module.header.num_arr_tmpls {
                        return Err(VerifyError::new(
                            "inst.arr_tmpl",
                            "arr template out of bounds",
                        ));
                    }
                }
                OperandKind::FuncU16 => {
                    let target_fn = rd_u16(ins, off) as u32;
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
                        Opcode::NewClosure1 if target_meta.num_upvalues > 1 => {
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
                OperandKind::U8 | OperandKind::I8 | OperandKind::U16 | OperandKind::I32 => {}
            }
        }
        // @ref LLP 0007.011#23-sound-bytecode-verifier-fast-path--flat-dataflow-storage-cratesibex-bcsrcverifyrs — skip dataflow on pure leaf functions
        if matches!(
            op,
            Opcode::PutOwnBySlot
                | Opcode::NewCell
                | Opcode::LoadCell
                | Opcode::StoreCell
                | Opcode::GetUpval
                | Opcode::NewClosure
                | Opcode::NewClosure1
                | Opcode::SetClosureUpval
        ) {
            needs_type_analysis = true;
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
            if bid == 405 {
                needs_type_analysis = true;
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

    let mut leader_id = vec![u32::MAX; inst_pcs.len()];
    let mut num_leaders = 0usize;
    let mut mark_leader = |idx: usize| {
        if leader_id[idx] == u32::MAX {
            leader_id[idx] = num_leaders as u32;
            num_leaders += 1;
        }
    };
    if !inst_pcs.is_empty() {
        mark_leader(0);
    }

    // Pass 2: verify every jump target lands on an instruction boundary.
    let has_jumps = !jumps.is_empty();
    for (src, rel) in jumps {
        let Some(tgt) = check_jump_target_in_bounds(src, rel, code.len()) else {
            return Err(VerifyError::new(
                "inst.jump_target",
                format!("fn {func_id} pc {src}: invalid jump target"),
            ));
        };
        if pc_to_idx[tgt] == u32::MAX {
            return Err(VerifyError::new(
                "inst.jump_target",
                format!("fn {func_id} pc {src}: invalid jump target {tgt}"),
            ));
        }
        mark_leader(pc_to_idx[tgt] as usize);
    }

    // Pass 3: verify exception handlers.
    let exc_end = (meta.exc_start as u64) + (meta.exc_count as u64);
    if exc_end > (module.header.num_exc as u64) {
        return Err(VerifyError::new(
            "func.exc",
            "exception handler range out of bounds",
        ));
    }
    let mut handlers = Vec::with_capacity(meta.exc_count as usize);
    for i in 0..meta.exc_count {
        let h = module
            .exception_handler(meta.exc_start + (i as u32))
            .ok_or_else(|| VerifyError::new("func.exc", "missing handler"))?;
        let s = h.try_start as usize;
        let e = h.try_end as usize;
        let hp = h.handler_pc as usize;
        let exc_reg_u8 = u8::try_from(h.exc_reg).ok().filter(|&r| (r as usize) < nr);
        let Some(exc_reg) = exc_reg_u8 else {
            return Err(VerifyError::new(
                "func.exc",
                "exception register out of bounds",
            ));
        };
        if !check_exc_handler_bounds(s, e, hp, code.len(), exc_reg, nr)
            || pc_to_idx[s] == u32::MAX
            || (e < code.len() && pc_to_idx[e] == u32::MAX)
            || pc_to_idx[hp] == u32::MAX
        {
            return Err(VerifyError::new(
                "func.exc",
                "invalid exception handler offsets",
            ));
        }
        let hidx = pc_to_idx[hp] as usize;
        mark_leader(hidx);
        handlers.push((s, e, hidx, exc_reg));
    }

    Ok(DecodedFunction {
        num_regs: nr,
        num_upvalues: meta.num_upvalues,
        needs_type_analysis,
        has_jumps,
        num_leaders,
        inst_pcs,
        pc_to_idx,
        leader_id,
        closure_targets,
        handlers,
    })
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
    let a_init = match a {
        RegType::Closure {
            fn_id, cell_init, ..
        } => is_closure_initialized(fn_id, cell_init, child_demands),
        _ => true,
    };
    let b_init = match b {
        RegType::Closure {
            fn_id, cell_init, ..
        } => is_closure_initialized(fn_id, cell_init, child_demands),
        _ => true,
    };
    join_reg_type_core(a, b, a_init, b_init)
}

fn op_can_throw_catchable(op: Opcode) -> bool {
    !matches!(
        op,
        Opcode::LoadUndef
            | Opcode::LoadNull
            | Opcode::LoadTrue
            | Opcode::LoadFalse
            | Opcode::LoadZero
            | Opcode::LoadThis
            | Opcode::LoadI8
            | Opcode::LoadI32
            | Opcode::LoadConstF64
            | Opcode::LoadStr
            | Opcode::LoadGlobal
            | Opcode::Mov
            | Opcode::Jmp
            | Opcode::Jmp32
            | Opcode::JTrue
            | Opcode::JFalse
            | Opcode::Ret
            | Opcode::RetUndef
            | Opcode::LoadCell
            | Opcode::StoreCell
            | Opcode::GetUpval
            | Opcode::SetClosureUpval
            | Opcode::NewCell
            | Opcode::NewClosure
            | Opcode::NewClosure1
    )
}

/// Pass 4: Prove heap-operand and closure-layout invariants across all reachable paths.
fn verify_heap_operands(
    module: &ModuleView<'_>,
    func_id: u32,
    decoded: &DecodedFunction,
    mut cache: Option<&mut VerifyCache>,
) -> Result<(), VerifyError> {
    if !decoded.needs_type_analysis {
        if decoded.num_upvalues > 0
            && let Some(c) = cache.as_deref_mut()
        {
            c.set(func_id, UpvalDemands::default());
        }
        return Ok(());
    }
    let mut child_demands: HashMap<u32, UpvalDemands> = HashMap::new();
    let mut scratch = AnalyzeScratch::default();
    if !decoded.closure_targets.is_empty() {
        // Discover reachable uncached closure targets that declare upvalues and compute their
        // upvalue-kind demands to a monotone fixpoint using a bottom-up dependency worklist.
        let mut target_decoded: HashMap<u32, DecodedFunction> = HashMap::new();
        let mut dependents: HashMap<u32, Vec<u32>> = HashMap::new();
        let mut reaches_root = false;
        let mut queue: VecDeque<u32> = VecDeque::new();
        for &tid in &decoded.closure_targets {
            if tid == func_id {
                reaches_root = true;
                if decoded.num_upvalues > 0 {
                    dependents.entry(func_id).or_default().push(func_id);
                }
                continue;
            }
            if !module.function_meta(tid).is_some_and(|m| m.num_upvalues > 0) {
                continue;
            }
            if decoded.num_upvalues > 0 {
                dependents.entry(tid).or_default().push(func_id);
            }
            if let Some(d) = cache.as_deref().and_then(|c| c.get(tid)) {
                child_demands.insert(tid, d);
            } else {
                queue.push_back(tid);
            }
        }
        while let Some(tid) = queue.pop_front() {
            if tid == func_id {
                reaches_root = true;
                continue;
            }
            if target_decoded.contains_key(&tid) || child_demands.contains_key(&tid) {
                continue;
            }
            let td = verify_function_structure(module, tid)?;
            for &sub in &td.closure_targets {
                if sub == func_id {
                    reaches_root = true;
                    dependents.entry(func_id).or_default().push(tid);
                } else if module.function_meta(sub).is_some_and(|m| m.num_upvalues > 0) {
                    dependents.entry(sub).or_default().push(tid);
                    if !target_decoded.contains_key(&sub) && !child_demands.contains_key(&sub) {
                        if let Some(d) = cache.as_deref().and_then(|c| c.get(sub)) {
                            child_demands.insert(sub, d);
                        } else {
                            queue.push_back(sub);
                        }
                    }
                }
            }
            target_decoded.insert(tid, td);
        }

        // Worklist fixpoint seeded in reverse fn_id order (inner closures first -> 1 pass on DAGs).
        if !target_decoded.is_empty() || (decoded.num_upvalues > 0 && reaches_root) {
            let mut ids: Vec<u32> = target_decoded.keys().copied().collect();
            ids.sort_unstable_by(|a, b| b.cmp(a));
            if decoded.num_upvalues > 0 && reaches_root {
                ids.push(func_id);
            }
            let mut wl: VecDeque<u32> = VecDeque::with_capacity(ids.len());
            let mut in_wl: HashMap<u32, bool> = HashMap::with_capacity(ids.len());
            for &id in &ids {
                wl.push_back(id);
                in_wl.insert(id, true);
            }
            while let Some(id) = wl.pop_front() {
                in_wl.insert(id, false);
                let d = if id == func_id { decoded } else { &target_decoded[&id] };
                let cur = analyze_fn_types(module, id, d, &child_demands, false, &mut scratch)?;
                let prev = child_demands.get(&id).copied().unwrap_or_default();
                let next = prev.union(cur);
                if !next.cell.bitand(next.value).is_empty() {
                    return Err(VerifyError::new(
                        "inst.upval_type",
                        format!("fn {id}: upvalue demanded as both cell and value"),
                    ));
                }
                if next != prev {
                    child_demands.insert(id, next);
                    if let Some(deps) = dependents.get(&id) {
                        for &dep in deps {
                            if !in_wl.get(&dep).copied().unwrap_or(false) {
                                in_wl.insert(dep, true);
                                wl.push_back(dep);
                            }
                        }
                    }
                }
            }
            if !reaches_root
                && let Some(c) = cache.as_deref_mut()
            {
                for &tid in target_decoded.keys() {
                    c.set(tid, child_demands.get(&tid).copied().unwrap_or_default());
                }
            }
        }
    }

    let my_demands = analyze_fn_types(module, func_id, decoded, &child_demands, true, &mut scratch)?;
    if decoded.num_upvalues > 0
        && let Some(c) = cache
    {
        c.set(func_id, my_demands);
    }
    Ok(())
}

#[derive(Default)]
struct AnalyzeScratch {
    leader_states: Vec<RegType>,
    leader_non_any: Vec<[u64; 4]>,
    leader_visited: Vec<bool>,
    in_worklist: Vec<bool>,
    worklist: VecDeque<usize>,
    state_regs: Vec<RegType>,
}

struct RegState<'a> {
    regs: &'a mut [RegType],
    non_any: [u64; 4],
}

impl<'a> RegState<'a> {
    fn reset(buf: &'a mut Vec<RegType>, nr: usize) -> Self {
        buf.clear();
        buf.resize(nr, RegType::Any);
        Self { regs: buf.as_mut_slice(), non_any: [0; 4] }
    }
    #[inline(always)]
    fn get(&self, r: usize) -> RegType { self.regs[r] }
    #[inline(always)]
    fn set(&mut self, r: usize, ty: RegType) {
        self.regs[r] = ty;
        let bit = 1u64 << (r & 63);
        if matches!(ty, RegType::Any) { self.non_any[r >> 6] &= !bit; } else { self.non_any[r >> 6] |= bit; }
    }
    #[inline(always)]
    fn load_from(&mut self, src: &[RegType], src_mask: [u64; 4]) {
        for (w, &sm) in src_mask.iter().enumerate() {
            let mut clear = self.non_any[w] & !sm;
            while clear != 0 { self.regs[(w << 6) | (clear.trailing_zeros() as usize)] = RegType::Any; clear &= clear - 1; }
            let mut copy = sm;
            while copy != 0 { let r = (w << 6) | (copy.trailing_zeros() as usize); self.regs[r] = src[r]; copy &= copy - 1; }
            self.non_any[w] = sm;
        }
    }
}

fn analyze_fn_types(
    module: &ModuleView<'_>,
    func_id: u32,
    decoded: &DecodedFunction,
    child_demands: &HashMap<u32, UpvalDemands>,
    enforce_complete: bool,
    scratch: &mut AnalyzeScratch,
) -> Result<UpvalDemands, VerifyError> {
    if !decoded.needs_type_analysis {
        return Ok(UpvalDemands::default());
    }
    let meta = module
        .function_meta(func_id)
        .ok_or_else(|| VerifyError::new("func.id", format!("bad function id {func_id}")))?;
    let code = module
        .function_code(&meta)
        .ok_or_else(|| VerifyError::new("func.code", "code range out of bounds"))?;

    let n_insts = decoded.inst_pcs.len();
    let nr = decoded.num_regs;
    let nl = decoded.num_leaders;
    let single_block = !decoded.has_jumps && decoded.handlers.is_empty();
    let leader_states = &mut scratch.leader_states;
    let leader_non_any = &mut scratch.leader_non_any;
    let leader_visited = &mut scratch.leader_visited;
    let in_worklist = &mut scratch.in_worklist;
    let worklist = &mut scratch.worklist;
    worklist.clear();
    if !single_block {
        leader_states.clear();
        leader_states.resize(nl * nr, RegType::Any);
        leader_non_any.clear();
        leader_non_any.resize(nl, [0; 4]);
        leader_visited.clear();
        leader_visited.resize(nl, false);
        in_worklist.clear();
        in_worklist.resize(nl, false);
        leader_visited[0] = true;
        in_worklist[0] = true;
    }
    worklist.push_back(0usize);
    let mut my_demands = UpvalDemands::default();
    let mut state = RegState::reset(&mut scratch.state_regs, nr);

    let join_into = |target_idx: usize,
                     incoming: &RegState,
                     leader_states: &mut [RegType],
                     leader_non_any: &mut [[u64; 4]],
                     leader_visited: &mut [bool],
                     in_worklist: &mut [bool],
                     worklist: &mut VecDeque<usize>| {
        debug_assert!(!single_block, "join_into called on single_block function");
        let lid = decoded.leader_id[target_idx] as usize;
        let base = lid * nr;
        let dst = &mut leader_states[base..base + nr];
        if !leader_visited[lid] {
            leader_visited[lid] = true;
            leader_non_any[lid] = incoming.non_any;
            for w in 0..4 {
                let mut m = incoming.non_any[w];
                while m != 0 { let r = (w << 6) | (m.trailing_zeros() as usize); dst[r] = incoming.regs[r]; m &= m - 1; }
            }
            if !in_worklist[lid] {
                in_worklist[lid] = true;
                worklist.push_back(target_idx);
            }
        } else {
            let dst_mask = &mut leader_non_any[lid];
            let mut changed = false;
            for (w, dm) in dst_mask.iter_mut().enumerate() {
                let mut active = *dm | incoming.non_any[w];
                while active != 0 {
                    let b = active.trailing_zeros() as usize;
                    let r = (w << 6) | b;
                    let joined = join_reg_type(dst[r], incoming.regs[r], child_demands);
                    if joined != dst[r] {
                        dst[r] = joined;
                        if matches!(joined, RegType::Any) {
                            *dm &= !(1u64 << b);
                        } else {
                            *dm |= 1u64 << b;
                        }
                        changed = true;
                    }
                    active &= active - 1;
                }
            }
            if changed && !in_worklist[lid] {
                in_worklist[lid] = true;
                worklist.push_back(target_idx);
            }
        }
    };

    while let Some(mut idx) = worklist.pop_front() {
        if !single_block {
            let lid = decoded.leader_id[idx] as usize;
            in_worklist[lid] = false;
            let base = lid * nr;
            state.load_from(&leader_states[base..base + nr], leader_non_any[lid]);
        }
        loop {
            let pc = decoded.inst_pcs[idx] as usize;
            let op = Opcode::from_u8(code[pc]).unwrap();
            let len = op.byte_len();
            let ins = &code[pc..pc + len];

            // Propagate exception edges from pre-instruction state for instructions that can
            // throw a catchable JS exception. Strictly infallible opcodes (e.g. GetUpval,
            // SetClosureUpval, Mov, Load*, Jmp*) cannot enter a catch handler mid-initialization.
            if !decoded.handlers.is_empty() && op_can_throw_catchable(op) {
                for &(ts, te, hidx, exc_reg) in &decoded.handlers {
                    if pc >= ts && pc < te {
                        let prev = state.get(exc_reg as usize);
                        state.set(exc_reg as usize, RegType::Any);
                        join_into(
                            hidx,
                            &state,
                            leader_states,
                            leader_non_any,
                            leader_visited,
                            in_worklist,
                            worklist,
                        );
                        state.set(exc_reg as usize, prev);
                    }
                }
            }

            let check_js_val = |ty: RegType,
                                demands: &mut UpvalDemands|
             -> Result<(), VerifyError> {
                let closure_init = match ty {
                    RegType::Closure {
                        fn_id: cfn,
                        cell_init,
                        ..
                    } => is_closure_initialized(cfn, cell_init, child_demands),
                    _ => true,
                };
                match check_js_val_operand_kind(ty, demands.cell, enforce_complete, closure_init) {
                    JsValCheckResult::Ok => Ok(()),
                    JsValCheckResult::DemandUpvalValue(u) => {
                        demands.value.set(u);
                        Ok(())
                    }
                    JsValCheckResult::DemandUpvalValues(m) => {
                        demands.value = demands.value.bitor(m);
                        Ok(())
                    }
                    JsValCheckResult::UpvalConflict(u) => Err(VerifyError::new(
                        "inst.upval_type",
                        format!("fn {func_id} pc {pc}: upval {u} used as both cell and value"),
                    )),
                    JsValCheckResult::UpvalMaskConflict => Err(VerifyError::new(
                        "inst.upval_type",
                        format!("fn {func_id} pc {pc}: merged upvalue used as both cell and value"),
                    )),
                    JsValCheckResult::CellEscape => Err(VerifyError::new(
                        "inst.cell_escape",
                        format!("fn {func_id} pc {pc}: UpvalCell cannot be used as a JS value"),
                    )),
                    JsValCheckResult::ClosureUninit => Err(VerifyError::new(
                        "inst.closure_uninit",
                        format!("fn {func_id} pc {pc}: uninitialized closure escaped"),
                    )),
                    JsValCheckResult::ClosureMissingCells(cfn) => Err(VerifyError::new(
                        "inst.closure_uninit",
                        format!("fn {func_id} pc {pc}: closure for fn {cfn} missing cell upvalues"),
                    )),
                }
            };

            let check_cell = |ty: RegType, demands: &mut UpvalDemands| -> Result<(), VerifyError> {
                match check_cell_operand_kind(ty, demands.value) {
                    CellCheckResult::OkCell => Ok(()),
                    CellCheckResult::DemandUpvalCell(u) => {
                        demands.cell.set(u);
                        Ok(())
                    }
                    CellCheckResult::UpvalConflict(u) => Err(VerifyError::new(
                        "inst.upval_type",
                        format!("fn {func_id} pc {pc}: upval {u} used as both cell and value"),
                    )),
                    CellCheckResult::WrongType => Err(VerifyError::new(
                        "inst.cell_type",
                        format!("fn {func_id} pc {pc}: expected UpvalCell operand"),
                    )),
                }
            };

            let check_not_uninit = |ty: RegType| -> Result<(), VerifyError> {
                match ty {
                    RegType::Conflict => Err(VerifyError::new(
                        "inst.cell_escape",
                        format!("fn {func_id} pc {pc}: conflicting cell/value type cannot be captured"),
                    )),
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
                    check_js_val(state.get(ins[1] as usize), &mut my_demands)?;
                    falls_through = false;
                }
                Opcode::LoadUndef
                | Opcode::LoadNull
                | Opcode::LoadTrue
                | Opcode::LoadFalse
                | Opcode::LoadZero
                | Opcode::LoadThis
                | Opcode::LoadI8
                | Opcode::LoadI32
                | Opcode::LoadConstF64
                | Opcode::GetGlobalById => {
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::LoadStr => {
                    state.set(ins[1] as usize, RegType::ConstStr(rd_u32(ins, 2)));
                }
                Opcode::LoadGlobal
                | Opcode::NewArray
                | Opcode::NewArrayWithBuffer => {
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::NewRestArray => {
                    // NewRestArray reads incoming frame slots `fp->regs[start..fp->argc]`, where
                    // `argc` can exceed `num_params` and reach any frame register >= `start`.
                    // Prove no `UpvalCell` or uninitialized closure can leak into the rest array.
                    let start = (ins[2] as usize).min(decoded.num_regs);
                    for &ty in &state.regs[start..decoded.num_regs] {
                        check_js_val(ty, &mut my_demands)?;
                    }
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::NewObject | Opcode::NewObjectWithBuffer => {
                    state.set(ins[1] as usize, RegType::Object);
                }
                Opcode::NewObjectWithProto => {
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    state.set(ins[1] as usize, RegType::Object);
                }
                Opcode::Mov => {
                    let src_ty = state.get(ins[2] as usize);
                    state.set(ins[1] as usize, src_ty);
                }
                Opcode::Neg
                | Opcode::BitNot
                | Opcode::Not
                | Opcode::TypeOf
                | Opcode::GetLength
                | Opcode::AddI8N
                | Opcode::BitAndI8N | Opcode::ShlI8 | Opcode::ShrI8 | Opcode::UShrI8 | Opcode::BitAndU16N
                | Opcode::GetById
                | Opcode::DeleteById => {
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::ArrayPush | Opcode::PutById => {
                    check_js_val(state.get(ins[1] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                }
                Opcode::PutGlobalById => {
                    check_js_val(state.get(ins[1] as usize), &mut my_demands)?;
                }
                Opcode::PutOwnBySlot => {
                    let obj_ty = state.get(ins[1] as usize);
                    if !is_valid_put_own_by_slot_obj(obj_ty) {
                        return Err(VerifyError::new(
                            "inst.object_type",
                            format!(
                                "fn {func_id} pc {pc}: PutOwnBySlot requires verified ordinary object"
                            ),
                        ));
                    }
                    check_js_val(state.get(ins[3] as usize), &mut my_demands)?;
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
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[3] as usize), &mut my_demands)?;
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::PutByVal => {
                    check_js_val(state.get(ins[1] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[3] as usize), &mut my_demands)?;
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
                Opcode::JTrue | Opcode::JFalse => {
                    check_js_val(state.get(ins[1] as usize), &mut my_demands)?;
                    let rel = i16::from_le_bytes([ins[2], ins[3]]) as isize;
                    let tgt = ((pc as isize) + rel) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                }
                Opcode::JLess | Opcode::JLessN | Opcode::JLeN | Opcode::JStrictEq | Opcode::JStrictNeq => {
                    check_js_val(state.get(ins[1] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    let tgt = ((pc as isize) + i16::from_le_bytes([ins[3], ins[4]]) as isize) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                }
                Opcode::JStrictEqI8 | Opcode::JStrictNeqI8 => {
                    check_js_val(state.get(ins[1] as usize), &mut my_demands)?;
                    let tgt = ((pc as isize) + i16::from_le_bytes([ins[3], ins[4]]) as isize) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                }
                Opcode::IncAndJLessN => {
                    check_js_val(state.get(ins[1] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    state.set(ins[1] as usize, RegType::Any);
                    let rel = i16::from_le_bytes([ins[3], ins[4]]) as isize;
                    let tgt = ((pc as isize) + rel) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                }
                Opcode::NewCell => {
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    state.set(ins[1] as usize, RegType::Cell);
                }
                Opcode::LoadCell => {
                    check_cell(state.get(ins[2] as usize), &mut my_demands)?;
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::StoreCell => {
                    check_cell(state.get(ins[1] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                }
                Opcode::GetUpval => {
                    state.set(ins[1] as usize, RegType::Upval(ins[2]));
                }
                Opcode::NewClosure => {
                    let target_fn = rd_u16(ins, 2) as u32;
                    let nuv = ins[4];
                    state.set(
                        ins[1] as usize,
                        RegType::Closure {
                            fn_id: target_fn,
                            nuv,
                            cell_init: UpvalMask::default(),
                        },
                    );
                }
                Opcode::NewClosure1 => {
                    let target_fn = rd_u16(ins, 2) as u32;
                    let uv_ty = state.get(ins[4] as usize);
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
                    state.set(
                        ins[1] as usize,
                        RegType::Closure {
                            fn_id: target_fn,
                            nuv: 1,
                            cell_init,
                        },
                    );
                }
                Opcode::SetClosureUpval => {
                    let cl_r = ins[1] as usize;
                    let uv_idx = ins[2];
                    let val_ty = state.get(ins[3] as usize);
                    match state.get(cl_r) {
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
                            state.set(
                                cl_r,
                                RegType::Closure {
                                    fn_id: target_fn,
                                    nuv,
                                    cell_init,
                                },
                            );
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
                    for &ty in &state.regs[base..base + 2 + argc] {
                        check_js_val(ty, &mut my_demands)?;
                    }
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::Call0 | Opcode::CallProp0 => {
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::Call1 | Opcode::CallProp1 => {
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[3] as usize), &mut my_demands)?;
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::Call2 | Opcode::CallProp2 => {
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[3] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[4] as usize), &mut my_demands)?;
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::Call3 => {
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[3] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[4] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[5] as usize), &mut my_demands)?;
                    state.set(ins[1] as usize, RegType::Any);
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
                            (state.get(base), state.get(base + 1))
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
                        for &ty in &state.regs[0..decoded.num_regs] {
                            check_js_val(ty, &mut my_demands)?;
                        }
                    }
                    for &ty in &state.regs[base..base + argc] {
                        check_js_val(ty, &mut my_demands)?;
                    }
                    state.set(ins[1] as usize, RegType::Any);
                }
            }

            if let Some(tidx) = jump_target {
                join_into(
                    tidx,
                    &state,
                    leader_states,
                    leader_non_any,
                    leader_visited,
                    in_worklist,
                    worklist,
                );
            }
            if falls_through && idx + 1 < n_insts {
                let next_idx = idx + 1;
                if decoded.leader_id[next_idx] != u32::MAX {
                    join_into(
                        next_idx,
                        &state,
                        leader_states,
                        leader_non_any,
                        leader_visited,
                        in_worklist,
                        worklist,
                    );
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
