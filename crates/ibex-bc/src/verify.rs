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
        let debug_hdr = bytes.get(debug_off..debug_off.saturating_add(8)).ok_or_else(|| {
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
        if view.string_entry(sid).is_none() {
            return Err(VerifyError::new(
                "strings.entry",
                format!("string table entry {sid} out of bounds or invalid"),
            ));
        }
    }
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
    pc_to_idx: HashMap<usize, usize>,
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
    if meta.num_regs == 0 || meta.num_regs > 256 {
        return Err(VerifyError::new("func.regs", "num_regs must be in 1..=256"));
    }
    if meta.num_params > meta.num_regs {
        return Err(VerifyError::new("func.params", "num_params exceeds num_regs"));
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
    let mut is_boundary = vec![false; code.len()];
    let mut inst_pcs = Vec::new();
    let mut pc_to_idx = HashMap::new();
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
        is_boundary[pc] = true;
        pc_to_idx.insert(pc, inst_pcs.len());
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
                        return Err(VerifyError::new("inst.upval", "upvalue index out of bounds"));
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
    let mut handlers = Vec::with_capacity(meta.exc_count as usize);
    for i in 0..meta.exc_count {
        let h = module
            .exception_handler(meta.exc_start + (i as u32))
            .ok_or_else(|| VerifyError::new("func.exc", "missing handler"))?;
        let s = h.try_start as usize;
        let e = h.try_end as usize;
        let hp = h.handler_pc as usize;
        if s >= e
            || e > code.len()
            || hp >= code.len()
            || !is_boundary[s]
            || (e < code.len() && !is_boundary[e])
            || !is_boundary[hp]
        {
            return Err(VerifyError::new("func.exc", "invalid exception handler offsets"));
        }
        if (h.exc_reg as usize) >= nr {
            return Err(VerifyError::new("func.exc", "exception register out of bounds"));
        }
        handlers.push((s, e, pc_to_idx[&hp], h.exc_reg as u8));
    }

    Ok(DecodedFunction {
        num_regs: nr,
        num_upvalues: meta.num_upvalues,
        inst_pcs,
        pc_to_idx,
        closure_targets,
        handlers,
    })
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

fn join_reg_type(
    a: RegType,
    b: RegType,
    child_demands: &HashMap<u32, UpvalDemands>,
) -> RegType {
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
                RegType::Object
            } else {
                RegType::UninitClosure
            }
        }
        (RegType::Closure { fn_id, cell_init, .. }, RegType::Object)
        | (RegType::Object, RegType::Closure { fn_id, cell_init, .. }) => {
            if is_closure_initialized(fn_id, cell_init, child_demands) {
                RegType::Object
            } else {
                RegType::UninitClosure
            }
        }
        (RegType::Closure { fn_id, cell_init, .. }, _)
        | (_, RegType::Closure { fn_id, cell_init, .. }) => {
            if is_closure_initialized(fn_id, cell_init, child_demands) {
                RegType::Any
            } else {
                RegType::UninitClosure
            }
        }
        _ => RegType::Any,
    }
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
        let mut queue: VecDeque<u32> = decoded.closure_targets.iter().copied().collect();
        while let Some(tid) = queue.pop_front() {
            if tid == func_id || target_decoded.contains_key(&tid) {
                continue;
            }
            let td = verify_function_structure(module, tid)?;
            for &sub in &td.closure_targets {
                if sub != func_id && !target_decoded.contains_key(&sub) {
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
    // Basic-block leaders: only store `in_states` at entry, jump targets, and exception handlers.
    // Stepping straight-line instructions in-place avoids O(n_insts * num_regs) memory spikes
    // on large bundled `<script>` initializers while keeping dataflow verification bit-identical.
    let mut is_leader = vec![false; n_insts];
    if n_insts > 0 {
        is_leader[0] = true;
    }
    for &(_, _, hidx, _) in &decoded.handlers {
        is_leader[hidx] = true;
    }
    for (i, &pc) in decoded.inst_pcs.iter().enumerate() {
        let op = Opcode::from_u8(code[pc]).unwrap();
        let len = op.byte_len();
        let ins = &code[pc..pc + len];
        let tgt = match op {
            Opcode::Jmp => {
                let rel = i16::from_le_bytes([ins[1], ins[2]]) as isize;
                Some(((pc as isize) + rel) as usize)
            }
            Opcode::Jmp32 => {
                let rel = i32::from_le_bytes([ins[1], ins[2], ins[3], ins[4]]) as isize;
                Some(((pc as isize) + rel) as usize)
            }
            Opcode::JTrue | Opcode::JFalse => {
                let rel = i16::from_le_bytes([ins[2], ins[3]]) as isize;
                Some(((pc as isize) + rel) as usize)
            }
            Opcode::JLess
            | Opcode::JLessN
            | Opcode::JLeN
            | Opcode::JStrictEq
            | Opcode::JStrictNeq
            | Opcode::IncAndJLessN => {
                let rel = i16::from_le_bytes([ins[3], ins[4]]) as isize;
                Some(((pc as isize) + rel) as usize)
            }
            _ => None,
        };
        if let Some(tpc) = tgt {
            is_leader[decoded.pc_to_idx[&tpc]] = true;
        }
        let _ = i;
    }

    let mut in_states: Vec<Option<Vec<RegType>>> = vec![None; n_insts];
    in_states[0] = Some(vec![RegType::Any; decoded.num_regs]);
    let mut worklist = VecDeque::new();
    worklist.push_back(0usize);
    let mut my_demands = UpvalDemands::default();
    let mut exc_scratch: Vec<RegType> = Vec::new();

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
        let mut state = in_states[idx].as_ref().unwrap().clone();
        loop {
            let pc = decoded.inst_pcs[idx];
            let op = Opcode::from_u8(code[pc]).unwrap();
            let len = op.byte_len();
            let ins = &code[pc..pc + len];

            // Propagate exception edges from pre-instruction state.
            for &(ts, te, hidx, exc_reg) in &decoded.handlers {
                if pc >= ts && pc < te {
                    exc_scratch.clear();
                    exc_scratch.extend_from_slice(&state);
                    exc_scratch[exc_reg as usize] = RegType::Any;
                    join_into(hidx, &exc_scratch, &mut in_states, &mut worklist);
                }
            }

        let check_js_val = |ty: RegType, demands: &mut UpvalDemands| -> Result<(), VerifyError> {
            match ty {
                RegType::Any | RegType::Object => Ok(()),
                RegType::Upval(u) => {
                    demands.value.set(u);
                    if demands.cell.contains(u) {
                        return Err(VerifyError::new(
                            "inst.upval_type",
                            format!("fn {func_id} pc {pc}: upval {u} used as both cell and value"),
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
                    if enforce_complete && !is_closure_initialized(cfn, cell_init, child_demands) {
                        return Err(VerifyError::new(
                            "inst.closure_uninit",
                            format!("fn {func_id} pc {pc}: closure for fn {cfn} missing cell upvalues"),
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
                            format!("fn {func_id} pc {pc}: upval {u} used as both cell and value"),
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
                } if enforce_complete && !is_closure_initialized(cfn, cell_init, child_demands) => {
                    Err(VerifyError::new(
                        "inst.closure_uninit",
                        format!("fn {func_id} pc {pc}: closure for fn {cfn} missing cell upvalues"),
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
            | Opcode::LoadThis
            | Opcode::LoadI8
            | Opcode::LoadI32
            | Opcode::LoadConstF64
            | Opcode::LoadStr
            | Opcode::GetGlobalById => {
                state[ins[1] as usize] = RegType::Any;
            }
            Opcode::LoadGlobal
            | Opcode::NewObject
            | Opcode::NewObjectWithBuffer
            | Opcode::NewArray
            | Opcode::NewArrayWithBuffer
            | Opcode::NewRestArray => {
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
            | Opcode::DeleteById => {
                check_js_val(state[ins[2] as usize], &mut my_demands)?;
                state[ins[1] as usize] = RegType::Any;
            }
            Opcode::ArrayPush | Opcode::PutById => {
                check_js_val(state[ins[1] as usize], &mut my_demands)?;
                check_js_val(state[ins[2] as usize], &mut my_demands)?;
            }
            Opcode::PutGlobalById => {
                check_js_val(state[ins[1] as usize], &mut my_demands)?;
            }
            Opcode::PutOwnBySlot => {
                let obj_ty = state[ins[1] as usize];
                match obj_ty {
                    RegType::Object => {}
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
                                format!("fn {func_id} pc {pc}: uninitialized closure in PutOwnBySlot"),
                            ));
                        }
                    }
                    _ => {
                        return Err(VerifyError::new(
                            "inst.object_type",
                            format!("fn {func_id} pc {pc}: PutOwnBySlot requires verified object"),
                        ));
                    }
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
            Opcode::Jmp => {
                let rel = i16::from_le_bytes([ins[1], ins[2]]) as isize;
                let tgt = ((pc as isize) + rel) as usize;
                jump_target = Some(decoded.pc_to_idx[&tgt]);
                falls_through = false;
            }
            Opcode::Jmp32 => {
                let rel = i32::from_le_bytes([ins[1], ins[2], ins[3], ins[4]]) as isize;
                let tgt = ((pc as isize) + rel) as usize;
                jump_target = Some(decoded.pc_to_idx[&tgt]);
                falls_through = false;
            }
            Opcode::JTrue | Opcode::JFalse => {
                check_js_val(state[ins[1] as usize], &mut my_demands)?;
                let rel = i16::from_le_bytes([ins[2], ins[3]]) as isize;
                let tgt = ((pc as isize) + rel) as usize;
                jump_target = Some(decoded.pc_to_idx[&tgt]);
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
                jump_target = Some(decoded.pc_to_idx[&tgt]);
            }
            Opcode::IncAndJLessN => {
                check_js_val(state[ins[1] as usize], &mut my_demands)?;
                check_js_val(state[ins[2] as usize], &mut my_demands)?;
                state[ins[1] as usize] = RegType::Any;
                let rel = i16::from_le_bytes([ins[3], ins[4]]) as isize;
                let tgt = ((pc as isize) + rel) as usize;
                jump_target = Some(decoded.pc_to_idx[&tgt]);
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
            Opcode::NewClosure => {
                let target_fn = rd_u16(ins, 2) as u32;
                let nuv = ins[4];
                state[ins[1] as usize] = RegType::Closure {
                    fn_id: target_fn,
                    nuv,
                    cell_init: UpvalMask::default(),
                };
            }
            Opcode::NewClosure1 => {
                let target_fn = rd_u16(ins, 2) as u32;
                let uv_ty = state[ins[4] as usize];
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
                            format!("fn {func_id} pc {pc}: SetClosureUpval requires verified closure"),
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
            Opcode::CallProp0 => {
                check_js_val(state[ins[2] as usize], &mut my_demands)?;
                state[ins[1] as usize] = RegType::Any;
            }
            Opcode::CallBuiltin => {
                let base = ins[4] as usize;
                let argc = ins[5] as usize;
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
                if is_leader[idx + 1] {
                    join_into(idx + 1, &state, &mut in_states, &mut worklist);
                    break;
                }
                idx += 1;
            } else {
                break;
            }
        }
    }

    Ok(my_demands)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::format::{Emitter, FuncBuild, ModuleBuilder};

    fn build_single_fn(num_regs: u16, num_upvalues: u16, code: Vec<u8>) -> Vec<u8> {
        let mut mb = ModuleBuilder::new();
        let name = mb.intern_string("main");
        let fid = mb.add_function(FuncBuild {
            name_str: name,
            num_regs,
            num_params: 0,
            num_ics: 0,
            num_upvalues,
            flags: 0,
            code,
            handlers: vec![],
        });
        mb.set_entry(fid as u32);
        mb.finish()
    }

    #[test]
    fn rejects_non_cell_operands_for_load_and_store_cell() {
        // LoadCell on plain integer register
        let mut e = Emitter::new();
        e.emit_u8_i8(Opcode::LoadI8, 0, 42);
        e.emit_u8_u8(Opcode::LoadCell, 1, 0);
        e.emit_u8(Opcode::Ret, 1);
        let bytes = build_single_fn(2, 0, e.finish());
        let view = verify_module_header(&bytes).unwrap();
        assert_eq!(verify_function(&view, 0).unwrap_err().kind, "inst.cell_type");

        // StoreCell on plain integer register
        let mut e2 = Emitter::new();
        e2.emit_u8_i8(Opcode::LoadI8, 0, 7);
        e2.emit_u8_u8(Opcode::StoreCell, 0, 0);
        e2.emit_u8(Opcode::Ret, 0);
        let bytes2 = build_single_fn(2, 0, e2.finish());
        let view2 = verify_module_header(&bytes2).unwrap();
        assert_eq!(verify_function(&view2, 0).unwrap_err().kind, "inst.cell_type");

        // Cell leaking directly to Ret
        let mut e3 = Emitter::new();
        e3.emit_u8_i8(Opcode::LoadI8, 0, 7);
        e3.emit_u8_u8(Opcode::NewCell, 1, 0);
        e3.emit_u8(Opcode::Ret, 1);
        let bytes3 = build_single_fn(2, 0, e3.finish());
        let view3 = verify_module_header(&bytes3).unwrap();
        assert_eq!(verify_function(&view3, 0).unwrap_err().kind, "inst.cell_escape");
    }

    #[test]
    fn rejects_invalid_closure_and_put_own_by_slot_operands() {
        // SetClosureUpval on non-closure
        let mut e = Emitter::new();
        e.emit_u8_i8(Opcode::LoadI8, 0, 1);
        e.emit_u8_u8_u8(Opcode::SetClosureUpval, 0, 0, 0);
        e.emit_u8(Opcode::Ret, 0);
        let bytes = build_single_fn(2, 0, e.finish());
        let view = verify_module_header(&bytes).unwrap();
        assert_eq!(verify_function(&view, 0).unwrap_err().kind, "inst.closure_type");

        // PutOwnBySlot on non-object
        let mut e2 = Emitter::new();
        e2.emit_u8_i8(Opcode::LoadI8, 0, 1);
        e2.emit_u8_u8_u8(Opcode::PutOwnBySlot, 0, 0, 0);
        e2.emit_u8(Opcode::Ret, 0);
        let bytes2 = build_single_fn(2, 0, e2.finish());
        let view2 = verify_module_header(&bytes2).unwrap();
        assert_eq!(verify_function(&view2, 0).unwrap_err().kind, "inst.object_type");

        // Entry function declaring upvalues
        let mut e3 = Emitter::new();
        e3.emit_u8_u8(Opcode::GetUpval, 0, 0);
        e3.emit_u8(Opcode::Ret, 0);
        let bytes3 = build_single_fn(1, 1, e3.finish());
        let view3 = verify_module_header(&bytes3).unwrap();
        assert_eq!(
            verify_function(&view3, 0).unwrap_err().kind,
            "func.entry_upvals"
        );
    }

    #[test]
    fn enforces_closure_capture_layout_and_cell_upvalue_initialization() {
        let make_mod = |outer_builder: &dyn Fn(&mut Emitter, u16)| -> Vec<u8> {
            let mut mb = ModuleBuilder::new();
            let s_inner = mb.intern_string("inner");
            let s_main = mb.intern_string("main");
            // inner reads upval 0 as an UpvalCell
            let mut ei = Emitter::new();
            ei.emit_u8_u8(Opcode::GetUpval, 0, 0);
            ei.emit_u8_u8(Opcode::LoadCell, 1, 0);
            ei.emit_u8(Opcode::Ret, 1);
            let inner = mb.add_function(FuncBuild {
                name_str: s_inner,
                num_regs: 2,
                num_params: 0,
                num_ics: 0,
                num_upvalues: 1,
                flags: 0,
                code: ei.finish(),
                handlers: vec![],
            });
            let mut em = Emitter::new();
            outer_builder(&mut em, inner);
            let main = mb.add_function(FuncBuild {
                name_str: s_main,
                num_regs: 4,
                num_params: 0,
                num_ics: 0,
                num_upvalues: 0,
                flags: 0,
                code: em.finish(),
                handlers: vec![],
            });
            mb.set_entry(main as u32);
            mb.finish()
        };

        // 1. NewClosure allocates 0 slots for 1-upvalue target -> rejected.
        let b1 = make_mod(&|em, inner| {
            em.emit_u8_u16_u8(Opcode::NewClosure, 0, inner, 0);
            em.emit_u8(Opcode::Ret, 0);
        });
        let v1 = verify_module_header(&b1).unwrap();
        assert_eq!(verify_function(&v1, 1).unwrap_err().kind, "inst.upval");

        // 2. SetClosureUpval writes slot 1 into 1-slot closure -> rejected.
        let b2 = make_mod(&|em, inner| {
            em.emit_u8_i8(Opcode::LoadI8, 0, 1);
            em.emit_u8_u8(Opcode::NewCell, 1, 0);
            em.emit_u8_u16_u8(Opcode::NewClosure, 2, inner, 1);
            em.emit_u8_u8_u8(Opcode::SetClosureUpval, 2, 1, 1);
            em.emit_u8(Opcode::Ret, 2);
        });
        let v2 = verify_module_header(&b2).unwrap();
        assert_eq!(verify_function(&v2, 1).unwrap_err().kind, "inst.upval");

        // 3. SetClosureUpval writes non-cell into cell-demanding upvalue 0 -> rejected.
        let b3 = make_mod(&|em, inner| {
            em.emit_u8_i8(Opcode::LoadI8, 0, 99);
            em.emit_u8_u16_u8(Opcode::NewClosure, 1, inner, 1);
            em.emit_u8_u8_u8(Opcode::SetClosureUpval, 1, 0, 0);
            em.emit_u8(Opcode::Ret, 1);
        });
        let v3 = verify_module_header(&b3).unwrap();
        assert_eq!(verify_function(&v3, 1).unwrap_err().kind, "inst.cell_type");

        // 4. NewClosure1 passes non-cell into cell-demanding upvalue 0 -> rejected.
        let b4 = make_mod(&|em, inner| {
            em.emit_u8_i8(Opcode::LoadI8, 0, 99);
            em.emit_raw(&[Opcode::NewClosure1 as u8, 1, inner as u8, (inner >> 8) as u8, 0]);
            em.emit_u8(Opcode::Ret, 1);
        });
        let v4 = verify_module_header(&b4).unwrap();
        assert_eq!(verify_function(&v4, 1).unwrap_err().kind, "inst.cell_type");

        // 5. Closure escapes before required cell upvalue 0 is initialized -> rejected.
        let b5 = make_mod(&|em, inner| {
            em.emit_u8_u16_u8(Opcode::NewClosure, 0, inner, 1);
            em.emit_u8(Opcode::Ret, 0);
        });
        let v5 = verify_module_header(&b5).unwrap();
        assert_eq!(
            verify_function(&v5, 1).unwrap_err().kind,
            "inst.closure_uninit"
        );

        // 6. Valid NewCell + NewClosure + SetClosureUpval -> accepted!
        let b6 = make_mod(&|em, inner| {
            em.emit_u8_i8(Opcode::LoadI8, 0, 7);
            em.emit_u8_u8(Opcode::NewCell, 1, 0);
            em.emit_u8_u16_u8(Opcode::NewClosure, 2, inner, 1);
            em.emit_u8_u8_u8(Opcode::SetClosureUpval, 2, 0, 1);
            em.emit_u8(Opcode::Ret, 2);
        });
        let v6 = verify_module_header(&b6).unwrap();
        verify_function(&v6, 1).expect("valid closure must pass");
        verify_function(&v6, 0).expect("valid inner must pass");
    }

    #[test]
    fn aristotle_bc_verifier_counterexamples() {
        // Counterexample 1: exception handler try_end landing mid-instruction (pc 1 inside 3-byte LoadI8).
        let mut mb1 = ModuleBuilder::new();
        let s_main = mb1.intern_string("main");
        let mut em1 = Emitter::new();
        em1.emit_u8_i8(Opcode::LoadI8, 0, 1); // pc 0..3
        let handler_pc = em1.pos() as u32; // pc 3
        em1.emit_u8(Opcode::Ret, 0);
        mb1.add_function(FuncBuild {
            name_str: s_main,
            num_regs: 1,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: em1.finish(),
            handlers: vec![crate::format::ExceptionHandler {
                try_start: 0,
                try_end: 1, // mid-instruction inside LoadI8!
                handler_pc,
                exc_reg: 0,
                pad: 0,
            }],
        });
        let b1 = mb1.finish();
        let v1 = verify_module_header(&b1).unwrap();
        assert_eq!(verify_function(&v1, 0).unwrap_err().kind, "func.exc");

        // Counterexample 2: function code range exceeding header.code_len (even if bytes exist past code_off).
        let mut mb2 = ModuleBuilder::new();
        let s_main2 = mb2.intern_string("main");
        let mut em2 = Emitter::new();
        em2.emit_u8_i8(Opcode::LoadI8, 0, 1);
        em2.emit_u8(Opcode::Ret, 0);
        mb2.add_function(FuncBuild {
            name_str: s_main2,
            num_regs: 1,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: em2.finish(),
            handlers: vec![],
        });
        let mut b2 = mb2.finish();
        // Patch header.code_len (at offset 56) to 0 while function meta still claims code_len > 0.
        b2[56..60].copy_from_slice(&0u32.to_le_bytes());
        let v2 = verify_module_header(&b2).unwrap();
        assert_eq!(v2.header.code_len, 0);
        assert_eq!(verify_function(&v2, 0).unwrap_err().kind, "func.code");

        // Counterexample 3: meta.name_str out of bounds (>= header.num_strings).
        let mut mb3 = ModuleBuilder::new();
        let mut em3 = Emitter::new();
        em3.emit0(Opcode::RetUndef);
        mb3.add_function(FuncBuild {
            name_str: 1_000_000,
            num_regs: 1,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: em3.finish(),
            handlers: vec![],
        });
        let b3 = mb3.finish();
        let v3 = verify_module_header(&b3).unwrap();
        assert_eq!(verify_function(&v3, 0).unwrap_err().kind, "func.name_str");
    }
}
