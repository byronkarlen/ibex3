//! Bytecode instruction decoding, CFG jump-target discovery, and loop analysis for `ibex-aot`.
//!
//! Consumes the single-source typed decoder in `ibex_bc::decode` instead of maintaining a
//! duplicate per-opcode decoder table.
//!
//! @ref LLP 0004#settled-decisions-post-blind-panel — sound AOT bytecode analysis
//! @ref LLP 0005.002#step-1--const-rust-isa-descriptor-table--unified-decodeencode-in-cratesibex-bc — unified decoder

pub use ibex_bc::decode::DecodedOp;
use ibex_bc::spec::OperandKind;
use ibex_bc::{ExceptionHandler, FunctionMeta, ModuleView, Opcode, decode_inst};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
pub struct Inst {
    pub pc: usize,
    pub len: usize,
    pub op: DecodedOp,
}

#[derive(Clone, Debug)]
pub enum CountedLoop {
    /// `for (; i < lim; i++) acc += ta[i]` on a `Uint8Array` (or `PackedDouble` array).
    Uint8Sum {
        loop_top: usize,
        after_pc: usize,
        obj: u8,
        ra: u8,
        rb: u8,
        acc: u8,
        elem: u8,
    },
    /// Pure single-block numeric loop ending in `IncAndJLessN ra, rb, -> loop_top`.
    PureNumeric {
        loop_top: usize,
        inc_idx: usize,
        after_pc: usize,
        ra: u8,
        rb: u8,
        /// `Some(step)` if `ra` is strictly incremented by `AddI8N ra, ra, 1` (`step-1` times) + `IncAndJLessN`.
        step: Option<u32>,
        live_in: Vec<u8>,
        written: Vec<u8>,
        all_regs: Vec<u8>,
    },
}

pub struct FuncAnalysis {
    pub fn_id: u32,
    pub meta: FunctionMeta,
    pub insts: Vec<Inst>,
    pub label_pcs: BTreeSet<usize>,
    pub handlers: Vec<ExceptionHandler>,
    pub has_loops: bool,
    pub needs_budget: bool,
    pub needs_cage: bool,
    pub needs_fm: bool,
    pub needs_ics: bool,
    pub is_pure_leaf: bool,
    pub counted_loops: BTreeMap<usize, CountedLoop>,
}

/// Per-opcode AOT codegen requirements `(needs_cage, needs_fm, always_needs_budget)`.
/// Exhaustive match on `Opcode` so adding an opcode forces explicit AOT classification.
const fn aot_op_reqs(op: Opcode) -> (bool, bool, bool) {
    match op {
        Opcode::Ret
        | Opcode::RetUndef
        | Opcode::Mov
        | Opcode::LoadUndef
        | Opcode::LoadNull
        | Opcode::LoadTrue
        | Opcode::LoadFalse
        | Opcode::LoadZero
        | Opcode::LoadI8
        | Opcode::LoadI32
        | Opcode::LoadConstF64
        | Opcode::LoadGlobal
        | Opcode::LoadThis
        | Opcode::Jmp
        | Opcode::Jmp32 => (false, false, false),

        Opcode::Not
        | Opcode::TypeOf
        | Opcode::JTrue
        | Opcode::JFalse
        | Opcode::GetUpval
        | Opcode::LoadCell => (true, false, false),

        Opcode::Throw => (false, true, false),

        Opcode::LoadStr
        | Opcode::Add
        | Opcode::AddN
        | Opcode::Sub
        | Opcode::SubN
        | Opcode::Mul
        | Opcode::MulN
        | Opcode::Div
        | Opcode::DivN
        | Opcode::Mod
        | Opcode::Neg
        | Opcode::BitAnd
        | Opcode::BitOr
        | Opcode::BitXor
        | Opcode::BitNot
        | Opcode::Shl
        | Opcode::Shr
        | Opcode::UShr
        | Opcode::AddI8N
        | Opcode::BitAndI8N
        | Opcode::Eq
        | Opcode::Neq
        | Opcode::StrictEq
        | Opcode::StrictNeq
        | Opcode::Lt
        | Opcode::Le
        | Opcode::Gt
        | Opcode::Ge
        | Opcode::JLess
        | Opcode::JLessN
        | Opcode::JLeN
        | Opcode::JStrictEq
        | Opcode::JStrictNeq
        | Opcode::NewObject
        | Opcode::NewObjectWithBuffer
        | Opcode::GetById
        | Opcode::PutById
        | Opcode::GetGlobalById
        | Opcode::PutGlobalById
        | Opcode::GetByVal
        | Opcode::PutByVal
        | Opcode::NewArray
        | Opcode::NewArrayWithBuffer
        | Opcode::ArrayPush
        | Opcode::GetLength
        | Opcode::PutOwnBySlot
        | Opcode::NewObjectWithProto
        | Opcode::DeleteById
        | Opcode::DeleteByVal
        | Opcode::NewClosure
        | Opcode::SetClosureUpval
        | Opcode::NewCell
        | Opcode::StoreCell
        | Opcode::NewClosure1
        | Opcode::InstanceOf
        | Opcode::In => (true, true, false),

        Opcode::IncAndJLessN
        | Opcode::Call
        | Opcode::Construct
        | Opcode::CallBuiltin
        | Opcode::Call0
        | Opcode::Call1
        | Opcode::Call2
        | Opcode::Call3
        | Opcode::CallProp0 => (true, true, true),
    }
}

pub fn analyze_function(view: &ModuleView<'_>, fn_id: u32) -> Result<FuncAnalysis, String> {
    let meta = view
        .function_meta(fn_id)
        .ok_or_else(|| format!("missing meta for fn#{fn_id}"))?;
    let code = view
        .function_code(&meta)
        .ok_or_else(|| format!("missing code for fn#{fn_id}"))?;

    let mut insts = Vec::new();
    let mut label_pcs = BTreeSet::new();
    let mut has_loops = false;
    let mut needs_budget = false;
    let mut needs_cage = false;
    let mut needs_fm = false;
    let mut needs_ics = false;

    let mut pc = 0usize;
    while pc < code.len() {
        let decoded = decode_inst(code, pc).map_err(|e| format!("fn#{fn_id}: {e}"))?;
        let spec = decoded.opcode.spec();
        let (op_cage, op_fm, op_budget) = aot_op_reqs(decoded.opcode);
        needs_cage |= op_cage;
        needs_fm |= op_fm;
        needs_budget |= op_budget;
        if spec.operands.iter().any(|o| o.kind == OperandKind::IcU8) {
            needs_ics = true;
        }
        if decoded.opcode == Opcode::IncAndJLessN {
            has_loops = true;
        }
        if let Some(target) = decoded.op.jump_target() {
            label_pcs.insert(target);
            if target <= pc {
                has_loops = true;
                needs_budget = true;
                needs_fm = true;
            }
        }
        insts.push(Inst {
            pc: decoded.pc,
            len: decoded.len,
            op: decoded.op,
        });
        pc += decoded.len;
    }

    let mut handlers = Vec::with_capacity(meta.exc_count as usize);
    for i in 0..meta.exc_count {
        if let Some(h) = view.exception_handler(meta.exc_start + (i as u32)) {
            label_pcs.insert(h.handler_pc as usize);
            handlers.push(h);
        }
    }
    if !handlers.is_empty() {
        needs_fm = true;
    }

    let counted_loops = crate::loop_opt::detect_counted_loops(&insts, &mut label_pcs);
    let is_pure_leaf = !needs_fm
        && !needs_budget
        && !needs_cage
        && handlers.is_empty()
        && !has_loops
        && meta.num_regs <= 8
        && meta.num_params <= 3
        && insts.len() <= 16;

    Ok(FuncAnalysis {
        fn_id,
        meta,
        insts,
        label_pcs,
        handlers,
        has_loops,
        needs_budget,
        needs_cage,
        needs_fm,
        needs_ics,
        is_pure_leaf,
        counted_loops,
    })
}
