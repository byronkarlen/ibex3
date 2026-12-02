//! Bytecode instruction decoding, CFG jump-target discovery, and loop analysis for `ibex-aot`.
//!
//! @ref LLP 0004#settled-decisions-post-blind-panel — sound AOT bytecode analysis

use ibex_bc::{ExceptionHandler, FunctionMeta, ModuleView, Opcode};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
pub struct Inst {
    pub pc: usize,
    pub len: usize,
    pub op: DecodedOp,
}

#[derive(Clone, Debug)]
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

    Throw(u8),
    InstanceOf { dst: u8, lhs: u8, rhs: u8 },
    In { dst: u8, key: u8, obj: u8 },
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

fn rd_u16(b: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([b[off], b[off + 1]])
}

fn rd_i16(b: &[u8], off: usize) -> i16 {
    i16::from_le_bytes([b[off], b[off + 1]])
}

fn rd_u32(b: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

fn rd_i32(b: &[u8], off: usize) -> i32 {
    i32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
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
        let op = Opcode::from_u8(code[pc])
            .ok_or_else(|| format!("fn#{fn_id} pc {pc}: unknown opcode 0x{:02x}", code[pc]))?;
        let len = op.byte_len();
        let ins = &code[pc..pc + len];
        let tgt16 = |off: usize| -> usize { ((pc as isize) + (rd_i16(ins, off) as isize)) as usize };
        let tgt32 = |off: usize| -> usize { ((pc as isize) + (rd_i32(ins, off) as isize)) as usize };

        let decoded = match op {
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
            Opcode::LoadStr => {
                needs_cage = true;
                needs_fm = true;
                DecodedOp::LoadStr { dst: ins[1], sid: rd_u32(ins, 2) }
            }
            Opcode::LoadGlobal => DecodedOp::LoadGlobal(ins[1]),
            Opcode::LoadThis => DecodedOp::LoadThis(ins[1]),

            Opcode::Add => { needs_cage = true; needs_fm = true; DecodedOp::Add { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::AddN => { needs_cage = true; needs_fm = true; DecodedOp::AddN { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::Sub => { needs_cage = true; needs_fm = true; DecodedOp::Sub { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::SubN => { needs_cage = true; needs_fm = true; DecodedOp::SubN { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::Mul => { needs_cage = true; needs_fm = true; DecodedOp::Mul { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::MulN => { needs_cage = true; needs_fm = true; DecodedOp::MulN { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::Div => { needs_cage = true; needs_fm = true; DecodedOp::Div { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::DivN => { needs_cage = true; needs_fm = true; DecodedOp::DivN { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::Mod => { needs_cage = true; needs_fm = true; DecodedOp::Mod { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::Neg => { needs_cage = true; needs_fm = true; DecodedOp::Neg { dst: ins[1], src: ins[2] } }
            Opcode::BitAnd => { needs_cage = true; needs_fm = true; DecodedOp::BitAnd { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::BitOr => { needs_cage = true; needs_fm = true; DecodedOp::BitOr { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::BitXor => { needs_cage = true; needs_fm = true; DecodedOp::BitXor { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::BitNot => { needs_cage = true; needs_fm = true; DecodedOp::BitNot { dst: ins[1], src: ins[2] } }
            Opcode::Shl => { needs_cage = true; needs_fm = true; DecodedOp::Shl { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::Shr => { needs_cage = true; needs_fm = true; DecodedOp::Shr { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::UShr => { needs_cage = true; needs_fm = true; DecodedOp::UShr { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::Not => { needs_cage = true; DecodedOp::Not { dst: ins[1], src: ins[2] } }
            Opcode::TypeOf => { needs_cage = true; DecodedOp::TypeOf { dst: ins[1], src: ins[2] } }
            Opcode::AddI8N => { needs_cage = true; needs_fm = true; DecodedOp::AddI8N { dst: ins[1], src: ins[2], imm: ins[3] as i8 } }
            Opcode::BitAndI8N => { needs_cage = true; needs_fm = true; DecodedOp::BitAndI8N { dst: ins[1], src: ins[2], imm: ins[3] as i8 } }

            Opcode::Eq => { needs_cage = true; needs_fm = true; DecodedOp::Eq { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::Neq => { needs_cage = true; needs_fm = true; DecodedOp::Neq { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::StrictEq => { needs_cage = true; needs_fm = true; DecodedOp::StrictEq { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::StrictNeq => { needs_cage = true; needs_fm = true; DecodedOp::StrictNeq { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::Lt => { needs_cage = true; needs_fm = true; DecodedOp::Lt { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::Le => { needs_cage = true; needs_fm = true; DecodedOp::Le { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::Gt => { needs_cage = true; needs_fm = true; DecodedOp::Gt { dst: ins[1], a: ins[2], b: ins[3] } }
            Opcode::Ge => { needs_cage = true; needs_fm = true; DecodedOp::Ge { dst: ins[1], a: ins[2], b: ins[3] } }

            Opcode::Jmp => {
                let target = tgt16(1);
                label_pcs.insert(target);
                if target <= pc { has_loops = true; needs_budget = true; needs_fm = true; }
                DecodedOp::Jmp { target }
            }
            Opcode::Jmp32 => {
                let target = tgt32(1);
                label_pcs.insert(target);
                if target <= pc { has_loops = true; needs_budget = true; needs_fm = true; }
                DecodedOp::Jmp32 { target }
            }
            Opcode::JTrue => {
                let target = tgt16(2);
                label_pcs.insert(target);
                needs_cage = true;
                if target <= pc { has_loops = true; needs_budget = true; needs_fm = true; }
                DecodedOp::JTrue { cond: ins[1], target }
            }
            Opcode::JFalse => {
                let target = tgt16(2);
                label_pcs.insert(target);
                needs_cage = true;
                if target <= pc { has_loops = true; needs_budget = true; needs_fm = true; }
                DecodedOp::JFalse { cond: ins[1], target }
            }
            Opcode::JLess => {
                let target = tgt16(3);
                label_pcs.insert(target);
                needs_cage = true;
                needs_fm = true;
                if target <= pc { has_loops = true; needs_budget = true; }
                DecodedOp::JLess { a: ins[1], b: ins[2], target }
            }
            Opcode::JLessN => {
                let target = tgt16(3);
                label_pcs.insert(target);
                needs_cage = true;
                needs_fm = true;
                if target <= pc { has_loops = true; needs_budget = true; }
                DecodedOp::JLessN { a: ins[1], b: ins[2], target }
            }
            Opcode::JLeN => {
                let target = tgt16(3);
                label_pcs.insert(target);
                needs_cage = true;
                needs_fm = true;
                if target <= pc { has_loops = true; needs_budget = true; }
                DecodedOp::JLeN { a: ins[1], b: ins[2], target }
            }
            Opcode::JStrictEq => {
                let target = tgt16(3);
                label_pcs.insert(target);
                needs_cage = true;
                needs_fm = true;
                if target <= pc { has_loops = true; needs_budget = true; }
                DecodedOp::JStrictEq { a: ins[1], b: ins[2], target }
            }
            Opcode::JStrictNeq => {
                let target = tgt16(3);
                label_pcs.insert(target);
                needs_cage = true;
                needs_fm = true;
                if target <= pc { has_loops = true; needs_budget = true; }
                DecodedOp::JStrictNeq { a: ins[1], b: ins[2], target }
            }
            Opcode::IncAndJLessN => {
                let target = tgt16(3);
                label_pcs.insert(target);
                has_loops = true;
                needs_budget = true;
                needs_cage = true;
                needs_fm = true;
                DecodedOp::IncAndJLessN { ra: ins[1], rb: ins[2], target }
            }

            Opcode::NewObject => { needs_cage = true; needs_fm = true; DecodedOp::NewObject { dst: ins[1], cap: ins[2] } }
            Opcode::NewObjectWithBuffer => { needs_cage = true; needs_fm = true; DecodedOp::NewObjectWithBuffer { dst: ins[1], tid: rd_u16(ins, 2) } }
            Opcode::GetById => { needs_cage = true; needs_fm = true; needs_ics = true; DecodedOp::GetById { dst: ins[1], obj: ins[2], atom: rd_u16(ins, 3), ic: ins[5] } }
            Opcode::PutById => { needs_cage = true; needs_fm = true; needs_ics = true; DecodedOp::PutById { obj: ins[1], val: ins[2], atom: rd_u16(ins, 3), ic: ins[5] } }
            Opcode::GetGlobalById => { needs_cage = true; needs_fm = true; needs_ics = true; DecodedOp::GetGlobalById { dst: ins[1], atom: rd_u16(ins, 2), ic: ins[4] } }
            Opcode::PutGlobalById => { needs_cage = true; needs_fm = true; needs_ics = true; DecodedOp::PutGlobalById { val: ins[1], atom: rd_u16(ins, 2), ic: ins[4] } }
            Opcode::GetByVal => { needs_cage = true; needs_fm = true; DecodedOp::GetByVal { dst: ins[1], obj: ins[2], key: ins[3] } }
            Opcode::PutByVal => { needs_cage = true; needs_fm = true; DecodedOp::PutByVal { obj: ins[1], key: ins[2], val: ins[3] } }
            Opcode::NewArray => { needs_cage = true; needs_fm = true; DecodedOp::NewArray { dst: ins[1], cap: rd_u16(ins, 2) } }
            Opcode::NewArrayWithBuffer => { needs_cage = true; needs_fm = true; DecodedOp::NewArrayWithBuffer { dst: ins[1], tid: rd_u16(ins, 2) } }
            Opcode::ArrayPush => { needs_cage = true; needs_fm = true; DecodedOp::ArrayPush { arr: ins[1], val: ins[2] } }
            Opcode::GetLength => { needs_cage = true; needs_fm = true; DecodedOp::GetLength { dst: ins[1], obj: ins[2] } }
            Opcode::PutOwnBySlot => { needs_cage = true; needs_fm = true; DecodedOp::PutOwnBySlot { obj: ins[1], slot: ins[2], val: ins[3] } }
            Opcode::NewObjectWithProto => { needs_cage = true; needs_fm = true; DecodedOp::NewObjectWithProto { dst: ins[1], proto: ins[2], cap: ins[3] } }
            Opcode::DeleteById => { needs_cage = true; needs_fm = true; DecodedOp::DeleteById { dst: ins[1], obj: ins[2], atom: rd_u16(ins, 3) } }
            Opcode::DeleteByVal => { needs_cage = true; needs_fm = true; DecodedOp::DeleteByVal { dst: ins[1], obj: ins[2], key: ins[3] } }

            Opcode::NewClosure => { needs_cage = true; needs_fm = true; DecodedOp::NewClosure { dst: ins[1], fn_id: rd_u16(ins, 2), nuv: ins[4] } }
            Opcode::SetClosureUpval => { needs_cage = true; needs_fm = true; DecodedOp::SetClosureUpval { cl: ins[1], idx: ins[2], val: ins[3] } }
            Opcode::GetUpval => { needs_cage = true; DecodedOp::GetUpval { dst: ins[1], idx: ins[2] } }
            Opcode::NewCell => { needs_cage = true; needs_fm = true; DecodedOp::NewCell { dst: ins[1], src: ins[2] } }
            Opcode::LoadCell => { needs_cage = true; DecodedOp::LoadCell { dst: ins[1], cell: ins[2] } }
            Opcode::StoreCell => { needs_cage = true; needs_fm = true; DecodedOp::StoreCell { cell: ins[1], val: ins[2] } }
            Opcode::Call => { needs_cage = true; needs_fm = true; needs_budget = true; DecodedOp::Call { dst: ins[1], base: ins[2], argc: ins[3] } }
            Opcode::Construct => { needs_cage = true; needs_fm = true; needs_budget = true; DecodedOp::Construct { dst: ins[1], base: ins[2], argc: ins[3] } }
            Opcode::CallBuiltin => { needs_cage = true; needs_fm = true; needs_budget = true; DecodedOp::CallBuiltin { dst: ins[1], bid: rd_u16(ins, 2), base: ins[4], argc: ins[5] } }
            Opcode::NewClosure1 => { needs_cage = true; needs_fm = true; DecodedOp::NewClosure1 { dst: ins[1], fn_id: rd_u16(ins, 2), uv: ins[4] } }
            Opcode::Call0 => { needs_cage = true; needs_fm = true; needs_budget = true; DecodedOp::Call0 { dst: ins[1], callee: ins[2] } }
            Opcode::Call1 => { needs_cage = true; needs_fm = true; needs_budget = true; DecodedOp::Call1 { dst: ins[1], callee: ins[2], a0: ins[3] } }
            Opcode::Call2 => { needs_cage = true; needs_fm = true; needs_budget = true; DecodedOp::Call2 { dst: ins[1], callee: ins[2], a0: ins[3], a1: ins[4] } }
            Opcode::Call3 => { needs_cage = true; needs_fm = true; needs_budget = true; DecodedOp::Call3 { dst: ins[1], callee: ins[2], a0: ins[3], a1: ins[4], a2: ins[5] } }
            Opcode::CallProp0 => { needs_cage = true; needs_fm = true; needs_budget = true; needs_ics = true; DecodedOp::CallProp0 { dst: ins[1], obj: ins[2], atom: rd_u16(ins, 3), ic: ins[5] } }

            Opcode::Throw => { needs_fm = true; DecodedOp::Throw(ins[1]) }
            Opcode::InstanceOf => { needs_cage = true; needs_fm = true; DecodedOp::InstanceOf { dst: ins[1], lhs: ins[2], rhs: ins[3] } }
            Opcode::In => { needs_cage = true; needs_fm = true; DecodedOp::In { dst: ins[1], key: ins[2], obj: ins[3] } }
        };
        insts.push(Inst { pc, len, op: decoded });
        pc += len;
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
