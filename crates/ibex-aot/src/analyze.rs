//! Bytecode instruction decoding, CFG jump-target discovery, exact backward liveness analysis,
//! and loop analysis for `ibex-aot`.
//!
//! Consumes the single-source typed decoder in `ibex_bc::decode` instead of maintaining a
//! duplicate per-opcode decoder table.
//!
//! @ref LLP 0004#settled-decisions-post-blind-panel — sound AOT bytecode analysis
//! @ref LLP 0005.002#step-1--const-rust-isa-descriptor-table--unified-decodeencode-in-cratesibex-bc — unified decoder
//! @ref LLP 0005.006#2-liveness-filtered-safepoint-spills-in-ibex-aot — exact per-PC liveness analysis

pub use ibex_bc::decode::DecodedOp;
use ibex_bc::spec::OperandKind;
use ibex_bc::{ExceptionHandler, FunctionMeta, ModuleView, Opcode, decode_inst};
use std::collections::{BTreeMap, BTreeSet};

/// Compact 256-bit register set (covers every possible `u8` bytecode register `0..=255`).
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub struct RegSet([u64; 4]);

impl RegSet {
    pub const EMPTY: Self = Self([0; 4]);

    #[inline(always)]
    pub fn insert(&mut self, reg: u8) {
        self.0[(reg >> 6) as usize] |= 1u64 << (reg & 63);
    }

    #[inline(always)]
    pub fn remove(&mut self, reg: u8) {
        self.0[(reg >> 6) as usize] &= !(1u64 << (reg & 63));
    }

    #[inline(always)]
    pub const fn contains(self, reg: u8) -> bool {
        (self.0[(reg >> 6) as usize] & (1u64 << (reg & 63))) != 0
    }

    #[inline(always)]
    pub const fn is_empty(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0
    }

    #[inline(always)]
    pub const fn len(self) -> usize {
        (self.0[0].count_ones()
            + self.0[1].count_ones()
            + self.0[2].count_ones()
            + self.0[3].count_ones()) as usize
    }

    #[inline(always)]
    pub fn union_with(&mut self, other: Self) {
        for i in 0..4 {
            self.0[i] |= other.0[i];
        }
    }

    #[inline(always)]
    pub const fn union(self, other: Self) -> Self {
        Self([
            self.0[0] | other.0[0],
            self.0[1] | other.0[1],
            self.0[2] | other.0[2],
            self.0[3] | other.0[3],
        ])
    }

    #[inline(always)]
    pub const fn difference(self, other: Self) -> Self {
        Self([
            self.0[0] & !other.0[0],
            self.0[1] & !other.0[1],
            self.0[2] & !other.0[2],
            self.0[3] & !other.0[3],
        ])
    }

    #[inline(always)]
    pub const fn intersect(self, other: Self) -> Self {
        Self([
            self.0[0] & other.0[0],
            self.0[1] & other.0[1],
            self.0[2] & other.0[2],
            self.0[3] & other.0[3],
        ])
    }

    #[inline(always)]
    pub const fn words(self) -> [u64; 4] {
        self.0
    }

    #[inline]
    pub fn all_below(nregs: usize) -> Self {
        let mut s = Self::EMPTY;
        let limit = nregs.min(256);
        for r in 0..limit {
            s.insert(r as u8);
        }
        s
    }

    pub fn iter(self) -> RegSetIter {
        RegSetIter {
            words: self.0,
            word_idx: 0,
        }
    }
}

pub struct RegSetIter {
    words: [u64; 4],
    word_idx: usize,
}

impl Iterator for RegSetIter {
    type Item = u8;

    #[inline]
    fn next(&mut self) -> Option<u8> {
        while self.word_idx < 4 {
            let w = self.words[self.word_idx];
            if w != 0 {
                let tz = w.trailing_zeros() as usize;
                self.words[self.word_idx] = w & (w - 1);
                return Some(((self.word_idx << 6) | tz) as u8);
            }
            self.word_idx += 1;
        }
        None
    }
}

/// Maximum single-function bytecode length eligible for AOT C emission. Larger synthetic
/// state machines (e.g. async `for..of` drivers with >15 KiB bytecode and >500 labels)
/// stay interpreted (`NULL` in `ibex_aot_fns[]`) to avoid pathological `.text` bloat and
/// quadratic Clang frontend IRGen under full UBSan.
pub const MAX_AOT_FN_CODE_LEN: u32 = 8192;

/// Maximum CFG jump-label count eligible for AOT C emission.
pub const MAX_AOT_FN_LABELS: usize = 256;

/// Returns `true` when `fa` is within the complexity bounds for AOT C emission.
pub fn is_aot_eligible(fa: &FuncAnalysis) -> bool {
    fa.meta.code_len <= MAX_AOT_FN_CODE_LEN && fa.label_pcs.len() <= MAX_AOT_FN_LABELS
}

#[derive(Clone, Debug)]
pub struct Inst {
    pub pc: usize,
    pub len: usize,
    pub op: DecodedOp,
}

#[derive(Clone, Debug)]
pub enum CountedLoop {
    /// `for (; i < lim; i++) acc += ta[i]` on a `TypedArray` or `PackedDouble` array
    /// (both bottom-tested `IncAndJLessN` and top-tested `GetLength` + `JLess` forms).
    Uint8Sum {
        loop_top: usize,
        after_pc: usize,
        obj: u8,
        ra: u8,
        rb: u8,
        acc: u8,
        elem: u8,
        top_tested: bool,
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
    /// Read-only single-block counted loop over a dense `PackedValues` array of objects
    /// with inline `GetById` PIC reads and unboxed numeric arithmetic (`j1-*`, array reductions).
    ///
    /// @ref LLP 0008#23-part-2-acceptance-criteria — sound read-only array+PIC loop
    DenseArrayReadLoop {
        loop_top: usize,
        inc_idx: usize,
        ra: u8,
        rb: u8,
        arr: u8,
        elem_regs: Vec<u8>,
        live_in_nums: Vec<u8>,
        carried_nums: Vec<u8>,
        all_num_regs: Vec<u8>,
    },
    /// Single-block counted loop over 1..=4 invariant `TypedArray`s or `PackedDoubles` arrays
    /// with arbitrary numeric indexing, reads (`GetByVal`), writes (`PutByVal`), and unboxed
    /// numeric/bitwise arithmetic (SHA-256, deflate/inflate, Delaunay/RBush, DSP/matrix kernels).
    TypedNumericLoop {
        loop_top: usize,
        back_idx: usize,
        after_pc: usize,
        ra: u8,
        rb: u8,
        inc_at_backedge: bool,
        is_le: bool,
        /// `Some(len_obj)` for top-tested `GetLength rb, len_obj; JLess ra, rb; Jmp exit; ...; AddI8N ra, ra, 1; Jmp top`.
        top_tested_len_obj: Option<u8>,
        /// `(arr_reg, is_written)` pairs for all invariant array/TypedArray operands.
        arr_regs: Vec<(u8, bool)>,
        live_in_nums: Vec<u8>,
        written_nums: Vec<u8>,
        all_num_regs: Vec<u8>,
        /// Hoisted pure `Math.*` calls inside the loop body (resolved via preheader PIC checks).
        math_calls: Vec<HoistedMathCall>,
    },
    /// Single-block counted loop invoking 1 invariant `Call0..3` or `CallProp0` pure numeric leaf
    /// (`m-call0`, `m-call1`, `m-call3`, `m-call-method`) with hoisted preheader closure/PIC dispatch.
    ///
    /// @ref LLP 0021.000#22-counted-loop-call03--callprop0-pure-leaf-inlining-cratesibex-aotsrcloop_opt_callrs — CallLeafLoop
    CallLeafLoop {
        loop_top: usize,
        inc_idx: usize,
        ra: u8,
        rb: u8,
        call: crate::loop_opt_call::LoopLeafCallSite,
        live_in_nums: Vec<u8>,
        carried_nums: Vec<u8>,
        all_num_regs: Vec<u8>,
    },
    /// Hoisted 1-byte string `charCodeAt(i)` counted loop (byte-match counter, 32-bit polynomial
    /// hash, or 32-bit byte reduction).
    StringByteLoop {
        loop_top: usize,
        after_pc: usize,
        ra: u8,
        rb: u8,
        str_reg: u8,
        acc: u8,
        atom: u16,
        ic: u16,
        kind: StringByteKind,
    },
}

#[derive(Copy, Clone, Debug)]
pub struct HoistedMathCall {
    pub call_pc: usize,
    pub ic_g: u16,
    pub ic_p: u16,
    pub atom_p: u16,
    pub base: u8,
    pub dst: u8,
    pub argc: u8,
}

#[derive(Copy, Clone, Debug)]
pub enum StringByteKind {
    CountMatch {
        needle: u8,
        match_eq: bool,
        delta: i8,
    },
    PolyHash32 {
        mult: i32,
    },
    Reduce32 {
        op: char,
    },
    CopyToTypedArray {
        dst_arr: u8,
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
    pub is_fast_leaf: bool,
    pub counted_loops: BTreeMap<usize, CountedLoop>,
    /// Exact registers live on entry to each instruction `insts[i]`.
    pub live_in: Vec<RegSet>,
    /// Exact registers live across `insts[i]` after `def[i]` is written, unioned with
    /// exception-handler live registers (which execute if `insts[i]` throws before writing `def[i]`).
    pub live_after: Vec<RegSet>,
    /// Bytecode PC -> index in `insts`.
    pub pc_to_idx: BTreeMap<usize, usize>,
}

impl FuncAnalysis {
    #[inline]
    pub fn live_in_at_pc(&self, pc: usize) -> RegSet {
        self.pc_to_idx
            .get(&pc)
            .map_or(RegSet::EMPTY, |&idx| self.live_in[idx])
    }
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
        | Opcode::LoadOne
        | Opcode::LoadI8
        | Opcode::LoadI16
        | Opcode::LoadI32
        | Opcode::LoadConstF64
        | Opcode::LoadGlobal
        | Opcode::LoadThis
        | Opcode::Jmp
        | Opcode::Jmp8
        | Opcode::Jmp32 => (false, false, false),

        Opcode::Not
        | Opcode::TypeOf
        | Opcode::JTypeOf
        | Opcode::JTypeOf8
        | Opcode::JTrue
        | Opcode::JTrue8
        | Opcode::JFalse
        | Opcode::JFalse8
        | Opcode::JNullish
        | Opcode::JNullish8
        | Opcode::JNotNullish
        | Opcode::JNotNullish8
        | Opcode::GetUpval
        | Opcode::GetUpvals
        | Opcode::LoadCell => (true, false, false),

        Opcode::Throw | Opcode::RequireObject => (false, true, false),

        Opcode::LoadStr
        | Opcode::LoadStr8
        | Opcode::LoadStr16
        | Opcode::ThrowError
        | Opcode::ThrowError8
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
        | Opcode::ShlI8
        | Opcode::ShrI8
        | Opcode::UShrI8
        | Opcode::BitAndU16N
        | Opcode::Eq
        | Opcode::Neq
        | Opcode::StrictEq
        | Opcode::StrictNeq
        | Opcode::Lt
        | Opcode::Le
        | Opcode::Gt
        | Opcode::Ge
        | Opcode::JLess
        | Opcode::JLess8
        | Opcode::JLessN
        | Opcode::JLessN8
        | Opcode::JLeN
        | Opcode::JLeN8
        | Opcode::JStrictEq
        | Opcode::JStrictEq8
        | Opcode::JStrictNeq
        | Opcode::JStrictNeq8
        | Opcode::JStrictEqI8
        | Opcode::JStrictEqI8_8
        | Opcode::JStrictNeqI8
        | Opcode::JStrictNeqI8_8
        | Opcode::NewObject
        | Opcode::NewObjectWithBuffer
        | Opcode::NewObjectWithBuffer8
        | Opcode::GetById
        | Opcode::GetById8
        | Opcode::PutById
        | Opcode::PutById8
        | Opcode::GetGlobalById
        | Opcode::GetGlobalById8
        | Opcode::PutGlobalById
        | Opcode::PutGlobalById8
        | Opcode::GetByVal
        | Opcode::PutByVal
        | Opcode::GetByIdx
        | Opcode::PutByIdx
        | Opcode::GetByIdx16
        | Opcode::PutByIdx16
        | Opcode::NewArray
        | Opcode::NewArray8
        | Opcode::NewArrayWithBuffer
        | Opcode::NewArrayWithBuffer8
        | Opcode::ArrayPush
        | Opcode::GetLength
        | Opcode::PutOwnBySlot
        | Opcode::NewObjectWithProto
        | Opcode::DeleteById
        | Opcode::DeleteByVal
        | Opcode::NewClosure
        | Opcode::NewClosure8
        | Opcode::NewClosure0
        | Opcode::NewClosure0_8
        | Opcode::SetClosureUpval
        | Opcode::NewCell
        | Opcode::StoreCell
        | Opcode::NewClosure1
        | Opcode::NewClosure1_8
        | Opcode::NewRestArray
        | Opcode::InstanceOf
        | Opcode::In
        | Opcode::IterOpen
        | Opcode::IterNext
        | Opcode::IterNext8
        | Opcode::IterClose
        | Opcode::DefineOwn => (true, true, false),

        Opcode::IncAndJLessN
        | Opcode::IncAndJLessN8
        | Opcode::Call
        | Opcode::Construct
        | Opcode::CallBuiltin
        | Opcode::Call0
        | Opcode::Call1
        | Opcode::Call2
        | Opcode::Call3
        | Opcode::CallThis0
        | Opcode::CallThis1
        | Opcode::CallThis2
        | Opcode::CallProp0
        | Opcode::CallProp0_8
        | Opcode::CallProp1
        | Opcode::CallProp1_8
        | Opcode::CallProp2
        | Opcode::CallProp2_8 => (true, true, true),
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
        if matches!(decoded.opcode, Opcode::IncAndJLessN | Opcode::IncAndJLessN8) {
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

    let handlers = view.function_handlers(fn_id).unwrap_or_default();
    for h in &handlers {
        label_pcs.insert(h.handler_pc as usize);
    }
    if !handlers.is_empty() {
        needs_fm = true;
        needs_budget = true;
    }

    let (live_in, live_after, pc_to_idx) = compute_liveness(&insts, &handlers, meta.num_regs);
    let counted_loops = crate::loop_opt::detect_counted_loops(&insts, &mut label_pcs);
    let is_pure_leaf = !needs_fm
        && !needs_budget
        && !needs_cage
        && handlers.is_empty()
        && !has_loops
        && meta.num_regs <= 8
        && meta.num_params <= 3
        && insts.len() <= 16;

    let mut fa = FuncAnalysis {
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
        is_fast_leaf: false,
        counted_loops,
        live_in,
        live_after,
        pc_to_idx,
    };
    fa.is_fast_leaf = crate::fast_leaf::is_fast_leaf_candidate(&fa);
    Ok(fa)
}

/// Exact `(use, def)` register sets for every decoded `.ibc` instruction.
/// Exhaustive match on `DecodedOp` so adding an opcode forces explicit liveness modeling.
pub fn op_use_def(op: DecodedOp, num_regs: u16) -> (RegSet, RegSet) {
    let mut u = RegSet::EMPTY;
    let mut d = RegSet::EMPTY;
    match op {
        DecodedOp::Ret(reg)
        | DecodedOp::Throw(reg)
        | DecodedOp::RequireObject { src: reg }
        | DecodedOp::IterClose { iter: reg, .. } => {
            u.insert(reg);
        }
        DecodedOp::RetUndef
        | DecodedOp::Jmp { .. }
        | DecodedOp::Jmp32 { .. }
        | DecodedOp::ThrowError { .. } => {}
        DecodedOp::GetUpvals { dst, count, .. } => {
            for i in 0..count {
                d.insert(dst + i);
            }
        }
        DecodedOp::IterOpen { dst, src } => {
            u.insert(src);
            d.insert(dst);
        }
        DecodedOp::IterNext {
            dst, iter, next, ..
        } => {
            // `dst` is NOT overwritten along the taken (`done`) edge, so preserve liveness into `target`.
            u.insert(dst);
            u.insert(iter);
            u.insert(next);
        }
        DecodedOp::DefineOwn { obj, key, val, .. } => {
            u.insert(obj);
            u.insert(key);
            u.insert(val);
        }
        DecodedOp::Mov { dst, src }
        | DecodedOp::Neg { dst, src }
        | DecodedOp::BitNot { dst, src }
        | DecodedOp::Not { dst, src }
        | DecodedOp::TypeOf { dst, src }
        | DecodedOp::AddI8N { dst, src, .. }
        | DecodedOp::BitAndI8N { dst, src, .. }
        | DecodedOp::ShlI8 { dst, src, .. }
        | DecodedOp::ShrI8 { dst, src, .. }
        | DecodedOp::UShrI8 { dst, src, .. }
        | DecodedOp::BitAndU16N { dst, src, .. }
        | DecodedOp::NewCell { dst, src } => {
            u.insert(src);
            d.insert(dst);
        }
        DecodedOp::LoadUndef(dst)
        | DecodedOp::LoadNull(dst)
        | DecodedOp::LoadTrue(dst)
        | DecodedOp::LoadFalse(dst)
        | DecodedOp::LoadZero(dst)
        | DecodedOp::LoadI8 { dst, .. }
        | DecodedOp::LoadI32 { dst, .. }
        | DecodedOp::LoadConstF64 { dst, .. }
        | DecodedOp::LoadStr { dst, .. }
        | DecodedOp::LoadGlobal(dst)
        | DecodedOp::LoadThis(dst)
        | DecodedOp::NewObject { dst, .. }
        | DecodedOp::NewObjectWithBuffer { dst, .. }
        | DecodedOp::GetGlobalById { dst, .. }
        | DecodedOp::NewArray { dst, .. }
        | DecodedOp::NewArrayWithBuffer { dst, .. }
        | DecodedOp::NewClosure { dst, .. }
        | DecodedOp::NewRestArray { dst, .. }
        | DecodedOp::GetUpval { dst, .. } => {
            d.insert(dst);
        }
        DecodedOp::Add { dst, a, b }
        | DecodedOp::AddN { dst, a, b }
        | DecodedOp::Sub { dst, a, b }
        | DecodedOp::SubN { dst, a, b }
        | DecodedOp::Mul { dst, a, b }
        | DecodedOp::MulN { dst, a, b }
        | DecodedOp::Div { dst, a, b }
        | DecodedOp::DivN { dst, a, b }
        | DecodedOp::Mod { dst, a, b }
        | DecodedOp::BitAnd { dst, a, b }
        | DecodedOp::BitOr { dst, a, b }
        | DecodedOp::BitXor { dst, a, b }
        | DecodedOp::Shl { dst, a, b }
        | DecodedOp::Shr { dst, a, b }
        | DecodedOp::UShr { dst, a, b }
        | DecodedOp::Eq { dst, a, b }
        | DecodedOp::Neq { dst, a, b }
        | DecodedOp::StrictEq { dst, a, b }
        | DecodedOp::StrictNeq { dst, a, b }
        | DecodedOp::Lt { dst, a, b }
        | DecodedOp::Le { dst, a, b }
        | DecodedOp::Gt { dst, a, b }
        | DecodedOp::Ge { dst, a, b } => {
            u.insert(a);
            u.insert(b);
            d.insert(dst);
        }
        DecodedOp::JTrue { cond, .. }
        | DecodedOp::JFalse { cond, .. }
        | DecodedOp::JNullish { cond, .. }
        | DecodedOp::JNotNullish { cond, .. }
        | DecodedOp::JTypeOf { src: cond, .. }
        | DecodedOp::JStrictEqI8 { a: cond, .. }
        | DecodedOp::JStrictNeqI8 { a: cond, .. } => {
            u.insert(cond);
        }
        DecodedOp::JLess { a, b, .. }
        | DecodedOp::JLessN { a, b, .. }
        | DecodedOp::JLeN { a, b, .. }
        | DecodedOp::JStrictEq { a, b, .. }
        | DecodedOp::JStrictNeq { a, b, .. } => {
            u.insert(a);
            u.insert(b);
        }
        DecodedOp::IncAndJLessN { ra, rb, .. } => {
            u.insert(ra);
            u.insert(rb);
            d.insert(ra);
        }
        DecodedOp::GetById { dst, obj, .. }
        | DecodedOp::GetByIdx { dst, obj, .. }
        | DecodedOp::GetLength { dst, obj }
        | DecodedOp::DeleteById { dst, obj, .. }
        | DecodedOp::CallProp0 { dst, obj, .. } => {
            u.insert(obj);
            d.insert(dst);
        }
        DecodedOp::CallProp1 { dst, obj, a0, .. } => {
            u.insert(obj);
            u.insert(a0);
            d.insert(dst);
        }
        DecodedOp::CallProp2 { dst, obj, a0, a1, .. } => {
            u.insert(obj);
            u.insert(a0);
            u.insert(a1);
            d.insert(dst);
        }
        DecodedOp::PutById { obj, val, .. }
        | DecodedOp::PutByIdx { obj, val, .. }
        | DecodedOp::PutOwnBySlot { obj, val, .. } => {
            u.insert(obj);
            u.insert(val);
        }
        DecodedOp::PutGlobalById { val, .. } => {
            u.insert(val);
        }
        DecodedOp::GetByVal { dst, obj, key } | DecodedOp::DeleteByVal { dst, obj, key } => {
            u.insert(obj);
            u.insert(key);
            d.insert(dst);
        }
        DecodedOp::PutByVal { obj, key, val } => {
            u.insert(obj);
            u.insert(key);
            u.insert(val);
        }
        DecodedOp::ArrayPush { arr, val } => {
            u.insert(arr);
            u.insert(val);
        }
        DecodedOp::NewObjectWithProto { dst, proto, .. } => {
            u.insert(proto);
            d.insert(dst);
        }
        DecodedOp::SetClosureUpval { cl, val, .. } => {
            u.insert(cl);
            u.insert(val);
        }
        DecodedOp::LoadCell { dst, cell } => {
            u.insert(cell);
            d.insert(dst);
        }
        DecodedOp::StoreCell { cell, val } => {
            u.insert(cell);
            u.insert(val);
        }
        DecodedOp::NewClosure1 { dst, uv, .. } => {
            u.insert(uv);
            d.insert(dst);
        }
        DecodedOp::Call { dst, base, argc } => {
            u.insert(base);
            if (base as u16 + 1) < num_regs {
                u.insert(base + 1);
            }
            for k in 0..argc {
                let r = (base as u16) + 2 + (k as u16);
                if r < num_regs {
                    u.insert(r as u8);
                }
            }
            d.insert(dst);
        }
        DecodedOp::Construct { dst, base, argc } => {
            u.insert(base);
            for k in 0..argc {
                let r = (base as u16) + 2 + (k as u16);
                if r < num_regs {
                    u.insert(r as u8);
                }
            }
            d.insert(dst);
        }
        DecodedOp::CallBuiltin { dst, base, argc, .. } => {
            for k in 0..argc {
                let r = (base as u16) + (k as u16);
                if r < num_regs {
                    u.insert(r as u8);
                }
            }
            d.insert(dst);
        }
        DecodedOp::Call0 { dst, callee } => {
            u.insert(callee);
            d.insert(dst);
        }
        DecodedOp::Call1 { dst, callee, a0 } => {
            u.insert(callee);
            u.insert(a0);
            d.insert(dst);
        }
        DecodedOp::Call2 { dst, callee, a0, a1 } => {
            u.insert(callee);
            u.insert(a0);
            u.insert(a1);
            d.insert(dst);
        }
        DecodedOp::Call3 {
            dst,
            callee,
            a0,
            a1,
            a2,
        } => {
            u.insert(callee);
            u.insert(a0);
            u.insert(a1);
            u.insert(a2);
            d.insert(dst);
        }
        DecodedOp::CallThis0 { dst, callee, this_r } => {
            u.insert(callee);
            u.insert(this_r);
            d.insert(dst);
        }
        DecodedOp::CallThis1 {
            dst,
            callee,
            this_r,
            a0,
        } => {
            u.insert(callee);
            u.insert(this_r);
            u.insert(a0);
            d.insert(dst);
        }
        DecodedOp::CallThis2 {
            dst,
            callee,
            this_r,
            a0,
            a1,
        } => {
            u.insert(callee);
            u.insert(this_r);
            u.insert(a0);
            u.insert(a1);
            d.insert(dst);
        }
        DecodedOp::InstanceOf { dst, lhs, rhs } => {
            u.insert(lhs);
            u.insert(rhs);
            d.insert(dst);
        }
        DecodedOp::In { dst, key, obj } => {
            u.insert(key);
            u.insert(obj);
            d.insert(dst);
        }
    }
    (u, d)
}

pub(crate) fn op_normal_succs(
    op: DecodedOp,
    idx: usize,
    len: usize,
    pc_to_idx: &BTreeMap<usize, usize>,
) -> [Option<usize>; 2] {
    let fallthrough = (idx + 1 < len).then_some(idx + 1);
    match op {
        DecodedOp::Ret(_)
        | DecodedOp::RetUndef
        | DecodedOp::Throw(_)
        | DecodedOp::ThrowError { .. } => [None, None],
        DecodedOp::Jmp { target } | DecodedOp::Jmp32 { target } => {
            [pc_to_idx.get(&target).copied(), None]
        }
        DecodedOp::JTrue { target, .. }
        | DecodedOp::JFalse { target, .. }
        | DecodedOp::JNullish { target, .. }
        | DecodedOp::JNotNullish { target, .. }
        | DecodedOp::JTypeOf { target, .. }
        | DecodedOp::IterNext { target, .. }
        | DecodedOp::JLess { target, .. }
        | DecodedOp::JLessN { target, .. }
        | DecodedOp::JLeN { target, .. }
        | DecodedOp::JStrictEq { target, .. }
        | DecodedOp::JStrictNeq { target, .. }
        | DecodedOp::JStrictEqI8 { target, .. }
        | DecodedOp::JStrictNeqI8 { target, .. }
        | DecodedOp::IncAndJLessN { target, .. } => {
            [pc_to_idx.get(&target).copied(), fallthrough]
        }
        _ => [fallthrough, None],
    }
}

fn compute_liveness(
    insts: &[Inst],
    handlers: &[ExceptionHandler],
    num_regs: u16,
) -> (Vec<RegSet>, Vec<RegSet>, BTreeMap<usize, usize>) {
    let n = insts.len();
    let mut pc_to_idx = BTreeMap::new();
    for (i, inst) in insts.iter().enumerate() {
        pc_to_idx.insert(inst.pc, i);
    }

    let mut uses = vec![RegSet::EMPTY; n];
    let mut defs = vec![RegSet::EMPTY; n];
    let mut succs = vec![[None, None]; n];
    let mut exc_targets: Vec<Vec<(usize, u16)>> = vec![Vec::new(); n];

    for (i, inst) in insts.iter().enumerate() {
        let (u, d) = op_use_def(inst.op, num_regs);
        uses[i] = u;
        defs[i] = d;
        succs[i] = op_normal_succs(inst.op, i, n, &pc_to_idx);
        for h in handlers {
            if (h.try_start as usize) <= inst.pc
                && inst.pc < (h.try_end as usize)
                && let Some(&h_idx) = pc_to_idx.get(&(h.handler_pc as usize))
            {
                exc_targets[i].push((h_idx, h.exc_reg));
            }
        }
    }

    let mut live_in = vec![RegSet::EMPTY; n];
    let mut live_after = vec![RegSet::EMPTY; n];

    loop {
        let mut changed = false;
        for i in (0..n).rev() {
            let mut normal_out = RegSet::EMPTY;
            for s in succs[i].into_iter().flatten() {
                normal_out.union_with(live_in[s]);
            }
            let mut exc_out = RegSet::EMPTY;
            for &(h_idx, exc_reg) in &exc_targets[i] {
                let mut h_live = live_in[h_idx];
                if let Ok(r) = u8::try_from(exc_reg) {
                    h_live.remove(r);
                }
                exc_out.union_with(h_live);
            }
            // Exception throw happens BEFORE `defs[i]` is written, so `exc_out` is NOT masked by `defs[i]`.
            let after = exc_out.union(normal_out.difference(defs[i]));
            let lin = uses[i].union(after);
            if after != live_after[i] {
                live_after[i] = after;
                changed = true;
            }
            if lin != live_in[i] {
                live_in[i] = lin;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    (live_in, live_after, pc_to_idx)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn regset_ops_and_iter() {
        let mut s = RegSet::EMPTY;
        assert!(s.is_empty());
        s.insert(0);
        s.insert(63);
        s.insert(64);
        s.insert(191);
        s.insert(255);
        assert_eq!(s.len(), 5);
        assert_eq!(s.iter().collect::<Vec<_>>(), vec![0, 63, 64, 191, 255]);
        s.remove(64);
        assert!(!s.contains(64));
        assert_eq!(s.iter().collect::<Vec<_>>(), vec![0, 63, 191, 255]);
    }

    #[test]
    fn liveness_preserves_dst_when_live_in_exception_handler() {
        // pc 0: LoadI8 r0, 1
        // pc 3: Call0 dst=r0, callee=r1   (inside try [3..7) -> handler pc 9, exc_reg=r2)
        // pc 7: Ret r0
        // pc 9: Ret r0                    (handler reads pre-call r0!)
        let insts = vec![
            Inst { pc: 0, len: 3, op: DecodedOp::LoadI8 { dst: 0, imm: 1 } },
            Inst { pc: 3, len: 4, op: DecodedOp::Call0 { dst: 0, callee: 1 } },
            Inst { pc: 7, len: 2, op: DecodedOp::Ret(0) },
            Inst { pc: 9, len: 2, op: DecodedOp::Ret(0) },
        ];
        let handlers = vec![ExceptionHandler {
            try_start: 3,
            try_end: 7,
            handler_pc: 9,
            exc_reg: 2,
            pad: 0,
        }];
        let (live_in, live_after, _) = compute_liveness(&insts, &handlers, 4);
        // At pc 3 (Call0), r0 MUST remain live in both `live_after` and `live_in`
        // because throwing jumps to pc 9 BEFORE r0 is overwritten!
        assert!(live_after[1].contains(0));
        assert!(live_in[1].contains(0));
        assert!(live_in[1].contains(1));
        assert!(!live_after[1].contains(2));
        // At pc 0, r1 is live-in (needed at pc 3), r0 is defined at pc 0 so not live-in.
        assert!(!live_in[0].contains(0));
        assert!(live_in[0].contains(1));
    }
}
