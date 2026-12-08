//! Pure numeric & bitwise-closed `int32` zero-frame self-recursive AOT specialization (`LLP 0018.000`).
//!
//! Emits a zero-`CallFrame` recursive helper `{prefix}_dnum_{fn_id}` (either pure `int32_t`
//! when all arithmetic is provably non-overflowing or bitwise-closed `Add`/`Sub`, or IEEE-754
//! `double` with `-ffp-contract=off -fno-fast-math`), invoked from an entry guard at the top of
//! `{prefix}_fn_{fn_id}` gated on `VM_FLAG_FAST_DIRECT_OK` (unlimited fuel, no deadline, no
//! `InterruptHandle`, no attached `ProfilerSink`).
//!
//! Enforces every Pass 2 soundness invariant:
//! - Supports both classic script self-calls (`GetGlobalById`, `num_upvalues == 0`) AND ES module
//!   self-calls (`GetUpval(0)` / `LoadCell(GetUpval(0))`, `num_upvalues == 1`),
//! - `IBEX_INTERNAL_STACK_OVERFLOW` stays strictly private inside `{prefix}_fn_{fn_id}` (never
//!   returned across `IbexAotFn`),
//! - Overflow depth checked BEFORE `--(*budget_io)` with `callee_fregs.max(1)` & `fp+1 < frames_end`
//!   guards, reporting reached depth to `ibex_slow_stack_overflow_aot` for `RangeError.stack` parity,
//! - Zero mid-recursion replay bailouts and zero `Mul` wrapping in `int32_t` mode.
//!
//! @ref LLP 0018.000#23-pure-numeric--bitwise-closed-int32-direct-entry-points-cratesibex-aotsrcdirect_numrs — zero-frame direct numeric recursion

use crate::analyze::{DecodedOp, FuncAnalysis, RegSet, op_use_def};
use crate::loop_opt::canonical_f64_bits;
use crate::math_opt::{MathOp, ascii_string_at, emit_math_c_expr, match_math_op};
use ibex_bc::ModuleView;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum DirectNumMode {
    F64,
    I32,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum SelfBindKind {
    /// `num_upvalues == 0`: self-calls load `globalThis[atom]` via `ics[ic]`.
    Global { atom: u16, ic: u8 },
    /// `num_upvalues == 1`: self-calls load `upval[0]` directly.
    UpvalDirect,
    /// `num_upvalues == 1`: self-calls load `LoadCell(upval[0])`.
    UpvalCell,
}

#[derive(Clone, Debug)]
pub struct DirectNumPlan {
    pub mode: DirectNumMode,
    pub bind: SelfBindKind,
    pub num_params: u8,
    pub uses_math: bool,
    pub math_global_ics: Vec<u8>,
    pub self_call_insts: BTreeMap<usize, (u8, Vec<u8>)>, // call_idx -> (dst, arg_regs)
    pub math_calls: BTreeMap<usize, (MathOp, u8, u8, Option<u8>)>, // call_idx -> (op, dst, a0, a1)
    pub skip_insts: BTreeSet<usize>, // self-bind loads, Math global/get loads, LoadUndef this
    pub num_regs: Vec<u8>,
    pub bool_regs: Vec<u8>,
    /// Instruction indices (`JTrue`/`JFalse`/`Not`) whose operand is currently a `bool` (`_b{r}`).
    pub cond_is_bool: BTreeSet<usize>,
    /// For `I32` mode: `inst_idx` of `Add`/`Sub` ops proven bitwise-closed (safe wrapping via `uint32_t`).
    pub i32_wrap_ops: BTreeSet<usize>,
}

fn jump_target(op: &DecodedOp) -> Option<usize> {
    match *op {
        DecodedOp::Jmp { target }
        | DecodedOp::Jmp32 { target }
        | DecodedOp::JTrue { target, .. }
        | DecodedOp::JFalse { target, .. }
        | DecodedOp::JLess { target, .. }
        | DecodedOp::JLessN { target, .. }
        | DecodedOp::JLeN { target, .. }
        | DecodedOp::IncAndJLessN { target, .. }
        | DecodedOp::JStrictEq { target, .. }
        | DecodedOp::JStrictNeq { target, .. } => Some(target),
        _ => None,
    }
}

/// Analyze `fa` for zero-frame self-recursive numeric/int32 specialization.
pub fn analyze_direct_num(view: &ModuleView<'_>, fa: &FuncAnalysis) -> Option<DirectNumPlan> {
    if !fa.handlers.is_empty()
        || (fa.meta.flags & (ibex_bc::FUNC_FLAG_CLASS_CTOR | ibex_bc::FUNC_FLAG_NEEDS_ARGC)) != 0
        || fa.meta.num_params == 0
        || fa.meta.num_params > 4
        || fa.meta.num_regs > 24
        || fa.insts.len() > 80
        || fa.meta.num_upvalues > 1
    {
        return None;
    }

    let insts = &fa.insts;
    let nparams = fa.meta.num_params as u8;
    let num_upvals = fa.meta.num_upvalues;

    let mut bind: Option<SelfBindKind> = None;
    let mut math_global_ics: BTreeSet<u8> = BTreeSet::new();
    let mut self_call_insts: BTreeMap<usize, (u8, Vec<u8>)> = BTreeMap::new();
    let mut math_calls: BTreeMap<usize, (MathOp, u8, u8, Option<u8>)> = BTreeMap::new();
    let mut skip_insts: BTreeSet<usize> = BTreeSet::new();

    // Per-basic-block trackers for self-binding, Math, and LoadUndef `this`.
    let mut cur_self_reg: BTreeMap<u8, (usize, SelfBindKind)> = BTreeMap::new();
    let mut cur_upval0_reg: BTreeMap<u8, usize> = BTreeMap::new();
    let mut cur_math_reg: BTreeMap<u8, usize> = BTreeMap::new();
    let mut cur_math_get: BTreeMap<u8, (usize, &str)> = BTreeMap::new();
    let mut cur_undef_reg: BTreeMap<u8, usize> = BTreeMap::new();

    for (idx, inst) in insts.iter().enumerate() {
        if fa.label_pcs.contains(&inst.pc) {
            cur_self_reg.clear();
            cur_upval0_reg.clear();
            cur_math_reg.clear();
            cur_math_get.clear();
            cur_undef_reg.clear();
        }
        match inst.op {
            DecodedOp::GetGlobalById { dst, atom, ic } => {
                if ascii_string_at(view, atom) == Some("Math") {
                    math_global_ics.insert(ic);
                    cur_math_reg.insert(dst, idx);
                    skip_insts.insert(idx);
                    continue;
                }
                if num_upvals != 0 {
                    return None;
                }
                let k = SelfBindKind::Global { atom, ic };
                if let Some(prev) = bind {
                    match prev {
                        SelfBindKind::Global { atom: pa, .. } if pa == atom => {}
                        _ => return None,
                    }
                } else {
                    bind = Some(k);
                }
                cur_self_reg.insert(dst, (idx, k));
                skip_insts.insert(idx);
                continue;
            }
            DecodedOp::GetUpval { dst, idx: 0 } if num_upvals == 1 => {
                cur_upval0_reg.insert(dst, idx);
                cur_self_reg.insert(dst, (idx, SelfBindKind::UpvalDirect));
                skip_insts.insert(idx);
                continue;
            }
            DecodedOp::LoadCell { dst, cell } if num_upvals == 1 => {
                if cur_upval0_reg.contains_key(&cell) {
                    cur_self_reg.insert(dst, (idx, SelfBindKind::UpvalCell));
                    skip_insts.insert(idx);
                    continue;
                }
                return None;
            }
            DecodedOp::GetById { dst, obj, atom, .. } => {
                if !cur_math_reg.contains_key(&obj) {
                    return None;
                }
                let name = ascii_string_at(view, atom)?;
                if match_math_op(name, 1).is_none() && match_math_op(name, 2).is_none() {
                    return None;
                }
                cur_math_get.insert(dst, (idx, name));
                skip_insts.insert(idx);
                continue;
            }
            DecodedOp::LoadUndef(dst) => {
                cur_undef_reg.insert(dst, idx);
                continue;
            }
            DecodedOp::Call { dst, base, argc } => {
                if let Some((_gidx, name)) = cur_math_get.remove(&base) {
                    let mop = match_math_op(name, argc)?;
                    let a0 = base + 2;
                    let a1 = if argc == 2 { Some(base + 3) } else { None };
                    math_calls.insert(idx, (mop, dst, a0, a1));
                    continue;
                }
                let (_sidx, sk) = cur_self_reg.get(&base).copied()?;
                if argc != nparams {
                    return None;
                }
                let undef_idx = cur_undef_reg.remove(&(base + 1))?;
                skip_insts.insert(undef_idx);
                if let Some(prev) = bind {
                    match (prev, sk) {
                        (SelfBindKind::Global { atom: a, .. }, SelfBindKind::Global { atom: b, .. })
                            if a == b => {}
                        (SelfBindKind::UpvalDirect, SelfBindKind::UpvalDirect)
                        | (SelfBindKind::UpvalCell, SelfBindKind::UpvalCell) => {}
                        _ => return None,
                    }
                } else {
                    bind = Some(sk);
                }
                let args = (0..argc).map(|k| base + 2 + k).collect();
                self_call_insts.insert(idx, (dst, args));
                continue;
            }
            DecodedOp::Call0 { dst, callee }
            | DecodedOp::Call1 { dst, callee, .. }
            | DecodedOp::Call2 { dst, callee, .. }
            | DecodedOp::Call3 { dst, callee, .. } => {
                let (_sidx, sk) = cur_self_reg.get(&callee).copied()?;
                let args = match inst.op {
                    DecodedOp::Call0 { .. } => vec![],
                    DecodedOp::Call1 { a0, .. } => vec![a0],
                    DecodedOp::Call2 { a0, a1, .. } => vec![a0, a1],
                    DecodedOp::Call3 { a0, a1, a2, .. } => vec![a0, a1, a2],
                    _ => unreachable!(),
                };
                if args.len() != nparams as usize {
                    return None;
                }
                if let Some(prev) = bind {
                    match (prev, sk) {
                        (SelfBindKind::Global { atom: a, .. }, SelfBindKind::Global { atom: b, .. })
                            if a == b => {}
                        (SelfBindKind::UpvalDirect, SelfBindKind::UpvalDirect)
                        | (SelfBindKind::UpvalCell, SelfBindKind::UpvalCell) => {}
                        _ => return None,
                    }
                } else {
                    bind = Some(sk);
                }
                self_call_insts.insert(idx, (dst, args));
                continue;
            }
            _ => {}
        }
        let (_, defs) = op_use_def(inst.op, fa.meta.num_regs);
        for r in defs.iter() {
            cur_self_reg.remove(&r);
            cur_upval0_reg.remove(&r);
            cur_math_reg.remove(&r);
            cur_math_get.remove(&r);
            cur_undef_reg.remove(&r);
        }
        if jump_target(&inst.op).is_some() {
            cur_self_reg.clear();
            cur_upval0_reg.clear();
            cur_math_reg.clear();
            cur_math_get.clear();
            cur_undef_reg.clear();
        }
    }

    let bind = bind?;
    if self_call_insts.is_empty() {
        return None;
    }

    // Verify all non-skipped instructions are pure numeric/boolean ops and track per-inst bool vs num regs.
    let mut num_regs_set: BTreeSet<u8> = (0..nparams).collect();
    let mut bool_regs_set: BTreeSet<u8> = BTreeSet::new();
    let mut cond_is_bool: BTreeSet<usize> = BTreeSet::new();
    let mut cur_bool = RegSet::EMPTY;
    let mut has_ret = false;

    for (idx, inst) in insts.iter().enumerate() {
        if fa.label_pcs.contains(&inst.pc) {
            cur_bool = RegSet::EMPTY;
        }
        if skip_insts.contains(&idx) {
            continue;
        }
        if let Some((dst, args)) = self_call_insts.get(&idx) {
            num_regs_set.insert(*dst);
            cur_bool.remove(*dst);
            for &ar in args {
                num_regs_set.insert(ar);
            }
            continue;
        }
        if let Some(&(_, dst, a0, a1)) = math_calls.get(&idx) {
            num_regs_set.insert(dst);
            cur_bool.remove(dst);
            num_regs_set.insert(a0);
            if let Some(a1r) = a1 {
                num_regs_set.insert(a1r);
            }
            continue;
        }
        match inst.op {
            DecodedOp::LoadZero(dst)
            | DecodedOp::LoadI8 { dst, .. }
            | DecodedOp::LoadI32 { dst, .. }
            | DecodedOp::LoadConstF64 { dst, .. } => {
                num_regs_set.insert(dst);
                cur_bool.remove(dst);
            }
            DecodedOp::Mov { dst, src } => {
                num_regs_set.insert(dst);
                num_regs_set.insert(src);
                cur_bool.remove(dst);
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
            | DecodedOp::UShr { dst, a, b } => {
                num_regs_set.insert(dst);
                cur_bool.remove(dst);
                num_regs_set.insert(a);
                num_regs_set.insert(b);
            }
            DecodedOp::Neg { dst, src }
            | DecodedOp::BitNot { dst, src }
            | DecodedOp::AddI8N { dst, src, .. }
            | DecodedOp::BitAndI8N { dst, src, .. } => {
                num_regs_set.insert(dst);
                cur_bool.remove(dst);
                num_regs_set.insert(src);
            }
            DecodedOp::Lt { dst, a, b }
            | DecodedOp::Le { dst, a, b }
            | DecodedOp::Gt { dst, a, b }
            | DecodedOp::Ge { dst, a, b }
            | DecodedOp::StrictEq { dst, a, b }
            | DecodedOp::StrictNeq { dst, a, b } => {
                bool_regs_set.insert(dst);
                cur_bool.insert(dst);
                num_regs_set.insert(a);
                num_regs_set.insert(b);
            }
            DecodedOp::Not { dst, src } => {
                bool_regs_set.insert(dst);
                if cur_bool.contains(src) {
                    cond_is_bool.insert(idx);
                } else {
                    num_regs_set.insert(src);
                }
                cur_bool.insert(dst);
            }
            DecodedOp::Jmp { .. } | DecodedOp::Jmp32 { .. } => {}
            DecodedOp::JTrue { cond, .. } | DecodedOp::JFalse { cond, .. } => {
                if cur_bool.contains(cond) {
                    cond_is_bool.insert(idx);
                } else {
                    num_regs_set.insert(cond);
                }
            }
            DecodedOp::JLess { a, b, .. }
            | DecodedOp::JLessN { a, b, .. }
            | DecodedOp::JLeN { a, b, .. }
            | DecodedOp::IncAndJLessN { ra: a, rb: b, .. }
            | DecodedOp::JStrictEq { a, b, .. }
            | DecodedOp::JStrictNeq { a, b, .. } => {
                num_regs_set.insert(a);
                num_regs_set.insert(b);
            }
            DecodedOp::Ret(r) => {
                num_regs_set.insert(r);
                has_ret = true;
            }
            // `ibex-compile` appends an unreachable trailing `RetUndef` after every function body.
            DecodedOp::RetUndef
                if idx > 0
                    && !fa.label_pcs.contains(&inst.pc)
                    && matches!(
                        insts[idx - 1].op,
                        DecodedOp::Ret(_) | DecodedOp::Jmp { .. } | DecodedOp::Jmp32 { .. }
                    ) =>
            {
                skip_insts.insert(idx);
            }
            _ => return None,
        }
    }
    if !has_ret {
        return None;
    }

    // Check if the function qualifies for pure `int32_t` mode (ZERO mid-recursion bailout, ZERO Mul wrapping!):
    let (mode, i32_wrap_ops) = check_exact_i32_mode(view, fa, &skip_insts, &self_call_insts, &math_calls);

    Some(DirectNumPlan {
        mode,
        bind,
        num_params: nparams,
        uses_math: !math_calls.is_empty(),
        math_global_ics: math_global_ics.into_iter().collect(),
        self_call_insts,
        math_calls,
        skip_insts,
        num_regs: num_regs_set.into_iter().collect(),
        bool_regs: bool_regs_set.into_iter().collect(),
        cond_is_bool,
        i32_wrap_ops,
    })
}

/// Prove whether `fa` can execute identically in pure `int32_t` with ZERO mid-recursion overflow bailouts.
/// Accepts:
/// - Bitwise-closed `Add`/`Sub` (where `dst` is consumed immediately by a bitwise op and dead after),
/// - Small subtractions `p - c` (`1 <= c <= 8`) on an unmodified parameter `p` after a dominating
///   entry base-case guard (`p <= k` or `p < k` with `k >= 0` jumping directly to `Ret`)!
fn check_exact_i32_mode(
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
    skip_insts: &BTreeSet<usize>,
    self_call_insts: &BTreeMap<usize, (u8, Vec<u8>)>,
    math_calls: &BTreeMap<usize, (MathOp, u8, u8, Option<u8>)>,
) -> (DirectNumMode, BTreeSet<usize>) {
    if !math_calls.is_empty() || fa.has_loops {
        return (DirectNumMode::F64, BTreeSet::new());
    }
    let insts = &fa.insts;
    let n = insts.len();
    let nparams = fa.meta.num_params as u8;

    // Track known small constant values per register in the entry basic block & find base-case
    // guarded params (`if (p <= k) return ...;`, `k >= 0`).
    let mut param_mutated = RegSet::EMPTY;
    for (idx, inst) in insts.iter().enumerate() {
        if skip_insts.contains(&idx) {
            continue;
        }
        let (_, defs) = op_use_def(inst.op, fa.meta.num_regs);
        param_mutated.union_with(defs);
    }

    // Find the first instruction index after which param `p` is guaranteed `p > 0` (so `p - 1..=8` never underflows!).
    let mut guarded_param_from: BTreeMap<u8, usize> = BTreeMap::new();
    let mut const_i32: BTreeMap<u8, i32> = BTreeMap::new();
    for (idx, inst) in insts.iter().enumerate() {
        if idx > 0 && fa.label_pcs.contains(&inst.pc) {
            break; // Entry block ended.
        }
        match inst.op {
            DecodedOp::LoadZero(dst) => {
                const_i32.insert(dst, 0);
            }
            DecodedOp::LoadI8 { dst, imm } => {
                const_i32.insert(dst, imm as i32);
            }
            DecodedOp::LoadI32 { dst, imm } => {
                const_i32.insert(dst, imm);
            }
            // Case 1: `if (p <= c) return ...` lowered as `JLeN(p, c_reg, L_ret)` where `L_ret` is `Ret(...)`
            // OR `Le(b, p, c_reg); JFalse(b, L_body); Ret(...); L_body:`.
            DecodedOp::JLeN { a, b, target } if a < nparams && !param_mutated.contains(a) => {
                if let Some(&c) = const_i32.get(&b)
                    && c >= 0
                    && fa.pc_to_idx.get(&target).is_some_and(|&ti| matches!(insts[ti].op, DecodedOp::Ret(_)))
                {
                    guarded_param_from.entry(a).or_insert(idx + 1);
                }
            }
            DecodedOp::JLess { a, b, target } | DecodedOp::JLessN { a, b, target } => {
                // `if (p < c) return ...` -> p >= c after branch; OR `if (c < p) goto body; return ...;` -> p > c at body!
                if a < nparams && !param_mutated.contains(a) {
                    if let Some(&c) = const_i32.get(&b)
                        && c >= 1
                        && fa.pc_to_idx.get(&target).is_some_and(|&ti| matches!(insts[ti].op, DecodedOp::Ret(_)))
                    {
                        guarded_param_from.entry(a).or_insert(idx + 1);
                    }
                } else if b < nparams
                    && !param_mutated.contains(b)
                    && let Some(&c) = const_i32.get(&a)
                    && c >= 0
                    && idx + 1 < n
                    && matches!(insts[idx + 1].op, DecodedOp::Ret(_))
                    && let Some(&ti) = fa.pc_to_idx.get(&target)
                {
                    guarded_param_from.entry(b).or_insert(ti);
                }
            }
            DecodedOp::Le { dst, a, b } if a < nparams && !param_mutated.contains(a) => {
                if let Some(&c) = const_i32.get(&b)
                    && c >= 0
                    && idx + 2 < n
                    && let DecodedOp::JFalse { cond, target } = insts[idx + 1].op
                    && cond == dst
                    && let Some(&ti) = fa.pc_to_idx.get(&target)
                    && ti > idx + 2
                    && ti <= idx + 6
                    && matches!(insts[ti - 1].op, DecodedOp::Ret(_))
                    && ((idx + 2)..(ti - 1)).all(|k| jump_target(&insts[k].op).is_none())
                {
                    guarded_param_from.entry(a).or_insert(ti);
                }
            }
            DecodedOp::Lt { dst, a, b } if a < nparams && !param_mutated.contains(a) => {
                if let Some(&c) = const_i32.get(&b)
                    && c >= 1
                    && idx + 2 < n
                    && let DecodedOp::JFalse { cond, target } = insts[idx + 1].op
                    && cond == dst
                    && let Some(&ti) = fa.pc_to_idx.get(&target)
                    && ti > idx + 2
                    && ti <= idx + 6
                    && matches!(insts[ti - 1].op, DecodedOp::Ret(_))
                    && ((idx + 2)..(ti - 1)).all(|k| jump_target(&insts[k].op).is_none())
                {
                    guarded_param_from.entry(a).or_insert(ti);
                }
            }
            _ => {}
        }
    }

    let mut wrap_ops = BTreeSet::new();
    let mut block_consts: BTreeMap<u8, i32> = BTreeMap::new();
    for (idx, inst) in insts.iter().enumerate() {
        if fa.label_pcs.contains(&inst.pc) {
            block_consts.clear();
        }
        if skip_insts.contains(&idx) || self_call_insts.contains_key(&idx) {
            continue;
        }
        match inst.op {
            DecodedOp::LoadZero(dst) => {
                block_consts.insert(dst, 0);
            }
            DecodedOp::LoadI8 { dst, imm } => {
                block_consts.insert(dst, imm as i32);
            }
            DecodedOp::LoadI32 { dst, imm } => {
                block_consts.insert(dst, imm);
            }
            DecodedOp::LoadConstF64 { dst, idx: cid } => {
                let Some(v) = view.const_f64(cid) else {
                    return (DirectNumMode::F64, BTreeSet::new());
                };
                if v.is_nan()
                    || v.is_infinite()
                    || v.to_bits() == 0x8000_0000_0000_0000u64
                    || v < i32::MIN as f64
                    || v > i32::MAX as f64
                    || (v as i32) as f64 != v
                {
                    return (DirectNumMode::F64, BTreeSet::new());
                }
                block_consts.insert(dst, v as i32);
            }
            DecodedOp::Mul { .. }
            | DecodedOp::MulN { .. }
            | DecodedOp::Div { .. }
            | DecodedOp::DivN { .. }
            | DecodedOp::Mod { .. }
            | DecodedOp::Neg { .. }
            | DecodedOp::UShr { .. }
            | DecodedOp::IncAndJLessN { .. } => {
                // Never wrap Mul/Div/Mod/Neg/UShr in i32 mode (preserve exact f64 semantics!).
                return (DirectNumMode::F64, BTreeSet::new());
            }
            DecodedOp::AddI8N { dst, src, imm } => {
                let dominated_dec = (-8..0).contains(&imm)
                    && guarded_param_from.get(&src).is_some_and(|&from| idx >= from);
                let bw_closed = is_immediately_bitwise_closed(fa, idx, dst);
                if !dominated_dec && !bw_closed {
                    return (DirectNumMode::F64, BTreeSet::new());
                }
                if bw_closed {
                    wrap_ops.insert(idx);
                }
                block_consts.remove(&dst);
            }
            DecodedOp::Add { dst, .. } | DecodedOp::AddN { dst, .. } => {
                if !is_immediately_bitwise_closed(fa, idx, dst) {
                    return (DirectNumMode::F64, BTreeSet::new());
                }
                wrap_ops.insert(idx);
                block_consts.remove(&dst);
            }
            DecodedOp::Sub { dst, a, b } | DecodedOp::SubN { dst, a, b } => {
                let dominated_dec = block_consts
                    .get(&b)
                    .is_some_and(|&c| (1..=8).contains(&c))
                    && guarded_param_from.get(&a).is_some_and(|&from| idx >= from);
                let bw_closed = is_immediately_bitwise_closed(fa, idx, dst);
                if !dominated_dec && !bw_closed {
                    return (DirectNumMode::F64, BTreeSet::new());
                }
                if bw_closed {
                    wrap_ops.insert(idx);
                }
                block_consts.remove(&dst);
            }
            _ => {
                let (_, defs) = op_use_def(inst.op, fa.meta.num_regs);
                for r in defs.iter() {
                    block_consts.remove(&r);
                }
            }
        }
    }
    (DirectNumMode::I32, wrap_ops)
}

/// True iff `dst` produced at `idx` is consumed immediately by a bitwise op in the same basic
/// block (skipping `LoadZero`/`LoadI8` for `| 0`) and is dead afterwards!
fn is_immediately_bitwise_closed(fa: &FuncAnalysis, idx: usize, dst: u8) -> bool {
    let insts = &fa.insts;
    let max_j = (idx + 3).min(insts.len());
    for (j, inst_j) in insts.iter().enumerate().take(max_j).skip(idx + 1) {
        if fa.label_pcs.contains(&inst_j.pc) {
            return false;
        }
        match inst_j.op {
            DecodedOp::LoadZero(r) | DecodedOp::LoadI8 { dst: r, .. } if r != dst => continue,
            DecodedOp::BitOr { dst: bd, a, b }
            | DecodedOp::BitAnd { dst: bd, a, b }
            | DecodedOp::BitXor { dst: bd, a, b }
            | DecodedOp::Shl { dst: bd, a, b }
            | DecodedOp::Shr { dst: bd, a, b }
                if a == dst || b == dst =>
            {
                return bd == dst || !fa.live_after[j].contains(dst);
            }
            DecodedOp::BitNot { dst: bd, src } | DecodedOp::BitAndI8N { dst: bd, src, .. }
                if src == dst =>
            {
                return bd == dst || !fa.live_after[j].contains(dst);
            }
            _ => return false,
        }
    }
    false
}

/// Emit the private zero-frame helper `{prefix}_dnum_{fn_id}` (called before `{prefix}_fn_{fn_id}`).
pub fn emit_direct_num_helper(
    out: &mut String,
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
    plan: &DirectNumPlan,
    prefix: &str,
) {
    let fn_id = fa.fn_id;
    let is_i32 = plan.mode == DirectNumMode::I32;
    let ty = if is_i32 { "int32_t" } else { "double" };
    let ret_ty = if is_i32 { "int64_t" } else { "double" };
    let var_pfx = if is_i32 { "_i" } else { "_d" };
    let zero_lit = if is_i32 { "0" } else { "0.0" };

    let ctx_ty = format!("{prefix}_dnum_ctx_{fn_id}");
    if !is_i32 {
        let _ = writeln!(
            out,
            "typedef struct {{ uint64_t calls; uint32_t overflowed; }} {ctx_ty};"
        );
    }

    let mut params = if is_i32 {
        vec!["uint64_t *_dcalls".to_owned(), "uint32_t rem_depth".to_owned()]
    } else {
        vec![format!("{ctx_ty} *_dctx"), "uint32_t rem_depth".to_owned()]
    };
    for p in 0..plan.num_params {
        params.push(format!("{ty} a{p}"));
    }

    let _ = writeln!(
        out,
        "static {ret_ty} {prefix}_dnum_{fn_id}({}) {{",
        params.join(", ")
    );
    if is_i32 {
        let _ = writeln!(out, "    (*_dcalls)++;");
    } else {
        let _ = writeln!(out, "    _dctx->calls++;");
    }
    for &r in &plan.num_regs {
        if r < plan.num_params {
            let _ = writeln!(out, "    {ty} {var_pfx}{r} = a{r};");
        } else {
            let _ = writeln!(out, "    {ty} {var_pfx}{r} = {zero_lit};");
        }
    }
    for &br in &plan.bool_regs {
        let _ = writeln!(out, "    uint32_t _b{br} = 0u;");
    }

    for (idx, inst) in fa.insts.iter().enumerate() {
        let pc = inst.pc;
        if fa.label_pcs.contains(&pc) {
            let _ = writeln!(out, "L_dn_{pc}: ;");
        }
        if plan.skip_insts.contains(&idx) {
            continue;
        }
        if let Some((dst, args)) = plan.self_call_insts.get(&idx) {
            let mut call_args = vec![
                if is_i32 { "_dcalls" } else { "_dctx" }.to_owned(),
                "rem_depth - 1u".to_owned(),
            ];
            for &ar in args {
                call_args.push(format!("{var_pfx}{ar}"));
            }
            let _ = writeln!(out, "    {{");
            if is_i32 {
                let _ = writeln!(
                    out,
                    "        if (__builtin_expect(rem_depth == 0u, 0)) return -1;"
                );
                let _ = writeln!(
                    out,
                    "        int64_t _cre = {prefix}_dnum_{fn_id}({});",
                    call_args.join(", ")
                );
                let _ = writeln!(out, "        if (__builtin_expect(_cre < 0, 0)) return -1;");
                let _ = writeln!(out, "        _i{dst} = (int32_t)(uint32_t)_cre;");
            } else {
                let _ = writeln!(
                    out,
                    "        if (__builtin_expect(rem_depth == 0u, 0)) {{ _dctx->overflowed = 1u; return 0.0; }}"
                );
                let _ = writeln!(
                    out,
                    "        double _cre = {prefix}_dnum_{fn_id}({});",
                    call_args.join(", ")
                );
                let _ = writeln!(
                    out,
                    "        if (__builtin_expect(_dctx->overflowed != 0u, 0)) return 0.0;"
                );
                let _ = writeln!(out, "        _d{dst} = _cre;");
            }
            let _ = writeln!(out, "    }}");
            continue;
        }
        if let Some(&(mop, dst, a0, a1)) = plan.math_calls.get(&idx) {
            let expr = emit_math_c_expr(
                mop,
                &format!("_d{a0}"),
                a1.map(|r| format!("_d{r}")).as_deref(),
            );
            let _ = writeln!(out, "    _d{dst} = {expr};");
            continue;
        }
        let op = inst.op;
        let is_bool = plan.cond_is_bool.contains(&idx);
        if is_i32 {
            emit_dn_i32_op(out, view, op, pc, is_bool);
        } else {
            emit_dn_f64_op(out, view, op, pc, is_bool);
        }
    }
    let _ = writeln!(out, "    return {zero_lit};");
    let _ = writeln!(out, "}}\n");
}

/// Emit the zero-frame entry guard at the top of `{prefix}_fn_{fn_id}`.
pub fn emit_direct_num_entry_guard(
    out: &mut String,
    fa: &FuncAnalysis,
    plan: &DirectNumPlan,
    prefix: &str,
) {
    let fn_id = fa.fn_id;
    let is_i32 = plan.mode == DirectNumMode::I32;
    let mut flag_mask = "VM_FLAG_FAST_DIRECT_OK".to_owned();
    if plan.uses_math {
        flag_mask = "(VM_FLAG_FAST_DIRECT_OK | VM_FLAG_MATH_PRISTINE_LOCKED)".to_owned();
    }
    let mut conds = vec![format!("((vm->vm_fast_flags & {flag_mask}) == {flag_mask})")];
    for p in 0..plan.num_params {
        conds.push(format!("(r{p} < FIRST_TAG_BITS)"));
    }
    let _ = writeln!(out, "    if (__builtin_expect({}, 1)) {{", conds.join(" & "));
    let _ = writeln!(out, "        int _dn_ok = 1;");
    // Verify self-binding matches `fp->closure` ONCE on outer entry!
    match plan.bind {
        SelfBindKind::Global { ic, .. } => {
            let _ = writeln!(out, "        {{ const uint8_t *_go = cage + vm->global_obj; uint32_t _gm, _gsh; memcpy(&_gm, _go, 4); memcpy(&_gsh, _go + 4, 4); uint32_t _gic = _gm >> 16;");
            let _ = writeln!(out, "          const Pic4 *_gp = &ics[{ic}u]; uint64_t _gv = ETAG_UNDEFINED; int _gh = 0;");
            let _ = writeln!(out, "          for (int _k = 0; _k < 4; _k++) {{ if (_gp->entries[_k].shape_id == _gsh) {{ uint32_t _kd = _gp->entries[_k].kind_epoch & 0xffu;");
            let _ = writeln!(out, "              if (_kd == PIC_OWN_INLINE && _gp->entries[_k].slot < _gic) {{ uint32_t _sv; memcpy(&_sv, _go + 16 + (size_t)_gp->entries[_k].slot * 4u, 4); _gv = unpack_sv(cage, _sv); _gh = 1; }}");
            let _ = writeln!(out, "              else if (_kd == PIC_OWN_OVERFLOW && _gic == _gp->entries[_k].aux_u32) {{ uint32_t _ov; memcpy(&_ov, _go + 8, 4); uint32_t _sv; memcpy(&_sv, cage + _ov + 16 + (size_t)_gp->entries[_k].slot * 4u, 4); _gv = unpack_sv(cage, _sv); _gh = 1; }}");
            let _ = writeln!(out, "              break; }} }}");
            let _ = writeln!(out, "          if (!_gh || _gv != fp->closure) _dn_ok = 0; }}");
        }
        SelfBindKind::UpvalDirect => {
            let _ = writeln!(out, "        {{ uint32_t _uv0; memcpy(&_uv0, cage + (uint32_t)fp->closure + 24, 4); if (unpack_sv(cage, _uv0) != fp->closure) _dn_ok = 0; }}");
        }
        SelfBindKind::UpvalCell => {
            let _ = writeln!(out, "        {{ uint32_t _uv0; memcpy(&_uv0, cage + (uint32_t)fp->closure + 24, 4); uint64_t _cu = unpack_sv(cage, _uv0);");
            let _ = writeln!(out, "          if ((_cu & PTAG_MASK) == PTAG_CELL && (uint32_t)_cu != 0u) {{ uint32_t _cv; memcpy(&_cv, cage + (uint32_t)_cu + 8, 4); if (unpack_sv(cage, _cv) != fp->closure) _dn_ok = 0; }} else _dn_ok = 0; }}");
        }
    }
    if plan.uses_math {
        for &mic in &plan.math_global_ics {
            let _ = writeln!(out, "        if (_dn_ok) {{ const uint8_t *_go = cage + vm->global_obj; uint32_t _gm, _gsh; memcpy(&_gm, _go, 4); memcpy(&_gsh, _go + 4, 4); uint32_t _gic = _gm >> 16;");
            let _ = writeln!(out, "          const Pic4 *_gp = &ics[{mic}u]; uint64_t _mv = ETAG_UNDEFINED; int _mh = 0;");
            let _ = writeln!(out, "          for (int _k = 0; _k < 4; _k++) {{ if (_gp->entries[_k].shape_id == _gsh) {{ uint32_t _kd = _gp->entries[_k].kind_epoch & 0xffu;");
            let _ = writeln!(out, "              if (_kd == PIC_OWN_INLINE && _gp->entries[_k].slot < _gic) {{ uint32_t _sv; memcpy(&_sv, _go + 16 + (size_t)_gp->entries[_k].slot * 4u, 4); _mv = unpack_sv(cage, _sv); _mh = 1; }}");
            let _ = writeln!(out, "              else if (_kd == PIC_OWN_OVERFLOW && _gic == _gp->entries[_k].aux_u32) {{ uint32_t _ov; memcpy(&_ov, _go + 8, 4); uint32_t _sv; memcpy(&_sv, cage + _ov + 16 + (size_t)_gp->entries[_k].slot * 4u, 4); _mv = unpack_sv(cage, _sv); _mh = 1; }}");
            let _ = writeln!(out, "              break; }} }}");
            let _ = writeln!(out, "          if (!_mh || _mv != (PTAG_OBJECT | (uint64_t)vm->math_obj)) _dn_ok = 0; }}");
        }
    }
    if is_i32 {
        for p in 0..plan.num_params {
            let _ = writeln!(out, "        double _dp{p} = u64_to_f64(r{p}); int32_t _ip{p} = 0;");
            let _ = writeln!(out, "        if (_dn_ok) {{ if (r{p} != UINT64_C(0x8000000000000000) && _dp{p} >= -2147483648.0 && _dp{p} <= 2147483647.0) {{ _ip{p} = (int32_t)_dp{p}; if ((double)_ip{p} != _dp{p}) _dn_ok = 0; }} else _dn_ok = 0; }}");
        }
    }
    let _ = writeln!(out, "        if (__builtin_expect(_dn_ok, 1)) {{");
    let _ = writeln!(out, "            uint32_t _f_rem = (fp + 1 < vm->frames_end) ? (uint32_t)(vm->frames_end - (fp + 1)) : 0u;");
    let _ = writeln!(out, "            size_t _r_used = (size_t)((fp->regs + fp->num_regs) - vm->reg_stack_base);");
    let _ = writeln!(out, "            size_t _r_cap = (size_t)(vm->reg_stack_end - vm->reg_stack_base);");
    let _ = writeln!(out, "            uint32_t _fregs = fm->num_regs ? (uint32_t)fm->num_regs : 1u;");
    let _ = writeln!(out, "            uint32_t _r_rem = (_r_used < _r_cap) ? (uint32_t)((_r_cap - _r_used) / (size_t)_fregs) : 0u;");
    let _ = writeln!(out, "            uint32_t _d_rem = (vm->aot_depth < IBEX_AOT_MAX_DEPTH) ? (IBEX_AOT_MAX_DEPTH - vm->aot_depth) : 0u;");
    let _ = writeln!(out, "            uint32_t _max_d = _f_rem < _r_rem ? _f_rem : _r_rem;");
    let _ = writeln!(out, "            if (_d_rem < _max_d) _max_d = _d_rem;");
    if is_i32 {
        let _ = writeln!(out, "            uint64_t _dcalls = 0u;");
        let mut call_args = vec!["&_dcalls".to_owned(), "_max_d".to_owned()];
        for p in 0..plan.num_params {
            call_args.push(format!("_ip{p}"));
        }
        let _ = writeln!(
            out,
            "            int64_t _dret = {prefix}_dnum_{fn_id}({});",
            call_args.join(", ")
        );
        let _ = writeln!(out, "            if (_dcalls > 1u) vm->fuel_spent += (_dcalls - 1u);");
        let _ = writeln!(
            out,
            "            if (__builtin_expect(_dret >= 0, 1)) {{ SAVE_BUDGET(); *out_ret = f64_to_u64((double)(int32_t)(uint32_t)_dret); return DISPATCH_OK; }}"
        );
    } else {
        let _ = writeln!(out, "            {prefix}_dnum_ctx_{fn_id} _dctx = {{ 0u, 0u }};");
        let mut call_args = vec!["&_dctx".to_owned(), "_max_d".to_owned()];
        for p in 0..plan.num_params {
            call_args.push(format!("u64_to_f64(r{p})"));
        }
        let _ = writeln!(
            out,
            "            double _dret = {prefix}_dnum_{fn_id}({});",
            call_args.join(", ")
        );
        let _ = writeln!(out, "            if (_dctx.calls > 1u) vm->fuel_spent += (_dctx.calls - 1u);");
        let _ = writeln!(
            out,
            "            if (__builtin_expect(_dctx.overflowed == 0u, 1)) {{ SAVE_BUDGET(); *out_ret = f64_to_u64(_dret); return DISPATCH_OK; }}"
        );
    }
    let _ = writeln!(out, "            vm->fp = fp; vm->cur_ip = fm->code; SAVE_BUDGET();");
    let _ = writeln!(out, "            (void)ibex_slow_stack_overflow_aot(vm, {fn_id}u, _max_d);");
    let _ = writeln!(out, "            return DISPATCH_THROW;");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
}

fn emit_dn_i32_op(out: &mut String, view: &ModuleView<'_>, op: DecodedOp, pc: usize, is_bool: bool) {
    match op {
        DecodedOp::LoadZero(dst) => { let _ = writeln!(out, "    _i{dst} = 0;"); }
        DecodedOp::LoadI8 { dst, imm } => { let _ = writeln!(out, "    _i{dst} = {};", imm as i32); }
        DecodedOp::LoadI32 { dst, imm } => { let _ = writeln!(out, "    _i{dst} = {imm};"); }
        DecodedOp::LoadConstF64 { dst, idx } => {
            let v = view.const_f64(idx).unwrap_or(0.0) as i32;
            let _ = writeln!(out, "    _i{dst} = {v};");
        }
        DecodedOp::Mov { dst, src } => { let _ = writeln!(out, "    _i{dst} = _i{src};"); }
        DecodedOp::Add { dst, a, b } | DecodedOp::AddN { dst, a, b } => {
            let _ = writeln!(out, "    _i{dst} = (int32_t)((uint32_t)_i{a} + (uint32_t)_i{b});");
        }
        DecodedOp::Sub { dst, a, b } | DecodedOp::SubN { dst, a, b } => {
            let _ = writeln!(out, "    _i{dst} = (int32_t)((uint32_t)_i{a} - (uint32_t)_i{b});");
        }
        DecodedOp::AddI8N { dst, src, imm } => {
            let _ = writeln!(out, "    _i{dst} = (int32_t)((uint32_t)_i{src} + (uint32_t)(int32_t)({imm}));");
        }
        DecodedOp::BitAndI8N { dst, src, imm } => {
            let _ = writeln!(out, "    _i{dst} = _i{src} & ({imm});");
        }
        DecodedOp::BitAnd { dst, a, b } => { let _ = writeln!(out, "    _i{dst} = _i{a} & _i{b};"); }
        DecodedOp::BitOr { dst, a, b } => { let _ = writeln!(out, "    _i{dst} = _i{a} | _i{b};"); }
        DecodedOp::BitXor { dst, a, b } => { let _ = writeln!(out, "    _i{dst} = _i{a} ^ _i{b};"); }
        DecodedOp::BitNot { dst, src } => { let _ = writeln!(out, "    _i{dst} = ~_i{src};"); }
        DecodedOp::Shl { dst, a, b } => {
            let _ = writeln!(out, "    _i{dst} = (int32_t)((uint32_t)_i{a} << ((uint32_t)_i{b} & 31u));");
        }
        DecodedOp::Shr { dst, a, b } => {
            let _ = writeln!(out, "    _i{dst} = _i{a} >> ((uint32_t)_i{b} & 31u);");
        }
        DecodedOp::Lt { dst, a, b } => { let _ = writeln!(out, "    _b{dst} = (uint32_t)(_i{a} < _i{b});"); }
        DecodedOp::Le { dst, a, b } => { let _ = writeln!(out, "    _b{dst} = (uint32_t)(_i{a} <= _i{b});"); }
        DecodedOp::Gt { dst, a, b } => { let _ = writeln!(out, "    _b{dst} = (uint32_t)(_i{a} > _i{b});"); }
        DecodedOp::Ge { dst, a, b } => { let _ = writeln!(out, "    _b{dst} = (uint32_t)(_i{a} >= _i{b});"); }
        DecodedOp::StrictEq { dst, a, b } => { let _ = writeln!(out, "    _b{dst} = (uint32_t)(_i{a} == _i{b});"); }
        DecodedOp::StrictNeq { dst, a, b } => { let _ = writeln!(out, "    _b{dst} = (uint32_t)(_i{a} != _i{b});"); }
        DecodedOp::Not { dst, src } => {
            if is_bool {
                let _ = writeln!(out, "    _b{dst} = _b{src} ^ 1u;");
            } else {
                let _ = writeln!(out, "    _b{dst} = (_i{src} == 0) ? 1u : 0u;");
            }
        }
        DecodedOp::Jmp { target } | DecodedOp::Jmp32 { target } => {
            let _ = writeln!(out, "    goto L_dn_{target};");
        }
        DecodedOp::JTrue { cond, target } => {
            let c = if is_bool { format!("_b{cond} != 0u") } else { format!("_i{cond} != 0") };
            let _ = writeln!(out, "    if ({c}) goto L_dn_{target};");
        }
        DecodedOp::JFalse { cond, target } => {
            let c = if is_bool { format!("_b{cond} == 0u") } else { format!("_i{cond} == 0") };
            let _ = writeln!(out, "    if ({c}) goto L_dn_{target};");
        }
        DecodedOp::JLess { a, b, target } | DecodedOp::JLessN { a, b, target } => {
            let _ = writeln!(out, "    if (_i{a} < _i{b}) goto L_dn_{target};");
        }
        DecodedOp::JLeN { a, b, target } => { let _ = writeln!(out, "    if (_i{a} <= _i{b}) goto L_dn_{target};"); }
        DecodedOp::JStrictEq { a, b, target } => { let _ = writeln!(out, "    if (_i{a} == _i{b}) goto L_dn_{target};"); }
        DecodedOp::JStrictNeq { a, b, target } => { let _ = writeln!(out, "    if (_i{a} != _i{b}) goto L_dn_{target};"); }
        DecodedOp::Ret(r) => { let _ = writeln!(out, "    return (int64_t)(uint32_t)_i{r};"); }
        _ => unreachable!("unexpected i32 op at pc {pc}: {op:?}"),
    }
}

fn emit_dn_f64_op(out: &mut String, view: &ModuleView<'_>, op: DecodedOp, pc: usize, is_bool: bool) {
    let emit_br = |out: &mut String, cond: Option<&str>, target: usize| {
        let is_back = target <= pc;
        if let Some(c) = cond {
            if !is_back {
                let _ = writeln!(out, "    if ({c}) goto L_dn_{target};");
                return;
            }
            let _ = writeln!(out, "    if ({c}) {{");
        }
        if is_back {
            let _ = writeln!(out, "        _dctx->calls++;");
        }
        let _ = writeln!(out, "        goto L_dn_{target};");
        if cond.is_some() {
            let _ = writeln!(out, "    }}");
        }
    };
    match op {
        DecodedOp::LoadZero(dst) => { let _ = writeln!(out, "    _d{dst} = 0.0;"); }
        DecodedOp::LoadI8 { dst, imm } => { let _ = writeln!(out, "    _d{dst} = {:.1};", imm as f64); }
        DecodedOp::LoadI32 { dst, imm } => { let _ = writeln!(out, "    _d{dst} = (double)({imm});"); }
        DecodedOp::LoadConstF64 { dst, idx } => {
            let bits = canonical_f64_bits(view.const_f64(idx).unwrap_or(f64::NAN));
            let _ = writeln!(out, "    _d{dst} = u64_to_f64(UINT64_C(0x{bits:016x}));");
        }
        DecodedOp::Mov { dst, src } => { let _ = writeln!(out, "    _d{dst} = _d{src};"); }
        DecodedOp::Add { dst, a, b } | DecodedOp::AddN { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = _d{a} + _d{b};"); }
        DecodedOp::Sub { dst, a, b } | DecodedOp::SubN { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = _d{a} - _d{b};"); }
        DecodedOp::Mul { dst, a, b } | DecodedOp::MulN { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = _d{a} * _d{b};"); }
        DecodedOp::Div { dst, a, b } | DecodedOp::DivN { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = _d{a} / _d{b};"); }
        DecodedOp::Mod { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = fmod(_d{a}, _d{b});"); }
        DecodedOp::Neg { dst, src } => { let _ = writeln!(out, "    _d{dst} = -_d{src};"); }
        DecodedOp::AddI8N { dst, src, imm } => { let _ = writeln!(out, "    _d{dst} = _d{src} + (double)({imm});"); }
        DecodedOp::BitAndI8N { dst, src, imm } => { let _ = writeln!(out, "    _d{dst} = (double)(js_to_i32(_d{src}) & ({imm}));"); }
        DecodedOp::BitAnd { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = (double)(js_to_i32(_d{a}) & js_to_i32(_d{b}));"); }
        DecodedOp::BitOr { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = (double)(js_to_i32(_d{a}) | js_to_i32(_d{b}));"); }
        DecodedOp::BitXor { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = (double)(js_to_i32(_d{a}) ^ js_to_i32(_d{b}));"); }
        DecodedOp::BitNot { dst, src } => { let _ = writeln!(out, "    _d{dst} = (double)(~js_to_i32(_d{src}));"); }
        DecodedOp::Shl { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = (double)(int32_t)((uint32_t)js_to_i32(_d{a}) << ((uint32_t)js_to_i32(_d{b}) & 31u));"); }
        DecodedOp::Shr { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = (double)(js_to_i32(_d{a}) >> ((uint32_t)js_to_i32(_d{b}) & 31u));"); }
        DecodedOp::UShr { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = (double)(((uint32_t)js_to_i32(_d{a})) >> ((uint32_t)js_to_i32(_d{b}) & 31u));"); }
        DecodedOp::Lt { dst, a, b } => { let _ = writeln!(out, "    _b{dst} = (uint32_t)(_d{a} < _d{b});"); }
        DecodedOp::Le { dst, a, b } => { let _ = writeln!(out, "    _b{dst} = (uint32_t)(_d{a} <= _d{b});"); }
        DecodedOp::Gt { dst, a, b } => { let _ = writeln!(out, "    _b{dst} = (uint32_t)(_d{a} > _d{b});"); }
        DecodedOp::Ge { dst, a, b } => { let _ = writeln!(out, "    _b{dst} = (uint32_t)(_d{a} >= _d{b});"); }
        DecodedOp::StrictEq { dst, a, b } => { let _ = writeln!(out, "    _b{dst} = (uint32_t)(_d{a} == _d{b});"); }
        DecodedOp::StrictNeq { dst, a, b } => { let _ = writeln!(out, "    _b{dst} = (uint32_t)(_d{a} != _d{b});"); }
        DecodedOp::Not { dst, src } => {
            if is_bool {
                let _ = writeln!(out, "    _b{dst} = _b{src} ^ 1u;");
            } else {
                let _ = writeln!(out, "    _b{dst} = (_d{src} == 0.0 || _d{src} != _d{src}) ? 1u : 0u;");
            }
        }
        DecodedOp::Jmp { target } | DecodedOp::Jmp32 { target } => emit_br(out, None, target),
        DecodedOp::JTrue { cond, target } => {
            let c = if is_bool { format!("_b{cond} != 0u") } else { format!("(_d{cond} != 0.0 && _d{cond} == _d{cond})") };
            emit_br(out, Some(&c), target);
        }
        DecodedOp::JFalse { cond, target } => {
            let c = if is_bool { format!("_b{cond} == 0u") } else { format!("(_d{cond} == 0.0 || _d{cond} != _d{cond})") };
            emit_br(out, Some(&c), target);
        }
        DecodedOp::JLess { a, b, target } | DecodedOp::JLessN { a, b, target } => emit_br(out, Some(&format!("_d{a} < _d{b}")), target),
        DecodedOp::JLeN { a, b, target } => emit_br(out, Some(&format!("_d{a} <= _d{b}")), target),
        DecodedOp::IncAndJLessN { ra, rb, target } => {
            let _ = writeln!(out, "    _d{ra} += 1.0;");
            emit_br(out, Some(&format!("_d{ra} < _d{rb}")), target);
        }
        DecodedOp::JStrictEq { a, b, target } => emit_br(out, Some(&format!("_d{a} == _d{b}")), target),
        DecodedOp::JStrictNeq { a, b, target } => emit_br(out, Some(&format!("_d{a} != _d{b}")), target),
        DecodedOp::Ret(r) => { let _ = writeln!(out, "    return _d{r};"); }
        _ => unreachable!("unexpected f64 op at pc {pc}: {op:?}"),
    }
}
