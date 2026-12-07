//! Unboxed recursive numeric AOT twins with Option 1B cold-path `CallFrame` materialization.
//!
//! For pure-numeric self-recursive functions (`fib`, `ack`, `tak`, `gcd`, etc.) — both
//! top-level `function f(...)` (`GetGlobalById`) and nested lexical `function f(...)`
//! (`GetUpval` + `LoadCell`) — emits a specialized C11 twin taking unboxed `double`
//! arguments and returning an unboxed `double` directly on the native C stack with ZERO
//! `CallFrame` allocation, ZERO `fp->regs` spill/reload, and ZERO NaN-boxing across
//! recursive calls.
//!
//! On the cold `DISPATCH_BUDGET` pause path (`OutOfFuel`, `--step-fuel 1`, or
//! `InterruptHandle::Pause`), each unwinding C frame materializes its exact boxed
//! `live_after` registers and child `CallFrame` metadata into `entry_fp..entry_fp+depth+1`
//! so `resume_with_fuel()` resumes seamlessly in `dispatch.c` with 100% bit-exact output
//! and `fuel_spent` parity across unlimited and finite-fuel modes.
//!
//! @ref LLP 0021.000#21-unboxed-recursive-numeric-twins-with-cold-path-frame-materialization-option-1b--option-2a — unboxed recursive numeric twins

use crate::analyze::{DecodedOp, FuncAnalysis, RegSet};
use crate::loop_opt::emit_unboxed_body;
use ibex_bc::ModuleView;
use std::collections::BTreeSet;
use std::fmt::Write;

const MAX_TWIN_PARAMS: u16 = 4;
const MAX_TWIN_REGS: u16 = 24;
const MAX_TWIN_INSTS: usize = 96;

/// How a self-recursive numeric twin resolves its own closure binding in bytecode.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SelfBindSource {
    /// Top-level `function f(...)` fetched via `GetGlobalById` on a single global atom.
    Global { atom: u16, first_ic: u8 },
    /// Nested lexical `function f(...)` fetched via `GetUpval uv_idx` -> `LoadCell`.
    UpvalCell {
        uv_idx: u8,
        cell_reg: u8,
        /// `true` when `idx == 1` hoists `LoadCell cell_reg, cell_reg` directly into `cell_reg`.
        hoisted_self_val: bool,
    },
}

/// Static register classification inside an unboxed recursive numeric twin.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TwinRegKind {
    Unused,
    Num,
    Bool,
    SelfCell,
}

/// Sound static non-overflow proof enabling a zero-check `int64_t` recursive twin
/// returning `{ int64_t val; uint64_t budget; }` purely in hardware registers.
///
/// @ref LLP 0021.004#34-register-threaded--outlined-recursive-twins--entry-proven-int64_t-twins-cratesibex-aotsrcdirect_callrs — entry-proven int64_t recursive twins
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IntTwinProof {
    /// Returns only parameters or direct recursive call results (e.g. `tak`, `gcd`), with
    /// call arguments differing from params/results by small constants `[-16, 16]`.
    /// Entry guard: exact non-`-0.0` integers with `|p_i| <= 2^50`.
    ValuePreserving,
    /// Single-parameter recursion (`fib`-like): at most 2 `Call1`s, guarded so `p0 <= 0`
    /// cannot reach any call, every call argument strictly decreases `p0` by `1..=4`,
    /// results combined only by `Add`/`Sub` (plus small constant `|c| <= 16`).
    /// Entry guard: exact non-`-0.0` integer `0 <= p0 <= 64`.
    BoundedDecreasingFib,
}

#[derive(Clone, Debug)]
pub struct NumericTwinInfo {
    pub fn_id: u32,
    pub num_params: u16,
    pub num_regs: u16,
    pub bind: SelfBindSource,
    pub reg_kinds: Vec<TwinRegKind>,
    /// Bitmask of registers holding the self-callee binding *after* each instruction index.
    pub self_callee_after: Vec<u32>,
    pub max_call_argc: u16,
    pub int_proof: Option<IntTwinProof>,
}

fn is_pure_num_op(op: DecodedOp) -> bool {
    matches!(
        op,
        DecodedOp::LoadZero(_)
            | DecodedOp::LoadI8 { .. }
            | DecodedOp::LoadI32 { .. }
            | DecodedOp::LoadConstF64 { .. }
            | DecodedOp::Add { .. }
            | DecodedOp::AddN { .. }
            | DecodedOp::Sub { .. }
            | DecodedOp::SubN { .. }
            | DecodedOp::Mul { .. }
            | DecodedOp::MulN { .. }
            | DecodedOp::Div { .. }
            | DecodedOp::DivN { .. }
            | DecodedOp::Mod { .. }
            | DecodedOp::Neg { .. }
            | DecodedOp::AddI8N { .. }
            | DecodedOp::BitAndI8N { .. }
            | DecodedOp::BitAnd { .. }
            | DecodedOp::BitOr { .. }
            | DecodedOp::BitXor { .. }
            | DecodedOp::BitNot { .. }
            | DecodedOp::Shl { .. }
            | DecodedOp::Shr { .. }
            | DecodedOp::UShr { .. }
    )
}

/// Analyze `fa` and return `Some(NumericTwinInfo)` when it is a sound, pure-numeric
/// self-recursive function eligible for unboxed C11 twin emission.
pub fn analyze_numeric_twin(fa: &FuncAnalysis) -> Option<NumericTwinInfo> {
    let flags = fa.meta.flags;
    if !fa.handlers.is_empty()
        || (flags
            & (ibex_bc::FUNC_FLAG_CLASS_CTOR
                | ibex_bc::FUNC_FLAG_NEEDS_ARGC
                | ibex_bc::FUNC_FLAG_ASYNC
                | ibex_bc::FUNC_FLAG_GENERATOR))
            != 0
        || fa.meta.num_params == 0
        || fa.meta.num_params > MAX_TWIN_PARAMS
        || fa.meta.num_regs > MAX_TWIN_REGS
        || fa.insts.len() > MAX_TWIN_INSTS
    {
        return None;
    }

    let nregs = fa.meta.num_regs as usize;
    let mut kinds = vec![TwinRegKind::Unused; nregs];
    for k in kinds.iter_mut().take(fa.meta.num_params as usize) {
        *k = TwinRegKind::Num;
    }

    let mut bind: Option<SelfBindSource> = None;
    let mut has_self_call = false;
    let mut max_call_argc: u16 = 0;

    // Identify reachable instructions (skip dead trailing `RetUndef` after unconditional `Ret`/`Jmp`).
    let mut reachable = vec![false; fa.insts.len()];
    let mut stack = Vec::new();
    if !fa.insts.is_empty() {
        reachable[0] = true;
        stack.push(0usize);
    }
    while let Some(idx) = stack.pop() {
        let inst = &fa.insts[idx];
        let mut push_pc = |tpc: usize| {
            if let Some(&ti) = fa.pc_to_idx.get(&tpc)
                && !reachable[ti]
            {
                reachable[ti] = true;
                stack.push(ti);
            }
        };
        match inst.op {
            DecodedOp::Ret(_) | DecodedOp::RetUndef => {}
            DecodedOp::Jmp { target } | DecodedOp::Jmp32 { target } => push_pc(target),
            DecodedOp::JTrue { target, .. }
            | DecodedOp::JFalse { target, .. }
            | DecodedOp::JLess { target, .. }
            | DecodedOp::JLessN { target, .. }
            | DecodedOp::JLeN { target, .. }
            | DecodedOp::IncAndJLessN { target, .. }
            | DecodedOp::JStrictEq { target, .. }
            | DecodedOp::JStrictNeq { target, .. } => {
                push_pc(target);
                if idx + 1 < fa.insts.len() && !reachable[idx + 1] {
                    reachable[idx + 1] = true;
                    stack.push(idx + 1);
                }
            }
            _ => {
                if idx + 1 < fa.insts.len() && !reachable[idx + 1] {
                    reachable[idx + 1] = true;
                    stack.push(idx + 1);
                }
            }
        }
    }

    // Track which registers currently hold a fresh self-binding load (`self_callee_mask`)
    // per instruction in basic-block order. This cleanly handles register reuse (e.g. `fib`
    // reusing `r2`/`r3` for both `GetGlobalById` callee temps and numeric operands).
    let set_kind = |kinds: &mut [TwinRegKind], r: u8, want: TwinRegKind| -> bool {
        let idx = r as usize;
        if idx >= kinds.len() {
            return false;
        }
        if kinds[idx] == TwinRegKind::Unused {
            kinds[idx] = want;
            true
        } else {
            kinds[idx] == want
        }
    };

    let mut self_callee_mask: u32 = 0;
    let mut pinned_self_mask: u32 = 0;
    let mut self_callee_after = vec![0u32; fa.insts.len()];

    for (idx, inst) in fa.insts.iter().enumerate() {
        if fa.label_pcs.contains(&inst.pc) {
            self_callee_mask = pinned_self_mask;
        }
        if !reachable[idx] {
            self_callee_after[idx] = 0;
            continue;
        }
        match inst.op {
            DecodedOp::GetGlobalById { dst, atom, ic } => {
                match bind {
                    None => bind = Some(SelfBindSource::Global { atom, first_ic: ic }),
                    Some(SelfBindSource::Global { atom: prev, .. }) if prev == atom => {}
                    _ => return None,
                }
                if (dst as usize) >= nregs || kinds[dst as usize] == TwinRegKind::SelfCell {
                    return None;
                }
                self_callee_mask |= 1u32 << dst;
            }
            DecodedOp::GetUpval { dst, idx: uv_idx } => {
                // Must be the first instruction (prologue upval load) so `cell_reg` is initialized on all paths.
                if idx != 0 {
                    return None;
                }
                match bind {
                    None => {
                        bind = Some(SelfBindSource::UpvalCell {
                            uv_idx,
                            cell_reg: dst,
                            hoisted_self_val: false,
                        })
                    }
                    _ => return None,
                }
                if !set_kind(&mut kinds, dst, TwinRegKind::SelfCell) {
                    return None;
                }
                self_callee_mask &= !(1u32 << dst);
            }
            DecodedOp::LoadCell { dst, cell } => {
                match bind {
                    Some(SelfBindSource::UpvalCell {
                        uv_idx,
                        cell_reg,
                        hoisted_self_val: false,
                    }) if cell_reg == cell => {
                        if dst == cell_reg && idx == 1 {
                            bind = Some(SelfBindSource::UpvalCell {
                                uv_idx,
                                cell_reg,
                                hoisted_self_val: true,
                            });
                            pinned_self_mask = 1u32 << dst;
                            self_callee_mask |= 1u32 << dst;
                        } else {
                            if (dst as usize) >= nregs || kinds[dst as usize] == TwinRegKind::SelfCell {
                                return None;
                            }
                            self_callee_mask |= 1u32 << dst;
                        }
                    }
                    _ => return None,
                }
            }
            DecodedOp::Call1 { dst, callee, a0 } => {
                if (self_callee_mask & (1u32 << callee)) == 0
                    || (self_callee_mask & (1u32 << a0)) != 0
                    || !set_kind(&mut kinds, a0, TwinRegKind::Num)
                    || !set_kind(&mut kinds, dst, TwinRegKind::Num)
                {
                    return None;
                }
                if fa.meta.num_params != 1 {
                    return None;
                }
                self_callee_mask &= !(1u32 << dst);
                has_self_call = true;
                max_call_argc = max_call_argc.max(1);
            }
            DecodedOp::Call2 { dst, callee, a0, a1 } => {
                if (self_callee_mask & (1u32 << callee)) == 0
                    || (self_callee_mask & (1u32 << a0)) != 0
                    || (self_callee_mask & (1u32 << a1)) != 0
                    || !set_kind(&mut kinds, a0, TwinRegKind::Num)
                    || !set_kind(&mut kinds, a1, TwinRegKind::Num)
                    || !set_kind(&mut kinds, dst, TwinRegKind::Num)
                {
                    return None;
                }
                if fa.meta.num_params != 2 {
                    return None;
                }
                self_callee_mask &= !(1u32 << dst);
                has_self_call = true;
                max_call_argc = max_call_argc.max(2);
            }
            DecodedOp::Call3 { dst, callee, a0, a1, a2 } => {
                if (self_callee_mask & (1u32 << callee)) == 0
                    || (self_callee_mask & (1u32 << a0)) != 0
                    || (self_callee_mask & (1u32 << a1)) != 0
                    || (self_callee_mask & (1u32 << a2)) != 0
                    || !set_kind(&mut kinds, a0, TwinRegKind::Num)
                    || !set_kind(&mut kinds, a1, TwinRegKind::Num)
                    || !set_kind(&mut kinds, a2, TwinRegKind::Num)
                    || !set_kind(&mut kinds, dst, TwinRegKind::Num)
                {
                    return None;
                }
                if fa.meta.num_params != 3 {
                    return None;
                }
                self_callee_mask &= !(1u32 << dst);
                has_self_call = true;
                max_call_argc = max_call_argc.max(3);
            }
            DecodedOp::Mov { dst, src } => {
                if (self_callee_mask & (1u32 << src)) != 0 {
                    if (dst as usize) >= nregs || kinds[dst as usize] == TwinRegKind::SelfCell {
                        return None;
                    }
                    self_callee_mask |= 1u32 << dst;
                } else {
                    if !set_kind(&mut kinds, src, TwinRegKind::Num)
                        || !set_kind(&mut kinds, dst, TwinRegKind::Num)
                    {
                        return None;
                    }
                    self_callee_mask &= !(1u32 << dst);
                }
            }
            DecodedOp::Ret(r) => {
                if (self_callee_mask & (1u32 << r)) != 0
                    || !set_kind(&mut kinds, r, TwinRegKind::Num)
                {
                    return None;
                }
                self_callee_mask = 0;
            }
            DecodedOp::RetUndef => return None,
            DecodedOp::Jmp { .. } | DecodedOp::Jmp32 { .. } => {
                self_callee_mask = 0;
            }
            DecodedOp::JLess { a, b, .. }
            | DecodedOp::JLessN { a, b, .. }
            | DecodedOp::JLeN { a, b, .. }
            | DecodedOp::JStrictEq { a, b, .. }
            | DecodedOp::JStrictNeq { a, b, .. } => {
                if (self_callee_mask & (1u32 << a)) != 0
                    || (self_callee_mask & (1u32 << b)) != 0
                    || !set_kind(&mut kinds, a, TwinRegKind::Num)
                    || !set_kind(&mut kinds, b, TwinRegKind::Num)
                {
                    return None;
                }
            }
            DecodedOp::IncAndJLessN { ra, rb, .. } => {
                if (self_callee_mask & (1u32 << ra)) != 0
                    || (self_callee_mask & (1u32 << rb)) != 0
                    || !set_kind(&mut kinds, ra, TwinRegKind::Num)
                    || !set_kind(&mut kinds, rb, TwinRegKind::Num)
                {
                    return None;
                }
                self_callee_mask &= !(1u32 << ra);
            }
            DecodedOp::Lt { dst, a, b }
            | DecodedOp::Le { dst, a, b }
            | DecodedOp::Gt { dst, a, b }
            | DecodedOp::Ge { dst, a, b }
            | DecodedOp::Eq { dst, a, b }
            | DecodedOp::Neq { dst, a, b }
            | DecodedOp::StrictEq { dst, a, b }
            | DecodedOp::StrictNeq { dst, a, b } => {
                if (self_callee_mask & (1u32 << a)) != 0
                    || (self_callee_mask & (1u32 << b)) != 0
                    || !set_kind(&mut kinds, a, TwinRegKind::Num)
                    || !set_kind(&mut kinds, b, TwinRegKind::Num)
                    || !set_kind(&mut kinds, dst, TwinRegKind::Bool)
                {
                    return None;
                }
                self_callee_mask &= !(1u32 << dst);
            }
            DecodedOp::JTrue { cond, .. } | DecodedOp::JFalse { cond, .. } => {
                if (self_callee_mask & (1u32 << cond)) != 0
                    || !set_kind(&mut kinds, cond, TwinRegKind::Bool)
                {
                    return None;
                }
            }
            op if is_pure_num_op(op) => {
                let (uses, defs) = crate::analyze::op_use_def(op, fa.meta.num_regs);
                for u in uses.iter() {
                    if (self_callee_mask & (1u32 << u)) != 0
                        || !set_kind(&mut kinds, u, TwinRegKind::Num)
                    {
                        return None;
                    }
                }
                for d in defs.iter() {
                    if !set_kind(&mut kinds, d, TwinRegKind::Num) {
                        return None;
                    }
                    self_callee_mask &= !(1u32 << d);
                }
            }
            _ => return None,
        }
        self_callee_after[idx] = self_callee_mask;
    }

    let bind = bind?;
    if !has_self_call || fa.meta.num_regs < max_call_argc {
        return None;
    }

    let int_proof = analyze_int_twin_proof(fa, &reachable);

    Some(NumericTwinInfo {
        fn_id: fa.fn_id,
        num_params: fa.meta.num_params,
        num_regs: fa.meta.num_regs,
        bind,
        reg_kinds: kinds,
        self_callee_after,
        max_call_argc,
        int_proof,
    })
}

/// Check whether a pure numeric recursive twin satisfies one of the two sound static
/// non-overflow proofs (`ValuePreserving` for `tak`-like functions, `BoundedDecreasingFib`
/// for `fib`-like functions) so it can run in `int64_t` with zero per-op overflow checks.
fn analyze_int_twin_proof(fa: &FuncAnalysis, reachable: &[bool]) -> Option<IntTwinProof> {
    let nregs = fa.meta.num_regs as usize;
    let mut call_count = 0usize;
    let mut first_call_idx: Option<usize> = None;
    for (idx, inst) in fa.insts.iter().enumerate() {
        if !reachable[idx] {
            continue;
        }
        // Require strictly acyclic (no loops) & integer-closed ops (no Div/Mod/Mul/Neg/LoadConstF64).
        match inst.op {
            DecodedOp::Jmp { target }
            | DecodedOp::Jmp32 { target }
            | DecodedOp::JTrue { target, .. }
            | DecodedOp::JFalse { target, .. }
            | DecodedOp::JLess { target, .. }
            | DecodedOp::JLessN { target, .. }
            | DecodedOp::JLeN { target, .. }
            | DecodedOp::JStrictEq { target, .. }
            | DecodedOp::JStrictNeq { target, .. } => {
                if target <= inst.pc {
                    return None;
                }
            }
            DecodedOp::IncAndJLessN { .. }
            | DecodedOp::Div { .. }
            | DecodedOp::DivN { .. }
            | DecodedOp::Mod { .. }
            | DecodedOp::Mul { .. }
            | DecodedOp::MulN { .. }
            | DecodedOp::Neg { .. }
            | DecodedOp::LoadConstF64 { .. } => return None,
            DecodedOp::Call1 { .. } | DecodedOp::Call2 { .. } | DecodedOp::Call3 { .. } => {
                call_count += 1;
                if first_call_idx.is_none() {
                    first_call_idx = Some(idx);
                }
            }
            _ => {}
        }
    }
    let first_call = first_call_idx?;

    // Proof 1: ValuePreserving (`tak`-like) — no Add/Sub on call results, only small offset on params/calls.
    {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum VpKind {
            Unknown,
            SmallConst(i32),
            ParamOrCall,
            OffsetParam,
        }
        let mut vp = vec![VpKind::Unknown; nregs];
        for slot in vp.iter_mut().take(fa.meta.num_params as usize) {
            *slot = VpKind::ParamOrCall;
        }
        let mut ok = true;
        for (idx, inst) in fa.insts.iter().enumerate() {
            if !reachable[idx] {
                continue;
            }
            if fa.label_pcs.contains(&inst.pc) {
                // Only preserve params across join points unless every def was ParamOrCall.
                for (r, slot) in vp.iter_mut().enumerate() {
                    if r >= fa.meta.num_params as usize && *slot != VpKind::ParamOrCall {
                        *slot = VpKind::Unknown;
                    }
                }
            }
            match inst.op {
                DecodedOp::GetGlobalById { .. }
                | DecodedOp::GetUpval { .. }
                | DecodedOp::LoadCell { .. }
                | DecodedOp::Jmp { .. }
                | DecodedOp::Jmp32 { .. }
                | DecodedOp::JTrue { .. }
                | DecodedOp::JFalse { .. }
                | DecodedOp::JLess { .. }
                | DecodedOp::JLessN { .. }
                | DecodedOp::JLeN { .. }
                | DecodedOp::JStrictEq { .. }
                | DecodedOp::JStrictNeq { .. }
                | DecodedOp::Lt { .. }
                | DecodedOp::Le { .. }
                | DecodedOp::Gt { .. }
                | DecodedOp::Ge { .. }
                | DecodedOp::Eq { .. }
                | DecodedOp::Neq { .. }
                | DecodedOp::StrictEq { .. }
                | DecodedOp::StrictNeq { .. } => {}
                DecodedOp::LoadZero(dst) => vp[dst as usize] = VpKind::SmallConst(0),
                DecodedOp::LoadI8 { dst, imm } if (-16..=16).contains(&imm) => {
                    vp[dst as usize] = VpKind::SmallConst(imm as i32);
                }
                DecodedOp::LoadI32 { dst, imm } if (-16..=16).contains(&imm) => {
                    vp[dst as usize] = VpKind::SmallConst(imm);
                }
                DecodedOp::Mov { dst, src } => {
                    vp[dst as usize] = vp[src as usize];
                }
                DecodedOp::AddI8N { dst, src, imm }
                    if (-16..=16).contains(&imm) && vp[src as usize] == VpKind::ParamOrCall =>
                {
                    vp[dst as usize] = VpKind::OffsetParam;
                }
                DecodedOp::Sub { dst, a, b } | DecodedOp::SubN { dst, a, b }
                    if vp[a as usize] == VpKind::ParamOrCall
                        && matches!(vp[b as usize], VpKind::SmallConst(_)) =>
                {
                    vp[dst as usize] = VpKind::OffsetParam;
                }
                DecodedOp::Add { dst, a, b } | DecodedOp::AddN { dst, a, b }
                    if (vp[a as usize] == VpKind::ParamOrCall
                        && matches!(vp[b as usize], VpKind::SmallConst(_)))
                        || (vp[b as usize] == VpKind::ParamOrCall
                            && matches!(vp[a as usize], VpKind::SmallConst(_))) =>
                {
                    vp[dst as usize] = VpKind::OffsetParam;
                }
                DecodedOp::Call1 { dst, a0, .. } => {
                    if !matches!(vp[a0 as usize], VpKind::ParamOrCall | VpKind::OffsetParam | VpKind::SmallConst(_)) {
                        ok = false;
                        break;
                    }
                    vp[dst as usize] = VpKind::ParamOrCall;
                }
                DecodedOp::Call2 { dst, a0, a1, .. } => {
                    if ![a0, a1].iter().all(|&a| {
                        matches!(vp[a as usize], VpKind::ParamOrCall | VpKind::OffsetParam | VpKind::SmallConst(_))
                    }) {
                        ok = false;
                        break;
                    }
                    vp[dst as usize] = VpKind::ParamOrCall;
                }
                DecodedOp::Call3 { dst, a0, a1, a2, .. } => {
                    if ![a0, a1, a2].iter().all(|&a| {
                        matches!(vp[a as usize], VpKind::ParamOrCall | VpKind::OffsetParam | VpKind::SmallConst(_))
                    }) {
                        ok = false;
                        break;
                    }
                    vp[dst as usize] = VpKind::ParamOrCall;
                }
                DecodedOp::Ret(r) => {
                    if !matches!(vp[r as usize], VpKind::ParamOrCall | VpKind::SmallConst(_)) {
                        ok = false;
                        break;
                    }
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            return Some(IntTwinProof::ValuePreserving);
        }
    }

    // Proof 2: BoundedDecreasingFib (`fib`-like) — single param, <= 2 calls, guarded so p0 <= 0
    // never reaches a call, every call strictly decreases p0 by 1..=4, results combined by Add/Sub.
    if fa.meta.num_params == 1 && call_count <= 2 {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum FibKind {
            Unknown,
            Param0,
            SmallConst(i32),
            DecParam,
            CallVal,
            CallSum,
        }
        // Check entry guard before `first_call`: `p0 < c` (c >= 1) or `p0 <= c` (c >= 0) jumping
        // to a call-free base block, OR `p0 >= c` / `!(p0 < c)` falling through to a call-free base block.
        let mut consts: Vec<Option<i32>> = vec![None; nregs];
        let mut has_pos_guard = false;
        let block_has_no_calls = |target_pc: usize| -> bool {
            let Some(&start) = fa.pc_to_idx.get(&target_pc) else {
                return false;
            };
            for (j, inst) in fa.insts.iter().enumerate().skip(start) {
                if !reachable[j] {
                    continue;
                }
                match inst.op {
                    DecodedOp::Call1 { .. } | DecodedOp::Call2 { .. } | DecodedOp::Call3 { .. } => {
                        return false;
                    }
                    DecodedOp::Ret(_) | DecodedOp::Jmp { .. } | DecodedOp::Jmp32 { .. } => {
                        return true;
                    }
                    _ => {}
                }
            }
            true
        };
        for inst in &fa.insts[..first_call] {
            match inst.op {
                DecodedOp::LoadZero(dst) => consts[dst as usize] = Some(0),
                DecodedOp::LoadI8 { dst, imm } => consts[dst as usize] = Some(imm as i32),
                DecodedOp::LoadI32 { dst, imm } => consts[dst as usize] = Some(imm),
                DecodedOp::JLess { a: 0, b, target } | DecodedOp::JLessN { a: 0, b, target }
                    if consts[b as usize].is_some_and(|c| c >= 1)
                        && block_has_no_calls(target) =>
                {
                    has_pos_guard = true;
                    break;
                }
                DecodedOp::JLeN { a: 0, b, target }
                    if consts[b as usize].is_some_and(|c| c >= 0)
                        && block_has_no_calls(target) =>
                {
                    has_pos_guard = true;
                    break;
                }
                _ => {}
            }
        }
        if has_pos_guard {
            let mut fk = vec![FibKind::Unknown; nregs];
            fk[0] = FibKind::Param0;
            let mut ok = true;
            for (idx, inst) in fa.insts.iter().enumerate() {
                if !reachable[idx] {
                    continue;
                }
                match inst.op {
                    DecodedOp::GetGlobalById { .. }
                    | DecodedOp::GetUpval { .. }
                    | DecodedOp::LoadCell { .. }
                    | DecodedOp::Jmp { .. }
                    | DecodedOp::Jmp32 { .. }
                    | DecodedOp::JTrue { .. }
                    | DecodedOp::JFalse { .. }
                    | DecodedOp::JLess { .. }
                    | DecodedOp::JLessN { .. }
                    | DecodedOp::JLeN { .. }
                    | DecodedOp::JStrictEq { .. }
                    | DecodedOp::JStrictNeq { .. }
                    | DecodedOp::Lt { .. }
                    | DecodedOp::Le { .. }
                    | DecodedOp::Gt { .. }
                    | DecodedOp::Ge { .. }
                    | DecodedOp::Eq { .. }
                    | DecodedOp::Neq { .. }
                    | DecodedOp::StrictEq { .. }
                    | DecodedOp::StrictNeq { .. } => {}
                    DecodedOp::LoadZero(dst) => fk[dst as usize] = FibKind::SmallConst(0),
                    DecodedOp::LoadI8 { dst, imm } if (-16..=16).contains(&imm) => {
                        fk[dst as usize] = FibKind::SmallConst(imm as i32);
                    }
                    DecodedOp::LoadI32 { dst, imm } if (-16..=16).contains(&imm) => {
                        fk[dst as usize] = FibKind::SmallConst(imm);
                    }
                    DecodedOp::Mov { dst, src } => {
                        fk[dst as usize] = fk[src as usize];
                    }
                    DecodedOp::AddI8N { dst, src, imm } => {
                        if fk[src as usize] == FibKind::Param0 && (-4..=-1).contains(&imm) {
                            fk[dst as usize] = FibKind::DecParam;
                        } else if matches!(fk[src as usize], FibKind::CallVal | FibKind::CallSum)
                            && (-16..=16).contains(&imm)
                        {
                            fk[dst as usize] = FibKind::CallSum;
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    DecodedOp::Sub { dst, a, b } | DecodedOp::SubN { dst, a, b } => {
                        if fk[a as usize] == FibKind::Param0
                            && matches!(fk[b as usize], FibKind::SmallConst(c) if (1..=4).contains(&c))
                        {
                            fk[dst as usize] = FibKind::DecParam;
                        } else if matches!(fk[a as usize], FibKind::CallVal | FibKind::SmallConst(_))
                            && matches!(fk[b as usize], FibKind::CallVal | FibKind::SmallConst(_))
                        {
                            fk[dst as usize] = FibKind::CallSum;
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    DecodedOp::Add { dst, a, b } | DecodedOp::AddN { dst, a, b } => {
                        if matches!(fk[a as usize], FibKind::CallVal | FibKind::SmallConst(_))
                            && matches!(fk[b as usize], FibKind::CallVal | FibKind::SmallConst(_))
                        {
                            fk[dst as usize] = FibKind::CallSum;
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    DecodedOp::Call1 { dst, a0, .. } => {
                        if fk[a0 as usize] != FibKind::DecParam {
                            ok = false;
                            break;
                        }
                        fk[dst as usize] = FibKind::CallVal;
                    }
                    DecodedOp::Ret(r) => {
                        if !matches!(
                            fk[r as usize],
                            FibKind::Param0 | FibKind::SmallConst(_) | FibKind::CallVal | FibKind::CallSum
                        ) {
                            ok = false;
                            break;
                        }
                    }
                    _ => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                return Some(IntTwinProof::BoundedDecreasingFib);
            }
        }
    }

    None
}

fn emit_twin_params_sig(num_params: u16) -> String {
    (0..num_params)
        .map(|i| format!("double _p{i}"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn emit_int_twin_params_sig(num_params: u16) -> String {
    (0..num_params)
        .map(|i| format!("int64_t _p{i}"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Emit the shared per-module `NumCtx` struct, register-pair `{ int64_t val; uint64_t budget; }`
/// return struct, and outlined `noinline, cold` Option 1B `CallFrame` materialization helpers.
///
/// @ref LLP 0021.004#34-register-threaded--outlined-recursive-twins--entry-proven-int64_t-twins-cratesibex-aotsrcdirect_callrs — outlined cold helpers & register-pair ABI
pub fn emit_numeric_twin_ctx_typedef(out: &mut String, prefix: &str) {
    let _ = writeln!(
        out,
        "typedef struct {{ VmState *vm; CallFrame *entry_fp; FuncExecMeta *fm; uint32_t budget; uint32_t max_d; int32_t status; uint64_t self_cl; uint64_t self_cell; }} {prefix}_num_ctx;"
    );
    let _ = writeln!(
        out,
        "typedef struct {{ int64_t val; uint64_t budget; }} {prefix}_i64_ret;"
    );
    let _ = writeln!(
        out,
        "static __attribute__((noinline, cold, unused)) uint32_t {prefix}_num_cold_pause_call({prefix}_num_ctx *ctx, uint32_t depth, uint32_t fn_id, uint32_t nregs, uint32_t pc, uint32_t post_pc, uint32_t dst, uint32_t argc, const uint64_t *my_vals, const uint64_t *arg_vals) {{"
    );
    let _ = writeln!(out, "    VmState *vm = ctx->vm; FuncExecMeta *fm = ctx->fm; CallFrame *entry_fp = ctx->entry_fp;");
    let _ = writeln!(out, "    vm->fp = entry_fp; vm->cur_ip = fm->code + pc;");
    let _ = writeln!(out, "    uint32_t _nb = ibex_slow_budget(vm);");
    let _ = writeln!(out, "    if (__builtin_expect(_nb != 0u, 1)) return _nb;");
    let _ = writeln!(out, "    CallFrame *_my_fp = entry_fp + depth;");
    let _ = writeln!(out, "    uint64_t *_my_regs = (depth == 0u) ? entry_fp->regs : (entry_fp->regs + entry_fp->num_regs + (size_t)(depth - 1u) * (size_t)nregs);");
    let _ = writeln!(out, "    CallFrame *_ch_fp = _my_fp + 1;");
    let _ = writeln!(out, "    uint64_t *_ch_regs = (depth == 0u) ? (entry_fp->regs + entry_fp->num_regs) : (_my_regs + (size_t)nregs);");
    let _ = writeln!(out, "    memcpy(_my_regs, my_vals, (size_t)nregs * 8u);");
    let _ = writeln!(out, "    for (uint32_t _ai = 0u; _ai < argc; _ai++) _ch_regs[_ai] = arg_vals[_ai];");
    let _ = writeln!(out, "    for (uint32_t _ci = argc; _ci < nregs; _ci++) _ch_regs[_ci] = ETAG_UNDEFINED;");
    let _ = writeln!(out, "    _ch_fp->saved_ip = fm->code + post_pc; _ch_fp->saved_regs = _my_regs; _ch_fp->saved_ics = fm->ics;");
    let _ = writeln!(out, "    _ch_fp->regs = _ch_regs; _ch_fp->closure = ctx->self_cl; _ch_fp->this_val = ETAG_UNDEFINED;");
    let _ = writeln!(out, "    uint64_t _fm_meta = (uint64_t)fn_id | ((uint64_t)nregs << 32) | ((uint64_t)dst << 48);");
    let _ = writeln!(out, "    memcpy(&_ch_fp->fn_id, &_fm_meta, 8); _ch_fp->argc = (uint16_t)argc; _ch_fp->mod_id = vm->cur_module_id;");
    let _ = writeln!(out, "    vm->fp = _ch_fp; vm->cur_ip = fm->code; vm->paused_regs = _ch_regs; vm->paused_ics = fm->ics; vm->fuel_budget_left = 0u;");
    let _ = writeln!(out, "    ctx->status = DISPATCH_BUDGET; return 0u;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, cold, unused)) void {prefix}_num_cold_unwind({prefix}_num_ctx *ctx, uint32_t depth, uint32_t fn_id, uint32_t nregs, uint32_t post_pc, uint32_t dst, uint32_t argc, const uint64_t *my_vals) {{"
    );
    let _ = writeln!(out, "    VmState *vm = ctx->vm; FuncExecMeta *fm = ctx->fm; CallFrame *entry_fp = ctx->entry_fp;");
    let _ = writeln!(out, "    CallFrame *_my_fp = entry_fp + depth;");
    let _ = writeln!(out, "    uint64_t *_my_regs = (depth == 0u) ? entry_fp->regs : (entry_fp->regs + entry_fp->num_regs + (size_t)(depth - 1u) * (size_t)nregs);");
    let _ = writeln!(out, "    CallFrame *_ch_fp = _my_fp + 1;");
    let _ = writeln!(out, "    uint64_t *_ch_regs = (depth == 0u) ? (entry_fp->regs + entry_fp->num_regs) : (_my_regs + (size_t)nregs);");
    let _ = writeln!(out, "    memcpy(_my_regs, my_vals, (size_t)nregs * 8u);");
    let _ = writeln!(out, "    _ch_fp->saved_ip = fm->code + post_pc; _ch_fp->saved_regs = _my_regs; _ch_fp->saved_ics = fm->ics;");
    let _ = writeln!(out, "    _ch_fp->regs = _ch_regs; _ch_fp->closure = ctx->self_cl; _ch_fp->this_val = ETAG_UNDEFINED;");
    let _ = writeln!(out, "    uint64_t _fm_meta = (uint64_t)fn_id | ((uint64_t)nregs << 32) | ((uint64_t)dst << 48);");
    let _ = writeln!(out, "    memcpy(&_ch_fp->fn_id, &_fm_meta, 8); _ch_fp->argc = (uint16_t)argc; _ch_fp->mod_id = vm->cur_module_id;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, cold, unused)) uint32_t {prefix}_num_cold_pause_be({prefix}_num_ctx *ctx, uint32_t depth, uint32_t nregs, uint32_t target_pc, const uint64_t *my_vals) {{"
    );
    let _ = writeln!(out, "    VmState *vm = ctx->vm; FuncExecMeta *fm = ctx->fm; CallFrame *entry_fp = ctx->entry_fp;");
    let _ = writeln!(out, "    vm->fp = entry_fp; vm->cur_ip = fm->code + target_pc;");
    let _ = writeln!(out, "    uint32_t _nb = ibex_slow_budget(vm);");
    let _ = writeln!(out, "    if (__builtin_expect(_nb != 0u, 1)) return _nb;");
    let _ = writeln!(out, "    CallFrame *_my_fp = entry_fp + depth;");
    let _ = writeln!(out, "    uint64_t *_my_regs = (depth == 0u) ? entry_fp->regs : (entry_fp->regs + entry_fp->num_regs + (size_t)(depth - 1u) * (size_t)nregs);");
    let _ = writeln!(out, "    memcpy(_my_regs, my_vals, (size_t)nregs * 8u);");
    let _ = writeln!(out, "    vm->fp = _my_fp; vm->cur_ip = fm->code + target_pc; vm->paused_regs = _my_regs; vm->paused_ics = fm->ics; vm->fuel_budget_left = 0u;");
    let _ = writeln!(out, "    ctx->status = DISPATCH_BUDGET; return 0u;");
    let _ = writeln!(out, "}}");
}

/// Emit forward declaration(s) for `{prefix}_num_{fn_id}` (and `{prefix}_inum_{fn_id}` when proven).
pub fn emit_numeric_twin_decl(out: &mut String, info: &NumericTwinInfo, prefix: &str) {
    let id = info.fn_id;
    let ps = emit_twin_params_sig(info.num_params);
    let _ = writeln!(
        out,
        "static double {prefix}_num_{id}({prefix}_num_ctx *ctx, uint32_t depth_left, {ps});"
    );
    if info.int_proof.is_some() {
        let ips = emit_int_twin_params_sig(info.num_params);
        let _ = writeln!(
            out,
            "static {prefix}_i64_ret {prefix}_inum_{id}({prefix}_num_ctx *ctx, uint32_t budget, uint32_t depth_left, {ips});"
        );
    }
}

/// Emit cold-path materialization of `_my_vals[0..nregs]` for registers live at `live`.
fn emit_materialize_regs_typed(
    out: &mut String,
    info: &NumericTwinInfo,
    live: RegSet,
    self_callee_mask: u32,
    regs_var: &str,
    ind: &str,
    is_int: bool,
) {
    let nregs = info.num_regs as usize;
    for r in 0..nregs {
        if live.contains(r as u8) {
            if (self_callee_mask & (1u32 << r)) != 0 {
                let _ = writeln!(out, "{ind}{regs_var}[{r}] = ctx->self_cl;");
                continue;
            }
            match info.reg_kinds[r] {
                TwinRegKind::Num => {
                    if is_int {
                        let _ = writeln!(out, "{ind}{regs_var}[{r}] = f64_to_u64((double)_i{r});");
                    } else {
                        let _ = writeln!(out, "{ind}{regs_var}[{r}] = f64_to_u64(_d{r});");
                    }
                }
                TwinRegKind::Bool => {
                    let _ = writeln!(
                        out,
                        "{ind}{regs_var}[{r}] = _b{r} ? ETAG_TRUE : ETAG_FALSE;"
                    );
                }
                TwinRegKind::SelfCell => {
                    let _ = writeln!(out, "{ind}{regs_var}[{r}] = ctx->self_cell;");
                }
                TwinRegKind::Unused => {
                    let _ = writeln!(out, "{ind}{regs_var}[{r}] = ETAG_UNDEFINED;");
                }
            }
        } else {
            let _ = writeln!(out, "{ind}{regs_var}[{r}] = ETAG_UNDEFINED;");
        }
    }
}

/// Emit the full unboxed recursive C11 twin function(s) `{prefix}_num_{fn_id}`
/// (and `{prefix}_inum_{fn_id}` when `info.int_proof.is_some()`).
pub fn emit_numeric_twin_fn(
    out: &mut String,
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
    info: &NumericTwinInfo,
    prefix: &str,
) {
    emit_double_twin_fn(out, view, fa, info, prefix);
    if info.int_proof.is_some() {
        emit_int_twin_fn(out, view, fa, info, prefix);
    }
}

fn emit_double_twin_fn(
    out: &mut String,
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
    info: &NumericTwinInfo,
    prefix: &str,
) {
    let id = info.fn_id;
    let nregs = info.num_regs as usize;
    let ps = emit_twin_params_sig(info.num_params);
    let _ = writeln!(
        out,
        "static double {prefix}_num_{id}({prefix}_num_ctx *ctx, uint32_t depth_left, {ps}) {{"
    );
    for r in 0..nregs {
        match info.reg_kinds[r] {
            TwinRegKind::Num => {
                if r < info.num_params as usize {
                    let _ = writeln!(out, "    double _d{r} = _p{r};");
                } else {
                    let _ = writeln!(out, "    double _d{r} = 0.0;");
                }
            }
            TwinRegKind::Bool => {
                let _ = writeln!(out, "    int _b{r} = 0;");
            }
            _ => {}
        }
    }

    let mut emitted_labels: BTreeSet<usize> = BTreeSet::new();
    for (idx, inst) in fa.insts.iter().enumerate() {
        let pc = inst.pc;
        if fa.label_pcs.contains(&pc) {
            emitted_labels.insert(pc);
            let _ = writeln!(out, "L_nt_{pc}:;");
        }
        if matches!(inst.op, DecodedOp::RetUndef) {
            continue;
        }
        match inst.op {
            DecodedOp::GetGlobalById { .. }
            | DecodedOp::GetUpval { .. }
            | DecodedOp::LoadCell { .. } => {}
            DecodedOp::Call1 { dst, .. }
            | DecodedOp::Call2 { dst, .. }
            | DecodedOp::Call3 { dst, .. } => {
                let args: Vec<u8> = match inst.op {
                    DecodedOp::Call1 { a0, .. } => vec![a0],
                    DecodedOp::Call2 { a0, a1, .. } => vec![a0, a1],
                    DecodedOp::Call3 { a0, a1, a2, .. } => vec![a0, a1, a2],
                    _ => unreachable!(),
                };
                let argc = args.len();
                let post_pc = pc + inst.len;
                let live_after = fa.live_after[idx];
                let call_args = args
                    .iter()
                    .map(|r| format!("_d{r}"))
                    .collect::<Vec<_>>()
                    .join(", ");

                let _ = writeln!(out, "    {{");
                let _ = writeln!(
                    out,
                    "      if (__builtin_expect(depth_left == 0u, 0)) {{ ctx->status = -42; return 0.0; }}"
                );
                let _ = writeln!(out, "      if (__builtin_expect(--ctx->budget == 0u, 0)) {{");
                let _ = writeln!(out, "          uint64_t _mv[{nregs}], _av[{argc}];");
                emit_materialize_regs_typed(out, info, live_after, info.self_callee_after[idx], "_mv", "          ", false);
                for (ai, &ar) in args.iter().enumerate() {
                    let _ = writeln!(out, "          _av[{ai}u] = f64_to_u64(_d{ar});");
                }
                let _ = writeln!(
                    out,
                    "          uint32_t _nb = {prefix}_num_cold_pause_call(ctx, ctx->max_d - depth_left, {id}u, {nregs}u, {pc}u, {post_pc}u, {dst}u, {argc}u, _mv, _av);"
                );
                let _ = writeln!(out, "          if (__builtin_expect(_nb == 0u, 0)) return 0.0;");
                let _ = writeln!(out, "          ctx->budget = _nb;");
                let _ = writeln!(out, "      }}");
                let _ = writeln!(
                    out,
                    "      double _cres = {prefix}_num_{id}(ctx, depth_left - 1u, {call_args});"
                );
                let _ = writeln!(out, "      if (__builtin_expect(ctx->status != DISPATCH_OK, 0)) {{");
                let _ = writeln!(out, "          if (ctx->status == DISPATCH_BUDGET) {{");
                let _ = writeln!(out, "              uint64_t _mv[{nregs}];");
                emit_materialize_regs_typed(out, info, live_after, info.self_callee_after[idx], "_mv", "              ", false);
                let _ = writeln!(
                    out,
                    "              {prefix}_num_cold_unwind(ctx, ctx->max_d - depth_left, {id}u, {nregs}u, {post_pc}u, {dst}u, {argc}u, _mv);"
                );
                let _ = writeln!(out, "          }}");
                let _ = writeln!(out, "          return 0.0;");
                let _ = writeln!(out, "      }}");
                let _ = writeln!(out, "      _d{dst} = _cres;");
                let _ = writeln!(out, "    }}");
            }
            DecodedOp::Ret(r) => {
                let _ = writeln!(out, "    return _d{r};");
            }
            DecodedOp::Jmp { target } | DecodedOp::Jmp32 { target } => {
                if target <= pc {
                    emit_twin_backedge(out, info, fa, target, prefix);
                }
                let _ = writeln!(out, "    goto L_nt_{target};");
            }
            DecodedOp::JLess { a, b, target } | DecodedOp::JLessN { a, b, target } => {
                if target <= pc {
                    let _ = writeln!(out, "    if (_d{a} < _d{b}) {{");
                    emit_twin_backedge(out, info, fa, target, prefix);
                    let _ = writeln!(out, "        goto L_nt_{target}; }}");
                } else {
                    let _ = writeln!(out, "    if (_d{a} < _d{b}) goto L_nt_{target};");
                }
            }
            DecodedOp::JLeN { a, b, target } => {
                if target <= pc {
                    let _ = writeln!(out, "    if (_d{a} <= _d{b}) {{");
                    emit_twin_backedge(out, info, fa, target, prefix);
                    let _ = writeln!(out, "        goto L_nt_{target}; }}");
                } else {
                    let _ = writeln!(out, "    if (_d{a} <= _d{b}) goto L_nt_{target};");
                }
            }
            DecodedOp::IncAndJLessN { ra, rb, target } => {
                let _ = writeln!(out, "    _d{ra} += 1.0;");
                if target <= pc {
                    let _ = writeln!(out, "    if (_d{ra} < _d{rb}) {{");
                    emit_twin_backedge(out, info, fa, target, prefix);
                    let _ = writeln!(out, "        goto L_nt_{target}; }}");
                } else {
                    let _ = writeln!(out, "    if (_d{ra} < _d{rb}) goto L_nt_{target};");
                }
            }
            DecodedOp::JStrictEq { a, b, target } => {
                if target <= pc {
                    let _ = writeln!(out, "    if (_d{a} == _d{b}) {{");
                    emit_twin_backedge(out, info, fa, target, prefix);
                    let _ = writeln!(out, "        goto L_nt_{target}; }}");
                } else {
                    let _ = writeln!(out, "    if (_d{a} == _d{b}) goto L_nt_{target};");
                }
            }
            DecodedOp::JStrictNeq { a, b, target } => {
                if target <= pc {
                    let _ = writeln!(out, "    if (_d{a} != _d{b}) {{");
                    emit_twin_backedge(out, info, fa, target, prefix);
                    let _ = writeln!(out, "        goto L_nt_{target}; }}");
                } else {
                    let _ = writeln!(out, "    if (_d{a} != _d{b}) goto L_nt_{target};");
                }
            }
            DecodedOp::Lt { dst, a, b } => {
                let _ = writeln!(out, "    _b{dst} = (_d{a} < _d{b}) ? 1 : 0;");
            }
            DecodedOp::Le { dst, a, b } => {
                let _ = writeln!(out, "    _b{dst} = (_d{a} <= _d{b}) ? 1 : 0;");
            }
            DecodedOp::Gt { dst, a, b } => {
                let _ = writeln!(out, "    _b{dst} = (_d{a} > _d{b}) ? 1 : 0;");
            }
            DecodedOp::Ge { dst, a, b } => {
                let _ = writeln!(out, "    _b{dst} = (_d{a} >= _d{b}) ? 1 : 0;");
            }
            DecodedOp::Eq { dst, a, b } | DecodedOp::StrictEq { dst, a, b } => {
                let _ = writeln!(out, "    _b{dst} = (_d{a} == _d{b}) ? 1 : 0;");
            }
            DecodedOp::Neq { dst, a, b } | DecodedOp::StrictNeq { dst, a, b } => {
                let _ = writeln!(out, "    _b{dst} = (_d{a} != _d{b}) ? 1 : 0;");
            }
            DecodedOp::JTrue { cond, target } => {
                if target <= pc {
                    let _ = writeln!(out, "    if (_b{cond}) {{");
                    emit_twin_backedge(out, info, fa, target, prefix);
                    let _ = writeln!(out, "        goto L_nt_{target}; }}");
                } else {
                    let _ = writeln!(out, "    if (_b{cond}) goto L_nt_{target};");
                }
            }
            DecodedOp::JFalse { cond, target } => {
                if target <= pc {
                    let _ = writeln!(out, "    if (!_b{cond}) {{");
                    emit_twin_backedge(out, info, fa, target, prefix);
                    let _ = writeln!(out, "        goto L_nt_{target}; }}");
                } else {
                    let _ = writeln!(out, "    if (!_b{cond}) goto L_nt_{target};");
                }
            }
            _ => {
                emit_unboxed_body(out, view, core::slice::from_ref(inst), None, "    ");
            }
        }
    }
    let _ = writeln!(out, "    return 0.0;");
    let _ = writeln!(out, "}}\n");
}

fn emit_int_twin_fn(
    out: &mut String,
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
    info: &NumericTwinInfo,
    prefix: &str,
) {
    let id = info.fn_id;
    let nregs = info.num_regs as usize;
    let ips = emit_int_twin_params_sig(info.num_params);
    let _ = writeln!(
        out,
        "static {prefix}_i64_ret {prefix}_inum_{id}({prefix}_num_ctx *ctx, uint32_t budget, uint32_t depth_left, {ips}) {{"
    );
    for r in 0..nregs {
        match info.reg_kinds[r] {
            TwinRegKind::Num => {
                if r < info.num_params as usize {
                    let _ = writeln!(out, "    int64_t _i{r} = _p{r};");
                } else {
                    let _ = writeln!(out, "    int64_t _i{r} = 0;");
                }
            }
            TwinRegKind::Bool => {
                let _ = writeln!(out, "    int _b{r} = 0;");
            }
            _ => {}
        }
    }

    for (idx, inst) in fa.insts.iter().enumerate() {
        let pc = inst.pc;
        if fa.label_pcs.contains(&pc) {
            let _ = writeln!(out, "L_int_{pc}:;");
        }
        if matches!(inst.op, DecodedOp::RetUndef) {
            continue;
        }
        match inst.op {
            DecodedOp::GetGlobalById { .. }
            | DecodedOp::GetUpval { .. }
            | DecodedOp::LoadCell { .. } => {}
            DecodedOp::Call1 { dst, .. }
            | DecodedOp::Call2 { dst, .. }
            | DecodedOp::Call3 { dst, .. } => {
                let args: Vec<u8> = match inst.op {
                    DecodedOp::Call1 { a0, .. } => vec![a0],
                    DecodedOp::Call2 { a0, a1, .. } => vec![a0, a1],
                    DecodedOp::Call3 { a0, a1, a2, .. } => vec![a0, a1, a2],
                    _ => unreachable!(),
                };
                let argc = args.len();
                let post_pc = pc + inst.len;
                let live_after = fa.live_after[idx];
                let call_args = args
                    .iter()
                    .map(|r| format!("_i{r}"))
                    .collect::<Vec<_>>()
                    .join(", ");

                let _ = writeln!(out, "    {{");
                let _ = writeln!(
                    out,
                    "      if (__builtin_expect(depth_left == 0u, 0)) {{ ctx->status = -42; return ({prefix}_i64_ret){{ 0, 0u }}; }}"
                );
                let _ = writeln!(out, "      if (__builtin_expect(--budget == 0u, 0)) {{");
                let _ = writeln!(out, "          uint64_t _mv[{nregs}], _av[{argc}];");
                emit_materialize_regs_typed(out, info, live_after, info.self_callee_after[idx], "_mv", "          ", true);
                for (ai, &ar) in args.iter().enumerate() {
                    let _ = writeln!(out, "          _av[{ai}u] = f64_to_u64((double)_i{ar});");
                }
                let _ = writeln!(
                    out,
                    "          budget = {prefix}_num_cold_pause_call(ctx, ctx->max_d - depth_left, {id}u, {nregs}u, {pc}u, {post_pc}u, {dst}u, {argc}u, _mv, _av);"
                );
                let _ = writeln!(
                    out,
                    "          if (__builtin_expect(budget == 0u, 0)) return ({prefix}_i64_ret){{ 0, 0u }};"
                );
                let _ = writeln!(out, "      }}");
                let _ = writeln!(
                    out,
                    "      {prefix}_i64_ret _cr = {prefix}_inum_{id}(ctx, budget, depth_left - 1u, {call_args});"
                );
                let _ = writeln!(out, "      if (__builtin_expect(_cr.budget == 0u, 0)) {{");
                let _ = writeln!(out, "          if (ctx->status == DISPATCH_BUDGET) {{");
                let _ = writeln!(out, "              uint64_t _mv[{nregs}];");
                emit_materialize_regs_typed(out, info, live_after, info.self_callee_after[idx], "_mv", "              ", true);
                let _ = writeln!(
                    out,
                    "              {prefix}_num_cold_unwind(ctx, ctx->max_d - depth_left, {id}u, {nregs}u, {post_pc}u, {dst}u, {argc}u, _mv);"
                );
                let _ = writeln!(out, "          }}");
                let _ = writeln!(out, "          return ({prefix}_i64_ret){{ 0, 0u }};");
                let _ = writeln!(out, "      }}");
                let _ = writeln!(out, "      budget = (uint32_t)_cr.budget;");
                let _ = writeln!(out, "      _i{dst} = _cr.val;");
                let _ = writeln!(out, "    }}");
            }
            DecodedOp::Ret(r) => {
                let _ = writeln!(out, "    return ({prefix}_i64_ret){{ _i{r}, (uint64_t)budget }};");
            }
            DecodedOp::Jmp { target } | DecodedOp::Jmp32 { target } => {
                let _ = writeln!(out, "    goto L_int_{target};");
            }
            DecodedOp::JLess { a, b, target } | DecodedOp::JLessN { a, b, target } => {
                let _ = writeln!(out, "    if (_i{a} < _i{b}) goto L_int_{target};");
            }
            DecodedOp::JLeN { a, b, target } => {
                let _ = writeln!(out, "    if (_i{a} <= _i{b}) goto L_int_{target};");
            }
            DecodedOp::JStrictEq { a, b, target } => {
                let _ = writeln!(out, "    if (_i{a} == _i{b}) goto L_int_{target};");
            }
            DecodedOp::JStrictNeq { a, b, target } => {
                let _ = writeln!(out, "    if (_i{a} != _i{b}) goto L_int_{target};");
            }
            DecodedOp::Lt { dst, a, b } => {
                let _ = writeln!(out, "    _b{dst} = (_i{a} < _i{b}) ? 1 : 0;");
            }
            DecodedOp::Le { dst, a, b } => {
                let _ = writeln!(out, "    _b{dst} = (_i{a} <= _i{b}) ? 1 : 0;");
            }
            DecodedOp::Gt { dst, a, b } => {
                let _ = writeln!(out, "    _b{dst} = (_i{a} > _i{b}) ? 1 : 0;");
            }
            DecodedOp::Ge { dst, a, b } => {
                let _ = writeln!(out, "    _b{dst} = (_i{a} >= _i{b}) ? 1 : 0;");
            }
            DecodedOp::Eq { dst, a, b } | DecodedOp::StrictEq { dst, a, b } => {
                let _ = writeln!(out, "    _b{dst} = (_i{a} == _i{b}) ? 1 : 0;");
            }
            DecodedOp::Neq { dst, a, b } | DecodedOp::StrictNeq { dst, a, b } => {
                let _ = writeln!(out, "    _b{dst} = (_i{a} != _i{b}) ? 1 : 0;");
            }
            DecodedOp::JTrue { cond, target } => {
                let _ = writeln!(out, "    if (_b{cond}) goto L_int_{target};");
            }
            DecodedOp::JFalse { cond, target } => {
                let _ = writeln!(out, "    if (!_b{cond}) goto L_int_{target};");
            }
            _ => {
                crate::loop_opt_int::emit_int64_body(out, view, core::slice::from_ref(inst), 255, "    ");
            }
        }
    }
    let _ = writeln!(out, "    return ({prefix}_i64_ret){{ 0, (uint64_t)budget }};");
    let _ = writeln!(out, "}}\n");
}

fn emit_twin_backedge(
    out: &mut String,
    info: &NumericTwinInfo,
    fa: &FuncAnalysis,
    target_pc: usize,
    prefix: &str,
) {
    let nregs = info.num_regs as usize;
    let live = fa.live_in_at_pc(target_pc);
    let _ = writeln!(out, "        if (__builtin_expect(--ctx->budget == 0u, 0)) {{");
    let _ = writeln!(out, "            uint64_t _mv[{nregs}];");
    emit_materialize_regs_typed(out, info, live, 0u32, "_mv", "            ", false);
    let _ = writeln!(
        out,
        "            uint32_t _nb = {prefix}_num_cold_pause_be(ctx, ctx->max_d - depth_left, {nregs}u, {target_pc}u, _mv);"
    );
    let _ = writeln!(out, "            if (__builtin_expect(_nb == 0u, 0)) return 0.0;");
    let _ = writeln!(out, "            ctx->budget = _nb;");
    let _ = writeln!(out, "        }}");
}

/// Emit the guarded entry into `{prefix}_inum_{fn_id}` (when proven) / `{prefix}_num_{fn_id}`
/// at the top of `{prefix}_fn_{fn_id}`.
pub fn emit_numeric_twin_entry(
    out: &mut String,
    info: &NumericTwinInfo,
    prefix: &str,
) {
    let id = info.fn_id;
    let nregs = info.num_regs as usize;
    let param_checks = (0..info.num_params)
        .map(|i| format!("(r{i} < FIRST_TAG_BITS)"))
        .collect::<Vec<_>>()
        .join(" & ");
    let arg_unbox = (0..info.num_params)
        .map(|i| format!("u64_to_f64(r{i})"))
        .collect::<Vec<_>>()
        .join(", ");

    let _ = writeln!(out, "    if (__builtin_expect({param_checks}, 1)) {{");
    let _ = writeln!(out, "        uint64_t _nt_self_cl = fp->closure;");
    let _ = writeln!(out, "        uint64_t _nt_self_cell = ETAG_UNDEFINED;");
    let _ = writeln!(out, "        int _nt_ok = 0;");
    match info.bind {
        SelfBindSource::Global { first_ic, .. } => {
            let _ = writeln!(out, "        {{ uint8_t *_go = cage + vm->global_obj; uint32_t _gm, _gsh; memcpy(&_gm, _go, 4); memcpy(&_gsh, _go + 4, 4);");
            let _ = writeln!(out, "          const Pic4 *_gpic = &ics[{first_ic}u];");
            let _ = writeln!(out, "          for (uint32_t _pi = 0u; _pi < 4u; _pi++) {{");
            let _ = writeln!(out, "              if (_gpic->entries[_pi].shape_id == _gsh) {{");
            let _ = writeln!(out, "                  uint32_t _pk = _gpic->entries[_pi].kind_epoch & 0xffu; uint32_t _ps = _gpic->entries[_pi].slot;");
            let _ = writeln!(out, "                  if (_pk == PIC_OWN_INLINE) {{ uint32_t _sv; memcpy(&_sv, _go + 16u + (size_t)_ps * 4u, 4); if (unpack_sv(cage, _sv) == _nt_self_cl) _nt_ok = 1; }}");
            let _ = writeln!(out, "                  else if (_pk == PIC_OWN_OVERFLOW) {{ uint32_t _ov; memcpy(&_ov, _go + 8u, 4); if (_ov != 0u) {{ uint32_t _sv; memcpy(&_sv, cage + _ov + 16u + (size_t)_ps * 4u, 4); if (unpack_sv(cage, _sv) == _nt_self_cl) _nt_ok = 1; }} }}");
            let _ = writeln!(out, "                  break;");
            let _ = writeln!(out, "              }}");
            let _ = writeln!(out, "          }}");
            let _ = writeln!(out, "        }}");
        }
        SelfBindSource::UpvalCell {
            uv_idx,
            hoisted_self_val,
            ..
        } => {
            let cell_val = if hoisted_self_val {
                "_nt_self_cl"
            } else {
                "_uc"
            };
            let _ = writeln!(out, "        if ((_nt_self_cl & PTAG_MASK) == PTAG_OBJECT) {{");
            let _ = writeln!(out, "            uint32_t _usv; memcpy(&_usv, cage + (uint32_t)_nt_self_cl + 24u + (size_t){uv_idx}u * 4u, 4);");
            let _ = writeln!(out, "            uint64_t _uc = unpack_sv(cage, _usv);");
            let _ = writeln!(out, "            if ((_uc & PTAG_MASK) == PTAG_CELL) {{");
            let _ = writeln!(out, "                uint32_t _cm; memcpy(&_cm, cage + (uint32_t)_uc, 4);");
            let _ = writeln!(out, "                if ((_cm & 0xffu) == CELL_UPVAL_CELL) {{");
            let _ = writeln!(out, "                    uint32_t _cv; memcpy(&_cv, cage + (uint32_t)_uc + 8u, 4);");
            let _ = writeln!(out, "                    if (unpack_sv(cage, _cv) == _nt_self_cl) {{ _nt_self_cell = {cell_val}; _nt_ok = 1; }}");
            let _ = writeln!(out, "                }}");
            let _ = writeln!(out, "            }}");
            let _ = writeln!(out, "        }}");
        }
    }
    let _ = writeln!(out, "        if (__builtin_expect(_nt_ok, 1)) {{");
    let _ = writeln!(out, "            uint32_t _rem_aot = (vm->aot_depth < IBEX_AOT_MAX_DEPTH) ? (IBEX_AOT_MAX_DEPTH - vm->aot_depth) : 0u;");
    let _ = writeln!(out, "            uint32_t _rem_frm = (fp + 1 < vm->frames_end) ? (uint32_t)(vm->frames_end - fp - 1) : 0u;");
    let _ = writeln!(out, "            uint32_t _rem_reg = (uint32_t)((size_t)(vm->reg_stack_end - (fp->regs + fp->num_regs)) / (size_t){nregs}u);");
    let _ = writeln!(out, "            uint32_t _max_d = _rem_aot < _rem_frm ? _rem_aot : _rem_frm;");
    let _ = writeln!(out, "            if (_rem_reg < _max_d) _max_d = _rem_reg;");
    let _ = writeln!(out, "            if (__builtin_expect(_max_d > 0u, 1)) {{");
    let _ = writeln!(
        out,
        "                {prefix}_num_ctx _nt_ctx = {{ vm, fp, fm, budget, _max_d, DISPATCH_OK, _nt_self_cl, _nt_self_cell }};"
    );
    if let Some(proof) = info.int_proof {
        for i in 0..info.num_params {
            let _ = writeln!(out, "                double _np{i} = u64_to_f64(r{i});");
        }
        let guard = match proof {
            IntTwinProof::ValuePreserving => (0..info.num_params)
                .map(|i| {
                    format!(
                        "r{i} != UINT64_C(0x8000000000000000) && floor(_np{i}) == _np{i} && fabs(_np{i}) <= 1125899906842624.0"
                    )
                })
                .collect::<Vec<_>>()
                .join(" && "),
            IntTwinProof::BoundedDecreasingFib => {
                "r0 != UINT64_C(0x8000000000000000) && floor(_np0) == _np0 && _np0 >= 0.0 && _np0 <= 64.0".to_owned()
            }
        };
        let iargs = (0..info.num_params)
            .map(|i| format!("(int64_t)_np{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(out, "                if (__builtin_expect(budget > 0u && {guard}, 1)) {{");
        let _ = writeln!(
            out,
            "                    {prefix}_i64_ret _ir = {prefix}_inum_{id}(&_nt_ctx, budget, _max_d, {iargs});"
        );
        let _ = writeln!(out, "                    if (__builtin_expect(_ir.budget != 0u, 1)) {{");
        let _ = writeln!(out, "                        budget = (uint32_t)_ir.budget; SAVE_BUDGET(); *out_ret = f64_to_u64((double)_ir.val); return DISPATCH_OK;");
        let _ = writeln!(out, "                    }}");
        let _ = writeln!(out, "                    if (_nt_ctx.status == DISPATCH_BUDGET) return DISPATCH_BUDGET;");
        let _ = writeln!(out, "                    if (_nt_ctx.status == -42) {{ vm->fp = fp; vm->cur_ip = fm->code; SAVE_BUDGET(); (void)ibex_slow_stack_overflow(vm); AOT_THROW_AT(0u); }}");
        let _ = writeln!(out, "                    SAVE_BUDGET(); return _nt_ctx.status;");
        let _ = writeln!(out, "                }}");
    }
    let _ = writeln!(
        out,
        "                double _nt_res = {prefix}_num_{id}(&_nt_ctx, _max_d, {arg_unbox});"
    );
    let _ = writeln!(out, "                budget = _nt_ctx.budget;");
    let _ = writeln!(out, "                if (__builtin_expect(_nt_ctx.status == DISPATCH_OK, 1)) {{");
    let _ = writeln!(out, "                    SAVE_BUDGET(); *out_ret = f64_to_u64(_nt_res); return DISPATCH_OK;");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "                if (_nt_ctx.status == DISPATCH_BUDGET) return DISPATCH_BUDGET;");
    let _ = writeln!(out, "                if (_nt_ctx.status == -42) {{ vm->fp = fp; vm->cur_ip = fm->code; SAVE_BUDGET(); (void)ibex_slow_stack_overflow(vm); AOT_THROW_AT(0u); }}");
    let _ = writeln!(out, "                SAVE_BUDGET(); return _nt_ctx.status;");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
}
