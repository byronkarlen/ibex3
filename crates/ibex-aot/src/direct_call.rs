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
    pub reachable: Vec<bool>,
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

    // Forward definite-assignment check (`def_in`): reject any reachable read of a register
    // that is not definitely initialized on every path from entry (JS initializes locals to
    // `undefined`, whereas unboxed twins zero-initialize `_d{r}` / `_i{r}`).
    let mut def_in = vec![!0u32; fa.insts.len()];
    if !fa.insts.is_empty() {
        def_in[0] = (1u32 << fa.meta.num_params) - 1;
    }
    let mut def_changed = true;
    while def_changed {
        def_changed = false;
        for (idx, inst) in fa.insts.iter().enumerate() {
            if !reachable[idx] || def_in[idx] == !0u32 {
                continue;
            }
            let cur = def_in[idx];
            let mut out = cur;
            match inst.op {
                DecodedOp::GetGlobalById { dst, .. }
                | DecodedOp::GetUpval { dst, .. }
                | DecodedOp::LoadCell { dst, .. } => {
                    out &= !(1u32 << dst);
                }
                DecodedOp::Mov { dst, src } => {
                    if (self_callee_after[idx] & (1u32 << dst)) != 0 {
                        out &= !(1u32 << dst);
                    } else if (cur & (1u32 << src)) != 0 {
                        out |= 1u32 << dst;
                    } else {
                        out &= !(1u32 << dst);
                    }
                }
                DecodedOp::Call1 { dst, .. }
                | DecodedOp::Call2 { dst, .. }
                | DecodedOp::Call3 { dst, .. }
                | DecodedOp::Lt { dst, .. }
                | DecodedOp::Le { dst, .. }
                | DecodedOp::Gt { dst, .. }
                | DecodedOp::Ge { dst, .. }
                | DecodedOp::Eq { dst, .. }
                | DecodedOp::Neq { dst, .. }
                | DecodedOp::StrictEq { dst, .. }
                | DecodedOp::StrictNeq { dst, .. } => {
                    out |= 1u32 << dst;
                }
                DecodedOp::IncAndJLessN { ra, .. } => {
                    out |= 1u32 << ra;
                }
                op if is_pure_num_op(op) => {
                    let (_, defs) = crate::analyze::op_use_def(op, fa.meta.num_regs);
                    for d in defs.iter() {
                        out |= 1u32 << d;
                    }
                }
                _ => {}
            }
            let mut prop = |ti: usize| {
                let next = if def_in[ti] == !0u32 {
                    out
                } else {
                    def_in[ti] & out
                };
                if next != def_in[ti] {
                    def_in[ti] = next;
                    def_changed = true;
                }
            };
            match inst.op {
                DecodedOp::Ret(_) | DecodedOp::RetUndef => {}
                DecodedOp::Jmp { target } | DecodedOp::Jmp32 { target } => {
                    if let Some(&ti) = fa.pc_to_idx.get(&target) {
                        prop(ti);
                    }
                }
                DecodedOp::JTrue { target, .. }
                | DecodedOp::JFalse { target, .. }
                | DecodedOp::JLess { target, .. }
                | DecodedOp::JLessN { target, .. }
                | DecodedOp::JLeN { target, .. }
                | DecodedOp::IncAndJLessN { target, .. }
                | DecodedOp::JStrictEq { target, .. }
                | DecodedOp::JStrictNeq { target, .. } => {
                    if let Some(&ti) = fa.pc_to_idx.get(&target) {
                        prop(ti);
                    }
                    if idx + 1 < fa.insts.len() {
                        prop(idx + 1);
                    }
                }
                _ => {
                    if idx + 1 < fa.insts.len() {
                        prop(idx + 1);
                    }
                }
            }
        }
    }
    for (idx, inst) in fa.insts.iter().enumerate() {
        if !reachable[idx] {
            continue;
        }
        let dmask = def_in[idx];
        if dmask == !0u32 {
            return None;
        }
        let check_u = |r: u8| (dmask & (1u32 << r)) != 0;
        let uses_ok = match inst.op {
            DecodedOp::GetGlobalById { .. }
            | DecodedOp::GetUpval { .. }
            | DecodedOp::LoadCell { .. }
            | DecodedOp::Jmp { .. }
            | DecodedOp::Jmp32 { .. } => true,
            DecodedOp::Call1 { a0, .. } => check_u(a0),
            DecodedOp::Call2 { a0, a1, .. } => check_u(a0) && check_u(a1),
            DecodedOp::Call3 { a0, a1, a2, .. } => check_u(a0) && check_u(a1) && check_u(a2),
            DecodedOp::Mov { dst, src } => {
                (self_callee_after[idx] & (1u32 << dst)) != 0 || check_u(src)
            }
            DecodedOp::Ret(r) => check_u(r),
            DecodedOp::JLess { a, b, .. }
            | DecodedOp::JLessN { a, b, .. }
            | DecodedOp::JLeN { a, b, .. }
            | DecodedOp::JStrictEq { a, b, .. }
            | DecodedOp::JStrictNeq { a, b, .. }
            | DecodedOp::Lt { a, b, .. }
            | DecodedOp::Le { a, b, .. }
            | DecodedOp::Gt { a, b, .. }
            | DecodedOp::Ge { a, b, .. }
            | DecodedOp::Eq { a, b, .. }
            | DecodedOp::Neq { a, b, .. }
            | DecodedOp::StrictEq { a, b, .. }
            | DecodedOp::StrictNeq { a, b, .. } => check_u(a) && check_u(b),
            DecodedOp::IncAndJLessN { ra, rb, .. } => check_u(ra) && check_u(rb),
            DecodedOp::JTrue { cond, .. } | DecodedOp::JFalse { cond, .. } => check_u(cond),
            op if is_pure_num_op(op) => {
                let (uses, _) = crate::analyze::op_use_def(op, fa.meta.num_regs);
                uses.iter().all(check_u)
            }
            _ => false,
        };
        if !uses_ok {
            return None;
        }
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
        reachable,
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
        let mut param_mutated: u32 = 0;
        let mut ok = true;
        for (idx, inst) in fa.insts.iter().enumerate() {
            if !reachable[idx] {
                continue;
            }
            if fa.label_pcs.contains(&inst.pc) {
                // Only unmutated parameters are guaranteed to keep `ParamOrCall` across join points.
                for (r, slot) in vp.iter_mut().enumerate() {
                    if r >= fa.meta.num_params as usize || (param_mutated & (1u32 << r)) != 0 {
                        *slot = VpKind::Unknown;
                    }
                }
            }
            let (_, defs) = crate::analyze::op_use_def(inst.op, fa.meta.num_regs);
            for d in defs.iter() {
                if (d as u16) < fa.meta.num_params {
                    param_mutated |= 1u32 << d;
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
    // never reaches a call, every call strictly decreases p0 by 1..=4, and combining two call
    // results requires distinct calls with combined decrement >= 3 (Fibonacci-bounded, rejecting
    // 2^n doubling recurrences like `r + r` or `f(n-1) + f(n-1)` that overflow int64 at n=63).
    if fa.meta.num_params == 1 && call_count <= 2 {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum FibKind {
            Unknown,
            Param0,
            SmallConst(i32),
            DecParam(u8),
            CallVal { id: u8, dec: u8 },
            CallSum,
        }
        // Check entry guard before `first_call`: `p0 < c` (c >= 1) or `p0 <= c` (c >= 0) jumping
        // to a call-free base subgraph (verified via full CFG traversal).
        let mut consts: Vec<Option<i32>> = vec![None; nregs];
        let mut has_pos_guard = false;
        let block_has_no_calls = |target_pc: usize| -> bool {
            let Some(&start) = fa.pc_to_idx.get(&target_pc) else {
                return false;
            };
            let mut visited = vec![false; fa.insts.len()];
            let mut work = vec![start];
            visited[start] = true;
            while let Some(j) = work.pop() {
                let inst = &fa.insts[j];
                let mut push_pc = |tpc: usize| -> bool {
                    let Some(&ti) = fa.pc_to_idx.get(&tpc) else {
                        return false;
                    };
                    if !visited[ti] {
                        visited[ti] = true;
                        work.push(ti);
                    }
                    true
                };
                match inst.op {
                    DecodedOp::Call1 { .. }
                    | DecodedOp::Call2 { .. }
                    | DecodedOp::Call3 { .. }
                    | DecodedOp::RetUndef => return false,
                    DecodedOp::Ret(_) => {}
                    DecodedOp::Jmp { target } | DecodedOp::Jmp32 { target } => {
                        if !push_pc(target) {
                            return false;
                        }
                    }
                    DecodedOp::JTrue { target, .. }
                    | DecodedOp::JFalse { target, .. }
                    | DecodedOp::JLess { target, .. }
                    | DecodedOp::JLessN { target, .. }
                    | DecodedOp::JLeN { target, .. }
                    | DecodedOp::IncAndJLessN { target, .. }
                    | DecodedOp::JStrictEq { target, .. }
                    | DecodedOp::JStrictNeq { target, .. } => {
                        if !push_pc(target) || j + 1 >= fa.insts.len() {
                            return false;
                        }
                        if !visited[j + 1] {
                            visited[j + 1] = true;
                            work.push(j + 1);
                        }
                    }
                    _ => {
                        if j + 1 >= fa.insts.len() {
                            return false;
                        }
                        if !visited[j + 1] {
                            visited[j + 1] = true;
                            work.push(j + 1);
                        }
                    }
                }
            }
            true
        };
        for inst in &fa.insts[..first_call] {
            if fa.label_pcs.contains(&inst.pc) {
                break;
            }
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
                DecodedOp::Jmp { .. } | DecodedOp::Jmp32 { .. } => break,
                DecodedOp::JTrue { target, .. }
                | DecodedOp::JFalse { target, .. }
                | DecodedOp::JLess { target, .. }
                | DecodedOp::JLessN { target, .. }
                | DecodedOp::JLeN { target, .. }
                | DecodedOp::JStrictEq { target, .. }
                | DecodedOp::JStrictNeq { target, .. } => {
                    if !block_has_no_calls(target) {
                        break;
                    }
                }
                _ => {
                    let (_, defs) = crate::analyze::op_use_def(inst.op, fa.meta.num_regs);
                    for d in defs.iter() {
                        if d == 0 {
                            consts.fill(None);
                            break;
                        }
                        consts[d as usize] = None;
                    }
                }
            }
        }
        if has_pos_guard {
            let mut fk = vec![FibKind::Unknown; nregs];
            fk[0] = FibKind::Param0;
            let mut next_call_id: u8 = 0;
            let mut ok = true;
            for (idx, inst) in fa.insts.iter().enumerate() {
                if !reachable[idx] {
                    continue;
                }
                if fa.label_pcs.contains(&inst.pc) {
                    for slot in fk.iter_mut().skip(1) {
                        *slot = FibKind::Unknown;
                    }
                }
                let (_, defs) = crate::analyze::op_use_def(inst.op, fa.meta.num_regs);
                if defs.contains(0) {
                    ok = false;
                    break;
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
                            fk[dst as usize] = FibKind::DecParam((-imm) as u8);
                        } else if matches!(
                            fk[src as usize],
                            FibKind::CallVal { .. } | FibKind::CallSum
                        ) && (-16..=16).contains(&imm)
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
                            let FibKind::SmallConst(c) = fk[b as usize] else {
                                unreachable!()
                            };
                            fk[dst as usize] = FibKind::DecParam(c as u8);
                        } else {
                            match (fk[a as usize], fk[b as usize]) {
                                (
                                    FibKind::CallVal { id: id1, dec: d1 },
                                    FibKind::CallVal { id: id2, dec: d2 },
                                ) if id1 != id2 && (d1 as u16 + d2 as u16) >= 3 => {
                                    fk[dst as usize] = FibKind::CallSum;
                                }
                                (FibKind::CallVal { .. }, FibKind::SmallConst(_))
                                | (FibKind::SmallConst(_), FibKind::CallVal { .. })
                                | (FibKind::SmallConst(_), FibKind::SmallConst(_)) => {
                                    fk[dst as usize] = FibKind::CallSum;
                                }
                                _ => {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                    }
                    DecodedOp::Add { dst, a, b } | DecodedOp::AddN { dst, a, b } => {
                        match (fk[a as usize], fk[b as usize]) {
                            (
                                FibKind::CallVal { id: id1, dec: d1 },
                                FibKind::CallVal { id: id2, dec: d2 },
                            ) if id1 != id2 && (d1 as u16 + d2 as u16) >= 3 => {
                                fk[dst as usize] = FibKind::CallSum;
                            }
                            (FibKind::CallVal { .. }, FibKind::SmallConst(_))
                            | (FibKind::SmallConst(_), FibKind::CallVal { .. })
                            | (FibKind::SmallConst(_), FibKind::SmallConst(_)) => {
                                fk[dst as usize] = FibKind::CallSum;
                            }
                            _ => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    DecodedOp::Call1 { dst, a0, .. } => {
                        let FibKind::DecParam(dec) = fk[a0 as usize] else {
                            ok = false;
                            break;
                        };
                        let id = next_call_id;
                        next_call_id = next_call_id.saturating_add(1);
                        fk[dst as usize] = FibKind::CallVal { id, dec };
                    }
                    DecodedOp::Ret(r) => {
                        if !matches!(
                            fk[r as usize],
                            FibKind::Param0
                                | FibKind::SmallConst(_)
                                | FibKind::CallVal { .. }
                                | FibKind::CallSum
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


#[path = "direct_call_emit.rs"]
mod direct_call_emit;
pub use direct_call_emit::{emit_numeric_twin_ctx_typedef, emit_numeric_twin_decl, emit_numeric_twin_entry, emit_numeric_twin_fn};
