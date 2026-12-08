//! Counted-loop pure-numeric fast-leaf inlining (`Call0..3` & `CallProp0`).
//!
//! Unboxes single-block `IncAndJLessN` counted loops that invoke a loop-invariant closure
//! (`Call0..3`, e.g. `m-call0`, `m-call1`, `m-call3`) or a loop-invariant object method
//! (`CallProp0`, e.g. `m-call-method`) — even when callees arrive dynamically through
//! `opaque()` — by hoisting the closure-ID / PIC prototype lookup into a preheader
//! `switch (_cfid)` over pure numeric `always_inline` leaf helpers (`{prefix}_num_leaf_{lid}`).
//!
//! Exact fuel parity: each backedge-taken iteration charges `1 + num_calls` fuel; when
//! `budget <= 1 + num_calls` or on the final non-taken iteration (`_rem_be == 0`), boxes live
//! numeric registers back and falls cleanly through to the general AOT loop body for exact
//! `--step-fuel 1` pause/resume and slow-path behavior.
//!
//! @ref LLP 0021.000#22-counted-loop-call03--callprop0-pure-leaf-inlining-cratesibex-aotsrcloop_opt_callrs — counted-loop leaf inlining

use crate::analyze::{CountedLoop, DecodedOp, FuncAnalysis, Inst, RegSet};
use crate::loop_opt::{canonical_f64_bits, emit_unboxed_body};
use ibex_bc::ModuleView;
use std::collections::BTreeSet;
use std::fmt::Write;

/// How the loop-invariant call target (closure for `Call0..3`, receiver object for `CallProp0`)
/// is sourced inside the loop body.
#[derive(Clone, Copy, Debug)]
pub enum LoopTargetSource {
    /// Held directly in a loop-invariant register.
    Reg(u8),
    /// Loaded inside the loop body via `LoadCell { dst: tmp_reg, cell: cell_reg }`.
    Cell { cell_reg: u8, tmp_reg: u8 },
    /// Loaded inside the loop body via `GetGlobalById { dst: tmp_reg, ic: ic_idx }`.
    /// @ref LLP 0021.004#33-exact-intermediate-proven-int64_t-loop-accumulation--looptargetsourceglobal-cratesibex-aotsrcloop_opt_intrs-loop_optrs-loop_opt_callrs — global target hoisting
    Global { ic_idx: u16, tmp_reg: u8 },
}

/// A single invariant call site inside a `CallLeafLoop` body.
#[derive(Clone, Copy, Debug)]
pub enum LoopLeafCallSite {
    Direct {
        pc: usize,
        dst: u8,
        target: LoopTargetSource,
        argc: u8,
        args: [u8; 3],
    },
    Prop0 {
        pc: usize,
        dst: u8,
        target: LoopTargetSource,
        ic_idx: u16,
    },
}

/// Returns `true` when `fa` is a pure-numeric, side-effect-free, always-number-returning
/// fast leaf eligible for `{prefix}_num_leaf_{id}(double a0, double a1, double a2)`.
pub fn is_pure_numeric_leaf(fa: &FuncAnalysis) -> bool {
    if !fa.is_fast_leaf || fa.meta.num_params > 3 {
        return false;
    }
    let mut cur_mask: u32 = if fa.meta.num_params == 0 {
        0
    } else {
        (1u32 << fa.meta.num_params) - 1
    };
    let mut join_masks: std::collections::HashMap<usize, u32> = std::collections::HashMap::new();
    let mut has_ret = false;
    let mut prev_uncond_term = false;
    for inst in &fa.insts {
        if fa.label_pcs.contains(&inst.pc) {
            match (prev_uncond_term, join_masks.get(&inst.pc).copied()) {
                (true, Some(jm)) => {
                    cur_mask = jm;
                    prev_uncond_term = false;
                }
                (true, None) => continue, // unreachable label
                (false, Some(jm)) => cur_mask &= jm,
                (false, None) => {}
            }
        }
        if prev_uncond_term {
            // Skip unreachable trailing instructions.
            continue;
        }
        let has_reg = |m: u32, r: u8| (r as usize) < 24 && (m & (1u32 << r)) != 0;
        match inst.op {
            DecodedOp::Ret(r) => {
                if !has_reg(cur_mask, r) {
                    return false;
                }
                has_ret = true;
                prev_uncond_term = true;
            }
            DecodedOp::RetUndef => return false,
            DecodedOp::Mov { dst, src } => {
                if !has_reg(cur_mask, src) || (dst as usize) >= 24 {
                    return false;
                }
                cur_mask |= 1u32 << dst;
            }
            DecodedOp::LoadZero(dst)
            | DecodedOp::LoadI8 { dst, .. }
            | DecodedOp::LoadI32 { dst, .. }
            | DecodedOp::LoadConstF64 { dst, .. } => {
                if (dst as usize) >= 24 {
                    return false;
                }
                cur_mask |= 1u32 << dst;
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
                if !has_reg(cur_mask, a) || !has_reg(cur_mask, b) || (dst as usize) >= 24 {
                    return false;
                }
                cur_mask |= 1u32 << dst;
            }
            DecodedOp::Neg { dst, src }
            | DecodedOp::BitNot { dst, src }
            | DecodedOp::AddI8N { dst, src, .. }
            | DecodedOp::BitAndI8N { dst, src, .. } => {
                if !has_reg(cur_mask, src) || (dst as usize) >= 24 {
                    return false;
                }
                cur_mask |= 1u32 << dst;
            }
            DecodedOp::Jmp { target } | DecodedOp::Jmp32 { target } => {
                if target <= inst.pc {
                    return false;
                }
                join_masks
                    .entry(target)
                    .and_modify(|m| *m &= cur_mask)
                    .or_insert(cur_mask);
                prev_uncond_term = true;
            }
            DecodedOp::JLess { a, b, target }
            | DecodedOp::JLessN { a, b, target }
            | DecodedOp::JLeN { a, b, target }
            | DecodedOp::JStrictEq { a, b, target }
            | DecodedOp::JStrictNeq { a, b, target } => {
                if target <= inst.pc || !has_reg(cur_mask, a) || !has_reg(cur_mask, b) {
                    return false;
                }
                join_masks
                    .entry(target)
                    .and_modify(|m| *m &= cur_mask)
                    .or_insert(cur_mask);
            }
            _ => return false,
        }
    }
    has_ret
}

/// Emit `static __attribute__((always_inline, unused)) inline double {prefix}_num_leaf_{id}(...)`.
pub fn emit_pure_numeric_leaf(
    out: &mut String,
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
    prefix: &str,
) {
    let id = fa.fn_id;
    let nregs = fa.meta.num_regs as usize;
    let _ = writeln!(
        out,
        "static __attribute__((always_inline, unused)) inline double {prefix}_num_leaf_{id}(double _p0, double _p1, double _p2) {{"
    );
    let _ = writeln!(out, "    (void)_p0; (void)_p1; (void)_p2;");
    for r in 0..nregs {
        if r < fa.meta.num_params as usize {
            let _ = writeln!(out, "    double _d{r} = _p{r};");
        } else {
            let _ = writeln!(out, "    double _d{r} = 0.0;");
        }
    }
    let mut prev_uncond_term = false;
    for inst in &fa.insts {
        if fa.label_pcs.contains(&inst.pc) {
            prev_uncond_term = false;
            let _ = writeln!(out, "L_nl_{}:;", inst.pc);
        }
        if prev_uncond_term {
            continue;
        }
        match inst.op {
            DecodedOp::Ret(r) => {
                let _ = writeln!(out, "    return _d{r};");
                prev_uncond_term = true;
            }
            DecodedOp::Jmp { target } | DecodedOp::Jmp32 { target } => {
                let _ = writeln!(out, "    goto L_nl_{target};");
                prev_uncond_term = true;
            }
            DecodedOp::JLess { a, b, target } | DecodedOp::JLessN { a, b, target } => {
                let _ = writeln!(out, "    if (_d{a} < _d{b}) goto L_nl_{target};");
            }
            DecodedOp::JLeN { a, b, target } => {
                let _ = writeln!(out, "    if (_d{a} <= _d{b}) goto L_nl_{target};");
            }
            DecodedOp::JStrictEq { a, b, target } => {
                let _ = writeln!(out, "    if (_d{a} == _d{b}) goto L_nl_{target};");
            }
            DecodedOp::JStrictNeq { a, b, target } => {
                let _ = writeln!(out, "    if (_d{a} != _d{b}) goto L_nl_{target};");
            }
            DecodedOp::LoadConstF64 { dst, idx } => {
                let bits = canonical_f64_bits(view.const_f64(idx).unwrap_or(f64::NAN));
                let _ = writeln!(out, "    _d{dst} = u64_to_f64(UINT64_C(0x{bits:016x}));");
            }
            _ => {
                emit_unboxed_body(out, view, core::slice::from_ref(inst), None, "    ");
            }
        }
    }
    let _ = writeln!(out, "    return 0.0;");
    let _ = writeln!(out, "}}\n");
}

/// If `fa` is a straight-line integer-closed pure numeric leaf whose return value stays
/// bounded within `[-bound, bound]` (`bound <= 2^36`) for all `int32_t` inputs in
/// `[-2^31, 2^31 - 1]` without producing `-0.0`, returns `Some(bound)`.
///
/// @ref LLP 0021.004#33-exact-intermediate-proven-int64_t-loop-accumulation--looptargetsourceglobal-cratesibex-aotsrcloop_opt_intrs-loop_optrs-loop_opt_callrs — integer-bounded pure numeric leaves
pub fn pure_numeric_leaf_int_bound(view: &ModuleView<'_>, fa: &FuncAnalysis) -> Option<u64> {
    const SAFE_MAX: i128 = 1i128 << 52;
    const RET_MAX: i128 = 1i128 << 36;
    if !is_pure_numeric_leaf(fa) {
        return None;
    }
    let mut bounds: [Option<(i128, i128)>; 24] = [None; 24];
    for slot in bounds.iter_mut().take(fa.meta.num_params as usize) {
        *slot = Some((i32::MIN as i128, i32::MAX as i128));
    }
    for inst in &fa.insts {
        if fa.label_pcs.contains(&inst.pc) {
            return None;
        }
        match inst.op {
            DecodedOp::Ret(r) => {
                let (lo, hi) = bounds.get(r as usize).copied().flatten()?;
                let max_abs = lo.abs().max(hi.abs());
                return (max_abs <= RET_MAX).then_some(max_abs as u64);
            }
            DecodedOp::LoadZero(dst) => {
                *bounds.get_mut(dst as usize)? = Some((0, 0));
            }
            DecodedOp::LoadI8 { dst, imm } => {
                *bounds.get_mut(dst as usize)? = Some((imm as i128, imm as i128));
            }
            DecodedOp::LoadI32 { dst, imm } => {
                *bounds.get_mut(dst as usize)? = Some((imm as i128, imm as i128));
            }
            DecodedOp::LoadConstF64 { dst, idx } => {
                let v = view.const_f64(idx)?;
                if !v.is_finite()
                    || v.fract() != 0.0
                    || v.to_bits() == (-0.0f64).to_bits()
                    || v.abs() > (1i64 << 36) as f64
                {
                    return None;
                }
                let vi = v as i128;
                *bounds.get_mut(dst as usize)? = Some((vi, vi));
            }
            DecodedOp::Mov { dst, src } => {
                let b = bounds.get(src as usize).copied().flatten()?;
                *bounds.get_mut(dst as usize)? = Some(b);
            }
            DecodedOp::Add { dst, a, b } | DecodedOp::AddN { dst, a, b } => {
                let (la, ha) = bounds.get(a as usize).copied().flatten()?;
                let (lb, hb) = bounds.get(b as usize).copied().flatten()?;
                let (lo, hi) = (la.checked_add(lb)?, ha.checked_add(hb)?);
                if lo < -SAFE_MAX || hi > SAFE_MAX {
                    return None;
                }
                *bounds.get_mut(dst as usize)? = Some((lo, hi));
            }
            DecodedOp::Sub { dst, a, b } | DecodedOp::SubN { dst, a, b } => {
                let (la, ha) = bounds.get(a as usize).copied().flatten()?;
                let (lb, hb) = bounds.get(b as usize).copied().flatten()?;
                let (lo, hi) = (la.checked_sub(hb)?, ha.checked_sub(lb)?);
                if lo < -SAFE_MAX || hi > SAFE_MAX {
                    return None;
                }
                *bounds.get_mut(dst as usize)? = Some((lo, hi));
            }
            DecodedOp::AddI8N { dst, src, imm } => {
                let (ls, hs) = bounds.get(src as usize).copied().flatten()?;
                let (lo, hi) = (ls.checked_add(imm as i128)?, hs.checked_add(imm as i128)?);
                if lo < -SAFE_MAX || hi > SAFE_MAX {
                    return None;
                }
                *bounds.get_mut(dst as usize)? = Some((lo, hi));
            }
            DecodedOp::BitAndI8N { dst, src, imm } => {
                let _ = bounds.get(src as usize).copied().flatten()?;
                let iv = if imm >= 0 {
                    (0, imm as i128)
                } else {
                    (i32::MIN as i128, i32::MAX as i128)
                };
                *bounds.get_mut(dst as usize)? = Some(iv);
            }
            DecodedOp::BitAnd { dst, a, b }
            | DecodedOp::BitOr { dst, a, b }
            | DecodedOp::BitXor { dst, a, b }
            | DecodedOp::Shl { dst, a, b }
            | DecodedOp::Shr { dst, a, b } => {
                let _ = bounds.get(a as usize).copied().flatten()?;
                let _ = bounds.get(b as usize).copied().flatten()?;
                *bounds.get_mut(dst as usize)? = Some((i32::MIN as i128, i32::MAX as i128));
            }
            DecodedOp::BitNot { dst, src } => {
                let _ = bounds.get(src as usize).copied().flatten()?;
                *bounds.get_mut(dst as usize)? = Some((i32::MIN as i128, i32::MAX as i128));
            }
            DecodedOp::UShr { dst, a, b } => {
                let _ = bounds.get(a as usize).copied().flatten()?;
                let _ = bounds.get(b as usize).copied().flatten()?;
                *bounds.get_mut(dst as usize)? = Some((0, u32::MAX as i128));
            }
            _ => return None,
        }
    }
    None
}

/// Emit the companion `int64_t` `always_inline` leaf helper `{prefix}_inum_leaf_{fn_id}`.
pub fn emit_pure_int_leaf(
    out: &mut String,
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
    prefix: &str,
) {
    let id = fa.fn_id;
    let nregs = fa.meta.num_regs as usize;
    let _ = writeln!(
        out,
        "static inline __attribute__((always_inline, unused)) int64_t {prefix}_inum_leaf_{id}(int64_t _p0, int64_t _p1, int64_t _p2) {{"
    );
    let _ = writeln!(out, "    (void)_p0; (void)_p1; (void)_p2;");
    for r in 0..nregs {
        if r < fa.meta.num_params as usize {
            let _ = writeln!(out, "    int64_t _i{r} = _p{r}; (void)_i{r};");
        } else {
            let _ = writeln!(out, "    int64_t _i{r} = 0; (void)_i{r};");
        }
    }
    for inst in &fa.insts {
        match inst.op {
            DecodedOp::Ret(r) => {
                let _ = writeln!(out, "    return _i{r};");
                break;
            }
            _ => {
                crate::loop_opt_int::emit_int64_body(
                    out,
                    view,
                    core::slice::from_ref(inst),
                    255,
                    "    ",
                );
            }
        }
    }
    let _ = writeln!(out, "    return 0;");
    let _ = writeln!(out, "}}\n");
}

/// Detect single-block `IncAndJLessN` counted loops containing 1 invariant `Call0..3` or
/// `CallProp0` call site plus pure numeric/bitwise ops (`m-call0`, `m-call1`, `m-call3`,
/// `m-call-method`).
pub(crate) fn analyze_call_leaf_loop(
    body: &[Inst],
    loop_top: usize,
    inc_idx: usize,
    ra: u8,
    rb: u8,
) -> Option<CountedLoop> {
    if body.len() > 24 {
        return None;
    }
    let mut call_site: Option<LoopLeafCallSite> = None;
    let mut target_load: Option<LoopTargetSource> = None;
    let mut written_nums = BTreeSet::new();
    let mut live_in_nums = BTreeSet::new();
    let mut all_num_regs = BTreeSet::new();

    let resolve_target = |reg: u8, target_load: Option<LoopTargetSource>| -> Option<LoopTargetSource> {
        match target_load {
            Some(src @ LoopTargetSource::Cell { tmp_reg, .. }) if reg == tmp_reg => Some(src),
            Some(src @ LoopTargetSource::Global { tmp_reg, .. }) if reg == tmp_reg => Some(src),
            Some(_) => None,
            None => Some(LoopTargetSource::Reg(reg)),
        }
    };

    for inst in body {
        match inst.op {
            DecodedOp::LoadCell { dst, cell } => {
                if target_load.is_some()
                    || call_site.is_some()
                    || cell == ra
                    || cell == rb
                    || dst == ra
                    || dst == rb
                    || dst == cell
                    || written_nums.contains(&dst)
                    || live_in_nums.contains(&dst)
                {
                    return None;
                }
                target_load = Some(LoopTargetSource::Cell {
                    cell_reg: cell,
                    tmp_reg: dst,
                });
            }
            DecodedOp::GetGlobalById { dst, ic, .. } => {
                if target_load.is_some()
                    || call_site.is_some()
                    || dst == ra
                    || dst == rb
                    || written_nums.contains(&dst)
                    || live_in_nums.contains(&dst)
                {
                    return None;
                }
                target_load = Some(LoopTargetSource::Global {
                    ic_idx: u16::from(ic),
                    tmp_reg: dst,
                });
            }
            DecodedOp::Call0 { dst, callee } => {
                let target = resolve_target(callee, target_load)?;
                if call_site.is_some() || callee == ra || callee == rb || dst == ra || dst == rb || dst == callee {
                    return None;
                }
                call_site = Some(LoopLeafCallSite::Direct {
                    pc: inst.pc,
                    dst,
                    target,
                    argc: 0,
                    args: [0, 0, 0],
                });
                written_nums.insert(dst);
                all_num_regs.insert(dst);
            }
            DecodedOp::Call1 { dst, callee, a0 } => {
                let target = resolve_target(callee, target_load)?;
                if call_site.is_some() || callee == ra || callee == rb || dst == ra || dst == rb || dst == callee || a0 == callee {
                    return None;
                }
                if !written_nums.contains(&a0) {
                    live_in_nums.insert(a0);
                }
                all_num_regs.insert(a0);
                call_site = Some(LoopLeafCallSite::Direct {
                    pc: inst.pc,
                    dst,
                    target,
                    argc: 1,
                    args: [a0, 0, 0],
                });
                written_nums.insert(dst);
                all_num_regs.insert(dst);
            }
            DecodedOp::Call2 { dst, callee, a0, a1 } => {
                let target = resolve_target(callee, target_load)?;
                if call_site.is_some() || callee == ra || callee == rb || dst == ra || dst == rb || dst == callee || a0 == callee || a1 == callee {
                    return None;
                }
                for a in [a0, a1] {
                    if !written_nums.contains(&a) {
                        live_in_nums.insert(a);
                    }
                    all_num_regs.insert(a);
                }
                call_site = Some(LoopLeafCallSite::Direct {
                    pc: inst.pc,
                    dst,
                    target,
                    argc: 2,
                    args: [a0, a1, 0],
                });
                written_nums.insert(dst);
                all_num_regs.insert(dst);
            }
            DecodedOp::Call3 { dst, callee, a0, a1, a2 } => {
                let target = resolve_target(callee, target_load)?;
                if call_site.is_some() || callee == ra || callee == rb || dst == ra || dst == rb || dst == callee || a0 == callee || a1 == callee || a2 == callee {
                    return None;
                }
                for a in [a0, a1, a2] {
                    if !written_nums.contains(&a) {
                        live_in_nums.insert(a);
                    }
                    all_num_regs.insert(a);
                }
                call_site = Some(LoopLeafCallSite::Direct {
                    pc: inst.pc,
                    dst,
                    target,
                    argc: 3,
                    args: [a0, a1, a2],
                });
                written_nums.insert(dst);
                all_num_regs.insert(dst);
            }
            DecodedOp::CallProp0 { dst, obj, ic, .. } => {
                let target = resolve_target(obj, target_load)?;
                if call_site.is_some() || obj == ra || obj == rb || dst == ra || dst == rb || dst == obj {
                    return None;
                }
                call_site = Some(LoopLeafCallSite::Prop0 {
                    pc: inst.pc,
                    dst,
                    target,
                    ic_idx: u16::from(ic),
                });
                written_nums.insert(dst);
                all_num_regs.insert(dst);
            }
            DecodedOp::LoadZero(dst)
            | DecodedOp::LoadI8 { dst, .. }
            | DecodedOp::LoadI32 { dst, .. }
            | DecodedOp::LoadConstF64 { dst, .. } => {
                if dst == ra || dst == rb {
                    return None;
                }
                written_nums.insert(dst);
                all_num_regs.insert(dst);
            }
            DecodedOp::Mov { dst, src }
            | DecodedOp::Neg { dst, src }
            | DecodedOp::BitNot { dst, src }
            | DecodedOp::AddI8N { dst, src, .. }
            | DecodedOp::BitAndI8N { dst, src, .. } => {
                if dst == ra || dst == rb {
                    return None;
                }
                if !written_nums.contains(&src) {
                    live_in_nums.insert(src);
                }
                all_num_regs.insert(src);
                written_nums.insert(dst);
                all_num_regs.insert(dst);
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
                if dst == ra || dst == rb {
                    return None;
                }
                for u in [a, b] {
                    if !written_nums.contains(&u) {
                        live_in_nums.insert(u);
                    }
                    all_num_regs.insert(u);
                }
                written_nums.insert(dst);
                all_num_regs.insert(dst);
            }
            _ => return None,
        }
    }

    let call = call_site?;
    let target = match call {
        LoopLeafCallSite::Direct { target, .. } | LoopLeafCallSite::Prop0 { target, .. } => target,
    };
    match target {
        LoopTargetSource::Reg(r) => {
            if written_nums.contains(&r) || all_num_regs.contains(&r) {
                return None;
            }
        }
        LoopTargetSource::Cell { cell_reg, tmp_reg } => {
            if written_nums.contains(&cell_reg)
                || all_num_regs.contains(&cell_reg)
                || written_nums.contains(&tmp_reg)
                || all_num_regs.contains(&tmp_reg)
            {
                return None;
            }
        }
        LoopTargetSource::Global { tmp_reg, .. } => {
            if written_nums.contains(&tmp_reg) || all_num_regs.contains(&tmp_reg) {
                return None;
            }
        }
    }

    live_in_nums.insert(ra);
    live_in_nums.insert(rb);
    all_num_regs.insert(ra);
    all_num_regs.insert(rb);
    let carried_nums: Vec<u8> = written_nums
        .iter()
        .copied()
        .filter(|r| live_in_nums.contains(r))
        .collect();

    Some(CountedLoop::CallLeafLoop {
        loop_top,
        inc_idx,
        ra,
        rb,
        call,
        live_in_nums: live_in_nums.into_iter().collect(),
        carried_nums,
        all_num_regs: all_num_regs.into_iter().collect(),
    })
}

type IntCallPlan = (Vec<u8>, Vec<(u8, u64)>);

/// Analyze a `CallLeafLoop` body for exact `int64_t` chunk accumulation when the invoked leaf
/// is proven integer-bounded (`[-ret_bound, ret_bound]`) for `int32_t` inputs.
fn analyze_int_call_body(
    view: &ModuleView<'_>,
    body: &[Inst],
    ra: u8,
    rb: u8,
    live_in_nums: &[u8],
    carried_nums: &[u8],
    ret_bound: u64,
) -> Option<IntCallPlan> {
    const SAFE_MAX: i128 = 1i128 << 52;
    const DELTA_MAX: i128 = 1i128 << 36;
    const I32_LO: i128 = i32::MIN as i128;
    const I32_HI: i128 = i32::MAX as i128;
    let mut inv_int_regs = Vec::new();
    let mut carried_deltas = std::collections::BTreeMap::<u8, i128>::new();
    let mut bounds = std::collections::BTreeMap::<u8, (i128, i128)>::new();
    bounds.insert(ra, (0, I32_HI));
    bounds.insert(rb, (0, I32_HI));
    for &r in live_in_nums {
        if r == ra || r == rb {
            continue;
        }
        if carried_nums.contains(&r) {
            carried_deltas.insert(r, 0);
        } else {
            inv_int_regs.push(r);
            bounds.insert(r, (I32_LO, I32_HI));
        }
    }
    if carried_deltas.is_empty() {
        return None;
    }
    let get_temp = |r: u8, b: &std::collections::BTreeMap<u8, (i128, i128)>, c: &std::collections::BTreeMap<u8, i128>| -> Option<(i128, i128)> {
        if c.contains_key(&r) {
            return None;
        }
        b.get(&r).copied()
    };
    let check_i32_arg = |r: u8, b: &std::collections::BTreeMap<u8, (i128, i128)>, c: &std::collections::BTreeMap<u8, i128>| -> bool {
        get_temp(r, b, c).is_some_and(|(lo, hi)| lo >= I32_LO && hi <= I32_HI)
    };
    for bi in body {
        match bi.op {
            DecodedOp::LoadCell { .. } | DecodedOp::GetGlobalById { .. } => {}
            DecodedOp::Call0 { dst, .. } | DecodedOp::CallProp0 { dst, .. } => {
                if carried_deltas.contains_key(&dst) {
                    return None;
                }
                bounds.insert(dst, (-(ret_bound as i128), ret_bound as i128));
            }
            DecodedOp::Call1 { dst, a0, .. } => {
                if carried_deltas.contains_key(&dst) || !check_i32_arg(a0, &bounds, &carried_deltas) {
                    return None;
                }
                bounds.insert(dst, (-(ret_bound as i128), ret_bound as i128));
            }
            DecodedOp::Call2 { dst, a0, a1, .. } => {
                if carried_deltas.contains_key(&dst)
                    || !check_i32_arg(a0, &bounds, &carried_deltas)
                    || !check_i32_arg(a1, &bounds, &carried_deltas)
                {
                    return None;
                }
                bounds.insert(dst, (-(ret_bound as i128), ret_bound as i128));
            }
            DecodedOp::Call3 { dst, a0, a1, a2, .. } => {
                if carried_deltas.contains_key(&dst)
                    || !check_i32_arg(a0, &bounds, &carried_deltas)
                    || !check_i32_arg(a1, &bounds, &carried_deltas)
                    || !check_i32_arg(a2, &bounds, &carried_deltas)
                {
                    return None;
                }
                bounds.insert(dst, (-(ret_bound as i128), ret_bound as i128));
            }
            DecodedOp::LoadZero(dst) => {
                if carried_deltas.contains_key(&dst) {
                    return None;
                }
                bounds.insert(dst, (0, 0));
            }
            DecodedOp::LoadI8 { dst, imm } => {
                if carried_deltas.contains_key(&dst) {
                    return None;
                }
                bounds.insert(dst, (imm as i128, imm as i128));
            }
            DecodedOp::LoadI32 { dst, imm } => {
                if carried_deltas.contains_key(&dst) {
                    return None;
                }
                bounds.insert(dst, (imm as i128, imm as i128));
            }
            DecodedOp::LoadConstF64 { dst, idx } => {
                if carried_deltas.contains_key(&dst) {
                    return None;
                }
                let v = view.const_f64(idx)?;
                if !v.is_finite()
                    || v.fract() != 0.0
                    || v.to_bits() == (-0.0f64).to_bits()
                    || v.abs() > (1i64 << 36) as f64
                {
                    return None;
                }
                bounds.insert(dst, (v as i128, v as i128));
            }
            DecodedOp::Mov { dst, src } => {
                if carried_deltas.contains_key(&dst) {
                    return None;
                }
                let iv = get_temp(src, &bounds, &carried_deltas)?;
                bounds.insert(dst, iv);
            }
            DecodedOp::Add { dst, a, b } | DecodedOp::AddN { dst, a, b } => {
                if carried_deltas.contains_key(&dst) {
                    let other = if a == dst && b != dst {
                        b
                    } else if b == dst && a != dst {
                        a
                    } else {
                        return None;
                    };
                    let (lo, hi) = get_temp(other, &bounds, &carried_deltas)?;
                    let cur = carried_deltas.get_mut(&dst)?;
                    *cur = cur.checked_add(lo.abs().max(hi.abs()))?;
                    if *cur > DELTA_MAX {
                        return None;
                    }
                } else {
                    let (la, ha) = get_temp(a, &bounds, &carried_deltas)?;
                    let (lb, hb) = get_temp(b, &bounds, &carried_deltas)?;
                    let (lo, hi) = (la.checked_add(lb)?, ha.checked_add(hb)?);
                    if lo < -SAFE_MAX || hi > SAFE_MAX {
                        return None;
                    }
                    bounds.insert(dst, (lo, hi));
                }
            }
            DecodedOp::Sub { dst, a, b } | DecodedOp::SubN { dst, a, b } => {
                if carried_deltas.contains_key(&dst) {
                    if a != dst || b == dst {
                        return None;
                    }
                    let (lo, hi) = get_temp(b, &bounds, &carried_deltas)?;
                    let cur = carried_deltas.get_mut(&dst)?;
                    *cur = cur.checked_add(lo.abs().max(hi.abs()))?;
                    if *cur > DELTA_MAX {
                        return None;
                    }
                } else {
                    let (la, ha) = get_temp(a, &bounds, &carried_deltas)?;
                    let (lb, hb) = get_temp(b, &bounds, &carried_deltas)?;
                    let (lo, hi) = (la.checked_sub(hb)?, ha.checked_sub(lb)?);
                    if lo < -SAFE_MAX || hi > SAFE_MAX {
                        return None;
                    }
                    bounds.insert(dst, (lo, hi));
                }
            }
            DecodedOp::AddI8N { dst, src, imm } => {
                if carried_deltas.contains_key(&dst) {
                    if src != dst {
                        return None;
                    }
                    let cur = carried_deltas.get_mut(&dst)?;
                    *cur = cur.checked_add((imm as i128).abs())?;
                    if *cur > DELTA_MAX {
                        return None;
                    }
                } else {
                    let (ls, hs) = get_temp(src, &bounds, &carried_deltas)?;
                    let (lo, hi) = (ls.checked_add(imm as i128)?, hs.checked_add(imm as i128)?);
                    if lo < -SAFE_MAX || hi > SAFE_MAX {
                        return None;
                    }
                    bounds.insert(dst, (lo, hi));
                }
            }
            DecodedOp::BitAndI8N { dst, src, imm } => {
                if carried_deltas.contains_key(&dst) {
                    return None;
                }
                let _ = get_temp(src, &bounds, &carried_deltas)?;
                let iv = if imm >= 0 { (0, imm as i128) } else { (I32_LO, I32_HI) };
                bounds.insert(dst, iv);
            }
            DecodedOp::BitAnd { dst, a, b }
            | DecodedOp::BitOr { dst, a, b }
            | DecodedOp::BitXor { dst, a, b }
            | DecodedOp::Shl { dst, a, b }
            | DecodedOp::Shr { dst, a, b } => {
                if carried_deltas.contains_key(&dst) {
                    return None;
                }
                let _ = get_temp(a, &bounds, &carried_deltas)?;
                let _ = get_temp(b, &bounds, &carried_deltas)?;
                bounds.insert(dst, (I32_LO, I32_HI));
            }
            DecodedOp::BitNot { dst, src } => {
                if carried_deltas.contains_key(&dst) {
                    return None;
                }
                let _ = get_temp(src, &bounds, &carried_deltas)?;
                bounds.insert(dst, (I32_LO, I32_HI));
            }
            DecodedOp::UShr { dst, a, b } => {
                if carried_deltas.contains_key(&dst) {
                    return None;
                }
                let _ = get_temp(a, &bounds, &carried_deltas)?;
                let _ = get_temp(b, &bounds, &carried_deltas)?;
                bounds.insert(dst, (0, u32::MAX as i128));
            }
            _ => return None,
        }
    }
    Some((
        inv_int_regs,
        carried_deltas.into_iter().map(|(r, d)| (r, d as u64)).collect(),
    ))
}

/// Emit the preheader-hoisted unboxed counted loop for `CountedLoop::CallLeafLoop`.
///
/// `num_leaves` is `(fn_id, num_params, int_ret_bound)` for every pure numeric leaf in the module.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_call_leaf_loop(
    out: &mut String,
    view: &ModuleView<'_>,
    insts: &[Inst],
    loop_top: usize,
    inc_idx: usize,
    ra: u8,
    rb: u8,
    call: LoopLeafCallSite,
    live_in_nums: &[u8],
    carried_nums: &[u8],
    all_num_regs: &[u8],
    live_at_loop_top: RegSet,
    prefix: &str,
    num_leaves: &[(u32, u16, Option<u64>)],
) {
    if num_leaves.is_empty() {
        return;
    }
    let Some(top_idx) = insts.iter().position(|i| i.pc == loop_top) else {
        return;
    };
    // Ensure no non-carried temporary written in the loop body (including cell/global tmp_reg) is live at loop_top.
    for &r in all_num_regs {
        if r != ra && r != rb && !live_in_nums.contains(&r) && live_at_loop_top.contains(r) {
            return;
        }
    }
    let target = match call {
        LoopLeafCallSite::Direct { target, .. } | LoopLeafCallSite::Prop0 { target, .. } => target,
    };
    match target {
        LoopTargetSource::Cell { tmp_reg, .. } | LoopTargetSource::Global { tmp_reg, .. } => {
            if live_at_loop_top.contains(tmp_reg) {
                return;
            }
        }
        LoopTargetSource::Reg(_) => {}
    }
    let body = &insts[top_idx..inc_idx];
    let call_argc: u16 = match call {
        LoopLeafCallSite::Direct { argc, .. } => argc as u16,
        LoopLeafCallSite::Prop0 { .. } => 0,
    };
    let matching_leaves: Vec<(u32, Option<u64>)> = num_leaves
        .iter()
        .filter(|&&(_, np, _)| call_argc >= np)
        .map(|&(id, _, ib)| (id, ib))
        .collect();
    if matching_leaves.is_empty() {
        return;
    }

    let num_checks = live_in_nums
        .iter()
        .map(|r| format!("(r{r} < FIRST_TAG_BITS)"))
        .collect::<Vec<_>>()
        .join(" & ");
    let target_check = match target {
        LoopTargetSource::Reg(r) => format!(" & ((r{r} & PTAG_MASK) == PTAG_OBJECT)"),
        LoopTargetSource::Cell { cell_reg, .. } => format!(" & ((r{cell_reg} & PTAG_MASK) == PTAG_CELL)"),
        LoopTargetSource::Global { .. } => String::new(),
    };
    let _ = writeln!(
        out,
        "    if (__builtin_expect(({num_checks}){target_check} & (budget > 2u) & (vm->aot_depth < IBEX_AOT_MAX_DEPTH) & (fp + 1 < vm->frames_end) & ((size_t)(vm->reg_stack_end - (fp->regs + fp->num_regs)) >= 24u), 1)) {{"
    );
    let _ = writeln!(
        out,
        "        double _cl_a = u64_to_f64(r{ra}), _cl_b = u64_to_f64(r{rb});"
    );
    let _ = writeln!(
        out,
        "        if (__builtin_expect(_cl_a >= 0.0 && _cl_a <= 2147483646.0 && _cl_b >= 0.0 && _cl_b <= 2147483646.0 && r{ra} != UINT64_C(0x8000000000000000), 1)) {{"
    );
    let _ = writeln!(
        out,
        "            int32_t _ic = (int32_t)_cl_a, _ilim = (int32_t)_cl_b;"
    );
    let _ = writeln!(
        out,
        "            if (__builtin_expect((double)_ic == _cl_a && (double)_ilim == _cl_b && _ic + 1 < _ilim, 1)) {{"
    );
    let _ = writeln!(out, "                uint64_t _cl_tgt = ETAG_UNDEFINED;");
    match target {
        LoopTargetSource::Reg(r) => {
            let _ = writeln!(out, "                _cl_tgt = r{r};");
        }
        LoopTargetSource::Cell { cell_reg, .. } => {
            let _ = writeln!(
                out,
                "                {{ uint32_t _cm; memcpy(&_cm, cage + (uint32_t)r{cell_reg}, 4); if ((_cm & 0xffu) == CELL_UPVAL_CELL) {{ uint32_t _csv; memcpy(&_csv, cage + (uint32_t)r{cell_reg} + 8u, 4); _cl_tgt = unpack_sv(cage, _csv); }} }}"
            );
        }
        LoopTargetSource::Global { ic_idx, .. } => {
            let _ = writeln!(out, "                {{ const uint8_t *_go = cage + vm->global_obj; uint32_t _gm, _gsh; memcpy(&_gm, _go, 4); memcpy(&_gsh, _go + 4u, 4);");
            let _ = writeln!(out, "                  const Pic4 *_gpic = &ics[{ic_idx}u];");
            let _ = writeln!(out, "                  for (uint32_t _pi = 0u; _pi < 4u; _pi++) {{");
            let _ = writeln!(out, "                      if (_gpic->entries[_pi].shape_id == _gsh) {{");
            let _ = writeln!(out, "                          uint32_t _pk = _gpic->entries[_pi].kind_epoch & 0xffu; uint32_t _ps = _gpic->entries[_pi].slot;");
            let _ = writeln!(out, "                          if (_pk == PIC_OWN_INLINE) {{ (void)inline_read_own_slot(cage, _go, _gm >> 16, _ps, &_cl_tgt); }}");
            let _ = writeln!(out, "                          else if (_pk == PIC_OWN_OVERFLOW) {{ (void)inline_read_own_slot(cage, _go, _gm >> 16, _gpic->entries[_pi].aux_u32 + _ps, &_cl_tgt); }}");
            let _ = writeln!(out, "                          break;");
            let _ = writeln!(out, "                      }}");
            let _ = writeln!(out, "                  }} }}");
        }
    }
    let _ = writeln!(out, "                uint64_t _cl_cv = ETAG_UNDEFINED;");
    match call {
        LoopLeafCallSite::Direct { .. } => {
            let _ = writeln!(out, "                _cl_cv = _cl_tgt;");
        }
        LoopLeafCallSite::Prop0 { ic_idx, .. } => {
            let _ = writeln!(
                out,
                "                if ((_cl_tgt & PTAG_MASK) == PTAG_OBJECT) {{ const uint8_t *_mo = cage + (uint32_t)_cl_tgt; uint32_t _mm, _msh; memcpy(&_mm, _mo, 4); memcpy(&_msh, _mo + 4, 4);"
            );
            let _ = writeln!(
                out,
                "                  if ((_mm & 0xffu) == CELL_OBJECT) {{"
            );
            let _ = writeln!(
                out,
                "                      const Pic4 *_mpic = &ics[{ic_idx}u]; uint32_t _mep = vm->proto_epoch;"
            );
            let _ = writeln!(
                out,
                "                      for (uint32_t _pi = 0u; _pi < 4u; _pi++) {{"
            );
            let _ = writeln!(
                out,
                "                          if (_mpic->entries[_pi].shape_id == _msh) {{"
            );
            let _ = writeln!(
                out,
                "                              uint32_t _ke = _mpic->entries[_pi].kind_epoch; uint32_t _pk = _ke & 0xffu; uint32_t _ps = _mpic->entries[_pi].slot;"
            );
            let _ = writeln!(
                out,
                "                              if (_pk == PIC_OWN_INLINE) {{ (void)inline_read_own_slot(cage, _mo, _mm >> 16, _ps, &_cl_cv); }}"
            );
            let _ = writeln!(
                out,
                "                              else if (_pk == PIC_PROTO_INLINE && (_ke >> 8) == (_mep & 0x00ffffffu)) {{ uint32_t _sv; memcpy(&_sv, cage + _mpic->entries[_pi].aux_u32 + 16u + (size_t)_ps * 4u, 4); _cl_cv = unpack_sv(cage, _sv); }}"
            );
            let _ = writeln!(out, "                              break;");
            let _ = writeln!(out, "                          }}");
            let _ = writeln!(out, "                      }}");
            let _ = writeln!(out, "                  }} }}");
        }
    }
    let _ = writeln!(
        out,
        "                if (__builtin_expect((_cl_cv & PTAG_MASK) == PTAG_OBJECT, 1)) {{"
    );
    let _ = writeln!(
        out,
        "                    const uint8_t *_cl_p = cage + (uint32_t)_cl_cv; uint64_t _cl_w0; memcpy(&_cl_w0, _cl_p, 8); uint32_t _cl_mod; memcpy(&_cl_mod, _cl_p + 20, 4);"
    );
    let _ = writeln!(
        out,
        "                    if (__builtin_expect(((uint32_t)_cl_w0 & 0xffu) == CELL_CLOSURE && _cl_mod == vm->cur_module_id, 1)) {{"
    );
    let _ = writeln!(
        out,
        "                        uint32_t _cfid = (uint32_t)(_cl_w0 >> 32);"
    );
    let _ = writeln!(
        out,
        "                        uint32_t _rem_be = (uint32_t)(_ilim - _ic) - 1u;"
    );
    let _ = writeln!(
        out,
        "                        uint32_t _max_by_b = (budget - 1u) / 2u;"
    );
    let _ = writeln!(
        out,
        "                        uint32_t _chunk = _rem_be < _max_by_b ? _rem_be : _max_by_b;"
    );
    let _ = writeln!(out, "                        if (__builtin_expect(_chunk > 0u, 1)) {{");
    let _ = writeln!(out, "                            switch (_cfid) {{");
    for &(lid, int_bound) in &matching_leaves {
        let _ = writeln!(out, "                            case {lid}u: {{");
        let _ = writeln!(
            out,
            "                                if (__builtin_expect(vm->funcs[{lid}u].aot_fn == {prefix}_fn_{lid}, 1)) {{"
        );
        for &r in all_num_regs {
            if r == ra {
                continue;
            }
            if live_in_nums.contains(&r) {
                let _ = writeln!(out, "                                    double _d{r} = u64_to_f64(r{r});");
            } else {
                let _ = writeln!(out, "                                    double _d{r} = 0.0;");
            }
        }
        let int_plan = int_bound.and_then(|rb_val| {
            analyze_int_call_body(view, body, ra, rb, live_in_nums, carried_nums, rb_val)
        });
        if let Some((ref inv_int_regs, ref carried_deltas)) = int_plan {
            let mut conds = Vec::new();
            for &r in inv_int_regs {
                conds.push(format!(
                    "r{r} != UINT64_C(0x8000000000000000) && floor(_d{r}) == _d{r} && fabs(_d{r}) <= 2147483647.0"
                ));
            }
            for &(r, delta) in carried_deltas {
                conds.push(format!(
                    "r{r} != UINT64_C(0x8000000000000000) && floor(_d{r}) == _d{r} && fabs(_d{r}) + (double)_chunk * (double){delta}ULL <= 9007199254740992.0"
                ));
            }
            let iguard = conds.join(" && ");
            let _ = writeln!(out, "                                    if (__builtin_expect({iguard}, 1)) {{");
            for &r in all_num_regs {
                if r == ra {
                    continue;
                }
                if live_in_nums.contains(&r) {
                    let _ = writeln!(out, "                                        int64_t _i{r} = (int64_t)_d{r}; (void)_i{r};");
                } else {
                    let _ = writeln!(out, "                                        int64_t _i{r} = 0; (void)_i{r};");
                }
            }
            let _ = writeln!(out, "                                        for (uint32_t _k = 0u; _k < _chunk; _k++) {{");
            for bi in body {
                match bi.op {
                    DecodedOp::LoadCell { .. } | DecodedOp::GetGlobalById { .. } => {}
                    DecodedOp::Call0 { dst, .. } | DecodedOp::CallProp0 { dst, .. } => {
                        let _ = writeln!(
                            out,
                            "                                            _i{dst} = {prefix}_inum_leaf_{lid}(0, 0, 0);"
                        );
                    }
                    DecodedOp::Call1 { dst, a0, .. } => {
                        let s0 = if a0 == ra { "(int64_t)_ic".to_owned() } else { format!("_i{a0}") };
                        let _ = writeln!(
                            out,
                            "                                            _i{dst} = {prefix}_inum_leaf_{lid}({s0}, 0, 0);"
                        );
                    }
                    DecodedOp::Call2 { dst, a0, a1, .. } => {
                        let s0 = if a0 == ra { "(int64_t)_ic".to_owned() } else { format!("_i{a0}") };
                        let s1 = if a1 == ra { "(int64_t)_ic".to_owned() } else { format!("_i{a1}") };
                        let _ = writeln!(
                            out,
                            "                                            _i{dst} = {prefix}_inum_leaf_{lid}({s0}, {s1}, 0);"
                        );
                    }
                    DecodedOp::Call3 { dst, a0, a1, a2, .. } => {
                        let s0 = if a0 == ra { "(int64_t)_ic".to_owned() } else { format!("_i{a0}") };
                        let s1 = if a1 == ra { "(int64_t)_ic".to_owned() } else { format!("_i{a1}") };
                        let s2 = if a2 == ra { "(int64_t)_ic".to_owned() } else { format!("_i{a2}") };
                        let _ = writeln!(
                            out,
                            "                                            _i{dst} = {prefix}_inum_leaf_{lid}({s0}, {s1}, {s2});"
                        );
                    }
                    _ => {
                        crate::loop_opt_int::emit_int64_body(
                            out,
                            view,
                            core::slice::from_ref(bi),
                            ra,
                            "                                            ",
                        );
                    }
                }
            }
            let _ = writeln!(out, "                                            _ic += 1;");
            let _ = writeln!(out, "                                        }}");
            let _ = writeln!(out, "                                        budget -= _chunk * 2u;");
            let _ = writeln!(out, "                                        r{ra} = f64_to_u64((double)_ic);");
            for &r in carried_nums {
                let _ = writeln!(out, "                                        r{r} = f64_to_u64((double)_i{r});");
            }
            let _ = writeln!(out, "                                    }} else {{");
        }
        let _ = writeln!(out, "                                    for (uint32_t _k = 0u; _k < _chunk; _k++) {{");
        for bi in body {
            match bi.op {
                DecodedOp::LoadCell { .. } | DecodedOp::GetGlobalById { .. } => {
                    // Hoisted to preheader (`_cl_tgt`); pure numeric leaf cannot mutate cells/globals.
                }
                DecodedOp::Call0 { dst, .. } | DecodedOp::CallProp0 { dst, .. } => {
                    let _ = writeln!(
                        out,
                        "                                        _d{dst} = {prefix}_num_leaf_{lid}(0.0, 0.0, 0.0);"
                    );
                }
                DecodedOp::Call1 { dst, a0, .. } => {
                    let s0 = if a0 == ra { "(double)_ic".to_owned() } else { format!("_d{a0}") };
                    let _ = writeln!(
                        out,
                        "                                        _d{dst} = {prefix}_num_leaf_{lid}({s0}, 0.0, 0.0);"
                    );
                }
                DecodedOp::Call2 { dst, a0, a1, .. } => {
                    let s0 = if a0 == ra { "(double)_ic".to_owned() } else { format!("_d{a0}") };
                    let s1 = if a1 == ra { "(double)_ic".to_owned() } else { format!("_d{a1}") };
                    let _ = writeln!(
                        out,
                        "                                        _d{dst} = {prefix}_num_leaf_{lid}({s0}, {s1}, 0.0);"
                    );
                }
                DecodedOp::Call3 { dst, a0, a1, a2, .. } => {
                    let s0 = if a0 == ra { "(double)_ic".to_owned() } else { format!("_d{a0}") };
                    let s1 = if a1 == ra { "(double)_ic".to_owned() } else { format!("_d{a1}") };
                    let s2 = if a2 == ra { "(double)_ic".to_owned() } else { format!("_d{a2}") };
                    let _ = writeln!(
                        out,
                        "                                        _d{dst} = {prefix}_num_leaf_{lid}({s0}, {s1}, {s2});"
                    );
                }
                _ => {
                    emit_unboxed_body(
                        out,
                        view,
                        core::slice::from_ref(bi),
                        Some(ra),
                        "                                        ",
                    );
                }
            }
        }
        let _ = writeln!(out, "                                        _ic += 1;");
        let _ = writeln!(out, "                                    }}");
        let _ = writeln!(out, "                                    budget -= _chunk * 2u;");
        let _ = writeln!(out, "                                    r{ra} = f64_to_u64((double)_ic);");
        for &r in carried_nums {
            let _ = writeln!(out, "                                    r{r} = f64_to_u64(_d{r});");
        }
        if int_plan.is_some() {
            let _ = writeln!(out, "                                    }}");
        }
        let _ = writeln!(out, "                                }}");
        let _ = writeln!(out, "                            }} break;");
    }
    let _ = writeln!(out, "                            default: break;");
    let _ = writeln!(out, "                            }}");
    let _ = writeln!(out, "                        }}");
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
}
