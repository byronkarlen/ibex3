//! Sound forward known-number dataflow (`KnownNumPlan`) and loop-invariant `GetGlobalById`
//! hoisting (`GlobalLicmPlan`) for `ibex-aot`.
//!
//! @ref LLP 0007.007#1-aot-known-number-propagation--loop-invariant-getglobalbyid-hoisting — AOT known-number & global LICM

use crate::analyze::{DecodedOp, FuncAnalysis, RegSet, op_normal_succs, op_use_def};
use crate::emit::EmitCtx;
use std::collections::BTreeSet;
use std::fmt::Write;

/// Per-instruction set of registers provably holding a canonical NaN-boxed JS `Number`
/// (`val < FIRST_TAG_BITS`) on every execution path reaching that instruction.
pub(crate) struct KnownNumPlan {
    pub known_in: Vec<RegSet>,
}

impl KnownNumPlan {
    #[inline(always)]
    pub fn is_num(&self, inst_idx: usize, reg: u8) -> bool {
        self.known_in[inst_idx].contains(reg)
    }
}

fn transfer_known_num(op: DecodedOp, in_set: RegSet, num_regs: u16) -> RegSet {
    let (_, defs) = op_use_def(op, num_regs);
    let mut out = in_set.difference(defs);
    match op {
        DecodedOp::LoadZero(dst)
        | DecodedOp::LoadI8 { dst, .. }
        | DecodedOp::LoadI32 { dst, .. }
        | DecodedOp::LoadConstF64 { dst, .. }
        | DecodedOp::AddI8N { dst, .. }
        | DecodedOp::BitAndI8N { dst, .. }
        | DecodedOp::BitAndU16N { dst, .. }
        | DecodedOp::ShlI8 { dst, .. }
        | DecodedOp::ShrI8 { dst, .. }
        | DecodedOp::UShrI8 { dst, .. }
        | DecodedOp::UShr { dst, .. } => {
            out.insert(dst);
        }
        DecodedOp::IncAndJLessN { ra, .. } => {
            out.insert(ra);
        }
        DecodedOp::Mov { dst, src }
        | DecodedOp::Neg { dst, src }
        | DecodedOp::BitNot { dst, src }
            if in_set.contains(src) =>
        {
            out.insert(dst);
        }
        // In ES2024, numeric binary operators other than `+` can only return a non-Number (BigInt)
        // when BOTH operands are BigInt. If either operand is provably a Number, the result is
        // guaranteed to be a Number (or throw TypeError on mixed Number/BigInt).
        DecodedOp::Sub { dst, a, b }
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
            if in_set.contains(a) || in_set.contains(b) =>
        {
            out.insert(dst);
        }
        // `+` requires BOTH operands to be Numbers (otherwise string concat or BigInt add).
        DecodedOp::Add { dst, a, b } | DecodedOp::AddN { dst, a, b }
            if in_set.contains(a) && in_set.contains(b) =>
        {
            out.insert(dst);
        }
        _ => {}
    }
    out
}

/// Compute exact forward fixed-point intersection of `known_num` over the function CFG.
/// Entry (`inst 0`) and every exception handler target start conservatively at `RegSet::EMPTY`.
pub(crate) fn plan_known_num(fa: &FuncAnalysis) -> KnownNumPlan {
    let n = fa.insts.len();
    if n == 0 {
        return KnownNumPlan {
            known_in: Vec::new(),
        };
    }
    let num_regs = fa.meta.num_regs;
    let mut succs = Vec::with_capacity(n);
    for (i, inst) in fa.insts.iter().enumerate() {
        succs.push(op_normal_succs(inst.op, i, n, &fa.pc_to_idx));
    }

    let mut is_handler = vec![false; n];
    for h in &fa.handlers {
        if let Some(&h_idx) = fa.pc_to_idx.get(&(h.handler_pc as usize)) {
            is_handler[h_idx] = true;
        }
    }

    let mut known_in = vec![RegSet::EMPTY; n];
    let mut visited = vec![false; n];
    visited[0] = true;
    for i in 0..n {
        if is_handler[i] {
            visited[i] = true;
        }
    }

    let mut converged = false;
    for _ in 0..64 {
        let mut changed = false;
        for i in 0..n {
            if !visited[i] {
                continue;
            }
            let out = transfer_known_num(fa.insts[i].op, known_in[i], num_regs);
            for s in succs[i].into_iter().flatten() {
                if is_handler[s] || s == 0 {
                    continue;
                }
                if !visited[s] {
                    visited[s] = true;
                    known_in[s] = out;
                    changed = true;
                } else {
                    let next = known_in[s].intersect(out);
                    if next != known_in[s] {
                        known_in[s] = next;
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            converged = true;
            break;
        }
    }
    if !converged {
        known_in.fill(RegSet::EMPTY);
    }

    KnownNumPlan { known_in }
}

/// One natural loop with hoisted `GetGlobalById` slots (`_glicm_ok_{id}` bitmask + `_glicm_v_{id}_{k}`).
#[derive(Clone, Debug)]
pub(crate) struct HoistedGlobalLoop {
    pub id: usize,
    pub num_slots: usize,
}

/// Per-function loop-invariant `GetGlobalById` hoisting plan.
pub(crate) struct GlobalLicmPlan {
    pub loops: Vec<HoistedGlobalLoop>,
    /// For each instruction index, `Some((loop_id, slot_bit))` if it is a hoisted `GetGlobalById`.
    pub sites: Vec<Option<(usize, usize)>>,
    /// Bitmask of hoisted loop IDs active at each instruction index (for invalidation).
    pub active_loop_mask: Vec<u64>,
    /// Bitmask of hoisted loop IDs to reset before `L_pc_{top_pc}:` (fallthrough preheader).
    pub reset_before_label: Vec<u64>,
    /// Bitmask of hoisted loop IDs to reset after `L_pc_{pc}:` (external jump to `top_pc`).
    pub reset_after_label: Vec<u64>,
}

impl GlobalLicmPlan {
    pub fn empty(n: usize) -> Self {
        Self {
            loops: Vec::new(),
            sites: vec![None; n],
            active_loop_mask: vec![0; n],
            reset_before_label: vec![0; n],
            reset_after_label: vec![0; n],
        }
    }
}

pub(crate) fn plan_global_licm(fa: &FuncAnalysis, use_ool_helpers: bool) -> GlobalLicmPlan {
    let n = fa.insts.len();
    let mut plan = GlobalLicmPlan::empty(n);
    if n == 0 || use_ool_helpers {
        return plan;
    }

    let mut claimed_insts = BTreeSet::new();
    for (back_idx, inst) in fa.insts.iter().enumerate() {
        if plan.loops.len() >= 8 {
            break;
        }
        let Some(target_pc) = inst.op.jump_target() else {
            continue;
        };
        if target_pc >= inst.pc {
            continue;
        }
        let Some(&top_idx) = fa.pc_to_idx.get(&target_pc) else {
            continue;
        };
        if top_idx == 0 || fa.counted_loops.contains_key(&target_pc) {
            continue;
        }
        if (top_idx..=back_idx).any(|idx| claimed_insts.contains(&idx)) {
            continue;
        }
        let top_pc = fa.insts[top_idx].pc;
        let back_pc = fa.insts[back_idx].pc;
        // Reject irreducible loops (external jump into interior) and loops containing handler targets.
        let mut has_external_mid_jump = false;
        let mut entry_jump_idxs = Vec::new();
        for (idx, other) in fa.insts.iter().enumerate() {
            if idx >= top_idx && idx <= back_idx {
                continue;
            }
            if let Some(t) = other.op.jump_target() {
                if t == top_pc {
                    entry_jump_idxs.push(idx);
                } else if t > top_pc && t <= back_pc {
                    has_external_mid_jump = true;
                    break;
                }
            }
        }
        if has_external_mid_jump {
            continue;
        }
        if fa
            .handlers
            .iter()
            .any(|h| (h.handler_pc as usize) >= top_pc && (h.handler_pc as usize) <= back_pc)
        {
            continue;
        }

        // Skip loops with explicit global mutations or property deletions.
        let mut unsafe_global = false;
        let mut slot_keys: Vec<(u16, u8)> = Vec::new();
        let mut loop_sites: Vec<(usize, usize)> = Vec::new();
        for idx in top_idx..=back_idx {
            match fa.insts[idx].op {
                DecodedOp::PutGlobalById { .. }
                | DecodedOp::DeleteById { .. }
                | DecodedOp::DeleteByVal { .. } => {
                    unsafe_global = true;
                    break;
                }
                DecodedOp::GetGlobalById { atom, ic, .. } => {
                    let key = (atom, ic);
                    let slot = if let Some(pos) = slot_keys.iter().position(|&k| k == key) {
                        Some(pos)
                    } else if slot_keys.len() < 16 {
                        let pos = slot_keys.len();
                        slot_keys.push(key);
                        Some(pos)
                    } else {
                        None
                    };
                    if let Some(s) = slot {
                        loop_sites.push((idx, s));
                    }
                }
                _ => {}
            }
        }
        if unsafe_global || loop_sites.is_empty() {
            continue;
        }

        let loop_id = plan.loops.len();
        let bit = 1u64 << loop_id;
        plan.loops.push(HoistedGlobalLoop {
            id: loop_id,
            num_slots: slot_keys.len(),
        });
        for (idx, slot) in loop_sites {
            plan.sites[idx] = Some((loop_id, slot));
        }
        for idx in top_idx..=back_idx {
            claimed_insts.insert(idx);
            plan.active_loop_mask[idx] |= bit;
        }
        plan.reset_before_label[top_idx] |= bit;
        for ej in entry_jump_idxs {
            plan.reset_after_label[ej] |= bit;
        }
    }

    plan
}

pub(crate) fn emit_glicm_decls(out: &mut String, plan: &GlobalLicmPlan) {
    for lp in &plan.loops {
        let id = lp.id;
        let _ = writeln!(out, "    uint32_t _glicm_ok_{id} = 0u;");
        for k in 0..lp.num_slots {
            let _ = writeln!(out, "    uint64_t _glicm_v_{id}_{k} = ETAG_UNDEFINED;");
        }
    }
}

pub(crate) fn emit_glicm_preheader(out: &mut String, plan: &GlobalLicmPlan, inst_idx: usize) {
    let mut m = plan.reset_before_label[inst_idx];
    while m != 0 {
        let id = m.trailing_zeros();
        m &= m - 1;
        let _ = writeln!(out, "    _glicm_ok_{id} = 0u;");
    }
}

pub(crate) fn emit_glicm_entry_reset(out: &mut String, plan: &GlobalLicmPlan, inst_idx: usize) {
    let mut m = plan.reset_after_label[inst_idx];
    while m != 0 {
        let id = m.trailing_zeros();
        m &= m - 1;
        let _ = writeln!(out, "    _glicm_ok_{id} = 0u;");
    }
}

pub(crate) fn emit_glicm_invalidate(out: &mut String, plan: &GlobalLicmPlan, inst_idx: usize) {
    let mut m = plan.active_loop_mask[inst_idx];
    while m != 0 {
        let id = m.trailing_zeros();
        m &= m - 1;
        let _ = write!(out, " _glicm_ok_{id} = 0u;");
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_num_binop(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    dst: u8,
    a: u8,
    b: u8,
    op_id: u32,
    fast_expr: &str,
    live_after: RegSet,
) {
    if ctx.num_plan.is_num(inst_idx, a) && ctx.num_plan.is_num(inst_idx, b) {
        let _ = writeln!(
            out,
            "    {{ double _da = u64_to_f64(r{a}), _db = u64_to_f64(r{b}); r{dst} = f64_to_u64({fast_expr}); }}"
        );
        return;
    }
    let _ = writeln!(out, "    if (__builtin_expect((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS), 1)) {{");
    let _ = writeln!(out, "        double _da = u64_to_f64(r{a}), _db = u64_to_f64(r{b}); r{dst} = f64_to_u64({fast_expr});");
    let _ = writeln!(out, "    }} else {{ double _da, _db;");
    // @ref LLP 0007.023#24-aot-inline_prim_to_f64--inline-mathminmax--density-weighted---aot-select-auto-num_optrs-emitrs-dispatch_fast_inlineh-selectrs — fast primitive bool/null/undefined ToNumber in AOT
    let _ = writeln!(out, "        if (__builtin_expect(inline_prim_to_f64(r{a}, &_da) && inline_prim_to_f64(r{b}, &_db), 1)) {{ r{dst} = f64_to_u64({fast_expr}); }}");
    let _ = write!(out, "        else {{ uint64_t _ua = r{a}, _ub = r{b}; ");
    ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint64_t _r = ibex_slow_num_binop(vm, {op_id}u, _ua, _ub);"), &format!("r{dst} = _r;"));
    let _ = writeln!(out, " }} }}");
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_add_op(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    dst: u8,
    a: u8,
    b: u8,
    live_after: RegSet,
) {
    if ctx.num_plan.is_num(inst_idx, a) && ctx.num_plan.is_num(inst_idx, b) {
        let _ = writeln!(out, "    r{dst} = f64_to_u64(u64_to_f64(r{a}) + u64_to_f64(r{b}));");
        return;
    }
    let _ = writeln!(out, "    if (__builtin_expect((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS), 1)) {{");
    let _ = writeln!(out, "        r{dst} = f64_to_u64(u64_to_f64(r{a}) + u64_to_f64(r{b}));");
    let _ = writeln!(out, "    }} else {{ double _da, _db; uint64_t _cat;");
    // @ref LLP 0007.023#24-aot-inline_prim_to_f64--inline-mathminmax--density-weighted---aot-select-auto-num_optrs-emitrs-dispatch_fast_inlineh-selectrs — fast primitive bool/null/undefined Add in AOT
    let _ = writeln!(out, "        if (inline_prim_to_f64(r{a}, &_da) && inline_prim_to_f64(r{b}, &_db)) {{ r{dst} = f64_to_u64(_da + _db); }}");
    let _ = writeln!(out, "        else if (inline_short_ascii_concat(vm, cage, r{a}, r{b}, &_cat)) {{ r{dst} = _cat; }}");
    let _ = write!(out, "        else {{ ");
    ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint64_t _r = ibex_slow_add(vm, r{a}, r{b});"), &format!("r{dst} = _r;"));
    let _ = writeln!(out, " }} }}");
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_abs_eq(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    dst: u8,
    a: u8,
    b: u8,
    negate: bool,
    live_after: RegSet,
) {
    let cmp = if negate { "!=" } else { "==" };
    if ctx.num_plan.is_num(inst_idx, a) && ctx.num_plan.is_num(inst_idx, b) {
        let _ = writeln!(out, "    r{dst} = ETAG_BOOL | (uint32_t)(u64_to_f64(r{a}) {cmp} u64_to_f64(r{b}));");
        return;
    }
    let (same, diff, xor) = if negate { ("0u", "1u", " ^ 1u") } else { ("1u", "0u", "") };
    let _ = writeln!(out, "    if ((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS)) {{");
    let _ = writeln!(out, "        r{dst} = ETAG_BOOL | (uint32_t)(u64_to_f64(r{a}) {cmp} u64_to_f64(r{b}));");
    let _ = writeln!(out, "    }} else if (r{a} == ETAG_NULL || r{a} == ETAG_UNDEFINED || r{b} == ETAG_NULL || r{b} == ETAG_UNDEFINED) {{");
    let _ = writeln!(out, "        uint32_t _nu = (uint32_t)(((r{a} == ETAG_NULL) | (r{a} == ETAG_UNDEFINED)) & ((r{b} == ETAG_NULL) | (r{b} == ETAG_UNDEFINED))); r{dst} = ETAG_BOOL | (_nu{xor});");
    let _ = writeln!(out, "    }} else if (r{a} == r{b} && r{a} >= FIRST_TAG_BITS) {{ r{dst} = ETAG_BOOL | {same};");
    let _ = writeln!(out, "    }} else if (((r{a} & PTAG_MASK) == PTAG_STRING) & ((r{b} & PTAG_MASK) == PTAG_STRING)) {{");
    let _ = writeln!(out, "        r{dst} = ETAG_BOOL | (inline_str_strict_eq(vm, cage, r{a}, r{b}){xor});");
    let _ = writeln!(out, "    }} else if (((r{a} & PTAG_MASK) == PTAG_OBJECT) & ((r{b} & PTAG_MASK) == PTAG_OBJECT)) {{ r{dst} = ETAG_BOOL | {diff};");
    let _ = write!(out, "    }} else {{ ");
    ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint32_t _r = ibex_slow_abstract_eq(vm, r{a}, r{b}){xor};"), &format!("r{dst} = ETAG_BOOL | _r;"));
    let _ = writeln!(out, " }}");
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_strict_eq(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    dst: u8,
    a: u8,
    b: u8,
    negate: bool,
    live_after: RegSet,
) {
    let (cmp, same, diff, xor) = if negate { ("!=", "0u", "1u", " ^ 1u") } else { ("==", "1u", "0u", "") };
    if ctx.num_plan.is_num(inst_idx, a) && ctx.num_plan.is_num(inst_idx, b) {
        let _ = writeln!(out, "    r{dst} = ETAG_BOOL | (uint32_t)(u64_to_f64(r{a}) {cmp} u64_to_f64(r{b}));");
        return;
    }
    let _ = writeln!(out, "    if ((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS)) {{");
    let _ = writeln!(out, "        r{dst} = ETAG_BOOL | (uint32_t)(u64_to_f64(r{a}) {cmp} u64_to_f64(r{b}));");
    let _ = writeln!(out, "    }} else if (r{a} == r{b}) {{ r{dst} = ETAG_BOOL | {same};");
    let _ = writeln!(out, "    }} else if (((r{a} & PTAG_MASK) == PTAG_STRING) & ((r{b} & PTAG_MASK) == PTAG_STRING)) {{");
    let _ = writeln!(out, "        r{dst} = ETAG_BOOL | (inline_str_strict_eq(vm, cage, r{a}, r{b}){xor});");
    let _ = writeln!(out, "    }} else if (((r{a} & PTAG_MASK) == PTAG_BIGINT) & ((r{b} & PTAG_MASK) == PTAG_BIGINT)) {{");
    let _ = write!(out, "        ");
    ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint32_t _r = ibex_slow_strict_eq(vm, r{a}, r{b}){xor};"), &format!("r{dst} = ETAG_BOOL | _r;"));
    let _ = writeln!(out, "\n    }} else {{ r{dst} = ETAG_BOOL | {diff}; }}");
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_rel_cmp(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    dst: u8,
    a: u8,
    b: u8,
    op: &str,
    slow: &str,
    swap: bool,
    live_after: RegSet,
) {
    if ctx.num_plan.is_num(inst_idx, a) && ctx.num_plan.is_num(inst_idx, b) {
        let _ = writeln!(out, "    r{dst} = ETAG_BOOL | (uint32_t)(u64_to_f64(r{a}) {op} u64_to_f64(r{b}));");
        return;
    }
    let (s0, s1) = if swap { (b, a) } else { (a, b) };
    let _ = writeln!(out, "    if (__builtin_expect((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS), 1)) {{");
    let _ = writeln!(out, "        r{dst} = ETAG_BOOL | (uint32_t)(u64_to_f64(r{a}) {op} u64_to_f64(r{b}));");
    let _ = write!(out, "    }} else {{ ");
    ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint32_t _r = {slow}(vm, r{s0}, r{s1});"), &format!("r{dst} = ETAG_BOOL | _r;"));
    let _ = writeln!(out, " }}");
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_jcmp(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    a: u8,
    b: u8,
    target: usize,
    op: &str,
    slow: &str,
    live_after: RegSet,
) {
    if ctx.num_plan.is_num(inst_idx, a) && ctx.num_plan.is_num(inst_idx, b) {
        let _ = writeln!(out, "    if (u64_to_f64(r{a}) {op} u64_to_f64(r{b})) {{");
        if target <= pc {
            out.push_str("        ");
            ctx.backedge(out, target);
            out.push('\n');
        }
        let _ = writeln!(out, "        goto L_pc_{target};");
        let _ = writeln!(out, "    }}");
        return;
    }
    let _ = writeln!(out, "    {{ uint32_t _c;");
    let _ = writeln!(out, "      if (__builtin_expect((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS), 1)) _c = (uint32_t)(u64_to_f64(r{a}) {op} u64_to_f64(r{b}));");
    let _ = write!(out, "      else {{ ");
    ctx.slow_assign(out, inst_idx, pc, live_after, &format!("_c = {slow}(vm, r{a}, r{b});"), "");
    let _ = writeln!(out, " }}");
    let _ = writeln!(out, "      if (_c) {{");
    if target <= pc {
        out.push_str("          ");
        ctx.backedge(out, target);
        out.push('\n');
    }
    let _ = writeln!(out, "          goto L_pc_{target};");
    let _ = writeln!(out, "      }} }}");
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_jstrict(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    a: u8,
    b: u8,
    target: usize,
    negate: bool,
    live_after: RegSet,
) {
    if ctx.num_plan.is_num(inst_idx, a) && ctx.num_plan.is_num(inst_idx, b) {
        let cmp = if negate { "!=" } else { "==" };
        let _ = writeln!(out, "    if (u64_to_f64(r{a}) {cmp} u64_to_f64(r{b})) {{");
        if target <= pc {
            out.push_str("        ");
            ctx.backedge(out, target);
            out.push('\n');
        }
        let _ = writeln!(out, "        goto L_pc_{target};");
        let _ = writeln!(out, "    }}");
        return;
    }
    let cond = if negate { "!_eq" } else { "_eq" };
    let _ = writeln!(out, "    {{ uint32_t _eq;");
    let _ = writeln!(out, "      if ((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS)) _eq = (uint32_t)(u64_to_f64(r{a}) == u64_to_f64(r{b}));");
    let _ = writeln!(out, "      else if (r{a} == r{b}) _eq = 1u;");
    let _ = writeln!(out, "      else if (((r{a} & PTAG_MASK) == PTAG_STRING) & ((r{b} & PTAG_MASK) == PTAG_STRING)) _eq = inline_str_strict_eq(vm, cage, r{a}, r{b});");
    let _ = write!(out, "      else if (((r{a} & PTAG_MASK) == PTAG_BIGINT) & ((r{b} & PTAG_MASK) == PTAG_BIGINT)) {{ ");
    ctx.slow_assign(out, inst_idx, pc, live_after, &format!("_eq = ibex_slow_strict_eq(vm, r{a}, r{b});"), "");
    let _ = writeln!(out, " }}");
    let _ = writeln!(out, "      else _eq = 0u;");
    let _ = writeln!(out, "      if ({cond}) {{");
    if target <= pc {
        out.push_str("          ");
        ctx.backedge(out, target);
        out.push('\n');
    }
    let _ = writeln!(out, "          goto L_pc_{target};");
    let _ = writeln!(out, "      }} }}");
}
