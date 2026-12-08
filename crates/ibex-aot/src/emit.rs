//! Complete GNU C11 code emitter for every `.ibc` opcode.
//!
//! Enforces every LLP 0004 & LLP 0005.006 Settled Decision invariant:
//! - Scalar C locals `r0..r{num_regs-1}` with liveness-filtered `fp->regs` spills & reloads at safepoints
//! - `memcpy`-only cage memory accesses (strict-aliasing & UBSan clean)
//! - Finite range checks before every `(int32_t)` cast
//! - Canonical NaN boxing via `f64_to_u64`
//! - Exact deterministic fuel accounting & OSR-to-interpreter `DISPATCH_BUDGET` exit
//! - Single-frame exception dispatch via `ibex_slow_find_handler_in_frame`
//! - Native recursion depth guard (`vm->aot_depth >= IBEX_AOT_MAX_DEPTH` -> `RangeError`)
//!
//! @ref LLP 0004#settled-decisions-post-blind-panel — GNU C11 AOT codegen
//! @ref LLP 0005.006#2-liveness-filtered-safepoint-spills-in-ibex-aot — liveness-filtered safepoint spills

use crate::alloc_opt::{
    ForwardVal, emit_dead_concat_len_fast, emit_fused_arr_init_fast_arm, emit_fused_concat3_fast,
    emit_fused_obj_init_fast_arm, plan_alloc_opts,
};
use crate::analyze::{DecodedOp, FuncAnalysis, RegSet};
use crate::direct_num::emit_direct_num_entry_guard;
use crate::emit_ic::{
    GetByIdCsePlan, emit_array_push, emit_call_builtin, emit_get_by_id, emit_get_by_val,
    emit_get_global_by_id, emit_get_length, emit_new_array, emit_new_array_buf, emit_new_object,
    emit_new_object_buf, emit_put_by_id, emit_put_by_val, emit_put_global_by_id,
    plan_get_by_id_cse,
};
use crate::loop_emit_cfg::emit_cfg_unboxed_loop;
use crate::loop_opt::{canonical_f64_bits, emit_counted_loop};
use crate::math_opt::{MathCallPlan, emit_math_c_expr, plan_math_calls};
use crate::pgo_feedback::{
    PgoFeedback, emit_aot_call_dispatch, emit_pgo_compact_mono_fl_try, emit_pgo_mono_fast_leaf_try,
};
use ibex_bc::ModuleView;
use std::collections::BTreeSet;
use std::fmt::Write;

/// Threshold above which a function keeps virtual registers directly in `fp->regs`
/// (`_fr[k]`) instead of scalar C locals. Keeping the threshold at 48 ensures normal hot
/// kernels stay fully scalar-promoted while giant async/generator state machines avoid
/// safepoint spill bloat and quadratic Clang register-allocator blowups.
const SCALAR_PROMOTE_MAX_REGS: usize = 48;

/// Clear dead `fp->regs[0..nregs]` slots (not in `keep`) to `ETAG_UNDEFINED` for precise GC.
/// @ref LLP 0005.006#2-liveness-filtered-safepoint-spills-in-ibex-aot — dead-slot GC root clearing
pub(crate) fn emit_clear_dead(out: &mut String, regs_var: &str, nregs: usize, keep: RegSet, prefix: &str) {
    if nregs == 0 {
        return;
    }
    let dead = RegSet::all_below(nregs).difference(keep);
    let dead_count = dead.len();
    if dead_count == 0 {
        return;
    }
    if dead_count <= 3 {
        for r in dead.iter() {
            let _ = write!(out, "{regs_var}[{r}] = ETAG_UNDEFINED; ");
        }
    } else if nregs <= 64 {
        let w = keep.words()[0];
        let _ = write!(out, "{prefix}_ool_clear_dead64({regs_var}, {nregs}u, UINT64_C(0x{w:x})); ");
    } else {
        let [w0, w1, w2, w3] = keep.words();
        let _ = write!(out, "{prefix}_ool_clear_dead256({regs_var}, {nregs}u, UINT64_C(0x{w0:x}), UINT64_C(0x{w1:x}), UINT64_C(0x{w2:x}), UINT64_C(0x{w3:x})); ");
    }
}

pub(crate) struct EmitCtx<'a> {
    pub(crate) view: &'a ModuleView<'a>,
    pub(crate) fa: &'a FuncAnalysis,
    pub(crate) prefix: &'a str,
    pub(crate) fast_leaves: &'a [u32],
    pub(crate) dispatch_leaves: &'a [u32],
    pub(crate) compiled_mask: &'a [bool],
    pub(crate) feedback: Option<&'a PgoFeedback>,
    pub(crate) has_dispatch_leaves: bool,
    pub(crate) frame_backed: bool,
    pub(crate) use_ool_helpers: bool,
    pub(crate) compact_ics: bool,
    pub(crate) cse: GetByIdCsePlan,
    pub(crate) math_plan: MathCallPlan,
    pub(crate) direct_fresh_closures: std::collections::BTreeMap<usize, u32>,
}

impl EmitCtx<'_> {
    /// Emit a liveness-filtered spill of `regs` to `fp->regs`, clear dead slots for precise GC,
    /// and publish `vm->fp` / `vm->cur_ip` / `vm->fuel_budget_left` (so any re-entrant JS call
    /// inside a slow path — getters, setters, `valueOf`, Proxy traps — settles exact fuel).
    pub(crate) fn spill(&self, out: &mut String, regs: RegSet, pc: usize) {
        let nregs = self.fa.meta.num_regs as usize;
        if self.frame_backed {
            let keep = regs.union(self.fa.live_in_at_pc(pc));
            if RegSet::all_below(nregs).difference(keep).is_empty() {
                let _ = write!(out, "vm->fp = fp; vm->cur_ip = fm->code + {pc}u; SAVE_BUDGET();");
            } else {
                out.push_str("{ ");
                emit_clear_dead(out, "fp->regs", nregs, keep, self.prefix);
                let _ = write!(out, "vm->fp = fp; vm->cur_ip = fm->code + {pc}u; SAVE_BUDGET(); }}");
            }
        } else if nregs == 0 {
            let _ = write!(out, "vm->fp = fp; vm->cur_ip = fm->code + {pc}u; SAVE_BUDGET();");
        } else {
            out.push_str("{ uint64_t *_sr = fp->regs; ");
            for r in regs.iter() {
                let _ = write!(out, "_sr[{r}] = r{r}; ");
            }
            emit_clear_dead(out, "_sr", nregs, regs, self.prefix);
            let _ = write!(out, "vm->fp = fp; vm->cur_ip = fm->code + {pc}u; SAVE_BUDGET(); }}");
        }
    }

    /// Emit a liveness-filtered reload of `regs` from `fp->regs` (plus `cage` if needed).
    pub(crate) fn reload(&self, out: &mut String, regs: RegSet) {
        if self.frame_backed || regs.is_empty() {
            if self.fa.needs_cage { out.push_str("cage = vm->cage_base;"); }
        } else {
            out.push_str("{ const uint64_t *_rr = fp->regs; ");
            for r in regs.iter() { let _ = write!(out, "r{r} = _rr[{r}]; "); }
            if self.fa.needs_cage { out.push_str("cage = vm->cage_base; "); }
            out.push('}');
        }
    }

    /// Check slow-path status BEFORE reloading so `L_aot_throw` edges carry zero live scalar PHIs,
    /// and invalidate any live Same-Object `GetById` CSE slots (cold slow paths may invoke getters
    /// or moving GC).
    pub(crate) fn check_slow(&self, out: &mut String, inst_idx: usize, pc: usize, regs: RegSet) {
        let _ = write!(out, "{{ RELOAD_BUDGET(); if (__builtin_expect(vm->status != DISPATCH_OK, 0)) {{ if (vm->status == DISPATCH_THROW) {{ AOT_THROW_AT({pc}u); }} SAVE_BUDGET(); return vm->status; }} ");
        self.reload(out, regs);
        let mask = self.cse.active_slots_at[inst_idx];
        if mask != 0 {
            let mut m = mask;
            while m != 0 {
                let s = m.trailing_zeros();
                m &= m - 1;
                let _ = write!(out, " _cse_hdr_{s} = 0u;");
            }
        }
        out.push_str(" }");
    }

    fn to_num(&self, out: &mut String, out_d: &str, reg: u8, inst_idx: usize, pc: usize, live: RegSet) {
        let _ = write!(out, "if (__builtin_expect(r{reg} < FIRST_TAG_BITS, 1)) {{ {out_d} = u64_to_f64(r{reg}); }} else {{ uint64_t _tnv = r{reg}; ");
        self.spill(out, live, pc);
        let _ = write!(out, " {out_d} = ibex_slow_to_number(vm, _tnv); ");
        self.check_slow(out, inst_idx, pc, live);
        out.push_str(" }");
    }

    fn pack_sv(&self, out: &mut String, out_sv: &str, val_reg: u8, inst_idx: usize, pc: usize, live: RegSet) {
        let _ = write!(out, "if (__builtin_expect(!try_pack_sv_fast(vm, cage, r{val_reg}, &({out_sv})), 0)) {{ ");
        self.spill(out, live, pc);
        let _ = write!(out, " {out_sv} = ibex_slow_box_double(vm, u64_to_f64(r{val_reg})); ");
        self.check_slow(out, inst_idx, pc, live);
        out.push_str(" }");
    }

    /// Emit a slow-path call that spills `live`, executes `call_stmt`, checks status & reloads `live`,
    /// and executes `assign_stmt` (e.g. `"r0 = _r;"`).
    pub(crate) fn slow_assign(
        &self,
        out: &mut String,
        inst_idx: usize,
        pc: usize,
        live: RegSet,
        call_stmt: &str,
        assign_stmt: &str,
    ) {
        self.spill(out, live, pc);
        let _ = write!(out, " {call_stmt} ");
        self.check_slow(out, inst_idx, pc, live);
        if !assign_stmt.is_empty() {
            let _ = write!(out, " {assign_stmt}");
        }
    }

    /// Deterministic fuel backedge refill + OSR pause spilling only registers live at `target_pc`.
    /// @ref LLP 0005.004#1-zero-abi-change-vm-hooks-cratesibex-vm — cold cur_ip publication at AOT_BACKEDGE refill
    fn backedge(&self, out: &mut String, target_pc: usize) {
        let live_at_target = self.fa.live_in_at_pc(target_pc);
        let _ = write!(
            out,
            "if (__builtin_expect(budget == 0u || --budget == 0u, 0)) {{ vm->fp = fp; vm->cur_ip = fm->code + {target_pc}u; budget = ibex_slow_budget(vm); if (__builtin_expect(budget == 0u, 0)) {{ "
        );
        self.spill(out, live_at_target, target_pc);
        out.push_str(" vm->paused_regs = fp->regs; vm->paused_ics = fm->ics; vm->fuel_budget_left = 0u; return DISPATCH_BUDGET; } }");
    }
}

/// Two-tier AOT classification (`LLP 0020.001`):
/// - `Tier::Full` (`true`): compute/loop/leaf kernels and tiny hot helpers stay scalar-promoted
///   at `-O3` with inline fast paths (zero regression on LLP 0018/0019 benchmarks).
/// - `Tier::Compact` (`false`): medium/large general JS functions emit frame-backed
///   `__attribute__((minsize))` code calling shared OOL helpers (`2.5x-4x` smaller `.text`).
///
/// @ref LLP 0020.001#2-settled-design-post-5-seat-panel — two-tier Full vs Compact AOT
#[inline]
pub(crate) fn is_full_tier(fa: &FuncAnalysis) -> bool {
    let has_specialized_opt = !fa.cfg_loops.is_empty()
        || !fa.counted_loops.is_empty()
        || fa.direct_num.is_some()
        || fa.is_fast_leaf;
    (has_specialized_opt && fa.meta.code_len <= 1536)
        || (fa.meta.code_len <= 384 && fa.meta.num_regs <= 16 && fa.label_pcs.len() <= 24)
        || (fa.has_loops && fa.meta.code_len <= 512 && fa.meta.num_regs <= 24 && fa.label_pcs.len() <= 24)
}

/// Single source of truth for whether `emit_function` keeps virtual registers in `fp->regs`
/// instead of scalar C locals (also consumed by `alloc_opt` so `forwarded_reads` stays GC- and
/// `emit_clear_dead`-sound).
#[inline]
pub(crate) fn is_frame_backed(fa: &FuncAnalysis) -> bool {
    !is_full_tier(fa)
        || (fa.meta.num_regs as usize) > SCALAR_PROMOTE_MAX_REGS
        || fa.label_pcs.len() > 64
}

#[allow(clippy::too_many_arguments)]
pub fn emit_function(
    out: &mut String,
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
    prefix: &str,
    fast_leaves: &[u32],
    dispatch_leaves: &[u32],
    pure_fast_leaves: &[u32],
    raw_typed_leaves: &[crate::fast_leaf::RawTypedLeafInfo],
    has_dispatch_leaves: bool,
    force_full_tier: bool,
    compiled_mask: &[bool],
    feedback: Option<&PgoFeedback>,
) {
    let fn_id = fa.fn_id;
    let nregs = fa.meta.num_regs as usize;
    let has_handlers = !fa.handlers.is_empty();
    let can_promote_full = force_full_tier
        && nregs <= SCALAR_PROMOTE_MAX_REGS
        && fa.meta.code_len <= 2048
        && fa.label_pcs.len() <= 64;
    let full_tier = is_full_tier(fa) || can_promote_full;
    let is_cold = fn_id == view.header.entry_func && !fa.has_loops && fa.meta.code_len > 512;
    let fn_attr = match (is_cold, full_tier, fa.has_loops) {
        (true, false, _) => "__attribute__((cold, minsize)) ",
        (true, true, _) => "__attribute__((cold)) ",
        (false, false, false) => "__attribute__((minsize)) ",
        _ => "",
    };
    let _ = writeln!(
        out,
        "static {fn_attr}int32_t {prefix}_fn_{fn_id}(VmState *vm, CallFrame *fp, uint64_t *out_ret) {{"
    );

    let frame_backed = if can_promote_full { false } else { is_frame_backed(fa) };
    let use_ool_helpers = frame_backed || fa.meta.code_len > 2048;
    if use_ool_helpers {
        let _ = writeln!(out, "#define unpack_sv {prefix}_ool_unpack_sv");
        let _ = writeln!(out, "#define try_pack_sv_fast {prefix}_ool_try_pack_sv");
        let _ = writeln!(out, "#define inline_truthy {prefix}_ool_truthy");
        let _ = writeln!(out, "#define check_write_barrier {prefix}_ool_wb");
    }
    if frame_backed {
        let _ = writeln!(out, "    uint64_t * const _fr = fp->regs;");
        for r in 0..nregs {
            let _ = writeln!(out, "#define r{r} (_fr[{r}])");
        }
    } else {
        // Declare scalar locals: load entry-live registers from fp->regs and initialize
        // dead-on-entry slots to ETAG_UNDEFINED so no uninitialized local can exist.
        let entry_live = fa.live_in.first().copied().unwrap_or(RegSet::EMPTY);
        if !entry_live.is_empty() {
            let _ = writeln!(out, "    uint64_t *_init_r = fp->regs;");
        }
        for r in 0..nregs {
            if entry_live.contains(r as u8) {
                let _ = writeln!(out, "    uint64_t r{r} = _init_r[{r}];");
            } else {
                let _ = writeln!(out, "    uint64_t r{r} = ETAG_UNDEFINED;");
            }
        }
    }
    if fa.needs_fm {
        let _ = writeln!(out, "    FuncExecMeta *fm = &vm->funcs[{fn_id}u];");
    }
    if fa.needs_ics {
        let _ = writeln!(out, "    Pic4 *ics = fm->ics;");
    }
    if fa.needs_cage {
        let _ = writeln!(out, "    uint8_t *cage = vm->cage_base;");
    }
    if fa.needs_budget {
        let _ = writeln!(out, "    uint32_t budget = vm->fuel_budget_left;");
    }
    if has_handlers {
        let _ = writeln!(out, "    uint32_t throw_pc = 0u;");
    }

    // Function-local SAVE_BUDGET / RELOAD_BUDGET / AOT_THROW_AT macros (spills/reloads are liveness-filtered).
    if fa.needs_budget {
        let _ = writeln!(out, "#define SAVE_BUDGET() do {{ vm->fuel_budget_left = budget; }} while (0)");
        let _ = writeln!(out, "#define RELOAD_BUDGET() do {{ budget = vm->fuel_budget_left; }} while (0)");
        let _ = writeln!(out, "#define BUDGET_PTR() (&budget)");
    } else {
        let _ = writeln!(out, "#define SAVE_BUDGET() do {{}} while (0)");
        let _ = writeln!(out, "#define RELOAD_BUDGET() do {{}} while (0)");
        let _ = writeln!(out, "#define BUDGET_PTR() ((uint32_t *)NULL)");
    }
    if has_handlers {
        let _ = writeln!(out, "#define AOT_THROW_AT(pc_u32) do {{ throw_pc = (pc_u32); goto L_aot_throw; }} while (0)");
    } else {
        let _ = writeln!(out, "#define AOT_THROW_AT(pc_u32) do {{ (void)(pc_u32); SAVE_BUDGET(); return DISPATCH_THROW; }} while (0)");
    }

    let compact_ics = if can_promote_full {
        false
    } else {
        !full_tier
            || fa.label_pcs.len() > 24
            || fa.meta.code_len > 2048
            || (!fa.has_loops && view.header.num_functions > 32)
    };
    let inline_mono_get_id = !compact_ics;
    let cse = plan_get_by_id_cse(fa, compact_ics, inline_mono_get_id, feedback);
    for s in 0..cse.num_slots {
        let _ = writeln!(
            out,
            "    uint8_t *_cse_o_{s} = NULL; uint64_t _cse_hdr_{s} = 0u;"
        );
    }
    let math_plan = plan_math_calls(view, fa);
    for s in 0..math_plan.num_slots {
        let _ = writeln!(out, "    int _math_ok_{s} = 0;");
    }

    let alloc_plan = plan_alloc_opts(view, fa);
    let ctx = EmitCtx {
        view,
        fa,
        prefix,
        fast_leaves,
        dispatch_leaves,
        compiled_mask,
        feedback,
        has_dispatch_leaves,
        frame_backed,
        use_ool_helpers,
        compact_ics,
        cse,
        math_plan,
        direct_fresh_closures: alloc_plan.direct_fresh_closures.clone(),
    };

    if let Some(ref dnp) = fa.direct_num {
        emit_direct_num_entry_guard(out, fa, dnp, prefix);
    }

    let mut inst_idx = 0usize;
    while inst_idx < fa.insts.len() {
        let inst = &fa.insts[inst_idx];
        let pc = inst.pc;
        if fa.label_pcs.contains(&pc) {
            let _ = writeln!(out, "L_pc_{pc}: ;");
        }
        if let Some(cl) = fa.counted_loops.get(&pc) {
            emit_counted_loop(out, view, &fa.insts, cl, fa.live_in[inst_idx], nregs, frame_backed, prefix);
        } else if let Some(cfl) = fa.cfg_loops.get(&pc) {
            let start_len = out.len();
            emit_cfg_unboxed_loop(
                out,
                view,
                fa,
                cfl,
                pure_fast_leaves,
                raw_typed_leaves,
                nregs,
                frame_backed,
                prefix,
            );
            if out[start_len..].contains(&format!("goto L_pc_{pc}_gen;")) {
                let _ = writeln!(out, "L_pc_{pc}_gen: ;");
            }
        }
        if let Some(fused) = alloc_plan.fused_inits.get(&inst_idx) {
            emit_fused_obj_init_fast_arm(out, view, fa, fused);
            for j in fused.start_idx..fused.end_idx {
                let ji = &fa.insts[j];
                emit_inst(out, &ctx, j, ji.pc, ji.len, &ji.op);
            }
            let _ = writeln!(out, "      }} }}");
            inst_idx = fused.end_idx;
            continue;
        }
        if let Some(fused) = alloc_plan.fused_arr_inits.get(&inst_idx) {
            emit_fused_arr_init_fast_arm(out, view, fa, fused);
            for j in fused.start_idx..fused.end_idx {
                let ji = &fa.insts[j];
                emit_inst(out, &ctx, j, ji.pc, ji.len, &ji.op);
            }
            let _ = writeln!(out, "      }} }}");
            inst_idx = fused.end_idx;
            continue;
        }
        if let Some(&dcl) = alloc_plan.dead_concat_lens.get(&inst_idx) {
            emit_dead_concat_len_fast(out, dcl);
            emit_inst(out, &ctx, inst_idx, pc, inst.len, &inst.op);
            let nxt = &fa.insts[inst_idx + 1];
            emit_inst(out, &ctx, inst_idx + 1, nxt.pc, nxt.len, &nxt.op);
            let _ = writeln!(out, "      }} }}");
            inst_idx += 2;
            continue;
        }
        if let Some(&fc3) = alloc_plan.fused_concats.get(&inst_idx) {
            emit_fused_concat3_fast(out, fc3);
            emit_inst(out, &ctx, inst_idx, pc, inst.len, &inst.op);
            let nxt = &fa.insts[inst_idx + 1];
            emit_inst(out, &ctx, inst_idx + 1, nxt.pc, nxt.len, &nxt.op);
            let _ = writeln!(out, "      }} }}");
            inst_idx += 2;
            continue;
        }
        if let Some(&(dst, fv)) = alloc_plan.forwarded_reads.get(&inst_idx) {
            match fv {
                ForwardVal::ConstBits(bits) => {
                    let _ = writeln!(out, "    r{dst} = UINT64_C(0x{bits:016x});");
                }
                ForwardVal::Reg(src) => {
                    let _ = writeln!(out, "    r{dst} = r{src};");
                }
            }
            inst_idx += 1;
            continue;
        }
        emit_inst(out, &ctx, inst_idx, pc, inst.len, &inst.op);
        inst_idx += 1;
    }

    // Shared local exception handler dispatcher (only emitted when function has handlers).
    // All throwing sites have already spilled `exc_out` to `fp->regs`, so `L_aot_throw`
    // reloads each handler's `live_in` from `fp->regs` rather than carrying live scalars
    // across every throwing edge into a giant SSA PHI hub.
    if has_handlers {
        let mut exc_regs = BTreeSet::new();
        let mut handler_pcs = BTreeSet::new();
        for h in &fa.handlers {
            exc_regs.insert(h.exc_reg);
            handler_pcs.insert(h.handler_pc);
        }
        let _ = writeln!(out, "L_aot_throw: {{");
        let _ = writeln!(out, "    uint32_t _exc_reg = 0u;");
        let _ = writeln!(
            out,
            "    uint32_t _hpc = ibex_slow_find_handler_in_frame(vm, {fn_id}u, throw_pc, &_exc_reg);"
        );
        let _ = writeln!(out, "    if (_hpc == UINT32_MAX) {{ SAVE_BUDGET(); return DISPATCH_THROW; }}");
        let _ = writeln!(out, "    uint64_t _exc = vm->exception;");
        let _ = writeln!(out, "    switch (_hpc) {{");
        for hpc in handler_pcs {
            let h_live = fa.live_in_at_pc(hpc as usize);
            let _ = write!(out, "        case {hpc}u: ");
            ctx.reload(out, h_live);
            let _ = writeln!(out, " switch (_exc_reg) {{");
            for &r in &exc_regs {
                let _ = writeln!(out, "            case {r}u: r{r} = _exc; break;");
            }
            let _ = writeln!(out, "            default: break;");
            let _ = writeln!(out, "        }}");
            ctx.backedge(out, hpc as usize);
            let _ = writeln!(out, " goto L_pc_{hpc};");
        }
        let _ = writeln!(out, "        default: SAVE_BUDGET(); return DISPATCH_THROW;");
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out, "}}");
    }

    let _ = writeln!(out, "#undef SAVE_BUDGET");
    let _ = writeln!(out, "#undef RELOAD_BUDGET");
    let _ = writeln!(out, "#undef BUDGET_PTR");
    let _ = writeln!(out, "#undef AOT_THROW_AT");
    if use_ool_helpers {
        let _ = writeln!(out, "#undef unpack_sv");
        let _ = writeln!(out, "#undef try_pack_sv_fast");
        let _ = writeln!(out, "#undef inline_truthy");
        let _ = writeln!(out, "#undef check_write_barrier");
    }
    if frame_backed {
        for r in 0..nregs {
            let _ = writeln!(out, "#undef r{r}");
        }
    }
    let _ = writeln!(out, "}}\n");
}

fn emit_inst(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    len: usize,
    op: &DecodedOp,
) {
    let live_in = ctx.fa.live_in[inst_idx];
    let live_after = ctx.fa.live_after[inst_idx];
    match *op {
        DecodedOp::Ret(reg) => {
            let _ = writeln!(out, "    SAVE_BUDGET(); *out_ret = r{reg}; return DISPATCH_OK;");
        }
        DecodedOp::RetUndef => {
            let _ = writeln!(out, "    SAVE_BUDGET(); *out_ret = ETAG_UNDEFINED; return DISPATCH_OK;");
        }
        DecodedOp::Mov { dst, src } => {
            let _ = writeln!(out, "    r{dst} = r{src};");
        }
        DecodedOp::LoadUndef(dst) => {
            let _ = writeln!(out, "    r{dst} = ETAG_UNDEFINED;");
        }
        DecodedOp::LoadNull(dst) => {
            let _ = writeln!(out, "    r{dst} = ETAG_NULL;");
        }
        DecodedOp::LoadTrue(dst) => {
            let _ = writeln!(out, "    r{dst} = ETAG_TRUE;");
        }
        DecodedOp::LoadFalse(dst) => {
            let _ = writeln!(out, "    r{dst} = ETAG_FALSE;");
        }
        DecodedOp::LoadZero(dst) => {
            let _ = writeln!(out, "    r{dst} = UINT64_C(0);");
        }
        DecodedOp::LoadI8 { dst, imm } => {
            let bits = (imm as f64).to_bits();
            let _ = writeln!(out, "    r{dst} = UINT64_C(0x{bits:016x});");
        }
        DecodedOp::LoadI32 { dst, imm } => {
            let bits = (imm as f64).to_bits();
            let _ = writeln!(out, "    r{dst} = UINT64_C(0x{bits:016x});");
        }
        DecodedOp::LoadConstF64 { dst, idx } => {
            let bits = canonical_f64_bits(ctx.view.const_f64(idx).unwrap_or(f64::NAN));
            let _ = writeln!(out, "    r{dst} = UINT64_C(0x{bits:016x});");
        }
        DecodedOp::LoadStr { dst, sid } => {
            let _ = writeln!(out, "    {{ uint32_t _sp = vm->mod_strings[{sid}u];");
            let _ = writeln!(out, "      if (__builtin_expect(_sp != 0u, 1)) {{ r{dst} = PTAG_STRING | (uint64_t)_sp; }}");
            let _ = write!(out, "      else {{ ");
            ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint64_t _r = ibex_slow_load_str(vm, {sid}u);"), &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }} }}");
        }
        DecodedOp::LoadGlobal(dst) => {
            let _ = writeln!(out, "    r{dst} = PTAG_OBJECT | (uint64_t)vm->global_obj;");
        }
        DecodedOp::LoadThis(dst) => {
            let _ = writeln!(out, "    r{dst} = fp->this_val;");
        }
        DecodedOp::LoadArgCount(dst) => {
            let _ = writeln!(out, "    r{dst} = f64_to_u64((double)fp->argc);");
        }

        DecodedOp::Add { dst, a, b } => {
            let _ = writeln!(out, "    if (__builtin_expect((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS), 1)) {{");
            let _ = writeln!(out, "        r{dst} = f64_to_u64(u64_to_f64(r{a}) + u64_to_f64(r{b}));");
            let _ = writeln!(out, "    }} else {{");
            let _ = writeln!(out, "        uint64_t _cat = ETAG_UNDEFINED;");
            let _ = write!(out, "        if (__builtin_expect(ibex_rt_str_concat_fast(vm, cage, r{a}, r{b}, &_cat), 1)) {{ r{dst} = _cat; }} else {{ ");
            ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint64_t _r = ibex_slow_add(vm, r{a}, r{b});"), &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }}");
            let _ = writeln!(out, "    }}");
        }
        DecodedOp::AddN { dst, a, b } => {
            emit_num_binop(out, ctx, inst_idx, pc, dst, a, b, 0, "_da + _db", live_after);
        }
        DecodedOp::Sub { dst, a, b } | DecodedOp::SubN { dst, a, b } => {
            emit_num_binop(out, ctx, inst_idx, pc, dst, a, b, 1, "_da - _db", live_after);
        }
        DecodedOp::Mul { dst, a, b } | DecodedOp::MulN { dst, a, b } => {
            emit_num_binop(out, ctx, inst_idx, pc, dst, a, b, 2, "_da * _db", live_after);
        }
        DecodedOp::Div { dst, a, b } | DecodedOp::DivN { dst, a, b } => {
            emit_num_binop(out, ctx, inst_idx, pc, dst, a, b, 3, "_da / _db", live_after);
        }
        DecodedOp::Mod { dst, a, b } => {
            emit_num_binop(out, ctx, inst_idx, pc, dst, a, b, 4, "fmod(_da, _db)", live_after);
        }
        DecodedOp::Neg { dst, src } => {
            let _ = write!(out, "    if (__builtin_expect(r{src} < FIRST_TAG_BITS, 1)) {{ r{dst} = f64_to_u64(-u64_to_f64(r{src})); }} else {{ uint64_t _ua = r{src}; ");
            ctx.slow_assign(out, inst_idx, pc, live_after, "uint64_t _r = ibex_slow_num_unop(vm, 0u, _ua);", &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }}");
        }
        DecodedOp::BitAnd { dst, a, b } => {
            emit_num_binop(out, ctx, inst_idx, pc, dst, a, b, 5, "(double)(js_to_i32(_da) & js_to_i32(_db))", live_after);
        }
        DecodedOp::BitOr { dst, a, b } => {
            emit_num_binop(out, ctx, inst_idx, pc, dst, a, b, 6, "(double)(js_to_i32(_da) | js_to_i32(_db))", live_after);
        }
        DecodedOp::BitXor { dst, a, b } => {
            emit_num_binop(out, ctx, inst_idx, pc, dst, a, b, 7, "(double)(js_to_i32(_da) ^ js_to_i32(_db))", live_after);
        }
        DecodedOp::BitNot { dst, src } => {
            let _ = write!(out, "    if (__builtin_expect(r{src} < FIRST_TAG_BITS, 1)) {{ r{dst} = f64_to_u64((double)(~js_to_i32(u64_to_f64(r{src})))); }} else {{ uint64_t _ua = r{src}; ");
            ctx.slow_assign(out, inst_idx, pc, live_after, "uint64_t _r = ibex_slow_num_unop(vm, 1u, _ua);", &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }}");
        }
        DecodedOp::Shl { dst, a, b } => {
            emit_num_binop(out, ctx, inst_idx, pc, dst, a, b, 8, "(double)(int32_t)((uint32_t)js_to_i32(_da) << ((uint32_t)js_to_i32(_db) & 31u))", live_after);
        }
        DecodedOp::Shr { dst, a, b } => {
            emit_num_binop(out, ctx, inst_idx, pc, dst, a, b, 9, "(double)(js_to_i32(_da) >> ((uint32_t)js_to_i32(_db) & 31u))", live_after);
        }
        DecodedOp::UShr { dst, a, b } => {
            emit_num_binop(out, ctx, inst_idx, pc, dst, a, b, 10, "(double)(((uint32_t)js_to_i32(_da)) >> ((uint32_t)js_to_i32(_db) & 31u))", live_after);
        }
        DecodedOp::Not { dst, src } => {
            let _ = writeln!(out, "    r{dst} = inline_truthy(vm, cage, r{src}) ? ETAG_FALSE : ETAG_TRUE;");
        }
        DecodedOp::TypeOf { dst, src } => {
            let _ = writeln!(out, "    r{dst} = inline_typeof_val(vm, cage, r{src});");
        }
        DecodedOp::AddI8N { dst, src, imm } => {
            let _ = write!(out, "    {{ double _da; ");
            ctx.to_num(out, "_da", src, inst_idx, pc, live_after);
            let _ = writeln!(out, " r{dst} = f64_to_u64(_da + (double)({imm})); }}");
        }
        DecodedOp::BitAndI8N { dst, src, imm } => {
            let _ = write!(out, "    {{ double _da; ");
            ctx.to_num(out, "_da", src, inst_idx, pc, live_after);
            let _ = writeln!(out, " r{dst} = f64_to_u64((double)(js_to_i32(_da) & (int32_t)({imm}))); }}");
        }

        DecodedOp::Eq { dst, a, b } => emit_abs_eq(out, ctx, inst_idx, pc, dst, a, b, false, live_after),
        DecodedOp::Neq { dst, a, b } => emit_abs_eq(out, ctx, inst_idx, pc, dst, a, b, true, live_after),
        DecodedOp::StrictEq { dst, a, b } => emit_strict_eq(out, ctx, inst_idx, pc, dst, a, b, false, live_after),
        DecodedOp::StrictNeq { dst, a, b } => emit_strict_eq(out, ctx, inst_idx, pc, dst, a, b, true, live_after),
        DecodedOp::Lt { dst, a, b } => emit_rel_cmp(out, ctx, inst_idx, pc, dst, a, b, "<", "ibex_slow_lt", false, live_after),
        DecodedOp::Le { dst, a, b } => emit_rel_cmp(out, ctx, inst_idx, pc, dst, a, b, "<=", "ibex_slow_le", false, live_after),
        DecodedOp::Gt { dst, a, b } => emit_rel_cmp(out, ctx, inst_idx, pc, dst, a, b, ">", "ibex_slow_lt", true, live_after),
        DecodedOp::Ge { dst, a, b } => emit_rel_cmp(out, ctx, inst_idx, pc, dst, a, b, ">=", "ibex_slow_le", true, live_after),

        DecodedOp::Jmp { target } | DecodedOp::Jmp32 { target } => {
            if target <= pc {
                out.push_str("    ");
                ctx.backedge(out, target);
                out.push('\n');
            }
            let _ = writeln!(out, "    goto L_pc_{target};");
        }
        DecodedOp::JTrue { cond, target } => {
            let _ = writeln!(out, "    if (inline_truthy(vm, cage, r{cond})) {{");
            if target <= pc {
                out.push_str("        ");
                ctx.backedge(out, target);
                out.push('\n');
            }
            let _ = writeln!(out, "        goto L_pc_{target};");
            let _ = writeln!(out, "    }}");
        }
        DecodedOp::JFalse { cond, target } => {
            let _ = writeln!(out, "    if (!inline_truthy(vm, cage, r{cond})) {{");
            if target <= pc {
                out.push_str("        ");
                ctx.backedge(out, target);
                out.push('\n');
            }
            let _ = writeln!(out, "        goto L_pc_{target};");
            let _ = writeln!(out, "    }}");
        }
        DecodedOp::JLess { a, b, target } | DecodedOp::JLessN { a, b, target } => {
            emit_jcmp(out, ctx, inst_idx, pc, a, b, target, "<", "ibex_slow_lt", live_after);
        }
        DecodedOp::JLeN { a, b, target } => {
            emit_jcmp(out, ctx, inst_idx, pc, a, b, target, "<=", "ibex_slow_le", live_after);
        }
        DecodedOp::JStrictEq { a, b, target } => emit_jstrict(out, ctx, inst_idx, pc, a, b, target, false, live_after),
        DecodedOp::JStrictNeq { a, b, target } => emit_jstrict(out, ctx, inst_idx, pc, a, b, target, true, live_after),
        DecodedOp::IncAndJLessN { ra, rb, target } => {
            let _ = writeln!(out, "    {{ double _da, _db;");
            let _ = writeln!(out, "      if (__builtin_expect((r{ra} < FIRST_TAG_BITS) & (r{rb} < FIRST_TAG_BITS), 1)) {{ _da = u64_to_f64(r{ra}) + 1.0; _db = u64_to_f64(r{rb}); }}");
            let _ = write!(out, "      else {{ ");
            ctx.to_num(out, "_da", ra, inst_idx, pc, live_in);
            out.push(' ');
            ctx.to_num(out, "_db", rb, inst_idx, pc, live_in);
            let _ = writeln!(out, " _da += 1.0; }}");
            let _ = writeln!(out, "      r{ra} = f64_to_u64(_da);");
            let _ = write!(out, "      if (__builtin_expect(_da < _db, 1)) {{ ");
            ctx.backedge(out, target);
            let _ = writeln!(out, " goto L_pc_{target}; }} }}");
        }

        DecodedOp::NewObject { dst, cap } => emit_new_object(out, ctx, inst_idx, pc, dst, cap, live_after),
        DecodedOp::NewObjectWithBuffer { dst, tid } => emit_new_object_buf(out, ctx, inst_idx, pc, dst, tid, live_after),
        DecodedOp::GetById { dst, obj, atom, ic } => {
            if let Some(mg) = ctx.math_plan.by_get.get(&inst_idx) {
                let s = mg.slot;
                let or = mg.obj_reg;
                let _ = writeln!(
                    out,
                    "    _math_ok_{s} = ((vm->vm_fast_flags & VM_FLAG_MATH_PRISTINE_LOCKED) != 0u) & (r{or} == (PTAG_OBJECT | (uint64_t)vm->math_obj));"
                );
                if mg.elide_get {
                    let _ = writeln!(out, "    if (__builtin_expect(!_math_ok_{s}, 0)) {{");
                    emit_get_by_id(out, ctx, inst_idx, pc, len, dst, obj, atom, ic, live_after);
                    let _ = writeln!(out, "    }} else {{ r{dst} = ETAG_UNDEFINED; }}");
                } else {
                    emit_get_by_id(out, ctx, inst_idx, pc, len, dst, obj, atom, ic, live_after);
                }
            } else {
                emit_get_by_id(out, ctx, inst_idx, pc, len, dst, obj, atom, ic, live_after);
            }
        }
        DecodedOp::PutById { obj, val, atom, ic } => emit_put_by_id(out, ctx, inst_idx, pc, obj, val, atom, ic, live_after),
        DecodedOp::DefineOwnById { obj, val, atom, ic } => {
            let _ = write!(out, "    if (__builtin_expect(!ibex_rt_define_own_by_id(vm, cage, r{obj}, r{val}, &ics[{ic}u]), 0)) {{ ");
            ctx.slow_assign(out, inst_idx, pc, live_after, &format!("(void)ibex_slow_define_own_by_id(vm, r{obj}, r{val}, {atom}u, &ics[{ic}u]);"), "");
            let _ = writeln!(out, " }}");
        }
        DecodedOp::GetGlobalById { dst, atom, ic } => emit_get_global_by_id(out, ctx, inst_idx, pc, dst, atom, ic, live_after),
        DecodedOp::PutGlobalById { val, atom, ic } => emit_put_global_by_id(out, ctx, inst_idx, pc, val, atom, ic, live_after),
        DecodedOp::GetByVal { dst, obj, key } => emit_get_by_val(out, ctx, inst_idx, pc, dst, obj, key, live_after),
        DecodedOp::PutByVal { obj, key, val } => emit_put_by_val(out, ctx, inst_idx, pc, obj, key, val, live_after),
        DecodedOp::NewArray { dst, cap } => emit_new_array(out, ctx, inst_idx, pc, dst, cap, live_after),
        DecodedOp::NewArrayWithBuffer { dst, tid } => emit_new_array_buf(out, ctx, inst_idx, pc, dst, tid, live_after),
        DecodedOp::ArrayPush { arr, val } => emit_array_push(out, ctx, inst_idx, pc, arr, val, live_after),
        DecodedOp::GetLength { dst, obj } => emit_get_length(out, ctx, inst_idx, pc, dst, obj, live_after),
        DecodedOp::PutOwnBySlot { obj, slot, val } => {
            let _ = writeln!(out, "    {{ int _done = 0;");
            let _ = writeln!(out, "      if (__builtin_expect((r{obj} & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
            let _ = writeln!(out, "          uint32_t _off = (uint32_t)r{obj}; uint8_t *_o = cage + _off; uint32_t _m; memcpy(&_m, _o, 4);");
            let _ = writeln!(out, "          uint32_t _sv;");
            let _ = writeln!(out, "          if (__builtin_expect((_m & (0xffu | FLAG_FROZEN | FLAG_IMMUTABLE_PROTO)) == CELL_OBJECT && {slot}u < (_m >> 16) && try_pack_sv_fast(vm, cage, r{val}, &_sv), 1)) {{");
            let _ = writeln!(out, "              memcpy(_o + 16 + (size_t){slot}u * 4u, &_sv, 4);");
            let _ = writeln!(out, "              check_write_barrier(vm, cage, _off, _sv); _done = 1;");
            let _ = writeln!(out, "          }}");
            let _ = writeln!(out, "      }}");
            let _ = write!(out, "      if (__builtin_expect(!_done, 0)) {{ ");
            ctx.slow_assign(out, inst_idx, pc, live_after, &format!("(void)ibex_slow_put_own_slot(vm, r{obj}, {slot}u, r{val});"), "");
            let _ = writeln!(out, " }} }}");
        }
        DecodedOp::NewObjectWithProto { dst, proto, cap } => {
            let _ = write!(out, "    {{ ");
            ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint64_t _r = ibex_slow_new_object_proto(vm, r{proto}, {cap}u);"), &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }}");
        }
        DecodedOp::DeleteById { dst, obj, atom } => {
            let _ = write!(out, "    {{ ");
            ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint32_t _r = ibex_slow_delete_by_id(vm, r{obj}, {atom}u);"), &format!("r{dst} = ETAG_BOOL | _r;"));
            let _ = writeln!(out, " }}");
        }
        DecodedOp::DeleteByVal { dst, obj, key } => {
            let _ = write!(out, "    {{ ");
            ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint32_t _r = ibex_slow_delete_by_val(vm, r{obj}, r{key});"), &format!("r{dst} = ETAG_BOOL | _r;"));
            let _ = writeln!(out, " }}");
        }

        DecodedOp::NewClosure { dst, fn_id, nuv } => {
            let sz = (24 + (nuv as u32) * 4 + 7) & !7;
            let _ = writeln!(out, "    if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + {sz}u <= vm->nursery_end, 1)) {{");
            let _ = writeln!(out, "        uint32_t _off = vm->nursery_ptr; vm->nursery_ptr = _off + {sz}u;");
            let _ = writeln!(out, "        uint8_t *_p = cage + _off;");
            let _ = writeln!(out, "        uint64_t _w0 = (uint64_t)(CELL_CLOSURE | ({nuv}u << 16)) | ((uint64_t){fn_id}u << 32), _w1 = (uint64_t)vm->function_proto, _w2 = ((uint64_t)vm->cur_module_id) << 32;");
            let _ = writeln!(out, "        memcpy(_p, &_w0, 8); memcpy(_p + 8, &_w1, 8); memcpy(_p + 16, &_w2, 8);");
            if nuv > 0 {
                let _ = writeln!(out, "        uint32_t _u = SV_UNDEFINED;");
                let _ = writeln!(out, "        for (uint32_t _i = 0; _i < {nuv}u; _i++) memcpy(_p + 24 + (size_t)_i * 4u, &_u, 4);");
            }
            let _ = writeln!(out, "        r{dst} = PTAG_OBJECT | (uint64_t)_off;");
            let _ = write!(out, "    }} else {{ ");
            ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint64_t _r = ibex_slow_new_closure(vm, {fn_id}u, {nuv}u);"), &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }}");
        }
        DecodedOp::SetClosureUpval { cl, idx, val } => {
            let _ = write!(out, "    {{ uint32_t _sv; ");
            ctx.pack_sv(out, "_sv", val, inst_idx, pc, live_in);
            if ctx.use_ool_helpers {
                let _ = writeln!(out, " {}_ool_set_cl_upval(vm, cage, r{cl}, {idx}u, _sv); }}", ctx.prefix);
            } else {
                let _ = writeln!(out, " uint32_t _off = (uint32_t)r{cl}; memcpy(cage + _off + 24 + (size_t){idx}u * 4u, &_sv, 4); check_write_barrier(vm, cage, _off, _sv); }}");
            }
        }
        DecodedOp::GetUpval { dst, idx } => {
            if ctx.use_ool_helpers {
                let _ = writeln!(out, "    r{dst} = {}_ool_get_upval(cage, fp, {idx}u);", ctx.prefix);
            } else {
                let _ = writeln!(out, "    {{ uint32_t _sv; memcpy(&_sv, cage + (uint32_t)fp->closure + 24 + (size_t){idx}u * 4u, 4); r{dst} = unpack_sv(cage, _sv); }}");
            }
        }
        DecodedOp::NewCell { dst, src } => {
            // Reserve 32 bytes up-front so try_pack_sv_fast (at most 16B BoxedDouble) + 16B UpvalCell never triggers GC!
            let _ = writeln!(out, "    if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + 32u <= vm->nursery_end, 1)) {{");
            let _ = writeln!(out, "        uint32_t _sv = SV_UNDEFINED; (void)try_pack_sv_fast(vm, cage, r{src}, &_sv);");
            let _ = writeln!(out, "        uint32_t _off = vm->nursery_ptr; vm->nursery_ptr = _off + 16u;");
            let _ = writeln!(out, "        uint8_t *_p = cage + _off; uint64_t _w0 = (uint64_t)CELL_UPVAL_CELL, _w1 = (uint64_t)_sv;");
            let _ = writeln!(out, "        memcpy(_p, &_w0, 8); memcpy(_p + 8, &_w1, 8);");
            let _ = writeln!(out, "        r{dst} = PTAG_CELL | (uint64_t)_off;");
            let _ = write!(out, "    }} else {{ ");
            ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint64_t _r = ibex_slow_new_cell(vm, r{src});"), &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }}");
        }
        DecodedOp::LoadCell { dst, cell } => {
            let _ = writeln!(
                out,
                "    if (__builtin_expect((r{cell} & PTAG_MASK) != PTAG_CELL || (uint32_t)r{cell} == 0u, 0)) {{ vm->fp = fp; SAVE_BUDGET(); vm->status = DISPATCH_VERIFY_ERR; return DISPATCH_VERIFY_ERR; }}"
            );
            if ctx.use_ool_helpers {
                let _ = writeln!(out, "    r{dst} = {}_ool_load_cell(cage, r{cell});", ctx.prefix);
            } else {
                let _ = writeln!(out, "    {{ uint32_t _sv; memcpy(&_sv, cage + (uint32_t)r{cell} + 8, 4); r{dst} = unpack_sv(cage, _sv); }}");
            }
        }
        DecodedOp::StoreCell { cell, val } => {
            let _ = writeln!(
                out,
                "    if (__builtin_expect((r{cell} & PTAG_MASK) != PTAG_CELL || (uint32_t)r{cell} == 0u, 0)) {{ vm->fp = fp; SAVE_BUDGET(); vm->status = DISPATCH_VERIFY_ERR; return DISPATCH_VERIFY_ERR; }}"
            );
            let _ = write!(out, "    {{ uint32_t _sv; ");
            ctx.pack_sv(out, "_sv", val, inst_idx, pc, live_in);
            if ctx.use_ool_helpers {
                let _ = writeln!(out, " {}_ool_store_cell(vm, cage, r{cell}, _sv); }}", ctx.prefix);
            } else {
                let _ = writeln!(out, " uint32_t _off = (uint32_t)r{cell}; memcpy(cage + _off + 8, &_sv, 4); check_write_barrier(vm, cage, _off, _sv); }}");
            }
        }
        DecodedOp::Call { dst, base, argc } => {
            if let Some(mc) = ctx.math_plan.by_call.get(&inst_idx) {
                let s = mc.slot;
                let a0 = base + 2;
                let (cond, expr) = if mc.op.arity() == 2 {
                    let a1 = base + 3;
                    (
                        format!("_math_ok_{s} && (r{a0} < FIRST_TAG_BITS) & (r{a1} < FIRST_TAG_BITS)"),
                        emit_math_c_expr(mc.op, &format!("u64_to_f64(r{a0})"), Some(&format!("u64_to_f64(r{a1})"))),
                    )
                } else {
                    (
                        format!("_math_ok_{s} && (r{a0} < FIRST_TAG_BITS)"),
                        emit_math_c_expr(mc.op, &format!("u64_to_f64(r{a0})"), None),
                    )
                };
                let _ = writeln!(out, "    if (__builtin_expect({cond}, 1)) {{ r{dst} = f64_to_u64({expr}); }} else {{");
                if mc.elide_get {
                    // Cold fallback (e.g. Math.abs("123")): materialize pristine Math.<m> into r{base}.
                    let _ = write!(out, "        if (_math_ok_{s}) {{ ");
                    ctx.slow_assign(
                        out,
                        inst_idx,
                        pc,
                        live_in,
                        &format!("uint64_t _mf = ibex_slow_get_by_id(vm, PTAG_OBJECT | (uint64_t)vm->math_obj, {}u, &ics[{}u]);", mc.atom, mc.ic),
                        &format!("r{base} = _mf;"),
                    );
                    let _ = writeln!(out, " }}");
                }
                emit_call(out, ctx, inst_idx, pc, len, dst, base, argc, live_in, live_after);
                let _ = writeln!(out, "    }}");
            } else {
                emit_call(out, ctx, inst_idx, pc, len, dst, base, argc, live_in, live_after);
            }
        }
        DecodedOp::Construct { dst, base, argc } => {
            let prefix = ctx.prefix;
            let post_pc = pc + len;
            let _ = writeln!(out, "    {{ uint64_t _cv = r{base}, _cret = ETAG_UNDEFINED;");
            if argc > 0 && argc <= 8 {
                let vals: Vec<String> = (0..argc).map(|i| format!("r{}", (base as usize) + 2 + (i as usize))).collect();
                let _ = writeln!(out, "      uint64_t _ca[{argc}] = {{ {} }};", vals.join(", "));
                let _ = write!(out, "      ");
                ctx.spill(out, live_after, pc);
                let _ = writeln!(out, "\n      int32_t _cst = {prefix}_compact_construct(vm, fp, fm, {pc}u, {post_pc}u, _cv, _ca, {argc}u, {dst}u, &_cret);");
            } else if argc == 0 {
                let _ = write!(out, "      ");
                ctx.spill(out, live_after, pc);
                let _ = writeln!(out, "\n      int32_t _cst = {prefix}_compact_construct(vm, fp, fm, {pc}u, {post_pc}u, _cv, NULL, 0u, {dst}u, &_cret);");
            } else {
                let _ = write!(out, "      ");
                ctx.spill(out, live_in, pc);
                let _ = writeln!(out, "\n      int32_t _cst = {prefix}_compact_construct(vm, fp, fm, {pc}u, {post_pc}u, _cv, &fp->regs[{base}u + 2u], {argc}u, {dst}u, &_cret);");
            }
            let _ = writeln!(out, "      if (__builtin_expect(_cst == DISPATCH_BUDGET, 0)) return DISPATCH_BUDGET;");
            let _ = writeln!(out, "      RELOAD_BUDGET(); if (__builtin_expect(_cst != DISPATCH_OK, 0)) {{ if (_cst == DISPATCH_THROW) {{ AOT_THROW_AT({pc}u); }} SAVE_BUDGET(); return _cst; }}");
            let _ = write!(out, "      ");
            ctx.reload(out, live_after);
            let _ = writeln!(out, " r{dst} = _cret; }}");
        }
        DecodedOp::CallBuiltin { dst, bid, base, argc } => {
            emit_call_builtin(out, ctx, inst_idx, pc, dst, bid, base, argc, live_in, live_after);
        }
        DecodedOp::NewClosure1 { dst, fn_id, uv } => {
            let _ = writeln!(out, "    {{ uint32_t _sv;");
            let _ = writeln!(out, "      if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + 32u <= vm->nursery_end && pack_sv_noalloc(r{uv}, &_sv), 1)) {{");
            let _ = writeln!(out, "          uint32_t _off = vm->nursery_ptr; vm->nursery_ptr = _off + 32u; uint8_t *_p = cage + _off;");
            let _ = writeln!(out, "          uint64_t _w0 = (uint64_t)(CELL_CLOSURE | (1u << 16)) | ((uint64_t){fn_id}u << 32), _w1 = (uint64_t)vm->function_proto, _w2 = ((uint64_t)vm->cur_module_id) << 32, _w3 = (uint64_t)_sv;");
            let _ = writeln!(out, "          memcpy(_p, &_w0, 8); memcpy(_p + 8, &_w1, 8); memcpy(_p + 16, &_w2, 8); memcpy(_p + 24, &_w3, 8);");
            let _ = writeln!(out, "          r{dst} = PTAG_OBJECT | (uint64_t)_off;");
            let _ = write!(out, "      }} else {{ ");
            ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint64_t _r = ibex_slow_new_closure1(vm, {fn_id}u, r{uv});"), &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }} }}");
        }
        DecodedOp::Call0 { dst, callee } => {
            emit_direct_call(out, ctx, inst_idx, pc, len, dst, &format!("r{callee}"), "ETAG_UNDEFINED", &[], live_in, live_after);
        }
        DecodedOp::Call1 { dst, callee, a0 } => {
            emit_direct_call(out, ctx, inst_idx, pc, len, dst, &format!("r{callee}"), "ETAG_UNDEFINED", &[a0], live_in, live_after);
        }
        DecodedOp::Call2 { dst, callee, a0, a1 } => {
            emit_direct_call(out, ctx, inst_idx, pc, len, dst, &format!("r{callee}"), "ETAG_UNDEFINED", &[a0, a1], live_in, live_after);
        }
        DecodedOp::Call3 { dst, callee, a0, a1, a2 } => {
            emit_direct_call(out, ctx, inst_idx, pc, len, dst, &format!("r{callee}"), "ETAG_UNDEFINED", &[a0, a1, a2], live_in, live_after);
        }
        DecodedOp::CallProp0 { dst, obj, atom, ic } => {
            let prefix = ctx.prefix;
            let _ = writeln!(out, "    {{ uint64_t _cp_ov = r{obj}, _cp_cv = ETAG_UNDEFINED;");
            let _ = writeln!(out, "      if (__builtin_expect(!inline_pic_get_obj(vm, cage, _cp_ov, &ics[{ic}u], &_cp_cv) && {prefix}_compact_get_by_id(vm, cage, _cp_ov, {atom}u, &ics[{ic}u], &_cp_cv) != 1, 0)) {{");
            let _ = write!(out, "          ");
            ctx.spill(out, live_in, pc);
            let _ = writeln!(out, " uint64_t _ot = _cp_ov;");
            let _ = writeln!(out, "          _cp_cv = ibex_slow_get_prop_for_call(vm, &_ot, {atom}u, &ics[{ic}u]); _cp_ov = _ot;");
            let _ = write!(out, "          ");
            ctx.check_slow(out, inst_idx, pc, live_in);
            out.push('\n');
            let _ = writeln!(out, "      }}");
            emit_direct_call(out, ctx, inst_idx, pc, len, dst, "_cp_cv", "_cp_ov", &[], live_in, live_after);
            let _ = writeln!(out, "    }}");
        }

        DecodedOp::NewRestArray { dst, start } => {
            // Do NOT clear dead slots in fp->regs before ibex_slow_new_rest_array:
            // incoming arguments in fp->regs[start..fp->argc] are live for NewRestArray
            // even when not bound to named parameter registers.
            let _ = write!(out, "    {{ ");
            if !ctx.frame_backed {
                for r in live_after.iter() {
                    let _ = write!(out, "fp->regs[{r}] = r{r}; ");
                }
            }
            let _ = write!(
                out,
                "vm->fp = fp; vm->cur_ip = fm->code + {pc}u; SAVE_BUDGET(); uint64_t _r = ibex_slow_new_rest_array(vm, {start}u); "
            );
            ctx.check_slow(out, inst_idx, pc, live_after);
            let _ = writeln!(out, " r{dst} = _r; }}");
        }

        DecodedOp::Throw(reg) => {
            if !ctx.fa.handlers.is_empty() && !live_after.is_empty() {
                let _ = write!(out, "    {{ ");
                ctx.spill(out, live_after, pc);
                let _ = writeln!(out, " vm->exception = r{reg}; vm->status = DISPATCH_THROW; AOT_THROW_AT({pc}u); }}");
            } else {
                let _ = writeln!(out, "    vm->exception = r{reg}; vm->status = DISPATCH_THROW; AOT_THROW_AT({pc}u);");
            }
        }
        DecodedOp::InstanceOf { dst, lhs, rhs } => {
            let _ = write!(out, "    {{ uint32_t _ir = 0u; if (__builtin_expect(!ibex_rt_instanceof_fast(vm, cage, r{lhs}, r{rhs}, &_ir), 0)) {{ ");
            ctx.slow_assign(out, inst_idx, pc, live_after, &format!("_ir = ibex_slow_instanceof(vm, r{lhs}, r{rhs});"), "");
            let _ = writeln!(out, " }} r{dst} = ETAG_BOOL | _ir; }}");
        }
        DecodedOp::In { dst, key, obj } => {
            let _ = write!(out, "    {{ ");
            ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint32_t _r = ibex_slow_in(vm, r{key}, r{obj});"), &format!("r{dst} = ETAG_BOOL | _r;"));
            let _ = writeln!(out, " }}");
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_num_binop(out: &mut String, ctx: &EmitCtx<'_>, inst_idx: usize, pc: usize, dst: u8, a: u8, b: u8, op_id: u32, fast_expr: &str, live_after: RegSet) {
    let _ = writeln!(out, "    if (__builtin_expect((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS), 1)) {{");
    let _ = writeln!(out, "        double _da = u64_to_f64(r{a}), _db = u64_to_f64(r{b}); r{dst} = f64_to_u64({fast_expr});");
    let _ = write!(out, "    }} else {{ uint64_t _ua = r{a}, _ub = r{b}; ");
    ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint64_t _r = ibex_slow_num_binop(vm, {op_id}u, _ua, _ub);"), &format!("r{dst} = _r;"));
    let _ = writeln!(out, " }}");
}

#[allow(clippy::too_many_arguments)]
fn emit_abs_eq(out: &mut String, ctx: &EmitCtx<'_>, inst_idx: usize, pc: usize, dst: u8, a: u8, b: u8, negate: bool, live_after: RegSet) {
    let cmp = if negate { "!=" } else { "==" };
    let xor = if negate { " ^ 1u" } else { "" };
    let _ = writeln!(out, "    if (__builtin_expect((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS), 1)) {{");
    let _ = writeln!(out, "        r{dst} = ETAG_BOOL | (uint32_t)(u64_to_f64(r{a}) {cmp} u64_to_f64(r{b}));");
    let _ = write!(out, "    }} else {{ ");
    ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint32_t _r = ibex_slow_abstract_eq(vm, r{a}, r{b}){xor};"), &format!("r{dst} = ETAG_BOOL | _r;"));
    let _ = writeln!(out, " }}");
}

#[allow(clippy::too_many_arguments)]
fn emit_strict_eq(out: &mut String, ctx: &EmitCtx<'_>, inst_idx: usize, pc: usize, dst: u8, a: u8, b: u8, negate: bool, live_after: RegSet) {
    let (cmp, same, diff, xor) = if negate { ("!=", "0u", "1u", " ^ 1u") } else { ("==", "1u", "0u", "") };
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
fn emit_rel_cmp(out: &mut String, ctx: &EmitCtx<'_>, inst_idx: usize, pc: usize, dst: u8, a: u8, b: u8, op: &str, slow: &str, swap: bool, live_after: RegSet) {
    let (s0, s1) = if swap { (b, a) } else { (a, b) };
    let _ = writeln!(out, "    if (__builtin_expect((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS), 1)) {{");
    let _ = writeln!(out, "        r{dst} = ETAG_BOOL | (uint32_t)(u64_to_f64(r{a}) {op} u64_to_f64(r{b}));");
    let _ = write!(out, "    }} else {{ ");
    ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint32_t _r = {slow}(vm, r{s0}, r{s1});"), &format!("r{dst} = ETAG_BOOL | _r;"));
    let _ = writeln!(out, " }}");
}

#[allow(clippy::too_many_arguments)]
fn emit_jcmp(out: &mut String, ctx: &EmitCtx<'_>, inst_idx: usize, pc: usize, a: u8, b: u8, target: usize, op: &str, slow: &str, live_after: RegSet) {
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
fn emit_jstrict(out: &mut String, ctx: &EmitCtx<'_>, inst_idx: usize, pc: usize, a: u8, b: u8, target: usize, negate: bool, live_after: RegSet) {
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

#[allow(clippy::too_many_arguments)]
fn emit_call(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    len: usize,
    dst: u8,
    base: u8,
    argc: u8,
    live_in: RegSet,
    live_after: RegSet,
) {
    let prefix = ctx.prefix;
    let fast_leaves = ctx.fast_leaves;
    let post_pc = pc + len;
    let this_r = base + 1;
    if ctx.compact_ics {
        let _ = writeln!(out, "    {{ uint64_t _cv = r{base}, _tv = r{this_r}, _cret = ETAG_UNDEFINED;");
        let mono_fl = ctx.feedback.and_then(|fb| fb.mono_callee(ctx.fa.fn_id, pc, len)).filter(|tid| argc <= 4 && ctx.dispatch_leaves.contains(tid));
        if let Some(tid) = mono_fl {
            let a0 = if argc >= 1 { format!("r{}", base + 2) } else { "ETAG_UNDEFINED".to_owned() };
            let a1 = if argc >= 2 { format!("r{}", base + 3) } else { "ETAG_UNDEFINED".to_owned() };
            let a2 = if argc >= 3 { format!("r{}", base + 4) } else { "ETAG_UNDEFINED".to_owned() };
            let a3 = if argc >= 4 { format!("r{}", base + 5) } else { "ETAG_UNDEFINED".to_owned() };
            emit_pgo_compact_mono_fl_try(out, prefix, tid, &a0, &a1, &a2, &a3);
        }
        let arg_ptr = if argc == 0 {
            let _ = write!(out, "      ");
            ctx.spill(out, live_after, pc);
            "NULL"
        } else if argc <= 3 {
            let vals: Vec<String> = (0..argc).map(|i| format!("r{}", (base as usize) + 2 + (i as usize))).collect();
            let _ = writeln!(out, "      uint64_t _ca[{argc}] = {{ {} }};", vals.join(", "));
            let _ = write!(out, "      ");
            ctx.spill(out, live_after, pc);
            "_ca"
        } else {
            let _ = write!(out, "      ");
            ctx.spill(out, live_in, pc);
            ""
        };
        let ptr_expr = if arg_ptr.is_empty() { format!("&fp->regs[{base}u + 2u]") } else { arg_ptr.to_owned() };
        let _ = writeln!(out, "\n      int32_t _cst = {prefix}_compact_call(vm, fp, fm, {pc}u, {post_pc}u, _cv, _tv, {ptr_expr}, {argc}u, {dst}u, &_cret);");
        let _ = writeln!(out, "      if (__builtin_expect(_cst == DISPATCH_BUDGET, 0)) return DISPATCH_BUDGET;");
        let _ = writeln!(out, "      RELOAD_BUDGET(); if (__builtin_expect(_cst != DISPATCH_OK, 0)) {{ if (_cst == DISPATCH_THROW) {{ AOT_THROW_AT({pc}u); }} SAVE_BUDGET(); return _cst; }}");
        let _ = write!(out, "      ");
        ctx.reload(out, live_after);
        if mono_fl.is_some() { let _ = writeln!(out, " }}"); }
        let _ = writeln!(out, " r{dst} = _cret; }}");
        return;
    }
    let _ = writeln!(out, "    {{ int _called = 0; uint64_t _cv = r{base};");
    let _ = writeln!(out, "      if (__builtin_expect((_cv & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
    let _ = writeln!(out, "          uint8_t *_cl = cage + (uint32_t)_cv; uint64_t _cw0; memcpy(&_cw0, _cl, 8);");
    let _ = writeln!(out, "          if (__builtin_expect(((uint32_t)_cw0 & 0xffu) == CELL_CLOSURE, 1)) {{");
    let _ = writeln!(out, "              uint32_t _cl_mod; memcpy(&_cl_mod, _cl + 20, 4);");
    let _ = writeln!(out, "              if (__builtin_expect(_cl_mod == vm->cur_module_id, 1)) {{");
    let _ = writeln!(out, "              uint32_t _cfid = (uint32_t)(_cw0 >> 32);");
    let mono_target = ctx.feedback.and_then(|fb| fb.mono_callee(ctx.fa.fn_id, pc, len));
    let mono_fl = mono_target.filter(|tid| argc <= 4 && ctx.dispatch_leaves.contains(tid));
    let mono_aot = mono_target.filter(|&tid| ctx.compiled_mask.get(tid as usize).copied().unwrap_or(false));
    let use_inline_fl = mono_fl.is_none() && !fast_leaves.is_empty() && fast_leaves.len() <= crate::fast_leaf::MAX_INLINE_FAST_LEAVES && argc <= 4;
    let use_dispatch_fl = mono_fl.is_none() && !use_inline_fl && ctx.has_dispatch_leaves && argc <= 4;
    if mono_fl.is_some() || use_inline_fl || use_dispatch_fl {
        let a0 = if argc >= 1 { format!("r{}", base + 2) } else { "ETAG_UNDEFINED".to_owned() };
        let a1 = if argc >= 2 { format!("r{}", base + 3) } else { "ETAG_UNDEFINED".to_owned() };
        let a2 = if argc >= 3 { format!("r{}", base + 4) } else { "ETAG_UNDEFINED".to_owned() };
        let a3 = if argc >= 4 { format!("r{}", base + 5) } else { "ETAG_UNDEFINED".to_owned() };
        if let Some(tid) = mono_fl {
            emit_pgo_mono_fast_leaf_try(out, prefix, tid, &format!("r{this_r}"), &a0, &a1, &a2, &a3, dst);
        } else {
            let _ = writeln!(out, "              if (__builtin_expect((budget > 1u) & (vm->aot_depth < IBEX_AOT_MAX_DEPTH) & (fp + 1 < vm->frames_end) & ((size_t)(vm->reg_stack_end - (fp->regs + fp->num_regs)) >= 24u), 1)) {{");
            let _ = writeln!(out, "                  uint64_t _fl_ret = ETAG_UNDEFINED;");
            if use_inline_fl {
                let _ = writeln!(out, "                  switch (_cfid) {{");
                for &lid in fast_leaves {
                    let _ = writeln!(
                        out,
                        "                      case {lid}u: {{ FuncExecMeta *_lfm = &vm->funcs[{lid}u]; if (__builtin_expect(_lfm->aot_fn == {prefix}_fn_{lid} && {prefix}_fast_leaf_{lid}(vm, cage, (uint32_t)_cv, _lfm->ics, r{this_r}, {a0}, {a1}, {a2}, {a3}, &_fl_ret), 1)) {{ --budget; r{dst} = _fl_ret; _called = 1; }} }} break;"
                    );
                }
                let _ = writeln!(out, "                      default: break;");
                let _ = writeln!(out, "                  }}");
            } else {
                let _ = writeln!(out, "                  if ({prefix}_dispatch_fast_leaf(vm, cage, _cfid, (uint32_t)_cv, r{this_r}, {a0}, {a1}, {a2}, {a3}, &_fl_ret)) {{ --budget; r{dst} = _fl_ret; _called = 1; }}");
            }
            let _ = writeln!(out, "              }}");
        }
        let _ = writeln!(out, "              if (__builtin_expect(!_called, 0)) {{");
    }
    let _ = writeln!(out, "              FuncExecMeta *_cfm = &vm->funcs[_cfid];");
    let _ = writeln!(out, "              if (__builtin_expect((_cfm->flags & FUNC_FLAG_CLASS_CTOR) == 0u, 1)) {{");
    let _ = writeln!(out, "              if (__builtin_expect(_cfm->code == NULL, 0)) {{");
    let _ = writeln!(out, "                  vm->fp = fp; vm->cur_ip = fm->code + {pc}u;");
    let _ = writeln!(out, "                  const uint8_t *_vc = ibex_slow_verify_fn(vm, _cfid);");
    let _ = writeln!(out, "                  if (!_vc) {{ SAVE_BUDGET(); return vm->status; }}");
    let _ = writeln!(out, "                  _cfm = &vm->funcs[_cfid];");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "              CallFrame *_nxt = fp + 1; uint64_t *_nr = fp->regs + fp->num_regs; uint16_t _nregs = _cfm->num_regs;");
    let _ = writeln!(out, "              uint16_t _fregs = {argc}u > (uint32_t)_nregs ? (uint16_t){argc}u : _nregs;");
    let _ = writeln!(out, "              if (__builtin_expect(_nxt >= vm->frames_end || (size_t)(vm->reg_stack_end - _nr) < (size_t)_fregs || vm->aot_depth >= IBEX_AOT_MAX_DEPTH, 0)) {{");
    let _ = write!(out, "                  ");
    ctx.spill(out, live_after, pc);
    let _ = writeln!(out, " SAVE_BUDGET(); (void)ibex_slow_stack_overflow(vm); AOT_THROW_AT({pc}u);");
    let _ = writeln!(out, "              }}");
    let _ = write!(out, "              ");
    // For argc <= 3 we pass args from C scalars directly, so only live_after needs spilling;
    // for argc > 3 we read fp->regs[base + 2 + i], so spill live_in and clear dead args after copy.
    ctx.spill(out, if argc <= 3 { live_after } else { live_in }, pc);
    out.push('\n');
    if argc <= 3 {
        for i in 0..argc {
            let arg_r = base + 2 + i;
            let _ = writeln!(out, "              _nr[{i}u] = r{arg_r};");
        }
        let _ = writeln!(out, "              for (uint32_t _i = {argc}u; _i < _nregs; _i++) _nr[_i] = ETAG_UNDEFINED;");
    } else {
        let _ = writeln!(out, "              for (uint32_t _i = 0; _i < {argc}u; _i++) _nr[_i] = fp->regs[{base}u + 2u + _i];");
        let _ = writeln!(out, "              for (uint32_t _i = {argc}u; _i < _nregs; _i++) _nr[_i] = ETAG_UNDEFINED;");
    }
    let _ = writeln!(out, "              _nxt->saved_ip = fm->code + {post_pc}u; _nxt->saved_regs = fp->regs; _nxt->saved_ics = fm->ics;");
    let _ = writeln!(out, "              _nxt->regs = _nr; _nxt->closure = _cv; _nxt->this_val = r{this_r};");
    if (ctx.frame_backed || argc > 3) && live_in != live_after {
        let _ = write!(out, "              ");
        emit_clear_dead(out, "fp->regs", ctx.fa.meta.num_regs as usize, live_after, ctx.prefix);
        out.push('\n');
    }
    let _ = writeln!(out, "              uint64_t _fmeta = (uint64_t)_cfid | ((uint64_t)_fregs << 32) | ((uint64_t){dst}u << 48);");
    let _ = writeln!(out, "              memcpy(&_nxt->fn_id, &_fmeta, 8); _nxt->argc = {argc}u; _nxt->mod_id = vm->cur_module_id;");
    let _ = writeln!(out, "              if (__builtin_expect(--budget == 0u, 0)) {{");
    let _ = writeln!(out, "                  vm->fp = _nxt; vm->cur_ip = _cfm->code;");
    let _ = writeln!(out, "                  budget = ibex_slow_budget(vm);");
    let _ = writeln!(out, "                  if (__builtin_expect(budget == 0u, 0)) {{");
    let _ = writeln!(out, "                      vm->paused_regs = _nr; vm->paused_ics = _cfm->ics; vm->fuel_budget_left = 0u; return DISPATCH_BUDGET;");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "              vm->fp = _nxt; vm->fuel_budget_left = budget;");
              let _ = writeln!(out, "              uint64_t _cret = ETAG_UNDEFINED; int32_t _cst;");
    emit_aot_call_dispatch(out, prefix, mono_aot);
    let _ = writeln!(out, "              if (__builtin_expect(_cst == DISPATCH_BUDGET, 0)) return DISPATCH_BUDGET;");
    let _ = writeln!(out, "              budget = vm->fuel_budget_left; vm->fp = fp;");
    let _ = writeln!(out, "              if (__builtin_expect(_cst != DISPATCH_OK, 0)) {{ if (_cst == DISPATCH_THROW) {{ AOT_THROW_AT({pc}u); }} SAVE_BUDGET(); return _cst; }}");
    let _ = write!(out, "              ");
    ctx.reload(out, live_after);
    out.push('\n');
    let _ = writeln!(out, "              r{dst} = _cret; _called = 1;");
    let _ = writeln!(out, "              }}");
    if mono_fl.is_some() || use_inline_fl || use_dispatch_fl {
        let _ = writeln!(out, "              }}");
    }
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }} else if (((uint32_t)_cw0 & 0xffu) == CELL_NATIVE_FN) {{");
    let _ = writeln!(out, "              uint32_t _nbid = (uint32_t)(_cw0 >> 32);");
    let _ = writeln!(out, "              if (__builtin_expect((_nbid == 131u || _nbid == 132u) && (r{this_r} & PTAG_MASK) == PTAG_OBJECT, 0)) {{");
    let _ = write!(out, "                  ");
    ctx.spill(out, live_in, pc);
    let _ = writeln!(out, " SAVE_BUDGET(); uint64_t _cret = ETAG_UNDEFINED;");
    let _ = writeln!(out, "                  int32_t _fst = ibex_aot_try_fn_call_fast(vm, fp, fm->code + {post_pc}u, fm->ics, {dst}u, fp->regs[{this_r}u], &fp->regs[{base}u + 2u], {argc}u, _nbid == 132u, &_cret);");
    let _ = writeln!(out, "                  if (_fst >= 0) {{ if (__builtin_expect(_fst == DISPATCH_BUDGET, 0)) return DISPATCH_BUDGET; budget = vm->fuel_budget_left; if (__builtin_expect(_fst != DISPATCH_OK, 0)) {{ if (_fst == DISPATCH_THROW) {{ AOT_THROW_AT({pc}u); }} SAVE_BUDGET(); return _fst; }} ");
    ctx.reload(out, live_after);
    let _ = writeln!(out, " r{dst} = _cret; _called = 1; }}");
    if argc <= 3 {
        let _ = writeln!(out, "              }} else {{");
        let _ = writeln!(out, "                  uint64_t _nret = ETAG_UNDEFINED;");
        if argc == 0 {
            let _ = writeln!(out, "                  if (ibex_try_call_native_fast(vm, cage, _nbid, r{this_r}, NULL, 0u, BUDGET_PTR(), &_nret)) {{ r{dst} = _nret; _called = 1; }}");
        } else {
            let nvals: Vec<String> = (0..argc).map(|i| format!("r{}", (base as usize) + 2 + (i as usize))).collect();
            let _ = writeln!(out, "                  uint64_t _na[{argc}] = {{ {} }};", nvals.join(", "));
            let _ = writeln!(out, "                  if (ibex_try_call_native_fast(vm, cage, _nbid, r{this_r}, _na, {argc}u, BUDGET_PTR(), &_nret)) {{ r{dst} = _nret; _called = 1; }}");
        }
    }
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }}");
    let _ = writeln!(out, "      if (__builtin_expect(!_called, 0)) {{");
    let _ = write!(out, "          ");
    ctx.spill(out, live_in, pc);
    let _ = writeln!(out, " SAVE_BUDGET();");
    let _ = writeln!(out, "          uint64_t _cret = ibex_slow_call_native(vm, _cv, fp->regs[{this_r}u], &fp->regs[{base}u + 2u], {argc}u);");
    let _ = write!(out, "          budget = vm->fuel_budget_left; ");
    ctx.check_slow(out, inst_idx, pc, live_after);
    let _ = writeln!(out, " r{dst} = _cret;");
    let _ = writeln!(out, "      }} }}");
}

#[allow(clippy::too_many_arguments)]
fn emit_direct_call(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    len: usize,
    dst: u8,
    callee_expr: &str,
    this_expr: &str,
    args: &[u8],
    live_in: RegSet,
    live_after: RegSet,
) {
    let prefix = ctx.prefix;
    let fast_leaves = ctx.fast_leaves;
    let post_pc = pc + len;
    let argc = args.len();
    if ctx.compact_ics && argc <= 3 {
        let _ = writeln!(out, "    {{ uint64_t _cv = {callee_expr}, _tv = {this_expr}, _cret = ETAG_UNDEFINED;");
        let mono_fl = ctx.feedback.and_then(|fb| fb.mono_callee(ctx.fa.fn_id, pc, len)).filter(|tid| ctx.dispatch_leaves.contains(tid));
        if let Some(tid) = mono_fl {
            let a0 = args.first().map(|r| format!("r{r}")).unwrap_or_else(|| "ETAG_UNDEFINED".to_owned());
            let a1 = args.get(1).map(|r| format!("r{r}")).unwrap_or_else(|| "ETAG_UNDEFINED".to_owned());
            let a2 = args.get(2).map(|r| format!("r{r}")).unwrap_or_else(|| "ETAG_UNDEFINED".to_owned());
            emit_pgo_compact_mono_fl_try(out, prefix, tid, &a0, &a1, &a2, "ETAG_UNDEFINED");
        }
        if argc > 0 {
            let vals: Vec<String> = args.iter().map(|r| format!("r{r}")).collect();
            let _ = writeln!(out, "      uint64_t _ca[{argc}] = {{ {} }};", vals.join(", "));
        }
        let _ = write!(out, "      ");
        ctx.spill(out, live_after, pc);
        let arg_ptr = if argc == 0 { "NULL" } else { "_ca" };
        let _ = writeln!(out, "\n      int32_t _cst = {prefix}_compact_call(vm, fp, fm, {pc}u, {post_pc}u, _cv, _tv, {arg_ptr}, {argc}u, {dst}u, &_cret);");
        let _ = writeln!(out, "      if (__builtin_expect(_cst == DISPATCH_BUDGET, 0)) return DISPATCH_BUDGET;");
        let _ = writeln!(out, "      RELOAD_BUDGET(); if (__builtin_expect(_cst != DISPATCH_OK, 0)) {{ if (_cst == DISPATCH_THROW) {{ AOT_THROW_AT({pc}u); }} SAVE_BUDGET(); return _cst; }}");
        let _ = write!(out, "      ");
        ctx.reload(out, live_after);
        if mono_fl.is_some() { let _ = writeln!(out, " }}"); }
        let _ = writeln!(out, " r{dst} = _cret; }}");
        return;
    }
    let _ = writeln!(out, "    {{ int _called = 0; uint64_t _cv = {callee_expr}, _tv = {this_expr};");
    if let Some(&fl_id) = ctx.direct_fresh_closures.get(&inst_idx)
        && fast_leaves.contains(&fl_id)
    {
        let a0 = args.first().map(|r| format!("r{r}")).unwrap_or_else(|| "ETAG_UNDEFINED".to_owned());
        let a1 = args.get(1).map(|r| format!("r{r}")).unwrap_or_else(|| "ETAG_UNDEFINED".to_owned());
        let a2 = args.get(2).map(|r| format!("r{r}")).unwrap_or_else(|| "ETAG_UNDEFINED".to_owned());
        let a3 = args.get(3).map(|r| format!("r{r}")).unwrap_or_else(|| "ETAG_UNDEFINED".to_owned());
        let _ = writeln!(out, "      if (__builtin_expect((budget > 1u) & (vm->aot_depth < IBEX_AOT_MAX_DEPTH) & (fp + 1 < vm->frames_end) & ((size_t)(vm->reg_stack_end - (fp->regs + fp->num_regs)) >= 24u), 1)) {{");
        let _ = writeln!(out, "          uint64_t _fl_ret = ETAG_UNDEFINED; FuncExecMeta *_lfm = &vm->funcs[{fl_id}u];");
        let _ = writeln!(out, "          if (__builtin_expect(_lfm->aot_fn == {prefix}_fn_{fl_id} && {prefix}_fast_leaf_{fl_id}(vm, cage, (uint32_t)_cv, _lfm->ics, _tv, {a0}, {a1}, {a2}, {a3}, &_fl_ret), 1)) {{ --budget; r{dst} = _fl_ret; _called = 1; }}");
        let _ = writeln!(out, "      }}");
        let _ = writeln!(out, "      if (__builtin_expect(!_called, 0)) {{");
    }
    let _ = writeln!(out, "      if (__builtin_expect((_cv & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
    let _ = writeln!(out, "          uint8_t *_cl = cage + (uint32_t)_cv; uint64_t _cw0; memcpy(&_cw0, _cl, 8);");
    let _ = writeln!(out, "          if (__builtin_expect(((uint32_t)_cw0 & 0xffu) == CELL_CLOSURE, 1)) {{");
    let _ = writeln!(out, "              uint32_t _cl_mod; memcpy(&_cl_mod, _cl + 20, 4);");
    let _ = writeln!(out, "              if (__builtin_expect(_cl_mod == vm->cur_module_id, 1)) {{");
    let _ = writeln!(out, "              uint32_t _cfid = (uint32_t)(_cw0 >> 32);");
    let mono_target = ctx.feedback.and_then(|fb| fb.mono_callee(ctx.fa.fn_id, pc, len));
    let mono_fl = mono_target.filter(|tid| args.len() <= 4 && ctx.dispatch_leaves.contains(tid));
    let mono_aot = mono_target.filter(|&tid| ctx.compiled_mask.get(tid as usize).copied().unwrap_or(false));
    let use_inline_fl = mono_fl.is_none() && !fast_leaves.is_empty() && fast_leaves.len() <= crate::fast_leaf::MAX_INLINE_FAST_LEAVES;
    let use_dispatch_fl = mono_fl.is_none() && !use_inline_fl && ctx.has_dispatch_leaves;
    if mono_fl.is_some() || use_inline_fl || use_dispatch_fl {
        let a0 = args.first().map(|r| format!("r{r}")).unwrap_or_else(|| "ETAG_UNDEFINED".to_owned());
        let a1 = args.get(1).map(|r| format!("r{r}")).unwrap_or_else(|| "ETAG_UNDEFINED".to_owned());
        let a2 = args.get(2).map(|r| format!("r{r}")).unwrap_or_else(|| "ETAG_UNDEFINED".to_owned());
        let a3 = args.get(3).map(|r| format!("r{r}")).unwrap_or_else(|| "ETAG_UNDEFINED".to_owned());
        if let Some(tid) = mono_fl {
            emit_pgo_mono_fast_leaf_try(out, prefix, tid, "_tv", &a0, &a1, &a2, &a3, dst);
        } else {
            let _ = writeln!(out, "              if (__builtin_expect((budget > 1u) & (vm->aot_depth < IBEX_AOT_MAX_DEPTH) & (fp + 1 < vm->frames_end) & ((size_t)(vm->reg_stack_end - (fp->regs + fp->num_regs)) >= 24u), 1)) {{");
            let _ = writeln!(out, "                  uint64_t _fl_ret = ETAG_UNDEFINED;");
            if use_inline_fl {
                let _ = writeln!(out, "                  switch (_cfid) {{");
                for &lid in fast_leaves {
                    let _ = writeln!(
                        out,
                        "                      case {lid}u: {{ FuncExecMeta *_lfm = &vm->funcs[{lid}u]; if (__builtin_expect(_lfm->aot_fn == {prefix}_fn_{lid} && {prefix}_fast_leaf_{lid}(vm, cage, (uint32_t)_cv, _lfm->ics, _tv, {a0}, {a1}, {a2}, {a3}, &_fl_ret), 1)) {{ --budget; r{dst} = _fl_ret; _called = 1; }} }} break;"
                    );
                }
                let _ = writeln!(out, "                      default: break;");
                let _ = writeln!(out, "                  }}");
            } else {
                let _ = writeln!(out, "                  if ({prefix}_dispatch_fast_leaf(vm, cage, _cfid, (uint32_t)_cv, _tv, {a0}, {a1}, {a2}, {a3}, &_fl_ret)) {{ --budget; r{dst} = _fl_ret; _called = 1; }}");
            }
            let _ = writeln!(out, "              }}");
        }
        let _ = writeln!(out, "              if (__builtin_expect(!_called, 0)) {{");
    }
    let _ = writeln!(out, "              FuncExecMeta *_cfm = &vm->funcs[_cfid];");
    let _ = writeln!(out, "              if (__builtin_expect((_cfm->flags & FUNC_FLAG_CLASS_CTOR) == 0u, 1)) {{");
    let _ = writeln!(out, "              if (__builtin_expect(_cfm->code == NULL, 0)) {{");
    let _ = writeln!(out, "                  vm->fp = fp; vm->cur_ip = fm->code + {pc}u;");
    let _ = writeln!(out, "                  const uint8_t *_vc = ibex_slow_verify_fn(vm, _cfid);");
    let _ = writeln!(out, "                  if (!_vc) {{ SAVE_BUDGET(); return vm->status; }}");
    let _ = writeln!(out, "                  _cfm = &vm->funcs[_cfid];");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "              CallFrame *_nxt = fp + 1; uint64_t *_nr = fp->regs + fp->num_regs; uint16_t _nregs = _cfm->num_regs;");
    let _ = writeln!(out, "              uint16_t _fregs = {argc}u > (uint32_t)_nregs ? (uint16_t){argc}u : _nregs;");
    let _ = writeln!(out, "              if (__builtin_expect(_nxt >= vm->frames_end || (size_t)(vm->reg_stack_end - _nr) < (size_t)_fregs || vm->aot_depth >= IBEX_AOT_MAX_DEPTH, 0)) {{");
    let _ = write!(out, "                  ");
    ctx.spill(out, live_after, pc);
    let _ = writeln!(out, " SAVE_BUDGET(); (void)ibex_slow_stack_overflow(vm); AOT_THROW_AT({pc}u);");
    let _ = writeln!(out, "              }}");
    let _ = write!(out, "              ");
    ctx.spill(out, live_after, pc);
    out.push('\n');
    for (i, &ar) in args.iter().enumerate() {
        let _ = writeln!(out, "              _nr[{i}u] = r{ar};");
    }
    let _ = writeln!(out, "              for (uint32_t _i = {argc}u; _i < _nregs; _i++) _nr[_i] = ETAG_UNDEFINED;");
    let _ = writeln!(out, "              _nxt->saved_ip = fm->code + {post_pc}u; _nxt->saved_regs = fp->regs; _nxt->saved_ics = fm->ics;");
    let _ = writeln!(out, "              _nxt->regs = _nr; _nxt->closure = _cv; _nxt->this_val = _tv;");
    if ctx.frame_backed && live_in != live_after {
        let _ = write!(out, "              ");
        emit_clear_dead(out, "fp->regs", ctx.fa.meta.num_regs as usize, live_after, ctx.prefix);
        out.push('\n');
    }
    let _ = writeln!(out, "              uint64_t _fmeta = (uint64_t)_cfid | ((uint64_t)_fregs << 32) | ((uint64_t){dst}u << 48);");
    let _ = writeln!(out, "              memcpy(&_nxt->fn_id, &_fmeta, 8); _nxt->argc = {argc}u; _nxt->mod_id = vm->cur_module_id;");
    let _ = writeln!(out, "              if (__builtin_expect(--budget == 0u, 0)) {{");
    let _ = writeln!(out, "                  vm->fp = _nxt; vm->cur_ip = _cfm->code;");
    let _ = writeln!(out, "                  budget = ibex_slow_budget(vm);");
    let _ = writeln!(out, "                  if (__builtin_expect(budget == 0u, 0)) {{");
    let _ = writeln!(out, "                      vm->paused_regs = _nr; vm->paused_ics = _cfm->ics; vm->fuel_budget_left = 0u; return DISPATCH_BUDGET;");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "              vm->fp = _nxt; vm->fuel_budget_left = budget;");
              let _ = writeln!(out, "              uint64_t _cret = ETAG_UNDEFINED; int32_t _cst;");
    emit_aot_call_dispatch(out, prefix, mono_aot);
    let _ = writeln!(out, "              if (__builtin_expect(_cst == DISPATCH_BUDGET, 0)) return DISPATCH_BUDGET;");
    let _ = writeln!(out, "              budget = vm->fuel_budget_left; vm->fp = fp;");
    let _ = writeln!(out, "              if (__builtin_expect(_cst != DISPATCH_OK, 0)) {{ if (_cst == DISPATCH_THROW) {{ AOT_THROW_AT({pc}u); }} SAVE_BUDGET(); return _cst; }}");
    let _ = write!(out, "              ");
    ctx.reload(out, live_after);
    out.push('\n');
    let _ = writeln!(out, "              r{dst} = _cret; _called = 1;");
    let _ = writeln!(out, "              }}");
    if mono_fl.is_some() || use_inline_fl || use_dispatch_fl {
        let _ = writeln!(out, "              }}");
    }
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }} else if (((uint32_t)_cw0 & 0xffu) == CELL_NATIVE_FN) {{");
    let _ = writeln!(out, "              uint32_t _nbid = (uint32_t)(_cw0 >> 32);");
    let _ = writeln!(out, "              if (__builtin_expect((_nbid == 131u || _nbid == 132u) && (_tv & PTAG_MASK) == PTAG_OBJECT, 0)) {{");
    let _ = write!(out, "                  ");
    ctx.spill(out, live_in, pc);
    let _ = writeln!(out, " SAVE_BUDGET(); uint64_t _cret = ETAG_UNDEFINED;");
    if argc == 0 {
        let _ = writeln!(out, "                  int32_t _fst = ibex_aot_try_fn_call_fast(vm, fp, fm->code + {post_pc}u, fm->ics, {dst}u, _tv, NULL, 0u, _nbid == 132u, &_cret);");
    } else {
        let vals: Vec<String> = args.iter().map(|r| format!("fp->regs[{r}]")).collect();
        let _ = writeln!(out, "                  uint64_t _fa[{argc}] = {{ {} }};", vals.join(", "));
        let _ = writeln!(out, "                  int32_t _fst = ibex_aot_try_fn_call_fast(vm, fp, fm->code + {post_pc}u, fm->ics, {dst}u, _tv, _fa, {argc}u, _nbid == 132u, &_cret);");
    }
    let _ = writeln!(out, "                  if (_fst >= 0) {{ if (__builtin_expect(_fst == DISPATCH_BUDGET, 0)) return DISPATCH_BUDGET; budget = vm->fuel_budget_left; if (__builtin_expect(_fst != DISPATCH_OK, 0)) {{ if (_fst == DISPATCH_THROW) {{ AOT_THROW_AT({pc}u); }} SAVE_BUDGET(); return _fst; }} ");
    ctx.reload(out, live_after);
    let _ = writeln!(out, " r{dst} = _cret; _called = 1; }}");
    if argc <= 3 {
        let _ = writeln!(out, "              }} else {{");
        let _ = writeln!(out, "                  uint64_t _nret = ETAG_UNDEFINED;");
        if argc == 0 {
            let _ = writeln!(out, "                  if (ibex_try_call_native_fast(vm, cage, _nbid, _tv, NULL, 0u, BUDGET_PTR(), &_nret)) {{ r{dst} = _nret; _called = 1; }}");
        } else {
            let nvals: Vec<String> = args.iter().map(|r| format!("r{r}")).collect();
            let _ = writeln!(out, "                  uint64_t _na[{argc}] = {{ {} }};", nvals.join(", "));
            let _ = writeln!(out, "                  if (ibex_try_call_native_fast(vm, cage, _nbid, _tv, _na, {argc}u, BUDGET_PTR(), &_nret)) {{ r{dst} = _nret; _called = 1; }}");
        }
    }
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }}");
    if let Some(&fl_id) = ctx.direct_fresh_closures.get(&inst_idx)
        && fast_leaves.contains(&fl_id)
    {
        let _ = writeln!(out, "      }}");
    }
    let _ = writeln!(out, "      if (__builtin_expect(!_called, 0)) {{");
    let _ = write!(out, "          ");
    ctx.spill(out, live_in, pc);
    let _ = writeln!(out, " SAVE_BUDGET();");
    if argc == 0 {
        let _ = writeln!(out, "          uint64_t _cret = ibex_slow_call_native(vm, _cv, _tv, NULL, 0u);");
    } else {
        let vals: Vec<String> = args.iter().map(|r| format!("r{r}")).collect();
        let _ = writeln!(out, "          uint64_t _ab[{argc}] = {{ {} }};", vals.join(", "));
        let _ = writeln!(out, "          uint64_t _cret = ibex_slow_call_native(vm, _cv, _tv, _ab, {argc}u);");
    }
    let _ = write!(out, "          budget = vm->fuel_budget_left; ");
    ctx.check_slow(out, inst_idx, pc, live_after);
    let _ = writeln!(out, " r{dst} = _cret;");
    let _ = writeln!(out, "      }} }}");
}
