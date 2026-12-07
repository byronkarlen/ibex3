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

use crate::analyze::{DecodedOp, FuncAnalysis, RegSet};
use crate::dataview_opt::{
    DataViewOptPlan, emit_dv_decls, emit_dv_entry_reset, emit_dv_header_guard,
    emit_dv_hoisted_call_fast, emit_dv_invalidate, emit_dv_preheader, plan_dataview_opt,
};
use crate::emit_ic::{
    GetByIdCsePlan, emit_array_push, emit_get_by_id, emit_get_by_val, emit_get_global_by_id,
    emit_put_by_id, emit_put_by_val, emit_put_global_by_id, plan_get_by_id_cse,
};
use crate::loop_opt::{canonical_f64_bits, emit_counted_loop};
use crate::num_opt::{
    GlobalLicmPlan, KnownNumPlan, emit_abs_eq, emit_glicm_decls, emit_glicm_entry_reset,
    emit_glicm_invalidate, emit_glicm_preheader, emit_jcmp, emit_jstrict, emit_num_binop,
    emit_rel_cmp, emit_strict_eq, plan_global_licm, plan_known_num,
};
use crate::ta_opt::{
    TaOptPlan, emit_ta_decls, emit_ta_entry_reset, emit_ta_invalidate, emit_ta_preheader,
    plan_ta_opt,
};
use ibex_bc::ModuleView;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// Threshold above which a function keeps virtual registers directly in `fp->regs`
/// (`_fr[k]`) instead of scalar C locals. Keeping the threshold at 48 ensures normal hot
/// kernels stay fully scalar-promoted while giant async/generator state machines avoid
/// safepoint spill bloat and quadratic Clang register-allocator blowups.
const SCALAR_PROMOTE_MAX_REGS: usize = 48;

/// Clear dead `fp->regs[0..nregs]` slots.
///
/// NOTE: `fp->regs[0..nregs]` is initialized to valid `Value`s (`args` + `ETAG_UNDEFINED`) on
/// frame entry, only overwritten with valid NaN-boxed `Value`s, and forwarded in-place by every
/// GC (identical to the C interpreter `dispatch.c`). No per-safepoint dead-slot zeroing is needed
/// for GC safety, avoiding hot `ool_clear_dead` overhead and AOT code bloat.
/// @ref LLP 0005.006#2-liveness-filtered-safepoint-spills-in-ibex-aot — liveness-filtered safepoint spills
pub(crate) fn emit_clear_dead(_out: &mut String, _regs_var: &str, _nregs: usize, _keep: RegSet, _prefix: &str) {}

pub struct ModuleCallHints<'a> {
    pub compiled_fns: &'a BTreeSet<u32>,
    pub dispatch_leaf_set: &'a BTreeSet<u32>,
    pub unique_fn_by_name: &'a BTreeMap<&'a [u8], u32>,
}

pub(crate) struct EmitCtx<'a> {
    pub(crate) view: &'a ModuleView<'a>,
    pub(crate) fa: &'a FuncAnalysis,
    pub(crate) prefix: &'a str,
    pub(crate) fast_leaves: &'a [u32],
    pub(crate) has_dispatch_leaves: bool,
    pub(crate) hints: &'a ModuleCallHints<'a>,
    pub(crate) frame_backed: bool,
    pub(crate) use_ool_helpers: bool,
    pub(crate) compact_ics: bool,
    pub(crate) compact_calls: bool,
    pub(crate) cse: GetByIdCsePlan,
    pub(crate) dv_plan: DataViewOptPlan,
    pub(crate) num_plan: KnownNumPlan,
    pub(crate) glicm_plan: GlobalLicmPlan,
    pub(crate) ta_plan: TaOptPlan,
}

impl EmitCtx<'_> {
    /// Emit a liveness-filtered spill of `regs` to `fp->regs`, clear dead slots for precise GC,
    /// and publish `vm->fp` / `vm->cur_ip` / `vm->fuel_budget_left` (so any re-entrant JS call
    /// inside a slow path — getters, setters, `valueOf`, Proxy traps — settles exact fuel).
    pub(crate) fn spill(&self, out: &mut String, regs: RegSet, pc: usize) {
        let nregs = self.fa.meta.num_regs as usize;
        if self.frame_backed || nregs == 0 {
            let _ = write!(out, "vm->fp = fp; vm->cur_ip = fm->code + {pc}u; SAVE_BUDGET();");
        } else {
            out.push_str("{ uint64_t *_sr = fp->regs; ");
            for r in regs.iter() {
                let _ = write!(out, "_sr[{r}] = r{r}; ");
            }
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
        emit_dv_invalidate(out, &self.dv_plan, inst_idx);
        emit_glicm_invalidate(out, &self.glicm_plan, inst_idx);
        emit_ta_invalidate(out, &self.ta_plan, inst_idx);
        out.push_str(" }");
    }

    fn to_num(&self, out: &mut String, out_d: &str, reg: u8, inst_idx: usize, pc: usize, live: RegSet) {
        if self.num_plan.is_num(inst_idx, reg) {
            let _ = write!(out, "{out_d} = u64_to_f64(r{reg});");
            return;
        }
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
    pub(crate) fn backedge(&self, out: &mut String, target_pc: usize) {
        let live_at_target = self.fa.live_in_at_pc(target_pc);
        let _ = write!(
            out,
            "if (__builtin_expect(budget == 0u || --budget == 0u, 0)) {{ vm->fp = fp; vm->cur_ip = fm->code + {target_pc}u; budget = ibex_slow_budget(vm); if (__builtin_expect(budget == 0u, 0)) {{ "
        );
        self.spill(out, live_at_target, target_pc);
        out.push_str(" vm->paused_regs = fp->regs; vm->paused_ics = fm->ics; vm->fuel_budget_left = 0u; return DISPATCH_BUDGET; } }");
    }
}

pub fn emit_function(
    out: &mut String,
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
    prefix: &str,
    fast_leaves: &[u32],
    has_dispatch_leaves: bool,
    hints: &ModuleCallHints<'_>,
) {
    let fn_id = fa.fn_id;
    let nregs = fa.meta.num_regs as usize;
    let has_handlers = !fa.handlers.is_empty();
    let is_cold = fn_id == view.header.entry_func && !fa.has_loops && fa.meta.code_len > 512;
    let cold_attr = if is_cold { "__attribute__((cold)) " } else { "" };
    let _ = writeln!(
        out,
        "IBEX_AOT_FN_LINK {cold_attr}int32_t {prefix}_fn_{fn_id}(VmState *vm, CallFrame *fp, uint64_t *out_ret) {{"
    );

    let frame_backed = nregs > SCALAR_PROMOTE_MAX_REGS || fa.label_pcs.len() > 64;
    let use_ool_helpers =
        frame_backed || fa.meta.code_len > 2048 || (!fa.has_loops && fa.meta.code_len > 512);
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
    } else {
        let _ = writeln!(out, "#define SAVE_BUDGET() do {{}} while (0)");
        let _ = writeln!(out, "#define RELOAD_BUDGET() do {{}} while (0)");
    }
    if has_handlers {
        let _ = writeln!(out, "#define AOT_THROW_AT(pc_u32) do {{ throw_pc = (pc_u32); goto L_aot_throw; }} while (0)");
    } else {
        let _ = writeln!(out, "#define AOT_THROW_AT(pc_u32) do {{ (void)(pc_u32); SAVE_BUDGET(); return DISPATCH_THROW; }} while (0)");
    }

    let compact_ics = fa.label_pcs.len() > 24
        || fa.meta.code_len > 2048
        || (!fa.has_loops && view.header.num_functions > 32);
    let call_count = fa
        .insts
        .iter()
        .filter(|i| {
            matches!(
                i.op,
                DecodedOp::Call { .. }
                    | DecodedOp::Call0 { .. }
                    | DecodedOp::Call1 { .. }
                    | DecodedOp::Call2 { .. }
                    | DecodedOp::Call3 { .. }
                    | DecodedOp::CallProp0 { .. }
                    | DecodedOp::CallProp1 { .. }
                    | DecodedOp::CallProp2 { .. }
            )
        })
        .count();
    let compact_calls = compact_ics || call_count >= 5 || fa.meta.code_len > 512;
    let cse = plan_get_by_id_cse(fa, compact_ics);
    for s in 0..cse.num_slots {
        let _ = writeln!(
            out,
            "    uint8_t *_cse_o_{s} = NULL; uint64_t _cse_hdr_{s} = 0u;"
        );
    }
    let dv_plan = plan_dataview_opt(view, fa, compact_ics);
    emit_dv_decls(out, &dv_plan);
    let num_plan = plan_known_num(fa);
    let glicm_plan = plan_global_licm(fa, use_ool_helpers);
    emit_glicm_decls(out, &glicm_plan);
    let ta_plan = plan_ta_opt(fa);
    emit_ta_decls(out, &ta_plan);

    let ctx = EmitCtx {
        view,
        fa,
        prefix,
        fast_leaves,
        has_dispatch_leaves,
        hints,
        frame_backed,
        use_ool_helpers,
        compact_ics,
        compact_calls,
        cse,
        dv_plan,
        num_plan,
        glicm_plan,
        ta_plan,
    };

    for (inst_idx, inst) in fa.insts.iter().enumerate() {
        let pc = inst.pc;
        emit_dv_preheader(out, &ctx.dv_plan, inst_idx);
        emit_glicm_preheader(out, &ctx.glicm_plan, inst_idx);
        emit_ta_preheader(out, &ctx.ta_plan, inst_idx);
        if fa.label_pcs.contains(&pc) {
            let _ = writeln!(out, "L_pc_{pc}: ;");
        }
        emit_dv_entry_reset(out, &ctx.dv_plan, inst_idx);
        emit_glicm_entry_reset(out, &ctx.glicm_plan, inst_idx);
        emit_ta_entry_reset(out, &ctx.ta_plan, inst_idx);
        emit_dv_header_guard(out, &ctx.dv_plan, inst_idx);
        if let Some(cl) = fa.counted_loops.get(&pc) {
            emit_counted_loop(out, view, &fa.insts, cl, fa.live_in[inst_idx], nregs, frame_backed, prefix);
        }
        emit_inst(out, &ctx, inst_idx, pc, inst.len, &inst.op);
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

        DecodedOp::Add { dst, a, b } => {
            if ctx.num_plan.is_num(inst_idx, a) && ctx.num_plan.is_num(inst_idx, b) {
                let _ = writeln!(out, "    r{dst} = f64_to_u64(u64_to_f64(r{a}) + u64_to_f64(r{b}));");
                return;
            }
            let _ = writeln!(out, "    if (__builtin_expect((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS), 1)) {{");
            let _ = writeln!(out, "        r{dst} = f64_to_u64(u64_to_f64(r{a}) + u64_to_f64(r{b}));");
            let _ = writeln!(out, "    }} else {{ uint64_t _cat;");
            let _ = writeln!(out, "        if (inline_short_ascii_concat(vm, cage, r{a}, r{b}, &_cat)) {{ r{dst} = _cat; }}");
            let _ = write!(out, "        else {{ ");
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
            if ctx.num_plan.is_num(inst_idx, src) {
                let _ = writeln!(out, "    r{dst} = f64_to_u64(-u64_to_f64(r{src}));");
            } else {
                let _ = write!(out, "    if (__builtin_expect(r{src} < FIRST_TAG_BITS, 1)) {{ r{dst} = f64_to_u64(-u64_to_f64(r{src})); }} else {{ uint64_t _ua = r{src}; ");
                ctx.slow_assign(out, inst_idx, pc, live_after, "uint64_t _r = ibex_slow_num_unop(vm, 0u, _ua);", &format!("r{dst} = _r;"));
                let _ = writeln!(out, " }}");
            }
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
            if ctx.num_plan.is_num(inst_idx, src) {
                let _ = writeln!(out, "    r{dst} = f64_to_u64((double)(~js_to_i32(u64_to_f64(r{src}))));");
            } else {
                let _ = write!(out, "    if (__builtin_expect(r{src} < FIRST_TAG_BITS, 1)) {{ r{dst} = f64_to_u64((double)(~js_to_i32(u64_to_f64(r{src})))); }} else {{ uint64_t _ua = r{src}; ");
                ctx.slow_assign(out, inst_idx, pc, live_after, "uint64_t _r = ibex_slow_num_unop(vm, 1u, _ua);", &format!("r{dst} = _r;"));
                let _ = writeln!(out, " }}");
            }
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
            let _ = write!(out, "    {{ double _da; "); ctx.to_num(out, "_da", src, inst_idx, pc, live_after);
            let _ = writeln!(out, " r{dst} = f64_to_u64((double)(js_to_i32(_da) & (int32_t)({imm}))); }}");
        }
        DecodedOp::BitAndU16N { dst, src, imm } => {
            let _ = write!(out, "    {{ double _da; "); ctx.to_num(out, "_da", src, inst_idx, pc, live_after);
            let _ = writeln!(out, " r{dst} = f64_to_u64((double)(js_to_i32(_da) & (int32_t)({imm}u))); }}");
        }
        DecodedOp::ShlI8 { dst, src, imm } => {
            let _ = write!(out, "    {{ double _da; "); ctx.to_num(out, "_da", src, inst_idx, pc, live_after);
            let _ = writeln!(out, " r{dst} = f64_to_u64((double)(int32_t)((uint32_t)js_to_i32(_da) << {}u)); }}", imm & 31);
        }
        DecodedOp::ShrI8 { dst, src, imm } => {
            let _ = write!(out, "    {{ double _da; "); ctx.to_num(out, "_da", src, inst_idx, pc, live_after);
            let _ = writeln!(out, " r{dst} = f64_to_u64((double)(js_to_i32(_da) >> {}u)); }}", imm & 31);
        }
        DecodedOp::UShrI8 { dst, src, imm } => {
            let _ = write!(out, "    {{ double _da; "); ctx.to_num(out, "_da", src, inst_idx, pc, live_after);
            let _ = writeln!(out, " r{dst} = f64_to_u64((double)(((uint32_t)js_to_i32(_da)) >> {}u)); }}", imm & 31);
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
        DecodedOp::JStrictEqI8 { a, imm, target } | DecodedOp::JStrictNeqI8 { a, imm, target } => {
            let neg = if matches!(op, DecodedOp::JStrictNeqI8 { .. }) { "!" } else { "" };
            let cond = if ctx.num_plan.is_num(inst_idx, a) {
                format!("{neg}(u64_to_f64(r{a}) == (double)({imm}))")
            } else {
                format!("{neg}(r{a} < FIRST_TAG_BITS && u64_to_f64(r{a}) == (double)({imm}))")
            };
            let _ = write!(out, "    if ({cond}) {{ ");
            if target <= pc { ctx.backedge(out, target); }
            let _ = writeln!(out, " goto L_pc_{target}; }}");
        }
        DecodedOp::IncAndJLessN { ra, rb, target } => {
            if ctx.num_plan.is_num(inst_idx, ra) && ctx.num_plan.is_num(inst_idx, rb) {
                let _ = write!(out, "    {{ double _da = u64_to_f64(r{ra}) + 1.0; r{ra} = f64_to_u64(_da); if (__builtin_expect(_da < u64_to_f64(r{rb}), 1)) {{ ");
                ctx.backedge(out, target);
                let _ = writeln!(out, " goto L_pc_{target}; }} }}");
                return;
            }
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

        DecodedOp::NewObject { dst, cap } => {
            let c = cap.max(4) as u32;
            let sz = (16 + c * 4 + 7) & !7;
            let _ = writeln!(out, "    if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + {sz}u <= vm->nursery_end, 1)) {{");
            let _ = writeln!(out, "        uint32_t _off = vm->nursery_ptr; vm->nursery_ptr = _off + {sz}u;");
            let _ = writeln!(out, "        uint8_t *_p = cage + _off;");
            let _ = writeln!(out, "        uint32_t _m = CELL_OBJECT | ({c}u << 16), _sh = vm->empty_shape_id, _z = 0u, _pr = vm->object_proto;");
            let _ = writeln!(out, "        memcpy(_p, &_m, 4); memcpy(_p + 4, &_sh, 4); memcpy(_p + 8, &_z, 4); memcpy(_p + 12, &_pr, 4);");
            let _ = writeln!(out, "        uint32_t _emp = SV_EMPTY;");
            let _ = writeln!(out, "        for (uint32_t _i = 0; _i < {c}u; _i++) memcpy(_p + 16 + (size_t)_i * 4u, &_emp, 4);");
            let _ = writeln!(out, "        r{dst} = PTAG_OBJECT | (uint64_t)_off;");
            let _ = write!(out, "    }} else {{ ");
            ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint64_t _r = ibex_slow_new_object(vm, {c}u);"), &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }}");
        }
        DecodedOp::NewObjectWithBuffer { dst, tid } => {
            let _ = writeln!(out, "    {{ ObjTmplEntry *_te = &vm->obj_tmpls[{tid}u];");
            let _ = writeln!(out, "      if (__builtin_expect(!vm->gc_stress && _te->ready && vm->nursery_ptr + _te->alloc_bytes <= vm->nursery_end, 1)) {{");
            let _ = writeln!(out, "          uint32_t _off = vm->nursery_ptr; vm->nursery_ptr = _off + _te->alloc_bytes;");
            let _ = writeln!(out, "          uint8_t *_p = cage + _off; uint16_t _ic = _te->inline_cap;");
            let _ = writeln!(out, "          uint32_t _m = CELL_OBJECT | ((uint32_t)_ic << 16), _z = 0u, _pr = vm->object_proto;");
            let _ = writeln!(out, "          memcpy(_p, &_m, 4); memcpy(_p + 4, &_te->shape_id, 4); memcpy(_p + 8, &_z, 4); memcpy(_p + 12, &_pr, 4);");
            let _ = writeln!(out, "          copy_slots_fast(_p + 16, _te->slots, _ic);");
            let _ = writeln!(out, "          r{dst} = PTAG_OBJECT | (uint64_t)_off;");
            let _ = write!(out, "      }} else {{ ");
            ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint64_t _r = ibex_slow_new_object_buf(vm, {tid}u);"), &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }} }}");
        }
        DecodedOp::GetById { dst, obj, atom, ic } => {
            if let Some(site) = ctx.dv_plan.get_sites[inst_idx] {
                let id = site.loop_id;
                let ms = site.method_slot;
                let _ = writeln!(out, "    if (__builtin_expect(_dvh_ok_{id} != 0u, 1)) {{ r{dst} = _dvh_cal_{id}_{ms}; }} else {{");
                emit_get_by_id(out, ctx, inst_idx, pc, len, dst, obj, atom, ic, live_after);
                let _ = writeln!(out, "    }}");
            } else {
                emit_get_by_id(out, ctx, inst_idx, pc, len, dst, obj, atom, ic, live_after);
            }
        }
        DecodedOp::PutById { obj, val, atom, ic } => {
            emit_put_by_id(out, ctx, inst_idx, pc, obj, val, atom, ic, live_after);
            emit_glicm_invalidate(out, &ctx.glicm_plan, inst_idx);
        }
        DecodedOp::GetGlobalById { dst, atom, ic } => emit_get_global_by_id(out, ctx, inst_idx, pc, dst, atom, ic, live_after),
        DecodedOp::PutGlobalById { val, atom, ic } => {
            emit_put_global_by_id(out, ctx, inst_idx, pc, val, atom, ic, live_after);
            emit_glicm_invalidate(out, &ctx.glicm_plan, inst_idx);
        }
        DecodedOp::GetByVal { dst, obj, key } => emit_get_by_val(out, ctx, inst_idx, pc, dst, obj, key, live_after),
        DecodedOp::PutByVal { obj, key, val } => {
            emit_put_by_val(out, ctx, inst_idx, pc, obj, key, val, live_after);
            emit_glicm_invalidate(out, &ctx.glicm_plan, inst_idx);
        }
        DecodedOp::NewArray { dst, cap } => {
            let c = (cap as u32).max(4);
            let da_sz = (16 + c * 8 + 7) & !7;
            let tot_sz = da_sz + 24;
            if c <= 64 {
                let _ = writeln!(out, "    if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + {tot_sz}u <= vm->nursery_end, 1)) {{");
                let _ = writeln!(out, "        uint32_t _da_off = vm->nursery_ptr, _ar_off = _da_off + {da_sz}u; vm->nursery_ptr = _ar_off + 24u;");
                let _ = writeln!(out, "        uint8_t *_da = cage + _da_off, *_ar = cage + _ar_off;");
                let _ = writeln!(out, "        uint64_t _dw0 = (uint64_t)CELL_DOUBLE_ARRAY | ((uint64_t){c}u << 32), _dw1 = 0u;");
                let _ = writeln!(out, "        memcpy(_da, &_dw0, 8); memcpy(_da + 8, &_dw1, 8);");
                let _ = writeln!(out, "        uint64_t _aw0 = (uint64_t)CELL_ARRAY, _aw1 = (uint64_t)vm->array_proto | ((uint64_t)_da_off << 32), _aw2 = (uint64_t)vm->empty_shape_id << 32;");
                let _ = writeln!(out, "        memcpy(_ar, &_aw0, 8); memcpy(_ar + 8, &_aw1, 8); memcpy(_ar + 16, &_aw2, 8);");
                let _ = writeln!(out, "        r{dst} = PTAG_OBJECT | (uint64_t)_ar_off;");
                let _ = write!(out, "    }} else {{ ");
                ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint64_t _r = ibex_slow_new_array(vm, {c}u);"), &format!("r{dst} = _r;"));
                let _ = writeln!(out, " }}");
            } else {
                let _ = write!(out, "    {{ ");
                ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint64_t _r = ibex_slow_new_array(vm, {c}u);"), &format!("r{dst} = _r;"));
                let _ = writeln!(out, " }}");
            }
        }
        DecodedOp::NewArrayWithBuffer { dst, tid } => {
            let _ = writeln!(out, "    {{ ArrTmplEntry *_ae = &vm->arr_tmpls[{tid}u];");
            let _ = writeln!(out, "      if (__builtin_expect(!vm->gc_stress && _ae->ready == 1u && vm->nursery_ptr + _ae->da_bytes + 24u <= vm->nursery_end, 1)) {{");
            let _ = writeln!(out, "          uint32_t _da_off = vm->nursery_ptr, _ar_off = _da_off + _ae->da_bytes; vm->nursery_ptr = _ar_off + 24u;");
            let _ = writeln!(out, "          uint8_t *_da = cage + _da_off, *_ar = cage + _ar_off;");
            let _ = writeln!(out, "          uint32_t _cnt = _ae->elem_count;");
            let _ = writeln!(out, "          uint64_t _dw0 = (uint64_t)CELL_DOUBLE_ARRAY | ((uint64_t)_ae->cap << 32), _dw1 = (uint64_t)_cnt;");
            let _ = writeln!(out, "          memcpy(_da, &_dw0, 8); memcpy(_da + 8, &_dw1, 8);");
            let _ = writeln!(out, "          if (_cnt > 0u) memcpy(_da + 16, _ae->doubles, (size_t)_cnt * 8u);");
            let _ = writeln!(out, "          uint64_t _aw0 = (uint64_t)CELL_ARRAY | ((uint64_t)_cnt << 32), _aw1 = (uint64_t)vm->array_proto | ((uint64_t)_da_off << 32), _aw2 = (uint64_t)vm->empty_shape_id << 32;");
            let _ = writeln!(out, "          memcpy(_ar, &_aw0, 8); memcpy(_ar + 8, &_aw1, 8); memcpy(_ar + 16, &_aw2, 8);");
            let _ = writeln!(out, "          r{dst} = PTAG_OBJECT | (uint64_t)_ar_off;");
            let _ = write!(out, "      }} else {{ ");
            ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint64_t _r = ibex_slow_new_array_buf(vm, {tid}u);"), &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }} }}");
        }
        DecodedOp::ArrayPush { arr, val } => emit_array_push(out, ctx, inst_idx, pc, arr, val, live_after),
        DecodedOp::GetLength { dst, obj } => {
            let _ = writeln!(out, "    {{ int _done = 0;");
            let _ = writeln!(out, "      if ((r{obj} & PTAG_MASK) == PTAG_OBJECT) {{");
            let _ = writeln!(out, "          uint8_t *_o = cage + (uint32_t)r{obj}; uint32_t _m; memcpy(&_m, _o, 4); uint32_t _k = _m & 0xffu;");
            let _ = writeln!(out, "          if (_k == CELL_ARRAY) {{ uint32_t _l; memcpy(&_l, _o + 4, 4); r{dst} = f64_to_u64((double)_l); _done = 1; }}");
            let _ = writeln!(out, "          else if (_k == CELL_TYPED_ARRAY && (_m & FLAG_TA_AUTO_LEN) == 0u) {{ uint32_t _ab, _tp, _ta_h; memcpy(&_ab, _o + 8, 4); memcpy(&_tp, _o + 32, 4); memcpy(&_ta_h, _o + 24, 4); if (_ab != 0u && _tp == 0u) {{ uint32_t _am, _aept; memcpy(&_am, cage + _ab, 4); memcpy(&_aept, cage + _ab + 16, 4); const uint8_t *_ep; uint32_t _el; if ((_am & 0xffu) == CELL_ARRAY_BUFFER && (_am & FLAG_AB_RESIZABLE) == 0u && _aept == _ta_h && ept_resolve_buffer_ro(vm, _aept, &_ep, &_el)) {{ uint32_t _l; memcpy(&_l, _o + 4, 4); r{dst} = f64_to_u64((double)_l); _done = 1; }} }} }}");
            let pfx = ctx.prefix;
            let _ = writeln!(out, "          else if (_k == CELL_OBJECT) {{ uint32_t _sh; memcpy(&_sh, _o + 4, 4); uint32_t _sl = 0xffffffffu; if (_sh != 0u) {{ if (vm->obj_len_shapes[0] == _sh) _sl = vm->obj_len_slots[0]; else if (vm->obj_len_shapes[1] == _sh) _sl = vm->obj_len_slots[1]; else if (vm->obj_len_shapes[2] == _sh) _sl = vm->obj_len_slots[2]; else if (vm->obj_len_shapes[3] == _sh) _sl = vm->obj_len_slots[3]; if (_sl < (_m >> 16)) {{ uint32_t _sv; memcpy(&_sv, _o + 16 + (size_t)_sl * 4u, 4); r{dst} = unpack_sv(cage, _sv); _done = 1; }} else {{ uint64_t _mv; if ({pfx}_try_mega_get_key(vm, cage, _o, _sh, _m >> 16, 0xffffffffu, &_mv) == 1) {{ r{dst} = _mv; _done = 1; }} }} }} }}");
            let _ = writeln!(out, "      }} else if ((r{obj} & PTAG_MASK) == PTAG_STRING) {{");
            let _ = writeln!(out, "          uint32_t _l; memcpy(&_l, cage + (uint32_t)r{obj} + 4, 4); r{dst} = f64_to_u64((double)_l); _done = 1;");
            let _ = writeln!(out, "      }}");
            let _ = write!(out, "      if (__builtin_expect(!_done, 0)) {{ ");
            ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint64_t _r = ibex_slow_get_length(vm, r{obj});"), &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }} }}");
        }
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
            if let Some(site) = ctx.dv_plan.call_sites[inst_idx] {
                let off_is_num = ctx.num_plan.is_num(inst_idx, base + 2);
                let val_is_num = !site.method.is_get && ctx.num_plan.is_num(inst_idx, base + 3);
                emit_dv_hoisted_call_fast(out, site, off_is_num, val_is_num);
                emit_call(out, ctx, inst_idx, pc, len, dst, base, argc, live_in, live_after);
                let _ = writeln!(out, "      }} }}");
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
            emit_dv_invalidate(out, &ctx.dv_plan, inst_idx);
            emit_glicm_invalidate(out, &ctx.glicm_plan, inst_idx);
            emit_ta_invalidate(out, &ctx.ta_plan, inst_idx);
            let _ = writeln!(out, " r{dst} = _cret; }}");
        }
        DecodedOp::CallBuiltin { dst, bid, base, argc } => {
            if bid == 550 && argc == 2 {
                let b1 = base + 1;
                let _ = write!(
                    out,
                    "    {{ if (__builtin_expect((r{base} < FIRST_TAG_BITS) & (r{b1} < FIRST_TAG_BITS), 1)) {{ r{dst} = f64_to_u64(u64_to_f64(r{base}) + u64_to_f64(r{b1})); }} else {{ "
                );
                ctx.spill(out, live_in, pc);
                let _ = write!(out, " SAVE_BUDGET(); uint64_t _r = ibex_slow_call_builtin(vm, 550u, &fp->regs[{base}u], 2u); budget = vm->fuel_budget_left; ");
                ctx.check_slow(out, inst_idx, pc, live_after);
                let _ = writeln!(out, " r{dst} = _r; }} }}");
            } else if bid == 549 && argc >= 1 {
                let _ = write!(
                    out,
                    "    {{ if (__builtin_expect((r{base} & PTAG_MASK) != PTAG_OBJECT, 1)) {{ r{dst} = r{base}; }} else {{ "
                );
                ctx.spill(out, live_in, pc);
                let _ = write!(out, " SAVE_BUDGET(); uint64_t _r = ibex_slow_call_builtin(vm, 549u, &fp->regs[{base}u], {argc}u); budget = vm->fuel_budget_left; ");
                ctx.check_slow(out, inst_idx, pc, live_after);
                let _ = writeln!(out, " r{dst} = _r; }} }}");
            } else if bid == 408 && argc >= 1 {
                let b1_check = if argc >= 2 {
                    format!(" || (r{} == ETAG_TRUE && (_am >> 16) > 1u)", base + 1)
                } else {
                    String::new()
                };
                let _ = writeln!(out, "    {{ int _done = 0;");
                let _ = writeln!(out, "      if ((r{base} & PTAG_MASK) != PTAG_OBJECT) {{ r{dst} = ETAG_FALSE; _done = 1; }}");
                let _ = writeln!(out, "      else {{ const uint8_t *_ap = cage + (uint32_t)r{base}; uint32_t _am, _apr, _apo; memcpy(&_am, _ap, 4); memcpy(&_apr, _ap + 8, 4); memcpy(&_apo, _ap + 16, 4);");
                let _ = writeln!(out, "        if ((_am & 0xffu) != CELL_ARRAY || _apr != vm->array_proto || _apo != 0u{b1_check}) {{ r{dst} = ETAG_FALSE; _done = 1; }}");
                let _ = writeln!(out, "        else if (__builtin_expect(vm->fast_array_valid_epoch == vm->proto_epoch, 1)) {{ r{dst} = ETAG_TRUE; _done = 1; }} }}");
                let _ = write!(out, "      if (__builtin_expect(!_done, 0)) {{ ");
                ctx.spill(out, live_in, pc);
                let _ = write!(out, " SAVE_BUDGET(); uint64_t _r = ibex_slow_call_builtin(vm, 408u, &fp->regs[{base}u], {argc}u); budget = vm->fuel_budget_left; ");
                ctx.check_slow(out, inst_idx, pc, live_after);
                let _ = writeln!(out, " r{dst} = _r; }} }}");
            } else if bid == 409 && argc == 1 {
                let _ = writeln!(out, "    {{ uint64_t _nr = ETAG_UNDEFINED; uint64_t _ia = r{base};");
                let _ = writeln!(out, "      if (__builtin_expect(ibex_try_call_native_fast(vm, cage, 409u, ETAG_UNDEFINED, &_ia, 1u, &_nr), 1)) {{ r{dst} = _nr; }}");
                let _ = write!(out, "      else {{ ");
                ctx.spill(out, live_in, pc);
                let _ = write!(out, " SAVE_BUDGET(); uint64_t _r = ibex_slow_call_builtin(vm, 409u, &fp->regs[{base}u], 1u); budget = vm->fuel_budget_left; ");
                ctx.check_slow(out, inst_idx, pc, live_after);
                let _ = writeln!(out, " r{dst} = _r; }} }}");
            } else if matches!(bid, 170 | 410 | 411 | 412 | 502 | 568 | 571) && argc <= 3 {
                let mut arg_init = String::new();
                for i in 0..argc {
                    let _ = write!(arg_init, "r{}, ", base + i);
                }
                let _ = writeln!(out, "    {{ uint64_t _ba[4] = {{ {arg_init}ETAG_UNDEFINED }}; uint64_t _br = ETAG_UNDEFINED;");
                let _ = writeln!(out, "      if (__builtin_expect(ibex_try_call_builtin_extra(vm, cage, {bid}u, _ba, {argc}u, &_br), 1)) {{ r{dst} = _br; }}");
                let _ = write!(out, "      else {{ ");
                ctx.spill(out, live_in, pc);
                let _ = write!(out, " SAVE_BUDGET(); uint64_t _r = ibex_slow_call_builtin(vm, {bid}u, &fp->regs[{base}u], {argc}u); budget = vm->fuel_budget_left; ");
                ctx.check_slow(out, inst_idx, pc, live_after);
                let _ = writeln!(out, " r{dst} = _r; }} }}");
            } else if bid == 415 {
                // Builtin 415 (CallSuperForward) reads incoming arguments directly from
                // fp->regs[0..fp->argc]; do NOT clear dead slots before invoking it.
                let _ = write!(out, "    {{ ");
                if !ctx.frame_backed {
                    for r in live_in.iter() {
                        let _ = write!(out, "fp->regs[{r}] = r{r}; ");
                    }
                }
                let _ = write!(
                    out,
                    "vm->fp = fp; vm->cur_ip = fm->code + {pc}u; SAVE_BUDGET(); uint64_t _r = ibex_slow_call_builtin(vm, 415u, &fp->regs[{base}u], {argc}u); budget = vm->fuel_budget_left; "
                );
                ctx.check_slow(out, inst_idx, pc, live_after);
                let _ = writeln!(out, " r{dst} = _r; }}");
            } else {
                let _ = write!(out, "    {{ ");
                ctx.spill(out, live_in, pc);
                let _ = write!(out, " SAVE_BUDGET(); uint64_t _r = ibex_slow_call_builtin(vm, {bid}u, &fp->regs[{base}u], {argc}u); budget = vm->fuel_budget_left; ");
                ctx.check_slow(out, inst_idx, pc, live_after);
                let _ = writeln!(out, " r{dst} = _r; }}");
            }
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
            let hint = resolve_call_hint(ctx, inst_idx, callee);
            emit_direct_call(out, ctx, inst_idx, pc, len, dst, &format!("r{callee}"), "ETAG_UNDEFINED", &[], live_in, live_after, hint);
        }
        DecodedOp::Call1 { dst, callee, a0 } => {
            let hint = resolve_call_hint(ctx, inst_idx, callee);
            emit_direct_call(out, ctx, inst_idx, pc, len, dst, &format!("r{callee}"), "ETAG_UNDEFINED", &[a0], live_in, live_after, hint);
        }
        DecodedOp::Call2 { dst, callee, a0, a1 } => {
            let hint = resolve_call_hint(ctx, inst_idx, callee);
            emit_direct_call(out, ctx, inst_idx, pc, len, dst, &format!("r{callee}"), "ETAG_UNDEFINED", &[a0, a1], live_in, live_after, hint);
        }
        DecodedOp::Call3 { dst, callee, a0, a1, a2 } => {
            let hint = resolve_call_hint(ctx, inst_idx, callee);
            emit_direct_call(out, ctx, inst_idx, pc, len, dst, &format!("r{callee}"), "ETAG_UNDEFINED", &[a0, a1, a2], live_in, live_after, hint);
        }
        DecodedOp::CallProp0 { dst, obj, atom, ic }
        | DecodedOp::CallProp1 { dst, obj, atom, ic, .. }
        | DecodedOp::CallProp2 { dst, obj, atom, ic, .. } => {
            let prefix = ctx.prefix;
            let hint = ctx.view.string_entry(u32::from(atom)).filter(|se| !se.is_two_byte)
                .and_then(|se| ctx.hints.unique_fn_by_name.get(se.raw).copied());
            let mut a_buf = [0u8; 2];
            let args: &[u8] = match op {
                DecodedOp::CallProp1 { a0, .. } => { a_buf[0] = *a0; &a_buf[..1] }
                DecodedOp::CallProp2 { a0, a1, .. } => { a_buf = [*a0, *a1]; &a_buf }
                _ => &[],
            };
            let _ = writeln!(out, "    {{ uint64_t _cp_ov = r{obj}, _cp_cv = ETAG_UNDEFINED;");
            let _ = writeln!(out, "      if (__builtin_expect(!inline_pic_get_obj(vm, cage, _cp_ov, &ics[{ic}u], &_cp_cv) && {prefix}_compact_get_by_id(vm, cage, _cp_ov, {atom}u, &ics[{ic}u], &_cp_cv) != 1, 0)) {{");
            let _ = write!(out, "          "); ctx.spill(out, live_in, pc);
            let _ = writeln!(out, " uint64_t _ot = _cp_ov; _cp_cv = ibex_slow_get_prop_for_call(vm, &_ot, {atom}u, &ics[{ic}u]); _cp_ov = _ot;");
            let _ = write!(out, "          "); ctx.check_slow(out, inst_idx, pc, live_in); out.push('\n');
            let _ = writeln!(out, "      }}");
            emit_direct_call(out, ctx, inst_idx, pc, len, dst, "_cp_cv", "_cp_ov", args, live_in, live_after, hint);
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
            let _ = write!(out, "    {{ ");
            ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint32_t _r = ibex_slow_instanceof(vm, r{lhs}, r{rhs});"), &format!("r{dst} = ETAG_BOOL | _r;"));
            let _ = writeln!(out, " }}");
        }
        DecodedOp::In { dst, key, obj } => {
            let _ = write!(out, "    {{ ");
            ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint32_t _r = ibex_slow_in(vm, r{key}, r{obj});"), &format!("r{dst} = ETAG_BOOL | _r;"));
            let _ = writeln!(out, " }}");
        }
    }
}

#[allow(clippy::too_many_arguments)]
/// Statically infer a likely unique module-local callee `fn_id` for guarded AOT devirtualization.
fn resolve_call_hint(ctx: &EmitCtx<'_>, inst_idx: usize, mut reg: u8) -> Option<u32> {
    let start = inst_idx.saturating_sub(6);
    for i in (start..inst_idx).rev() {
        let prev = &ctx.fa.insts[i];
        match prev.op {
            DecodedOp::GetById { dst, atom, .. } | DecodedOp::GetGlobalById { dst, atom, .. } if dst == reg => {
                return ctx
                    .view
                    .string_entry(u32::from(atom))
                    .filter(|se| !se.is_two_byte)
                    .and_then(|se| ctx.hints.unique_fn_by_name.get(se.raw).copied());
            }
            DecodedOp::NewClosure { dst, fn_id, .. } | DecodedOp::NewClosure1 { dst, fn_id, .. } if dst == reg => {
                let id = fn_id as u32;
                return ctx.hints.compiled_fns.contains(&id).then_some(id);
            }
            DecodedOp::Mov { dst, src } if dst == reg => reg = src,
            op => {
                let (_, defs) = crate::analyze::op_use_def(op, ctx.fa.meta.num_regs);
                if defs.contains(reg) {
                    return None;
                }
            }
        }
        if ctx.fa.label_pcs.contains(&prev.pc) {
            break;
        }
    }
    None
}

/// Emit a pre-spill fast-leaf attempt for `compact_ics` callsites (zero register spills on hit).
/// Handles both JS-to-JS fast leaves (when available and `argc <= 3`) and zero-safepoint native,
/// `CapFast`, and `DataView` leaves via `ibex_try_call_native_or_cap_fast`.
///
/// @ref LLP 0007.003#11-pre-spill-zero-safepoint-leaf-helper-ibex_try_call_native_or_cap_fast — pre-spill compact_ics callsite
#[allow(clippy::too_many_arguments)]
fn emit_compact_call_site(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    post_pc: usize,
    dst: u8,
    callee_expr: &str,
    this_expr: &str,
    arg_exprs: &[String],
    live_after: RegSet,
    hint: Option<u32>,
) {
    let prefix = ctx.prefix;
    let argc = arg_exprs.len();
    let _ = writeln!(
        out,
        "    {{ uint64_t _cv = {callee_expr}, _tv = {this_expr}, _cret = ETAG_UNDEFINED;"
    );
    let use_inline_leaf = !ctx.use_ool_helpers && (1..=4).contains(&argc);
    if argc > 0 && !use_inline_leaf {
        let _ = writeln!(out, "      uint64_t _ca[{argc}] = {{ {} }};", arg_exprs.join(", "));
    }
    let arg_ptr = if argc == 0 { "NULL" } else { "_ca" };
    let _ = writeln!(out, "      int _fl_hit = 0, _is_nat = 0;");
    if argc <= 3 {
        let a0 = arg_exprs.first().map(String::as_str).unwrap_or("ETAG_UNDEFINED");
        let a1 = arg_exprs.get(1).map(String::as_str).unwrap_or("ETAG_UNDEFINED");
        let a2 = arg_exprs.get(2).map(String::as_str).unwrap_or("ETAG_UNDEFINED");
        if let Some(lid) = hint.filter(|id| ctx.hints.dispatch_leaf_set.contains(id)) {
            let _ = writeln!(out, "      if (__builtin_expect((budget > 1u) & ((_cv & PTAG_MASK) == PTAG_OBJECT), 1)) {{");
            let _ = writeln!(out, "          const uint8_t *_fcl = cage + (uint32_t)_cv; uint64_t _fcw; memcpy(&_fcw, _fcl, 8); uint32_t _fcm; memcpy(&_fcm, _fcl + 20, 4);");
            let _ = writeln!(out, "          if (__builtin_expect((uint8_t)_fcw == CELL_CLOSURE && (uint32_t)(_fcw >> 32) == {lid}u && _fcm == vm->cur_module_id && vm->aot_depth < IBEX_AOT_MAX_DEPTH && fp + 1 < vm->frames_end && (size_t)(vm->reg_stack_end - (fp->regs + fp->num_regs)) >= 24u && vm->funcs[{lid}u].aot_fn == {prefix}_fn_{lid}, 1)) {{");
            let _ = write!(out, "              if (__builtin_expect({prefix}_fast_leaf_{lid}(vm, cage, (uint32_t)_cv, vm->funcs[{lid}u].ics, _tv, {a0}, {a1}, {a2}, &_cret), 1)) {{ --budget; _fl_hit = 1;");
            emit_dv_invalidate(out, &ctx.dv_plan, inst_idx);
            emit_glicm_invalidate(out, &ctx.glicm_plan, inst_idx);
            emit_ta_invalidate(out, &ctx.ta_plan, inst_idx);
            let _ = writeln!(out, " }}");
            let _ = writeln!(out, "          }}");
            let _ = writeln!(out, "      }}");
        } else if hint.is_none() && ctx.has_dispatch_leaves {
            let _ = writeln!(out, "      if (__builtin_expect((budget > 1u) & ((_cv & PTAG_MASK) == PTAG_OBJECT), 1)) {{");
            let _ = writeln!(out, "          uint64_t _fcw; memcpy(&_fcw, cage + (uint32_t)_cv, 8);");
            let _ = write!(out, "          if (__builtin_expect((uint8_t)_fcw == CELL_CLOSURE && {prefix}_IS_LEAF((uint32_t)(_fcw >> 32)) && {prefix}_try_fast_leaf_call(vm, cage, fp, _cv, _tv, {a0}, {a1}, {a2}, &_cret), 0)) {{ --budget; _fl_hit = 1;");
            emit_dv_invalidate(out, &ctx.dv_plan, inst_idx);
            emit_glicm_invalidate(out, &ctx.glicm_plan, inst_idx);
            emit_ta_invalidate(out, &ctx.ta_plan, inst_idx);
            let _ = writeln!(out, " }}");
            let _ = writeln!(out, "      }}");
        }
    }
    // @ref LLP 0007.006#1-aot-inline-leaf-calls-monomorphic-getbyid-and-ctz-dead-register-clearing — arity-specialized inline CapFast/Math leaf on normal functions
    if use_inline_leaf {
        let _ = writeln!(
            out,
            "      if (!_fl_hit && (_cv & PTAG_MASK) == PTAG_OBJECT && cage[(uint32_t)_cv] == CELL_NATIVE_FN) {{ _is_nat = 1; _fl_hit = ibex_aot_call_leaf_{argc}(vm, cage, _cv, _tv, {}, &_cret); }}",
            arg_exprs.join(", ")
        );
    } else {
        let _ = writeln!(
            out,
            "      if (!_fl_hit && (_cv & PTAG_MASK) == PTAG_OBJECT && cage[(uint32_t)_cv] == CELL_NATIVE_FN) {{ _is_nat = 1; _fl_hit = ibex_try_call_native_or_cap_fast(vm, cage, _cv, _tv, {arg_ptr}, {argc}u, &_cret); }}"
        );
    }
    let fl_likely = hint.is_some_and(|id| ctx.hints.dispatch_leaf_set.contains(&id));
    let miss_expect = if fl_likely { 0 } else { 1 };
    let _ = writeln!(out, "      if (__builtin_expect(!_fl_hit, {miss_expect})) {{");
    if use_inline_leaf {
        let _ = writeln!(out, "      uint64_t _ca[{argc}] = {{ {} }};", arg_exprs.join(", "));
    }
    let _ = write!(out, "      ");
    ctx.spill(out, live_after, pc);
    let _ = writeln!(out, "\n      if (_is_nat) {{");
    let _ = writeln!(out, "          _cret = ibex_aot_call_native_or_hof(vm, _cv, _tv, {arg_ptr}, {argc}u);");
    let _ = writeln!(out, "          RELOAD_BUDGET(); if (__builtin_expect(vm->status != DISPATCH_OK, 0)) {{ if (vm->status == DISPATCH_THROW) {{ AOT_THROW_AT({pc}u); }} SAVE_BUDGET(); return vm->status; }}");
    let _ = writeln!(out, "      }} else {{");
    let _ = writeln!(out, "          int32_t _cst = {prefix}_compact_call(vm, fp, fm, {pc}u, {post_pc}u, _cv, _tv, {arg_ptr}, {argc}u, {dst}u, &_cret);");
    let _ = writeln!(out, "          if (__builtin_expect(_cst == DISPATCH_BUDGET, 0)) return DISPATCH_BUDGET;");
    let _ = writeln!(out, "          RELOAD_BUDGET(); if (__builtin_expect(_cst != DISPATCH_OK, 0)) {{ if (_cst == DISPATCH_THROW) {{ AOT_THROW_AT({pc}u); }} SAVE_BUDGET(); return _cst; }}");
    let _ = writeln!(out, "      }}");
    let _ = write!(out, "      ");
    ctx.reload(out, live_after);
    emit_dv_invalidate(out, &ctx.dv_plan, inst_idx);
    emit_glicm_invalidate(out, &ctx.glicm_plan, inst_idx);
    emit_ta_invalidate(out, &ctx.ta_plan, inst_idx);
    let _ = writeln!(out, " }} r{dst} = _cret; }}");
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
    let hint = resolve_call_hint(ctx, inst_idx, base);
    if ctx.compact_calls && argc <= 4 {
        let arg_exprs: Vec<String> = (0..argc)
            .map(|i| format!("r{}", (base as usize) + 2 + (i as usize)))
            .collect();
        emit_compact_call_site(
            out,
            ctx,
            inst_idx,
            pc,
            post_pc,
            dst,
            &format!("r{base}"),
            &format!("r{this_r}"),
            &arg_exprs,
            live_after,
            hint,
        );
        return;
    }
    let _ = writeln!(out, "    {{ int _called = 0; uint64_t _cv = r{base};");
    let _ = writeln!(out, "      if (__builtin_expect((_cv & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
    let _ = writeln!(out, "          uint8_t *_cl = cage + (uint32_t)_cv; uint64_t _cw0; memcpy(&_cw0, _cl, 8);");
    let _ = writeln!(out, "          if (__builtin_expect(((uint32_t)_cw0 & 0xffu) == CELL_CLOSURE, 1)) {{");
    let _ = writeln!(out, "              uint32_t _cl_mod; memcpy(&_cl_mod, _cl + 20, 4);");
    let _ = writeln!(out, "              if (__builtin_expect(_cl_mod == vm->cur_module_id, 1)) {{");
    let _ = writeln!(out, "              uint32_t _cfid = (uint32_t)(_cw0 >> 32);");
    let hint_leaf = hint.filter(|id| ctx.hints.dispatch_leaf_set.contains(id));
    let hint_is_non_leaf = hint.is_some() && hint_leaf.is_none();
    let use_inline_fl = !hint_is_non_leaf
        && !fast_leaves.is_empty()
        && fast_leaves.len() <= 2
        && argc <= 3;
    let use_dispatch_fl = !hint_is_non_leaf && !use_inline_fl && ctx.has_dispatch_leaves && argc <= 3;
    if (hint_leaf.is_some() && argc <= 3) || use_inline_fl || use_dispatch_fl {
        let a0 = if argc >= 1 { format!("r{}", base + 2) } else { "ETAG_UNDEFINED".to_owned() };
        let a1 = if argc >= 2 { format!("r{}", base + 3) } else { "ETAG_UNDEFINED".to_owned() };
        let a2 = if argc >= 3 { format!("r{}", base + 4) } else { "ETAG_UNDEFINED".to_owned() };
        let _ = writeln!(out, "              if (__builtin_expect((budget > 1u) & (vm->aot_depth < IBEX_AOT_MAX_DEPTH) & (fp + 1 < vm->frames_end) & ((size_t)(vm->reg_stack_end - (fp->regs + fp->num_regs)) >= 24u), 1)) {{");
        let _ = writeln!(out, "                  uint64_t _fl_ret = ETAG_UNDEFINED;");
        if let Some(lid) = hint_leaf {
            let _ = writeln!(out, "                  if (__builtin_expect(_cfid == {lid}u && vm->funcs[{lid}u].aot_fn == {prefix}_fn_{lid} && {prefix}_fast_leaf_{lid}(vm, cage, (uint32_t)_cv, vm->funcs[{lid}u].ics, r{this_r}, {a0}, {a1}, {a2}, &_fl_ret), 1)) {{ --budget; r{dst} = _fl_ret; _called = 1; }}");
        } else if use_inline_fl {
            let _ = writeln!(out, "                  switch (_cfid) {{");
            for &lid in fast_leaves {
                let _ = writeln!(
                    out,
                    "                      case {lid}u: {{ FuncExecMeta *_lfm = &vm->funcs[{lid}u]; if (__builtin_expect(_lfm->aot_fn == {prefix}_fn_{lid} && {prefix}_fast_leaf_{lid}(vm, cage, (uint32_t)_cv, _lfm->ics, r{this_r}, {a0}, {a1}, {a2}, &_fl_ret), 1)) {{ --budget; r{dst} = _fl_ret; _called = 1; }} }} break;"
                );
            }
            let _ = writeln!(out, "                      default: break;");
            let _ = writeln!(out, "                  }}");
        } else {
            let _ = writeln!(out, "                  if (__builtin_expect({prefix}_IS_LEAF(_cfid), 0) && {prefix}_dispatch_fast_leaf(vm, cage, _cfid, (uint32_t)_cv, r{this_r}, {a0}, {a1}, {a2}, &_fl_ret)) {{ --budget; r{dst} = _fl_ret; _called = 1; }}");
        }
        let _ = writeln!(out, "              }}");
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
        let _ = writeln!(out, "              if ({argc}u < (uint32_t)_nregs) {prefix}_ool_fill_undef(_nr, {argc}u, _nregs);");
    } else {
        let _ = writeln!(out, "              for (uint32_t _i = 0; _i < {argc}u; _i++) _nr[_i] = fp->regs[{base}u + 2u + _i];");
        let _ = writeln!(out, "              if ({argc}u < (uint32_t)_nregs) {prefix}_ool_fill_undef(_nr, {argc}u, _nregs);");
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
    if let Some(kid) = hint {
        let _ = writeln!(out, "              if (__builtin_expect(_cfid == {kid}u && _cfm->aot_fn == {prefix}_fn_{kid}, 1)) {{ vm->aot_depth++; _cst = {prefix}_fn_{kid}(vm, _nxt, &_cret); vm->aot_depth--; }}");
        let _ = writeln!(out, "              else if (__builtin_expect(_cfm->aot_fn != NULL, 1)) {{ vm->aot_depth++; _cst = _cfm->aot_fn(vm, _nxt, &_cret); vm->aot_depth--; }}");
    } else {
        let _ = writeln!(out, "              if (__builtin_expect(_cfm->aot_fn != NULL, 1)) {{ vm->aot_depth++; _cst = _cfm->aot_fn(vm, _nxt, &_cret); vm->aot_depth--; }}");
    }
    let _ = writeln!(out, "              else {{ _cst = ibex_aot_dispatch_interpreted(vm, _nxt, _cfid, &_cret); }}");
    let _ = writeln!(out, "              if (__builtin_expect(_cst == DISPATCH_BUDGET, 0)) return DISPATCH_BUDGET;");
    let _ = writeln!(out, "              budget = vm->fuel_budget_left; vm->fp = fp;");
    let _ = writeln!(out, "              if (__builtin_expect(_cst != DISPATCH_OK, 0)) {{ if (_cst == DISPATCH_THROW) {{ AOT_THROW_AT({pc}u); }} SAVE_BUDGET(); return _cst; }}");
    let _ = write!(out, "              ");
    ctx.reload(out, live_after);
    out.push('\n');
    let _ = writeln!(out, "              r{dst} = _cret; _called = 1;");
    let _ = writeln!(out, "              }}");
    if (hint_leaf.is_some() && argc <= 3) || use_inline_fl || use_dispatch_fl {
        let _ = writeln!(out, "              }}");
    }
    emit_dv_invalidate(out, &ctx.dv_plan, inst_idx);
    emit_glicm_invalidate(out, &ctx.glicm_plan, inst_idx);
    emit_ta_invalidate(out, &ctx.ta_plan, inst_idx);
    let _ = writeln!(out, "              }}");
    if argc <= 4 {
        let _ = writeln!(out, "          }} else if (((uint32_t)_cw0 & 0xffu) == CELL_NATIVE_FN) {{");
        let _ = writeln!(out, "              uint32_t _nbid = (uint32_t)(_cw0 >> 32); uint64_t _nret = ETAG_UNDEFINED;");
        let arg_ptr = if argc == 0 {
            "NULL"
        } else {
            let nvals: Vec<String> = (0..argc).map(|i| format!("r{}", (base as usize) + 2 + (i as usize))).collect();
            let _ = writeln!(out, "              uint64_t _na[{argc}] = {{ {} }};", nvals.join(", "));
            "_na"
        };
        let _ = writeln!(out, "              if (_nbid == 7u) {{ if (ibex_try_call_cap_fast(vm, _cl, _cw0, {arg_ptr}, {argc}u, &_nret)) {{ r{dst} = _nret; _called = 1; }} }}");
        let _ = writeln!(out, "              else if ((_nbid >= 424u && _nbid <= 431u) || (_nbid >= 434u && _nbid <= 441u)) {{ if (ibex_try_call_dataview_fast(vm, cage, _nbid, r{this_r}, {arg_ptr}, {argc}u, &_nret)) {{ r{dst} = _nret; _called = 1; }} }}");
        if argc <= 3 {
            let _ = writeln!(out, "              else if (_nbid != 459u) {{ if (ibex_try_call_native_fast(vm, cage, _nbid, r{this_r}, {arg_ptr}, {argc}u, &_nret)) {{ r{dst} = _nret; _called = 1; }} }}");
        }
    }
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }}");
    let _ = writeln!(out, "      if (__builtin_expect(!_called, 0)) {{");
    let _ = write!(out, "          ");
    ctx.spill(out, live_in, pc);
    let _ = writeln!(out, " SAVE_BUDGET();");
    let _ = writeln!(out, "          uint64_t _cret = ibex_aot_call_native_or_hof(vm, _cv, fp->regs[{this_r}u], &fp->regs[{base}u + 2u], {argc}u);");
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
    hint: Option<u32>,
) {
    let prefix = ctx.prefix;
    let fast_leaves = ctx.fast_leaves;
    let post_pc = pc + len;
    let argc = args.len();
    if ctx.compact_calls && argc <= 4 {
        let arg_exprs: Vec<String> = args.iter().map(|r| format!("r{r}")).collect();
        emit_compact_call_site(
            out,
            ctx,
            inst_idx,
            pc,
            post_pc,
            dst,
            callee_expr,
            this_expr,
            &arg_exprs,
            live_after,
            hint,
        );
        return;
    }
    let _ = writeln!(out, "    {{ int _called = 0; uint64_t _cv = {callee_expr}, _tv = {this_expr};");
    let _ = writeln!(out, "      if (__builtin_expect((_cv & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
    let _ = writeln!(out, "          uint8_t *_cl = cage + (uint32_t)_cv; uint64_t _cw0; memcpy(&_cw0, _cl, 8);");
    let _ = writeln!(out, "          if (__builtin_expect(((uint32_t)_cw0 & 0xffu) == CELL_CLOSURE, 1)) {{");
    let _ = writeln!(out, "              uint32_t _cl_mod; memcpy(&_cl_mod, _cl + 20, 4);");
    let _ = writeln!(out, "              if (__builtin_expect(_cl_mod == vm->cur_module_id, 1)) {{");
    let _ = writeln!(out, "              uint32_t _cfid = (uint32_t)(_cw0 >> 32);");
    let hint_leaf = hint.filter(|id| ctx.hints.dispatch_leaf_set.contains(id));
    let hint_is_non_leaf = hint.is_some() && hint_leaf.is_none();
    let use_inline_fl = !hint_is_non_leaf && !fast_leaves.is_empty() && fast_leaves.len() <= 2;
    let use_dispatch_fl = !hint_is_non_leaf && !use_inline_fl && ctx.has_dispatch_leaves;
    if hint_leaf.is_some() || use_inline_fl || use_dispatch_fl {
        let a0 = args.first().map(|r| format!("r{r}")).unwrap_or_else(|| "ETAG_UNDEFINED".to_owned());
        let a1 = args.get(1).map(|r| format!("r{r}")).unwrap_or_else(|| "ETAG_UNDEFINED".to_owned());
        let a2 = args.get(2).map(|r| format!("r{r}")).unwrap_or_else(|| "ETAG_UNDEFINED".to_owned());
        let _ = writeln!(out, "              if (__builtin_expect((budget > 1u) & (vm->aot_depth < IBEX_AOT_MAX_DEPTH) & (fp + 1 < vm->frames_end) & ((size_t)(vm->reg_stack_end - (fp->regs + fp->num_regs)) >= 24u), 1)) {{");
        let _ = writeln!(out, "                  uint64_t _fl_ret = ETAG_UNDEFINED;");
        if let Some(lid) = hint_leaf {
            let _ = writeln!(out, "                  if (__builtin_expect(_cfid == {lid}u && vm->funcs[{lid}u].aot_fn == {prefix}_fn_{lid} && {prefix}_fast_leaf_{lid}(vm, cage, (uint32_t)_cv, vm->funcs[{lid}u].ics, _tv, {a0}, {a1}, {a2}, &_fl_ret), 1)) {{ --budget; r{dst} = _fl_ret; _called = 1; }}");
        } else if use_inline_fl {
            let _ = writeln!(out, "                  switch (_cfid) {{");
            for &lid in fast_leaves {
                let _ = writeln!(
                    out,
                    "                      case {lid}u: {{ FuncExecMeta *_lfm = &vm->funcs[{lid}u]; if (__builtin_expect(_lfm->aot_fn == {prefix}_fn_{lid} && {prefix}_fast_leaf_{lid}(vm, cage, (uint32_t)_cv, _lfm->ics, _tv, {a0}, {a1}, {a2}, &_fl_ret), 1)) {{ --budget; r{dst} = _fl_ret; _called = 1; }} }} break;"
                );
            }
            let _ = writeln!(out, "                      default: break;");
            let _ = writeln!(out, "                  }}");
        } else {
            let _ = writeln!(out, "                  if (__builtin_expect({prefix}_IS_LEAF(_cfid), 0) && {prefix}_dispatch_fast_leaf(vm, cage, _cfid, (uint32_t)_cv, _tv, {a0}, {a1}, {a2}, &_fl_ret)) {{ --budget; r{dst} = _fl_ret; _called = 1; }}");
        }
        let _ = writeln!(out, "              }}");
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
    let _ = writeln!(out, "              if ({argc}u < (uint32_t)_nregs) {prefix}_ool_fill_undef(_nr, {argc}u, _nregs);");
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
    if let Some(kid) = hint {
        let _ = writeln!(out, "              if (__builtin_expect(_cfid == {kid}u && _cfm->aot_fn == {prefix}_fn_{kid}, 1)) {{ vm->aot_depth++; _cst = {prefix}_fn_{kid}(vm, _nxt, &_cret); vm->aot_depth--; }}");
        let _ = writeln!(out, "              else if (__builtin_expect(_cfm->aot_fn != NULL, 1)) {{ vm->aot_depth++; _cst = _cfm->aot_fn(vm, _nxt, &_cret); vm->aot_depth--; }}");
    } else {
        let _ = writeln!(out, "              if (__builtin_expect(_cfm->aot_fn != NULL, 1)) {{ vm->aot_depth++; _cst = _cfm->aot_fn(vm, _nxt, &_cret); vm->aot_depth--; }}");
    }
    let _ = writeln!(out, "              else {{ _cst = ibex_aot_dispatch_interpreted(vm, _nxt, _cfid, &_cret); }}");
    let _ = writeln!(out, "              if (__builtin_expect(_cst == DISPATCH_BUDGET, 0)) return DISPATCH_BUDGET;");
    let _ = writeln!(out, "              budget = vm->fuel_budget_left; vm->fp = fp;");
    let _ = writeln!(out, "              if (__builtin_expect(_cst != DISPATCH_OK, 0)) {{ if (_cst == DISPATCH_THROW) {{ AOT_THROW_AT({pc}u); }} SAVE_BUDGET(); return _cst; }}");
    let _ = write!(out, "              ");
    ctx.reload(out, live_after);
    out.push('\n');
    let _ = writeln!(out, "              r{dst} = _cret; _called = 1;");
    let _ = writeln!(out, "              }}");
    if hint_leaf.is_some() || use_inline_fl || use_dispatch_fl {
        let _ = writeln!(out, "              }}");
    }
    emit_dv_invalidate(out, &ctx.dv_plan, inst_idx);
    emit_glicm_invalidate(out, &ctx.glicm_plan, inst_idx);
    emit_ta_invalidate(out, &ctx.ta_plan, inst_idx);
    let _ = writeln!(out, "              }}");
    if argc <= 4 {
        let _ = writeln!(out, "          }} else if (((uint32_t)_cw0 & 0xffu) == CELL_NATIVE_FN) {{");
        let _ = writeln!(out, "              uint32_t _nbid = (uint32_t)(_cw0 >> 32); uint64_t _nret = ETAG_UNDEFINED;");
        let arg_ptr = if argc == 0 {
            "NULL"
        } else {
            let nvals: Vec<String> = args.iter().map(|r| format!("r{r}")).collect();
            let _ = writeln!(out, "              uint64_t _na[{argc}] = {{ {} }};", nvals.join(", "));
            "_na"
        };
        let _ = writeln!(out, "              if (_nbid == 7u) {{ if (ibex_try_call_cap_fast(vm, _cl, _cw0, {arg_ptr}, {argc}u, &_nret)) {{ r{dst} = _nret; _called = 1; }} }}");
        let _ = writeln!(out, "              else if ((_nbid >= 424u && _nbid <= 431u) || (_nbid >= 434u && _nbid <= 441u)) {{ if (ibex_try_call_dataview_fast(vm, cage, _nbid, _tv, {arg_ptr}, {argc}u, &_nret)) {{ r{dst} = _nret; _called = 1; }} }}");
        if argc <= 3 {
            let _ = writeln!(out, "              else if (_nbid != 459u) {{ if (ibex_try_call_native_fast(vm, cage, _nbid, _tv, {arg_ptr}, {argc}u, &_nret)) {{ r{dst} = _nret; _called = 1; }} }}");
        }
    }
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }}");
    let _ = writeln!(out, "      if (__builtin_expect(!_called, 0)) {{");
    let _ = write!(out, "          ");
    ctx.spill(out, live_in, pc);
    let _ = writeln!(out, " SAVE_BUDGET();");
    if argc == 0 {
        let _ = writeln!(out, "          uint64_t _cret = ibex_aot_call_native_or_hof(vm, _cv, _tv, NULL, 0u);");
    } else {
        let vals: Vec<String> = args.iter().map(|r| format!("r{r}")).collect();
        let _ = writeln!(out, "          uint64_t _ab[{argc}] = {{ {} }};", vals.join(", "));
        let _ = writeln!(out, "          uint64_t _cret = ibex_aot_call_native_or_hof(vm, _cv, _tv, _ab, {argc}u);");
    }
    let _ = write!(out, "          budget = vm->fuel_budget_left; ");
    ctx.check_slow(out, inst_idx, pc, live_after);
    let _ = writeln!(out, " r{dst} = _cret;");
    let _ = writeln!(out, "      }} }}");
}
