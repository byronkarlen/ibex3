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
use crate::loop_opt::{canonical_f64_bits, emit_counted_loop};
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

struct EmitCtx<'a> {
    view: &'a ModuleView<'a>,
    fa: &'a FuncAnalysis,
    prefix: &'a str,
    pure_leaves: &'a [u32],
    frame_backed: bool,
    use_ool_helpers: bool,
    compact_ics: bool,
}

impl EmitCtx<'_> {
    /// Emit a liveness-filtered spill of `regs` to `fp->regs`, clear dead slots for precise GC,
    /// and publish `vm->fp` / `vm->cur_ip`.
    fn spill(&self, out: &mut String, regs: RegSet, pc: usize) {
        let nregs = self.fa.meta.num_regs as usize;
        if self.frame_backed {
            let keep = regs.union(self.fa.live_in_at_pc(pc));
            if RegSet::all_below(nregs).difference(keep).is_empty() {
                let _ = write!(out, "vm->fp = fp; vm->cur_ip = fm->code + {pc}u;");
            } else {
                out.push_str("{ ");
                emit_clear_dead(out, "fp->regs", nregs, keep, self.prefix);
                let _ = write!(out, "vm->fp = fp; vm->cur_ip = fm->code + {pc}u; }}");
            }
        } else if nregs == 0 {
            let _ = write!(out, "vm->fp = fp; vm->cur_ip = fm->code + {pc}u;");
        } else {
            out.push_str("{ uint64_t *_sr = fp->regs; ");
            for r in regs.iter() {
                let _ = write!(out, "_sr[{r}] = r{r}; ");
            }
            emit_clear_dead(out, "_sr", nregs, regs, self.prefix);
            let _ = write!(out, "vm->fp = fp; vm->cur_ip = fm->code + {pc}u; }}");
        }
    }

    /// Emit a liveness-filtered reload of `regs` from `fp->regs` (plus `cage` if needed).
    fn reload(&self, out: &mut String, regs: RegSet) {
        if self.frame_backed || regs.is_empty() {
            if self.fa.needs_cage { out.push_str("cage = vm->cage_base;"); }
        } else {
            out.push_str("{ const uint64_t *_rr = fp->regs; ");
            for r in regs.iter() { let _ = write!(out, "r{r} = _rr[{r}]; "); }
            if self.fa.needs_cage { out.push_str("cage = vm->cage_base; "); }
            out.push('}');
        }
    }

    /// Check slow-path status BEFORE reloading so `L_aot_throw` edges carry zero live scalar PHIs.
    fn check_slow(&self, out: &mut String, pc: usize, regs: RegSet) {
        let _ = write!(out, "{{ if (__builtin_expect(vm->status != DISPATCH_OK, 0)) {{ if (vm->status == DISPATCH_THROW) {{ AOT_THROW_AT({pc}u); }} SAVE_BUDGET(); return vm->status; }} ");
        self.reload(out, regs);
        out.push_str(" }");
    }

    fn to_num(&self, out: &mut String, out_d: &str, reg: u8, pc: usize, live: RegSet) {
        let _ = write!(out, "if (__builtin_expect(r{reg} < FIRST_TAG_BITS, 1)) {{ {out_d} = u64_to_f64(r{reg}); }} else {{ uint64_t _tnv = r{reg}; ");
        self.spill(out, live, pc);
        let _ = write!(out, " {out_d} = ibex_slow_to_number(vm, _tnv); ");
        self.check_slow(out, pc, live);
        out.push_str(" }");
    }

    fn pack_sv(&self, out: &mut String, out_sv: &str, val_reg: u8, pc: usize, live: RegSet) {
        let _ = write!(out, "if (__builtin_expect(!try_pack_sv_fast(vm, cage, r{val_reg}, &({out_sv})), 0)) {{ ");
        self.spill(out, live, pc);
        let _ = write!(out, " {out_sv} = ibex_slow_box_double(vm, u64_to_f64(r{val_reg})); ");
        self.check_slow(out, pc, live);
        out.push_str(" }");
    }

    /// Emit a slow-path call that spills `live`, executes `call_stmt`, checks status & reloads `live`,
    /// and executes `assign_stmt` (e.g. `"r0 = _r;"`).
    fn slow_assign(
        &self,
        out: &mut String,
        pc: usize,
        live: RegSet,
        call_stmt: &str,
        assign_stmt: &str,
    ) {
        self.spill(out, live, pc);
        let _ = write!(out, " {call_stmt} ");
        self.check_slow(out, pc, live);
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
            "if (__builtin_expect(--budget == 0u, 0)) {{ vm->fp = fp; vm->cur_ip = fm->code + {target_pc}u; budget = ibex_slow_budget(vm); if (__builtin_expect(budget == 0u, 0)) {{ "
        );
        self.spill(out, live_at_target, target_pc);
        out.push_str(" vm->paused_regs = fp->regs; vm->paused_ics = fm->ics; vm->fuel_budget_left = 0u; return DISPATCH_BUDGET; } }");
    }
}

/// Emit an always-inline pure-leaf helper for zero-frame-overhead calls from AOT callers.
pub fn emit_pure_leaf_helper(
    out: &mut String,
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
    prefix: &str,
) {
    let fn_id = fa.fn_id;
    let nregs = fa.meta.num_regs as usize;
    let _ = writeln!(
        out,
        "static __attribute__((always_inline)) inline uint64_t {prefix}_leaf_{fn_id}(VmState *vm, uint64_t this_v, uint64_t a0, uint64_t a1, uint64_t a2) {{"
    );
    let _ = writeln!(out, "    (void)vm; (void)this_v; (void)a0; (void)a1; (void)a2;");
    for r in 0..nregs {
        let init = match r {
            0 => "a0",
            1 => "a1",
            2 => "a2",
            _ => "ETAG_UNDEFINED",
        };
        let _ = writeln!(out, "    uint64_t r{r} = {init};");
    }
    for inst in &fa.insts {
        if fa.label_pcs.contains(&inst.pc) {
            let _ = writeln!(out, "L_pc_{}: ;", inst.pc);
        }
        match inst.op {
            DecodedOp::Ret(reg) => {
                let _ = writeln!(out, "    return r{reg};");
            }
            DecodedOp::RetUndef => {
                let _ = writeln!(out, "    return ETAG_UNDEFINED;");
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
                let bits = canonical_f64_bits(view.const_f64(idx).unwrap_or(f64::NAN));
                let _ = writeln!(out, "    r{dst} = UINT64_C(0x{bits:016x});");
            }
            DecodedOp::LoadGlobal(dst) => {
                let _ = writeln!(out, "    r{dst} = PTAG_OBJECT | (uint64_t)vm->global_obj;");
            }
            DecodedOp::LoadThis(dst) => {
                let _ = writeln!(out, "    r{dst} = this_v;");
            }
            DecodedOp::Jmp { target } | DecodedOp::Jmp32 { target } => {
                let _ = writeln!(out, "    goto L_pc_{target};");
            }
            _ => unreachable!("unexpected op in pure leaf helper"),
        }
    }
    let _ = writeln!(out, "    return ETAG_UNDEFINED;");
    let _ = writeln!(out, "}}\n");
}

pub fn emit_function(
    out: &mut String,
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
    prefix: &str,
    pure_leaves: &[u32],
) {
    let fn_id = fa.fn_id;
    let nregs = fa.meta.num_regs as usize;
    let has_handlers = !fa.handlers.is_empty();
    let is_cold = !fa.has_loops && fa.meta.code_len > 256;
    let cold_attr = if is_cold { "__attribute__((cold)) " } else { "" };
    let _ = writeln!(
        out,
        "static {cold_attr}int32_t {prefix}_fn_{fn_id}(VmState *vm, CallFrame *fp, uint64_t *out_ret) {{"
    );

    let frame_backed = nregs > SCALAR_PROMOTE_MAX_REGS || fa.label_pcs.len() > 32;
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

    // Function-local SAVE_BUDGET / AOT_THROW_AT macros (spills/reloads are emitted liveness-filtered).
    if fa.needs_budget {
        let _ = writeln!(out, "#define SAVE_BUDGET() do {{ vm->fuel_budget_left = budget; }} while (0)");
    } else {
        let _ = writeln!(out, "#define SAVE_BUDGET() do {{}} while (0)");
    }
    if has_handlers {
        let _ = writeln!(out, "#define AOT_THROW_AT(pc_u32) do {{ throw_pc = (pc_u32); goto L_aot_throw; }} while (0)");
    } else {
        let _ = writeln!(out, "#define AOT_THROW_AT(pc_u32) do {{ (void)(pc_u32); SAVE_BUDGET(); return DISPATCH_THROW; }} while (0)");
    }

    let ctx = EmitCtx {
        view,
        fa,
        prefix,
        pure_leaves,
        frame_backed,
        use_ool_helpers,
        compact_ics: fa.label_pcs.len() > 32 || fa.meta.code_len > 8192,
    };

    for (inst_idx, inst) in fa.insts.iter().enumerate() {
        let pc = inst.pc;
        if fa.label_pcs.contains(&pc) {
            let _ = writeln!(out, "L_pc_{pc}: ;");
        }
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
            let _ = writeln!(out, "        }} goto L_pc_{hpc};");
        }
        let _ = writeln!(out, "        default: SAVE_BUDGET(); return DISPATCH_THROW;");
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out, "}}");
    }

    let _ = writeln!(out, "#undef SAVE_BUDGET");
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
            ctx.slow_assign(out, pc, live_after, &format!("uint64_t _r = ibex_slow_load_str(vm, {sid}u);"), &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }} }}");
        }
        DecodedOp::LoadGlobal(dst) => {
            let _ = writeln!(out, "    r{dst} = PTAG_OBJECT | (uint64_t)vm->global_obj;");
        }
        DecodedOp::LoadThis(dst) => {
            let _ = writeln!(out, "    r{dst} = fp->this_val;");
        }

        DecodedOp::Add { dst, a, b } => {
            let _ = writeln!(out, "    if (__builtin_expect((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS), 1)) {{");
            let _ = writeln!(out, "        r{dst} = f64_to_u64(u64_to_f64(r{a}) + u64_to_f64(r{b}));");
            let _ = writeln!(out, "    }} else {{");
            let _ = writeln!(out, "        int _done = 0;");
            let _ = writeln!(out, "        if (((r{a} & PTAG_MASK) == PTAG_STRING) & ((r{b} & PTAG_MASK) == PTAG_STRING) & !vm->gc_stress) {{");
            let _ = writeln!(out, "            uint8_t *_pa = cage + (uint32_t)r{a}, *_pb = cage + (uint32_t)r{b};");
            let _ = writeln!(out, "            uint32_t _ma, _mb; memcpy(&_ma, _pa, 4); memcpy(&_mb, _pb, 4);");
            let _ = writeln!(out, "            if ((_ma & 0x05ffu) == CELL_STRING_INLINE && (_mb & 0x05ffu) == CELL_STRING_INLINE) {{");
            let _ = writeln!(out, "                uint32_t _la, _lb; memcpy(&_la, _pa + 12, 4); memcpy(&_lb, _pb + 12, 4);");
            let _ = writeln!(out, "                uint32_t _tot = _la + _lb, _sz = (16u + _tot + 7u) & ~7u;");
            let _ = writeln!(out, "                if (_tot <= 64u && vm->nursery_ptr + _sz <= vm->nursery_end) {{");
            let _ = writeln!(out, "                    uint32_t _off = vm->nursery_ptr; vm->nursery_ptr = _off + _sz;");
            let _ = writeln!(out, "                    uint8_t *_d = cage + _off;");
            let _ = writeln!(out, "                    uint64_t _h0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)_tot << 32), _h1 = (uint64_t)_tot << 32;");
            let _ = writeln!(out, "                    memcpy(_d, &_h0, 8); memcpy(_d + 8, &_h1, 8);");
            let _ = writeln!(out, "                    if (_la > 0u) memcpy(_d + 16, _pa + 16, _la);");
            let _ = writeln!(out, "                    if (_lb > 0u) memcpy(_d + 16 + _la, _pb + 16, _lb);");
            let _ = writeln!(out, "                    r{dst} = PTAG_STRING | (uint64_t)_off; _done = 1;");
            let _ = writeln!(out, "                }}");
            let _ = writeln!(out, "            }}");
            let _ = writeln!(out, "        }}");
            let _ = write!(out, "        if (!_done) {{ ");
            ctx.slow_assign(out, pc, live_after, &format!("uint64_t _r = ibex_slow_add(vm, r{a}, r{b});"), &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }}");
            let _ = writeln!(out, "    }}");
        }
        DecodedOp::AddN { dst, a, b } => {
            emit_bin_arith(out, ctx, pc, dst, a, b, "+", live_in);
        }
        DecodedOp::Sub { dst, a, b } | DecodedOp::SubN { dst, a, b } => {
            emit_bin_arith(out, ctx, pc, dst, a, b, "-", live_in);
        }
        DecodedOp::Mul { dst, a, b } | DecodedOp::MulN { dst, a, b } => {
            emit_bin_arith(out, ctx, pc, dst, a, b, "*", live_in);
        }
        DecodedOp::Div { dst, a, b } | DecodedOp::DivN { dst, a, b } => {
            emit_bin_arith(out, ctx, pc, dst, a, b, "/", live_in);
        }
        DecodedOp::Mod { dst, a, b } => {
            let _ = write!(out, "    {{ double _da, _db; ");
            ctx.to_num(out, "_da", a, pc, live_in);
            out.push(' ');
            ctx.to_num(out, "_db", b, pc, live_in);
            let _ = writeln!(out, " r{dst} = f64_to_u64(fmod(_da, _db)); }}");
        }
        DecodedOp::Neg { dst, src } => {
            let _ = write!(out, "    {{ double _da; ");
            ctx.to_num(out, "_da", src, pc, live_after);
            let _ = writeln!(out, " r{dst} = f64_to_u64(-_da); }}");
        }
        DecodedOp::BitAnd { dst, a, b } => {
            let _ = write!(out, "    {{ double _da, _db; ");
            ctx.to_num(out, "_da", a, pc, live_in);
            out.push(' ');
            ctx.to_num(out, "_db", b, pc, live_in);
            let _ = writeln!(out, " r{dst} = f64_to_u64((double)(js_to_i32(_da) & js_to_i32(_db))); }}");
        }
        DecodedOp::BitOr { dst, a, b } => {
            let _ = write!(out, "    {{ double _da, _db; ");
            ctx.to_num(out, "_da", a, pc, live_in);
            out.push(' ');
            ctx.to_num(out, "_db", b, pc, live_in);
            let _ = writeln!(out, " r{dst} = f64_to_u64((double)(js_to_i32(_da) | js_to_i32(_db))); }}");
        }
        DecodedOp::BitXor { dst, a, b } => {
            let _ = write!(out, "    {{ double _da, _db; ");
            ctx.to_num(out, "_da", a, pc, live_in);
            out.push(' ');
            ctx.to_num(out, "_db", b, pc, live_in);
            let _ = writeln!(out, " r{dst} = f64_to_u64((double)(js_to_i32(_da) ^ js_to_i32(_db))); }}");
        }
        DecodedOp::BitNot { dst, src } => {
            let _ = write!(out, "    {{ double _da; ");
            ctx.to_num(out, "_da", src, pc, live_after);
            let _ = writeln!(out, " r{dst} = f64_to_u64((double)(~js_to_i32(_da))); }}");
        }
        DecodedOp::Shl { dst, a, b } => {
            let _ = write!(out, "    {{ double _da, _db; ");
            ctx.to_num(out, "_da", a, pc, live_in);
            out.push(' ');
            ctx.to_num(out, "_db", b, pc, live_in);
            let _ = writeln!(out, " r{dst} = f64_to_u64((double)(int32_t)((uint32_t)js_to_i32(_da) << ((uint32_t)js_to_i32(_db) & 31u))); }}");
        }
        DecodedOp::Shr { dst, a, b } => {
            let _ = write!(out, "    {{ double _da, _db; ");
            ctx.to_num(out, "_da", a, pc, live_in);
            out.push(' ');
            ctx.to_num(out, "_db", b, pc, live_in);
            let _ = writeln!(out, " r{dst} = f64_to_u64((double)(js_to_i32(_da) >> ((uint32_t)js_to_i32(_db) & 31u))); }}");
        }
        DecodedOp::UShr { dst, a, b } => {
            let _ = write!(out, "    {{ double _da, _db; ");
            ctx.to_num(out, "_da", a, pc, live_in);
            out.push(' ');
            ctx.to_num(out, "_db", b, pc, live_in);
            let _ = writeln!(out, " r{dst} = f64_to_u64((double)(((uint32_t)js_to_i32(_da)) >> ((uint32_t)js_to_i32(_db) & 31u))); }}");
        }
        DecodedOp::Not { dst, src } => {
            let _ = writeln!(out, "    r{dst} = inline_truthy(vm, cage, r{src}) ? ETAG_FALSE : ETAG_TRUE;");
        }
        DecodedOp::TypeOf { dst, src } => {
            let _ = writeln!(out, "    {{ uint64_t _v = r{src}; uint32_t _sid;");
            let _ = writeln!(out, "      if (_v < FIRST_TAG_BITS) _sid = vm->typeof_strs[3];");
            let _ = writeln!(out, "      else if ((_v & PTAG_MASK) == PTAG_STRING) _sid = vm->typeof_strs[4];");
            let _ = writeln!(out, "      else if ((_v & ETAG_MASK) == ETAG_BOOL) _sid = vm->typeof_strs[2];");
            let _ = writeln!(out, "      else if (_v == ETAG_UNDEFINED || _v == ETAG_EMPTY) _sid = vm->typeof_strs[0];");
            let _ = writeln!(out, "      else if (_v == ETAG_NULL) _sid = vm->typeof_strs[1];");
            let _ = writeln!(out, "      else if ((_v & PTAG_MASK) == PTAG_OBJECT) {{ uint32_t _m; memcpy(&_m, cage + (uint32_t)_v, 4); uint32_t _k = _m & 0xffu; _sid = (_k == CELL_CLOSURE || _k == CELL_NATIVE_FN || (_k == CELL_PROXY && (_m >> 16) != 0u)) ? vm->typeof_strs[7] : vm->typeof_strs[1]; }}");
            let _ = writeln!(out, "      else if ((_v & ETAG_MASK) == ETAG_SYMBOL) _sid = vm->typeof_strs[5];");
            let _ = writeln!(out, "      else if ((_v & PTAG_MASK) == PTAG_BIGINT) _sid = vm->typeof_strs[6];");
            let _ = writeln!(out, "      else _sid = vm->typeof_strs[1];");
            let _ = writeln!(out, "      r{dst} = PTAG_STRING | (uint64_t)_sid; }}");
        }
        DecodedOp::AddI8N { dst, src, imm } => {
            let _ = write!(out, "    {{ double _da; ");
            ctx.to_num(out, "_da", src, pc, live_after);
            let _ = writeln!(out, " r{dst} = f64_to_u64(_da + (double)({imm})); }}");
        }
        DecodedOp::BitAndI8N { dst, src, imm } => {
            let _ = write!(out, "    {{ double _da; ");
            ctx.to_num(out, "_da", src, pc, live_after);
            let _ = writeln!(out, " int32_t _ia = __builtin_expect(_da >= -2147483648.0 && _da <= 2147483647.0, 1) ? (int32_t)_da : js_to_i32(_da); r{dst} = f64_to_u64((double)(_ia & (int32_t)({imm}))); }}");
        }

        DecodedOp::Eq { dst, a, b } => emit_abs_eq(out, ctx, pc, dst, a, b, false, live_after),
        DecodedOp::Neq { dst, a, b } => emit_abs_eq(out, ctx, pc, dst, a, b, true, live_after),
        DecodedOp::StrictEq { dst, a, b } => emit_strict_eq(out, ctx, pc, dst, a, b, false, live_after),
        DecodedOp::StrictNeq { dst, a, b } => emit_strict_eq(out, ctx, pc, dst, a, b, true, live_after),
        DecodedOp::Lt { dst, a, b } => emit_rel_cmp(out, ctx, pc, dst, a, b, "<", "ibex_slow_lt", false, live_after),
        DecodedOp::Le { dst, a, b } => emit_rel_cmp(out, ctx, pc, dst, a, b, "<=", "ibex_slow_le", false, live_after),
        DecodedOp::Gt { dst, a, b } => emit_rel_cmp(out, ctx, pc, dst, a, b, ">", "ibex_slow_lt", true, live_after),
        DecodedOp::Ge { dst, a, b } => emit_rel_cmp(out, ctx, pc, dst, a, b, ">=", "ibex_slow_le", true, live_after),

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
            emit_jcmp(out, ctx, pc, a, b, target, "<", "ibex_slow_lt", live_after);
        }
        DecodedOp::JLeN { a, b, target } => {
            emit_jcmp(out, ctx, pc, a, b, target, "<=", "ibex_slow_le", live_after);
        }
        DecodedOp::JStrictEq { a, b, target } => emit_jstrict(out, ctx, pc, a, b, target, false, live_after),
        DecodedOp::JStrictNeq { a, b, target } => emit_jstrict(out, ctx, pc, a, b, target, true, live_after),
        DecodedOp::IncAndJLessN { ra, rb, target } => {
            let _ = writeln!(out, "    {{ double _da, _db;");
            let _ = writeln!(out, "      if (__builtin_expect((r{ra} < FIRST_TAG_BITS) & (r{rb} < FIRST_TAG_BITS), 1)) {{ _da = u64_to_f64(r{ra}) + 1.0; _db = u64_to_f64(r{rb}); }}");
            let _ = write!(out, "      else {{ ");
            ctx.to_num(out, "_da", ra, pc, live_in);
            out.push(' ');
            ctx.to_num(out, "_db", rb, pc, live_in);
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
            ctx.slow_assign(out, pc, live_after, &format!("uint64_t _r = ibex_slow_new_object(vm, {c}u);"), &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }}");
        }
        DecodedOp::NewObjectWithBuffer { dst, tid } => {
            let _ = writeln!(out, "    {{ ObjTmplEntry *_te = &vm->obj_tmpls[{tid}u];");
            let _ = writeln!(out, "      if (__builtin_expect(!vm->gc_stress && _te->ready && vm->nursery_ptr + _te->alloc_bytes <= vm->nursery_end, 1)) {{");
            let _ = writeln!(out, "          uint32_t _off = vm->nursery_ptr; vm->nursery_ptr = _off + _te->alloc_bytes;");
            let _ = writeln!(out, "          uint8_t *_p = cage + _off; uint16_t _ic = _te->inline_cap;");
            let _ = writeln!(out, "          uint32_t _m = CELL_OBJECT | ((uint32_t)_ic << 16), _z = 0u, _pr = vm->object_proto;");
            let _ = writeln!(out, "          memcpy(_p, &_m, 4); memcpy(_p + 4, &_te->shape_id, 4); memcpy(_p + 8, &_z, 4); memcpy(_p + 12, &_pr, 4);");
            let _ = writeln!(out, "          memcpy(_p + 16, _te->slots, (size_t)_ic * 4u);");
            let _ = writeln!(out, "          r{dst} = PTAG_OBJECT | (uint64_t)_off;");
            let _ = write!(out, "      }} else {{ ");
            ctx.slow_assign(out, pc, live_after, &format!("uint64_t _r = ibex_slow_new_object_buf(vm, {tid}u);"), &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }} }}");
        }
        DecodedOp::GetById { dst, obj, atom, ic } => emit_get_by_id(out, ctx, pc, dst, obj, atom, ic, live_after),
        DecodedOp::PutById { obj, val, atom, ic } => emit_put_by_id(out, ctx, pc, obj, val, atom, ic, live_in, live_after),
        DecodedOp::GetGlobalById { dst, atom, ic } => emit_get_global_by_id(out, ctx, pc, dst, atom, ic, live_after),
        DecodedOp::PutGlobalById { val, atom, ic } => emit_put_global_by_id(out, ctx, pc, val, atom, ic, live_in, live_after),
        DecodedOp::GetByVal { dst, obj, key } => emit_get_by_val(out, ctx, pc, dst, obj, key, live_after),
        DecodedOp::PutByVal { obj, key, val } => emit_put_by_val(out, ctx, pc, obj, key, val, live_in, live_after),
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
                ctx.slow_assign(out, pc, live_after, &format!("uint64_t _r = ibex_slow_new_array(vm, {c}u);"), &format!("r{dst} = _r;"));
                let _ = writeln!(out, " }}");
            } else {
                let _ = write!(out, "    {{ ");
                ctx.slow_assign(out, pc, live_after, &format!("uint64_t _r = ibex_slow_new_array(vm, {c}u);"), &format!("r{dst} = _r;"));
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
            ctx.slow_assign(out, pc, live_after, &format!("uint64_t _r = ibex_slow_new_array_buf(vm, {tid}u);"), &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }} }}");
        }
        DecodedOp::ArrayPush { arr, val } => emit_array_push(out, ctx, pc, arr, val, live_in, live_after),
        DecodedOp::GetLength { dst, obj } => {
            let _ = writeln!(out, "    {{ int _done = 0;");
            let _ = writeln!(out, "      if ((r{obj} & PTAG_MASK) == PTAG_OBJECT) {{");
            let _ = writeln!(out, "          uint8_t *_o = cage + (uint32_t)r{obj}; uint32_t _m; memcpy(&_m, _o, 4); uint32_t _k = _m & 0xffu;");
            let _ = writeln!(out, "          if (_k == CELL_ARRAY || _k == CELL_TYPED_ARRAY) {{ uint32_t _l; memcpy(&_l, _o + 4, 4); r{dst} = f64_to_u64((double)_l); _done = 1; }}");
            let _ = writeln!(out, "      }} else if ((r{obj} & PTAG_MASK) == PTAG_STRING) {{");
            let _ = writeln!(out, "          uint32_t _l; memcpy(&_l, cage + (uint32_t)r{obj} + 4, 4); r{dst} = f64_to_u64((double)_l); _done = 1;");
            let _ = writeln!(out, "      }}");
            let _ = write!(out, "      if (!_done) {{ ");
            ctx.slow_assign(out, pc, live_after, &format!("uint64_t _r = ibex_slow_get_length(vm, r{obj});"), &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }} }}");
        }
        DecodedOp::PutOwnBySlot { obj, slot, val } => {
            let _ = writeln!(out, "    {{ int _done = 0;");
            let _ = writeln!(out, "      if (__builtin_expect((r{obj} & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
            let _ = writeln!(out, "          uint32_t _m; memcpy(&_m, cage + (uint32_t)r{obj}, 4);");
            let _ = writeln!(out, "          if (__builtin_expect((_m & 0xffu) == CELL_OBJECT && {slot}u < (_m >> 16), 1)) {{");
            let _ = write!(out, "              uint32_t _sv; ");
            ctx.pack_sv(out, "_sv", val, pc, live_in);
            out.push('\n');
            let _ = writeln!(out, "              uint32_t _off = (uint32_t)r{obj};");
            let _ = writeln!(out, "              memcpy(cage + _off + 16 + (size_t){slot}u * 4u, &_sv, 4);");
            let _ = writeln!(out, "              check_write_barrier(vm, cage, _off, _sv); _done = 1;");
            let _ = writeln!(out, "          }}");
            let _ = writeln!(out, "      }}");
            let _ = write!(out, "      if (!_done) {{ ");
            ctx.slow_assign(out, pc, live_after, &format!("(void)ibex_slow_put_own_slot(vm, r{obj}, {slot}u, r{val});"), "");
            let _ = writeln!(out, " }} }}");
        }
        DecodedOp::NewObjectWithProto { dst, proto, cap } => {
            let _ = write!(out, "    {{ ");
            ctx.slow_assign(out, pc, live_after, &format!("uint64_t _r = ibex_slow_new_object_proto(vm, r{proto}, {cap}u);"), &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }}");
        }
        DecodedOp::DeleteById { dst, obj, atom } => {
            let _ = write!(out, "    {{ ");
            ctx.slow_assign(out, pc, live_after, &format!("uint32_t _r = ibex_slow_delete_by_id(vm, r{obj}, {atom}u);"), &format!("r{dst} = ETAG_BOOL | _r;"));
            let _ = writeln!(out, " }}");
        }
        DecodedOp::DeleteByVal { dst, obj, key } => {
            let _ = write!(out, "    {{ ");
            ctx.slow_assign(out, pc, live_after, &format!("uint32_t _r = ibex_slow_delete_by_val(vm, r{obj}, r{key});"), &format!("r{dst} = ETAG_BOOL | _r;"));
            let _ = writeln!(out, " }}");
        }

        DecodedOp::NewClosure { dst, fn_id, nuv } => {
            let sz = (24 + (nuv as u32) * 4 + 7) & !7;
            let _ = writeln!(out, "    if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + {sz}u <= vm->nursery_end, 1)) {{");
            let _ = writeln!(out, "        uint32_t _off = vm->nursery_ptr; vm->nursery_ptr = _off + {sz}u;");
            let _ = writeln!(out, "        uint8_t *_p = cage + _off;");
            let _ = writeln!(out, "        uint64_t _w0 = (uint64_t)(CELL_CLOSURE | ({nuv}u << 16)) | ((uint64_t){fn_id}u << 32), _w1 = (uint64_t)vm->function_proto, _w2 = 0u;");
            let _ = writeln!(out, "        memcpy(_p, &_w0, 8); memcpy(_p + 8, &_w1, 8); memcpy(_p + 16, &_w2, 8);");
            if nuv > 0 {
                let _ = writeln!(out, "        uint32_t _u = SV_UNDEFINED;");
                let _ = writeln!(out, "        for (uint32_t _i = 0; _i < {nuv}u; _i++) memcpy(_p + 24 + (size_t)_i * 4u, &_u, 4);");
            }
            let _ = writeln!(out, "        r{dst} = PTAG_OBJECT | (uint64_t)_off;");
            let _ = write!(out, "    }} else {{ ");
            ctx.slow_assign(out, pc, live_after, &format!("uint64_t _r = ibex_slow_new_closure(vm, {fn_id}u, {nuv}u);"), &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }}");
        }
        DecodedOp::SetClosureUpval { cl, idx, val } => {
            let _ = write!(out, "    {{ uint32_t _sv; ");
            ctx.pack_sv(out, "_sv", val, pc, live_in);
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
            ctx.slow_assign(out, pc, live_after, &format!("uint64_t _r = ibex_slow_new_cell(vm, r{src});"), &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }}");
        }
        DecodedOp::LoadCell { dst, cell } => {
            if ctx.use_ool_helpers {
                let _ = writeln!(out, "    r{dst} = {}_ool_load_cell(cage, r{cell});", ctx.prefix);
            } else {
                let _ = writeln!(out, "    {{ uint32_t _sv; memcpy(&_sv, cage + (uint32_t)r{cell} + 8, 4); r{dst} = unpack_sv(cage, _sv); }}");
            }
        }
        DecodedOp::StoreCell { cell, val } => {
            let _ = write!(out, "    {{ uint32_t _sv; ");
            ctx.pack_sv(out, "_sv", val, pc, live_in);
            if ctx.use_ool_helpers {
                let _ = writeln!(out, " {}_ool_store_cell(vm, cage, r{cell}, _sv); }}", ctx.prefix);
            } else {
                let _ = writeln!(out, " uint32_t _off = (uint32_t)r{cell}; memcpy(cage + _off + 8, &_sv, 4); check_write_barrier(vm, cage, _off, _sv); }}");
            }
        }
        DecodedOp::Call { dst, base, argc } => {
            emit_call(out, ctx, pc, len, dst, base, argc, live_in, live_after)
        }
        DecodedOp::Construct { dst, base, argc } => {
            let _ = write!(out, "    {{ ");
            ctx.spill(out, live_in, pc);
            let _ = write!(out, " SAVE_BUDGET(); uint64_t _r = ibex_slow_construct(vm, r{base}, &fp->regs[{base}u + 2u], {argc}u); budget = vm->fuel_budget_left; ");
            ctx.check_slow(out, pc, live_after);
            let _ = writeln!(out, " r{dst} = _r; }}");
        }
        DecodedOp::CallBuiltin { dst, bid, base, argc } => {
            let _ = write!(out, "    {{ ");
            ctx.spill(out, live_in, pc);
            let _ = write!(out, " SAVE_BUDGET(); uint64_t _r = ibex_slow_call_builtin(vm, {bid}u, &fp->regs[{base}u], {argc}u); budget = vm->fuel_budget_left; ");
            ctx.check_slow(out, pc, live_after);
            let _ = writeln!(out, " r{dst} = _r; }}");
        }
        DecodedOp::NewClosure1 { dst, fn_id, uv } => {
            let _ = writeln!(out, "    {{ uint32_t _sv;");
            let _ = writeln!(out, "      if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + 32u <= vm->nursery_end && pack_sv_noalloc(r{uv}, &_sv), 1)) {{");
            let _ = writeln!(out, "          uint32_t _off = vm->nursery_ptr; vm->nursery_ptr = _off + 32u; uint8_t *_p = cage + _off;");
            let _ = writeln!(out, "          uint64_t _w0 = (uint64_t)(CELL_CLOSURE | (1u << 16)) | ((uint64_t){fn_id}u << 32), _w1 = (uint64_t)vm->function_proto, _w2 = 0u, _w3 = (uint64_t)_sv;");
            let _ = writeln!(out, "          memcpy(_p, &_w0, 8); memcpy(_p + 8, &_w1, 8); memcpy(_p + 16, &_w2, 8); memcpy(_p + 24, &_w3, 8);");
            let _ = writeln!(out, "          r{dst} = PTAG_OBJECT | (uint64_t)_off;");
            let _ = write!(out, "      }} else {{ ");
            ctx.slow_assign(out, pc, live_after, &format!("uint64_t _r = ibex_slow_new_closure1(vm, {fn_id}u, r{uv});"), &format!("r{dst} = _r;"));
            let _ = writeln!(out, " }} }}");
        }
        DecodedOp::Call0 { dst, callee } => {
            emit_direct_call(out, ctx, pc, len, dst, &format!("r{callee}"), "ETAG_UNDEFINED", &[], live_in, live_after);
        }
        DecodedOp::Call1 { dst, callee, a0 } => {
            emit_direct_call(out, ctx, pc, len, dst, &format!("r{callee}"), "ETAG_UNDEFINED", &[a0], live_in, live_after);
        }
        DecodedOp::Call2 { dst, callee, a0, a1 } => {
            emit_direct_call(out, ctx, pc, len, dst, &format!("r{callee}"), "ETAG_UNDEFINED", &[a0, a1], live_in, live_after);
        }
        DecodedOp::Call3 { dst, callee, a0, a1, a2 } => {
            emit_direct_call(out, ctx, pc, len, dst, &format!("r{callee}"), "ETAG_UNDEFINED", &[a0, a1, a2], live_in, live_after);
        }
        DecodedOp::CallProp0 { dst, obj, atom, ic } => {
            let _ = writeln!(out, "    {{ uint64_t _cp_ov = r{obj}, _cp_cv = ETAG_UNDEFINED;");
            let _ = writeln!(out, "      if (__builtin_expect(!inline_pic_get_obj(vm, cage, _cp_ov, &ics[{ic}u], &_cp_cv), 0)) {{");
            let _ = write!(out, "          ");
            ctx.spill(out, live_in, pc);
            let _ = writeln!(out, " uint64_t _ot = _cp_ov;");
            let _ = writeln!(out, "          _cp_cv = ibex_slow_get_prop_for_call(vm, &_ot, {atom}u, &ics[{ic}u]); _cp_ov = _ot;");
            let _ = write!(out, "          ");
            ctx.check_slow(out, pc, live_in);
            out.push('\n');
            let _ = writeln!(out, "      }}");
            emit_direct_call(out, ctx, pc, len, dst, "_cp_cv", "_cp_ov", &[], live_in, live_after);
            let _ = writeln!(out, "    }}");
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
            ctx.slow_assign(out, pc, live_after, &format!("uint32_t _r = ibex_slow_instanceof(vm, r{lhs}, r{rhs});"), &format!("r{dst} = ETAG_BOOL | _r;"));
            let _ = writeln!(out, " }}");
        }
        DecodedOp::In { dst, key, obj } => {
            let _ = write!(out, "    {{ ");
            ctx.slow_assign(out, pc, live_after, &format!("uint32_t _r = ibex_slow_in(vm, r{key}, r{obj});"), &format!("r{dst} = ETAG_BOOL | _r;"));
            let _ = writeln!(out, " }}");
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_bin_arith(out: &mut String, ctx: &EmitCtx<'_>, pc: usize, dst: u8, a: u8, b: u8, op: &str, live_in: RegSet) {
    let _ = writeln!(out, "    if (__builtin_expect((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS), 1)) {{");
    let _ = writeln!(out, "        r{dst} = f64_to_u64(u64_to_f64(r{a}) {op} u64_to_f64(r{b}));");
    let _ = write!(out, "    }} else {{ double _da, _db; ");
    ctx.to_num(out, "_da", a, pc, live_in);
    out.push(' ');
    ctx.to_num(out, "_db", b, pc, live_in);
    let _ = writeln!(out, " r{dst} = f64_to_u64(_da {op} _db); }}");
}

#[allow(clippy::too_many_arguments)]
fn emit_abs_eq(out: &mut String, ctx: &EmitCtx<'_>, pc: usize, dst: u8, a: u8, b: u8, negate: bool, live_after: RegSet) {
    let cmp = if negate { "!=" } else { "==" };
    let xor = if negate { " ^ 1u" } else { "" };
    let _ = writeln!(out, "    if (__builtin_expect((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS), 1)) {{");
    let _ = writeln!(out, "        r{dst} = ETAG_BOOL | (uint32_t)(u64_to_f64(r{a}) {cmp} u64_to_f64(r{b}));");
    let _ = write!(out, "    }} else {{ ");
    ctx.slow_assign(out, pc, live_after, &format!("uint32_t _r = ibex_slow_abstract_eq(vm, r{a}, r{b}){xor};"), &format!("r{dst} = ETAG_BOOL | _r;"));
    let _ = writeln!(out, " }}");
}

#[allow(clippy::too_many_arguments)]
fn emit_strict_eq(out: &mut String, ctx: &EmitCtx<'_>, pc: usize, dst: u8, a: u8, b: u8, negate: bool, live_after: RegSet) {
    let (cmp, same, diff, xor) = if negate { ("!=", "0u", "1u", " ^ 1u") } else { ("==", "1u", "0u", "") };
    let _ = writeln!(out, "    if ((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS)) {{");
    let _ = writeln!(out, "        r{dst} = ETAG_BOOL | (uint32_t)(u64_to_f64(r{a}) {cmp} u64_to_f64(r{b}));");
    let _ = writeln!(out, "    }} else if (r{a} == r{b}) {{ r{dst} = ETAG_BOOL | {same};");
    let _ = writeln!(out, "    }} else if ((((r{a} & PTAG_MASK) == PTAG_STRING) & ((r{b} & PTAG_MASK) == PTAG_STRING)) || (((r{a} & PTAG_MASK) == PTAG_BIGINT) & ((r{b} & PTAG_MASK) == PTAG_BIGINT))) {{");
    let _ = write!(out, "        ");
    ctx.slow_assign(out, pc, live_after, &format!("uint32_t _r = ibex_slow_strict_eq(vm, r{a}, r{b}){xor};"), &format!("r{dst} = ETAG_BOOL | _r;"));
    let _ = writeln!(out, "\n    }} else {{ r{dst} = ETAG_BOOL | {diff}; }}");
}

#[allow(clippy::too_many_arguments)]
fn emit_rel_cmp(out: &mut String, ctx: &EmitCtx<'_>, pc: usize, dst: u8, a: u8, b: u8, op: &str, slow: &str, swap: bool, live_after: RegSet) {
    let (s0, s1) = if swap { (b, a) } else { (a, b) };
    let _ = writeln!(out, "    if (__builtin_expect((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS), 1)) {{");
    let _ = writeln!(out, "        r{dst} = ETAG_BOOL | (uint32_t)(u64_to_f64(r{a}) {op} u64_to_f64(r{b}));");
    let _ = write!(out, "    }} else {{ ");
    ctx.slow_assign(out, pc, live_after, &format!("uint32_t _r = {slow}(vm, r{s0}, r{s1});"), &format!("r{dst} = ETAG_BOOL | _r;"));
    let _ = writeln!(out, " }}");
}

#[allow(clippy::too_many_arguments)]
fn emit_jcmp(out: &mut String, ctx: &EmitCtx<'_>, pc: usize, a: u8, b: u8, target: usize, op: &str, slow: &str, live_after: RegSet) {
    let _ = writeln!(out, "    {{ uint32_t _c;");
    let _ = writeln!(out, "      if (__builtin_expect((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS), 1)) _c = (uint32_t)(u64_to_f64(r{a}) {op} u64_to_f64(r{b}));");
    let _ = write!(out, "      else {{ ");
    ctx.slow_assign(out, pc, live_after, &format!("_c = {slow}(vm, r{a}, r{b});"), "");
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
fn emit_jstrict(out: &mut String, ctx: &EmitCtx<'_>, pc: usize, a: u8, b: u8, target: usize, negate: bool, live_after: RegSet) {
    let cond = if negate { "!_eq" } else { "_eq" };
    let _ = writeln!(out, "    {{ uint32_t _eq;");
    let _ = writeln!(out, "      if ((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS)) _eq = (uint32_t)(u64_to_f64(r{a}) == u64_to_f64(r{b}));");
    let _ = writeln!(out, "      else if (r{a} == r{b}) _eq = 1u;");
    let _ = write!(out, "      else if ((((r{a} & PTAG_MASK) == PTAG_STRING) & ((r{b} & PTAG_MASK) == PTAG_STRING)) || (((r{a} & PTAG_MASK) == PTAG_BIGINT) & ((r{b} & PTAG_MASK) == PTAG_BIGINT))) {{ ");
    ctx.slow_assign(out, pc, live_after, &format!("_eq = ibex_slow_strict_eq(vm, r{a}, r{b});"), "");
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
fn emit_get_by_id(out: &mut String, ctx: &EmitCtx<'_>, pc: usize, dst: u8, obj: u8, atom: u16, ic: u8, live_after: RegSet) {
    if ctx.compact_ics {
        let _ = write!(out, "    {{ ");
        ctx.slow_assign(out, pc, live_after, &format!("uint64_t _r = ibex_slow_get_by_id(vm, r{obj}, {atom}u, &ics[{ic}u]);"), &format!("r{dst} = _r;"));
        let _ = writeln!(out, " }}");
        return;
    }
    let _ = writeln!(out, "    {{ int _hit = 0;");
    let _ = writeln!(out, "      if (__builtin_expect((r{obj} & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
    let _ = writeln!(out, "          uint8_t *_o = cage + (uint32_t)r{obj}; uint32_t _m; memcpy(&_m, _o, 4);");
    let _ = writeln!(out, "          if (__builtin_expect((_m & 0xffu) == CELL_OBJECT, 1)) {{");
    let _ = writeln!(out, "              uint32_t _sh; memcpy(&_sh, _o + 4, 4); uint32_t _ic = _m >> 16;");
    let _ = writeln!(out, "              Pic4 *_pic = &ics[{ic}u];");
    let _ = writeln!(out, "              if (__builtin_expect(_pic->entries[0].shape_id == _sh && (_pic->entries[0].kind_epoch & 0xffu) == PIC_OWN_INLINE && _pic->entries[0].slot < _ic, 1)) {{");
    let _ = writeln!(out, "                  uint32_t _sv; memcpy(&_sv, _o + 16 + (size_t)_pic->entries[0].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
    let _ = writeln!(out, "              }} else if (_pic->entries[1].shape_id == _sh && (_pic->entries[1].kind_epoch & 0xffu) == PIC_OWN_INLINE && _pic->entries[1].slot < _ic) {{");
    let _ = writeln!(out, "                  uint32_t _sv; memcpy(&_sv, _o + 16 + (size_t)_pic->entries[1].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
    let _ = writeln!(out, "              }} else if (_pic->entries[2].shape_id == _sh && (_pic->entries[2].kind_epoch & 0xffu) == PIC_OWN_INLINE && _pic->entries[2].slot < _ic) {{");
    let _ = writeln!(out, "                  uint32_t _sv; memcpy(&_sv, _o + 16 + (size_t)_pic->entries[2].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
    let _ = writeln!(out, "              }} else if (_pic->entries[3].shape_id == _sh && (_pic->entries[3].kind_epoch & 0xffu) == PIC_OWN_INLINE && _pic->entries[3].slot < _ic) {{");
    let _ = writeln!(out, "                  uint32_t _sv; memcpy(&_sv, _o + 16 + (size_t)_pic->entries[3].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
    let _ = writeln!(out, "              }} else {{");
    let _ = writeln!(out, "                  for (int _k = 0; _k < 4; _k++) {{");
    let _ = writeln!(out, "                      if (_pic->entries[_k].shape_id == _sh) {{");
    let _ = writeln!(out, "                          uint32_t _ke = _pic->entries[_k].kind_epoch, _kd = _ke & 0xffu;");
    let _ = writeln!(out, "                          if (_kd == PIC_OWN_OVERFLOW && __builtin_expect(_ic == _pic->entries[_k].aux_u32, 1)) {{");
    let _ = writeln!(out, "                              uint32_t _ov; memcpy(&_ov, _o + 8, 4); uint32_t _sv; memcpy(&_sv, cage + _ov + 16 + (size_t)_pic->entries[_k].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
    let _ = writeln!(out, "                          }} else if (_kd == PIC_PROTO_INLINE && (_ke >> 8) == vm->proto_epoch) {{");
    let _ = writeln!(out, "                              uint32_t _sv; memcpy(&_sv, cage + _pic->entries[_k].aux_u32 + 16 + (size_t)_pic->entries[_k].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
    let _ = writeln!(out, "                          }} else if (_kd == PIC_ABSENT && (_ke >> 8) == vm->proto_epoch) {{");
    let _ = writeln!(out, "                              r{dst} = ETAG_UNDEFINED; _hit = 1;");
    let _ = writeln!(out, "                          }}");
    let _ = writeln!(out, "                          break;");
    let _ = writeln!(out, "                      }}");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }}");
    let _ = write!(out, "      if (__builtin_expect(!_hit, 0)) {{ ");
    ctx.spill(out, live_after, pc);
    let _ = write!(out, " uint64_t _r = ibex_slow_get_by_id(vm, r{obj}, {atom}u, &ics[{ic}u]); ");
    ctx.check_slow(out, pc, live_after);
    let _ = writeln!(out, " r{dst} = _r; }} }}");
}

#[allow(clippy::too_many_arguments)]
fn emit_put_by_id(out: &mut String, ctx: &EmitCtx<'_>, pc: usize, obj: u8, val: u8, atom: u16, ic: u8, live_in: RegSet, live_after: RegSet) {
    if ctx.compact_ics {
        let _ = write!(out, "    {{ ");
        ctx.slow_assign(out, pc, live_after, &format!("(void)ibex_slow_put_by_id(vm, r{obj}, r{val}, {atom}u, &ics[{ic}u]);"), "");
        let _ = writeln!(out, " }}");
        return;
    }
    let _ = writeln!(out, "    {{ int _hit = 0;");
    let _ = writeln!(out, "      if (__builtin_expect((r{obj} & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
    let _ = writeln!(out, "          uint8_t *_o = cage + (uint32_t)r{obj}; uint32_t _m; memcpy(&_m, _o, 4);");
    let _ = writeln!(out, "          if (__builtin_expect((_m & 0xffu) == CELL_OBJECT, 1)) {{");
    let _ = writeln!(out, "              uint32_t _sh; memcpy(&_sh, _o + 4, 4);");
    let _ = writeln!(out, "              Pic4 *_pic = &ics[{ic}u];");
    let _ = writeln!(out, "              for (int _k = 0; _k < 4; _k++) {{");
    let _ = writeln!(out, "                  if (_pic->entries[_k].shape_id == _sh) {{");
    let _ = writeln!(out, "                      uint32_t _kd = _pic->entries[_k].kind_epoch & 0xffu, _sl = _pic->entries[_k].slot;");
    let _ = writeln!(out, "                      if (_kd == PIC_OWN_INLINE && __builtin_expect(_sl < (_m >> 16), 1)) {{");
    let _ = write!(out, "                          uint32_t _sv; ");
    ctx.pack_sv(out, "_sv", val, pc, live_in);
    out.push('\n');
    let _ = writeln!(out, "                          uint32_t _off = (uint32_t)r{obj};");
    let _ = writeln!(out, "                          memcpy(cage + _off + 16 + (size_t)_sl * 4u, &_sv, 4);");
    let _ = writeln!(out, "                          check_write_barrier(vm, cage, _off, _sv); _hit = 1;");
    let _ = writeln!(out, "                      }} else if (_kd == PIC_ADD_INLINE && __builtin_expect(_sl < (_m >> 16), 1)) {{");
    let _ = writeln!(out, "                          uint32_t _nsh = _pic->entries[_k].aux_u32;");
    let _ = write!(out, "                          uint32_t _sv; ");
    ctx.pack_sv(out, "_sv", val, pc, live_in);
    out.push('\n');
    let _ = writeln!(out, "                          uint32_t _off = (uint32_t)r{obj}; uint8_t *_o2 = cage + _off;");
    let _ = writeln!(out, "                          memcpy(_o2 + 16 + (size_t)_sl * 4u, &_sv, 4); memcpy(_o2 + 4, &_nsh, 4);");
    let _ = writeln!(out, "                          check_write_barrier(vm, cage, _off, _sv); _hit = 1;");
    let _ = writeln!(out, "                      }}");
    let _ = writeln!(out, "                      break;");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }}");
    let _ = write!(out, "      if (__builtin_expect(!_hit, 0)) {{ ");
    ctx.spill(out, live_after, pc);
    let _ = write!(out, " (void)ibex_slow_put_by_id(vm, r{obj}, r{val}, {atom}u, &ics[{ic}u]); ");
    ctx.check_slow(out, pc, live_after);
    let _ = writeln!(out, " }} }}");
}

#[allow(clippy::too_many_arguments)]
fn emit_get_global_by_id(out: &mut String, ctx: &EmitCtx<'_>, pc: usize, dst: u8, atom: u16, ic: u8, live_after: RegSet) {
    if ctx.compact_ics {
        let _ = write!(out, "    {{ ");
        ctx.slow_assign(out, pc, live_after, &format!("uint64_t _r = ibex_slow_get_by_id(vm, PTAG_OBJECT | (uint64_t)vm->global_obj, {atom}u, &ics[{ic}u]);"), &format!("r{dst} = _r;"));
        let _ = writeln!(out, " }}");
        return;
    }
    let _ = writeln!(out, "    {{ int _hit = 0; uint32_t _go = vm->global_obj; uint8_t *_g = cage + _go;");
    let _ = writeln!(out, "      uint32_t _sh; memcpy(&_sh, _g + 4, 4); Pic4 *_pic = &ics[{ic}u];");
    let _ = writeln!(out, "      if (__builtin_expect(_pic->entries[0].shape_id == _sh, 1)) {{");
    let _ = writeln!(out, "          uint32_t _kd = _pic->entries[0].kind_epoch & 0xffu;");
    let _ = writeln!(out, "          if (__builtin_expect(_kd == PIC_OWN_INLINE, 1)) {{ uint32_t _sv; memcpy(&_sv, _g + 16 + (size_t)_pic->entries[0].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1; }}");
    let _ = writeln!(out, "          else if (_kd == PIC_OWN_OVERFLOW) {{ uint32_t _ov; memcpy(&_ov, _g + 8, 4); uint32_t _sv; memcpy(&_sv, cage + _ov + 16 + (size_t)_pic->entries[0].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1; }}");
    let _ = writeln!(out, "      }}");
    let _ = write!(out, "      if (__builtin_expect(!_hit, 0)) {{ ");
    ctx.spill(out, live_after, pc);
    let _ = write!(out, " _pic->entries[0].shape_id = 0u; uint64_t _r = ibex_slow_get_by_id(vm, PTAG_OBJECT | (uint64_t)vm->global_obj, {atom}u, _pic); ");
    ctx.check_slow(out, pc, live_after);
    let _ = writeln!(out, " r{dst} = _r; }} }}");
}

#[allow(clippy::too_many_arguments)]
fn emit_put_global_by_id(out: &mut String, ctx: &EmitCtx<'_>, pc: usize, val: u8, atom: u16, ic: u8, live_in: RegSet, live_after: RegSet) {
    if ctx.compact_ics {
        let _ = write!(out, "    {{ ");
        ctx.slow_assign(out, pc, live_after, &format!("(void)ibex_slow_put_by_id(vm, PTAG_OBJECT | (uint64_t)vm->global_obj, r{val}, {atom}u, &ics[{ic}u]);"), "");
        let _ = writeln!(out, " }}");
        return;
    }
    let _ = writeln!(out, "    {{ int _hit = 0; uint32_t _go = vm->global_obj; uint8_t *_g = cage + _go;");
    let _ = writeln!(out, "      uint32_t _sh; memcpy(&_sh, _g + 4, 4); Pic4 *_pic = &ics[{ic}u];");
    let _ = writeln!(out, "      if (__builtin_expect(_pic->entries[0].shape_id == _sh, 1)) {{");
    let _ = writeln!(out, "          uint32_t _kd = _pic->entries[0].kind_epoch & 0xffu, _sl = _pic->entries[0].slot;");
    let _ = writeln!(out, "          if (__builtin_expect(_kd == PIC_OWN_INLINE, 1)) {{");
    let _ = write!(out, "              uint32_t _sv; ");
    ctx.pack_sv(out, "_sv", val, pc, live_in);
    out.push('\n');
    let _ = writeln!(out, "              _go = vm->global_obj; memcpy(cage + _go + 16 + (size_t)_sl * 4u, &_sv, 4); check_write_barrier(vm, cage, _go, _sv); _hit = 1;");
    let _ = writeln!(out, "          }} else if (_kd == PIC_OWN_OVERFLOW) {{");
    let _ = write!(out, "              uint32_t _sv; ");
    ctx.pack_sv(out, "_sv", val, pc, live_in);
    out.push('\n');
    let _ = writeln!(out, "              _go = vm->global_obj; uint32_t _ov; memcpy(&_ov, cage + _go + 8, 4); memcpy(cage + _ov + 16 + (size_t)_sl * 4u, &_sv, 4); check_write_barrier(vm, cage, _ov, _sv); _hit = 1;");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }}");
    let _ = write!(out, "      if (__builtin_expect(!_hit, 0)) {{ ");
    ctx.spill(out, live_after, pc);
    let _ = write!(out, " _pic->entries[0].shape_id = 0u; (void)ibex_slow_put_by_id(vm, PTAG_OBJECT | (uint64_t)vm->global_obj, r{val}, {atom}u, _pic); ");
    ctx.check_slow(out, pc, live_after);
    let _ = writeln!(out, " }} }}");
}

#[allow(clippy::too_many_arguments)]
fn emit_get_by_val(out: &mut String, ctx: &EmitCtx<'_>, pc: usize, dst: u8, obj: u8, key: u8, live_after: RegSet) {
    if ctx.compact_ics {
        let _ = write!(out, "    {{ ");
        ctx.slow_assign(out, pc, live_after, &format!("uint64_t _r = ibex_slow_get_by_val(vm, r{obj}, r{key});"), &format!("r{dst} = _r;"));
        let _ = writeln!(out, " }}");
        return;
    }
    let _ = writeln!(out, "    {{ int _hit = 0;");
    let _ = writeln!(out, "      if (__builtin_expect(((r{obj} & PTAG_MASK) == PTAG_OBJECT) & (r{key} < FIRST_TAG_BITS), 1)) {{");
    let _ = writeln!(out, "          uint8_t *_o = cage + (uint32_t)r{obj}; uint32_t _m; memcpy(&_m, _o, 4); uint32_t _k = _m & 0xffu;");
    let _ = writeln!(out, "          double _kd = u64_to_f64(r{key});");
    let _ = writeln!(out, "          if (__builtin_expect(_kd >= 0.0 && _kd <= 2147483647.0, 1)) {{");
    let _ = writeln!(out, "              int32_t _si = (int32_t)_kd;");
    let _ = writeln!(out, "              if (__builtin_expect((double)_si == _kd, 1)) {{");
    let _ = writeln!(out, "                  uint32_t _idx = (uint32_t)_si, _len; memcpy(&_len, _o + 4, 4);");
    let _ = writeln!(out, "                  if (_k == CELL_ARRAY && _idx < _len) {{");
    let _ = writeln!(out, "                      uint32_t _st; memcpy(&_st, _o + 12, 4); uint16_t _ek = (uint16_t)(_m >> 16);");
    let _ = writeln!(out, "                      if (_ek == 0u) {{ uint32_t _dl; memcpy(&_dl, cage + _st + 8, 4); if (__builtin_expect(_idx < _dl, 1)) {{ double _dv; memcpy(&_dv, cage + _st + 16 + (size_t)_idx * 8u, 8); r{dst} = f64_to_u64(_dv); _hit = 1; }} }}");
    let _ = writeln!(out, "                      else {{ uint32_t _sl; memcpy(&_sl, cage + _st + 8, 4); if (__builtin_expect(_idx < _sl, 1)) {{ uint32_t _sv; memcpy(&_sv, cage + _st + 16 + (size_t)_idx * 4u, 4); r{dst} = (_sv == SV_EMPTY) ? ETAG_UNDEFINED : unpack_sv(cage, _sv); _hit = 1; }} }}");
    let _ = writeln!(out, "                  }} else if (_k == CELL_TYPED_ARRAY && _idx < _len) {{");
    let _ = writeln!(out, "                      uint16_t _tk = (uint16_t)(_m >> 16); uint8_t *_dp; memcpy(&_dp, _o + 24, sizeof(_dp));");
    let _ = writeln!(out, "                      if (_tk == 0u) {{ r{dst} = f64_to_u64((double)_dp[_idx]); _hit = 1; }}");
    let _ = writeln!(out, "                      else if (_tk == 5u) {{ int32_t _iv; memcpy(&_iv, _dp + (size_t)_idx * 4u, 4); r{dst} = f64_to_u64((double)_iv); _hit = 1; }}");
    let _ = writeln!(out, "                      else if (_tk == 8u) {{ double _dv; memcpy(&_dv, _dp + (size_t)_idx * 8u, 8); r{dst} = f64_to_u64(_dv); _hit = 1; }}");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }} else if (((r{obj} & PTAG_MASK) == PTAG_OBJECT) & ((r{key} & PTAG_MASK) == PTAG_STRING)) {{");
    let _ = writeln!(out, "          uint8_t *_o = cage + (uint32_t)r{obj}; uint32_t _m; memcpy(&_m, _o, 4);");
    let _ = writeln!(out, "          if (__builtin_expect((_m & 0xffu) == CELL_OBJECT, 1)) {{");
    let _ = writeln!(out, "              uint32_t _sh; memcpy(&_sh, _o + 4, 4); uint32_t _kp = (uint32_t)r{key};");
    let _ = writeln!(out, "              ByValEntry *_be = &vm->by_val_get[((_sh * 2654435761u) ^ (_kp * 40503u)) & 63u];");
    let _ = writeln!(out, "              if (__builtin_expect(_be->shape_id == _sh && _be->key_str == _kp, 1)) {{");
    let _ = writeln!(out, "                  uint32_t _sl = _be->slot_kind & 0x00ffffffu;");
    let _ = writeln!(out, "                  if (__builtin_expect(_sl < (_m >> 16), 1)) {{ uint32_t _sv; memcpy(&_sv, _o + 16 + (size_t)_sl * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1; }}");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }}");
    let _ = write!(out, "      if (__builtin_expect(!_hit, 0)) {{ ");
    ctx.spill(out, live_after, pc);
    let _ = write!(out, " uint64_t _r = ibex_slow_get_by_val(vm, r{obj}, r{key}); ");
    ctx.check_slow(out, pc, live_after);
    let _ = writeln!(out, " r{dst} = _r; }} }}");
}

#[allow(clippy::too_many_arguments)]
fn emit_put_by_val(out: &mut String, ctx: &EmitCtx<'_>, pc: usize, obj: u8, key: u8, val: u8, live_in: RegSet, live_after: RegSet) {
    if ctx.compact_ics {
        let _ = write!(out, "    {{ ");
        ctx.slow_assign(out, pc, live_after, &format!("(void)ibex_slow_put_by_val(vm, r{obj}, r{key}, r{val});"), "");
        let _ = writeln!(out, " }}");
        return;
    }
    let _ = writeln!(out, "    {{ int _hit = 0;");
    let _ = writeln!(out, "      if (__builtin_expect(((r{obj} & PTAG_MASK) == PTAG_OBJECT) & (r{key} < FIRST_TAG_BITS), 1)) {{");
    let _ = writeln!(out, "          uint8_t *_o = cage + (uint32_t)r{obj}; uint32_t _m; memcpy(&_m, _o, 4); uint32_t _k = _m & 0xffu;");
    let _ = writeln!(out, "          double _kd = u64_to_f64(r{key});");
    let _ = writeln!(out, "          if (__builtin_expect(_kd >= 0.0 && _kd <= 2147483647.0, 1)) {{");
    let _ = writeln!(out, "              int32_t _si = (int32_t)_kd;");
    let _ = writeln!(out, "              if (__builtin_expect((double)_si == _kd, 1)) {{");
    let _ = writeln!(out, "                  uint32_t _idx = (uint32_t)_si, _len; memcpy(&_len, _o + 4, 4);");
    let _ = writeln!(out, "                  if (_k == CELL_TYPED_ARRAY && _idx < _len && (_m >> 16) == 0u && r{val} < FIRST_TAG_BITS) {{");
    let _ = writeln!(out, "                      uint8_t *_dp; memcpy(&_dp, _o + 24, sizeof(_dp)); double _dv = u64_to_f64(r{val});");
    let _ = writeln!(out, "                      int32_t _iv = __builtin_expect(_dv >= -2147483648.0 && _dv <= 2147483647.0, 1) ? (int32_t)_dv : js_to_i32(_dv);");
    let _ = writeln!(out, "                      _dp[_idx] = (uint8_t)_iv; _hit = 1;");
    let _ = writeln!(out, "                  }} else if (_k == CELL_ARRAY && _idx < _len) {{");
    let _ = writeln!(out, "                      uint32_t _st; memcpy(&_st, _o + 12, 4); uint16_t _ek = (uint16_t)(_m >> 16);");
    let _ = writeln!(out, "                      if (_ek == 0u && r{val} < FIRST_TAG_BITS) {{");
    let _ = writeln!(out, "                          uint32_t _dl; memcpy(&_dl, cage + _st + 8, 4);");
    let _ = writeln!(out, "                          if (_idx < _dl) {{ double _dv = u64_to_f64(r{val}); memcpy(cage + _st + 16 + (size_t)_idx * 8u, &_dv, 8); _hit = 1; }}");
    let _ = writeln!(out, "                      }} else if (_ek != 0u) {{");
    let _ = writeln!(out, "                          uint32_t _sc, _sl; memcpy(&_sc, cage + _st + 4, 4); memcpy(&_sl, cage + _st + 8, 4);");
    let _ = writeln!(out, "                          if (_idx < _sc) {{");
    let _ = write!(out, "                              uint32_t _sv; ");
    ctx.pack_sv(out, "_sv", val, pc, live_in);
    out.push('\n');
    let _ = writeln!(out, "                              uint8_t *_o2 = cage + (uint32_t)r{obj}; memcpy(&_st, _o2 + 12, 4); uint8_t *_sva = cage + _st;");
    let _ = writeln!(out, "                              memcpy(_sva + 16 + (size_t)_idx * 4u, &_sv, 4);");
    let _ = writeln!(out, "                              if (_idx >= _sl) {{ uint32_t _nl = _idx + 1u; memcpy(_sva + 8, &_nl, 4); }}");
    let _ = writeln!(out, "                              check_write_barrier(vm, cage, _st, _sv); _hit = 1;");
    let _ = writeln!(out, "                          }}");
    let _ = writeln!(out, "                      }}");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }} else if (((r{obj} & PTAG_MASK) == PTAG_OBJECT) & ((r{key} & PTAG_MASK) == PTAG_STRING)) {{");
    let _ = writeln!(out, "          uint8_t *_o = cage + (uint32_t)r{obj}; uint32_t _m; memcpy(&_m, _o, 4);");
    let _ = writeln!(out, "          if (__builtin_expect((_m & 0xffu) == CELL_OBJECT, 1)) {{");
    let _ = writeln!(out, "              uint32_t _sh; memcpy(&_sh, _o + 4, 4); uint32_t _kp = (uint32_t)r{key};");
    let _ = writeln!(out, "              ByValEntry *_be = &vm->by_val_put[((_sh * 2654435761u) ^ (_kp * 40503u)) & 63u];");
    let _ = writeln!(out, "              if (__builtin_expect(_be->shape_id == _sh && _be->key_str == _kp, 1)) {{");
    let _ = writeln!(out, "                  uint32_t _sk = _be->slot_kind, _sl = _sk & 0x00ffffffu;");
    let _ = writeln!(out, "                  if (__builtin_expect(_sl < (_m >> 16), 1)) {{");
    let _ = write!(out, "                      uint32_t _bk = _sk >> 24, _nsh = _be->new_shape_id, _sv; ");
    ctx.pack_sv(out, "_sv", val, pc, live_in);
    out.push('\n');
    let _ = writeln!(out, "                      uint32_t _off = (uint32_t)r{obj}; uint8_t *_o2 = cage + _off;");
    let _ = writeln!(out, "                      memcpy(_o2 + 16 + (size_t)_sl * 4u, &_sv, 4);");
    let _ = writeln!(out, "                      if (_bk == PIC_ADD_INLINE) memcpy(_o2 + 4, &_nsh, 4);");
    let _ = writeln!(out, "                      check_write_barrier(vm, cage, _off, _sv); _hit = 1;");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }}");
    let _ = write!(out, "      if (__builtin_expect(!_hit, 0)) {{ ");
    ctx.spill(out, live_after, pc);
    let _ = write!(out, " (void)ibex_slow_put_by_val(vm, r{obj}, r{key}, r{val}); ");
    ctx.check_slow(out, pc, live_after);
    let _ = writeln!(out, " }} }}");
}

#[allow(clippy::too_many_arguments)]
fn emit_array_push(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    pc: usize,
    arr: u8,
    val: u8,
    live_in: RegSet,
    live_after: RegSet,
) {
    let _ = writeln!(out, "    {{ int _hit = 0;");
    let _ = writeln!(out, "      if (__builtin_expect((r{arr} & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
    let _ = writeln!(out, "          uint8_t *_ar = cage + (uint32_t)r{arr}; uint32_t _m; memcpy(&_m, _ar, 4);");
    let _ = writeln!(out, "          if (__builtin_expect((_m & 0xffu) == CELL_ARRAY, 1)) {{");
    let _ = writeln!(out, "              uint32_t _len, _st; memcpy(&_len, _ar + 4, 4); memcpy(&_st, _ar + 12, 4); uint16_t _ek = (uint16_t)(_m >> 16);");
    let _ = writeln!(out, "              if (_ek == 0u && r{val} < FIRST_TAG_BITS) {{");
    let _ = writeln!(out, "                  uint8_t *_da = cage + _st; uint32_t _cap; memcpy(&_cap, _da + 4, 4);");
    let _ = writeln!(out, "                  if (__builtin_expect(_len < _cap, 1)) {{ double _d = u64_to_f64(r{val}); uint32_t _nl = _len + 1u; memcpy(_da + 16 + (size_t)_len * 8u, &_d, 8); memcpy(_da + 8, &_nl, 4); memcpy(_ar + 4, &_nl, 4); _hit = 1; }}");
    let _ = writeln!(out, "              }} else if (_ek != 0u) {{");
    let _ = writeln!(out, "                  uint8_t *_sva = cage + _st; uint32_t _cap; memcpy(&_cap, _sva + 4, 4);");
    let _ = writeln!(out, "                  if (__builtin_expect(_len < _cap, 1)) {{");
    let _ = write!(out, "                      uint32_t _sv; ");
    ctx.pack_sv(out, "_sv", val, pc, live_in);
    out.push('\n');
    let _ = writeln!(out, "                      _ar = cage + (uint32_t)r{arr}; memcpy(&_st, _ar + 12, 4); _sva = cage + _st; uint32_t _nl = _len + 1u;");
    let _ = writeln!(out, "                      memcpy(_sva + 16 + (size_t)_len * 4u, &_sv, 4); memcpy(_sva + 8, &_nl, 4); memcpy(_ar + 4, &_nl, 4);");
    let _ = writeln!(out, "                      check_write_barrier(vm, cage, _st, _sv); _hit = 1;");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }}");
    let _ = write!(out, "      if (__builtin_expect(!_hit, 0)) {{ ");
    ctx.spill(out, live_after, pc);
    let _ = write!(out, " (void)ibex_slow_array_push(vm, r{arr}, r{val}); ");
    ctx.check_slow(out, pc, live_after);
    let _ = writeln!(out, " }} }}");
}

#[allow(clippy::too_many_arguments)]
fn emit_call(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    pc: usize,
    len: usize,
    dst: u8,
    base: u8,
    argc: u8,
    live_in: RegSet,
    live_after: RegSet,
) {
    let prefix = ctx.prefix;
    let pure_leaves = ctx.pure_leaves;
    let post_pc = pc + len;
    let this_r = base + 1;
    let _ = writeln!(out, "    {{ int _called = 0; uint64_t _cv = r{base};");
    let _ = writeln!(out, "      if (__builtin_expect((_cv & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
    let _ = writeln!(out, "          uint8_t *_cl = cage + (uint32_t)_cv; uint32_t _m; memcpy(&_m, _cl, 4);");
    let _ = writeln!(out, "          if (__builtin_expect((_m & 0xffu) == CELL_CLOSURE, 1)) {{");
    let _ = writeln!(out, "              uint32_t _cfid; memcpy(&_cfid, _cl + 4, 4);");
    let _ = writeln!(out, "              FuncExecMeta *_cfm = &vm->funcs[_cfid];");
    if !pure_leaves.is_empty() && pure_leaves.len() <= 8 && argc <= 3 {
        let a0 = if argc >= 1 { format!("r{}", base + 2) } else { "ETAG_UNDEFINED".to_owned() };
        let a1 = if argc >= 2 { format!("r{}", base + 3) } else { "ETAG_UNDEFINED".to_owned() };
        let a2 = if argc >= 3 { format!("r{}", base + 4) } else { "ETAG_UNDEFINED".to_owned() };
        let _ = writeln!(out, "              if (__builtin_expect(budget > 1u, 1)) {{");
        let _ = writeln!(out, "                  switch (_cfid) {{");
        for &lid in pure_leaves {
            let _ = writeln!(
                out,
                "                      case {lid}u: if (__builtin_expect(_cfm->aot_fn == {prefix}_fn_{lid}, 1)) {{ --budget; r{dst} = {prefix}_leaf_{lid}(vm, r{this_r}, {a0}, {a1}, {a2}); _called = 1; }} break;"
            );
        }
        let _ = writeln!(out, "                      default: break;");
        let _ = writeln!(out, "                  }}");
        let _ = writeln!(out, "              }}");
        let _ = writeln!(out, "              if (!_called) {{");
    }
    let _ = writeln!(out, "              if (__builtin_expect(_cfm->code == NULL, 0)) {{");
    let _ = writeln!(out, "                  vm->fp = fp; vm->cur_ip = fm->code + {pc}u;");
    let _ = writeln!(out, "                  const uint8_t *_vc = ibex_slow_verify_fn(vm, _cfid);");
    let _ = writeln!(out, "                  if (!_vc) {{ SAVE_BUDGET(); return vm->status; }}");
    let _ = writeln!(out, "                  _cfm = &vm->funcs[_cfid];");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "              CallFrame *_nxt = fp + 1; uint64_t *_nr = fp->regs + fp->num_regs; uint16_t _nregs = _cfm->num_regs;");
    let _ = writeln!(out, "              if (__builtin_expect(_nxt >= vm->frames_end || (size_t)(vm->reg_stack_end - _nr) < (size_t)_nregs || vm->aot_depth >= IBEX_AOT_MAX_DEPTH, 0)) {{");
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
            let _ = writeln!(out, "              if (_nregs > {i}u) _nr[{i}u] = r{arg_r};");
        }
        let _ = writeln!(out, "              for (uint32_t _i = {argc}u; _i < _nregs; _i++) _nr[_i] = ETAG_UNDEFINED;");
    } else {
        let _ = writeln!(out, "              uint32_t _nc = {argc}u < _nregs ? {argc}u : _nregs;");
        let _ = writeln!(out, "              for (uint32_t _i = 0; _i < _nc; _i++) _nr[_i] = fp->regs[{base}u + 2u + _i];");
        let _ = writeln!(out, "              for (uint32_t _i = _nc; _i < _nregs; _i++) _nr[_i] = ETAG_UNDEFINED;");
    }
    let _ = writeln!(out, "              _nxt->saved_ip = fm->code + {post_pc}u; _nxt->saved_regs = fp->regs; _nxt->saved_ics = fm->ics;");
    let _ = writeln!(out, "              _nxt->regs = _nr; _nxt->closure = _cv; _nxt->this_val = r{this_r};");
    if (ctx.frame_backed || argc > 3) && live_in != live_after {
        let _ = write!(out, "              ");
        emit_clear_dead(out, "fp->regs", ctx.fa.meta.num_regs as usize, live_after, ctx.prefix);
        out.push('\n');
    }
    let _ = writeln!(out, "              uint64_t _fmeta = (uint64_t)_cfid | ((uint64_t)_nregs << 32) | ((uint64_t){dst}u << 48);");
    let _ = writeln!(out, "              memcpy(&_nxt->fn_id, &_fmeta, 8);");
    let _ = writeln!(out, "              if (__builtin_expect(--budget == 0u, 0)) {{");
    let _ = writeln!(out, "                  vm->fp = _nxt; vm->cur_ip = _cfm->code;");
    let _ = writeln!(out, "                  budget = ibex_slow_budget(vm);");
    let _ = writeln!(out, "                  if (__builtin_expect(budget == 0u, 0)) {{");
    let _ = writeln!(out, "                      vm->paused_regs = _nr; vm->paused_ics = _cfm->ics; vm->fuel_budget_left = 0u; return DISPATCH_BUDGET;");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "              vm->fp = _nxt; vm->fuel_budget_left = budget;");
    let _ = writeln!(out, "              uint64_t _cret = ETAG_UNDEFINED; int32_t _cst;");
    let _ = writeln!(out, "              if (__builtin_expect(_cfm->aot_fn != NULL, 1)) {{ vm->aot_depth++; _cst = _cfm->aot_fn(vm, _nxt, &_cret); vm->aot_depth--; }}");
    let _ = writeln!(out, "              else {{ _cst = ibex_aot_dispatch_interpreted(vm, _nxt, _cfid, &_cret); }}");
    let _ = writeln!(out, "              if (__builtin_expect(_cst == DISPATCH_BUDGET, 0)) return DISPATCH_BUDGET;");
    let _ = writeln!(out, "              budget = vm->fuel_budget_left; vm->fp = fp;");
    let _ = writeln!(out, "              if (__builtin_expect(_cst != DISPATCH_OK, 0)) {{ if (_cst == DISPATCH_THROW) {{ AOT_THROW_AT({pc}u); }} SAVE_BUDGET(); return _cst; }}");
    let _ = write!(out, "              ");
    ctx.reload(out, live_after);
    out.push('\n');
    let _ = writeln!(out, "              r{dst} = _cret; _called = 1;");
    if !pure_leaves.is_empty() && pure_leaves.len() <= 8 && argc <= 3 {
        let _ = writeln!(out, "              }}");
    }
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }}");
    let _ = writeln!(out, "      if (__builtin_expect(!_called, 0)) {{");
    let _ = write!(out, "          ");
    ctx.spill(out, live_in, pc);
    let _ = writeln!(out, " SAVE_BUDGET();");
    let _ = writeln!(out, "          uint64_t _cret = ibex_slow_call_native(vm, _cv, fp->regs[{this_r}u], &fp->regs[{base}u + 2u], {argc}u);");
    let _ = write!(out, "          budget = vm->fuel_budget_left; ");
    ctx.check_slow(out, pc, live_after);
    let _ = writeln!(out, " r{dst} = _cret;");
    let _ = writeln!(out, "      }} }}");
}

#[allow(clippy::too_many_arguments)]
fn emit_direct_call(
    out: &mut String,
    ctx: &EmitCtx<'_>,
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
    let pure_leaves = ctx.pure_leaves;
    let post_pc = pc + len;
    let argc = args.len();
    let _ = writeln!(out, "    {{ int _called = 0; uint64_t _cv = {callee_expr}, _tv = {this_expr};");
    let _ = writeln!(out, "      if (__builtin_expect((_cv & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
    let _ = writeln!(out, "          uint8_t *_cl = cage + (uint32_t)_cv; uint32_t _m; memcpy(&_m, _cl, 4);");
    let _ = writeln!(out, "          if (__builtin_expect((_m & 0xffu) == CELL_CLOSURE, 1)) {{");
    let _ = writeln!(out, "              uint32_t _cfid; memcpy(&_cfid, _cl + 4, 4);");
    let _ = writeln!(out, "              FuncExecMeta *_cfm = &vm->funcs[_cfid];");
    if !pure_leaves.is_empty() && pure_leaves.len() <= 8 {
        let a0 = args.first().map(|r| format!("r{r}")).unwrap_or_else(|| "ETAG_UNDEFINED".to_owned());
        let a1 = args.get(1).map(|r| format!("r{r}")).unwrap_or_else(|| "ETAG_UNDEFINED".to_owned());
        let a2 = args.get(2).map(|r| format!("r{r}")).unwrap_or_else(|| "ETAG_UNDEFINED".to_owned());
        let _ = writeln!(out, "              if (__builtin_expect(budget > 1u, 1)) {{");
        let _ = writeln!(out, "                  switch (_cfid) {{");
        for &lid in pure_leaves {
            let _ = writeln!(
                out,
                "                      case {lid}u: if (__builtin_expect(_cfm->aot_fn == {prefix}_fn_{lid}, 1)) {{ --budget; r{dst} = {prefix}_leaf_{lid}(vm, _tv, {a0}, {a1}, {a2}); _called = 1; }} break;"
            );
        }
        let _ = writeln!(out, "                      default: break;");
        let _ = writeln!(out, "                  }}");
        let _ = writeln!(out, "              }}");
        let _ = writeln!(out, "              if (!_called) {{");
    }
    let _ = writeln!(out, "              if (__builtin_expect(_cfm->code == NULL, 0)) {{");
    let _ = writeln!(out, "                  vm->fp = fp; vm->cur_ip = fm->code + {pc}u;");
    let _ = writeln!(out, "                  const uint8_t *_vc = ibex_slow_verify_fn(vm, _cfid);");
    let _ = writeln!(out, "                  if (!_vc) {{ SAVE_BUDGET(); return vm->status; }}");
    let _ = writeln!(out, "                  _cfm = &vm->funcs[_cfid];");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "              CallFrame *_nxt = fp + 1; uint64_t *_nr = fp->regs + fp->num_regs; uint16_t _nregs = _cfm->num_regs;");
    let _ = writeln!(out, "              if (__builtin_expect(_nxt >= vm->frames_end || (size_t)(vm->reg_stack_end - _nr) < (size_t)_nregs || vm->aot_depth >= IBEX_AOT_MAX_DEPTH, 0)) {{");
    let _ = write!(out, "                  ");
    ctx.spill(out, live_after, pc);
    let _ = writeln!(out, " SAVE_BUDGET(); (void)ibex_slow_stack_overflow(vm); AOT_THROW_AT({pc}u);");
    let _ = writeln!(out, "              }}");
    let _ = write!(out, "              ");
    ctx.spill(out, live_after, pc);
    out.push('\n');
    for (i, &ar) in args.iter().enumerate() {
        let _ = writeln!(out, "              if (_nregs > {i}u) _nr[{i}u] = r{ar};");
    }
    let _ = writeln!(out, "              for (uint32_t _i = {argc}u; _i < _nregs; _i++) _nr[_i] = ETAG_UNDEFINED;");
    let _ = writeln!(out, "              _nxt->saved_ip = fm->code + {post_pc}u; _nxt->saved_regs = fp->regs; _nxt->saved_ics = fm->ics;");
    let _ = writeln!(out, "              _nxt->regs = _nr; _nxt->closure = _cv; _nxt->this_val = _tv;");
    if ctx.frame_backed && live_in != live_after {
        let _ = write!(out, "              ");
        emit_clear_dead(out, "fp->regs", ctx.fa.meta.num_regs as usize, live_after, ctx.prefix);
        out.push('\n');
    }
    let _ = writeln!(out, "              uint64_t _fmeta = (uint64_t)_cfid | ((uint64_t)_nregs << 32) | ((uint64_t){dst}u << 48);");
    let _ = writeln!(out, "              memcpy(&_nxt->fn_id, &_fmeta, 8);");
    let _ = writeln!(out, "              if (__builtin_expect(--budget == 0u, 0)) {{");
    let _ = writeln!(out, "                  vm->fp = _nxt; vm->cur_ip = _cfm->code;");
    let _ = writeln!(out, "                  budget = ibex_slow_budget(vm);");
    let _ = writeln!(out, "                  if (__builtin_expect(budget == 0u, 0)) {{");
    let _ = writeln!(out, "                      vm->paused_regs = _nr; vm->paused_ics = _cfm->ics; vm->fuel_budget_left = 0u; return DISPATCH_BUDGET;");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "              vm->fp = _nxt; vm->fuel_budget_left = budget;");
    let _ = writeln!(out, "              uint64_t _cret = ETAG_UNDEFINED; int32_t _cst;");
    let _ = writeln!(out, "              if (__builtin_expect(_cfm->aot_fn != NULL, 1)) {{ vm->aot_depth++; _cst = _cfm->aot_fn(vm, _nxt, &_cret); vm->aot_depth--; }}");
    let _ = writeln!(out, "              else {{ _cst = ibex_aot_dispatch_interpreted(vm, _nxt, _cfid, &_cret); }}");
    let _ = writeln!(out, "              if (__builtin_expect(_cst == DISPATCH_BUDGET, 0)) return DISPATCH_BUDGET;");
    let _ = writeln!(out, "              budget = vm->fuel_budget_left; vm->fp = fp;");
    let _ = writeln!(out, "              if (__builtin_expect(_cst != DISPATCH_OK, 0)) {{ if (_cst == DISPATCH_THROW) {{ AOT_THROW_AT({pc}u); }} SAVE_BUDGET(); return _cst; }}");
    let _ = write!(out, "              ");
    ctx.reload(out, live_after);
    out.push('\n');
    let _ = writeln!(out, "              r{dst} = _cret; _called = 1;");
    if !pure_leaves.is_empty() && pure_leaves.len() <= 8 {
        let _ = writeln!(out, "              }}");
    }
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }}");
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
    ctx.check_slow(out, pc, live_after);
    let _ = writeln!(out, " r{dst} = _cret;");
    let _ = writeln!(out, "      }} }}");
}
