//! Call-site, devirtualized direct-call, and compact-IC AOT C11 emitters.

use super::*;

/// Resolve an offline PGO monomorphic callee `fn_id` for a call instruction at `(pc, len)`.
pub(super) fn resolve_pgo_call_hint(ctx: &EmitCtx<'_>, pc: usize, len: usize) -> Option<u32> {
    ctx.feedback
        .and_then(|fb| fb.mono_callee(ctx.fa.fn_id, pc, len))
        .filter(|cid| {
            ctx.hints.compiled_fns.contains(cid)
                && ctx
                    .view
                    .function_meta(*cid)
                    .is_some_and(|m| (m.flags & ibex_bc::FUNC_FLAG_CLASS_CTOR) == 0)
        })
}

/// Prefer PGO-observed monomorphic callee over static name heuristics for guarded devirtualization.
pub(super) fn resolve_call_hint_with_pgo(
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    len: usize,
    reg: u8,
) -> Option<u32> {
    resolve_pgo_call_hint(ctx, pc, len).or_else(|| resolve_call_hint(ctx, inst_idx, reg))
}

#[allow(clippy::too_many_arguments)]
/// Statically infer a likely unique module-local callee `fn_id` for guarded AOT devirtualization.
pub(super) fn resolve_call_hint(ctx: &EmitCtx<'_>, inst_idx: usize, mut reg: u8) -> Option<u32> {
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
pub(super) fn emit_call(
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
    let hint = resolve_call_hint_with_pgo(ctx, inst_idx, pc, len, base);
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
pub(super) fn emit_direct_call(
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
