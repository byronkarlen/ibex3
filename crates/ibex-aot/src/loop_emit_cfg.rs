//! Unboxed GNU C11 code generator for multi-block `CfgUnboxedLoop` (`LLP 0018.001`).
//!
//! Enforces every Pass 2 soundness invariant:
//! - Strict-aliasing & alignment safe `memcpy` TypedArray loads/stores (`-ffp-contract=off -fno-fast-math`),
//! - `restrict` chunk helpers ONLY for pure direct-buffer loops (zero calls / zero `cage` accesses),
//! - `ta->props == 0` verified in preheader before hoisting TypedArray `GetLength`,
//! - 0-trip, non-integer `lim`, and `uint32_t` overflow guards on `ABC` preheaders,
//! - `js_to_i32` for integer TypedArray writes and `f64_to_u64` canonical NaN flushes,
//! - `!has_alloc` and `budget > 1u` enforced on hoisted `fast_leaf` calls,
//! - Distinct `DISPATCH_BUDGET` OSR suspension return (`paused_regs`/`paused_ics`/`cur_ip`),
//! - Live-in scoped register flushes + hoisted-global/Math restoration on every cold bailout.
//!
//! @ref LLP 0018.001#2-settled-design-lean-bytecode-cfg-unboxer-feeding-clang--o3 — CfgUnboxedLoop emitter

use crate::analyze::{DecodedOp, FuncAnalysis, RegSet};
use crate::emit::emit_clear_dead;
use crate::loop_cfg::{AbcRestrictPlan, CfgUnboxedLoop};
use crate::loop_emit_obj::{
    emit_loop_method_call, emit_obj_and_method_preheader, emit_obj_get_by_id,
    emit_packed_val_get_by_val, emit_raw_leaf_passthrough_preheader,
};
use crate::loop_opt::canonical_f64_bits;
use crate::math_opt::emit_math_c_expr;
use ibex_bc::ModuleView;
use std::collections::BTreeSet;
use std::fmt::Write;

/// Emit static `restrict` chunk helper functions for any `CfgUnboxedLoop` in `fa` that has a pure
/// direct-buffer `AbcRestrictPlan` (called BEFORE emitting `{prefix}_fn_{fn_id}`).
pub fn emit_cfg_loop_helpers(
    out: &mut String,
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
    prefix: &str,
) {
    let fn_id = fa.fn_id;
    for cl in fa.cfg_loops.values() {
        let Some(ref plan) = cl.abc_restrict else {
            continue;
        };
        let helper_name = format!("{prefix}_cfg_chunk_{fn_id}_{}", cl.loop_top);
        let mut params = Vec::new();
        for &(a, is_wr, _) in &cl.arr_regs {
            if is_wr {
                params.push(format!("uint8_t * restrict _p{a}"));
            } else {
                params.push(format!("const uint8_t * restrict _p{a}"));
            }
        }
        // Invariant numeric scalars read in body (not iv_reg and not written in body).
        let written_set: BTreeSet<u8> = plan.written_scalars.iter().copied().collect();
        let mut read_scalars = BTreeSet::new();
        for idx in plan.body_start_idx..plan.body_end_idx {
            let (uses, _) = crate::analyze::op_use_def(fa.insts[idx].op, fa.meta.num_regs);
            for r in uses.iter() {
                if r != plan.iv_reg
                    && !cl.arr_regs.iter().any(|&(a, _, _)| a == r)
                    && !written_set.contains(&r)
                {
                    read_scalars.insert(r);
                }
            }
        }
        // Carried accumulators = written scalars live_in at loop_top OR live_in at exit_pc.
        let exit_live = fa.live_in_at_pc(plan.exit_pc);
        let carried_acc: Vec<u8> = plan
            .written_scalars
            .iter()
            .copied()
            .filter(|&r| cl.preheader_num_regs.contains(&r) || exit_live.contains(r))
            .collect();
        for &r in &read_scalars {
            params.push(format!("double _d{r}"));
        }
        for &r in &carried_acc {
            params.push(format!("double *_acc{r}"));
        }
        params.push("uint32_t _k0".into());
        params.push("uint32_t _kend".into());

        let _ = writeln!(
            out,
            "static __attribute__((noinline, unused)) void {helper_name}({}) {{",
            params.join(", ")
        );
        for &r in &carried_acc {
            let _ = writeln!(out, "    double _d{r} = *_acc{r};");
        }
        let local_temps: Vec<u8> = plan
            .written_scalars
            .iter()
            .copied()
            .filter(|r| !carried_acc.contains(r))
            .collect();
        let _ = writeln!(out, "    for (uint32_t _k = _k0; _k < _kend; _k++) {{");
        let _ = writeln!(out, "        double _d{} = (double)_k; (void)_d{};", plan.iv_reg, plan.iv_reg);
        for &r in &local_temps {
            let _ = writeln!(out, "        double _d{r} = 0.0;");
        }
        for idx in plan.body_start_idx..plan.body_end_idx {
            let op = fa.insts[idx].op;
            match op {
                DecodedOp::GetByVal { dst, obj, .. } => {
                    let _ = writeln!(out, "        memcpy(&_d{dst}, _p{obj} + (size_t)_k * 8u, 8);");
                }
                DecodedOp::PutByVal { obj, val, .. } => {
                    let _ = writeln!(out, "        memcpy(_p{obj} + (size_t)_k * 8u, &_d{val}, 8);");
                }
                _ => emit_num_op(out, view, op, "        "),
            }
        }
        let _ = writeln!(out, "    }}");
        for &r in &carried_acc {
            let _ = writeln!(out, "    *_acc{r} = _d{r};");
        }
        let _ = writeln!(out, "}}\n");

        // When scanning a single read-only array, also emit a `uint8_t` (`Uint8Array`) chunk helper
        // so `k-u8-16m`-style byte loops get full ABC + `restrict` chunking (and u32 checksum NEON!).
        if cl.arr_regs.len() == 1 && !cl.arr_regs[0].1 {
            let arr_r = cl.arr_regs[0].0;
            let u8_helper = format!("{helper_name}_u8");
            let _ = writeln!(
                out,
                "static __attribute__((noinline, unused)) void {u8_helper}({}) {{",
                params.join(", ")
            );
            for &r in &carried_acc {
                let _ = writeln!(out, "    double _d{r} = *_acc{r};");
            }
            // Check exact `acc = (acc + a[i]) >>> 0` 4-op checksum pattern (bit-exact u32 wrap!).
            let body_ops: Vec<DecodedOp> = (plan.body_start_idx..plan.body_end_idx)
                .map(|i| fa.insts[i].op)
                .collect();
            let u32_sum_acc = match body_ops.as_slice() {
                [
                    DecodedOp::GetByVal { dst: t, obj, .. },
                    DecodedOp::Add { dst: s, a, b } | DecodedOp::AddN { dst: s, a, b },
                    DecodedOp::LoadZero(z),
                    DecodedOp::UShr { dst: acc, a: ua, b: ub },
                ] if *obj == arr_r
                    && *ua == *s
                    && *ub == *z
                    && ((*a == *acc && *b == *t) || (*b == *acc && *a == *t))
                    && carried_acc.len() == 1
                    && carried_acc[0] == *acc =>
                {
                    Some(*acc)
                }
                _ => None,
            };
            if let Some(acc) = u32_sum_acc {
                let _ = writeln!(
                    out,
                    "    if (__builtin_expect(_d{acc} >= 0.0 && _d{acc} <= 4294967295.0 && (double)(uint32_t)_d{acc} == _d{acc}, 1)) {{"
                );
                let _ = writeln!(out, "        uint32_t _ua = (uint32_t)_d{acc};");
                let _ = writeln!(out, "        for (uint32_t _k = _k0; _k < _kend; _k++) _ua += (uint32_t)_p{arr_r}[_k];");
                let _ = writeln!(out, "        *_acc{acc} = (double)_ua; return;");
                let _ = writeln!(out, "    }}");
            }
            let _ = writeln!(out, "    for (uint32_t _k = _k0; _k < _kend; _k++) {{");
            let _ = writeln!(out, "        double _d{} = (double)_k; (void)_d{};", plan.iv_reg, plan.iv_reg);
            for &r in &local_temps {
                let _ = writeln!(out, "        double _d{r} = 0.0;");
            }
            for idx in plan.body_start_idx..plan.body_end_idx {
                let op = fa.insts[idx].op;
                match op {
                    DecodedOp::GetByVal { dst, obj, .. } => {
                        let _ = writeln!(out, "        _d{dst} = (double)_p{obj}[_k];");
                    }
                    _ => emit_num_op(out, view, op, "        "),
                }
            }
            let _ = writeln!(out, "    }}");
            for &r in &carried_acc {
                let _ = writeln!(out, "    *_acc{r} = _d{r};");
            }
            let _ = writeln!(out, "}}\n");
        }
    }
}

/// Emit the specialized unboxed loop right after `L_pc_{loop_top}:`.
/// Falls through to the generic bytecode C body if any preheader guard fails.
#[allow(clippy::too_many_arguments)]
pub fn emit_cfg_unboxed_loop(
    out: &mut String,
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
    cl: &CfgUnboxedLoop,
    pure_fast_leaves: &[u32],
    raw_typed_leaves: &[crate::fast_leaf::RawTypedLeafInfo],
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
) {
    let loop_top = cl.loop_top;
    let pc_back = fa.insts[cl.back_idx].pc;
    let live_at_top = fa.live_in_at_pc(loop_top);

    // 1. Preheader tag & lockdown guard.
    let mut guards: Vec<String> = Vec::new();
    for &r in &cl.preheader_num_regs {
        guards.push(format!("(r{r} < FIRST_TAG_BITS)"));
    }
    for &(a, _, _) in &cl.arr_regs {
        guards.push(format!("((r{a} & PTAG_MASK) == PTAG_OBJECT)"));
    }
    for &(a, _) in &cl.packed_val_arrs {
        guards.push(format!("((r{a} & PTAG_MASK) == PTAG_OBJECT)"));
    }
    if !cl.math_calls.is_empty() {
        guards.push("((vm->vm_fast_flags & VM_FLAG_MATH_PRISTINE_LOCKED) != 0u)".into());
    }
    for &mr in &cl.invariant_math_regs {
        guards.push(format!("(r{mr} == (PTAG_OBJECT | (uint64_t)vm->math_obj))"));
    }
    for &cr in &cl.invariant_callee_regs {
        guards.push(format!("((r{cr} & PTAG_MASK) == PTAG_OBJECT)"));
    }
    if !cl.leaf_calls.is_empty() || !cl.method_calls.is_empty() {
        guards.push("(vm->aot_depth < IBEX_AOT_MAX_DEPTH)".into());
        guards.push("(fp + 1 < vm->frames_end)".into());
        guards.push("((size_t)(vm->reg_stack_end - (fp->regs + fp->num_regs)) >= 24u)".into());
    }
    if guards.is_empty() {
        guards.push("1".into());
    }
    let _ = writeln!(out, "    if (__builtin_expect({}, 1)) {{", guards.join(" & "));
    let _ = writeln!(out, "        int _cfg_ok = 1;");

    // 2. Resolve arrays/TypedArrays (checking `ta->props == 0` when `uses_len` is true!).
    for &(a, is_wr, uses_len) in &cl.arr_regs {
        let _ = writeln!(
            out,
            "        uint8_t *_tdp_{a} = NULL; uint32_t _tlen_{a} = 0u; uint16_t _ttk_{a} = 0xffffu;"
        );
        let _ = writeln!(
            out,
            "        {{ uint8_t *_ao = cage + (uint32_t)r{a}; uint32_t _am, _al; memcpy(&_am, _ao, 4); memcpy(&_al, _ao + 4, 4); uint32_t _ak = _am & 0xffu;"
        );
        let frozen_chk = if is_wr { " && (_am & FLAG_FROZEN) == 0u" } else { "" };
        let props_chk = if uses_len {
            "uint32_t _tp; memcpy(&_tp, _ao + 32, 4); if (_tp != 0u) _cfg_ok = 0; else "
        } else {
            ""
        };
        let tk_ok = if is_wr {
            "(_tk == 0u || _tk == 4u || _tk == 5u || _tk == 6u || _tk == 8u)"
        } else {
            "(_tk == 0u || _tk == 2u || _tk == 4u || _tk == 5u || _tk == 6u || _tk == 8u)"
        };
        let _ = writeln!(
            out,
            "          if (_ak == CELL_TYPED_ARRAY && (_am & FLAG_TA_AUTO_LEN) == 0u{frozen_chk}) {{"
        );
        let _ = writeln!(
            out,
            "              {props_chk}{{ uint32_t _abo, _av; uint8_t *_dp; memcpy(&_abo, _ao + 8, 4); uint16_t _tk = (uint16_t)(_am >> 16);"
        );
        let _ = writeln!(
            out,
            "              if (_abo != 0u && {tk_ok} && ept_resolve_typed_array(vm, _ao, &_dp, &_av)) {{ const uint8_t *_ab = cage + _abo; uint32_t _abm; memcpy(&_abm, _ab, 4); if ((_abm & 0xffu) == CELL_ARRAY_BUFFER && (_abm & FLAG_AB_RESIZABLE) == 0u) {{ uint32_t _es = (_tk == 0u || _tk == 2u) ? 1u : (_tk == 4u ? 2u : (_tk == 8u ? 8u : 4u)); uint32_t _maxe = _av / _es; _tdp_{a} = _dp; _tlen_{a} = _al < _maxe ? _al : _maxe; _ttk_{a} = _tk; }} else _cfg_ok = 0; }} else _cfg_ok = 0; }}"
        );
        let _ = writeln!(
            out,
            "          }} else if (_ak == CELL_ARRAY && (_am >> 16) == 0u{frozen_chk}) {{"
        );
        let _ = writeln!(
            out,
            "              uint32_t _po, _st; memcpy(&_po, _ao + 16, 4); memcpy(&_st, _ao + 12, 4);"
        );
        let _ = writeln!(
            out,
            "              if (_po == 0u && _st != 0u) {{ uint32_t _dl; memcpy(&_dl, cage + _st + 8, 4); _tdp_{a} = cage + _st + 16; _tlen_{a} = _dl < _al ? _dl : _al; _ttk_{a} = 255u; }} else _cfg_ok = 0;"
        );
        let _ = writeln!(out, "          }} else _cfg_ok = 0; }}");
    }

    // 3. Resolve hoisted globals (`Math` & pure `!has_alloc` `fast_leaf` callees).
    if !cl.hoisted_globals.is_empty() {
        let _ = writeln!(
            out,
            "        const uint8_t *_hgo = cage + vm->global_obj; uint32_t _hgm, _hgsh; memcpy(&_hgm, _hgo, 4); memcpy(&_hgsh, _hgo + 4, 4); uint32_t _hgic = _hgm >> 16;"
        );
    }
    for g in &cl.hoisted_globals {
        let s = g.slot;
        let _ = writeln!(
            out,
            "        uint64_t _hgl_val_{s} = ETAG_UNDEFINED; uint32_t _hgl_fid_{s} = UINT32_MAX; Pic4 *_hgl_ics_{s} = NULL; (void)_hgl_fid_{s}; (void)_hgl_ics_{s};"
        );
        let _ = writeln!(out, "        if (_cfg_ok) {{");
        let _ = writeln!(out, "            const Pic4 *_gp = &ics[{}u]; int _ghit = 0;", g.ic);
        let _ = writeln!(out, "            for (int _gk = 0; _gk < 4; _gk++) {{");
        let _ = writeln!(out, "                if (_gp->entries[_gk].shape_id == _hgsh) {{");
        let _ = writeln!(out, "                    uint32_t _gkd = _gp->entries[_gk].kind_epoch & 0xffu;");
        let _ = writeln!(out, "                    if (_gkd == PIC_OWN_INLINE && _gp->entries[_gk].slot < _hgic) {{ uint32_t _gsv; memcpy(&_gsv, _hgo + 16 + (size_t)_gp->entries[_gk].slot * 4u, 4); _hgl_val_{s} = unpack_sv(cage, _gsv); _ghit = 1; }}");
        let _ = writeln!(out, "                    else if (_gkd == PIC_OWN_OVERFLOW && _hgic == _gp->entries[_gk].aux_u32) {{ uint32_t _gov; memcpy(&_gov, _hgo + 8, 4); uint32_t _gsv; memcpy(&_gsv, cage + _gov + 16 + (size_t)_gp->entries[_gk].slot * 4u, 4); _hgl_val_{s} = unpack_sv(cage, _gsv); _ghit = 1; }}");
        let _ = writeln!(out, "                    break;");
        let _ = writeln!(out, "                }}");
        let _ = writeln!(out, "            }}");
        if g.is_math {
            let _ = writeln!(
                out,
                "            if (!_ghit || _hgl_val_{s} != (PTAG_OBJECT | (uint64_t)vm->math_obj)) _cfg_ok = 0;"
            );
        } else {
            emit_validate_pure_leaf_closure(
                out,
                "            ",
                &format!("_hgl_val_{s}"),
                &format!("_hgl_fid_{s}"),
                &format!("_hgl_ics_{s}"),
                pure_fast_leaves,
                prefix,
            );
        }
        let _ = writeln!(out, "        }}");
    }
    for &cr in &cl.invariant_callee_regs {
        let _ = writeln!(
            out,
            "        uint32_t _ic_fid_{cr} = UINT32_MAX; Pic4 *_ic_ics_{cr} = NULL;"
        );
        let _ = writeln!(out, "        if (_cfg_ok) {{");
        emit_validate_pure_leaf_closure(
            out,
            "            ",
            &format!("r{cr}"),
            &format!("_ic_fid_{cr}"),
            &format!("_ic_ics_{cr}"),
            pure_fast_leaves,
            prefix,
        );
        let _ = writeln!(out, "        }}");
    }

    emit_obj_and_method_preheader(out, cl, pure_fast_leaves, prefix);
    emit_raw_leaf_passthrough_preheader(out, cl, raw_typed_leaves);

    let _ = writeln!(out, "        if (__builtin_expect(_cfg_ok, 1)) {{");

    // 4. Optional pure direct-buffer `ABC` + deduplicated `restrict` chunked fast path!
    if let Some(ref plan) = cl.abc_restrict {
        emit_abc_restrict_fast_path(out, fa, cl, plan, live_at_top, nregs, frame_backed, prefix);
    }

    // 5. General unboxed multi-block natural loop body!
    for &r in &cl.num_regs {
        if cl.preheader_num_regs.contains(&r) {
            let _ = writeln!(out, "            double _d{r} = u64_to_f64(r{r});");
        } else {
            let _ = writeln!(out, "            double _d{r} = 0.0;");
        }
    }
    for &br in &cl.bool_regs {
        let _ = writeln!(out, "            uint32_t _b{br} = 0u;");
    }
    for &o in &cl.obj_regs {
        let _ = writeln!(out, "            uint32_t _obj_{o} = 0u; uint64_t _ohdr_{o} = 0u;");
    }

    // Check once whether all accessed arrays are homogeneous Float64 / PackedDoubles (`8u | 255u`)
    // so inner loads/stores execute a single branchless `memcpy(..., 8)`!
    let all_f64_cond = if cl.arr_regs.is_empty() {
        None
    } else {
        let terms: Vec<String> = cl
            .arr_regs
            .iter()
            .map(|&(a, _, _)| format!("(_ttk_{a} == 8u || _ttk_{a} == 255u)"))
            .collect();
        Some(terms.join(" && "))
    };
    if let Some(ref cond) = all_f64_cond {
        let _ = writeln!(out, "            int _all_f64 = ({cond});");
    }

    let _ = writeln!(out, "        L_cl_{loop_top}_top: ;");
    for idx in cl.top_idx..=cl.back_idx {
        let inst = &fa.insts[idx];
        let pc = inst.pc;
        if idx > cl.top_idx && cl.internal_labels.contains(&pc) {
            let _ = writeln!(out, "        L_cl_{loop_top}_{pc}: ;");
        }
        if cl.global_insts.contains_key(&idx)
            || cl.upval_insts.contains_key(&idx)
            || cl.cell_insts.contains_key(&idx)
            || cl.math_get_insts.contains_key(&idx)
            || cl.undef_this_insts.contains_key(&idx)
            || cl.callee_mov_insts.contains_key(&idx)
        {
            continue;
        }
        if let Some(&(dst, arr, key)) = cl.obj_get_by_val.get(&idx) {
            emit_packed_val_get_by_val(out, fa, cl, idx, pc, dst, arr, key);
            continue;
        }
        if let Some(&(dst, obj, _atom, ic)) = cl.obj_get_by_id.get(&idx) {
            emit_obj_get_by_id(out, fa, cl, idx, pc, dst, obj, ic);
            continue;
        }
        if let Some(mc) = cl.method_calls.get(&idx) {
            emit_loop_method_call(out, fa, cl, mc, idx, pc, pure_fast_leaves, prefix);
            continue;
        }
        if let Some(mc) = cl.math_calls.get(&idx) {
            let expr = emit_math_c_expr(
                mc.op,
                &format!("_d{}", mc.a0),
                mc.a1.map(|r| format!("_d{r}")).as_deref(),
            );
            let _ = writeln!(out, "            _d{} = {expr};", mc.dst);
            continue;
        }
        if let Some(lc) = cl.leaf_calls.get(&idx) {
            emit_loop_leaf_call(out, fa, cl, lc, idx, pc, pure_fast_leaves, raw_typed_leaves, prefix);
            continue;
        }
        let op = inst.op;
        match op {
            DecodedOp::GetLength { dst, obj } => {
                let _ = writeln!(out, "            _d{dst} = (double)_tlen_{obj};");
            }
            DecodedOp::GetByVal { dst, obj, key } => {
                let _ = writeln!(
                    out,
                    "            {{ double _kd = _d{key}; int32_t _si = (_kd >= 0.0 && _kd <= 2147483647.0) ? (int32_t)_kd : -1;"
                );
                let _ = writeln!(
                    out,
                    "              if (__builtin_expect(_si < 0 || (double)_si != _kd || (uint32_t)_si >= _tlen_{obj}, 0)) {{"
                );
                emit_bailout_to_pc(out, "                  ", fa, cl, idx, pc);
                let _ = writeln!(out, "              }}");
                let _ = writeln!(out, "              uint32_t _ix = (uint32_t)_si;");
                let _ = writeln!(out, "              if (__builtin_expect(_all_f64, 1)) {{ memcpy(&_d{dst}, _tdp_{obj} + (size_t)_ix * 8u, 8); }}");
                let _ = writeln!(out, "              else if (_ttk_{obj} == 8u || _ttk_{obj} == 255u) {{ memcpy(&_d{dst}, _tdp_{obj} + (size_t)_ix * 8u, 8); }}");
                let _ = writeln!(out, "              else if (_ttk_{obj} == 0u || _ttk_{obj} == 2u) {{ _d{dst} = (double)_tdp_{obj}[_ix]; }}");
                let _ = writeln!(out, "              else if (_ttk_{obj} == 5u) {{ int32_t _iv; memcpy(&_iv, _tdp_{obj} + (size_t)_ix * 4u, 4); _d{dst} = (double)_iv; }}");
                let _ = writeln!(out, "              else if (_ttk_{obj} == 6u) {{ uint32_t _uv; memcpy(&_uv, _tdp_{obj} + (size_t)_ix * 4u, 4); _d{dst} = (double)_uv; }}");
                let _ = writeln!(out, "              else {{ uint16_t _uv; memcpy(&_uv, _tdp_{obj} + (size_t)_ix * 2u, 2); _d{dst} = (double)_uv; }} }}");
            }
            DecodedOp::PutByVal { obj, key, val } => {
                let _ = writeln!(
                    out,
                    "            {{ double _kd = _d{key}; int32_t _si = (_kd >= 0.0 && _kd <= 2147483647.0) ? (int32_t)_kd : -1;"
                );
                let _ = writeln!(
                    out,
                    "              if (__builtin_expect(_si < 0 || (double)_si != _kd || (uint32_t)_si >= _tlen_{obj}, 0)) {{"
                );
                emit_bailout_to_pc(out, "                  ", fa, cl, idx, pc);
                let _ = writeln!(out, "              }}");
                let _ = writeln!(out, "              uint32_t _ix = (uint32_t)_si;");
                let _ = writeln!(out, "              if (__builtin_expect(_all_f64, 1)) {{ double _dv = _d{val}; memcpy(_tdp_{obj} + (size_t)_ix * 8u, &_dv, 8); }}");
                let _ = writeln!(out, "              else if (_ttk_{obj} == 8u || _ttk_{obj} == 255u) {{ double _dv = _d{val}; memcpy(_tdp_{obj} + (size_t)_ix * 8u, &_dv, 8); }}");
                let _ = writeln!(out, "              else if (_ttk_{obj} == 0u) {{ _tdp_{obj}[_ix] = (uint8_t)js_to_i32(_d{val}); }}");
                let _ = writeln!(out, "              else if (_ttk_{obj} == 5u) {{ int32_t _iv = js_to_i32(_d{val}); memcpy(_tdp_{obj} + (size_t)_ix * 4u, &_iv, 4); }}");
                let _ = writeln!(out, "              else if (_ttk_{obj} == 6u) {{ uint32_t _uv = (uint32_t)js_to_i32(_d{val}); memcpy(_tdp_{obj} + (size_t)_ix * 4u, &_uv, 4); }}");
                let _ = writeln!(out, "              else {{ uint16_t _uv = (uint16_t)js_to_i32(_d{val}); memcpy(_tdp_{obj} + (size_t)_ix * 2u, &_uv, 2); }} }}");
            }
            DecodedOp::Lt { dst, a, b } => {
                let _ = writeln!(out, "            _b{dst} = (uint32_t)(_d{a} < _d{b});");
            }
            DecodedOp::Le { dst, a, b } => {
                let _ = writeln!(out, "            _b{dst} = (uint32_t)(_d{a} <= _d{b});");
            }
            DecodedOp::Gt { dst, a, b } => {
                let _ = writeln!(out, "            _b{dst} = (uint32_t)(_d{a} > _d{b});");
            }
            DecodedOp::Ge { dst, a, b } => {
                let _ = writeln!(out, "            _b{dst} = (uint32_t)(_d{a} >= _d{b});");
            }
            DecodedOp::StrictEq { dst, a, b } => {
                let _ = writeln!(out, "            _b{dst} = (uint32_t)(_d{a} == _d{b});");
            }
            DecodedOp::StrictNeq { dst, a, b } => {
                let _ = writeln!(out, "            _b{dst} = (uint32_t)(_d{a} != _d{b});");
            }
            DecodedOp::Not { dst, src } => {
                if cl.cond_is_bool.contains(&idx) {
                    let _ = writeln!(out, "            _b{dst} = _b{src} ^ 1u;");
                } else {
                    let _ = writeln!(out, "            _b{dst} = (_d{src} == 0.0 || _d{src} != _d{src}) ? 1u : 0u;");
                }
            }
            DecodedOp::Jmp { target } | DecodedOp::Jmp32 { target } => {
                emit_cfg_branch(
                    out,
                    "            ",
                    None,
                    target,
                    fa,
                    cl,
                    loop_top,
                    pc_back,
                    live_at_top,
                    nregs,
                    frame_backed,
                    prefix,
                );
            }
            DecodedOp::JTrue { cond, target } => {
                let c = if cl.cond_is_bool.contains(&idx) {
                    format!("_b{cond} != 0u")
                } else {
                    format!("(_d{cond} != 0.0 && _d{cond} == _d{cond})")
                };
                emit_cfg_branch(
                    out,
                    "            ",
                    Some(&c),
                    target,
                    fa,
                    cl,
                    loop_top,
                    pc_back,
                    live_at_top,
                    nregs,
                    frame_backed,
                    prefix,
                );
            }
            DecodedOp::JFalse { cond, target } => {
                let c = if cl.cond_is_bool.contains(&idx) {
                    format!("_b{cond} == 0u")
                } else {
                    format!("(_d{cond} == 0.0 || _d{cond} != _d{cond})")
                };
                emit_cfg_branch(
                    out,
                    "            ",
                    Some(&c),
                    target,
                    fa,
                    cl,
                    loop_top,
                    pc_back,
                    live_at_top,
                    nregs,
                    frame_backed,
                    prefix,
                );
            }
            DecodedOp::JLess { a, b, target } | DecodedOp::JLessN { a, b, target } => {
                emit_cfg_branch(
                    out,
                    "            ",
                    Some(&format!("_d{a} < _d{b}")),
                    target,
                    fa,
                    cl,
                    loop_top,
                    pc_back,
                    live_at_top,
                    nregs,
                    frame_backed,
                    prefix,
                );
            }
            DecodedOp::JLeN { a, b, target } => {
                emit_cfg_branch(
                    out,
                    "            ",
                    Some(&format!("_d{a} <= _d{b}")),
                    target,
                    fa,
                    cl,
                    loop_top,
                    pc_back,
                    live_at_top,
                    nregs,
                    frame_backed,
                    prefix,
                );
            }
            DecodedOp::IncAndJLessN { ra, rb, target } => {
                let _ = writeln!(out, "            _d{ra} += 1.0;");
                emit_cfg_branch(
                    out,
                    "            ",
                    Some(&format!("_d{ra} < _d{rb}")),
                    target,
                    fa,
                    cl,
                    loop_top,
                    pc_back,
                    live_at_top,
                    nregs,
                    frame_backed,
                    prefix,
                );
            }
            DecodedOp::JStrictEq { a, b, target } => {
                emit_cfg_branch(
                    out,
                    "            ",
                    Some(&format!("_d{a} == _d{b}")),
                    target,
                    fa,
                    cl,
                    loop_top,
                    pc_back,
                    live_at_top,
                    nregs,
                    frame_backed,
                    prefix,
                );
            }
            DecodedOp::JStrictNeq { a, b, target } => {
                emit_cfg_branch(
                    out,
                    "            ",
                    Some(&format!("_d{a} != _d{b}")),
                    target,
                    fa,
                    cl,
                    loop_top,
                    pc_back,
                    live_at_top,
                    nregs,
                    frame_backed,
                    prefix,
                );
            }
            DecodedOp::Ret(r) => {
                let _ = writeln!(out, "            SAVE_BUDGET(); *out_ret = f64_to_u64(_d{r}); return DISPATCH_OK;");
            }
            DecodedOp::RetUndef => {
                let _ = writeln!(out, "            SAVE_BUDGET(); *out_ret = ETAG_UNDEFINED; return DISPATCH_OK;");
            }
            _ => emit_num_op(out, view, op, "            "),
        }
    }

    // Normal fallthrough past `back_idx` -> flush live-in at `after_pc` and jump to `L_pc_{after_pc}`.
    let after_pc = cl.after_pc;
    if fa.pc_to_idx.contains_key(&after_pc) {
        emit_flush_live_at(out, "            ", fa.live_in_at_pc(after_pc), cl);
        let _ = writeln!(out, "            goto L_pc_{after_pc};");
    } else {
        let _ = writeln!(out, "            SAVE_BUDGET(); *out_ret = ETAG_UNDEFINED; return DISPATCH_OK;");
    }
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
}

#[allow(clippy::too_many_arguments)]
fn emit_abc_restrict_fast_path(
    out: &mut String,
    fa: &FuncAnalysis,
    cl: &CfgUnboxedLoop,
    plan: &AbcRestrictPlan,
    live_at_top: RegSet,
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
) {
    let fn_id = fa.fn_id;
    let loop_top = cl.loop_top;
    let iv = plan.iv_reg;
    let helper_name = format!("{prefix}_cfg_chunk_{fn_id}_{loop_top}");

    let f64_conds: Vec<String> = cl
        .arr_regs
        .iter()
        .map(|&(a, _, _)| format!("(_ttk_{a} == 8u || _ttk_{a} == 255u)"))
        .collect();
    let has_u8_helper = cl.arr_regs.len() == 1 && !cl.arr_regs[0].1;
    let kind_cond = if has_u8_helper {
        let a0 = cl.arr_regs[0].0;
        format!("({} || _ttk_{a0} == 0u)", f64_conds.join(" && "))
    } else {
        f64_conds.join(" && ")
    };
    let _ = writeln!(out, "            if (__builtin_expect({kind_cond}, 1)) {{");
    let _ = writeln!(out, "                double _di0 = u64_to_f64(r{iv});");
    let lim_init = if let Some(la) = plan.lim_from_arr_len {
        format!("(double)_tlen_{la}")
    } else {
        format!("u64_to_f64(r{})", plan.lim_reg)
    };
    let _ = writeln!(out, "                double _dlim0 = {lim_init};");
    let _ = writeln!(
        out,
        "                if (__builtin_expect(_di0 >= 0.0 && _di0 <= 2147483646.0 && _dlim0 >= 0.0 && _dlim0 <= 2147483647.0 && r{iv} != UINT64_C(0x8000000000000000), 1)) {{"
    );
    let _ = writeln!(out, "                    uint32_t _ik = (uint32_t)_di0, _ilim = (uint32_t)_dlim0;");
    let mut abc_conds = vec![
        "budget > 0u".to_owned(),
        "(double)_ik == _di0".to_owned(),
        "(double)_ilim == _dlim0".to_owned(),
        if plan.top_tested {
            "_ik < _ilim".to_owned()
        } else {
            "_ik + 1u < _ilim".to_owned()
        },
    ];
    for &(a, _, _) in &cl.arr_regs {
        abc_conds.push(format!("_ilim <= _tlen_{a}"));
    }
    // Pairwise byte-range disjointness between every written array and every OTHER array!
    for &w in &plan.written_arrs {
        for &(o, _, _) in &cl.arr_regs {
            if o != w {
                abc_conds.push(format!(
                    "(_tdp_{w} + (size_t)_ilim * 8u <= _tdp_{o} || _tdp_{o} + (size_t)_ilim * 8u <= _tdp_{w})"
                ));
            }
        }
    }
    let _ = writeln!(out, "                    if (__builtin_expect({}, 1)) {{", abc_conds.join(" && "));

    let written_set: BTreeSet<u8> = plan.written_scalars.iter().copied().collect();
    let mut read_scalars = BTreeSet::new();
    for idx in plan.body_start_idx..plan.body_end_idx {
        let (uses, _) = crate::analyze::op_use_def(fa.insts[idx].op, fa.meta.num_regs);
        for r in uses.iter() {
            if r != iv && !cl.arr_regs.iter().any(|&(a, _, _)| a == r) && !written_set.contains(&r)
            {
                read_scalars.insert(r);
            }
        }
    }
    let exit_live = fa.live_in_at_pc(plan.exit_pc);
    let carried_acc: Vec<u8> = plan
        .written_scalars
        .iter()
        .copied()
        .filter(|&r| cl.preheader_num_regs.contains(&r) || exit_live.contains(r))
        .collect();
    for &r in &read_scalars {
        let _ = writeln!(out, "                        double _vs{r} = u64_to_f64(r{r});");
    }
    for &r in &carried_acc {
        if cl.preheader_num_regs.contains(&r) {
            let _ = writeln!(out, "                        double _va{r} = u64_to_f64(r{r});");
        } else {
            let _ = writeln!(out, "                        double _va{r} = 0.0;");
        }
    }
    let mut call_args: Vec<String> = cl.arr_regs.iter().map(|&(a, _, _)| format!("_tdp_{a}")).collect();
    for &r in &read_scalars {
        call_args.push(format!("_vs{r}"));
    }
    for &r in &carried_acc {
        call_args.push(format!("&_va{r}"));
    }
    call_args.push("_ik".into());
    call_args.push("_kend".into());

    if plan.top_tested {
        let _ = writeln!(out, "                        while (_ik < _ilim) {{");
        let _ = writeln!(out, "                            uint32_t _rem = _ilim - _ik;");
    } else {
        let _ = writeln!(out, "                        while (_ik + 1u < _ilim) {{");
        let _ = writeln!(out, "                            uint32_t _rem = (_ilim - 1u) - _ik;");
    }
    let _ = writeln!(out, "                            uint32_t _chunk = _rem < budget ? _rem : budget;");
    let _ = writeln!(out, "                            uint32_t _kend = _ik + _chunk;");
    if has_u8_helper {
        let a0 = cl.arr_regs[0].0;
        let _ = writeln!(
            out,
            "                            if (_ttk_{a0} == 0u) {helper_name}_u8({}); else {helper_name}({});",
            call_args.join(", "),
            call_args.join(", ")
        );
    } else {
        let _ = writeln!(out, "                            {helper_name}({});", call_args.join(", "));
    }
    let _ = writeln!(out, "                            _ik = _kend; budget -= _chunk;");
    let _ = writeln!(out, "                            if (__builtin_expect(budget == 0u, 0)) {{");
    let _ = writeln!(out, "                                vm->fp = fp; vm->cur_ip = fm->code + {loop_top}u;");
    let _ = writeln!(out, "                                budget = ibex_slow_budget(vm);");
    let _ = writeln!(out, "                                if (__builtin_expect(budget == 0u, 0)) {{");
    let _ = writeln!(out, "                                    r{iv} = f64_to_u64((double)_ik);");
    for &r in &carried_acc {
        let _ = writeln!(out, "                                    r{r} = f64_to_u64(_va{r});");
    }
    emit_osr_suspend_return(out, "                                    ", live_at_top, loop_top, nregs, frame_backed, prefix);
    let _ = writeln!(out, "                                }}");
    let _ = writeln!(out, "                            }}");
    let _ = writeln!(out, "                        }}");

    let _ = writeln!(out, "                        r{iv} = f64_to_u64((double)_ik);");
    for &r in &carried_acc {
        let _ = writeln!(out, "                        r{r} = f64_to_u64(_va{r});");
    }
    if plan.top_tested {
        if let Some(la) = plan.lim_from_arr_len
            && fa.live_in_at_pc(plan.exit_pc).contains(plan.lim_reg)
        {
            let _ = writeln!(out, "                        r{} = f64_to_u64((double)_tlen_{la});", plan.lim_reg);
        }
        let _ = writeln!(out, "                        goto L_pc_{};", plan.exit_pc);
    } else {
        // Bottom-tested: `_ik == _ilim - 1`; run single final iteration cleanly via generic body (exact fuel!).
        let _ = writeln!(out, "                        goto L_cl_{loop_top}_after_abc;");
    }
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    if !plan.top_tested {
        let _ = writeln!(out, "        L_cl_{loop_top}_after_abc: ;");
    }
}

pub(crate) fn emit_validate_pure_leaf_closure(
    out: &mut String,
    ind: &str,
    val_expr: &str,
    fid_var: &str,
    ics_var: &str,
    pure_fast_leaves: &[u32],
    prefix: &str,
) {
    let _ = writeln!(out, "{ind}if (({val_expr} & PTAG_MASK) == PTAG_OBJECT) {{");
    let _ = writeln!(out, "{ind}    const uint8_t *_cl = cage + (uint32_t){val_expr}; uint64_t _cw0; memcpy(&_cw0, _cl, 8);");
    let _ = writeln!(out, "{ind}    uint32_t _cmod; memcpy(&_cmod, _cl + 20, 4);");
    let _ = writeln!(out, "{ind}    if (((uint32_t)_cw0 & 0xffu) == CELL_CLOSURE && _cmod == vm->cur_module_id) {{");
    let _ = writeln!(out, "{ind}        uint32_t _cf = (uint32_t)(_cw0 >> 32);");
    let _ = writeln!(out, "{ind}        switch (_cf) {{");
    for &lid in pure_fast_leaves {
        let _ = writeln!(
            out,
            "{ind}            case {lid}u: if (vm->funcs[{lid}u].aot_fn == {prefix}_fn_{lid}) {{ {fid_var} = {lid}u; {ics_var} = vm->funcs[{lid}u].ics; }} else _cfg_ok = 0; break;"
        );
    }
    let _ = writeln!(out, "{ind}            default: _cfg_ok = 0; break;");
    let _ = writeln!(out, "{ind}        }}");
    let _ = writeln!(out, "{ind}    }} else _cfg_ok = 0;");
    let _ = writeln!(out, "{ind}}} else _cfg_ok = 0;");
}

#[allow(clippy::too_many_arguments)]
fn emit_loop_leaf_call(
    out: &mut String,
    fa: &FuncAnalysis,
    cl: &CfgUnboxedLoop,
    lc: &crate::loop_cfg::LoopLeafCall,
    bail_idx: usize,
    pc: usize,
    pure_fast_leaves: &[u32],
    raw_typed_leaves: &[crate::fast_leaf::RawTypedLeafInfo],
    prefix: &str,
) {
    let (cl_expr, fid_expr, ics_expr) = if let Some(s) = lc.global_slot {
        (format!("(uint32_t)_hgl_val_{s}"), format!("_hgl_fid_{s}"), format!("_hgl_ics_{s}"))
    } else if let Some(cs) = lc.cell_slot {
        (format!("(uint32_t)_hcl_val_{cs}"), format!("_hcl_fid_{cs}"), format!("_hcl_ics_{cs}"))
    } else {
        let cr = lc.callee_reg;
        (format!("(uint32_t)r{cr}"), format!("_ic_fid_{cr}"), format!("_ic_ics_{cr}"))
    };
    let fmt_arg = |i: usize| -> String {
        match lc.args.get(i) {
            None => "ETAG_UNDEFINED".to_owned(),
            Some(&ar) => {
                if cl.num_regs.contains(&ar) {
                    format!("f64_to_u64(_d{ar})")
                } else if cl.bool_regs.contains(&ar) {
                    format!("(ETAG_BOOL | _b{ar})")
                } else {
                    format!("r{ar}")
                }
            }
        }
    };
    let (a0, a1, a2, a3) = (fmt_arg(0), fmt_arg(1), fmt_arg(2), fmt_arg(3));
    let _ = writeln!(out, "            {{ uint64_t _fl_ret = ETAG_UNDEFINED; int _fl_ok = 0;");
    let _ = writeln!(out, "              if (__builtin_expect(budget > 1u, 1)) {{");
    let _ = writeln!(out, "                  switch ({fid_expr}) {{");
    for &lid in pure_fast_leaves {
        if let Some(info) = raw_typed_leaves.iter().find(|r| r.fn_id == lid)
            && let Some(&arr_r) = lc.args.get(info.arr_param as usize)
            && (cl.arr_regs.iter().any(|&(a, _, _)| a == arr_r) || cl.passthrough_regs.contains(&arr_r))
            && lc
                .args
                .iter()
                .enumerate()
                .all(|(i, &r)| i == info.arr_param as usize || cl.num_regs.contains(&r))
        {
            let (dp_v, len_v, tk_v) = if cl.arr_regs.iter().any(|&(a, _, _)| a == arr_r) {
                (format!("_tdp_{arr_r}"), format!("_tlen_{arr_r}"), format!("_ttk_{arr_r}"))
            } else {
                (format!("_rtdp_{arr_r}"), format!("_rtlen_{arr_r}"), format!("_rttk_{arr_r}"))
            };
            let da = |i: usize| -> String {
                if i == info.arr_param as usize {
                    "0.0".to_owned()
                } else if let Some(&r) = lc.args.get(i) {
                    format!("_d{r}")
                } else {
                    "0.0".to_owned()
                }
            };
            let math_guard = if info.uses_math {
                format!(" && _rl_math_ok_{lid}")
            } else {
                String::new()
            };
            let _ = writeln!(
                out,
                "                      case {lid}u: if (__builtin_expect({tk_v} != 0xffffu{math_guard}, 1)) {{ double _rd = 0.0; if ({prefix}_fast_leaf_raw_{lid}({dp_v}, {len_v}, {tk_v}, {}, {}, {}, {}, &_rd)) {{ _fl_ret = f64_to_u64(_rd); _fl_ok = 1; }} }} else {{ _fl_ok = {prefix}_fast_leaf_{lid}(vm, cage, {cl_expr}, {ics_expr}, ETAG_UNDEFINED, {a0}, {a1}, {a2}, {a3}, &_fl_ret); }} break;",
                da(0),
                da(1),
                da(2),
                da(3)
            );
        } else {
            let _ = writeln!(
                out,
                "                      case {lid}u: _fl_ok = {prefix}_fast_leaf_{lid}(vm, cage, {cl_expr}, {ics_expr}, ETAG_UNDEFINED, {a0}, {a1}, {a2}, {a3}, &_fl_ret); break;"
            );
        }
    }
    let _ = writeln!(out, "                      default: break;");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "              if (__builtin_expect(!_fl_ok || _fl_ret >= FIRST_TAG_BITS, 0)) {{");
    emit_bailout_to_pc(out, "                  ", fa, cl, bail_idx, pc);
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "              --budget; _d{} = u64_to_f64(_fl_ret); }}", lc.dst);
}

#[allow(clippy::too_many_arguments)]
fn emit_cfg_branch(
    out: &mut String,
    ind: &str,
    cond: Option<&str>,
    target: usize,
    fa: &FuncAnalysis,
    cl: &CfgUnboxedLoop,
    loop_top: usize,
    pc_back: usize,
    live_at_top: RegSet,
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
) {
    let is_backedge = target == loop_top;
    let is_internal = target > loop_top && target <= pc_back;
    if let Some(c) = cond {
        if is_internal {
            let _ = writeln!(out, "{ind}if ({c}) goto L_cl_{loop_top}_{target};");
            return;
        }
        let _ = writeln!(out, "{ind}if ({c}) {{");
    }
    let inner = if cond.is_some() { format!("{ind}    ") } else { ind.to_owned() };
    if is_backedge {
        let _ = writeln!(out, "{inner}if (__builtin_expect(budget == 0u || --budget == 0u, 0)) {{");
        let _ = writeln!(out, "{inner}    vm->fp = fp; vm->cur_ip = fm->code + {loop_top}u;");
        let _ = writeln!(out, "{inner}    budget = ibex_slow_budget(vm);");
        let _ = writeln!(out, "{inner}    if (__builtin_expect(budget == 0u, 0)) {{");
        emit_flush_live_at(out, &format!("{inner}        "), live_at_top, cl);
        emit_osr_suspend_return(out, &format!("{inner}        "), live_at_top, loop_top, nregs, frame_backed, prefix);
        let _ = writeln!(out, "{inner}    }}");
        let _ = writeln!(out, "{inner}}}");
        let _ = writeln!(out, "{inner}goto L_cl_{loop_top}_top;");
    } else if is_internal {
        let _ = writeln!(out, "{inner}goto L_cl_{loop_top}_{target};");
    } else {
        // Early exit out of the loop!
        emit_flush_live_at(out, &inner, fa.live_in_at_pc(target), cl);
        let _ = writeln!(out, "{inner}goto L_pc_{target};");
    }
    if cond.is_some() {
        let _ = writeln!(out, "{ind}}}");
    }
}

fn emit_flush_live_at(out: &mut String, ind: &str, live: RegSet, cl: &CfgUnboxedLoop) {
    for &r in &cl.num_regs {
        if live.contains(r) {
            let _ = writeln!(out, "{ind}r{r} = f64_to_u64(_d{r});");
        }
    }
    for &br in &cl.bool_regs {
        if live.contains(br) && !cl.num_regs.contains(&br) {
            let _ = writeln!(out, "{ind}r{br} = ETAG_BOOL | _b{br};");
        }
    }
    for &o in &cl.obj_regs {
        if live.contains(o) {
            let _ = writeln!(out, "{ind}r{o} = PTAG_OBJECT | (uint64_t)_obj_{o};");
        }
    }
}

/// Cold bailout to generic bytecode `L_pc_{pc}`: flushes live unboxed regs AND materializes
/// the most recently defined elided hoisted-global, upval, cell, undef-this, callee-mov, or
/// pristine `Math.<m>` register live at `pc` (reverse-scanning strictly before `bail_idx`!).
pub(crate) fn emit_bailout_to_pc(
    out: &mut String,
    ind: &str,
    fa: &FuncAnalysis,
    cl: &CfgUnboxedLoop,
    bail_idx: usize,
    pc: usize,
) {
    let live = fa.live_in_at_pc(pc);
    emit_flush_live_at(out, ind, live, cl);
    let mut restored = RegSet::EMPTY;
    for (&_i, &(slot, dst)) in cl.global_insts.range(..bail_idx).rev() {
        if live.contains(dst) && !restored.contains(dst) {
            let _ = writeln!(out, "{ind}r{dst} = _hgl_val_{slot};");
            restored.insert(dst);
        }
    }
    for (&_i, &(slot, dst)) in cl.upval_insts.range(..bail_idx).rev() {
        if live.contains(dst) && !restored.contains(dst) {
            let _ = writeln!(out, "{ind}r{dst} = _huv_val_{slot};");
            restored.insert(dst);
        }
    }
    for (&_i, &(slot, dst)) in cl.cell_insts.range(..bail_idx).rev() {
        if live.contains(dst) && !restored.contains(dst) {
            let _ = writeln!(out, "{ind}r{dst} = _hcl_val_{slot};");
            restored.insert(dst);
        }
    }
    for (&_i, &ur) in cl.undef_this_insts.range(..bail_idx).rev() {
        if live.contains(ur) && !restored.contains(ur) {
            let _ = writeln!(out, "{ind}r{ur} = ETAG_UNDEFINED;");
            restored.insert(ur);
        }
    }
    for (&_i, &(dst, orig)) in cl.callee_mov_insts.range(..bail_idx).rev() {
        if live.contains(dst) && !restored.contains(dst) {
            let _ = writeln!(out, "{ind}r{dst} = r{orig};");
            restored.insert(dst);
        }
    }
    for (&_i, &(fn_r, _obj_r, atom, ic)) in cl.math_get_insts.range(..bail_idx).rev() {
        if live.contains(fn_r) && !restored.contains(fn_r) {
            let _ = writeln!(
                out,
                "{ind}vm->fp = fp; vm->cur_ip = fm->code + {pc}u; r{fn_r} = ibex_slow_get_by_id(vm, PTAG_OBJECT | (uint64_t)vm->math_obj, {atom}u, &ics[{ic}u]);"
            );
            restored.insert(fn_r);
        }
    }
    if pc == cl.loop_top {
        let _ = writeln!(out, "{ind}goto L_pc_{pc}_gen;");
    } else {
        let _ = writeln!(out, "{ind}goto L_pc_{pc};");
    }
}

fn emit_osr_suspend_return(
    out: &mut String,
    ind: &str,
    live_at_top: RegSet,
    loop_top: usize,
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
) {
    if !frame_backed && nregs > 0 {
        let _ = write!(out, "{ind}{{ uint64_t *_sr = fp->regs; ");
        for r in live_at_top.iter() {
            let _ = write!(out, "_sr[{r}] = r{r}; ");
        }
        emit_clear_dead(out, "_sr", nregs, live_at_top, prefix);
        let _ = writeln!(out, "}}");
    } else if frame_backed && nregs > 0 {
        let _ = write!(out, "{ind}{{ ");
        emit_clear_dead(out, "fp->regs", nregs, live_at_top, prefix);
        let _ = writeln!(out, "}}");
    }
    let _ = writeln!(out, "{ind}vm->fp = fp; vm->cur_ip = fm->code + {loop_top}u;");
    let _ = writeln!(out, "{ind}vm->paused_regs = fp->regs; vm->paused_ics = fm->ics;");
    let _ = writeln!(out, "{ind}vm->fuel_budget_left = 0u; return DISPATCH_BUDGET;");
}

fn emit_num_op(out: &mut String, view: &ModuleView<'_>, op: DecodedOp, ind: &str) {
    match op {
        DecodedOp::LoadZero(dst) => {
            let _ = writeln!(out, "{ind}_d{dst} = 0.0;");
        }
        DecodedOp::LoadI8 { dst, imm } => {
            let _ = writeln!(out, "{ind}_d{dst} = {:.1};", imm as f64);
        }
        DecodedOp::LoadI32 { dst, imm } => {
            let _ = writeln!(out, "{ind}_d{dst} = (double)({imm});");
        }
        DecodedOp::LoadConstF64 { dst, idx } => {
            let bits = canonical_f64_bits(view.const_f64(idx).unwrap_or(f64::NAN));
            let _ = writeln!(out, "{ind}_d{dst} = u64_to_f64(UINT64_C(0x{bits:016x}));");
        }
        DecodedOp::Mov { dst, src } => {
            let _ = writeln!(out, "{ind}_d{dst} = _d{src};");
        }
        DecodedOp::Add { dst, a, b } | DecodedOp::AddN { dst, a, b } => {
            let _ = writeln!(out, "{ind}_d{dst} = _d{a} + _d{b};");
        }
        DecodedOp::Sub { dst, a, b } | DecodedOp::SubN { dst, a, b } => {
            let _ = writeln!(out, "{ind}_d{dst} = _d{a} - _d{b};");
        }
        DecodedOp::Mul { dst, a, b } | DecodedOp::MulN { dst, a, b } => {
            let _ = writeln!(out, "{ind}_d{dst} = _d{a} * _d{b};");
        }
        DecodedOp::Div { dst, a, b } | DecodedOp::DivN { dst, a, b } => {
            let _ = writeln!(out, "{ind}_d{dst} = _d{a} / _d{b};");
        }
        DecodedOp::Mod { dst, a, b } => {
            let _ = writeln!(out, "{ind}_d{dst} = fmod(_d{a}, _d{b});");
        }
        DecodedOp::Neg { dst, src } => {
            let _ = writeln!(out, "{ind}_d{dst} = -_d{src};");
        }
        DecodedOp::AddI8N { dst, src, imm } => {
            let _ = writeln!(out, "{ind}_d{dst} = _d{src} + (double)({imm});");
        }
        DecodedOp::BitAndI8N { dst, src, imm } => {
            let _ = writeln!(out, "{ind}_d{dst} = (double)(js_to_i32(_d{src}) & ({imm}));");
        }
        DecodedOp::BitAnd { dst, a, b } => {
            let _ = writeln!(out, "{ind}_d{dst} = (double)(js_to_i32(_d{a}) & js_to_i32(_d{b}));");
        }
        DecodedOp::BitOr { dst, a, b } => {
            let _ = writeln!(out, "{ind}_d{dst} = (double)(js_to_i32(_d{a}) | js_to_i32(_d{b}));");
        }
        DecodedOp::BitXor { dst, a, b } => {
            let _ = writeln!(out, "{ind}_d{dst} = (double)(js_to_i32(_d{a}) ^ js_to_i32(_d{b}));");
        }
        DecodedOp::BitNot { dst, src } => {
            let _ = writeln!(out, "{ind}_d{dst} = (double)(~js_to_i32(_d{src}));");
        }
        DecodedOp::Shl { dst, a, b } => {
            let _ = writeln!(out, "{ind}_d{dst} = (double)(int32_t)((uint32_t)js_to_i32(_d{a}) << ((uint32_t)js_to_i32(_d{b}) & 31u));");
        }
        DecodedOp::Shr { dst, a, b } => {
            let _ = writeln!(out, "{ind}_d{dst} = (double)(js_to_i32(_d{a}) >> ((uint32_t)js_to_i32(_d{b}) & 31u));");
        }
        DecodedOp::UShr { dst, a, b } => {
            let _ = writeln!(out, "{ind}_d{dst} = (double)(((uint32_t)js_to_i32(_d{a})) >> ((uint32_t)js_to_i32(_d{b}) & 31u));");
        }
        _ => unreachable!("unexpected numeric op in CfgUnboxedLoop: {op:?}"),
    }
}
