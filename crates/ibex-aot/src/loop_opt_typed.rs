//! Specialized vectorizable C11 emission for `CountedLoop::TypedNumericLoop`.
//!
//! Splits out of `loop_opt.rs` to keep every source file under the 1,500-line cap while
//! emitting fuel-chunked, hoisted-bounds, kind-specialized loops that Clang auto-vectorizes
//! into NEON / AVX2 with 100% exact IEEE-754 and `--step-fuel` interpreter parity.

use crate::analyze::{DecodedOp, HoistedMathCall, Inst, RegSet};
use crate::loop_opt::{emit_live_spill_line, emit_unboxed_body};
use ibex_bc::ModuleView;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

fn resolve_math_intrinsic(view: &ModuleView<'_>, mc: &HoistedMathCall) -> Option<(u32, &'static str)> {
    let se = view.string_entry(u32::from(mc.atom_p))?;
    match (se.raw, mc.argc) {
        (b"abs", 1) => Some((90, "fabs")),
        (b"floor", 1) => Some((91, "floor")),
        (b"ceil", 1) => Some((92, "ceil")),
        (b"round", 1) => Some((93, "js_round")),
        (b"trunc", 1) => Some((94, "trunc")),
        (b"min", 2) => Some((95, "js_min")),
        (b"max", 2) => Some((96, "js_max")),
        (b"sqrt", 1) => Some((97, "sqrt")),
        (b"pow", 2) => Some((98, "js_pow")),
        (b"sin", 1) => Some((99, "sin")),
        (b"cos", 1) => Some((100, "cos")),
        (b"log", 1) => Some((101, "log")),
        (b"exp", 1) => Some((102, "exp")),
        (b"imul", 2) => Some((103, "imul")),
        (b"clz32", 1) => Some((104, "clz32")),
        (b"tan", 1) => Some((301, "tan")),
        (b"atan2", 2) => Some((305, "atan2")),
        (b"log2", 1) => Some((306, "log2")),
        (b"log10", 1) => Some((307, "log10")),
        (b"cbrt", 1) => Some((308, "cbrt")),
        (b"hypot", 2) => Some((310, "js_hypot")),
        _ => None,
    }
}

fn emit_hoisted_math_op(
    out: &mut String,
    dst: u8,
    base: u8,
    argc: u8,
    c_fn: &str,
    indent: &str,
) {
    let a0 = base.wrapping_add(2);
    if argc == 1 {
        match c_fn {
            "js_round" => {
                let _ = writeln!(
                    out,
                    "{indent}{{ double _x = _d{a0}, _f = floor(_x); _d{dst} = (_x != _x || !isfinite(_x) || _x == 0.0 || fabs(_x) >= 4503599627370496.0) ? _x : ((_x > 0.0 && _x < 0.5) ? 0.0 : ((_x >= -0.5 && _x < 0.0) ? -0.0 : ((_x - _f >= 0.5) ? (_f + 1.0) : _f))); }}"
                );
            }
            "clz32" => {
                let _ = writeln!(
                    out,
                    "{indent}{{ uint32_t _u = (uint32_t)js_to_i32(_d{a0}); _d{dst} = (double)(_u == 0u ? 32u : (uint32_t)__builtin_clz(_u)); }}"
                );
            }
            _ => {
                let _ = writeln!(out, "{indent}_d{dst} = {c_fn}(_d{a0});");
            }
        }
    } else {
        let a1 = base.wrapping_add(3);
        match c_fn {
            "js_min" => {
                let _ = writeln!(
                    out,
                    "{indent}{{ double _a = _d{a0}, _b = _d{a1}; _d{dst} = (_a != _a || _b != _b) ? NAN : ((_a < _b) ? _a : ((_b < _a) ? _b : ((_a == 0.0 && signbit(_a)) ? _a : _b))); }}"
                );
            }
            "js_max" => {
                let _ = writeln!(
                    out,
                    "{indent}{{ double _a = _d{a0}, _b = _d{a1}; _d{dst} = (_a != _a || _b != _b) ? NAN : ((_a > _b) ? _a : ((_b > _a) ? _b : ((_a == 0.0 && !signbit(_a)) ? _a : _b))); }}"
                );
            }
            "js_pow" => {
                let _ = writeln!(
                    out,
                    "{indent}{{ double _x = _d{a0}, _y = _d{a1}; _d{dst} = (_y != _y) ? NAN : ((_y == 0.0) ? 1.0 : ((_x != _x || (fabs(_x) == 1.0 && isinf(_y))) ? NAN : ((_y == 2.0) ? (_x * _x) : pow(_x, _y)))); }}"
                );
            }
            "js_hypot" => {
                let _ = writeln!(
                    out,
                    "{indent}{{ double _a = _d{a0}, _b = _d{a1}; _d{dst} = (isinf(_a) || isinf(_b)) ? INFINITY : hypot(_a, _b); }}"
                );
            }
            "atan2" => {
                let _ = writeln!(out, "{indent}_d{dst} = atan2(_d{a0}, _d{a1});");
            }
            _ => {
                let _ = writeln!(
                    out,
                    "{indent}_d{dst} = (double)(int32_t)((uint32_t)js_to_i32(_d{a0}) * (uint32_t)js_to_i32(_d{a1}));"
                );
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_typed_numeric_loop(
    out: &mut String,
    view: &ModuleView<'_>,
    body: &[Inst],
    loop_top: usize,
    after_pc: usize,
    ra: u8,
    rb: u8,
    inc_at_backedge: bool,
    is_le: bool,
    top_tested_len_obj: Option<u8>,
    arr_regs: &[(u8, bool)],
    live_in_nums: &[u8],
    written_nums: &[u8],
    all_num_regs: &[u8],
    math_calls: &[HoistedMathCall],
    live_at_loop_top: RegSet,
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
) {
    let mut math_by_pc: BTreeMap<usize, (u32, &'static str, u8, u8, u8)> = BTreeMap::new();
    for mc in math_calls {
        let Some((bid, c_fn)) = resolve_math_intrinsic(view, mc) else {
            return;
        };
        math_by_pc.insert(mc.call_pc, (bid, c_fn, mc.base, mc.dst, mc.argc));
    }
    let live_in_set: BTreeSet<u8> = live_in_nums.iter().copied().collect();
    let mut all_checks: Vec<String> = live_in_nums
        .iter()
        .map(|r| format!("(r{r} < FIRST_TAG_BITS)"))
        .collect();
    all_checks.extend(
        arr_regs
            .iter()
            .map(|(a, _)| format!("((r{a} & PTAG_MASK) == PTAG_OBJECT)")),
    );
    let _ = writeln!(out, "    if (__builtin_expect({}, 1)) {{", all_checks.join(" & "));
    let _ = writeln!(out, "        int _tnl_ok = 1;");
    for &(a, is_wr) in arr_regs {
        let ptr_ty = if is_wr { "uint8_t *" } else { "const uint8_t *" };
        let resolve_fn = if is_wr {
            "ept_resolve_typed_array_rw"
        } else {
            "ept_resolve_typed_array_ro"
        };
        let _ = writeln!(out, "        {ptr_ty}_tdp_{a} = NULL; uint32_t _tlen_{a} = 0u; uint16_t _ttk_{a} = 0xffffu;");
        let _ = writeln!(out, "        {{ uint8_t *_ao = cage + (uint32_t)r{a}; uint32_t _am, _al; memcpy(&_am, _ao, 4); memcpy(&_al, _ao + 4, 4); uint32_t _ak = _am & 0xffu;");
        let frozen_chk = if is_wr { " && (_am & FLAG_FROZEN) == 0u" } else { "" };
        let tk_ok = "(_tk <= 8u)";
        let exact_len = top_tested_len_obj == Some(a);
        let ta_len_ok = if exact_len { " && _al <= _maxe" } else { "" };
        let arr_len_ok = if exact_len { " && _al <= _dl" } else { "" };
        let ta_props_ok = if exact_len { " && _tap == 0u" } else { "" };
        let _ = writeln!(out, "          if (_ak == CELL_TYPED_ARRAY && (_am & FLAG_TA_AUTO_LEN) == 0u{frozen_chk}) {{");
        let _ = writeln!(out, "              uint32_t _abo, _tap, _av; {ptr_ty}_dp; memcpy(&_abo, _ao + 8, 4); memcpy(&_tap, _ao + 32, 4); uint16_t _tk = (uint16_t)(_am >> 16);");
        let _ = writeln!(out, "              if (_abo != 0u{ta_props_ok} && {tk_ok} && {resolve_fn}(vm, _ao, &_dp, &_av)) {{ const uint8_t *_ab = cage + _abo; uint32_t _abm; memcpy(&_abm, _ab, 4); if ((_abm & 0xffu) == CELL_ARRAY_BUFFER && (_abm & FLAG_AB_RESIZABLE) == 0u) {{ uint32_t _es = (_tk <= 2u) ? 1u : ((_tk <= 4u) ? 2u : ((_tk == 8u) ? 8u : 4u)); uint32_t _maxe = _av / _es; if (1{ta_len_ok}) {{ _tdp_{a} = _dp; _tlen_{a} = _al < _maxe ? _al : _maxe; _ttk_{a} = _tk; }} else _tnl_ok = 0; }} else _tnl_ok = 0; }} else _tnl_ok = 0;");
        let _ = writeln!(out, "          }} else if (_ak == CELL_ARRAY && (_am >> 16) == 0u{frozen_chk}) {{");
        let _ = writeln!(out, "              uint32_t _po, _st; memcpy(&_po, _ao + 16, 4); memcpy(&_st, _ao + 12, 4);");
        let _ = writeln!(out, "              if (_po == 0u && _st != 0u) {{ uint32_t _dl; memcpy(&_dl, cage + _st + 8, 4); if (1{arr_len_ok}) {{ _tdp_{a} = cage + _st + 16; _tlen_{a} = _dl < _al ? _dl : _al; _ttk_{a} = 255u; }} else _tnl_ok = 0; }} else _tnl_ok = 0;");
        let _ = writeln!(out, "          }} else _tnl_ok = 0; }}");
    }
    for (mi, mc) in math_calls.iter().enumerate() {
        let (bid, _, _, _, _) = math_by_pc[&mc.call_pc];
        let _ = writeln!(
            out,
            "        uint64_t _tnl_mo_{mi} = ETAG_UNDEFINED, _tnl_mf_{mi} = ETAG_UNDEFINED; (void)_tnl_mo_{mi}; (void)_tnl_mf_{mi};"
        );
        let _ = writeln!(
            out,
            "        if (_tnl_ok) {{ if (inline_pic_get_own_props(cage, vm->global_obj, &ics[{}u], &_tnl_mo_{mi}) && (_tnl_mo_{mi} & PTAG_MASK) == PTAG_OBJECT && (*(cage + (uint32_t)_tnl_mo_{mi}) & 0xffu) == CELL_OBJECT && inline_pic_get_own_props(cage, (uint32_t)_tnl_mo_{mi}, &ics[{}u], &_tnl_mf_{mi}) && (_tnl_mf_{mi} & PTAG_MASK) == PTAG_OBJECT) {{ uint64_t _fh; memcpy(&_fh, cage + (uint32_t)_tnl_mf_{mi}, 8); if ((_fh & 0xffu) != CELL_NATIVE_FN || (uint32_t)(_fh >> 32) != {bid}u) _tnl_ok = 0; }} else _tnl_ok = 0; }}",
            mc.ic_g, mc.ic_p
        );
    }
    let lim_var = if let Some(len_obj) = top_tested_len_obj {
        let _ = writeln!(
            out,
            "        if (__builtin_expect(_tnl_ok && u64_to_f64(r{ra}) < (double)_tlen_{len_obj}, 1)) {{"
        );
        let _ = writeln!(out, "            double _d_tlim = (double)_tlen_{len_obj};");
        "_d_tlim".to_string()
    } else {
        let _ = writeln!(out, "        if (__builtin_expect(_tnl_ok, 1)) {{");
        format!("_d{rb}")
    };
    for &r in all_num_regs {
        if live_in_set.contains(&r) {
            let _ = writeln!(out, "            double _d{r} = u64_to_f64(r{r});");
        } else {
            let _ = writeln!(out, "            double _d{r} = 0.0;");
        }
    }

    // Fast fuel-chunked, bounds-hoisted, kind-specialized auto-vectorizable path:
    // Applies to `for (let i = 0; i < n; i++)` where all array accesses index strictly by `ra`,
    // `ra` is not mutated inside the body, and no non-carried temporary is live at `loop_top`.
    let simple_vec_eligible = inc_at_backedge
        && !is_le
        && !arr_regs.is_empty()
        && body.iter().all(|inst| match inst.op {
            DecodedOp::GetByVal { key, dst, .. } => key == ra && dst != ra,
            DecodedOp::PutByVal { key, .. } => key == ra,
            _ => {
                let (_, defs) = crate::analyze::op_use_def(inst.op, 256);
                !defs.contains(ra)
            }
        })
        && all_num_regs
            .iter()
            .all(|&r| r == ra || r == rb || live_in_set.contains(&r) || !live_at_loop_top.contains(r));

    if simple_vec_eligible {
        emit_vectorizable_typed_chunk_loop(
            out,
            view,
            body,
            loop_top,
            ra,
            &lim_var,
            arr_regs,
            &live_in_set,
            written_nums,
            &math_by_pc,
            live_at_loop_top,
            nregs,
            frame_backed,
            prefix,
        );
    }

    let _ = writeln!(out, "            uint32_t _it_done = 0u;");
    let _ = writeln!(out, "            for (;;) {{");
    let mut written_so_far = BTreeSet::new();
    let mut active_math: BTreeMap<u8, usize> = BTreeMap::new();
    let mut has_top_bail = false;
    for inst in body {
        match inst.op {
            DecodedOp::GetByVal { dst, obj, key } => {
                let pc = inst.pc;
                let _ = writeln!(out, "                {{ double _kd = _d{key}; int32_t _si = (_kd >= 0.0 && _kd <= 2147483647.0) ? (int32_t)_kd : -1;");
                let _ = writeln!(out, "                  if (__builtin_expect(_si < 0 || (double)_si != _kd || (uint32_t)_si >= _tlen_{obj}, 0)) {{");
                for &r in written_nums {
                    if live_in_set.contains(&r) || written_so_far.contains(&r) {
                        let _ = writeln!(out, "                      r{r} = f64_to_u64(_d{r});");
                    } else {
                        let _ = writeln!(out, "                      if (_it_done) r{r} = f64_to_u64(_d{r});");
                    }
                }
                for (&mbase, &mi) in &active_math {
                    let _ = writeln!(out, "                      r{} = _tnl_mo_{mi}; r{mbase} = _tnl_mf_{mi};", mbase.wrapping_add(1));
                }
                if top_tested_len_obj.is_some() && !written_so_far.contains(&rb) {
                    let _ = writeln!(out, "                      r{rb} = f64_to_u64({lim_var});");
                }
                if pc == loop_top {
                    has_top_bail = true;
                    let _ = writeln!(out, "                      goto L_tnl_bail_{loop_top};");
                } else {
                    let _ = writeln!(out, "                      goto L_pc_{pc};");
                }
                let _ = writeln!(out, "                  }}");
                let _ = writeln!(out, "                  uint32_t _ix = (uint32_t)_si;");
                let _ = writeln!(out, "                  if (_ttk_{obj} == 7u) {{ float _fv; memcpy(&_fv, _tdp_{obj} + (size_t)_ix * 4u, 4); _d{dst} = (double)_fv; }}");
                let _ = writeln!(out, "                  else if (_ttk_{obj} == 6u) {{ uint32_t _uv; memcpy(&_uv, _tdp_{obj} + (size_t)_ix * 4u, 4); _d{dst} = (double)_uv; }}");
                let _ = writeln!(out, "                  else if (_ttk_{obj} == 0u || _ttk_{obj} == 2u) {{ _d{dst} = (double)_tdp_{obj}[_ix]; }}");
                let _ = writeln!(out, "                  else if (_ttk_{obj} == 8u || _ttk_{obj} == 255u) {{ memcpy(&_d{dst}, _tdp_{obj} + (size_t)_ix * 8u, 8); }}");
                let _ = writeln!(out, "                  else if (_ttk_{obj} == 5u) {{ int32_t _iv; memcpy(&_iv, _tdp_{obj} + (size_t)_ix * 4u, 4); _d{dst} = (double)_iv; }}");
                let _ = writeln!(out, "                  else if (_ttk_{obj} == 1u) {{ _d{dst} = (double)(int8_t)_tdp_{obj}[_ix]; }}");
                let _ = writeln!(out, "                  else if (_ttk_{obj} == 3u) {{ int16_t _iv; memcpy(&_iv, _tdp_{obj} + (size_t)_ix * 2u, 2); _d{dst} = (double)_iv; }}");
                let _ = writeln!(out, "                  else {{ uint16_t _uv; memcpy(&_uv, _tdp_{obj} + (size_t)_ix * 2u, 2); _d{dst} = (double)_uv; }} }}");
                written_so_far.insert(dst);
            }
            DecodedOp::PutByVal { obj, key, val } => {
                let pc = inst.pc;
                let _ = writeln!(out, "                {{ double _kd = _d{key}; int32_t _si = (_kd >= 0.0 && _kd <= 2147483647.0) ? (int32_t)_kd : -1;");
                let _ = writeln!(out, "                  if (__builtin_expect(_si < 0 || (double)_si != _kd || (uint32_t)_si >= _tlen_{obj}, 0)) {{");
                for &r in written_nums {
                    if live_in_set.contains(&r) || written_so_far.contains(&r) {
                        let _ = writeln!(out, "                      r{r} = f64_to_u64(_d{r});");
                    } else {
                        let _ = writeln!(out, "                      if (_it_done) r{r} = f64_to_u64(_d{r});");
                    }
                }
                for (&mbase, &mi) in &active_math {
                    let _ = writeln!(out, "                      r{} = _tnl_mo_{mi}; r{mbase} = _tnl_mf_{mi};", mbase.wrapping_add(1));
                }
                if top_tested_len_obj.is_some() && !written_so_far.contains(&rb) {
                    let _ = writeln!(out, "                      r{rb} = f64_to_u64({lim_var});");
                }
                if pc == loop_top {
                    has_top_bail = true;
                    let _ = writeln!(out, "                      goto L_tnl_bail_{loop_top};");
                } else {
                    let _ = writeln!(out, "                      goto L_pc_{pc};");
                }
                let _ = writeln!(out, "                  }}");
                let _ = writeln!(out, "                  uint32_t _ix = (uint32_t)_si;");
                let _ = writeln!(out, "                  if (_ttk_{obj} == 7u) {{ float _fv = f64_to_f32_safe(_d{val}); memcpy(_tdp_{obj} + (size_t)_ix * 4u, &_fv, 4); }}");
                let _ = writeln!(out, "                  else if (_ttk_{obj} == 6u) {{ uint32_t _uv = (uint32_t)js_to_i32(_d{val}); memcpy(_tdp_{obj} + (size_t)_ix * 4u, &_uv, 4); }}");
                let _ = writeln!(out, "                  else if (_ttk_{obj} == 0u) {{ _tdp_{obj}[_ix] = (uint8_t)js_to_i32(_d{val}); }}");
                let _ = writeln!(out, "                  else if (_ttk_{obj} == 2u) {{ double _cv = _d{val}; _tdp_{obj}[_ix] = (_cv <= 0.0 || _cv != _cv) ? 0u : ((_cv >= 255.0) ? 255u : (uint8_t)rint(_cv)); }}");
                let _ = writeln!(out, "                  else if (_ttk_{obj} == 8u || _ttk_{obj} == 255u) {{ double _dv = _d{val}; memcpy(_tdp_{obj} + (size_t)_ix * 8u, &_dv, 8); }}");
                let _ = writeln!(out, "                  else if (_ttk_{obj} == 5u) {{ int32_t _iv = js_to_i32(_d{val}); memcpy(_tdp_{obj} + (size_t)_ix * 4u, &_iv, 4); }}");
                let _ = writeln!(out, "                  else if (_ttk_{obj} == 1u) {{ _tdp_{obj}[_ix] = (uint8_t)(int8_t)js_to_i32(_d{val}); }}");
                let _ = writeln!(out, "                  else if (_ttk_{obj} == 3u) {{ int16_t _iv = (int16_t)js_to_i32(_d{val}); memcpy(_tdp_{obj} + (size_t)_ix * 2u, &_iv, 2); }}");
                let _ = writeln!(out, "                  else {{ uint16_t _uv = (uint16_t)js_to_i32(_d{val}); memcpy(_tdp_{obj} + (size_t)_ix * 2u, &_uv, 2); }} }}");
            }
            DecodedOp::GetGlobalById { .. } => {}
            DecodedOp::GetById { dst, ic, .. } => {
                if let Some((mi, _)) = math_calls
                    .iter()
                    .enumerate()
                    .find(|(_, mc)| mc.base == dst && mc.ic_p == u16::from(ic) && mc.call_pc > inst.pc)
                {
                    active_math.insert(dst, mi);
                }
            }
            DecodedOp::Call { dst, base, argc } => {
                active_math.remove(&base);
                let (_, c_fn, _, _, _) = math_by_pc[&inst.pc];
                emit_hoisted_math_op(out, dst, base, argc, c_fn, "                ");
                written_so_far.insert(dst);
            }
            _ => {
                emit_unboxed_body(out, view, core::slice::from_ref(inst), None, "                ");
                let (_, defs) = crate::analyze::op_use_def(inst.op, 256);
                for r in defs.iter() {
                    written_so_far.insert(r);
                }
            }
        }
    }
    if inc_at_backedge {
        let _ = writeln!(out, "                _d{ra} += 1.0;");
    }
    let cmp = if is_le { "<=" } else { "<" };
    if top_tested_len_obj.is_some() {
        let _ = writeln!(out, "                _it_done = 1u;");
        let _ = writeln!(out, "                if (__builtin_expect(--budget == 0u, 0)) {{");
        let _ = writeln!(out, "                    vm->fp = fp; vm->cur_ip = fm->code + {loop_top}u;");
        let _ = writeln!(out, "                    budget = ibex_slow_budget(vm);");
        let _ = writeln!(out, "                    if (__builtin_expect(budget == 0u, 0)) {{");
        for &r in written_nums {
            let _ = writeln!(out, "                        r{r} = f64_to_u64(_d{r});");
        }
        emit_live_spill_line(
            out,
            "                        ",
            live_at_loop_top,
            loop_top,
            nregs,
            frame_backed,
            prefix,
        );
        let _ = writeln!(out, "                        vm->paused_regs = fp->regs;");
        let _ = writeln!(out, "                        vm->paused_ics = fm->ics;");
        let _ = writeln!(out, "                        vm->fuel_budget_left = 0u;");
        let _ = writeln!(out, "                        return DISPATCH_BUDGET;");
        let _ = writeln!(out, "                    }}");
        let _ = writeln!(out, "                }}");
        let _ = writeln!(out, "                if (__builtin_expect(_d{ra} {cmp} {lim_var}, 1)) continue;");
        let _ = writeln!(out, "                break;");
    } else {
        let _ = writeln!(out, "                if (__builtin_expect(_d{ra} {cmp} {lim_var}, 1)) {{");
        let _ = writeln!(out, "                    _it_done = 1u;");
        let _ = writeln!(out, "                    if (__builtin_expect(--budget == 0u, 0)) {{");
        let _ = writeln!(out, "                        vm->fp = fp; vm->cur_ip = fm->code + {loop_top}u;");
        let _ = writeln!(out, "                        budget = ibex_slow_budget(vm);");
        let _ = writeln!(out, "                        if (__builtin_expect(budget == 0u, 0)) {{");
        for &r in written_nums {
            let _ = writeln!(out, "                            r{r} = f64_to_u64(_d{r});");
        }
        emit_live_spill_line(
            out,
            "                            ",
            live_at_loop_top,
            loop_top,
            nregs,
            frame_backed,
            prefix,
        );
        let _ = writeln!(out, "                            vm->paused_regs = fp->regs;");
        let _ = writeln!(out, "                            vm->paused_ics = fm->ics;");
        let _ = writeln!(out, "                            vm->fuel_budget_left = 0u;");
        let _ = writeln!(out, "                            return DISPATCH_BUDGET;");
        let _ = writeln!(out, "                        }}");
        let _ = writeln!(out, "                    }}");
        let _ = writeln!(out, "                    continue;");
        let _ = writeln!(out, "                }}");
        let _ = writeln!(out, "                break;");
    }
    let _ = writeln!(out, "            }}");
    for &r in written_nums {
        let _ = writeln!(out, "            r{r} = f64_to_u64(_d{r});");
    }
    if top_tested_len_obj.is_some() {
        let _ = writeln!(out, "            r{rb} = f64_to_u64({lim_var});");
    }
    let _ = writeln!(out, "            goto L_pc_{after_pc};");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    if has_top_bail {
        let _ = writeln!(out, "L_tnl_bail_{loop_top}: ;");
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_vectorizable_typed_chunk_loop(
    out: &mut String,
    view: &ModuleView<'_>,
    body: &[Inst],
    loop_top: usize,
    ra: u8,
    lim_var: &str,
    arr_regs: &[(u8, bool)],
    live_in_set: &BTreeSet<u8>,
    written_nums: &[u8],
    math_by_pc: &BTreeMap<usize, (u32, &'static str, u8, u8, u8)>,
    live_at_loop_top: RegSet,
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
) {
    let first_arr = arr_regs[0].0;
    let carried: Vec<u8> = written_nums
        .iter()
        .copied()
        .filter(|&r| r != ra && live_in_set.contains(&r))
        .collect();

    // Check integer bounds [0, lim), budget > 0, uniform TypedArrayKind, all bounds <= _tlen,
    // and no partial overlap between written arrays and any other array.
    let _ = writeln!(out, "            if (__builtin_expect(_d{ra} >= 0.0 && _d{ra} <= 2147483646.0 && {lim_var} >= 0.0 && {lim_var} <= 2147483647.0 && budget > 0u, 1)) {{");
    let _ = writeln!(out, "                uint32_t _vi = (uint32_t)_d{ra}, _vlim = (uint32_t){lim_var};");
    let mut bounds_cond = format!(
        "(double)_vi == _d{ra} && (double)_vlim == {lim_var} && _vi + 1u < _vlim && _vlim <= _tlen_{first_arr}"
    );
    let _ = writeln!(out, "                uint16_t _utk = (_ttk_{first_arr} == 255u) ? 8u : _ttk_{first_arr};");
    let mut uniform_cond = String::from("1");
    for &(a, _) in &arr_regs[1..] {
        let _ = write!(bounds_cond, " && _vlim <= _tlen_{a}");
        let _ = write!(
            uniform_cond,
            " && (((_ttk_{a} == 255u) ? 8u : _ttk_{a}) == _utk)"
        );
    }
    let _ = writeln!(out, "                if (__builtin_expect({bounds_cond}, 1)) {{");
    let emitted_int_red = if let Some((arr_reg, acc_reg, op_str, need_int_acc)) =
        match_int32_typed_reduction(body, ra, arr_regs, &carried)
    {
        emit_int32_reduction_chunk_loop(
            out,
            loop_top,
            ra,
            arr_reg,
            acc_reg,
            op_str,
            need_int_acc,
            live_at_loop_top,
            nregs,
            frame_backed,
            prefix,
        );
        true
    } else if let Some(pair_red) = match_pair_int32_reduction(body, ra, arr_regs, &carried) {
        emit_pair_int32_reduction_chunk_loop(
            out,
            loop_top,
            ra,
            pair_red,
            live_at_loop_top,
            nregs,
            frame_backed,
            prefix,
        );
        true
    } else if let Some((a0, a1, acc_reg)) = match_pair_u8_f64_dot(body, ra, arr_regs, &carried) {
        emit_pair_u8_f64_dot_chunk_loop(
            out,
            loop_top,
            ra,
            a0,
            a1,
            acc_reg,
            live_at_loop_top,
            nregs,
            frame_backed,
            prefix,
        );
        true
    } else {
        false
    };
    let else_kw = if emitted_int_red { "else " } else { "" };
    let _ = writeln!(out, "                    {else_kw}if (__builtin_expect({uniform_cond}, 1)) {{");
    let _ = writeln!(out, "                    size_t _ves = (_utk == 0u || _utk == 2u) ? 1u : ((_utk == 8u) ? 8u : 4u);");
    let _ = writeln!(out, "                    size_t _vbytes = (size_t)_vlim * _ves;");
    let mut no_overlap = String::from("1");
    for (idx_w, &(aw, is_wr)) in arr_regs.iter().enumerate() {
        if !is_wr {
            continue;
        }
        for (idx_o, &(ao, _)) in arr_regs.iter().enumerate() {
            if idx_w == idx_o {
                continue;
            }
            let _ = write!(
                no_overlap,
                " && ((uintptr_t)_tdp_{aw} == (uintptr_t)_tdp_{ao} || (uintptr_t)_tdp_{aw} + _vbytes <= (uintptr_t)_tdp_{ao} || (uintptr_t)_tdp_{ao} + _vbytes <= (uintptr_t)_tdp_{aw})"
            );
        }
    }
    let _ = writeln!(
        out,
        "                    if (__builtin_expect((_utk == 7u || _utk == 8u || _utk == 5u || _utk == 6u || _utk == 0u || _utk == 2u) && ({no_overlap}), 1)) {{"
    );
    let _ = writeln!(out, "                        while (_vi + 1u < _vlim) {{");
    let _ = writeln!(out, "                            uint32_t _rem = (_vlim - 1u) - _vi;");
    let _ = writeln!(out, "                            uint32_t _chunk = _rem < budget ? _rem : budget;");
    let _ = writeln!(out, "                            uint32_t _vend = _vi + _chunk;");
    let _ = writeln!(out, "                            switch (_utk) {{");
    for &(kind_id, c_ty, is_float) in &[
        (7u16, "float", true),
        (8u16, "double", true),
        (5u16, "int32_t", false),
        (6u16, "uint32_t", false),
        (0u16, "uint8_t", false),
        (2u16, "uint8_t", false),
    ] {
        let _ = writeln!(out, "                            case {kind_id}u: {{");
        let _ = writeln!(out, "#if defined(__clang__)");
        let _ = writeln!(out, "#pragma clang loop vectorize(enable) interleave(enable)");
        let _ = writeln!(out, "#endif");
        let _ = writeln!(out, "                                for (uint32_t _k = _vi; _k < _vend; _k++) {{");
        let _ = writeln!(out, "                                    int32_t _ic = (int32_t)_k; (void)_ic;");
        for inst in body {
            match inst.op {
                DecodedOp::GetByVal { dst, obj, .. } => {
                    let elem_sz = match kind_id {
                        0 | 2 => 1,
                        8 => 8,
                        _ => 4,
                    };
                    if elem_sz == 1 {
                        let _ = writeln!(out, "                                    _d{dst} = (double)_tdp_{obj}[_k];");
                    } else {
                        let _ = writeln!(
                            out,
                            "                                    {{ {c_ty} _tv; memcpy(&_tv, _tdp_{obj} + (size_t)_k * {elem_sz}u, {elem_sz}); _d{dst} = (double)_tv; }}"
                        );
                    }
                }
                DecodedOp::PutByVal { obj, val, .. } => {
                    let elem_sz = match kind_id {
                        0 | 2 => 1,
                        8 => 8,
                        _ => 4,
                    };
                    if is_float {
                        let conv = if kind_id == 7 {
                            format!("f64_to_f32_safe(_d{val})")
                        } else {
                            format!("({c_ty})_d{val}")
                        };
                        let _ = writeln!(
                            out,
                            "                                    {{ {c_ty} _tv = {conv}; memcpy(_tdp_{obj} + (size_t)_k * {elem_sz}u, &_tv, {elem_sz}); }}"
                        );
                    } else if kind_id == 2 {
                        let _ = writeln!(
                            out,
                            "                                    {{ double _cv = _d{val}; _tdp_{obj}[_k] = (_cv <= 0.0 || _cv != _cv) ? 0u : ((_cv >= 255.0) ? 255u : (uint8_t)rint(_cv)); }}"
                        );
                    } else if elem_sz == 1 {
                        let _ = writeln!(
                            out,
                            "                                    _tdp_{obj}[_k] = (uint8_t)js_to_i32(_d{val});"
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "                                    {{ {c_ty} _tv = ({c_ty})js_to_i32(_d{val}); memcpy(_tdp_{obj} + (size_t)_k * {elem_sz}u, &_tv, {elem_sz}); }}"
                        );
                    }
                }
                DecodedOp::GetGlobalById { .. } | DecodedOp::GetById { .. } => {}
                DecodedOp::Call { dst, base, argc } => {
                    let (_, c_fn, _, _, _) = math_by_pc[&inst.pc];
                    emit_hoisted_math_op(out, dst, base, argc, c_fn, "                                    ");
                }
                _ => {
                    emit_unboxed_body(
                        out,
                        view,
                        core::slice::from_ref(inst),
                        Some(ra),
                        "                                    ",
                    );
                }
            }
        }
        let _ = writeln!(out, "                                }}");
        let _ = writeln!(out, "                                break;");
        let _ = writeln!(out, "                            }}");
    }
    let _ = writeln!(out, "                            default: break;");
    let _ = writeln!(out, "                            }}");
    let _ = writeln!(out, "                            _vi = _vend;");
    let _ = writeln!(out, "                            budget -= _chunk;");
    let _ = writeln!(out, "                            if (__builtin_expect(budget == 0u, 0)) {{");
    let _ = writeln!(out, "                                vm->fp = fp; vm->cur_ip = fm->code + {loop_top}u;");
    let _ = writeln!(out, "                                budget = ibex_slow_budget(vm);");
    let _ = writeln!(out, "                                if (__builtin_expect(budget == 0u, 0)) {{");
    let _ = writeln!(out, "                                    r{ra} = f64_to_u64((double)_vi);");
    for &r in &carried {
        let _ = writeln!(out, "                                    r{r} = f64_to_u64(_d{r});");
    }
    emit_live_spill_line(
        out,
        "                                    ",
        live_at_loop_top,
        loop_top,
        nregs,
        frame_backed,
        prefix,
    );
    let _ = writeln!(out, "                                    vm->paused_regs = fp->regs;");
    let _ = writeln!(out, "                                    vm->paused_ics = fm->ics;");
    let _ = writeln!(out, "                                    vm->fuel_budget_left = 0u;");
    let _ = writeln!(out, "                                    return DISPATCH_BUDGET;");
    let _ = writeln!(out, "                                }}");
    let _ = writeln!(out, "                            }}");
    let _ = writeln!(out, "                        }}");
    let _ = writeln!(out, "                        _d{ra} = (double)_vi;");
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                    }}");
    if arr_regs.len() == 2 {
        emit_mixed_pair_typed_chunk_loop(
            out,
            view,
            body,
            loop_top,
            ra,
            arr_regs,
            &carried,
            math_by_pc,
            live_at_loop_top,
            nregs,
            frame_backed,
            prefix,
        );
    }
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
}

#[allow(clippy::too_many_arguments)]
fn emit_mixed_pair_typed_chunk_loop(
    out: &mut String,
    view: &ModuleView<'_>,
    body: &[Inst],
    loop_top: usize,
    ra: u8,
    arr_regs: &[(u8, bool)],
    carried: &[u8],
    math_by_pc: &BTreeMap<usize, (u32, &'static str, u8, u8, u8)>,
    live_at_loop_top: RegSet,
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
) {
    let (a0, wr0) = arr_regs[0];
    let (a1, wr1) = arr_regs[1];
    let _ = writeln!(out, "                    else {{");
    let _ = writeln!(
        out,
        "                        uint16_t _mk0 = (_ttk_{a0} == 255u) ? 8u : _ttk_{a0}, _mk1 = (_ttk_{a1} == 255u) ? 8u : _ttk_{a1};"
    );
    let _ = writeln!(
        out,
        "                        size_t _mb0 = (size_t)_vlim * ((_mk0 == 0u || _mk0 == 2u) ? 1u : ((_mk0 == 8u) ? 8u : 4u));"
    );
    let _ = writeln!(
        out,
        "                        size_t _mb1 = (size_t)_vlim * ((_mk1 == 0u || _mk1 == 2u) ? 1u : ((_mk1 == 8u) ? 8u : 4u));"
    );
    let disj_chk = if wr0 || wr1 {
        format!(
            "((uintptr_t)_tdp_{a0} + _mb0 <= (uintptr_t)_tdp_{a1} || (uintptr_t)_tdp_{a1} + _mb1 <= (uintptr_t)_tdp_{a0})"
        )
    } else {
        "1".to_string()
    };
    let _ = writeln!(out, "                        uint32_t _mpair = ((uint32_t)_mk0 << 4) | (uint32_t)_mk1;");
    let _ = writeln!(
        out,
        "                        if ({disj_chk} && (_mpair == 0x70u || _mpair == 0x07u || _mpair == 0x80u || _mpair == 0x08u || _mpair == 0x87u || _mpair == 0x78u || _mpair == 0x75u || _mpair == 0x57u || _mpair == 0x85u || _mpair == 0x58u || _mpair == 0x82u || _mpair == 0x28u || _mpair == 0x72u || _mpair == 0x27u || _mpair == 0x52u || _mpair == 0x25u)) {{"
    );
    let _ = writeln!(out, "                            while (_vi + 1u < _vlim) {{");
    let _ = writeln!(out, "                                uint32_t _rem = (_vlim - 1u) - _vi;");
    let _ = writeln!(out, "                                uint32_t _chunk = _rem < budget ? _rem : budget;");
    let _ = writeln!(out, "                                uint32_t _vend = _vi + _chunk;");
    let _ = writeln!(out, "                                switch (_mpair) {{");
    let pairs: &[(u16, u16)] = &[
        (7, 0), (0, 7), (8, 0), (0, 8), (8, 7), (7, 8), (7, 5), (5, 7), (8, 5), (5, 8),
        (8, 2), (2, 8), (7, 2), (2, 7), (5, 2), (2, 5),
    ];
    for &(k0, k1) in pairs {
        let code = ((k0 as u32) << 4) | (k1 as u32);
        let _ = writeln!(out, "                                case 0x{code:02x}u: {{");
        let _ = writeln!(out, "#if defined(__clang__)");
        let _ = writeln!(out, "#pragma clang loop vectorize(enable) interleave(enable)");
        let _ = writeln!(out, "#endif");
        let _ = writeln!(out, "                                    for (uint32_t _k = _vi; _k < _vend; _k++) {{");
        let _ = writeln!(out, "                                        int32_t _ic = (int32_t)_k; (void)_ic;");
        for inst in body {
            match inst.op {
                DecodedOp::GetByVal { dst, obj, .. } => {
                    let k = if obj == a0 { k0 } else { k1 };
                    emit_typed_load(out, obj, dst, k, "                                        ");
                }
                DecodedOp::PutByVal { obj, val, .. } => {
                    let k = if obj == a0 { k0 } else { k1 };
                    emit_typed_store(out, obj, val, k, "                                        ");
                }
                DecodedOp::GetGlobalById { .. } | DecodedOp::GetById { .. } => {}
                DecodedOp::Call { dst, base, argc } => {
                    let (_, c_fn, _, _, _) = math_by_pc[&inst.pc];
                    emit_hoisted_math_op(out, dst, base, argc, c_fn, "                                        ");
                }
                _ => {
                    emit_unboxed_body(
                        out,
                        view,
                        core::slice::from_ref(inst),
                        Some(ra),
                        "                                        ",
                    );
                }
            }
        }
        let _ = writeln!(out, "                                    }}");
        let _ = writeln!(out, "                                    break;");
        let _ = writeln!(out, "                                }}");
    }
    let _ = writeln!(out, "                                default: break;");
    let _ = writeln!(out, "                                }}");
    let _ = writeln!(out, "                                _vi = _vend;");
    let _ = writeln!(out, "                                budget -= _chunk;");
    let _ = writeln!(out, "                                if (__builtin_expect(budget == 0u, 0)) {{");
    let _ = writeln!(out, "                                    vm->fp = fp; vm->cur_ip = fm->code + {loop_top}u;");
    let _ = writeln!(out, "                                    budget = ibex_slow_budget(vm);");
    let _ = writeln!(out, "                                    if (__builtin_expect(budget == 0u, 0)) {{");
    let _ = writeln!(out, "                                        r{ra} = f64_to_u64((double)_vi);");
    for &r in carried {
        let _ = writeln!(out, "                                        r{r} = f64_to_u64(_d{r});");
    }
    emit_live_spill_line(
        out,
        "                                        ",
        live_at_loop_top,
        loop_top,
        nregs,
        frame_backed,
        prefix,
    );
    let _ = writeln!(out, "                                        vm->paused_regs = fp->regs;");
    let _ = writeln!(out, "                                        vm->paused_ics = fm->ics;");
    let _ = writeln!(out, "                                        vm->fuel_budget_left = 0u;");
    let _ = writeln!(out, "                                        return DISPATCH_BUDGET;");
    let _ = writeln!(out, "                                    }}");
    let _ = writeln!(out, "                                }}");
    let _ = writeln!(out, "                            }}");
    let _ = writeln!(out, "                            _d{ra} = (double)_vi;");
    let _ = writeln!(out, "                        }}");
    let _ = writeln!(out, "                    }}");
}

fn emit_typed_load(out: &mut String, obj: u8, dst: u8, kind_id: u16, indent: &str) {
    match kind_id {
        0 | 2 => {
            let _ = writeln!(out, "{indent}_d{dst} = (double)_tdp_{obj}[_k];");
        }
        5 => {
            let _ = writeln!(out, "{indent}{{ int32_t _tv; memcpy(&_tv, _tdp_{obj} + (size_t)_k * 4u, 4); _d{dst} = (double)_tv; }}");
        }
        7 => {
            let _ = writeln!(out, "{indent}{{ float _tv; memcpy(&_tv, _tdp_{obj} + (size_t)_k * 4u, 4); _d{dst} = (double)_tv; }}");
        }
        _ => {
            let _ = writeln!(out, "{indent}{{ double _tv; memcpy(&_tv, _tdp_{obj} + (size_t)_k * 8u, 8); _d{dst} = _tv; }}");
        }
    }
}

fn emit_typed_store(out: &mut String, obj: u8, val: u8, kind_id: u16, indent: &str) {
    match kind_id {
        0 => {
            let _ = writeln!(out, "{indent}_tdp_{obj}[_k] = (uint8_t)js_to_i32(_d{val});");
        }
        2 => {
            let _ = writeln!(out, "{indent}{{ double _cv = _d{val}; _tdp_{obj}[_k] = (_cv <= 0.0 || _cv != _cv) ? 0u : ((_cv >= 255.0) ? 255u : (uint8_t)rint(_cv)); }}");
        }
        5 => {
            let _ = writeln!(out, "{indent}{{ int32_t _tv = js_to_i32(_d{val}); memcpy(_tdp_{obj} + (size_t)_k * 4u, &_tv, 4); }}");
        }
        7 => {
            let _ = writeln!(out, "{indent}{{ float _tv = f64_to_f32_safe(_d{val}); memcpy(_tdp_{obj} + (size_t)_k * 4u, &_tv, 4); }}");
        }
        _ => {
            let _ = writeln!(out, "{indent}{{ double _tv = _d{val}; memcpy(_tdp_{obj} + (size_t)_k * 8u, &_tv, 8); }}");
        }
    }
}


#[path = "loop_opt_typed_vec.rs"]
mod loop_opt_typed_vec;
pub(crate) use loop_opt_typed_vec::emit_typed_sum_loop;
use loop_opt_typed_vec::*;
