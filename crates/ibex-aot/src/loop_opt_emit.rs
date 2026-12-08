//! Counted-loop C11 code emission helpers.

use super::*;

/// Emit the guarded specialized fast loop right after `L_pc_{loop_top}:`.
/// If the runtime guard fails, execution falls through seamlessly to the generic bytecode C body!
#[allow(clippy::too_many_arguments)]
pub fn emit_counted_loop(
    out: &mut String,
    view: &ModuleView<'_>,
    insts: &[Inst],
    cl: &CountedLoop,
    live_at_loop_top: RegSet,
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
    num_leaves: &[(u32, u16, Option<u64>)],
) {
    match *cl {
        CountedLoop::Uint8Sum {
            loop_top,
            after_pc,
            obj,
            ra,
            rb,
            acc,
            elem,
            top_tested,
        } => {
            crate::loop_opt_typed::emit_typed_sum_loop(
                out,
                loop_top,
                after_pc,
                obj,
                ra,
                rb,
                acc,
                elem,
                top_tested,
                live_at_loop_top,
                nregs,
                frame_backed,
                prefix,
            );
        }
        CountedLoop::PureNumeric {
            loop_top,
            inc_idx,
            after_pc,
            ra,
            rb,
            step,
            ref live_in,
            ref written,
            ref all_regs,
        } => {
            let top_idx = insts.iter().position(|i| i.pc == loop_top).unwrap();
            let body = &insts[top_idx..inc_idx];
            emit_pure_numeric_loop(
                out,
                view,
                body,
                loop_top,
                after_pc,
                ra,
                rb,
                step,
                live_in,
                written,
                all_regs,
                live_at_loop_top,
                nregs,
                frame_backed,
                prefix,
            );
        }
        CountedLoop::DenseArrayReadLoop {
            loop_top,
            inc_idx,
            ra,
            rb,
            arr,
            ref elem_regs,
            ref live_in_nums,
            ref carried_nums,
            ref all_num_regs,
        } => {
            let top_idx = insts.iter().position(|i| i.pc == loop_top).unwrap();
            let body = &insts[top_idx..inc_idx];
            emit_dense_array_read_loop(
                out,
                view,
                body,
                loop_top,
                ra,
                rb,
                arr,
                elem_regs,
                live_in_nums,
                carried_nums,
                all_num_regs,
                live_at_loop_top,
                nregs,
                frame_backed,
                prefix,
            );
        }
        CountedLoop::TypedNumericLoop {
            loop_top,
            back_idx,
            after_pc,
            ra,
            rb,
            inc_at_backedge,
            is_le,
            top_tested_len_obj,
            ref arr_regs,
            ref live_in_nums,
            ref written_nums,
            ref all_num_regs,
            ref math_calls,
        } => {
            let top_idx = insts.iter().position(|i| i.pc == loop_top).unwrap();
            let body = if top_tested_len_obj.is_some() {
                &insts[(top_idx + 3)..(back_idx - 1)]
            } else {
                &insts[top_idx..back_idx]
            };
            crate::loop_opt_typed::emit_typed_numeric_loop(
                out,
                view,
                body,
                loop_top,
                after_pc,
                ra,
                rb,
                inc_at_backedge,
                is_le,
                top_tested_len_obj,
                arr_regs,
                live_in_nums,
                written_nums,
                all_num_regs,
                math_calls,
                live_at_loop_top,
                nregs,
                frame_backed,
                prefix,
            );
        }
        CountedLoop::CallLeafLoop {
            loop_top,
            inc_idx,
            ra,
            rb,
            call,
            ref live_in_nums,
            ref carried_nums,
            ref all_num_regs,
        } => {
            crate::loop_opt_call::emit_call_leaf_loop(
                out,
                view,
                insts,
                loop_top,
                inc_idx,
                ra,
                rb,
                call,
                live_in_nums,
                carried_nums,
                all_num_regs,
                live_at_loop_top,
                prefix,
                num_leaves,
            );
        }
        CountedLoop::StringByteLoop {
            loop_top,
            ra,
            rb,
            str_reg,
            acc,
            ic,
            kind,
            ..
        } => {
            crate::loop_opt_str::emit_string_byte_loop(
                out,
                loop_top,
                ra,
                rb,
                str_reg,
                acc,
                ic,
                kind,
                live_at_loop_top,
                nregs,
                frame_backed,
                prefix,
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_dense_array_read_loop(
    out: &mut String,
    view: &ModuleView<'_>,
    body: &[Inst],
    loop_top: usize,
    ra: u8,
    rb: u8,
    arr: u8,
    elem_regs: &[u8],
    live_in_nums: &[u8],
    carried_nums: &[u8],
    all_num_regs: &[u8],
    live_at_loop_top: RegSet,
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
) {
    // Soundness guard for exception handlers (`try`/`catch` enclosing the loop):
    // If any non-carried written register (including `elem_regs`) is live at `loop_top`
    // (e.g. observable by a `catch` handler if a subsequent iteration throws on replay),
    // skip the specialized fast loop rather than dropping its committed write on bailout.
    for &er in elem_regs {
        if live_at_loop_top.contains(er) {
            return;
        }
    }
    for &r in all_num_regs {
        if r != ra && r != rb && !live_in_nums.contains(&r) && live_at_loop_top.contains(r) {
            return;
        }
    }

    let mut guard = format!(
        "((r{arr} & PTAG_MASK) == PTAG_OBJECT) & (r{ra} < FIRST_TAG_BITS) & (r{rb} < FIRST_TAG_BITS)"
    );
    for &r in live_in_nums {
        if r != ra && r != rb {
            let _ = write!(guard, " & (r{r} < FIRST_TAG_BITS)");
        }
    }
    let _ = writeln!(out, "    if (__builtin_expect({guard}, 1)) {{");
    let _ = writeln!(out, "        const uint8_t *_ao = cage + (uint32_t)r{arr};");
    let _ = writeln!(out, "        uint32_t _am; memcpy(&_am, _ao, 4);");
    let _ = writeln!(
        out,
        "        if (__builtin_expect((_am & 0xffu) == CELL_ARRAY && ((_am >> 16) == 1u || (_am >> 16) == 2u), 1)) {{"
    );
    let _ = writeln!(
        out,
        "            double _di = u64_to_f64(r{ra}), _dlim = u64_to_f64(r{rb});"
    );
    let _ = writeln!(
        out,
        "            if (__builtin_expect(_di >= 0.0 && _di <= 2147483646.0 && _dlim >= 0.0 && _dlim <= 2147483647.0 && r{ra} != UINT64_C(0x8000000000000000), 1)) {{"
    );
    let _ = writeln!(
        out,
        "                uint32_t _i = (uint32_t)_di, _lim = (uint32_t)_dlim, _alen, _st_off;"
    );
    let _ = writeln!(
        out,
        "                memcpy(&_alen, _ao + 4, 4); memcpy(&_st_off, _ao + 12, 4);"
    );
    let _ = writeln!(
        out,
        "                if (__builtin_expect(budget > 0u && _st_off != 0u && (double)_i == _di && (double)_lim == _dlim && _i + 1u < _lim && _lim <= _alen, 1)) {{"
    );
    let _ = writeln!(
        out,
        "                    uint32_t _sva_len; memcpy(&_sva_len, cage + _st_off + 8, 4);"
    );
    let _ = writeln!(
        out,
        "                    if (__builtin_expect(_lim <= _sva_len, 1)) {{"
    );
    let _ = writeln!(
        out,
        "                    const uint8_t *_sva_data = cage + _st_off + 16;"
    );
    for &r in all_num_regs {
        if r == ra {
            continue;
        }
        if live_in_nums.contains(&r) {
            let _ = writeln!(out, "                    double _d{r} = u64_to_f64(r{r});");
        } else {
            let _ = writeln!(out, "                    double _d{r} = 0.0;");
        }
    }
    let _ = writeln!(out, "                    int _bailed = 0;");
    let _ = writeln!(out, "                    while (_i + 1u < _lim) {{");
    let _ = writeln!(out, "                        uint32_t _rem = (_lim - 1u) - _i;");
    let _ = writeln!(
        out,
        "                        uint32_t _chunk = _rem < budget ? _rem : budget;"
    );
    let _ = writeln!(out, "                        uint32_t _end = _i + _chunk;");
    let _ = writeln!(out, "                        uint32_t _k = _i;");
    let _ = writeln!(out, "                        for (; _k < _end; _k++) {{");
    let _ = writeln!(out, "                            int32_t _ic = (int32_t)_k;");
    let _ = writeln!(out, "                            (void)_ic;");
    for &r in carried_nums {
        let _ = writeln!(out, "                            double _snap_{r} = _d{r};");
    }
    for &er in elem_regs {
        let _ = writeln!(
            out,
            "                            const uint8_t *_eo_{er} = NULL; uint32_t _esh_{er} = 0u, _eic_{er} = 0u;"
        );
    }
    for inst in body {
        match inst.op {
            DecodedOp::GetByVal { dst, .. } => {
                let _ = writeln!(
                    out,
                    "                            {{ uint32_t _esv; memcpy(&_esv, _sva_data + (size_t)_k * 4u, 4);"
                );
                let _ = writeln!(
                    out,
                    "                              if (__builtin_expect((_esv & STAG_MASK) != STAG_OBJECT, 0)) goto L_dar_bail_{loop_top};"
                );
                let _ = writeln!(
                    out,
                    "                              _eo_{dst} = cage + (_esv & ~7u); uint32_t _em; memcpy(&_em, _eo_{dst}, 4);"
                );
                let _ = writeln!(
                    out,
                    "                              if (__builtin_expect((_em & 0xffu) != CELL_OBJECT, 0)) goto L_dar_bail_{loop_top};"
                );
                let _ = writeln!(
                    out,
                    "                              _eic_{dst} = _em >> 16; memcpy(&_esh_{dst}, _eo_{dst} + 4, 4); }}"
                );
            }
            DecodedOp::GetById { dst, obj, ic, .. } => {
                let _ = writeln!(
                    out,
                    "                            {{ const Pic4 *_p = &ics[{ic}u]; uint32_t _slot;"
                );
                let _ = writeln!(
                    out,
                    "                              if (__builtin_expect(_p->entries[0].shape_id == _esh_{obj} && (_p->entries[0].kind_epoch & 0xffu) == PIC_OWN_INLINE, 1)) {{ _slot = _p->entries[0].slot; }}"
                );
                let _ = writeln!(
                    out,
                    "                              else if (_p->entries[1].shape_id == _esh_{obj} && (_p->entries[1].kind_epoch & 0xffu) == PIC_OWN_INLINE) {{ _slot = _p->entries[1].slot; }}"
                );
                let _ = writeln!(
                    out,
                    "                              else if (_p->entries[2].shape_id == _esh_{obj} && (_p->entries[2].kind_epoch & 0xffu) == PIC_OWN_INLINE) {{ _slot = _p->entries[2].slot; }}"
                );
                let _ = writeln!(
                    out,
                    "                              else if (_p->entries[3].shape_id == _esh_{obj} && (_p->entries[3].kind_epoch & 0xffu) == PIC_OWN_INLINE) {{ _slot = _p->entries[3].slot; }}"
                );
                let _ = writeln!(
                    out,
                    "                              else goto L_dar_bail_{loop_top};"
                );
                let _ = writeln!(
                    out,
                    "                              if (__builtin_expect(_slot >= _eic_{obj}, 0)) goto L_dar_bail_{loop_top};"
                );
                let _ = writeln!(
                    out,
                    "                              uint32_t _psv; memcpy(&_psv, _eo_{obj} + 16 + (size_t)_slot * 4u, 4);"
                );
                let _ = writeln!(
                    out,
                    "                              if (__builtin_expect((_psv & STAG_MASK) == STAG_SMI, 1)) {{ _d{dst} = (double)((int32_t)_psv >> 3); }}"
                );
                let _ = writeln!(
                    out,
                    "                              else if ((_psv & STAG_MASK) == STAG_BOXED_DOUBLE) {{ memcpy(&_d{dst}, cage + (_psv & ~7u) + 8, 8); }}"
                );
                let _ = writeln!(
                    out,
                    "                              else goto L_dar_bail_{loop_top}; }}"
                );
            }
            _ => {
                emit_unboxed_body(
                    out,
                    view,
                    core::slice::from_ref(inst),
                    Some(ra),
                    "                            ",
                );
            }
        }
    }
    let _ = writeln!(out, "                            continue;");
    let _ = writeln!(out, "                        L_dar_bail_{loop_top}: ;");
    for &r in carried_nums {
        let _ = writeln!(out, "                            _d{r} = _snap_{r};");
    }
    let _ = writeln!(out, "                            budget -= (_k - _i);");
    let _ = writeln!(out, "                            _i = _k;");
    let _ = writeln!(out, "                            _bailed = 1;");
    let _ = writeln!(out, "                            break;");
    let _ = writeln!(out, "                        }}");
    let _ = writeln!(out, "                        if (_bailed) break;");
    let _ = writeln!(out, "                        _i = _end;");
    let _ = writeln!(out, "                        budget -= _chunk;");
    let _ = writeln!(
        out,
        "                        if (__builtin_expect(budget == 0u, 0)) {{"
    );
    let _ = writeln!(out, "                            r{ra} = f64_to_u64((double)_i);");
    for &r in carried_nums {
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
    let _ = writeln!(out, "                            budget = ibex_slow_budget(vm);");
    let _ = writeln!(
        out,
        "                            if (__builtin_expect(budget == 0u, 0)) {{"
    );
    let _ = writeln!(out, "                                vm->paused_regs = fp->regs;");
    let _ = writeln!(out, "                                vm->paused_ics = fm->ics;");
    let _ = writeln!(out, "                                vm->fuel_budget_left = 0u;");
    let _ = writeln!(out, "                                return DISPATCH_BUDGET;");
    let _ = writeln!(out, "                            }}");
    let _ = writeln!(out, "                            cage = vm->cage_base;");
    if !frame_backed {
        for r in live_at_loop_top.iter() {
            let _ = writeln!(out, "                            r{r} = fp->regs[{r}];");
        }
    }
    let _ = writeln!(
        out,
        "                            const uint8_t *_ao2 = cage + (uint32_t)r{arr};"
    );
    let _ = writeln!(
        out,
        "                            memcpy(&_st_off, _ao2 + 12, 4); _sva_data = cage + _st_off + 16;"
    );
    let _ = writeln!(out, "                        }}");
    let _ = writeln!(out, "                    }}");
    // Write back committed state and fall through to general body (either for bailout iter `_k` or final iter `_lim - 1`).
    let _ = writeln!(out, "                    r{ra} = f64_to_u64((double)_i);");
    for &r in carried_nums {
        let _ = writeln!(out, "                    r{r} = f64_to_u64(_d{r});");
    }
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
}

pub(crate) fn emit_live_spill_line(
    out: &mut String,
    ind: &str,
    regs: RegSet,
    pc: usize,
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
) {
    let _ = write!(out, "{ind}{{ uint64_t *_sr = fp->regs; ");
    if !frame_backed {
        for r in regs.iter() {
            let _ = write!(out, "_sr[{r}] = r{r}; ");
        }
    }
    crate::emit::emit_clear_dead(out, "_sr", nregs, regs, prefix);
    let _ = writeln!(out, "vm->fp = fp; vm->cur_ip = fm->code + {pc}u; }}");
}

#[allow(clippy::too_many_arguments)]
fn emit_pure_numeric_loop(
    out: &mut String,
    view: &ModuleView<'_>,
    body: &[Inst],
    loop_top: usize,
    after_pc: usize,
    ra: u8,
    rb: u8,
    step: Option<u32>,
    live_in: &[u8],
    written: &[u8],
    all_regs: &[u8],
    live_at_loop_top: RegSet,
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
) {
    // Guard that every live-in register is a NaN-boxed double (`< FIRST_TAG_BITS`).
    let mut guard = String::new();
    for (idx, &r) in live_in.iter().enumerate() {
        if idx > 0 {
            guard.push_str(" & ");
        }
        let _ = write!(guard, "(r{r} < FIRST_TAG_BITS)");
    }
    let _ = writeln!(out, "    if (__builtin_expect({guard}, 1)) {{");
    for &r in all_regs {
        if live_in.contains(&r) {
            let _ = writeln!(out, "        double _d{r} = u64_to_f64(r{r});");
        } else {
            let _ = writeln!(out, "        double _d{r} = 0.0;");
        }
    }

    if let Some(st) = step {
        // Chunked exact integer-step fast path (eliminates per-iteration `--budget` & float->int on `ra`)!
        let max_lim = 2_147_483_647u32.saturating_sub(st);
        let _ = writeln!(
            out,
            "        if (__builtin_expect(_d{ra} >= 0.0 && _d{ra} <= {max_lim}.0 && _d{rb} >= 0.0 && _d{rb} <= {max_lim}.0 && r{ra} != UINT64_C(0x8000000000000000), 1)) {{"
        );
        let _ = writeln!(
            out,
            "            int32_t _ic = (int32_t)_d{ra}, _ilim = (int32_t)_d{rb};"
        );
        let _ = writeln!(
            out,
            "            if (__builtin_expect(budget > 0u && (double)_ic == _d{ra} && (double)_ilim == _d{rb} && _ic < _ilim, 1)) {{"
        );
        let _ = writeln!(
            out,
            "                uint32_t _total = (((uint32_t)(_ilim - _ic)) + {}u) / {st}u;",
            st - 1
        );
        let _ = writeln!(out, "                uint32_t _rem_be = _total - 1u;");
        if let Some(int_plan) =
            crate::loop_opt_int::analyze_int_pure_loop(view, body, ra, rb, live_in, written)
        {
            crate::loop_opt_int::emit_int_pure_fast_path(
                out,
                view,
                body,
                &int_plan,
                loop_top,
                after_pc,
                ra,
                live_in,
                written,
                all_regs,
                live_at_loop_top,
                nregs,
                frame_backed,
                prefix,
            );
        }
        let _ = writeln!(out, "                while (_rem_be > 0u) {{");
        let _ = writeln!(out, "                    uint32_t _chunk = _rem_be < budget ? _rem_be : budget;");
        let _ = writeln!(out, "                    for (uint32_t _c = 0; _c < _chunk; _c++) {{");
        emit_unboxed_body(out, view, body, Some(ra), "                        ");
        let _ = writeln!(out, "                        _ic += 1;");
        let _ = writeln!(out, "                    }}");
        let _ = writeln!(out, "                    _rem_be -= _chunk;");
        let _ = writeln!(out, "                    budget -= _chunk;");
        let _ = writeln!(out, "                    if (__builtin_expect(budget == 0u, 0)) {{");
        let _ = writeln!(out, "                        vm->fp = fp; vm->cur_ip = fm->code + {loop_top}u;");
        let _ = writeln!(out, "                        budget = ibex_slow_budget(vm);");
        let _ = writeln!(out, "                        if (__builtin_expect(budget == 0u, 0)) {{");
        let _ = writeln!(out, "                            _d{ra} = (double)_ic;");
        for &r in written {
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
        let _ = writeln!(out, "                }}");
        // Final iteration (no backedge taken, 0 fuel charged).
        emit_unboxed_body(out, view, body, Some(ra), "                ");
        let _ = writeln!(out, "                _ic += 1;");
        let _ = writeln!(out, "                _d{ra} = (double)_ic;");
        for &r in written {
            let _ = writeln!(out, "                r{r} = f64_to_u64(_d{r});");
        }
        let _ = writeln!(out, "                goto L_pc_{after_pc};");
        let _ = writeln!(out, "            }}");
        let _ = writeln!(out, "        }}");
    }

    // General unboxed numeric loop fallback (handles negative / float / large / dynamic bounds).
    let _ = writeln!(out, "        for (;;) {{");
    emit_unboxed_body(out, view, body, None, "            ");
    let _ = writeln!(out, "            _d{ra} += 1.0;");
    let _ = writeln!(out, "            if (__builtin_expect(_d{ra} < _d{rb}, 1)) {{");
    let _ = writeln!(out, "                if (__builtin_expect(--budget == 0u, 0)) {{");
    let _ = writeln!(out, "                    vm->fp = fp; vm->cur_ip = fm->code + {loop_top}u;");
    let _ = writeln!(out, "                    budget = ibex_slow_budget(vm);");
    let _ = writeln!(out, "                    if (__builtin_expect(budget == 0u, 0)) {{");
    for &r in written {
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
    let _ = writeln!(out, "                continue;");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "            break;");
    let _ = writeln!(out, "        }}");
    for &r in written {
        let _ = writeln!(out, "        r{r} = f64_to_u64(_d{r});");
    }
    let _ = writeln!(out, "        goto L_pc_{after_pc};");
    let _ = writeln!(out, "    }}");
}

fn d_ref(r: u8, int_ra: Option<u8>) -> String {
    if Some(r) == int_ra {
        "(double)_ic".to_owned()
    } else {
        format!("_d{r}")
    }
}

pub(crate) fn emit_unboxed_body(
    out: &mut String,
    view: &ModuleView<'_>,
    body: &[Inst],
    int_ra: Option<u8>,
    ind: &str,
) {
    for inst in body {
        match inst.op {
            DecodedOp::Mov { dst, src } => {
                let s = d_ref(src, int_ra);
                let _ = writeln!(out, "{ind}_d{dst} = {s};");
            }
            DecodedOp::LoadZero(dst) => {
                let _ = writeln!(out, "{ind}_d{dst} = 0.0;");
            }
            DecodedOp::LoadI8 { dst, imm } => {
                let _ = writeln!(out, "{ind}_d{dst} = (double)({imm});");
            }
            DecodedOp::LoadI32 { dst, imm } => {
                let _ = writeln!(out, "{ind}_d{dst} = (double)({imm});");
            }
            DecodedOp::LoadConstF64 { dst, idx } => {
                let bits = canonical_f64_bits(view.const_f64(idx).unwrap_or(f64::NAN));
                let _ = writeln!(out, "{ind}_d{dst} = u64_to_f64(UINT64_C(0x{bits:016x}));");
            }
            DecodedOp::Add { dst, a, b } | DecodedOp::AddN { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(out, "{ind}_d{dst} = {sa} + {sb};");
            }
            DecodedOp::Sub { dst, a, b } | DecodedOp::SubN { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(out, "{ind}_d{dst} = {sa} - {sb};");
            }
            DecodedOp::Mul { dst, a, b } | DecodedOp::MulN { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(out, "{ind}_d{dst} = {sa} * {sb};");
            }
            DecodedOp::Div { dst, a, b } | DecodedOp::DivN { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(out, "{ind}_d{dst} = {sa} / {sb};");
            }
            DecodedOp::Mod { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(out, "{ind}_d{dst} = fmod({sa}, {sb});");
            }
            DecodedOp::Neg { dst, src } => {
                let s = d_ref(src, int_ra);
                let _ = writeln!(out, "{ind}_d{dst} = -{s};");
            }
            DecodedOp::AddI8N { dst, src, imm } => {
                if Some(dst) == int_ra && Some(src) == int_ra && imm == 1 {
                    let _ = writeln!(out, "{ind}_ic += 1;");
                } else {
                    let s = d_ref(src, int_ra);
                    let _ = writeln!(out, "{ind}_d{dst} = {s} + (double)({imm});");
                }
            }
            DecodedOp::BitAndI8N { dst, src, imm } => {
                if Some(src) == int_ra {
                    let _ = writeln!(out, "{ind}_d{dst} = (double)(_ic & (int32_t)({imm}));");
                } else {
                    let _ = writeln!(
                        out,
                        "{ind}_d{dst} = (double)(js_to_i32(_d{src}) & (int32_t)({imm}));"
                    );
                }
            }
            DecodedOp::BitAndU16N { dst, src, imm } => {
                let s = if Some(src) == int_ra { "_ic".to_owned() } else { format!("js_to_i32(_d{src})") };
                let _ = writeln!(out, "{ind}_d{dst} = (double)({s} & (int32_t)({imm}u));");
            }
            DecodedOp::ShlI8 { dst, src, imm } => {
                let s = if Some(src) == int_ra { "_ic".to_owned() } else { format!("js_to_i32(_d{src})") };
                let _ = writeln!(out, "{ind}_d{dst} = (double)(int32_t)((uint32_t)({s}) << {}u);", imm & 31);
            }
            DecodedOp::ShrI8 { dst, src, imm } => {
                let s = if Some(src) == int_ra { "_ic".to_owned() } else { format!("js_to_i32(_d{src})") };
                let _ = writeln!(out, "{ind}_d{dst} = (double)(({s}) >> {}u);", imm & 31);
            }
            DecodedOp::UShrI8 { dst, src, imm } => {
                let s = if Some(src) == int_ra { "_ic".to_owned() } else { format!("js_to_i32(_d{src})") };
                let _ = writeln!(out, "{ind}_d{dst} = (double)(((uint32_t)({s})) >> {}u);", imm & 31);
            }
            DecodedOp::BitAnd { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(out, "{ind}_d{dst} = (double)(js_to_i32({sa}) & js_to_i32({sb}));");
            }
            DecodedOp::BitOr { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(out, "{ind}_d{dst} = (double)(js_to_i32({sa}) | js_to_i32({sb}));");
            }
            DecodedOp::BitXor { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(out, "{ind}_d{dst} = (double)(js_to_i32({sa}) ^ js_to_i32({sb}));");
            }
            DecodedOp::BitNot { dst, src } => {
                let s = d_ref(src, int_ra);
                let _ = writeln!(out, "{ind}_d{dst} = (double)(~js_to_i32({s}));");
            }
            DecodedOp::Shl { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(
                    out,
                    "{ind}_d{dst} = (double)(int32_t)((uint32_t)js_to_i32({sa}) << ((uint32_t)js_to_i32({sb}) & 31u));"
                );
            }
            DecodedOp::Shr { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(
                    out,
                    "{ind}_d{dst} = (double)(js_to_i32({sa}) >> ((uint32_t)js_to_i32({sb}) & 31u));"
                );
            }
            DecodedOp::UShr { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(
                    out,
                    "{ind}_d{dst} = (double)(((uint32_t)js_to_i32({sa})) >> ((uint32_t)js_to_i32({sb}) & 31u));"
                );
            }
            _ => unreachable!("non-numeric op in pure numeric loop"),
        }
    }
}

pub fn canonical_f64_bits(v: f64) -> u64 {
    if v.is_nan() {
        0x7ff8_0000_0000_0000u64
    } else {
        v.to_bits()
    }
}
