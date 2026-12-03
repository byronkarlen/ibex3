//! Counted hot-loop detection and fuel-chunked vectorizable/unboxed C11 emission.
//!
//! @ref LLP 0004#settled-decisions-post-blind-panel — sound fuel-chunked hot-loop specialization

use crate::analyze::{CountedLoop, DecodedOp, Inst, RegSet};
use ibex_bc::ModuleView;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// Scan a function's decoded instructions for single-block counted loops ending in `IncAndJLessN`
/// that can be safely specialized into fuel-chunked vectorized or unboxed native C loops.
pub fn detect_counted_loops(
    insts: &[Inst],
    label_pcs: &mut BTreeSet<usize>,
) -> BTreeMap<usize, CountedLoop> {
    let mut out = BTreeMap::new();
    let mut pc_to_idx = BTreeMap::new();
    for (idx, inst) in insts.iter().enumerate() {
        pc_to_idx.insert(inst.pc, idx);
    }

    for (inc_idx, inst) in insts.iter().enumerate() {
        let DecodedOp::IncAndJLessN { ra, rb, target } = inst.op else {
            continue;
        };
        if target >= inst.pc || ra == rb {
            continue;
        }
        let Some(&top_idx) = pc_to_idx.get(&target) else {
            continue;
        };
        let after_pc = inst.pc + inst.len;
        // Require no internal jump/handler target inside (target ..= inst.pc].
        if label_pcs.range((target + 1)..=inst.pc).next().is_some() {
            continue;
        }
        let body = &insts[top_idx..inc_idx];
        if body.is_empty() {
            continue;
        }

        // Pattern 1: Uint8Array accumulation loop (`j7-u8-16m`):
        //   GetByVal elem, obj, ra
        //   Add/AddN acc, acc, elem (or acc, elem, acc)
        //   IncAndJLessN ra, rb, -> target
        if body.len() == 2
            && let DecodedOp::GetByVal { dst: elem, obj, key } = body[0].op
            && key == ra
            && let DecodedOp::Add { dst: acc, a, b } | DecodedOp::AddN { dst: acc, a, b } =
                body[1].op
            && ((a == acc && b == elem) || (a == elem && b == acc))
            && obj != ra
            && obj != rb
            && obj != acc
            && obj != elem
            && acc != ra
            && acc != rb
            && acc != elem
            && elem != ra
            && elem != rb
        {
            label_pcs.insert(after_pc);
            out.insert(
                target,
                CountedLoop::Uint8Sum {
                    loop_top: target,
                    after_pc,
                    obj,
                    ra,
                    rb,
                    acc,
                    elem,
                },
            );
            continue;
        }

        // Pattern 2: Pure single-block numeric loop (`m-loop`, tight numeric kernels).
        if let Some(pure) = analyze_pure_numeric_loop(body, target, inc_idx, after_pc, ra, rb) {
            label_pcs.insert(after_pc);
            out.insert(target, pure);
        }
    }

    out
}

fn analyze_pure_numeric_loop(
    body: &[Inst],
    loop_top: usize,
    inc_idx: usize,
    after_pc: usize,
    ra: u8,
    rb: u8,
) -> Option<CountedLoop> {
    let mut written = BTreeSet::new();
    let mut live_in = BTreeSet::new();
    let mut all_regs = BTreeSet::new();
    let mut ra_add1_count: u32 = 0;
    let mut ra_simple = true;
    let mut rb_written = false;

    let note_read = |r: u8, written: &BTreeSet<u8>, live_in: &mut BTreeSet<u8>, all: &mut BTreeSet<u8>| {
        all.insert(r);
        if !written.contains(&r) {
            live_in.insert(r);
        }
    };

    for inst in body {
        match inst.op {
            DecodedOp::Mov { dst, src } => {
                note_read(src, &written, &mut live_in, &mut all_regs);
                if dst == ra { ra_simple = false; }
                if dst == rb { rb_written = true; }
                written.insert(dst);
                all_regs.insert(dst);
            }
            DecodedOp::LoadZero(dst)
            | DecodedOp::LoadI8 { dst, .. }
            | DecodedOp::LoadI32 { dst, .. }
            | DecodedOp::LoadConstF64 { dst, .. } => {
                if dst == ra { ra_simple = false; }
                if dst == rb { rb_written = true; }
                written.insert(dst);
                all_regs.insert(dst);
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
                note_read(a, &written, &mut live_in, &mut all_regs);
                note_read(b, &written, &mut live_in, &mut all_regs);
                if dst == ra { ra_simple = false; }
                if dst == rb { rb_written = true; }
                written.insert(dst);
                all_regs.insert(dst);
            }
            DecodedOp::Neg { dst, src }
            | DecodedOp::BitNot { dst, src }
            | DecodedOp::BitAndI8N { dst, src, .. } => {
                note_read(src, &written, &mut live_in, &mut all_regs);
                if dst == ra { ra_simple = false; }
                if dst == rb { rb_written = true; }
                written.insert(dst);
                all_regs.insert(dst);
            }
            DecodedOp::AddI8N { dst, src, imm } => {
                note_read(src, &written, &mut live_in, &mut all_regs);
                if dst == ra {
                    if src == ra && imm == 1 {
                        ra_add1_count += 1;
                    } else {
                        ra_simple = false;
                    }
                }
                if dst == rb { rb_written = true; }
                written.insert(dst);
                all_regs.insert(dst);
            }
            _ => return None,
        }
    }

    live_in.insert(ra);
    live_in.insert(rb);
    written.insert(ra);
    all_regs.insert(ra);
    all_regs.insert(rb);

    let step = if ra_simple && !rb_written {
        Some(ra_add1_count + 1)
    } else {
        None
    };

    Some(CountedLoop::PureNumeric {
        loop_top,
        inc_idx,
        after_pc,
        ra,
        rb,
        step,
        live_in: live_in.into_iter().collect(),
        written: written.into_iter().collect(),
        all_regs: all_regs.into_iter().collect(),
    })
}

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
        } => {
            emit_uint8_sum_loop(
                out,
                loop_top,
                after_pc,
                obj,
                ra,
                rb,
                acc,
                elem,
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
    }
}

fn emit_live_spill_line(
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
fn emit_uint8_sum_loop(
    out: &mut String,
    loop_top: usize,
    after_pc: usize,
    obj: u8,
    ra: u8,
    rb: u8,
    acc: u8,
    elem: u8,
    live_at_loop_top: RegSet,
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
) {
    let _ = writeln!(
        out,
        "    if (__builtin_expect((r{ra} < FIRST_TAG_BITS) & (r{rb} < FIRST_TAG_BITS) & (r{acc} < FIRST_TAG_BITS) & ((r{obj} & PTAG_MASK) == PTAG_OBJECT), 1)) {{"
    );
    let _ = writeln!(out, "        uint8_t *_o = cage + (uint32_t)r{obj};");
    let _ = writeln!(out, "        uint32_t _meta; memcpy(&_meta, _o, 4);");
    let _ = writeln!(
        out,
        "        if (__builtin_expect((_meta & 0xffu) == CELL_TYPED_ARRAY && (_meta >> 16) == 0u, 1)) {{"
    );
    let _ = writeln!(out, "            double _di = u64_to_f64(r{ra}), _dlim = u64_to_f64(r{rb}), _acc = u64_to_f64(r{acc});");
    let _ = writeln!(
        out,
        "            if (__builtin_expect(_di >= 0.0 && _di <= 2147483647.0 && _dlim >= 0.0 && _dlim <= 2147483647.0 && r{acc} != UINT64_C(0x8000000000000000), 1)) {{"
    );
    let _ = writeln!(out, "                uint32_t _i = (uint32_t)_di, _lim = (uint32_t)_dlim, _len;");
    let _ = writeln!(out, "                memcpy(&_len, _o + 4, 4);");
    let _ = writeln!(
        out,
        "                if (__builtin_expect(budget > 0u && (double)_i == _di && (double)_lim == _dlim && _i < _lim && _lim <= _len && floor(_acc) == _acc && fabs(_acc) + (double)(_lim - _i) * 255.0 <= 9007199254740992.0, 1)) {{"
    );
    let _ = writeln!(out, "                    const uint8_t *_dp; memcpy(&_dp, _o + 24, sizeof(_dp));");
    let _ = writeln!(out, "                    while (_i + 1u < _lim) {{");
    let _ = writeln!(out, "                        uint32_t _rem = (_lim - 1u) - _i;");
    let _ = writeln!(out, "                        uint32_t _chunk = _rem < budget ? _rem : budget;");
    let _ = writeln!(out, "                        uint32_t _end = _i + _chunk;");
    let _ = writeln!(out, "                        uint64_t _isum = 0;");
    let _ = writeln!(out, "                        for (uint32_t _k = _i; _k < _end; _k++) _isum += (uint64_t)_dp[_k];");
    let _ = writeln!(out, "                        _acc += (double)_isum;");
    let _ = writeln!(out, "                        _i = _end;");
    let _ = writeln!(out, "                        budget -= _chunk;");
    let _ = writeln!(out, "                        if (__builtin_expect(budget == 0u, 0)) {{");
    let _ = writeln!(out, "                            vm->fp = fp; vm->cur_ip = fm->code + {loop_top}u;");
    let _ = writeln!(out, "                            budget = ibex_slow_budget(vm);");
    let _ = writeln!(out, "                            if (__builtin_expect(budget == 0u, 0)) {{");
    let _ = writeln!(out, "                                r{acc} = f64_to_u64(_acc);");
    let _ = writeln!(out, "                                r{ra} = f64_to_u64((double)_i);");
    let _ = writeln!(out, "                                r{elem} = f64_to_u64((double)_dp[_i - 1u]);");
    emit_live_spill_line(
        out,
        "                                ",
        live_at_loop_top,
        loop_top,
        nregs,
        frame_backed,
        prefix,
    );
    let _ = writeln!(out, "                                vm->paused_regs = fp->regs;");
    let _ = writeln!(out, "                                vm->paused_ics = fm->ics;");
    let _ = writeln!(out, "                                vm->fuel_budget_left = 0u;");
    let _ = writeln!(out, "                                return DISPATCH_BUDGET;");
    let _ = writeln!(out, "                            }}");
    let _ = writeln!(out, "                        }}");
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                    uint8_t _last = _dp[_i];");
    let _ = writeln!(out, "                    _acc += (double)_last;");
    let _ = writeln!(out, "                    r{elem} = f64_to_u64((double)_last);");
    let _ = writeln!(out, "                    r{acc} = f64_to_u64(_acc);");
    let _ = writeln!(out, "                    r{ra} = f64_to_u64((double)_lim);");
    let _ = writeln!(out, "                    goto L_pc_{after_pc};");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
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

fn emit_unboxed_body(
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
                        "{ind}_d{dst} = (double)(((_d{src} >= -2147483648.0 && _d{src} <= 2147483647.0) ? (int32_t)_d{src} : js_to_i32(_d{src})) & (int32_t)({imm}));"
                    );
                }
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
