//! Exact intermediate-proven `int64_t` specialization for integer-closed `PureNumeric` loops.
//!
//! Proves via per-register static interval tracking that every intermediate expression stays
//! inside `[-2^52, 2^52]` (avoiding IEEE-754 double rounding divergence such as
//! `(2^52 + 2^52 + 1) & 1`) and never produces `-0.0`, and that every carried accumulator
//! satisfies `|acc| + total_iters * max_abs_delta <= 2^53` (exact IEEE-754 integer subset).
//!
//! Because `int64_t` addition is associative, clang can reassociate, algebraically collapse,
//! and auto-vectorize tight counted loops (`m-loop`, inlined `ts-mutual-calls`, inlined
//! `ts-vec3-structs`) past the serial IEEE-754 `fadd` latency floor.
//!
//! @ref LLP 0021.004#33-exact-intermediate-proven-int64_t-loop-accumulation--looptargetsourceglobal-cratesibex-aotsrcloop_opt_intrs-loop_optrs-loop_opt_callrs — exact int64_t loop specialization

use crate::analyze::{DecodedOp, Inst, RegSet};
use crate::loop_opt::emit_live_spill_line;
use ibex_bc::ModuleView;
use std::collections::BTreeMap;
use std::fmt::Write;

const SAFE_INTERMEDIATE_MAX: i128 = 1i128 << 52;
const SAFE_DELTA_MAX: i128 = 1i128 << 36;
const I32_MIN_128: i128 = i32::MIN as i128;
const I32_MAX_128: i128 = i32::MAX as i128;
const U32_MAX_128: i128 = u32::MAX as i128;

#[derive(Clone, Copy, Debug)]
struct Interval {
    lo: i128,
    hi: i128,
}

impl Interval {
    const fn exact(v: i128) -> Self {
        Self { lo: v, hi: v }
    }

    const fn max_abs(self) -> i128 {
        let a = self.lo.abs();
        let b = self.hi.abs();
        if a > b { a } else { b }
    }

    const fn within_safe(self) -> bool {
        self.lo >= -SAFE_INTERMEDIATE_MAX && self.hi <= SAFE_INTERMEDIATE_MAX
    }
}

/// Analyzed integer-exact `PureNumeric` loop plan.
pub struct IntLoopPlan {
    /// Non-carried live-in registers that must be guarded as exact integers in `[-2^31, 2^31 - 1]`.
    pub inv_int_regs: Vec<u8>,
    /// Carried accumulator registers with their proven per-iteration worst-case `|delta|`.
    pub carried_deltas: Vec<(u8, u64)>,
}

/// Analyze `body` for exact intermediate-proven `int64_t` loop execution.
/// Returns `None` if any operation could round differently from IEEE-754 `double` or emit `-0.0`.
pub fn analyze_int_pure_loop(
    view: &ModuleView<'_>,
    body: &[Inst],
    ra: u8,
    rb: u8,
    live_in: &[u8],
    written: &[u8],
) -> Option<IntLoopPlan> {
    let mut carried_set = BTreeMap::<u8, i128>::new();
    let mut inv_int_regs = Vec::new();
    let mut intervals = BTreeMap::<u8, Interval>::new();

    // Induction var `ra` and limit `rb` lie in `[0, i32::MAX]` under the preheader guard.
    intervals.insert(ra, Interval { lo: 0, hi: I32_MAX_128 });
    intervals.insert(rb, Interval { lo: 0, hi: I32_MAX_128 });

    for &r in live_in {
        if r == ra || r == rb {
            continue;
        }
        if written.contains(&r) {
            carried_set.insert(r, 0i128);
        } else {
            inv_int_regs.push(r);
            intervals.insert(r, Interval { lo: I32_MIN_128, hi: I32_MAX_128 });
        }
    }

    // Must have at least one carried accumulator to benefit from associative int64_t reduction.
    if carried_set.is_empty() {
        return None;
    }

    let get_temp = |r: u8, intervals: &BTreeMap<u8, Interval>, carried: &BTreeMap<u8, i128>| -> Option<Interval> {
        if carried.contains_key(&r) {
            return None;
        }
        intervals.get(&r).copied()
    };

    for inst in body {
        match inst.op {
            DecodedOp::AddI8N { dst, src, imm } if dst == ra && src == ra && imm == 1 => {
                // `ra += 1` inside unrolled body; `_ic` stays within `[0, i32::MAX]`.
            }
            DecodedOp::LoadZero(dst) => {
                if carried_set.contains_key(&dst) || dst == ra || dst == rb {
                    return None;
                }
                intervals.insert(dst, Interval::exact(0));
            }
            DecodedOp::LoadI8 { dst, imm } => {
                if carried_set.contains_key(&dst) || dst == ra || dst == rb {
                    return None;
                }
                intervals.insert(dst, Interval::exact(imm as i128));
            }
            DecodedOp::LoadI32 { dst, imm } => {
                if carried_set.contains_key(&dst) || dst == ra || dst == rb {
                    return None;
                }
                intervals.insert(dst, Interval::exact(imm as i128));
            }
            DecodedOp::LoadConstF64 { dst, idx } => {
                if carried_set.contains_key(&dst) || dst == ra || dst == rb {
                    return None;
                }
                let val = view.const_f64(idx)?;
                if !val.is_finite()
                    || val.fract() != 0.0
                    || val.to_bits() == (-0.0f64).to_bits()
                    || val.abs() > (1i64 << 50) as f64
                {
                    return None;
                }
                intervals.insert(dst, Interval::exact(val as i128));
            }
            DecodedOp::Mov { dst, src } => {
                if carried_set.contains_key(&dst) || dst == ra || dst == rb {
                    return None;
                }
                let iv = get_temp(src, &intervals, &carried_set)?;
                intervals.insert(dst, iv);
            }
            DecodedOp::Add { dst, a, b } | DecodedOp::AddN { dst, a, b } => {
                if dst == ra || dst == rb {
                    return None;
                }
                if carried_set.contains_key(&dst) {
                    let other = if a == dst && b != dst {
                        b
                    } else if b == dst && a != dst {
                        a
                    } else {
                        return None;
                    };
                    let iv = get_temp(other, &intervals, &carried_set)?;
                    let delta = iv.max_abs();
                    let cur = carried_set.get_mut(&dst)?;
                    *cur = cur.checked_add(delta)?;
                    if *cur > SAFE_DELTA_MAX {
                        return None;
                    }
                } else {
                    let ia = get_temp(a, &intervals, &carried_set)?;
                    let ib = get_temp(b, &intervals, &carried_set)?;
                    let res = Interval {
                        lo: ia.lo.checked_add(ib.lo)?,
                        hi: ia.hi.checked_add(ib.hi)?,
                    };
                    if !res.within_safe() {
                        return None;
                    }
                    intervals.insert(dst, res);
                }
            }
            DecodedOp::Sub { dst, a, b } | DecodedOp::SubN { dst, a, b } => {
                if dst == ra || dst == rb {
                    return None;
                }
                if carried_set.contains_key(&dst) {
                    if a != dst || b == dst {
                        return None;
                    }
                    let iv = get_temp(b, &intervals, &carried_set)?;
                    let delta = iv.max_abs();
                    let cur = carried_set.get_mut(&dst)?;
                    *cur = cur.checked_add(delta)?;
                    if *cur > SAFE_DELTA_MAX {
                        return None;
                    }
                } else {
                    let ia = get_temp(a, &intervals, &carried_set)?;
                    let ib = get_temp(b, &intervals, &carried_set)?;
                    let res = Interval {
                        lo: ia.lo.checked_sub(ib.hi)?,
                        hi: ia.hi.checked_sub(ib.lo)?,
                    };
                    if !res.within_safe() {
                        return None;
                    }
                    intervals.insert(dst, res);
                }
            }
            DecodedOp::AddI8N { dst, src, imm } => {
                if dst == ra || dst == rb {
                    return None;
                }
                if carried_set.contains_key(&dst) {
                    if src != dst {
                        return None;
                    }
                    let cur = carried_set.get_mut(&dst)?;
                    *cur = cur.checked_add((imm as i128).abs())?;
                    if *cur > SAFE_DELTA_MAX {
                        return None;
                    }
                } else {
                    let is = get_temp(src, &intervals, &carried_set)?;
                    let res = Interval {
                        lo: is.lo.checked_add(imm as i128)?,
                        hi: is.hi.checked_add(imm as i128)?,
                    };
                    if !res.within_safe() {
                        return None;
                    }
                    intervals.insert(dst, res);
                }
            }
            DecodedOp::Mul { dst, a, b } | DecodedOp::MulN { dst, a, b } => {
                if carried_set.contains_key(&dst) || dst == ra || dst == rb {
                    return None;
                }
                let ia = get_temp(a, &intervals, &carried_set)?;
                let ib = get_temp(b, &intervals, &carried_set)?;
                // Prevent `-0.0` divergence (`0 * (-1)`): allow only when both are non-negative
                // or neither interval can be zero.
                let safe_sign = (ia.lo >= 0 && ib.lo >= 0)
                    || ((ia.lo > 0 || ia.hi < 0) && (ib.lo > 0 || ib.hi < 0));
                if !safe_sign {
                    return None;
                }
                let prods = [
                    ia.lo.checked_mul(ib.lo)?,
                    ia.lo.checked_mul(ib.hi)?,
                    ia.hi.checked_mul(ib.lo)?,
                    ia.hi.checked_mul(ib.hi)?,
                ];
                let res = Interval {
                    lo: *prods.iter().min().unwrap(),
                    hi: *prods.iter().max().unwrap(),
                };
                if !res.within_safe() {
                    return None;
                }
                intervals.insert(dst, res);
            }
            DecodedOp::Neg { dst, src } => {
                if carried_set.contains_key(&dst) || dst == ra || dst == rb {
                    return None;
                }
                let is = get_temp(src, &intervals, &carried_set)?;
                // Prevent `-0.0`: require `src` cannot be zero.
                if is.lo <= 0 && is.hi >= 0 {
                    return None;
                }
                let res = Interval {
                    lo: -is.hi,
                    hi: -is.lo,
                };
                if !res.within_safe() {
                    return None;
                }
                intervals.insert(dst, res);
            }
            DecodedOp::BitAndI8N { dst, src, imm } => {
                if carried_set.contains_key(&dst) || dst == ra || dst == rb {
                    return None;
                }
                let _ = get_temp(src, &intervals, &carried_set)?;
                let res = if imm >= 0 {
                    Interval { lo: 0, hi: imm as i128 }
                } else {
                    Interval { lo: I32_MIN_128, hi: I32_MAX_128 }
                };
                intervals.insert(dst, res);
            }
            DecodedOp::BitAnd { dst, a, b } => {
                if carried_set.contains_key(&dst) || dst == ra || dst == rb {
                    return None;
                }
                let ia = get_temp(a, &intervals, &carried_set)?;
                let ib = get_temp(b, &intervals, &carried_set)?;
                let res = if ia.lo >= 0 && ia.hi <= I32_MAX_128 && ib.lo >= 0 && ib.hi <= I32_MAX_128 {
                    Interval { lo: 0, hi: ia.hi.min(ib.hi) }
                } else if ia.lo >= 0 && ia.hi <= I32_MAX_128 {
                    Interval { lo: 0, hi: ia.hi }
                } else if ib.lo >= 0 && ib.hi <= I32_MAX_128 {
                    Interval { lo: 0, hi: ib.hi }
                } else {
                    Interval { lo: I32_MIN_128, hi: I32_MAX_128 }
                };
                intervals.insert(dst, res);
            }
            DecodedOp::BitOr { dst, a, b }
            | DecodedOp::BitXor { dst, a, b }
            | DecodedOp::Shl { dst, a, b }
            | DecodedOp::Shr { dst, a, b } => {
                if carried_set.contains_key(&dst) || dst == ra || dst == rb {
                    return None;
                }
                let _ = get_temp(a, &intervals, &carried_set)?;
                let _ = get_temp(b, &intervals, &carried_set)?;
                intervals.insert(dst, Interval { lo: I32_MIN_128, hi: I32_MAX_128 });
            }
            DecodedOp::BitNot { dst, src } => {
                if carried_set.contains_key(&dst) || dst == ra || dst == rb {
                    return None;
                }
                let _ = get_temp(src, &intervals, &carried_set)?;
                intervals.insert(dst, Interval { lo: I32_MIN_128, hi: I32_MAX_128 });
            }
            DecodedOp::UShr { dst, a, b } => {
                if carried_set.contains_key(&dst) || dst == ra || dst == rb {
                    return None;
                }
                let _ = get_temp(a, &intervals, &carried_set)?;
                let _ = get_temp(b, &intervals, &carried_set)?;
                intervals.insert(dst, Interval { lo: 0, hi: U32_MAX_128 });
            }
            _ => return None,
        }
    }

    let carried_deltas = carried_set
        .into_iter()
        .map(|(r, d)| (r, d as u64))
        .collect();

    Some(IntLoopPlan {
        inv_int_regs,
        carried_deltas,
    })
}

/// Emit `int64_t` statements for a proven integer-exact loop body.
pub fn emit_int64_body(
    out: &mut String,
    view: &ModuleView<'_>,
    body: &[Inst],
    ra: u8,
    ind: &str,
) {
    let i_of = |r: u8| -> String {
        if r == ra {
            "(int64_t)_ic".to_owned()
        } else {
            format!("_i{r}")
        }
    };
    let i32_of = |r: u8| -> String {
        if r == ra {
            "_ic".to_owned()
        } else {
            format!("(int32_t)_i{r}")
        }
    };

    for inst in body {
        match inst.op {
            DecodedOp::AddI8N { dst, src, imm } if dst == ra && src == ra && imm == 1 => {
                let _ = writeln!(out, "{ind}_ic += 1;");
            }
            DecodedOp::LoadZero(dst) => {
                let _ = writeln!(out, "{ind}_i{dst} = 0;");
            }
            DecodedOp::LoadI8 { dst, imm } => {
                let _ = writeln!(out, "{ind}_i{dst} = INT64_C({imm});");
            }
            DecodedOp::LoadI32 { dst, imm } => {
                let _ = writeln!(out, "{ind}_i{dst} = INT64_C({imm});");
            }
            DecodedOp::LoadConstF64 { dst, idx } => {
                let val = view.const_f64(idx).unwrap_or(0.0) as i64;
                let _ = writeln!(out, "{ind}_i{dst} = INT64_C({val});");
            }
            DecodedOp::Mov { dst, src } => {
                let _ = writeln!(out, "{ind}_i{dst} = {};", i_of(src));
            }
            DecodedOp::Add { dst, a, b } | DecodedOp::AddN { dst, a, b } => {
                let _ = writeln!(out, "{ind}_i{dst} = {} + {};", i_of(a), i_of(b));
            }
            DecodedOp::Sub { dst, a, b } | DecodedOp::SubN { dst, a, b } => {
                let _ = writeln!(out, "{ind}_i{dst} = {} - {};", i_of(a), i_of(b));
            }
            DecodedOp::Mul { dst, a, b } | DecodedOp::MulN { dst, a, b } => {
                let _ = writeln!(out, "{ind}_i{dst} = {} * {};", i_of(a), i_of(b));
            }
            DecodedOp::AddI8N { dst, src, imm } => {
                let _ = writeln!(out, "{ind}_i{dst} = {} + INT64_C({imm});", i_of(src));
            }
            DecodedOp::Neg { dst, src } => {
                let _ = writeln!(out, "{ind}_i{dst} = -{};", i_of(src));
            }
            DecodedOp::BitAndI8N { dst, src, imm } => {
                let _ = writeln!(out, "{ind}_i{dst} = (int64_t)({} & (int32_t)({imm}));", i32_of(src));
            }
            DecodedOp::BitAnd { dst, a, b } => {
                let _ = writeln!(out, "{ind}_i{dst} = (int64_t)({} & {});", i32_of(a), i32_of(b));
            }
            DecodedOp::BitOr { dst, a, b } => {
                let _ = writeln!(out, "{ind}_i{dst} = (int64_t)({} | {});", i32_of(a), i32_of(b));
            }
            DecodedOp::BitXor { dst, a, b } => {
                let _ = writeln!(out, "{ind}_i{dst} = (int64_t)({} ^ {});", i32_of(a), i32_of(b));
            }
            DecodedOp::BitNot { dst, src } => {
                let _ = writeln!(out, "{ind}_i{dst} = (int64_t)(~{});", i32_of(src));
            }
            DecodedOp::Shl { dst, a, b } => {
                let _ = writeln!(
                    out,
                    "{ind}_i{dst} = (int64_t)((int32_t)((uint32_t){} << ((uint32_t){} & 31u)));",
                    i32_of(a),
                    i32_of(b)
                );
            }
            DecodedOp::Shr { dst, a, b } => {
                let _ = writeln!(
                    out,
                    "{ind}_i{dst} = (int64_t)({} >> ((uint32_t){} & 31u));",
                    i32_of(a),
                    i32_of(b)
                );
            }
            DecodedOp::UShr { dst, a, b } => {
                let _ = writeln!(
                    out,
                    "{ind}_i{dst} = (int64_t)((uint32_t){} >> ((uint32_t){} & 31u));",
                    i32_of(a),
                    i32_of(b)
                );
            }
            _ => unreachable!("unsupported op in analyzed int64 loop: {:?}", inst.op),
        }
    }
}

/// Emit the exact `int64_t` guarded fast path inside `emit_pure_numeric_loop`'s integer-step
/// branch (right after `_total` and `_rem_be` are computed). If the integer preheader guard
/// succeeds, executes the entire loop in `int64_t` and jumps to `L_pc_{after_pc}`; otherwise
/// falls through seamlessly to the existing `double` chunked loop!
#[allow(clippy::too_many_arguments)]
pub fn emit_int_pure_fast_path(
    out: &mut String,
    view: &ModuleView<'_>,
    body: &[Inst],
    plan: &IntLoopPlan,
    loop_top: usize,
    after_pc: usize,
    ra: u8,
    live_in: &[u8],
    written: &[u8],
    all_regs: &[u8],
    live_at_loop_top: RegSet,
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
) {
    let mut conds = Vec::new();
    for &r in &plan.inv_int_regs {
        conds.push(format!(
            "r{r} != UINT64_C(0x8000000000000000) && floor(_d{r}) == _d{r} && fabs(_d{r}) <= 2147483647.0"
        ));
    }
    for &(r, delta) in &plan.carried_deltas {
        conds.push(format!(
            "r{r} != UINT64_C(0x8000000000000000) && floor(_d{r}) == _d{r} && fabs(_d{r}) + (double)_total * (double){delta}ULL <= 9007199254740992.0"
        ));
    }
    let guard = conds.join(" && ");
    let _ = writeln!(out, "                if (__builtin_expect({guard}, 1)) {{");
    for &r in all_regs {
        if r == ra {
            continue;
        }
        if live_in.contains(&r) {
            let _ = writeln!(out, "                    int64_t _i{r} = (int64_t)_d{r}; (void)_i{r};");
        } else {
            let _ = writeln!(out, "                    int64_t _i{r} = 0; (void)_i{r};");
        }
    }
    let _ = writeln!(out, "                    while (_rem_be > 0u) {{");
    let _ = writeln!(out, "                        uint32_t _chunk = _rem_be < budget ? _rem_be : budget;");
    let _ = writeln!(out, "                        for (uint32_t _c = 0; _c < _chunk; _c++) {{");
    emit_int64_body(out, view, body, ra, "                            ");
    let _ = writeln!(out, "                            _ic += 1;");
    let _ = writeln!(out, "                        }}");
    let _ = writeln!(out, "                        _rem_be -= _chunk;");
    let _ = writeln!(out, "                        budget -= _chunk;");
    let _ = writeln!(out, "                        if (__builtin_expect(budget == 0u, 0)) {{");
    let _ = writeln!(out, "                            vm->fp = fp; vm->cur_ip = fm->code + {loop_top}u;");
    let _ = writeln!(out, "                            budget = ibex_slow_budget(vm);");
    let _ = writeln!(out, "                            if (__builtin_expect(budget == 0u, 0)) {{");
    let _ = writeln!(out, "                                _d{ra} = (double)_ic;");
    for &r in written {
        if r == ra {
            let _ = writeln!(out, "                                r{ra} = f64_to_u64(_d{ra});");
        } else {
            let _ = writeln!(out, "                                r{r} = f64_to_u64((double)_i{r});");
        }
    }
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
    emit_int64_body(out, view, body, ra, "                    ");
    let _ = writeln!(out, "                    _ic += 1;");
    for &r in written {
        if r == ra {
            let _ = writeln!(out, "                    r{ra} = f64_to_u64((double)_ic);");
        } else {
            let _ = writeln!(out, "                    r{r} = f64_to_u64((double)_i{r});");
        }
    }
    let _ = writeln!(out, "                    goto L_pc_{after_pc};");
    let _ = writeln!(out, "                }}");
}
