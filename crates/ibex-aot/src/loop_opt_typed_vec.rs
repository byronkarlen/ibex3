//! Vectorized integer reduction & typed sum loop emission.

use super::*;

/// Match single-array 32-bit integer reductions of the form:
/// - `acc = (acc + arr[i]) | 0` or `acc = (acc - arr[i]) | 0`
/// - `acc = acc ^ arr[i]` / `acc = (acc ^ arr[i]) | 0` (likewise `|` and `&`)
///
/// Returns `(arr_reg, acc_reg, c_compound_op, need_int_init_check)`.
pub(super) fn match_int32_typed_reduction(
    body: &[Inst],
    ra: u8,
    arr_regs: &[(u8, bool)],
    carried: &[u8],
) -> Option<(u8, u8, &'static str, bool)> {
    if arr_regs.len() != 1 || arr_regs[0].1 || carried.len() != 1 {
        return None;
    }
    let arr = arr_regs[0].0;
    let acc = carried[0];
    let DecodedOp::GetByVal { dst: elem, obj, key } = body.first()?.op else {
        return None;
    };
    if obj != arr || key != ra || elem == acc {
        return None;
    }
    let is_zero_load = |op: DecodedOp| -> Option<u8> {
        match op {
            DecodedOp::LoadZero(dst) => Some(dst),
            DecodedOp::LoadI8 { dst, imm: 0 } => Some(dst),
            _ => None,
        }
    };
    let is_or_zero = |op: DecodedOp, src: u8, z: u8| -> bool {
        matches!(
            op,
            DecodedOp::BitOr { dst, a, b } if dst == acc && ((a == src && b == z) || (a == z && b == src))
        )
    };
    if body.len() == 2 {
        let op = match body[1].op {
            DecodedOp::BitXor { dst, a, b }
                if dst == acc && ((a == acc && b == elem) || (a == elem && b == acc)) => "^=",
            DecodedOp::BitOr { dst, a, b }
                if dst == acc && ((a == acc && b == elem) || (a == elem && b == acc)) => "|=",
            DecodedOp::BitAnd { dst, a, b }
                if dst == acc && ((a == acc && b == elem) || (a == elem && b == acc)) => "&=",
            _ => return None,
        };
        return Some((arr, acc, op, false));
    }
    if body.len() == 4 {
        let z = is_zero_load(body[2].op)?;
        let (tmp, op, need_int_init) = match body[1].op {
            DecodedOp::Add { dst, a, b } | DecodedOp::AddN { dst, a, b }
                if (a == acc && b == elem) || (a == elem && b == acc) => (dst, "+=", true),
            DecodedOp::Sub { dst, a, b } | DecodedOp::SubN { dst, a, b }
                if a == acc && b == elem => (dst, "-=", true),
            DecodedOp::BitXor { dst, a, b }
                if (a == acc && b == elem) || (a == elem && b == acc) => (dst, "^=", false),
            DecodedOp::BitOr { dst, a, b }
                if (a == acc && b == elem) || (a == elem && b == acc) => (dst, "|=", false),
            DecodedOp::BitAnd { dst, a, b }
                if (a == acc && b == elem) || (a == elem && b == acc) => (dst, "&=", false),
            _ => return None,
        };
        if z != tmp && is_or_zero(body[3].op, tmp, z) {
            return Some((arr, acc, op, need_int_init));
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_int32_reduction_chunk_loop(
    out: &mut String,
    loop_top: usize,
    ra: u8,
    arr: u8,
    acc: u8,
    op_str: &str,
    need_int_init: bool,
    live_at_loop_top: RegSet,
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
) {
    let init_guard = if need_int_init {
        format!(
            "_ttk_{arr} <= 6u && _d{acc} >= -2147483648.0 && _d{acc} <= 2147483647.0 && (double)(int32_t)_d{acc} == _d{acc}"
        )
    } else {
        format!("_ttk_{arr} <= 6u")
    };
    let _ = writeln!(out, "                    if (__builtin_expect({init_guard}, 1)) {{");
    let _ = writeln!(out, "                        uint32_t _iacc = (uint32_t)js_to_i32(_d{acc});");
    let _ = writeln!(out, "                        while (_vi + 1u < _vlim) {{");
    let _ = writeln!(out, "                            uint32_t _rem = (_vlim - 1u) - _vi;");
    let _ = writeln!(out, "                            uint32_t _chunk = _rem < budget ? _rem : budget;");
    let _ = writeln!(out, "                            uint32_t _vend = _vi + _chunk;");
    let _ = writeln!(out, "                            switch (_ttk_{arr}) {{");
    let kinds: &[(u16, &str, &str)] = &[
        (5, "uint32_t _tv; memcpy(&_tv, _tdp_{a} + (size_t)_k * 4u, 4);", "_tv"),
        (6, "uint32_t _tv; memcpy(&_tv, _tdp_{a} + (size_t)_k * 4u, 4);", "_tv"),
        (0, "uint32_t _tv = (uint32_t)_tdp_{a}[_k];", "_tv"),
        (2, "uint32_t _tv = (uint32_t)_tdp_{a}[_k];", "_tv"),
        (1, "uint32_t _tv = (uint32_t)(int32_t)(int8_t)_tdp_{a}[_k];", "_tv"),
        (3, "int16_t _sv; memcpy(&_sv, _tdp_{a} + (size_t)_k * 2u, 2); uint32_t _tv = (uint32_t)(int32_t)_sv;", "_tv"),
        (4, "uint16_t _uv; memcpy(&_uv, _tdp_{a} + (size_t)_k * 2u, 2); uint32_t _tv = (uint32_t)_uv;", "_tv"),
    ];
    for &(kid, load_tmpl, var) in kinds {
        let load = load_tmpl.replace("{a}", &arr.to_string());
        let _ = writeln!(out, "                            case {kid}u: {{");
        let _ = writeln!(out, "#if defined(__clang__)");
        let _ = writeln!(out, "#pragma clang loop vectorize(enable) interleave(enable)");
        let _ = writeln!(out, "#endif");
        let _ = writeln!(out, "                                for (uint32_t _k = _vi; _k < _vend; _k++) {{ {load} _iacc {op_str} {var}; }}");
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
    let _ = writeln!(out, "                                    r{acc} = f64_to_u64((double)(int32_t)_iacc);");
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
    let _ = writeln!(out, "                        _d{acc} = (double)(int32_t)_iacc;");
    let _ = writeln!(out, "                    }}");
}

#[derive(Copy, Clone)]
pub(super) struct PairInt32Reduction {
    a0: u8,
    a1: u8,
    acc: u8,
    comb_op: &'static str,
    red_op: &'static str,
    need_int_init: bool,
}

/// Match 2-array 32-bit integer dot/mix reductions:
/// `acc = (acc <red> (a0[i] <comb> a1[i])) | 0` (or `BitXor`/`BitOr`/`BitAnd` without `| 0`).
pub(super) fn match_pair_int32_reduction(
    body: &[Inst],
    ra: u8,
    arr_regs: &[(u8, bool)],
    carried: &[u8],
) -> Option<PairInt32Reduction> {
    if arr_regs.len() != 2 || arr_regs[0].1 || arr_regs[1].1 || carried.len() != 1 {
        return None;
    }
    let acc = carried[0];
    if body.len() != 4 && body.len() != 6 {
        return None;
    }
    let DecodedOp::GetByVal { dst: e0, obj: a0, key: k0 } = body[0].op else {
        return None;
    };
    let DecodedOp::GetByVal { dst: e1, obj: a1, key: k1 } = body[1].op else {
        return None;
    };
    if k0 != ra || k1 != ra || e0 == acc || e1 == acc || e0 == e1 {
        return None;
    }
    let (prod, comb_op) = match body[2].op {
        DecodedOp::Mul { dst, a, b } | DecodedOp::MulN { dst, a, b }
            if (a == e0 && b == e1) || (a == e1 && b == e0) => (dst, "*"),
        DecodedOp::Add { dst, a, b } | DecodedOp::AddN { dst, a, b }
            if (a == e0 && b == e1) || (a == e1 && b == e0) => (dst, "+"),
        DecodedOp::Sub { dst, a, b } | DecodedOp::SubN { dst, a, b }
            if a == e0 && b == e1 => (dst, "-"),
        DecodedOp::BitXor { dst, a, b }
            if (a == e0 && b == e1) || (a == e1 && b == e0) => (dst, "^"),
        DecodedOp::BitOr { dst, a, b }
            if (a == e0 && b == e1) || (a == e1 && b == e0) => (dst, "|"),
        DecodedOp::BitAnd { dst, a, b }
            if (a == e0 && b == e1) || (a == e1 && b == e0) => (dst, "&"),
        _ => return None,
    };
    if prod == acc {
        return None;
    }
    if body.len() == 4 {
        let red_op = match body[3].op {
            DecodedOp::BitXor { dst, a, b }
                if dst == acc && ((a == acc && b == prod) || (a == prod && b == acc)) => "^=",
            DecodedOp::BitOr { dst, a, b }
                if dst == acc && ((a == acc && b == prod) || (a == prod && b == acc)) => "|=",
            DecodedOp::BitAnd { dst, a, b }
                if dst == acc && ((a == acc && b == prod) || (a == prod && b == acc)) => "&=",
            _ => return None,
        };
        return Some(PairInt32Reduction {
            a0,
            a1,
            acc,
            comb_op,
            red_op,
            need_int_init: false,
        });
    }
    let (tmp, red_op, need_int_init) = match body[3].op {
        DecodedOp::Add { dst, a, b } | DecodedOp::AddN { dst, a, b }
            if (a == acc && b == prod) || (a == prod && b == acc) => (dst, "+=", true),
        DecodedOp::Sub { dst, a, b } | DecodedOp::SubN { dst, a, b }
            if a == acc && b == prod => (dst, "-=", true),
        DecodedOp::BitXor { dst, a, b }
            if (a == acc && b == prod) || (a == prod && b == acc) => (dst, "^=", false),
        DecodedOp::BitOr { dst, a, b }
            if (a == acc && b == prod) || (a == prod && b == acc) => (dst, "|=", false),
        DecodedOp::BitAnd { dst, a, b }
            if (a == acc && b == prod) || (a == prod && b == acc) => (dst, "&=", false),
        _ => return None,
    };
    let z = match body[4].op {
        DecodedOp::LoadZero(dst) => dst,
        DecodedOp::LoadI8 { dst, imm: 0 } => dst,
        _ => return None,
    };
    if z == tmp {
        return None;
    }
    if matches!(
        body[5].op,
        DecodedOp::BitOr { dst, a, b } if dst == acc && ((a == tmp && b == z) || (a == z && b == tmp))
    ) {
        Some(PairInt32Reduction {
            a0,
            a1,
            acc,
            comb_op,
            red_op,
            need_int_init,
        })
    } else {
        None
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_pair_int32_reduction_chunk_loop(
    out: &mut String,
    loop_top: usize,
    ra: u8,
    p: PairInt32Reduction,
    live_at_loop_top: RegSet,
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
) {
    let (a0, a1, acc, comb, red) = (p.a0, p.a1, p.acc, p.comb_op, p.red_op);
    let init_guard = if p.need_int_init {
        format!(
            "_ttk_{a0} <= 6u && _ttk_{a1} == _ttk_{a0} && _d{acc} >= -2147483648.0 && _d{acc} <= 2147483647.0 && (double)(int32_t)_d{acc} == _d{acc}"
        )
    } else {
        format!("_ttk_{a0} <= 6u && _ttk_{a1} == _ttk_{a0}")
    };
    let _ = writeln!(out, "                    if (__builtin_expect({init_guard}, 1)) {{");
    let _ = writeln!(out, "                        uint32_t _iacc = (uint32_t)js_to_i32(_d{acc});");
    let _ = writeln!(out, "                        while (_vi + 1u < _vlim) {{");
    let _ = writeln!(out, "                            uint32_t _rem = (_vlim - 1u) - _vi;");
    let _ = writeln!(out, "                            uint32_t _chunk = _rem < budget ? _rem : budget;");
    let _ = writeln!(out, "                            uint32_t _vend = _vi + _chunk;");
    let _ = writeln!(out, "                            switch (_ttk_{a0}) {{");
    let kinds: &[(u16, &str, &str)] = &[
        (0, "uint32_t _v0 = (uint32_t)_tdp_{a0}[_k], _v1 = (uint32_t)_tdp_{a1}[_k];", "_v0"),
        (2, "uint32_t _v0 = (uint32_t)_tdp_{a0}[_k], _v1 = (uint32_t)_tdp_{a1}[_k];", "_v0"),
        (1, "uint32_t _v0 = (uint32_t)(int32_t)(int8_t)_tdp_{a0}[_k], _v1 = (uint32_t)(int32_t)(int8_t)_tdp_{a1}[_k];", "_v0"),
        (3, "int16_t _s0, _s1; memcpy(&_s0, _tdp_{a0} + (size_t)_k * 2u, 2); memcpy(&_s1, _tdp_{a1} + (size_t)_k * 2u, 2); uint32_t _v0 = (uint32_t)(int32_t)_s0, _v1 = (uint32_t)(int32_t)_s1;", "_v0"),
        (4, "uint16_t _u0, _u1; memcpy(&_u0, _tdp_{a0} + (size_t)_k * 2u, 2); memcpy(&_u1, _tdp_{a1} + (size_t)_k * 2u, 2); uint32_t _v0 = (uint32_t)_u0, _v1 = (uint32_t)_u1;", "_v0"),
    ];
    for &(kid, tmpl, _) in kinds {
        let load = tmpl
            .replace("{a0}", &a0.to_string())
            .replace("{a1}", &a1.to_string());
        let _ = writeln!(out, "                            case {kid}u: {{");
        let _ = writeln!(out, "#if defined(__clang__)");
        let _ = writeln!(out, "#pragma clang loop vectorize(enable) interleave(enable)");
        let _ = writeln!(out, "#endif");
        let _ = writeln!(out, "                                for (uint32_t _k = _vi; _k < _vend; _k++) {{ {load} _iacc {red} (_v0 {comb} _v1); }}");
        let _ = writeln!(out, "                                break;");
        let _ = writeln!(out, "                            }}");
    }
    if comb == "*" {
        // Int32Array speculative exact range-checked NEON multiply-accumulate (|a|, |b| < 2^26 => exact in f64!)
        let _ = writeln!(out, "                            case 5u: {{");
        let _ = writeln!(out, "                                uint32_t _oor = 0u, _cacc = _iacc;");
        let _ = writeln!(out, "#if defined(__clang__)");
        let _ = writeln!(out, "#pragma clang loop vectorize(enable) interleave(enable)");
        let _ = writeln!(out, "#endif");
        let _ = writeln!(out, "                                for (uint32_t _k = _vi; _k < _vend; _k++) {{");
        let _ = writeln!(out, "                                    int32_t _va, _vb; memcpy(&_va, _tdp_{a0} + (size_t)_k * 4u, 4); memcpy(&_vb, _tdp_{a1} + (size_t)_k * 4u, 4);");
        let _ = writeln!(out, "                                    _oor |= (((uint32_t)_va + 0x04000000u) | ((uint32_t)_vb + 0x04000000u));");
        let _ = writeln!(out, "                                    _cacc {red} ((uint32_t)_va * (uint32_t)_vb);");
        let _ = writeln!(out, "                                }}");
        let _ = writeln!(out, "                                if (__builtin_expect((_oor & 0xf8000000u) == 0u, 1)) {{ _iacc = _cacc; }} else {{");
        let _ = writeln!(out, "                                    double _df = (double)(int32_t)_iacc;");
        let _ = writeln!(out, "                                    for (uint32_t _k = _vi; _k < _vend; _k++) {{");
        let _ = writeln!(out, "                                        int32_t _va, _vb; memcpy(&_va, _tdp_{a0} + (size_t)_k * 4u, 4); memcpy(&_vb, _tdp_{a1} + (size_t)_k * 4u, 4);");
        let _ = writeln!(out, "                                        double _pr = (double)_va * (double)_vb;");
        let step_expr = match red {
            "+=" => "(double)js_to_i32(_df + _pr)",
            "-=" => "(double)js_to_i32(_df - _pr)",
            "^=" => "(double)(js_to_i32(_df) ^ js_to_i32(_pr))",
            "|=" => "(double)(js_to_i32(_df) | js_to_i32(_pr))",
            _ => "(double)(js_to_i32(_df) & js_to_i32(_pr))",
        };
        let _ = writeln!(out, "                                        _df = {step_expr};");
        let _ = writeln!(out, "                                    }}");
        let _ = writeln!(out, "                                    _iacc = (uint32_t)js_to_i32(_df);");
        let _ = writeln!(out, "                                }}");
        let _ = writeln!(out, "                                break;");
        let _ = writeln!(out, "                            }}");
        // Uint32Array speculative exact range-checked NEON multiply-accumulate (a, b < 2^26 => exact in f64!)
        let _ = writeln!(out, "                            case 6u: {{");
        let _ = writeln!(out, "                                uint32_t _oor = 0u, _cacc = _iacc;");
        let _ = writeln!(out, "#if defined(__clang__)");
        let _ = writeln!(out, "#pragma clang loop vectorize(enable) interleave(enable)");
        let _ = writeln!(out, "#endif");
        let _ = writeln!(out, "                                for (uint32_t _k = _vi; _k < _vend; _k++) {{");
        let _ = writeln!(out, "                                    uint32_t _va, _vb; memcpy(&_va, _tdp_{a0} + (size_t)_k * 4u, 4); memcpy(&_vb, _tdp_{a1} + (size_t)_k * 4u, 4);");
        let _ = writeln!(out, "                                    _oor |= (_va | _vb);");
        let _ = writeln!(out, "                                    _cacc {red} (_va * _vb);");
        let _ = writeln!(out, "                                }}");
        let _ = writeln!(out, "                                if (__builtin_expect((_oor & 0xfc000000u) == 0u, 1)) {{ _iacc = _cacc; }} else {{");
        let _ = writeln!(out, "                                    double _df = (double)(int32_t)_iacc;");
        let _ = writeln!(out, "                                    for (uint32_t _k = _vi; _k < _vend; _k++) {{");
        let _ = writeln!(out, "                                        uint32_t _va, _vb; memcpy(&_va, _tdp_{a0} + (size_t)_k * 4u, 4); memcpy(&_vb, _tdp_{a1} + (size_t)_k * 4u, 4);");
        let _ = writeln!(out, "                                        double _pr = (double)_va * (double)_vb;");
        let _ = writeln!(out, "                                        _df = {step_expr};");
        let _ = writeln!(out, "                                    }}");
        let _ = writeln!(out, "                                    _iacc = (uint32_t)js_to_i32(_df);");
        let _ = writeln!(out, "                                }}");
        let _ = writeln!(out, "                                break;");
        let _ = writeln!(out, "                            }}");
    } else {
        for kid in [5u16, 6u16] {
            let _ = writeln!(out, "                            case {kid}u: {{");
            let _ = writeln!(out, "#if defined(__clang__)");
            let _ = writeln!(out, "#pragma clang loop vectorize(enable) interleave(enable)");
            let _ = writeln!(out, "#endif");
            let _ = writeln!(out, "                                for (uint32_t _k = _vi; _k < _vend; _k++) {{ uint32_t _v0, _v1; memcpy(&_v0, _tdp_{a0} + (size_t)_k * 4u, 4); memcpy(&_v1, _tdp_{a1} + (size_t)_k * 4u, 4); _iacc {red} (_v0 {comb} _v1); }}");
            let _ = writeln!(out, "                                break;");
            let _ = writeln!(out, "                            }}");
        }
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
    let _ = writeln!(out, "                                    r{acc} = f64_to_u64((double)(int32_t)_iacc);");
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
    let _ = writeln!(out, "                        _d{acc} = (double)(int32_t)_iacc;");
    let _ = writeln!(out, "                    }}");
}

/// Match `acc += a0[i] * a1[i]` on two read-only arrays for exact NEON u8 dot-product into `f64`.
pub(super) fn match_pair_u8_f64_dot(
    body: &[Inst],
    ra: u8,
    arr_regs: &[(u8, bool)],
    carried: &[u8],
) -> Option<(u8, u8, u8)> {
    if arr_regs.len() != 2 || arr_regs[0].1 || arr_regs[1].1 || carried.len() != 1 || body.len() != 4 {
        return None;
    }
    let acc = carried[0];
    let DecodedOp::GetByVal { dst: e0, obj: a0, key: k0 } = body[0].op else {
        return None;
    };
    let DecodedOp::GetByVal { dst: e1, obj: a1, key: k1 } = body[1].op else {
        return None;
    };
    if k0 != ra || k1 != ra || e0 == acc || e1 == acc || e0 == e1 {
        return None;
    }
    let prod = match body[2].op {
        DecodedOp::Mul { dst, a, b } | DecodedOp::MulN { dst, a, b }
            if (a == e0 && b == e1) || (a == e1 && b == e0) => dst,
        _ => return None,
    };
    if prod == acc {
        return None;
    }
    if matches!(
        body[3].op,
        DecodedOp::Add { dst, a, b } | DecodedOp::AddN { dst, a, b }
            if dst == acc && ((a == acc && b == prod) || (a == prod && b == acc))
    ) {
        Some((a0, a1, acc))
    } else {
        None
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_pair_u8_f64_dot_chunk_loop(
    out: &mut String,
    loop_top: usize,
    ra: u8,
    a0: u8,
    a1: u8,
    acc: u8,
    live_at_loop_top: RegSet,
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
) {
    let _ = writeln!(
        out,
        "                    if (__builtin_expect((_ttk_{a0} == 0u || _ttk_{a0} == 2u) && (_ttk_{a1} == 0u || _ttk_{a1} == 2u) && _d{acc} >= -4503599627370496.0 && _d{acc} <= 4503599627370496.0 && (double)(int64_t)_d{acc} == _d{acc}, 1)) {{"
    );
    let _ = writeln!(out, "                        while (_vi + 1u < _vlim && fabs(_d{acc}) < 9007190000000000.0) {{");
    let _ = writeln!(out, "                            uint32_t _rem = (_vlim - 1u) - _vi;");
    let _ = writeln!(out, "                            uint32_t _chunk = _rem < budget ? _rem : budget;");
    let _ = writeln!(out, "                            if (_chunk > 65536u) _chunk = 65536u;");
    let _ = writeln!(out, "                            uint32_t _vend = _vi + _chunk;");
    let _ = writeln!(out, "                            uint64_t _uacc = 0ull;");
    let _ = writeln!(out, "#if defined(__clang__)");
    let _ = writeln!(out, "#pragma clang loop vectorize(enable) interleave(enable)");
    let _ = writeln!(out, "#endif");
    let _ = writeln!(out, "                            for (uint32_t _k = _vi; _k < _vend; _k++) {{ _uacc += (uint64_t)((uint32_t)_tdp_{a0}[_k] * (uint32_t)_tdp_{a1}[_k]); }}");
    let _ = writeln!(out, "                            _d{acc} += (double)_uacc;");
    let _ = writeln!(out, "                            _vi = _vend;");
    let _ = writeln!(out, "                            budget -= _chunk;");
    let _ = writeln!(out, "                            if (__builtin_expect(budget == 0u, 0)) {{");
    let _ = writeln!(out, "                                vm->fp = fp; vm->cur_ip = fm->code + {loop_top}u;");
    let _ = writeln!(out, "                                budget = ibex_slow_budget(vm);");
    let _ = writeln!(out, "                                if (__builtin_expect(budget == 0u, 0)) {{");
    let _ = writeln!(out, "                                    r{ra} = f64_to_u64((double)_vi);");
    let _ = writeln!(out, "                                    r{acc} = f64_to_u64(_d{acc});");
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
}

/// Fuel-chunked, NEON-vectorizable sum loop (`for (; i < lim; i++) acc += obj[i]`) supporting
/// all 9 numeric `TypedArray` kinds (`u8`/`i8`/`u8c`/`i16`/`u16`/`i32`/`u32`/`f32`/`f64`) AND
/// `PackedDouble` JS `Array`s with exact IEEE-754 and `--step-fuel` parity.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_typed_sum_loop(
    out: &mut String,
    loop_top: usize,
    after_pc: usize,
    obj: u8,
    ra: u8,
    rb: u8,
    acc: u8,
    elem: u8,
    top_tested: bool,
    live_at_loop_top: RegSet,
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
) {
    let emit_load = |out: &mut String, ind: &str, var: &str, idx_expr: &str| {
        let _ = writeln!(out, "{ind}double {var} = 0.0; uint32_t _li = {idx_expr};");
        let _ = writeln!(out, "{ind}switch (_tk) {{");
        let _ = writeln!(out, "{ind}case 0u: case 2u: {var} = (double)_dp[_li]; break;");
        let _ = writeln!(out, "{ind}case 1u: {var} = (double)(int8_t)_dp[_li]; break;");
        let _ = writeln!(out, "{ind}case 3u: {{ int16_t _v; memcpy(&_v, _dp + (size_t)_li * 2u, 2); {var} = (double)_v; break; }}");
        let _ = writeln!(out, "{ind}case 4u: {{ uint16_t _v; memcpy(&_v, _dp + (size_t)_li * 2u, 2); {var} = (double)_v; break; }}");
        let _ = writeln!(out, "{ind}case 5u: {{ int32_t _v; memcpy(&_v, _dp + (size_t)_li * 4u, 4); {var} = (double)_v; break; }}");
        let _ = writeln!(out, "{ind}case 6u: {{ uint32_t _v; memcpy(&_v, _dp + (size_t)_li * 4u, 4); {var} = (double)_v; break; }}");
        let _ = writeln!(out, "{ind}case 7u: {{ float _v; memcpy(&_v, _dp + (size_t)_li * 4u, 4); {var} = (double)_v; break; }}");
        let _ = writeln!(out, "{ind}default: memcpy(&{var}, _dp + (size_t)_li * 8u, 8); break;");
        let _ = writeln!(out, "{ind}}}");
    };
    if top_tested {
        let _ = writeln!(
            out,
            "    if (__builtin_expect((r{ra} < FIRST_TAG_BITS) & (r{acc} < FIRST_TAG_BITS) & ((r{obj} & PTAG_MASK) == PTAG_OBJECT), 1)) {{"
        );
        let _ = writeln!(out, "        double _di = u64_to_f64(r{ra}), _acc = u64_to_f64(r{acc});");
        let _ = writeln!(out, "        if (__builtin_expect(budget > 0u && _di >= 0.0 && _di <= 2147483647.0, 1)) {{");
        let _ = writeln!(out, "            uint32_t _i = (uint32_t)_di;");
        let _ = writeln!(out, "            if (__builtin_expect((double)_i == _di, 1)) {{");
    } else {
        let _ = writeln!(
            out,
            "    if (__builtin_expect((r{ra} < FIRST_TAG_BITS) & (r{rb} < FIRST_TAG_BITS) & (r{acc} < FIRST_TAG_BITS) & ((r{obj} & PTAG_MASK) == PTAG_OBJECT), 1)) {{"
        );
        let _ = writeln!(out, "        double _di = u64_to_f64(r{ra}), _dlim = u64_to_f64(r{rb}), _acc = u64_to_f64(r{acc});");
        let _ = writeln!(
            out,
            "        if (__builtin_expect(budget > 0u && _di >= 0.0 && _di <= 2147483647.0 && _dlim >= 0.0 && _dlim <= 2147483647.0, 1)) {{"
        );
        let _ = writeln!(out, "            uint32_t _i = (uint32_t)_di, _lim = (uint32_t)_dlim;");
        let _ = writeln!(out, "            if (__builtin_expect((double)_i == _di && (double)_lim == _dlim && _i < _lim, 1)) {{");
    }
    let _ = writeln!(out, "                uint8_t *_o = cage + (uint32_t)r{obj};");
    let _ = writeln!(out, "                uint32_t _meta, _len; memcpy(&_meta, _o, 4); memcpy(&_len, _o + 4, 4);");
    if top_tested {
        let _ = writeln!(out, "                uint32_t _lim = _len;");
    }
    let _ = writeln!(out, "                const uint8_t *_dp = NULL; uint16_t _tk = 0xffffu;");
    let _ = writeln!(out, "                uint32_t _ak = _meta & 0xffu;");
    let _ = writeln!(out, "                if (_ak == CELL_TYPED_ARRAY && (_meta & FLAG_TA_AUTO_LEN) == 0u) {{");
    let _ = writeln!(out, "                    uint16_t _k0 = (uint16_t)(_meta >> 16); uint32_t _av = 0u, _abo, _tap, _tah; memcpy(&_abo, _o + 8, 4); memcpy(&_tah, _o + 24, 4); memcpy(&_tap, _o + 32, 4);");
    let tap_chk = if top_tested { " && _tap == 0u" } else { "" };
    let _ = writeln!(out, "                    if (_abo != 0u{tap_chk} && _k0 <= 8u && _lim <= _len && ept_resolve_typed_array_ro(vm, _o, &_dp, &_av)) {{");
    let _ = writeln!(out, "                        const uint8_t *_ab = cage + _abo; uint32_t _abm, _abh; memcpy(&_abm, _ab, 4); memcpy(&_abh, _ab + 16, 4);");
    let _ = writeln!(out, "                        if ((_abm & 0xffu) == CELL_ARRAY_BUFFER && (_abm & FLAG_AB_RESIZABLE) == 0u && _abh == _tah) {{");
    let _ = writeln!(out, "                            uint32_t _es = (_k0 <= 2u) ? 1u : ((_k0 <= 4u) ? 2u : ((_k0 == 8u) ? 8u : 4u));");
    let _ = writeln!(out, "                            if (_lim <= _av / _es) _tk = _k0;");
    let _ = writeln!(out, "                        }}");
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                }} else if (_ak == CELL_ARRAY && (_meta >> 16) == 0u) {{");
    let _ = writeln!(out, "                    uint32_t _po, _st; memcpy(&_po, _o + 16, 4); memcpy(&_st, _o + 12, 4);");
    let _ = writeln!(out, "                    if (_po == 0u && _st != 0u && _lim <= _len) {{");
    let _ = writeln!(out, "                        uint32_t _dl; memcpy(&_dl, cage + _st + 8, 4);");
    let _ = writeln!(out, "                        if (_lim <= _dl) {{ _dp = cage + _st + 16; _tk = 8u; }}");
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                }}");
    if top_tested {
        let _ = writeln!(out, "                if (__builtin_expect(_tk <= 8u && _i < _lim && _lim <= 2147483647u, 1)) {{");
    } else {
        let _ = writeln!(out, "                if (__builtin_expect(_tk <= 8u, 1)) {{");
    }
    let _ = writeln!(out, "                    int _exact_int = (r{acc} != UINT64_C(0x8000000000000000) && floor(_acc) == _acc);");
    if top_tested {
        let _ = writeln!(out, "                    while (_i < _lim) {{");
        let _ = writeln!(out, "                        uint32_t _rem = _lim - _i;");
    } else {
        let _ = writeln!(out, "                    while (_i + 1u < _lim) {{");
        let _ = writeln!(out, "                        uint32_t _rem = (_lim - 1u) - _i;");
    }
    let _ = writeln!(out, "                        uint32_t _chunk = _rem < budget ? _rem : budget;");
    let _ = writeln!(out, "                        if (_tk <= 6u && _chunk > 65536u) _chunk = 65536u;");
    let _ = writeln!(out, "                        uint32_t _end = _i + _chunk;");
    let _ = writeln!(out, "                        switch (_tk) {{");
    let _ = writeln!(out, "                        case 0u: case 2u: {{");
    let _ = writeln!(out, "                            if (_exact_int && fabs(_acc) + (double)_chunk * 255.0 <= 9007199254740992.0) {{");
    let _ = writeln!(out, "                                uint64_t _is = 0ull;");
    let _ = writeln!(out, "#if defined(__clang__)");
    let _ = writeln!(out, "#pragma clang loop vectorize(enable) interleave(enable)");
    let _ = writeln!(out, "#endif");
    let _ = writeln!(out, "                                for (uint32_t _k = _i; _k < _end; _k++) _is += (uint64_t)_dp[_k];");
    let _ = writeln!(out, "                                _acc += (double)_is;");
    let _ = writeln!(out, "                            }} else {{ for (uint32_t _k = _i; _k < _end; _k++) _acc += (double)_dp[_k]; _exact_int = 0; }}");
    let _ = writeln!(out, "                            break; }}");
    let _ = writeln!(out, "                        case 1u: {{");
    let _ = writeln!(out, "                            if (_exact_int && fabs(_acc) + (double)_chunk * 128.0 <= 9007199254740992.0) {{");
    let _ = writeln!(out, "                                int64_t _is = 0ll;");
    let _ = writeln!(out, "#if defined(__clang__)");
    let _ = writeln!(out, "#pragma clang loop vectorize(enable) interleave(enable)");
    let _ = writeln!(out, "#endif");
    let _ = writeln!(out, "                                for (uint32_t _k = _i; _k < _end; _k++) _is += (int64_t)(int8_t)_dp[_k];");
    let _ = writeln!(out, "                                _acc += (double)_is;");
    let _ = writeln!(out, "                            }} else {{ for (uint32_t _k = _i; _k < _end; _k++) _acc += (double)(int8_t)_dp[_k]; _exact_int = 0; }}");
    let _ = writeln!(out, "                            break; }}");
    let _ = writeln!(out, "                        case 3u: {{");
    let _ = writeln!(out, "                            if (_exact_int && fabs(_acc) + (double)_chunk * 32768.0 <= 9007199254740992.0) {{");
    let _ = writeln!(out, "                                int64_t _is = 0ll;");
    let _ = writeln!(out, "#if defined(__clang__)");
    let _ = writeln!(out, "#pragma clang loop vectorize(enable) interleave(enable)");
    let _ = writeln!(out, "#endif");
    let _ = writeln!(out, "                                for (uint32_t _k = _i; _k < _end; _k++) {{ int16_t _v; memcpy(&_v, _dp + (size_t)_k * 2u, 2); _is += (int64_t)_v; }}");
    let _ = writeln!(out, "                                _acc += (double)_is;");
    let _ = writeln!(out, "                            }} else {{ for (uint32_t _k = _i; _k < _end; _k++) {{ int16_t _v; memcpy(&_v, _dp + (size_t)_k * 2u, 2); _acc += (double)_v; }} _exact_int = 0; }}");
    let _ = writeln!(out, "                            break; }}");
    let _ = writeln!(out, "                        case 4u: {{");
    let _ = writeln!(out, "                            if (_exact_int && fabs(_acc) + (double)_chunk * 65535.0 <= 9007199254740992.0) {{");
    let _ = writeln!(out, "                                uint64_t _is = 0ull;");
    let _ = writeln!(out, "#if defined(__clang__)");
    let _ = writeln!(out, "#pragma clang loop vectorize(enable) interleave(enable)");
    let _ = writeln!(out, "#endif");
    let _ = writeln!(out, "                                for (uint32_t _k = _i; _k < _end; _k++) {{ uint16_t _v; memcpy(&_v, _dp + (size_t)_k * 2u, 2); _is += (uint64_t)_v; }}");
    let _ = writeln!(out, "                                _acc += (double)_is;");
    let _ = writeln!(out, "                            }} else {{ for (uint32_t _k = _i; _k < _end; _k++) {{ uint16_t _v; memcpy(&_v, _dp + (size_t)_k * 2u, 2); _acc += (double)_v; }} _exact_int = 0; }}");
    let _ = writeln!(out, "                            break; }}");
    let _ = writeln!(out, "                        case 5u: {{");
    let _ = writeln!(out, "                            if (_exact_int && fabs(_acc) + (double)_chunk * 2147483648.0 <= 9007199254740992.0) {{");
    let _ = writeln!(out, "                                int64_t _is = 0ll;");
    let _ = writeln!(out, "#if defined(__clang__)");
    let _ = writeln!(out, "#pragma clang loop vectorize(enable) interleave(enable)");
    let _ = writeln!(out, "#endif");
    let _ = writeln!(out, "                                for (uint32_t _k = _i; _k < _end; _k++) {{ int32_t _v; memcpy(&_v, _dp + (size_t)_k * 4u, 4); _is += (int64_t)_v; }}");
    let _ = writeln!(out, "                                _acc += (double)_is;");
    let _ = writeln!(out, "                            }} else {{ for (uint32_t _k = _i; _k < _end; _k++) {{ int32_t _v; memcpy(&_v, _dp + (size_t)_k * 4u, 4); _acc += (double)_v; }} _exact_int = 0; }}");
    let _ = writeln!(out, "                            break; }}");
    let _ = writeln!(out, "                        case 6u: {{");
    let _ = writeln!(out, "                            if (_exact_int && fabs(_acc) + (double)_chunk * 4294967295.0 <= 9007199254740992.0) {{");
    let _ = writeln!(out, "                                uint64_t _is = 0ull;");
    let _ = writeln!(out, "#if defined(__clang__)");
    let _ = writeln!(out, "#pragma clang loop vectorize(enable) interleave(enable)");
    let _ = writeln!(out, "#endif");
    let _ = writeln!(out, "                                for (uint32_t _k = _i; _k < _end; _k++) {{ uint32_t _v; memcpy(&_v, _dp + (size_t)_k * 4u, 4); _is += (uint64_t)_v; }}");
    let _ = writeln!(out, "                                _acc += (double)_is;");
    let _ = writeln!(out, "                            }} else {{ for (uint32_t _k = _i; _k < _end; _k++) {{ uint32_t _v; memcpy(&_v, _dp + (size_t)_k * 4u, 4); _acc += (double)_v; }} _exact_int = 0; }}");
    let _ = writeln!(out, "                            break; }}");
    let _ = writeln!(out, "                        case 7u: {{ for (uint32_t _k = _i; _k < _end; _k++) {{ float _v; memcpy(&_v, _dp + (size_t)_k * 4u, 4); _acc += (double)_v; }} break; }}");
    let _ = writeln!(out, "                        default: {{ for (uint32_t _k = _i; _k < _end; _k++) {{ double _v; memcpy(&_v, _dp + (size_t)_k * 8u, 8); _acc += _v; }} break; }}");
    let _ = writeln!(out, "                        }}");
    let _ = writeln!(out, "                        _i = _end;");
    let _ = writeln!(out, "                        budget -= _chunk;");
    let _ = writeln!(out, "                        if (__builtin_expect(budget == 0u, 0)) {{");
    let _ = writeln!(out, "                            vm->fp = fp; vm->cur_ip = fm->code + {loop_top}u;");
    let _ = writeln!(out, "                            budget = ibex_slow_budget(vm);");
    let _ = writeln!(out, "                            if (__builtin_expect(budget == 0u, 0)) {{");
    emit_load(out, "                                ", "_el", "_i - 1u");
    let _ = writeln!(out, "                                r{acc} = f64_to_u64(_acc);");
    let _ = writeln!(out, "                                r{ra} = f64_to_u64((double)_i);");
    if top_tested {
        let _ = writeln!(out, "                                r{rb} = f64_to_u64((double)_lim);");
    }
    let _ = writeln!(out, "                                r{elem} = f64_to_u64(_el);");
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
    if top_tested {
        if elem != rb {
            emit_load(out, "                    ", "_last", "_lim - 1u");
            let _ = writeln!(out, "                    r{elem} = f64_to_u64(_last);");
        }
        let _ = writeln!(out, "                    r{rb} = f64_to_u64((double)_lim);");
    } else {
        emit_load(out, "                    ", "_last", "_i");
        let _ = writeln!(out, "                    _acc += _last;");
        let _ = writeln!(out, "                    r{elem} = f64_to_u64(_last);");
    }
    let _ = writeln!(out, "                    r{acc} = f64_to_u64(_acc);");
    let _ = writeln!(out, "                    r{ra} = f64_to_u64((double)_lim);");
    let _ = writeln!(out, "                    goto L_pc_{after_pc};");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
}
