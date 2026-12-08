//! Specialized fuel-chunked C11 emission for `CountedLoop::StringByteLoop`
//! (hoisted 1-byte string `charCodeAt(i)` hash, reduction, and byte-match counting loops).

use crate::analyze::{CountedLoop, DecodedOp, Inst, RegSet, StringByteKind};
use crate::loop_opt::emit_live_spill_line;
use std::fmt::Write;

/// Match the 4-instruction `str.charCodeAt(idx)` call sequence:
/// `Mov recv, str_reg; GetById fn_reg, recv, atom, ic; Mov arg, ra; Call dst, base=fn_reg, argc=1`
fn match_char_code_at_seq(slice: &[Inst], ra: u8) -> Option<(u8, u16, u16, u8)> {
    if slice.len() < 4 {
        return None;
    }
    let DecodedOp::Mov { dst: recv, src: str_reg } = slice[0].op else {
        return None;
    };
    let DecodedOp::GetById { dst: fn_reg, obj, atom, ic } = slice[1].op else {
        return None;
    };
    let DecodedOp::Mov { dst: arg_reg, src: idx_reg } = slice[2].op else {
        return None;
    };
    let DecodedOp::Call { dst, base, argc } = slice[3].op else {
        return None;
    };
    if argc == 1
        && obj == recv
        && base == fn_reg
        && recv == fn_reg.wrapping_add(1)
        && arg_reg == fn_reg.wrapping_add(2)
        && idx_reg == ra
        && str_reg != ra
    {
        Some((str_reg, atom, ic.into(), dst))
    } else {
        None
    }
}

/// Analyze a counted `IncAndJLessN` loop for hoisted 1-byte `s.charCodeAt(i)` patterns:
/// 1. `if (s.charCodeAt(i) === K) acc += D` (or `!== K`) -> NEON byte-match counter
/// 2. `acc = (acc * M + s.charCodeAt(i)) | 0` -> 32-bit integer polynomial hash
/// 3. `acc = (acc + s.charCodeAt(i)) | 0` / `acc = (acc ^ s.charCodeAt(i)) | 0` -> 32-bit byte reduction
pub fn analyze_string_byte_loop(
    body: &[Inst],
    loop_top: usize,
    inc_pc: usize,
    after_pc: usize,
    ra: u8,
    rb: u8,
    has_internal_non_inc_label: bool,
) -> Option<CountedLoop> {
    if has_internal_non_inc_label {
        return None;
    }
    // Pattern 1: CountMatch (7 insts):
    //   [0..4] charCodeAt(ra) -> ch
    //   [4]    LoadI8 kr, k_imm (k_imm >= 0)
    //   [5]    JStrictNeq/JStrictEq ch, kr, -> inc_pc
    //   [6]    AddI8N acc, acc, delta
    if body.len() == 7
        && let Some((str_reg, atom, ic, ch)) = match_char_code_at_seq(&body[0..4], ra)
        && let DecodedOp::LoadI8 { dst: kr, imm: k_imm } = body[4].op
        && k_imm >= 0
        && kr != ch
        && let DecodedOp::AddI8N { dst: acc, src: acc_src, imm: delta } = body[6].op
        && acc == acc_src
        && acc != ra
        && acc != rb
        && acc != str_reg
    {
        let eq_match = match body[5].op {
            DecodedOp::JStrictNeq { a, b, target }
                if target == inc_pc && ((a == ch && b == kr) || (a == kr && b == ch)) =>
            {
                Some(true)
            }
            DecodedOp::JStrictEq { a, b, target }
                if target == inc_pc && ((a == ch && b == kr) || (a == kr && b == ch)) =>
            {
                Some(false)
            }
            _ => None,
        };
        if let Some(match_eq) = eq_match {
            return Some(CountedLoop::StringByteLoop {
                loop_top,
                after_pc,
                ra,
                rb,
                str_reg,
                acc,
                atom,
                ic,
                kind: StringByteKind::CountMatch {
                    needle: k_imm as u8,
                    match_eq,
                    delta,
                },
            });
        }
    }

    // Pattern 2: PolyHash32 (9 insts):
    //   [0]    LoadI8 mr, mult
    //   [1]    Mul/MulN tmp, acc, mr
    //   [2..6] charCodeAt(ra) -> ch
    //   [6]    Add/AddN tmp2, tmp, ch
    //   [7]    LoadZero(z) / LoadI8(z, 0)
    //   [8]    BitOr acc, tmp2, z
    if body.len() == 9
        && let DecodedOp::LoadI8 { dst: mr, imm: mult } = body[0].op
        && let Some((str_reg, atom, ic, ch)) = match_char_code_at_seq(&body[2..6], ra)
    {
        let mul_match = match body[1].op {
            DecodedOp::Mul { dst, a, b } | DecodedOp::MulN { dst, a, b } => {
                if b == mr {
                    Some((dst, a))
                } else if a == mr {
                    Some((dst, b))
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some((tmp, acc)) = mul_match
            && acc != ra
            && acc != rb
            && acc != str_reg
            && ch != acc
            && let DecodedOp::Add { dst: tmp2, a, b } | DecodedOp::AddN { dst: tmp2, a, b } =
                body[6].op
            && ((a == tmp && b == ch) || (a == ch && b == tmp))
        {
            let z = match body[7].op {
                DecodedOp::LoadZero(dst) => Some(dst),
                DecodedOp::LoadI8 { dst, imm: 0 } => Some(dst),
                _ => None,
            };
            if let Some(z) = z
                && z != tmp2
                && matches!(
                    body[8].op,
                    DecodedOp::BitOr { dst, a, b }
                        if dst == acc && ((a == tmp2 && b == z) || (a == z && b == tmp2))
                )
            {
                return Some(CountedLoop::StringByteLoop {
                    loop_top,
                    after_pc,
                    ra,
                    rb,
                    str_reg,
                    acc,
                    atom,
                    ic,
                    kind: StringByteKind::PolyHash32 { mult: mult as i32 },
                });
            }
        }
    }

    // Pattern 3: Simple byte reduction (5 or 7 insts):
    //   [0..4] charCodeAt(ra) -> ch
    //   [4]    Add/AddN/BitXor/BitOr/BitAnd -> tmp (or acc)
    //   [5..7] optional LoadZero(z) + BitOr acc, tmp, z
    if (body.len() == 5 || body.len() == 7)
        && let Some((str_reg, atom, ic, ch)) = match_char_code_at_seq(&body[0..4], ra)
    {
        if body.len() == 5 {
            let red = match body[4].op {
                DecodedOp::BitXor { dst, a, b } if dst == a && b == ch => Some((dst, '^')),
                DecodedOp::BitXor { dst, a, b } if dst == b && a == ch => Some((dst, '^')),
                DecodedOp::BitOr { dst, a, b } if dst == a && b == ch => Some((dst, '|')),
                DecodedOp::BitOr { dst, a, b } if dst == b && a == ch => Some((dst, '|')),
                DecodedOp::BitAnd { dst, a, b } if dst == a && b == ch => Some((dst, '&')),
                DecodedOp::BitAnd { dst, a, b } if dst == b && a == ch => Some((dst, '&')),
                _ => None,
            };
            if let Some((acc, op)) = red
                && acc != ra
                && acc != rb
                && acc != str_reg
            {
                return Some(CountedLoop::StringByteLoop {
                    loop_top,
                    after_pc,
                    ra,
                    rb,
                    str_reg,
                    acc,
                    atom,
                    ic,
                    kind: StringByteKind::Reduce32 { op },
                });
            }
        } else {
            let z = match body[5].op {
                DecodedOp::LoadZero(dst) => Some(dst),
                DecodedOp::LoadI8 { dst, imm: 0 } => Some(dst),
                _ => None,
            };
            if let Some(z) = z
                && let DecodedOp::BitOr { dst: acc, a: oa, b: ob } = body[6].op
                && acc != ra
                && acc != rb
                && acc != str_reg
            {
                let tmp = if oa == z {
                    ob
                } else if ob == z {
                    oa
                } else {
                    return None;
                };
                let op = match body[4].op {
                    DecodedOp::Add { dst, a, b } | DecodedOp::AddN { dst, a, b }
                        if dst == tmp && ((a == acc && b == ch) || (a == ch && b == acc)) =>
                    {
                        '+'
                    }
                    DecodedOp::BitXor { dst, a, b }
                        if dst == tmp && ((a == acc && b == ch) || (a == ch && b == acc)) =>
                    {
                        '^'
                    }
                    DecodedOp::BitOr { dst, a, b }
                        if dst == tmp && ((a == acc && b == ch) || (a == ch && b == acc)) =>
                    {
                        '|'
                    }
                    DecodedOp::BitAnd { dst, a, b }
                        if dst == tmp && ((a == acc && b == ch) || (a == ch && b == acc)) =>
                    {
                        '&'
                    }
                    _ => return None,
                };
                return Some(CountedLoop::StringByteLoop {
                    loop_top,
                    after_pc,
                    ra,
                    rb,
                    str_reg,
                    acc,
                    atom,
                    ic,
                    kind: StringByteKind::Reduce32 { op },
                });
            }
        }
    }

    // Pattern 4: CopyToTypedArray (5 insts): `dst[i] = s.charCodeAt(i)` -> direct `memcpy`!
    if body.len() == 5
        && let Some((str_reg, atom, ic, ch)) = match_char_code_at_seq(&body[0..4], ra)
        && let DecodedOp::PutByVal { obj: dst_arr, key, val } = body[4].op
        && key == ra
        && val == ch
        && dst_arr != ra
        && dst_arr != rb
        && dst_arr != str_reg
    {
        return Some(CountedLoop::StringByteLoop {
            loop_top,
            after_pc,
            ra,
            rb,
            str_reg,
            acc: dst_arr,
            atom,
            ic,
            kind: StringByteKind::CopyToTypedArray { dst_arr },
        });
    }

    None
}

/// Emit fuel-chunked hoisted 1-byte string `charCodeAt(i)` loop (leaves last iteration for
/// normal bytecode epilogue so all temporary/non-carried registers match interpreter exactly).
#[allow(clippy::too_many_arguments)]
pub fn emit_string_byte_loop(
    out: &mut String,
    loop_top: usize,
    ra: u8,
    rb: u8,
    str_reg: u8,
    acc: u8,
    ic: u16,
    kind: StringByteKind,
    live_at_loop_top: RegSet,
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
) {
    let acc_guard = if matches!(kind, StringByteKind::CopyToTypedArray { .. }) {
        format!("((r{acc} & PTAG_MASK) == PTAG_OBJECT)")
    } else {
        format!("(r{acc} < FIRST_TAG_BITS)")
    };
    let _ = writeln!(
        out,
        "    if (__builtin_expect(((r{str_reg} & PTAG_MASK) == PTAG_STRING) & (r{ra} < FIRST_TAG_BITS) & (r{rb} < FIRST_TAG_BITS) & {acc_guard} & (budget > 0u), 1)) {{"
    );
    let _ = writeln!(
        out,
        "        const uint8_t *_sc = cage + (uint32_t)r{str_reg}; uint32_t _smeta; memcpy(&_smeta, _sc, 4);"
    );
    let _ = writeln!(
        out,
        "        const uint8_t *_sdata = NULL; uint32_t _slen = 0u, _sbytes = 0u;"
    );
    let _ = writeln!(
        out,
        "        double _si_d = u64_to_f64(r{ra}), _slim_d = u64_to_f64(r{rb});"
    );
    let _ = writeln!(
        out,
        "        if (__builtin_expect((_smeta & FLAG_TWO_BYTE) == 0u && _si_d >= 0.0 && _si_d <= 2147483646.0 && _slim_d >= 0.0 && _slim_d <= 2147483647.0 && str_raw_view(vm, cage, _sc, _smeta, &_sdata, &_slen, &_sbytes), 1)) {{"
    );
    let _ = writeln!(
        out,
        "            uint32_t _vi = (uint32_t)_si_d, _vlim = (uint32_t)_slim_d;"
    );
    let _ = writeln!(
        out,
        "            if (__builtin_expect((double)_vi == _si_d && (double)_vlim == _slim_d && _vi + 1u < _vlim && _vlim <= _slen, 1)) {{"
    );
    let _ = writeln!(
        out,
        "                uint64_t _ccfn = ETAG_UNDEFINED;"
    );
    let _ = writeln!(
        out,
        "                if (__builtin_expect(inline_pic_get_proto_synth(vm, cage, SYNTH_SHAPE_STRING, &ics[{ic}u], &_ccfn) && (_ccfn & PTAG_MASK) == PTAG_OBJECT, 1)) {{"
    );
    let _ = writeln!(
        out,
        "                    uint64_t _fhdr; memcpy(&_fhdr, cage + (uint32_t)_ccfn, 8);"
    );
    let _ = writeln!(
        out,
        "                    if (__builtin_expect((_fhdr & 0xffu) == CELL_NATIVE_FN && (uint32_t)(_fhdr >> 32) == 73u, 1)) {{"
    );

    match kind {
        StringByteKind::CountMatch {
            needle,
            match_eq,
            delta,
        } => {
            let cmp = if match_eq { "==" } else { "!=" };
            let delta_i32 = delta as i32;
            let abs_delta = delta_i32.unsigned_abs();
            let _ = writeln!(out, "                        double _dacc = u64_to_f64(r{acc});");
            let _ = writeln!(
                out,
                "                        if (__builtin_expect(r{acc} != UINT64_C(0x8000000000000000) && floor(_dacc) == _dacc && fabs(_dacc) + (double)(_vlim - 1u - _vi) * (double){abs_delta}u <= 9007199254740992.0, 1)) {{"
            );
            let _ = writeln!(out, "                            while (_vi + 1u < _vlim) {{");
            let _ = writeln!(out, "                                uint32_t _rem = (_vlim - 1u) - _vi;");
            let _ = writeln!(out, "                                uint32_t _chunk = _rem < budget ? _rem : budget;");
            let _ = writeln!(out, "                                uint32_t _vend = _vi + _chunk;");
            let _ = writeln!(out, "                                uint32_t _cnt = 0u;");
            let _ = writeln!(out, "#if defined(__clang__)");
            let _ = writeln!(out, "#pragma clang loop vectorize(enable) interleave(enable)");
            let _ = writeln!(out, "#endif");
            let _ = writeln!(
                out,
                "                                for (uint32_t _k = _vi; _k < _vend; _k++) {{ _cnt += (uint32_t)(_sdata[_k] {cmp} {needle}u); }}"
            );
            let _ = writeln!(out, "                                if (_cnt != 0u) _dacc += (double)_cnt * (double)({delta_i32});");
            let _ = writeln!(out, "                                _vi = _vend;");
            let _ = writeln!(out, "                                budget -= _chunk;");
            let _ = writeln!(out, "                                if (__builtin_expect(budget == 0u, 0)) {{");
            let _ = writeln!(out, "                                    vm->fp = fp; vm->cur_ip = fm->code + {loop_top}u;");
            let _ = writeln!(out, "                                    budget = ibex_slow_budget(vm);");
            let _ = writeln!(out, "                                    if (__builtin_expect(budget == 0u, 0)) {{");
            let _ = writeln!(out, "                                        r{ra} = f64_to_u64((double)_vi);");
            let _ = writeln!(out, "                                        r{acc} = f64_to_u64(_dacc);");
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
            let _ = writeln!(out, "                                    cage = vm->cage_base;");
            let _ = writeln!(out, "                                    _sc = cage + (uint32_t)r{str_reg}; memcpy(&_smeta, _sc, 4);");
            let _ = writeln!(out, "                                    if (!str_raw_view(vm, cage, _sc, _smeta, &_sdata, &_slen, &_sbytes) || _vlim > _slen) break;");
            let _ = writeln!(out, "                                }}");
            let _ = writeln!(out, "                            }}");
            let _ = writeln!(out, "                            r{ra} = f64_to_u64((double)_vi);");
            let _ = writeln!(out, "                            r{acc} = f64_to_u64(_dacc);");
            let _ = writeln!(out, "                        }}");
        }
        StringByteKind::PolyHash32 { mult } => {
            let _ = writeln!(out, "                        double _dacc = u64_to_f64(r{acc});");
            let _ = writeln!(
                out,
                "                        if (__builtin_expect(_dacc >= -2147483648.0 && _dacc <= 2147483647.0 && (double)(int32_t)_dacc == _dacc, 1)) {{"
            );
            let _ = writeln!(out, "                            uint32_t _ih = (uint32_t)(int32_t)_dacc;");
            let _ = writeln!(out, "                            while (_vi + 1u < _vlim) {{");
            let _ = writeln!(out, "                                uint32_t _rem = (_vlim - 1u) - _vi;");
            let _ = writeln!(out, "                                uint32_t _chunk = _rem < budget ? _rem : budget;");
            let _ = writeln!(out, "                                uint32_t _vend = _vi + _chunk;");
            let _ = writeln!(
                out,
                "                                for (uint32_t _k = _vi; _k < _vend; _k++) {{ _ih = _ih * (uint32_t)(int32_t)({mult}) + (uint32_t)_sdata[_k]; }}"
            );
            let _ = writeln!(out, "                                _vi = _vend;");
            let _ = writeln!(out, "                                budget -= _chunk;");
            let _ = writeln!(out, "                                if (__builtin_expect(budget == 0u, 0)) {{");
            let _ = writeln!(out, "                                    vm->fp = fp; vm->cur_ip = fm->code + {loop_top}u;");
            let _ = writeln!(out, "                                    budget = ibex_slow_budget(vm);");
            let _ = writeln!(out, "                                    if (__builtin_expect(budget == 0u, 0)) {{");
            let _ = writeln!(out, "                                        r{ra} = f64_to_u64((double)_vi);");
            let _ = writeln!(out, "                                        r{acc} = f64_to_u64((double)(int32_t)_ih);");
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
            let _ = writeln!(out, "                                    cage = vm->cage_base;");
            let _ = writeln!(out, "                                    _sc = cage + (uint32_t)r{str_reg}; memcpy(&_smeta, _sc, 4);");
            let _ = writeln!(out, "                                    if (!str_raw_view(vm, cage, _sc, _smeta, &_sdata, &_slen, &_sbytes) || _vlim > _slen) break;");
            let _ = writeln!(out, "                                }}");
            let _ = writeln!(out, "                            }}");
            let _ = writeln!(out, "                            r{ra} = f64_to_u64((double)_vi);");
            let _ = writeln!(out, "                            r{acc} = f64_to_u64((double)(int32_t)_ih);");
            let _ = writeln!(out, "                        }}");
        }
        StringByteKind::Reduce32 { op } => {
            let cop = match op {
                '+' => "+=",
                '^' => "^=",
                '|' => "|=",
                _ => "&=",
            };
            let _ = writeln!(out, "                        double _dacc = u64_to_f64(r{acc});");
            let guard = if op == '+' {
                "_dacc >= -2147483648.0 && _dacc <= 2147483647.0 && (double)(int32_t)_dacc == _dacc"
            } else {
                "1"
            };
            let _ = writeln!(out, "                        if (__builtin_expect({guard}, 1)) {{");
            let _ = writeln!(out, "                            uint32_t _ih = (uint32_t)js_to_i32(_dacc);");
            let _ = writeln!(out, "                            while (_vi + 1u < _vlim) {{");
            let _ = writeln!(out, "                                uint32_t _rem = (_vlim - 1u) - _vi;");
            let _ = writeln!(out, "                                uint32_t _chunk = _rem < budget ? _rem : budget;");
            let _ = writeln!(out, "                                uint32_t _vend = _vi + _chunk;");
            let _ = writeln!(out, "#if defined(__clang__)");
            let _ = writeln!(out, "#pragma clang loop vectorize(enable) interleave(enable)");
            let _ = writeln!(out, "#endif");
            let _ = writeln!(
                out,
                "                                for (uint32_t _k = _vi; _k < _vend; _k++) {{ _ih {cop} (uint32_t)_sdata[_k]; }}"
            );
            let _ = writeln!(out, "                                _vi = _vend;");
            let _ = writeln!(out, "                                budget -= _chunk;");
            let _ = writeln!(out, "                                if (__builtin_expect(budget == 0u, 0)) {{");
            let _ = writeln!(out, "                                    vm->fp = fp; vm->cur_ip = fm->code + {loop_top}u;");
            let _ = writeln!(out, "                                    budget = ibex_slow_budget(vm);");
            let _ = writeln!(out, "                                    if (__builtin_expect(budget == 0u, 0)) {{");
            let _ = writeln!(out, "                                        r{ra} = f64_to_u64((double)_vi);");
            let _ = writeln!(out, "                                        r{acc} = f64_to_u64((double)(int32_t)_ih);");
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
            let _ = writeln!(out, "                                    cage = vm->cage_base;");
            let _ = writeln!(out, "                                    _sc = cage + (uint32_t)r{str_reg}; memcpy(&_smeta, _sc, 4);");
            let _ = writeln!(out, "                                    if (!str_raw_view(vm, cage, _sc, _smeta, &_sdata, &_slen, &_sbytes) || _vlim > _slen) break;");
            let _ = writeln!(out, "                                }}");
            let _ = writeln!(out, "                            }}");
            let _ = writeln!(out, "                            r{ra} = f64_to_u64((double)_vi);");
            let _ = writeln!(out, "                            r{acc} = f64_to_u64((double)(int32_t)_ih);");
            let _ = writeln!(out, "                        }}");
        }
        StringByteKind::CopyToTypedArray { dst_arr } => {
            let _ = writeln!(out, "                        uint8_t *_ao = cage + (uint32_t)r{dst_arr}; uint32_t _am, _al; memcpy(&_am, _ao, 4); memcpy(&_al, _ao + 4, 4);");
            let _ = writeln!(out, "                        if (__builtin_expect((_am & 0xffu) == CELL_TYPED_ARRAY && (_am & (FLAG_FROZEN | FLAG_TA_AUTO_LEN)) == 0u, 1)) {{");
            let _ = writeln!(out, "                            uint32_t _abo, _av; uint8_t *_dp; memcpy(&_abo, _ao + 8, 4); uint16_t _tk = (uint16_t)(_am >> 16);");
            let _ = writeln!(out, "                            if (__builtin_expect(_abo != 0u && _tk <= 1u && ept_resolve_typed_array_rw(vm, _ao, &_dp, &_av), 1)) {{");
            let _ = writeln!(out, "                                const uint8_t *_ab = cage + _abo; uint32_t _abm; memcpy(&_abm, _ab, 4);");
            let _ = writeln!(out, "                                uint32_t _tlen = _al < _av ? _al : _av;");
            let _ = writeln!(out, "                                if (__builtin_expect((_abm & 0xffu) == CELL_ARRAY_BUFFER && (_abm & FLAG_AB_RESIZABLE) == 0u && _vlim <= _tlen, 1)) {{");
            let _ = writeln!(out, "                                    while (_vi + 1u < _vlim) {{");
            let _ = writeln!(out, "                                        uint32_t _rem = (_vlim - 1u) - _vi;");
            let _ = writeln!(out, "                                        uint32_t _chunk = _rem < budget ? _rem : budget;");
            let _ = writeln!(out, "                                        memcpy(_dp + _vi, _sdata + _vi, (size_t)_chunk);");
            let _ = writeln!(out, "                                        _vi += _chunk;");
            let _ = writeln!(out, "                                        budget -= _chunk;");
            let _ = writeln!(out, "                                        if (__builtin_expect(budget == 0u, 0)) {{");
            let _ = writeln!(out, "                                            vm->fp = fp; vm->cur_ip = fm->code + {loop_top}u;");
            let _ = writeln!(out, "                                            budget = ibex_slow_budget(vm);");
            let _ = writeln!(out, "                                            if (__builtin_expect(budget == 0u, 0)) {{");
            let _ = writeln!(out, "                                                r{ra} = f64_to_u64((double)_vi);");
            emit_live_spill_line(
                out,
                "                                                ",
                live_at_loop_top,
                loop_top,
                nregs,
                frame_backed,
                prefix,
            );
            let _ = writeln!(out, "                                                vm->paused_regs = fp->regs;");
            let _ = writeln!(out, "                                                vm->paused_ics = fm->ics;");
            let _ = writeln!(out, "                                                vm->fuel_budget_left = 0u;");
            let _ = writeln!(out, "                                                return DISPATCH_BUDGET;");
            let _ = writeln!(out, "                                            }}");
            let _ = writeln!(out, "                                            cage = vm->cage_base;");
            let _ = writeln!(out, "                                            _sc = cage + (uint32_t)r{str_reg}; memcpy(&_smeta, _sc, 4);");
            let _ = writeln!(out, "                                            _ao = cage + (uint32_t)r{dst_arr};");
            let _ = writeln!(out, "                                            if (!str_raw_view(vm, cage, _sc, _smeta, &_sdata, &_slen, &_sbytes) || _vlim > _slen || !ept_resolve_typed_array_rw(vm, _ao, &_dp, &_av) || _vlim > _av) break;");
            let _ = writeln!(out, "                                        }}");
            let _ = writeln!(out, "                                    }}");
            let _ = writeln!(out, "                                    r{ra} = f64_to_u64((double)_vi);");
            let _ = writeln!(out, "                                }}");
            let _ = writeln!(out, "                            }}");
            let _ = writeln!(out, "                        }}");
        }
    }

    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
}
