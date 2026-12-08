//! GNU C11 emitters for `LLP 0019.000` `CfgUnboxedLoop` extensions:
//! - Read-only `PackedValues` object arrays (`CELL_OBJECT`-verified!) + shape-fused `GetById`
//!   (cold-arm tolerant, polymorphic slot-merge with mandatory `slot < inline_cap`, SMI &
//!   `STAG_BOXED_DOUBLE` inline numeric unpack),
//! - Loop-invariant `GetUpval` + `LoadCell` hoisting (0-trip TDZ soft fallback),
//! - `CallProp0` method-PIC hoisting (`PIC_OWN_INLINE` & `PIC_PROTO_INLINE` with `proto_epoch`).
//!
//! @ref LLP 0019.000#21-packedvalues-object-arrays--shape-fused-getbyid-inside-cfgunboxedloop — PackedValues + GetById
//! @ref LLP 0019.000#23-callprop0-method-pic-hoisting-m-call-method — CallProp0 method-PIC hoisting

use crate::analyze::FuncAnalysis;
use crate::loop_cfg::{CfgUnboxedLoop, LoopMethodCall};
use crate::loop_emit_cfg::{emit_bailout_to_pc, emit_validate_pure_leaf_closure};
use std::fmt::Write;

/// Emit preheader resolution for `PackedValues` object arrays, `GetById` PIC snapshots,
/// hoisted `GetUpval`/`LoadCell` values, and `CallProp0` method-PIC entries.
pub(crate) fn emit_obj_and_method_preheader(
    out: &mut String,
    cl: &CfgUnboxedLoop,
    pure_fast_leaves: &[u32],
    prefix: &str,
) {
    // 1. Resolve read-only `PackedValues` object arrays (`CELL_ARRAY`, `ElementsKind == 1`, `props == 0`).
    for &(a, _uses_len) in &cl.packed_val_arrs {
        let _ = writeln!(
            out,
            "        const uint8_t *_sv_base_{a} = NULL; uint32_t _tlen_{a} = 0u;"
        );
        let _ = writeln!(out, "        if (_cfg_ok) {{");
        let _ = writeln!(
            out,
            "            const uint8_t *_ao = cage + (uint32_t)r{a}; uint32_t _am, _al, _po, _st;"
        );
        let _ = writeln!(
            out,
            "            memcpy(&_am, _ao, 4); memcpy(&_al, _ao + 4, 4); memcpy(&_st, _ao + 12, 4); memcpy(&_po, _ao + 16, 4);"
        );
        let _ = writeln!(
            out,
            "            if ((_am & 0xffu) == CELL_ARRAY && (_am >> 16) == 1u && _po == 0u && _st != 0u) {{"
        );
        let _ = writeln!(
            out,
            "                uint32_t _svl; memcpy(&_svl, cage + _st + 8, 4);"
        );
        let _ = writeln!(
            out,
            "                if (_svl >= _al) {{ _sv_base_{a} = cage + _st + 16; _tlen_{a} = _al; }} else _cfg_ok = 0;"
        );
        let _ = writeln!(out, "            }} else _cfg_ok = 0;");
        let _ = writeln!(out, "        }}");
    }

    // 2. Snapshot `GetById` `PIC_OWN_INLINE` entries once before the loop into scalar registers
    //    (Neon #1: tolerate cold `n == 0` so untaken switch arms never lock out specialization).
    for &ic in &cl.obj_pic_ics {
        let _ = writeln!(
            out,
            "        uint32_t _psh_{ic}_0 = 0u, _psh_{ic}_1 = 0u, _psh_{ic}_2 = 0u, _psh_{ic}_3 = 0u, _psl_{ic}_0 = 0u, _psl_{ic}_1 = 0u, _psl_{ic}_2 = 0u, _psl_{ic}_3 = 0u, _pn_{ic} = 0u, _pms_{ic} = 1u;"
        );
        let _ = writeln!(out, "        if (_cfg_ok) {{");
        let _ = writeln!(out, "            const Pic4 *_op = &ics[{ic}u];");
        let _ = writeln!(out, "            for (int _k = 0; _k < 4; _k++) {{");
        let _ = writeln!(out, "                uint32_t _sh = _op->entries[_k].shape_id;");
        let _ = writeln!(out, "                if (_sh == 0u) continue;");
        let _ = writeln!(
            out,
            "                if ((_op->entries[_k].kind_epoch & 0xffu) != PIC_OWN_INLINE) {{ _cfg_ok = 0; break; }}"
        );
        let _ = writeln!(out, "                uint32_t _sl = _op->entries[_k].slot;");
        let _ = writeln!(
            out,
            "                if (_pn_{ic} == 0u) {{ _psh_{ic}_0 = _sh; _psl_{ic}_0 = _sl; }} else if (_pn_{ic} == 1u) {{ _psh_{ic}_1 = _sh; _psl_{ic}_1 = _sl; }} else if (_pn_{ic} == 2u) {{ _psh_{ic}_2 = _sh; _psl_{ic}_2 = _sl; }} else {{ _psh_{ic}_3 = _sh; _psl_{ic}_3 = _sl; }}"
        );
        let _ = writeln!(
            out,
            "                if (_pn_{ic} > 0u && _sl != _psl_{ic}_0) _pms_{ic} = 0u;"
        );
        let _ = writeln!(out, "                _pn_{ic}++;");
        let _ = writeln!(out, "            }}");
        let _ = writeln!(out, "        }}");
    }

    // 3. Hoist loop-invariant `GetUpval` values.
    for hu in &cl.hoisted_upvals {
        let s = hu.slot;
        let uv = hu.upval_idx;
        let _ = writeln!(out, "        uint64_t _huv_val_{s} = ETAG_UNDEFINED;");
        let _ = writeln!(out, "        if (_cfg_ok) {{");
        let _ = writeln!(
            out,
            "            if ((fp->closure & PTAG_MASK) == PTAG_OBJECT && (uint32_t)fp->closure != 0u) {{"
        );
        let _ = writeln!(
            out,
            "                uint32_t _usv; memcpy(&_usv, cage + (uint32_t)fp->closure + 24u + (size_t){uv}u * 4u, 4); _huv_val_{s} = unpack_sv(cage, _usv);"
        );
        let _ = writeln!(out, "            }} else _cfg_ok = 0;");
        let _ = writeln!(out, "        }}");
    }

    // 4. Hoist loop-invariant `LoadCell` values (0-trip TDZ safe: `ETAG_EMPTY` -> `_cfg_ok = 0`).
    for hc in &cl.hoisted_cells {
        let s = hc.slot;
        let cell_expr = if let Some(us) = hc.upval_slot {
            format!("_huv_val_{us}")
        } else {
            format!("r{}", hc.cell_reg)
        };
        let _ = writeln!(
            out,
            "        uint64_t _hcl_val_{s} = ETAG_UNDEFINED; uint32_t _hcl_fid_{s} = UINT32_MAX; Pic4 *_hcl_ics_{s} = NULL; (void)_hcl_fid_{s}; (void)_hcl_ics_{s};"
        );
        let _ = writeln!(out, "        if (_cfg_ok) {{");
        let _ = writeln!(
            out,
            "            uint64_t _cv = {cell_expr};"
        );
        let _ = writeln!(
            out,
            "            if ((_cv & PTAG_MASK) == PTAG_CELL && (uint32_t)_cv != 0u) {{"
        );
        let _ = writeln!(
            out,
            "                uint32_t _csv; memcpy(&_csv, cage + (uint32_t)_cv + 8u, 4); uint64_t _hv = unpack_sv(cage, _csv);"
        );
        let _ = writeln!(
            out,
            "                if (_hv != ETAG_EMPTY) {{ _hcl_val_{s} = _hv; }} else _cfg_ok = 0;"
        );
        let _ = writeln!(out, "            }} else _cfg_ok = 0;");
        if hc.used_as_callee {
            let _ = writeln!(out, "            if (_cfg_ok) {{");
            emit_validate_pure_leaf_closure(
                out,
                "                ",
                &format!("_hcl_val_{s}"),
                &format!("_hcl_fid_{s}"),
                &format!("_hcl_ics_{s}"),
                pure_fast_leaves,
                prefix,
            );
            let _ = writeln!(out, "            }}");
        }
        let _ = writeln!(out, "        }}");
    }

    // 5. Hoist `CallProp0` method-PIC resolution (`PIC_OWN_INLINE` or `PIC_PROTO_INLINE` with `proto_epoch`).
    for mc in cl.method_calls.values() {
        let s = mc.slot;
        let ic = mc.ic;
        let obj_expr = if let Some(cs) = mc.obj_cell_slot {
            format!("_hcl_val_{cs}")
        } else {
            format!("r{}", mc.obj_reg)
        };
        let _ = writeln!(
            out,
            "        uint64_t _mc_this_{s} = ETAG_UNDEFINED, _mc_fn_{s} = ETAG_UNDEFINED; uint32_t _mc_fid_{s} = UINT32_MAX; Pic4 *_mc_ics_{s} = NULL;"
        );
        let _ = writeln!(out, "        if (_cfg_ok) {{");
        let _ = writeln!(out, "            uint64_t _ov = {obj_expr}; _mc_this_{s} = _ov;");
        let _ = writeln!(
            out,
            "            if ((_ov & PTAG_MASK) == PTAG_OBJECT && (uint32_t)_ov != 0u) {{"
        );
        let _ = writeln!(
            out,
            "                const uint8_t *_mo = cage + (uint32_t)_ov; uint64_t _moh; memcpy(&_moh, _mo, 8);"
        );
        let _ = writeln!(
            out,
            "                if (((uint32_t)_moh & 0xffu) == CELL_OBJECT) {{"
        );
        let _ = writeln!(
            out,
            "                    uint32_t _msh = (uint32_t)(_moh >> 32), _mic = (uint32_t)_moh >> 16, _ep = vm->proto_epoch & 0x00ffffffu;"
        );
        let _ = writeln!(out, "                    const Pic4 *_mp = &ics[{ic}u]; int _mhit = 0;");
        let _ = writeln!(out, "                    for (int _k = 0; _k < 4; _k++) {{");
        let _ = writeln!(out, "                        if (_mp->entries[_k].shape_id == _msh) {{");
        let _ = writeln!(out, "                            uint32_t _ke = _mp->entries[_k].kind_epoch, _kd = _ke & 0xffu, _sl = _mp->entries[_k].slot;");
        let _ = writeln!(
            out,
            "                            if (_kd == PIC_OWN_INLINE && _sl < _mic) {{ uint32_t _msv; memcpy(&_msv, _mo + 16u + (size_t)_sl * 4u, 4); _mc_fn_{s} = unpack_sv(cage, _msv); _mhit = 1; }}"
        );
        let _ = writeln!(
            out,
            "                            else if (_kd == PIC_PROTO_INLINE && (_ke >> 8) == _ep) {{ uint32_t _ho = _mp->entries[_k].aux_u32; if (_ho != 0u) {{ uint32_t _hm; memcpy(&_hm, cage + _ho, 4); if ((_hm & 0xffu) == CELL_OBJECT && _sl < (_hm >> 16)) {{ uint32_t _msv; memcpy(&_msv, cage + _ho + 16u + (size_t)_sl * 4u, 4); _mc_fn_{s} = unpack_sv(cage, _msv); _mhit = 1; }} }} }}"
        );
        let _ = writeln!(out, "                            break;");
        let _ = writeln!(out, "                        }}");
        let _ = writeln!(out, "                    }}");
        let _ = writeln!(out, "                    if (!_mhit) _cfg_ok = 0;");
        let _ = writeln!(out, "                    else {{");
        emit_validate_pure_leaf_closure(
            out,
            "                        ",
            &format!("_mc_fn_{s}"),
            &format!("_mc_fid_{s}"),
            &format!("_mc_ics_{s}"),
            pure_fast_leaves,
            prefix,
        );
        let _ = writeln!(out, "                    }}");
        let _ = writeln!(out, "                }} else _cfg_ok = 0;");
        let _ = writeln!(out, "            }} else _cfg_ok = 0;");
        let _ = writeln!(out, "        }}");
    }
}

/// Emit `GetByVal(dst_obj, pv_arr, key)` inside `CfgUnboxedLoop` (`CELL_OBJECT`-verified!).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_packed_val_get_by_val(
    out: &mut String,
    fa: &FuncAnalysis,
    cl: &CfgUnboxedLoop,
    idx: usize,
    pc: usize,
    dst: u8,
    arr: u8,
    key: u8,
) {
    let _ = writeln!(
        out,
        "            {{ double _kd = _d{key}; int32_t _si = (_kd >= 0.0 && _kd <= 2147483647.0) ? (int32_t)_kd : -1;"
    );
    let _ = writeln!(
        out,
        "              if (__builtin_expect(_si < 0 || (double)_si != _kd || (uint32_t)_si >= _tlen_{arr}, 0)) {{"
    );
    emit_bailout_to_pc(out, "                  ", fa, cl, idx, pc);
    let _ = writeln!(out, "              }}");
    let _ = writeln!(
        out,
        "              uint32_t _sv; memcpy(&_sv, _sv_base_{arr} + (size_t)(uint32_t)_si * 4u, 4);"
    );
    let _ = writeln!(out, "              uint32_t _off = _sv & ~7u;");
    let _ = writeln!(
        out,
        "              if (__builtin_expect((_sv & STAG_MASK) != STAG_OBJECT || _off == 0u, 0)) {{"
    );
    emit_bailout_to_pc(out, "                  ", fa, cl, idx, pc);
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "              uint64_t _oh; memcpy(&_oh, cage + _off, 8);");
    // Neon #1 + Astra #1: MUST verify `CELL_OBJECT` before interpreting `shape_id` / `inline_cap`!
    let _ = writeln!(
        out,
        "              if (__builtin_expect(((uint32_t)_oh & 0xffu) != CELL_OBJECT, 0)) {{"
    );
    emit_bailout_to_pc(out, "                  ", fa, cl, idx, pc);
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "              _obj_{dst} = _off; _ohdr_{dst} = _oh; }}");
}

/// Emit shape-fused numeric `GetById(dst_num, obj_reg, atom, ic)` inside `CfgUnboxedLoop`.
/// Enforces `slot < inline_cap` on BOTH monomorphic and polymorphic slot-merge hits (Neon #1).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_obj_get_by_id(
    out: &mut String,
    fa: &FuncAnalysis,
    cl: &CfgUnboxedLoop,
    idx: usize,
    pc: usize,
    dst: u8,
    obj: u8,
    ic: u8,
) {
    let _ = writeln!(
        out,
        "            {{ uint32_t _osh = (uint32_t)(_ohdr_{obj} >> 32), _oic = (uint32_t)_ohdr_{obj} >> 16, _osl = UINT32_MAX;"
    );
    let _ = writeln!(
        out,
        "              if (__builtin_expect(_osh == _psh_{ic}_0, 1)) {{ _osl = _psl_{ic}_0; }}"
    );
    let _ = writeln!(
        out,
        "              else if (__builtin_expect(_pms_{ic} && (_osh == _psh_{ic}_1 || _osh == _psh_{ic}_2 || _osh == _psh_{ic}_3), 1)) {{ _osl = _psl_{ic}_0; }}"
    );
    let _ = writeln!(
        out,
        "              else if (_osh == _psh_{ic}_1) {{ _osl = _psl_{ic}_1; }} else if (_osh == _psh_{ic}_2) {{ _osl = _psl_{ic}_2; }} else if (_osh == _psh_{ic}_3) {{ _osl = _psl_{ic}_3; }}"
    );
    let _ = writeln!(out, "              if (__builtin_expect(_pn_{ic} == 0u || _osh == 0u || _osl >= _oic, 0)) {{");
    emit_bailout_to_pc(out, "                  ", fa, cl, idx, pc);
    let _ = writeln!(out, "              }}");
    let _ = writeln!(
        out,
        "              uint32_t _fsv; memcpy(&_fsv, cage + _obj_{obj} + 16u + (size_t)_osl * 4u, 4);"
    );
    let _ = writeln!(out, "              uint64_t _fv = unpack_sv(cage, _fsv);");
    let _ = writeln!(out, "              if (__builtin_expect(_fv >= FIRST_TAG_BITS, 0)) {{");
    emit_bailout_to_pc(out, "                  ", fa, cl, idx, pc);
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "              _d{dst} = u64_to_f64(_fv); }}");
}

/// Emit hoisted `CallProp0` method call inside `CfgUnboxedLoop`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_loop_method_call(
    out: &mut String,
    fa: &FuncAnalysis,
    cl: &CfgUnboxedLoop,
    mc: &LoopMethodCall,
    idx: usize,
    pc: usize,
    pure_fast_leaves: &[u32],
    prefix: &str,
) {
    let s = mc.slot;
    let _ = writeln!(out, "            {{ uint64_t _fl_ret = ETAG_UNDEFINED; int _fl_ok = 0;");
    let _ = writeln!(out, "              if (__builtin_expect(budget > 1u, 1)) {{");
    let _ = writeln!(out, "                  switch (_mc_fid_{s}) {{");
    for &lid in pure_fast_leaves {
        let _ = writeln!(
            out,
            "                      case {lid}u: _fl_ok = {prefix}_fast_leaf_{lid}(vm, cage, (uint32_t)_mc_fn_{s}, _mc_ics_{s}, _mc_this_{s}, ETAG_UNDEFINED, ETAG_UNDEFINED, ETAG_UNDEFINED, ETAG_UNDEFINED, &_fl_ret); break;"
        );
    }
    let _ = writeln!(out, "                      default: break;");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "              if (__builtin_expect(!_fl_ok || _fl_ret >= FIRST_TAG_BITS, 0)) {{");
    emit_bailout_to_pc(out, "                  ", fa, cl, idx, pc);
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "              --budget; _d{} = u64_to_f64(_fl_ret); }}", mc.dst);
}

/// Softly pre-resolve any `passthrough_regs` as read-only TypedArrays / `PackedDoubles` in the
/// preheader when raw typed-leaf workers exist (`_rttk_{r} = 0xffffu` on non-TypedArray, never
/// failing `_cfg_ok`!), and check callee `globalThis.Math` PICs once per loop.
pub(crate) fn emit_raw_leaf_passthrough_preheader(
    out: &mut String,
    cl: &CfgUnboxedLoop,
    raw_typed_leaves: &[crate::fast_leaf::RawTypedLeafInfo],
) {
    if raw_typed_leaves.is_empty() || cl.leaf_calls.is_empty() {
        return;
    }
    for &pr in &cl.passthrough_regs {
        let _ = writeln!(
            out,
            "        const uint8_t *_rtdp_{pr} = NULL; uint32_t _rtlen_{pr} = 0u; uint16_t _rttk_{pr} = 0xffffu;"
        );
        let _ = writeln!(out, "        if (_cfg_ok && (r{pr} & PTAG_MASK) == PTAG_OBJECT) {{");
        let _ = writeln!(
            out,
            "            uint8_t *_ao = cage + (uint32_t)r{pr}; uint32_t _am, _al; memcpy(&_am, _ao, 4); memcpy(&_al, _ao + 4, 4); uint32_t _ak = _am & 0xffu;"
        );
        let _ = writeln!(
            out,
            "            if (_ak == CELL_TYPED_ARRAY && (_am & FLAG_TA_AUTO_LEN) == 0u) {{"
        );
        let _ = writeln!(
            out,
            "                uint32_t _abo, _av; uint8_t *_dp; memcpy(&_abo, _ao + 8, 4); uint16_t _tk = (uint16_t)(_am >> 16);"
        );
        let _ = writeln!(
            out,
            "                if (_abo != 0u && (_tk == 0u || _tk == 2u || _tk == 4u || _tk == 5u || _tk == 6u || _tk == 8u) && ept_resolve_typed_array(vm, _ao, &_dp, &_av)) {{ const uint8_t *_ab = cage + _abo; uint32_t _abm; memcpy(&_abm, _ab, 4); if ((_abm & 0xffu) == CELL_ARRAY_BUFFER && (_abm & FLAG_AB_RESIZABLE) == 0u) {{ uint32_t _es = (_tk == 0u || _tk == 2u) ? 1u : (_tk == 4u ? 2u : (_tk == 8u ? 8u : 4u)); uint32_t _maxe = _av / _es; _rtdp_{pr} = _dp; _rtlen_{pr} = _al < _maxe ? _al : _maxe; _rttk_{pr} = _tk; }} }}"
        );
        let _ = writeln!(
            out,
            "            }} else if (_ak == CELL_ARRAY && (_am >> 16) == 0u) {{"
        );
        let _ = writeln!(
            out,
            "                uint32_t _po, _st; memcpy(&_po, _ao + 16, 4); memcpy(&_st, _ao + 12, 4);"
        );
        let _ = writeln!(
            out,
            "                if (_po == 0u && _st != 0u) {{ uint32_t _dl; memcpy(&_dl, cage + _st + 8, 4); _rtdp_{pr} = cage + _st + 16; _rtlen_{pr} = _dl < _al ? _dl : _al; _rttk_{pr} = 255u; }}"
        );
        let _ = writeln!(out, "            }}");
        let _ = writeln!(out, "        }}");
    }
    // Pre-verify `globalThis.Math` for any raw typed-leaf that uses `Math.*`.
    let any_math = raw_typed_leaves.iter().any(|r| r.uses_math);
    if any_math {
        let _ = writeln!(
            out,
            "        const uint8_t *_rmgo = cage + vm->global_obj; uint32_t _rmgm, _rmgsh; memcpy(&_rmgm, _rmgo, 4); memcpy(&_rmgsh, _rmgo + 4, 4); uint32_t _rmgic = _rmgm >> 16;"
        );
        for info in raw_typed_leaves {
            if !info.uses_math {
                continue;
            }
            let lid = info.fn_id;
            let _ = writeln!(
                out,
                "        int _rl_math_ok_{lid} = ((vm->vm_fast_flags & VM_FLAG_MATH_PRISTINE_LOCKED) != 0u) && (vm->funcs[{lid}u].ics != NULL);"
            );
            for &mic in &info.math_global_ics {
                let _ = writeln!(out, "        if (_rl_math_ok_{lid}) {{");
                let _ = writeln!(
                    out,
                    "            const Pic4 *_rp = &vm->funcs[{lid}u].ics[{mic}u]; int _rh = 0; uint64_t _rmv = ETAG_UNDEFINED;"
                );
                let _ = writeln!(out, "            for (int _rk = 0; _rk < 4; _rk++) {{ if (_rp->entries[_rk].shape_id == _rmgsh) {{ uint32_t _rkd = _rp->entries[_rk].kind_epoch & 0xffu; if (_rkd == PIC_OWN_INLINE && _rp->entries[_rk].slot < _rmgic) {{ uint32_t _rsv; memcpy(&_rsv, _rmgo + 16u + (size_t)_rp->entries[_rk].slot * 4u, 4); _rmv = unpack_sv(cage, _rsv); _rh = 1; }} else if (_rkd == PIC_OWN_OVERFLOW && _rmgic == _rp->entries[_rk].aux_u32) {{ uint32_t _rov; memcpy(&_rov, _rmgo + 8u, 4); uint32_t _rsv; memcpy(&_rsv, cage + _rov + 16u + (size_t)_rp->entries[_rk].slot * 4u, 4); _rmv = unpack_sv(cage, _rsv); _rh = 1; }} break; }} }}");
                let _ = writeln!(
                    out,
                    "            if (!_rh || _rmv != (PTAG_OBJECT | (uint64_t)vm->math_obj)) _rl_math_ok_{lid} = 0;"
                );
                let _ = writeln!(out, "        }}");
            }
        }
    }
}

