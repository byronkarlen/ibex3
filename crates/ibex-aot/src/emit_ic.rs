//! Inline-cache (`GetById`, `PutById`, `GetGlobalById`, `PutGlobalById`, `GetByVal`,
//! `PutByVal`, `ArrayPush`) C11 emission with intra-basic-block Same-Object `GetById`
//! Shape CSE and cold slow-path outlining.
//!
//! Soundness invariant for Same-Object `GetById` Shape CSE:
//! - Cached `(obj_off, obj_hdr)` slots are tracked only within a straight-line basic block
//!   (statically cleared at every label, call, construct, property/element/cell store or
//!   delete, jump/return/throw, and whenever the object register is written).
//! - A CSE slot is populated ONLY on a fast PIC hit (never on slow path).
//! - Every cold slow path (`EmitCtx::check_slow`) reachable while a CSE slot is live resets
//!   `_cse_hdr_{slot} = 0u`, so any getter, `valueOf`/`toString`, Proxy trap, or moving GC
//!   immediately invalidates the cache before the next consumer reads the object.
//!
//! @ref LLP 0004#settled-decisions-post-blind-panel — sound AOT IC codegen & CSE

use crate::analyze::{DecodedOp, FuncAnalysis, RegSet, op_use_def};
use crate::emit::EmitCtx;
use std::collections::BTreeMap;
use std::fmt::Write;

/// Maximum concurrent Same-Object `GetById` CSE slots tracked in one function.
const MAX_CSE_SLOTS: usize = 16;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub(crate) enum CseRole {
    /// First `GetById` on `obj` in a straight-line trace that is reused by at least one
    /// later `GetById` on the same `obj`. Resets `_cse_hdr_{slot} = 0u` before probing and
    /// populates `_cse_off_{slot}` and `_cse_hdr_{slot}` on fast hit.
    Producer(u8),
    /// Subsequent `GetById` on the same `obj` in the same straight-line trace. Skips
    /// `PTAG_OBJECT` / `CELL_OBJECT` / header loads when `_cse_hdr_{slot} != 0u`.
    Consumer(u8),
}

pub(crate) struct GetByIdCsePlan {
    pub num_slots: usize,
    pub roles: Vec<Option<CseRole>>,
    /// Bitmask of CSE slots `(0..num_slots)` that are live across instruction `inst_idx`
    /// and therefore must be invalidated (`_cse_hdr_{s} = 0u`) if `inst_idx` takes a slow path.
    pub active_slots_at: Vec<u16>,
}

impl GetByIdCsePlan {
    pub fn empty(n_insts: usize) -> Self {
        Self {
            num_slots: 0,
            roles: vec![None; n_insts],
            active_slots_at: vec![0; n_insts],
        }
    }
}

/// Emit shared module-level `__attribute__((noinline, cold))` IC fallback helpers so hot
/// AOT loops keep only the tight monomorphic / 4-entry `PIC_OWN_INLINE` fast path inline.
pub(crate) fn emit_cold_ic_helpers(out: &mut String, prefix: &str) {
    let _ = writeln!(
        out,
        "static __attribute__((noinline, cold, unused)) int {prefix}_cold_pic_get_extra(const VmState *vm, const uint8_t *cage, const uint8_t *o, uint32_t sh, uint32_t ic, const Pic4 *pic, uint64_t *out_val) {{"
    );
    let _ = writeln!(out, "    for (int k = 0; k < 4; k++) {{");
    let _ = writeln!(out, "        if (pic->entries[k].shape_id == sh) {{");
    let _ = writeln!(out, "            uint32_t ke = pic->entries[k].kind_epoch, kd = ke & 0xffu;");
    let _ = writeln!(out, "            if (kd == PIC_OWN_OVERFLOW && __builtin_expect(ic == pic->entries[k].aux_u32, 1)) {{");
    let _ = writeln!(out, "                uint32_t ov; memcpy(&ov, o + 8, 4); uint32_t sv; memcpy(&sv, cage + ov + 16 + (size_t)pic->entries[k].slot * 4u, 4); *out_val = unpack_sv(cage, sv); return 1;");
    let _ = writeln!(out, "            }} else if (kd == PIC_PROTO_INLINE && (ke >> 8) == vm->proto_epoch) {{");
    let _ = writeln!(out, "                uint32_t sv; memcpy(&sv, cage + pic->entries[k].aux_u32 + 16 + (size_t)pic->entries[k].slot * 4u, 4); *out_val = unpack_sv(cage, sv); return 1;");
    let _ = writeln!(out, "            }} else if (kd == PIC_PROTO_OVERFLOW && (ke >> 8) == vm->proto_epoch) {{");
    let _ = writeln!(out, "                uint32_t ov, sv; memcpy(&ov, cage + pic->entries[k].aux_u32 + 8, 4); memcpy(&sv, cage + ov + 16 + (size_t)pic->entries[k].slot * 4u, 4); *out_val = unpack_sv(cage, sv); return 1;");
    let _ = writeln!(out, "            }} else if (kd == PIC_ABSENT && (ke >> 8) == vm->proto_epoch) {{");
    let _ = writeln!(out, "                *out_val = ETAG_UNDEFINED; return 1;");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "            break;");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return 0;");
    let _ = writeln!(out, "}}");

    let _ = writeln!(
        out,
        "static __attribute__((noinline, cold, unused)) int {prefix}_cold_pic_put_poly(VmState *vm, uint8_t *cage, uint32_t off, uint32_t sh, uint32_t ic, const Pic4 *pic, uint64_t val) {{"
    );
    let _ = writeln!(out, "    for (int k = 1; k < 4; k++) {{");
    let _ = writeln!(out, "        if (pic->entries[k].shape_id == sh) {{");
    let _ = writeln!(out, "            uint32_t kd = pic->entries[k].kind_epoch & 0xffu, sl = pic->entries[k].slot;");
    let _ = writeln!(out, "            if (kd == PIC_OWN_INLINE && __builtin_expect(sl < ic, 1)) {{");
    let _ = writeln!(out, "                uint32_t sv; if (!try_pack_sv_fast(vm, cage, val, &sv)) return 0;");
    let _ = writeln!(out, "                memcpy(cage + off + 16 + (size_t)sl * 4u, &sv, 4); check_write_barrier(vm, cage, off, sv); return 1;");
    let _ = writeln!(out, "            }} else if (kd == PIC_ADD_INLINE && __builtin_expect(sl < ic, 1)) {{");
    let _ = writeln!(out, "                uint32_t nsh = pic->entries[k].aux_u32, sv; if (!try_pack_sv_fast(vm, cage, val, &sv)) return 0;");
    let _ = writeln!(out, "                uint8_t *o2 = cage + off; memcpy(o2 + 16 + (size_t)sl * 4u, &sv, 4); memcpy(o2 + 4, &nsh, 4); check_write_barrier(vm, cage, off, sv); return 1;");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "            break;");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return 0;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static __attribute__((unused)) inline int {prefix}_pic_get_synth_cell(const VmState *vm, const uint8_t *cage, const uint8_t *o, uint32_t kind, const Pic4 *pic, uint64_t *out_val) {{"
    );
    let _ = writeln!(out, "    uint32_t synth = 0u;");
    let _ = writeln!(out, "    if (kind == CELL_ARRAY) {{");
    let _ = writeln!(out, "        uint32_t proto, props; memcpy(&proto, o + 8, 4); memcpy(&props, o + 16, 4);");
    let _ = writeln!(out, "        if (props == 0u && proto == vm->array_proto) synth = SYNTH_SHAPE_ARRAY;");
    let _ = writeln!(out, "    }} else if (kind == CELL_MAP) {{");
    let _ = writeln!(out, "        uint32_t proto, props; memcpy(&proto, o + 8, 4); memcpy(&props, o + 16, 4);");
    let _ = writeln!(out, "        if (props == 0u && proto == vm->map_proto) synth = SYNTH_SHAPE_MAP;");
    let _ = writeln!(out, "    }} else if (kind == CELL_SET) {{");
    let _ = writeln!(out, "        uint32_t proto, props; memcpy(&proto, o + 8, 4); memcpy(&props, o + 16, 4);");
    let _ = writeln!(out, "        if (props == 0u && proto == vm->set_proto) synth = SYNTH_SHAPE_SET;");
    let _ = writeln!(out, "    }} else if (kind == CELL_REGEXP) {{");
    let _ = writeln!(out, "        uint32_t proto, props; memcpy(&proto, o + 8, 4); memcpy(&props, o + 24, 4);");
    let _ = writeln!(out, "        if (props == 0u && proto == vm->regexp_proto) synth = SYNTH_SHAPE_REGEXP;");
    let _ = writeln!(out, "    }} else if (kind == CELL_NATIVE_FN || kind == CELL_CLOSURE) {{");
    let _ = writeln!(out, "        uint32_t proto, props; memcpy(&proto, o + 8, 4); memcpy(&props, o + 16, 4);");
    let _ = writeln!(out, "        if (props != 0u) return inline_pic_get_own_props(cage, props, pic, out_val);");
    let _ = writeln!(out, "        if (proto == vm->function_proto) synth = SYNTH_SHAPE_FUNCTION;");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return synth ? inline_pic_get_proto_synth(vm, cage, synth, pic, out_val) : 0;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int {prefix}_compact_get_by_id(const VmState *vm, const uint8_t *cage, uint64_t ov, const Pic4 *pic, uint64_t *out_val) {{"
    );
    let _ = writeln!(out, "    if (__builtin_expect((ov & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
    let _ = writeln!(out, "        const uint8_t *o = cage + (uint32_t)ov; uint64_t hdr; memcpy(&hdr, o, 8);");
    let _ = writeln!(out, "        uint32_t kind = (uint32_t)hdr & 0xffu;");
    let _ = writeln!(out, "        if (__builtin_expect(kind == CELL_OBJECT, 1)) {{");
    let _ = writeln!(out, "            uint32_t sh = (uint32_t)(hdr >> 32), ic = ((uint32_t)hdr) >> 16;");
    let _ = writeln!(out, "            for (int k = 0; k < 4; k++) {{");
    let _ = writeln!(out, "                if (pic->entries[k].shape_id == sh) {{");
    let _ = writeln!(out, "                    uint32_t ke = pic->entries[k].kind_epoch, kd = ke & 0xffu;");
    let _ = writeln!(out, "                    if (kd == PIC_OWN_INLINE && __builtin_expect(pic->entries[k].slot < ic, 1)) {{");
    let _ = writeln!(out, "                        uint32_t sv; memcpy(&sv, o + 16 + (size_t)pic->entries[k].slot * 4u, 4); *out_val = unpack_sv(cage, sv); return 1;");
    let _ = writeln!(out, "                    }} else if (kd == PIC_OWN_OVERFLOW && __builtin_expect(ic == pic->entries[k].aux_u32, 1)) {{");
    let _ = writeln!(out, "                        uint32_t ovf; memcpy(&ovf, o + 8, 4); uint32_t sv; memcpy(&sv, cage + ovf + 16 + (size_t)pic->entries[k].slot * 4u, 4); *out_val = unpack_sv(cage, sv); return 1;");
    let _ = writeln!(out, "                    }} else if (kd == PIC_PROTO_INLINE && (ke >> 8) == vm->proto_epoch) {{");
    let _ = writeln!(out, "                        uint32_t sv; memcpy(&sv, cage + pic->entries[k].aux_u32 + 16 + (size_t)pic->entries[k].slot * 4u, 4); *out_val = unpack_sv(cage, sv); return 1;");
    let _ = writeln!(out, "                    }} else if (kd == PIC_PROTO_OVERFLOW && (ke >> 8) == vm->proto_epoch) {{");
    let _ = writeln!(out, "                        uint32_t ovf, sv; memcpy(&ovf, cage + pic->entries[k].aux_u32 + 8, 4); memcpy(&sv, cage + ovf + 16 + (size_t)pic->entries[k].slot * 4u, 4); *out_val = unpack_sv(cage, sv); return 1;");
    let _ = writeln!(out, "                    }} else if (kd == PIC_ABSENT && (ke >> 8) == vm->proto_epoch) {{");
    let _ = writeln!(out, "                        *out_val = ETAG_UNDEFINED; return 1;");
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                    return 0;");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "            return 0;");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "        return {prefix}_pic_get_synth_cell(vm, cage, o, kind, pic, out_val);");
    let _ = writeln!(out, "    }} else if ((ov & PTAG_MASK) == PTAG_STRING) {{");
    let _ = writeln!(out, "        return inline_pic_get_proto_synth(vm, cage, SYNTH_SHAPE_STRING, pic, out_val);");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return 0;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int {prefix}_compact_put_by_id(VmState *vm, uint8_t *cage, uint64_t ov, uint64_t val, const Pic4 *pic) {{"
    );
    let _ = writeln!(out, "    if (__builtin_expect((ov & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;");
    let _ = writeln!(out, "    uint32_t off = (uint32_t)ov; uint8_t *o = cage + off; uint64_t hdr; memcpy(&hdr, o, 8);");
    let _ = writeln!(out, "    if (__builtin_expect(((uint32_t)hdr & 0xffu) != CELL_OBJECT, 0)) return 0;");
    let _ = writeln!(out, "    uint32_t sh = (uint32_t)(hdr >> 32), ic = ((uint32_t)hdr) >> 16;");
    let _ = writeln!(out, "    for (int k = 0; k < 4; k++) {{");
    let _ = writeln!(out, "        if (pic->entries[k].shape_id == sh) {{");
    let _ = writeln!(out, "            uint32_t kd = pic->entries[k].kind_epoch & 0xffu, sl = pic->entries[k].slot, sv;");
    let _ = writeln!(out, "            if (kd == PIC_OWN_INLINE && __builtin_expect(sl < ic, 1)) {{");
    let _ = writeln!(out, "                if (!try_pack_sv_fast(vm, cage, val, &sv)) return 0;");
    let _ = writeln!(out, "                memcpy(o + 16 + (size_t)sl * 4u, &sv, 4); check_write_barrier(vm, cage, off, sv); return 1;");
    let _ = writeln!(out, "            }} else if (kd == PIC_ADD_INLINE && __builtin_expect(sl < ic, 1)) {{");
    let _ = writeln!(out, "                if (!try_pack_sv_fast(vm, cage, val, &sv)) return 0;");
    let _ = writeln!(out, "                uint32_t nsh = pic->entries[k].aux_u32; memcpy(o + 16 + (size_t)sl * 4u, &sv, 4); memcpy(o + 4, &nsh, 4); check_write_barrier(vm, cage, off, sv); return 1;");
    let _ = writeln!(out, "            }} else if (kd == PIC_OWN_OVERFLOW && __builtin_expect(ic == pic->entries[k].aux_u32, 1)) {{");
    let _ = writeln!(out, "                if (!try_pack_sv_fast(vm, cage, val, &sv)) return 0;");
    let _ = writeln!(out, "                uint32_t ovf; memcpy(&ovf, o + 8, 4); memcpy(cage + ovf + 16 + (size_t)sl * 4u, &sv, 4); check_write_barrier(vm, cage, ovf, sv); return 1;");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "            return 0;");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return 0;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int {prefix}_compact_get_by_val(const VmState *vm, const uint8_t *cage, uint64_t ov, uint64_t kv, uint64_t *out_val) {{"
    );
    let _ = writeln!(out, "    if (__builtin_expect(((ov & PTAG_MASK) == PTAG_OBJECT) & (kv < FIRST_TAG_BITS), 1)) {{");
    let _ = writeln!(out, "        const uint8_t *o = cage + (uint32_t)ov; uint32_t m; memcpy(&m, o, 4); uint32_t k = m & 0xffu;");
    let _ = writeln!(out, "        double kd = u64_to_f64(kv);");
    let _ = writeln!(out, "        if (kd >= 0.0 && kd <= 2147483647.0) {{");
    let _ = writeln!(out, "            int32_t si = (int32_t)kd;");
    let _ = writeln!(out, "            if ((double)si == kd) {{");
    let _ = writeln!(out, "                uint32_t idx = (uint32_t)si, len; memcpy(&len, o + 4, 4);");
    let _ = writeln!(out, "                if (k == CELL_ARRAY && idx < len) {{");
    let _ = writeln!(out, "                    uint32_t st; memcpy(&st, o + 12, 4); uint16_t ek = (uint16_t)(m >> 16);");
    let _ = writeln!(out, "                    if (ek == 0u) {{ uint32_t dl; memcpy(&dl, cage + st + 8, 4); if (idx < dl) {{ double dv; memcpy(&dv, cage + st + 16 + (size_t)idx * 8u, 8); *out_val = f64_to_u64(dv); return 1; }} }}");
    let _ = writeln!(out, "                    else {{ uint32_t sl; memcpy(&sl, cage + st + 8, 4); if (idx < sl) {{ uint32_t sv; memcpy(&sv, cage + st + 16 + (size_t)idx * 4u, 4); if (sv != SV_EMPTY) {{ *out_val = unpack_sv(cage, sv); return 1; }} }} }}");
    let _ = writeln!(out, "                }} else if (k == CELL_TYPED_ARRAY && idx < len) {{");
    let _ = writeln!(out, "                    uint16_t tk = (uint16_t)(m >> 16); const uint8_t *dp; memcpy(&dp, o + 24, sizeof(dp));");
    let _ = writeln!(out, "                    if (tk == 0u) {{ *out_val = f64_to_u64((double)dp[idx]); return 1; }}");
    let _ = writeln!(out, "                    else if (tk == 5u) {{ int32_t iv; memcpy(&iv, dp + (size_t)idx * 4u, 4); *out_val = f64_to_u64((double)iv); return 1; }}");
    let _ = writeln!(out, "                    else if (tk == 8u) {{ double dv; memcpy(&dv, dp + (size_t)idx * 8u, 8); *out_val = f64_to_u64(dv); return 1; }}");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }} else if (((ov & PTAG_MASK) == PTAG_OBJECT) & ((kv & PTAG_MASK) == PTAG_STRING)) {{");
    let _ = writeln!(out, "        const uint8_t *o = cage + (uint32_t)ov; uint32_t m; memcpy(&m, o, 4);");
    let _ = writeln!(out, "        if ((m & 0xffu) == CELL_OBJECT) {{");
    let _ = writeln!(out, "            uint32_t sh; memcpy(&sh, o + 4, 4); uint32_t kp = (uint32_t)kv;");
    let _ = writeln!(out, "            const ByValEntry *be = &vm->by_val_get[((sh * 2654435761u) ^ (kp * 40503u)) & 63u];");
    let _ = writeln!(out, "            if (be->shape_id == sh && be->key_str == kp) {{");
    let _ = writeln!(out, "                uint32_t sl = be->slot_kind & 0x00ffffffu;");
    let _ = writeln!(out, "                if (sl < (m >> 16)) {{ uint32_t sv; memcpy(&sv, o + 16 + (size_t)sl * 4u, 4); *out_val = unpack_sv(cage, sv); return 1; }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return 0;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int {prefix}_compact_put_by_val(VmState *vm, uint8_t *cage, uint64_t ov, uint64_t kv, uint64_t vv) {{"
    );
    let _ = writeln!(out, "    if (__builtin_expect(((ov & PTAG_MASK) == PTAG_OBJECT) & (kv < FIRST_TAG_BITS), 1)) {{");
    let _ = writeln!(out, "        uint8_t *o = cage + (uint32_t)ov; uint32_t m; memcpy(&m, o, 4); uint32_t k = m & 0xffu;");
    let _ = writeln!(out, "        double kd = u64_to_f64(kv);");
    let _ = writeln!(out, "        if (kd >= 0.0 && kd <= 2147483647.0) {{");
    let _ = writeln!(out, "            int32_t si = (int32_t)kd;");
    let _ = writeln!(out, "            if ((double)si == kd) {{");
    let _ = writeln!(out, "                uint32_t idx = (uint32_t)si, len; memcpy(&len, o + 4, 4);");
    let _ = writeln!(out, "                if (k == CELL_ARRAY && idx < len && (m & FLAG_FROZEN) == 0u) {{");
    let _ = writeln!(out, "                    uint32_t po; memcpy(&po, o + 16, 4);");
    let _ = writeln!(out, "                    if (po == 0u) {{");
    let _ = writeln!(out, "                        uint32_t st; memcpy(&st, o + 12, 4); uint16_t ek = (uint16_t)(m >> 16);");
    let _ = writeln!(out, "                        if (ek == 0u && vv < FIRST_TAG_BITS) {{ uint32_t dl; memcpy(&dl, cage + st + 8, 4); if (idx < dl) {{ double dv = u64_to_f64(vv); memcpy(cage + st + 16 + (size_t)idx * 8u, &dv, 8); return 1; }} }}");
    let _ = writeln!(out, "                        else if (ek != 0u) {{ uint8_t *sva = cage + st; uint32_t sc, sl, sv; memcpy(&sc, sva + 4, 4); memcpy(&sl, sva + 8, 4); if (idx < sc && try_pack_sv_fast(vm, cage, vv, &sv)) {{ memcpy(sva + 16 + (size_t)idx * 4u, &sv, 4); if (idx >= sl) {{ uint32_t nl = idx + 1u; memcpy(sva + 8, &nl, 4); }} check_write_barrier(vm, cage, st, sv); return 1; }} }}");
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                }} else if (k == CELL_TYPED_ARRAY && idx < len && (m >> 16) == 0u && vv < FIRST_TAG_BITS) {{");
    let _ = writeln!(out, "                    uint8_t *dp; memcpy(&dp, o + 24, sizeof(dp)); dp[idx] = (uint8_t)js_to_i32(u64_to_f64(vv)); return 1;");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }} else if (((ov & PTAG_MASK) == PTAG_OBJECT) & ((kv & PTAG_MASK) == PTAG_STRING)) {{");
    let _ = writeln!(out, "        uint32_t off = (uint32_t)ov; uint8_t *o = cage + off; uint32_t m; memcpy(&m, o, 4);");
    let _ = writeln!(out, "        if ((m & 0xffu) == CELL_OBJECT) {{");
    let _ = writeln!(out, "            uint32_t sh; memcpy(&sh, o + 4, 4); uint32_t kp = (uint32_t)kv;");
    let _ = writeln!(out, "            const ByValEntry *be = &vm->by_val_put[((sh * 2654435761u) ^ (kp * 40503u)) & 63u];");
    let _ = writeln!(out, "            if (be->shape_id == sh && be->key_str == kp) {{");
    let _ = writeln!(out, "                uint32_t sk = be->slot_kind, sl = sk & 0x00ffffffu, sv;");
    let _ = writeln!(out, "                if (sl < (m >> 16) && try_pack_sv_fast(vm, cage, vv, &sv)) {{");
    let _ = writeln!(out, "                    memcpy(o + 16 + (size_t)sl * 4u, &sv, 4); if ((sk >> 24) == PIC_ADD_INLINE) memcpy(o + 4, &be->new_shape_id, 4);");
    let _ = writeln!(out, "                    check_write_barrier(vm, cage, off, sv); return 1;");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return 0;");
    let _ = writeln!(out, "}}\n");

    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int32_t {prefix}_compact_call(VmState *vm, CallFrame *fp, FuncExecMeta *fm, uint32_t pc, uint32_t post_pc, uint64_t cv, uint64_t tv, const uint64_t *args, uint32_t argc, uint8_t dst, uint64_t *out_ret) {{"
    );
    let _ = writeln!(out, "    uint8_t *cage = vm->cage_base;");
    let _ = writeln!(out, "    if (__builtin_expect((cv & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
    let _ = writeln!(out, "        uint8_t *cl = cage + (uint32_t)cv; uint64_t cw0; memcpy(&cw0, cl, 8);");
    let _ = writeln!(out, "        uint32_t kind = (uint32_t)cw0 & 0xffu;");
    let _ = writeln!(out, "        if (__builtin_expect(kind == CELL_CLOSURE, 1)) {{");
    let _ = writeln!(out, "            uint32_t cl_mod; memcpy(&cl_mod, cl + 20, 4);");
    let _ = writeln!(out, "            if (__builtin_expect(cl_mod == vm->cur_module_id, 1)) {{");
    let _ = writeln!(out, "                uint32_t cfid = (uint32_t)(cw0 >> 32);");
    let _ = writeln!(out, "                FuncExecMeta *cfm = &vm->funcs[cfid];");
    let _ = writeln!(out, "                if (__builtin_expect((cfm->flags & FUNC_FLAG_CLASS_CTOR) == 0u, 1)) {{");
    let _ = writeln!(out, "                    if (__builtin_expect(cfm->code == NULL, 0)) {{");
    let _ = writeln!(out, "                        vm->fp = fp; vm->cur_ip = fm->code + pc;");
    let _ = writeln!(out, "                        if (!ibex_slow_verify_fn(vm, cfid)) return vm->status;");
    let _ = writeln!(out, "                        cfm = &vm->funcs[cfid];");
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                    CallFrame *nxt = fp + 1; uint64_t *nr = fp->regs + fp->num_regs; uint16_t nregs = cfm->num_regs;");
    let _ = writeln!(out, "                    uint16_t fregs = argc > (uint32_t)nregs ? (uint16_t)argc : nregs;");
    let _ = writeln!(out, "                    if (__builtin_expect(nxt >= vm->frames_end || (size_t)(vm->reg_stack_end - nr) < (size_t)fregs || vm->aot_depth >= IBEX_AOT_MAX_DEPTH, 0)) {{");
    let _ = writeln!(out, "                        (void)ibex_slow_stack_overflow(vm); return DISPATCH_THROW;");
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                    for (uint32_t i = 0; i < argc; i++) nr[i] = args[i];");
    let _ = writeln!(out, "                    for (uint32_t i = argc; i < nregs; i++) nr[i] = ETAG_UNDEFINED;");
    let _ = writeln!(out, "                    nxt->saved_ip = fm->code + post_pc; nxt->saved_regs = fp->regs; nxt->saved_ics = fm->ics;");
    let _ = writeln!(out, "                    nxt->regs = nr; nxt->closure = cv; nxt->this_val = tv;");
    let _ = writeln!(out, "                    uint64_t fmeta = (uint64_t)cfid | ((uint64_t)fregs << 32) | ((uint64_t)dst << 48);");
    let _ = writeln!(out, "                    memcpy(&nxt->fn_id, &fmeta, 8); nxt->argc = argc; nxt->pad = 0u;");
    let _ = writeln!(out, "                    uint32_t budget = vm->fuel_budget_left;");
    let _ = writeln!(out, "                    if (__builtin_expect(--budget == 0u, 0)) {{");
    let _ = writeln!(out, "                        vm->fp = nxt; vm->cur_ip = cfm->code;");
    let _ = writeln!(out, "                        budget = ibex_slow_budget(vm);");
    let _ = writeln!(out, "                        if (__builtin_expect(budget == 0u, 0)) {{");
    let _ = writeln!(out, "                            vm->paused_regs = nr; vm->paused_ics = cfm->ics; vm->fuel_budget_left = 0u; return DISPATCH_BUDGET;");
    let _ = writeln!(out, "                        }}");
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                    vm->fp = nxt; vm->fuel_budget_left = budget;");
    let _ = writeln!(out, "                    int32_t cst;");
    let _ = writeln!(out, "                    if (__builtin_expect(cfm->aot_fn != NULL, 1)) {{ vm->aot_depth++; cst = cfm->aot_fn(vm, nxt, out_ret); vm->aot_depth--; }}");
    let _ = writeln!(out, "                    else {{ cst = ibex_aot_dispatch_interpreted(vm, nxt, cfid, out_ret); }}");
    let _ = writeln!(out, "                    if (__builtin_expect(cst != DISPATCH_BUDGET, 1)) vm->fp = fp;");
    let _ = writeln!(out, "                    return cst;");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }} else if (kind == CELL_NATIVE_FN && argc <= 2u) {{");
    let _ = writeln!(out, "            if (ibex_try_call_native_fast(vm, cage, (uint32_t)(cw0 >> 32), tv, args, argc, out_ret)) return DISPATCH_OK;");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    *out_ret = ibex_slow_call_native(vm, cv, tv, args, argc);");
    let _ = writeln!(out, "    return vm->status;");
    let _ = writeln!(out, "}}\n");
}

/// Analyze `fa` for intra-basic-block Same-Object `GetById` Shape CSE opportunities.
pub(crate) fn plan_get_by_id_cse(fa: &FuncAnalysis, compact_ics: bool) -> GetByIdCsePlan {
    let n = fa.insts.len();
    if compact_ics || n == 0 {
        return GetByIdCsePlan::empty(n);
    }

    // Track candidate groups: (producer_idx, last_consumer_idx, consumer_indices).
    struct Candidate {
        prod_idx: usize,
        consumers: Vec<usize>,
    }

    let mut candidates: Vec<Candidate> = Vec::new();
    // Active object register -> index into `candidates`.
    let mut active: BTreeMap<u8, usize> = BTreeMap::new();

    for (idx, inst) in fa.insts.iter().enumerate() {
        if fa.label_pcs.contains(&inst.pc) {
            active.clear();
        }
        match inst.op {
            DecodedOp::GetById { dst, obj, .. } => {
                if let Some(&cand_idx) = active.get(&obj) {
                    candidates[cand_idx].consumers.push(idx);
                } else if dst != obj {
                    let cand_idx = candidates.len();
                    candidates.push(Candidate {
                        prod_idx: idx,
                        consumers: Vec::new(),
                    });
                    active.insert(obj, cand_idx);
                }
                // Writing `dst` overwrites that register; if `dst == obj`, `obj` is no longer cached.
                active.remove(&dst);
            }
            // Any control-flow terminator, call, construct, or heap/shape/cell mutation clears all CSE state.
            DecodedOp::Call { .. }
            | DecodedOp::Call0 { .. }
            | DecodedOp::Call1 { .. }
            | DecodedOp::Call2 { .. }
            | DecodedOp::Call3 { .. }
            | DecodedOp::CallProp0 { .. }
            | DecodedOp::Construct { .. }
            | DecodedOp::CallBuiltin { .. }
            | DecodedOp::PutById { .. }
            | DecodedOp::PutGlobalById { .. }
            | DecodedOp::PutByVal { .. }
            | DecodedOp::PutOwnBySlot { .. }
            | DecodedOp::DeleteById { .. }
            | DecodedOp::DeleteByVal { .. }
            | DecodedOp::StoreCell { .. }
            | DecodedOp::SetClosureUpval { .. }
            | DecodedOp::ArrayPush { .. }
            | DecodedOp::Jmp { .. }
            | DecodedOp::Jmp32 { .. }
            | DecodedOp::Ret(_)
            | DecodedOp::RetUndef
            | DecodedOp::Throw(_)
            | DecodedOp::IncAndJLessN { .. } => {
                active.clear();
            }
            _ => {
                let (_, defs) = op_use_def(inst.op, fa.meta.num_regs);
                for r in defs.iter() {
                    active.remove(&r);
                }
            }
        }
    }

    // Compact only candidates that actually have at least one consumer into slots `0..MAX_CSE_SLOTS`.
    let mut roles = vec![None; n];
    let mut active_slots_at = vec![0u16; n];
    let mut num_slots = 0usize;

    for cand in candidates {
        if cand.consumers.is_empty() || num_slots >= MAX_CSE_SLOTS {
            continue;
        }
        let slot = num_slots as u8;
        let bit = 1u16 << slot;
        num_slots += 1;

        roles[cand.prod_idx] = Some(CseRole::Producer(slot));
        let last_use = *cand.consumers.last().unwrap();
        for &c_idx in &cand.consumers {
            roles[c_idx] = Some(CseRole::Consumer(slot));
        }
        // Any slow path strictly after `prod_idx` and up to `last_use` (inclusive, except
        // the last consumer itself does not need to invalidate itself for a later user)
        // must reset `_cse_sh_{slot} = 0u` so getters / valueOf / moving GC stay 100% sound.
        for mask in active_slots_at.iter_mut().take(last_use).skip(cand.prod_idx + 1) {
            *mask |= bit;
        }
    }

    GetByIdCsePlan {
        num_slots,
        roles,
        active_slots_at,
    }
}

/// Emit the 4-entry `PIC_OWN_INLINE` fast probe + outlined cold secondary PIC helper.
/// Expects `_o`, `_sh`, `_ic`, `_pic`, `_hit` to be in scope.
fn emit_pic_get_probe(out: &mut String, prefix: &str, dst: u8) {
    let _ = writeln!(out, "              if (__builtin_expect(_pic->entries[0].shape_id == _sh && (_pic->entries[0].kind_epoch & 0xffu) == PIC_OWN_INLINE && _pic->entries[0].slot < _ic, 1)) {{");
    let _ = writeln!(out, "                  uint32_t _sv; memcpy(&_sv, _o + 16 + (size_t)_pic->entries[0].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
    let _ = writeln!(out, "              }} else if (_pic->entries[1].shape_id == _sh && (_pic->entries[1].kind_epoch & 0xffu) == PIC_OWN_INLINE && _pic->entries[1].slot < _ic) {{");
    let _ = writeln!(out, "                  uint32_t _sv; memcpy(&_sv, _o + 16 + (size_t)_pic->entries[1].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
    let _ = writeln!(out, "              }} else if (_pic->entries[2].shape_id == _sh && (_pic->entries[2].kind_epoch & 0xffu) == PIC_OWN_INLINE && _pic->entries[2].slot < _ic) {{");
    let _ = writeln!(out, "                  uint32_t _sv; memcpy(&_sv, _o + 16 + (size_t)_pic->entries[2].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
    let _ = writeln!(out, "              }} else if (_pic->entries[3].shape_id == _sh && (_pic->entries[3].kind_epoch & 0xffu) == PIC_OWN_INLINE && _pic->entries[3].slot < _ic) {{");
    let _ = writeln!(out, "                  uint32_t _sv; memcpy(&_sv, _o + 16 + (size_t)_pic->entries[3].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
    let _ = writeln!(out, "              }} else {{");
    let _ = writeln!(out, "                  uint64_t _ev = ETAG_UNDEFINED;");
    let _ = writeln!(out, "                  if ({prefix}_cold_pic_get_extra(vm, cage, _o, _sh, _ic, _pic, &_ev)) {{ r{dst} = _ev; _hit = 1; }}");
    let _ = writeln!(out, "              }}");
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_get_by_id(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    dst: u8,
    obj: u8,
    atom: u16,
    ic: u8,
    live_after: RegSet,
) {
    if ctx.compact_ics {
        let prefix = ctx.prefix;
        let _ = writeln!(out, "    {{ uint64_t _cr = ETAG_UNDEFINED; if (__builtin_expect(!{prefix}_compact_get_by_id(vm, cage, r{obj}, &ics[{ic}u], &_cr), 0)) {{ ");
        ctx.spill(out, live_after, pc);
        let _ = write!(out, " _cr = ibex_slow_get_by_id(vm, r{obj}, {atom}u, &ics[{ic}u]); ");
        ctx.check_slow(out, inst_idx, pc, live_after);
        let _ = writeln!(out, " }} r{dst} = _cr; }}");
        return;
    }

    let role = ctx.cse.roles[inst_idx];
    let _ = writeln!(out, "    {{ int _hit = 0;");
    match role {
        Some(CseRole::Producer(slot)) => {
            let prefix = ctx.prefix;
            let _ = writeln!(out, "      _cse_hdr_{slot} = 0u;");
            let _ = writeln!(out, "      if (__builtin_expect((r{obj} & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
            let _ = writeln!(out, "          uint8_t *_o = cage + (uint32_t)r{obj}; uint64_t _hdr; memcpy(&_hdr, _o, 8);");
            let _ = writeln!(out, "          uint32_t _kind = (uint32_t)_hdr & 0xffu;");
            let _ = writeln!(out, "          if (__builtin_expect(_kind == CELL_OBJECT, 1)) {{");
            let _ = writeln!(out, "              uint32_t _sh = (uint32_t)(_hdr >> 32), _ic = ((uint32_t)_hdr) >> 16;");
            let _ = writeln!(out, "              Pic4 *_pic = &ics[{ic}u];");
            emit_pic_get_probe(out, prefix, dst);
            let _ = writeln!(out, "              if (__builtin_expect(_hit, 1)) {{ _cse_o_{slot} = _o; _cse_hdr_{slot} = _hdr; }}");
            let _ = writeln!(out, "          }} else {{");
            let _ = writeln!(out, "              uint64_t _sv_out = ETAG_UNDEFINED;");
            let _ = writeln!(out, "              if ({prefix}_pic_get_synth_cell(vm, cage, _o, _kind, &ics[{ic}u], &_sv_out)) {{ r{dst} = _sv_out; _hit = 1; }}");
            let _ = writeln!(out, "          }}");
            let _ = writeln!(out, "      }} else if ((r{obj} & PTAG_MASK) == PTAG_STRING) {{");
            let _ = writeln!(out, "          uint64_t _sv_out = ETAG_UNDEFINED;");
            let _ = writeln!(out, "          if (inline_pic_get_proto_synth(vm, cage, SYNTH_SHAPE_STRING, &ics[{ic}u], &_sv_out)) {{ r{dst} = _sv_out; _hit = 1; }}");
            let _ = writeln!(out, "      }}");
        }
        Some(CseRole::Consumer(slot)) => {
            let _ = writeln!(out, "      if (__builtin_expect(_cse_hdr_{slot} != 0u, 1)) {{");
            let _ = writeln!(out, "          uint8_t *_o = _cse_o_{slot}; uint32_t _sh = (uint32_t)(_cse_hdr_{slot} >> 32), _ic = ((uint32_t)_cse_hdr_{slot}) >> 16;");
            let _ = writeln!(out, "          Pic4 *_pic = &ics[{ic}u];");
            emit_pic_get_probe(out, ctx.prefix, dst);
            let _ = writeln!(out, "      }}");
        }
        None => {
            let prefix = ctx.prefix;
            let _ = writeln!(out, "      if (__builtin_expect((r{obj} & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
            let _ = writeln!(out, "          uint8_t *_o = cage + (uint32_t)r{obj}; uint64_t _hdr; memcpy(&_hdr, _o, 8);");
            let _ = writeln!(out, "          uint32_t _kind = (uint32_t)_hdr & 0xffu;");
            let _ = writeln!(out, "          if (__builtin_expect(_kind == CELL_OBJECT, 1)) {{");
            let _ = writeln!(out, "              uint32_t _sh = (uint32_t)(_hdr >> 32), _ic = ((uint32_t)_hdr) >> 16;");
            let _ = writeln!(out, "              Pic4 *_pic = &ics[{ic}u];");
            emit_pic_get_probe(out, prefix, dst);
            let _ = writeln!(out, "          }} else {{");
            let _ = writeln!(out, "              uint64_t _sv_out = ETAG_UNDEFINED;");
            let _ = writeln!(out, "              if ({prefix}_pic_get_synth_cell(vm, cage, _o, _kind, &ics[{ic}u], &_sv_out)) {{ r{dst} = _sv_out; _hit = 1; }}");
            let _ = writeln!(out, "          }}");
            let _ = writeln!(out, "      }} else if ((r{obj} & PTAG_MASK) == PTAG_STRING) {{");
            let _ = writeln!(out, "          uint64_t _sv_out = ETAG_UNDEFINED;");
            let _ = writeln!(out, "          if (inline_pic_get_proto_synth(vm, cage, SYNTH_SHAPE_STRING, &ics[{ic}u], &_sv_out)) {{ r{dst} = _sv_out; _hit = 1; }}");
            let _ = writeln!(out, "      }}");
        }
    }
    let _ = write!(out, "      if (__builtin_expect(!_hit, 0)) {{ ");
    ctx.spill(out, live_after, pc);
    let _ = write!(out, " uint64_t _r = ibex_slow_get_by_id(vm, r{obj}, {atom}u, &ics[{ic}u]); ");
    ctx.check_slow(out, inst_idx, pc, live_after);
    let _ = writeln!(out, " r{dst} = _r; }} }}");
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_put_by_id(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    obj: u8,
    val: u8,
    atom: u16,
    ic: u8,
    live_after: RegSet,
) {
    if ctx.compact_ics {
        let prefix = ctx.prefix;
        let _ = write!(out, "    {{ if (__builtin_expect(!{prefix}_compact_put_by_id(vm, cage, r{obj}, r{val}, &ics[{ic}u]), 0)) {{ ");
        ctx.spill(out, live_after, pc);
        let _ = write!(out, " (void)ibex_slow_put_by_id(vm, r{obj}, r{val}, {atom}u, &ics[{ic}u]); ");
        ctx.check_slow(out, inst_idx, pc, live_after);
        let _ = writeln!(out, " }} }}");
        return;
    }
    let prefix = ctx.prefix;
    let _ = writeln!(out, "    {{ int _hit = 0;");
    let _ = writeln!(out, "      if (__builtin_expect((r{obj} & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
    let _ = writeln!(out, "          uint32_t _off = (uint32_t)r{obj}; uint8_t *_o = cage + _off; uint32_t _m; memcpy(&_m, _o, 4);");
    let _ = writeln!(out, "          if (__builtin_expect((_m & 0xffu) == CELL_OBJECT, 1)) {{");
    let _ = writeln!(out, "              uint32_t _sh; memcpy(&_sh, _o + 4, 4); uint32_t _ic = _m >> 16;");
    let _ = writeln!(out, "              Pic4 *_pic = &ics[{ic}u];");
    let _ = writeln!(out, "              if (__builtin_expect(_pic->entries[0].shape_id == _sh, 1)) {{");
    let _ = writeln!(out, "                  uint32_t _kd = _pic->entries[0].kind_epoch & 0xffu, _sl = _pic->entries[0].slot;");
    let _ = writeln!(out, "                  if (__builtin_expect(_kd == PIC_OWN_INLINE && _sl < _ic, 1)) {{");
    let _ = writeln!(out, "                      uint32_t _sv;");
    let _ = writeln!(out, "                      if (__builtin_expect(try_pack_sv_fast(vm, cage, r{val}, &_sv), 1)) {{");
    let _ = writeln!(out, "                          memcpy(_o + 16 + (size_t)_sl * 4u, &_sv, 4); check_write_barrier(vm, cage, _off, _sv); _hit = 1;");
    let _ = writeln!(out, "                      }}");
    let _ = writeln!(out, "                  }} else if (_kd == PIC_ADD_INLINE && _sl < _ic) {{");
    let _ = writeln!(out, "                      uint32_t _nsh = _pic->entries[0].aux_u32, _sv;");
    let _ = writeln!(out, "                      if (__builtin_expect(try_pack_sv_fast(vm, cage, r{val}, &_sv), 1)) {{");
    let _ = writeln!(out, "                          memcpy(_o + 16 + (size_t)_sl * 4u, &_sv, 4); memcpy(_o + 4, &_nsh, 4); check_write_barrier(vm, cage, _off, _sv); _hit = 1;");
    let _ = writeln!(out, "                      }}");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "              }} else {{");
    let _ = writeln!(out, "                  _hit = {prefix}_cold_pic_put_poly(vm, cage, _off, _sh, _ic, _pic, r{val});");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }}");
    let _ = write!(out, "      if (__builtin_expect(!_hit, 0)) {{ ");
    ctx.spill(out, live_after, pc);
    let _ = write!(out, " (void)ibex_slow_put_by_id(vm, r{obj}, r{val}, {atom}u, &ics[{ic}u]); ");
    ctx.check_slow(out, inst_idx, pc, live_after);
    let _ = writeln!(out, " }} }}");
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_get_global_by_id(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    dst: u8,
    atom: u16,
    ic: u8,
    live_after: RegSet,
) {
    if ctx.compact_ics {
        let prefix = ctx.prefix;
        let _ = write!(out, "    {{ uint64_t _cr = ETAG_UNDEFINED; if (__builtin_expect(!{prefix}_compact_get_by_id(vm, cage, PTAG_OBJECT | (uint64_t)vm->global_obj, &ics[{ic}u], &_cr), 0)) {{ ");
        ctx.spill(out, live_after, pc);
        let _ = write!(out, " _cr = ibex_slow_get_global_by_id(vm, PTAG_OBJECT | (uint64_t)vm->global_obj, {atom}u, &ics[{ic}u]); ");
        ctx.check_slow(out, inst_idx, pc, live_after);
        let _ = writeln!(out, " }} r{dst} = _cr; }}");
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
    let _ = write!(out, " _pic->entries[0].shape_id = 0u; uint64_t _r = ibex_slow_get_global_by_id(vm, PTAG_OBJECT | (uint64_t)vm->global_obj, {atom}u, _pic); ");
    ctx.check_slow(out, inst_idx, pc, live_after);
    let _ = writeln!(out, " r{dst} = _r; }} }}");
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_put_global_by_id(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    val: u8,
    atom: u16,
    ic: u8,
    live_after: RegSet,
) {
    if ctx.compact_ics {
        let prefix = ctx.prefix;
        let _ = write!(out, "    {{ if (__builtin_expect(!{prefix}_compact_put_by_id(vm, cage, PTAG_OBJECT | (uint64_t)vm->global_obj, r{val}, &ics[{ic}u]), 0)) {{ ");
        ctx.spill(out, live_after, pc);
        let _ = write!(out, " (void)ibex_slow_put_by_id(vm, PTAG_OBJECT | (uint64_t)vm->global_obj, r{val}, {atom}u, &ics[{ic}u]); ");
        ctx.check_slow(out, inst_idx, pc, live_after);
        let _ = writeln!(out, " }} }}");
        return;
    }
    let _ = writeln!(out, "    {{ int _hit = 0; uint32_t _go = vm->global_obj; uint8_t *_g = cage + _go;");
    let _ = writeln!(out, "      uint32_t _sh; memcpy(&_sh, _g + 4, 4); Pic4 *_pic = &ics[{ic}u];");
    let _ = writeln!(out, "      if (__builtin_expect(_pic->entries[0].shape_id == _sh, 1)) {{");
    let _ = writeln!(out, "          uint32_t _kd = _pic->entries[0].kind_epoch & 0xffu, _sl = _pic->entries[0].slot, _sv;");
    let _ = writeln!(out, "          if (__builtin_expect(_kd == PIC_OWN_INLINE, 1)) {{");
    let _ = writeln!(out, "              if (__builtin_expect(try_pack_sv_fast(vm, cage, r{val}, &_sv), 1)) {{ memcpy(_g + 16 + (size_t)_sl * 4u, &_sv, 4); check_write_barrier(vm, cage, _go, _sv); _hit = 1; }}");
    let _ = writeln!(out, "          }} else if (_kd == PIC_OWN_OVERFLOW) {{");
    let _ = writeln!(out, "              if (__builtin_expect(try_pack_sv_fast(vm, cage, r{val}, &_sv), 1)) {{ uint32_t _ov; memcpy(&_ov, _g + 8, 4); memcpy(cage + _ov + 16 + (size_t)_sl * 4u, &_sv, 4); check_write_barrier(vm, cage, _ov, _sv); _hit = 1; }}");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }}");
    let _ = write!(out, "      if (__builtin_expect(!_hit, 0)) {{ ");
    ctx.spill(out, live_after, pc);
    let _ = write!(out, " _pic->entries[0].shape_id = 0u; (void)ibex_slow_put_by_id(vm, PTAG_OBJECT | (uint64_t)vm->global_obj, r{val}, {atom}u, _pic); ");
    ctx.check_slow(out, inst_idx, pc, live_after);
    let _ = writeln!(out, " }} }}");
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_get_by_val(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    dst: u8,
    obj: u8,
    key: u8,
    live_after: RegSet,
) {
    if ctx.compact_ics {
        let prefix = ctx.prefix;
        let _ = write!(out, "    {{ uint64_t _cr = ETAG_UNDEFINED; if (__builtin_expect(!{prefix}_compact_get_by_val(vm, cage, r{obj}, r{key}, &_cr), 0)) {{ ");
        ctx.spill(out, live_after, pc);
        let _ = write!(out, " _cr = ibex_slow_get_by_val(vm, r{obj}, r{key}); ");
        ctx.check_slow(out, inst_idx, pc, live_after);
        let _ = writeln!(out, " }} r{dst} = _cr; }}");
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
    let _ = writeln!(out, "                      else {{ uint32_t _sl; memcpy(&_sl, cage + _st + 8, 4); if (__builtin_expect(_idx < _sl, 1)) {{ uint32_t _sv; memcpy(&_sv, cage + _st + 16 + (size_t)_idx * 4u, 4); if (__builtin_expect(_sv != SV_EMPTY, 1)) {{ r{dst} = unpack_sv(cage, _sv); _hit = 1; }} }} }}");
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
    ctx.check_slow(out, inst_idx, pc, live_after);
    let _ = writeln!(out, " r{dst} = _r; }} }}");
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_put_by_val(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    obj: u8,
    key: u8,
    val: u8,
    live_after: RegSet,
) {
    if ctx.compact_ics {
        let prefix = ctx.prefix;
        let _ = write!(out, "    {{ if (__builtin_expect(!{prefix}_compact_put_by_val(vm, cage, r{obj}, r{key}, r{val}), 0)) {{ ");
        ctx.spill(out, live_after, pc);
        let _ = write!(out, " (void)ibex_slow_put_by_val(vm, r{obj}, r{key}, r{val}); ");
        ctx.check_slow(out, inst_idx, pc, live_after);
        let _ = writeln!(out, " }} }}");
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
    let _ = writeln!(out, "                      int32_t _iv = js_to_i32(_dv);");
    let _ = writeln!(out, "                      _dp[_idx] = (uint8_t)_iv; _hit = 1;");
    let _ = writeln!(out, "                  }} else if (_k == CELL_ARRAY && _idx < _len && (_m & FLAG_FROZEN) == 0u) {{");
    let _ = writeln!(out, "                      uint32_t _po; memcpy(&_po, _o + 16, 4);");
    let _ = writeln!(out, "                      if (_po == 0u) {{");
    let _ = writeln!(out, "                          uint32_t _st; memcpy(&_st, _o + 12, 4); uint16_t _ek = (uint16_t)(_m >> 16);");
    let _ = writeln!(out, "                          if (_ek == 0u && r{val} < FIRST_TAG_BITS) {{");
    let _ = writeln!(out, "                              uint32_t _dl; memcpy(&_dl, cage + _st + 8, 4);");
    let _ = writeln!(out, "                              if (_idx < _dl) {{ double _dv = u64_to_f64(r{val}); memcpy(cage + _st + 16 + (size_t)_idx * 8u, &_dv, 8); _hit = 1; }}");
    let _ = writeln!(out, "                          }} else if (_ek != 0u) {{");
    let _ = writeln!(out, "                              uint8_t *_sva = cage + _st; uint32_t _sc, _sl; memcpy(&_sc, _sva + 4, 4); memcpy(&_sl, _sva + 8, 4);");
    let _ = writeln!(out, "                              uint32_t _sv;");
    let _ = writeln!(out, "                              if (_idx < _sc && __builtin_expect(try_pack_sv_fast(vm, cage, r{val}, &_sv), 1)) {{");
    let _ = writeln!(out, "                                  memcpy(_sva + 16 + (size_t)_idx * 4u, &_sv, 4);");
    let _ = writeln!(out, "                                  if (_idx >= _sl) {{ uint32_t _nl = _idx + 1u; memcpy(_sva + 8, &_nl, 4); }}");
    let _ = writeln!(out, "                                  check_write_barrier(vm, cage, _st, _sv); _hit = 1;");
    let _ = writeln!(out, "                              }}");
    let _ = writeln!(out, "                          }}");
    let _ = writeln!(out, "                      }}");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }} else if (((r{obj} & PTAG_MASK) == PTAG_OBJECT) & ((r{key} & PTAG_MASK) == PTAG_STRING)) {{");
    let _ = writeln!(out, "          uint32_t _off = (uint32_t)r{obj}; uint8_t *_o = cage + _off; uint32_t _m; memcpy(&_m, _o, 4);");
    let _ = writeln!(out, "          if (__builtin_expect((_m & 0xffu) == CELL_OBJECT, 1)) {{");
    let _ = writeln!(out, "              uint32_t _sh; memcpy(&_sh, _o + 4, 4); uint32_t _kp = (uint32_t)r{key};");
    let _ = writeln!(out, "              ByValEntry *_be = &vm->by_val_put[((_sh * 2654435761u) ^ (_kp * 40503u)) & 63u];");
    let _ = writeln!(out, "              if (__builtin_expect(_be->shape_id == _sh && _be->key_str == _kp, 1)) {{");
    let _ = writeln!(out, "                  uint32_t _sk = _be->slot_kind, _sl = _sk & 0x00ffffffu, _sv;");
    let _ = writeln!(out, "                  if (__builtin_expect(_sl < (_m >> 16) && try_pack_sv_fast(vm, cage, r{val}, &_sv), 1)) {{");
    let _ = writeln!(out, "                      uint32_t _bk = _sk >> 24, _nsh = _be->new_shape_id;");
    let _ = writeln!(out, "                      memcpy(_o + 16 + (size_t)_sl * 4u, &_sv, 4);");
    let _ = writeln!(out, "                      if (_bk == PIC_ADD_INLINE) memcpy(_o + 4, &_nsh, 4);");
    let _ = writeln!(out, "                      check_write_barrier(vm, cage, _off, _sv); _hit = 1;");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }}");
    let _ = write!(out, "      if (__builtin_expect(!_hit, 0)) {{ ");
    ctx.spill(out, live_after, pc);
    let _ = write!(out, " (void)ibex_slow_put_by_val(vm, r{obj}, r{key}, r{val}); ");
    ctx.check_slow(out, inst_idx, pc, live_after);
    let _ = writeln!(out, " }} }}");
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_array_push(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    arr: u8,
    val: u8,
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
    let _ = writeln!(out, "                  uint8_t *_sva = cage + _st; uint32_t _cap; memcpy(&_cap, _sva + 4, 4); uint32_t _sv;");
    let _ = writeln!(out, "                  if (__builtin_expect(_len < _cap && try_pack_sv_fast(vm, cage, r{val}, &_sv), 1)) {{");
    let _ = writeln!(out, "                      uint32_t _nl = _len + 1u;");
    let _ = writeln!(out, "                      memcpy(_sva + 16 + (size_t)_len * 4u, &_sv, 4); memcpy(_sva + 8, &_nl, 4); memcpy(_ar + 4, &_nl, 4);");
    let _ = writeln!(out, "                      check_write_barrier(vm, cage, _st, _sv); _hit = 1;");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }}");
    let _ = write!(out, "      if (__builtin_expect(!_hit, 0)) {{ ");
    ctx.spill(out, live_after, pc);
    let _ = write!(out, " (void)ibex_slow_array_push(vm, r{arr}, r{val}); ");
    ctx.check_slow(out, inst_idx, pc, live_after);
    let _ = writeln!(out, " }} }}");
}
