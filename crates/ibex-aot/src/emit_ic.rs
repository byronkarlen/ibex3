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
use crate::pgo_feedback::{IcFeedbackKind, PgoFeedback};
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
pub(crate) fn emit_cold_ic_helpers(out: &mut String, prefix: &str, has_dispatch_leaves: bool) {
    let _ = writeln!(
        out,
        "static __attribute__((noinline, cold, unused)) int {prefix}_cold_pic_get_extra(const VmState *vm, const uint8_t *cage, const uint8_t *o, uint32_t sh, uint32_t ic, uint16_t atom_id, const Pic4 *pic, uint64_t *out_val) {{"
    );
    let _ = writeln!(out, "    for (int k = 0; k < 4; k++) {{");
    let _ = writeln!(out, "        if (pic->entries[k].shape_id == sh) {{");
    let _ = writeln!(out, "            uint32_t ke = pic->entries[k].kind_epoch, kd = ke & 0xffu, sl = pic->entries[k].slot;");
    let _ = writeln!(out, "            if (kd == PIC_OWN_INLINE && __builtin_expect(sl < ic, 1)) {{");
    let _ = writeln!(out, "                uint32_t sv; memcpy(&sv, o + 16 + (size_t)sl * 4u, 4); *out_val = unpack_sv(cage, sv); return 1;");
    let _ = writeln!(out, "            }} else if (kd == PIC_OWN_OVERFLOW && __builtin_expect(ic == pic->entries[k].aux_u32, 1)) {{");
    let _ = writeln!(out, "                uint32_t ov; memcpy(&ov, o + 8, 4); uint32_t sv; memcpy(&sv, cage + ov + 16 + (size_t)sl * 4u, 4); *out_val = unpack_sv(cage, sv); return 1;");
    let _ = writeln!(out, "            }} else if (kd == PIC_PROTO_INLINE && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "                uint32_t sv; memcpy(&sv, cage + pic->entries[k].aux_u32 + 16 + (size_t)sl * 4u, 4); *out_val = unpack_sv(cage, sv); return 1;");
    let _ = writeln!(out, "            }} else if (kd == PIC_PROTO_OVERFLOW && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "                uint32_t ov, sv; memcpy(&ov, cage + pic->entries[k].aux_u32 + 8, 4); memcpy(&sv, cage + ov + 16 + (size_t)sl * 4u, 4); *out_val = unpack_sv(cage, sv); return 1;");
    let _ = writeln!(out, "            }} else if (kd == PIC_ABSENT && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "                *out_val = ETAG_UNDEFINED; return 1;");
    let _ = writeln!(out, "            }} else if (kd == PIC_DICT_INLINE && (ke >> 8) == (vm->dict_epoch & 0x00ffffffu) && __builtin_expect(sl < ic, 1)) {{");
    let _ = writeln!(out, "                uint32_t sv; memcpy(&sv, o + 16 + (size_t)sl * 4u, 4); *out_val = unpack_sv(cage, sv); return 1;");
    let _ = writeln!(out, "            }} else if (kd == PIC_DICT_OVERFLOW && (ke >> 8) == (vm->dict_epoch & 0x00ffffffu) && __builtin_expect(ic == pic->entries[k].aux_u32, 1)) {{");
    let _ = writeln!(out, "                uint32_t ov, ovl; memcpy(&ov, o + 8, 4); if (ov != 0u) {{ memcpy(&ovl, cage + ov + 8, 4); if (sl < ovl) {{ uint32_t sv; memcpy(&sv, cage + ov + 16 + (size_t)sl * 4u, 4); *out_val = unpack_sv(cage, sv); return 1; }} }}");
    let _ = writeln!(out, "            }} else if (kd == PIC_DICT_ABSENT && (ke >> 8) == (vm->dict_absent_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "                *out_val = ETAG_UNDEFINED; return 1;");
    let _ = writeln!(out, "            }} else if (kd == PIC_OWN_GETTER || (kd == PIC_PROTO_GETTER && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu))) {{");
    let _ = writeln!(out, "                const uint8_t *h = (kd == PIC_OWN_GETTER) ? o : (cage + pic->entries[k].aux_u32);");
    let _ = writeln!(out, "                uint32_t hm, acc_sv; memcpy(&hm, h, 4); uint32_t hic = hm >> 16;");
    let _ = writeln!(out, "                if (sl < hic) {{ memcpy(&acc_sv, h + 16 + (size_t)sl * 4u, 4); }}");
    let _ = writeln!(out, "                else {{ uint32_t ov; memcpy(&ov, h + 8, 4); if (ov == 0u) return 0; memcpy(&acc_sv, cage + ov + 16 + (size_t)(sl - hic) * 4u, 4); }}");
    let _ = writeln!(out, "                if ((acc_sv & STAG_MASK) == STAG_CELL) {{");
    let _ = writeln!(out, "                    uint32_t gsv; memcpy(&gsv, cage + (acc_sv & ~7u) + 16, 4);");
    let _ = writeln!(out, "                    if (gsv == SV_UNDEFINED) {{ *out_val = ETAG_UNDEFINED; return 1; }}");
    let _ = writeln!(out, "                    if ((gsv & STAG_MASK) == STAG_OBJECT) {{ *out_val = PTAG_OBJECT | (uint64_t)(gsv & ~7u); return 2; }}");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }} else if (kd == PIC_DATAVIEW_BYTE_LEN && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "                if (ic >= 3u) {{ uint32_t sv0, sv2; memcpy(&sv0, o + 16, 4); memcpy(&sv2, o + 24, 4); if ((sv0 & STAG_MASK) == STAG_OBJECT) {{ uint32_t abh; memcpy(&abh, cage + (sv0 & ~7u) + 16, 4); uint8_t *_ep; uint32_t _el; if (ept_resolve(vm, abh, EPT_KIND_BUFFER, &_ep, &_el)) {{ *out_val = unpack_sv(cage, sv2); return 1; }} }} }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "            return 0;");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return ibex_rt_mega_get(vm, cage, o, (ic << 16) | CELL_OBJECT, sh, atom_id, out_val);");
    let _ = writeln!(out, "}}");

    let _ = writeln!(
        out,
        "static __attribute__((noinline, cold, unused)) int {prefix}_cold_pic_put_poly(VmState *vm, uint8_t *cage, uint32_t off, uint32_t sh, uint32_t ic, uint16_t atom_id, const Pic4 *pic, uint64_t val) {{"
    );
    let _ = writeln!(out, "    for (int k = 0; k < 4; k++) {{");
    let _ = writeln!(out, "        if (pic->entries[k].shape_id == sh) {{");
    let _ = writeln!(out, "            uint32_t ke = pic->entries[k].kind_epoch, kd = ke & 0xffu, sl = pic->entries[k].slot, sv;");
    let _ = writeln!(out, "            if (kd == PIC_OWN_INLINE && __builtin_expect(sl < ic, 1)) {{");
    let _ = writeln!(out, "                if (!try_pack_sv_fast(vm, cage, val, &sv)) return 0;");
    let _ = writeln!(out, "                memcpy(cage + off + 16 + (size_t)sl * 4u, &sv, 4); check_write_barrier(vm, cage, off, sv); return 1;");
    let _ = writeln!(out, "            }} else if (kd == PIC_ADD_INLINE && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu) && __builtin_expect(sl < ic, 1)) {{");
    let _ = writeln!(out, "                if (!try_pack_sv_fast(vm, cage, val, &sv)) return 0;");
    let _ = writeln!(out, "                uint32_t nsh = pic->entries[k].aux_u32; uint8_t *o2 = cage + off; memcpy(o2 + 16 + (size_t)sl * 4u, &sv, 4); memcpy(o2 + 4, &nsh, 4); check_write_barrier(vm, cage, off, sv); return 1;");
    let _ = writeln!(out, "            }} else if (kd == PIC_OWN_OVERFLOW && __builtin_expect(ic == pic->entries[k].aux_u32, 1)) {{");
    let _ = writeln!(out, "                uint32_t ovf; memcpy(&ovf, cage + off + 8, 4);");
    let _ = writeln!(out, "                if (ovf != 0u) {{ uint32_t ovc; memcpy(&ovc, cage + ovf + 4, 4); if (sl < ovc && try_pack_sv_fast(vm, cage, val, &sv)) {{ memcpy(cage + ovf + 16 + (size_t)sl * 4u, &sv, 4); check_write_barrier(vm, cage, ovf, sv); return 1; }} }}");
    let _ = writeln!(out, "            }} else if (kd == PIC_ADD_OVERFLOW && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu) && ic == (sl >> 16)) {{");
    let _ = writeln!(out, "                uint32_t ovi = sl & 0xffffu, ovf; memcpy(&ovf, cage + off + 8, 4);");
    let _ = writeln!(out, "                if (ovf != 0u) {{ uint32_t ovc, ovl; memcpy(&ovc, cage + ovf + 4, 4); memcpy(&ovl, cage + ovf + 8, 4); if (ovi < ovc && try_pack_sv_fast(vm, cage, val, &sv)) {{ uint8_t *ovp = cage + ovf; memcpy(ovp + 16 + (size_t)ovi * 4u, &sv, 4); if (ovi >= ovl) {{ uint32_t nl = ovi + 1u; memcpy(ovp + 8, &nl, 4); }} memcpy(cage + off + 4, &pic->entries[k].aux_u32, 4); check_write_barrier(vm, cage, ovf, sv); return 1; }} }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "            return 0;");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return ibex_rt_mega_put(vm, cage, off, (ic << 16) | CELL_OBJECT, sh, atom_id, val);");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static __attribute__((unused)) inline int {prefix}_pic_get_synth_cell(const VmState *vm, const uint8_t *cage, const uint8_t *o, uint64_t ohdr, uint16_t atom_id, const Pic4 *pic, uint64_t *out_val) {{"
    );
    let _ = writeln!(out, "    uint32_t meta = (uint32_t)ohdr, kind = meta & 0xffu, synth = 0u;");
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
    let _ = writeln!(out, "    }} else if (kind == CELL_PROMISE) {{");
    let _ = writeln!(out, "        uint32_t proto, props; memcpy(&proto, o + 8, 4); memcpy(&props, o + 20, 4);");
    let _ = writeln!(out, "        if (props == 0u && proto == vm->promise_proto) synth = SYNTH_SHAPE_PROMISE;");
    let _ = writeln!(out, "    }} else if (kind == CELL_TYPED_ARRAY && (meta & FLAG_TA_AUTO_LEN) == 0u) {{");
    let _ = writeln!(out, "        uint32_t ab_off, props; memcpy(&ab_off, o + 8, 4); memcpy(&props, o + 32, 4);");
    let _ = writeln!(out, "        if (ab_off != 0u && props == 0u) {{ const uint8_t *ab = cage + ab_off; uint32_t abm, abh; memcpy(&abm, ab, 4); memcpy(&abh, ab + 16, 4); uint8_t *_ep; uint32_t _el; if ((abm & 0xffu) == CELL_ARRAY_BUFFER && (abm & FLAG_AB_RESIZABLE) == 0u && ept_resolve(vm, abh, EPT_KIND_BUFFER, &_ep, &_el)) synth = SYNTH_SHAPE_TYPED_ARRAY; }}");
    let _ = writeln!(out, "    }} else if (kind == CELL_ARRAY_BUFFER) {{");
    let _ = writeln!(out, "        uint32_t props; memcpy(&props, o + 24, 4); if (props == 0u) synth = SYNTH_SHAPE_ARRAY_BUFFER;");
    let _ = writeln!(out, "    }} else if (kind == CELL_WEAKMAP) {{");
    let _ = writeln!(out, "        uint32_t proto, props; memcpy(&proto, o + 8, 4); memcpy(&props, o + 16, 4);");
    let _ = writeln!(out, "        if (props == 0u && proto == vm->weakmap_proto) synth = SYNTH_SHAPE_WEAKMAP;");
    let _ = writeln!(out, "    }} else if (kind == CELL_NATIVE_FN || kind == CELL_CLOSURE) {{");
    let _ = writeln!(out, "        uint32_t proto, props; memcpy(&proto, o + 8, 4); memcpy(&props, o + 16, 4);");
    let _ = writeln!(out, "        if (props != 0u) {{");
    let _ = writeln!(out, "            if (inline_pic_get_own_props(cage, props, pic, out_val)) return 1;");
    let _ = writeln!(out, "            const uint8_t *po = cage + props; uint64_t phdr; memcpy(&phdr, po, 8);");
    let _ = writeln!(out, "            uint32_t pmeta = (uint32_t)phdr, psh = (uint32_t)(phdr >> 32);");
    let _ = writeln!(out, "            if (ibex_rt_mega_get_own(vm, cage, po, pmeta, psh, atom_id, out_val) == 1) return 1;");
    let _ = writeln!(out, "            if (proto == vm->function_proto && psh < 0x7fffff00u) {{ uint32_t fs = psh | FN_PROPS_SHAPE_BIT; if (inline_pic_get_synth_cell(vm, cage, o, ohdr, fs, pic, out_val) || ibex_rt_mega_get(vm, cage, o, meta, fs, atom_id, out_val) == 1) return 1; }}");
    let _ = writeln!(out, "            return 0;");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "        if (proto == vm->function_proto) synth = SYNTH_SHAPE_FUNCTION;");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return synth ? (inline_pic_get_synth_cell(vm, cage, o, ohdr, synth, pic, out_val) || ibex_rt_mega_get(vm, cage, o, meta, synth, atom_id, out_val) == 1) : 0;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int {prefix}_cold_pic_get_non_obj(const VmState *vm, const uint8_t *cage, uint64_t ov, uint16_t atom_id, const Pic4 *pic, uint64_t *out_val) {{"
    );
    let _ = writeln!(out, "    if ((ov & PTAG_MASK) == PTAG_OBJECT) {{");
    let _ = writeln!(out, "        const uint8_t *o = cage + (uint32_t)ov; uint64_t hdr; memcpy(&hdr, o, 8);");
    let _ = writeln!(out, "        return {prefix}_pic_get_synth_cell(vm, cage, o, hdr, atom_id, pic, out_val);");
    let _ = writeln!(out, "    }} else if ((ov & PTAG_MASK) == PTAG_STRING) {{");
    let _ = writeln!(out, "        return inline_pic_get_proto_synth(vm, cage, SYNTH_SHAPE_STRING, pic, out_val) || ibex_rt_mega_get(vm, cage, NULL, 0u, SYNTH_SHAPE_STRING, atom_id, out_val) == 1;");
    let _ = writeln!(out, "    }} else if (ov < FIRST_TAG_BITS) {{");
    let _ = writeln!(out, "        return inline_pic_get_proto_synth(vm, cage, SYNTH_SHAPE_NUMBER, pic, out_val) || ibex_rt_mega_get(vm, cage, NULL, 0u, SYNTH_SHAPE_NUMBER, atom_id, out_val) == 1;");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return 0;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int {prefix}_compact_get_by_id(const VmState *vm, const uint8_t *cage, uint64_t ov, uint16_t atom_id, const Pic4 *pic, uint64_t *out_val) {{"
    );
    let _ = writeln!(out, "    if (__builtin_expect((ov & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
    let _ = writeln!(out, "        const uint8_t *o = cage + (uint32_t)ov; uint64_t hdr; memcpy(&hdr, o, 8);");
    let _ = writeln!(out, "        uint32_t kind = (uint32_t)hdr & 0xffu;");
    let _ = writeln!(out, "        if (__builtin_expect(kind == CELL_OBJECT, 1)) {{");
    let _ = writeln!(out, "            uint32_t sh = (uint32_t)(hdr >> 32), ic = ((uint32_t)hdr) >> 16;");
    let _ = writeln!(out, "            for (int k = 0; k < 4; k++) {{");
    let _ = writeln!(out, "                if (pic->entries[k].shape_id == sh) {{");
    let _ = writeln!(out, "                    uint32_t ke = pic->entries[k].kind_epoch, kd = ke & 0xffu, sl = pic->entries[k].slot;");
    let _ = writeln!(out, "                    if (kd == PIC_OWN_INLINE && __builtin_expect(sl < ic, 1)) {{");
    let _ = writeln!(out, "                        uint32_t sv; memcpy(&sv, o + 16 + (size_t)sl * 4u, 4); *out_val = unpack_sv(cage, sv); return 1;");
    let _ = writeln!(out, "                    }} else if (kd == PIC_OWN_OVERFLOW && __builtin_expect(ic == pic->entries[k].aux_u32, 1)) {{");
    let _ = writeln!(out, "                        uint32_t ovf, ovl; memcpy(&ovf, o + 8, 4); if (ovf != 0u) {{ memcpy(&ovl, cage + ovf + 8, 4); if (sl < ovl) {{ uint32_t sv; memcpy(&sv, cage + ovf + 16 + (size_t)sl * 4u, 4); *out_val = unpack_sv(cage, sv); return 1; }} }}");
    let _ = writeln!(out, "                    }} else if (kd == PIC_PROTO_INLINE && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "                        uint32_t sv; memcpy(&sv, cage + pic->entries[k].aux_u32 + 16 + (size_t)sl * 4u, 4); *out_val = unpack_sv(cage, sv); return 1;");
    let _ = writeln!(out, "                    }} else if (kd == PIC_PROTO_OVERFLOW && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "                        uint32_t ovf, ovl, sv; memcpy(&ovf, cage + pic->entries[k].aux_u32 + 8, 4); if (ovf != 0u) {{ memcpy(&ovl, cage + ovf + 8, 4); if (sl < ovl) {{ memcpy(&sv, cage + ovf + 16 + (size_t)sl * 4u, 4); *out_val = unpack_sv(cage, sv); return 1; }} }}");
    let _ = writeln!(out, "                    }} else if (kd == PIC_ABSENT && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "                        *out_val = ETAG_UNDEFINED; return 1;");
    let _ = writeln!(out, "                    }} else if (kd == PIC_DICT_INLINE && (ke >> 8) == (vm->dict_epoch & 0x00ffffffu) && __builtin_expect(sl < ic, 1)) {{");
    let _ = writeln!(out, "                        uint32_t sv; memcpy(&sv, o + 16 + (size_t)sl * 4u, 4); *out_val = unpack_sv(cage, sv); return 1;");
    let _ = writeln!(out, "                    }} else if (kd == PIC_DICT_OVERFLOW && (ke >> 8) == (vm->dict_epoch & 0x00ffffffu) && __builtin_expect(ic == pic->entries[k].aux_u32, 1)) {{");
    let _ = writeln!(out, "                        uint32_t ovf, ovl; memcpy(&ovf, o + 8, 4); if (ovf != 0u) {{ memcpy(&ovl, cage + ovf + 8, 4); if (sl < ovl) {{ uint32_t sv; memcpy(&sv, cage + ovf + 16 + (size_t)sl * 4u, 4); *out_val = unpack_sv(cage, sv); return 1; }} }}");
    let _ = writeln!(out, "                    }} else if (kd == PIC_DICT_ABSENT && (ke >> 8) == (vm->dict_absent_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "                        *out_val = ETAG_UNDEFINED; return 1;");
    let _ = writeln!(out, "                    }} else if (kd == PIC_OWN_GETTER || (kd == PIC_PROTO_GETTER && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu))) {{");
    let _ = writeln!(out, "                        const uint8_t *h = (kd == PIC_OWN_GETTER) ? o : (cage + pic->entries[k].aux_u32);");
    let _ = writeln!(out, "                        uint32_t hm, acc_sv; memcpy(&hm, h, 4); uint32_t hic = hm >> 16;");
    let _ = writeln!(out, "                        if (sl < hic) {{ memcpy(&acc_sv, h + 16 + (size_t)sl * 4u, 4); }}");
    let _ = writeln!(out, "                        else {{ uint32_t ovf; memcpy(&ovf, h + 8, 4); if (ovf == 0u) return 0; memcpy(&acc_sv, cage + ovf + 16 + (size_t)(sl - hic) * 4u, 4); }}");
    let _ = writeln!(out, "                        if ((acc_sv & STAG_MASK) == STAG_CELL) {{");
    let _ = writeln!(out, "                            uint32_t gsv; memcpy(&gsv, cage + (acc_sv & ~7u) + 16, 4);");
    let _ = writeln!(out, "                            if (gsv == SV_UNDEFINED) {{ *out_val = ETAG_UNDEFINED; return 1; }}");
    let _ = writeln!(out, "                            if ((gsv & STAG_MASK) == STAG_OBJECT) {{ *out_val = PTAG_OBJECT | (uint64_t)(gsv & ~7u); return 2; }}");
    let _ = writeln!(out, "                        }}");
    let _ = writeln!(out, "                    }} else if (kd == PIC_DATAVIEW_BYTE_LEN && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "                        if (ic >= 3u) {{ uint32_t sv0, sv2; memcpy(&sv0, o + 16, 4); memcpy(&sv2, o + 24, 4); if ((sv0 & STAG_MASK) == STAG_OBJECT) {{ uint32_t abh; memcpy(&abh, cage + (sv0 & ~7u) + 16, 4); uint8_t *_ep; uint32_t _el; if (ept_resolve(vm, abh, EPT_KIND_BUFFER, &_ep, &_el)) {{ *out_val = unpack_sv(cage, sv2); return 1; }} }} }}");
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                    return 0;");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "            return ibex_rt_mega_get(vm, cage, o, (uint32_t)hdr, sh, atom_id, out_val);");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "        return {prefix}_pic_get_synth_cell(vm, cage, o, hdr, atom_id, pic, out_val);");
    let _ = writeln!(out, "    }} else if ((ov & PTAG_MASK) == PTAG_STRING) {{");
    let _ = writeln!(out, "        return inline_pic_get_proto_synth(vm, cage, SYNTH_SHAPE_STRING, pic, out_val) || ibex_rt_mega_get(vm, cage, NULL, 0u, SYNTH_SHAPE_STRING, atom_id, out_val) == 1;");
    let _ = writeln!(out, "    }} else if (ov < FIRST_TAG_BITS) {{");
    let _ = writeln!(out, "        return inline_pic_get_proto_synth(vm, cage, SYNTH_SHAPE_NUMBER, pic, out_val) || ibex_rt_mega_get(vm, cage, NULL, 0u, SYNTH_SHAPE_NUMBER, atom_id, out_val) == 1;");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return 0;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int {prefix}_try_put_arr_len(uint8_t *cage, uint8_t *o, uint64_t hdr, const Pic4 *pic, uint64_t val) {{"
    );
    let _ = writeln!(out, "    uint32_t meta = (uint32_t)hdr;");
    let _ = writeln!(out, "    if ((meta & FLAG_FROZEN) != 0u || (meta >> 16) > 1u || val >= FIRST_TAG_BITS) return 0;");
    let _ = writeln!(out, "    uint32_t props; memcpy(&props, o + 16, 4);");
    let _ = writeln!(out, "    if (props != 0u || pic->entries[0].shape_id != SYNTH_SHAPE_ARRAY || (pic->entries[0].kind_epoch & 0xffu) != PIC_ARRAY_LEN_PUT) return 0;");
    let _ = writeln!(out, "    double nd = u64_to_f64(val); uint32_t clen = (uint32_t)(hdr >> 32);");
    let _ = writeln!(out, "    if (nd < 0.0 || nd > (double)clen || (double)(uint32_t)nd != nd) return 0;");
    let _ = writeln!(out, "    uint32_t nlen = (uint32_t)nd; memcpy(o + 4, &nlen, 4);");
    let _ = writeln!(out, "    uint32_t st; memcpy(&st, o + 12, 4);");
    let _ = writeln!(out, "    if (st != 0u) {{ uint32_t sl; memcpy(&sl, cage + st + 8, 4); if (nlen < sl) memcpy(cage + st + 8, &nlen, 4); }}");
    let _ = writeln!(out, "    return 1;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int {prefix}_compact_put_by_id(VmState *vm, uint8_t *cage, uint64_t ov, uint64_t val, uint16_t atom_id, const Pic4 *pic) {{"
    );
    let _ = writeln!(out, "    if (__builtin_expect((ov & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;");
    let _ = writeln!(out, "    uint32_t off = (uint32_t)ov; uint8_t *o = cage + off; uint64_t hdr; memcpy(&hdr, o, 8);");
    let _ = writeln!(out, "    uint32_t kind = (uint32_t)hdr & 0xffu;");
    let _ = writeln!(out, "    if (__builtin_expect(kind != CELL_OBJECT, 0)) {{");
    let _ = writeln!(out, "        return (kind == CELL_ARRAY) ? {prefix}_try_put_arr_len(cage, o, hdr, pic, val) : 0;");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    uint32_t sh = (uint32_t)(hdr >> 32), ic = ((uint32_t)hdr) >> 16;");
    let _ = writeln!(out, "    return {prefix}_cold_pic_put_poly(vm, cage, off, sh, ic, atom_id, pic, val);");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int {prefix}_compact_get_by_val(VmState *vm, uint8_t *cage, uint64_t ov, uint64_t kv, uint64_t *out_val) {{"
    );
    let _ = writeln!(out, "    if (__builtin_expect(((ov & PTAG_MASK) == PTAG_OBJECT) & (kv < FIRST_TAG_BITS), 1)) {{");
    let _ = writeln!(out, "        const uint8_t *o = cage + (uint32_t)ov; uint32_t m; memcpy(&m, o, 4); uint32_t k = m & 0xffu;");
    let _ = writeln!(out, "        double kd = u64_to_f64(kv);");
    let _ = writeln!(out, "        if (kd >= 0.0 && kd <= 2147483647.0) {{");
    let _ = writeln!(out, "            int32_t si = (int32_t)kd;");
    let _ = writeln!(out, "            if ((double)si == kd) {{");
    let _ = writeln!(out, "                uint32_t idx = (uint32_t)si, len; memcpy(&len, o + 4, 4);");
    let _ = writeln!(out, "                if (k == CELL_OBJECT) return ibex_rt_sym_val_get(vm, cage, o, m, len, idx | 0x80000000u, out_val);");
    let _ = writeln!(out, "                if (k == CELL_ARRAY) {{");
    let _ = writeln!(out, "                    if (idx < len) {{");
    let _ = writeln!(out, "                        uint32_t st; memcpy(&st, o + 12, 4); uint16_t ek = (uint16_t)(m >> 16);");
    let _ = writeln!(out, "                        if (st != 0u) {{");
    let _ = writeln!(out, "                            if (ek == 0u) {{ uint32_t dl; memcpy(&dl, cage + st + 8, 4); if (idx < dl) {{ double dv; memcpy(&dv, cage + st + 16 + (size_t)idx * 8u, 8); *out_val = f64_to_u64(dv); return 1; }} }}");
    let _ = writeln!(out, "                            else if (ek <= 2u) {{ uint32_t sl; memcpy(&sl, cage + st + 8, 4); if (idx < sl) {{ uint32_t sv; memcpy(&sv, cage + st + 16 + (size_t)idx * 4u, 4); if (sv != SV_EMPTY) {{ *out_val = unpack_sv(cage, sv); return 1; }} }} }}");
    let _ = writeln!(out, "                        }}");
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                    uint32_t ap, apr; memcpy(&ap, o + 8, 4); memcpy(&apr, o + 16, 4);");
    let _ = writeln!(out, "                    if (apr == 0u && ap == vm->array_proto && vm->array_proto_clean_epoch == vm->proto_epoch) {{ *out_val = ETAG_UNDEFINED; return 1; }}");
    let _ = writeln!(out, "                }} else if (k == CELL_TYPED_ARRAY && idx < len) {{");
    let _ = writeln!(out, "                    if (inline_ta_get(vm, cage, o, m, idx, out_val)) return 1;");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }} else if (((ov & PTAG_MASK) == PTAG_STRING) & (kv < FIRST_TAG_BITS)) {{");
    let _ = writeln!(out, "        double kd = u64_to_f64(kv);");
    let _ = writeln!(out, "        if (kd >= 0.0 && kd <= 2147483647.0) {{");
    let _ = writeln!(out, "            int32_t si = (int32_t)kd;");
    let _ = writeln!(out, "            if ((double)si == kd) {{");
    let _ = writeln!(out, "                uint32_t idx = (uint32_t)si;");
    let _ = writeln!(out, "                const uint8_t *sc = cage + (uint32_t)ov; uint32_t smeta; memcpy(&smeta, sc, 4);");
    let _ = writeln!(out, "                const uint8_t *sdata; uint32_t slen, sbytes;");
    let _ = writeln!(out, "                if (__builtin_expect(str_raw_view(vm, cage, sc, smeta, &sdata, &slen, &sbytes) && idx < slen, 1)) {{");
    let _ = writeln!(out, "                    uint16_t cu; if ((smeta & FLAG_TWO_BYTE) == 0u) cu = sdata[idx]; else memcpy(&cu, sdata + (size_t)idx * 2u, 2);");
    let _ = writeln!(out, "                    if (__builtin_expect(cu < 128u, 1)) {{ uint32_t cp = vm->ascii_chars[cu]; if (__builtin_expect(cp != 0u, 1)) {{ *out_val = PTAG_STRING | (uint64_t)cp; return 1; }} }}");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }} else if (((ov & PTAG_MASK) == PTAG_OBJECT) & ((kv & PTAG_MASK) == PTAG_STRING)) {{");
    let _ = writeln!(out, "        const uint8_t *o = cage + (uint32_t)ov; uint64_t hdr; memcpy(&hdr, o, 8);");
    let _ = writeln!(out, "        if (((uint32_t)hdr & 0xffu) == CELL_OBJECT) {{");
    let _ = writeln!(out, "            return ibex_rt_by_val_get(vm, cage, o, (uint32_t)hdr, (uint32_t)(hdr >> 32), (uint32_t)kv, out_val);");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }} else if (((ov & PTAG_MASK) == PTAG_OBJECT) & ((kv & ETAG_MASK) == ETAG_SYMBOL)) {{");
    let _ = writeln!(out, "        const uint8_t *o = cage + (uint32_t)ov; uint64_t hdr; memcpy(&hdr, o, 8);");
    let _ = writeln!(out, "        uint32_t m = (uint32_t)hdr, ck = m & 0xffu, sid = (uint32_t)kv;");
    let _ = writeln!(out, "        if (ck == CELL_OBJECT) return ibex_rt_sym_val_get(vm, cage, o, m, (uint32_t)(hdr >> 32), sid, out_val);");
    let _ = writeln!(out, "        if (ck == CELL_ARRAY && sid == vm->sym_iterator_id && vm->fast_array_valid_epoch == vm->proto_epoch && vm->array_values_fn != 0u) {{ uint32_t ap, apr; memcpy(&ap, o + 8, 4); memcpy(&apr, o + 16, 4); if (apr == 0u && ap == vm->array_proto) {{ *out_val = PTAG_OBJECT | (uint64_t)vm->array_values_fn; return 1; }} }}");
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
    let _ = writeln!(out, "                if (k == CELL_OBJECT) return ibex_rt_sym_val_put(vm, cage, (uint32_t)ov, m, len, idx | 0x80000000u, vv);");
    let _ = writeln!(out, "                if (k == CELL_ARRAY && (m & FLAG_FROZEN) == 0u) {{");
    let _ = writeln!(out, "                    uint32_t po; memcpy(&po, o + 16, 4);");
    let _ = writeln!(out, "                    if (po == 0u) {{");
    let _ = writeln!(out, "                        uint32_t st; memcpy(&st, o + 12, 4); uint16_t ek = (uint16_t)(m >> 16);");
    let _ = writeln!(out, "                        if (idx < len && st != 0u) {{");
    let _ = writeln!(out, "                            if (ek == 0u && vv < FIRST_TAG_BITS) {{ uint32_t dl; memcpy(&dl, cage + st + 8, 4); if (idx < dl) {{ double dv = u64_to_f64(vv); memcpy(cage + st + 16 + (size_t)idx * 8u, &dv, 8); return 1; }} }}");
    let _ = writeln!(out, "                            else if (ek == 1u || ek == 2u) {{ uint8_t *sva = cage + st; uint32_t sc, sl, sv; memcpy(&sc, sva + 4, 4); memcpy(&sl, sva + 8, 4); if (idx < sc && try_pack_sv_fast(vm, cage, vv, &sv)) {{ memcpy(sva + 16 + (size_t)idx * 4u, &sv, 4); if (idx >= sl) {{ uint32_t nl = idx + 1u; memcpy(sva + 8, &nl, 4); }} check_write_barrier(vm, cage, st, sv); return 1; }} }}");
    let _ = writeln!(out, "                        }} else if (idx == len && st != 0u && vm->array_proto_clean_epoch == vm->proto_epoch) {{");
    let _ = writeln!(out, "                            uint32_t ap; memcpy(&ap, o + 8, 4);");
    let _ = writeln!(out, "                            if (ap == vm->array_proto) {{");
    let _ = writeln!(out, "                                if (ek == 0u && vv < FIRST_TAG_BITS) {{ uint32_t dc, dl; memcpy(&dc, cage + st + 4, 4); memcpy(&dl, cage + st + 8, 4); if (idx == dl && idx < dc) {{ double dv = u64_to_f64(vv); uint32_t nl = idx + 1u; memcpy(cage + st + 16 + (size_t)idx * 8u, &dv, 8); memcpy(cage + st + 8, &nl, 4); memcpy(o + 4, &nl, 4); return 1; }} }}");
    let _ = writeln!(out, "                                else if (ek == 1u) {{ uint8_t *sva = cage + st; uint32_t sc, sl, sv; memcpy(&sc, sva + 4, 4); memcpy(&sl, sva + 8, 4); if (idx == sl && idx < sc && try_pack_sv_fast(vm, cage, vv, &sv)) {{ uint32_t nl = idx + 1u; memcpy(sva + 16 + (size_t)idx * 4u, &sv, 4); memcpy(sva + 8, &nl, 4); memcpy(o + 4, &nl, 4); check_write_barrier(vm, cage, st, sv); return 1; }} }}");
    let _ = writeln!(out, "                            }}");
    let _ = writeln!(out, "                        }}");
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                }} else if (k == CELL_TYPED_ARRAY && idx < len) {{");
    let _ = writeln!(out, "                    if (inline_ta_put(vm, cage, o, m, idx, vv)) return 1;");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }} else if (((ov & PTAG_MASK) == PTAG_OBJECT) & ((kv & PTAG_MASK) == PTAG_STRING)) {{");
    let _ = writeln!(out, "        uint32_t off = (uint32_t)ov; uint8_t *o = cage + off; uint64_t hdr; memcpy(&hdr, o, 8);");
    let _ = writeln!(out, "        if (((uint32_t)hdr & 0xffu) == CELL_OBJECT) {{");
    let _ = writeln!(out, "            return ibex_rt_by_val_put(vm, cage, off, (uint32_t)hdr, (uint32_t)(hdr >> 32), (uint32_t)kv, vv);");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }} else if (((ov & PTAG_MASK) == PTAG_OBJECT) & ((kv & ETAG_MASK) == ETAG_SYMBOL)) {{");
    let _ = writeln!(out, "        uint32_t off = (uint32_t)ov; uint8_t *o = cage + off; uint64_t hdr; memcpy(&hdr, o, 8);");
    let _ = writeln!(out, "        if (((uint32_t)hdr & 0xffu) == CELL_OBJECT) return ibex_rt_sym_val_put(vm, cage, off, (uint32_t)hdr, (uint32_t)(hdr >> 32), (uint32_t)kv, vv);");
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
    if has_dispatch_leaves {
        let _ = writeln!(out, "                if (__builtin_expect(argc <= 4u && vm->fuel_budget_left > 1u && vm->aot_depth < IBEX_AOT_MAX_DEPTH && fp + 1 < vm->frames_end && (size_t)(vm->reg_stack_end - (fp->regs + fp->num_regs)) >= 24u, 1)) {{");
        let _ = writeln!(out, "                    uint64_t a0 = argc >= 1u ? args[0] : ETAG_UNDEFINED, a1 = argc >= 2u ? args[1] : ETAG_UNDEFINED, a2 = argc >= 3u ? args[2] : ETAG_UNDEFINED, a3 = argc >= 4u ? args[3] : ETAG_UNDEFINED;");
        let _ = writeln!(out, "                    if ({prefix}_dispatch_fast_leaf(vm, cage, cfid, (uint32_t)cv, tv, a0, a1, a2, a3, out_ret)) {{ vm->fuel_budget_left -= 1u; return DISPATCH_OK; }}");
        let _ = writeln!(out, "                }}");
    }
    let _ = writeln!(out, "                if (__builtin_expect(cfid < vm->num_funcs, 1)) {{");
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
    let _ = writeln!(out, "                    memcpy(&nxt->fn_id, &fmeta, 8); nxt->argc = argc; nxt->mod_id = vm->cur_module_id;");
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
    let _ = writeln!(out, "                    else {{ cst = ibex_aot_dispatch_interpreted_c(vm, nxt, cfid, out_ret); }}");
    let _ = writeln!(out, "                    if (__builtin_expect(cst != DISPATCH_BUDGET, 1)) vm->fp = fp;");
    let _ = writeln!(out, "                    return cst;");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }} else if (kind == CELL_NATIVE_FN) {{");
    let _ = writeln!(out, "            uint32_t nbid = (uint32_t)(cw0 >> 32);");
    let _ = writeln!(out, "            if (__builtin_expect((nbid == 131u || nbid == 132u) && (tv & PTAG_MASK) == PTAG_OBJECT, 0)) {{");
    let _ = writeln!(out, "                int32_t fst = ibex_aot_try_fn_call_fast(vm, fp, fm->code + post_pc, fm->ics, dst, tv, args, argc, nbid == 132u, out_ret);");
    let _ = writeln!(out, "                if (fst >= 0) return fst;");
    let _ = writeln!(out, "            }} else if (argc <= 3u) {{");
    let _ = writeln!(out, "                if (ibex_try_call_native_fast(vm, cage, nbid, tv, args, argc, &vm->fuel_budget_left, out_ret)) return DISPATCH_OK;");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    *out_ret = ibex_slow_call_native(vm, cv, tv, args, argc);");
    let _ = writeln!(out, "    return vm->status;");
    let _ = writeln!(out, "}}\n");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int32_t {prefix}_compact_construct(VmState *vm, CallFrame *fp, FuncExecMeta *fm, uint32_t pc, uint32_t post_pc, uint64_t cv, const uint64_t *args, uint32_t argc, uint8_t dst, uint64_t *out_ret) {{"
    );
    let _ = writeln!(out, "    (void)pc; uint8_t *cage = vm->cage_base;");
    let _ = writeln!(out, "    if (__builtin_expect(!vm->gc_stress && (cv & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
    let _ = writeln!(out, "        const uint8_t *cl = cage + (uint32_t)cv; uint64_t cw0; memcpy(&cw0, cl, 8);");
    let _ = writeln!(out, "        if (__builtin_expect((uint8_t)cw0 == CELL_CLOSURE, 1)) {{");
    let _ = writeln!(out, "            uint32_t ish, cpr, cmod; memcpy(&ish, cl + 12, 4); memcpy(&cpr, cl + 16, 4); memcpy(&cmod, cl + 20, 4);");
    let _ = writeln!(out, "            if (__builtin_expect(ish != 0u && cpr != 0u && cmod == vm->cur_module_id, 1)) {{");
    let _ = writeln!(out, "                const uint8_t *pr = cage + cpr; uint64_t phdr; memcpy(&phdr, pr, 8);");
    let _ = writeln!(out, "                uint32_t pm = (uint32_t)phdr, psh = (uint32_t)(phdr >> 32), psl = 0xffffffffu;");
    let _ = writeln!(out, "                if (psh != 0u) {{ if (vm->ctor_proto_shapes[0] == psh) psl = vm->ctor_proto_slots[0]; else if (vm->ctor_proto_shapes[1] == psh) psl = vm->ctor_proto_slots[1]; else if (vm->ctor_proto_shapes[2] == psh) psl = vm->ctor_proto_slots[2]; else if (vm->ctor_proto_shapes[3] == psh) psl = vm->ctor_proto_slots[3]; }}");
    let _ = writeln!(out, "                if (__builtin_expect(psl < (pm >> 16), 1)) {{");
    let _ = writeln!(out, "                    uint32_t psv; memcpy(&psv, pr + 16 + (size_t)psl * 4u, 4); uint64_t proto_v = unpack_sv(cage, psv);");
    let _ = writeln!(out, "                    if (__builtin_expect((proto_v & PTAG_MASK) == PTAG_OBJECT && cage[(uint32_t)proto_v] == CELL_OBJECT, 1)) {{");
    let _ = writeln!(out, "                        uint32_t cfid = (uint32_t)(cw0 >> 32);");
    let _ = writeln!(out, "                        if (__builtin_expect(cfid < vm->num_funcs && vm->funcs[cfid].code != NULL && vm->aot_depth < IBEX_AOT_MAX_DEPTH, 1)) {{");
    let _ = writeln!(out, "                            FuncExecMeta *cfm = &vm->funcs[cfid];");
    let _ = writeln!(out, "                            CallFrame *nxt = fp + 1; uint64_t *nr = fp->regs + fp->num_regs; uint16_t nregs = cfm->num_regs;");
    let _ = writeln!(out, "                            uint16_t fregs = argc > (uint32_t)nregs ? (uint16_t)argc : nregs;");
    let _ = writeln!(out, "                            uint32_t cap = ctor_inline_cap_from_flags(cfm->flags), sz = 16u + cap * 4u;");
    let _ = writeln!(out, "                            if (__builtin_expect(nxt < vm->frames_end && vm->nursery_ptr + sz <= vm->nursery_end && (size_t)(vm->reg_stack_end - nr) >= (size_t)fregs, 1)) {{");
    let _ = writeln!(out, "                                uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + sz; uint8_t *inst = cage + off;");
    let _ = writeln!(out, "                                uint64_t iw0 = (uint64_t)(CELL_OBJECT | (cap << 16)) | ((uint64_t)ish << 32), iw1 = ((uint64_t)(uint32_t)proto_v) << 32;");
    let _ = writeln!(out, "                                uint64_t emp2 = (uint64_t)SV_EMPTY | ((uint64_t)SV_EMPTY << 32);");
    let _ = writeln!(out, "                                memcpy(inst, &iw0, 8); memcpy(inst + 8, &iw1, 8); for (uint32_t _s = 0; _s < cap; _s += 2u) memcpy(inst + 16 + (size_t)_s * 4u, &emp2, 8);");
    let _ = writeln!(out, "                                for (uint32_t i = 0; i < argc; i++) nr[i] = args[i];");
    let _ = writeln!(out, "                                for (uint32_t i = argc; i < nregs; i++) nr[i] = ETAG_UNDEFINED;");
    let _ = writeln!(out, "                                nxt->saved_ip = fm->code + post_pc; nxt->saved_regs = fp->regs; nxt->saved_ics = fm->ics;");
    let _ = writeln!(out, "                                nxt->regs = nr; nxt->closure = cv; nxt->this_val = PTAG_OBJECT | (uint64_t)off;");
    let _ = writeln!(out, "                                uint64_t fmeta = (uint64_t)cfid | ((uint64_t)fregs << 32) | ((uint64_t)dst << 48);");
    let _ = writeln!(out, "                                memcpy(&nxt->fn_id, &fmeta, 8); nxt->argc = argc; nxt->mod_id = cmod | 0x80000000u;");
    let _ = writeln!(out, "                                uint32_t budget = vm->fuel_budget_left;");
    let _ = writeln!(out, "                                if (__builtin_expect(--budget == 0u, 0)) {{");
    let _ = writeln!(out, "                                    vm->fp = nxt; vm->cur_ip = cfm->code; budget = ibex_slow_budget(vm);");
    let _ = writeln!(out, "                                    if (__builtin_expect(budget == 0u, 0)) {{ vm->paused_regs = nr; vm->paused_ics = cfm->ics; vm->fuel_budget_left = 0u; return DISPATCH_BUDGET; }}");
    let _ = writeln!(out, "                                }}");
    let _ = writeln!(out, "                                vm->fp = nxt; vm->fuel_budget_left = budget;");
    let _ = writeln!(out, "                                int32_t cst;");
    let _ = writeln!(out, "                                if (__builtin_expect(cfm->aot_fn != NULL, 1)) {{ vm->aot_depth++; cst = cfm->aot_fn(vm, nxt, out_ret); vm->aot_depth--; }}");
    let _ = writeln!(out, "                                else {{ cst = ibex_aot_dispatch_interpreted_c(vm, nxt, cfid, out_ret); }}");
    let _ = writeln!(out, "                                if (__builtin_expect(cst != DISPATCH_BUDGET, 1)) vm->fp = fp;");
    let _ = writeln!(out, "                                if (__builtin_expect(cst == DISPATCH_OK && ((*out_ret) & PTAG_MASK) != PTAG_OBJECT, 0)) *out_ret = nxt->this_val;");
    let _ = writeln!(out, "                                return cst;");
    let _ = writeln!(out, "                            }}");
    let _ = writeln!(out, "                        }}");
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    *out_ret = ibex_slow_construct(vm, cv, args, argc);");
    let _ = writeln!(out, "    return vm->status;");
    let _ = writeln!(out, "}}\n");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int {prefix}_compact_get_length(const VmState *vm, const uint8_t *cage, uint64_t ov, uint64_t *out_val) {{"
    );
    let _ = writeln!(out, "    if ((ov & PTAG_MASK) == PTAG_OBJECT) {{");
    let _ = writeln!(out, "        const uint8_t *o = cage + (uint32_t)ov; uint32_t m; memcpy(&m, o, 4); uint32_t k = m & 0xffu;");
    let _ = writeln!(out, "        if (k == CELL_ARRAY) {{ uint32_t l; memcpy(&l, o + 4, 4); *out_val = f64_to_u64((double)l); return 1; }}");
    let _ = writeln!(out, "        if (k == CELL_OBJECT || k == CELL_CLOSURE) return ibex_rt_obj_get_length(vm, cage, o, m, out_val) == 1;");
    let _ = writeln!(out, "        if (k == CELL_TYPED_ARRAY && (m & FLAG_TA_AUTO_LEN) == 0u) {{ uint32_t ab, tp; memcpy(&ab, o + 8, 4); memcpy(&tp, o + 32, 4); if (ab != 0u && tp == 0u) {{ uint32_t am, aept; memcpy(&am, cage + ab, 4); memcpy(&aept, cage + ab + 16, 4); if (aept != 0u && (am & FLAG_AB_RESIZABLE) == 0u) {{ uint32_t l; memcpy(&l, o + 4, 4); *out_val = f64_to_u64((double)l); return 1; }} }} }}");
    let _ = writeln!(out, "    }} else if ((ov & PTAG_MASK) == PTAG_STRING) {{ uint32_t l; memcpy(&l, cage + (uint32_t)ov + 4, 4); *out_val = f64_to_u64((double)l); return 1; }}");
    let _ = writeln!(out, "    return 0;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int {prefix}_compact_array_push(VmState *vm, uint8_t *cage, uint64_t av, uint64_t vv) {{"
    );
    let _ = writeln!(out, "    if (__builtin_expect((av & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;");
    let _ = writeln!(out, "    uint32_t off = (uint32_t)av; uint8_t *ar = cage + off; uint32_t m, pr; memcpy(&m, ar, 4); memcpy(&pr, ar + 16, 4);");
    let _ = writeln!(out, "    if (__builtin_expect((m & (0xffu | FLAG_FROZEN)) != CELL_ARRAY || pr != 0u, 0)) return 0;");
    let _ = writeln!(out, "    uint32_t len, st; memcpy(&len, ar + 4, 4); memcpy(&st, ar + 12, 4); uint16_t ek = (uint16_t)(m >> 16);");
    let _ = writeln!(out, "    if (ek == 0u) {{");
    let _ = writeln!(out, "        if (st != 0u && vv < FIRST_TAG_BITS) {{ uint8_t *da = cage + st; uint32_t cap; memcpy(&cap, da + 4, 4); if (len < cap) {{ double d = u64_to_f64(vv); uint32_t nl = len + 1u; memcpy(da + 16 + (size_t)len * 8u, &d, 8); memcpy(da + 8, &nl, 4); memcpy(ar + 4, &nl, 4); return 1; }} }}");
    let _ = writeln!(out, "        else if (len == 0u && !vm->gc_stress && vm->nursery_ptr + 32u <= vm->nursery_end) {{ uint32_t sv; if (pack_sv_noalloc(vv, &sv)) {{ uint32_t noff = vm->nursery_ptr; vm->nursery_ptr = noff + 32u; uint8_t *nst = cage + noff; uint64_t h0 = (uint64_t)CELL_SV_ARRAY | (4ull << 32), h1 = 1ull, h2 = (uint64_t)sv | ((uint64_t)SV_EMPTY << 32), h3 = (uint64_t)SV_EMPTY | ((uint64_t)SV_EMPTY << 32); memcpy(nst, &h0, 8); memcpy(nst + 8, &h1, 8); memcpy(nst + 16, &h2, 8); memcpy(nst + 24, &h3, 8); uint32_t nm = (m & 0xffffu) | (1u << 16), one = 1u; memcpy(ar, &nm, 4); memcpy(ar + 4, &one, 4); memcpy(ar + 12, &noff, 4); check_write_barrier(vm, cage, off, noff); return 1; }} }}");
    let _ = writeln!(out, "    }} else if (st != 0u && (ek == 1u || ek == 2u)) {{");
    let _ = writeln!(out, "        uint8_t *sva = cage + st; uint32_t cap, sv; memcpy(&cap, sva + 4, 4);");
    let _ = writeln!(out, "        if (len < cap && try_pack_sv_fast(vm, cage, vv, &sv)) {{ uint32_t nl = len + 1u; memcpy(sva + 16 + (size_t)len * 4u, &sv, 4); memcpy(sva + 8, &nl, 4); memcpy(ar + 4, &nl, 4); check_write_barrier(vm, cage, st, sv); return 1; }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return 0;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, cold, unused)) int32_t {prefix}_compact_get_by_id_miss(VmState *vm, CallFrame *fp, FuncExecMeta *fm, uint32_t pc, uint32_t post_pc, uint64_t ov, uint16_t atom_id, Pic4 *pic, uint8_t dst, int gk, uint64_t getter, uint64_t *out_val) {{"
    );
    let _ = writeln!(out, "    if (gk == 2) return {prefix}_compact_call(vm, fp, fm, pc, post_pc, getter, ov, NULL, 0u, dst, out_val);");
    let _ = writeln!(out, "    *out_val = ibex_slow_get_by_id(vm, ov, atom_id, pic);");
    let _ = writeln!(out, "    return vm->status;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int {prefix}_compact_new_obj(VmState *vm, uint8_t *cage, uint32_t cap, uint64_t *out_val) {{"
    );
    let _ = writeln!(out, "    uint32_t sz = (16u + cap * 4u + 7u) & ~7u;");
    let _ = writeln!(out, "    if (__builtin_expect(vm->gc_stress || vm->nursery_ptr + sz > vm->nursery_end, 0)) return 0;");
    let _ = writeln!(out, "    uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + sz; uint8_t *p = cage + off;");
    let _ = writeln!(out, "    uint32_t m = CELL_OBJECT | (cap << 16), sh = vm->empty_shape_id, z = 0u, pr = vm->object_proto, emp = SV_EMPTY;");
    let _ = writeln!(out, "    memcpy(p, &m, 4); memcpy(p + 4, &sh, 4); memcpy(p + 8, &z, 4); memcpy(p + 12, &pr, 4);");
    let _ = writeln!(out, "    for (uint32_t i = 0; i < cap; i++) memcpy(p + 16 + (size_t)i * 4u, &emp, 4);");
    let _ = writeln!(out, "    *out_val = PTAG_OBJECT | (uint64_t)off; return 1;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int {prefix}_compact_new_obj_buf(VmState *vm, uint8_t *cage, uint16_t tid, uint64_t *out_val) {{ return inline_new_object_buf_fast(vm, cage, tid, out_val); }}"
    );
    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int {prefix}_compact_new_arr(VmState *vm, uint8_t *cage, uint32_t cap, uint64_t *out_val) {{"
    );
    let _ = writeln!(out, "    uint32_t da_sz = (16u + cap * 8u + 7u) & ~7u, tot = da_sz + 24u;");
    let _ = writeln!(out, "    if (__builtin_expect(vm->gc_stress || cap > 64u || vm->nursery_ptr + tot > vm->nursery_end, 0)) return 0;");
    let _ = writeln!(out, "    uint32_t da_off = vm->nursery_ptr, ar_off = da_off + da_sz; vm->nursery_ptr = ar_off + 24u;");
    let _ = writeln!(out, "    uint8_t *da = cage + da_off, *ar = cage + ar_off;");
    let _ = writeln!(out, "    uint64_t dw0 = (uint64_t)CELL_DOUBLE_ARRAY | ((uint64_t)cap << 32), dw1 = 0u, aw0 = (uint64_t)CELL_ARRAY, aw1 = (uint64_t)vm->array_proto | ((uint64_t)da_off << 32), aw2 = (uint64_t)vm->empty_shape_id << 32;");
    let _ = writeln!(out, "    memcpy(da, &dw0, 8); memcpy(da + 8, &dw1, 8); memcpy(ar, &aw0, 8); memcpy(ar + 8, &aw1, 8); memcpy(ar + 16, &aw2, 8);");
    let _ = writeln!(out, "    *out_val = PTAG_OBJECT | (uint64_t)ar_off; return 1;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int {prefix}_compact_new_arr_buf(VmState *vm, uint8_t *cage, uint16_t tid, uint64_t *out_val) {{ return inline_new_array_buf_fast(vm, cage, tid, out_val); }}\n"
    );
}

/// Analyze `fa` for intra-basic-block Same-Object `GetById` Shape CSE opportunities.
pub(crate) fn plan_get_by_id_cse(
    fa: &FuncAnalysis,
    compact_ics: bool,
    inline_mono_get_id: bool,
    feedback: Option<&PgoFeedback>,
) -> GetByIdCsePlan {
    let n = fa.insts.len();
    if (compact_ics && !inline_mono_get_id) || n == 0 {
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
            DecodedOp::GetById { dst, obj, ic, .. } => {
                let fb_kind = feedback.and_then(|fb| fb.ic_kind(fa.fn_id, ic));
                let fb_compact = if compact_ics {
                    true
                } else {
                    matches!(fb_kind, Some(IcFeedbackKind::Cold))
                };
                if !fb_compact {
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
            | DecodedOp::DefineOwnById { .. }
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

/// Emit the PGO-specialized (1/2/4-entry or proto/absent/overflow) fast probe + outlined cold helper.
/// Expects `_o`, `_sh`, `_ic`, `_pic`, `_hit`, `_gv` to be in scope.
fn emit_pic_get_probe(
    out: &mut String,
    prefix: &str,
    dst: u8,
    atom: u16,
    fb_kind: Option<IcFeedbackKind>,
) {
    match fb_kind {
        Some(IcFeedbackKind::MonoOwnInline) => {
            let _ = writeln!(out, "              if (__builtin_expect(_pic->entries[0].shape_id == _sh && (_pic->entries[0].kind_epoch & 0xffu) == PIC_OWN_INLINE && _pic->entries[0].slot < _ic, 1)) {{");
            let _ = writeln!(out, "                  uint32_t _sv; memcpy(&_sv, _o + 16 + (size_t)_pic->entries[0].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
            let _ = writeln!(out, "              }} else {{");
        }
        Some(IcFeedbackKind::DiOwnInline) => {
            let _ = writeln!(out, "              if (__builtin_expect(_pic->entries[0].shape_id == _sh && (_pic->entries[0].kind_epoch & 0xffu) == PIC_OWN_INLINE && _pic->entries[0].slot < _ic, 1)) {{");
            let _ = writeln!(out, "                  uint32_t _sv; memcpy(&_sv, _o + 16 + (size_t)_pic->entries[0].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
            let _ = writeln!(out, "              }} else if (_pic->entries[1].shape_id == _sh && (_pic->entries[1].kind_epoch & 0xffu) == PIC_OWN_INLINE && _pic->entries[1].slot < _ic) {{");
            let _ = writeln!(out, "                  uint32_t _sv; memcpy(&_sv, _o + 16 + (size_t)_pic->entries[1].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
            let _ = writeln!(out, "              }} else {{");
        }
        Some(IcFeedbackKind::MonoProtoInline) => {
            let _ = writeln!(out, "              if (__builtin_expect(_pic->entries[0].shape_id == _sh && (_pic->entries[0].kind_epoch & 0xffu) == PIC_PROTO_INLINE && (_pic->entries[0].kind_epoch >> 8) == (vm->proto_epoch & 0x00ffffffu), 1)) {{");
            let _ = writeln!(out, "                  uint32_t _sv; memcpy(&_sv, cage + _pic->entries[0].aux_u32 + 16 + (size_t)_pic->entries[0].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
            let _ = writeln!(out, "              }} else {{");
        }
        Some(IcFeedbackKind::MonoOwnOverflow) => {
            let _ = writeln!(out, "              if (__builtin_expect(_pic->entries[0].shape_id == _sh && (_pic->entries[0].kind_epoch & 0xffu) == PIC_OWN_OVERFLOW && _ic == _pic->entries[0].aux_u32, 1)) {{");
            let _ = writeln!(out, "                  uint32_t _ovf; memcpy(&_ovf, _o + 8, 4); uint32_t _sv; memcpy(&_sv, cage + _ovf + 16 + (size_t)_pic->entries[0].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
            let _ = writeln!(out, "              }} else {{");
        }
        Some(IcFeedbackKind::MonoAbsent) => {
            let _ = writeln!(out, "              if (__builtin_expect(_pic->entries[0].shape_id == _sh && (_pic->entries[0].kind_epoch & 0xffu) == PIC_ABSENT && (_pic->entries[0].kind_epoch >> 8) == (vm->proto_epoch & 0x00ffffffu), 1)) {{");
            let _ = writeln!(out, "                  r{dst} = ETAG_UNDEFINED; _hit = 1;");
            let _ = writeln!(out, "              }} else {{");
        }
        _ => {
            let _ = writeln!(out, "              if (__builtin_expect(_pic->entries[0].shape_id == _sh && (_pic->entries[0].kind_epoch & 0xffu) == PIC_OWN_INLINE && _pic->entries[0].slot < _ic, 1)) {{");
            let _ = writeln!(out, "                  uint32_t _sv; memcpy(&_sv, _o + 16 + (size_t)_pic->entries[0].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
            let _ = writeln!(out, "              }} else if (_pic->entries[1].shape_id == _sh && (_pic->entries[1].kind_epoch & 0xffu) == PIC_OWN_INLINE && _pic->entries[1].slot < _ic) {{");
            let _ = writeln!(out, "                  uint32_t _sv; memcpy(&_sv, _o + 16 + (size_t)_pic->entries[1].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
            let _ = writeln!(out, "              }} else if (_pic->entries[2].shape_id == _sh && (_pic->entries[2].kind_epoch & 0xffu) == PIC_OWN_INLINE && _pic->entries[2].slot < _ic) {{");
            let _ = writeln!(out, "                  uint32_t _sv; memcpy(&_sv, _o + 16 + (size_t)_pic->entries[2].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
            let _ = writeln!(out, "              }} else if (_pic->entries[3].shape_id == _sh && (_pic->entries[3].kind_epoch & 0xffu) == PIC_OWN_INLINE && _pic->entries[3].slot < _ic) {{");
            let _ = writeln!(out, "                  uint32_t _sv; memcpy(&_sv, _o + 16 + (size_t)_pic->entries[3].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
            let _ = writeln!(out, "              }} else {{");
        }
    }
    let _ = writeln!(out, "                  uint64_t _ev = ETAG_UNDEFINED; int _gk = {prefix}_cold_pic_get_extra(vm, cage, _o, _sh, _ic, {atom}u, _pic, &_ev);");
    let _ = writeln!(out, "                  if (_gk == 1) {{ r{dst} = _ev; _hit = 1; }} else if (_gk == 2) {{ _gv = _ev; _hit = 2; }}");
    let _ = writeln!(out, "              }}");
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_get_by_id(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    len: usize,
    dst: u8,
    obj: u8,
    atom: u16,
    ic: u8,
    live_after: RegSet,
) {
    let prefix = ctx.prefix;
    let post_pc = pc + len;
    let fb_kind = ctx.feedback.and_then(|fb| fb.ic_kind(ctx.fa.fn_id, ic));
    let use_compact = ctx.compact_ics || matches!(fb_kind, Some(IcFeedbackKind::Cold));
    if use_compact {
        let _ = writeln!(out, "    {{ uint64_t _cr = ETAG_UNDEFINED; int _gk = {prefix}_compact_get_by_id(vm, cage, r{obj}, {atom}u, &ics[{ic}u], &_cr);");
        let _ = writeln!(out, "      if (__builtin_expect(_gk != 1, 0)) {{ uint64_t _ov = r{obj}; ");
        ctx.spill(out, live_after, pc);
        let _ = writeln!(out, " int32_t _mst = {prefix}_compact_get_by_id_miss(vm, fp, fm, {pc}u, {post_pc}u, _ov, {atom}u, &ics[{ic}u], {dst}u, _gk, _cr, &_cr);");
        let _ = writeln!(out, "          if (__builtin_expect(_mst == DISPATCH_BUDGET, 0)) return DISPATCH_BUDGET;");
        let _ = writeln!(out, "          RELOAD_BUDGET(); if (__builtin_expect(_mst != DISPATCH_OK, 0)) {{ if (_mst == DISPATCH_THROW) {{ AOT_THROW_AT({pc}u); }} SAVE_BUDGET(); return _mst; }}");
        let _ = write!(out, "          ");
        ctx.reload(out, live_after);
        let _ = writeln!(out, " }} r{dst} = _cr; }}");
        return;
    }

    let role = ctx.cse.roles[inst_idx];
    let _ = writeln!(out, "    {{ int _hit = 0; uint64_t _gv = ETAG_UNDEFINED;");
    match role {
        Some(CseRole::Producer(slot)) => {
            let _ = writeln!(out, "      _cse_hdr_{slot} = 0u;");
            let _ = writeln!(out, "      if (__builtin_expect((r{obj} & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
            let _ = writeln!(out, "          uint8_t *_o = cage + (uint32_t)r{obj}; uint64_t _hdr; memcpy(&_hdr, _o, 8);");
            let _ = writeln!(out, "          if (__builtin_expect(((uint32_t)_hdr & 0xffu) == CELL_OBJECT, 1)) {{");
            let _ = writeln!(out, "              uint32_t _sh = (uint32_t)(_hdr >> 32), _ic = ((uint32_t)_hdr) >> 16;");
            let _ = writeln!(out, "              Pic4 *_pic = &ics[{ic}u];");
            emit_pic_get_probe(out, prefix, dst, atom, fb_kind);
            let _ = writeln!(out, "              if (__builtin_expect(_hit == 1, 1)) {{ _cse_o_{slot} = _o; _cse_hdr_{slot} = _hdr; }}");
            let _ = writeln!(out, "          }} else {{ uint64_t _nv = ETAG_UNDEFINED; if ({prefix}_cold_pic_get_non_obj(vm, cage, r{obj}, {atom}u, &ics[{ic}u], &_nv)) {{ r{dst} = _nv; _hit = 1; }} }}");
            let _ = writeln!(out, "      }} else {{ uint64_t _nv = ETAG_UNDEFINED; if ({prefix}_cold_pic_get_non_obj(vm, cage, r{obj}, {atom}u, &ics[{ic}u], &_nv)) {{ r{dst} = _nv; _hit = 1; }} }}");
        }
        Some(CseRole::Consumer(slot)) => {
            let _ = writeln!(out, "      if (__builtin_expect(_cse_hdr_{slot} != 0u, 1)) {{");
            let _ = writeln!(out, "          uint8_t *_o = _cse_o_{slot}; uint32_t _sh = (uint32_t)(_cse_hdr_{slot} >> 32), _ic = ((uint32_t)_cse_hdr_{slot}) >> 16;");
            let _ = writeln!(out, "          Pic4 *_pic = &ics[{ic}u];");
            emit_pic_get_probe(out, prefix, dst, atom, fb_kind);
            let _ = writeln!(out, "      }}");
        }
        None => {
            let _ = writeln!(out, "      if (__builtin_expect((r{obj} & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
            let _ = writeln!(out, "          uint8_t *_o = cage + (uint32_t)r{obj}; uint64_t _hdr; memcpy(&_hdr, _o, 8);");
            let _ = writeln!(out, "          if (__builtin_expect(((uint32_t)_hdr & 0xffu) == CELL_OBJECT, 1)) {{");
            let _ = writeln!(out, "              uint32_t _sh = (uint32_t)(_hdr >> 32), _ic = ((uint32_t)_hdr) >> 16;");
            let _ = writeln!(out, "              Pic4 *_pic = &ics[{ic}u];");
            emit_pic_get_probe(out, prefix, dst, atom, fb_kind);
            let _ = writeln!(out, "          }} else {{ uint64_t _nv = ETAG_UNDEFINED; if ({prefix}_cold_pic_get_non_obj(vm, cage, r{obj}, {atom}u, &ics[{ic}u], &_nv)) {{ r{dst} = _nv; _hit = 1; }} }}");
            let _ = writeln!(out, "      }} else {{ uint64_t _nv = ETAG_UNDEFINED; if ({prefix}_cold_pic_get_non_obj(vm, cage, r{obj}, {atom}u, &ics[{ic}u], &_nv)) {{ r{dst} = _nv; _hit = 1; }} }}");
        }
    }
    let _ = writeln!(out, "      if (__builtin_expect(_hit != 1, 0)) {{ uint64_t _ov = r{obj}, _mr = ETAG_UNDEFINED; ");
    ctx.spill(out, live_after, pc);
    let _ = writeln!(out, " int32_t _mst = {prefix}_compact_get_by_id_miss(vm, fp, fm, {pc}u, {post_pc}u, _ov, {atom}u, &ics[{ic}u], {dst}u, _hit, _gv, &_mr);");
    let _ = writeln!(out, "          if (__builtin_expect(_mst == DISPATCH_BUDGET, 0)) return DISPATCH_BUDGET;");
    let _ = writeln!(out, "          RELOAD_BUDGET(); if (__builtin_expect(_mst != DISPATCH_OK, 0)) {{ if (_mst == DISPATCH_THROW) {{ AOT_THROW_AT({pc}u); }} SAVE_BUDGET(); return _mst; }}");
    let _ = write!(out, "          ");
    ctx.reload(out, live_after);
    let mask = ctx.cse.active_slots_at[inst_idx];
    if mask != 0 {
        let mut m = mask;
        while m != 0 {
            let s = m.trailing_zeros();
            m &= m - 1;
            let _ = write!(out, " _cse_hdr_{s} = 0u;");
        }
    }
    let _ = writeln!(out, " r{dst} = _mr; }} }}");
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
    let fb_kind = ctx.feedback.and_then(|fb| fb.ic_kind(ctx.fa.fn_id, ic));
    if ctx.compact_ics || matches!(fb_kind, Some(IcFeedbackKind::Cold)) {
        let prefix = ctx.prefix;
        let _ = write!(out, "    {{ if (__builtin_expect(!{prefix}_compact_put_by_id(vm, cage, r{obj}, r{val}, {atom}u, &ics[{ic}u]), 0)) {{ ");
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
    let _ = writeln!(out, "                  uint32_t _ke = _pic->entries[0].kind_epoch, _kd = _ke & 0xffu, _sl = _pic->entries[0].slot;");
    let _ = writeln!(out, "                  if (__builtin_expect(_kd == PIC_OWN_INLINE && _sl < _ic, 1)) {{");
    let _ = writeln!(out, "                      uint32_t _sv;");
    let _ = writeln!(out, "                      if (__builtin_expect(try_pack_sv_fast(vm, cage, r{val}, &_sv), 1)) {{");
    let _ = writeln!(out, "                          memcpy(_o + 16 + (size_t)_sl * 4u, &_sv, 4); check_write_barrier(vm, cage, _off, _sv); _hit = 1;");
    let _ = writeln!(out, "                      }}");
    let _ = writeln!(out, "                  }} else if (_kd == PIC_ADD_INLINE && (_ke >> 8) == (vm->proto_epoch & 0x00ffffffu) && _sl < _ic) {{");
    let _ = writeln!(out, "                      uint32_t _nsh = _pic->entries[0].aux_u32, _sv;");
    let _ = writeln!(out, "                      if (__builtin_expect(try_pack_sv_fast(vm, cage, r{val}, &_sv), 1)) {{");
    let _ = writeln!(out, "                          memcpy(_o + 16 + (size_t)_sl * 4u, &_sv, 4); memcpy(_o + 4, &_nsh, 4); check_write_barrier(vm, cage, _off, _sv); _hit = 1;");
    let _ = writeln!(out, "                      }}");
    let _ = writeln!(out, "                  }} else {{");
    let _ = writeln!(out, "                      _hit = {prefix}_cold_pic_put_poly(vm, cage, _off, _sh, _ic, {atom}u, _pic, r{val});");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "              }} else {{");
    let _ = writeln!(out, "                  _hit = {prefix}_cold_pic_put_poly(vm, cage, _off, _sh, _ic, {atom}u, _pic, r{val});");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }} else if ((_m & 0xffu) == CELL_ARRAY) {{");
    let _ = writeln!(out, "              uint64_t _ahdr; memcpy(&_ahdr, _o, 8);");
    let _ = writeln!(out, "              _hit = {prefix}_try_put_arr_len(cage, _o, _ahdr, &ics[{ic}u], r{val});");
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
        let _ = write!(out, "    {{ uint64_t _cr = ETAG_UNDEFINED; if (__builtin_expect({prefix}_compact_get_by_id(vm, cage, PTAG_OBJECT | (uint64_t)vm->global_obj, {atom}u, &ics[{ic}u], &_cr) != 1, 0)) {{ ");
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
        let _ = write!(out, "    {{ if (__builtin_expect(!{prefix}_compact_put_by_id(vm, cage, PTAG_OBJECT | (uint64_t)vm->global_obj, r{val}, {atom}u, &ics[{ic}u]), 0)) {{ ");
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
    let prefix = ctx.prefix;
    let _ = writeln!(out, "    {{ int _hit = 0;");
    let _ = writeln!(out, "      if (__builtin_expect(((r{obj} & PTAG_MASK) == PTAG_OBJECT) & (r{key} < FIRST_TAG_BITS), 1)) {{");
    let _ = writeln!(out, "          uint8_t *_o = cage + (uint32_t)r{obj}; uint32_t _m; memcpy(&_m, _o, 4); uint32_t _k = _m & 0xffu;");
    let _ = writeln!(out, "          double _kd = u64_to_f64(r{key}); int32_t _si = (int32_t)_kd;");
    let _ = writeln!(out, "          if (__builtin_expect(_kd >= 0.0 && _kd <= 2147483647.0 && (double)_si == _kd, 1)) {{");
    let _ = writeln!(out, "              uint32_t _idx = (uint32_t)_si, _len; memcpy(&_len, _o + 4, 4);");
    let _ = writeln!(out, "              if (_k == CELL_ARRAY) {{");
    let _ = writeln!(out, "                  if (_idx < _len) {{");
    let _ = writeln!(out, "                      uint32_t _st; memcpy(&_st, _o + 12, 4); uint16_t _ek = (uint16_t)(_m >> 16);");
    let _ = writeln!(out, "                      if (_st != 0u) {{");
    let _ = writeln!(out, "                          if (_ek == 0u) {{ uint32_t _dl; memcpy(&_dl, cage + _st + 8, 4); if (__builtin_expect(_idx < _dl, 1)) {{ double _dv; memcpy(&_dv, cage + _st + 16 + (size_t)_idx * 8u, 8); r{dst} = f64_to_u64(_dv); _hit = 1; }} }}");
    let _ = writeln!(out, "                          else if (_ek <= 2u) {{ uint32_t _sl; memcpy(&_sl, cage + _st + 8, 4); if (__builtin_expect(_idx < _sl, 1)) {{ uint32_t _sv; memcpy(&_sv, cage + _st + 16 + (size_t)_idx * 4u, 4); if (__builtin_expect(_sv != SV_EMPTY, 1)) {{ r{dst} = unpack_sv(cage, _sv); _hit = 1; }} }} }}");
    let _ = writeln!(out, "                      }}");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "              }} else if (_k == CELL_TYPED_ARRAY && _idx < _len) {{");
    let _ = writeln!(out, "                  uint64_t _tv; if (inline_ta_get(vm, cage, _o, _m, _idx, &_tv)) {{ r{dst} = _tv; _hit = 1; }}");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }}");
    let _ = writeln!(out, "      if (__builtin_expect(!_hit, 0)) {{ uint64_t _cv = ETAG_UNDEFINED; if ({prefix}_compact_get_by_val(vm, cage, r{obj}, r{key}, &_cv)) {{ r{dst} = _cv; _hit = 1; }} }}");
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
    let prefix = ctx.prefix;
    let _ = writeln!(out, "    {{ int _hit = 0;");
    let _ = writeln!(out, "      if (__builtin_expect(((r{obj} & PTAG_MASK) == PTAG_OBJECT) & (r{key} < FIRST_TAG_BITS), 1)) {{");
    let _ = writeln!(out, "          uint8_t *_o = cage + (uint32_t)r{obj}; uint32_t _m; memcpy(&_m, _o, 4); uint32_t _k = _m & 0xffu;");
    let _ = writeln!(out, "          double _kd = u64_to_f64(r{key}); int32_t _si = (int32_t)_kd;");
    let _ = writeln!(out, "          if (__builtin_expect(_kd >= 0.0 && _kd <= 2147483647.0 && (double)_si == _kd, 1)) {{");
    let _ = writeln!(out, "              uint32_t _idx = (uint32_t)_si, _len; memcpy(&_len, _o + 4, 4);");
    let _ = writeln!(out, "              if (_k == CELL_ARRAY && (_m & FLAG_FROZEN) == 0u) {{");
    let _ = writeln!(out, "                  uint32_t _po; memcpy(&_po, _o + 16, 4);");
    let _ = writeln!(out, "                  if (__builtin_expect(_po == 0u, 1) && _idx < _len) {{");
    let _ = writeln!(out, "                      uint32_t _st; memcpy(&_st, _o + 12, 4); uint16_t _ek = (uint16_t)(_m >> 16);");
    let _ = writeln!(out, "                      if (_st != 0u) {{");
    let _ = writeln!(out, "                          if (_ek == 0u && r{val} < FIRST_TAG_BITS) {{ uint32_t _dl; memcpy(&_dl, cage + _st + 8, 4); if (_idx < _dl) {{ double _dv = u64_to_f64(r{val}); memcpy(cage + _st + 16 + (size_t)_idx * 8u, &_dv, 8); _hit = 1; }} }}");
    let _ = writeln!(out, "                          else if (_ek == 1u || _ek == 2u) {{ uint8_t *_sva = cage + _st; uint32_t _sc, _sl, _sv; memcpy(&_sc, _sva + 4, 4); memcpy(&_sl, _sva + 8, 4); if (_idx < _sc && __builtin_expect(try_pack_sv_fast(vm, cage, r{val}, &_sv), 1)) {{ memcpy(_sva + 16 + (size_t)_idx * 4u, &_sv, 4); if (_idx >= _sl) {{ uint32_t _nl = _idx + 1u; memcpy(_sva + 8, &_nl, 4); }} check_write_barrier(vm, cage, _st, _sv); _hit = 1; }} }}");
    let _ = writeln!(out, "                      }}");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "              }} else if (_k == CELL_TYPED_ARRAY && (_m & FLAG_FROZEN) == 0u && _idx < _len) {{");
    let _ = writeln!(out, "                  if (inline_ta_put(vm, cage, _o, _m, _idx, r{val})) _hit = 1;");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }}");
    let _ = writeln!(out, "      if (__builtin_expect(!_hit, 0)) {{ _hit = {prefix}_compact_put_by_val(vm, cage, r{obj}, r{key}, r{val}); }}");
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
    if ctx.compact_ics {
        let prefix = ctx.prefix;
        let _ = write!(out, "    {{ if (__builtin_expect(!{prefix}_compact_array_push(vm, cage, r{arr}, r{val}), 0)) {{ ");
        ctx.spill(out, live_after, pc);
        let _ = write!(out, " (void)ibex_slow_array_push(vm, r{arr}, r{val}); ");
        ctx.check_slow(out, inst_idx, pc, live_after);
        let _ = writeln!(out, " }} }}");
        return;
    }
    let _ = writeln!(out, "    {{ int _hit = 0;");
    let _ = writeln!(out, "      if (__builtin_expect((r{arr} & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
    let _ = writeln!(out, "          uint8_t *_ar = cage + (uint32_t)r{arr}; uint32_t _m, _pr; memcpy(&_m, _ar, 4); memcpy(&_pr, _ar + 16, 4);");
    let _ = writeln!(out, "          if (__builtin_expect((_m & (0xffu | FLAG_FROZEN)) == CELL_ARRAY && _pr == 0u, 1)) {{");
    let _ = writeln!(out, "              uint32_t _len, _st; memcpy(&_len, _ar + 4, 4); memcpy(&_st, _ar + 12, 4); uint16_t _ek = (uint16_t)(_m >> 16);");
    let _ = writeln!(out, "              if (_ek == 0u) {{");
    let _ = writeln!(out, "                  if (r{val} < FIRST_TAG_BITS) {{");
    let _ = writeln!(out, "                      uint8_t *_da = cage + _st; uint32_t _cap; memcpy(&_cap, _da + 4, 4);");
    let _ = writeln!(out, "                      if (__builtin_expect(_len < _cap, 1)) {{ double _d = u64_to_f64(r{val}); uint32_t _nl = _len + 1u; memcpy(_da + 16 + (size_t)_len * 8u, &_d, 8); memcpy(_da + 8, &_nl, 4); memcpy(_ar + 4, &_nl, 4); _hit = 1; }}");
    let _ = writeln!(out, "                  }} else if (_len == 0u && !vm->gc_stress && vm->nursery_ptr + 32u <= vm->nursery_end) {{");
    let _ = writeln!(out, "                      uint32_t _sv;");
    let _ = writeln!(out, "                      if (pack_sv_noalloc(r{val}, &_sv)) {{");
    let _ = writeln!(out, "                          uint32_t _noff = vm->nursery_ptr; vm->nursery_ptr = _noff + 32u; uint8_t *_nst = cage + _noff;");
    let _ = writeln!(out, "                          uint64_t _nh0 = (uint64_t)CELL_SV_ARRAY | (4ull << 32), _nh1 = 1ull;");
    let _ = writeln!(out, "                          uint64_t _nh2 = (uint64_t)_sv | ((uint64_t)SV_EMPTY << 32), _nh3 = (uint64_t)SV_EMPTY | ((uint64_t)SV_EMPTY << 32);");
    let _ = writeln!(out, "                          memcpy(_nst, &_nh0, 8); memcpy(_nst + 8, &_nh1, 8); memcpy(_nst + 16, &_nh2, 8); memcpy(_nst + 24, &_nh3, 8);");
    let _ = writeln!(out, "                          uint32_t _nm = (_m & 0xffffu) | (1u << 16), _one = 1u;");
    let _ = writeln!(out, "                          memcpy(_ar, &_nm, 4); memcpy(_ar + 4, &_one, 4); memcpy(_ar + 12, &_noff, 4);");
    let _ = writeln!(out, "                          check_write_barrier(vm, cage, (uint32_t)r{arr}, _noff); _hit = 1;");
    let _ = writeln!(out, "                      }}");
    let _ = writeln!(out, "                  }}");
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

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_new_object(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    dst: u8,
    cap: u8,
    live_after: RegSet,
) {
    let c = cap.max(4) as u32;
    if ctx.compact_ics {
        let prefix = ctx.prefix;
        let _ = write!(out, "    {{ uint64_t _r = ETAG_UNDEFINED; if (__builtin_expect(!{prefix}_compact_new_obj(vm, cage, {c}u, &_r), 0)) {{ ");
        ctx.slow_assign(out, inst_idx, pc, live_after, &format!("_r = ibex_slow_new_object(vm, {c}u);"), "");
        let _ = writeln!(out, " }} r{dst} = _r; }}");
        return;
    }
    let sz = (16 + c * 4 + 7) & !7;
    let _ = writeln!(out, "    if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + {sz}u <= vm->nursery_end, 1)) {{");
    let _ = writeln!(out, "        uint32_t _off = vm->nursery_ptr; vm->nursery_ptr = _off + {sz}u;");
    let _ = writeln!(out, "        uint8_t *_p = cage + _off;");
    let _ = writeln!(out, "        uint32_t _m = CELL_OBJECT | ({c}u << 16), _sh = vm->empty_shape_id, _z = 0u, _pr = vm->object_proto;");
    let _ = writeln!(out, "        memcpy(_p, &_m, 4); memcpy(_p + 4, &_sh, 4); memcpy(_p + 8, &_z, 4); memcpy(_p + 12, &_pr, 4);");
    let _ = writeln!(out, "        uint32_t _emp = SV_EMPTY;");
    let _ = writeln!(out, "        for (uint32_t _i = 0; _i < {c}u; _i++) memcpy(_p + 16 + (size_t)_i * 4u, &_emp, 4);");
    let _ = writeln!(out, "        r{dst} = PTAG_OBJECT | (uint64_t)_off;");
    let _ = write!(out, "    }} else {{ ");
    ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint64_t _r = ibex_slow_new_object(vm, {c}u);"), &format!("r{dst} = _r;"));
    let _ = writeln!(out, " }}");
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_new_object_buf(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    dst: u8,
    tid: u16,
    live_after: RegSet,
) {
    if ctx.compact_ics {
        let prefix = ctx.prefix;
        let _ = write!(out, "    {{ uint64_t _r = ETAG_UNDEFINED; if (__builtin_expect(!{prefix}_compact_new_obj_buf(vm, cage, {tid}u, &_r), 0)) {{ ");
        ctx.slow_assign(out, inst_idx, pc, live_after, &format!("_r = ibex_slow_new_object_buf(vm, {tid}u);"), "");
        let _ = writeln!(out, " }} r{dst} = _r; }}");
        return;
    }
    let _ = writeln!(out, "    {{ ObjTmplEntry *_te = &vm->obj_tmpls[{tid}u];");
    let _ = writeln!(out, "      if (__builtin_expect(!vm->gc_stress && _te->ready && vm->nursery_ptr + _te->alloc_bytes <= vm->nursery_end, 1)) {{");
    let _ = writeln!(out, "          uint32_t _off = vm->nursery_ptr; vm->nursery_ptr = _off + _te->alloc_bytes;");
    let _ = writeln!(out, "          uint8_t *_p = cage + _off; uint16_t _ic = _te->inline_cap;");
    let _ = writeln!(out, "          uint32_t _m = CELL_OBJECT | ((uint32_t)_ic << 16), _z = 0u, _pr = vm->object_proto;");
    let _ = writeln!(out, "          memcpy(_p, &_m, 4); memcpy(_p + 4, &_te->shape_id, 4); memcpy(_p + 8, &_z, 4); memcpy(_p + 12, &_pr, 4);");
    let _ = writeln!(out, "          copy_slots_fast(_p + 16, _te->slots, _ic);");
    let _ = writeln!(out, "          r{dst} = PTAG_OBJECT | (uint64_t)_off;");
    let _ = write!(out, "      }} else {{ ");
    ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint64_t _r = ibex_slow_new_object_buf(vm, {tid}u);"), &format!("r{dst} = _r;"));
    let _ = writeln!(out, " }} }}");
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_new_array(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    dst: u8,
    cap: u16,
    live_after: RegSet,
) {
    let c = (cap as u32).max(4);
    if ctx.compact_ics {
        let prefix = ctx.prefix;
        let _ = write!(out, "    {{ uint64_t _r = ETAG_UNDEFINED; if (__builtin_expect(!{prefix}_compact_new_arr(vm, cage, {c}u, &_r), 0)) {{ ");
        ctx.slow_assign(out, inst_idx, pc, live_after, &format!("_r = ibex_slow_new_array(vm, {c}u);"), "");
        let _ = writeln!(out, " }} r{dst} = _r; }}");
        return;
    }
    let da_sz = (16 + c * 8 + 7) & !7;
    let tot_sz = da_sz + 24;
    if c <= 64 {
        let _ = writeln!(out, "    if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + {tot_sz}u <= vm->nursery_end, 1)) {{");
        let _ = writeln!(out, "        uint32_t _da_off = vm->nursery_ptr, _ar_off = _da_off + {da_sz}u; vm->nursery_ptr = _ar_off + 24u;");
        let _ = writeln!(out, "        uint8_t *_da = cage + _da_off, *_ar = cage + _ar_off;");
        let _ = writeln!(out, "        uint64_t _dw0 = (uint64_t)CELL_DOUBLE_ARRAY | ((uint64_t){c}u << 32), _dw1 = 0u;");
        let _ = writeln!(out, "        memcpy(_da, &_dw0, 8); memcpy(_da + 8, &_dw1, 8);");
        let _ = writeln!(out, "        uint64_t _aw0 = (uint64_t)CELL_ARRAY, _aw1 = (uint64_t)vm->array_proto | ((uint64_t)_da_off << 32), _aw2 = (uint64_t)vm->empty_shape_id << 32;");
        let _ = writeln!(out, "        memcpy(_ar, &_aw0, 8); memcpy(_ar + 8, &_aw1, 8); memcpy(_ar + 16, &_aw2, 8);");
        let _ = writeln!(out, "        r{dst} = PTAG_OBJECT | (uint64_t)_ar_off;");
        let _ = write!(out, "    }} else {{ ");
        ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint64_t _r = ibex_slow_new_array(vm, {c}u);"), &format!("r{dst} = _r;"));
        let _ = writeln!(out, " }}");
    } else {
        let _ = write!(out, "    {{ ");
        ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint64_t _r = ibex_slow_new_array(vm, {c}u);"), &format!("r{dst} = _r;"));
        let _ = writeln!(out, " }}");
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_new_array_buf(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    dst: u8,
    tid: u16,
    live_after: RegSet,
) {
    if ctx.compact_ics {
        let prefix = ctx.prefix;
        let _ = write!(out, "    {{ uint64_t _r = ETAG_UNDEFINED; if (__builtin_expect(!{prefix}_compact_new_arr_buf(vm, cage, {tid}u, &_r), 0)) {{ ");
        ctx.slow_assign(out, inst_idx, pc, live_after, &format!("_r = ibex_slow_new_array_buf(vm, {tid}u);"), "");
        let _ = writeln!(out, " }} r{dst} = _r; }}");
        return;
    }
    let _ = writeln!(out, "    {{ ArrTmplEntry *_ae = &vm->arr_tmpls[{tid}u];");
    let _ = writeln!(out, "      if (__builtin_expect(!vm->gc_stress && _ae->ready == 1u && vm->nursery_ptr + _ae->da_bytes + 24u <= vm->nursery_end, 1)) {{");
    let _ = writeln!(out, "          uint32_t _da_off = vm->nursery_ptr, _ar_off = _da_off + _ae->da_bytes; vm->nursery_ptr = _ar_off + 24u;");
    let _ = writeln!(out, "          uint8_t *_da = cage + _da_off, *_ar = cage + _ar_off;");
    let _ = writeln!(out, "          uint32_t _cnt = _ae->elem_count;");
    let _ = writeln!(out, "          uint64_t _dw0 = (uint64_t)CELL_DOUBLE_ARRAY | ((uint64_t)_ae->cap << 32), _dw1 = (uint64_t)_cnt;");
    let _ = writeln!(out, "          memcpy(_da, &_dw0, 8); memcpy(_da + 8, &_dw1, 8);");
    let _ = writeln!(out, "          if (_cnt > 0u) memcpy(_da + 16, _ae->doubles, (size_t)_cnt * 8u);");
    let _ = writeln!(out, "          uint64_t _aw0 = (uint64_t)CELL_ARRAY | ((uint64_t)_cnt << 32), _aw1 = (uint64_t)vm->array_proto | ((uint64_t)_da_off << 32), _aw2 = (uint64_t)vm->empty_shape_id << 32;");
    let _ = writeln!(out, "          memcpy(_ar, &_aw0, 8); memcpy(_ar + 8, &_aw1, 8); memcpy(_ar + 16, &_aw2, 8);");
    let _ = writeln!(out, "          r{dst} = PTAG_OBJECT | (uint64_t)_ar_off;");
    let _ = write!(out, "      }} else {{ ");
    ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint64_t _r = ibex_slow_new_array_buf(vm, {tid}u);"), &format!("r{dst} = _r;"));
    let _ = writeln!(out, " }} }}");
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_get_length(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    dst: u8,
    obj: u8,
    live_after: RegSet,
) {
    if ctx.compact_ics {
        let prefix = ctx.prefix;
        let _ = write!(out, "    {{ uint64_t _r = ETAG_UNDEFINED; if (__builtin_expect(!{prefix}_compact_get_length(vm, cage, r{obj}, &_r), 0)) {{ ");
        ctx.slow_assign(out, inst_idx, pc, live_after, &format!("_r = ibex_slow_get_length(vm, r{obj});"), "");
        let _ = writeln!(out, " }} r{dst} = _r; }}");
        return;
    }
    let _ = writeln!(out, "    {{ int _done = 0;");
    let _ = writeln!(out, "      if ((r{obj} & PTAG_MASK) == PTAG_OBJECT) {{");
    let _ = writeln!(out, "          uint8_t *_o = cage + (uint32_t)r{obj}; uint32_t _m; memcpy(&_m, _o, 4); uint32_t _k = _m & 0xffu;");
    let _ = writeln!(out, "          if (_k == CELL_ARRAY) {{ uint32_t _l; memcpy(&_l, _o + 4, 4); r{dst} = f64_to_u64((double)_l); _done = 1; }}");
    let _ = writeln!(out, "          else if (_k == CELL_TYPED_ARRAY && (_m & FLAG_TA_AUTO_LEN) == 0u) {{ uint32_t _ab, _tp; memcpy(&_ab, _o + 8, 4); memcpy(&_tp, _o + 32, 4); if (_ab != 0u && _tp == 0u) {{ uint32_t _am, _aept; memcpy(&_am, cage + _ab, 4); memcpy(&_aept, cage + _ab + 16, 4); if (_aept != 0u && (_am & FLAG_AB_RESIZABLE) == 0u) {{ uint32_t _l; memcpy(&_l, _o + 4, 4); r{dst} = f64_to_u64((double)_l); _done = 1; }} }} }}");
    let _ = writeln!(out, "          else if (_k == CELL_OBJECT || _k == CELL_CLOSURE) {{ uint64_t _lv; if (ibex_rt_obj_get_length(vm, cage, _o, _m, &_lv) == 1) {{ r{dst} = _lv; _done = 1; }} }}");
    let _ = writeln!(out, "      }} else if ((r{obj} & PTAG_MASK) == PTAG_STRING) {{");
    let _ = writeln!(out, "          uint32_t _l; memcpy(&_l, cage + (uint32_t)r{obj} + 4, 4); r{dst} = f64_to_u64((double)_l); _done = 1;");
    let _ = writeln!(out, "      }}");
    let _ = write!(out, "      if (__builtin_expect(!_done, 0)) {{ ");
    ctx.slow_assign(out, inst_idx, pc, live_after, &format!("uint64_t _r = ibex_slow_get_length(vm, r{obj});"), &format!("r{dst} = _r;"));
    let _ = writeln!(out, " }} }}");
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_call_builtin(
    out: &mut String,
    ctx: &EmitCtx<'_>,
    inst_idx: usize,
    pc: usize,
    dst: u8,
    bid: u16,
    base: u8,
    argc: u8,
    live_in: RegSet,
    live_after: RegSet,
) {
    if bid == 550 && argc == 2 {
        let b1 = base + 1;
        let _ = write!(
            out,
            "    {{ if (__builtin_expect((r{base} < FIRST_TAG_BITS) & (r{b1} < FIRST_TAG_BITS), 1)) {{ r{dst} = f64_to_u64(u64_to_f64(r{base}) + u64_to_f64(r{b1})); }} else {{ "
        );
        ctx.spill(out, live_in, pc);
        let _ = write!(out, " SAVE_BUDGET(); uint64_t _r = ibex_slow_call_builtin(vm, 550u, &fp->regs[{base}u], 2u); budget = vm->fuel_budget_left; ");
        ctx.check_slow(out, inst_idx, pc, live_after);
        let _ = writeln!(out, " r{dst} = _r; }} }}");
    } else if bid == 549 && argc >= 1 {
        let _ = write!(
            out,
            "    {{ if (__builtin_expect((r{base} & PTAG_MASK) != PTAG_OBJECT, 1)) {{ r{dst} = r{base}; }} else {{ "
        );
        ctx.spill(out, live_in, pc);
        let _ = write!(out, " SAVE_BUDGET(); uint64_t _r = ibex_slow_call_builtin(vm, 549u, &fp->regs[{base}u], {argc}u); budget = vm->fuel_budget_left; ");
        ctx.check_slow(out, inst_idx, pc, live_after);
        let _ = writeln!(out, " r{dst} = _r; }} }}");
    } else if bid == 408 && argc >= 1 {
        let b1_check = if argc >= 2 {
            format!(" || (r{} == ETAG_TRUE && (_am >> 16) > 1u)", base + 1)
        } else {
            String::new()
        };
        let _ = writeln!(out, "    {{ int _done = 0;");
        let _ = writeln!(out, "      if ((r{base} & PTAG_MASK) != PTAG_OBJECT) {{ r{dst} = ETAG_FALSE; _done = 1; }}");
        let _ = writeln!(out, "      else {{ const uint8_t *_ap = cage + (uint32_t)r{base}; uint32_t _am, _apr, _apo; memcpy(&_am, _ap, 4); memcpy(&_apr, _ap + 8, 4); memcpy(&_apo, _ap + 16, 4);");
        let _ = writeln!(out, "        if ((_am & 0xffu) != CELL_ARRAY || _apr != vm->array_proto || _apo != 0u{b1_check}) {{ r{dst} = ETAG_FALSE; _done = 1; }}");
        let _ = writeln!(out, "        else if (__builtin_expect(vm->fast_array_valid_epoch == vm->proto_epoch, 1)) {{ r{dst} = ETAG_TRUE; _done = 1; }} }}");
        let _ = write!(out, "      if (__builtin_expect(!_done, 0)) {{ ");
        ctx.spill(out, live_in, pc);
        let _ = write!(out, " SAVE_BUDGET(); uint64_t _r = ibex_slow_call_builtin(vm, 408u, &fp->regs[{base}u], {argc}u); budget = vm->fuel_budget_left; ");
        ctx.check_slow(out, inst_idx, pc, live_after);
        let _ = writeln!(out, " r{dst} = _r; }} }}");
    } else if bid == 409 && argc == 1 {
        let _ = writeln!(out, "    {{ uint64_t _nr = ETAG_UNDEFINED; uint64_t _ia = r{base};");
        let _ = writeln!(out, "      if (__builtin_expect(ibex_try_call_native_fast(vm, cage, 409u, ETAG_UNDEFINED, &_ia, 1u, BUDGET_PTR(), &_nr), 1)) {{ r{dst} = _nr; }}");
        let _ = write!(out, "      else {{ ");
        ctx.spill(out, live_in, pc);
        let _ = write!(out, " SAVE_BUDGET(); uint64_t _r = ibex_slow_call_builtin(vm, 409u, &fp->regs[{base}u], 1u); budget = vm->fuel_budget_left; ");
        ctx.check_slow(out, inst_idx, pc, live_after);
        let _ = writeln!(out, " r{dst} = _r; }} }}");
    } else if bid == 568 && argc >= 1 {
        let _ = writeln!(out, "    {{ int _done = 0;");
        let _ = writeln!(out, "      if (__builtin_expect(!vm->gc_stress && vm->obj_proto_enum_clean_epoch == vm->proto_epoch && (r{base} & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
        let _ = writeln!(out, "          const uint8_t *_fo = cage + (uint32_t)r{base}; uint32_t _fm, _fp; memcpy(&_fm, _fo, 4); memcpy(&_fp, _fo + 12, 4);");
        let _ = writeln!(out, "          uint64_t _fk = ETAG_UNDEFINED;");
        let _ = writeln!(out, "          if ((_fm & 0xffu) == CELL_OBJECT && (_fp == vm->object_proto || _fp == 0u) && ibex_try_shape_keys_alloc(vm, cage, r{base}, &_fk)) {{ r{dst} = _fk; _done = 1; }}");
        let _ = writeln!(out, "      }}");
        let _ = write!(out, "      if (__builtin_expect(!_done, 0)) {{ ");
        ctx.spill(out, live_in, pc);
        let _ = write!(out, " SAVE_BUDGET(); uint64_t _r = ibex_slow_call_builtin(vm, 568u, &fp->regs[{base}u], {argc}u); budget = vm->fuel_budget_left; ");
        ctx.check_slow(out, inst_idx, pc, live_after);
        let _ = writeln!(out, " r{dst} = _r; }} }}");
    } else if bid == 402 && argc == 2 {
        let b1 = base + 1;
        let _ = writeln!(out, "    {{ uint64_t _pbr = ETAG_UNDEFINED;");
        let _ = writeln!(out, "      if (__builtin_expect(ibex_try_private_brand_get(vm, cage, r{base}, r{b1}, &_pbr), 1)) {{ r{dst} = _pbr; }}");
        let _ = write!(out, "      else {{ ");
        ctx.spill(out, live_in, pc);
        let _ = write!(out, " SAVE_BUDGET(); uint64_t _r = ibex_slow_call_builtin(vm, 402u, &fp->regs[{base}u], 2u); budget = vm->fuel_budget_left; ");
        ctx.check_slow(out, inst_idx, pc, live_after);
        let _ = writeln!(out, " r{dst} = _r; }} }}");
    } else if bid == 576 && argc == 2 {
        let b1 = base + 1;
        let _ = writeln!(out, "    {{ int _done = 0;");
        let _ = writeln!(out, "      if (__builtin_expect((r{b1} & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
        let _ = writeln!(out, "          uint64_t _nhdr; memcpy(&_nhdr, cage + (uint32_t)r{b1}, 8);");
        let _ = writeln!(out, "          if (__builtin_expect(((uint32_t)_nhdr & 0xffu) == CELL_NATIVE_FN && (uint32_t)(_nhdr >> 32) == 409u, 1)) {{");
        let _ = writeln!(out, "              uint64_t _ires = ETAG_UNDEFINED;");
        let _ = writeln!(out, "              if (__builtin_expect(ibex_try_call_coll_fast(vm, cage, 409u, r{base}, NULL, 0u, &_ires), 1)) {{");
        let _ = writeln!(out, "                  uint32_t _dsv; memcpy(&_dsv, cage + (uint32_t)_ires + 20, 4);");
        let _ = writeln!(out, "                  r{dst} = (_dsv == SV_TRUE) ? ETAG_UNDEFINED : _ires; _done = 1;");
        let _ = writeln!(out, "              }}");
        let _ = writeln!(out, "          }}");
        let _ = writeln!(out, "      }}");
        let _ = write!(out, "      if (__builtin_expect(!_done, 0)) {{ ");
        ctx.spill(out, live_in, pc);
        let _ = write!(out, " SAVE_BUDGET(); uint64_t _r = ibex_slow_call_builtin(vm, 576u, &fp->regs[{base}u], 2u); budget = vm->fuel_budget_left; ");
        ctx.check_slow(out, inst_idx, pc, live_after);
        let _ = writeln!(out, " r{dst} = _r; }} }}");
    } else if bid == 581 && argc == 1 {
        let _ = write!(
            out,
            "    {{ if (__builtin_expect((r{base} != ETAG_UNDEFINED) & (r{base} != ETAG_NULL), 1)) {{ r{dst} = ETAG_UNDEFINED; }} else {{ "
        );
        ctx.spill(out, live_in, pc);
        let _ = write!(out, " SAVE_BUDGET(); uint64_t _r = ibex_slow_call_builtin(vm, 581u, &fp->regs[{base}u], 1u); budget = vm->fuel_budget_left; ");
        ctx.check_slow(out, inst_idx, pc, live_after);
        let _ = writeln!(out, " r{dst} = _r; }} }}");
    } else if bid == 415 {
        // Builtin 415 (CallSuperForward) reads incoming arguments directly from
        // fp->regs[0..fp->argc]; do NOT clear dead slots before invoking it.
        let _ = write!(out, "    {{ ");
        if !ctx.frame_backed {
            for r in live_in.iter() {
                let _ = write!(out, "fp->regs[{r}] = r{r}; ");
            }
        }
        let _ = write!(
            out,
            "vm->fp = fp; vm->cur_ip = fm->code + {pc}u; SAVE_BUDGET(); uint64_t _r = ibex_slow_call_builtin(vm, 415u, &fp->regs[{base}u], {argc}u); budget = vm->fuel_budget_left; "
        );
        ctx.check_slow(out, inst_idx, pc, live_after);
        let _ = writeln!(out, " r{dst} = _r; }}");
    } else {
        let _ = write!(out, "    {{ ");
        ctx.spill(out, live_in, pc);
        let _ = write!(out, " SAVE_BUDGET(); uint64_t _r = ibex_slow_call_builtin(vm, {bid}u, &fp->regs[{base}u], {argc}u); budget = vm->fuel_budget_left; ");
        ctx.check_slow(out, inst_idx, pc, live_after);
        let _ = writeln!(out, " r{dst} = _r; }}");
    }
}
