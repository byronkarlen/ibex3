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
        "static __attribute__((noinline, unused)) int {prefix}_try_mega_get_key(const VmState *vm, const uint8_t *cage, const uint8_t *o, uint32_t sh, uint32_t ic, uint32_t mkey, uint64_t *out_val) {{"
    );
    let _ = writeln!(out, "    uint32_t base = ((sh * 2654435761u) ^ (mkey * 40503u)) & 4094u;");
    let _ = writeln!(out, "    const MegaGetEntry *me = &vm->mega_get[base];");
    let _ = writeln!(out, "    if (__builtin_expect(me->shape_id != sh || me->mod_key != mkey, 0)) {{");
    let _ = writeln!(out, "        me = &vm->mega_get[base + 1u];");
    let _ = writeln!(out, "        if (__builtin_expect(me->shape_id != sh || me->mod_key != mkey, 0)) return 0;");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    uint32_t ke = me->kind_epoch, kd = ke & 0xffu, sl = me->slot;");
    let _ = writeln!(out, "    if (__builtin_expect(kd == PIC_OWN_INLINE || kd == PIC_OWN_OVERFLOW, 1)) {{");
    let _ = writeln!(out, "        uint32_t rsl = (kd == PIC_OWN_INLINE) ? sl : (me->aux_u32 + sl);");
    let _ = writeln!(out, "        return inline_read_own_slot(cage, o, ic, rsl, out_val);");
    let _ = writeln!(out, "    }} else if (kd == PIC_PROTO_INLINE && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "        uint32_t sv; memcpy(&sv, cage + me->aux_u32 + 16 + (size_t)sl * 4u, 4); *out_val = unpack_sv(cage, sv); return 1;");
    let _ = writeln!(out, "    }} else if (kd == PIC_PROTO_OVERFLOW && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "        uint32_t ov, ovl, sv; memcpy(&ov, cage + me->aux_u32 + 8, 4); if (ov != 0u) {{ memcpy(&ovl, cage + ov + 8, 4); if (sl < ovl) {{ memcpy(&sv, cage + ov + 16 + (size_t)sl * 4u, 4); *out_val = unpack_sv(cage, sv); return 1; }} }}");
    let _ = writeln!(out, "    }} else if (kd == PIC_ABSENT && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "        *out_val = ETAG_UNDEFINED; return 1;");
    let _ = writeln!(out, "    }} else if (kd == PIC_OWN_GETTER || (kd == PIC_PROTO_GETTER && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu))) {{");
    let _ = writeln!(out, "        const uint8_t *h = (kd == PIC_OWN_GETTER) ? o : (cage + me->aux_u32);");
    let _ = writeln!(out, "        uint32_t hm, acc_sv; memcpy(&hm, h, 4); uint32_t hic = hm >> 16;");
    let _ = writeln!(out, "        if (sl < hic) {{ memcpy(&acc_sv, h + 16 + (size_t)sl * 4u, 4); }}");
    let _ = writeln!(out, "        else {{ uint32_t ov, ovl; memcpy(&ov, h + 8, 4); if (ov == 0u) return 0; memcpy(&ovl, cage + ov + 8, 4); if (sl - hic >= ovl) return 0; memcpy(&acc_sv, cage + ov + 16 + (size_t)(sl - hic) * 4u, 4); }}");
    let _ = writeln!(out, "        if ((acc_sv & STAG_MASK) == STAG_CELL) {{");
    let _ = writeln!(out, "            uint32_t gsv; memcpy(&gsv, cage + (acc_sv & ~7u) + 16, 4);");
    let _ = writeln!(out, "            if (gsv == SV_UNDEFINED) {{ *out_val = ETAG_UNDEFINED; return 1; }}");
    let _ = writeln!(out, "            if ((gsv & STAG_MASK) == STAG_OBJECT) {{ *out_val = PTAG_OBJECT | (uint64_t)(gsv & ~7u); return 2; }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return 0;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static inline int {prefix}_try_mega_get(const VmState *vm, const uint8_t *cage, const uint8_t *o, uint32_t sh, uint32_t ic, uint16_t atom_id, uint64_t *out_val) {{ return {prefix}_try_mega_get_key(vm, cage, o, sh, ic, (vm->cur_module_id << 16) | (uint32_t)atom_id, out_val); }}"
    );

    let _ = writeln!(
        out,
        "static __attribute__((noinline, cold, unused)) int {prefix}_cold_pic_get_extra(const VmState *vm, const uint8_t *cage, const uint8_t *o, uint32_t sh, uint32_t ic, uint16_t atom_id, const Pic4 *pic, uint64_t *out_val) {{"
    );
    let _ = writeln!(out, "    for (int k = 0; k < 4; k++) {{");
    let _ = writeln!(out, "        if (pic->entries[k].shape_id == sh) {{");
    let _ = writeln!(out, "            uint32_t ke = pic->entries[k].kind_epoch, kd = ke & 0xffu, sl = pic->entries[k].slot;");
    let _ = writeln!(out, "            if (kd == PIC_OWN_INLINE || kd == PIC_OWN_OVERFLOW) {{");
    let _ = writeln!(out, "                uint32_t rsl = (kd == PIC_OWN_INLINE) ? sl : (pic->entries[k].aux_u32 + sl);");
    let _ = writeln!(out, "                return inline_read_own_slot(cage, o, ic, rsl, out_val);");
    let _ = writeln!(out, "            }} else if (kd == PIC_PROTO_INLINE && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "                uint32_t sv; memcpy(&sv, cage + pic->entries[k].aux_u32 + 16 + (size_t)sl * 4u, 4); *out_val = unpack_sv(cage, sv); return 1;");
    let _ = writeln!(out, "            }} else if (kd == PIC_PROTO_OVERFLOW && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "                uint32_t ov, ovl, sv; memcpy(&ov, cage + pic->entries[k].aux_u32 + 8, 4); if (ov != 0u) {{ memcpy(&ovl, cage + ov + 8, 4); if (sl < ovl) {{ memcpy(&sv, cage + ov + 16 + (size_t)sl * 4u, 4); *out_val = unpack_sv(cage, sv); return 1; }} }}");
    let _ = writeln!(out, "            }} else if (kd == PIC_ABSENT && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "                *out_val = ETAG_UNDEFINED; return 1;");
    let _ = writeln!(out, "            }} else if (kd == PIC_OWN_GETTER || (kd == PIC_PROTO_GETTER && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu))) {{");
    let _ = writeln!(out, "                const uint8_t *h = (kd == PIC_OWN_GETTER) ? o : (cage + pic->entries[k].aux_u32);");
    let _ = writeln!(out, "                uint32_t hm, acc_sv; memcpy(&hm, h, 4); uint32_t hic = hm >> 16;");
    let _ = writeln!(out, "                if (sl < hic) {{ memcpy(&acc_sv, h + 16 + (size_t)sl * 4u, 4); }}");
    let _ = writeln!(out, "                else {{ uint32_t ov, ovl; memcpy(&ov, h + 8, 4); if (ov == 0u) return 0; memcpy(&ovl, cage + ov + 8, 4); if (sl - hic >= ovl) return 0; memcpy(&acc_sv, cage + ov + 16 + (size_t)(sl - hic) * 4u, 4); }}");
    let _ = writeln!(out, "                if ((acc_sv & STAG_MASK) == STAG_CELL) {{");
    let _ = writeln!(out, "                    uint32_t gsv; memcpy(&gsv, cage + (acc_sv & ~7u) + 16, 4);");
    let _ = writeln!(out, "                    if (gsv == SV_UNDEFINED) {{ *out_val = ETAG_UNDEFINED; return 1; }}");
    let _ = writeln!(out, "                    if ((gsv & STAG_MASK) == STAG_OBJECT) {{ *out_val = PTAG_OBJECT | (uint64_t)(gsv & ~7u); return 2; }}");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }} else if (kd == PIC_DATAVIEW_BYTE_LEN && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "                if (ic >= 3u) {{ uint32_t sv0, sv2; memcpy(&sv0, o + 16, 4); memcpy(&sv2, o + 24, 4); if ((sv0 & STAG_MASK) == STAG_OBJECT) {{ const uint8_t *ab = cage + (sv0 & ~7u); uint32_t abm, abh; memcpy(&abm, ab, 4); memcpy(&abh, ab + 16, 4); const uint8_t *_ep; uint32_t _el; if ((abm & 0xffu) == CELL_ARRAY_BUFFER && (abm & FLAG_AB_RESIZABLE) == 0u && ept_resolve_buffer_ro(vm, abh, &_ep, &_el)) {{ *out_val = unpack_sv(cage, sv2); return 1; }} }} }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "            return 0;");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return {prefix}_try_mega_get(vm, cage, o, sh, ic, atom_id, out_val);");
    let _ = writeln!(out, "}}");

    let _ = writeln!(
        out,
        "static __attribute__((noinline, cold, unused)) int {prefix}_cold_pic_put_poly(VmState *vm, uint8_t *cage, uint32_t off, uint32_t sh, uint32_t ic, uint32_t atom_id, const Pic4 *pic, uint64_t val) {{"
    );
    let _ = writeln!(out, "    uint32_t ke = 0u, kd = 0u, sl = 0u, aux = 0u; int found = 0;");
    let _ = writeln!(out, "    for (int k = 0; k < 4; k++) {{");
    let _ = writeln!(out, "        if (pic->entries[k].shape_id == sh) {{ ke = pic->entries[k].kind_epoch; kd = ke & 0xffu; sl = pic->entries[k].slot; aux = pic->entries[k].aux_u32; found = 1; break; }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    if (!found && pic->entries[3].shape_id != 0u) {{");
    let _ = writeln!(out, "        uint32_t mkey = (vm->cur_module_id << 16) | atom_id;");
    let _ = writeln!(out, "        const MegaGetEntry *mp = &vm->mega_put[((sh * 2654435761u) ^ (mkey * 40503u)) & 1023u];");
    let _ = writeln!(out, "        if (mp->shape_id == sh && mp->mod_key == mkey) {{ ke = mp->kind_epoch; kd = ke & 0xffu; sl = mp->slot; aux = mp->aux_u32; found = 1; }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    if (!found) return 0;");
    let _ = writeln!(out, "    if (kd == PIC_OWN_INLINE || kd == PIC_OWN_OVERFLOW) {{");
    let _ = writeln!(out, "        uint32_t rsl = (kd == PIC_OWN_INLINE) ? sl : (aux + sl), sv;");
    let _ = writeln!(out, "        if (!try_pack_sv_fast(vm, cage, val, &sv)) return 0;");
    let _ = writeln!(out, "        if (rsl < ic) {{ memcpy(cage + off + 16 + (size_t)rsl * 4u, &sv, 4); check_write_barrier(vm, cage, off, sv); return 1; }}");
    let _ = writeln!(out, "        uint32_t ovf; memcpy(&ovf, cage + off + 8, 4);");
    let _ = writeln!(out, "        if (ovf != 0u) {{ uint32_t ovl; memcpy(&ovl, cage + ovf + 8, 4); if ((rsl - ic) < ovl) {{ memcpy(cage + ovf + 16 + (size_t)(rsl - ic) * 4u, &sv, 4); check_write_barrier(vm, cage, ovf, sv); return 1; }} }}");
    let _ = writeln!(out, "    }} else if (kd == PIC_ADD_INLINE && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu) && __builtin_expect(sl < ic, 1)) {{");
    let _ = writeln!(out, "        uint32_t sv; if (!try_pack_sv_fast(vm, cage, val, &sv)) return 0;");
    let _ = writeln!(out, "        uint8_t *o2 = cage + off; memcpy(o2 + 16 + (size_t)sl * 4u, &sv, 4); memcpy(o2 + 4, &aux, 4); check_write_barrier(vm, cage, off, sv); return 1;");
    let _ = writeln!(out, "    }} else if (kd == PIC_ADD_OVERFLOW && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "        return ibex_try_put_add_overflow(vm, cage, off, cage + off, ic, sl, aux, val);");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return 0;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, cold, unused)) int {prefix}_pic_get_synth_cell(const VmState *vm, const uint8_t *cage, const uint8_t *o, uint64_t ohdr, const Pic4 *pic, uint64_t *out_val) {{"
    );
    let _ = writeln!(out, "    uint32_t meta = (uint32_t)ohdr, kind = meta & 0xffu, synth = 0u;");
    let _ = writeln!(out, "    if (kind == CELL_ARRAY) {{");
    let _ = writeln!(out, "        uint32_t proto, props; memcpy(&proto, o + 8, 4); memcpy(&props, o + 16, 4);");
    let _ = writeln!(out, "        if (props != 0u) {{ if (inline_pic_get_own_props(cage, props, pic, out_val)) return 1; if (proto == vm->array_proto) {{ uint32_t psh; memcpy(&psh, cage + props + 4, 4); if (psh < 0x80000000u) synth = psh | 0x80000000u; }} }}");
    let _ = writeln!(out, "        else if (proto == vm->array_proto) synth = SYNTH_SHAPE_ARRAY;");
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
    let _ = writeln!(out, "    }} else if (kind == CELL_TYPED_ARRAY && (meta & (FLAG_TA_AUTO_LEN | FLAG_TA_CUSTOM_PROTO)) == 0u) {{");
    let _ = writeln!(out, "        uint32_t ab_off, props; memcpy(&ab_off, o + 8, 4); memcpy(&props, o + 32, 4);");
    let _ = writeln!(out, "        if (ab_off != 0u && props == 0u) {{ const uint8_t *ab = cage + ab_off; uint32_t abm, abh; memcpy(&abm, ab, 4); memcpy(&abh, ab + 16, 4); const uint8_t *_ep; uint32_t _el; if ((abm & 0xffu) == CELL_ARRAY_BUFFER && (abm & FLAG_AB_RESIZABLE) == 0u && ept_resolve_buffer_ro(vm, abh, &_ep, &_el)) synth = SYNTH_SHAPE_TYPED_ARRAY; }}");
    let _ = writeln!(out, "    }} else if (kind == CELL_ARRAY_BUFFER && (meta & FLAG_AB_SHARED) == 0u) {{");
    let _ = writeln!(out, "        uint32_t proto, props; memcpy(&proto, o + 12, 4); memcpy(&props, o + 24, 4); if (props == 0u && proto == vm->array_buffer_proto) synth = SYNTH_SHAPE_ARRAY_BUFFER;");
    let _ = writeln!(out, "    }} else if (kind == CELL_WEAKMAP) {{");
    let _ = writeln!(out, "        uint32_t proto, props; memcpy(&proto, o + 8, 4); memcpy(&props, o + 16, 4);");
    let _ = writeln!(out, "        if (props == 0u && proto == vm->weakmap_proto) synth = SYNTH_SHAPE_WEAKMAP;");
    let _ = writeln!(out, "    }} else if (kind == CELL_NATIVE_FN || kind == CELL_CLOSURE) {{");
    let _ = writeln!(out, "        uint32_t proto, props; memcpy(&proto, o + 8, 4); memcpy(&props, o + 16, 4);");
    let _ = writeln!(out, "        if (props != 0u) {{ if (inline_pic_get_own_props(cage, props, pic, out_val)) return 1; if (proto == vm->function_proto) {{ uint32_t psh; memcpy(&psh, cage + props + 4, 4); if (psh < 0x40000000u) synth = psh | 0x40000000u; }} }}");
    let _ = writeln!(out, "        else if (proto == vm->function_proto) synth = SYNTH_SHAPE_FUNCTION;");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return synth ? inline_pic_get_synth_cell(vm, cage, o, ohdr, synth, pic, out_val) : 0;");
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
    let _ = writeln!(out, "                    if (kd == PIC_OWN_INLINE || kd == PIC_OWN_OVERFLOW) {{");
    let _ = writeln!(out, "                        uint32_t rsl = (kd == PIC_OWN_INLINE) ? sl : (pic->entries[k].aux_u32 + sl);");
    let _ = writeln!(out, "                        return inline_read_own_slot(cage, o, ic, rsl, out_val);");
    let _ = writeln!(out, "                    }} else if (kd == PIC_PROTO_INLINE && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "                        uint32_t sv; memcpy(&sv, cage + pic->entries[k].aux_u32 + 16 + (size_t)sl * 4u, 4); *out_val = unpack_sv(cage, sv); return 1;");
    let _ = writeln!(out, "                    }} else if (kd == PIC_PROTO_OVERFLOW && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "                        uint32_t ovf, ovl, sv; memcpy(&ovf, cage + pic->entries[k].aux_u32 + 8, 4); if (ovf != 0u) {{ memcpy(&ovl, cage + ovf + 8, 4); if (sl < ovl) {{ memcpy(&sv, cage + ovf + 16 + (size_t)sl * 4u, 4); *out_val = unpack_sv(cage, sv); return 1; }} }}");
    let _ = writeln!(out, "                    }} else if (kd == PIC_ABSENT && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "                        *out_val = ETAG_UNDEFINED; return 1;");
    let _ = writeln!(out, "                    }} else if (kd == PIC_OWN_GETTER || (kd == PIC_PROTO_GETTER && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu))) {{");
    let _ = writeln!(out, "                        const uint8_t *h = (kd == PIC_OWN_GETTER) ? o : (cage + pic->entries[k].aux_u32);");
    let _ = writeln!(out, "                        uint32_t hm, acc_sv; memcpy(&hm, h, 4); uint32_t hic = hm >> 16;");
    let _ = writeln!(out, "                        if (sl < hic) {{ memcpy(&acc_sv, h + 16 + (size_t)sl * 4u, 4); }}");
    let _ = writeln!(out, "                        else {{ uint32_t ovf, ovl; memcpy(&ovf, h + 8, 4); if (ovf == 0u) return 0; memcpy(&ovl, cage + ovf + 8, 4); if (sl - hic >= ovl) return 0; memcpy(&acc_sv, cage + ovf + 16 + (size_t)(sl - hic) * 4u, 4); }}");
    let _ = writeln!(out, "                        if ((acc_sv & STAG_MASK) == STAG_CELL) {{");
    let _ = writeln!(out, "                            uint32_t gsv; memcpy(&gsv, cage + (acc_sv & ~7u) + 16, 4);");
    let _ = writeln!(out, "                            if (gsv == SV_UNDEFINED) {{ *out_val = ETAG_UNDEFINED; return 1; }}");
    let _ = writeln!(out, "                            if ((gsv & STAG_MASK) == STAG_OBJECT) {{ *out_val = PTAG_OBJECT | (uint64_t)(gsv & ~7u); return 2; }}");
    let _ = writeln!(out, "                        }}");
    let _ = writeln!(out, "                    }} else if (kd == PIC_DATAVIEW_BYTE_LEN && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "                        if (ic >= 3u) {{ uint32_t sv0, sv2; memcpy(&sv0, o + 16, 4); memcpy(&sv2, o + 24, 4); if ((sv0 & STAG_MASK) == STAG_OBJECT) {{ const uint8_t *ab = cage + (sv0 & ~7u); uint32_t abm, abh; memcpy(&abm, ab, 4); memcpy(&abh, ab + 16, 4); const uint8_t *_ep; uint32_t _el; if ((abm & 0xffu) == CELL_ARRAY_BUFFER && (abm & FLAG_AB_RESIZABLE) == 0u && ept_resolve_buffer_ro(vm, abh, &_ep, &_el)) {{ *out_val = unpack_sv(cage, sv2); return 1; }} }} }}");
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                    return 0;");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "            return {prefix}_try_mega_get(vm, cage, o, sh, ic, atom_id, out_val);");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "        return {prefix}_pic_get_synth_cell(vm, cage, o, hdr, pic, out_val);");
    let _ = writeln!(out, "    }} else if ((ov & PTAG_MASK) == PTAG_STRING) {{");
    let _ = writeln!(out, "        return inline_pic_get_proto_synth(vm, cage, SYNTH_SHAPE_STRING, pic, out_val);");
    let _ = writeln!(out, "    }} else if (ov < FIRST_TAG_BITS) {{");
    let _ = writeln!(out, "        return inline_pic_get_proto_synth(vm, cage, SYNTH_SHAPE_NUMBER, pic, out_val);");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return 0;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int {prefix}_try_put_arr_len(uint8_t *cage, uint8_t *o, uint64_t hdr, const Pic4 *pic, uint64_t val) {{"
    );
    let _ = writeln!(out, "    uint32_t meta = (uint32_t)hdr;");
    let _ = writeln!(out, "    if ((meta & (FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) != 0u || (meta >> 16) > 1u || val >= FIRST_TAG_BITS) return 0;");
    let _ = writeln!(out, "    uint32_t props; memcpy(&props, o + 16, 4);");
    let _ = writeln!(out, "    if (props != 0u || pic->entries[0].shape_id != SYNTH_SHAPE_ARRAY || (pic->entries[0].kind_epoch & 0xffu) != PIC_ARRAY_LEN_PUT) return 0;");
    let _ = writeln!(out, "    double nd = u64_to_f64(val); uint32_t clen = (uint32_t)(hdr >> 32);");
    let _ = writeln!(out, "    if (nd < 0.0 || nd > (double)clen || (double)(uint32_t)nd != nd) return 0;");
    let _ = writeln!(out, "    uint32_t nlen = (uint32_t)nd; uint32_t st; memcpy(&st, o + 12, 4);");
    let _ = writeln!(out, "    if (st != 0u) {{ uint8_t *stp = cage + st; uint32_t sc, sl; memcpy(&sc, stp + 4, 4); memcpy(&sl, stp + 8, 4); if (sl > sc) return 0; if (nlen < sl) {{ if ((meta >> 16) != 0u) {{ if (sl - nlen > 64u) return 0; uint32_t emp = SV_EMPTY; for (uint32_t _i = nlen; _i < sl; _i++) memcpy(stp + 16 + (size_t)_i * 4u, &emp, 4); }} memcpy(stp + 8, &nlen, 4); }} }}");
    let _ = writeln!(out, "    memcpy(o + 4, &nlen, 4); return 1;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int {prefix}_compact_put_by_id(VmState *vm, uint8_t *cage, uint64_t ov, uint64_t val, uint32_t atom_id, const Pic4 *pic) {{"
    );
    let _ = writeln!(out, "    if (__builtin_expect((ov & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;");
    let _ = writeln!(out, "    uint32_t off = (uint32_t)ov; uint8_t *o = cage + off; uint64_t hdr; memcpy(&hdr, o, 8);");
    let _ = writeln!(out, "    uint32_t kind = (uint32_t)hdr & 0xffu;");
    let _ = writeln!(out, "    if (__builtin_expect(kind != CELL_OBJECT, 0)) {{");
    let _ = writeln!(out, "        return (kind == CELL_ARRAY) ? {prefix}_try_put_arr_len(cage, o, hdr, pic, val) : 0;");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    uint32_t sh = (uint32_t)(hdr >> 32), ic = ((uint32_t)hdr) >> 16;");
    let _ = writeln!(out, "    uint32_t ke = 0u, kd = 0u, sl = 0u, aux = 0u; int found = 0;");
    let _ = writeln!(out, "    for (int k = 0; k < 4; k++) {{");
    let _ = writeln!(out, "        if (pic->entries[k].shape_id == sh) {{ ke = pic->entries[k].kind_epoch; kd = ke & 0xffu; sl = pic->entries[k].slot; aux = pic->entries[k].aux_u32; found = 1; break; }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    if (!found && pic->entries[3].shape_id != 0u) {{");
    let _ = writeln!(out, "        uint32_t mkey = (vm->cur_module_id << 16) | atom_id;");
    let _ = writeln!(out, "        const MegaGetEntry *mp = &vm->mega_put[((sh * 2654435761u) ^ (mkey * 40503u)) & 1023u];");
    let _ = writeln!(out, "        if (mp->shape_id == sh && mp->mod_key == mkey) {{ ke = mp->kind_epoch; kd = ke & 0xffu; sl = mp->slot; aux = mp->aux_u32; found = 1; }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    if (!found) return 0;");
    let _ = writeln!(out, "    uint32_t sv;");
    let _ = writeln!(out, "    if (kd == PIC_OWN_INLINE || kd == PIC_OWN_OVERFLOW) {{");
    let _ = writeln!(out, "        uint32_t rsl = (kd == PIC_OWN_INLINE) ? sl : (aux + sl);");
    let _ = writeln!(out, "        if (!try_pack_sv_fast(vm, cage, val, &sv)) return 0;");
    let _ = writeln!(out, "        if (rsl < ic) {{ memcpy(o + 16 + (size_t)rsl * 4u, &sv, 4); check_write_barrier(vm, cage, off, sv); return 1; }}");
    let _ = writeln!(out, "        uint32_t ovf; memcpy(&ovf, o + 8, 4);");
    let _ = writeln!(out, "        if (ovf != 0u) {{ uint32_t ovl; memcpy(&ovl, cage + ovf + 8, 4); if ((rsl - ic) < ovl) {{ memcpy(cage + ovf + 16 + (size_t)(rsl - ic) * 4u, &sv, 4); check_write_barrier(vm, cage, ovf, sv); return 1; }} }}");
    let _ = writeln!(out, "    }} else if (kd == PIC_ADD_INLINE && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu) && __builtin_expect(sl < ic, 1)) {{");
    let _ = writeln!(out, "        if (!try_pack_sv_fast(vm, cage, val, &sv)) return 0;");
    let _ = writeln!(out, "        memcpy(o + 16 + (size_t)sl * 4u, &sv, 4); memcpy(o + 4, &aux, 4); check_write_barrier(vm, cage, off, sv); return 1;");
    let _ = writeln!(out, "    }} else if (kd == PIC_ADD_OVERFLOW && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "        return ibex_try_put_add_overflow(vm, cage, off, o, ic, sl, aux, val);");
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
    let _ = writeln!(out, "                    if (st != 0u) {{");
    let _ = writeln!(out, "                        if (ek == 0u) {{ uint32_t dl; memcpy(&dl, cage + st + 8, 4); if (idx < dl) {{ double dv; memcpy(&dv, cage + st + 16 + (size_t)idx * 8u, 8); *out_val = f64_to_u64(dv); return 1; }} }}");
    let _ = writeln!(out, "                        else {{ uint32_t sl; memcpy(&sl, cage + st + 8, 4); if (idx < sl) {{ uint32_t sv; memcpy(&sv, cage + st + 16 + (size_t)idx * 4u, 4); if (sv != SV_EMPTY) {{ *out_val = unpack_sv(cage, sv); return 1; }} }} }}");
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                }} else if (k == CELL_TYPED_ARRAY && idx < len) {{");
    let _ = writeln!(out, "                    if (inline_ta_get(vm, cage, o, m, idx, out_val)) return 1;");
    let _ = writeln!(out, "                }} else if (k == CELL_OBJECT && (m & FLAG_OBJ_NON_CONFIG) != 0u && idx < 8u) {{");
    let _ = writeln!(out, "                    for (uint32_t _ak = idx + 1u; _ak <= 8u; _ak++) {{ if (vm->args_shapes[_ak] == len) {{ if (idx < (m >> 16)) {{ uint32_t sv; memcpy(&sv, o + 16 + (size_t)idx * 4u, 4); *out_val = unpack_sv(cage, sv); return 1; }} break; }} }}");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "                if (k == CELL_OBJECT && idx < 0x7fff0000u) {{ const ByValEntry *be = inline_by_val_lookup_raw_2way(vm->by_val_get, len, 0x80000000u | idx); if (be != NULL) return inline_by_val_get_read(cage, o, m >> 16, be, out_val); }}");
    let _ = writeln!(out, "                if (k == CELL_ARRAY && (m & FLAG_ARRAY_HAS_INDEX_PROPS) == 0u && (m >> 16) <= 2u && vm->array_push_clean_epoch == vm->proto_epoch) {{ uint32_t apr, apo; memcpy(&apr, o + 8, 4); memcpy(&apo, o + 16, 4); if (apr == vm->array_proto && apo == 0u) {{ *out_val = ETAG_UNDEFINED; return 1; }} }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "        if (ibex_try_get_by_val_int_fast(vm, cage, ov, kv, out_val)) return 1;");
    // @ref LLP 0007.023#24-aot-inline_prim_to_f64--inline-mathminmax--density-weighted---aot-select-auto-num_optrs-emitrs-dispatch_fast_inlineh-selectrs — AOT PTAG_STRING[idx] fast path
    let _ = writeln!(out, "    }} else if (((ov & PTAG_MASK) == PTAG_STRING) & (kv < UINT64_C(0x41e0000000000000))) {{");
    let _ = writeln!(out, "        double kd = u64_to_f64(kv); int32_t si = (int32_t)kd;");
    let _ = writeln!(out, "        if ((double)si == kd) {{");
    let _ = writeln!(out, "            uint32_t idx = (uint32_t)si; const uint8_t *sc = cage + (uint32_t)ov; uint32_t sm; memcpy(&sm, sc, 4);");
    let _ = writeln!(out, "            const uint8_t *sd; uint32_t sl, sb;");
    let _ = writeln!(out, "            if (str_raw_view(vm, cage, sc, sm, &sd, &sl, &sb)) {{");
    let _ = writeln!(out, "                if (idx < sl) {{");
    let _ = writeln!(out, "                    uint16_t cu; if ((sm & FLAG_TWO_BYTE) == 0u) cu = sd[idx]; else memcpy(&cu, sd + (size_t)idx * 2u, 2);");
    let _ = writeln!(out, "                    if (cu < 128u) {{ uint32_t cp = vm->ascii_chars[cu]; if (cp != 0u) {{ *out_val = PTAG_STRING | (uint64_t)cp; return 1; }} }}");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }} else if (((ov & PTAG_MASK) == PTAG_OBJECT) & ((kv & PTAG_MASK) == PTAG_STRING)) {{");
    let _ = writeln!(out, "        const uint8_t *o = cage + (uint32_t)ov; uint32_t m; memcpy(&m, o, 4);");
    let _ = writeln!(out, "        if ((m & 0xffu) == CELL_OBJECT) {{");
    let _ = writeln!(out, "            uint32_t sh; memcpy(&sh, o + 4, 4); uint32_t kp = (uint32_t)kv;");
    let _ = writeln!(out, "            const ByValEntry *be = inline_by_val_lookup_2way(vm, (uint8_t *)cage, vm->by_val_get, sh, kp);");
    let _ = writeln!(out, "            if (be != NULL) {{ return inline_by_val_get_read(cage, o, m >> 16, be, out_val); }}");
    let _ = writeln!(out, "        }} else if ((m & 0xffu) == CELL_ARRAY) {{");
    let _ = writeln!(out, "            uint32_t idx; if (parse_ascii_arr_idx(vm, cage, kv, &idx)) {{ uint32_t len; memcpy(&len, o + 4, 4); if (idx < len) {{ uint32_t st; memcpy(&st, o + 12, 4); if (st != 0u) {{ uint32_t sl; memcpy(&sl, cage + st + 8, 4); if (idx < sl) {{ if ((m >> 16) == 0u) {{ double dv; memcpy(&dv, cage + st + 16 + (size_t)idx * 8u, 8); *out_val = f64_to_u64(dv); return 1; }} else {{ uint32_t sv; memcpy(&sv, cage + st + 16 + (size_t)idx * 4u, 4); if (sv != SV_EMPTY) {{ *out_val = unpack_sv(cage, sv); return 1; }} }} }} }} }} }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }} else if (((ov & PTAG_MASK) == PTAG_OBJECT) & ((kv & ETAG_MASK) == ETAG_SYMBOL)) {{");
    let _ = writeln!(out, "        uint32_t sym_id = (uint32_t)kv; if (sym_id < 0x7fffffffu) {{");
    let _ = writeln!(out, "            const uint8_t *o = cage + (uint32_t)ov; uint64_t hdr; memcpy(&hdr, o, 8); uint32_t m = (uint32_t)hdr, k = m & 0xffu, mk = sym_id | 0x80000000u;");
    let _ = writeln!(out, "            if (k == CELL_OBJECT) {{ uint32_t sh = (uint32_t)(hdr >> 32); if (__builtin_expect(sh == vm->iter_obj_shape && sh != 0u, 0)) {{ uint32_t ipr; memcpy(&ipr, o + 12, 4); return (ipr != 0u && ipr < 0x40000000u) && {prefix}_try_mega_get_key(vm, cage, NULL, 0x80000000u | ipr, 0u, mk, out_val) == 1; }} return {prefix}_try_mega_get_key(vm, cage, o, sh, m >> 16, mk, out_val) == 1; }}");
    let _ = writeln!(out, "            else if (k == CELL_ARRAY) {{ uint32_t pr, po; memcpy(&pr, o + 8, 4); memcpy(&po, o + 16, 4); if (po == 0u && pr == vm->array_proto) return {prefix}_try_mega_get_key(vm, cage, NULL, SYNTH_SHAPE_ARRAY, 0u, mk, out_val) == 1; }}");
    let _ = writeln!(out, "            else if (k == CELL_MAP) {{ uint32_t pr, po; memcpy(&pr, o + 8, 4); memcpy(&po, o + 16, 4); if (po == 0u && pr != 0u) {{ uint32_t s = (pr == vm->map_proto) ? SYNTH_SHAPE_MAP : (pr < 0x3fffff00u ? (0xc0000000u | pr) : 0u); if (s != 0u) return {prefix}_try_mega_get_key(vm, cage, NULL, s, 0u, mk, out_val) == 1; }} }}");
    let _ = writeln!(out, "            else if (k == CELL_SET) {{ uint32_t pr, po; memcpy(&pr, o + 8, 4); memcpy(&po, o + 16, 4); if (po == 0u && pr != 0u) {{ uint32_t s = (pr == vm->set_proto) ? SYNTH_SHAPE_SET : (pr < 0x3fffff00u ? (0xc0000001u | pr) : 0u); if (s != 0u) return {prefix}_try_mega_get_key(vm, cage, NULL, s, 0u, mk, out_val) == 1; }} }}");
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
    let _ = writeln!(out, "                if (k == CELL_ARRAY && idx < len && (m & (FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) == 0u) {{");
    let _ = writeln!(out, "                    uint32_t st; memcpy(&st, o + 12, 4); uint16_t ek = (uint16_t)(m >> 16);");
    let _ = writeln!(out, "                    if (st != 0u) {{");
    let _ = writeln!(out, "                        if (ek == 0u && vv < FIRST_TAG_BITS) {{ uint32_t dl; memcpy(&dl, cage + st + 8, 4); if (idx < dl) {{ double dv = u64_to_f64(vv); memcpy(cage + st + 16 + (size_t)idx * 8u, &dv, 8); return 1; }} }}");
    let _ = writeln!(out, "                        else if (ek == 1u || ek == 2u) {{ if (inline_arr_sv_put_fast(vm, cage, o, ek, st, idx, vv)) return 1; }}");
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                }} else if (k == CELL_ARRAY && idx == len && (m & (FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) == 0u) {{");
    let _ = writeln!(out, "                    if (ibex_try_put_arr_append(vm, cage, (uint32_t)ov, o, m, len, vv)) return 1;");
    let _ = writeln!(out, "                }} else if (k == CELL_TYPED_ARRAY && idx < len) {{");
    let _ = writeln!(out, "                    if (inline_ta_put(vm, cage, o, m, idx, vv)) return 1;");
    let _ = writeln!(out, "                }} else if (k == CELL_OBJECT && idx < 0x7fff0000u) {{");
    let _ = writeln!(out, "                    const ByValEntry *be = inline_by_val_lookup_raw_2way(vm->by_val_put, len, 0x80000000u | idx); if (be != NULL && inline_by_val_put_apply(vm, cage, (uint32_t)ov, o, m, be, vv)) return 1;");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "        if (ibex_try_put_by_val_int_fast(vm, cage, ov, kv, vv)) return 1;");
    let _ = writeln!(out, "    }} else if (((ov & PTAG_MASK) == PTAG_OBJECT) & ((kv & PTAG_MASK) == PTAG_STRING)) {{");
    let _ = writeln!(out, "        uint32_t off = (uint32_t)ov; uint8_t *o = cage + off; uint32_t m; memcpy(&m, o, 4);");
    let _ = writeln!(out, "        if ((m & (0xffu | FLAG_FROZEN)) == CELL_OBJECT) {{");
    let _ = writeln!(out, "            uint32_t sh; memcpy(&sh, o + 4, 4); uint32_t kp = (uint32_t)kv;");
    let _ = writeln!(out, "            const ByValEntry *be = inline_by_val_lookup_2way(vm, cage, vm->by_val_put, sh, kp);");
    let _ = writeln!(out, "            if (be != NULL && inline_by_val_put_apply(vm, cage, off, o, m, be, vv)) return 1;");
    let _ = writeln!(out, "        }} else if ((m & 0xffu) == CELL_ARRAY && (m & (FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) == 0u) {{");
    let _ = writeln!(out, "            uint32_t idx; if (parse_ascii_arr_idx(vm, cage, kv, &idx)) {{ uint32_t len; memcpy(&len, o + 4, 4); if (idx < len) {{ uint32_t st; memcpy(&st, o + 12, 4); if (st != 0u) {{ uint16_t ek = (uint16_t)(m >> 16); if (ek == 0u && vv < FIRST_TAG_BITS) {{ uint32_t dl; memcpy(&dl, cage + st + 8, 4); if (idx < dl) {{ double dv = u64_to_f64(vv); memcpy(cage + st + 16 + (size_t)idx * 8u, &dv, 8); return 1; }} }} else if (ek == 1u || ek == 2u) {{ if (inline_arr_sv_put_fast(vm, cage, o, ek, st, idx, vv)) return 1; }} }} }} }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }} else if (((ov & PTAG_MASK) == PTAG_OBJECT) & ((kv & ETAG_MASK) == ETAG_SYMBOL)) {{");
    let _ = writeln!(out, "        uint32_t sym_id = (uint32_t)kv; if (sym_id < 0x7fffffffu) {{ uint32_t off = (uint32_t)ov; uint8_t *o = cage + off; uint64_t hdr; memcpy(&hdr, o, 8); uint32_t m = (uint32_t)hdr; if ((m & 0xffu) == CELL_OBJECT && inline_mega_put_key(vm, cage, off, o, m, (uint32_t)(hdr >> 32), sym_id | 0x80000000u, vv)) return 1; }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return 0;");
    let _ = writeln!(out, "}}\n");

    let _ = writeln!(
        out,
        "static __attribute__((always_inline)) inline void {prefix}_fill_undef(uint64_t *dst, uint32_t from, uint32_t to) {{"
    );
    let _ = writeln!(out, "    if (from >= to) return;");
    let _ = writeln!(out, "    uint32_t n = to - from; uint64_t *p = dst + from; uint64_t u = ETAG_UNDEFINED;");
    let _ = writeln!(out, "    while (n >= 8u) {{ p[0]=u; p[1]=u; p[2]=u; p[3]=u; p[4]=u; p[5]=u; p[6]=u; p[7]=u; p += 8; n -= 8u; __asm__ volatile(\"\" : \"+r\"(p) : : \"memory\"); }}");
    let _ = writeln!(out, "    switch (n) {{ case 7: p[6]=u; /* fallthrough */ case 6: p[5]=u; /* fallthrough */ case 5: p[4]=u; /* fallthrough */ case 4: p[3]=u; /* fallthrough */ case 3: p[2]=u; /* fallthrough */ case 2: p[1]=u; /* fallthrough */ case 1: p[0]=u; /* fallthrough */ default: break; }}");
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
        let _ = writeln!(out, "                if (__builtin_expect({prefix}_IS_LEAF(cfid) && argc <= 3u && vm->fuel_budget_left > 1u && vm->aot_depth < IBEX_AOT_MAX_DEPTH && fp + 1 < vm->frames_end && (size_t)(vm->reg_stack_end - (fp->regs + fp->num_regs)) >= 24u, 0)) {{");
        let _ = writeln!(out, "                    uint64_t a0 = argc >= 1u ? args[0] : ETAG_UNDEFINED, a1 = argc >= 2u ? args[1] : ETAG_UNDEFINED, a2 = argc >= 3u ? args[2] : ETAG_UNDEFINED;");
        let _ = writeln!(out, "                    if ({prefix}_dispatch_fast_leaf(vm, cage, cfid, (uint32_t)cv, tv, a0, a1, a2, out_ret)) {{ vm->fuel_budget_left -= 1u; return DISPATCH_OK; }}");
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
    let _ = writeln!(out, "                    {prefix}_fill_undef(nr, argc, nregs);");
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
    let _ = writeln!(out, "                    else {{ cst = ibex_aot_dispatch_interpreted(vm, nxt, cfid, out_ret); }}");
    let _ = writeln!(out, "                    if (__builtin_expect(cst != DISPATCH_BUDGET, 1)) vm->fp = fp;");
    let _ = writeln!(out, "                    return cst;");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }} else if (kind == CELL_NATIVE_FN && argc <= 4u) {{");
    let _ = writeln!(out, "            uint32_t nbid = (uint32_t)(cw0 >> 32);");
    let _ = writeln!(out, "            if (nbid == 7u) {{ if (ibex_try_call_cap_fast(vm, cl, cw0, args, argc, out_ret)) return DISPATCH_OK; }}");
    let _ = writeln!(out, "            else if ((nbid >= 424u && nbid <= 431u) || (nbid >= 434u && nbid <= 441u)) {{ if (ibex_try_call_dataview_fast(vm, cage, nbid, tv, args, argc, out_ret)) return DISPATCH_OK; }}");
    let _ = writeln!(out, "            else if (nbid != 459u && argc <= 3u) {{ if (ibex_try_call_native_fast(vm, cage, nbid, tv, args, argc, out_ret)) return DISPATCH_OK; }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    vm->fp = fp; vm->cur_ip = fm->code + pc;");
    let _ = writeln!(out, "    *out_ret = ibex_aot_call_native_or_hof(vm, cv, tv, args, argc);");
    let _ = writeln!(out, "    return vm->status;");
    let _ = writeln!(out, "}}\n");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, cold, unused)) int32_t {prefix}_compact_get_id_slow(VmState *vm, CallFrame *fp, FuncExecMeta *fm, uint32_t pc, uint32_t post_pc, uint64_t ov, uint16_t atom, Pic4 *pic, uint8_t dst, int gk, uint64_t *io_cr) {{"
    );
    let _ = writeln!(out, "    if (gk == 2) {{");
    let _ = writeln!(out, "        return {prefix}_compact_call(vm, fp, fm, pc, post_pc, *io_cr, ov, NULL, 0u, dst, io_cr);");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    *io_cr = ibex_slow_get_by_id(vm, ov, atom, pic);");
    let _ = writeln!(out, "    return vm->status;");
    let _ = writeln!(out, "}}\n");
    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int32_t {prefix}_compact_construct(VmState *vm, CallFrame *fp, FuncExecMeta *fm, uint32_t pc, uint32_t post_pc, uint64_t cv, const uint64_t *args, uint32_t argc, uint8_t dst, uint64_t *out_ret) {{"
    );
    let _ = writeln!(out, "    (void)pc; uint8_t *cage = vm->cage_base;");
    let _ = writeln!(out, "    if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + 64u <= vm->nursery_end && (cv & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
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
    let _ = writeln!(out, "                        if (__builtin_expect(cfid < vm->num_funcs && vm->funcs[cfid].code != NULL && (vm->funcs[cfid].flags & FUNC_FLAG_NON_CONSTRUCTOR_MASK) == 0u && vm->aot_depth < IBEX_AOT_MAX_DEPTH, 1)) {{");
    let _ = writeln!(out, "                            FuncExecMeta *cfm = &vm->funcs[cfid];");
    let _ = writeln!(out, "                            CallFrame *nxt = fp + 1; uint64_t *nr = fp->regs + fp->num_regs; uint16_t nregs = cfm->num_regs;");
    let _ = writeln!(out, "                            uint16_t fregs = argc > (uint32_t)nregs ? (uint16_t)argc : nregs;");
    let _ = writeln!(out, "                            if (__builtin_expect(nxt < vm->frames_end && (size_t)(vm->reg_stack_end - nr) >= (size_t)fregs, 1)) {{");
    let _ = writeln!(out, "                                uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + 64u; uint8_t *inst = cage + off;");
    let _ = writeln!(out, "                                uint64_t iw0 = (uint64_t)(CELL_OBJECT | (12u << 16)) | ((uint64_t)ish << 32), iw1 = ((uint64_t)(uint32_t)proto_v) << 32;");
    let _ = writeln!(out, "                                uint64_t emp2 = (uint64_t)SV_EMPTY | ((uint64_t)SV_EMPTY << 32);");
    let _ = writeln!(out, "                                memcpy(inst, &iw0, 8); memcpy(inst + 8, &iw1, 8); memcpy(inst + 16, &emp2, 8); memcpy(inst + 24, &emp2, 8); memcpy(inst + 32, &emp2, 8); memcpy(inst + 40, &emp2, 8); memcpy(inst + 48, &emp2, 8); memcpy(inst + 56, &emp2, 8);");
    let _ = writeln!(out, "                                for (uint32_t i = 0; i < argc; i++) nr[i] = args[i];");
    let _ = writeln!(out, "                                {prefix}_fill_undef(nr, argc, nregs);");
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
    let _ = writeln!(out, "                                else {{ cst = ibex_aot_dispatch_interpreted(vm, nxt, cfid, out_ret); }}");
    let _ = writeln!(out, "                                if (__builtin_expect(cst != DISPATCH_BUDGET, 1)) vm->fp = fp;");
    let _ = writeln!(out, "                                if (__builtin_expect(cst == DISPATCH_OK && ((*out_ret) & PTAG_MASK) != PTAG_OBJECT, 0)) {{ if (__builtin_expect((cfm->flags & FUNC_FLAG_DERIVED_CTOR) != 0u, 0)) {{ vm->cur_ip = fm->code + pc; ibex_slow_derived_ctor_bad_ret(vm, *out_ret); return DISPATCH_THROW; }} *out_ret = nxt->this_val; }}");
    let _ = writeln!(out, "                                return cst;");
    let _ = writeln!(out, "                            }}");
    let _ = writeln!(out, "                        }}");
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    // @ref LLP 0007.023#24-aot-inline_prim_to_f64--inline-mathminmax--density-weighted---aot-select-auto-num_optrs-emitrs-dispatch_fast_inlineh-selectrs — AOT C native construct fast paths
    let _ = writeln!(out, "        }} else if ((uint8_t)cw0 == CELL_NATIVE_FN) {{");
    let _ = writeln!(out, "            uint32_t nbid = (uint32_t)(cw0 >> 32);");
    let _ = writeln!(out, "            if (argc == 1u && nbid == 30u && inline_try_array_ctor_fast(vm, cage, args, 1u, out_ret)) return DISPATCH_OK;");
    let _ = writeln!(out, "            if ((nbid == 230u || nbid == 210u || nbid == 220u) && argc <= 1u && ibex_try_construct_coll_fast(vm, cage, nbid, args, argc, out_ret)) return DISPATCH_OK;");
    let _ = writeln!(out, "            if (argc == 1u && nbid == 220u && ibex_try_new_set_from_array_fast(vm, cage, args[0], out_ret)) return DISPATCH_OK;");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    *out_ret = ibex_slow_construct(vm, cv, args, argc);");
    let _ = writeln!(out, "    return vm->status;");
    let _ = writeln!(out, "}}\n");
}

/// Analyze `fa` for intra-basic-block Same-Object `GetById` Shape CSE opportunities.
pub(crate) fn plan_get_by_id_cse(
    fa: &FuncAnalysis,
    compact_ics: bool,
    feedback: Option<&PgoFeedback>,
) -> GetByIdCsePlan {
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
            DecodedOp::GetById { dst, obj, ic, .. } => {
                let fb_cold = matches!(
                    feedback.and_then(|fb| fb.ic_kind(fa.fn_id, ic)),
                    Some(IcFeedbackKind::Cold)
                );
                if !fb_cold {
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
            | DecodedOp::CallThis0 { .. }
            | DecodedOp::CallThis1 { .. }
            | DecodedOp::CallThis2 { .. }
            | DecodedOp::CallProp0 { .. }
            | DecodedOp::CallProp1 { .. }
            | DecodedOp::CallProp2 { .. }
            | DecodedOp::Construct { .. }
            | DecodedOp::CallBuiltin { .. }
            | DecodedOp::PutById { .. }
            | DecodedOp::PutGlobalById { .. }
            | DecodedOp::PutByVal { .. }
            | DecodedOp::PutByIdx { .. }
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
            | DecodedOp::ThrowError { .. }
            | DecodedOp::IterOpen { .. }
            | DecodedOp::IterNext { .. }
            | DecodedOp::IterClose { .. }
            | DecodedOp::DefineOwn { .. }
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

/// Emit the PGO-specialized (or default 2-entry `PIC_OWN_INLINE`) fast probe + outlined cold helper.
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
        Some(IcFeedbackKind::PolyOwnInline) => {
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
        Some(IcFeedbackKind::MonoProtoInline) => {
            let _ = writeln!(out, "              if (__builtin_expect(_pic->entries[0].shape_id == _sh && (_pic->entries[0].kind_epoch & 0xffu) == PIC_PROTO_INLINE && (_pic->entries[0].kind_epoch >> 8) == (vm->proto_epoch & 0x00ffffffu), 1)) {{");
            let _ = writeln!(out, "                  uint32_t _sv; memcpy(&_sv, cage + _pic->entries[0].aux_u32 + 16 + (size_t)_pic->entries[0].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
            let _ = writeln!(out, "              }} else {{");
        }
        Some(IcFeedbackKind::MonoOwnOverflow) => {
            let _ = writeln!(out, "              if (__builtin_expect(_pic->entries[0].shape_id == _sh && (_pic->entries[0].kind_epoch & 0xffu) == PIC_OWN_OVERFLOW && _ic == _pic->entries[0].aux_u32, 1)) {{");
            let _ = writeln!(out, "                  uint32_t _ovf; memcpy(&_ovf, _o + 8, 4); if (__builtin_expect(_ovf != 0u, 1)) {{ uint32_t _ovl; memcpy(&_ovl, cage + _ovf + 8, 4); if (__builtin_expect(_pic->entries[0].slot < _ovl, 1)) {{ uint32_t _sv; memcpy(&_sv, cage + _ovf + 16 + (size_t)_pic->entries[0].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1; }} }}");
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
    let is_cold = matches!(fb_kind, Some(IcFeedbackKind::Cold));
    if ctx.compact_ics || is_cold {
        // @ref LLP 0007.006#1-aot-inline-leaf-calls-monomorphic-getbyid-and-ctz-dead-register-clearing — inline monomorphic GetById entries[0] probe
        if ctx.compact_ics && !ctx.use_ool_helpers && !is_cold {
            let _ = writeln!(out, "    {{ uint64_t _cr = ETAG_UNDEFINED; int _gk = 0;");
            let _ = writeln!(out, "      if (__builtin_expect((r{obj} & PTAG_MASK) == PTAG_OBJECT, 1)) {{ const uint8_t *_o = cage + (uint32_t)r{obj}; uint64_t _hdr; memcpy(&_hdr, _o, 8); uint32_t _sh = (uint32_t)(_hdr >> 32); if (__builtin_expect(((uint32_t)_hdr & 0xffu) == CELL_OBJECT && ics[{ic}u].entries[0].shape_id == _sh && _sh != 0u && (ics[{ic}u].entries[0].kind_epoch & 0xffu) == PIC_OWN_INLINE, 1)) {{ uint32_t _sl = ics[{ic}u].entries[0].slot; if (__builtin_expect(_sl < (((uint32_t)_hdr >> 16) & 0xffffu), 1)) {{ uint32_t _sv; memcpy(&_sv, _o + 16u + (size_t)_sl * 4u, 4); _cr = unpack_sv(cage, _sv); _gk = 1; }} }} }}");
            let _ = writeln!(out, "      if (__builtin_expect(!_gk, 0)) {{ _gk = {prefix}_compact_get_by_id(vm, cage, r{obj}, {atom}u, &ics[{ic}u], &_cr); }}");
        } else {
            let _ = writeln!(out, "    {{ uint64_t _cr = ETAG_UNDEFINED; int _gk = {prefix}_compact_get_by_id(vm, cage, r{obj}, {atom}u, &ics[{ic}u], &_cr);");
        }
        let _ = write!(out, "      if (__builtin_expect(_gk != 1, 0)) {{ ");
        ctx.spill(out, live_after, pc);
        let _ = writeln!(out, " int32_t _cst = {prefix}_compact_get_id_slow(vm, fp, fm, {pc}u, {post_pc}u, r{obj}, {atom}u, &ics[{ic}u], {dst}u, _gk, &_cr);");
        let _ = writeln!(out, "          if (__builtin_expect(_cst == DISPATCH_BUDGET, 0)) return DISPATCH_BUDGET;");
        let _ = writeln!(out, "          RELOAD_BUDGET(); if (__builtin_expect(_cst != DISPATCH_OK, 0)) {{ if (_cst == DISPATCH_THROW) {{ AOT_THROW_AT({pc}u); }} SAVE_BUDGET(); return _cst; }}");
        let _ = write!(out, "          ");
        ctx.reload(out, live_after);
        crate::dataview_opt::emit_dv_invalidate(out, &ctx.dv_plan, inst_idx);
        crate::num_opt::emit_glicm_invalidate(out, &ctx.glicm_plan, inst_idx);
        crate::ta_opt::emit_ta_invalidate(out, &ctx.ta_plan, inst_idx);
        let mask = ctx.cse.active_slots_at[inst_idx];
        if mask != 0 {
            let mut m = mask;
            while m != 0 {
                let s = m.trailing_zeros();
                m &= m - 1;
                let _ = write!(out, " _cse_hdr_{s} = 0u;");
            }
        }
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
            let _ = writeln!(out, "          uint32_t _kind = (uint32_t)_hdr & 0xffu;");
            let _ = writeln!(out, "          if (__builtin_expect(_kind == CELL_OBJECT, 1)) {{");
            let _ = writeln!(out, "              uint32_t _sh = (uint32_t)(_hdr >> 32), _ic = ((uint32_t)_hdr) >> 16;");
            let _ = writeln!(out, "              Pic4 *_pic = &ics[{ic}u];");
            emit_pic_get_probe(out, prefix, dst, atom, fb_kind);
            let _ = writeln!(out, "              if (__builtin_expect(_hit == 1, 1)) {{ _cse_o_{slot} = _o; _cse_hdr_{slot} = _hdr; }}");
            let _ = writeln!(out, "          }} else {{");
            let _ = writeln!(out, "              uint64_t _sv_out = ETAG_UNDEFINED;");
            let _ = writeln!(out, "              if ({prefix}_pic_get_synth_cell(vm, cage, _o, _hdr, &ics[{ic}u], &_sv_out)) {{ r{dst} = _sv_out; _hit = 1; }}");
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
            emit_pic_get_probe(out, prefix, dst, atom, fb_kind);
            let _ = writeln!(out, "      }}");
        }
        None => {
            let _ = writeln!(out, "      if (__builtin_expect((r{obj} & PTAG_MASK) == PTAG_OBJECT, 1)) {{");
            let _ = writeln!(out, "          uint8_t *_o = cage + (uint32_t)r{obj}; uint64_t _hdr; memcpy(&_hdr, _o, 8);");
            let _ = writeln!(out, "          uint32_t _kind = (uint32_t)_hdr & 0xffu;");
            let _ = writeln!(out, "          if (__builtin_expect(_kind == CELL_OBJECT, 1)) {{");
            let _ = writeln!(out, "              uint32_t _sh = (uint32_t)(_hdr >> 32), _ic = ((uint32_t)_hdr) >> 16;");
            let _ = writeln!(out, "              Pic4 *_pic = &ics[{ic}u];");
            emit_pic_get_probe(out, prefix, dst, atom, fb_kind);
            let _ = writeln!(out, "          }} else {{");
            let _ = writeln!(out, "              uint64_t _sv_out = ETAG_UNDEFINED;");
            let _ = writeln!(out, "              if ({prefix}_pic_get_synth_cell(vm, cage, _o, _hdr, &ics[{ic}u], &_sv_out)) {{ r{dst} = _sv_out; _hit = 1; }}");
            let _ = writeln!(out, "          }}");
            let _ = writeln!(out, "      }} else if ((r{obj} & PTAG_MASK) == PTAG_STRING) {{");
            let _ = writeln!(out, "          uint64_t _sv_out = ETAG_UNDEFINED;");
            let _ = writeln!(out, "          if (inline_pic_get_proto_synth(vm, cage, SYNTH_SHAPE_STRING, &ics[{ic}u], &_sv_out)) {{ r{dst} = _sv_out; _hit = 1; }}");
            let _ = writeln!(out, "      }}");
        }
    }
    let _ = write!(out, "      if (__builtin_expect(_hit != 1, 0)) {{ uint64_t _gr = _gv; ");
    ctx.spill(out, live_after, pc);
    let _ = writeln!(out, " int32_t _cst = {prefix}_compact_get_id_slow(vm, fp, fm, {pc}u, {post_pc}u, r{obj}, {atom}u, &ics[{ic}u], {dst}u, _hit, &_gr);");
    let _ = writeln!(out, "          if (__builtin_expect(_cst == DISPATCH_BUDGET, 0)) return DISPATCH_BUDGET;");
    let _ = writeln!(out, "          RELOAD_BUDGET(); if (__builtin_expect(_cst != DISPATCH_OK, 0)) {{ if (_cst == DISPATCH_THROW) {{ AOT_THROW_AT({pc}u); }} SAVE_BUDGET(); return _cst; }}");
    let _ = write!(out, "          ");
    ctx.reload(out, live_after);
    crate::dataview_opt::emit_dv_invalidate(out, &ctx.dv_plan, inst_idx);
    crate::num_opt::emit_glicm_invalidate(out, &ctx.glicm_plan, inst_idx);
    crate::ta_opt::emit_ta_invalidate(out, &ctx.ta_plan, inst_idx);
    let mask = ctx.cse.active_slots_at[inst_idx];
    if mask != 0 {
        let mut m = mask;
        while m != 0 {
            let s = m.trailing_zeros();
            m &= m - 1;
            let _ = write!(out, " _cse_hdr_{s} = 0u;");
        }
    }
    let _ = writeln!(out, " r{dst} = _gr; }} }}");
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
    if matches!(fb_kind, Some(IcFeedbackKind::MonoAddInline)) {
        let _ = writeln!(out, "              if (__builtin_expect(_pic->entries[0].shape_id == _sh && (_pic->entries[0].kind_epoch & 0xffu) == PIC_ADD_INLINE && (_pic->entries[0].kind_epoch >> 8) == (vm->proto_epoch & 0x00ffffffu) && _pic->entries[0].slot < _ic, 1)) {{");
        let _ = writeln!(out, "                  uint32_t _sv;");
        let _ = writeln!(out, "                  if (__builtin_expect(try_pack_sv_fast(vm, cage, r{val}, &_sv), 1)) {{");
        let _ = writeln!(out, "                      uint32_t _nsh = _pic->entries[0].aux_u32; memcpy(_o + 16 + (size_t)_pic->entries[0].slot * 4u, &_sv, 4); memcpy(_o + 4, &_nsh, 4); check_write_barrier(vm, cage, _off, _sv); _hit = 1;");
        let _ = writeln!(out, "                  }}");
        let _ = writeln!(out, "              }} else {{");
    } else {
        let _ = writeln!(out, "              if (__builtin_expect(_pic->entries[0].shape_id == _sh && (_pic->entries[0].kind_epoch & 0xffu) == PIC_OWN_INLINE && _pic->entries[0].slot < _ic, 1)) {{");
        let _ = writeln!(out, "                  uint32_t _sv;");
        let _ = writeln!(out, "                  if (__builtin_expect(try_pack_sv_fast(vm, cage, r{val}, &_sv), 1)) {{");
        let _ = writeln!(out, "                      memcpy(_o + 16 + (size_t)_pic->entries[0].slot * 4u, &_sv, 4); check_write_barrier(vm, cage, _off, _sv); _hit = 1;");
        let _ = writeln!(out, "                  }}");
        let _ = writeln!(out, "              }} else {{");
    }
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
    // @ref LLP 0007.005#1-inline-getglobalbyid-cap_fast_f64_val_14-and-top-level-math-unary-fast-path — inline monomorphic GetGlobalById even under compact_ics
    // @ref LLP 0007.007#1-aot-known-number-propagation--loop-invariant-getglobalbyid-hoisting — loop-invariant GetGlobalById register cache
    if let Some((lid, slot)) = ctx.glicm_plan.sites[inst_idx] {
        let mask = 1u32 << slot;
        let _ = writeln!(out, "    if (__builtin_expect((_glicm_ok_{lid} & {mask}u) != 0u, 1)) {{ r{dst} = _glicm_v_{lid}_{slot}; }} else {{");
    }
    let _ = writeln!(out, "    {{ int _hit = 0; uint32_t _go = vm->global_obj; uint8_t *_g = cage + _go;");
    let _ = writeln!(out, "      uint64_t _ghdr; memcpy(&_ghdr, _g, 8); uint32_t _sh = (uint32_t)(_ghdr >> 32), _gic = ((uint32_t)_ghdr) >> 16; Pic4 *_pic = &ics[{ic}u];");
    let _ = writeln!(out, "      if (__builtin_expect(_pic->entries[0].shape_id == _sh, 1)) {{");
    let _ = writeln!(out, "          uint32_t _kd = _pic->entries[0].kind_epoch & 0xffu, _sl = _pic->entries[0].slot;");
    let _ = writeln!(out, "          if (__builtin_expect(_kd == PIC_OWN_INLINE && _sl < _gic, 1)) {{ uint32_t _sv; memcpy(&_sv, _g + 16 + (size_t)_sl * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1; }}");
    let _ = writeln!(out, "          else if (_kd == PIC_OWN_OVERFLOW) {{ uint32_t _ov; memcpy(&_ov, _g + 8, 4); if (_ov != 0u) {{ uint32_t _ovl; memcpy(&_ovl, cage + _ov + 8, 4); if (_sl < _ovl) {{ uint32_t _sv; memcpy(&_sv, cage + _ov + 16 + (size_t)_sl * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1; }} }} }}");
    let _ = writeln!(out, "      }}");
    if let Some((lid, slot)) = ctx.glicm_plan.sites[inst_idx] {
        let mask = 1u32 << slot;
        let _ = writeln!(out, "      if (__builtin_expect(_hit, 1)) {{ _glicm_v_{lid}_{slot} = r{dst}; _glicm_ok_{lid} |= {mask}u; }} else {{");
        ctx.spill(out, live_after, pc);
        let _ = write!(out, " _pic->entries[0].shape_id = 0u; uint64_t _r = ibex_slow_get_global_by_id(vm, PTAG_OBJECT | (uint64_t)vm->global_obj, {atom}u, _pic); ");
        ctx.check_slow(out, inst_idx, pc, live_after);
        let _ = writeln!(out, " r{dst} = _r; }} }} }}");
    } else {
        let _ = write!(out, "      if (__builtin_expect(!_hit, 0)) {{ ");
        ctx.spill(out, live_after, pc);
        let _ = write!(out, " _pic->entries[0].shape_id = 0u; uint64_t _r = ibex_slow_get_global_by_id(vm, PTAG_OBJECT | (uint64_t)vm->global_obj, {atom}u, _pic); ");
        ctx.check_slow(out, inst_idx, pc, live_after);
        let _ = writeln!(out, " r{dst} = _r; }} }}");
    }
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
    let _ = writeln!(out, "      uint64_t _ghdr; memcpy(&_ghdr, _g, 8); uint32_t _sh = (uint32_t)(_ghdr >> 32), _gic = ((uint32_t)_ghdr) >> 16; Pic4 *_pic = &ics[{ic}u];");
    let _ = writeln!(out, "      if (__builtin_expect(_pic->entries[0].shape_id == _sh, 1)) {{");
    let _ = writeln!(out, "          uint32_t _kd = _pic->entries[0].kind_epoch & 0xffu, _sl = _pic->entries[0].slot, _sv;");
    let _ = writeln!(out, "          if (__builtin_expect(_kd == PIC_OWN_INLINE && _sl < _gic, 1)) {{");
    let _ = writeln!(out, "              if (__builtin_expect(try_pack_sv_fast(vm, cage, r{val}, &_sv), 1)) {{ memcpy(_g + 16 + (size_t)_sl * 4u, &_sv, 4); check_write_barrier(vm, cage, _go, _sv); _hit = 1; }}");
    let _ = writeln!(out, "          }} else if (_kd == PIC_OWN_OVERFLOW) {{");
    let _ = writeln!(out, "              uint32_t _ov; memcpy(&_ov, _g + 8, 4); if (_ov != 0u) {{ uint32_t _ovl; memcpy(&_ovl, cage + _ov + 8, 4); if (_sl < _ovl && __builtin_expect(try_pack_sv_fast(vm, cage, r{val}, &_sv), 1)) {{ memcpy(cage + _ov + 16 + (size_t)_sl * 4u, &_sv, 4); check_write_barrier(vm, cage, _ov, _sv); _hit = 1; }} }}");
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
    if let Some((lid, s)) = ctx.ta_plan.sites[inst_idx] {
        let prefix = ctx.prefix;
        let rw = if ctx.ta_plan.loops[lid].slots[s].needs_rw { 1 } else { 0 };
        let ok_bit = 1u32 << (s * 2);
        let tried_bit = 1u32 << (s * 2 + 1);
        let key_ok = if ctx.num_plan.is_num(inst_idx, key) {
            "1".to_owned()
        } else {
            format!("r{key} < FIRST_TAG_BITS")
        };
        let _ = writeln!(out, "    {{ int _tah_hit = 0;");
        let _ = writeln!(out, "      if (__builtin_expect((_tah_ok_{lid} & {tried_bit}u) == 0u, 0)) {{");
        let _ = writeln!(out, "          _tah_ok_{lid} |= {tried_bit}u;");
        let _ = writeln!(out, "          if ({prefix}_ta_hoist_resolve(vm, cage, r{obj}, {rw}, &_tah_dp_{lid}_{s}, &_tah_len_{lid}_{s}, &_tah_tk_{lid}_{s})) _tah_ok_{lid} |= {ok_bit}u;");
        let _ = writeln!(out, "      }}");
        let _ = writeln!(out, "      if (__builtin_expect((_tah_ok_{lid} & {ok_bit}u) != 0u && ({key_ok}), 1)) {{");
        let _ = writeln!(out, "          double _kd = u64_to_f64(r{key});");
        let _ = writeln!(out, "          if (__builtin_expect(_kd >= 0.0 && _kd <= 2147483647.0, 1)) {{");
        let _ = writeln!(out, "              int32_t _si = (int32_t)_kd; uint32_t _idx = (uint32_t)_si;");
        let _ = writeln!(out, "              if (__builtin_expect((double)_si == _kd && _idx < _tah_len_{lid}_{s}, 1)) {{");
        let _ = writeln!(out, "                  r{dst} = {prefix}_ta_hoist_load(_tah_dp_{lid}_{s}, _tah_tk_{lid}_{s}, _idx); _tah_hit = 1;");
        let _ = writeln!(out, "              }}");
        let _ = writeln!(out, "          }}");
        let _ = writeln!(out, "      }}");
        let _ = writeln!(out, "      if (__builtin_expect(!_tah_hit, 0)) {{");
        let _ = write!(out, "          uint64_t _cr = ETAG_UNDEFINED; if (__builtin_expect(!{prefix}_compact_get_by_val(vm, cage, r{obj}, r{key}, &_cr), 0)) {{ ");
        ctx.spill(out, live_after, pc);
        let _ = write!(out, " _cr = ibex_slow_get_by_val(vm, r{obj}, r{key}); ");
        ctx.check_slow(out, inst_idx, pc, live_after);
        let _ = writeln!(out, " }} r{dst} = _cr;");
        let _ = writeln!(out, "      }} }}");
        return;
    }
    if ctx.compact_ics {
        let prefix = ctx.prefix;
        // @ref LLP 0007.008#2-aot-inline-getbyval-cell_array--1-arg-stringprototypeindexofincludes — inline dense CELL_ARRAY GetByVal probe
        if !ctx.use_ool_helpers {
            let key_cond = if ctx.num_plan.is_num(inst_idx, key) {
                format!("(r{obj} & PTAG_MASK) == PTAG_OBJECT")
            } else {
                format!("((r{obj} & PTAG_MASK) == PTAG_OBJECT) & (r{key} < FIRST_TAG_BITS)")
            };
            let _ = writeln!(out, "    {{ uint64_t _cr = ETAG_UNDEFINED; int _gbv_hit = 0;");
            let _ = writeln!(out, "      if (__builtin_expect({key_cond}, 1)) {{");
            let _ = writeln!(out, "          const uint8_t *_o = cage + (uint32_t)r{obj}; uint64_t _oh; memcpy(&_oh, _o, 8); double _kd = u64_to_f64(r{key});");
            let _ = writeln!(out, "          if (__builtin_expect(((uint32_t)_oh & 0xffu) == CELL_ARRAY && _kd >= 0.0 && _kd <= 2147483647.0, 1)) {{");
            let _ = writeln!(out, "              int32_t _si = (int32_t)_kd; uint32_t _idx = (uint32_t)_si;");
            let _ = writeln!(out, "              if (__builtin_expect((double)_si == _kd && _idx < (uint32_t)(_oh >> 32), 1)) {{");
            let _ = writeln!(out, "                  uint32_t _st; memcpy(&_st, _o + 12, 4); uint16_t _ek = (uint16_t)(((uint32_t)_oh) >> 16);");
            let _ = writeln!(out, "                  if (__builtin_expect(_st != 0u, 1)) {{");
            let _ = writeln!(out, "                      if (_ek == 1u) {{ uint32_t _sl; memcpy(&_sl, cage + _st + 8, 4); if (__builtin_expect(_idx < _sl, 1)) {{ uint32_t _sv; memcpy(&_sv, cage + _st + 16 + (size_t)_idx * 4u, 4); if (__builtin_expect(_sv != SV_EMPTY, 1)) {{ _cr = unpack_sv(cage, _sv); _gbv_hit = 1; }} }} }}");
            let _ = writeln!(out, "                      else if (_ek == 0u) {{ uint32_t _dl; memcpy(&_dl, cage + _st + 8, 4); if (__builtin_expect(_idx < _dl, 1)) {{ double _dv; memcpy(&_dv, cage + _st + 16 + (size_t)_idx * 8u, 8); _cr = f64_to_u64(_dv); _gbv_hit = 1; }} }}");
            let _ = writeln!(out, "                  }}");
            let _ = writeln!(out, "              }}");
            let _ = writeln!(out, "          }}");
            let _ = writeln!(out, "      }}");
            let _ = write!(out, "      if (__builtin_expect(!_gbv_hit && !{prefix}_compact_get_by_val(vm, cage, r{obj}, r{key}, &_cr), 0)) {{ ");
        } else {
            let _ = write!(out, "    {{ uint64_t _cr = ETAG_UNDEFINED; if (__builtin_expect(!{prefix}_compact_get_by_val(vm, cage, r{obj}, r{key}, &_cr), 0)) {{ ");
        }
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
    let _ = writeln!(out, "                      if (__builtin_expect(_st != 0u, 1)) {{");
    let _ = writeln!(out, "                          if (_ek == 0u) {{ uint32_t _dl; memcpy(&_dl, cage + _st + 8, 4); if (__builtin_expect(_idx < _dl, 1)) {{ double _dv; memcpy(&_dv, cage + _st + 16 + (size_t)_idx * 8u, 8); r{dst} = f64_to_u64(_dv); _hit = 1; }} }}");
    let _ = writeln!(out, "                          else {{ uint32_t _sl; memcpy(&_sl, cage + _st + 8, 4); if (__builtin_expect(_idx < _sl, 1)) {{ uint32_t _sv; memcpy(&_sv, cage + _st + 16 + (size_t)_idx * 4u, 4); if (__builtin_expect(_sv != SV_EMPTY, 1)) {{ r{dst} = unpack_sv(cage, _sv); _hit = 1; }} }} }}");
    let _ = writeln!(out, "                      }}");
    let _ = writeln!(out, "                  }} else if (_k == CELL_TYPED_ARRAY && _idx < _len) {{");
    let _ = writeln!(out, "                      uint64_t _tv; if (inline_ta_get(vm, cage, _o, _m, _idx, &_tv)) {{ r{dst} = _tv; _hit = 1; }}");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }} else if (((r{obj} & PTAG_MASK) == PTAG_OBJECT) & ((r{key} & PTAG_MASK) == PTAG_STRING)) {{");
    let _ = writeln!(out, "          uint8_t *_o = cage + (uint32_t)r{obj}; uint32_t _m; memcpy(&_m, _o, 4);");
    let _ = writeln!(out, "          if (__builtin_expect((_m & 0xffu) == CELL_OBJECT, 1)) {{");
    let _ = writeln!(out, "              uint32_t _sh; memcpy(&_sh, _o + 4, 4); uint32_t _kp = (uint32_t)r{key};");
    let _ = writeln!(out, "              const ByValEntry *_be = inline_by_val_lookup_2way(vm, cage, vm->by_val_get, _sh, _kp);");
    let _ = writeln!(out, "              if (__builtin_expect(_be != NULL, 1)) {{ uint64_t _bv; if (__builtin_expect(inline_by_val_get_read(cage, _o, _m >> 16, _be, &_bv), 1)) {{ r{dst} = _bv; _hit = 1; }} }}");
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
    if let Some((lid, s)) = ctx.ta_plan.sites[inst_idx] {
        let prefix = ctx.prefix;
        let ok_bit = 1u32 << (s * 2);
        let tried_bit = 1u32 << (s * 2 + 1);
        let key_ok = if ctx.num_plan.is_num(inst_idx, key) {
            "1".to_owned()
        } else {
            format!("r{key} < FIRST_TAG_BITS")
        };
        let val_ok = if ctx.num_plan.is_num(inst_idx, val) {
            "1".to_owned()
        } else {
            format!("r{val} < FIRST_TAG_BITS")
        };
        let _ = writeln!(out, "    {{ int _tah_hit = 0;");
        let _ = writeln!(out, "      if (__builtin_expect((_tah_ok_{lid} & {tried_bit}u) == 0u, 0)) {{");
        let _ = writeln!(out, "          _tah_ok_{lid} |= {tried_bit}u;");
        let _ = writeln!(out, "          if ({prefix}_ta_hoist_resolve(vm, cage, r{obj}, 1, &_tah_dp_{lid}_{s}, &_tah_len_{lid}_{s}, &_tah_tk_{lid}_{s})) _tah_ok_{lid} |= {ok_bit}u;");
        let _ = writeln!(out, "      }}");
        let _ = writeln!(out, "      if (__builtin_expect((_tah_ok_{lid} & {ok_bit}u) != 0u && ({key_ok}) && ({val_ok}), 1)) {{");
        let _ = writeln!(out, "          double _kd = u64_to_f64(r{key});");
        let _ = writeln!(out, "          if (__builtin_expect(_kd >= 0.0 && _kd <= 2147483647.0, 1)) {{");
        let _ = writeln!(out, "              int32_t _si = (int32_t)_kd; uint32_t _idx = (uint32_t)_si;");
        let _ = writeln!(out, "              if (__builtin_expect((double)_si == _kd && _idx < _tah_len_{lid}_{s}, 1)) {{");
        let _ = writeln!(out, "                  {prefix}_ta_hoist_store(_tah_dp_{lid}_{s}, _tah_tk_{lid}_{s}, _idx, u64_to_f64(r{val})); _tah_hit = 1;");
        let _ = writeln!(out, "              }}");
        let _ = writeln!(out, "          }}");
        let _ = writeln!(out, "      }}");
        let _ = writeln!(out, "      if (__builtin_expect(!_tah_hit, 0)) {{");
        let _ = write!(out, "          if (__builtin_expect(!{prefix}_compact_put_by_val(vm, cage, r{obj}, r{key}, r{val}), 0)) {{ ");
        ctx.spill(out, live_after, pc);
        let _ = write!(out, " (void)ibex_slow_put_by_val(vm, r{obj}, r{key}, r{val}); ");
        ctx.check_slow(out, inst_idx, pc, live_after);
        let _ = writeln!(out, " }}");
        let _ = writeln!(out, "      }} }}");
        return;
    }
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
    let _ = writeln!(out, "                  if (_k == CELL_TYPED_ARRAY && (_m & FLAG_FROZEN) == 0u && _idx < _len) {{");
    let _ = writeln!(out, "                      if (inline_ta_put(vm, cage, _o, _m, _idx, r{val})) _hit = 1;");
    let _ = writeln!(out, "                  }} else if (_k == CELL_ARRAY && (_m & (FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) == 0u && _idx < _len) {{");
    let _ = writeln!(out, "                      uint32_t _st; memcpy(&_st, _o + 12, 4); uint16_t _ek = (uint16_t)(_m >> 16);");
    let _ = writeln!(out, "                      if (__builtin_expect(_st != 0u, 1)) {{");
    let _ = writeln!(out, "                          if (_ek == 0u && r{val} < FIRST_TAG_BITS) {{");
    let _ = writeln!(out, "                              uint32_t _dl; memcpy(&_dl, cage + _st + 8, 4);");
    let _ = writeln!(out, "                              if (_idx < _dl) {{ double _dv = u64_to_f64(r{val}); memcpy(cage + _st + 16 + (size_t)_idx * 8u, &_dv, 8); _hit = 1; }}");
    let _ = writeln!(out, "                          }} else if (_ek == 1u || _ek == 2u) {{");
    let _ = writeln!(out, "                              if (__builtin_expect(inline_arr_sv_put_fast(vm, cage, _o, _ek, _st, _idx, r{val}), 1)) _hit = 1;");
    let _ = writeln!(out, "                          }}");
    let _ = writeln!(out, "                      }}");
    let _ = writeln!(out, "                  }} else if (_k == CELL_ARRAY && _idx == _len && (_m & (FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) == 0u) {{");
    let _ = writeln!(out, "                      if (ibex_try_put_arr_append(vm, cage, (uint32_t)r{obj}, _o, _m, _len, r{val})) _hit = 1;");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }} else if (((r{obj} & PTAG_MASK) == PTAG_OBJECT) & ((r{key} & PTAG_MASK) == PTAG_STRING)) {{");
    let _ = writeln!(out, "          uint32_t _off = (uint32_t)r{obj}; uint8_t *_o = cage + _off; uint32_t _m; memcpy(&_m, _o, 4);");
    let _ = writeln!(out, "          if (__builtin_expect((_m & (0xffu | FLAG_FROZEN)) == CELL_OBJECT, 1)) {{");
    let _ = writeln!(out, "              uint32_t _sh; memcpy(&_sh, _o + 4, 4); uint32_t _kp = (uint32_t)r{key};");
    let _ = writeln!(out, "              const ByValEntry *_be = inline_by_val_lookup_2way(vm, cage, vm->by_val_put, _sh, _kp);");
    let _ = writeln!(out, "              if (__builtin_expect(_be != NULL && inline_by_val_put_apply(vm, cage, _off, _o, _m, _be, r{val}), 1)) {{ _hit = 1; }}");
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
    let _ = writeln!(out, "          uint8_t *_ar = cage + (uint32_t)r{arr}; uint32_t _m, _pr; memcpy(&_m, _ar, 4); memcpy(&_pr, _ar + 16, 4);");
    let _ = writeln!(out, "          if (__builtin_expect((_m & (0xffu | FLAG_FROZEN)) == CELL_ARRAY && _pr == 0u, 1)) {{");
    let _ = writeln!(out, "              uint32_t _len, _st; memcpy(&_len, _ar + 4, 4); memcpy(&_st, _ar + 12, 4); uint16_t _ek = (uint16_t)(_m >> 16);");
    let _ = writeln!(out, "              if (_ek == 0u) {{");
    let _ = writeln!(out, "                  if (_st != 0u && r{val} < FIRST_TAG_BITS) {{");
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
    let _ = writeln!(out, "              }} else if (_st != 0u && _ek != 0u) {{");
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
