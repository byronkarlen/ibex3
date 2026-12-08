/*
 * Shared C runtime fast-path helpers for megamorphic ICs, content-hashed ByVal,
 * evicting Object.length cache, and zero-FFI flat-string concat / tail-append.
 *
 * Compiled once into `ibex-vm` / `libibex_aot_rt.a` and called by BOTH `dispatch.c`
 * and AOT-compiled functions (single source of truth, zero duplicate cache code!).
 *
 * @ref LLP 0020.000#2-settled-design-post-5-seat-panel — shared 2-way IC & ByVal C helpers
 * @ref LLP 0020.003#2-settled-design-post-5-seat-panel — T1b-safe C string tail-append & str+int32
 */

#include "dispatch_abi.h"
#include <string.h>

#define MEGA_GET_SETS    2048u
#define MEGA_PUT_SETS    1024u
#define BY_VAL_GET_SETS  1024u
#define BY_VAL_PUT_SETS  512u
#define SYM_VAL_GET_SETS 512u
#define SYM_VAL_PUT_SETS 256u
#define OBJ_LEN_MASK     255u

static inline uint32_t ic_mix_pair(uint32_t a, uint32_t b) {
    uint32_t h = (a * 2654435761u) ^ (b * 40503u);
    h ^= h >> 16;
    return h;
}

/* Exact fnv1a_bytes matching crates/ibex-vm/src/string.rs & collection_hash.rs.
 * Writes back to StringCell.hash ONLY for 1-byte strings at str_off >= IBEX_TEMPLATE_END.
 * Returns local non-zero cache hash (h | 1u). */
static inline uint32_t str_by_val_hash(const VmState *vm, uint8_t *cage, uint32_t str_off) {
    uint8_t *sc = cage + str_off;
    uint32_t smeta;
    memcpy(&smeta, sc, 4);
    if (__builtin_expect((smeta & FLAG_TWO_BYTE) == 0u, 1)) {
        uint32_t cached;
        memcpy(&cached, sc + 8, 4);
        if (__builtin_expect(cached != 0u, 1)) return cached | 1u;
        const uint8_t *sdata;
        uint32_t sunits, sbytes;
        if (__builtin_expect(!str_raw_view(vm, cage, sc, smeta, &sdata, &sunits, &sbytes), 0)) return 0u;
        uint32_t h = 0x811c9dc5u;
        for (uint32_t i = 0; i < sbytes; i++) {
            h ^= (uint32_t)sdata[i];
            h *= 0x01000193u;
        }
        if (h != 0u && str_off >= IBEX_TEMPLATE_END) {
            memcpy(sc + 8, &h, 4);
        }
        return h | 1u;
    }
    const uint8_t *sdata;
    uint32_t sunits, sbytes;
    if (__builtin_expect(!str_raw_view(vm, cage, sc, smeta, &sdata, &sunits, &sbytes), 0)) return 0u;
    uint32_t h = 0x811c9dc5u;
    for (uint32_t i = 0; i < sunits; i++) {
        uint16_t u;
        memcpy(&u, sdata + (size_t)i * 2u, 2);
        h ^= (uint32_t)u;
        h *= 0x01000193u;
    }
    return h | 1u;
}

static inline int str_content_eq(const VmState *vm, const uint8_t *cage, uint32_t a_off, uint32_t b_off) {
    if (__builtin_expect(a_off == b_off, 1)) return 1;
    if (__builtin_expect(a_off == 0u || b_off == 0u, 0)) return 0;
    const uint8_t *pa = cage + a_off, *pb = cage + b_off;
    uint64_t ha, hb;
    memcpy(&ha, pa, 8);
    memcpy(&hb, pb, 8);
    uint32_t ua = (uint32_t)(ha >> 32), ub = (uint32_t)(hb >> 32);
    if (ua != ub) return 0;
    uint32_t ma = (uint32_t)ha, mb = (uint32_t)hb;
    const uint8_t *da, *db;
    uint32_t u1, u2, ba, bb;
    if (!str_raw_view(vm, cage, pa, ma, &da, &u1, &ba)
        || !str_raw_view(vm, cage, pb, mb, &db, &u2, &bb)) {
        return 0;
    }
    if (u1 != u2) return 0;
    if (((ma ^ mb) & FLAG_TWO_BYTE) == 0u) {
        return ba == 0u || memcmp(da, db, ba) == 0;
    }
    /* Cross-encoding equality (rare): compare code units. */
    if ((ma & FLAG_TWO_BYTE) == 0u) {
        for (uint32_t i = 0; i < u1; i++) {
            uint16_t u;
            memcpy(&u, db + (size_t)i * 2u, 2);
            if ((uint16_t)da[i] != u) return 0;
        }
    } else {
        for (uint32_t i = 0; i < u1; i++) {
            uint16_t u;
            memcpy(&u, da + (size_t)i * 2u, 2);
            if (u != (uint16_t)db[i]) return 0;
        }
    }
    return 1;
}

/* Evaluate one matched MegaGetEntry. Returns 1 = value, 2 = JS getter closure, 0 = miss. */
static inline int eval_mega_get_entry(
    const VmState *vm,
    const uint8_t *cage,
    const uint8_t *obj,
    uint32_t meta,
    const MegaGetEntry *me,
    uint64_t *out_val
) {
    uint32_t ke = me->kind_epoch;
    uint32_t kind = ke & 0xffu;
    uint32_t sl = me->slot;
    if (__builtin_expect(kind == PIC_OWN_INLINE, 1)) {
        if (__builtin_expect(obj != NULL && sl < (meta >> 16), 1)) {
            uint32_t sv; memcpy(&sv, obj + 16 + (size_t)sl * 4u, 4);
            *out_val = unpack_sv(cage, sv);
            return 1;
        }
    } else if (kind == PIC_OWN_OVERFLOW && __builtin_expect(obj != NULL && (meta >> 16) == me->aux_u32, 1)) {
        uint32_t ov_off, ov_len; memcpy(&ov_off, obj + 8, 4);
        if (__builtin_expect(ov_off != 0u, 1)) {
            memcpy(&ov_len, cage + ov_off + 8, 4);
            if (__builtin_expect(sl < ov_len, 1)) {
                uint32_t sv; memcpy(&sv, cage + ov_off + 16 + (size_t)sl * 4u, 4);
                *out_val = unpack_sv(cage, sv);
                return 1;
            }
        }
    } else if (kind == PIC_PROTO_INLINE && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
        uint32_t sv; memcpy(&sv, cage + me->aux_u32 + 16 + (size_t)sl * 4u, 4);
        *out_val = unpack_sv(cage, sv);
        return 1;
    } else if (kind == PIC_PROTO_OVERFLOW && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
        uint32_t ov_off, ov_len, sv;
        memcpy(&ov_off, cage + me->aux_u32 + 8, 4);
        if (__builtin_expect(ov_off != 0u, 1)) {
            memcpy(&ov_len, cage + ov_off + 8, 4);
            if (__builtin_expect(sl < ov_len, 1)) {
                memcpy(&sv, cage + ov_off + 16 + (size_t)sl * 4u, 4);
                *out_val = unpack_sv(cage, sv);
                return 1;
            }
        }
    } else if (kind == PIC_ABSENT && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
        *out_val = ETAG_UNDEFINED;
        return 1;
    } else if (kind == PIC_DICT_ABSENT && (ke >> 8) == (vm->dict_absent_epoch & 0x00ffffffu)) {
        *out_val = ETAG_UNDEFINED;
        return 1;
    } else if (kind == PIC_OWN_GETTER || (kind == PIC_PROTO_GETTER && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu))) {
        const uint8_t *h = (kind == PIC_OWN_GETTER) ? obj : (cage + me->aux_u32);
        if (h == NULL) return 0;
        uint32_t hm, acc_sv;
        memcpy(&hm, h, 4);
        uint32_t hic = hm >> 16;
        if (sl < hic) {
            memcpy(&acc_sv, h + 16 + (size_t)sl * 4u, 4);
        } else {
            uint32_t ov_off, ov_len;
            memcpy(&ov_off, h + 8, 4);
            if (ov_off == 0u) return 0;
            memcpy(&ov_len, cage + ov_off + 8, 4);
            if (sl - hic >= ov_len) return 0;
            memcpy(&acc_sv, cage + ov_off + 16 + (size_t)(sl - hic) * 4u, 4);
        }
        if ((acc_sv & STAG_MASK) == STAG_CELL) {
            uint32_t gsv;
            memcpy(&gsv, cage + (acc_sv & ~7u) + 16, 4);
            if (gsv == SV_UNDEFINED) { *out_val = ETAG_UNDEFINED; return 1; }
            if ((gsv & STAG_MASK) == STAG_OBJECT) { *out_val = PTAG_OBJECT | (uint64_t)(gsv & ~7u); return 2; }
        }
    } else if (kind == PIC_DICT_INLINE && (ke >> 8) == (vm->dict_epoch & 0x00ffffffu)) {
        if (__builtin_expect(obj != NULL && sl < (meta >> 16), 1)) {
            uint32_t sv; memcpy(&sv, obj + 16 + (size_t)sl * 4u, 4);
            *out_val = unpack_sv(cage, sv);
            return 1;
        }
    } else if (kind == PIC_DICT_OVERFLOW && (ke >> 8) == (vm->dict_epoch & 0x00ffffffu)
               && __builtin_expect(obj != NULL && (meta >> 16) == me->aux_u32, 1)) {
        uint32_t ov_off, ov_len; memcpy(&ov_off, obj + 8, 4);
        if (__builtin_expect(ov_off != 0u, 1)) {
            memcpy(&ov_len, cage + ov_off + 8, 4);
            if (__builtin_expect(sl < ov_len, 1)) {
                uint32_t sv; memcpy(&sv, cage + ov_off + 16 + (size_t)sl * 4u, 4);
                *out_val = unpack_sv(cage, sv);
                return 1;
            }
        }
    } else if (kind == PIC_FN_NAME && obj != NULL && (meta & 0xffu) == CELL_CLOSURE
               && (meta & FLAG_FN_NAME_DELETED) == 0u) {
        uint32_t cl_mod, fn_id;
        memcpy(&fn_id, obj + 4, 4);
        memcpy(&cl_mod, obj + 20, 4);
        if (cl_mod == vm->cur_module_id && fn_id < vm->num_funcs) {
            uint32_t nid = vm->funcs[fn_id].name_str_id;
            if (nid == FN_NAME_EMPTY) {
                if (vm->empty_str != 0u) { *out_val = PTAG_STRING | (uint64_t)vm->empty_str; return 1; }
            } else if (nid < vm->num_mod_strings) {
                uint32_t s = vm->mod_strings[nid];
                if (s != 0u) { *out_val = PTAG_STRING | (uint64_t)s; return 1; }
            }
        }
    } else if (kind == PIC_DATAVIEW_BYTE_LEN && obj != NULL && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
        if ((meta >> 16) >= 3u) {
            uint32_t sv0, sv2; memcpy(&sv0, obj + 16, 4); memcpy(&sv2, obj + 24, 4);
            if ((sv0 & STAG_MASK) == STAG_OBJECT) {
                uint32_t abh; memcpy(&abh, cage + (sv0 & ~7u) + 16, 4);
                uint8_t *_ep; uint32_t _el;
                if (ept_resolve(vm, abh, EPT_KIND_BUFFER, &_ep, &_el)) {
                    *out_val = unpack_sv(cage, sv2);
                    return 1;
                }
            }
        }
    }
    return 0;
}

/* 2-way 4,096-entry megamorphic GetById probe (shared by dispatch.c and AOT). */
int ibex_rt_mega_get(
    const VmState *vm,
    const uint8_t *cage,
    const uint8_t *obj,
    uint32_t meta,
    uint32_t sh,
    uint16_t atom_id,
    uint64_t *out_val
) {
    uint32_t mkey = (vm->cur_module_id << 16) | (uint32_t)atom_id;
    uint32_t base = (ic_mix_pair(sh, mkey) & (MEGA_GET_SETS - 1u)) * 2u;
    const MegaGetEntry *m0 = &vm->mega_get[base];
    if (m0->shape_id == sh && m0->mod_key == mkey) {
        return eval_mega_get_entry(vm, cage, obj, meta, m0, out_val);
    }
    const MegaGetEntry *m1 = &vm->mega_get[base + 1u];
    if (m1->shape_id == sh && m1->mod_key == mkey) {
        return eval_mega_get_entry(vm, cage, obj, meta, m1, out_val);
    }
    return 0;
}

/* Own-property-only 2-way megamorphic GetById probe (used for aux `fn.props` so
 * `PIC_ABSENT`/`PIC_PROTO_*` cached for `Object.create(null)` never shadow `Function.prototype`). */
int ibex_rt_mega_get_own(
    const VmState *vm,
    const uint8_t *cage,
    const uint8_t *obj,
    uint32_t meta,
    uint32_t sh,
    uint16_t atom_id,
    uint64_t *out_val
) {
    uint32_t mkey = (vm->cur_module_id << 16) | (uint32_t)atom_id;
    uint32_t base = (ic_mix_pair(sh, mkey) & (MEGA_GET_SETS - 1u)) * 2u;
    const MegaGetEntry *hit = NULL;
    const MegaGetEntry *m0 = &vm->mega_get[base];
    if (m0->shape_id == sh && m0->mod_key == mkey) hit = m0;
    else {
        const MegaGetEntry *m1 = &vm->mega_get[base + 1u];
        if (m1->shape_id == sh && m1->mod_key == mkey) hit = m1;
    }
    if (!hit) return 0;
    uint32_t kind = hit->kind_epoch & 0xffu;
    if (kind == PIC_OWN_INLINE || kind == PIC_OWN_OVERFLOW
        || kind == PIC_DICT_INLINE || kind == PIC_DICT_OVERFLOW) {
        return eval_mega_get_entry(vm, cage, obj, meta, hit, out_val);
    }
    return 0;
}

/* GC-free fast put executor shared by mega_put & by_val_put.
 * Uses try_pack_sv_fast (zero GC, zero cage relocation); returns 1 on hit, 0 on miss. */
static inline int apply_put_fast_no_gc(
    VmState *vm,
    uint8_t *cage,
    uint32_t obj_off,
    uint32_t meta,
    uint32_t aux_u32,
    uint32_t sl,
    uint32_t ke,
    uint64_t vv
) {
    uint32_t kind = ke & 0xffu;
    uint32_t icap = meta >> 16;
    if (__builtin_expect(kind == PIC_OWN_INLINE, 1)) {
        if (__builtin_expect(sl < icap, 1)) {
            uint32_t sv;
            if (!try_pack_sv_fast(vm, cage, vv, &sv)) return 0;
            memcpy(cage + obj_off + 16 + (size_t)sl * 4u, &sv, 4);
            check_write_barrier(vm, cage, obj_off, sv);
            return 1;
        }
    } else if (kind == PIC_ADD_INLINE) {
        if (__builtin_expect((ke >> 8) == (vm->proto_epoch & 0x00ffffffu) && sl < icap, 1)) {
            uint32_t sv;
            if (!try_pack_sv_fast(vm, cage, vv, &sv)) return 0;
            uint8_t *o = cage + obj_off;
            memcpy(o + 16 + (size_t)sl * 4u, &sv, 4);
            memcpy(o + 4, &aux_u32, 4);
            check_write_barrier(vm, cage, obj_off, sv);
            return 1;
        }
    } else if (kind == PIC_OWN_OVERFLOW) {
        if (__builtin_expect(icap == aux_u32, 1)) {
            uint32_t ov_off; memcpy(&ov_off, cage + obj_off + 8, 4);
            if (__builtin_expect(ov_off != 0u, 1)) {
                uint32_t ov_cap; memcpy(&ov_cap, cage + ov_off + 4, 4);
                if (__builtin_expect(sl < ov_cap, 1)) {
                    uint32_t sv;
                    if (!try_pack_sv_fast(vm, cage, vv, &sv)) return 0;
                    memcpy(cage + ov_off + 16 + (size_t)sl * 4u, &sv, 4);
                    check_write_barrier(vm, cage, ov_off, sv);
                    return 1;
                }
            }
        }
    } else if (kind == PIC_ADD_OVERFLOW) {
        uint32_t req_icap = sl >> 16;
        uint32_t ov_idx = sl & 0xffffu;
        if (__builtin_expect((ke >> 8) == (vm->proto_epoch & 0x00ffffffu) && icap == req_icap, 1)) {
            uint32_t ov_off; memcpy(&ov_off, cage + obj_off + 8, 4);
            if (__builtin_expect(ov_off != 0u, 1)) {
                uint32_t ov_cap, ov_len;
                memcpy(&ov_cap, cage + ov_off + 4, 4);
                memcpy(&ov_len, cage + ov_off + 8, 4);
                if (__builtin_expect(ov_idx < ov_cap, 1)) {
                    uint32_t sv;
                    if (!try_pack_sv_fast(vm, cage, vv, &sv)) return 0;
                    uint8_t *ovp = cage + ov_off;
                    memcpy(ovp + 16 + (size_t)ov_idx * 4u, &sv, 4);
                    if (ov_idx >= ov_len) {
                        uint32_t nl = ov_idx + 1u;
                        memcpy(ovp + 8, &nl, 4);
                    }
                    memcpy(cage + obj_off + 4, &aux_u32, 4);
                    check_write_barrier(vm, cage, ov_off, sv);
                    return 1;
                }
            }
        }
    } else if (kind == PIC_DICT_INLINE && (ke >> 8) == (vm->dict_epoch & 0x00ffffffu)) {
        if (__builtin_expect(sl < icap, 1)) {
            uint32_t sv;
            if (!try_pack_sv_fast(vm, cage, vv, &sv)) return 0;
            memcpy(cage + obj_off + 16 + (size_t)sl * 4u, &sv, 4);
            check_write_barrier(vm, cage, obj_off, sv);
            return 1;
        }
    } else if (kind == PIC_DICT_OVERFLOW && (ke >> 8) == (vm->dict_epoch & 0x00ffffffu)) {
        if (__builtin_expect(icap == aux_u32, 1)) {
            uint32_t ov_off; memcpy(&ov_off, cage + obj_off + 8, 4);
            if (__builtin_expect(ov_off != 0u, 1)) {
                uint32_t ov_cap; memcpy(&ov_cap, cage + ov_off + 4, 4);
                if (__builtin_expect(sl < ov_cap, 1)) {
                    uint32_t sv;
                    if (!try_pack_sv_fast(vm, cage, vv, &sv)) return 0;
                    memcpy(cage + ov_off + 16 + (size_t)sl * 4u, &sv, 4);
                    check_write_barrier(vm, cage, ov_off, sv);
                    return 1;
                }
            }
        }
    }
    return 0;
}

/* 2-way 2,048-entry megamorphic PutById probe (shared by dispatch.c and AOT). */
int ibex_rt_mega_put(
    VmState *vm,
    uint8_t *cage,
    uint32_t obj_off,
    uint32_t meta,
    uint32_t sh,
    uint16_t atom_id,
    uint64_t vv
) {
    uint32_t mkey = (vm->cur_module_id << 16) | (uint32_t)atom_id;
    uint32_t base = (ic_mix_pair(sh, mkey) & (MEGA_PUT_SETS - 1u)) * 2u;
    const MegaGetEntry *m0 = &vm->mega_put[base];
    if (m0->shape_id == sh && m0->mod_key == mkey) {
        return apply_put_fast_no_gc(vm, cage, obj_off, meta, m0->aux_u32, m0->slot, m0->kind_epoch, vv);
    }
    const MegaGetEntry *m1 = &vm->mega_put[base + 1u];
    if (m1->shape_id == sh && m1->mod_key == mkey) {
        return apply_put_fast_no_gc(vm, cage, obj_off, meta, m1->aux_u32, m1->slot, m1->kind_epoch, vv);
    }
    return 0;
}

/* 2-way content-hashed GetByVal probe for ObjectCell[string] (shared by dispatch.c and AOT). */
int ibex_rt_by_val_get(
    VmState *vm,
    uint8_t *cage,
    const uint8_t *obj,
    uint32_t meta,
    uint32_t sh,
    uint32_t kptr,
    uint64_t *out_val
) {
    uint32_t kh = str_by_val_hash(vm, cage, kptr);
    if (__builtin_expect(kh == 0u, 0)) return 0;
    uint32_t base = (ic_mix_pair(sh, kh) & (BY_VAL_GET_SETS - 1u)) * 2u;
    const ByValEntry *hit = NULL;
    const ByValEntry *e0 = &vm->by_val_get[base];
    if (e0->shape_id == sh && e0->key_hash == kh && str_content_eq(vm, cage, e0->key_str, kptr)) {
        hit = e0;
    } else {
        const ByValEntry *e1 = &vm->by_val_get[base + 1u];
        if (e1->shape_id == sh && e1->key_hash == kh && str_content_eq(vm, cage, e1->key_str, kptr)) {
            hit = e1;
        }
    }
    if (!hit) return 0;
    uint32_t ke = hit->kind_epoch;
    uint32_t kind = ke & 0xffu;
    if (__builtin_expect(kind == PIC_OWN_INLINE, 1)) {
        if (__builtin_expect(hit->slot < (meta >> 16), 1)) {
            uint32_t sv; memcpy(&sv, obj + 16 + (size_t)hit->slot * 4u, 4);
            *out_val = unpack_sv(cage, sv);
            return 1;
        }
    } else if (kind == PIC_OWN_OVERFLOW && __builtin_expect((meta >> 16) == hit->aux_u32, 1)) {
        uint32_t ov_off, ov_len; memcpy(&ov_off, obj + 8, 4);
        if (__builtin_expect(ov_off != 0u, 1)) {
            memcpy(&ov_len, cage + ov_off + 8, 4);
            if (__builtin_expect(hit->slot < ov_len, 1)) {
                uint32_t sv; memcpy(&sv, cage + ov_off + 16 + (size_t)hit->slot * 4u, 4);
                *out_val = unpack_sv(cage, sv);
                return 1;
            }
        }
    } else if (kind == PIC_PROTO_INLINE && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
        uint32_t sv; memcpy(&sv, cage + hit->aux_u32 + 16 + (size_t)hit->slot * 4u, 4);
        *out_val = unpack_sv(cage, sv);
        return 1;
    } else if (kind == PIC_PROTO_OVERFLOW && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
        uint32_t ov_off, ov_len, sv;
        memcpy(&ov_off, cage + hit->aux_u32 + 8, 4);
        if (__builtin_expect(ov_off != 0u, 1)) {
            memcpy(&ov_len, cage + ov_off + 8, 4);
            if (__builtin_expect(hit->slot < ov_len, 1)) {
                memcpy(&sv, cage + ov_off + 16 + (size_t)hit->slot * 4u, 4);
                *out_val = unpack_sv(cage, sv);
                return 1;
            }
        }
    } else if (kind == PIC_DICT_INLINE && (ke >> 8) == (vm->dict_epoch & 0x00ffffffu)) {
        if (__builtin_expect(hit->slot < (meta >> 16), 1)) {
            uint32_t sv; memcpy(&sv, obj + 16 + (size_t)hit->slot * 4u, 4);
            *out_val = unpack_sv(cage, sv);
            return 1;
        }
    } else if (kind == PIC_DICT_OVERFLOW && (ke >> 8) == (vm->dict_epoch & 0x00ffffffu)
               && __builtin_expect((meta >> 16) == hit->aux_u32, 1)) {
        uint32_t ov_off, ov_len; memcpy(&ov_off, obj + 8, 4);
        if (__builtin_expect(ov_off != 0u, 1)) {
            memcpy(&ov_len, cage + ov_off + 8, 4);
            if (__builtin_expect(hit->slot < ov_len, 1)) {
                uint32_t sv; memcpy(&sv, cage + ov_off + 16 + (size_t)hit->slot * 4u, 4);
                *out_val = unpack_sv(cage, sv);
                return 1;
            }
        }
    } else if (kind == PIC_ABSENT && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
        *out_val = ETAG_UNDEFINED;
        return 1;
    } else if (kind == PIC_DICT_ABSENT && (ke >> 8) == (vm->dict_absent_epoch & 0x00ffffffu)) {
        *out_val = ETAG_UNDEFINED;
        return 1;
    }
    return 0;
}

/* 2-way content-hashed PutByVal probe for ObjectCell[string] (shared by dispatch.c and AOT). */
int ibex_rt_by_val_put(
    VmState *vm,
    uint8_t *cage,
    uint32_t obj_off,
    uint32_t meta,
    uint32_t sh,
    uint32_t kptr,
    uint64_t vv
) {
    uint32_t kh = str_by_val_hash(vm, cage, kptr);
    if (__builtin_expect(kh == 0u, 0)) return 0;
    uint32_t base = (ic_mix_pair(sh, kh) & (BY_VAL_PUT_SETS - 1u)) * 2u;
    const ByValEntry *hit = NULL;
    const ByValEntry *e0 = &vm->by_val_put[base];
    if (e0->shape_id == sh && e0->key_hash == kh && str_content_eq(vm, cage, e0->key_str, kptr)) {
        hit = e0;
    } else {
        const ByValEntry *e1 = &vm->by_val_put[base + 1u];
        if (e1->shape_id == sh && e1->key_hash == kh && str_content_eq(vm, cage, e1->key_str, kptr)) {
            hit = e1;
        }
    }
    if (!hit) return 0;
    return apply_put_fast_no_gc(vm, cage, obj_off, meta, hit->aux_u32, hit->slot, hit->kind_epoch, vv);
}

/* 2-way content-hashed Object.hasOwn / hasOwnProperty probe backed by by_val_get. */
int ibex_rt_by_val_has_own(
    VmState *vm,
    uint8_t *cage,
    uint32_t sh,
    uint32_t kptr,
    uint64_t *out_val
) {
    uint32_t kh = str_by_val_hash(vm, cage, kptr);
    if (__builtin_expect(kh == 0u, 0)) return 0;
    uint32_t base = (ic_mix_pair(sh, kh) & (BY_VAL_GET_SETS - 1u)) * 2u;
    const ByValEntry *hit = NULL;
    const ByValEntry *e0 = &vm->by_val_get[base];
    if (e0->shape_id == sh && e0->key_hash == kh && str_content_eq(vm, cage, e0->key_str, kptr)) {
        hit = e0;
    } else {
        const ByValEntry *e1 = &vm->by_val_get[base + 1u];
        if (e1->shape_id == sh && e1->key_hash == kh && str_content_eq(vm, cage, e1->key_str, kptr)) {
            hit = e1;
        }
    }
    if (!hit) return 0;
    uint32_t ke = hit->kind_epoch;
    uint32_t kind = ke & 0xffu;
    if (kind == PIC_OWN_INLINE || kind == PIC_OWN_OVERFLOW) {
        *out_val = ETAG_TRUE;
        return 1;
    }
    if ((kind == PIC_DICT_INLINE || kind == PIC_DICT_OVERFLOW)
        && (ke >> 8) == (vm->dict_epoch & 0x00ffffffu)) {
        *out_val = ETAG_TRUE;
        return 1;
    }
    if ((kind == PIC_ABSENT || kind == PIC_PROTO_INLINE || kind == PIC_PROTO_OVERFLOW)
        && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
        *out_val = ETAG_FALSE;
        return 1;
    }
    if (kind == PIC_DICT_ABSENT && (ke >> 8) == (vm->dict_absent_epoch & 0x00ffffffu)) {
        *out_val = ETAG_FALSE;
        return 1;
    }
    return 0;
}

/* 2-way Symbol & non-negative int32 ByVal GET cache (LLP 0021.000). */
int ibex_rt_sym_val_get(
    const VmState *vm,
    const uint8_t *cage,
    const uint8_t *obj,
    uint32_t meta,
    uint32_t sh,
    uint32_t sym_key,
    uint64_t *out_val
) {
    uint32_t base = (ic_mix_pair(sh, sym_key) & (SYM_VAL_GET_SETS - 1u)) * 2u;
    const SymValEntry *hit = NULL;
    const SymValEntry *e0 = &vm->sym_val_get[base];
    if (e0->shape_id == sh && e0->key_id == sym_key) {
        hit = e0;
    } else {
        const SymValEntry *e1 = &vm->sym_val_get[base + 1u];
        if (e1->shape_id == sh && e1->key_id == sym_key) hit = e1;
    }
    if (!hit) return 0;
    uint32_t ke = hit->kind_epoch;
    uint32_t kind = ke & 0xffu;
    if (__builtin_expect(kind == PIC_OWN_INLINE, 1)) {
        if (__builtin_expect(hit->slot < (meta >> 16), 1)) {
            uint32_t sv; memcpy(&sv, obj + 16 + (size_t)hit->slot * 4u, 4);
            *out_val = unpack_sv(cage, sv);
            return 1;
        }
    } else if (kind == PIC_OWN_OVERFLOW && __builtin_expect((meta >> 16) == hit->aux_u32, 1)) {
        uint32_t ov_off, ov_len; memcpy(&ov_off, obj + 8, 4);
        if (__builtin_expect(ov_off != 0u, 1)) {
            memcpy(&ov_len, cage + ov_off + 8, 4);
            if (__builtin_expect(hit->slot < ov_len, 1)) {
                uint32_t sv; memcpy(&sv, cage + ov_off + 16 + (size_t)hit->slot * 4u, 4);
                *out_val = unpack_sv(cage, sv);
                return 1;
            }
        }
    } else if (kind == PIC_PROTO_INLINE && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
        uint32_t sv; memcpy(&sv, cage + hit->aux_u32 + 16 + (size_t)hit->slot * 4u, 4);
        *out_val = unpack_sv(cage, sv);
        return 1;
    } else if (kind == PIC_PROTO_OVERFLOW && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
        uint32_t ov_off, ov_len, sv;
        memcpy(&ov_off, cage + hit->aux_u32 + 8, 4);
        if (__builtin_expect(ov_off != 0u, 1)) {
            memcpy(&ov_len, cage + ov_off + 8, 4);
            if (__builtin_expect(hit->slot < ov_len, 1)) {
                memcpy(&sv, cage + ov_off + 16 + (size_t)hit->slot * 4u, 4);
                *out_val = unpack_sv(cage, sv);
                return 1;
            }
        }
    } else if (kind == PIC_DICT_INLINE && (ke >> 8) == (vm->dict_epoch & 0x00ffffffu)) {
        if (__builtin_expect(hit->slot < (meta >> 16), 1)) {
            uint32_t sv; memcpy(&sv, obj + 16 + (size_t)hit->slot * 4u, 4);
            *out_val = unpack_sv(cage, sv);
            return 1;
        }
    } else if (kind == PIC_DICT_OVERFLOW && (ke >> 8) == (vm->dict_epoch & 0x00ffffffu)
               && __builtin_expect((meta >> 16) == hit->aux_u32, 1)) {
        uint32_t ov_off, ov_len; memcpy(&ov_off, obj + 8, 4);
        if (__builtin_expect(ov_off != 0u, 1)) {
            memcpy(&ov_len, cage + ov_off + 8, 4);
            if (__builtin_expect(hit->slot < ov_len, 1)) {
                uint32_t sv; memcpy(&sv, cage + ov_off + 16 + (size_t)hit->slot * 4u, 4);
                *out_val = unpack_sv(cage, sv);
                return 1;
            }
        }
    } else if (kind == PIC_ABSENT && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
        *out_val = ETAG_UNDEFINED;
        return 1;
    } else if (kind == PIC_DICT_ABSENT && (ke >> 8) == (vm->dict_absent_epoch & 0x00ffffffu)) {
        *out_val = ETAG_UNDEFINED;
        return 1;
    }
    return 0;
}

/* 2-way Symbol & non-negative int32 ByVal PUT cache (LLP 0021.000). */
int ibex_rt_sym_val_put(
    VmState *vm,
    uint8_t *cage,
    uint32_t obj_off,
    uint32_t meta,
    uint32_t sh,
    uint32_t sym_key,
    uint64_t vv
) {
    uint32_t base = (ic_mix_pair(sh, sym_key) & (SYM_VAL_PUT_SETS - 1u)) * 2u;
    const SymValEntry *hit = NULL;
    const SymValEntry *e0 = &vm->sym_val_put[base];
    if (e0->shape_id == sh && e0->key_id == sym_key) {
        hit = e0;
    } else {
        const SymValEntry *e1 = &vm->sym_val_put[base + 1u];
        if (e1->shape_id == sh && e1->key_id == sym_key) hit = e1;
    }
    if (!hit) return 0;
    return apply_put_fast_no_gc(vm, cage, obj_off, meta, hit->aux_u32, hit->slot, hit->kind_epoch, vv);
}

/* Evicting 256-entry ObjectCell.length + spec-exact ClosureCell.length lookup. */
int ibex_rt_obj_get_length(
    const VmState *vm,
    const uint8_t *cage,
    const uint8_t *obj,
    uint32_t meta,
    uint64_t *out_val
) {
    uint32_t ck = meta & 0xffu;
    if (ck == CELL_OBJECT) {
        uint32_t sh; memcpy(&sh, obj + 4, 4);
        if (__builtin_expect(sh == 0u, 0)) return 0;
        const ObjLenEntry *le = &vm->obj_len_cache[(sh * 2654435761u) & OBJ_LEN_MASK];
        if (__builtin_expect(le->shape_id != sh, 0)) return 0;
        uint32_t ke = le->kind_epoch;
        uint32_t kind = ke & 0xffu;
        if (__builtin_expect(kind == PIC_OWN_INLINE, 1)) {
            if (__builtin_expect(le->slot < (meta >> 16), 1)) {
                uint32_t sv; memcpy(&sv, obj + 16 + (size_t)le->slot * 4u, 4);
                *out_val = unpack_sv(cage, sv);
                return 1;
            }
        } else if (kind == PIC_OWN_OVERFLOW && __builtin_expect((meta >> 16) == le->aux_u32, 1)) {
            uint32_t ov_off, ov_len; memcpy(&ov_off, obj + 8, 4);
            if (__builtin_expect(ov_off != 0u, 1)) {
                memcpy(&ov_len, cage + ov_off + 8, 4);
                if (__builtin_expect(le->slot < ov_len, 1)) {
                    uint32_t sv; memcpy(&sv, cage + ov_off + 16 + (size_t)le->slot * 4u, 4);
                    *out_val = unpack_sv(cage, sv);
                    return 1;
                }
            }
        } else if (kind == PIC_PROTO_INLINE && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
            uint32_t sv; memcpy(&sv, cage + le->aux_u32 + 16 + (size_t)le->slot * 4u, 4);
            *out_val = unpack_sv(cage, sv);
            return 1;
        } else if (kind == PIC_PROTO_OVERFLOW && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
            uint32_t ov_off, ov_len, sv;
            memcpy(&ov_off, cage + le->aux_u32 + 8, 4);
            if (__builtin_expect(ov_off != 0u, 1)) {
                memcpy(&ov_len, cage + ov_off + 8, 4);
                if (__builtin_expect(le->slot < ov_len, 1)) {
                    memcpy(&sv, cage + ov_off + 16 + (size_t)le->slot * 4u, 4);
                    *out_val = unpack_sv(cage, sv);
                    return 1;
                }
            }
        } else if (kind == PIC_OWN_GETTER
                   || (kind == PIC_PROTO_GETTER && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu))) {
            const uint8_t *h = (kind == PIC_OWN_GETTER) ? obj : (cage + le->aux_u32);
            uint32_t hm, acc_sv;
            memcpy(&hm, h, 4);
            uint32_t hic = hm >> 16;
            if (le->slot < hic) {
                memcpy(&acc_sv, h + 16 + (size_t)le->slot * 4u, 4);
            } else {
                uint32_t ov_off, ov_len;
                memcpy(&ov_off, h + 8, 4);
                if (ov_off == 0u) return 0;
                memcpy(&ov_len, cage + ov_off + 8, 4);
                if (le->slot - hic >= ov_len) return 0;
                memcpy(&acc_sv, cage + ov_off + 16 + (size_t)(le->slot - hic) * 4u, 4);
            }
            if ((acc_sv & STAG_MASK) == STAG_CELL) {
                uint32_t gsv;
                memcpy(&gsv, cage + (acc_sv & ~7u) + 16, 4);
                if (gsv == SV_UNDEFINED) { *out_val = ETAG_UNDEFINED; return 1; }
                if ((gsv & STAG_MASK) == STAG_OBJECT) { *out_val = PTAG_OBJECT | (uint64_t)(gsv & ~7u); return 2; }
            }
        } else if (kind == PIC_ABSENT && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
            *out_val = ETAG_UNDEFINED;
            return 1;
        }
        return 0;
    }
    if (ck == CELL_CLOSURE && (meta & FLAG_FN_LENGTH_DELETED) == 0u) {
        uint32_t props, cl_mod, fn_id;
        memcpy(&props, obj + 16, 4);
        memcpy(&cl_mod, obj + 20, 4);
        memcpy(&fn_id, obj + 4, 4);
        if (props == 0u && cl_mod == vm->cur_module_id && fn_id < vm->num_funcs) {
            const FuncExecMeta *fm = &vm->funcs[fn_id];
            uint32_t flen = (fm->flags & FUNC_FLAG_HAS_SPEC_LENGTH)
                ? ((uint32_t)(fm->flags >> FUNC_SPEC_LENGTH_SHIFT) & 0xffu)
                : (uint32_t)fm->num_params;
            *out_val = f64_to_u64((double)flen);
            return 1;
        }
    }
    return 0;
}

/* =========================================================================
 * LLP 0020.003: T1b-safe C StringExternalCell unique-tip tail-append & str+int32
 * ========================================================================= */

/* Resolve a GC-owned mutable StringExternalCell strictly from its validated EPT handle
 * (rejects arena/borrowed handles; derives both pointer and used_len watermark from the same slot). */
static inline int ept_resolve_owned_string_mut(
    const VmState *vm,
    uint32_t handle,
    uint8_t **out_ptr,
    uint32_t *out_cap,
    uint32_t *out_idx
) {
    if (__builtin_expect(handle == 0u || (handle & EPT_ARENA_BIT) != 0u, 0)) return 0;
    uint32_t idx = handle & EPT_INDEX_MASK;
    uint32_t hgen = (handle >> EPT_GEN_SHIFT) & EPT_GEN_MASK;
    if (__builtin_expect(hgen == 0u || idx >= vm->ept_len || idx >= vm->ept_used_len_count, 0)) return 0;
    const EptEntry *e = &vm->ept_entries[idx];
    if (__builtin_expect(
            e->ptr == NULL
                || (e->tag_flags & 0xffu) != EPT_KIND_STRING
                || ((e->tag_flags >> 16u) & EPT_GEN_MASK) != hgen,
            0)) {
        return 0;
    }
    *out_ptr = e->ptr;
    *out_cap = e->byte_len;
    *out_idx = idx;
    return 1;
}

/* Format signed int32 safely (zero UB on INT32_MIN) into `buf[12]`. Returns byte length. */
static inline uint32_t fmt_i32_ascii(int32_t iv, uint8_t buf[12]) {
    uint8_t tmp[12];
    uint32_t n = 0u;
    int neg = iv < 0;
    uint32_t mag = neg ? (0u - (uint32_t)iv) : (uint32_t)iv;
    do {
        tmp[n++] = (uint8_t)('0' + (mag % 10u));
        mag /= 10u;
    } while (mag != 0u);
    uint32_t out = 0u;
    if (neg) buf[out++] = '-';
    while (n > 0u) buf[out++] = tmp[--n];
    return out;
}

static inline int try_append_bytes_to_ext_tip(
    VmState *vm,
    uint8_t *cage,
    const uint8_t *pa,
    uint32_t ma,
    uint32_t ua,
    const uint8_t *rhs,
    uint32_t rhs_bytes,
    uint32_t rhs_units,
    uint64_t *out_val
) {
    if ((ma & (0xffu | FLAG_EXTERNAL | FLAG_COW | FLAG_HOST_ARENA)) != (CELL_STRING_EXT | FLAG_EXTERNAL)) {
        return 0;
    }
    uint64_t new_units64 = (uint64_t)ua + (uint64_t)rhs_units;
    if (__builtin_expect(new_units64 > (uint64_t)IBEX_MAX_STRING_LEN, 0)) return 0;
    uint32_t a_handle, a_byte_len;
    memcpy(&a_handle, pa + 16, 4);
    memcpy(&a_byte_len, pa + 24, 4);
    uint8_t *a_buf;
    uint32_t a_cap, idx;
    if (!ept_resolve_owned_string_mut(vm, a_handle, &a_buf, &a_cap, &idx)) return 0;
    if (vm->ept_used_lens[idx] != a_byte_len) return 0;
    uint64_t new_bytes64 = (uint64_t)a_byte_len + (uint64_t)rhs_bytes;
    if (new_bytes64 > (uint64_t)a_cap) return 0;
    if (__builtin_expect(vm->nursery_ptr + 32u > vm->nursery_end, 0)) return 0;
    if (rhs_bytes > 0u) memcpy(a_buf + a_byte_len, rhs, rhs_bytes);
    uint32_t new_bytes = (uint32_t)new_bytes64;
    uint32_t new_units = (uint32_t)new_units64;
    vm->ept_used_lens[idx] = new_bytes;
    uint32_t off = vm->nursery_ptr;
    vm->nursery_ptr = off + 32u;
    uint8_t *dst = cage + off;
    uint32_t flags = (ma & FLAG_TWO_BYTE) | FLAG_EXTERNAL;
    uint64_t w0 = (uint64_t)(CELL_STRING_EXT | flags) | ((uint64_t)new_units << 32);
    uint64_t w1 = (uint64_t)idx << 32; /* hash = 0, ext_id = idx */
    uint64_t w2 = (uint64_t)a_handle;  /* ept_handle, ept_pad = 0 */
    uint64_t w3 = (uint64_t)new_bytes; /* byte_len, pad = 0 */
    memcpy(dst, &w0, 8);
    memcpy(dst + 8, &w1, 8);
    memcpy(dst + 16, &w2, 8);
    memcpy(dst + 24, &w3, 8);
    *out_val = PTAG_STRING | (uint64_t)off;
    return 1;
}

static inline int bump_inline_ascii_cat(
    VmState *vm,
    uint8_t *cage,
    const uint8_t *sa,
    uint32_t ba,
    const uint8_t *sb,
    uint32_t bb,
    uint64_t *out_val
) {
    uint32_t tot = ba + bb;
    if (tot > 512u) return 0;
    uint32_t sz = (16u + tot + 7u) & ~7u;
    if (__builtin_expect(vm->nursery_ptr + sz > vm->nursery_end, 0)) return 0;
    uint32_t off = vm->nursery_ptr;
    vm->nursery_ptr = off + sz;
    uint8_t *dst = cage + off;
    uint64_t hdr0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)tot << 32);
    uint64_t hdr1 = (uint64_t)tot << 32;
    memcpy(dst, &hdr0, 8);
    memcpy(dst + 8, &hdr1, 8);
    uint8_t *out = dst + 16;
    if (ba > 0u) memcpy(out, sa, ba);
    if (bb > 0u) memcpy(out + ba, sb, bb);
    *out_val = PTAG_STRING | (uint64_t)off;
    return 1;
}

static inline int prim_to_ascii_buf(uint64_t v, uint8_t buf[12], const uint8_t **out_ptr, uint32_t *out_len) {
    if (v < FIRST_TAG_BITS) {
        double d = u64_to_f64(v);
        /* Range guard BEFORE cast to int32_t avoids UBSan float-cast-overflow on NaN/Inf/large doubles. */
        if (d >= -2147483648.0 && d <= 2147483647.0) {
            int32_t iv = (int32_t)d;
            if ((double)iv == d) {
                *out_len = fmt_i32_ascii(iv, buf);
                *out_ptr = buf;
                return 1;
            }
        }
        return 0;
    }
    if (v == ETAG_TRUE) { *out_ptr = (const uint8_t *)"true"; *out_len = 4u; return 1; }
    if (v == ETAG_FALSE) { *out_ptr = (const uint8_t *)"false"; *out_len = 5u; return 1; }
    if (v == ETAG_NULL) { *out_ptr = (const uint8_t *)"null"; *out_len = 4u; return 1; }
    if (v == ETAG_UNDEFINED) { *out_ptr = (const uint8_t *)"undefined"; *out_len = 9u; return 1; }
    return 0;
}

/* Shared fast string concatenation helper:
 * 1. String + String: empty shortcuts, matching-encoding unique-tip StringExternalCell tail append,
 *    inline 1-byte concat <= 512 bytes.
 * 2. String + int32/bool/null/undefined and int32/bool/null/undefined + String:
 *    direct tail append onto 1-byte StringExternalCell or inline 1-byte nursery concat. */
int ibex_rt_str_concat_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t a,
    uint64_t b,
    uint64_t *out_val
) {
    if (__builtin_expect(vm->gc_stress != 0u, 0)) return 0;
    int a_str = (a & PTAG_MASK) == PTAG_STRING;
    int b_str = (b & PTAG_MASK) == PTAG_STRING;
    if (__builtin_expect(a_str && b_str, 1)) {
        const uint8_t *pa = cage + (uint32_t)a;
        const uint8_t *pb = cage + (uint32_t)b;
        uint32_t ma, mb;
        memcpy(&ma, pa, 4);
        memcpy(&mb, pb, 4);
        const uint8_t *sa, *sb;
        uint32_t ua, ub, ba, bb;
        if (!str_raw_view(vm, cage, pa, ma, &sa, &ua, &ba)
            || !str_raw_view(vm, cage, pb, mb, &sb, &ub, &bb)) {
            return 0;
        }
        if (__builtin_expect(ua == 0u, 0)) { *out_val = b; return 1; }
        if (__builtin_expect(ub == 0u, 0)) { *out_val = a; return 1; }
        if (((ma ^ mb) & FLAG_TWO_BYTE) == 0u) {
            if (try_append_bytes_to_ext_tip(vm, cage, pa, ma, ua, sb, bb, ub, out_val)) {
                return 1;
            }
            if ((ma & FLAG_TWO_BYTE) == 0u) {
                return bump_inline_ascii_cat(vm, cage, sa, ba, sb, bb, out_val);
            }
        }
        return 0;
    }
    if (a_str && !b_str) {
        uint8_t tmp[12];
        const uint8_t *sb;
        uint32_t bb;
        if (!prim_to_ascii_buf(b, tmp, &sb, &bb)) return 0;
        const uint8_t *pa = cage + (uint32_t)a;
        uint32_t ma; memcpy(&ma, pa, 4);
        if ((ma & FLAG_TWO_BYTE) != 0u) return 0;
        const uint8_t *sa;
        uint32_t ua, ba;
        if (!str_raw_view(vm, cage, pa, ma, &sa, &ua, &ba)) return 0;
        if (try_append_bytes_to_ext_tip(vm, cage, pa, ma, ua, sb, bb, bb, out_val)) {
            return 1;
        }
        return bump_inline_ascii_cat(vm, cage, sa, ba, sb, bb, out_val);
    }
    if (!a_str && b_str) {
        uint8_t tmp[12];
        const uint8_t *sa;
        uint32_t ba;
        if (!prim_to_ascii_buf(a, tmp, &sa, &ba)) return 0;
        const uint8_t *pb = cage + (uint32_t)b;
        uint32_t mb; memcpy(&mb, pb, 4);
        if ((mb & FLAG_TWO_BYTE) != 0u) return 0;
        const uint8_t *sb;
        uint32_t ub, bb;
        if (!str_raw_view(vm, cage, pb, mb, &sb, &ub, &bb)) return 0;
        return bump_inline_ascii_cat(vm, cage, sa, ba, sb, bb, out_val);
    }
    return 0;
}

/* Shared GC-free fast path for Opcode::DefineOwnById (LLP 0020.002).
 * Uses ONLY the instruction's own Pic4 (never mega_put); checks !FLAG_FROZEN;
 * ignores prototype setters since [[DefineOwnProperty]] never walks prototypes. */
int ibex_rt_define_own_by_id(
    VmState *vm,
    uint8_t *cage,
    uint64_t ov,
    uint64_t vv,
    const Pic4 *pic
) {
    if (__builtin_expect((ov & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
    uint32_t obj_off = (uint32_t)ov;
    uint8_t *o = cage + obj_off;
    uint64_t ohdr;
    memcpy(&ohdr, o, 8);
    uint32_t meta = (uint32_t)ohdr;
    if (__builtin_expect((meta & (0xffu | FLAG_FROZEN)) != CELL_OBJECT, 0)) return 0;
    uint32_t sh = (uint32_t)(ohdr >> 32);
    uint32_t icap = meta >> 16;
    const PicEntry *e = pic->entries;
    if (__builtin_expect(e->shape_id != sh, 0)) {
        if (e[1].shape_id == sh) e += 1;
        else if (e[2].shape_id == sh) e += 2;
        else if (e[3].shape_id == sh) e += 3;
        else return 0;
    }
    uint32_t kind = e->kind_epoch & 0xffu;
    uint32_t sl = e->slot;
    uint32_t sv;
    if (__builtin_expect(kind == PIC_ADD_INLINE && sl < icap, 1)) {
        if (!try_pack_sv_fast(vm, cage, vv, &sv)) return 0;
        memcpy(o + 16 + (size_t)sl * 4u, &sv, 4);
        memcpy(o + 4, &e->aux_u32, 4);
        check_write_barrier(vm, cage, obj_off, sv);
        return 1;
    }
    if (kind == PIC_OWN_INLINE && __builtin_expect(sl < icap, 1)) {
        if (!try_pack_sv_fast(vm, cage, vv, &sv)) return 0;
        memcpy(o + 16 + (size_t)sl * 4u, &sv, 4);
        check_write_barrier(vm, cage, obj_off, sv);
        return 1;
    }
    if (kind == PIC_OWN_OVERFLOW && icap == e->aux_u32) {
        uint32_t ov_off; memcpy(&ov_off, o + 8, 4);
        if (ov_off != 0u) {
            uint32_t ov_cap; memcpy(&ov_cap, cage + ov_off + 4, 4);
            if (sl < ov_cap && try_pack_sv_fast(vm, cage, vv, &sv)) {
                memcpy(cage + ov_off + 16 + (size_t)sl * 4u, &sv, 4);
                check_write_barrier(vm, cage, ov_off, sv);
                return 1;
            }
        }
    } else if (kind == PIC_ADD_OVERFLOW && icap == (sl >> 16)) {
        uint32_t ov_idx = sl & 0xffffu;
        uint32_t ov_off; memcpy(&ov_off, o + 8, 4);
        if (ov_off != 0u) {
            uint32_t ov_cap, ov_len;
            memcpy(&ov_cap, cage + ov_off + 4, 4);
            memcpy(&ov_len, cage + ov_off + 8, 4);
            if (ov_idx < ov_cap && try_pack_sv_fast(vm, cage, vv, &sv)) {
                uint8_t *ovp = cage + ov_off;
                memcpy(ovp + 16 + (size_t)ov_idx * 4u, &sv, 4);
                if (ov_idx >= ov_len) { uint32_t nl = ov_idx + 1u; memcpy(ovp + 8, &nl, 4); }
                memcpy(o + 4, &e->aux_u32, 4);
                check_write_barrier(vm, cage, ov_off, sv);
                return 1;
            }
        }
    }
    return 0;
}

/* GC-immune ShapeKeysCache nursery allocator shared by Object.keys(11) and ForInKeys(568). */
int ibex_try_shape_keys_alloc(VmState *vm, uint8_t *cage, uint64_t ov, uint64_t *out_res) {
    if (vm->gc_stress || (ov & PTAG_MASK) != PTAG_OBJECT) return 0;
    const uint8_t *o = cage + (uint32_t)ov;
    uint64_t ohdr; memcpy(&ohdr, o, 8);
    if (__builtin_expect(((uint32_t)ohdr & 0xffu) != CELL_OBJECT, 0)) return 0;
    uint32_t sh = (uint32_t)(ohdr >> 32);
    const ShapeKeysEntry *ke = &vm->shape_keys_cache[(sh * 2654435761u) & 255u];
    if (__builtin_expect(sh == 0u || ke->shape_id != sh, 0)) return 0;
    uint32_t n = ke->count;
    uint32_t cap = n < 4u ? 4u : n;
    uint32_t sv_sz = (16u + cap * 4u + 7u) & ~7u;
    uint32_t tot_sz = sv_sz + 24u;
    if (__builtin_expect(n > 16u || vm->nursery_ptr + tot_sz > vm->nursery_end, 0)) return 0;
    uint32_t svs[16];
    for (uint32_t _i = 0; _i < n; _i++) {
        uint32_t aid = ke->atoms[_i];
        if (__builtin_expect(aid >= vm->atom_cells_len, 0)) return 0;
        uint32_t sc = vm->atom_cells[aid];
        if (__builtin_expect(sc == 0u, 0)) return 0;
        svs[_i] = sc | STAG_STRING;
    }
    uint32_t st_off = vm->nursery_ptr;
    uint32_t arr_off = st_off + sv_sz;
    vm->nursery_ptr = arr_off + 24u;
    uint8_t *st = cage + st_off;
    uint64_t sh0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)cap << 32);
    uint64_t sh1 = (uint64_t)n;
    memcpy(st, &sh0, 8); memcpy(st + 8, &sh1, 8);
    if (n > 0u) memcpy(st + 16, svs, (size_t)n * 4u);
    for (uint32_t _i = n; _i < cap; _i++) {
        uint32_t emp = SV_EMPTY;
        memcpy(st + 16 + (size_t)_i * 4u, &emp, 4);
    }
    uint8_t *ar = cage + arr_off;
    uint64_t ah0 = (uint64_t)(CELL_ARRAY | (1u << 16)) | ((uint64_t)n << 32);
    uint64_t ah1 = (uint64_t)vm->array_proto | ((uint64_t)st_off << 32);
    uint64_t ah2 = ((uint64_t)vm->empty_shape_id) << 32;
    memcpy(ar, &ah0, 8); memcpy(ar + 8, &ah1, 8); memcpy(ar + 16, &ah2, 8);
    *out_res = PTAG_OBJECT | (uint64_t)arr_off;
    return 1;
}

/* Lockdown-safe Object.assign(target, s1[, s2[, s3]]) supporting both empty & non-empty targets (LLP 0022). */
int ibex_try_object_assign_fast(
    VmState *vm,
    uint8_t *cage,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_res
) {
    if (argc < 2u || argc > 4u || (args[0] & PTAG_MASK) != PTAG_OBJECT
        || vm->obj_proto_assign_clean_epoch != vm->proto_epoch) return 0;
    uint32_t t_off = (uint32_t)args[0];
    uint8_t *t = cage + t_off;
    uint64_t th0, th1; memcpy(&th0, t, 8); memcpy(&th1, t + 8, 8);
    uint32_t tmeta = (uint32_t)th0, cur_tsh = (uint32_t)(th0 >> 32);
    uint32_t tov = (uint32_t)th1, tproto = (uint32_t)(th1 >> 32);
    uint32_t ticap = tmeta >> 16;
    if ((tmeta & (0xffu | FLAG_FROZEN | FLAG_IMMUTABLE_PROTO)) != CELL_OBJECT
        || tov != 0u || (tproto != vm->object_proto && tproto != 0u)) return 0;
    struct { uint8_t kind; uint32_t s_off; uint32_t dst_sh; const ShapeAssignEntry *sa; const AssignTransEntry *at; } plans[3];
    uint32_t nsrc = argc - 1u;
    for (uint32_t _a = 0; _a < nsrc; _a++) {
        uint64_t sv = args[_a + 1u];
        if (sv == ETAG_NULL || sv == ETAG_UNDEFINED) {
            plans[_a].kind = 0u;
            continue;
        }
        if ((sv & PTAG_MASK) != PTAG_OBJECT) return 0;
        uint32_t s_off = (uint32_t)sv;
        if (s_off == t_off) return 0;
        const uint8_t *s = cage + s_off;
        uint64_t sh0, sh1; memcpy(&sh0, s, 8); memcpy(&sh1, s + 8, 8);
        uint32_t smeta = (uint32_t)sh0, ssh = (uint32_t)(sh0 >> 32), sov = (uint32_t)sh1;
        uint32_t sicap = smeta >> 16;
        if ((smeta & 0xffu) != CELL_OBJECT || sov != 0u || ssh == 0u) return 0;
        if (cur_tsh == vm->empty_shape_id) {
            const ShapeAssignEntry *ae = &vm->shape_assign_cache[(ssh * 2654435761u) & 255u];
            if (ae->shape_id == ssh && (ae->flags & 1u) != 0u && ae->slot_count <= sicap && ae->slot_count <= ticap) {
                plans[_a].kind = 1u; plans[_a].s_off = s_off; plans[_a].dst_sh = ssh; plans[_a].sa = ae;
                cur_tsh = ssh;
                continue;
            }
        }
        const AssignTransEntry *at = &vm->assign_trans_cache[ic_mix_pair(cur_tsh, ssh) & 63u];
        if (at->tgt_sh == cur_tsh && at->src_sh == ssh && at->count <= 12u
            && (uint32_t)at->max_src_slot < sicap && (uint32_t)at->max_tgt_slot < ticap) {
            plans[_a].kind = 2u; plans[_a].s_off = s_off; plans[_a].dst_sh = at->dst_sh; plans[_a].at = at;
            cur_tsh = at->dst_sh;
            continue;
        }
        return 0;
    }
    int in_nursery = (t_off - vm->nursery_start) < vm->nursery_size;
    for (uint32_t _a = 0; _a < nsrc; _a++) {
        if (plans[_a].kind == 1u) {
            uint32_t sc = plans[_a].sa->slot_count;
            const uint8_t *s = cage + plans[_a].s_off;
            if (sc > 0u) {
                memcpy(t + 16, s + 16, (size_t)sc * 4u);
                if (!in_nursery) {
                    for (uint32_t _i = 0; _i < sc; _i++) {
                        uint32_t sv; memcpy(&sv, t + 16 + (size_t)_i * 4u, 4);
                        check_write_barrier(vm, cage, t_off, sv);
                    }
                }
            }
        } else if (plans[_a].kind == 2u) {
            const AssignTransEntry *at = plans[_a].at;
            const uint8_t *s = cage + plans[_a].s_off;
            uint32_t cnt = at->count;
            for (uint32_t _i = 0; _i < cnt; _i++) {
                uint32_t sv; memcpy(&sv, s + 16 + (size_t)at->src_slots[_i] * 4u, 4);
                memcpy(t + 16 + (size_t)at->tgt_slots[_i] * 4u, &sv, 4);
                if (!in_nursery) check_write_barrier(vm, cage, t_off, sv);
            }
        }
    }
    memcpy(t + 4, &cur_tsh, 4);
    *out_res = args[0];
    return 1;
}

/* Shape-keyed zero-FFI `instanceof` fast path (LLP 0022).
 * Soundness: `InstanceOfEntry` matches `(rhs_props_shape, proto_epoch)` proving
 * `rhs` inherits unmodified `Function.prototype[Symbol.hasInstance]`, is not a
 * BoundCallback, has no own `Symbol.hasInstance`, and stores `prototype` as an
 * own inline data slot (read live on every check so `Ctor.prototype = X` stays exact). */
int ibex_rt_instanceof_fast(
    const VmState *vm,
    const uint8_t *cage,
    uint64_t lhs,
    uint64_t rhs,
    uint32_t *out_res
) {
    if (__builtin_expect((rhs & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
    const uint8_t *ro = cage + (uint32_t)rhs;
    uint64_t rh0; memcpy(&rh0, ro, 8);
    uint32_t rk = (uint32_t)rh0 & 0xffu;
    if (rk != CELL_CLOSURE) {
        if (rk != CELL_NATIVE_FN || (uint32_t)(rh0 >> 32) == 160u) return 0;
    }
    uint32_t rproto, rprops;
    memcpy(&rproto, ro + 8, 4);
    memcpy(&rprops, ro + 16, 4);
    if (rproto != vm->function_proto || rprops == 0u) return 0;
    const uint8_t *po = cage + rprops;
    uint64_t ph0; memcpy(&ph0, po, 8);
    uint32_t pmeta = (uint32_t)ph0, psh = (uint32_t)(ph0 >> 32);
    if ((pmeta & 0xffu) != CELL_OBJECT || psh == 0u) return 0;
    const InstanceOfEntry *e = &vm->instanceof_cache[(psh * 2654435761u) & 15u];
    if (__builtin_expect(
            e->rhs_props_shape != psh || e->proto_epoch != vm->proto_epoch
                || (uint32_t)e->proto_slot >= (pmeta >> 16),
            0)) {
        return 0;
    }
    /* ES2024 OrdinaryHasInstance checks Type(lhs) is Object BEFORE reading rhs.prototype. */
    if ((lhs & PTAG_MASK) != PTAG_OBJECT) {
        *out_res = 0u;
        return 1;
    }
    uint32_t psv; memcpy(&psv, po + 16 + (size_t)e->proto_slot * 4u, 4);
    if (__builtin_expect((psv & STAG_MASK) != STAG_OBJECT, 0)) return 0;
    uint32_t target_proto = psv & ~7u;
    const uint8_t *lo = cage + (uint32_t)lhs;
    uint32_t lmeta; memcpy(&lmeta, lo, 4);
    uint32_t lk = lmeta & 0xffu, cur;
    if (lk == CELL_OBJECT) {
        memcpy(&cur, lo + 12, 4);
    } else if (lk == CELL_ARRAY || lk == CELL_PROMISE || lk == CELL_MAP || lk == CELL_SET
               || lk == CELL_WEAKMAP || lk == CELL_REGEXP || lk == CELL_CLOSURE
               || lk == CELL_NATIVE_FN) {
        memcpy(&cur, lo + 8, 4);
    } else {
        return 0;
    }
    for (int hop = 0; hop < 8; hop++) {
        if (cur == target_proto) { *out_res = 1u; return 1; }
        if (cur == 0u) { *out_res = 0u; return 1; }
        const uint8_t *co = cage + cur;
        uint32_t cm; memcpy(&cm, co, 4);
        if (__builtin_expect((cm & 0xffu) != CELL_OBJECT, 0)) return 0;
        memcpy(&cur, co + 12, 4);
    }
    return 0;
}
