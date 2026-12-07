/*
 * Ibex 3 Bytecode Interpreter (`dispatch.c`)
 *
 * Single C source compiled with zero-prologue computed-goto threaded dispatch
 * (`IBEX_USE_CGOTO`) on Clang/GCC x86-64 & aarch64, with a macro-selected
 * portable `switch` fallback.
 *
 * All 6 hot interpreter values (`vm`, `ip`, `regs`, `cage`, `ics`, `budget`) stay
 * pinned in hardware registers across opcodes with ZERO per-instruction stack pushes/pops.
 *
 * @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — threaded dispatch & 4-entry PICs
 */

#include "dispatch_abi.h"
#include "dispatch_fast_inline.h"
#include "ibex_isa_gen.h"

/*
 * Shared zero-GC-safepoint C fast paths for hot native builtins.
 * Used by both `dispatch.c` (`L_call_native_slow`) and `ibex-aot` (avoiding
 * register spills and Rust FFI crossings on hot string/array/map/set/math calls).
 */
/* 2-way set-associative unified mega_get probe (GetById, ObjectCell .length, Symbol GetByVal).
 * @ref LLP 0007.015#21-full-pic-stale-epoch-refresh--unified-2-way-mega_get-slowrs-pic_cachers-dispatchc-dispatch_objincc-emit_icrs-emitrs — 2-way unified mega_get probe
 */
static __attribute__((noinline)) int ibex_try_mega_get_key(
    const VmState *vm,
    const uint8_t *cage,
    const uint8_t *obj,
    uint32_t meta,
    uint32_t sh,
    uint32_t mkey,
    uint64_t *out_val
) {
    uint32_t base = ((sh * 2654435761u) ^ (mkey * 40503u)) & 4094u;
    const MegaGetEntry *me = &vm->mega_get[base];
    if (__builtin_expect(me->shape_id != sh || me->mod_key != mkey, 0)) {
        me = &vm->mega_get[base + 1u];
        if (__builtin_expect(me->shape_id != sh || me->mod_key != mkey, 0)) return 0;
    }
    uint32_t ke = me->kind_epoch;
    uint32_t kind = ke & 0xffu;
    uint32_t sl = me->slot;
    if (__builtin_expect(kind == PIC_OWN_INLINE || kind == PIC_OWN_OVERFLOW, 1)) {
        uint32_t rsl = (kind == PIC_OWN_INLINE) ? sl : (me->aux_u32 + sl);
        return inline_read_own_slot(cage, obj, meta >> 16, rsl, out_val);
    } else if (kind == PIC_PROTO_INLINE && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
        const uint8_t *holder = cage + me->aux_u32;
        uint32_t sv; memcpy(&sv, holder + 16 + sl * 4u, 4);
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
    } else if (kind == PIC_OWN_GETTER || (kind == PIC_PROTO_GETTER && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu))) {
        const uint8_t *holder = (kind == PIC_OWN_GETTER) ? obj : (cage + me->aux_u32);
        uint32_t hmeta; memcpy(&hmeta, holder, 4);
        uint32_t icap = hmeta >> 16, acc_sv;
        if (sl < icap) {
            memcpy(&acc_sv, holder + 16 + sl * 4u, 4);
        } else {
            uint32_t ov_off; memcpy(&ov_off, holder + 8, 4);
            if (ov_off == 0u) return 0;
            memcpy(&acc_sv, cage + ov_off + 16 + (sl - icap) * 4u, 4);
        }
        if ((acc_sv & STAG_MASK) == STAG_CELL) {
            uint32_t g_sv; memcpy(&g_sv, cage + (acc_sv & ~7u) + 16, 4);
            if (g_sv == SV_UNDEFINED) { *out_val = ETAG_UNDEFINED; return 1; }
            if ((g_sv & STAG_MASK) == STAG_OBJECT) {
                *out_val = PTAG_OBJECT | (uint64_t)(g_sv & ~7u);
                return 2;
            }
        }
    }
    return 0;
}

static inline int ibex_try_mega_get(
    const VmState *vm,
    const uint8_t *cage,
    const uint8_t *obj,
    uint32_t meta,
    uint32_t sh,
    uint16_t mod_str_id,
    uint64_t *out_val
) {
    uint32_t mkey = (vm->cur_module_id << 16) | (uint32_t)mod_str_id;
    return ibex_try_mega_get_key(vm, cage, obj, meta, sh, mkey, out_val);
}

static __attribute__((noinline)) int ibex_try_getter_entry(
    const VmState *vm,
    const uint8_t *cage,
    const uint8_t *obj,
    const PicEntry *e,
    uint64_t *out_val
) {
    uint32_t ke = e->kind_epoch, kind = ke & 0xffu;
    if (kind == PIC_OWN_GETTER || (kind == PIC_PROTO_GETTER && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu))) {
        const uint8_t *holder = (kind == PIC_OWN_GETTER) ? obj : (cage + e->aux_u32);
        uint32_t hmeta; memcpy(&hmeta, holder, 4);
        uint32_t sl = e->slot, icap = hmeta >> 16, acc_sv;
        if (sl < icap) {
            memcpy(&acc_sv, holder + 16 + sl * 4u, 4);
        } else {
            uint32_t ov_off; memcpy(&ov_off, holder + 8, 4);
            if (ov_off == 0u) return 0;
            memcpy(&acc_sv, cage + ov_off + 16 + (sl - icap) * 4u, 4);
        }
        if ((acc_sv & STAG_MASK) == STAG_CELL) {
            uint32_t g_sv; memcpy(&g_sv, cage + (acc_sv & ~7u) + 16, 4);
            if (g_sv == SV_UNDEFINED) { *out_val = ETAG_UNDEFINED; return 1; }
            if ((g_sv & STAG_MASK) == STAG_OBJECT) {
                *out_val = PTAG_OBJECT | (uint64_t)(g_sv & ~7u);
                return 2;
            }
        }
    } else if (kind == PIC_DATAVIEW_BYTE_LEN && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
        /* @ref LLP 0007.001#32-design — validate ArrayBuffer EPT liveness on PIC_DATAVIEW_BYTE_LEN */
        uint32_t meta; memcpy(&meta, obj, 4);
        if ((meta >> 16) >= 3u) {
            uint32_t sv0, sv2; memcpy(&sv0, obj + 16, 4); memcpy(&sv2, obj + 24, 4);
            if ((sv0 & STAG_MASK) == STAG_OBJECT) {
                const uint8_t *ab = cage + (sv0 & ~7u);
                uint32_t ab_meta, ab_ept;
                memcpy(&ab_meta, ab, 4);
                memcpy(&ab_ept, ab + 16, 4);
                const uint8_t *_ep; uint32_t _el;
                if ((ab_meta & 0xffu) == CELL_ARRAY_BUFFER && (ab_meta & FLAG_AB_RESIZABLE) == 0u && ept_resolve_buffer_ro(vm, ab_ept, &_ep, &_el)) {
                    *out_val = unpack_sv(cage, sv2);
                    return 1;
                }
            }
        }
    }
    return 0;
}

static __attribute__((noinline)) int ibex_try_get_non_obj_cell(
    const VmState *vm,
    const uint8_t *cage,
    const uint8_t *obj,
    uint64_t ohdr,
    uint16_t mod_str_id,
    const Pic4 *pic,
    uint64_t *out_val
) {
    uint32_t meta = (uint32_t)ohdr, ck = meta & 0xffu, synth = 0u;
    if (ck == CELL_ARRAY) {
        uint32_t proto, props; memcpy(&proto, obj + 8, 4); memcpy(&props, obj + 16, 4);
        if (props != 0u) {
            if (inline_pic_get_own_props(cage, props, pic, out_val)) return 1;
            if (proto == vm->array_proto) {
                uint32_t ph_sh; memcpy(&ph_sh, cage + props + 4, 4);
                return inline_pic_get_proto_synth(vm, cage, ph_sh | 0x80000000u, pic, out_val);
            }
            return 0;
        }
        if (proto == vm->array_proto) {
            if (inline_pic_get_synth_cell(vm, cage, obj, ohdr, SYNTH_SHAPE_ARRAY, pic, out_val)) return 1;
            if (pic->entries[3].shape_id != 0u) {
                return ibex_try_mega_get(vm, cage, NULL, 0u, SYNTH_SHAPE_ARRAY, mod_str_id, out_val) == 1;
            }
            return 0;
        }
    } else if (ck == CELL_MAP) {
        uint32_t proto, props; memcpy(&proto, obj + 8, 4); memcpy(&props, obj + 16, 4);
        if (props == 0u && proto != 0u) synth = (proto == vm->map_proto) ? SYNTH_SHAPE_MAP : (proto < 0x3fffff00u ? (0xc0000000u | proto) : 0u);
    } else if (ck == CELL_SET) {
        uint32_t proto, props; memcpy(&proto, obj + 8, 4); memcpy(&props, obj + 16, 4);
        if (props == 0u && proto != 0u) synth = (proto == vm->set_proto) ? SYNTH_SHAPE_SET : (proto < 0x3fffff00u ? (0xc0000001u | proto) : 0u);
    } else if (ck == CELL_REGEXP) {
        uint32_t proto, props; memcpy(&proto, obj + 8, 4); memcpy(&props, obj + 24, 4);
        if (props == 0u && proto == vm->regexp_proto) synth = SYNTH_SHAPE_REGEXP;
    } else if (ck == CELL_PROMISE) {
        uint32_t proto, props; memcpy(&proto, obj + 8, 4); memcpy(&props, obj + 20, 4);
        if (props == 0u && proto == vm->promise_proto) synth = SYNTH_SHAPE_PROMISE;
    } else if (ck == CELL_TYPED_ARRAY && (meta & (FLAG_TA_AUTO_LEN | FLAG_TA_CUSTOM_PROTO)) == 0u) {
        uint32_t ab_off, props; memcpy(&ab_off, obj + 8, 4); memcpy(&props, obj + 32, 4);
        if (ab_off != 0u && props == 0u) {
            const uint8_t *ab = cage + ab_off;
            uint32_t ab_meta, ab_h; memcpy(&ab_meta, ab, 4); memcpy(&ab_h, ab + 16, 4);
            const uint8_t *_ep; uint32_t _el;
            if ((ab_meta & 0xffu) == CELL_ARRAY_BUFFER && (ab_meta & FLAG_AB_RESIZABLE) == 0u
                && ept_resolve_buffer_ro(vm, ab_h, &_ep, &_el)) {
                synth = SYNTH_SHAPE_TYPED_ARRAY;
            }
        }
    } else if (ck == CELL_ARRAY_BUFFER && (meta & FLAG_AB_SHARED) == 0u) {
        uint32_t proto, props; memcpy(&proto, obj + 12, 4); memcpy(&props, obj + 24, 4);
        if (props == 0u && proto == vm->array_buffer_proto) synth = SYNTH_SHAPE_ARRAY_BUFFER;
    } else if (ck == CELL_WEAKMAP) {
        uint32_t proto, props; memcpy(&proto, obj + 8, 4); memcpy(&props, obj + 16, 4);
        if (props == 0u && proto == vm->weakmap_proto) synth = SYNTH_SHAPE_WEAKMAP;
    } else if (ck == CELL_NATIVE_FN || ck == CELL_CLOSURE) {
        uint32_t proto, props; memcpy(&proto, obj + 8, 4); memcpy(&props, obj + 16, 4);
        if (props != 0u) {
            if (inline_pic_get_own_props(cage, props, pic, out_val)) return 1;
            const uint8_t *po = cage + props;
            uint32_t pmeta, ph_sh; memcpy(&pmeta, po, 4); memcpy(&ph_sh, po + 4, 4);
            if (proto == vm->function_proto && inline_pic_get_proto_synth(vm, cage, ph_sh | 0x40000000u, pic, out_val)) return 1;
            if (pic->entries[3].shape_id != 0u) {
                if (ibex_try_mega_get(vm, cage, po, pmeta, ph_sh, mod_str_id, out_val) == 1) return 1;
                if (proto == vm->function_proto
                    && ibex_try_mega_get(vm, cage, NULL, 0u, ph_sh | 0x40000000u, mod_str_id, out_val) == 1) return 1;
            }
            return 0;
        }
        if (proto == vm->function_proto) synth = SYNTH_SHAPE_FUNCTION;
    }
    if (synth != 0u) {
        if (inline_pic_get_synth_cell(vm, cage, obj, ohdr, synth, pic, out_val)) return 1;
        if (synth == SYNTH_SHAPE_FUNCTION && pic->entries[3].shape_id != 0u) {
            return ibex_try_mega_get(vm, cage, NULL, 0u, SYNTH_SHAPE_FUNCTION, mod_str_id, out_val) == 1;
        }
    }
    return 0;
}

static __attribute__((noinline)) int ibex_try_push_proxy_get_frame(
    VmState *vm,
    uint8_t *cage,
    CallFrame *fp,
    uint64_t *regs,
    Pic4 *ics,
    const uint8_t *ret_ip,
    uint8_t dst,
    uint8_t call_len,
    uint64_t proxy_v,
    uint64_t key_v,
    CallFrame **out_nxt,
    const uint8_t **out_code
) {
    const uint8_t *px = cage + (uint32_t)proxy_v;
    uint32_t revoked, target, handler;
    memcpy(&revoked, px + 4, 4);
    memcpy(&target, px + 8, 4);
    memcpy(&handler, px + 12, 4);
    if (__builtin_expect(revoked != 0u || target == 0u || handler == 0u, 0)) return 0;
    const uint8_t *to = cage + target;
    uint32_t tmeta; memcpy(&tmeta, to, 4);
    uint32_t tkind = tmeta & 0xffu;
    if (tkind == CELL_OBJECT) {
        if (__builtin_expect((tmeta & (FLAG_FROZEN | FLAG_OBJ_NON_CONFIG)) != 0u, 0)) return 0;
    } else if (tkind == CELL_ARRAY) {
        uint32_t tprops; memcpy(&tprops, to + 16, 4);
        if (__builtin_expect(tprops != 0u || (tmeta & (FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) != 0u, 0)) return 0;
    } else {
        return 0;
    }
    const uint8_t *ho = cage + handler;
    uint64_t hhdr; memcpy(&hhdr, ho, 8);
    if (__builtin_expect(((uint32_t)hhdr & 0xffu) != CELL_OBJECT, 0)) return 0;
    uint32_t hsh = (uint32_t)(hhdr >> 32);
    uint32_t sl = 0xffffffffu;
    if (vm->proxy_get_shapes[0] == hsh) sl = vm->proxy_get_slots[0];
    else if (vm->proxy_get_shapes[1] == hsh) sl = vm->proxy_get_slots[1];
    else if (vm->proxy_get_shapes[2] == hsh) sl = vm->proxy_get_slots[2];
    else if (vm->proxy_get_shapes[3] == hsh) sl = vm->proxy_get_slots[3];
    if (__builtin_expect(sl == 0xffffffffu, 0)) return 0;
    uint32_t icap = (uint32_t)hhdr >> 16;
    uint32_t tsv;
    if (sl < icap) {
        memcpy(&tsv, ho + 16 + (size_t)sl * 4u, 4);
    } else {
        uint32_t ov_off; memcpy(&ov_off, ho + 8, 4);
        if (__builtin_expect(ov_off == 0u, 0)) return 0;
        uint32_t ov_len; memcpy(&ov_len, cage + ov_off + 8, 4);
        uint32_t oidx = sl - icap;
        if (__builtin_expect(oidx >= ov_len, 0)) return 0;
        memcpy(&tsv, cage + ov_off + 16 + (size_t)oidx * 4u, 4);
    }
    if (__builtin_expect((tsv & STAG_MASK) != STAG_OBJECT, 0)) return 0;
    uint32_t trap_off = tsv & ~7u;
    uint64_t trap_v = PTAG_OBJECT | (uint64_t)trap_off;
    uint64_t cl_hdr; memcpy(&cl_hdr, cage + trap_off, 8);
    if (__builtin_expect((uint8_t)cl_hdr != CELL_CLOSURE, 0)) return 0;
    uint32_t cl_mod; memcpy(&cl_mod, cage + trap_off + 20, 4);
    if (__builtin_expect(cl_mod != vm->cur_module_id, 0)) return 0;
    uint32_t fn_id = (uint32_t)(cl_hdr >> 32);
    if (__builtin_expect(fn_id >= vm->num_funcs, 0)) return 0;
    FuncExecMeta *fm = &vm->funcs[fn_id];
    if (__builtin_expect((fm->flags & FUNC_FLAG_CLASS_CTOR) != 0u || fm->code == NULL, 0)) return 0;
    uint64_t norm_key = key_v;
    if ((key_v & PTAG_MASK) != PTAG_STRING && (key_v & ETAG_MASK) != ETAG_SYMBOL) {
        if (key_v < UINT64_C(0x41e0000000000000)) {
            double kd = u64_to_f64(key_v);
            if (!(kd >= 0.0 && kd <= 2147483647.0)) return 0;
            int32_t ki = (int32_t)kd;
            if ((double)ki != kd) return 0;
            if (ki <= 9 && vm->ascii_chars[(uint8_t)('0' + ki)] != 0u) {
                norm_key = PTAG_STRING | (uint64_t)vm->ascii_chars[(uint8_t)('0' + ki)];
            } else if (!vm->gc_stress) {
                char nb[12]; uint32_t p = 12u, n = (uint32_t)ki;
                do { nb[--p] = (char)('0' + (n % 10u)); n /= 10u; } while (n != 0u);
                uint32_t nl = 12u - p, sz = (16u + nl + 7u) & ~7u;
                if (vm->nursery_ptr + sz > vm->nursery_end) return 0;
                uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + sz;
                uint8_t *d = cage + off;
                uint64_t h0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)nl << 32), h1 = (uint64_t)nl << 32;
                memcpy(d, &h0, 8); memcpy(d + 8, &h1, 8); memcpy(d + 16, nb + p, nl);
                norm_key = PTAG_STRING | (uint64_t)off;
            } else {
                return 0;
            }
        } else {
            return 0;
        }
    }
    CallFrame *nxt = fp + 1;
    uint64_t *new_regs = regs + fp->num_regs;
    uint16_t nregs = fm->num_regs < 3u ? 3u : fm->num_regs;
    if (__builtin_expect(nxt >= vm->frames_end || (size_t)(vm->reg_stack_end - new_regs) < (size_t)nregs, 0)) return 0;
    new_regs[0] = PTAG_OBJECT | (uint64_t)target;
    new_regs[1] = norm_key;
    new_regs[2] = proxy_v;
    if (nregs > 3u) fill_undef_regs(new_regs, 3u, nregs);
    nxt->saved_ip = ret_ip; nxt->saved_regs = regs; nxt->saved_ics = ics;
    nxt->regs = new_regs; nxt->closure = trap_v; nxt->this_val = PTAG_OBJECT | (uint64_t)handler;
    uint64_t fmeta = (uint64_t)fn_id | ((uint64_t)nregs << 32) | ((uint64_t)dst << 48) | ((uint64_t)call_len << 56);
    memcpy(&nxt->fn_id, &fmeta, 8);
    nxt->argc = 3u; nxt->mod_id = cl_mod;
    *out_nxt = nxt; *out_code = fm->code;
    return 1;
}

static __attribute__((noinline)) int ibex_try_push_getter_frame(
    VmState *vm,
    const uint8_t *cage,
    CallFrame *fp,
    uint64_t *regs,
    Pic4 *ics,
    const uint8_t *ret_ip,
    uint8_t dst,
    uint64_t getter_v,
    uint64_t this_v,
    CallFrame **out_nxt,
    const uint8_t **out_code
) {
    uint64_t cl_hdr; memcpy(&cl_hdr, cage + (uint32_t)getter_v, 8);
    if (__builtin_expect((uint8_t)cl_hdr != CELL_CLOSURE, 0)) return 0;
    uint32_t cl_mod; memcpy(&cl_mod, cage + (uint32_t)getter_v + 20, 4);
    if (__builtin_expect(cl_mod != vm->cur_module_id, 0)) return 0;
    uint32_t fn_id = (uint32_t)(cl_hdr >> 32);
    if (__builtin_expect(fn_id >= vm->num_funcs, 0)) return 0;
    FuncExecMeta *fm = &vm->funcs[fn_id];
    if (__builtin_expect((fm->flags & FUNC_FLAG_CLASS_CTOR) != 0u || fm->code == NULL, 0)) return 0;
    CallFrame *nxt = fp + 1;
    uint64_t *new_regs = regs + fp->num_regs;
    uint16_t nregs = fm->num_regs;
    if (__builtin_expect(nxt >= vm->frames_end || (size_t)(vm->reg_stack_end - new_regs) < (size_t)nregs, 0)) return 0;
    if (nregs > 0u) fill_undef_regs(new_regs, 0u, nregs);
    nxt->saved_ip = ret_ip; nxt->saved_regs = regs; nxt->saved_ics = ics;
    nxt->regs = new_regs; nxt->closure = getter_v; nxt->this_val = this_v;
    uint64_t fmeta = (uint64_t)fn_id | ((uint64_t)nregs << 32) | ((uint64_t)dst << 48) | ((uint64_t)OP_LEN_GET_BY_ID << 56);
    memcpy(&nxt->fn_id, &fmeta, 8);
    nxt->argc = 0u; nxt->mod_id = cl_mod;
    *out_nxt = nxt; *out_code = fm->code;
    return 1;
}

static __attribute__((noinline)) int ibex_try_put_arr_len(
    uint8_t *cage, uint8_t *obj, uint64_t ohdr, const PicEntry *e, uint64_t vv
) {
    uint32_t meta = (uint32_t)ohdr;
    if ((meta & (FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) != 0u || (meta >> 16) > 1u || vv >= FIRST_TAG_BITS) return 0;
    uint32_t aprops; memcpy(&aprops, obj + 16, 4);
    if (aprops != 0u || e->shape_id != SYNTH_SHAPE_ARRAY || (e->kind_epoch & 0xffu) != PIC_ARRAY_LEN_PUT) return 0;
    double nd = u64_to_f64(vv);
    uint32_t cur_len = (uint32_t)(ohdr >> 32);
    if (!(nd >= 0.0 && nd <= (double)cur_len) || (double)(uint32_t)nd != nd) return 0;
    uint32_t nlen = (uint32_t)nd;
    uint32_t st_off; memcpy(&st_off, obj + 12, 4);
    if (st_off != 0u) {
        uint8_t *st = cage + st_off;
        uint32_t st_cap, st_len; memcpy(&st_cap, st + 4, 4); memcpy(&st_len, st + 8, 4);
        if (st_len > st_cap) return 0;
        if (nlen < st_len) {
            if ((meta >> 16) != 0u) {
                if (st_len - nlen > 64u) return 0;
                uint32_t emp = SV_EMPTY;
                for (uint32_t _i = nlen; _i < st_len; _i++) {
                    memcpy(st + 16 + (size_t)_i * 4u, &emp, 4);
                }
            }
            memcpy(st + 8, &nlen, 4);
        }
    }
    memcpy(obj + 4, &nlen, 4);
    return 1;
}

static __attribute__((noinline)) int ibex_try_array_push_empty_sv(
    VmState *vm, uint8_t *cage, uint32_t arr_off, uint8_t *ar, uint32_t meta, uint64_t vv
) {
    uint32_t sv;
    if (vm->gc_stress || !pack_sv_noalloc(vv, &sv) || vm->nursery_ptr + 32u > vm->nursery_end) return 0;
    uint32_t noff = vm->nursery_ptr; vm->nursery_ptr = noff + 32u;
    uint8_t *nst = cage + noff;
    uint64_t nh0 = (uint64_t)CELL_SV_ARRAY | (4ull << 32), nh1 = 1ull;
    uint64_t nh2 = (uint64_t)sv | ((uint64_t)SV_EMPTY << 32);
    uint64_t nh3 = (uint64_t)SV_EMPTY | ((uint64_t)SV_EMPTY << 32);
    memcpy(nst, &nh0, 8); memcpy(nst + 8, &nh1, 8); memcpy(nst + 16, &nh2, 8); memcpy(nst + 24, &nh3, 8);
    uint32_t nmeta = (meta & 0xffffu) | (1u << 16), one = 1u;
    memcpy(ar, &nmeta, 4); memcpy(ar + 4, &one, 4); memcpy(ar + 12, &noff, 4);
    check_write_barrier(vm, cage, arr_off, noff);
    return 1;
}

static __attribute__((noinline, cold)) int ibex_try_get_args_idx(
    const VmState *vm,
    const uint8_t *cage,
    const uint8_t *obj,
    uint32_t meta,
    uint32_t sh,
    uint32_t idx,
    uint64_t *out_val
) {
    if ((meta & FLAG_OBJ_NON_CONFIG) == 0u || idx >= 8u || idx >= (meta >> 16)) return 0;
    for (uint32_t _ak = idx + 1u; _ak <= 8u; _ak++) {
        if (vm->args_shapes[_ak] == sh) {
            uint32_t sv; memcpy(&sv, obj + 16 + (size_t)idx * 4u, 4);
            *out_val = unpack_sv(cage, sv);
            return 1;
        }
    }
    return 0;
}

static __attribute__((noinline)) int ibex_try_obj_get_length(
    const VmState *vm, const uint8_t *cage, const uint8_t *obj, uint32_t meta, uint64_t *out_val
) {
    uint32_t sh; memcpy(&sh, obj + 4, 4);
    if (sh == 0u) return 0;
    uint32_t sl = 0xffffffffu;
    if (vm->obj_len_shapes[0] == sh) sl = vm->obj_len_slots[0];
    else if (vm->obj_len_shapes[1] == sh) sl = vm->obj_len_slots[1];
    else if (vm->obj_len_shapes[2] == sh) sl = vm->obj_len_slots[2];
    else if (vm->obj_len_shapes[3] == sh) sl = vm->obj_len_slots[3];
    if (sl < (meta >> 16)) {
        uint32_t sv; memcpy(&sv, obj + 16 + (size_t)sl * 4u, 4);
        *out_val = unpack_sv(cage, sv);
        return 1;
    }
    return ibex_try_mega_get_key(vm, cage, obj, meta, sh, 0xffffffffu, out_val);
}

static __attribute__((noinline)) int ibex_try_construct_fast(
    VmState *vm,
    uint8_t *cage,
    CallFrame *fp,
    uint64_t *regs,
    Pic4 *ics,
    const uint8_t *ret_ip,
    uint8_t dst,
    uint8_t base,
    uint8_t argc,
    CallFrame **out_nxt,
    const uint8_t **out_code
) {
    uint64_t callee_v = regs[base];
    if (__builtin_expect(vm->gc_stress || vm->nursery_ptr + 64u > vm->nursery_end
        || (callee_v & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
    const uint8_t *cl = cage + (uint32_t)callee_v;
    uint64_t cl_hdr; memcpy(&cl_hdr, cl, 8);
    if (__builtin_expect((uint8_t)cl_hdr != CELL_CLOSURE, 0)) return 0;
    uint32_t inst_sh, cl_props, cl_mod;
    memcpy(&inst_sh, cl + 12, 4);
    memcpy(&cl_props, cl + 16, 4);
    memcpy(&cl_mod, cl + 20, 4);
    if (__builtin_expect(inst_sh == 0u || cl_props == 0u || cl_mod != vm->cur_module_id, 0)) return 0;
    const uint8_t *pr = cage + cl_props;
    uint64_t phdr; memcpy(&phdr, pr, 8);
    uint32_t pmeta = (uint32_t)phdr, psh = (uint32_t)(phdr >> 32);
    uint32_t pslot = 0xffffffffu;
    if (psh != 0u) {
        if (vm->ctor_proto_shapes[0] == psh) pslot = vm->ctor_proto_slots[0];
        else if (vm->ctor_proto_shapes[1] == psh) pslot = vm->ctor_proto_slots[1];
        else if (vm->ctor_proto_shapes[2] == psh) pslot = vm->ctor_proto_slots[2];
        else if (vm->ctor_proto_shapes[3] == psh) pslot = vm->ctor_proto_slots[3];
    }
    if (__builtin_expect(pslot >= (pmeta >> 16), 0)) return 0;
    uint32_t psv; memcpy(&psv, pr + 16 + (size_t)pslot * 4u, 4);
    uint64_t proto_v = unpack_sv(cage, psv);
    if (__builtin_expect((proto_v & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
    uint8_t proto_kind; memcpy(&proto_kind, cage + (uint32_t)proto_v, 1);
    if (__builtin_expect(proto_kind != CELL_OBJECT, 0)) return 0;
    uint32_t fn_id = (uint32_t)(cl_hdr >> 32);
    if (__builtin_expect(fn_id >= vm->num_funcs, 0)) return 0;
    FuncExecMeta *fm = &vm->funcs[fn_id];
    if (__builtin_expect((fm->flags & FUNC_FLAG_NON_CONSTRUCTOR_MASK) != 0u, 0)) return 0;
    const uint8_t *code = fm->code;
    CallFrame *nxt = fp + 1;
    uint64_t *new_regs = regs + fp->num_regs;
    uint16_t nregs = fm->num_regs;
    uint16_t fregs = (uint32_t)argc > (uint32_t)nregs ? (uint16_t)argc : nregs;
    if (__builtin_expect(code == NULL || nxt >= vm->frames_end
        || (size_t)(vm->reg_stack_end - new_regs) < (size_t)fregs, 0)) return 0;
    uint32_t off = vm->nursery_ptr;
    vm->nursery_ptr = off + 64u;
    uint8_t *inst = cage + off;
    uint64_t iw0 = (uint64_t)(CELL_OBJECT | (12u << 16)) | ((uint64_t)inst_sh << 32);
    uint64_t iw1 = ((uint64_t)(uint32_t)proto_v) << 32;
    uint64_t emp2 = (uint64_t)SV_EMPTY | ((uint64_t)SV_EMPTY << 32);
    memcpy(inst, &iw0, 8);
    memcpy(inst + 8, &iw1, 8);
    memcpy(inst + 16, &emp2, 8);
    memcpy(inst + 24, &emp2, 8);
    memcpy(inst + 32, &emp2, 8);
    memcpy(inst + 40, &emp2, 8);
    memcpy(inst + 48, &emp2, 8);
    memcpy(inst + 56, &emp2, 8);
    for (uint32_t _i = 0; _i < (uint32_t)argc; _i++) new_regs[_i] = regs[base + 2 + _i];
    if ((uint32_t)argc < nregs) fill_undef_regs(new_regs, argc, nregs);
    nxt->saved_ip = ret_ip;
    nxt->saved_regs = regs;
    nxt->saved_ics = ics;
    nxt->regs = new_regs;
    nxt->closure = callee_v;
    nxt->this_val = PTAG_OBJECT | (uint64_t)off;
    uint64_t fmeta = (uint64_t)fn_id | ((uint64_t)fregs << 32) | ((uint64_t)dst << 48) | ((uint64_t)OP_LEN_CONSTRUCT << 56);
    memcpy(&nxt->fn_id, &fmeta, 8);
    nxt->argc = argc;
    nxt->mod_id = cl_mod | 0x80000000u;
    *out_nxt = nxt;
    *out_code = code;
    return 1;
}

static __attribute__((noinline)) int ibex_try_call_super_fast(
    VmState *vm,
    const uint8_t *cage,
    CallFrame *fp,
    uint64_t *regs,
    Pic4 *ics,
    const uint8_t *ret_ip,
    uint8_t dst,
    uint16_t bid,
    uint8_t base,
    uint8_t argc,
    CallFrame **out_nxt,
    const uint8_t **out_code
) {
    if (__builtin_expect(argc < 2u, 0)) return 0;
    uint64_t callee_v = regs[base];
    uint64_t this_v = regs[base + 1];
    if (__builtin_expect((callee_v & PTAG_MASK) != PTAG_OBJECT || (this_v & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
    const uint8_t *cl = cage + (uint32_t)callee_v;
    uint64_t cl_hdr; memcpy(&cl_hdr, cl, 8);
    if (__builtin_expect((uint8_t)cl_hdr != CELL_CLOSURE, 0)) return 0;
    uint32_t cl_mod; memcpy(&cl_mod, cl + 20, 4);
    if (__builtin_expect(cl_mod != vm->cur_module_id, 0)) return 0;
    uint32_t fn_id = (uint32_t)(cl_hdr >> 32);
    if (__builtin_expect(fn_id >= vm->num_funcs, 0)) return 0;
    FuncExecMeta *fm = &vm->funcs[fn_id];
    if (__builtin_expect((fm->flags & FUNC_FLAG_NON_CONSTRUCTOR_MASK) != 0u, 0)) return 0;
    const uint8_t *code = fm->code;
    if (__builtin_expect(code == NULL, 0)) return 0;
    uint64_t arg_buf[16];
    const uint64_t *call_args = NULL;
    uint32_t call_argc = 0u;
    if (bid == 412u) {
        call_argc = (uint32_t)argc - 2u;
        call_args = &regs[base + 2];
    } else if (bid == 415u) {
        uint32_t cnt = fp->argc;
        if (cnt > (uint32_t)fp->num_regs) cnt = (uint32_t)fp->num_regs;
        if (__builtin_expect(cnt > 16u, 0)) return 0;
        for (uint32_t i = 0u; i < cnt; i++) {
            uint64_t av = regs[i];
            if (__builtin_expect((av & PTAG_MASK) == PTAG_CELL, 0)) return 0;
            arg_buf[i] = av;
        }
        call_args = arg_buf;
        call_argc = cnt;
    } else {
        if (__builtin_expect(argc < 3u || (regs[base + 2] & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
        const uint8_t *arr = cage + (uint32_t)regs[base + 2];
        uint64_t ahdr; memcpy(&ahdr, arr, 8);
        uint32_t ameta = (uint32_t)ahdr, alen = (uint32_t)(ahdr >> 32);
        if (__builtin_expect((ameta & 0xffu) != CELL_ARRAY || alen > 16u, 0)) return 0;
        if (alen > 0u) {
            uint32_t st_off; memcpy(&st_off, arr + 12, 4);
            if (__builtin_expect(st_off == 0u, 0)) return 0;
            const uint8_t *st = cage + st_off;
            uint32_t st_len; memcpy(&st_len, st + 8, 4);
            if (__builtin_expect(alen > st_len, 0)) return 0;
            uint32_t ek = ameta >> 16;
            if (ek == 0u) {
                for (uint32_t i = 0u; i < alen; i++) {
                    double dv; memcpy(&dv, st + 16 + (size_t)i * 8u, 8);
                    arg_buf[i] = f64_to_u64(dv);
                }
            } else if (ek == 1u) {
                for (uint32_t i = 0u; i < alen; i++) {
                    uint32_t sv; memcpy(&sv, st + 16 + (size_t)i * 4u, 4);
                    arg_buf[i] = unpack_sv(cage, sv);
                }
            } else {
                return 0;
            }
        }
        call_args = arg_buf;
        call_argc = alen;
    }
    CallFrame *nxt = fp + 1;
    uint64_t *new_regs = regs + fp->num_regs;
    uint16_t nregs = fm->num_regs;
    uint16_t fregs = call_argc > (uint32_t)nregs ? (uint16_t)call_argc : nregs;
    if (__builtin_expect(nxt >= vm->frames_end
        || (size_t)(vm->reg_stack_end - new_regs) < (size_t)fregs, 0)) return 0;
    for (uint32_t i = 0u; i < call_argc; i++) new_regs[i] = call_args[i];
    if (call_argc < (uint32_t)nregs) fill_undef_regs(new_regs, call_argc, nregs);
    nxt->saved_ip = ret_ip;
    nxt->saved_regs = regs;
    nxt->saved_ics = ics;
    nxt->regs = new_regs;
    nxt->closure = callee_v;
    nxt->this_val = this_v;
    uint64_t fmeta = (uint64_t)fn_id | ((uint64_t)fregs << 32) | ((uint64_t)dst << 48) | ((uint64_t)OP_LEN_CALL_BUILTIN << 56);
    memcpy(&nxt->fn_id, &fmeta, 8);
    nxt->argc = call_argc;
    nxt->mod_id = cl_mod | 0xC0000000u;
    *out_nxt = nxt;
    *out_code = code;
    return 1;
}

static __attribute__((noinline)) int ibex_try_fn_call_fast(
    VmState *vm,
    uint8_t *cage,
    CallFrame *fp,
    uint64_t *regs,
    Pic4 *ics,
    const uint8_t *ret_ip,
    uint8_t dst,
    uint64_t target,
    const uint64_t *call_args,
    uint32_t call_argc,
    int is_apply,
    CallFrame **out_nxt,
    const uint8_t **out_code,
    uint64_t *out_native_res
) {
    uint64_t new_this = call_argc >= 1u ? call_args[0] : ETAG_UNDEFINED;
    uint64_t apply_buf[16];
    const uint64_t *new_args = NULL;
    uint32_t new_argc = 0u;
    if (!is_apply) {
        new_args = call_argc >= 1u ? (call_args + 1) : NULL;
        new_argc = call_argc >= 1u ? (call_argc - 1u) : 0u;
    } else if (call_argc >= 2u && call_args[1] != ETAG_UNDEFINED && call_args[1] != ETAG_NULL) {
        if ((call_args[1] & PTAG_MASK) != PTAG_OBJECT) return 0;
        const uint8_t *arr = cage + (uint32_t)call_args[1];
        uint64_t ahdr; memcpy(&ahdr, arr, 8);
        uint32_t ameta = (uint32_t)ahdr, alen = (uint32_t)(ahdr >> 32);
        if ((ameta & 0xffu) == CELL_ARRAY) {
            uint32_t aproto, st_off, aprops;
            memcpy(&aproto, arr + 8, 4); memcpy(&st_off, arr + 12, 4); memcpy(&aprops, arr + 16, 4);
            if (aprops != 0u || (ameta & FLAG_ARRAY_HAS_INDEX_PROPS) != 0u || aproto != vm->array_proto) return 0;
            if (alen > 16u) {
                return ibex_try_apply_from_char_code_fast(vm, cage, target, call_args[1], out_native_res) ? 2 : 0;
            }
            if (alen > 0u) {
                if (st_off == 0u) return 0;
                const uint8_t *st = cage + st_off;
                uint32_t slen; memcpy(&slen, st + 8, 4);
                uint16_t ek = (uint16_t)(ameta >> 16);
                if (ek == 0u) {
                    if (alen > slen) return 0;
                    const double *dp = (const double *)(st + 16);
                    for (uint32_t _i = 0; _i < alen; _i++) apply_buf[_i] = f64_to_u64(dp[_i]);
                } else if (ek == 1u || ek == 2u) {
                    const uint32_t *sp = (const uint32_t *)(st + 16);
                    for (uint32_t _i = 0; _i < alen; _i++) {
                        uint32_t sv = (_i < slen) ? sp[_i] : SV_EMPTY;
                        if (sv == SV_EMPTY) {
                            if (ek == 1u || vm->array_push_clean_epoch != vm->proto_epoch) return 0;
                            apply_buf[_i] = ETAG_UNDEFINED;
                        } else {
                            apply_buf[_i] = unpack_sv(cage, sv);
                        }
                    }
                } else {
                    return 0;
                }
                new_args = apply_buf;
                new_argc = alen;
            }
        } else if ((ameta & 0xffu) == CELL_OBJECT && (ameta & FLAG_OBJ_NON_CONFIG) != 0u) {
            /* @ref LLP 0007.019#22-c-closure-forwarding-for-reflectapply--functionapply--c-new-map--new-set-dispatchc-dispatch_callincc-dispatch_fast_w16c — unmapped arguments object in apply */
            uint32_t ak_found = 99u;
            for (uint32_t _ak = 0u; _ak <= 8u; _ak++) {
                if (vm->args_shapes[_ak] == alen) { ak_found = _ak; break; }
            }
            if (ak_found > 8u || ak_found + 1u > (ameta >> 16)) return 0;
            const uint32_t *sp = (const uint32_t *)(arr + 16);
            if (sp[ak_found] != ((ak_found << 3) | STAG_SMI)) return 0;
            for (uint32_t _i = 0u; _i < ak_found; _i++) apply_buf[_i] = unpack_sv(cage, sp[_i]);
            new_args = apply_buf;
            new_argc = ak_found;
        } else {
            return 0;
        }
    }
    const uint8_t *tc = cage + (uint32_t)target;
    uint64_t thdr; memcpy(&thdr, tc, 8);
    uint8_t tk = (uint8_t)thdr;
    if (tk == CELL_CLOSURE) {
        uint32_t tmod; memcpy(&tmod, tc + 20, 4);
        if (tmod != vm->cur_module_id) return 0;
        uint32_t fn_id = (uint32_t)(thdr >> 32);
        if (__builtin_expect(fn_id >= vm->num_funcs, 0)) return 0;
        FuncExecMeta *fm = &vm->funcs[fn_id];
        if ((fm->flags & FUNC_FLAG_CLASS_CTOR) != 0u || fm->code == NULL) return 0;
        CallFrame *nxt = fp + 1;
        uint64_t *new_regs = regs + fp->num_regs;
        uint16_t nregs = fm->num_regs;
        uint16_t fregs = new_argc > (uint32_t)nregs ? (uint16_t)new_argc : nregs;
        if (nxt >= vm->frames_end || (size_t)(vm->reg_stack_end - new_regs) < (size_t)fregs) return 0;
        for (uint32_t _i = 0; _i < new_argc; _i++) new_regs[_i] = new_args[_i];
        if (new_argc < nregs) fill_undef_regs(new_regs, new_argc, nregs);
        nxt->saved_ip = ret_ip;
        nxt->saved_regs = regs;
        nxt->saved_ics = ics;
        nxt->regs = new_regs;
        nxt->closure = target;
        nxt->this_val = new_this;
        uint64_t fmeta = (uint64_t)fn_id | ((uint64_t)fregs << 32) | ((uint64_t)dst << 48);
        memcpy(&nxt->fn_id, &fmeta, 8);
        nxt->argc = new_argc;
        nxt->mod_id = tmod;
        *out_nxt = nxt;
        *out_code = fm->code;
        return 1;
    }
    if (tk == CELL_NATIVE_FN) {
        if (ibex_try_call_native_fast(vm, cage, (uint32_t)(thdr >> 32), new_this, new_args, new_argc, out_native_res)) {
            return 2;
        }
    }
    return 0;
}

static __attribute__((noinline)) int ibex_try_bound_fn_fast(
    VmState *vm,
    uint8_t *cage,
    CallFrame *fp,
    uint64_t *regs,
    Pic4 *ics,
    const uint8_t *ret_ip,
    uint8_t dst,
    const uint8_t *nf,
    const uint64_t *call_args,
    uint32_t call_argc,
    CallFrame **out_nxt,
    const uint8_t **out_code,
    uint64_t *out_native_res
) {
    uint32_t cb_id; memcpy(&cb_id, nf + 12, 4);
    if (__builtin_expect(cb_id >= vm->num_bound_fn_fast, 0)) return 0;
    const BoundFnFast *bf = &vm->bound_fn_fast[cb_id];
    uint32_t tag = bf->tag;
    if (__builtin_expect(tag == 0u, 0)) return 0;
    if (tag == 4u) {
        return ibex_try_bound_promise_resolve_fast(vm, cage, (uint32_t)bf->target, call_args, call_argc, out_native_res);
    }
    uint32_t n_preset = tag - 1u;
    uint32_t total = n_preset + call_argc;
    if (__builtin_expect(total > 16u || (bf->target & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
    uint64_t target = bf->target;
    uint64_t new_this = bf->this_arg;
    const uint8_t *tc = cage + (uint32_t)target;
    uint64_t thdr; memcpy(&thdr, tc, 8);
    uint8_t tk = (uint8_t)thdr;
    if (__builtin_expect(tk == CELL_CLOSURE, 1)) {
        uint32_t tmod; memcpy(&tmod, tc + 20, 4);
        if (tmod != vm->cur_module_id) return 0;
        uint32_t fn_id = (uint32_t)(thdr >> 32);
        if (__builtin_expect(fn_id >= vm->num_funcs, 0)) return 0;
        FuncExecMeta *fm = &vm->funcs[fn_id];
        if ((fm->flags & FUNC_FLAG_CLASS_CTOR) != 0u || fm->code == NULL) return 0;
        CallFrame *nxt = fp + 1;
        uint64_t *new_regs = regs + fp->num_regs;
        uint16_t nregs = fm->num_regs;
        uint16_t fregs = total > (uint32_t)nregs ? (uint16_t)total : nregs;
        if (nxt >= vm->frames_end || (size_t)(vm->reg_stack_end - new_regs) < (size_t)fregs) return 0;
        if (n_preset >= 1u) new_regs[0] = bf->arg0;
        if (n_preset >= 2u) new_regs[1] = bf->arg1;
        for (uint32_t _i = 0; _i < call_argc; _i++) new_regs[n_preset + _i] = call_args[_i];
        if (total < nregs) fill_undef_regs(new_regs, total, nregs);
        nxt->saved_ip = ret_ip;
        nxt->saved_regs = regs;
        nxt->saved_ics = ics;
        nxt->regs = new_regs;
        nxt->closure = target;
        nxt->this_val = new_this;
        uint64_t fmeta = (uint64_t)fn_id | ((uint64_t)fregs << 32) | ((uint64_t)dst << 48);
        memcpy(&nxt->fn_id, &fmeta, 8);
        nxt->argc = total;
        nxt->mod_id = tmod;
        *out_nxt = nxt;
        *out_code = fm->code;
        return 1;
    }
    if (tk == CELL_NATIVE_FN) {
        uint64_t abuf[16];
        if (n_preset >= 1u) abuf[0] = bf->arg0;
        if (n_preset >= 2u) abuf[1] = bf->arg1;
        for (uint32_t _i = 0; _i < call_argc; _i++) abuf[n_preset + _i] = call_args[_i];
        uint32_t tbid = (uint32_t)(thdr >> 32);
        if ((tbid == 131u || tbid == 132u) && (new_this & PTAG_MASK) == PTAG_OBJECT) {
            return ibex_try_fn_call_fast(vm, cage, fp, regs, ics, ret_ip, dst, new_this, abuf, total, tbid == 132u, out_nxt, out_code, out_native_res);
        }
        if (ibex_try_call_native_fast(vm, cage, tbid, new_this, abuf, total, out_native_res)) {
            return 2;
        }
    }
    return 0;
}

static __attribute__((noinline)) int ibex_try_mega_put(
    VmState *vm,
    uint8_t *cage,
    uint32_t obj_off,
    uint8_t *obj,
    uint32_t meta,
    uint32_t sh,
    uint16_t mod_str_id,
    uint64_t vv
) {
    uint32_t mkey = (vm->cur_module_id << 16) | (uint32_t)mod_str_id;
    return inline_mega_put_key(vm, cage, obj_off, obj, meta, sh, mkey, vv);
}

static __attribute__((noinline, cold)) int ibex_try_get_arr_str_idx(
    const VmState *vm,
    const uint8_t *cage,
    const uint8_t *obj,
    uint32_t meta,
    uint64_t kv,
    uint64_t *out_val
) {
    uint32_t idx;
    if (!parse_ascii_arr_idx(vm, cage, kv, &idx)) {
        const uint8_t *sc = cage + (uint32_t)kv;
        uint32_t sm; memcpy(&sm, sc, 4);
        const uint8_t *sd; uint32_t sl, sb;
        if ((sm & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, sc, sm, &sd, &sl, &sb)
            && sl == 6u && memcmp(sd, "length", 6) == 0) {
            uint32_t alen; memcpy(&alen, obj + 4, 4);
            *out_val = f64_to_u64((double)alen);
            return 1;
        }
        return 0;
    }
    uint32_t alen; memcpy(&alen, obj + 4, 4);
    if (idx >= alen) return 0;
    uint32_t st_off; memcpy(&st_off, obj + 12, 4);
    if (st_off == 0u) return 0;
    uint32_t st_len; memcpy(&st_len, cage + st_off + 8, 4);
    if (idx >= st_len) return 0;
    if ((meta >> 16) == 0u) {
        double dv; memcpy(&dv, cage + st_off + 16 + (size_t)idx * 8u, 8);
        *out_val = f64_to_u64(dv);
        return 1;
    }
    uint32_t sv; memcpy(&sv, cage + st_off + 16 + (size_t)idx * 4u, 4);
    if (sv == SV_EMPTY) return 0;
    *out_val = unpack_sv(cage, sv);
    return 1;
}

static __attribute__((noinline, cold)) int ibex_try_put_arr_str_idx(
    VmState *vm,
    uint8_t *cage,
    uint8_t *obj,
    uint32_t meta,
    uint64_t kv,
    uint64_t vv
) {
    if ((meta & (FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) != 0u) return 0;
    uint32_t idx;
    if (!parse_ascii_arr_idx(vm, cage, kv, &idx)) return 0;
    uint32_t alen; memcpy(&alen, obj + 4, 4);
    if (idx >= alen) return 0;
    uint32_t st_off; memcpy(&st_off, obj + 12, 4);
    if (st_off == 0u) return 0;
    uint16_t ek = (uint16_t)(meta >> 16);
    if (ek == 0u && vv < FIRST_TAG_BITS) {
        uint32_t da_len; memcpy(&da_len, cage + st_off + 8, 4);
        if (idx < da_len) {
            double dv = u64_to_f64(vv);
            memcpy(cage + st_off + 16 + (size_t)idx * 8u, &dv, 8);
            return 1;
        }
    } else if (ek == 1u) {
        uint8_t *sva = cage + st_off;
        uint32_t sv_cap, sv_len, sv;
        memcpy(&sv_cap, sva + 4, 4);
        memcpy(&sv_len, sva + 8, 4);
        if (idx < sv_len && idx < sv_cap && try_pack_sv_fast(vm, cage, vv, &sv)) {
            memcpy(sva + 16 + (size_t)idx * 4u, &sv, 4);
            check_write_barrier(vm, cage, st_off, sv);
            return 1;
        }
    }
    return 0;
}

static __attribute__((noinline, cold)) int ibex_try_get_by_val_sym(
    const VmState *vm,
    const uint8_t *cage,
    uint64_t ov,
    uint64_t kv,
    uint64_t *out_val
) {
    uint32_t sym_id = (uint32_t)kv;
    if (__builtin_expect(sym_id >= 0x7fffffffu, 0)) return 0;
    uint32_t mkey = sym_id | 0x80000000u;
    const uint8_t *o = cage + (uint32_t)ov;
    uint64_t hdr; memcpy(&hdr, o, 8);
    uint32_t meta = (uint32_t)hdr, kind = meta & 0xffu;
    if (kind == CELL_OBJECT) {
        uint32_t sh = (uint32_t)(hdr >> 32);
        /* @ref LLP 0007.018#21-iterator-symboliterator-synthetic-shapes-multi-arg-objectassign--stringprototypevalueof-dispatchc-pic_cachers-dispatch_fast_extrac-dispatch_fast_w16c-dispatch_nativec — per-prototype synthetic shape for iter_obj_shape */
        if (__builtin_expect(sh == vm->iter_obj_shape && sh != 0u, 0)) {
            uint32_t iproto; memcpy(&iproto, o + 12, 4);
            if (iproto == 0u || iproto >= 0x40000000u) return 0;
            return ibex_try_mega_get_key(vm, cage, NULL, 0u, 0x80000000u | iproto, mkey, out_val) == 1;
        }
        return ibex_try_mega_get_key(vm, cage, o, meta, sh, mkey, out_val) == 1;
    } else if (kind == CELL_ARRAY) {
        uint32_t proto, props; memcpy(&proto, o + 8, 4); memcpy(&props, o + 16, 4);
        if (props == 0u && proto == vm->array_proto) {
            return ibex_try_mega_get_key(vm, cage, NULL, 0u, SYNTH_SHAPE_ARRAY, mkey, out_val) == 1;
        }
    } else if (kind == CELL_MAP) {
        uint32_t proto, props; memcpy(&proto, o + 8, 4); memcpy(&props, o + 16, 4);
        if (props == 0u && proto != 0u) {
            uint32_t s = (proto == vm->map_proto) ? SYNTH_SHAPE_MAP : (proto < 0x3fffff00u ? (0xc0000000u | proto) : 0u);
            if (s != 0u) return ibex_try_mega_get_key(vm, cage, NULL, 0u, s, mkey, out_val) == 1;
        }
    } else if (kind == CELL_SET) {
        uint32_t proto, props; memcpy(&proto, o + 8, 4); memcpy(&props, o + 16, 4);
        if (props == 0u && proto != 0u) {
            uint32_t s = (proto == vm->set_proto) ? SYNTH_SHAPE_SET : (proto < 0x3fffff00u ? (0xc0000001u | proto) : 0u);
            if (s != 0u) return ibex_try_mega_get_key(vm, cage, NULL, 0u, s, mkey, out_val) == 1;
        }
    }
    return 0;
}

static __attribute__((noinline)) int ibex_try_call_prop_mega_get(
    const VmState *vm,
    const uint8_t *cage,
    uint64_t ov,
    uint16_t mod_str_id,
    uint64_t *out_val
) {
    if ((ov & PTAG_MASK) == PTAG_OBJECT) {
        const uint8_t *mo = cage + (uint32_t)ov;
        uint64_t mhdr; memcpy(&mhdr, mo, 8);
        uint32_t mm = (uint32_t)mhdr, mk = mm & 0xffu;
        if (mk == CELL_OBJECT) return ibex_try_mega_get(vm, cage, mo, mm, (uint32_t)(mhdr >> 32), mod_str_id, out_val) == 1;
        if (mk == CELL_ARRAY) {
            uint32_t mp, mpr; memcpy(&mp, mo + 8, 4); memcpy(&mpr, mo + 16, 4);
            if (mpr == 0u && mp == vm->array_proto) return ibex_try_mega_get(vm, cage, NULL, 0u, SYNTH_SHAPE_ARRAY, mod_str_id, out_val) == 1;
        }
    } else if ((ov & PTAG_MASK) == PTAG_STRING) {
        return ibex_try_mega_get(vm, cage, NULL, 0u, SYNTH_SHAPE_STRING, mod_str_id, out_val) == 1;
    }
    return 0;
}

#if defined(IBEX_USE_CGOTO) && (defined(__clang__) || defined(__GNUC__))
#  define OP_LABEL(code, name) L_##name:
#  define NEXT_AT(next_ip) do { ip = (next_ip); goto *jt[*ip]; } while (0)
#else
#  define IBEX_PORTABLE_SWITCH 1
#  define OP_LABEL(code, name) case code:
#  define NEXT_AT(next_ip) do { ip = (next_ip); goto dispatch_top; } while (0)
#endif

#define PREP_SLOW() do { vm->cur_ip = ip; vm->fp = fp; vm->fuel_budget_left = budget; } while (0)

#define HANDLE_THROW(exc_val) \
    do { \
        vm->cur_ip = ip; \
        vm->fp = fp; \
        vm->fuel_budget_left = budget; \
        vm->exception = (exc_val); \
        goto L_handle_throw; \
    } while (0)

#define CHECK_SLOW_STATUS() \
    do { \
        cage = vm->cage_base; \
        budget = vm->fuel_budget_left; \
        if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { \
            if (vm->status == DISPATCH_THROW) { \
                vm->cur_ip = ip; vm->fp = fp; vm->fuel_budget_left = budget; \
                goto L_handle_throw; \
            } \
            vm->fp = fp; \
            vm->fuel_budget_left = budget; \
            return vm->status; \
        } \
    } while (0)

#define REFILL_BUDGET_AT(target_ip) \
    do { ip = (target_ip); goto L_refill_budget; } while (0)

#define TRY_CALL_CLOSURE(callee_v_, this_v_, ret_ip_, dst_, call_len_, argc_, allow_retry_, init_regs_) \
    do { \
        if (__builtin_expect(((callee_v_) & PTAG_MASK) == PTAG_OBJECT, 1)) { \
            uint64_t _cl_hdr; memcpy(&_cl_hdr, cage + (uint32_t)(callee_v_), 8); \
            if (__builtin_expect((uint8_t)_cl_hdr == CELL_CLOSURE, 1)) { \
                uint32_t _cl_mod; memcpy(&_cl_mod, cage + (uint32_t)(callee_v_) + 20, 4); \
                if (__builtin_expect(_cl_mod == vm->cur_module_id, 1)) { \
                    uint32_t _fn_id = (uint32_t)(_cl_hdr >> 32); \
                    if (__builtin_expect(_fn_id >= vm->num_funcs, 0)) { \
                        vm->status = DISPATCH_VERIFY_ERR; vm->fp = fp; return DISPATCH_VERIFY_ERR; \
                    } \
                    FuncExecMeta *_fm = &vm->funcs[_fn_id]; \
                    if (__builtin_expect((_fm->flags & FUNC_FLAG_CLASS_CTOR) == 0u, 1)) { \
                    const uint8_t *_code = _fm->code; \
                    if (__builtin_expect(_code == NULL, 0)) { \
                        if (allow_retry_) { slow_fn_id = _fn_id; goto L_verify_and_retry; } \
                        PREP_SLOW(); _code = ibex_slow_verify_fn(vm, _fn_id); \
                        if (!_code) return vm->status; cage = vm->cage_base; \
                    } \
                    CallFrame *_nxt = fp + 1; \
                    uint64_t *new_regs = regs + fp->num_regs; \
                    uint16_t nregs = _fm->num_regs; \
                    uint32_t _argc = (uint32_t)(argc_); \
                    uint16_t _fregs = _argc > (uint32_t)nregs ? (uint16_t)_argc : nregs; \
                    if (__builtin_expect((_nxt < vm->frames_end) & ((size_t)(vm->reg_stack_end - new_regs) >= (size_t)_fregs), 1)) { \
                        init_regs_; \
                        _nxt->saved_ip = (ret_ip_); \
                        _nxt->saved_regs = regs; \
                        _nxt->saved_ics = ics; \
                        _nxt->regs = new_regs; \
                        _nxt->closure = (callee_v_); \
                        _nxt->this_val = (this_v_); \
                        uint64_t _fmeta = (uint64_t)_fn_id | ((uint64_t)_fregs << 32) | ((uint64_t)(dst_) << 48) | ((uint64_t)(call_len_) << 56); \
                        memcpy(&_nxt->fn_id, &_fmeta, 8); \
                        _nxt->argc = _argc; \
                        _nxt->mod_id = _cl_mod; \
                        if (__builtin_expect(_fm->aot_fn != NULL, 0)) { \
                            slow_aot_fn = _fm->aot_fn; slow_aot_nxt = _nxt; slow_aot_code = _code; \
                            goto L_call_aot_slow; \
                        } \
                        fp = _nxt; regs = new_regs; ics = _fm->ics; \
                        if (__builtin_expect(--budget == 0u, 0)) { REFILL_BUDGET_AT(_code); } \
                        NEXT_AT(_code); \
                    } \
                    } \
                } \
            } \
        } \
    } while (0)

/* inline_prim_to_f64 is defined in dispatch_fast_inline.h (shared with ibex-aot). */

#define NUM_BINOP(op_id_, expr_) \
    do { \
        uint64_t _a = regs[ip[2]], _b = regs[ip[3]]; \
        if (__builtin_expect((_a < FIRST_TAG_BITS) & (_b < FIRST_TAG_BITS), 1)) { \
            double da = u64_to_f64(_a), db = u64_to_f64(_b); \
            regs[ip[1]] = f64_to_u64(expr_); \
        } else { \
            double da, db; \
            if (__builtin_expect(inline_prim_to_f64(_a, &da) && inline_prim_to_f64(_b, &db), 1)) { \
                regs[ip[1]] = f64_to_u64(expr_); \
            } else { \
                PREP_SLOW(); \
                uint64_t _r = ibex_slow_num_binop(vm, (op_id_), _a, _b); \
                CHECK_SLOW_STATUS(); \
                regs[ip[1]] = _r; \
            } \
        } \
        NEXT_AT(ip + 4); \
    } while (0)

#define NUM_UNOP(op_id_, expr_) \
    do { \
        uint64_t _a = regs[ip[2]]; \
        if (__builtin_expect(_a < FIRST_TAG_BITS, 1)) { \
            double da = u64_to_f64(_a); \
            regs[ip[1]] = f64_to_u64(expr_); \
        } else { \
            double da; \
            if (__builtin_expect(inline_prim_to_f64(_a, &da), 1)) { \
                regs[ip[1]] = f64_to_u64(expr_); \
            } else { \
                PREP_SLOW(); \
                uint64_t _r = ibex_slow_num_unop(vm, (op_id_), _a); \
                CHECK_SLOW_STATUS(); \
                regs[ip[1]] = _r; \
            } \
        } \
        NEXT_AT(ip + 3); \
    } while (0)

#define TO_NUM(out_d, v_expr) \
    do { \
        uint64_t _tv = (v_expr); \
        if (__builtin_expect(_tv < FIRST_TAG_BITS, 1)) { \
            (out_d) = u64_to_f64(_tv); \
        } else { \
            PREP_SLOW(); \
            (out_d) = ibex_slow_to_number(vm, _tv); \
            CHECK_SLOW_STATUS(); \
        } \
    } while (0)

extern int ibex_try_array_hof_fast(
    VmState *vm,
    uint8_t *cage,
    CallFrame *fp,
    const uint8_t *ret_ip,
    uint32_t nbid,
    uint64_t arr_v,
    const uint64_t *args,
    uint32_t argc,
    uint32_t *io_budget,
    uint64_t *out_res
);

int32_t ibex_dispatch_enter(
    VmState *vm,
    const uint8_t *ip,
    uint64_t *regs,
    uint8_t *cage,
    Pic4 *ics,
    uint32_t budget
) {
    CallFrame *fp = vm->fp;
    uint32_t slow_fn_id = 0u;
    uint64_t slow_callee = ETAG_UNDEFINED, slow_this = ETAG_UNDEFINED;
    uint64_t slow_abuf[3];
    const uint64_t *slow_args = NULL;
    uint32_t slow_argc = 0u;
    const uint8_t *slow_ret_ip = NULL;
    uint8_t slow_dst = 0u;
    IbexAotFn slow_aot_fn = NULL;
    CallFrame *slow_aot_nxt = NULL;
    const uint8_t *slow_aot_code = NULL;
    uint32_t sh_u32 = 0u;
    uint8_t sh_u8 = 0u;
    int32_t sh_rel = 0;
    const uint8_t *sh_next = NULL;
#ifndef IBEX_PORTABLE_SWITCH
    /* @ref LLP 0005.002#step-2--build-time-c-header-generation-cratesibex-vmbuildrs---out_diribex_isa_genh — generated dispatch table */
    static void *const jt[256] = IBEX_DISPATCH_TABLE_INIT;
    goto *jt[*ip];
#else
    dispatch_top:
    for (;;) {
        switch (*ip) {
#endif

#include "dispatch_arith.inc.c"
#include "dispatch_obj.inc.c"
#include "dispatch_call.inc.c"

#ifndef IBEX_PORTABLE_SWITCH
    L_bad:
#else
    default:
#endif
        vm->fp = fp;
        vm->status = DISPATCH_VERIFY_ERR;
        return DISPATCH_VERIFY_ERR;

#ifdef IBEX_PORTABLE_SWITCH
        }
    }
#endif

#include "dispatch_shared.inc.c"

L_handle_throw: {
    const uint8_t *_hip = ibex_slow_throw(vm, vm->exception);
    if (!_hip) return vm->status;
    fp = vm->fp; regs = fp->regs; ics = vm->funcs[fp->fn_id].ics; cage = vm->cage_base;
    budget = vm->fuel_budget_left;
    if (__builtin_expect(budget == 0u || --budget == 0u, 0)) { REFILL_BUDGET_AT(_hip); }
    NEXT_AT(_hip);
}
L_refill_budget: {
    /* @ref LLP 0005.004#1-zero-abi-change-vm-hooks-cratesibex-vm — cold cur_ip publication at slice refill */
    vm->fp = fp; vm->cur_ip = ip; budget = ibex_slow_budget(vm);
    if (__builtin_expect(budget == 0u, 0)) {
        vm->paused_regs = regs; vm->paused_ics = ics; vm->fuel_budget_left = 0u;
        return vm->status;
    }
    NEXT_AT(ip);
}
L_verify_and_retry: {
    PREP_SLOW();
    if (!ibex_slow_verify_fn(vm, slow_fn_id)) return vm->status;
    cage = vm->cage_base; NEXT_AT(ip);
}
L_call_getter_slow: {
    CallFrame *gnxt = NULL; const uint8_t *gcode = NULL;
    if (__builtin_expect(ibex_try_push_getter_frame(vm, cage, fp, regs, ics, slow_ret_ip, slow_dst, slow_callee, slow_this, &gnxt, &gcode), 1)) {
        FuncExecMeta *gfm = &vm->funcs[gnxt->fn_id];
        if (__builtin_expect(gfm->aot_fn != NULL, 0)) {
            slow_aot_fn = gfm->aot_fn; slow_aot_nxt = gnxt; slow_aot_code = gcode;
            goto L_call_aot_slow;
        }
        fp = gnxt; regs = gnxt->regs; ics = gfm->ics;
        if (__builtin_expect(--budget == 0u, 0)) { REFILL_BUDGET_AT(gcode); }
        NEXT_AT(gcode);
    }
    /* @ref LLP 0007.010#2-nursery-direct-jsonparse-native-getter-pics-and-zero-alloc-url_parser — dispatch NativeFn getters directly on PIC hit */
    if (__builtin_expect((slow_callee & PTAG_MASK) == PTAG_OBJECT, 1)) {
        uint32_t gmeta; memcpy(&gmeta, cage + (uint32_t)slow_callee, 4);
        if (__builtin_expect((gmeta & 0xffu) == CELL_NATIVE_FN, 1)) {
            slow_args = NULL; slow_argc = 0u;
            goto L_call_native_slow;
        }
    }
    PREP_SLOW(); vm->fuel_budget_left = budget;
    uint16_t gatom = (*ip == OP_GET_BY_ID8) ? (uint16_t)ip[3] : rd_u16(ip + 3);
    uint8_t gic = (*ip == OP_GET_BY_ID8) ? ip[4] : ip[5];
    uint64_t gr = ibex_slow_get_by_id(vm, slow_this, gatom, &ics[gic]);
    budget = vm->fuel_budget_left; CHECK_SLOW_STATUS();
    regs[slow_dst] = gr;
    NEXT_AT(slow_ret_ip);
}
L_call_setter_slow: {
    /* @ref LLP 0007.020#21-dict-shape-op_put_by_id--op_get_by_id--createdataproperty571-dispatch_objincc-dispatch_collc-pic_cachers-builtinsrs — direct C frame push for closure setters */
    CallFrame *snxt = NULL; const uint8_t *scode = NULL;
    if (__builtin_expect(ibex_try_push_setter_frame(vm, cage, fp, regs, ics, slow_ret_ip, slow_callee, slow_this, slow_abuf[0], &snxt, &scode), 1)) {
        FuncExecMeta *sfm = &vm->funcs[snxt->fn_id];
        if (__builtin_expect(sfm->aot_fn != NULL, 0)) {
            slow_aot_fn = sfm->aot_fn; slow_aot_nxt = snxt; slow_aot_code = scode;
            goto L_call_aot_slow;
        }
        fp = snxt; regs = snxt->regs; ics = sfm->ics;
        if (__builtin_expect(--budget == 0u, 0)) { REFILL_BUDGET_AT(scode); }
        NEXT_AT(scode);
    }
    PREP_SLOW(); vm->fuel_budget_left = budget;
    uint16_t satom = (*ip == OP_PUT_BY_ID8) ? (uint16_t)ip[3] : rd_u16(ip + 3);
    uint8_t sic = (*ip == OP_PUT_BY_ID8) ? ip[4] : ip[5];
    int32_t serr = ibex_slow_put_by_id(vm, slow_this, slow_abuf[0], satom, &ics[sic]);
    cage = vm->cage_base; budget = vm->fuel_budget_left;
    if (__builtin_expect(serr != 0, 0)) {
        if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception);
        return vm->status;
    }
    NEXT_AT(slow_ret_ip);
}
L_call_proxy_get_slow: {
    CallFrame *pnxt = NULL; const uint8_t *pcode = NULL;
    if (__builtin_expect(ibex_try_push_proxy_get_frame(vm, cage, fp, regs, ics, slow_ret_ip, slow_dst, (uint8_t)slow_argc, slow_this, slow_callee, &pnxt, &pcode), 1)) {
        FuncExecMeta *pfm = &vm->funcs[pnxt->fn_id];
        if (__builtin_expect(pfm->aot_fn != NULL, 0)) {
            slow_aot_fn = pfm->aot_fn; slow_aot_nxt = pnxt; slow_aot_code = pcode;
            goto L_call_aot_slow;
        }
        fp = pnxt; regs = pnxt->regs; ics = pfm->ics;
        if (__builtin_expect(--budget == 0u, 0)) { REFILL_BUDGET_AT(pcode); }
        NEXT_AT(pcode);
    }
    PREP_SLOW(); vm->fuel_budget_left = budget;
    uint64_t pr = (*ip == OP_GET_BY_ID)
        ? ibex_slow_get_by_id(vm, slow_this, rd_u16(ip + 3), &ics[ip[5]])
        : (*ip == OP_GET_BY_ID8)
            ? ibex_slow_get_by_id(vm, slow_this, (uint16_t)ip[3], &ics[ip[4]])
            : ibex_slow_get_by_val(vm, slow_this, slow_callee);
    budget = vm->fuel_budget_left; CHECK_SLOW_STATUS();
    regs[slow_dst] = pr;
    NEXT_AT(slow_ret_ip);
}
L_call_proxy_set_slow: {
    int pk = ibex_try_proxy_set_fast(vm, cage, fp, slow_ret_ip, slow_this, slow_callee, slow_abuf[0], &budget);
    cage = vm->cage_base;
    if (__builtin_expect(pk == 1, 1)) {
        NEXT_AT(slow_ret_ip);
    } else if (pk == 2) {
        if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception);
        return vm->status;
    }
    PREP_SLOW(); vm->fuel_budget_left = budget;
    int32_t pserr = (*ip == OP_PUT_BY_ID)
        ? ibex_slow_put_by_id(vm, slow_this, slow_abuf[0], rd_u16(ip + 3), &ics[ip[5]])
        : (*ip == OP_PUT_BY_ID8)
            ? ibex_slow_put_by_id(vm, slow_this, slow_abuf[0], (uint16_t)ip[3], &ics[ip[4]])
            : ibex_slow_put_by_val(vm, slow_this, slow_callee, slow_abuf[0]);
    cage = vm->cage_base; budget = vm->fuel_budget_left;
    if (__builtin_expect(pserr != 0, 0)) {
        if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception);
        return vm->status;
    }
    NEXT_AT(slow_ret_ip);
}
L_call_native_slow: {
    if (__builtin_expect((slow_callee & PTAG_MASK) == PTAG_OBJECT, 1)) {
        const uint8_t *nf = cage + (uint32_t)slow_callee;
        uint64_t nhdr; memcpy(&nhdr, nf, 8);
        if (__builtin_expect(((uint32_t)nhdr & 0xffu) == CELL_NATIVE_FN, 1)) {
            uint32_t nbid = (uint32_t)(nhdr >> 32);
            if (__builtin_expect(nbid == 7u, 0)) {
                uint64_t nres = ETAG_UNDEFINED;
                if (__builtin_expect(ibex_try_call_cap_fast(vm, nf, nhdr, slow_args, slow_argc, &nres), 1)) {
                    regs[slow_dst] = nres;
                    NEXT_AT(slow_ret_ip);
                }
            } else if (__builtin_expect((nbid >= 424u && nbid <= 431u) || (nbid >= 434u && nbid <= 441u), 0)) {
                uint64_t nres = ETAG_UNDEFINED;
                if (__builtin_expect(ibex_try_call_dataview_fast(vm, cage, nbid, slow_this, slow_args, slow_argc, &nres), 1)) {
                    regs[slow_dst] = nres;
                    NEXT_AT(slow_ret_ip);
                }
            } else if (__builtin_expect(((nbid == 131u || nbid == 132u) && (slow_this & PTAG_MASK) == PTAG_OBJECT)
                || (nbid == 254u && slow_argc == 3u && (slow_args[0] & PTAG_MASK) == PTAG_OBJECT
                    && (slow_args[2] & PTAG_MASK) == PTAG_OBJECT), 0)) {
                /* @ref LLP 0007.019#22-c-closure-forwarding-for-reflectapply--functionapply--c-new-map--new-set-dispatchc-dispatch_callincc-dispatch_fast_w16c — C closure forwarding for call/apply/Reflect.apply */
                uint64_t ftgt = (nbid == 254u) ? slow_args[0] : slow_this;
                const uint64_t *fargs = (nbid == 254u) ? (slow_args + 1) : slow_args;
                uint32_t fargc = (nbid == 254u) ? 2u : slow_argc;
                CallFrame *fnxt = NULL; const uint8_t *fcode = NULL; uint64_t fres = ETAG_UNDEFINED;
                int fk = ibex_try_fn_call_fast(vm, cage, fp, regs, ics, slow_ret_ip, slow_dst, ftgt, fargs, fargc, nbid != 131u, &fnxt, &fcode, &fres);
                if (fk == 1) {
                    FuncExecMeta *ffm = &vm->funcs[fnxt->fn_id];
                    if (__builtin_expect(ffm->aot_fn != NULL, 0)) {
                        slow_aot_fn = ffm->aot_fn; slow_aot_nxt = fnxt; slow_aot_code = fcode;
                        goto L_call_aot_slow;
                    }
                    fp = fnxt; regs = fnxt->regs; ics = ffm->ics;
                    if (__builtin_expect(--budget == 0u, 0)) { REFILL_BUDGET_AT(fcode); }
                    NEXT_AT(fcode);
                } else if (fk == 2) {
                    regs[slow_dst] = fres;
                    NEXT_AT(slow_ret_ip);
                }
            } else if (__builtin_expect(nbid == 160u, 0)) {
                CallFrame *bnxt = NULL; const uint8_t *bcode = NULL; uint64_t bres = ETAG_UNDEFINED;
                int bk = ibex_try_bound_fn_fast(vm, cage, fp, regs, ics, slow_ret_ip, slow_dst, nf, slow_args, slow_argc, &bnxt, &bcode, &bres);
                if (bk == 1) {
                    FuncExecMeta *bfm = &vm->funcs[bnxt->fn_id];
                    if (__builtin_expect(bfm->aot_fn != NULL, 0)) {
                        slow_aot_fn = bfm->aot_fn; slow_aot_nxt = bnxt; slow_aot_code = bcode;
                        goto L_call_aot_slow;
                    }
                    fp = bnxt; regs = bnxt->regs; ics = bfm->ics;
                    if (__builtin_expect(--budget == 0u, 0)) { REFILL_BUDGET_AT(bcode); }
                    NEXT_AT(bcode);
                } else if (bk == 2) {
                    regs[slow_dst] = bres;
                    NEXT_AT(slow_ret_ip);
                }
            } else if (__builtin_expect(nbid >= 39u && nbid <= 45u, 0)) {
                uint64_t hres = ETAG_UNDEFINED;
                int hk = ibex_try_array_hof_fast(vm, cage, fp, slow_ret_ip, nbid, slow_this, slow_args, slow_argc, &budget, &hres);
                cage = vm->cage_base;
                if (hk == 1) {
                    regs[slow_dst] = hres;
                    NEXT_AT(slow_ret_ip);
                } else if (hk == 2) {
                    if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception);
                    return vm->status;
                }
            } else if (__builtin_expect(nbid == 50u && slow_argc <= 1u, 0)) {
                uint64_t sres = ETAG_UNDEFINED;
                int sk = ibex_try_array_sort_fast(vm, cage, fp, slow_ret_ip, slow_this, slow_args, slow_argc, &budget, &sres);
                cage = vm->cage_base;
                if (sk == 1) {
                    regs[slow_dst] = sres;
                    NEXT_AT(slow_ret_ip);
                } else if (sk == 2) {
                    if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception);
                    return vm->status;
                }
            } else if ((nbid == 95u || nbid == 96u) && (slow_argc == 2u || slow_argc == 3u)
                && slow_args[0] < FIRST_TAG_BITS && slow_args[1] < FIRST_TAG_BITS
                && (slow_argc == 2u || slow_args[2] < FIRST_TAG_BITS)) {
                /* @ref LLP 0007.022#24-fast-booleannull-tonumber-in-num_binop--op_add--inline-mathminmax-dispatchc-dispatch_arithincc — inline 2/3-arg Math.min/max */
                uint64_t out = slow_args[0]; double cur = u64_to_f64(out);
                if (cur != cur) { regs[slow_dst] = CANONICAL_NAN_BITS; NEXT_AT(slow_ret_ip); }
                for (uint32_t _i = 1u; _i < slow_argc; _i++) {
                    uint64_t av = slow_args[_i]; double d = u64_to_f64(av);
                    if (d != d) { regs[slow_dst] = CANONICAL_NAN_BITS; NEXT_AT(slow_ret_ip); }
                    if (cur == 0.0 && d == 0.0) { out = (nbid == 95u) ? (out | av) : (out & av); cur = u64_to_f64(out); }
                    else if ((nbid == 95u) ? (d < cur) : (d > cur)) { out = av; cur = d; }
                }
                regs[slow_dst] = out; NEXT_AT(slow_ret_ip);
            } else if (__builtin_expect(nbid != 459u, 1)) {
                uint64_t nres = ETAG_UNDEFINED;
                if (ibex_try_call_native_fast(vm, cage, nbid, slow_this, slow_args, slow_argc, &nres)) {
                    regs[slow_dst] = nres;
                    NEXT_AT(slow_ret_ip);
                }
            }
        }
    }
    PREP_SLOW(); vm->fuel_budget_left = budget;
    uint64_t res = ibex_slow_call_native(vm, slow_callee, slow_this, slow_args, slow_argc);
    budget = vm->fuel_budget_left; CHECK_SLOW_STATUS();
    regs[slow_dst] = res; NEXT_AT(slow_ret_ip);
}
L_call_aot_slow: {
    uint64_t aot_ret = ETAG_UNDEFINED;
    int32_t st = ibex_dispatch_call_aot(vm, fp, slow_aot_nxt, slow_aot_code, slow_aot_fn, &budget, &aot_ret);
    if (__builtin_expect(st == DISPATCH_BUDGET, 0)) return DISPATCH_BUDGET;
    cage = vm->cage_base;
    if (__builtin_expect(st == DISPATCH_OK, 1)) {
        if (__builtin_expect((int32_t)slow_aot_nxt->mod_id < 0 && (aot_ret & PTAG_MASK) != PTAG_OBJECT, 0)) {
            if (__builtin_expect((vm->funcs[slow_aot_nxt->fn_id].flags & FUNC_FLAG_DERIVED_CTOR) != 0u, 0)) {
                ip = slow_aot_nxt->saved_ip - slow_aot_nxt->call_len;
                vm->fp = fp; vm->cur_ip = ip; vm->fuel_budget_left = budget;
                ibex_slow_derived_ctor_bad_ret(vm, aot_ret);
                HANDLE_THROW(vm->exception);
            }
            aot_ret = slow_aot_nxt->this_val;
        }
        vm->fp = fp; regs[slow_aot_nxt->dst_reg] = aot_ret; NEXT_AT(slow_aot_nxt->saved_ip);
    }
    if (st == DISPATCH_THROW) HANDLE_THROW(vm->exception);
    vm->fp = fp; return st;
}
}
