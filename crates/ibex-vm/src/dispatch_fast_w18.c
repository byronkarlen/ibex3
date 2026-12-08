/*
 * Wave 18 (`LLP 0007.020`) out-of-line C fast-path helpers.
 * Separate TU compiled alongside dispatch.c so dispatch_abi.h / dispatch_coll.c /
 * dispatch_fast_w16.c stay cleanly under the 1,500-line structural cap.
 */

#include "ibex_isa_gen.h"
#include "dispatch_abi.h"
#include "dispatch_fast_inline.h"

/* @ref LLP 0007.020#21-dict-shape-op_put_by_id--op_get_by_id--createdataproperty571-dispatch_objincc-dispatch_collc-pic_cachers-builtinsrs — PIC_OWN_SETTER / PIC_PROTO_SETTER extractor */
int ibex_try_setter_entry(
    const VmState *vm,
    const uint8_t *cage,
    const uint8_t *obj,
    const PicEntry *e,
    uint64_t *out_setter
) {
    uint32_t ke = e->kind_epoch, kind = ke & 0xffu;
    if (kind == PIC_OWN_SETTER
        || (kind == PIC_PROTO_SETTER && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu))) {
        const uint8_t *holder = (kind == PIC_OWN_SETTER) ? obj : (cage + e->aux_u32);
        uint32_t hmeta; memcpy(&hmeta, holder, 4);
        uint32_t sl = e->slot, icap = hmeta >> 16, acc_sv;
        if (sl < icap) {
            memcpy(&acc_sv, holder + 16 + (size_t)sl * 4u, 4);
        } else {
            uint32_t ov_off; memcpy(&ov_off, holder + 8, 4);
            if (ov_off == 0u) return 0;
            uint32_t ov_len; memcpy(&ov_len, cage + ov_off + 8, 4);
            if ((sl - icap) >= ov_len) return 0;
            memcpy(&acc_sv, cage + ov_off + 16 + (size_t)(sl - icap) * 4u, 4);
        }
        if ((acc_sv & STAG_MASK) == STAG_CELL) {
            const uint8_t *ac = cage + (acc_sv & ~7u);
            uint32_t alen; memcpy(&alen, ac + 8, 4);
            if (__builtin_expect(alen >= 2u, 1)) {
                uint32_t s_sv; memcpy(&s_sv, ac + 20, 4);
                if ((s_sv & STAG_MASK) == STAG_OBJECT) {
                    *out_setter = PTAG_OBJECT | (uint64_t)(s_sv & ~7u);
                    return 1;
                }
            }
        }
    }
    return 0;
}

/* @ref LLP 0007.020#21-dict-shape-op_put_by_id--op_get_by_id--createdataproperty571-dispatch_objincc-dispatch_collc-pic_cachers-builtinsrs — push C CallFrame for OP_PUT_BY_ID closure setter */
int ibex_try_push_setter_frame(
    VmState *vm,
    const uint8_t *cage,
    CallFrame *fp,
    uint64_t *regs,
    Pic4 *ics,
    const uint8_t *ret_ip,
    uint64_t setter_v,
    uint64_t this_v,
    uint64_t arg_v,
    CallFrame **out_nxt,
    const uint8_t **out_code
) {
    if (__builtin_expect(fp->num_regs > 254u, 0)) return 0;
    uint64_t cl_hdr; memcpy(&cl_hdr, cage + (uint32_t)setter_v, 8);
    if (__builtin_expect((uint8_t)cl_hdr != CELL_CLOSURE, 0)) return 0;
    uint32_t cl_mod; memcpy(&cl_mod, cage + (uint32_t)setter_v + 20, 4);
    if (__builtin_expect(cl_mod != vm->cur_module_id, 0)) return 0;
    uint32_t fn_id = (uint32_t)(cl_hdr >> 32);
    if (__builtin_expect(fn_id >= vm->num_funcs, 0)) return 0;
    FuncExecMeta *fm = &vm->funcs[fn_id];
    if (__builtin_expect((fm->flags & FUNC_FLAG_CLASS_CTOR) != 0u || fm->code == NULL, 0)) return 0;
    CallFrame *nxt = fp + 1;
    uint64_t *new_regs = regs + fp->num_regs;
    uint16_t nregs = fm->num_regs;
    uint16_t fregs = (nregs < 1u) ? 1u : nregs;
    if (__builtin_expect(nxt >= vm->frames_end
        || (size_t)(vm->reg_stack_end - new_regs) < (size_t)fregs, 0)) return 0;
    new_regs[0] = arg_v;
    if (nregs > 1u) fill_undef_regs(new_regs, 1u, nregs);
    nxt->saved_ip = ret_ip;
    nxt->saved_regs = regs;
    nxt->saved_ics = ics;
    nxt->regs = new_regs;
    nxt->closure = setter_v;
    nxt->this_val = this_v;
    /* Write ignored setter return value to dead scratch slot `regs[fp->num_regs]`. */
    uint8_t scratch_dst = (uint8_t)fp->num_regs;
    uint64_t fmeta = (uint64_t)fn_id | ((uint64_t)fregs << 32)
        | ((uint64_t)scratch_dst << 48) | ((uint64_t)OP_LEN_PUT_BY_ID << 56);
    memcpy(&nxt->fn_id, &fmeta, 8);
    nxt->argc = 1u;
    nxt->mod_id = cl_mod;
    *out_nxt = nxt;
    *out_code = fm->code;
    return 1;
}

/* @ref LLP 0007.020#22-spread-arrayappenditerable411--functionprototypeapply132-dispatch_fast_extrac-dispatchc-dispatch_fast_w18c — C String.fromCharCode.apply(this, denseArr) for up to 256 Latin-1 codes */
int ibex_try_apply_from_char_code_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t target,
    uint64_t arg_list,
    uint64_t *out_res
) {
    if (__builtin_expect(vm->gc_stress || (arg_list & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
    const uint8_t *tc = cage + (uint32_t)target;
    uint64_t thdr; memcpy(&thdr, tc, 8);
    if ((uint8_t)thdr != CELL_NATIVE_FN || (uint32_t)(thdr >> 32) != 61u) return 0;
    const uint8_t *arr = cage + (uint32_t)arg_list;
    uint64_t ahdr; memcpy(&ahdr, arr, 8);
    uint32_t ameta = (uint32_t)ahdr, alen = (uint32_t)(ahdr >> 32);
    if ((ameta & (0xffu | FLAG_ARRAY_HAS_INDEX_PROPS)) != CELL_ARRAY) return 0;
    uint32_t aprops; memcpy(&aprops, arr + 16, 4);
    if (aprops != 0u || alen > 256u) return 0;
    if (alen == 0u) {
        if (vm->empty_str != 0u) { *out_res = PTAG_STRING | (uint64_t)vm->empty_str; return 1; }
        return 0;
    }
    uint32_t st_off; memcpy(&st_off, arr + 12, 4);
    if (st_off == 0u) return 0;
    const uint8_t *st = cage + st_off;
    uint32_t slen; memcpy(&slen, st + 8, 4);
    if (alen > slen) return 0;
    uint16_t ek = (uint16_t)(ameta >> 16);
    uint8_t buf[256];
    if (ek == 0u) {
        const double *dp = (const double *)(st + 16);
        for (uint32_t i = 0u; i < alen; i++) {
            double d = dp[i];
            if (!(d == d) || !isfinite(d)) { buf[i] = 0u; continue; }
            if (d < -9007199254740991.0 || d > 9007199254740991.0) return 0;
            int64_t iv = (int64_t)d;
            uint16_t cu = (uint16_t)((uint64_t)iv & 0xffffu);
            if (cu > 0xffu) return 0;
            buf[i] = (uint8_t)cu;
        }
    } else if (ek == 1u) {
        const uint32_t *sp = (const uint32_t *)(st + 16);
        for (uint32_t i = 0u; i < alen; i++) {
            uint64_t v = unpack_sv(cage, sp[i]);
            if (v >= FIRST_TAG_BITS) return 0;
            double d = u64_to_f64(v);
            if (!(d == d) || !isfinite(d)) { buf[i] = 0u; continue; }
            if (d < -9007199254740991.0 || d > 9007199254740991.0) return 0;
            int64_t iv = (int64_t)d;
            uint16_t cu = (uint16_t)((uint64_t)iv & 0xffffu);
            if (cu > 0xffu) return 0;
            buf[i] = (uint8_t)cu;
        }
    } else {
        return 0;
    }
    if (alen == 1u && buf[0] < 128u && vm->ascii_chars[buf[0]] != 0u) {
        *out_res = PTAG_STRING | (uint64_t)vm->ascii_chars[buf[0]];
        return 1;
    }
    uint32_t sz = (16u + alen + 7u) & ~7u;
    if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < sz) return 0;
    uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + sz;
    uint8_t *dst = cage + off;
    uint64_t w0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)alen << 32);
    uint64_t w1 = ((uint64_t)alen << 32);
    memcpy(dst, &w0, 8); memcpy(dst + 8, &w1, 8);
    memcpy(dst + 16, buf, alen);
    *out_res = PTAG_STRING | (uint64_t)off;
    return 1;
}

static inline int normalize_promise_cb_c(const uint8_t *cage, uint64_t v, uint32_t *out_sv) {
    if (v == ETAG_UNDEFINED) { *out_sv = SV_UNDEFINED; return 1; }
    if ((v & PTAG_MASK) != PTAG_OBJECT) { *out_sv = SV_UNDEFINED; return 1; }
    uint32_t off = (uint32_t)v;
    uint8_t ck; memcpy(&ck, cage + off, 1);
    if (ck == CELL_CLOSURE || ck == CELL_NATIVE_FN) {
        *out_sv = off | STAG_OBJECT;
        return 1;
    }
    if (ck == CELL_PROXY) return 0;
    *out_sv = SV_UNDEFINED;
    return 1;
}

static inline int is_cached_non_thenable_obj_c(
    const VmState *vm,
    const uint8_t *cage,
    uint32_t v_off
) {
    const uint8_t *vo = cage + v_off;
    uint64_t vhdr; memcpy(&vhdr, vo, 8);
    if ((uint8_t)vhdr != CELL_OBJECT) return 0;
    uint32_t vproto; memcpy(&vproto, vo + 12, 4);
    if (vproto != vm->object_proto && vproto != 0u) return 0;
    const ByValEntry *be = inline_by_val_lookup_raw_2way(vm->by_val_get, (uint32_t)(vhdr >> 32), 0xfffffffdu);
    return be != NULL && (be->slot_kind >> 24) == PIC_ABSENT;
}

static inline int normalize_c_microtask_cb(
    const VmState *vm,
    const uint8_t *cage,
    uint64_t raw,
    uint64_t *out_cb
) {
    if ((raw & PTAG_MASK) == PTAG_OBJECT) {
        uint32_t off = (uint32_t)raw;
        uint8_t kind = cage[off];
        if (kind == CELL_CLOSURE || kind == CELL_NATIVE_FN || off == vm->function_proto) {
            *out_cb = raw;
            return 1;
        }
        if (kind == CELL_PROXY) return 0;
    }
    *out_cb = ETAG_UNDEFINED;
    return 1;
}

/* @ref LLP 0007.020#24-asyncpromise-c-pipeline-dispatch_callincc-dispatchc-dispatch_fast_w18c-promisers-promise_es2024rs-abirs-dispatch_abih — C AwaitPromiseThen(572) for pending plain PromiseCell
 * @ref LLP 0007.021#25-pure-c-microtask-staging-queue-for-fulfilled-awaitpromisethen572-abirs-dispatch_abih-vmrs-promisers-dispatch_fast_w18c-dispatch_callincc — C microtask staging for fulfilled & primitive await */
int ibex_try_await_promise_pending_fast(
    VmState *vm,
    uint8_t *cage,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_val
) {
    if (__builtin_expect(argc != 3u, 0)) return 0;
    if ((args[0] & PTAG_MASK) != PTAG_OBJECT || is_cached_non_thenable_obj_c(vm, cage, (uint32_t)args[0])) {
        if (__builtin_expect(vm->c_microtasks_len >= vm->c_microtasks_cap, 0)) return 0;
        uint64_t cb;
        if (!normalize_c_microtask_cb(vm, cage, args[1], &cb)) return 0;
        uint32_t idx = vm->c_microtasks_len;
        vm->c_microtasks[idx].callback = cb;
        vm->c_microtasks[idx].arg = args[0];
        vm->c_microtasks_len = idx + 1u;
        *out_val = ETAG_UNDEFINED;
        return 1;
    }
    if (__builtin_expect(vm->promise_clean_epoch != vm->proto_epoch, 0)) return 0;
    uint32_t p_off = (uint32_t)args[0];
    uint8_t *p = cage + p_off;
    uint32_t meta, p_proto, p_props;
    memcpy(&meta, p, 4);
    memcpy(&p_proto, p + 8, 4);
    memcpy(&p_props, p + 20, 4);
    if (__builtin_expect((meta & 0xffu) != CELL_PROMISE
        || p_proto != vm->promise_proto || p_props != 0u, 0)) return 0;
    uint32_t pstate = meta >> 16;
    if (pstate == 1u) {
        if (__builtin_expect(vm->c_microtasks_len >= vm->c_microtasks_cap, 0)) return 0;
        uint64_t cb;
        if (!normalize_c_microtask_cb(vm, cage, args[1], &cb)) return 0;
        uint32_t res_sv; memcpy(&res_sv, p + 12, 4);
        uint64_t res_val = unpack_sv(cage, res_sv);
        uint32_t idx = vm->c_microtasks_len;
        vm->c_microtasks[idx].callback = cb;
        vm->c_microtasks[idx].arg = res_val;
        vm->c_microtasks_len = idx + 1u;
        *out_val = ETAG_UNDEFINED;
        return 1;
    }
    if (__builtin_expect(pstate != 0u || vm->gc_stress != 0u, 0)) return 0;
    uint32_t sv_f, sv_r;
    if (!normalize_promise_cb_c(cage, args[1], &sv_f)
        || !normalize_promise_cb_c(cage, args[2], &sv_r)) return 0;
    uint32_t r_off; memcpy(&r_off, p + 16, 4);
    if (r_off == 0u) {
        uint32_t sz = 40u; /* 16 + 6 * 4 */
        if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < sz) return 0;
        uint32_t noff = vm->nursery_ptr; vm->nursery_ptr = noff + sz;
        uint8_t *ra = cage + noff;
        uint64_t w0 = (uint64_t)CELL_SV_ARRAY | (6ull << 32);
        uint64_t w1 = 3ull;
        memcpy(ra, &w0, 8); memcpy(ra + 8, &w1, 8);
        uint32_t *sl = (uint32_t *)(ra + 16);
        sl[0] = sv_f; sl[1] = sv_r; sl[2] = SV_UNDEFINED;
        sl[3] = SV_EMPTY; sl[4] = SV_EMPTY; sl[5] = SV_EMPTY;
        memcpy(p + 16, &noff, 4);
        check_write_barrier(vm, cage, p_off, noff);
        *out_val = ETAG_UNDEFINED;
        return 1;
    }
    uint8_t *ra = cage + r_off;
    uint32_t rcap, rlen;
    memcpy(&rcap, ra + 4, 4); memcpy(&rlen, ra + 8, 4);
    if (rlen + 3u <= rcap) {
        uint32_t *sl = (uint32_t *)(ra + 16);
        sl[rlen] = sv_f; sl[rlen + 1u] = sv_r; sl[rlen + 2u] = SV_UNDEFINED;
        uint32_t nl = rlen + 3u;
        memcpy(ra + 8, &nl, 4);
        check_write_barrier(vm, cage, r_off, sv_f);
        check_write_barrier(vm, cage, r_off, sv_r);
        *out_val = ETAG_UNDEFINED;
        return 1;
    }
    return 0;
}

static inline int coll_hash_sv_1b_or_num(
    const VmState *vm,
    uint8_t *cage,
    uint32_t sv,
    uint32_t *out_hash
) {
    uint64_t ev = unpack_sv(cage, sv);
    if (ev < FIRST_TAG_BITS) {
        double d = u64_to_f64(ev);
        uint64_t bits = (d != d) ? CANONICAL_NAN_BITS : ((d == 0.0) ? 0ull : ev);
        uint32_t h = (uint32_t)(bits ^ (bits >> 32));
        h ^= h >> 16; h *= 0x7feb352du; h ^= h >> 15; h *= 0x846ca68bu; h ^= h >> 16;
        *out_hash = h;
        return 1;
    }
    if ((ev & PTAG_MASK) == PTAG_STRING) {
        uint32_t off = (uint32_t)ev;
        uint8_t *ks = cage + off;
        uint32_t kmeta; memcpy(&kmeta, ks, 4);
        if ((kmeta & FLAG_TWO_BYTE) != 0u) return 0;
        const uint8_t *kd; uint32_t klen, kb;
        if (!str_raw_view(vm, cage, ks, kmeta, &kd, &klen, &kb) || klen > 1024u) return 0;
        uint32_t kh; memcpy(&kh, ks + 8, 4);
        if (kh == 0u) {
            uint32_t h = 0x811c9dc5u;
            for (uint32_t i = 0u; i < klen; i++) { h ^= (uint32_t)kd[i]; h *= 0x01000193u; }
            kh = h;
            if ((kmeta & 0xffu) == CELL_STRING_INLINE && (kmeta & FLAG_COW) == 0u && off >= vm->nursery_start) {
                memcpy(ks + 8, &kh, 4);
            }
        }
        *out_hash = kh;
        return 1;
    }
    return 0;
}

/* @ref LLP 0007.020#25-mapset212-nursery-growth-new-setarray-unicode-class-stringsplit68-gvalpval--arraymap39-dispatch_collc-dispatch_fast_w18c-dispatch_callincc-dispatch_nativec-regexp_fastrs-regexp_es2024rs-fast_pathsrs — C nursery growth/rehash for Map.set(212)/Set.add(221) */
int ibex_try_coll_grow_and_insert_fast(
    VmState *vm,
    uint8_t *cage,
    uint32_t col_off,
    uint32_t is_map,
    uint32_t key_sv,
    uint32_t val_sv,
    uint32_t khash
) {
    if (__builtin_expect(vm->gc_stress != 0u, 0)) return 0;
    uint8_t *col = cage + col_off;
    uint32_t clive, ent_off;
    memcpy(&clive, col + 4, 4);
    memcpy(&ent_off, col + 12, 4);
    if (ent_off == 0u || clive >= 255u) return 0;
    uint8_t *ent = cage + ent_off;
    uint32_t ecap, elen;
    memcpy(&ecap, ent + 4, 4); memcpy(&elen, ent + 8, 4);
    uint32_t stride = is_map ? 2u : 1u;
    if (elen > ecap || elen > 510u) return 0;
    const uint32_t *eslots = (const uint32_t *)(ent + 16);
    uint32_t live_idx[256], live_hash[256], live_cnt = 0u;
    for (uint32_t i = 0u; i + stride <= elen; i += stride) {
        uint32_t sv = eslots[i];
        if (sv == SV_EMPTY) continue;
        if (live_cnt >= 255u) return 0;
        uint32_t h;
        if (!coll_hash_sv_1b_or_num(vm, cage, sv, &h)) return 0;
        live_idx[live_cnt] = i;
        live_hash[live_cnt] = h;
        live_cnt++;
    }
    /* Compute hash for the newly inserted key if caller skipped hashing (ht_off == 0). */
    uint32_t new_h = khash;
    if (new_h == 0u) {
        if (!coll_hash_sv_1b_or_num(vm, cage, key_sv, &new_h)) return 0;
    }
    uint32_t need_grow_ent = (elen + stride > ecap);
    uint32_t new_ecap = ecap;
    if (need_grow_ent) {
        new_ecap = (ecap < 8u) ? 16u : (ecap * 2u);
        while (new_ecap < elen + stride) new_ecap <<= 1;
        if (new_ecap > 512u) return 0;
    }
    uint32_t new_live = clive + 1u;
    uint32_t hcap = 8u;
    while (new_live * 4u >= hcap * 3u) hcap <<= 1;
    if (hcap > 512u) return 0;
    uint32_t ent_sz = need_grow_ent ? ((16u + new_ecap * 4u + 7u) & ~7u) : 0u;
    uint32_t ht_sz = (16u + hcap * 4u + 7u) & ~7u;
    uint32_t tot_sz = ent_sz + ht_sz;
    if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < tot_sz) return 0;
    uint32_t target_ent_off = ent_off;
    if (need_grow_ent) {
        target_ent_off = vm->nursery_ptr;
        vm->nursery_ptr = target_ent_off + ent_sz;
        uint8_t *nent = cage + target_ent_off;
        uint64_t ew0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)new_ecap << 32);
        uint32_t nelen = elen + stride, zero = 0u;
        memcpy(nent, &ew0, 8); memcpy(nent + 8, &nelen, 4); memcpy(nent + 12, &zero, 4);
        uint32_t *nsl = (uint32_t *)(nent + 16);
        if (elen > 0u) memcpy(nsl, eslots, (size_t)elen * 4u);
        nsl[elen] = key_sv;
        if (is_map) nsl[elen + 1u] = val_sv;
        for (uint32_t i = nelen; i < new_ecap; i++) nsl[i] = SV_EMPTY;
        memcpy(col + 12, &target_ent_off, 4);
        check_write_barrier(vm, cage, col_off, target_ent_off);
    } else {
        uint32_t *osl = (uint32_t *)(ent + 16);
        osl[elen] = key_sv;
        check_write_barrier(vm, cage, ent_off, key_sv);
        if (is_map) {
            osl[elen + 1u] = val_sv;
            check_write_barrier(vm, cage, ent_off, val_sv);
        }
        uint32_t nelen = elen + stride;
        memcpy(ent + 8, &nelen, 4);
    }
    uint32_t ht_off = vm->nursery_ptr;
    vm->nursery_ptr = ht_off + ht_sz;
    uint8_t *ht = cage + ht_off;
    uint64_t hw0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)hcap << 32);
    uint32_t hused = live_cnt + 1u;
    memcpy(ht, &hw0, 8); memcpy(ht + 8, &hcap, 4); memcpy(ht + 12, &hused, 4);
    uint32_t *buckets = (uint32_t *)(ht + 16);
    for (uint32_t i = 0u; i < hcap; i++) buckets[i] = SV_EMPTY;
    uint32_t mask = hcap - 1u;
    for (uint32_t k = 0u; k < live_cnt; k++) {
        uint32_t pos = live_hash[k] & mask;
        while (buckets[pos] != SV_EMPTY) pos = (pos + 1u) & mask;
        buckets[pos] = (live_idx[k] << 3) | STAG_SMI;
    }
    uint32_t pos = new_h & mask;
    while (buckets[pos] != SV_EMPTY) pos = (pos + 1u) & mask;
    buckets[pos] = (elen << 3) | STAG_SMI;
    memcpy(col + 4, &new_live, 4);
    memcpy(col + 24, &ht_off, 4);
    check_write_barrier(vm, cage, col_off, ht_off);
    return 1;
}

/* @ref LLP 0007.020#25-mapset212-nursery-growth-new-setarray-unicode-class-stringsplit68-gvalpval--arraymap39-dispatch_collc-dispatch_fast_w18c-dispatch_callincc-dispatch_nativec-regexp_fastrs-regexp_es2024rs-fast_pathsrs — C 1-arg new Set(denseArray) for <= 64 1-byte string / numeric elems */
int ibex_try_new_set_from_array_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t arg0,
    uint64_t *out_res
) {
    if (__builtin_expect(vm->gc_stress != 0u
        || vm->fast_array_valid_epoch != vm->proto_epoch
        || (arg0 & PTAG_MASK) != PTAG_OBJECT
        || vm->set_proto == 0u
        || vm->set_proto_shape == 0u, 0)) return 0;
    /* Live verification that Set.prototype.add is unmodified intrinsic SetAdd(221). */
    const uint8_t *sp_obj = cage + vm->set_proto;
    uint64_t sp_hdr; memcpy(&sp_hdr, sp_obj, 8);
    if (__builtin_expect((uint32_t)(sp_hdr >> 32) != vm->set_proto_shape
        || vm->set_add_slot >= ((uint32_t)sp_hdr >> 16), 0)) return 0;
    uint32_t add_sv; memcpy(&add_sv, sp_obj + 16 + (size_t)vm->set_add_slot * 4u, 4);
    if (__builtin_expect((add_sv & STAG_MASK) != STAG_OBJECT, 0)) return 0;
    uint64_t add_hdr; memcpy(&add_hdr, cage + (add_sv & ~7u), 8);
    if (__builtin_expect(((uint32_t)add_hdr & 0xffu) != CELL_NATIVE_FN
        || (uint32_t)(add_hdr >> 32) != 221u, 0)) return 0;
    const uint8_t *arr = cage + (uint32_t)arg0;
    uint64_t ahdr; memcpy(&ahdr, arr, 8);
    uint32_t ameta = (uint32_t)ahdr, alen = (uint32_t)(ahdr >> 32);
    if ((ameta & (0xffu | FLAG_ARRAY_HAS_INDEX_PROPS)) != CELL_ARRAY || alen > 64u) return 0;
    uint32_t aproto, st_off, aprops;
    memcpy(&aproto, arr + 8, 4); memcpy(&st_off, arr + 12, 4); memcpy(&aprops, arr + 16, 4);
    if (aproto != vm->array_proto || aprops != 0u) return 0;
    uint16_t ek = (uint16_t)(ameta >> 16);
    if (ek > 1u) return 0;
    uint32_t out_sv[64], out_hash[64], out_cnt = 0u;
    int16_t stab[128];
    for (uint32_t i = 0u; i < 128u; i++) stab[i] = -1;
    if (alen > 0u) {
        if (st_off == 0u) return 0;
        const uint8_t *st = cage + st_off;
        uint32_t slen; memcpy(&slen, st + 8, 4);
        if (alen > slen) return 0;
        for (uint32_t i = 0u; i < alen; i++) {
            uint64_t ev;
            if (ek == 0u) {
                double dv; memcpy(&dv, st + 16 + (size_t)i * 8u, 8);
                ev = f64_to_u64(dv);
            } else {
                uint32_t sv0; memcpy(&sv0, st + 16 + (size_t)i * 4u, 4);
                if (sv0 == SV_EMPTY) return 0;
                ev = unpack_sv(cage, sv0);
            }
            if (ev < FIRST_TAG_BITS && u64_to_f64(ev) == 0.0) ev = 0ull;
            uint32_t sv;
            if (!pack_sv_noalloc(ev, &sv)) return 0;
            uint32_t h;
            if (!coll_hash_sv_1b_or_num(vm, cage, sv, &h)) return 0;
            uint32_t pos = h & 127u;
            int dup = 0;
            while (stab[pos] >= 0) {
                uint32_t oi = (uint32_t)stab[pos];
                if (out_hash[oi] == h) {
                    if (ev < FIRST_TAG_BITS) {
                        uint64_t ov = unpack_sv(cage, out_sv[oi]);
                        if (ov < FIRST_TAG_BITS) {
                            double d1 = u64_to_f64(ev), d2 = u64_to_f64(ov);
                            if ((d1 != d1 && d2 != d2) || d1 == d2) { dup = 1; break; }
                        }
                    } else {
                        uint64_t ov = unpack_sv(cage, out_sv[oi]);
                        if ((ov & PTAG_MASK) == PTAG_STRING) {
                            uint32_t o1 = (uint32_t)ev, o2 = (uint32_t)ov;
                            if (o1 == o2) { dup = 1; break; }
                            const uint8_t *p1, *p2; uint32_t l1, l2, b1, b2, m1, m2;
                            memcpy(&m1, cage + o1, 4); memcpy(&m2, cage + o2, 4);
                            if (str_raw_view(vm, cage, cage + o1, m1, &p1, &l1, &b1)
                                && str_raw_view(vm, cage, cage + o2, m2, &p2, &l2, &b2)
                                && l1 == l2 && (l1 == 0u || memcmp(p1, p2, l1) == 0)) {
                                dup = 1; break;
                            }
                        }
                    }
                }
                pos = (pos + 1u) & 127u;
            }
            if (!dup) {
                stab[pos] = (int16_t)out_cnt;
                out_sv[out_cnt] = sv;
                out_hash[out_cnt] = h;
                out_cnt++;
            }
        }
    }
    uint32_t ecap = 8u;
    while (ecap < out_cnt) ecap <<= 1;
    uint32_t hcap = 0u;
    if (out_cnt >= 4u) {
        hcap = 8u;
        while (out_cnt * 4u >= hcap * 3u) hcap <<= 1;
    }
    uint32_t ent_sz = (16u + ecap * 4u + 7u) & ~7u;
    uint32_t ht_sz = (hcap > 0u) ? ((16u + hcap * 4u + 7u) & ~7u) : 0u;
    uint32_t tot_sz = ent_sz + ht_sz + 32u;
    if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < tot_sz) return 0;
    uint32_t ent_off = vm->nursery_ptr;
    uint32_t ht_off = (hcap > 0u) ? (ent_off + ent_sz) : 0u;
    uint32_t col_off = ent_off + ent_sz + ht_sz;
    vm->nursery_ptr = col_off + 32u;
    uint8_t *ent = cage + ent_off;
    uint64_t ew0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)ecap << 32);
    uint32_t zero = 0u;
    memcpy(ent, &ew0, 8); memcpy(ent + 8, &out_cnt, 4); memcpy(ent + 12, &zero, 4);
    uint32_t *esl = (uint32_t *)(ent + 16);
    if (out_cnt > 0u) memcpy(esl, out_sv, (size_t)out_cnt * 4u);
    for (uint32_t i = out_cnt; i < ecap; i++) esl[i] = SV_EMPTY;
    if (hcap > 0u) {
        uint8_t *ht = cage + ht_off;
        uint64_t hw0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)hcap << 32);
        memcpy(ht, &hw0, 8); memcpy(ht + 8, &hcap, 4); memcpy(ht + 12, &out_cnt, 4);
        uint32_t *bk = (uint32_t *)(ht + 16);
        for (uint32_t i = 0u; i < hcap; i++) bk[i] = SV_EMPTY;
        uint32_t mask = hcap - 1u;
        for (uint32_t i = 0u; i < out_cnt; i++) {
            uint32_t p = out_hash[i] & mask;
            while (bk[p] != SV_EMPTY) p = (p + 1u) & mask;
            bk[p] = (i << 3) | STAG_SMI;
        }
    }
    uint8_t *col = cage + col_off;
    uint64_t cw0 = (uint64_t)CELL_SET | ((uint64_t)out_cnt << 32);
    uint64_t cw1 = (uint64_t)vm->set_proto | ((uint64_t)ent_off << 32);
    uint64_t cw2 = 0ull, cw3 = (uint64_t)ht_off;
    memcpy(col, &cw0, 8); memcpy(col + 8, &cw1, 8);
    memcpy(col + 16, &cw2, 8); memcpy(col + 24, &cw3, 8);
    *out_res = PTAG_OBJECT | (uint64_t)col_off;
    return 1;
}

/* @ref LLP 0007.027#3-settled-design — C 1-arg new Map(denseArrayOfPairs) for <= 64 1-byte string / numeric keys */
int ibex_try_new_map_from_array_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t arg0,
    uint64_t *out_res
) {
    if (__builtin_expect(vm->gc_stress != 0u
        || vm->fast_array_valid_epoch != vm->proto_epoch
        || (arg0 & PTAG_MASK) != PTAG_OBJECT
        || vm->map_proto == 0u
        || vm->map_proto_shape == 0u, 0)) return 0;
    /* Live verification that Map.prototype.set is unmodified intrinsic MapSet(212). */
    const uint8_t *mp_obj = cage + vm->map_proto;
    uint64_t mp_hdr; memcpy(&mp_hdr, mp_obj, 8);
    if (__builtin_expect((uint32_t)(mp_hdr >> 32) != vm->map_proto_shape
        || vm->map_set_slot >= ((uint32_t)mp_hdr >> 16), 0)) return 0;
    uint32_t set_sv; memcpy(&set_sv, mp_obj + 16 + (size_t)vm->map_set_slot * 4u, 4);
    if (__builtin_expect((set_sv & STAG_MASK) != STAG_OBJECT, 0)) return 0;
    uint64_t set_hdr; memcpy(&set_hdr, cage + (set_sv & ~7u), 8);
    if (__builtin_expect(((uint32_t)set_hdr & 0xffu) != CELL_NATIVE_FN
        || (uint32_t)(set_hdr >> 32) != 212u, 0)) return 0;
    const uint8_t *arr = cage + (uint32_t)arg0;
    uint64_t ahdr; memcpy(&ahdr, arr, 8);
    uint32_t ameta = (uint32_t)ahdr, alen = (uint32_t)(ahdr >> 32);
    if ((ameta & (0xffu | FLAG_ARRAY_HAS_INDEX_PROPS)) != CELL_ARRAY || alen > 64u) return 0;
    uint32_t aproto, st_off, aprops;
    memcpy(&aproto, arr + 8, 4); memcpy(&st_off, arr + 12, 4); memcpy(&aprops, arr + 16, 4);
    if (aproto != vm->array_proto || aprops != 0u) return 0;
    uint16_t ek = (uint16_t)(ameta >> 16);
    uint32_t out_key[64], out_val[64], out_hash[64], out_cnt = 0u;
    int16_t stab[128];
    for (uint32_t i = 0u; i < 128u; i++) stab[i] = -1;
    if (alen > 0u) {
        if ((ek != 1u && ek != 2u) || st_off == 0u) return 0;
        const uint8_t *st = cage + st_off;
        uint32_t slen; memcpy(&slen, st + 8, 4);
        if (alen > slen) return 0;
        for (uint32_t i = 0u; i < alen; i++) {
            uint32_t psv; memcpy(&psv, st + 16 + (size_t)i * 4u, 4);
            if ((psv & STAG_MASK) != STAG_OBJECT) return 0;
            const uint8_t *pair = cage + (psv & ~7u);
            uint64_t phdr; memcpy(&phdr, pair, 8);
            uint32_t pmeta = (uint32_t)phdr, plen = (uint32_t)(phdr >> 32);
            if ((pmeta & (0xffu | FLAG_ARRAY_HAS_INDEX_PROPS)) != CELL_ARRAY || plen < 2u) return 0;
            uint32_t pproto, pst_off, pprops;
            memcpy(&pproto, pair + 8, 4); memcpy(&pst_off, pair + 12, 4); memcpy(&pprops, pair + 16, 4);
            if (pproto != vm->array_proto || pprops != 0u || pst_off == 0u) return 0;
            uint16_t pek = (uint16_t)(pmeta >> 16);
            if (pek > 2u) return 0;
            const uint8_t *pst = cage + pst_off;
            uint32_t pst_len; memcpy(&pst_len, pst + 8, 4);
            if (pst_len < 2u) return 0;
            uint64_t kv;
            uint32_t ksv, vsv;
            if (pek == 0u) {
                double dk, dv;
                memcpy(&dk, pst + 16, 8); memcpy(&dv, pst + 24, 8);
                kv = (dk == 0.0) ? 0ull : f64_to_u64(dk);
                uint64_t vv = f64_to_u64(dv);
                if (!pack_sv_noalloc(kv, &ksv) || !pack_sv_noalloc(vv, &vsv)) return 0;
            } else {
                uint32_t sv0, sv1;
                memcpy(&sv0, pst + 16, 4); memcpy(&sv1, pst + 20, 4);
                if (sv0 == SV_EMPTY || sv1 == SV_EMPTY) return 0;
                kv = unpack_sv(cage, sv0);
                ksv = sv0;
                vsv = sv1;
                if (kv < FIRST_TAG_BITS && u64_to_f64(kv) == 0.0) {
                    kv = 0ull;
                    ksv = STAG_SMI;
                }
            }
            uint32_t h;
            if (!coll_hash_sv_1b_or_num(vm, cage, ksv, &h)) return 0;
            uint32_t pos = h & 127u;
            int dup = 0;
            uint32_t dup_idx = 0u;
            while (stab[pos] >= 0) {
                uint32_t oi = (uint32_t)stab[pos];
                if (out_hash[oi] == h) {
                    if (kv < FIRST_TAG_BITS) {
                        uint64_t ov = unpack_sv(cage, out_key[oi]);
                        if (ov < FIRST_TAG_BITS) {
                            double d1 = u64_to_f64(kv), d2 = u64_to_f64(ov);
                            if ((d1 != d1 && d2 != d2) || d1 == d2) { dup = 1; dup_idx = oi; break; }
                        }
                    } else {
                        uint64_t ov = unpack_sv(cage, out_key[oi]);
                        if ((ov & PTAG_MASK) == PTAG_STRING) {
                            uint32_t o1 = (uint32_t)kv, o2 = (uint32_t)ov;
                            if (o1 == o2) { dup = 1; dup_idx = oi; break; }
                            const uint8_t *p1, *p2; uint32_t l1, l2, b1, b2, m1, m2;
                            memcpy(&m1, cage + o1, 4); memcpy(&m2, cage + o2, 4);
                            if (str_raw_view(vm, cage, cage + o1, m1, &p1, &l1, &b1)
                                && str_raw_view(vm, cage, cage + o2, m2, &p2, &l2, &b2)
                                && l1 == l2 && (l1 == 0u || memcmp(p1, p2, l1) == 0)) {
                                dup = 1; dup_idx = oi; break;
                            }
                        }
                    }
                }
                pos = (pos + 1u) & 127u;
            }
            if (dup) {
                out_val[dup_idx] = vsv;
            } else {
                stab[pos] = (int16_t)out_cnt;
                out_key[out_cnt] = ksv;
                out_val[out_cnt] = vsv;
                out_hash[out_cnt] = h;
                out_cnt++;
            }
        }
    }
    uint32_t elen = out_cnt * 2u;
    uint32_t ecap = 8u;
    while (ecap < elen) ecap <<= 1;
    uint32_t hcap = 0u;
    if (out_cnt >= 4u) {
        hcap = 8u;
        while (out_cnt * 4u >= hcap * 3u) hcap <<= 1;
    }
    uint32_t ent_sz = (16u + ecap * 4u + 7u) & ~7u;
    uint32_t ht_sz = (hcap > 0u) ? ((16u + hcap * 4u + 7u) & ~7u) : 0u;
    uint32_t tot_sz = ent_sz + ht_sz + 32u;
    if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < tot_sz) return 0;
    uint32_t ent_off = vm->nursery_ptr;
    uint32_t ht_off = (hcap > 0u) ? (ent_off + ent_sz) : 0u;
    uint32_t col_off = ent_off + ent_sz + ht_sz;
    vm->nursery_ptr = col_off + 32u;
    uint8_t *ent = cage + ent_off;
    uint64_t ew0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)ecap << 32);
    uint32_t zero = 0u;
    memcpy(ent, &ew0, 8); memcpy(ent + 8, &elen, 4); memcpy(ent + 12, &zero, 4);
    uint32_t *esl = (uint32_t *)(ent + 16);
    for (uint32_t i = 0u; i < out_cnt; i++) {
        esl[i * 2u] = out_key[i];
        esl[i * 2u + 1u] = out_val[i];
    }
    for (uint32_t i = elen; i < ecap; i++) esl[i] = SV_EMPTY;
    if (hcap > 0u) {
        uint8_t *ht = cage + ht_off;
        uint64_t hw0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)hcap << 32);
        memcpy(ht, &hw0, 8); memcpy(ht + 8, &hcap, 4); memcpy(ht + 12, &out_cnt, 4);
        uint32_t *bk = (uint32_t *)(ht + 16);
        for (uint32_t i = 0u; i < hcap; i++) bk[i] = SV_EMPTY;
        uint32_t mask = hcap - 1u;
        for (uint32_t i = 0u; i < out_cnt; i++) {
            uint32_t p = out_hash[i] & mask;
            while (bk[p] != SV_EMPTY) p = (p + 1u) & mask;
            bk[p] = ((i * 2u) << 3) | STAG_SMI;
        }
    }
    uint8_t *col = cage + col_off;
    uint64_t cw0 = (uint64_t)CELL_MAP | ((uint64_t)out_cnt << 32);
    uint64_t cw1 = (uint64_t)vm->map_proto | ((uint64_t)ent_off << 32);
    uint64_t cw2 = 0ull, cw3 = (uint64_t)ht_off;
    memcpy(col, &cw0, 8); memcpy(col + 8, &cw1, 8);
    memcpy(col + 16, &cw2, 8); memcpy(col + 24, &cw3, 8);
    *out_res = PTAG_OBJECT | (uint64_t)col_off;
    return 1;
}

/* Shared C fast path for TypedArray.prototype.fill(0[, start]) on fixed-length numeric TypedArrays. */
int ibex_try_ta_fill_zero_fast(
    const VmState *vm,
    const uint8_t *cage,
    uint64_t this_v,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_res
) {
    if ((this_v & PTAG_MASK) != PTAG_OBJECT) return 0;
    const uint8_t *ta = cage + (uint32_t)this_v;
    uint64_t hdr; memcpy(&hdr, ta, 8);
    uint32_t meta = (uint32_t)hdr, len = (uint32_t)(hdr >> 32);
    uint16_t tk = (uint16_t)(meta >> 16);
    if ((meta & 0xffu) != CELL_TYPED_ARRAY || (meta & FLAG_TA_AUTO_LEN) != 0u || tk > 8u) return 0;
    uint32_t start = 0u;
    if (argc == 2u) {
        uint64_t sv = args[1];
        if (sv >= FIRST_TAG_BITS) return 0;
        double sd = u64_to_f64(sv);
        if (sd != sd) start = 0u;
        else {
            double t = isfinite(sd) ? trunc(sd) : sd;
            if (t < 0.0) {
                double k = (double)len + t;
                start = (k <= 0.0) ? 0u : (uint32_t)k;
            } else {
                start = (t >= (double)len) ? len : (uint32_t)t;
            }
        }
    }
    uint32_t ab_off; memcpy(&ab_off, ta + 8, 4);
    if (ab_off == 0u) return 0;
    uint32_t abm; memcpy(&abm, cage + ab_off, 4);
    if ((abm & 0xffu) != CELL_ARRAY_BUFFER || (abm & FLAG_AB_RESIZABLE) != 0u) return 0;
    uint8_t *dp; uint32_t avail;
    if (!ept_resolve_typed_array_rw(vm, ta, &dp, &avail)) return 0;
    static const uint8_t bpe_tbl[9] = { 1, 1, 1, 2, 2, 4, 4, 4, 8 };
    uint32_t bpe = (uint32_t)bpe_tbl[tk];
    uint64_t total_bytes = (uint64_t)len * (uint64_t)bpe;
    if (total_bytes > (uint64_t)avail) return 0;
    uint64_t off_bytes = (uint64_t)start * (uint64_t)bpe;
    uint64_t fill_bytes = total_bytes - off_bytes;
    if (vm->fuel_remaining_u64 != UINT64_MAX && fill_bytes > 256u) return 0;
    if (fill_bytes > 0u) memset(dp + off_bytes, 0, (size_t)fill_bytes);
    *out_res = this_v;
    return 1;
}

/* @ref LLP 0007.021#21-op_call_prop1-0x63--op_call_prop2-0x64--c-non-zero-typedarrayfill-ibex-bc-ibex-compile-ibex-vm-ibex-aot-formal — C non-zero byte fill for Uint8Array/Int8Array/Uint8ClampedArray */
int ibex_try_ta_fill_byte_fast(
    const VmState *vm,
    const uint8_t *cage,
    uint64_t this_v,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_res
) {
    if (__builtin_expect((this_v & PTAG_MASK) != PTAG_OBJECT || argc < 1u || argc > 3u
        || args[0] >= FIRST_TAG_BITS, 0)) return 0;
    const uint8_t *ta = cage + (uint32_t)this_v;
    uint64_t hdr; memcpy(&hdr, ta, 8);
    uint32_t meta = (uint32_t)hdr, len = (uint32_t)(hdr >> 32);
    uint16_t tk = (uint16_t)(meta >> 16);
    if ((meta & 0xffu) != CELL_TYPED_ARRAY || (meta & FLAG_TA_AUTO_LEN) != 0u || tk > 2u) return 0;
    uint32_t start = 0u, end = len;
    if (argc >= 2u && args[1] != ETAG_UNDEFINED) {
        if (args[1] >= FIRST_TAG_BITS) return 0;
        double sd = u64_to_f64(args[1]);
        if (sd != sd) start = 0u;
        else {
            double t = isfinite(sd) ? trunc(sd) : sd;
            if (t < 0.0) { double k = (double)len + t; start = (k <= 0.0) ? 0u : (uint32_t)k; }
            else start = (t >= (double)len) ? len : (uint32_t)t;
        }
    }
    if (argc == 3u && args[2] != ETAG_UNDEFINED) {
        if (args[2] >= FIRST_TAG_BITS) return 0;
        double ed = u64_to_f64(args[2]);
        if (ed != ed) end = 0u;
        else {
            double t = isfinite(ed) ? trunc(ed) : ed;
            if (t < 0.0) { double k = (double)len + t; end = (k <= 0.0) ? 0u : (uint32_t)k; }
            else end = (t >= (double)len) ? len : (uint32_t)t;
        }
    }
    uint32_t ab_off; memcpy(&ab_off, ta + 8, 4);
    if (ab_off == 0u) return 0;
    uint32_t abm; memcpy(&abm, cage + ab_off, 4);
    if ((abm & 0xffu) != CELL_ARRAY_BUFFER || (abm & FLAG_AB_RESIZABLE) != 0u) return 0;
    uint8_t *dp; uint32_t avail;
    if (!ept_resolve_typed_array_rw(vm, ta, &dp, &avail)) return 0;
    if (len > avail) return 0;
    if (start < end) {
        if (vm->fuel_remaining_u64 != UINT64_MAX && (end - start) > 256u) return 0;
        double dv = u64_to_f64(args[0]);
        uint8_t bv;
        if (tk == 2u) {
            if (!(dv > 0.0)) bv = 0u;
            else if (dv >= 255.0) bv = 255u;
            else {
                double f = floor(dv), diff = dv - f;
                int iv = (int)f;
                if (diff > 0.5 || (diff == 0.5 && (iv & 1) != 0)) iv += 1;
                bv = (uint8_t)iv;
            }
        } else {
            bv = (uint8_t)js_to_i32(dv);
        }
        memset(dp + start, bv, (size_t)(end - start));
    }
    *out_res = this_v;
    return 1;
}

/* @ref LLP 0007.022#21-pure-c-promiseresolve-boundcallback160--plain-object-awaitpromisethen572-callbacksrs-promisers-promise_es2024rs-dispatch_fast_w16c-dispatch_fast_w18c — pure-C BoundCallback::PromiseResolve(160) */
int ibex_try_bound_promise_resolve_fast(
    VmState *vm,
    uint8_t *cage,
    uint32_t p_off,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_res
) {
    uint8_t *p = cage + p_off;
    uint32_t p_meta; memcpy(&p_meta, p, 4);
    if (__builtin_expect((p_meta & 0xffu) != CELL_PROMISE, 0)) return 0;
    if (__builtin_expect((p_meta >> 16) != 0u, 0)) {
        *out_res = ETAG_UNDEFINED;
        return 2;
    }
    if (__builtin_expect((p_meta & 0x2000u) != 0u, 0)) return 0;
    uint64_t val = (argc >= 1u) ? args[0] : ETAG_UNDEFINED;
    if ((val & PTAG_MASK) == PTAG_OBJECT) {
        uint32_t v_off = (uint32_t)val;
        if (v_off == p_off || !is_cached_non_thenable_obj_c(vm, cage, v_off)) return 0;
    }
    uint32_t res_sv;
    if (!try_pack_sv_fast(vm, cage, val, &res_sv)) return 0;
    uint32_t r_off; memcpy(&r_off, p + 16, 4);
    if (r_off != 0u) {
        const uint8_t *ra = cage + r_off;
        uint32_t rlen; memcpy(&rlen, ra + 8, 4);
        uint32_t n_jobs = rlen / 3u;
        if (vm->c_microtasks_len + n_jobs > vm->c_microtasks_cap) return 0;
        const uint32_t *sl = (const uint32_t *)(ra + 16);
        for (uint32_t i = 0u; i + 3u <= rlen; i += 3u) {
            if (sl[i + 2u] != SV_UNDEFINED) return 0;
        }
        uint32_t new_meta = (p_meta & 0x0000ffffu) | 0x2000u | (1u << 16);
        uint32_t zero = 0u;
        memcpy(p, &new_meta, 4);
        memcpy(p + 12, &res_sv, 4);
        memcpy(p + 16, &zero, 4);
        check_write_barrier(vm, cage, p_off, res_sv);
        uint32_t idx = vm->c_microtasks_len;
        for (uint32_t i = 0u; i + 3u <= rlen; i += 3u) {
            vm->c_microtasks[idx].callback = unpack_sv(cage, sl[i]);
            vm->c_microtasks[idx].arg = val;
            idx++;
        }
        vm->c_microtasks_len = idx;
    } else {
        uint32_t new_meta = (p_meta & 0x0000ffffu) | 0x2000u | (1u << 16);
        memcpy(p, &new_meta, 4);
        memcpy(p + 12, &res_sv, 4);
        check_write_barrier(vm, cage, p_off, res_sv);
    }
    *out_res = ETAG_UNDEFINED;
    return 2;
}

/* @ref LLP 0007.022#23-c-objectrest407-shape-transition-cache--guarded-arrayprototypereduce-inlining-abirs-dispatch_abih-vmrs-realm_templaters-iter_opsrs-dispatch_callincc-dispatch_fast_w18c-array_hof_inliners — C nursery ObjectRest(407) shape-transition fast path */
int ibex_try_object_rest_fast(
    VmState *vm,
    uint8_t *cage,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_res
) {
    if (__builtin_expect(vm->gc_stress != 0u || argc < 2u || argc > 4u
        || (args[0] & PTAG_MASK) != PTAG_OBJECT || (args[1] & PTAG_MASK) != PTAG_STRING, 0)) return 0;
    const uint8_t *src = cage + (uint32_t)args[0];
    uint64_t shdr; memcpy(&shdr, src, 8);
    if (__builtin_expect((uint8_t)shdr != CELL_OBJECT, 0)) return 0;
    uint32_t sh = (uint32_t)(shdr >> 32);
    uint32_t n_excl = argc - 1u;
    uint32_t e0 = (uint32_t)args[1];
    uint32_t idx = ((sh * 2654435761u) ^ (e0 * 40503u) ^ (n_excl * 2246822519u)) & 63u;
    const ObjectRestEntry *re = &vm->rest_cache[idx];
    if (__builtin_expect(re->src_shape != sh || re->excl_cnt != n_excl || re->excl[0] != e0, 0)) return 0;
    if (n_excl >= 2u && ((args[2] & PTAG_MASK) != PTAG_STRING || (uint32_t)args[2] != re->excl[1])) return 0;
    if (n_excl == 3u && ((args[3] & PTAG_MASK) != PTAG_STRING || (uint32_t)args[3] != re->excl[2])) return 0;
    uint32_t out_icap = re->out_icap;
    uint32_t copy_cnt = re->copy_cnt;
    uint32_t src_icap = (uint32_t)shdr >> 16;
    for (uint32_t i = 0u; i < copy_cnt; i++) {
        if (__builtin_expect((uint32_t)re->src_slots[i] >= src_icap, 0)) return 0;
    }
    uint32_t sz = (16u + out_icap * 4u + 7u) & ~7u;
    if (__builtin_expect(vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < sz, 0)) return 0;
    uint32_t off = vm->nursery_ptr;
    vm->nursery_ptr = off + sz;
    uint8_t *dst = cage + off;
    uint64_t w0 = (uint64_t)(CELL_OBJECT | (out_icap << 16)) | ((uint64_t)re->out_shape << 32);
    uint64_t w1 = ((uint64_t)vm->object_proto) << 32;
    memcpy(dst, &w0, 8);
    memcpy(dst + 8, &w1, 8);
    const uint32_t *ssl = (const uint32_t *)(src + 16);
    uint32_t *dsl = (uint32_t *)(dst + 16);
    for (uint32_t i = 0u; i < copy_cnt; i++) {
        dsl[i] = ssl[re->src_slots[i]];
    }
    for (uint32_t i = copy_cnt; i < out_icap; i++) {
        dsl[i] = SV_UNDEFINED;
    }
    *out_res = PTAG_OBJECT | (uint64_t)off;
    return 1;
}

/*
 * Pure-C 64-entry cached fast path for `SetGeneratorProto(503)` (`LLP 0007.023` §2.3).
 *
 * @ref LLP 0007.023#23-pure-c-setgeneratorproto503-64-entry-cache-abirs-dispatch_abih-vmrs-realm_templaters-es2024_opsrs-fast_paths_w18rs-dispatch_callincc-dispatch_fast_w18c — C SetGeneratorProto fast path
 */
int ibex_try_set_generator_proto_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t iter_v,
    uint64_t callee_v,
    uint64_t *out_res
) {
    if (__builtin_expect((iter_v & PTAG_MASK) != PTAG_OBJECT || (callee_v & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
    uint32_t iter_off = (uint32_t)iter_v;
    uint8_t *iter = cage + iter_off;
    uint64_t ihdr; memcpy(&ihdr, iter, 8);
    uint32_t imeta = (uint32_t)ihdr;
    if (__builtin_expect((imeta & (0xffu | FLAG_FROZEN | FLAG_IMMUTABLE_PROTO | FLAG_NON_EXTENSIBLE)) != CELL_OBJECT, 0)) return 0;
    uint32_t iproto; memcpy(&iproto, iter + 12, 4);
    if (__builtin_expect(iproto != vm->object_proto, 0)) return 0;
    uint32_t ish = (uint32_t)(ihdr >> 32);
    const uint8_t *callee = cage + (uint32_t)callee_v;
    uint32_t cmeta; memcpy(&cmeta, callee, 4);
    if (__builtin_expect((cmeta & 0xffu) != CELL_CLOSURE, 0)) return 0;
    uint32_t cprops; memcpy(&cprops, callee + 16, 4);
    if (__builtin_expect(cprops == 0u, 0)) return 0;
    const uint8_t *po = cage + cprops;
    uint64_t phdr; memcpy(&phdr, po, 8);
    uint32_t pmeta = (uint32_t)phdr;
    if (__builtin_expect((pmeta & 0xffu) != CELL_OBJECT, 0)) return 0;
    uint32_t psh = (uint32_t)(phdr >> 32);
    uint32_t idx = ((psh * 2654435761u) ^ (ish * 40503u)) & 63u;
    const GenProtoEntry *ge = &vm->gen_proto_cache[idx];
    if (__builtin_expect(ge->props_shape != psh || ge->old_iter_shape != ish
        || ge->proto_epoch != vm->proto_epoch || ge->proto_slot >= (pmeta >> 16), 0)) return 0;
    uint32_t psv; memcpy(&psv, po + 16 + (size_t)ge->proto_slot * 4u, 4);
    uint32_t want_sv = STAG_OBJECT | ge->target_proto;
    if (__builtin_expect(psv != want_sv || iter_off == ge->target_proto, 0)) return 0;
    memcpy(iter + 4, &ge->new_iter_shape, 4);
    memcpy(iter + 12, &ge->target_proto, 4);
    check_write_barrier(vm, cage, iter_off, want_sv);
    *out_res = iter_v;
    return 1;
}

extern int32_t ibex_dispatch_enter(
    VmState *vm,
    const uint8_t *ip,
    uint64_t *regs,
    uint8_t *cage,
    Pic4 *ics,
    uint32_t budget
);

/*
 * Pure-C dense-array HOF trampoline for Array.prototype.{map(39), filter(40),
 * reduce(41), forEach(42), some(43), every(44), find(45)}.
 * Eliminates per-element Rust FFI + enter_closure_inner crossings while preserving
 * exact GC rooting (via holder CallFrame `hfp = fp + 1`), exception unwinding,
 * mid-loop mutation fallback (via ibex_slow_in / ibex_slow_get_by_val), and AOT calls.
 *
 * Returns: 0 = bail before running any callback, 1 = completed, 2 = threw/OOM/budget.
 */
int ibex_try_array_hof_fast(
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
) {
    if (__builtin_expect(vm->gc_stress != 0u
        || vm->fuel_remaining_u64 != UINT64_MAX
        || argc < 1u
        || vm->array_push_clean_epoch != vm->proto_epoch
        || (arr_v & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;

    int needs_out = (nbid == 39u || nbid == 40u);
    if (needs_out) {
        if (__builtin_expect(vm->array_ctor_slot >= 256u, 0)) return 0;
        const uint8_t *ap_cell = cage + vm->array_proto;
        uint32_t ap_meta; memcpy(&ap_meta, ap_cell, 4);
        uint64_t live_ctor_v;
        if (__builtin_expect(!inline_read_own_slot(cage, ap_cell, ap_meta >> 16, vm->array_ctor_slot, &live_ctor_v)
            || live_ctor_v != (PTAG_OBJECT | (uint64_t)vm->array_ctor), 0)) return 0;
    }

    const uint8_t *a0 = cage + (uint32_t)arr_v;
    uint64_t ahdr; memcpy(&ahdr, a0, 8);
    uint32_t ameta = (uint32_t)ahdr, len = (uint32_t)(ahdr >> 32);
    uint32_t ek = ameta >> 16;
    uint32_t aproto, ast_off, aprops;
    memcpy(&aproto, a0 + 8, 4);
    memcpy(&ast_off, a0 + 12, 4);
    memcpy(&aprops, a0 + 16, 4);
    if (__builtin_expect((ameta & (0xffu | FLAG_ARRAY_HAS_INDEX_PROPS)) != CELL_ARRAY
        || ek > 1u || aprops != 0u || aproto != vm->array_proto || len > 256u, 0)) return 0;

    uint64_t cb_v = args[0];
    if (__builtin_expect((cb_v & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
    const uint8_t *cl = cage + (uint32_t)cb_v;
    uint64_t cw0; memcpy(&cw0, cl, 8);
    if (__builtin_expect((uint8_t)cw0 != CELL_CLOSURE, 0)) return 0;
    uint32_t cl_mod; memcpy(&cl_mod, cl + 20, 4);
    uint32_t cfid = (uint32_t)(cw0 >> 32);
    if (__builtin_expect(cl_mod != vm->cur_module_id || cfid >= vm->num_funcs, 0)) return 0;
    FuncExecMeta *cfm = &vm->funcs[cfid];
    if (__builtin_expect(cfm->code == NULL
        || (cfm->flags & FUNC_FLAG_CLASS_CTOR) != 0u
        || (cfm->aot_fn != NULL && vm->aot_depth >= IBEX_AOT_MAX_DEPTH), 0)) return 0;

    /* Empty-array zero-callback fast paths (after validating callable!). */
    if (len == 0u) {
        if (nbid == 41u) {
            if (argc < 2u) return 0; /* throws TypeError in Rust */
            *out_res = args[1];
            return 1;
        }
        if (nbid == 42u || nbid == 45u) { *out_res = ETAG_UNDEFINED; return 1; }
        if (nbid == 43u) { *out_res = ETAG_FALSE; return 1; }
        if (nbid == 44u) { *out_res = ETAG_TRUE; return 1; }
        /* map / filter -> empty array */
        if (vm->nursery_ptr + 56u > vm->nursery_end) return 0;
        uint32_t sva_off = vm->nursery_ptr, off = sva_off + 32u;
        vm->nursery_ptr = off + 24u;
        uint8_t *sva = cage + sva_off, *ar = cage + off;
        uint64_t sw0 = (uint64_t)CELL_SV_ARRAY | (4ull << 32), sw1 = 0ull;
        uint64_t se = (uint64_t)SV_EMPTY | ((uint64_t)SV_EMPTY << 32);
        memcpy(sva, &sw0, 8); memcpy(sva + 8, &sw1, 8); memcpy(sva + 16, &se, 8); memcpy(sva + 24, &se, 8);
        uint64_t w0 = (uint64_t)(CELL_ARRAY | (1u << 16));
        uint64_t w1 = (uint64_t)vm->array_proto | ((uint64_t)sva_off << 32);
        uint64_t w2 = (uint64_t)vm->empty_shape_id << 32;
        memcpy(ar, &w0, 8); memcpy(ar + 8, &w1, 8); memcpy(ar + 16, &w2, 8);
        *out_res = PTAG_OBJECT | (uint64_t)off;
        return 1;
    }

    uint32_t start_i = 0u;
    uint64_t init_out_acc = ETAG_UNDEFINED;
    if (nbid == 41u) {
        if (argc >= 2u) {
            init_out_acc = args[1];
        } else {
            /* Extract dense element 0 as initial accumulator; bail if hole/missing. */
            if (ast_off == 0u) return 0;
            uint32_t st_len; memcpy(&st_len, cage + ast_off + 8, 4);
            if (st_len == 0u) return 0;
            if (ek == 0u) {
                uint64_t u; memcpy(&u, cage + ast_off + 16, 8);
                init_out_acc = u;
            } else {
                uint32_t sv; memcpy(&sv, cage + ast_off + 16, 4);
                if (sv == SV_EMPTY) return 0;
                init_out_acc = unpack_sv(cage, sv);
            }
            start_i = 1u;
            if (len == 1u) { *out_res = init_out_acc; return 1; }
        }
    }

    uint32_t cb_argc = (nbid == 41u) ? 4u : 3u;
    uint32_t cb_nregs = cfm->num_regs > cb_argc ? cfm->num_regs : cb_argc;
    if (__builtin_expect(fp + 2 >= vm->frames_end
        || (size_t)(vm->reg_stack_end - (fp->regs + fp->num_regs)) < 5u + (size_t)cb_nregs, 0)) return 0;

    if (needs_out) {
        uint32_t cap = len < 4u ? 4u : len;
        uint32_t sva_sz = (16u + cap * 4u + 7u) & ~7u;
        if (__builtin_expect(vm->nursery_ptr + sva_sz + 24u > vm->nursery_end, 0)) return 0;
        uint32_t sva_off = vm->nursery_ptr, arr_off = sva_off + sva_sz;
        vm->nursery_ptr = arr_off + 24u;
        uint8_t *sva = cage + sva_off, *ar = cage + arr_off;
        uint32_t init_len = (nbid == 39u) ? len : 0u;
        uint32_t out_ek = (nbid == 39u) ? 2u : 1u; /* map starts HoleyValues, filter starts PackedValues */
        uint64_t sw0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)cap << 32), sw1 = (uint64_t)init_len;
        memcpy(sva, &sw0, 8); memcpy(sva + 8, &sw1, 8);
        uint32_t emp = SV_EMPTY;
        for (uint32_t _k = 0; _k < cap; _k++) memcpy(sva + 16 + (size_t)_k * 4u, &emp, 4);
        uint64_t aw0 = (uint64_t)(CELL_ARRAY | (out_ek << 16)) | ((uint64_t)init_len << 32);
        uint64_t aw1 = (uint64_t)vm->array_proto | ((uint64_t)sva_off << 32);
        uint64_t aw2 = (uint64_t)vm->empty_shape_id << 32;
        memcpy(ar, &aw0, 8); memcpy(ar + 8, &aw1, 8); memcpy(ar + 16, &aw2, 8);
        init_out_acc = PTAG_OBJECT | (uint64_t)arr_off;
    }

    uint64_t this_arg = (nbid == 41u) ? ETAG_UNDEFINED : ((argc >= 2u) ? args[1] : ETAG_UNDEFINED);
    uint64_t *hregs = fp->regs + fp->num_regs;
    hregs[0] = arr_v;
    hregs[1] = cb_v;
    hregs[2] = this_arg;
    hregs[3] = init_out_acc;
    hregs[4] = ETAG_UNDEFINED;

    CallFrame *hfp = fp + 1;
    hfp->saved_ip = NULL;
    hfp->saved_regs = NULL;
    hfp->saved_ics = NULL;
    hfp->regs = hregs;
    hfp->closure = fp->closure;
    hfp->this_val = fp->this_val;
    hfp->fn_id = fp->fn_id;
    hfp->num_regs = 5u;
    hfp->dst_reg = 0u;
    hfp->call_len = 0u;
    hfp->argc = 0u;
    hfp->mod_id = fp->mod_id;

    CallFrame *cb_fp = hfp + 1;
    uint64_t *cb_regs = hregs + 5;
    CallFrame *prev_entry_fp = vm->entry_fp;
    const uint8_t *prev_cur_ip = vm->cur_ip;
    uint32_t budget = *io_budget;
    uint32_t out_len = 0u;
    int out_all_filled = 1;
    uint64_t final_res = ETAG_UNDEFINED;
    int have_early = 0;

    for (uint32_t i = start_i; i < len; i++) {
        uint64_t cur_arr = hregs[0];
        const uint8_t *ao = cage + (uint32_t)cur_arr;
        uint64_t chdr; memcpy(&chdr, ao, 8);
        uint32_t cmeta = (uint32_t)chdr, clen = (uint32_t)(chdr >> 32), cek = cmeta >> 16;
        uint32_t cproto, cst_off, cprops;
        memcpy(&cproto, ao + 8, 4); memcpy(&cst_off, ao + 12, 4); memcpy(&cprops, ao + 16, 4);
        int got_fast = 0;
        uint64_t elem = ETAG_UNDEFINED;
        if (__builtin_expect((cmeta & (0xffu | FLAG_ARRAY_HAS_INDEX_PROPS)) == CELL_ARRAY
            && cek <= 1u && cprops == 0u && cproto == vm->array_proto && cst_off != 0u && i < clen, 1)) {
            uint32_t st_len; memcpy(&st_len, cage + cst_off + 8, 4);
            if (__builtin_expect(i < st_len, 1)) {
                if (cek == 0u) {
                    memcpy(&elem, cage + cst_off + 16 + (size_t)i * 8u, 8);
                    got_fast = 1;
                } else {
                    uint32_t sv; memcpy(&sv, cage + cst_off + 16 + (size_t)i * 4u, 4);
                    if (__builtin_expect(sv != SV_EMPTY, 1)) {
                        elem = unpack_sv(cage, sv);
                        got_fast = 1;
                    }
                }
            }
        }
        if (__builtin_expect(!got_fast, 0)) {
            uint64_t idx_v = f64_to_u64((double)i);
            if (nbid == 45u) {
                vm->fp = hfp; vm->cur_ip = ret_ip; vm->fuel_budget_left = budget;
                elem = ibex_slow_get_by_val(vm, hregs[0], idx_v);
                budget = vm->fuel_budget_left;
                if (__builtin_expect(vm->status != DISPATCH_OK, 0)) goto L_hof_err;
            } else {
                vm->fp = hfp; vm->cur_ip = ret_ip; vm->fuel_budget_left = budget;
                uint32_t has = ibex_slow_in(vm, idx_v, hregs[0]);
                budget = vm->fuel_budget_left;
                if (__builtin_expect(vm->status != DISPATCH_OK, 0)) goto L_hof_err;
                if (!has) {
                    out_all_filled = 0;
                    continue;
                }
                vm->fp = hfp; vm->cur_ip = ret_ip; vm->fuel_budget_left = budget;
                elem = ibex_slow_get_by_val(vm, hregs[0], idx_v);
                budget = vm->fuel_budget_left;
                if (__builtin_expect(vm->status != DISPATCH_OK, 0)) goto L_hof_err;
            }
        }
        hregs[4] = elem;

        if (nbid == 41u) {
            cb_regs[0] = hregs[3];
            cb_regs[1] = elem;
            cb_regs[2] = f64_to_u64((double)i);
            cb_regs[3] = hregs[0];
        } else {
            cb_regs[0] = elem;
            cb_regs[1] = f64_to_u64((double)i);
            cb_regs[2] = hregs[0];
        }
        if (cb_nregs > cb_argc) fill_undef_regs(cb_regs, cb_argc, cb_nregs);

        cb_fp->saved_ip = NULL;
        cb_fp->saved_regs = NULL;
        cb_fp->saved_ics = NULL;
        cb_fp->regs = cb_regs;
        cb_fp->closure = hregs[1];
        cb_fp->this_val = hregs[2];
        cb_fp->fn_id = cfid;
        cb_fp->num_regs = (uint16_t)cb_nregs;
        cb_fp->dst_reg = 0u;
        cb_fp->call_len = 0u;
        cb_fp->argc = cb_argc;
        cb_fp->mod_id = vm->cur_module_id;

        vm->fp = cb_fp;
        vm->entry_fp = cb_fp;
        vm->cur_ip = cfm->code;
        vm->status = DISPATCH_OK;
        uint64_t cb_res = ETAG_UNDEFINED;
        int32_t st;
        if (cfm->aot_fn != NULL) {
            vm->aot_depth++;
            vm->fuel_budget_left = budget;
            st = cfm->aot_fn(vm, cb_fp, &cb_res);
            vm->aot_depth--;
            budget = vm->fuel_budget_left;
        } else {
            st = ibex_dispatch_enter(vm, cfm->code, cb_regs, cage, cfm->ics, budget);
            cb_res = vm->return_val;
            budget = vm->fuel_budget_left;
        }
        if (__builtin_expect(st != DISPATCH_OK, 0)) {
            vm->status = st;
            goto L_hof_err;
        }

        if (nbid == 41u) {
            hregs[3] = cb_res;
        } else if (nbid == 39u) {
            uint32_t sv;
            if (__builtin_expect(!try_pack_sv_fast(vm, cage, cb_res, &sv), 0)) {
                vm->fp = hfp; vm->cur_ip = ret_ip; vm->fuel_budget_left = budget;
                sv = ibex_slow_box_double(vm, u64_to_f64(cb_res));
                budget = vm->fuel_budget_left;
                if (__builtin_expect(vm->status != DISPATCH_OK, 0)) goto L_hof_err;
            }
            uint32_t out_off = (uint32_t)hregs[3], ost_off;
            memcpy(&ost_off, cage + out_off + 12, 4);
            memcpy(cage + ost_off + 16 + (size_t)i * 4u, &sv, 4);
            check_write_barrier(vm, cage, ost_off, sv);
        } else if (nbid == 40u) {
            if (inline_truthy(vm, cage, cb_res)) {
                uint64_t ev = hregs[4];
                uint32_t sv;
                if (__builtin_expect(!try_pack_sv_fast(vm, cage, ev, &sv), 0)) {
                    vm->fp = hfp; vm->cur_ip = ret_ip; vm->fuel_budget_left = budget;
                    sv = ibex_slow_box_double(vm, u64_to_f64(ev));
                    budget = vm->fuel_budget_left;
                    if (__builtin_expect(vm->status != DISPATCH_OK, 0)) goto L_hof_err;
                }
                uint32_t out_off = (uint32_t)hregs[3], ost_off;
                memcpy(&ost_off, cage + out_off + 12, 4);
                memcpy(cage + ost_off + 16 + (size_t)out_len * 4u, &sv, 4);
                out_len++;
                memcpy(cage + ost_off + 8, &out_len, 4);
                memcpy(cage + out_off + 4, &out_len, 4);
                check_write_barrier(vm, cage, ost_off, sv);
            }
        } else if (nbid == 43u) {
            if (inline_truthy(vm, cage, cb_res)) { final_res = ETAG_TRUE; have_early = 1; break; }
        } else if (nbid == 44u) {
            if (!inline_truthy(vm, cage, cb_res)) { final_res = ETAG_FALSE; have_early = 1; break; }
        } else if (nbid == 45u) {
            if (inline_truthy(vm, cage, cb_res)) { final_res = hregs[4]; have_early = 1; break; }
        }
    }

    if (nbid == 39u && out_all_filled) {
        uint32_t out_off = (uint32_t)hregs[3], om;
        memcpy(&om, cage + out_off, 4);
        om = (om & 0x0000ffffu) | (1u << 16);
        memcpy(cage + out_off, &om, 4);
    }

    vm->entry_fp = prev_entry_fp;
    vm->fp = fp;
    vm->cur_ip = prev_cur_ip;
    *io_budget = budget;
    if (have_early) {
        *out_res = final_res;
    } else if (nbid == 39u || nbid == 40u || nbid == 41u) {
        *out_res = hregs[3];
    } else if (nbid == 43u) {
        *out_res = ETAG_FALSE;
    } else if (nbid == 44u) {
        *out_res = ETAG_TRUE;
    } else {
        *out_res = ETAG_UNDEFINED;
    }
    return 1;

L_hof_err:
    vm->entry_fp = prev_entry_fp;
    vm->fp = fp;
    vm->cur_ip = prev_cur_ip;
    *io_budget = budget;
    return 2;
}
