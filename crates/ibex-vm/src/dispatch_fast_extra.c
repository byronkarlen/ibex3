/*
 * Additional out-of-line zero-GC-safepoint C fast paths (LLP 0007.016 Wave 14):
 * - Epoch-stamped PTAG_OBJECT Map/Set/WeakMap get/has/set/delete
 * - Object.assign (bid 14)
 * - Array.prototype.slice (bid 35) & Array.prototype.shift (bid 49)
 * - Reflect.get (bid 250)
 *
 * Compiled alongside dispatch.c, dispatch_native.c, and dispatch_coll.c.
 */

#include "dispatch_abi.h"
#include "dispatch_fast_inline.h"

#define COLL_BUCKET_TOMB (((uint32_t)(-1) << 3) | 4u)

static inline uint32_t mix32_coll(uint32_t x) {
    x ^= x >> 16;
    x *= 0x7feb352du;
    x ^= x >> 15;
    x *= 0x846ca68bu;
    x ^= x >> 16;
    return x;
}

/* @ref LLP 0007.016#22-epoch-stamped-object-key-hashing-for-mapsetweakmap-collection_hashrs-collectionsrs-dispatch_fast_extrac-jsonrs — PTAG_OBJECT Map/Set/WeakMap C fast paths */
int ibex_try_call_coll_obj_fast(
    VmState *vm,
    uint8_t *cage,
    uint32_t bid,
    uint64_t slow_this,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if (__builtin_expect((slow_this & PTAG_MASK) != PTAG_OBJECT || slow_argc < 1u, 0)) return 0;
    uint32_t col_off = (uint32_t)slow_this;
    uint8_t *col = cage + col_off;
    uint64_t chdr; memcpy(&chdr, col, 8);
    uint32_t cmeta = (uint32_t)chdr, clive = (uint32_t)(chdr >> 32);
    uint32_t ck = cmeta & 0xffu;

    /* WeakMap.get(231) / WeakMap.has(233) on non-object, non-symbol key */
    if ((bid == 231u || bid == 233u) && ck == CELL_WEAKMAP) {
        if ((slow_args[0] & PTAG_MASK) != PTAG_OBJECT && (slow_args[0] & ETAG_MASK) != ETAG_SYMBOL) {
            *out_res = (bid == 231u) ? ETAG_UNDEFINED : ETAG_FALSE;
            return 1;
        }
    }
    if (__builtin_expect((slow_args[0] & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
    uint32_t kptr = (uint32_t)slow_args[0];
    uint32_t ksv = kptr; /* SmallValue for PTAG_OBJECT is ptr.raw() (low 3 bits == 0) */

    if (bid == 211u || bid == 213u || bid == 222u || bid == 231u || bid == 233u) {
        /* Map.get(211)/has(213), Set.has(222), WeakMap.get(231)/has(233) */
        uint32_t exp_kind = (bid == 222u) ? CELL_SET : ((bid >= 231u) ? CELL_WEAKMAP : CELL_MAP);
        if (__builtin_expect(ck != exp_kind || (cmeta >> 16) != 0u, 0)) return 0;
        int is_get = (bid == 211u || bid == 231u);
        if (clive == 0u) {
            *out_res = is_get ? ETAG_UNDEFINED : ETAG_FALSE;
            return 1;
        }
        uint32_t ent_off, ht_off, cpad;
        memcpy(&ent_off, col + 12, 4);
        memcpy(&ht_off, col + 24, 4);
        memcpy(&cpad, col + 28, 4);
        if (__builtin_expect(ent_off == 0u, 0)) return 0;
        if (cpad != 0u && cpad != vm->proto_epoch) return 0;
        const uint8_t *ent = cage + ent_off;
        uint32_t ecap, elen; memcpy(&ecap, ent + 4, 4); memcpy(&elen, ent + 8, 4);
        if (__builtin_expect(elen > ecap, 0)) return 0;
        const uint32_t *eslots = (const uint32_t *)(ent + 16);
        uint32_t stride = (bid == 222u) ? 1u : 2u;
        if (ht_off != 0u) {
            uint32_t kh = mix32_coll(kptr >> 3);
            const uint8_t *ht = cage + ht_off;
            uint32_t ht_cap, hcap; memcpy(&ht_cap, ht + 4, 4); memcpy(&hcap, ht + 8, 4);
            if (__builtin_expect(hcap > 0u && (hcap & (hcap - 1u)) == 0u && hcap <= ht_cap, 1)) {
                const uint32_t *buckets = (const uint32_t *)(ht + 16);
                uint32_t mask = hcap - 1u, pos = kh & mask;
                for (uint32_t p = 0u; p < hcap; p++) {
                    uint32_t b = buckets[pos];
                    if (b == SV_EMPTY) {
                        *out_res = is_get ? ETAG_UNDEFINED : ETAG_FALSE;
                        return 1;
                    }
                    if (b != COLL_BUCKET_TOMB) {
                        uint32_t eidx = (uint32_t)((int32_t)b >> 3);
                        if (__builtin_expect(eidx + stride <= elen, 1) && eslots[eidx] == ksv) {
                            *out_res = is_get ? unpack_sv(cage, eslots[eidx + 1u]) : ETAG_TRUE;
                            return 1;
                        }
                    }
                    pos = (pos + 1u) & mask;
                }
                *out_res = is_get ? ETAG_UNDEFINED : ETAG_FALSE;
                return 1;
            }
        } else if (elen <= 32u) {
            for (uint32_t i = 0u; i + stride <= elen; i += stride) {
                if (eslots[i] == ksv) {
                    *out_res = is_get ? unpack_sv(cage, eslots[i + 1u]) : ETAG_TRUE;
                    return 1;
                }
            }
            *out_res = is_get ? ETAG_UNDEFINED : ETAG_FALSE;
            return 1;
        }
        return 0;
    }

    if (bid == 212u || bid == 221u || bid == 232u) {
        /* Map.set(212) / Set.add(221) / WeakMap.set(232) */
        uint32_t is_map = (bid == 212u || bid == 232u);
        uint32_t is_weak = (bid == 232u);
        uint32_t exp_kind = is_weak ? CELL_WEAKMAP : (is_map ? CELL_MAP : CELL_SET);
        if (__builtin_expect(ck != exp_kind || (cmeta >> 16) != 0u, 0)) return 0;
        uint32_t val_sv = SV_UNDEFINED;
        if (is_map && !pack_sv_noalloc(slow_argc >= 2u ? slow_args[1] : ETAG_UNDEFINED, &val_sv)) return 0;
        uint32_t ent_off, ht_off, cpad;
        memcpy(&ent_off, col + 12, 4);
        memcpy(&ht_off, col + 24, 4);
        memcpy(&cpad, col + 28, 4);
        if (ent_off == 0u || (cpad != 0u && cpad != vm->proto_epoch)) return 0;
        uint8_t *ent = cage + ent_off;
        uint32_t ecap, elen; memcpy(&ecap, ent + 4, 4); memcpy(&elen, ent + 8, 4);
        if (__builtin_expect(elen > ecap, 0)) return 0;
        uint32_t *eslots = (uint32_t *)(ent + 16);
        uint32_t stride = is_map ? 2u : 1u;
        if (ht_off != 0u) {
            uint32_t kh = mix32_coll(kptr >> 3);
            uint8_t *ht = cage + ht_off;
            uint32_t ht_cap, hcap, hused;
            memcpy(&ht_cap, ht + 4, 4); memcpy(&hcap, ht + 8, 4); memcpy(&hused, ht + 12, 4);
            if (__builtin_expect(hcap > 0u && (hcap & (hcap - 1u)) == 0u && hcap <= ht_cap, 1)) {
                uint32_t *buckets = (uint32_t *)(ht + 16);
                uint32_t mask = hcap - 1u, pos = kh & mask;
                uint32_t ins_pos = hcap;
                int ins_is_empty = 0;
                for (uint32_t p = 0u; p < hcap; p++) {
                    uint32_t b = buckets[pos];
                    if (b == SV_EMPTY) {
                        if (ins_pos == hcap) { ins_pos = pos; ins_is_empty = 1; }
                        break;
                    }
                    if (b == COLL_BUCKET_TOMB) {
                        if (ins_pos == hcap) { ins_pos = pos; ins_is_empty = 0; }
                    } else {
                        uint32_t eidx = (uint32_t)((int32_t)b >> 3);
                        if (__builtin_expect(eidx + stride <= elen, 1) && eslots[eidx] == ksv) {
                            if (is_map) {
                                eslots[eidx + 1u] = val_sv;
                                check_write_barrier(vm, cage, ent_off, val_sv);
                                if (is_weak) check_write_barrier(vm, cage, col_off, val_sv);
                            }
                            *out_res = slow_this;
                            return 1;
                        }
                    }
                    pos = (pos + 1u) & mask;
                }
                if (ins_pos < hcap && elen + stride <= ecap && (hused + 1u) * 4u < hcap * 3u) {
                    eslots[elen] = ksv;
                    if (is_map) eslots[elen + 1u] = val_sv;
                    uint32_t new_len = elen + stride;
                    uint32_t new_live = clive + 1u;
                    memcpy(ent + 8, &new_len, 4);
                    memcpy(col + 4, &new_live, 4);
                    buckets[ins_pos] = (elen << 3) | 4u;
                    if (ins_is_empty) { uint32_t nu = hused + 1u; memcpy(ht + 12, &nu, 4); }
                    uint32_t ep = vm->proto_epoch;
                    memcpy(col + 28, &ep, 4);
                    check_write_barrier(vm, cage, ent_off, ksv);
                    if (is_map) check_write_barrier(vm, cage, ent_off, val_sv);
                    if (is_weak) {
                        check_write_barrier(vm, cage, col_off, ksv);
                        check_write_barrier(vm, cage, col_off, val_sv);
                    }
                    *out_res = slow_this;
                    return 1;
                }
            }
        } else if (elen <= 32u) {
            for (uint32_t i = 0u; i + stride <= elen; i += stride) {
                if (eslots[i] == ksv) {
                    if (is_map) {
                        eslots[i + 1u] = val_sv;
                        check_write_barrier(vm, cage, ent_off, val_sv);
                        if (is_weak) check_write_barrier(vm, cage, col_off, val_sv);
                    }
                    *out_res = slow_this;
                    return 1;
                }
            }
            if (clive + 1u < 4u && elen + stride <= ecap) {
                eslots[elen] = ksv;
                if (is_map) eslots[elen + 1u] = val_sv;
                uint32_t new_len = elen + stride;
                uint32_t new_live = clive + 1u;
                memcpy(ent + 8, &new_len, 4);
                memcpy(col + 4, &new_live, 4);
                check_write_barrier(vm, cage, ent_off, ksv);
                if (is_map) check_write_barrier(vm, cage, ent_off, val_sv);
                if (is_weak) {
                    check_write_barrier(vm, cage, col_off, ksv);
                    check_write_barrier(vm, cage, col_off, val_sv);
                }
                *out_res = slow_this;
                return 1;
            }
        }
        return 0;
    }

    if (bid == 214u || bid == 223u) {
        /* Map.delete(214) / Set.delete(223) */
        uint32_t is_map = (bid == 214u);
        uint32_t exp_kind = is_map ? CELL_MAP : CELL_SET;
        if (__builtin_expect(ck != exp_kind || (cmeta >> 16) != 0u, 0)) return 0;
        if (clive == 0u) { *out_res = ETAG_FALSE; return 1; }
        uint32_t ent_off, ht_off, cpad;
        memcpy(&ent_off, col + 12, 4);
        memcpy(&ht_off, col + 24, 4);
        memcpy(&cpad, col + 28, 4);
        if (ent_off == 0u || (cpad != 0u && cpad != vm->proto_epoch)) return 0;
        uint8_t *ent = cage + ent_off;
        uint32_t ecap, elen; memcpy(&ecap, ent + 4, 4); memcpy(&elen, ent + 8, 4);
        if (__builtin_expect(elen > ecap, 0)) return 0;
        uint32_t *eslots = (uint32_t *)(ent + 16);
        uint32_t stride = is_map ? 2u : 1u;
        if (ht_off != 0u) {
            uint32_t kh = mix32_coll(kptr >> 3);
            uint8_t *ht = cage + ht_off;
            uint32_t ht_cap, hcap; memcpy(&ht_cap, ht + 4, 4); memcpy(&hcap, ht + 8, 4);
            if (__builtin_expect(hcap > 0u && (hcap & (hcap - 1u)) == 0u && hcap <= ht_cap, 1)) {
                uint32_t *buckets = (uint32_t *)(ht + 16);
                uint32_t mask = hcap - 1u, pos = kh & mask;
                for (uint32_t p = 0u; p < hcap; p++) {
                    uint32_t b = buckets[pos];
                    if (b == SV_EMPTY) { *out_res = ETAG_FALSE; return 1; }
                    if (b != COLL_BUCKET_TOMB) {
                        uint32_t eidx = (uint32_t)((int32_t)b >> 3);
                        if (__builtin_expect(eidx + stride <= elen, 1) && eslots[eidx] == ksv) {
                            buckets[pos] = COLL_BUCKET_TOMB;
                            eslots[eidx] = SV_EMPTY;
                            if (is_map) eslots[eidx + 1u] = SV_EMPTY;
                            uint32_t nlive = clive - 1u; memcpy(col + 4, &nlive, 4);
                            *out_res = ETAG_TRUE;
                            return 1;
                        }
                    }
                    pos = (pos + 1u) & mask;
                }
                *out_res = ETAG_FALSE;
                return 1;
            }
        } else if (elen <= 32u) {
            for (uint32_t i = 0u; i + stride <= elen; i += stride) {
                if (eslots[i] == ksv) {
                    eslots[i] = SV_EMPTY;
                    if (is_map) eslots[i + 1u] = SV_EMPTY;
                    uint32_t nlive = clive - 1u; memcpy(col + 4, &nlive, 4);
                    *out_res = ETAG_TRUE;
                    return 1;
                }
            }
            *out_res = ETAG_FALSE;
            return 1;
        }
    }
    return 0;
}

static inline uint32_t clamp_slice_rel(double d, uint32_t len) {
    if (d != d || d == 0.0) return 0u;
    if (d < 0.0) {
        double t = trunc(d);
        double s = (double)len + t;
        return (s <= 0.0) ? 0u : (uint32_t)s;
    }
    double t = trunc(d);
    return (t >= (double)len) ? len : (uint32_t)t;
}

/* @ref LLP 0007.016#23-c-fast-path-for-objectassign-abirs-dispatch_abih-dispatch_fast_extrac-object_fastrs-vmrs-realm_templaters — C Object.assign fast path */
static int ibex_try_object_assign_fast(
    VmState *vm,
    uint8_t *cage,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if (__builtin_expect(slow_argc != 2u
                         || (slow_args[0] & PTAG_MASK) != PTAG_OBJECT
                         || (slow_args[1] & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
    uint32_t dst_off = (uint32_t)slow_args[0], src_off = (uint32_t)slow_args[1];
    uint8_t *dst = cage + dst_off, *src = cage + src_off;
    uint64_t dhdr, shdr; memcpy(&dhdr, dst, 8); memcpy(&shdr, src, 8);
    uint32_t dmeta = (uint32_t)dhdr, smeta = (uint32_t)shdr;
    if (__builtin_expect((dmeta & (0xffu | FLAG_FROZEN)) != CELL_OBJECT
                         || (smeta & 0xffu) != CELL_OBJECT, 0)) return 0;
    uint32_t ssh = (uint32_t)(shdr >> 32);
    if (__builtin_expect(ssh == vm->empty_shape_id, 0)) {
        *out_res = slow_args[0];
        return 1;
    }
    uint32_t dov, dproto, sov;
    memcpy(&dov, dst + 8, 4); memcpy(&dproto, dst + 12, 4); memcpy(&sov, src + 8, 4);
    if (__builtin_expect(dov != 0u || sov != 0u
                         || (dproto != vm->object_proto && dproto != 0u), 0)) return 0;
    uint32_t dsh = (uint32_t)(dhdr >> 32);
    const ObjectAssignEntry *ae = &vm->assign_cache[((dsh * 2654435761u) ^ (ssh * 40503u)) & 63u];
    if (__builtin_expect(ae->dst_shape != dsh || ae->src_shape != ssh
                         || (ae->epoch_count >> 8) != (vm->proto_epoch & 0x00ffffffu), 0)) return 0;
    uint32_t cnt = ae->epoch_count & 0xffu;
    uint32_t dicap = dmeta >> 16, sicap = smeta >> 16;
    if (__builtin_expect(cnt == 0u || cnt > 8u || cnt > sicap, 0)) return 0;
    if (__builtin_expect(dst_off == src_off, 0)) {
        *out_res = slow_args[0];
        return 1;
    }
    for (uint32_t i = 0u; i < cnt; i++) {
        if (__builtin_expect(ae->dst_slots[i] >= dicap, 0)) return 0;
    }
    const uint32_t *ss = (const uint32_t *)(src + 16);
    uint32_t *ds = (uint32_t *)(dst + 16);
    int need_wb = (dst_off < vm->nursery_start);
    for (uint32_t i = 0u; i < cnt; i++) {
        uint32_t sv = ss[i];
        ds[ae->dst_slots[i]] = sv;
        if (need_wb) check_write_barrier(vm, cage, dst_off, sv);
    }
    uint32_t osh = ae->out_shape;
    memcpy(dst + 4, &osh, 4);
    *out_res = slow_args[0];
    return 1;
}

/* @ref LLP 0007.016#24-c--dense-rust-fast-paths-for-arrayprototypeslice--arrayprototypeshift-dispatch_fast_extrac-array_genericrs-pic_cachers-intrinsicsrs — C Array.prototype.shift fast path */
static int ibex_try_array_shift_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t slow_this,
    uint64_t *out_res
) {
    if (__builtin_expect((slow_this & PTAG_MASK) != PTAG_OBJECT
                         || vm->array_push_clean_epoch != vm->proto_epoch, 0)) return 0;
    uint8_t *arr = cage + (uint32_t)slow_this;
    uint64_t ahdr; memcpy(&ahdr, arr, 8);
    uint32_t ameta = (uint32_t)ahdr, alen = (uint32_t)(ahdr >> 32);
    if (__builtin_expect((ameta & (0xffu | FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) != CELL_ARRAY, 0)) return 0;
    uint32_t aproto, st_off, aprops;
    memcpy(&aproto, arr + 8, 4); memcpy(&st_off, arr + 12, 4); memcpy(&aprops, arr + 16, 4);
    if (__builtin_expect(aprops != 0u || aproto != vm->array_proto, 0)) return 0;
    if (alen == 0u) { *out_res = ETAG_UNDEFINED; return 1; }
    if (alen > 64u || st_off == 0u) return 0;
    uint32_t ek = ameta >> 16;
    uint8_t *st = cage + st_off;
    uint32_t st_len; memcpy(&st_len, st + 8, 4);
    if (__builtin_expect(st_len < alen, 0)) return 0;
    if (ek == 0u) {
        double *ds = (double *)(st + 16);
        double first = ds[0];
        if (alen > 1u) memmove(ds, ds + 1, (size_t)(alen - 1u) * 8u);
        uint32_t nlen = alen - 1u;
        memcpy(st + 8, &nlen, 4); memcpy(arr + 4, &nlen, 4);
        *out_res = f64_to_u64(first);
        return 1;
    }
    if (ek == 1u || ek == 2u) {
        uint32_t *ss = (uint32_t *)(st + 16);
        if (ek == 2u) {
            for (uint32_t i = 0u; i < alen; i++) {
                if (ss[i] == SV_EMPTY) return 0;
            }
        }
        uint32_t first_sv = ss[0];
        if (alen > 1u) memmove(ss, ss + 1, (size_t)(alen - 1u) * 4u);
        ss[alen - 1u] = SV_EMPTY;
        uint32_t nlen = alen - 1u;
        memcpy(st + 8, &nlen, 4); memcpy(arr + 4, &nlen, 4);
        *out_res = unpack_sv(cage, first_sv);
        return 1;
    }
    return 0;
}

/* @ref LLP 0007.016#24-c--dense-rust-fast-paths-for-arrayprototypeslice--arrayprototypeshift-dispatch_fast_extrac-array_genericrs-pic_cachers-intrinsicsrs — C Array.prototype.slice fast path */
static int ibex_try_array_slice_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t slow_this,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if (__builtin_expect(vm->gc_stress
                         || (slow_this & PTAG_MASK) != PTAG_OBJECT
                         || slow_argc > 2u
                         || vm->array_push_clean_epoch != vm->proto_epoch
                         || vm->array_ctor_slot >= 256u, 0)) return 0;
    const uint8_t *ap_cell = cage + vm->array_proto;
    uint32_t ap_meta; memcpy(&ap_meta, ap_cell, 4);
    uint64_t live_ctor_v;
    if (__builtin_expect(!inline_read_own_slot(cage, ap_cell, ap_meta >> 16, vm->array_ctor_slot, &live_ctor_v)
                         || live_ctor_v != (PTAG_OBJECT | (uint64_t)vm->array_ctor), 0)) return 0;
    const uint8_t *arr = cage + (uint32_t)slow_this;
    uint64_t ahdr; memcpy(&ahdr, arr, 8);
    uint32_t ameta = (uint32_t)ahdr, alen = (uint32_t)(ahdr >> 32);
    if (__builtin_expect((ameta & (0xffu | FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) != CELL_ARRAY, 0)) return 0;
    uint32_t aproto, st_off, aprops;
    memcpy(&aproto, arr + 8, 4); memcpy(&st_off, arr + 12, 4); memcpy(&aprops, arr + 16, 4);
    if (__builtin_expect(aprops != 0u || aproto != vm->array_proto, 0)) return 0;
    uint32_t start = 0u, end = alen;
    if (slow_argc >= 1u && slow_args[0] != ETAG_UNDEFINED) {
        if (__builtin_expect(slow_args[0] >= FIRST_TAG_BITS, 0)) return 0;
        start = clamp_slice_rel(u64_to_f64(slow_args[0]), alen);
    }
    if (slow_argc >= 2u && slow_args[1] != ETAG_UNDEFINED) {
        if (__builtin_expect(slow_args[1] >= FIRST_TAG_BITS, 0)) return 0;
        end = clamp_slice_rel(u64_to_f64(slow_args[1]), alen);
    }
    uint32_t count = (end > start) ? (end - start) : 0u;
    if (count == 0u) {
        uint32_t np = vm->nursery_ptr;
        if (__builtin_expect(np + 24u > vm->nursery_end, 0)) return 0;
        vm->nursery_ptr = np + 24u;
        uint8_t *na = cage + np;
        uint64_t nw0 = (uint64_t)CELL_ARRAY | ((uint64_t)1u << 16);
        uint32_t zero = 0u;
        memcpy(na, &nw0, 8);
        memcpy(na + 8, &aproto, 4);
        memcpy(na + 12, &zero, 4);
        memcpy(na + 16, &zero, 4);
        memcpy(na + 20, &zero, 4);
        *out_res = PTAG_OBJECT | (uint64_t)np;
        return 1;
    }
    if (count > 64u || st_off == 0u) return 0;
    uint32_t ek = ameta >> 16;
    const uint8_t *st = cage + st_off;
    uint32_t st_len; memcpy(&st_len, st + 8, 4);
    if (__builtin_expect(end > st_len, 0)) return 0;
    if (ek == 0u) {
        uint32_t st_sz = (16u + count * 8u + 7u) & ~7u;
        uint32_t np = vm->nursery_ptr;
        if (__builtin_expect(np + st_sz + 24u > vm->nursery_end, 0)) return 0;
        vm->nursery_ptr = np + st_sz + 24u;
        uint8_t *nst = cage + np;
        uint64_t sw0 = (uint64_t)CELL_DOUBLE_ARRAY | ((uint64_t)count << 32);
        uint32_t zero = 0u;
        memcpy(nst, &sw0, 8); memcpy(nst + 8, &count, 4); memcpy(nst + 12, &zero, 4);
        memcpy(nst + 16, st + 16 + (size_t)start * 8u, (size_t)count * 8u);
        uint32_t aoff = np + st_sz;
        uint8_t *na = cage + aoff;
        uint64_t aw0 = (uint64_t)CELL_ARRAY | ((uint64_t)count << 32);
        memcpy(na, &aw0, 8); memcpy(na + 8, &aproto, 4); memcpy(na + 12, &np, 4);
        memcpy(na + 16, &zero, 4); memcpy(na + 20, &zero, 4);
        *out_res = PTAG_OBJECT | (uint64_t)aoff;
        return 1;
    }
    if (ek == 1u || ek == 2u) {
        const uint32_t *ss = (const uint32_t *)(st + 16) + start;
        if (ek == 2u) {
            for (uint32_t i = 0u; i < count; i++) {
                if (ss[i] == SV_EMPTY) return 0;
            }
        }
        uint32_t st_sz = (16u + count * 4u + 7u) & ~7u;
        uint32_t np = vm->nursery_ptr;
        if (__builtin_expect(np + st_sz + 24u > vm->nursery_end, 0)) return 0;
        vm->nursery_ptr = np + st_sz + 24u;
        uint8_t *nst = cage + np;
        uint64_t sw0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)count << 32);
        uint32_t zero = 0u;
        memcpy(nst, &sw0, 8); memcpy(nst + 8, &count, 4); memcpy(nst + 12, &zero, 4);
        memcpy(nst + 16, ss, (size_t)count * 4u);
        uint32_t aoff = np + st_sz;
        uint8_t *na = cage + aoff;
        uint64_t aw0 = (uint64_t)CELL_ARRAY | ((uint64_t)1u << 16) | ((uint64_t)count << 32);
        memcpy(na, &aw0, 8); memcpy(na + 8, &aproto, 4); memcpy(na + 12, &np, 4);
        memcpy(na + 16, &zero, 4); memcpy(na + 20, &zero, 4);
        *out_res = PTAG_OBJECT | (uint64_t)aoff;
        return 1;
    }
    return 0;
}

/* @ref LLP 0007.016#25-2-way-dict-aware--proto-aware-by_val_getby_val_put--reflectget-c-fast-path-dispatch_fast_inlineh-dispatch_objincc-dispatch_nativec-dispatch_collc-dispatch_fast_extrac-emit_icrs-pic_cachers-slowrs-proxyrs-shapers-descriptorrs-objectrs — C Reflect.get fast path */
static int ibex_try_reflect_get_fast(
    VmState *vm,
    uint8_t *cage,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if (__builtin_expect((slow_argc != 2u && slow_argc != 3u)
                         || (slow_args[0] & PTAG_MASK) != PTAG_OBJECT
                         || (slow_args[1] & PTAG_MASK) != PTAG_STRING, 0)) return 0;
    const uint8_t *obj = cage + (uint32_t)slow_args[0];
    uint64_t ohdr; memcpy(&ohdr, obj, 8);
    uint32_t meta = (uint32_t)ohdr;
    uint32_t ck = meta & 0xffu;
    uint32_t kptr = (uint32_t)slow_args[1];
    if (__builtin_expect(ck == CELL_OBJECT, 1)) {
        uint32_t sh = (uint32_t)(ohdr >> 32);
        const ByValEntry *be = inline_by_val_lookup_2way(vm, cage, vm->by_val_get, sh, kptr);
        if (__builtin_expect(be != NULL, 1)) {
            return inline_by_val_get_read(cage, obj, meta >> 16, be, out_res);
        }
        return 0;
    }
    if (ck == CELL_CLOSURE) {
        uint32_t cproto, cprops, cmod;
        memcpy(&cproto, obj + 8, 4);
        memcpy(&cprops, obj + 16, 4);
        memcpy(&cmod, obj + 20, 4);
        uint32_t cfid = (uint32_t)(ohdr >> 32);
        if (cproto != vm->function_proto || cmod != vm->cur_module_id || cfid >= vm->num_funcs
            || (vm->funcs[cfid].flags & 12u) != 0u) return 0;
        if (cprops == 0u) {
            const ByValEntry *be = inline_by_val_lookup_2way(vm, cage, vm->by_val_get, SYNTH_SHAPE_FUNCTION, kptr);
            if (__builtin_expect(be != NULL, 1)) {
                return inline_by_val_get_read(cage, obj, 0u, be, out_res);
            }
            return 0;
        }
        const uint8_t *po = cage + cprops;
        uint64_t phdr; memcpy(&phdr, po, 8);
        uint32_t pmeta = (uint32_t)phdr;
        if (__builtin_expect((pmeta & 0xffu) != CELL_OBJECT, 0)) return 0;
        uint32_t psh = (uint32_t)(phdr >> 32);
        const ByValEntry *be = inline_by_val_lookup_2way(vm, cage, vm->by_val_get, psh, kptr);
        if (__builtin_expect(be != NULL, 1)) {
            uint32_t bk = be->slot_kind >> 24;
            if (__builtin_expect(bk == PIC_OWN_INLINE, 1)) {
                return inline_read_own_slot(cage, po, pmeta >> 16, be->slot_kind & 0x00ffffffu, out_res);
            }
            if (bk == PIC_ABSENT && be->new_shape_id == 1u) {
                *out_res = ETAG_UNDEFINED;
                return 1;
            }
        }
    }
    return 0;
}

int ibex_try_call_extra_fast(
    VmState *vm,
    uint8_t *cage,
    uint32_t bid,
    uint64_t slow_this,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if (bid == 14u) {
        return ibex_try_object_assign_fast(vm, cage, slow_args, slow_argc, out_res);
    }
    if (bid == 35u) {
        return ibex_try_array_slice_fast(vm, cage, slow_this, slow_args, slow_argc, out_res);
    }
    if (bid == 49u) {
        return ibex_try_array_shift_fast(vm, cage, slow_this, out_res);
    }
    if (bid == 250u) {
        return ibex_try_reflect_get_fast(vm, cage, slow_args, slow_argc, out_res);
    }
    if (bid >= 231u && bid <= 233u) {
        return ibex_try_call_coll_obj_fast(vm, cage, bid, slow_this, slow_args, slow_argc, out_res);
    }
    return 0;
}
