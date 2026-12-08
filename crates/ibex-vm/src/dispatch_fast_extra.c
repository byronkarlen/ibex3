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
                    if (kptr >= vm->nursery_start && kptr < vm->nursery_ptr) vm->nursery_epoch_refs = 1u;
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
    if (d != d) return 0u;
    double t = trunc(d);
    if (t == 0.0) return 0u;
    if (t < 0.0) {
        double s = (double)len + t;
        return (s <= 0.0) ? 0u : (uint32_t)s;
    }
    return (t >= (double)len) ? len : (uint32_t)t;
}

/* @ref LLP 0007.016#23-c-fast-path-for-objectassign-abirs-dispatch_abih-dispatch_fast_extrac-object_fastrs-vmrs-realm_templaters — C Object.assign fast path */
/* @ref LLP 0007.019#23-overflow-capable-objectassign14-pic_cachers-object_fastrs-dispatch_fast_extrac — multi-arg + overflow-capable C Object.assign fast path */
static int ibex_try_object_assign_fast(
    VmState *vm,
    uint8_t *cage,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if (__builtin_expect(slow_argc < 2u || slow_argc > 8u
                         || (slow_args[0] & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
    uint32_t dst_off = (uint32_t)slow_args[0];
    uint8_t *dst = cage + dst_off;
    uint64_t dhdr; memcpy(&dhdr, dst, 8);
    uint32_t dmeta = (uint32_t)dhdr;
    if (__builtin_expect((dmeta & (0xffu | FLAG_FROZEN)) != CELL_OBJECT, 0)) return 0;
    uint32_t dov, dproto;
    memcpy(&dov, dst + 8, 4); memcpy(&dproto, dst + 12, 4);
    if (__builtin_expect(dproto != vm->object_proto && dproto != 0u, 0)) return 0;
    uint32_t dicap = dmeta >> 16;
    uint32_t cur_dsh = (uint32_t)(dhdr >> 32);
    uint32_t ep24 = vm->proto_epoch & 0x00ffffffu;
    const ObjectAssignEntry *aes[8];
    const uint8_t *srcs[8];
    const uint32_t *sovs[8];
    uint32_t sicaps[8];
    uint32_t cnts[8];
    uint32_t n_apply = 0u, max_dst_slot = 0u;
    for (uint32_t a = 1u; a < slow_argc; a++) {
        uint64_t sv_arg = slow_args[a];
        if (sv_arg == ETAG_UNDEFINED || sv_arg == ETAG_NULL
            || sv_arg == ETAG_FALSE || sv_arg == ETAG_TRUE
            || sv_arg < FIRST_TAG_BITS) continue;
        if (__builtin_expect((sv_arg & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
        uint32_t src_off = (uint32_t)sv_arg;
        if (src_off == dst_off) { if (cur_dsh == vm->empty_shape_id) continue; return 0; }
        const uint8_t *src = cage + src_off;
        uint64_t shdr; memcpy(&shdr, src, 8);
        uint32_t smeta = (uint32_t)shdr;
        if (__builtin_expect((smeta & 0xffu) != CELL_OBJECT, 0)) return 0;
        uint32_t ssh = (uint32_t)(shdr >> 32);
        if (ssh == vm->empty_shape_id) continue;
        uint32_t sov; memcpy(&sov, src + 8, 4);
        uint32_t sicap = smeta >> 16, sov_len = 0u;
        const uint32_t *sov_s = NULL;
        if (sov != 0u) {
            memcpy(&sov_len, cage + sov + 8, 4);
            sov_s = (const uint32_t *)(cage + sov + 16);
        }
        const ObjectAssignEntry *ae = &vm->assign_cache[((cur_dsh * 2654435761u) ^ (ssh * 40503u)) & 63u];
        if (__builtin_expect(ae->dst_shape != cur_dsh || ae->src_shape != ssh
                             || (ae->epoch_count >> 8) != ep24, 0)) return 0;
        uint32_t cnt = ae->epoch_count & 0xffu;
        if (__builtin_expect(cnt == 0u || cnt > 8u || cnt > sicap + sov_len, 0)) return 0;
        for (uint32_t i = 0u; i < cnt; i++) {
            uint32_t ds = ae->dst_slots[i];
            if (ds > max_dst_slot) max_dst_slot = ds;
        }
        aes[n_apply] = ae;
        srcs[n_apply] = src;
        sovs[n_apply] = sov_s;
        sicaps[n_apply] = sicap;
        cnts[n_apply] = cnt;
        n_apply++;
        cur_dsh = ae->out_shape;
    }
    if (n_apply > 0u) {
        if (max_dst_slot >= dicap) {
            uint32_t need_ov_len = max_dst_slot - dicap + 1u;
            if (need_ov_len > 128u) return 0;
            uint32_t ov_cap = 0u, ov_len = 0u;
            if (dov != 0u) {
                memcpy(&ov_cap, cage + dov + 4, 4);
                memcpy(&ov_len, cage + dov + 8, 4);
            }
            if (need_ov_len > ov_cap) {
                if (vm->gc_stress != 0u || ov_len > ov_cap) return 0;
                uint32_t ncap = ov_cap * 2u;
                if (ncap < need_ov_len) ncap = need_ov_len;
                if (ncap < 4u) ncap = 4u;
                if (ncap > 128u) ncap = need_ov_len;
                uint32_t sz = (16u + ncap * 4u + 7u) & ~7u;
                if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < sz) return 0;
                uint32_t noff = vm->nursery_ptr; vm->nursery_ptr = noff + sz;
                uint8_t *nov = cage + noff;
                uint32_t nl = (need_ov_len > ov_len) ? need_ov_len : ov_len;
                uint64_t nh0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)ncap << 32);
                uint64_t nh1 = (uint64_t)nl;
                memcpy(nov, &nh0, 8); memcpy(nov + 8, &nh1, 8);
                if (ov_len > 0u) memcpy(nov + 16, cage + dov + 16, (size_t)ov_len * 4u);
                uint32_t emp = SV_EMPTY;
                for (uint32_t i = ov_len; i < ncap; i++) memcpy(nov + 16 + (size_t)i * 4u, &emp, 4);
                memcpy(dst + 8, &noff, 4);
                check_write_barrier(vm, cage, dst_off, noff);
                dov = noff;
            } else if (need_ov_len > ov_len) {
                memcpy(cage + dov + 8, &need_ov_len, 4);
            }
        }
        uint32_t *ds = (uint32_t *)(dst + 16);
        uint32_t *ov_s = (dov != 0u) ? (uint32_t *)(cage + dov + 16) : NULL;
        int need_wb = ((dst_off - vm->nursery_start) >= vm->nursery_size);
        int need_ov_wb = (dov != 0u && (dov - vm->nursery_start) >= vm->nursery_size);
        for (uint32_t k = 0u; k < n_apply; k++) {
            const ObjectAssignEntry *ae = aes[k];
            const uint32_t *ss = (const uint32_t *)(srcs[k] + 16);
            const uint32_t *sov_s = sovs[k];
            uint32_t sicap = sicaps[k];
            uint32_t cnt = cnts[k];
            for (uint32_t i = 0u; i < cnt; i++) {
                uint32_t sv = (i < sicap) ? ss[i] : sov_s[i - sicap];
                uint32_t sl = ae->dst_slots[i];
                if (sl < dicap) {
                    ds[sl] = sv;
                    if (need_wb) check_write_barrier(vm, cage, dst_off, sv);
                } else {
                    ov_s[sl - dicap] = sv;
                    if (need_ov_wb) check_write_barrier(vm, cage, dov, sv);
                }
            }
        }
        memcpy(dst + 4, &cur_dsh, 4);
    }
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

/* @ref LLP 0007.017#22-callsuper412-prototype-sentinel--stringfromcharcode61-dispatch_callincc-dispatch_collc-dispatch_fast_extrac-dispatch_nativec — C String.fromCharCode fast path (1..=16 Latin-1 codes) */
static int ibex_try_from_char_code_fast(
    VmState *vm,
    uint8_t *cage,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if (slow_argc == 0u) {
        if (vm->empty_str != 0u) { *out_res = PTAG_STRING | (uint64_t)vm->empty_str; return 1; }
        return 0;
    }
    if (slow_argc == 1u) {
        if (__builtin_expect(slow_args[0] >= FIRST_TAG_BITS, 0)) return 0;
        uint16_t u = (uint16_t)(uint32_t)js_to_i32(u64_to_f64(slow_args[0]));
        if (__builtin_expect(u < 128u && vm->ascii_chars[u] != 0u, 1)) {
            *out_res = PTAG_STRING | (uint64_t)vm->ascii_chars[u];
            return 1;
        }
        if (u < 256u && !vm->gc_stress && vm->nursery_ptr + 24u <= vm->nursery_end) {
            uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + 24u;
            uint8_t *dst = cage + off;
            uint64_t w0 = (uint64_t)CELL_STRING_INLINE | (1ull << 32);
            uint64_t w1 = 1ull << 32;
            uint64_t w2 = (uint64_t)(uint8_t)u;
            memcpy(dst, &w0, 8); memcpy(dst + 8, &w1, 8); memcpy(dst + 16, &w2, 8);
            *out_res = PTAG_STRING | (uint64_t)off;
            return 1;
        }
        return 0;
    }
    if (slow_argc <= 16u && !vm->gc_stress) {
        uint8_t buf[16];
        for (uint32_t i = 0u; i < slow_argc; i++) {
            if (__builtin_expect(slow_args[i] >= FIRST_TAG_BITS, 0)) return 0;
            uint16_t u = (uint16_t)(uint32_t)js_to_i32(u64_to_f64(slow_args[i]));
            if (u >= 256u) return 0;
            buf[i] = (uint8_t)u;
        }
        uint32_t sz = (16u + slow_argc + 7u) & ~7u;
        if (__builtin_expect(vm->nursery_ptr + sz > vm->nursery_end, 0)) return 0;
        uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + sz;
        uint8_t *dst = cage + off;
        uint64_t w0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)slow_argc << 32);
        uint64_t w1 = (uint64_t)slow_argc << 32;
        memcpy(dst, &w0, 8); memcpy(dst + 8, &w1, 8);
        memset(dst + 16, 0, sz - 16u);
        memcpy(dst + 16, buf, slow_argc);
        *out_res = PTAG_STRING | (uint64_t)off;
        return 1;
    }
    return 0;
}

/* @ref LLP 0007.017#24-spread-push-arrayappenditerable411--functionapply--arraypush-multi-arg-arraypush33--dense-arrayfill48-dispatch_fast_extrac-dispatch_callincc-dispatch_nativec-arrayrs-iter_opsrs-fast_pathsrs — dense array append helper for ArrayAppendIterable & Function.apply(Array.push) */
int ibex_try_array_append_dense_array(
    VmState *vm,
    uint8_t *cage,
    uint64_t dst_val,
    uint64_t src_val,
    uint32_t *out_len
) {
    if (__builtin_expect((dst_val & PTAG_MASK) != PTAG_OBJECT
                         || (src_val & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
    uint32_t dst_off = (uint32_t)dst_val, src_off = (uint32_t)src_val;
    uint8_t *dst = cage + dst_off;
    const uint8_t *src = cage + src_off;
    uint64_t dhdr, shdr; memcpy(&dhdr, dst, 8); memcpy(&shdr, src, 8);
    uint32_t dmeta = (uint32_t)dhdr, dlen = (uint32_t)(dhdr >> 32);
    uint32_t smeta = (uint32_t)shdr, slen = (uint32_t)(shdr >> 32);
    if (__builtin_expect((dmeta & (0xffu | FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) != CELL_ARRAY
                         || (smeta & (0xffu | FLAG_ARRAY_HAS_INDEX_PROPS)) != CELL_ARRAY, 0)) return 0;
    uint32_t dproto, dst_st, dprops, sproto, src_st, sprops;
    memcpy(&dproto, dst + 8, 4); memcpy(&dst_st, dst + 12, 4); memcpy(&dprops, dst + 16, 4);
    memcpy(&sproto, src + 8, 4); memcpy(&src_st, src + 12, 4); memcpy(&sprops, src + 16, 4);
    if (__builtin_expect(dprops != 0u || dproto != vm->array_proto
                         || sprops != 0u || sproto != vm->array_proto, 0)) return 0;
    if (slen == 0u) { *out_len = dlen; return 1; }
    if (slen > 256u || src_st == 0u) return 0;
    uint32_t dek = dmeta >> 16, sek = smeta >> 16;
    const uint8_t *sst = cage + src_st;
    uint32_t sst_len; memcpy(&sst_len, sst + 8, 4);
    if (__builtin_expect(slen > sst_len, 0)) return 0;
    uint32_t nlen = dlen + slen;
    if (__builtin_expect(nlen < dlen, 0)) return 0;

    if ((dek == 1u || dek == 2u) && (sek == 1u || sek == 2u)) {
        const uint32_t *ss = (const uint32_t *)(sst + 16);
        if (sek == 2u) {
            for (uint32_t i = 0u; i < slen; i++) {
                if (ss[i] == SV_EMPTY) return 0;
            }
        }
        if (dst_st != 0u && dst_off != src_off) {
            uint8_t *dst_s = cage + dst_st;
            uint32_t dcap, dst_slen;
            memcpy(&dcap, dst_s + 4, 4); memcpy(&dst_slen, dst_s + 8, 4);
            if (nlen <= dcap && dst_slen >= dlen) {
                uint32_t *ds = (uint32_t *)(dst_s + 16) + dlen;
                memcpy(ds, ss, (size_t)slen * 4u);
                if ((dst_st - vm->nursery_start) >= vm->nursery_size) {
                    for (uint32_t i = 0u; i < slen; i++) check_write_barrier(vm, cage, dst_st, ss[i]);
                }
                memcpy(dst_s + 8, &nlen, 4);
                memcpy(dst + 4, &nlen, 4);
                *out_len = nlen;
                return 1;
            }
        }
        if (!vm->gc_stress && nlen <= 256u) {
            uint32_t ncap = 8u;
            while (ncap < nlen) ncap <<= 1;
            uint32_t st_sz = (16u + ncap * 4u + 7u) & ~7u;
            if (vm->nursery_ptr + st_sz <= vm->nursery_end) {
                uint32_t old_slen = 0u;
                const uint32_t *old_ds = NULL;
                if (dst_st != 0u) {
                    memcpy(&old_slen, cage + dst_st + 8, 4);
                    if (old_slen > dlen) old_slen = dlen;
                    old_ds = (const uint32_t *)(cage + dst_st + 16);
                } else if (dlen != 0u) {
                    return 0;
                }
                uint32_t np = vm->nursery_ptr;
                vm->nursery_ptr = np + st_sz;
                uint8_t *nst = cage + np;
                uint64_t sw0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)ncap << 32);
                uint32_t zero = 0u;
                memcpy(nst, &sw0, 8); memcpy(nst + 8, &nlen, 4); memcpy(nst + 12, &zero, 4);
                uint32_t *nds = (uint32_t *)(nst + 16);
                if (old_slen > 0u) memcpy(nds, old_ds, (size_t)old_slen * 4u);
                for (uint32_t i = old_slen; i < dlen; i++) nds[i] = SV_EMPTY;
                memcpy(nds + dlen, ss, (size_t)slen * 4u);
                for (uint32_t i = nlen; i < ncap; i++) nds[i] = SV_EMPTY;
                memcpy(dst + 12, &np, 4);
                memcpy(dst + 4, &nlen, 4);
                check_write_barrier(vm, cage, dst_off, np);
                *out_len = nlen;
                return 1;
            }
        }
    } else if (dek == 0u && dlen == 0u && (sek == 1u || sek == 2u) && dst_off != src_off) {
        /* @ref LLP 0007.020#22-spread-arrayappenditerable411--functionprototypeapply132-dispatch_fast_extrac-dispatchc-dispatch_fast_w18c — empty PackedDouble dst transitioned to PackedValues */
        const uint32_t *ss = (const uint32_t *)(sst + 16);
        if (sek == 2u) {
            for (uint32_t i = 0u; i < slen; i++) {
                if (ss[i] == SV_EMPTY) return 0;
            }
        }
        if (!vm->gc_stress && slen <= 128u) {
            uint32_t ncap = 8u;
            while (ncap < slen) ncap <<= 1;
            uint32_t st_sz = (16u + ncap * 4u + 7u) & ~7u;
            if (vm->nursery_end >= vm->nursery_ptr && vm->nursery_end - vm->nursery_ptr >= st_sz) {
                uint32_t np = vm->nursery_ptr;
                vm->nursery_ptr = np + st_sz;
                uint8_t *nst = cage + np;
                uint64_t sw0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)ncap << 32);
                uint32_t zero = 0u;
                memcpy(nst, &sw0, 8); memcpy(nst + 8, &slen, 4); memcpy(nst + 12, &zero, 4);
                uint32_t *nds = (uint32_t *)(nst + 16);
                memcpy(nds, ss, (size_t)slen * 4u);
                for (uint32_t i = slen; i < ncap; i++) nds[i] = SV_EMPTY;
                uint32_t nmeta = (dmeta & 0x0000ffffu) | (1u << 16);
                memcpy(dst, &nmeta, 4);
                memcpy(dst + 4, &slen, 4);
                memcpy(dst + 12, &np, 4);
                check_write_barrier(vm, cage, dst_off, np);
                *out_len = slen;
                return 1;
            }
        }
    } else if (dek == 0u && sek == 0u && dst_off != src_off) {
        const double *ss = (const double *)(sst + 16);
        if (dst_st != 0u) {
            uint8_t *dst_s = cage + dst_st;
            uint32_t dcap, dst_slen;
            memcpy(&dcap, dst_s + 4, 4); memcpy(&dst_slen, dst_s + 8, 4);
            if (nlen <= dcap && dst_slen >= dlen) {
                memcpy(dst_s + 16 + (size_t)dlen * 8u, ss, (size_t)slen * 8u);
                memcpy(dst_s + 8, &nlen, 4);
                memcpy(dst + 4, &nlen, 4);
                *out_len = nlen;
                return 1;
            }
        }
        if (!vm->gc_stress && nlen <= 256u) {
            uint32_t ncap = 8u;
            while (ncap < nlen) ncap <<= 1;
            uint32_t st_sz = (16u + ncap * 8u + 7u) & ~7u;
            if (vm->nursery_end >= vm->nursery_ptr && vm->nursery_end - vm->nursery_ptr >= st_sz) {
                uint32_t old_slen = 0u;
                const double *old_ds = NULL;
                if (dst_st != 0u) {
                    memcpy(&old_slen, cage + dst_st + 8, 4);
                    if (old_slen < dlen) return 0;
                    old_ds = (const double *)(cage + dst_st + 16);
                } else if (dlen != 0u) {
                    return 0;
                }
                uint32_t np = vm->nursery_ptr;
                vm->nursery_ptr = np + st_sz;
                uint8_t *nst = cage + np;
                uint64_t dw0 = (uint64_t)CELL_DOUBLE_ARRAY | ((uint64_t)ncap << 32);
                uint32_t zero = 0u;
                memcpy(nst, &dw0, 8); memcpy(nst + 8, &nlen, 4); memcpy(nst + 12, &zero, 4);
                double *nds = (double *)(nst + 16);
                if (dlen > 0u) memcpy(nds, old_ds, (size_t)dlen * 8u);
                memcpy(nds + dlen, ss, (size_t)slen * 8u);
                memcpy(dst + 12, &np, 4);
                memcpy(dst + 4, &nlen, 4);
                check_write_barrier(vm, cage, dst_off, np);
                *out_len = nlen;
                return 1;
            }
        }
    }
    return 0;
}

/* @ref LLP 0007.017#24-spread-push-arrayappenditerable411--functionapply--arraypush-multi-arg-arraypush33--dense-arrayfill48-dispatch_fast_extrac-dispatch_callincc-dispatch_nativec-arrayrs-iter_opsrs-fast_pathsrs — C Array.prototype.fill(val, start, end) */
static int ibex_try_array_fill_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t slow_this,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if (__builtin_expect((slow_this & PTAG_MASK) != PTAG_OBJECT
                         || slow_argc > 3u
                         || vm->array_push_clean_epoch != vm->proto_epoch, 0)) return 0;
    uint8_t *arr = cage + (uint32_t)slow_this;
    uint64_t ahdr; memcpy(&ahdr, arr, 8);
    uint32_t ameta = (uint32_t)ahdr, alen = (uint32_t)(ahdr >> 32);
    if (__builtin_expect((ameta & (0xffu | FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) != CELL_ARRAY, 0)) return 0;
    uint32_t aproto, st_off, aprops;
    memcpy(&aproto, arr + 8, 4); memcpy(&st_off, arr + 12, 4); memcpy(&aprops, arr + 16, 4);
    if (__builtin_expect(aprops != 0u || aproto != vm->array_proto, 0)) return 0;
    uint32_t start = 0u, end = alen;
    if (slow_argc >= 2u && slow_args[1] != ETAG_UNDEFINED) {
        if (__builtin_expect(slow_args[1] >= FIRST_TAG_BITS, 0)) return 0;
        start = clamp_slice_rel(u64_to_f64(slow_args[1]), alen);
    }
    if (slow_argc >= 3u && slow_args[2] != ETAG_UNDEFINED) {
        if (__builtin_expect(slow_args[2] >= FIRST_TAG_BITS, 0)) return 0;
        end = clamp_slice_rel(u64_to_f64(slow_args[2]), alen);
    }
    if (start >= end) { *out_res = slow_this; return 1; }
    if (end > 64u || st_off == 0u) return 0;
    uint64_t fv = (slow_argc >= 1u) ? slow_args[0] : ETAG_UNDEFINED;
    uint32_t ek = ameta >> 16;
    uint8_t *st = cage + st_off;
    uint32_t st_cap, st_len;
    memcpy(&st_cap, st + 4, 4); memcpy(&st_len, st + 8, 4);
    if (__builtin_expect(end > st_cap, 0)) return 0;
    if (ek == 0u && fv < FIRST_TAG_BITS && start <= st_len) {
        double dv = u64_to_f64(fv);
        double *ds = (double *)(st + 16);
        for (uint32_t i = start; i < end; i++) ds[i] = dv;
        if (end > st_len) memcpy(st + 8, &end, 4);
        *out_res = slow_this;
        return 1;
    }
    if (ek == 1u || ek == 2u) {
        uint32_t sv;
        if (!pack_sv_noalloc(fv, &sv)) return 0;
        uint32_t *ss = (uint32_t *)(st + 16);
        for (uint32_t i = start; i < end; i++) ss[i] = sv;
        if (end > st_len) memcpy(st + 8, &end, 4);
        check_write_barrier(vm, cage, st_off, sv);
        *out_res = slow_this;
        return 1;
    }
    return 0;
}

/* @ref LLP 0007.017#22-callsuper412-prototype-sentinel--stringfromcharcode61-dispatch_callincc-dispatch_collc-dispatch_fast_extrac-dispatch_nativec — CallSuper(obj, undefined) prototype read & ArrayAppendIterable */
int ibex_try_call_builtin_extra2(
    VmState *vm,
    uint8_t *cage,
    uint32_t bid,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_val
) {
    if (bid == 574u && argc == 2u) {
        return ibex_try_object_assign_fast(vm, cage, args, argc, out_val);
    }
    if (bid == 412u && argc == 2u && args[1] == ETAG_UNDEFINED) {
        uint64_t base = args[0];
        if (__builtin_expect((base & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
        const uint8_t *o = cage + (uint32_t)base;
        uint32_t meta; memcpy(&meta, o, 4);
        uint32_t ck = meta & 0xffu;
        uint32_t proto = 0u;
        if (ck == CELL_OBJECT) {
            memcpy(&proto, o + 12, 4);
        } else if (ck == CELL_CLOSURE || ck == CELL_NATIVE_FN || ck == CELL_ARRAY
                   || ck == CELL_MAP || ck == CELL_SET || ck == CELL_WEAKMAP
                   || ck == CELL_REGEXP || ck == CELL_PROMISE) {
            memcpy(&proto, o + 8, 4);
        } else {
            return 0;
        }
        *out_val = (proto == 0u) ? ETAG_NULL : (PTAG_OBJECT | (uint64_t)proto);
        return 1;
    }
    if (bid == 411u && argc == 2u && vm->fast_array_valid_epoch == vm->proto_epoch) {
        uint32_t nlen;
        if (ibex_try_array_append_dense_array(vm, cage, args[0], args[1], &nlen)) {
            *out_val = ETAG_UNDEFINED;
            return 1;
        }
    }
    return 0;
}

/* @ref LLP 0007.017#24-spread-push-arrayappenditerable411--functionapply--arraypush-multi-arg-arraypush33--dense-arrayfill48-dispatch_fast_extrac-dispatch_callincc-dispatch_nativec-arrayrs-iter_opsrs-fast_pathsrs — C Array.prototype.push(x1..x16) with PackedDouble/PackedValues/HoleyValues + nursery growth */
static int ibex_try_array_push_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t slow_this,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if (__builtin_expect(slow_argc == 0u || slow_argc > 16u
                         || (slow_this & PTAG_MASK) != PTAG_OBJECT
                         || vm->array_push_clean_epoch != vm->proto_epoch, 0)) return 0;
    uint32_t arr_off = (uint32_t)slow_this;
    uint8_t *arr = cage + arr_off;
    uint64_t ahdr; memcpy(&ahdr, arr, 8);
    uint32_t ameta = (uint32_t)ahdr, alen = (uint32_t)(ahdr >> 32);
    uint32_t aproto, st_off;
    memcpy(&aproto, arr + 8, 4); memcpy(&st_off, arr + 12, 4);
    if (__builtin_expect((ameta & 0xffu) != CELL_ARRAY
                         || (ameta & (FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) != 0u
                         || aproto != vm->array_proto, 0)) return 0;
    uint16_t ek = (uint16_t)(ameta >> 16);
    if (ek > 2u) return 0;
    if (st_off == 0u) {
        if (alen != 0u || vm->gc_stress) return 0;
        int all_num = 1;
        for (uint32_t i = 0u; i < slow_argc; i++) {
            if (slow_args[i] >= FIRST_TAG_BITS) { all_num = 0; break; }
        }
        uint32_t ncap = slow_argc < 4u ? 4u : slow_argc;
        if (all_num && ek == 0u) {
            uint32_t sz = (16u + ncap * 8u + 7u) & ~7u;
            if (vm->nursery_ptr + sz > vm->nursery_end) return 0;
            uint32_t noff = vm->nursery_ptr; vm->nursery_ptr = noff + sz;
            uint8_t *nst = cage + noff;
            uint64_t nh0 = (uint64_t)CELL_DOUBLE_ARRAY | ((uint64_t)ncap << 32);
            uint64_t nh1 = (uint64_t)slow_argc;
            memcpy(nst, &nh0, 8); memcpy(nst + 8, &nh1, 8);
            for (uint32_t i = 0u; i < slow_argc; i++) {
                double dv = u64_to_f64(slow_args[i]);
                memcpy(nst + 16 + (size_t)i * 8u, &dv, 8);
            }
            memcpy(arr + 4, &slow_argc, 4); memcpy(arr + 12, &noff, 4);
            check_write_barrier(vm, cage, arr_off, noff);
            *out_res = f64_to_u64((double)slow_argc);
            return 1;
        }
        uint32_t svs[16];
        for (uint32_t i = 0u; i < slow_argc; i++) {
            if (!try_pack_sv_fast(vm, cage, slow_args[i], &svs[i])) return 0;
        }
        uint32_t sz = (16u + ncap * 4u + 7u) & ~7u;
        if (vm->nursery_ptr + sz > vm->nursery_end) return 0;
        uint32_t noff = vm->nursery_ptr; vm->nursery_ptr = noff + sz;
        uint8_t *nst = cage + noff;
        uint64_t nh0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)ncap << 32);
        uint64_t nh1 = (uint64_t)slow_argc;
        memcpy(nst, &nh0, 8); memcpy(nst + 8, &nh1, 8);
        memcpy(nst + 16, svs, (size_t)slow_argc * 4u);
        uint32_t emp = SV_EMPTY;
        for (uint32_t i = slow_argc; i < ncap; i++) memcpy(nst + 16 + (size_t)i * 4u, &emp, 4);
        uint32_t nmeta = (ameta & 0xffffu) | ((ek == 2u ? 2u : 1u) << 16);
        memcpy(arr, &nmeta, 4); memcpy(arr + 4, &slow_argc, 4); memcpy(arr + 12, &noff, 4);
        check_write_barrier(vm, cage, arr_off, noff);
        *out_res = f64_to_u64((double)slow_argc);
        return 1;
    }
    uint8_t *st = cage + st_off;
    uint32_t cap; memcpy(&cap, st + 4, 4);
    uint32_t nl = alen + slow_argc;
    if (nl < alen) return 0;
    if (__builtin_expect(nl <= cap, 1)) {
        if (ek == 1u || ek == 2u) {
            uint32_t svs[16];
            for (uint32_t i = 0u; i < slow_argc; i++) {
                if (!try_pack_sv_fast(vm, cage, slow_args[i], &svs[i])) return 0;
            }
            for (uint32_t i = 0u; i < slow_argc; i++) {
                memcpy(st + 16 + (size_t)(alen + i) * 4u, &svs[i], 4);
                check_write_barrier(vm, cage, st_off, svs[i]);
            }
            memcpy(st + 8, &nl, 4); memcpy(arr + 4, &nl, 4);
            *out_res = f64_to_u64((double)nl);
            return 1;
        }
        int all_num = 1;
        for (uint32_t i = 0u; i < slow_argc; i++) {
            if (slow_args[i] >= FIRST_TAG_BITS) { all_num = 0; break; }
        }
        if (all_num) {
            for (uint32_t i = 0u; i < slow_argc; i++) {
                double dv = u64_to_f64(slow_args[i]);
                memcpy(st + 16 + (size_t)(alen + i) * 8u, &dv, 8);
            }
            memcpy(st + 8, &nl, 4); memcpy(arr + 4, &nl, 4);
            *out_res = f64_to_u64((double)nl);
            return 1;
        }
        if (alen == 0u && !vm->gc_stress) {
            uint32_t svs[16];
            for (uint32_t i = 0u; i < slow_argc; i++) {
                if (!try_pack_sv_fast(vm, cage, slow_args[i], &svs[i])) return 0;
            }
            uint32_t ncap = slow_argc < 4u ? 4u : slow_argc;
            uint32_t sz = (16u + ncap * 4u + 7u) & ~7u;
            if (vm->nursery_ptr + sz > vm->nursery_end) return 0;
            uint32_t noff = vm->nursery_ptr; vm->nursery_ptr = noff + sz;
            uint8_t *nst = cage + noff;
            uint64_t nh0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)ncap << 32);
            uint64_t nh1 = (uint64_t)slow_argc;
            memcpy(nst, &nh0, 8); memcpy(nst + 8, &nh1, 8);
            memcpy(nst + 16, svs, (size_t)slow_argc * 4u);
            uint32_t emp = SV_EMPTY;
            for (uint32_t i = slow_argc; i < ncap; i++) memcpy(nst + 16 + (size_t)i * 4u, &emp, 4);
            uint32_t nmeta = (ameta & 0xffffu) | (1u << 16);
            memcpy(arr, &nmeta, 4); memcpy(arr + 4, &slow_argc, 4); memcpy(arr + 12, &noff, 4);
            check_write_barrier(vm, cage, arr_off, noff);
            *out_res = f64_to_u64((double)slow_argc);
            return 1;
        }
        return 0;
    }
    if (vm->gc_stress || alen > cap || nl > 256u) return 0;
    uint32_t st_len; memcpy(&st_len, st + 8, 4);
    if (st_len > alen) return 0;
    uint32_t ncap = cap * 2u;
    if (ncap < nl) ncap = nl;
    if (ncap < 4u) ncap = 4u;
    if (ncap > 256u) ncap = nl;
    if (ek == 0u) {
        if (st_len != alen) return 0;
        int all_num = 1;
        for (uint32_t i = 0u; i < slow_argc; i++) {
            if (slow_args[i] >= FIRST_TAG_BITS) { all_num = 0; break; }
        }
        if (!all_num) return 0;
        uint32_t sz = (16u + ncap * 8u + 7u) & ~7u;
        if (vm->nursery_ptr + sz > vm->nursery_end) return 0;
        uint32_t noff = vm->nursery_ptr; vm->nursery_ptr = noff + sz;
        uint8_t *nst = cage + noff;
        uint64_t nh0 = (uint64_t)CELL_DOUBLE_ARRAY | ((uint64_t)ncap << 32);
        uint64_t nh1 = (uint64_t)nl;
        memcpy(nst, &nh0, 8); memcpy(nst + 8, &nh1, 8);
        if (alen > 0u) memcpy(nst + 16, st + 16, (size_t)alen * 8u);
        for (uint32_t i = 0u; i < slow_argc; i++) {
            double dv = u64_to_f64(slow_args[i]);
            memcpy(nst + 16 + (size_t)(alen + i) * 8u, &dv, 8);
        }
        memcpy(arr + 4, &nl, 4); memcpy(arr + 12, &noff, 4);
        check_write_barrier(vm, cage, arr_off, noff);
        *out_res = f64_to_u64((double)nl);
        return 1;
    }
    uint32_t svs[16];
    for (uint32_t i = 0u; i < slow_argc; i++) {
        if (!try_pack_sv_fast(vm, cage, slow_args[i], &svs[i])) return 0;
    }
    uint32_t sz = (16u + ncap * 4u + 7u) & ~7u;
    if (vm->nursery_ptr + sz > vm->nursery_end) return 0;
    uint32_t noff = vm->nursery_ptr; vm->nursery_ptr = noff + sz;
    uint8_t *nst = cage + noff;
    uint64_t nh0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)ncap << 32);
    uint64_t nh1 = (uint64_t)nl;
    memcpy(nst, &nh0, 8); memcpy(nst + 8, &nh1, 8);
    if (st_len > 0u) memcpy(nst + 16, st + 16, (size_t)st_len * 4u);
    uint32_t emp = SV_EMPTY;
    for (uint32_t i = st_len; i < alen; i++) memcpy(nst + 16 + (size_t)i * 4u, &emp, 4);
    memcpy(nst + 16 + (size_t)alen * 4u, svs, (size_t)slow_argc * 4u);
    for (uint32_t i = nl; i < ncap; i++) memcpy(nst + 16 + (size_t)i * 4u, &emp, 4);
    memcpy(arr + 4, &nl, 4); memcpy(arr + 12, &noff, 4);
    check_write_barrier(vm, cage, arr_off, noff);
    *out_res = f64_to_u64((double)nl);
    return 1;
}

/* @ref LLP 0007.017#25-dense-array-higher-order-methods-faster-objectrest--async--await-microtask-fast-path-fast_pathsrs-array_genericrs-iter_opsrs-promise_es2024rs-promisers-dispatch_fast_extrac — C Promise.resolve(prim) nursery fast path */
static int ibex_try_promise_resolve_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t slow_this,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if (__builtin_expect((slow_this & PTAG_MASK) != PTAG_OBJECT || vm->gc_stress != 0u, 0)) return 0;
    const uint8_t *ctor = cage + (uint32_t)slow_this;
    uint64_t chdr; memcpy(&chdr, ctor, 8);
    /* Verify this === intrinsic %Promise% (CELL_NATIVE_FN, BuiltinId::PromiseCtor == 190) */
    if (__builtin_expect(((uint32_t)chdr & 0xffu) != CELL_NATIVE_FN
                         || (uint32_t)(chdr >> 32) != 190u, 0)) return 0;
    uint64_t x = (slow_argc >= 1u) ? slow_args[0] : ETAG_UNDEFINED;
    if ((x & PTAG_MASK) == PTAG_OBJECT) return 0;
    uint32_t sv = 0u;
    if (__builtin_expect(!pack_sv_noalloc(x, &sv), 0)) return 0;
    if (__builtin_expect(vm->nursery_ptr + 24u > vm->nursery_end, 0)) return 0;
    uint32_t off = vm->nursery_ptr;
    vm->nursery_ptr = off + 24u;
    uint8_t *dst = cage + off;
    /* PromiseCell (24B): header(meta = CELL_PROMISE | (PROMISE_FULFILLED << 16), extra = 0),
     * proto, result, reactions = 0, props = 0 */
    uint32_t w0 = CELL_PROMISE | (1u << 16);
    uint32_t w1 = 0u;
    uint32_t w2 = vm->promise_proto;
    uint32_t w3 = sv;
    uint64_t w45 = 0ull;
    memcpy(dst, &w0, 4); memcpy(dst + 4, &w1, 4);
    memcpy(dst + 8, &w2, 4); memcpy(dst + 12, &w3, 4);
    memcpy(dst + 16, &w45, 8);
    *out_res = PTAG_OBJECT | (uint64_t)off;
    return 1;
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
    if (bid == 33u) {
        return ibex_try_array_push_fast(vm, cage, slow_this, slow_args, slow_argc, out_res);
    }
    if (bid == 35u) {
        return ibex_try_array_slice_fast(vm, cage, slow_this, slow_args, slow_argc, out_res);
    }
    if (bid == 48u) {
        return ibex_try_array_fill_fast(vm, cage, slow_this, slow_args, slow_argc, out_res);
    }
    if (bid == 49u) {
        return ibex_try_array_shift_fast(vm, cage, slow_this, out_res);
    }
    if (bid == 61u) {
        return ibex_try_from_char_code_fast(vm, cage, slow_args, slow_argc, out_res);
    }
    if (bid == 132u && slow_argc == 2u
        && (slow_this & PTAG_MASK) == PTAG_OBJECT
        && vm->array_push_clean_epoch == vm->proto_epoch) {
        /* Function.prototype.apply(dstArr, srcArr) when callee is Array.prototype.push(33) */
        const uint8_t *fn = cage + (uint32_t)slow_this;
        uint64_t fhdr; memcpy(&fhdr, fn, 8);
        if (((uint32_t)fhdr & 0xffu) == CELL_NATIVE_FN && (uint32_t)(fhdr >> 32) == 33u) {
            uint32_t nlen;
            if (ibex_try_array_append_dense_array(vm, cage, slow_args[0], slow_args[1], &nlen)) {
                *out_res = f64_to_u64((double)nlen);
                return 1;
            }
        }
        return 0;
    }
    if (bid == 191u) {
        return ibex_try_promise_resolve_fast(vm, cage, slow_this, slow_args, slow_argc, out_res);
    }
    if (bid == 250u) {
        return ibex_try_reflect_get_fast(vm, cage, slow_args, slow_argc, out_res);
    }
    if (bid == 323u) {
        if (slow_argc >= 1u && (slow_args[0] & PTAG_MASK) == PTAG_STRING) {
            const uint8_t *sc = cage + (uint32_t)slow_args[0];
            uint32_t smeta; memcpy(&smeta, sc, 4);
            const uint8_t *sdata; uint32_t slen, sbytes;
            if ((smeta & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, sc, smeta, &sdata, &slen, &sbytes)) {
                if (slen == 0u || memchr(sdata, '%', slen) == NULL) {
                    *out_res = slow_args[0];
                    return 1;
                }
            }
        }
        return 0;
    }
    if (bid >= 231u && bid <= 233u) {
        return ibex_try_call_coll_obj_fast(vm, cage, bid, slow_this, slow_args, slow_argc, out_res);
    }
    return 0;
}

static inline const ByValEntry *by_val_lookup_raw_2way(
    const ByValEntry *table,
    uint32_t sh,
    uint32_t key_raw
) {
    uint32_t kh = (key_raw >> 3) ^ key_raw;
    uint32_t base = ((sh * 2654435761u) ^ (kh * 40503u)) & 4094u;
    const ByValEntry *be = &table[base];
    if (be->shape_id == sh && be->key_str == key_raw) return be;
    be++;
    if (be->shape_id == sh && be->key_str == key_raw) return be;
    return NULL;
}

int ibex_try_get_by_val_int_fast(
    const VmState *vm,
    const uint8_t *cage,
    uint64_t ov,
    uint64_t kv,
    uint64_t *out_val
) {
    double d = u64_to_f64(kv);
    if (__builtin_expect(!(d >= -32768.0 && d <= 32767.0), 0)) return 0;
    int32_t si = (int32_t)d;
    if (__builtin_expect((double)si != d, 0)) return 0;
    const uint8_t *obj = cage + (uint32_t)ov;
    uint64_t hdr; memcpy(&hdr, obj, 8);
    uint32_t meta = (uint32_t)hdr, kind = meta & 0xffu;
    uint32_t raw_key = (si >= 0) ? (0x80000000u | (uint32_t)si) : (0xffff0000u | (uint32_t)(uint16_t)(int16_t)si);
    if (kind == CELL_ARRAY) {
        if (si >= 0) return 0;
        uint32_t props; memcpy(&props, obj + 16, 4);
        if (props == 0u) {
            /* @ref LLP 0007.027#3-settled-design — clean Array.prototype negative-index miss -> undefined */
            if ((meta & FLAG_ARRAY_HAS_INDEX_PROPS) == 0u
                && vm->array_push_clean_epoch == vm->proto_epoch) {
                uint32_t aproto; memcpy(&aproto, obj + 8, 4);
                if (aproto == vm->array_proto) {
                    *out_val = ETAG_UNDEFINED;
                    return 1;
                }
            }
            return 0;
        }
        const uint8_t *po = cage + props;
        uint64_t phdr; memcpy(&phdr, po, 8);
        uint32_t pmeta = (uint32_t)phdr, psh = (uint32_t)(phdr >> 32);
        const ByValEntry *be = by_val_lookup_raw_2way(vm->by_val_get, psh, raw_key);
        if (be != NULL && (be->slot_kind >> 24) == PIC_OWN_INLINE) {
            return inline_read_own_slot(cage, po, pmeta >> 16, be->slot_kind & 0x00ffffffu, out_val);
        }
        return 0;
    }
    if (kind == CELL_OBJECT) {
        uint32_t sh = (uint32_t)(hdr >> 32);
        const ByValEntry *be = by_val_lookup_raw_2way(vm->by_val_get, sh, raw_key);
        if (be != NULL) {
            return inline_by_val_get_read(cage, obj, meta >> 16, be, out_val);
        }
    }
    return 0;
}

int ibex_try_put_by_val_int_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t ov,
    uint64_t kv,
    uint64_t vv
) {
    double d = u64_to_f64(kv);
    if (__builtin_expect(!(d >= -32768.0 && d <= 32767.0), 0)) return 0;
    int32_t si = (int32_t)d;
    if (__builtin_expect((double)si != d, 0)) return 0;
    uint32_t to_off = (uint32_t)ov;
    uint8_t *to = cage + to_off;
    uint64_t hdr; memcpy(&hdr, to, 8);
    uint32_t meta = (uint32_t)hdr, kind = meta & 0xffu;
    int allow_add = 1;
    if (kind == CELL_ARRAY) {
        if (si >= 0 || (meta & FLAG_FROZEN) != 0u) return 0;
        uint32_t props; memcpy(&props, to + 16, 4);
        if (props == 0u) return 0;
        to_off = props;
        to = cage + props;
        memcpy(&hdr, to, 8);
        meta = (uint32_t)hdr;
        allow_add = 0;
    } else if (kind != CELL_OBJECT) {
        return 0;
    }
    if (__builtin_expect((meta & FLAG_FROZEN) != 0u, 0)) return 0;
    uint32_t sh = (uint32_t)(hdr >> 32);
    uint32_t raw_key = (si >= 0) ? (0x80000000u | (uint32_t)si) : (0xffff0000u | (uint32_t)(uint16_t)(int16_t)si);
    const ByValEntry *be = by_val_lookup_raw_2way(vm->by_val_put, sh, raw_key);
    if (__builtin_expect(be == NULL, 0)) return 0;
    uint32_t sk = be->slot_kind, slot = sk & 0x007fffffu, bkind = sk >> 24, icap = meta >> 16;
    uint32_t sv;
    if (__builtin_expect(!try_pack_sv_fast(vm, cage, vv, &sv), 0)) return 0;
    if (__builtin_expect(bkind == PIC_OWN_INLINE, 1)) {
        if (__builtin_expect(slot < icap, 1)) {
            memcpy(to + 16 + (size_t)slot * 4u, &sv, 4);
            check_write_barrier(vm, cage, to_off, sv);
            return 1;
        }
        uint32_t ov_off; memcpy(&ov_off, to + 8, 4);
        if (ov_off != 0u) {
            uint32_t ov_len; memcpy(&ov_len, cage + ov_off + 8, 4);
            uint32_t ov_idx = slot - icap;
            if (ov_idx < ov_len) {
                memcpy(cage + ov_off + 16 + (size_t)ov_idx * 4u, &sv, 4);
                check_write_barrier(vm, cage, ov_off, sv);
                return 1;
            }
        }
        return 0;
    }
    if (allow_add && bkind == PIC_ADD_INLINE && slot < icap) {
        uint32_t nsh = be->new_shape_id;
        memcpy(to + 16 + (size_t)slot * 4u, &sv, 4);
        memcpy(to + 4, &nsh, 4);
        check_write_barrier(vm, cage, to_off, sv);
        return 1;
    }
    return 0;
}

int ibex_try_array_join_double_fast(
    VmState *vm,
    uint8_t *cage,
    const uint8_t *st,
    uint32_t alen,
    const uint8_t *sep_p,
    uint32_t sep_len,
    uint64_t *out_res
) {
    uint32_t st_len; memcpy(&st_len, st + 8, 4);
    if (__builtin_expect(st_len < alen, 0)) return 0;
    uint64_t total64 = (uint64_t)sep_len * (uint64_t)(alen - 1u);
    if (__builtin_expect(total64 > 2048ull, 0)) return 0;
    uint32_t total = (uint32_t)total64;
    for (uint32_t i = 0u; i < alen; i++) {
        double dv; memcpy(&dv, st + 16 + (size_t)i * 8u, 8);
        if (!(dv >= -2147483648.0 && dv <= 2147483647.0)) return 0;
        int32_t iv = (int32_t)dv;
        if ((double)iv != dv) return 0;
        uint8_t nb[12];
        uint32_t nl = inline_fmt_i32_ascii(iv, nb);
        if (nl > 2048u - total) return 0;
        total += nl;
    }
    uint32_t sz = (16u + total + 7u) & ~7u;
    if (__builtin_expect(vm->nursery_end - vm->nursery_ptr < sz, 0)) return 0;
    uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + sz;
    uint8_t *dst = cage + off;
    uint64_t h0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)total << 32), h1 = (uint64_t)total << 32, z = 0ull;
    memcpy(dst + sz - 8u, &z, 8); memcpy(dst, &h0, 8); memcpy(dst + 8, &h1, 8);
    uint8_t *out = dst + 16;
    for (uint32_t i = 0u; i < alen; i++) {
        if (i > 0u && sep_len > 0u) { memcpy(out, sep_p, sep_len); out += sep_len; }
        double dv; memcpy(&dv, st + 16 + (size_t)i * 8u, 8);
        uint8_t nb[12];
        uint32_t nl = inline_fmt_i32_ascii((int32_t)dv, nb);
        memcpy(out, nb, nl); out += nl;
    }
    *out_res = PTAG_STRING | (uint64_t)off;
    return 1;
}

int ibex_try_construct_coll_fast(
    VmState *vm,
    uint8_t *cage,
    uint32_t nbid,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_res
) {
    if (__builtin_expect(vm->gc_stress != 0u || vm->nursery_end < vm->nursery_ptr
                         || vm->nursery_end - vm->nursery_ptr < 80u, 0)) return 0;
    if (nbid == 210u && argc == 1u && args[0] != ETAG_UNDEFINED && args[0] != ETAG_NULL) {
        return ibex_try_new_map_from_array_fast(vm, cage, args[0], out_res);
    }
    if (argc > 1u || (argc == 1u && args[0] != ETAG_UNDEFINED && args[0] != ETAG_NULL)) return 0;
    uint32_t kind, proto, eflags = 0u;
    if (nbid == 230u) { kind = CELL_WEAKMAP; proto = vm->weakmap_proto; eflags = 0x8000u; }
    else if (nbid == 210u) { kind = CELL_MAP; proto = vm->map_proto; }
    else if (nbid == 220u) { kind = CELL_SET; proto = vm->set_proto; }
    else return 0;
    if (__builtin_expect(proto == 0u, 0)) return 0;
    uint32_t ea_off = vm->nursery_ptr;
    uint32_t co_off = ea_off + 48u;
    vm->nursery_ptr = ea_off + 80u;
    uint8_t *ea = cage + ea_off;
    uint64_t ew0 = (uint64_t)(CELL_SV_ARRAY | eflags) | ((uint64_t)8u << 32);
    uint64_t z = 0ull;
    uint64_t emp2 = (uint64_t)SV_EMPTY | ((uint64_t)SV_EMPTY << 32);
    memcpy(ea, &ew0, 8); memcpy(ea + 8, &z, 8);
    memcpy(ea + 16, &emp2, 8); memcpy(ea + 24, &emp2, 8);
    memcpy(ea + 32, &emp2, 8); memcpy(ea + 40, &emp2, 8);
    uint8_t *co = cage + co_off;
    uint64_t cw0 = (uint64_t)kind;
    uint64_t cw1 = (uint64_t)proto | ((uint64_t)ea_off << 32);
    memcpy(co, &cw0, 8); memcpy(co + 8, &cw1, 8);
    memcpy(co + 16, &z, 8); memcpy(co + 24, &z, 8);
    *out_res = PTAG_OBJECT | (uint64_t)co_off;
    return 1;
}
