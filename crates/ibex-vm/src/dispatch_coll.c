/*
 * Out-of-line zero-GC-safepoint C fast paths for Map/Set/WeakMap and Iterators.
 * Compiled alongside dispatch.c and dispatch_native.c.
 */

#include "dispatch_abi.h"

int ibex_try_call_coll_fast(
    VmState *vm,
    uint8_t *cage,
    uint32_t bid,
    uint64_t slow_this,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if ((bid == 211u || bid == 213u || bid == 222u)
        && slow_argc >= 1u
        && (slow_this & PTAG_MASK) == PTAG_OBJECT
        && ((slow_args[0] & PTAG_MASK) == PTAG_STRING || slow_args[0] < FIRST_TAG_BITS)) {
        /* Map.get/has & Set.has C fast path for 1-byte string & numeric keys (hashed + small linear) */
        const uint8_t *col = cage + (uint32_t)slow_this;
        uint64_t chdr; memcpy(&chdr, col, 8);
        uint32_t cmeta = (uint32_t)chdr;
        uint32_t expected_kind = (bid == 222u) ? CELL_SET : CELL_MAP;
        if (__builtin_expect((cmeta & 0xffu) == expected_kind, 1)) {
            uint32_t clive = (uint32_t)(chdr >> 32);
            if (clive == 0u) {
                *out_res = (bid == 211u) ? ETAG_UNDEFINED : ETAG_FALSE;
                return 1;
            }
            uint32_t ent_off, ht_off;
            memcpy(&ent_off, col + 12, 4);
            memcpy(&ht_off, col + 24, 4);
            if ((cmeta >> 16) == 0u && ent_off != 0u) {
                const uint8_t *ent = cage + ent_off;
                uint32_t ecap, elen; memcpy(&ecap, ent + 4, 4); memcpy(&elen, ent + 8, 4);
                if (elen > ecap) return 0;
                const uint32_t *eslots = (const uint32_t *)(ent + 16);
                uint32_t stride = (bid == 222u) ? 1u : 2u;
                if (slow_args[0] < FIRST_TAG_BITS) {
                    double kd = u64_to_f64(slow_args[0]);
                    int k_nan = (kd != kd);
                    if (ht_off != 0u) {
                        uint64_t bits = (kd == 0.0) ? 0ull : (k_nan ? CANONICAL_NAN_BITS : slow_args[0]);
                        uint32_t kh = (uint32_t)(bits ^ (bits >> 32));
                        kh ^= kh >> 16; kh *= 0x7feb352du; kh ^= kh >> 15; kh *= 0x846ca68bu; kh ^= kh >> 16;
                        const uint8_t *ht = cage + ht_off;
                        uint32_t ht_cap, hcap; memcpy(&ht_cap, ht + 4, 4); memcpy(&hcap, ht + 8, 4);
                        if (__builtin_expect(hcap > 0u && (hcap & (hcap - 1u)) == 0u && hcap <= ht_cap, 1)) {
                            const uint32_t *buckets = (const uint32_t *)(ht + 16);
                            uint32_t mask = hcap - 1u, pos = kh & mask;
                            for (uint32_t _p = 0; _p < hcap; _p++) {
                                uint32_t b = buckets[pos];
                                if (b == SV_EMPTY) {
                                    *out_res = (bid == 211u) ? ETAG_UNDEFINED : ETAG_FALSE;
                                    return 1;
                                }
                                if (b != 0xfffffffcu) {
                                    uint32_t eidx = (uint32_t)((int32_t)b >> 3);
                                    uint32_t e_ok = (bid == 211u) ? (eidx + 1u < elen) : (eidx < elen);
                                    if (e_ok) {
                                        uint32_t sv_k = eslots[eidx];
                                        if (sv_k != SV_EMPTY) {
                                            uint64_t ev = unpack_sv(cage, sv_k);
                                            if (ev < FIRST_TAG_BITS) {
                                                double ed = u64_to_f64(ev);
                                                if (k_nan ? (ed != ed) : (ed == kd)) {
                                                    *out_res = (bid == 211u) ? unpack_sv(cage, eslots[eidx + 1u]) : ETAG_TRUE;
                                                    return 1;
                                                }
                                            }
                                        }
                                    }
                                }
                                pos = (pos + 1u) & mask;
                            }
                            *out_res = (bid == 211u) ? ETAG_UNDEFINED : ETAG_FALSE;
                            return 1;
                        }
                    } else if (elen <= 16u) {
                        for (uint32_t _i = 0; _i + stride <= elen; _i += stride) {
                            uint32_t sv_k = eslots[_i];
                            if (sv_k != SV_EMPTY) {
                                uint64_t ev = unpack_sv(cage, sv_k);
                                if (ev < FIRST_TAG_BITS) {
                                    double ed = u64_to_f64(ev);
                                    if (k_nan ? (ed != ed) : (ed == kd)) {
                                        *out_res = (bid == 211u) ? unpack_sv(cage, eslots[_i + 1u]) : ETAG_TRUE;
                                        return 1;
                                    }
                                }
                            }
                        }
                        *out_res = (bid == 211u) ? ETAG_UNDEFINED : ETAG_FALSE;
                        return 1;
                    }
                } else {
                    uint32_t koff = (uint32_t)slow_args[0];
                    uint8_t *ks = cage + koff;
                    uint32_t kmeta; memcpy(&kmeta, ks, 4);
                    const uint8_t *kd; uint32_t klen, kb;
                    if ((kmeta & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, ks, kmeta, &kd, &klen, &kb) && klen <= 1024u) {
                        if (ht_off != 0u) {
                            uint32_t khash; memcpy(&khash, ks + 8, 4);
                            if (khash == 0u) {
                                uint32_t h = 0x811c9dc5u;
                                for (uint32_t _i = 0; _i < klen; _i++) { h ^= (uint32_t)kd[_i]; h *= 0x01000193u; }
                                khash = h;
                                if ((kmeta & 0xffu) == CELL_STRING_INLINE && (kmeta & FLAG_COW) == 0u && koff >= vm->nursery_start) memcpy(ks + 8, &khash, 4);
                            }
                            const uint8_t *ht = cage + ht_off;
                            uint32_t ht_cap, hcap; memcpy(&ht_cap, ht + 4, 4); memcpy(&hcap, ht + 8, 4);
                            if (__builtin_expect(hcap > 0u && (hcap & (hcap - 1u)) == 0u && hcap <= ht_cap, 1)) {
                                const uint32_t *buckets = (const uint32_t *)(ht + 16);
                                uint32_t mask = hcap - 1u, pos = khash & mask;
                                int fallback = 0;
                                for (uint32_t _p = 0; _p < hcap; _p++) {
                                    uint32_t b = buckets[pos];
                                    if (b == SV_EMPTY) {
                                        *out_res = (bid == 211u) ? ETAG_UNDEFINED : ETAG_FALSE;
                                        return 1;
                                    }
                                    if (b != 0xfffffffcu) {
                                        uint32_t eidx = (uint32_t)((int32_t)b >> 3);
                                        uint32_t e_ok = (bid == 211u) ? (eidx + 1u < elen) : (eidx < elen);
                                        if (e_ok) {
                                            int eq = str_key_eq_1b(vm, cage, eslots[eidx], koff, kd, klen, &fallback);
                                            if (fallback) break;
                                            if (eq) {
                                                *out_res = (bid == 211u) ? unpack_sv(cage, eslots[eidx + 1u]) : ETAG_TRUE;
                                                return 1;
                                            }
                                        }
                                    }
                                    pos = (pos + 1u) & mask;
                                }
                                if (!fallback) {
                                    *out_res = (bid == 211u) ? ETAG_UNDEFINED : ETAG_FALSE;
                                    return 1;
                                }
                            }
                        } else if (elen <= 16u) {
                            int fallback = 0;
                            for (uint32_t _i = 0; _i + stride <= elen; _i += stride) {
                                int eq = str_key_eq_1b(vm, cage, eslots[_i], koff, kd, klen, &fallback);
                                if (fallback) break;
                                if (eq) {
                                    *out_res = (bid == 211u) ? unpack_sv(cage, eslots[_i + 1u]) : ETAG_TRUE;
                                    return 1;
                                }
                            }
                            if (!fallback) {
                                *out_res = (bid == 211u) ? ETAG_UNDEFINED : ETAG_FALSE;
                                return 1;
                            }
                        }
                    }
                }
            }
        }
    } else if ((bid == 212u || bid == 221u) && slow_argc >= 1u
        && (slow_this & PTAG_MASK) == PTAG_OBJECT
        && ((slow_args[0] & PTAG_MASK) == PTAG_STRING || slow_args[0] < FIRST_TAG_BITS)) {
        /* Map.set(212) / Set.add(221) C fast path for 1-byte string & numeric keys (update + in-capacity append) */
        uint32_t col_off = (uint32_t)slow_this;
        uint8_t *col = cage + col_off;
        uint64_t chdr; memcpy(&chdr, col, 8);
        uint32_t cmeta = (uint32_t)chdr, clive = (uint32_t)(chdr >> 32);
        uint32_t is_map = (bid == 212u);
        if (__builtin_expect((cmeta & 0xffu) == (is_map ? CELL_MAP : CELL_SET) && (cmeta >> 16) == 0u, 1)) {
            uint32_t ent_off, ht_off;
            memcpy(&ent_off, col + 12, 4); memcpy(&ht_off, col + 24, 4);
            uint32_t key_sv, val_sv = SV_UNDEFINED;
            uint64_t kv = slow_args[0];
            if (kv < FIRST_TAG_BITS && u64_to_f64(kv) == 0.0) kv = 0ull; /* SameValueZero: -0 -> +0 */
            int ok_sv = pack_sv_noalloc(kv, &key_sv)
                && (!is_map || pack_sv_noalloc(slow_argc >= 2u ? slow_args[1] : ETAG_UNDEFINED, &val_sv));
            if (ent_off != 0u && ok_sv) {
                uint8_t *ent = cage + ent_off;
                uint32_t ecap, elen; memcpy(&ecap, ent + 4, 4); memcpy(&elen, ent + 8, 4);
                uint32_t *eslots = (uint32_t *)(ent + 16);
                uint32_t stride = is_map ? 2u : 1u;
                int is_num = (kv < FIRST_TAG_BITS);
                uint32_t khash = 0u, koff = 0u, klen = 0u;
                const uint8_t *kd_ptr = NULL; double kd = 0.0; int k_nan = 0, key_ok = 1;
                if (is_num) {
                    kd = u64_to_f64(kv); k_nan = (kd != kd);
                    uint64_t bits = k_nan ? CANONICAL_NAN_BITS : kv;
                    khash = (uint32_t)(bits ^ (bits >> 32));
                    khash ^= khash >> 16; khash *= 0x7feb352du; khash ^= khash >> 15; khash *= 0x846ca68bu; khash ^= khash >> 16;
                } else {
                    koff = (uint32_t)kv;
                    uint8_t *ks = cage + koff;
                    uint32_t kmeta; memcpy(&kmeta, ks, 4);
                    uint32_t kb;
                    if ((kmeta & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, ks, kmeta, &kd_ptr, &klen, &kb) && klen <= 1024u) {
                        if (ht_off != 0u) {
                            memcpy(&khash, ks + 8, 4);
                            if (khash == 0u) {
                                uint32_t h = 0x811c9dc5u;
                                for (uint32_t _i = 0; _i < klen; _i++) { h ^= (uint32_t)kd_ptr[_i]; h *= 0x01000193u; }
                                khash = h;
                                if ((kmeta & 0xffu) == CELL_STRING_INLINE && (kmeta & FLAG_COW) == 0u && koff >= vm->nursery_start) memcpy(ks + 8, &khash, 4);
                            }
                        }
                    } else key_ok = 0;
                }
                if (key_ok && elen <= ecap) {
                    if (ht_off != 0u) {
                        uint8_t *ht = cage + ht_off;
                        uint32_t ht_cap, hcap, hused; memcpy(&ht_cap, ht + 4, 4); memcpy(&hcap, ht + 8, 4); memcpy(&hused, ht + 12, 4);
                        if (__builtin_expect(hcap > 0u && (hcap & (hcap - 1u)) == 0u && hcap <= ht_cap, 1)) {
                            uint32_t *buckets = (uint32_t *)(ht + 16);
                            uint32_t mask = hcap - 1u, pos = khash & mask, ins_pos = hcap;
                            int fallback = 0, found = 0; uint32_t found_idx = 0u;
                            for (uint32_t _p = 0; _p < hcap; _p++) {
                                uint32_t b = buckets[pos];
                                if (b == SV_EMPTY) { if (ins_pos == hcap) ins_pos = pos; break; }
                                if (b == 0xfffffffcu) { if (ins_pos == hcap) ins_pos = pos; }
                                else {
                                    uint32_t eidx = (uint32_t)((int32_t)b >> 3);
                                    uint32_t e_ok = is_map ? (eidx + 1u < elen) : (eidx < elen);
                                    if (e_ok) {
                                        int eq = 0;
                                        if (is_num) {
                                            uint32_t sv_k = eslots[eidx];
                                            if (sv_k != SV_EMPTY) {
                                                uint64_t ev = unpack_sv(cage, sv_k);
                                                if (ev < FIRST_TAG_BITS) { double ed = u64_to_f64(ev); eq = k_nan ? (ed != ed) : (ed == kd); }
                                            }
                                        } else {
                                            eq = str_key_eq_1b(vm, cage, eslots[eidx], koff, kd_ptr, klen, &fallback);
                                            if (fallback) break;
                                        }
                                        if (eq) { found = 1; found_idx = eidx; break; }
                                    }
                                }
                                pos = (pos + 1u) & mask;
                            }
                            if (!fallback) {
                                if (found) {
                                    if (is_map) {
                                        eslots[found_idx + 1u] = val_sv;
                                        check_write_barrier(vm, cage, ent_off, val_sv);
                                    }
                                    *out_res = slow_this; return 1;
                                } else if (ins_pos < hcap && elen + stride <= ecap && (hused + 1u) * 4u < hcap * 3u) {
                                    eslots[elen] = key_sv;
                                    check_write_barrier(vm, cage, ent_off, key_sv);
                                    if (is_map) { eslots[elen + 1u] = val_sv; check_write_barrier(vm, cage, ent_off, val_sv); }
                                    uint32_t nelen = elen + stride, nlive = clive + 1u;
                                    memcpy(ent + 8, &nelen, 4); memcpy(col + 4, &nlive, 4);
                                    if (buckets[ins_pos] == SV_EMPTY) { uint32_t nu = hused + 1u; memcpy(ht + 12, &nu, 4); }
                                    buckets[ins_pos] = (elen << 3) | STAG_SMI;
                                    *out_res = slow_this; return 1;
                                }
                            }
                        }
                    } else if (elen <= 16u) {
                        int fallback = 0, found = 0; uint32_t found_idx = 0u;
                        for (uint32_t _i = 0; _i + stride <= elen; _i += stride) {
                            int eq = 0;
                            if (is_num) {
                                uint32_t sv_k = eslots[_i];
                                if (sv_k != SV_EMPTY) {
                                    uint64_t ev = unpack_sv(cage, sv_k);
                                    if (ev < FIRST_TAG_BITS) { double ed = u64_to_f64(ev); eq = k_nan ? (ed != ed) : (ed == kd); }
                                }
                            } else {
                                eq = str_key_eq_1b(vm, cage, eslots[_i], koff, kd_ptr, klen, &fallback);
                                if (fallback) break;
                            }
                            if (eq) { found = 1; found_idx = _i; break; }
                        }
                        if (!fallback) {
                            if (found) {
                                if (is_map) { eslots[found_idx + 1u] = val_sv; check_write_barrier(vm, cage, ent_off, val_sv); }
                                *out_res = slow_this; return 1;
                            } else if (clive < 3u && elen + stride <= ecap) {
                                eslots[elen] = key_sv;
                                check_write_barrier(vm, cage, ent_off, key_sv);
                                if (is_map) { eslots[elen + 1u] = val_sv; check_write_barrier(vm, cage, ent_off, val_sv); }
                                uint32_t nelen = elen + stride, nlive = clive + 1u;
                                memcpy(ent + 8, &nelen, 4); memcpy(col + 4, &nlive, 4);
                                *out_res = slow_this; return 1;
                            }
                        }
                    }
                }
            }
        }
    } else if (bid == 231u && slow_argc >= 1u && (slow_this & PTAG_MASK) == PTAG_OBJECT) {
        /* WeakMap.prototype.get(obj) C fast path for small tables (<= 32 slots) */
        const uint8_t *col = cage + (uint32_t)slow_this;
        uint64_t chdr; memcpy(&chdr, col, 8);
        if (__builtin_expect(((uint32_t)chdr & 0xffu) == CELL_WEAKMAP, 1)) {
            if ((slow_args[0] & PTAG_MASK) != PTAG_OBJECT && (slow_args[0] & ETAG_MASK) != ETAG_SYMBOL) {
                *out_res = ETAG_UNDEFINED; return 1;
            }
            if ((slow_args[0] & PTAG_MASK) == PTAG_OBJECT) {
                uint32_t ent_off; memcpy(&ent_off, col + 12, 4);
                if (ent_off == 0u) { *out_res = ETAG_UNDEFINED; return 1; }
                const uint8_t *ent = cage + ent_off;
                uint32_t ecap, elen; memcpy(&ecap, ent + 4, 4); memcpy(&elen, ent + 8, 4);
                if (elen <= 32u && elen <= ecap) {
                    const uint32_t *eslots = (const uint32_t *)(ent + 16);
                    uint32_t ksv = (uint32_t)slow_args[0];
                    for (uint32_t _i = 0; _i + 2u <= elen; _i += 2u) {
                        if (eslots[_i] == ksv) { *out_res = unpack_sv(cage, eslots[_i + 1u]); return 1; }
                    }
                    *out_res = ETAG_UNDEFINED; return 1;
                }
            }
        }
    } else if ((bid == 217u || bid == 218u || bid == 219u || bid == 226u || bid == 283u)
        && !vm->gc_stress && vm->iter_obj_shape != 0u
        && (slow_this & PTAG_MASK) == PTAG_OBJECT && vm->nursery_ptr + 32u <= vm->nursery_end) {
        /* Fast C iterator creation: Map.{keys,values,entries}, Set.values, Array.values */
        const uint8_t *tgt = cage + (uint32_t)slow_this;
        uint32_t tmeta; memcpy(&tmeta, tgt, 4);
        uint32_t tk = tmeta & 0xffu;
        uint32_t ikind = 255u, ep = 0u, iproto = 0u;
        if (bid == 283u && tk == CELL_ARRAY) { ikind = 0u; iproto = vm->iter_protos[0]; }
        else if (bid == 217u && tk == CELL_MAP) { ikind = 4u; iproto = vm->iter_protos[1]; memcpy(&ep, tgt + 20, 4); ep &= 0x0fffffffu; }
        else if (bid == 218u && tk == CELL_MAP) { ikind = 5u; iproto = vm->iter_protos[1]; memcpy(&ep, tgt + 20, 4); ep &= 0x0fffffffu; }
        else if (bid == 219u && tk == CELL_MAP) { ikind = 6u; iproto = vm->iter_protos[1]; memcpy(&ep, tgt + 20, 4); ep &= 0x0fffffffu; }
        else if (bid == 226u && tk == CELL_SET) { ikind = 7u; iproto = vm->iter_protos[2]; memcpy(&ep, tgt + 20, 4); ep &= 0x0fffffffu; }
        if (ikind != 255u && iproto != 0u) {
            uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + 32u;
            uint8_t *io = cage + off;
            uint64_t w0 = (uint64_t)(CELL_OBJECT | (4u << 16)) | ((uint64_t)vm->iter_obj_shape << 32);
            uint64_t w1 = ((uint64_t)iproto) << 32;
            uint32_t s0 = (uint32_t)slow_this, s1 = STAG_SMI, s2 = (ikind << 3) | STAG_SMI, s3 = (ep << 3) | STAG_SMI;
            uint64_t w2 = (uint64_t)s0 | ((uint64_t)s1 << 32);
            uint64_t w3 = (uint64_t)s2 | ((uint64_t)s3 << 32);
            memcpy(io, &w0, 8); memcpy(io + 8, &w1, 8); memcpy(io + 16, &w2, 8); memcpy(io + 24, &w3, 8);
            *out_res = PTAG_OBJECT | (uint64_t)off;
            return 1;
        }
    } else if (bid == 409u && !vm->gc_stress
        && vm->iter_obj_shape != 0u && vm->iter_result_shape != 0u
        && (slow_this & PTAG_MASK) == PTAG_OBJECT
        && vm->nursery_ptr + 24u <= vm->nursery_end) {
        /* IteratorNext(409) C fast path for ArrayValues/MapKeys/MapValues/MapEntries/SetValues & exhausted */
        uint8_t *it = cage + (uint32_t)slow_this;
        uint64_t ihdr; memcpy(&ihdr, it, 8);
        if (__builtin_expect(((uint32_t)ihdr & 0xffu) == CELL_OBJECT
            && (uint32_t)(ihdr >> 32) == vm->iter_obj_shape, 1)) {
            uint32_t *isl = (uint32_t *)(it + 16);
            uint32_t kind_sv = isl[2];
            if ((kind_sv & 7u) == STAG_SMI) {
                int32_t kind_raw = (int32_t)kind_sv >> 3;
                uint32_t res_val_sv = SV_UNDEFINED, res_done_sv = SV_TRUE;
                int handled = 0;
                if ((kind_raw & 256) != 0) {
                    handled = 1;
                } else if (kind_raw == 0) {
                    uint32_t tgt_sv = isl[0];
                    if ((tgt_sv & 7u) == STAG_OBJECT) {
                        const uint8_t *arr = cage + (tgt_sv & ~7u);
                        uint64_t ahdr; memcpy(&ahdr, arr, 8);
                        uint32_t ameta = (uint32_t)ahdr, alen = (uint32_t)(ahdr >> 32);
                        uint32_t st_off, props; memcpy(&st_off, arr + 12, 4); memcpy(&props, arr + 16, 4);
                        if ((ameta & 0xffu) == CELL_ARRAY && props == 0u && (ameta >> 16) <= 1u) {
                            uint32_t idx = ((isl[1] & 7u) == STAG_SMI) ? (uint32_t)((int32_t)isl[1] >> 3) : 0u;
                            if (idx >= alen) {
                                isl[2] = (256u << 3) | STAG_SMI; isl[0] = SV_UNDEFINED; handled = 1;
                            } else if (st_off != 0u) {
                                const uint8_t *st = cage + st_off;
                                uint32_t st_len; memcpy(&st_len, st + 8, 4);
                                if (idx < st_len) {
                                    if ((ameta >> 16) == 0u) {
                                        double dv; memcpy(&dv, st + 16 + (size_t)idx * 8u, 8);
                                        if (pack_sv_noalloc(f64_to_u64(dv), &res_val_sv)) {
                                            res_done_sv = SV_FALSE; isl[1] = ((idx + 1u) << 3) | STAG_SMI; handled = 1;
                                        }
                                    } else {
                                        uint32_t sv; memcpy(&sv, st + 16 + (size_t)idx * 4u, 4);
                                        if (sv != SV_EMPTY) {
                                            res_val_sv = sv; res_done_sv = SV_FALSE;
                                            isl[1] = ((idx + 1u) << 3) | STAG_SMI; handled = 1;
                                        }
                                    }
                                }
                            }
                        }
                    }
                } else if (kind_raw == 4 || kind_raw == 5 || kind_raw == 6 || kind_raw == 7) {
                    uint32_t tgt_sv = isl[0];
                    if ((tgt_sv & 7u) == STAG_OBJECT && (kind_raw != 6 || vm->nursery_ptr + 72u <= vm->nursery_end)) {
                        const uint8_t *col = cage + (tgt_sv & ~7u);
                        uint32_t cmeta; memcpy(&cmeta, col, 4);
                        uint32_t exp_kind = (kind_raw == 7) ? CELL_SET : CELL_MAP;
                        if ((cmeta & 0xffu) != exp_kind) return 0;
                        uint32_t ent_off, cur_ep;
                        memcpy(&ent_off, col + 12, 4);
                        memcpy(&cur_ep, col + 20, 4);
                        cur_ep &= 0x0fffffffu;
                        uint32_t idx = ((isl[1] & 7u) == STAG_SMI) ? (uint32_t)((int32_t)isl[1] >> 3) : 0u;
                        uint32_t it_ep = ((isl[3] & 7u) == STAG_SMI) ? (uint32_t)((int32_t)isl[3] >> 3) : 0u;
                        if (cur_ep != it_ep) { idx = 0u; it_ep = cur_ep; }
                        uint32_t stride = (kind_raw == 7) ? 1u : 2u;
                        uint32_t found = 0u;
                        if (ent_off != 0u) {
                            const uint8_t *ent = cage + ent_off;
                            uint32_t ecap, elen; memcpy(&ecap, ent + 4, 4); memcpy(&elen, ent + 8, 4);
                            if (elen > ecap) return 0;
                            const uint32_t *eslots = (const uint32_t *)(ent + 16);
                            uint32_t skips = 0u;
                            if (idx <= elen / stride) {
                                for (uint32_t i = idx * stride; i + stride <= elen; i += stride) {
                                    if (eslots[i] != SV_EMPTY) {
                                        if (kind_raw == 6) {
                                            uint32_t sv_off = vm->nursery_ptr, ar_off = sv_off + 24u;
                                            vm->nursery_ptr = ar_off + 24u;
                                            uint8_t *sva = cage + sv_off, *ar = cage + ar_off;
                                            uint64_t sh0 = (uint64_t)CELL_SV_ARRAY | (2ull << 32), sh1 = 2ull;
                                            uint64_t sh2 = (uint64_t)eslots[i] | ((uint64_t)eslots[i + 1u] << 32);
                                            memcpy(sva, &sh0, 8); memcpy(sva + 8, &sh1, 8); memcpy(sva + 16, &sh2, 8);
                                            uint64_t ah0 = (uint64_t)(CELL_ARRAY | (1u << 16)) | (2ull << 32);
                                            uint64_t ah1 = (uint64_t)vm->array_proto | ((uint64_t)sv_off << 32);
                                            uint64_t ah2 = ((uint64_t)vm->empty_shape_id) << 32;
                                            memcpy(ar, &ah0, 8); memcpy(ar + 8, &ah1, 8); memcpy(ar + 16, &ah2, 8);
                                            res_val_sv = ar_off;
                                        } else {
                                            res_val_sv = (kind_raw == 5) ? eslots[i + 1u] : eslots[i];
                                        }
                                        res_done_sv = SV_FALSE;
                                        uint32_t ni = i / stride + 1u;
                                        isl[1] = (ni << 3) | STAG_SMI;
                                        isl[3] = (it_ep << 3) | STAG_SMI;
                                        found = 1u;
                                        break;
                                    }
                                    /* Bail out to fuel-metered Rust slow path on dense tombstone runs. */
                                    if (++skips > 64u) return 0;
                                }
                            }
                        }
                        if (!found) isl[2] = ((uint32_t)(kind_raw | 256) << 3) | STAG_SMI;
                        handled = 1;
                    }
                }
                if (handled) {
                    uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + 24u;
                    uint8_t *ro = cage + off;
                    uint64_t w0 = (uint64_t)(CELL_OBJECT | (2u << 16)) | ((uint64_t)vm->iter_result_shape << 32);
                    uint64_t w1 = ((uint64_t)vm->object_proto) << 32;
                    uint64_t w2 = (uint64_t)res_val_sv | ((uint64_t)res_done_sv << 32);
                    memcpy(ro, &w0, 8); memcpy(ro + 8, &w1, 8); memcpy(ro + 16, &w2, 8);
                    *out_res = PTAG_OBJECT | (uint64_t)off;
                    return 1;
                }
            }
        }
    }
    return 0;
}
