/*
 * Out-of-line zero-GC-safepoint C fast paths for Map/Set/WeakMap and Iterators.
 * Compiled alongside dispatch.c and dispatch_native.c.
 */

#include "dispatch_abi.h"
#include "dispatch_fast_inline.h"

extern int ibex_try_call_coll_obj_fast(VmState *vm, uint8_t *cage, uint32_t bid, uint64_t slow_this, const uint64_t *slow_args, uint32_t slow_argc, uint64_t *out_res);
extern int ibex_try_call_builtin_extra2(VmState *vm, uint8_t *cage, uint32_t bid, const uint64_t *args, uint32_t argc, uint64_t *out_val);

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
            uint32_t ent_off, ht_off, cpad;
            memcpy(&ent_off, col + 12, 4);
            memcpy(&ht_off, col + 24, 4);
            memcpy(&cpad, col + 28, 4);
            if (cpad != 0u && cpad != vm->proto_epoch) return 0;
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
            uint32_t ent_off, ht_off, cpad;
            memcpy(&ent_off, col + 12, 4); memcpy(&ht_off, col + 24, 4); memcpy(&cpad, col + 28, 4);
            if (cpad != 0u && cpad != vm->proto_epoch) return 0;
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
                                } else if (ibex_try_coll_grow_and_insert_fast(vm, cage, col_off, is_map, key_sv, val_sv, khash)) {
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
                            } else if (ibex_try_coll_grow_and_insert_fast(vm, cage, col_off, is_map, key_sv, val_sv, 0u)) {
                                *out_res = slow_this; return 1;
                            }
                        }
                    }
                }
            }
        }
    } else if ((bid == 214u || bid == 223u) && slow_argc >= 1u
        && (slow_this & PTAG_MASK) == PTAG_OBJECT
        && ((slow_args[0] & PTAG_MASK) == PTAG_STRING || slow_args[0] < FIRST_TAG_BITS)) {
        /* Map.delete(214) / Set.delete(223) C fast path for 1-byte string & numeric keys */
        uint8_t *col = cage + (uint32_t)slow_this;
        uint64_t chdr; memcpy(&chdr, col, 8);
        uint32_t cmeta = (uint32_t)chdr, clive = (uint32_t)(chdr >> 32);
        uint32_t is_map = (bid == 214u);
        if (__builtin_expect((cmeta & 0xffu) == (is_map ? CELL_MAP : CELL_SET) && (cmeta >> 16) == 0u, 1)) {
            if (clive == 0u) { *out_res = ETAG_FALSE; return 1; }
            uint32_t ent_off, ht_off, cpad;
            memcpy(&ent_off, col + 12, 4); memcpy(&ht_off, col + 24, 4); memcpy(&cpad, col + 28, 4);
            if (cpad != 0u && cpad != vm->proto_epoch) return 0;
            if (ent_off != 0u) {
                uint8_t *ent = cage + ent_off;
                uint32_t ecap, elen; memcpy(&ecap, ent + 4, 4); memcpy(&elen, ent + 8, 4);
                if (elen <= ecap) {
                uint32_t *eslots = (uint32_t *)(ent + 16);
                uint32_t stride = is_map ? 2u : 1u;
                int is_num = (slow_args[0] < FIRST_TAG_BITS);
                double kd = 0.0; int k_nan = 0; uint32_t khash = 0u, koff = 0u, klen = 0u;
                const uint8_t *kd_ptr = NULL; int key_ok = 1;
                if (is_num) {
                    kd = u64_to_f64(slow_args[0]); k_nan = (kd != kd);
                    uint64_t norm = (kd == 0.0) ? 0ull : (k_nan ? CANONICAL_NAN_BITS : slow_args[0]);
                    uint32_t kh = (uint32_t)(norm ^ (norm >> 32));
                    kh ^= kh >> 16; kh *= 0x7feb352du; kh ^= kh >> 15; kh *= 0x846ca68bu; kh ^= kh >> 16;
                    khash = kh;
                } else {
                    koff = (uint32_t)slow_args[0]; uint8_t *ks = cage + koff;
                    uint32_t kmeta; memcpy(&kmeta, ks, 4); uint32_t kb;
                    if ((kmeta & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, ks, kmeta, &kd_ptr, &klen, &kb) && klen <= 1024u) {
                        memcpy(&khash, ks + 8, 4);
                        if (khash == 0u) {
                            uint32_t h = 0x811c9dc5u;
                            for (uint32_t _i = 0; _i < klen; _i++) { h ^= (uint32_t)kd_ptr[_i]; h *= 0x01000193u; }
                            khash = h;
                            if ((kmeta & 0xffu) == CELL_STRING_INLINE && (kmeta & FLAG_COW) == 0u && koff >= vm->nursery_start) memcpy(ks + 8, &khash, 4);
                        }
                    } else key_ok = 0;
                }
                if (key_ok) {
                    if (ht_off != 0u) {
                        uint8_t *ht = cage + ht_off;
                        uint32_t ht_cap, hcap; memcpy(&ht_cap, ht + 4, 4); memcpy(&hcap, ht + 8, 4);
                        if (__builtin_expect(hcap > 0u && (hcap & (hcap - 1u)) == 0u && hcap <= ht_cap, 1)) {
                            uint32_t *buckets = (uint32_t *)(ht + 16);
                            uint32_t mask = hcap - 1u, pos = khash & mask; int fb = 0;
                            for (uint32_t _p = 0; _p < hcap; _p++) {
                                uint32_t b = buckets[pos];
                                if (b == SV_EMPTY) { *out_res = ETAG_FALSE; return 1; }
                                if (b != 0xfffffffcu && (int32_t)b >= 0) {
                                    uint32_t eidx = (uint32_t)((int32_t)b >> 3);
                                    if (eidx <= elen && elen - eidx >= stride) {
                                        int eq = 0;
                                        if (is_num) {
                                            uint32_t sv_k = eslots[eidx];
                                            if (sv_k != SV_EMPTY) {
                                                uint64_t ev = unpack_sv(cage, sv_k);
                                                if (ev < FIRST_TAG_BITS) { double ed = u64_to_f64(ev); eq = k_nan ? (ed != ed) : (ed == kd); }
                                            }
                                        } else {
                                            eq = str_key_eq_1b(vm, cage, eslots[eidx], koff, kd_ptr, klen, &fb);
                                            if (fb) break;
                                        }
                                        if (eq) {
                                            buckets[pos] = 0xfffffffcu;
                                            eslots[eidx] = SV_EMPTY;
                                            if (is_map) eslots[eidx + 1u] = SV_EMPTY;
                                            uint32_t nlive = clive - 1u; memcpy(col + 4, &nlive, 4);
                                            *out_res = ETAG_TRUE; return 1;
                                        }
                                    }
                                }
                                pos = (pos + 1u) & mask;
                            }
                            if (!fb) { *out_res = ETAG_FALSE; return 1; }
                        }
                    } else if (elen <= 16u) {
                        int fb = 0;
                        for (uint32_t _i = 0; _i + stride <= elen; _i += stride) {
                            int eq = 0;
                            if (is_num) {
                                uint32_t sv_k = eslots[_i];
                                if (sv_k != SV_EMPTY) {
                                    uint64_t ev = unpack_sv(cage, sv_k);
                                    if (ev < FIRST_TAG_BITS) { double ed = u64_to_f64(ev); eq = k_nan ? (ed != ed) : (ed == kd); }
                                }
                            } else {
                                eq = str_key_eq_1b(vm, cage, eslots[_i], koff, kd_ptr, klen, &fb);
                                if (fb) break;
                            }
                            if (eq) {
                                eslots[_i] = SV_EMPTY;
                                if (is_map) eslots[_i + 1u] = SV_EMPTY;
                                uint32_t nlive = clive - 1u; memcpy(col + 4, &nlive, 4);
                                *out_res = ETAG_TRUE; return 1;
                            }
                        }
                        if (!fb) { *out_res = ETAG_FALSE; return 1; }
                    }
                }
                }
            }
        }
    } else if (((bid >= 211u && bid <= 214u) || (bid >= 221u && bid <= 223u))
        && slow_argc >= 1u && (slow_args[0] & PTAG_MASK) == PTAG_OBJECT) {
        return ibex_try_call_coll_obj_fast(vm, cage, bid, slow_this, slow_args, slow_argc, out_res);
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
                                        uint64_t dv_u64 = f64_to_u64(dv);
                                        if (pack_sv_noalloc(dv_u64, &res_val_sv)
                                            || (vm->nursery_ptr + 40u <= vm->nursery_end
                                                && try_pack_sv_fast(vm, cage, dv_u64, &res_val_sv))) {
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

/* Shared out-of-line C fast path for OP_ADD string concatenation (1B/2B str+str and str+i32/i32+str). */
int ibex_try_add_str_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t a,
    uint64_t b,
    uint64_t *out_val
) {
    if (__builtin_expect(vm->gc_stress != 0u, 0)) return 0;
    int a_str = ((a & PTAG_MASK) == PTAG_STRING);
    int b_str = ((b & PTAG_MASK) == PTAG_STRING);
    if (__builtin_expect(a_str && b_str, 1)) {
        const uint8_t *pa = cage + (uint32_t)a, *pb = cage + (uint32_t)b;
        uint32_t ma, mb;
        memcpy(&ma, pa, 4);
        memcpy(&mb, pb, 4);
        const uint8_t *da, *db;
        uint32_t ua, ba, ub, bb;
        if (!str_raw_view(vm, cage, pa, ma, &da, &ua, &ba)
            || !str_raw_view(vm, cage, pb, mb, &db, &ub, &bb)) {
            return 0;
        }
        if (ua == 0u) { *out_val = b; return 1; }
        if (ub == 0u) { *out_val = a; return 1; }
        uint32_t tot = ua + ub;
        /* O(1) in-place tail-append on active mutable StringExternalCell tip (zero Rust FFI).
         * @ref LLP 0007.015#23-zero-ffi-c-external-string-tail-append-tip-cache-abirs-dispatch_abih-dispatch_collc-string_opsrs-vmrs-realm_templaters — C external-string tail-append tip
         */
        if ((ma & 0xffu) == CELL_STRING_EXT
            && (ma & (FLAG_EXTERNAL | FLAG_COW | FLAG_HOST_ARENA)) == FLAG_EXTERNAL) {
            uint32_t a_ext, a_ept, a_blen;
            memcpy(&a_ext, pa + 12, 4);
            memcpy(&a_ept, pa + 16, 4);
            memcpy(&a_blen, pa + 24, 4);
            uint32_t a2 = ma & FLAG_TWO_BYTE, b2 = mb & FLAG_TWO_BYTE;
            uint32_t bk = mb & 0xffu;
            int b_no_alias = (bk == CELL_STRING_INLINE);
            if (!b_no_alias && bk == CELL_STRING_SLICE) {
                uint32_t par_off; memcpy(&par_off, pb + 20, 4);
                if (par_off != 0u) {
                    const uint8_t *par = cage + par_off;
                    uint32_t pmeta; memcpy(&pmeta, par, 4);
                    if ((pmeta & 0xffu) == CELL_STRING_INLINE) {
                        b_no_alias = 1;
                    } else if ((pmeta & 0xffu) == CELL_STRING_EXT) {
                        uint32_t p_ext; memcpy(&p_ext, par + 12, 4);
                        b_no_alias = (p_ext != a_ext);
                    }
                }
            }
            if (b_no_alias && vm->str_append_base != NULL && a_ext == vm->str_append_ext_id
                && a_ept == vm->str_append_ept_handle && a_blen == vm->str_append_used
                && (!b2 || a2) && vm->nursery_end >= vm->nursery_ptr && vm->nursery_end - vm->nursery_ptr >= 32u) {
                uint32_t add_bytes = a2 ? (ub * 2u) : ub;
                uint32_t new_used = a_blen + add_bytes;
                if (new_used >= a_blen && new_used <= vm->str_append_cap && tot <= 0x3fffffffu) {
                    uint8_t *dst_buf = vm->str_append_base + a_blen;
                    if (!a2 || b2) {
                        memcpy(dst_buf, db, add_bytes);
                    } else {
                        for (uint32_t _i = 0; _i < ub; _i++) {
                            uint16_t v16 = (uint16_t)db[_i];
                            memcpy(dst_buf + (size_t)_i * 2u, &v16, 2);
                        }
                    }
                    vm->str_append_used = new_used;
                    uint32_t off = vm->nursery_ptr;
                    vm->nursery_ptr = off + 32u;
                    uint8_t *nc = cage + off;
                    uint64_t w0 = (uint64_t)(CELL_STRING_EXT | FLAG_EXTERNAL | a2) | ((uint64_t)tot << 32);
                    uint64_t w1 = ((uint64_t)a_ext) << 32;
                    uint64_t w2 = (uint64_t)vm->str_append_ept_handle;
                    uint64_t w3 = (uint64_t)new_used;
                    memcpy(nc, &w0, 8); memcpy(nc + 8, &w1, 8); memcpy(nc + 16, &w2, 8); memcpy(nc + 24, &w3, 8);
                    *out_val = PTAG_STRING | (uint64_t)off;
                    return 1;
                }
            }
        }
        if (tot > 1024u) return 0;
        uint32_t a2 = ma & FLAG_TWO_BYTE, b2 = mb & FLAG_TWO_BYTE;
        if (__builtin_expect((a2 | b2) == 0u, 1)) {
            uint32_t sz = (16u + tot + 7u) & ~7u;
            if (__builtin_expect(vm->nursery_ptr + sz > vm->nursery_end, 0)) return 0;
            uint32_t off = vm->nursery_ptr;
            vm->nursery_ptr = off + sz;
            uint8_t *dst = cage + off;
            uint64_t hdr0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)tot << 32);
            uint64_t hdr1 = (uint64_t)tot << 32;
            memcpy(dst, &hdr0, 8);
            memcpy(dst + 8, &hdr1, 8);
            memcpy(dst + 16, da, ua);
            memcpy(dst + 16 + ua, db, ub);
            *out_val = PTAG_STRING | (uint64_t)off;
            return 1;
        }
        uint32_t blen = tot * 2u;
        uint32_t sz = (16u + blen + 7u) & ~7u;
        if (__builtin_expect(vm->nursery_ptr + sz > vm->nursery_end, 0)) return 0;
        uint32_t off = vm->nursery_ptr;
        vm->nursery_ptr = off + sz;
        uint8_t *dst = cage + off;
        uint64_t hdr0 = (uint64_t)(CELL_STRING_INLINE | FLAG_TWO_BYTE) | ((uint64_t)tot << 32);
        uint64_t hdr1 = (uint64_t)blen << 32;
        memcpy(dst, &hdr0, 8);
        memcpy(dst + 8, &hdr1, 8);
        uint16_t *out16 = (uint16_t *)(dst + 16);
        if (a2) memcpy(out16, da, ba);
        else { for (uint32_t _i = 0; _i < ua; _i++) out16[_i] = (uint16_t)da[_i]; }
        if (b2) memcpy(out16 + ua, db, bb);
        else { for (uint32_t _i = 0; _i < ub; _i++) out16[ua + _i] = (uint16_t)db[_i]; }
        *out_val = PTAG_STRING | (uint64_t)off;
        return 1;
    }
    if (a_str ^ b_str) {
        uint64_t sv = a_str ? a : b;
        uint64_t nv = a_str ? b : a;
        if (nv < FIRST_TAG_BITS) {
            double d = u64_to_f64(nv);
            if (d >= -2147483648.0 && d <= 2147483647.0 && (double)(int32_t)d == d) {
                int32_t iv = (int32_t)d;
                const uint8_t *ps = cage + (uint32_t)sv;
                uint32_t ms; memcpy(&ms, ps, 4);
                const uint8_t *sd; uint32_t us, bs;
                if ((ms & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, ps, ms, &sd, &us, &bs) && us <= 1000u) {
                    char nbuf[12];
                    uint32_t pos = 12u;
                    uint32_t n = (iv < 0) ? (uint32_t)(-(int64_t)iv) : (uint32_t)iv;
                    do { nbuf[--pos] = (char)('0' + (n % 10u)); n /= 10u; } while (n != 0u);
                    if (iv < 0) nbuf[--pos] = '-';
                    uint32_t nlen = 12u - pos;
                    uint32_t tot = us + nlen;
                    uint32_t sz = (16u + tot + 7u) & ~7u;
                    if (__builtin_expect(vm->nursery_ptr + sz <= vm->nursery_end, 1)) {
                        uint32_t off = vm->nursery_ptr;
                        vm->nursery_ptr = off + sz;
                        uint8_t *dst = cage + off;
                        uint64_t hdr0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)tot << 32);
                        uint64_t hdr1 = (uint64_t)tot << 32;
                        memcpy(dst, &hdr0, 8);
                        memcpy(dst + 8, &hdr1, 8);
                        uint8_t *out = dst + 16;
                        if (a_str) {
                            if (us > 0u) memcpy(out, sd, us);
                            memcpy(out + us, nbuf + pos, nlen);
                        } else {
                            memcpy(out, nbuf + pos, nlen);
                            if (us > 0u) memcpy(out + nlen, sd, us);
                        }
                        *out_val = PTAG_STRING | (uint64_t)off;
                        return 1;
                    }
                }
            }
        }
    }
    return 0;
}

/* Shared C fast path for RegExpLitTest (410) using regexp_ctor_cache + RegExpFastEntry. */
int ibex_try_regexp_lit_test_fast(
    const VmState *vm,
    const uint8_t *cage,
    uint64_t pat_v,
    uint64_t flg_v,
    uint64_t inp_v,
    uint64_t *out_val
) {
    if (vm->fuel_remaining_u64 != UINT64_MAX
        || vm->regexp_replace_valid_epoch != vm->proto_epoch
        || (pat_v & PTAG_MASK) != PTAG_STRING
        || ((flg_v & PTAG_MASK) != PTAG_STRING && flg_v != ETAG_UNDEFINED)
        || (inp_v & PTAG_MASK) != PTAG_STRING) {
        return 0;
    }
    uint32_t pat = (uint32_t)pat_v;
    uint32_t flg = (flg_v == ETAG_UNDEFINED) ? 0u : (uint32_t)flg_v;
    const RegExpCtorEntry *re_e = &vm->regexp_ctor_cache[(((pat >> 3) * 2654435761u) ^ ((flg >> 3) * 40503u)) & 255u];
    if (re_e->pat_str != pat || re_e->flags_str != flg || re_e->src_str == 0u) return 0;
    if ((re_e->flags & (1u | 32u)) != 0u || re_e->compiled_id >= vm->num_regexp_fast) return 0;
    const RegExpFastEntry *fe = &vm->regexp_fast[re_e->compiled_id];
    if (fe->kind == 0u) return 0;
    const uint8_t *sc = cage + (uint32_t)inp_v;
    uint32_t smeta; memcpy(&smeta, sc, 4);
    const uint8_t *sdata; uint32_t slen, sbytes;
    if ((smeta & FLAG_TWO_BYTE) != 0u
        || !str_raw_view(vm, cage, sc, smeta, &sdata, &slen, &sbytes)
        || (fe->kind != 2u && slen > 65536u)) {
        return 0;
    }
    if (fe->kind == 1u || fe->kind == 6u) {
        uint64_t m0 = fe->mask_lo, m1 = fe->mask_hi;
        uint32_t bail = fe->aux;
        int bailed = 0, hit = 0;
        for (uint32_t _i = 0; _i < slen; _i++) {
            uint8_t ch = sdata[_i];
            if (ch < 128u) {
                uint64_t m = (ch < 64u) ? m0 : m1;
                if ((m >> (ch & 63u)) & 1ull) { hit = 1; break; }
            } else if (bail) { bailed = 1; break; }
        }
        if (!hit && !bailed) { *out_val = ETAG_FALSE; return 1; }
        if (hit && fe->kind == 1u) { *out_val = ETAG_TRUE; return 1; }
    } else if (fe->kind == 3u) {
        int hit = (slen > 0u && memchr(sdata, (int)fe->aux, slen) != NULL);
        *out_val = hit ? ETAG_TRUE : ETAG_FALSE;
        return 1;
    } else if (fe->kind == 4u) {
        if (slen == 0u) {
            *out_val = (fe->aux & 1u) ? ETAG_FALSE : ETAG_TRUE;
            return 1;
        }
        uint64_t m0 = fe->mask_lo, m1 = fe->mask_hi;
        uint32_t bail = fe->aux & 2u;
        int bailed = 0, ok_all = 1;
        for (uint32_t _i = 0; _i < slen; _i++) {
            uint8_t ch = sdata[_i];
            if (ch < 128u) {
                uint64_t m = (ch < 64u) ? m0 : m1;
                if (((m >> (ch & 63u)) & 1ull) == 0ull) { ok_all = 0; break; }
            } else if (bail) { bailed = 1; break; }
            else { ok_all = 0; break; }
        }
        if (!ok_all) { *out_val = ETAG_FALSE; return 1; }
        if (!bailed) { *out_val = ETAG_TRUE; return 1; }
    } else if (fe->kind == 5u) {
        if (slen == 0u || memchr(sdata, (int)fe->aux, slen) == NULL) { *out_val = ETAG_FALSE; return 1; }
    } else if (fe->kind == 2u) {
        if (slen == 0u) { *out_val = ETAG_FALSE; return 1; }
        if (fe->aux != 0u && (slen < (fe->aux & 0xffu) || slen > ((fe->aux >> 8) & 0xffu))) { *out_val = ETAG_FALSE; return 1; }
        uint8_t ch = sdata[0];
        if (ch < 128u) {
            uint64_t m = (ch < 64u) ? fe->mask_lo : fe->mask_hi;
            if (((m >> (ch & 63u)) & 1ull) == 0ull) { *out_val = ETAG_FALSE; return 1; }
        }
    }
    return 0;
}

/* Shared C fast path for OP_NEW_REST_ARRAY: bump-allocate PackedValues ArrayCell + SmallValueArray. */
int ibex_try_new_rest_array_fast(
    VmState *vm,
    uint8_t *cage,
    const CallFrame *fp,
    uint32_t start,
    uint64_t *out_val
) {
    if (__builtin_expect(vm->gc_stress != 0u, 0)) return 0;
    uint32_t count = (fp->argc > start) ? (fp->argc - start) : 0u;
    if (__builtin_expect(count > 16u, 0)) return 0;
    uint32_t svs[16];
    for (uint32_t _i = 0u; _i < count; _i++) {
        if (!pack_sv_noalloc(fp->regs[start + _i], &svs[_i])) return 0;
    }
    uint32_t cap = count < 4u ? 4u : count;
    uint32_t sva_sz = (16u + cap * 4u + 7u) & ~7u;
    uint32_t tot_sz = sva_sz + 24u;
    if (__builtin_expect(vm->nursery_ptr + tot_sz > vm->nursery_end, 0)) return 0;
    uint32_t sva_off = vm->nursery_ptr;
    uint32_t arr_off = sva_off + sva_sz;
    vm->nursery_ptr = arr_off + 24u;
    uint8_t *sva = cage + sva_off;
    uint64_t sw0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)cap << 32), sw1 = (uint64_t)count;
    memcpy(sva, &sw0, 8); memcpy(sva + 8, &sw1, 8);
    if (count > 0u) memcpy(sva + 16, svs, (size_t)count * 4u);
    uint32_t emp = SV_EMPTY;
    for (uint32_t _i = count; _i < cap; _i++) memcpy(sva + 16 + (size_t)_i * 4u, &emp, 4);
    uint8_t *ar = cage + arr_off;
    uint64_t aw0 = (uint64_t)(CELL_ARRAY | (1u << 16)) | ((uint64_t)count << 32);
    uint64_t aw1 = (uint64_t)vm->array_proto | ((uint64_t)sva_off << 32);
    uint64_t aw2 = (uint64_t)vm->empty_shape_id << 32;
    memcpy(ar, &aw0, 8); memcpy(ar + 8, &aw1, 8); memcpy(ar + 16, &aw2, 8);
    *out_val = PTAG_OBJECT | (uint64_t)arr_off;
    return 1;
}

/* Shared out-of-line C fast path for secondary OP_CALL_BUILTIN IDs (568/502/410/170/571). */
int ibex_try_call_builtin_extra(
    VmState *vm,
    uint8_t *cage,
    uint32_t bid,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_val
) {
    if ((bid == 568u || bid == 11u) && argc >= 1u) {
        if (__builtin_expect(vm->gc_stress != 0u, 0)) return 0;
        uint64_t a0 = args[0];
        if (bid == 568u && (a0 == ETAG_NULL || a0 == ETAG_UNDEFINED)) goto L_empty_keys_arr;
        if ((a0 & PTAG_MASK) == PTAG_OBJECT) {
            const uint8_t *o = cage + (uint32_t)a0;
            uint64_t ohdr; memcpy(&ohdr, o, 8);
            if (((uint32_t)ohdr & 0xffu) == CELL_OBJECT) {
                uint32_t proto; memcpy(&proto, o + 12, 4);
                if (bid == 11u || proto == 0u || (proto == vm->object_proto && vm->for_in_clean_epoch == vm->proto_epoch)) {
                    uint32_t sh = (uint32_t)(ohdr >> 32);
                    const ForInCacheEntry *fe = &vm->for_in_cache[sh & 63u];
                    if (fe->shape_id == sh) {
                        uint32_t n = fe->count;
                        if (n == 0u) goto L_empty_keys_arr;
                        uint32_t cap = n < 4u ? 4u : n, sva_sz = (16u + cap * 4u + 7u) & ~7u;
                        if (vm->nursery_ptr + sva_sz + 24u > vm->nursery_end) return 0;
                        uint32_t sva_off = vm->nursery_ptr, arr_off = sva_off + sva_sz;
                        vm->nursery_ptr = arr_off + 24u;
                        uint8_t *sva = cage + sva_off, *ar = cage + arr_off;
                        uint64_t sw0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)cap << 32), sw1 = (uint64_t)n;
                        memcpy(sva, &sw0, 8); memcpy(sva + 8, &sw1, 8);
                        memcpy(sva + 16, fe->keys, (size_t)n * 4u);
                        uint32_t emp = SV_EMPTY;
                        for (uint32_t _i = n; _i < cap; _i++) memcpy(sva + 16 + (size_t)_i * 4u, &emp, 4);
                        uint64_t aw0 = (uint64_t)(CELL_ARRAY | (1u << 16)) | ((uint64_t)n << 32), aw1 = (uint64_t)vm->array_proto | ((uint64_t)sva_off << 32), aw2 = (uint64_t)vm->empty_shape_id << 32;
                        memcpy(ar, &aw0, 8); memcpy(ar + 8, &aw1, 8); memcpy(ar + 16, &aw2, 8);
                        *out_val = PTAG_OBJECT | (uint64_t)arr_off;
                        return 1;
                    }
                }
            } else if (bid == 11u && ((uint32_t)ohdr & 0xffu) == CELL_ARRAY) {
                uint32_t ameta = (uint32_t)ohdr, alen = (uint32_t)(ohdr >> 32), ek = ameta >> 16, props;
                memcpy(&props, o + 16, 4);
                if (props == 0u && (ameta & FLAG_ARRAY_HAS_INDEX_PROPS) == 0u && ek <= 1u && alen <= 32u) {
                    if (alen == 0u) goto L_empty_keys_arr;
                    uint32_t st_off; memcpy(&st_off, o + 12, 4);
                    int dense = (st_off != 0u);
                    if (dense) {
                        uint32_t st_len; memcpy(&st_len, cage + st_off + 8, 4);
                        if (st_len < alen) dense = 0;
                        else if (ek == 1u) for (uint32_t _i = 0; _i < alen; _i++) {
                            uint32_t sv; memcpy(&sv, cage + st_off + 16 + (size_t)_i * 4u, 4);
                            if (sv == SV_EMPTY) { dense = 0; break; }
                        }
                    }
                    uint32_t n10 = alen < 10u ? alen : 10u;
                    for (uint32_t _i = 0; dense && _i < n10; _i++) if (vm->ascii_chars['0' + _i] == 0u) dense = 0;
                    uint32_t cap = alen < 4u ? 4u : alen, sva_sz = (16u + cap * 4u + 7u) & ~7u, str_sz = alen > 10u ? (alen - 10u) * 24u : 0u;
                    if (dense && vm->nursery_ptr + sva_sz + 24u + str_sz <= vm->nursery_end) {
                        uint32_t sva_off = vm->nursery_ptr, arr_off = sva_off + sva_sz, str_cur = arr_off + 24u;
                        vm->nursery_ptr = str_cur + str_sz;
                        uint8_t *sva = cage + sva_off, *ar = cage + arr_off;
                        uint64_t sw0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)cap << 32), sw1 = (uint64_t)alen;
                        memcpy(sva, &sw0, 8); memcpy(sva + 8, &sw1, 8);
                        for (uint32_t _i = 0; _i < n10; _i++) { uint32_t sv = vm->ascii_chars['0' + _i] | STAG_STRING; memcpy(sva + 16 + (size_t)_i * 4u, &sv, 4); }
                        for (uint32_t _i = 10u; _i < alen; _i++) {
                            uint8_t *ds = cage + str_cur;
                            uint64_t h0 = (uint64_t)CELL_STRING_INLINE | (2ull << 32), h1 = 2ull << 32;
                            memcpy(ds, &h0, 8); memcpy(ds + 8, &h1, 8); ds[16] = (uint8_t)('0' + (_i / 10u)); ds[17] = (uint8_t)('0' + (_i % 10u));
                            uint32_t sv = str_cur | STAG_STRING; memcpy(sva + 16 + (size_t)_i * 4u, &sv, 4); str_cur += 24u;
                        }
                        uint32_t emp = SV_EMPTY;
                        for (uint32_t _i = alen; _i < cap; _i++) memcpy(sva + 16 + (size_t)_i * 4u, &emp, 4);
                        uint64_t aw0 = (uint64_t)(CELL_ARRAY | (1u << 16)) | ((uint64_t)alen << 32), aw1 = (uint64_t)vm->array_proto | ((uint64_t)sva_off << 32), aw2 = (uint64_t)vm->empty_shape_id << 32;
                        memcpy(ar, &aw0, 8); memcpy(ar + 8, &aw1, 8); memcpy(ar + 16, &aw2, 8);
                        *out_val = PTAG_OBJECT | (uint64_t)arr_off;
                        return 1;
                    }
                }
            }
        }
        return 0;
    L_empty_keys_arr:
        if (vm->nursery_ptr + 56u > vm->nursery_end) return 0;
        {
            uint32_t sva_off = vm->nursery_ptr, off = sva_off + 32u;
            vm->nursery_ptr = off + 24u;
            uint8_t *sva = cage + sva_off, *ar = cage + off;
            uint64_t sw0 = (uint64_t)CELL_SV_ARRAY | (4ull << 32), sw1 = 0ull, se = (uint64_t)SV_EMPTY | ((uint64_t)SV_EMPTY << 32);
            memcpy(sva, &sw0, 8); memcpy(sva + 8, &sw1, 8); memcpy(sva + 16, &se, 8); memcpy(sva + 24, &se, 8);
            uint64_t w0 = (uint64_t)(CELL_ARRAY | (1u << 16)), w1 = (uint64_t)vm->array_proto | ((uint64_t)sva_off << 32), w2 = (uint64_t)vm->empty_shape_id << 32;
            memcpy(ar, &w0, 8); memcpy(ar + 8, &w1, 8); memcpy(ar + 16, &w2, 8);
            *out_val = PTAG_OBJECT | (uint64_t)off;
            return 1;
        }
    }
    if (bid == 502u && argc >= 1u) {
        if (__builtin_expect(vm->gc_stress != 0u || vm->args_cache_epoch != vm->proto_epoch
            || (args[0] & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
        const uint8_t *ar = cage + (uint32_t)args[0];
        uint64_t ahdr; memcpy(&ahdr, ar, 8);
        uint32_t ameta = (uint32_t)ahdr, alen = (uint32_t)(ahdr >> 32);
        if ((ameta & 0xffu) != CELL_ARRAY || (ameta >> 16) != 1u || alen > 8u) return 0;
        uint32_t sh = vm->args_shapes[alen];
        if (sh == 0u) return 0;
        uint32_t st_off; memcpy(&st_off, ar + 12, 4);
        if (alen > 0u) {
            if (st_off == 0u) return 0;
            uint32_t st_cap, st_len;
            memcpy(&st_cap, cage + st_off + 4, 4);
            memcpy(&st_len, cage + st_off + 8, 4);
            if (alen > st_cap || alen > st_len) return 0;
        }
        uint32_t icap = alen + 4u;
        uint32_t sz = (16u + icap * 4u + 7u) & ~7u;
        if (vm->nursery_ptr + sz > vm->nursery_end) return 0;
        uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + sz;
        uint8_t *obj = cage + off;
        uint64_t w0 = (uint64_t)(CELL_OBJECT | FLAG_OBJ_NON_CONFIG | (icap << 16)) | ((uint64_t)sh << 32);
        uint64_t w1 = ((uint64_t)vm->object_proto) << 32;
        memcpy(obj, &w0, 8); memcpy(obj + 8, &w1, 8);
        uint32_t *slots = (uint32_t *)(obj + 16);
        if (alen > 0u) memcpy(slots, cage + st_off + 16, (size_t)alen * 4u);
        slots[alen] = (alen << 3) | STAG_SMI;
        slots[alen + 1u] = vm->args_iter_sv;
        slots[alen + 2u] = vm->args_callee_sv;
        slots[alen + 3u] = SV_TRUE;
        *out_val = PTAG_OBJECT | (uint64_t)off;
        return 1;
    }
    if (bid == 410u && argc == 3u) {
        return ibex_try_regexp_lit_test_fast(vm, cage, args[0], args[1], args[2], out_val);
    }
    if (bid == 170u && argc == 2u && !vm->gc_stress
        && (args[0] & PTAG_MASK) == PTAG_STRING
        && ((args[1] & PTAG_MASK) == PTAG_STRING || args[1] == ETAG_UNDEFINED)) {
        uint32_t pat = (uint32_t)args[0];
        uint32_t flg = (args[1] == ETAG_UNDEFINED) ? 0u : (uint32_t)args[1];
        const RegExpCtorEntry *re_e = &vm->regexp_ctor_cache[(((pat >> 3) * 2654435761u) ^ ((flg >> 3) * 40503u)) & 255u];
        if (re_e->pat_str == pat && re_e->flags_str == flg && re_e->src_str != 0u
            && vm->nursery_ptr + 32u <= vm->nursery_end) {
            uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + 32u;
            uint8_t *rp = cage + off;
            uint64_t w0 = (uint64_t)CELL_REGEXP | ((uint64_t)re_e->compiled_id << 32);
            uint64_t w1 = (uint64_t)vm->regexp_proto | ((uint64_t)re_e->src_str << 32);
            uint64_t w2 = (uint64_t)re_e->flags | ((uint64_t)STAG_SMI << 32);
            uint64_t w3 = 0ull;
            memcpy(rp, &w0, 8); memcpy(rp + 8, &w1, 8); memcpy(rp + 16, &w2, 8); memcpy(rp + 24, &w3, 8);
            *out_val = PTAG_OBJECT | (uint64_t)off;
            return 1;
        }
        return 0;
    }
    if (bid == 571u && argc == 3u
        && (args[0] & PTAG_MASK) == PTAG_OBJECT
        && (args[1] & PTAG_MASK) == PTAG_STRING) {
        uint32_t obj_off = (uint32_t)args[0];
        uint8_t *obj = cage + obj_off;
        uint64_t ohdr; memcpy(&ohdr, obj, 8);
        uint32_t meta = (uint32_t)ohdr;
        if ((meta & (0xffu | FLAG_FROZEN)) == CELL_OBJECT) {
            uint32_t sh = (uint32_t)(ohdr >> 32), kptr = (uint32_t)args[1];
            const ByValEntry *be = inline_by_val_lookup_2way(vm, cage, vm->by_val_put, sh, kptr);
            if (be != NULL) {
                uint32_t sk = be->slot_kind, bkind = sk >> 24, slot = sk & 0x007fffffu, sv;
                uint32_t icap = meta >> 16;
                if (bkind == PIC_ADD_INLINE && slot < icap
                    && try_pack_sv_fast(vm, cage, args[2], &sv)) {
                    memcpy(obj + 16 + (size_t)slot * 4u, &sv, 4);
                    memcpy(obj + 4, &be->new_shape_id, 4);
                    check_write_barrier(vm, cage, obj_off, sv);
                    *out_val = args[0];
                    return 1;
                }
                if (bkind == PIC_ADD_OVERFLOW
                    && ibex_try_put_add_overflow(vm, cage, obj_off, obj, icap, slot, be->new_shape_id, args[2])) {
                    *out_val = args[0];
                    return 1;
                }
                if (bkind == PIC_OWN_INLINE && (sk & 0x00800000u) != 0u
                    && (meta & FLAG_OBJ_NON_CONFIG) == 0u) {
                    if (slot < icap && try_pack_sv_fast(vm, cage, args[2], &sv)) {
                        memcpy(obj + 16 + (size_t)slot * 4u, &sv, 4);
                        check_write_barrier(vm, cage, obj_off, sv);
                        *out_val = args[0];
                        return 1;
                    }
                    if (slot >= icap) {
                        uint32_t ov_off; memcpy(&ov_off, obj + 8, 4);
                        if (ov_off != 0u) {
                            uint32_t ov_len; memcpy(&ov_len, cage + ov_off + 8, 4);
                            uint32_t ov_idx = slot - icap;
                            if (ov_idx < ov_len && try_pack_sv_fast(vm, cage, args[2], &sv)) {
                                memcpy(cage + ov_off + 16 + (size_t)ov_idx * 4u, &sv, 4);
                                check_write_barrier(vm, cage, ov_off, sv);
                                *out_val = args[0];
                                return 1;
                            }
                        }
                    }
                }
            }
        }
    }
    if (bid == 412u) return inline_try_call_super_get_proto(cage, args, argc, out_val);
    if (bid == 250u) return inline_try_reflect_get_fast(vm, cage, args, argc, out_val);
    if (bid == 411u || bid == 574u) return ibex_try_call_builtin_extra2(vm, cage, bid, args, argc, out_val);
    return 0;
}

/* Shared C fast path for arr[arr.length] = v (append at idx == len on clean dense ArrayCell). */
int ibex_try_put_arr_append(
    VmState *vm,
    uint8_t *cage,
    uint32_t arr_off,
    uint8_t *obj,
    uint32_t meta,
    uint32_t len,
    uint64_t vv
) {
    if (__builtin_expect((meta & (FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) != 0u
        || vm->array_push_clean_epoch != vm->proto_epoch, 0)) return 0;
    uint32_t aproto, aprops;
    memcpy(&aproto, obj + 8, 4);
    memcpy(&aprops, obj + 16, 4);
    if (__builtin_expect(aprops != 0u || aproto != vm->array_proto, 0)) return 0;
    uint32_t st_off; memcpy(&st_off, obj + 12, 4);
    uint16_t ek = (uint16_t)(meta >> 16);
    if (ek == 0u && vv < FIRST_TAG_BITS && st_off != 0u) {
        uint8_t *da = cage + st_off;
        uint32_t cap; memcpy(&cap, da + 4, 4);
        if (len < cap) {
            double dv = u64_to_f64(vv);
            uint32_t nl = len + 1u;
            memcpy(da + 16 + (size_t)len * 8u, &dv, 8);
            memcpy(da + 8, &nl, 4);
            memcpy(obj + 4, &nl, 4);
            return 1;
        }
        return 0;
    }
    if (ek == 0u && len == 0u) {
        uint32_t sv;
        if (vm->gc_stress || !pack_sv_noalloc(vv, &sv) || vm->nursery_ptr + 32u > vm->nursery_end) return 0;
        uint32_t noff = vm->nursery_ptr; vm->nursery_ptr = noff + 32u;
        uint8_t *nst = cage + noff;
        uint64_t nh0 = (uint64_t)CELL_SV_ARRAY | (4ull << 32), nh1 = 1ull;
        uint64_t nh2 = (uint64_t)sv | ((uint64_t)SV_EMPTY << 32);
        uint64_t nh3 = (uint64_t)SV_EMPTY | ((uint64_t)SV_EMPTY << 32);
        memcpy(nst, &nh0, 8); memcpy(nst + 8, &nh1, 8); memcpy(nst + 16, &nh2, 8); memcpy(nst + 24, &nh3, 8);
        uint32_t nmeta = (meta & 0xffffu) | (1u << 16), one = 1u;
        memcpy(obj, &nmeta, 4); memcpy(obj + 4, &one, 4); memcpy(obj + 12, &noff, 4);
        check_write_barrier(vm, cage, arr_off, noff);
        return 1;
    }
    if (ek == 1u || ek == 2u) {
        uint32_t sv;
        if (!try_pack_sv_fast(vm, cage, vv, &sv)) return 0;
        if (st_off != 0u) {
            uint8_t *sva = cage + st_off;
            uint32_t cap; memcpy(&cap, sva + 4, 4);
            if (__builtin_expect(len < cap, 1)) {
                uint32_t st_len; memcpy(&st_len, sva + 8, 4);
                if (st_len < len) {
                    for (uint32_t h = st_len; h < len; h++) {
                        uint32_t emp = SV_EMPTY;
                        memcpy(sva + 16 + (size_t)h * 4u, &emp, 4);
                    }
                }
                uint32_t nl = len + 1u;
                memcpy(sva + 16 + (size_t)len * 4u, &sv, 4);
                memcpy(sva + 8, &nl, 4);
                memcpy(obj + 4, &nl, 4);
                check_write_barrier(vm, cage, st_off, sv);
                return 1;
            }
            if (!vm->gc_stress && cap <= 32u && len == cap) {
                uint32_t st_len; memcpy(&st_len, sva + 8, 4);
                if (st_len != len) return 0;
                uint32_t ncap = (cap < 4u) ? 4u : (cap * 2u);
                uint32_t sz = (16u + ncap * 4u + 7u) & ~7u;
                if (len + 1u <= ncap && vm->nursery_ptr + sz <= vm->nursery_end) {
                    uint32_t noff = vm->nursery_ptr; vm->nursery_ptr = noff + sz;
                    uint8_t *nsva = cage + noff;
                    uint32_t nl = len + 1u;
                    uint64_t sw0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)ncap << 32), sw1 = (uint64_t)nl;
                    memcpy(nsva, &sw0, 8); memcpy(nsva + 8, &sw1, 8);
                    if (len > 0u) memcpy(nsva + 16, sva + 16, (size_t)len * 4u);
                    memcpy(nsva + 16 + (size_t)len * 4u, &sv, 4);
                    uint32_t emp = SV_EMPTY;
                    for (uint32_t _i = nl; _i < ncap; _i++) memcpy(nsva + 16 + (size_t)_i * 4u, &emp, 4);
                    memcpy(obj + 12, &noff, 4);
                    memcpy(obj + 4, &nl, 4);
                    check_write_barrier(vm, cage, arr_off, noff);
                    return 1;
                }
            }
        } else if (len == 0u && !vm->gc_stress && vm->nursery_ptr + 32u <= vm->nursery_end) {
            uint32_t noff = vm->nursery_ptr; vm->nursery_ptr = noff + 32u;
            uint8_t *nst = cage + noff;
            uint64_t nh0 = (uint64_t)CELL_SV_ARRAY | (4ull << 32), nh1 = 1ull;
            uint64_t nh2 = (uint64_t)sv | ((uint64_t)SV_EMPTY << 32);
            uint64_t nh3 = (uint64_t)SV_EMPTY | ((uint64_t)SV_EMPTY << 32);
            memcpy(nst, &nh0, 8); memcpy(nst + 8, &nh1, 8); memcpy(nst + 16, &nh2, 8); memcpy(nst + 24, &nh3, 8);
            uint32_t one = 1u;
            memcpy(obj + 4, &one, 4); memcpy(obj + 12, &noff, 4);
            check_write_barrier(vm, cage, arr_off, noff);
            return 1;
        }
    }
    return 0;
}

int ibex_try_private_brand_get(
    const VmState *vm,
    const uint8_t *cage,
    uint64_t brand_v,
    uint64_t target_v,
    uint64_t *out_val
) {
    if (__builtin_expect((brand_v & PTAG_MASK) != PTAG_OBJECT
        || (target_v & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
    const uint8_t *bo = cage + (uint32_t)brand_v;
    const uint8_t *to = cage + (uint32_t)target_v;
    uint64_t bhdr, thdr; memcpy(&bhdr, bo, 8); memcpy(&thdr, to, 8);
    if (__builtin_expect(((uint32_t)bhdr & 0xffu) != CELL_OBJECT
        || ((uint32_t)thdr & 0xffu) != CELL_OBJECT, 0)) return 0;
    uint32_t bs = (uint32_t)(bhdr >> 32), ts = (uint32_t)(thdr >> 32);
    const PrivBrandEntry *pe = &vm->priv_brand_cache[((bs * 2654435761u) ^ (ts * 40503u)) & 63u];
    if (__builtin_expect(pe->brand_shape == bs && pe->target_shape == ts
        && pe->slot < ((uint32_t)thdr >> 16), 1)) {
        uint32_t sv; memcpy(&sv, to + 16 + (size_t)pe->slot * 4u, 4);
        *out_val = unpack_sv(cage, sv);
        return 1;
    }
    return 0;
}

/* @ref LLP 0007.002#23-containment-utf-8-and-coercion-soundness — T1b cage-clamped string view */
static int str_raw_view_checked(
    const VmState *vm,
    const uint8_t *cage,
    uint32_t cage_sz,
    uint32_t soff,
    const uint8_t **out_data,
    uint32_t *out_bytes,
    uint32_t *out_two_byte
) {
    if (__builtin_expect((uint64_t)soff + 16u > (uint64_t)cage_sz, 0)) return 0;
    const uint8_t *cell = cage + soff;
    uint32_t meta, units;
    memcpy(&meta, cell, 4);
    memcpy(&units, cell + 4, 4);
    if (__builtin_expect(units > 0x7fffffffu, 0)) return 0;
    uint32_t kind = meta & 0xffu;
    uint32_t two_byte = (meta & FLAG_TWO_BYTE) ? 1u : 0u;
    uint64_t need = two_byte ? ((uint64_t)units * 2u) : (uint64_t)units;
    if (__builtin_expect(need > CAP_FAST_MAX_STR_BYTES, 0)) return 0;
    if (__builtin_expect(kind == CELL_STRING_INLINE, 1)) {
        uint32_t cbytes;
        memcpy(&cbytes, cell + 12, 4);
        if (__builtin_expect(need > (uint64_t)cbytes
            || (uint64_t)soff + 16u + need > (uint64_t)cage_sz, 0)) return 0;
        *out_data = cell + 16;
        *out_bytes = (uint32_t)need;
        *out_two_byte = two_byte;
        return 1;
    }
    if (kind == CELL_STRING_EXT) {
        if (__builtin_expect((uint64_t)soff + 28u > (uint64_t)cage_sz, 0)) return 0;
        uint32_t handle, cbytes;
        memcpy(&handle, cell + 16, 4);
        memcpy(&cbytes, cell + 24, 4);
        uint8_t *ep;
        uint32_t elen;
        if (__builtin_expect(!ept_resolve(vm, handle, EPT_KIND_STRING, &ep, &elen), 0)) return 0;
        if (__builtin_expect(cbytes > elen || need > (uint64_t)cbytes, 0)) return 0;
        *out_data = ep;
        *out_bytes = (uint32_t)need;
        *out_two_byte = two_byte;
        return 1;
    }
    if (kind == CELL_STRING_SLICE) {
        if (__builtin_expect((uint64_t)soff + 24u > (uint64_t)cage_sz, 0)) return 0;
        uint32_t boff, blen, parent_off;
        memcpy(&boff, cell + 12, 4);
        memcpy(&blen, cell + 16, 4);
        memcpy(&parent_off, cell + 20, 4);
        if (__builtin_expect(need > (uint64_t)blen
            || (uint64_t)parent_off + 16u > (uint64_t)cage_sz, 0)) return 0;
        const uint8_t *p = cage + parent_off;
        uint32_t pmeta;
        memcpy(&pmeta, p, 4);
        uint32_t pk = pmeta & 0xffu;
        const uint8_t *pdata;
        if (pk == CELL_STRING_INLINE) {
            uint32_t pbytes;
            memcpy(&pbytes, p + 12, 4);
            uint64_t end_off = (uint64_t)boff + (uint64_t)blen;
            if (__builtin_expect(end_off > (uint64_t)pbytes
                || (uint64_t)parent_off + 16u + end_off > (uint64_t)cage_sz, 0)) return 0;
            pdata = p + 16;
        } else if (pk == CELL_STRING_EXT) {
            if (__builtin_expect((uint64_t)parent_off + 28u > (uint64_t)cage_sz, 0)) return 0;
            uint32_t handle, cbytes;
            memcpy(&handle, p + 16, 4);
            memcpy(&cbytes, p + 24, 4);
            uint8_t *ep;
            uint32_t elen;
            if (__builtin_expect(!ept_resolve(vm, handle, EPT_KIND_STRING, &ep, &elen), 0)) return 0;
            uint32_t limit = cbytes < elen ? cbytes : elen;
            if (__builtin_expect((uint64_t)boff + (uint64_t)blen > (uint64_t)limit, 0)) return 0;
            pdata = ep;
        } else {
            return 0;
        }
        *out_data = pdata + boff;
        *out_bytes = (uint32_t)need;
        *out_two_byte = two_byte;
        return 1;
    }
    return 0;
}

static __attribute__((noinline)) int ibex_try_call_cap_fast_str_transcode(
    VmState *vm,
    const CapFastEntry *e,
    const uint64_t *args,
    uint32_t ka,
    uint64_t *out_res
) {
    const uint8_t *sdata;
    uint32_t sbytes, two_byte;
    if (__builtin_expect(!str_raw_view_checked(vm, vm->cage_base, vm->cage_size, (uint32_t)args[0], &sdata, &sbytes, &two_byte), 0)) {
        return 0;
    }
    uint8_t utf8_buf[384];
    const uint8_t *ptr = sdata;
    size_t len = (size_t)sbytes;
    if (!two_byte) {
        uint8_t hi = 0u;
        for (uint32_t i = 0u; i < sbytes; i++) hi |= sdata[i];
        if ((hi & 0x80u) != 0u) {
            if (sbytes > 192u) return 0;
            size_t out = 0u;
            for (uint32_t i = 0u; i < sbytes; i++) {
                uint8_t b = sdata[i];
                if (b < 0x80u) {
                    utf8_buf[out++] = b;
                } else {
                    utf8_buf[out++] = (uint8_t)(0xc0u | (b >> 6));
                    utf8_buf[out++] = (uint8_t)(0x80u | (b & 0x3fu));
                }
            }
            ptr = utf8_buf;
            len = out;
        }
    } else {
        if ((sbytes & 1u) != 0u || sbytes > 256u) return 0;
        uint32_t units = sbytes >> 1;
        size_t out = 0u;
        for (uint32_t i = 0u; i < units; i++) {
            uint16_t u0; memcpy(&u0, sdata + (size_t)i * 2u, 2);
            uint32_t cp;
            if (u0 >= 0xd800u && u0 <= 0xdbffu && i + 1u < units) {
                uint16_t u1; memcpy(&u1, sdata + (size_t)(i + 1u) * 2u, 2);
                if (u1 >= 0xdc00u && u1 <= 0xdfffu) {
                    cp = 0x10000u + (((uint32_t)(u0 - 0xd800u) << 10) | (uint32_t)(u1 - 0xdc00u));
                    i++;
                } else {
                    cp = 0xfffdu;
                }
            } else if (u0 >= 0xd800u && u0 <= 0xdfffu) {
                cp = 0xfffdu;
            } else {
                cp = (uint32_t)u0;
            }
            if (out + 4u > sizeof(utf8_buf)) return 0;
            if (cp < 0x80u) {
                utf8_buf[out++] = (uint8_t)cp;
            } else if (cp < 0x800u) {
                utf8_buf[out++] = (uint8_t)(0xc0u | (cp >> 6));
                utf8_buf[out++] = (uint8_t)(0x80u | (cp & 0x3fu));
            } else if (cp < 0x10000u) {
                utf8_buf[out++] = (uint8_t)(0xe0u | (cp >> 12));
                utf8_buf[out++] = (uint8_t)(0x80u | ((cp >> 6) & 0x3fu));
                utf8_buf[out++] = (uint8_t)(0x80u | (cp & 0x3fu));
            } else {
                utf8_buf[out++] = (uint8_t)(0xf0u | (cp >> 18));
                utf8_buf[out++] = (uint8_t)(0x80u | ((cp >> 12) & 0x3fu));
                utf8_buf[out++] = (uint8_t)(0x80u | ((cp >> 6) & 0x3fu));
                utf8_buf[out++] = (uint8_t)(0x80u | (cp & 0x3fu));
            }
        }
        ptr = utf8_buf;
        len = out;
    }
    if (ka == CAP_FAST_STR_RET_1) {
        typedef int (*fn_sr1_t)(VmState *, void *, const uint8_t *, size_t, uint64_t *);
        return ((fn_sr1_t)e->fn_ptr)(vm, e->ctx, ptr, len, out_res);
    }
    if (ka == CAP_FAST_STR_VAL_1) {
        typedef uint64_t (*fn_s1_t)(void *, const uint8_t *, size_t);
        *out_res = ((fn_s1_t)e->fn_ptr)(e->ctx, ptr, len);
    } else if (ka == CAP_FAST_STR_F64_VAL) {
        typedef uint64_t (*fn_sf1_t)(void *, const uint8_t *, size_t, double);
        *out_res = ((fn_sf1_t)e->fn_ptr)(e->ctx, ptr, len, u64_to_f64(args[1]));
    } else {
        typedef uint64_t (*fn_sf2_t)(void *, const uint8_t *, size_t, double, double);
        *out_res = ((fn_sf2_t)e->fn_ptr)(e->ctx, ptr, len, u64_to_f64(args[1]), u64_to_f64(args[2]));
    }
    return 1;
}

/* @ref LLP 0007.008#1-register-abi-str--capfast-leaves-abirs-dispatch_abih-dispatch_fast_inlineh-dispatch_nativec-fast_host_descrs — register-ABI string CapFast leaf dispatch (inline-ASCII SWAR fast path + cold transcode) */
int ibex_try_call_cap_fast_str_slow(
    VmState *vm,
    const CapFastEntry *e,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_res
) {
    uint32_t ka = e->kind_arity;
    uint32_t need = (ka == CAP_FAST_STR_VAL_1 || ka == CAP_FAST_STR_RET_1) ? 1u : ((ka == CAP_FAST_STR_F64_VAL) ? 2u : 3u);
    if (__builtin_expect(argc < need || (args[0] & PTAG_MASK) != PTAG_STRING, 0)) return 0;
    if (need >= 2u && __builtin_expect(args[1] >= FIRST_TAG_BITS, 0)) return 0;
    if (need >= 3u && __builtin_expect(args[2] >= FIRST_TAG_BITS, 0)) return 0;
    uint32_t soff = (uint32_t)args[0];
    if (__builtin_expect((uint64_t)soff + 16u <= (uint64_t)vm->cage_size, 1)) {
        const uint8_t *sc = vm->cage_base + soff;
        uint32_t smeta; memcpy(&smeta, sc, 4);
        if (__builtin_expect((smeta & 0x04ffu) == CELL_STRING_INLINE, 1)) {
            uint32_t sbytes; memcpy(&sbytes, sc + 12, 4);
            if (__builtin_expect((uint64_t)soff + 16u + (uint64_t)sbytes <= (uint64_t)vm->cage_size, 1)) {
                const uint8_t *sdata = sc + 16;
                uint64_t hi64 = 0u;
                uint32_t i = 0u;
                for (; i + 8u <= sbytes; i += 8u) {
                    uint64_t w; memcpy(&w, sdata + i, 8);
                    hi64 |= w;
                }
                uint8_t hi = (uint8_t)((hi64 & 0x8080808080808080ULL) != 0ULL ? 0x80u : 0u);
                for (; i < sbytes; i++) hi |= sdata[i];
                if (__builtin_expect((hi & 0x80u) == 0u, 1)) {
                    if (ka == CAP_FAST_STR_RET_1) {
                        typedef int (*fn_sr1_t)(VmState *, void *, const uint8_t *, size_t, uint64_t *);
                        return ((fn_sr1_t)e->fn_ptr)(vm, e->ctx, sdata, (size_t)sbytes, out_res);
                    }
                    if (ka == CAP_FAST_STR_VAL_1) {
                        typedef uint64_t (*fn_s1_t)(void *, const uint8_t *, size_t);
                        *out_res = ((fn_s1_t)e->fn_ptr)(e->ctx, sdata, (size_t)sbytes);
                    } else if (ka == CAP_FAST_STR_F64_VAL) {
                        typedef uint64_t (*fn_sf1_t)(void *, const uint8_t *, size_t, double);
                        *out_res = ((fn_sf1_t)e->fn_ptr)(e->ctx, sdata, (size_t)sbytes, u64_to_f64(args[1]));
                    } else {
                        typedef uint64_t (*fn_sf2_t)(void *, const uint8_t *, size_t, double, double);
                        *out_res = ((fn_sf2_t)e->fn_ptr)(e->ctx, sdata, (size_t)sbytes, u64_to_f64(args[1]), u64_to_f64(args[2]));
                    }
                    return 1;
                }
            }
        }
    }
    return ibex_try_call_cap_fast_str_transcode(vm, e, args, ka, out_res);
}

/* @ref LLP 0007.002#22-packed-32-bit-descriptor-abi-unchanged-24-byte-capfastentry — shared noinline descriptor leaf dispatch */
int ibex_try_call_cap_fast_desc(
    VmState *vm,
    const CapFastEntry *e,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_res
) {
    uint32_t ka = e->kind_arity;
    uint32_t arity = ka & 7u;
    if (__builtin_expect(arity > 4u || argc < arity, 0)) return 0;
    const uint8_t *cage = vm->cage_base;
    uint32_t cage_sz = vm->cage_size;
    CapFastArg fargs[4];
    for (uint32_t i = 0; i < arity; i++) {
        uint32_t ak = (ka >> (4u + i * 2u)) & 3u;
        uint64_t v = args[i];
        if (ak == CAP_ARG_F64) {
            if (__builtin_expect(v >= FIRST_TAG_BITS, 0)) return 0;
            fargs[i].u.f = u64_to_f64(v);
            fargs[i].len = 0u;
            fargs[i].flags = 0u;
        } else if (ak == CAP_ARG_STR) {
            if (__builtin_expect((v & PTAG_MASK) != PTAG_STRING, 0)) return 0;
            const uint8_t *sdata;
            uint32_t sbytes, two_byte;
            if (__builtin_expect(!str_raw_view_checked(vm, cage, cage_sz, (uint32_t)v, &sdata, &sbytes, &two_byte), 0)) {
                return 0;
            }
            fargs[i].u.ptr = sdata;
            fargs[i].len = sbytes;
            fargs[i].flags = two_byte;
        } else if (ak == CAP_ARG_BYTES) {
            if (__builtin_expect((v & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
            uint32_t toff = (uint32_t)v;
            if (__builtin_expect((uint64_t)toff + 36u > (uint64_t)cage_sz, 0)) return 0;
            const uint8_t *ta = cage + toff;
            uint32_t tm;
            memcpy(&tm, ta, 4);
            if (__builtin_expect((tm & 0xffu) != CELL_TYPED_ARRAY
                || (tm & FLAG_TA_AUTO_LEN) != 0u
                || (tm >> 16) != 0u, 0)) return 0;
            uint32_t ab_off;
            memcpy(&ab_off, ta + 8, 4);
            if (__builtin_expect(ab_off == 0u || (uint64_t)ab_off + 28u > (uint64_t)cage_sz, 0)) return 0;
            const uint8_t *ab = cage + ab_off;
            uint32_t abm, ab_h, ta_h, ta_len;
            memcpy(&abm, ab, 4);
            memcpy(&ab_h, ab + 16, 4);
            memcpy(&ta_h, ta + 24, 4);
            memcpy(&ta_len, ta + 4, 4);
            if (__builtin_expect((abm & 0xffu) != CELL_ARRAY_BUFFER
                || (abm & FLAG_AB_RESIZABLE) != 0u
                || ab_h != ta_h, 0)) return 0;
            const uint8_t *dp;
            uint32_t avail;
            if (__builtin_expect(!ept_resolve_typed_array_ro(vm, ta, &dp, &avail), 0)) return 0;
            if (__builtin_expect(ta_len > avail, 0)) return 0;
            fargs[i].u.ptr = dp;
            fargs[i].len = ta_len;
            fargs[i].flags = 0u;
        } else {
            return 0;
        }
    }
    if ((ka & CAP_FAST_FLAG_RET_STR) != 0u) {
        typedef int32_t (*cap_desc_str_fn_t)(VmState *, void *, const CapFastArg *, uint64_t *);
        return ((cap_desc_str_fn_t)e->fn_ptr)(vm, e->ctx, fargs, out_res) != 0;
    }
    typedef int32_t (*cap_desc_fn_t)(void *, const CapFastArg *, uint64_t *);
    return ((cap_desc_fn_t)e->fn_ptr)(e->ctx, fargs, out_res) != 0;
}
