/*
 * Out-of-line zero-GC-safepoint C fast paths for hot native builtins and private brands.
 * Compiled alongside dispatch.c and linked by both the interpreter and ibex-aot.
 */

#include "dispatch_abi.h"

static inline int str_key_eq_1b(
    const uint8_t *cage, uint32_t sv_k, uint32_t koff, const uint8_t *kd, uint32_t klen, int *fallback
) {
    if ((sv_k & 7u) != STAG_STRING) return 0;
    uint32_t eoff = sv_k & ~7u;
    if (eoff == koff) return 1;
    const uint8_t *es = cage + eoff;
    uint64_t ehdr; memcpy(&ehdr, es, 8);
    uint32_t emeta = (uint32_t)ehdr, eslen = (uint32_t)(ehdr >> 32);
    if (eslen != klen) return 0;
    const uint8_t *ed; uint32_t eb;
    if ((emeta & FLAG_TWO_BYTE) == 0u && str_raw_view(cage, es, emeta, &ed, &eb)) {
        return klen == 0u || memcmp(ed, kd, klen) == 0;
    }
    *fallback = 1;
    return 0;
}

int ibex_try_call_native_fast(
    VmState *vm,
    uint8_t *cage,
    uint32_t bid,
    uint64_t slow_this,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if (bid == 73u && (slow_this & PTAG_MASK) == PTAG_STRING) {
        /* String.prototype.charCodeAt inline C fast path */
        int32_t idx = 0;
        int ok = 1;
        if (slow_argc >= 1u) {
            uint64_t a0 = slow_args[0];
            if (__builtin_expect(a0 < FIRST_TAG_BITS, 1)) {
                double d = u64_to_f64(a0);
                idx = js_to_i32(d);
            } else if (a0 != ETAG_UNDEFINED) {
                ok = 0;
            }
        }
        if (ok) {
            const uint8_t *sc = cage + (uint32_t)slow_this;
            uint64_t shdr; memcpy(&shdr, sc, 8);
            uint32_t smeta = (uint32_t)shdr;
            uint32_t slen = (uint32_t)(shdr >> 32);
            const uint8_t *sdata;
            uint32_t sbytes;
            if (idx >= 0 && (uint32_t)idx < slen && str_raw_view(cage, sc, smeta, &sdata, &sbytes)) {
                uint16_t cu;
                if ((smeta & FLAG_TWO_BYTE) == 0u) {
                    cu = sdata[(uint32_t)idx];
                } else {
                    memcpy(&cu, sdata + (size_t)(uint32_t)idx * 2u, 2);
                }
                double d = (double)cu;
                uint64_t u; memcpy(&u, &d, 8);
                *out_res = u;
                return 1;
            } else if (idx < 0 || (uint32_t)idx >= slen) {
                *out_res = CANONICAL_NAN_BITS;
                return 1;
            }
        }
    } else if (bid == 103u && slow_argc >= 2u
        && slow_args[0] < FIRST_TAG_BITS && slow_args[1] < FIRST_TAG_BITS) {
        /* Math.imul inline C fast path */
        double da = u64_to_f64(slow_args[0]), db = u64_to_f64(slow_args[1]);
        int32_t ia = js_to_i32(da);
        int32_t ib = js_to_i32(db);
        double d = (double)(int32_t)((uint32_t)ia * (uint32_t)ib);
        uint64_t u; memcpy(&u, &d, 8);
        *out_res = u;
        return 1;
    } else if (bid == 91u && slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(floor(u64_to_f64(slow_args[0])));
        return 1;
    } else if (bid == 92u && slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(ceil(u64_to_f64(slow_args[0])));
        return 1;
    } else if (bid == 93u && slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
        double x = u64_to_f64(slow_args[0]), r;
        if (x != x || !isfinite(x) || x == 0.0 || fabs(x) >= 4503599627370496.0) r = x;
        else if (x > 0.0 && x < 0.5) r = 0.0;
        else if (x >= -0.5 && x < 0.0) r = -0.0;
        else { double f = floor(x); r = (x - f >= 0.5) ? (f + 1.0) : f; }
        *out_res = f64_to_u64(r);
        return 1;
    } else if (bid == 101u && slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(log(u64_to_f64(slow_args[0])));
        return 1;
    } else if (bid == 104u && slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
        uint32_t u = (uint32_t)js_to_i32(u64_to_f64(slow_args[0]));
        *out_res = f64_to_u64((double)(u == 0u ? 32u : (uint32_t)__builtin_clz(u)));
        return 1;
    } else if (bid == 97u && slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(sqrt(u64_to_f64(slow_args[0])));
        return 1;
    } else if (bid == 98u && slow_argc >= 2u
        && slow_args[0] < FIRST_TAG_BITS && slow_args[1] < FIRST_TAG_BITS) {
        double x = u64_to_f64(slow_args[0]), y = u64_to_f64(slow_args[1]), r;
        if (y != y) r = NAN;
        else if (y == 0.0) r = 1.0;
        else if (x != x) r = NAN;
        else if (fabs(x) == 1.0 && isinf(y)) r = NAN;
        else if (y == 2.0) r = x * x;
        else if (y == 0.5) r = (x == 0.0) ? 0.0 : (isinf(x) && x < 0.0 ? INFINITY : sqrt(x));
        else r = pow(x, y);
        *out_res = f64_to_u64(r);
        return 1;
    } else if ((bid == 95u || bid == 96u) && slow_argc >= 1u && slow_argc <= 8u) {
        int all_num = 1;
        for (uint32_t _i = 0; _i < slow_argc; _i++) {
            if (slow_args[_i] >= FIRST_TAG_BITS) { all_num = 0; break; }
        }
        if (all_num) {
            uint64_t out = slow_args[0];
            double cur = u64_to_f64(out);
            if (cur != cur) { *out_res = CANONICAL_NAN_BITS; return 1; }
            for (uint32_t _i = 1; _i < slow_argc; _i++) {
                uint64_t av = slow_args[_i];
                double d = u64_to_f64(av);
                if (d != d) { *out_res = CANONICAL_NAN_BITS; return 1; }
                if (cur == 0.0 && d == 0.0) {
                    out = (bid == 95u) ? (out | av) : (out & av);
                    cur = u64_to_f64(out);
                } else if ((bid == 95u) ? (d < cur) : (d > cur)) {
                    out = av; cur = d;
                }
            }
            *out_res = out;
            return 1;
        }
    } else if (bid == 161u) {
        *out_res = slow_this;
        return 1;
    } else if (bid == 61u && slow_argc == 1u && slow_args[0] < FIRST_TAG_BITS) {
        uint16_t u = (uint16_t)(uint32_t)js_to_i32(u64_to_f64(slow_args[0]));
        if (u < 128u && vm->ascii_chars[u] != 0u) {
            *out_res = PTAG_STRING | (uint64_t)vm->ascii_chars[u];
            return 1;
        }
    } else if ((bid == 211u || bid == 213u || bid == 222u)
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
                uint32_t elen; memcpy(&elen, ent + 8, 4);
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
                        uint32_t hcap; memcpy(&hcap, ht + 8, 4);
                        if (__builtin_expect(hcap > 0u, 1)) {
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
                                    if (eidx < elen) {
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
                    uint64_t khdr; memcpy(&khdr, ks, 8);
                    uint32_t kmeta = (uint32_t)khdr, klen = (uint32_t)(khdr >> 32);
                    const uint8_t *kd; uint32_t kb;
                    if ((kmeta & FLAG_TWO_BYTE) == 0u && str_raw_view(cage, ks, kmeta, &kd, &kb)) {
                        if (ht_off != 0u) {
                            uint32_t khash; memcpy(&khash, ks + 8, 4);
                            if (khash == 0u) {
                                uint32_t h = 0x811c9dc5u;
                                for (uint32_t _i = 0; _i < klen; _i++) { h ^= (uint32_t)kd[_i]; h *= 0x01000193u; }
                                khash = h;
                                if ((kmeta & 0xffu) == CELL_STRING_INLINE && (kmeta & FLAG_COW) == 0u) memcpy(ks + 8, &khash, 4);
                            }
                            const uint8_t *ht = cage + ht_off;
                            uint32_t hcap; memcpy(&hcap, ht + 8, 4);
                            if (__builtin_expect(hcap > 0u, 1)) {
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
                                        if (eidx < elen) {
                                            int eq = str_key_eq_1b(cage, eslots[eidx], koff, kd, klen, &fallback);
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
                                int eq = str_key_eq_1b(cage, eslots[_i], koff, kd, klen, &fallback);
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
    } else if (bid == 60u && slow_argc == 1u && (slow_args[0] & PTAG_MASK) == PTAG_STRING) {
        /* String(str) identity inline C fast path */
        *out_res = slow_args[0];
        return 1;
    } else if (bid == 82u) {
        /* Number.isFinite(x) inline C fast path */
        uint32_t ok = 0u;
        if (slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
            double d = u64_to_f64(slow_args[0]);
            ok = (uint32_t)(isfinite(d) != 0);
        }
        *out_res = ETAG_BOOL | (uint64_t)ok;
        return 1;
    } else if (bid == 83u) {
        /* Number.isInteger(x) inline C fast path */
        uint32_t ok = 0u;
        if (slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
            double d = u64_to_f64(slow_args[0]);
            ok = (uint32_t)(isfinite(d) != 0 && trunc(d) == d);
        }
        *out_res = ETAG_BOOL | (uint64_t)ok;
        return 1;
    } else if (bid == 453u) {
        /* Number.isSafeInteger(x) inline C fast path */
        uint32_t ok = 0u;
        if (slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
            double d = u64_to_f64(slow_args[0]);
            ok = (uint32_t)(isfinite(d) != 0 && trunc(d) == d && fabs(d) <= 9007199254740991.0);
        }
        *out_res = ETAG_BOOL | (uint64_t)ok;
        return 1;
    } else if (bid == 279u && slow_argc == 1u
        && (slow_this & PTAG_MASK) == PTAG_OBJECT
        && slow_args[0] < FIRST_TAG_BITS) {
        /* Array.prototype.at(i) inline C fast path for packed/holey dense arrays */
        const uint8_t *arr = cage + (uint32_t)slow_this;
        uint64_t ahdr; memcpy(&ahdr, arr, 8);
        uint32_t ameta = (uint32_t)ahdr;
        uint32_t alen = (uint32_t)(ahdr >> 32);
        uint32_t st_off, props;
        memcpy(&st_off, arr + 12, 4);
        memcpy(&props, arr + 16, 4);
        if (__builtin_expect((ameta & 0xffu) == CELL_ARRAY && props == 0u && st_off != 0u, 1)) {
            double d = u64_to_f64(slow_args[0]);
            if (d == d && d >= -2147483648.0 && d <= 2147483647.0) {
                int64_t k = (int64_t)(int32_t)d;
                if (k < 0) k += (int64_t)alen;
                if (k < 0 || k >= (int64_t)alen) {
                    *out_res = ETAG_UNDEFINED;
                    return 1;
                }
                uint32_t idx = (uint32_t)k;
                uint16_t ek = (uint16_t)(ameta >> 16);
                const uint8_t *st = cage + st_off;
                uint32_t slen; memcpy(&slen, st + 8, 4);
                if (idx < slen) {
                    if (ek == 0u) {
                        double dv; memcpy(&dv, st + 16 + (size_t)idx * 8u, 8);
                        *out_res = f64_to_u64(dv);
                        return 1;
                    } else {
                        uint32_t sv; memcpy(&sv, st + 16 + (size_t)idx * 4u, 4);
                        if (sv != SV_EMPTY) {
                            *out_res = unpack_sv(cage, sv);
                            return 1;
                        }
                    }
                }
            }
        }
    } else if (bid == 72u && slow_argc == 1u
        && (slow_this & PTAG_MASK) == PTAG_STRING
        && slow_args[0] < FIRST_TAG_BITS) {
        /* String.prototype.charAt(i) inline C fast path for 1-byte ASCII strings */
        const uint8_t *sc = cage + (uint32_t)slow_this;
        uint64_t shdr; memcpy(&shdr, sc, 8);
        uint32_t smeta = (uint32_t)shdr;
        uint32_t slen = (uint32_t)(shdr >> 32);
        const uint8_t *sdata; uint32_t sbytes;
        if ((smeta & FLAG_TWO_BYTE) == 0u && str_raw_view(cage, sc, smeta, &sdata, &sbytes)) {
            double d = u64_to_f64(slow_args[0]);
            if (d == d && d >= 0.0 && d < (double)slen) {
                uint8_t ch = sdata[(uint32_t)d];
                if (ch < 128u) {
                    uint32_t cp = vm->ascii_chars[ch];
                    if (cp != 0u) {
                        *out_res = PTAG_STRING | (uint64_t)cp;
                        return 1;
                    }
                }
            }
        }
    } else if (bid == 63u && !vm->gc_stress
        && (slow_this & PTAG_MASK) == PTAG_STRING
        && slow_argc >= 1u && slow_argc <= 2u
        && slow_args[0] < FIRST_TAG_BITS
        && (slow_argc == 1u || slow_args[1] < FIRST_TAG_BITS || slow_args[1] == ETAG_UNDEFINED)) {
        /* String.prototype.substring inline C fast path for 1-byte strings */
        const uint8_t *sc = cage + (uint32_t)slow_this;
        uint64_t shdr; memcpy(&shdr, sc, 8);
        uint32_t smeta = (uint32_t)shdr;
        uint32_t slen = (uint32_t)(shdr >> 32);
        const uint8_t *sdata; uint32_t sbytes;
        if ((smeta & FLAG_TWO_BYTE) == 0u && str_raw_view(cage, sc, smeta, &sdata, &sbytes)) {
            double d0 = u64_to_f64(slow_args[0]);
            if (d0 >= -2147483648.0 && d0 <= 2147483647.0) {
                int32_t ilen = (int32_t)slen;
                int32_t a = (d0 != d0 || d0 < 0.0) ? 0 : ((int32_t)d0 > ilen ? ilen : (int32_t)d0);
                int32_t b = ilen;
                int ok_b = 1;
                if (slow_argc == 2u && slow_args[1] != ETAG_UNDEFINED) {
                    double d1 = u64_to_f64(slow_args[1]);
                    if (d1 >= -2147483648.0 && d1 <= 2147483647.0) {
                        b = (d1 != d1 || d1 < 0.0) ? 0 : ((int32_t)d1 > ilen ? ilen : (int32_t)d1);
                    } else { ok_b = 0; }
                }
                if (ok_b) {
                    if (a > b) { int32_t t = a; a = b; b = t; }
                    if (a == 0 && b == ilen) { *out_res = slow_this; return 1; }
                    if (b > a) {
                        uint32_t nlen = (uint32_t)(b - a);
                        if (nlen == 1u && sdata[a] < 128u && vm->ascii_chars[sdata[a]] != 0u) {
                            *out_res = PTAG_STRING | (uint64_t)vm->ascii_chars[sdata[a]];
                            return 1;
                        }
                        if (nlen <= 512u) {
                            uint32_t sz = (16u + nlen + 7u) & ~7u;
                            if (vm->nursery_ptr + sz <= vm->nursery_end) {
                                uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + sz;
                                uint8_t *dst = cage + off;
                                uint64_t hdr0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)nlen << 32);
                                uint64_t hdr1 = (uint64_t)nlen << 32;
                                memcpy(dst, &hdr0, 8); memcpy(dst + 8, &hdr1, 8);
                                memcpy(dst + 16, sdata + a, nlen);
                                *out_res = PTAG_STRING | (uint64_t)off;
                                return 1;
                            }
                        }
                    }
                }
            }
        }
    } else if (bid == 81u) {
        /* Number.isNaN(x) inline C fast path */
        uint32_t ok = 0u;
        if (slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
            double d = u64_to_f64(slow_args[0]);
            ok = (uint32_t)(d != d);
        }
        *out_res = ETAG_BOOL | (uint64_t)ok;
        return 1;
    } else if (bid == 90u && slow_argc == 1u && slow_args[0] < FIRST_TAG_BITS) {
        /* Math.abs(x) inline C fast path */
        *out_res = f64_to_u64(fabs(u64_to_f64(slow_args[0])));
        return 1;
    } else if (bid == 31u) {
        /* Array.isArray(x) inline C fast path (falls back to Rust only for Proxy) */
        if (slow_argc == 0u || (slow_args[0] & PTAG_MASK) != PTAG_OBJECT) {
            *out_res = ETAG_FALSE;
            return 1;
        }
        uint32_t obj_off = (uint32_t)slow_args[0];
        uint8_t k = cage[obj_off];
        if (k == CELL_ARRAY || obj_off == vm->array_proto) {
            *out_res = ETAG_TRUE;
            return 1;
        }
        if (k != CELL_PROXY) {
            *out_res = ETAG_FALSE;
            return 1;
        }
    } else if (bid == 38u && slow_argc == 1u && (slow_this & PTAG_MASK) == PTAG_OBJECT) {
        /* Array.prototype.includes(x) 1-arg inline C fast path for packed arrays */
        const uint8_t *arr = cage + (uint32_t)slow_this;
        uint64_t ahdr; memcpy(&ahdr, arr, 8);
        uint32_t ameta = (uint32_t)ahdr;
        uint32_t alen = (uint32_t)(ahdr >> 32);
        uint32_t st_off; memcpy(&st_off, arr + 12, 4);
        if ((ameta & 0xffu) == CELL_ARRAY) {
            if (alen == 0u) {
                *out_res = ETAG_FALSE;
                return 1;
            }
            uint16_t ek = (uint16_t)(ameta >> 16);
            uint64_t needle = slow_args[0];
            if (st_off != 0u && ek == 0u && needle < FIRST_TAG_BITS) {
                uint32_t st_len; memcpy(&st_len, cage + st_off + 8, 4);
                if (alen <= st_len) {
                    const double *dp = (const double *)(cage + st_off + 16);
                    double nd = u64_to_f64(needle);
                    uint32_t found = 0u;
                    if (nd == nd) {
                        for (uint32_t _i = 0; _i < alen; _i++) {
                            if (dp[_i] == nd) { found = 1u; break; }
                        }
                    } else {
                        for (uint32_t _i = 0; _i < alen; _i++) {
                            if (dp[_i] != dp[_i]) { found = 1u; break; }
                        }
                    }
                    *out_res = ETAG_BOOL | (uint64_t)found;
                    return 1;
                }
            } else if (st_off != 0u && ek == 1u && (needle & PTAG_MASK) != PTAG_STRING) {
                uint32_t st_len; memcpy(&st_len, cage + st_off + 8, 4);
                if (alen <= st_len) {
                    const uint32_t *sp = (const uint32_t *)(cage + st_off + 16);
                    uint32_t found = 0u;
                    if (needle < FIRST_TAG_BITS) {
                        double nd = u64_to_f64(needle);
                        int nd_nan = (nd != nd);
                        for (uint32_t _i = 0; _i < alen; _i++) {
                            uint64_t ev = unpack_sv(cage, sp[_i]);
                            if (ev < FIRST_TAG_BITS) {
                                double ed = u64_to_f64(ev);
                                if (nd_nan ? (ed != ed) : (ed == nd)) { found = 1u; break; }
                            }
                        }
                    } else {
                        for (uint32_t _i = 0; _i < alen; _i++) {
                            if (unpack_sv(cage, sp[_i]) == needle) { found = 1u; break; }
                        }
                    }
                    *out_res = ETAG_BOOL | (uint64_t)found;
                    return 1;
                }
            }
        }
    } else if (bid == 70u && (slow_this & PTAG_MASK) == PTAG_STRING) {
        /* String.prototype.toLowerCase() inline C fast path for ASCII */
        const uint8_t *sc = cage + (uint32_t)slow_this;
        uint64_t shdr; memcpy(&shdr, sc, 8);
        uint32_t smeta = (uint32_t)shdr;
        uint32_t slen = (uint32_t)(shdr >> 32);
        const uint8_t *sdata; uint32_t sbytes;
        if ((smeta & FLAG_TWO_BYTE) == 0u && str_raw_view(cage, sc, smeta, &sdata, &sbytes)) {
            int has_upper = 0, has_non_ascii = 0;
            for (uint32_t _i = 0; _i < slen; _i++) {
                uint8_t ch = sdata[_i];
                if (__builtin_expect(ch >= 0x80u, 0)) { has_non_ascii = 1; break; }
                if (ch >= (uint8_t)'A' && ch <= (uint8_t)'Z') has_upper = 1;
            }
            if (__builtin_expect(!has_non_ascii, 1)) {
                if (!has_upper) {
                    *out_res = slow_this;
                    return 1;
                }
                if (!vm->gc_stress && slen <= 256u) {
                    uint32_t sz = (16u + slen + 7u) & ~7u;
                    if (__builtin_expect(vm->nursery_ptr + sz <= vm->nursery_end, 1)) {
                        uint32_t off = vm->nursery_ptr;
                        vm->nursery_ptr = off + sz;
                        uint8_t *dst = cage + off;
                        uint64_t hdr0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)slen << 32);
                        uint64_t hdr1 = (uint64_t)slen << 32;
                        memcpy(dst, &hdr0, 8);
                        memcpy(dst + 8, &hdr1, 8);
                        uint8_t *out = dst + 16;
                        for (uint32_t _i = 0; _i < slen; _i++) {
                            uint8_t ch = sdata[_i];
                            out[_i] = (ch >= (uint8_t)'A' && ch <= (uint8_t)'Z') ? (uint8_t)(ch + 32u) : ch;
                        }
                        *out_res = PTAG_STRING | (uint64_t)off;
                        return 1;
                    }
                }
            }
        }
    } else if (bid == 66u && slow_argc == 1u
        && (slow_this & PTAG_MASK) == PTAG_STRING
        && (slow_args[0] & PTAG_MASK) == PTAG_STRING) {
        /* String.prototype.startsWith(needle) inline C fast path for 1-byte strings */
        const uint8_t *sa = cage + (uint32_t)slow_this;
        const uint8_t *sb = cage + (uint32_t)slow_args[0];
        uint64_t ha, hb; memcpy(&ha, sa, 8); memcpy(&hb, sb, 8);
        uint32_t ma = (uint32_t)ha, mb = (uint32_t)hb;
        const uint8_t *da, *db; uint32_t ba, bb;
        if (((ma | mb) & FLAG_TWO_BYTE) == 0u
            && str_raw_view(cage, sa, ma, &da, &ba) && str_raw_view(cage, sb, mb, &db, &bb)) {
            uint32_t la = (uint32_t)(ha >> 32), lb = (uint32_t)(hb >> 32);
            uint32_t ok = (lb <= la) && (lb == 0u || memcmp(da, db, lb) == 0);
            *out_res = ETAG_BOOL | (uint64_t)ok;
            return 1;
        }
    } else if ((bid == 65u || bid == 64u) && slow_argc == 1u
        && (slow_this & PTAG_MASK) == PTAG_STRING
        && (slow_args[0] & PTAG_MASK) == PTAG_STRING) {
        /* String.prototype.includes / indexOf 1-arg inline C fast path for 1-byte strings */
        const uint8_t *sa = cage + (uint32_t)slow_this;
        const uint8_t *sb = cage + (uint32_t)slow_args[0];
        uint64_t ha, hb; memcpy(&ha, sa, 8); memcpy(&hb, sb, 8);
        uint32_t ma = (uint32_t)ha, mb = (uint32_t)hb;
        const uint8_t *da, *db; uint32_t ba, bb;
        if (((ma | mb) & FLAG_TWO_BYTE) == 0u
            && str_raw_view(cage, sa, ma, &da, &ba) && str_raw_view(cage, sb, mb, &db, &bb)) {
            uint32_t la = (uint32_t)(ha >> 32), lb = (uint32_t)(hb >> 32);
            int32_t found = -1;
            if (lb == 0u) {
                found = 0;
            } else if (lb <= la) {
                uint8_t first = db[0];
                uint32_t limit = la - lb + 1u;
                const uint8_t *p = da;
                const uint8_t *end = da + limit;
                while (p < end) {
                    const uint8_t *hit = (const uint8_t *)memchr(p, first, (size_t)(end - p));
                    if (!hit) break;
                    if (lb == 1u || memcmp(hit + 1, db + 1, lb - 1u) == 0) {
                        found = (int32_t)(hit - da);
                        break;
                    }
                    p = hit + 1;
                }
            }
            *out_res = (bid == 65u)
                ? (ETAG_BOOL | (uint64_t)(found >= 0))
                : f64_to_u64((double)found);
            return 1;
        }
    } else if (bid == 62u && !vm->gc_stress
        && (slow_this & PTAG_MASK) == PTAG_STRING
        && slow_argc >= 1u && slow_argc <= 2u
        && slow_args[0] < FIRST_TAG_BITS
        && (slow_argc == 1u || slow_args[1] < FIRST_TAG_BITS || slow_args[1] == ETAG_UNDEFINED)) {
        /* String.prototype.slice inline C fast path for 1-byte strings */
        const uint8_t *sc = cage + (uint32_t)slow_this;
        uint64_t shdr; memcpy(&shdr, sc, 8);
        uint32_t smeta = (uint32_t)shdr;
        uint32_t slen = (uint32_t)(shdr >> 32);
        const uint8_t *sdata; uint32_t sbytes;
        if ((smeta & FLAG_TWO_BYTE) == 0u && str_raw_view(cage, sc, smeta, &sdata, &sbytes)) {
            double d0 = u64_to_f64(slow_args[0]);
            if (__builtin_expect(d0 == d0 && d0 >= -2147483648.0 && d0 <= 2147483647.0, 1)) {
                int32_t ilen = (int32_t)slen;
                int32_t s0 = (int32_t)d0;
                if (s0 < 0) { s0 += ilen; if (s0 < 0) s0 = 0; }
                else if (s0 > ilen) s0 = ilen;
                int32_t e0 = ilen;
                int e_ok = 1;
                if (slow_argc == 2u && slow_args[1] != ETAG_UNDEFINED) {
                    double d1 = u64_to_f64(slow_args[1]);
                    if (__builtin_expect(d1 == d1 && d1 >= -2147483648.0 && d1 <= 2147483647.0, 1)) {
                        e0 = (int32_t)d1;
                        if (e0 < 0) { e0 += ilen; if (e0 < 0) e0 = 0; }
                        else if (e0 > ilen) e0 = ilen;
                    } else {
                        e_ok = 0;
                    }
                }
                if (e_ok) {
                    if (s0 == 0 && e0 == ilen) {
                        *out_res = slow_this;
                        return 1;
                    }
                    if (e0 > s0) {
                        uint32_t nlen = (uint32_t)(e0 - s0);
                        if (nlen == 1u && sdata[s0] < 128u) {
                            uint32_t cp = vm->ascii_chars[sdata[s0]];
                            if (cp != 0u) {
                                *out_res = PTAG_STRING | (uint64_t)cp;
                                return 1;
                            }
                        }
                        if (nlen <= 512u) {
                            uint32_t sz = (16u + nlen + 7u) & ~7u;
                            if (__builtin_expect(vm->nursery_ptr + sz <= vm->nursery_end, 1)) {
                                uint32_t off = vm->nursery_ptr;
                                vm->nursery_ptr = off + sz;
                                uint8_t *dst = cage + off;
                                uint64_t hdr0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)nlen << 32);
                                uint64_t hdr1 = (uint64_t)nlen << 32;
                                memcpy(dst, &hdr0, 8);
                                memcpy(dst + 8, &hdr1, 8);
                                memcpy(dst + 16, sdata + s0, nlen);
                                *out_res = PTAG_STRING | (uint64_t)off;
                                return 1;
                            }
                        }
                    }
                }
            }
        }
    } else if (bid == 33u && slow_argc >= 1u && slow_argc <= 16u && (slow_this & PTAG_MASK) == PTAG_OBJECT) {
        /* Array.prototype.push(x1..x16) inline C fast path */
        uint8_t *arr = cage + (uint32_t)slow_this;
        uint64_t ahdr; memcpy(&ahdr, arr, 8);
        uint32_t ameta = (uint32_t)ahdr;
        uint32_t alen = (uint32_t)(ahdr >> 32);
        uint32_t st_off, props;
        memcpy(&st_off, arr + 12, 4);
        memcpy(&props, arr + 16, 4);
        if (__builtin_expect((ameta & 0xffu) == CELL_ARRAY && (ameta & FLAG_FROZEN) == 0u
            && props == 0u && st_off != 0u, 1)) {
            uint16_t ek = (uint16_t)(ameta >> 16);
            uint8_t *st = cage + st_off;
            uint32_t cap; memcpy(&cap, st + 4, 4);
            if (__builtin_expect(alen + slow_argc <= cap, 1)) {
                if (ek == 1u) {
                    uint32_t svs[16];
                    int all_ok = 1;
                    for (uint32_t _i = 0; _i < slow_argc; _i++) {
                        if (!pack_sv_noalloc(slow_args[_i], &svs[_i])) { all_ok = 0; break; }
                    }
                    if (all_ok) {
                        for (uint32_t _i = 0; _i < slow_argc; _i++) {
                            memcpy(st + 16 + (size_t)(alen + _i) * 4u, &svs[_i], 4);
                            check_write_barrier(vm, cage, st_off, svs[_i]);
                        }
                        uint32_t nl = alen + slow_argc;
                        memcpy(st + 8, &nl, 4);
                        memcpy(arr + 4, &nl, 4);
                        *out_res = f64_to_u64((double)nl);
                        return 1;
                    }
                } else if (ek == 0u) {
                    int all_num = 1;
                    for (uint32_t _i = 0; _i < slow_argc; _i++) {
                        if (slow_args[_i] >= FIRST_TAG_BITS) { all_num = 0; break; }
                    }
                    if (all_num) {
                        for (uint32_t _i = 0; _i < slow_argc; _i++) {
                            double dv = u64_to_f64(slow_args[_i]);
                            memcpy(st + 16 + (size_t)(alen + _i) * 8u, &dv, 8);
                        }
                        uint32_t nl = alen + slow_argc;
                        memcpy(st + 8, &nl, 4);
                        memcpy(arr + 4, &nl, 4);
                        *out_res = f64_to_u64((double)nl);
                        return 1;
                    }
                }
            }
        }
    } else if (bid == 34u && (slow_this & PTAG_MASK) == PTAG_OBJECT) {
        /* Array.prototype.pop() inline C fast path for dense non-frozen arrays */
        uint8_t *arr = cage + (uint32_t)slow_this;
        uint64_t ahdr; memcpy(&ahdr, arr, 8);
        uint32_t ameta = (uint32_t)ahdr;
        uint32_t alen = (uint32_t)(ahdr >> 32);
        uint32_t st_off, props;
        memcpy(&st_off, arr + 12, 4);
        memcpy(&props, arr + 16, 4);
        if (__builtin_expect((ameta & 0xffu) == CELL_ARRAY && (ameta & FLAG_FROZEN) == 0u
            && props == 0u && st_off != 0u, 1)) {
            if (alen == 0u) {
                *out_res = ETAG_UNDEFINED;
                return 1;
            }
            uint16_t ek = (uint16_t)(ameta >> 16);
            uint8_t *st = cage + st_off;
            uint32_t st_len; memcpy(&st_len, st + 8, 4);
            uint32_t nl = alen - 1u;
            if (ek == 0u && nl < st_len) {
                double dv; memcpy(&dv, st + 16 + (size_t)nl * 8u, 8);
                memcpy(st + 8, &nl, 4);
                memcpy(arr + 4, &nl, 4);
                *out_res = f64_to_u64(dv);
                return 1;
            } else if (ek == 1u && nl < st_len) {
                uint32_t sv; memcpy(&sv, st + 16 + (size_t)nl * 4u, 4);
                if (__builtin_expect(sv != SV_EMPTY, 1)) {
                    memcpy(st + 8, &nl, 4);
                    memcpy(arr + 4, &nl, 4);
                    *out_res = unpack_sv(cage, sv);
                    return 1;
                }
            }
        }
    } else if (bid == 5u) {
        /* Global isNaN(x) inline C fast path */
        if (slow_argc == 0u) {
            *out_res = ETAG_TRUE;
            return 1;
        }
        uint64_t a0 = slow_args[0];
        if (__builtin_expect(a0 < FIRST_TAG_BITS, 1)) {
            double d = u64_to_f64(a0);
            *out_res = (d != d) ? ETAG_TRUE : ETAG_FALSE;
            return 1;
        }
        if (a0 == ETAG_UNDEFINED) {
            *out_res = ETAG_TRUE;
            return 1;
        }
        if (a0 == ETAG_NULL || a0 == ETAG_FALSE || a0 == ETAG_TRUE) {
            *out_res = ETAG_FALSE;
            return 1;
        }
    } else if (bid == 69u && (slow_this & PTAG_MASK) == PTAG_STRING) {
        /* String.prototype.trim() inline C fast path for 1-byte Latin-1/ASCII strings */
        const uint8_t *sc = cage + (uint32_t)slow_this;
        uint64_t shdr; memcpy(&shdr, sc, 8);
        uint32_t smeta = (uint32_t)shdr;
        uint32_t slen = (uint32_t)(shdr >> 32);
        const uint8_t *sdata; uint32_t sbytes;
        if ((smeta & FLAG_TWO_BYTE) == 0u && str_raw_view(cage, sc, smeta, &sdata, &sbytes)) {
            uint32_t s = 0u, e = slen;
            while (s < e) {
                uint8_t c = sdata[s];
                if (c == 0x20u || (c >= 0x09u && c <= 0x0Du) || c == 0xA0u) s++;
                else break;
            }
            while (e > s) {
                uint8_t c = sdata[e - 1u];
                if (c == 0x20u || (c >= 0x09u && c <= 0x0Du) || c == 0xA0u) e--;
                else break;
            }
            if (s == 0u && e == slen) {
                *out_res = slow_this;
                return 1;
            }
            uint32_t nlen = e - s;
            if (!vm->gc_stress && nlen <= 1024u) {
                if (nlen == 1u && sdata[s] < 128u && vm->ascii_chars[sdata[s]] != 0u) {
                    *out_res = PTAG_STRING | (uint64_t)vm->ascii_chars[sdata[s]];
                    return 1;
                }
                uint32_t sz = (16u + nlen + 7u) & ~7u;
                if (__builtin_expect(vm->nursery_ptr + sz <= vm->nursery_end, 1)) {
                    uint32_t off = vm->nursery_ptr;
                    vm->nursery_ptr = off + sz;
                    uint8_t *dst = cage + off;
                    uint64_t hdr0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)nlen << 32);
                    uint64_t hdr1 = (uint64_t)nlen << 32;
                    memcpy(dst, &hdr0, 8);
                    memcpy(dst + 8, &hdr1, 8);
                    if (nlen > 0u) memcpy(dst + 16, sdata + s, nlen);
                    *out_res = PTAG_STRING | (uint64_t)off;
                    return 1;
                }
            }
        }
    } else if (((bid >= 424u && bid <= 431u && bid != 430u) || (bid >= 434u && bid <= 441u && bid != 440u))
        && vm->dataview_shape_id != 0u && (slow_this & PTAG_MASK) == PTAG_OBJECT) {
        /* DataView.prototype.{get,set}{Int8,Uint8,Int16,Uint16,Int32,Uint32,Float64} C fast path */
        const uint8_t *dvo = cage + (uint32_t)slow_this;
        uint64_t dhdr; memcpy(&dhdr, dvo, 8);
        if (__builtin_expect(((uint32_t)dhdr & 0xffu) == CELL_OBJECT
            && (uint32_t)(dhdr >> 32) == vm->dataview_shape_id
            && ((uint32_t)dhdr >> 16) >= 3u, 1)) {
            uint64_t off_v = slow_argc >= 1u ? slow_args[0] : ETAG_UNDEFINED;
            int32_t goff = 0; int ok = 1;
            if (off_v < FIRST_TAG_BITS) {
                double od = u64_to_f64(off_v);
                if (od >= 0.0 && od <= 2147483632.0 && (double)(int32_t)od == od) goff = (int32_t)od;
                else ok = 0;
            } else if (off_v != ETAG_UNDEFINED) ok = 0;
            if (ok) {
                uint32_t sv0, sv1, sv2;
                memcpy(&sv0, dvo + 16, 4); memcpy(&sv1, dvo + 20, 4); memcpy(&sv2, dvo + 24, 4);
                uint64_t ab_v = unpack_sv(cage, sv0), voff_v = unpack_sv(cage, sv1), vlen_v = unpack_sv(cage, sv2);
                if (__builtin_expect((ab_v & PTAG_MASK) == PTAG_OBJECT
                    && voff_v < FIRST_TAG_BITS && vlen_v < FIRST_TAG_BITS, 1)) {
                    const uint8_t *ab = cage + (uint32_t)ab_v;
                    uint64_t abhdr; memcpy(&abhdr, ab, 8);
                    uint8_t *ab_dp; memcpy(&ab_dp, ab + 16, sizeof(ab_dp));
                    uint32_t voff = (uint32_t)u64_to_f64(voff_v), vlen = (uint32_t)u64_to_f64(vlen_v);
                    uint32_t ab_len = (uint32_t)(abhdr >> 32), ugoff = (uint32_t)goff;
                    int is_get = (bid <= 431u);
                    uint32_t k = is_get ? (bid - 424u) : (bid - 434u);
                    uint32_t width = (k <= 1u) ? 1u : (k <= 3u) ? 2u : (k <= 5u) ? 4u : 8u;
                    if (__builtin_expect(ab_dp != NULL && ((uint32_t)abhdr & 0xffu) == CELL_ARRAY_BUFFER
                        && ugoff + width <= vlen && voff + ugoff + width <= ab_len, 1)) {
                        uint8_t *cell_p = ab_dp + voff + ugoff;
                        if (is_get) {
                            int le = 0;
                            if (width > 1u && slow_argc >= 2u) {
                                uint64_t lev = slow_args[1];
                                if (lev == ETAG_TRUE) le = 1;
                                else if (lev != ETAG_FALSE && lev != ETAG_UNDEFINED) ok = 0;
                            }
                            if (ok) {
                                double dv = 0.0;
                                if (k == 0u) dv = (double)(int8_t)cell_p[0];
                                else if (k == 1u) dv = (double)cell_p[0];
                                else if (k <= 3u) {
                                    uint16_t raw; memcpy(&raw, cell_p, 2);
                                    if (!le) raw = __builtin_bswap16(raw);
                                    dv = (k == 2u) ? (double)(int16_t)raw : (double)raw;
                                } else if (k <= 5u) {
                                    uint32_t raw; memcpy(&raw, cell_p, 4);
                                    if (!le) raw = __builtin_bswap32(raw);
                                    dv = (k == 4u) ? (double)(int32_t)raw : (double)raw;
                                } else {
                                    uint64_t raw; memcpy(&raw, cell_p, 8);
                                    if (!le) raw = __builtin_bswap64(raw);
                                    memcpy(&dv, &raw, 8);
                                }
                                *out_res = f64_to_u64(dv);
                                return 1;
                            }
                        } else if (slow_argc >= 2u && slow_args[1] < FIRST_TAG_BITS) {
                            int le = 0;
                            if (width > 1u && slow_argc >= 3u) {
                                uint64_t lev = slow_args[2];
                                if (lev == ETAG_TRUE) le = 1;
                                else if (lev != ETAG_FALSE && lev != ETAG_UNDEFINED) ok = 0;
                            }
                            if (ok) {
                                double sv_d = u64_to_f64(slow_args[1]);
                                if (k <= 1u) {
                                    cell_p[0] = (uint8_t)(uint32_t)js_to_i32(sv_d);
                                } else if (k <= 3u) {
                                    uint16_t raw = (uint16_t)(uint32_t)js_to_i32(sv_d);
                                    if (!le) raw = __builtin_bswap16(raw);
                                    memcpy(cell_p, &raw, 2);
                                } else if (k <= 5u) {
                                    uint32_t raw = (uint32_t)js_to_i32(sv_d);
                                    if (!le) raw = __builtin_bswap32(raw);
                                    memcpy(cell_p, &raw, 4);
                                } else {
                                    uint64_t raw; memcpy(&raw, &sv_d, 8);
                                    if (!le) raw = __builtin_bswap64(raw);
                                    memcpy(cell_p, &raw, 8);
                                }
                                *out_res = ETAG_UNDEFINED;
                                return 1;
                            }
                        }
                    }
                }
            }
        }
    } else if ((bid == 172u || bid == 171u) && vm->fuel_remaining_u64 == UINT64_MAX
        && (slow_this & PTAG_MASK) == PTAG_OBJECT
        && slow_argc >= 1u && (slow_args[0] & PTAG_MASK) == PTAG_STRING) {
        /* RegExp.prototype.test(172) / exec(171) C fast paths (unlimited-fuel only) */
        const uint8_t *re = cage + (uint32_t)slow_this;
        uint64_t rhdr; memcpy(&rhdr, re, 8);
        uint32_t rproto, rflags, rli, rprops;
        memcpy(&rproto, re + 8, 4);
        memcpy(&rflags, re + 16, 4);
        memcpy(&rli, re + 20, 4);
        memcpy(&rprops, re + 24, 4);
        uint32_t cid = (uint32_t)(rhdr >> 32);
        if (__builtin_expect(((uint32_t)rhdr & 0xffu) == CELL_REGEXP
            && rproto == vm->regexp_proto && rprops == 0u
            && (rli & 7u) == STAG_SMI
            && (rflags & (1u | 16u | 32u)) == 0u
            && cid < vm->num_regexp_fast, 1)) {
            const RegExpFastEntry *fe = &vm->regexp_fast[cid];
            if (fe->kind != 0u) {
                const uint8_t *sc = cage + (uint32_t)slow_args[0];
                uint64_t shdr; memcpy(&shdr, sc, 8);
                uint32_t smeta = (uint32_t)shdr;
                uint32_t slen = (uint32_t)(shdr >> 32);
                const uint8_t *sdata; uint32_t sbytes;
                if ((smeta & FLAG_TWO_BYTE) == 0u && str_raw_view(cage, sc, smeta, &sdata, &sbytes)) {
                    if (fe->kind == 1u && bid == 172u) {
                        uint64_t m0 = fe->mask_lo, m1 = fe->mask_hi;
                        uint32_t bail = fe->aux;
                        int bailed = 0;
                        for (uint32_t _i = 0; _i < slen; _i++) {
                            uint8_t ch = sdata[_i];
                            if (ch < 128u) {
                                uint64_t m = (ch < 64u) ? m0 : m1;
                                if ((m >> (ch & 63u)) & 1ull) {
                                    *out_res = ETAG_TRUE;
                                    return 1;
                                }
                            } else if (bail) {
                                bailed = 1;
                                break;
                            }
                        }
                        if (!bailed) {
                            *out_res = ETAG_FALSE;
                            return 1;
                        }
                    } else if (fe->kind == 3u && bid == 172u) {
                        *out_res = (slen > 0u && memchr(sdata, (int)fe->aux, slen) != NULL)
                            ? ETAG_TRUE : ETAG_FALSE;
                        return 1;
                    } else if (fe->kind == 2u) {
                        if (slen == 0u) {
                            *out_res = (bid == 172u) ? ETAG_FALSE : ETAG_NULL;
                            return 1;
                        }
                        uint8_t ch = sdata[0];
                        if (ch < 128u) {
                            uint64_t m = (ch < 64u) ? fe->mask_lo : fe->mask_hi;
                            if (((m >> (ch & 63u)) & 1ull) == 0ull) {
                                *out_res = (bid == 172u) ? ETAG_FALSE : ETAG_NULL;
                                return 1;
                            }
                        }
                    }
                }
            }
        }
    } else if (bid == 21u && vm->obj_to_str[0] != 0u) {
        /* Object.prototype.toString C fast path */
        if (slow_this == ETAG_UNDEFINED) {
            *out_res = PTAG_STRING | (uint64_t)vm->obj_to_str[0];
            return 1;
        }
        if (slow_this == ETAG_NULL) {
            *out_res = PTAG_STRING | (uint64_t)vm->obj_to_str[1];
            return 1;
        }
        if (__builtin_expect(vm->to_string_tag_clean_epoch == vm->proto_epoch, 1)) {
            if (slow_this < FIRST_TAG_BITS) {
                *out_res = PTAG_STRING | (uint64_t)vm->obj_to_str[3];
                return 1;
            }
            if ((slow_this & PTAG_MASK) == PTAG_STRING) {
                *out_res = PTAG_STRING | (uint64_t)vm->obj_to_str[4];
                return 1;
            }
            if (slow_this == ETAG_TRUE || slow_this == ETAG_FALSE) {
                *out_res = PTAG_STRING | (uint64_t)vm->obj_to_str[2];
                return 1;
            }
            if ((slow_this & PTAG_MASK) == PTAG_OBJECT) {
                const uint8_t *o = cage + (uint32_t)slow_this;
                uint8_t k = o[0];
                if (k == CELL_ARRAY) {
                    uint32_t aproto, aprops;
                    memcpy(&aproto, o + 8, 4);
                    memcpy(&aprops, o + 16, 4);
                    if (aproto == vm->array_proto && aprops == 0u) {
                        *out_res = PTAG_STRING | (uint64_t)vm->obj_to_str[5];
                        return 1;
                    }
                } else if (k == CELL_CLOSURE || k == CELL_NATIVE_FN) {
                    uint32_t fproto, fprops;
                    memcpy(&fproto, o + 8, 4);
                    memcpy(&fprops, o + 16, 4);
                    if (fproto == vm->function_proto && fprops == 0u) {
                        *out_res = PTAG_STRING | (uint64_t)vm->obj_to_str[6];
                        return 1;
                    }
                }
            }
        }
    } else if (bid == 409u && !vm->gc_stress
        && vm->iter_obj_shape != 0u && vm->iter_result_shape != 0u
        && (slow_this & PTAG_MASK) == PTAG_OBJECT
        && vm->nursery_ptr + 24u <= vm->nursery_end) {
        /* IteratorNext(409) C fast path for MapKeys(4)/MapValues(5)/SetValues(7) & exhausted */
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
                } else if (kind_raw == 4 || kind_raw == 5 || kind_raw == 7) {
                    uint32_t tgt_sv = isl[0];
                    if ((tgt_sv & 7u) == STAG_OBJECT) {
                        const uint8_t *col = cage + (tgt_sv & ~7u);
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
                            uint32_t elen; memcpy(&elen, ent + 8, 4);
                            const uint32_t *eslots = (const uint32_t *)(ent + 16);
                            for (uint32_t i = idx * stride; i + stride <= elen; i += stride) {
                                if (eslots[i] != SV_EMPTY) {
                                    res_val_sv = (kind_raw == 5) ? eslots[i + 1u] : eslots[i];
                                    res_done_sv = SV_FALSE;
                                    uint32_t ni = i / stride + 1u;
                                    isl[1] = (ni << 3) | STAG_SMI;
                                    isl[3] = (it_ep << 3) | STAG_SMI;
                                    found = 1u;
                                    break;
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
    } else if ((bid == 20u && slow_argc >= 1u) || (bid == 19u && slow_argc >= 2u)) {
        /* Object.prototype.hasOwnProperty / Object.hasOwn fast hit via by_val_get cache */
        uint64_t ov = (bid == 20u) ? slow_this : slow_args[0];
        uint64_t kv = (bid == 20u) ? slow_args[0] : slow_args[1];
        if ((ov & PTAG_MASK) == PTAG_OBJECT && (kv & PTAG_MASK) == PTAG_STRING) {
            const uint8_t *o = cage + (uint32_t)ov;
            uint64_t ohdr; memcpy(&ohdr, o, 8);
            if (((uint32_t)ohdr & 0xffu) == CELL_OBJECT) {
                uint32_t sh = (uint32_t)(ohdr >> 32), kp = (uint32_t)kv;
                const ByValEntry *be = &vm->by_val_get[((sh * 2654435761u) ^ (kp * 40503u)) & 255u];
                if (be->shape_id == sh && be->key_str == kp) {
                    *out_res = ETAG_TRUE;
                    return 1;
                }
            }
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
