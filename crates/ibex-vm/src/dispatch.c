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
#include "ibex_isa_gen.h"

/*
 * Shared zero-GC-safepoint C fast paths for hot native builtins.
 * Used by both `dispatch.c` (`L_call_native_slow`) and `ibex-aot` (avoiding
 * register spills and Rust FFI crossings on hot string/array/map/set/math calls).
 */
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
            if (idx >= 0 && (uint32_t)idx < slen && str_raw_view(sc, smeta, &sdata, &sbytes)) {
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
        /* Math.floor inline C fast path */
        *out_res = f64_to_u64(floor(u64_to_f64(slow_args[0])));
        return 1;
    } else if ((bid == 95u || bid == 96u) && slow_argc == 2u
        && slow_args[0] < FIRST_TAG_BITS && slow_args[1] < FIRST_TAG_BITS) {
        /* Math.min / Math.max 2-arg inline C fast path */
        double da = u64_to_f64(slow_args[0]), db = u64_to_f64(slow_args[1]);
        uint64_t out;
        if (da != da || db != db) {
            out = CANONICAL_NAN_BITS;
        } else if (da == 0.0 && db == 0.0) {
            out = (bid == 95u) ? (slow_args[0] | slow_args[1]) : (slow_args[0] & slow_args[1]);
        } else {
            out = (bid == 95u) ? (da < db ? slow_args[0] : slow_args[1])
                               : (da > db ? slow_args[0] : slow_args[1]);
        }
        *out_res = out;
        return 1;
    } else if ((bid == 211u || bid == 213u || bid == 222u)
        && slow_argc >= 1u
        && (slow_this & PTAG_MASK) == PTAG_OBJECT
        && (slow_args[0] & PTAG_MASK) == PTAG_STRING) {
        /* Map.prototype.get/has & Set.prototype.has inline C fast path for 1-byte string keys */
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
            if ((cmeta >> 16) == 0u && ht_off != 0u && ent_off != 0u) {
                uint32_t koff = (uint32_t)slow_args[0];
                uint8_t *ks = cage + koff;
                uint64_t khdr; memcpy(&khdr, ks, 8);
                uint32_t kmeta = (uint32_t)khdr;
                uint32_t klen = (uint32_t)(khdr >> 32);
                const uint8_t *kd; uint32_t kb;
                if ((kmeta & FLAG_TWO_BYTE) == 0u && str_raw_view(ks, kmeta, &kd, &kb)) {
                    uint32_t khash; memcpy(&khash, ks + 8, 4);
                    if (khash == 0u) {
                        uint32_t h = 0x811c9dc5u;
                        for (uint32_t _i = 0; _i < klen; _i++) {
                            h ^= (uint32_t)kd[_i];
                            h *= 0x01000193u;
                        }
                        khash = h;
                        if ((kmeta & 0xffu) == CELL_STRING_INLINE && (kmeta & FLAG_COW) == 0u) {
                            memcpy(ks + 8, &khash, 4);
                        }
                    }
                    const uint8_t *ht = cage + ht_off;
                    uint32_t hcap; memcpy(&hcap, ht + 8, 4);
                    if (__builtin_expect(hcap > 0u, 1)) {
                        const uint32_t *buckets = (const uint32_t *)(ht + 16);
                        const uint8_t *ent = cage + ent_off;
                        uint32_t elen; memcpy(&elen, ent + 8, 4);
                        const uint32_t *eslots = (const uint32_t *)(ent + 16);
                        uint32_t mask = hcap - 1u;
                        uint32_t pos = khash & mask;
                        int fallback = 0;
                        for (uint32_t _p = 0; _p < hcap; _p++) {
                            uint32_t b = buckets[pos];
                            if (b == 0u) {
                                *out_res = (bid == 211u) ? ETAG_UNDEFINED : ETAG_FALSE;
                                return 1;
                            }
                            if (b != 0xfffffffcu) {
                                uint32_t eidx = (uint32_t)((int32_t)b >> 3);
                                if (eidx < elen) {
                                    uint32_t sv_k = eslots[eidx];
                                    if ((sv_k & 7u) == STAG_STRING) {
                                        uint32_t eoff = sv_k & ~7u;
                                        int eq = (eoff == koff);
                                        if (!eq) {
                                            const uint8_t *es = cage + eoff;
                                            uint64_t ehdr; memcpy(&ehdr, es, 8);
                                            uint32_t emeta = (uint32_t)ehdr;
                                            uint32_t eslen = (uint32_t)(ehdr >> 32);
                                            if (eslen == klen) {
                                                const uint8_t *ed; uint32_t eb;
                                                if ((emeta & FLAG_TWO_BYTE) == 0u && str_raw_view(es, emeta, &ed, &eb)) {
                                                    eq = (klen == 0u || memcmp(ed, kd, klen) == 0);
                                                } else {
                                                    fallback = 1;
                                                    break;
                                                }
                                            }
                                        }
                                        if (eq) {
                                            *out_res = (bid == 211u)
                                                ? unpack_sv(cage, eslots[eidx + 1u])
                                                : ETAG_TRUE;
                                            return 1;
                                        }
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
        if ((smeta & FLAG_TWO_BYTE) == 0u && str_raw_view(sc, smeta, &sdata, &sbytes)) {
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
        if ((smeta & FLAG_TWO_BYTE) == 0u && str_raw_view(sc, smeta, &sdata, &sbytes)) {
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
            } else if (st_off != 0u && ek == 1u && (needle & PTAG_MASK) != PTAG_STRING) {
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
    } else if (bid == 70u && (slow_this & PTAG_MASK) == PTAG_STRING) {
        /* String.prototype.toLowerCase() inline C fast path for ASCII */
        const uint8_t *sc = cage + (uint32_t)slow_this;
        uint64_t shdr; memcpy(&shdr, sc, 8);
        uint32_t smeta = (uint32_t)shdr;
        uint32_t slen = (uint32_t)(shdr >> 32);
        const uint8_t *sdata; uint32_t sbytes;
        if ((smeta & FLAG_TWO_BYTE) == 0u && str_raw_view(sc, smeta, &sdata, &sbytes)) {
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
            && str_raw_view(sa, ma, &da, &ba) && str_raw_view(sb, mb, &db, &bb)) {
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
            && str_raw_view(sa, ma, &da, &ba) && str_raw_view(sb, mb, &db, &bb)) {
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
        if ((smeta & FLAG_TWO_BYTE) == 0u && str_raw_view(sc, smeta, &sdata, &sbytes)) {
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
    } else if (bid == 33u && slow_argc == 1u && (slow_this & PTAG_MASK) == PTAG_OBJECT) {
        /* Array.prototype.push(x) 1-arg inline C fast path */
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
            if (__builtin_expect(alen < cap, 1)) {
                if (ek == 1u) {
                    uint32_t sv;
                    if (pack_sv_noalloc(slow_args[0], &sv)) {
                        memcpy(st + 16 + (size_t)alen * 4u, &sv, 4);
                        check_write_barrier(vm, cage, st_off, sv);
                        uint32_t nl = alen + 1u;
                        memcpy(st + 8, &nl, 4);
                        memcpy(arr + 4, &nl, 4);
                        *out_res = f64_to_u64((double)nl);
                        return 1;
                    }
                } else if (ek == 0u && slow_args[0] < FIRST_TAG_BITS) {
                    double dv = u64_to_f64(slow_args[0]);
                    memcpy(st + 16 + (size_t)alen * 8u, &dv, 8);
                    uint32_t nl = alen + 1u;
                    memcpy(st + 8, &nl, 4);
                    memcpy(arr + 4, &nl, 4);
                    *out_res = f64_to_u64((double)nl);
                    return 1;
                }
            }
        }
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
                        _nxt->pad = 0u; \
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

#define NUM_BINOP(op_id_, expr_) \
    do { \
        uint64_t _a = regs[ip[2]], _b = regs[ip[3]]; \
        if (__builtin_expect((_a < FIRST_TAG_BITS) & (_b < FIRST_TAG_BITS), 1)) { \
            double da = u64_to_f64(_a), db = u64_to_f64(_b); \
            regs[ip[1]] = f64_to_u64(expr_); \
        } else { \
            PREP_SLOW(); \
            uint64_t _r = ibex_slow_num_binop(vm, (op_id_), _a, _b); \
            CHECK_SLOW_STATUS(); \
            regs[ip[1]] = _r; \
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
            PREP_SLOW(); \
            uint64_t _r = ibex_slow_num_unop(vm, (op_id_), _a); \
            CHECK_SLOW_STATUS(); \
            regs[ip[1]] = _r; \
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

L_handle_throw: {
    const uint8_t *_hip = ibex_slow_throw(vm, vm->exception);
    if (!_hip) return vm->status;
    fp = vm->fp; regs = fp->regs; ics = vm->funcs[fp->fn_id].ics; cage = vm->cage_base;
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
L_call_native_slow: {
    if (__builtin_expect((slow_callee & PTAG_MASK) == PTAG_OBJECT, 1)) {
        const uint8_t *nf = cage + (uint32_t)slow_callee;
        uint64_t nhdr; memcpy(&nhdr, nf, 8);
        if (__builtin_expect(((uint32_t)nhdr & 0xffu) == CELL_NATIVE_FN, 1)) {
            uint64_t nres = ETAG_UNDEFINED;
            if (ibex_try_call_native_fast(vm, cage, (uint32_t)(nhdr >> 32), slow_this, slow_args, slow_argc, &nres)) {
                regs[slow_dst] = nres;
                NEXT_AT(slow_ret_ip);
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
        vm->fp = fp; regs[slow_aot_nxt->dst_reg] = aot_ret; NEXT_AT(slow_aot_nxt->saved_ip);
    }
    if (st == DISPATCH_THROW) HANDLE_THROW(vm->exception);
    vm->fp = fp; return st;
}
}
