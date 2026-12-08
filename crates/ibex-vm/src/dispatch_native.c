/*
 * Out-of-line zero-GC-safepoint C fast paths for hot native builtins and private brands.
 * Compiled alongside dispatch.c and linked by both the interpreter and ibex-aot.
 */

#include "dispatch_abi.h"

static inline uint32_t clamp_slice_idx(double d, uint32_t len) {
    if (d != d) return 0u;
    if (d < 0.0) {
        double r = (double)len + trunc(d);
        return r <= 0.0 ? 0u : (uint32_t)r;
    }
    double t = trunc(d);
    return t >= (double)len ? len : (uint32_t)t;
}

int ibex_try_call_native_fast(
    VmState *vm,
    uint8_t *cage,
    uint32_t bid,
    uint64_t slow_this,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint32_t *budget_io,
    uint64_t *out_res
) {
    if ((bid >= 211u && bid <= 231u) || bid == 283u || bid == 409u) {
        return ibex_try_call_coll_fast(vm, cage, bid, slow_this, slow_args, slow_argc, out_res);
    }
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
            uint32_t smeta; memcpy(&smeta, sc, 4);
            const uint8_t *sdata;
            uint32_t slen, sbytes;
            if (str_raw_view(vm, cage, sc, smeta, &sdata, &slen, &sbytes)) {
                if (idx >= 0 && (uint32_t)idx < slen) {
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
                } else {
                    *out_res = CANONICAL_NAN_BITS;
                    return 1;
                }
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
    } else if (bid == 90u && slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
        /* @ref LLP 0018.003#20-step-0--complete-math-c-fast-paths-in-dispatch_nativec-zero-lockdown-gate — Math.abs fast path */
        *out_res = f64_to_u64(fabs(u64_to_f64(slow_args[0])));
        return 1;
    } else if (bid == 91u && slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(floor(u64_to_f64(slow_args[0])));
        return 1;
    } else if (bid == 92u && slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(ceil(u64_to_f64(slow_args[0])));
        return 1;
    } else if (bid == 93u && slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(ibex_math_round(u64_to_f64(slow_args[0])));
        return 1;
    } else if (bid == 94u && slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(trunc(u64_to_f64(slow_args[0])));
        return 1;
    } else if (bid == 99u && slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(sin(u64_to_f64(slow_args[0])));
        return 1;
    } else if (bid == 100u && slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(cos(u64_to_f64(slow_args[0])));
        return 1;
    } else if (bid == 101u && slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(log(u64_to_f64(slow_args[0])));
        return 1;
    } else if (bid == 102u && slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(exp(u64_to_f64(slow_args[0])));
        return 1;
    } else if (bid == 104u && slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(ibex_math_clz32(u64_to_f64(slow_args[0])));
        return 1;
    } else if (bid == 301u && slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(tan(u64_to_f64(slow_args[0])));
        return 1;
    } else if (bid == 304u && slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(atan(u64_to_f64(slow_args[0])));
        return 1;
    } else if (bid == 305u && slow_argc >= 2u
        && slow_args[0] < FIRST_TAG_BITS && slow_args[1] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(atan2(u64_to_f64(slow_args[0]), u64_to_f64(slow_args[1])));
        return 1;
    } else if (bid == 306u && slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(log2(u64_to_f64(slow_args[0])));
        return 1;
    } else if (bid == 307u && slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(log10(u64_to_f64(slow_args[0])));
        return 1;
    } else if (bid == 511u && slow_argc >= 1u && slow_args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64((double)(float)u64_to_f64(slow_args[0]));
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
    } else if (bid == 70u && (slow_this & PTAG_MASK) == PTAG_STRING) {
        /* String.prototype.toLowerCase() inline C fast path for ASCII */
        const uint8_t *sc = cage + (uint32_t)slow_this;
        uint32_t smeta; memcpy(&smeta, sc, 4);
        const uint8_t *sdata; uint32_t slen, sbytes;
        if ((smeta & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, sc, smeta, &sdata, &slen, &sbytes) && slen <= 4096u) {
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
        uint32_t ma, mb; memcpy(&ma, sa, 4); memcpy(&mb, sb, 4);
        const uint8_t *da, *db; uint32_t la, lb, ba, bb;
        if (((ma | mb) & FLAG_TWO_BYTE) == 0u
            && str_raw_view(vm, cage, sa, ma, &da, &la, &ba) && str_raw_view(vm, cage, sb, mb, &db, &lb, &bb)
            && lb <= 4096u) {
            uint32_t ok = (lb <= la) && (lb == 0u || memcmp(da, db, lb) == 0);
            *out_res = ETAG_BOOL | (uint64_t)ok;
            return 1;
        }
    } else if ((bid == 65u || bid == 64u) && (slow_argc == 1u || slow_argc == 2u)
        && (slow_this & PTAG_MASK) == PTAG_STRING
        && (slow_args[0] & PTAG_MASK) == PTAG_STRING
        && (slow_argc == 1u || slow_args[1] < FIRST_TAG_BITS || slow_args[1] == ETAG_UNDEFINED)) {
        /* String.prototype.includes / indexOf 1..2-arg inline C fast path for 1-byte strings */
        const uint8_t *sa = cage + (uint32_t)slow_this;
        const uint8_t *sb = cage + (uint32_t)slow_args[0];
        uint32_t ma, mb; memcpy(&ma, sa, 4); memcpy(&mb, sb, 4);
        const uint8_t *da, *db; uint32_t la, lb, ba, bb;
        if (((ma | mb) & FLAG_TWO_BYTE) == 0u
            && str_raw_view(vm, cage, sa, ma, &da, &la, &ba) && str_raw_view(vm, cage, sb, mb, &db, &lb, &bb)
            && la <= 4096u) {
            uint32_t from = 0u; int ok_from = 1;
            if (slow_argc == 2u && slow_args[1] != ETAG_UNDEFINED) {
                double fd = u64_to_f64(slow_args[1]);
                if (fd != fd || fd <= 0.0) from = 0u;
                else if (fd >= (double)la) from = la;
                else if (fd <= 2147483647.0) from = (uint32_t)(int32_t)fd;
                else ok_from = 0;
            }
            if (ok_from) {
                int32_t found = -1;
                if (lb == 0u) {
                    found = (int32_t)from;
                } else if (from + lb <= la) {
                    uint8_t first = db[0];
                    const uint8_t *p = da + from;
                    const uint8_t *end = da + (la - lb + 1u);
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
        }
    } else if ((bid == 62u || bid == 63u) && !vm->gc_stress
        && (slow_this & PTAG_MASK) == PTAG_STRING
        && slow_argc >= 1u && slow_argc <= 2u
        && (slow_args[0] < FIRST_TAG_BITS || slow_args[0] == ETAG_UNDEFINED)
        && (slow_argc == 1u || slow_args[1] < FIRST_TAG_BITS || slow_args[1] == ETAG_UNDEFINED)) {
        /* String.prototype.slice(62) / substring(63) C fast path (1-byte & 2-byte, inline <= 64, zero-copy slice > 64) */
        const uint8_t *sc = cage + (uint32_t)slow_this;
        uint32_t smeta; memcpy(&smeta, sc, 4);
        const uint8_t *sdata; uint32_t slen, sbytes;
        if (str_raw_view(vm, cage, sc, smeta, &sdata, &slen, &sbytes)) {
            uint32_t two_b = smeta & FLAG_TWO_BYTE;
            uint32_t shift = two_b ? 1u : 0u;
            int32_t ilen = (int32_t)slen, s0 = 0, e0 = ilen, ok = 1;
            int is_sub = (bid == 63u);
            if (slow_args[0] != ETAG_UNDEFINED) {
                double d0 = u64_to_f64(slow_args[0]);
                if (d0 != d0) s0 = 0;
                else if (d0 >= -2147483648.0 && d0 <= 2147483647.0) {
                    s0 = (int32_t)d0;
                    if (is_sub) { if (s0 < 0) s0 = 0; else if (s0 > ilen) s0 = ilen; }
                    else { if (s0 < 0) { s0 += ilen; if (s0 < 0) s0 = 0; } else if (s0 > ilen) s0 = ilen; }
                } else ok = 0;
            }
            if (ok && slow_argc == 2u && slow_args[1] != ETAG_UNDEFINED) {
                double d1 = u64_to_f64(slow_args[1]);
                if (d1 != d1) e0 = 0;
                else if (d1 >= -2147483648.0 && d1 <= 2147483647.0) {
                    e0 = (int32_t)d1;
                    if (is_sub) { if (e0 < 0) e0 = 0; else if (e0 > ilen) e0 = ilen; }
                    else { if (e0 < 0) { e0 += ilen; if (e0 < 0) e0 = 0; } else if (e0 > ilen) e0 = ilen; }
                } else ok = 0;
            }
            if (ok) {
                if (is_sub && s0 > e0) { int32_t tmp = s0; s0 = e0; e0 = tmp; }
                if (s0 == 0 && e0 == ilen) { *out_res = slow_this; return 1; }
                if (e0 <= s0) {
                    if (vm->empty_str != 0u) { *out_res = PTAG_STRING | (uint64_t)vm->empty_str; return 1; }
                } else {
                    uint32_t nlen = (uint32_t)(e0 - s0);
                    if (nlen == 1u) {
                        uint16_t ch = two_b ? (uint16_t)(sdata[(size_t)s0 * 2u] | ((uint16_t)sdata[(size_t)s0 * 2u + 1u] << 8)) : (uint16_t)sdata[s0];
                        if (ch < 128u && vm->ascii_chars[ch] != 0u) {
                            *out_res = PTAG_STRING | (uint64_t)vm->ascii_chars[ch];
                            return 1;
                        }
                    }
                    uint32_t nbytes = nlen << shift;
                    if (nbytes <= 64u) {
                        uint32_t sz = (16u + nbytes + 7u) & ~7u;
                        if (__builtin_expect(vm->nursery_ptr + sz <= vm->nursery_end, 1)) {
                            uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + sz;
                            uint8_t *dst = cage + off;
                            uint64_t hdr0 = (uint64_t)(CELL_STRING_INLINE | two_b) | ((uint64_t)nlen << 32);
                            uint64_t hdr1 = (uint64_t)nbytes << 32;
                            memcpy(dst, &hdr0, 8); memcpy(dst + 8, &hdr1, 8);
                            memcpy(dst + 16, sdata + ((size_t)(uint32_t)s0 << shift), nbytes);
                            *out_res = PTAG_STRING | (uint64_t)off; return 1;
                        }
                    } else if (__builtin_expect(vm->nursery_ptr + 24u <= vm->nursery_end, 1)) {
                        uint32_t parent_off = (uint32_t)slow_this, base_off = 0u;
                        if ((smeta & 0xffu) == CELL_STRING_SLICE) {
                            memcpy(&base_off, sc + 12, 4); memcpy(&parent_off, sc + 20, 4);
                        }
                        uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + 24u;
                        uint8_t *dst = cage + off;
                        uint64_t hdr0 = (uint64_t)(CELL_STRING_SLICE | two_b) | ((uint64_t)nlen << 32);
                        uint64_t hdr1 = ((uint64_t)(base_off + ((uint32_t)s0 << shift))) << 32;
                        uint64_t hdr2 = (uint64_t)nbytes | ((uint64_t)parent_off << 32);
                        memcpy(dst, &hdr0, 8); memcpy(dst + 8, &hdr1, 8); memcpy(dst + 16, &hdr2, 8);
                        *out_res = PTAG_STRING | (uint64_t)off; return 1;
                    }
                }
            }
        }
    } else if (bid == 72u && (slow_this & PTAG_MASK) == PTAG_STRING && slow_argc <= 1u) {
        /* String.prototype.charAt(i) C fast path for 1-byte & 2-byte strings */
        const uint8_t *sc = cage + (uint32_t)slow_this;
        uint32_t smeta; memcpy(&smeta, sc, 4);
        const uint8_t *sdata; uint32_t slen, sbytes;
        if (str_raw_view(vm, cage, sc, smeta, &sdata, &slen, &sbytes)) {
            int32_t idx = 0; int ok = 1;
            if (slow_argc == 1u && slow_args[0] != ETAG_UNDEFINED) {
                if (slow_args[0] < FIRST_TAG_BITS) {
                    double d = u64_to_f64(slow_args[0]);
                    if (d != d) idx = 0;
                    else if (d >= -2147483648.0 && d <= 2147483647.0) idx = (int32_t)d;
                    else { idx = -1; }
                } else ok = 0;
            }
            if (ok) {
                if (idx < 0 || (uint32_t)idx >= slen) {
                    if (vm->empty_str != 0u) { *out_res = PTAG_STRING | (uint64_t)vm->empty_str; return 1; }
                } else {
                    uint16_t ch = (smeta & FLAG_TWO_BYTE)
                        ? (uint16_t)(sdata[(size_t)idx * 2u] | ((uint16_t)sdata[(size_t)idx * 2u + 1u] << 8))
                        : (uint16_t)sdata[idx];
                    if (ch < 128u && vm->ascii_chars[ch] != 0u) {
                        *out_res = PTAG_STRING | (uint64_t)vm->ascii_chars[ch]; return 1;
                    }
                }
            }
        }
    } else if (bid == 74u && !vm->gc_stress && (slow_this & PTAG_MASK) == PTAG_STRING
        && slow_argc == 1u && slow_args[0] < FIRST_TAG_BITS) {
        /* String.prototype.repeat(n) C fast path for 1-byte strings <= 512B */
        double nd = u64_to_f64(slow_args[0]);
        if (nd == nd && nd >= 0.0 && nd <= 512.0 && (double)(uint32_t)nd == nd) {
            uint32_t cnt = (uint32_t)nd;
            const uint8_t *sc = cage + (uint32_t)slow_this;
            uint32_t smeta; memcpy(&smeta, sc, 4);
            const uint8_t *sdata; uint32_t slen, sbytes;
            if ((smeta & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, sc, smeta, &sdata, &slen, &sbytes)) {
                uint32_t tot = cnt * slen;
                if (tot == 0u && vm->empty_str != 0u) { *out_res = PTAG_STRING | (uint64_t)vm->empty_str; return 1; }
                if (cnt == 1u) { *out_res = slow_this; return 1; }
                if (tot > 0u && tot <= 512u) {
                    uint32_t sz = (16u + tot + 7u) & ~7u;
                    if (__builtin_expect(vm->nursery_ptr + sz <= vm->nursery_end, 1)) {
                        uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + sz;
                        uint8_t *dst = cage + off;
                        uint64_t hdr0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)tot << 32);
                        uint64_t hdr1 = (uint64_t)tot << 32;
                        memcpy(dst, &hdr0, 8); memcpy(dst + 8, &hdr1, 8);
                        if (slen == 1u) memset(dst + 16, sdata[0], tot);
                        else for (uint32_t _i = 0; _i < cnt; _i++) memcpy(dst + 16 + _i * slen, sdata, slen);
                        *out_res = PTAG_STRING | (uint64_t)off; return 1;
                    }
                }
            }
        }
    } else if (bid == 3u && slow_argc >= 1u && (slow_args[0] & PTAG_MASK) == PTAG_STRING) {
        /* parseInt(str, radix) C fast path for 1-byte ASCII decimal/hex safe integers */
        int32_t rad = 0; int ok = 1;
        if (slow_argc >= 2u && slow_args[1] != ETAG_UNDEFINED) {
            if (slow_args[1] < FIRST_TAG_BITS) rad = js_to_i32(u64_to_f64(slow_args[1]));
            else ok = 0;
        }
        if (ok && (rad == 0 || rad == 10 || rad == 16)) {
            const uint8_t *sc = cage + (uint32_t)slow_args[0];
            uint32_t smeta; memcpy(&smeta, sc, 4);
            const uint8_t *sdata; uint32_t slen, sbytes;
            if ((smeta & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, sc, smeta, &sdata, &slen, &sbytes)) {
                uint32_t i = 0u;
                while (i < slen) { uint8_t c = sdata[i]; if (c == 0x20u || (c >= 0x09u && c <= 0x0Du) || c == 0xA0u) i++; else break; }
                int neg = 0;
                if (i < slen && (sdata[i] == '+' || sdata[i] == '-')) { neg = (sdata[i] == '-'); i++; }
                if (rad == 0) {
                    if (i + 1u < slen && sdata[i] == '0' && (sdata[i + 1u] == 'x' || sdata[i + 1u] == 'X')) { rad = 16; i += 2u; }
                    else rad = 10;
                } else if (rad == 16 && i + 1u < slen && sdata[i] == '0' && (sdata[i + 1u] == 'x' || sdata[i + 1u] == 'X')) {
                    i += 2u;
                }
                uint64_t acc = 0ull; uint32_t digits = 0u; int overflow = 0;
                while (i < slen) {
                    uint8_t c = sdata[i]; int d = -1;
                    if (c >= '0' && c <= '9') d = c - '0';
                    else if (rad == 16 && c >= 'a' && c <= 'f') d = 10 + (c - 'a');
                    else if (rad == 16 && c >= 'A' && c <= 'F') d = 10 + (c - 'A');
                    if (d < 0 || d >= rad) break;
                    digits++;
                    acc = acc * (uint64_t)rad + (uint64_t)d;
                    if (acc > UINT64_C(9007199254740991)) { overflow = 1; break; }
                    i++;
                }
                if (!overflow) {
                    if (digits == 0u) *out_res = CANONICAL_NAN_BITS;
                    else { double dv = (double)acc; if (neg) dv = -dv; *out_res = f64_to_u64(dv); }
                    return 1;
                }
            }
        }
    } else if (bid == 15u && !vm->gc_stress && slow_argc == 1u && slow_args[0] == ETAG_NULL
        && vm->null_proto_shape_id != 0u && vm->nursery_ptr + 32u <= vm->nursery_end) {
        /* Object.create(null) nursery bump-alloc fast path */
        uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + 32u;
        uint8_t *p = cage + off;
        uint64_t w0 = (uint64_t)(CELL_OBJECT | (4u << 16)) | ((uint64_t)vm->null_proto_shape_id << 32);
        uint64_t w1 = 0ull;
        uint64_t w2 = (uint64_t)SV_EMPTY | ((uint64_t)SV_EMPTY << 32);
        memcpy(p, &w0, 8); memcpy(p + 8, &w1, 8); memcpy(p + 16, &w2, 8); memcpy(p + 24, &w2, 8);
        *out_res = PTAG_OBJECT | (uint64_t)off;
        return 1;
    } else if ((bid == 37u || bid == 38u) && slow_argc == 1u && (slow_this & PTAG_MASK) == PTAG_OBJECT) {
        /* Array.prototype.indexOf(37) / includes(38) 1-arg C fast path for dense arrays */
        const uint8_t *arr = cage + (uint32_t)slow_this;
        uint64_t ahdr; memcpy(&ahdr, arr, 8);
        uint32_t ameta = (uint32_t)ahdr, alen = (uint32_t)(ahdr >> 32);
        uint32_t st_off, props; memcpy(&st_off, arr + 12, 4); memcpy(&props, arr + 16, 4);
        if (__builtin_expect((ameta & 0xffu) == CELL_ARRAY && props == 0u && alen <= 4096u, 1)) {
            if (alen == 0u) { *out_res = (bid == 38u) ? ETAG_FALSE : f64_to_u64(-1.0); return 1; }
            uint16_t ek = (uint16_t)(ameta >> 16);
            if (st_off != 0u && ek <= 1u) {
                const uint8_t *st = cage + st_off;
                uint32_t st_len; memcpy(&st_len, st + 8, 4);
                if (st_len >= alen) {
                    uint64_t needle = slow_args[0];
                    int is_inc = (bid == 38u);
                    if (ek == 0u) {
                        if (needle >= FIRST_TAG_BITS) { *out_res = is_inc ? ETAG_FALSE : f64_to_u64(-1.0); return 1; }
                        double nd = u64_to_f64(needle); int n_nan = (nd != nd);
                        const double *ds = (const double *)(st + 16);
                        for (uint32_t _i = 0; _i < alen; _i++) {
                            double d = ds[_i];
                            if (n_nan ? (is_inc && d != d) : (d == nd)) {
                                *out_res = is_inc ? ETAG_TRUE : f64_to_u64((double)_i); return 1;
                            }
                        }
                        *out_res = is_inc ? ETAG_FALSE : f64_to_u64(-1.0); return 1;
                    } else {
                        const uint32_t *svs = (const uint32_t *)(st + 16);
                        if ((needle & PTAG_MASK) == PTAG_STRING) {
                            uint32_t noff = (uint32_t)needle;
                            const uint8_t *ns = cage + noff;
                            uint32_t nmeta; memcpy(&nmeta, ns, 4);
                            const uint8_t *nd; uint32_t nlen, nb;
                            if ((nmeta & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, ns, nmeta, &nd, &nlen, &nb)) {
                                int fb = 0;
                                for (uint32_t _i = 0; _i < alen; _i++) {
                                    uint32_t sv = svs[_i];
                                    if (sv == SV_EMPTY) { fb = 1; break; }
                                    if ((sv & STAG_MASK) == STAG_STRING) {
                                        int eq = str_key_eq_1b(vm, cage, sv, noff, nd, nlen, &fb);
                                        if (fb) break;
                                        if (eq) { *out_res = is_inc ? ETAG_TRUE : f64_to_u64((double)_i); return 1; }
                                    }
                                }
                                if (!fb) { *out_res = is_inc ? ETAG_FALSE : f64_to_u64(-1.0); return 1; }
                            }
                        } else if (needle < FIRST_TAG_BITS) {
                            double nd = u64_to_f64(needle); int n_nan = (nd != nd), fb = 0;
                            for (uint32_t _i = 0; _i < alen; _i++) {
                                uint32_t sv = svs[_i];
                                if (sv == SV_EMPTY) { fb = 1; break; }
                                uint64_t ev = unpack_sv(cage, sv);
                                if (ev < FIRST_TAG_BITS) {
                                    double ed = u64_to_f64(ev);
                                    if (n_nan ? (is_inc && ed != ed) : (ed == nd)) {
                                        *out_res = is_inc ? ETAG_TRUE : f64_to_u64((double)_i); return 1;
                                    }
                                }
                            }
                            if (!fb) { *out_res = is_inc ? ETAG_FALSE : f64_to_u64(-1.0); return 1; }
                        } else if ((needle & PTAG_MASK) != PTAG_BIGINT) {
                            int fb = 0;
                            for (uint32_t _i = 0; _i < alen; _i++) {
                                uint32_t sv = svs[_i];
                                if (sv == SV_EMPTY) { fb = 1; break; }
                                if (unpack_sv(cage, sv) == needle) {
                                    *out_res = is_inc ? ETAG_TRUE : f64_to_u64((double)_i); return 1;
                                }
                            }
                            if (!fb) { *out_res = is_inc ? ETAG_FALSE : f64_to_u64(-1.0); return 1; }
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
                    } else if (alen == 0u && !vm->gc_stress) {
                        uint32_t svs[16]; int all_ok = 1;
                        for (uint32_t _i = 0; _i < slow_argc; _i++) {
                            if (!pack_sv_noalloc(slow_args[_i], &svs[_i])) { all_ok = 0; break; }
                        }
                        uint32_t ncap = slow_argc < 4u ? 4u : slow_argc;
                        uint32_t sz = (16u + ncap * 4u + 7u) & ~7u;
                        if (all_ok && vm->nursery_ptr + sz <= vm->nursery_end) {
                            uint32_t noff = vm->nursery_ptr; vm->nursery_ptr = noff + sz;
                            uint8_t *nst = cage + noff;
                            uint64_t nh0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)ncap << 32);
                            uint64_t nh1 = (uint64_t)slow_argc;
                            memcpy(nst, &nh0, 8); memcpy(nst + 8, &nh1, 8);
                            memcpy(nst + 16, svs, (size_t)slow_argc * 4u);
                            uint32_t emp = SV_EMPTY;
                            for (uint32_t _i = slow_argc; _i < ncap; _i++) {
                                memcpy(nst + 16 + (size_t)_i * 4u, &emp, 4);
                            }
                            uint32_t nmeta = (ameta & 0xffffu) | (1u << 16);
                            memcpy(arr, &nmeta, 4); memcpy(arr + 4, &slow_argc, 4); memcpy(arr + 12, &noff, 4);
                            check_write_barrier(vm, cage, (uint32_t)slow_this, noff);
                            *out_res = f64_to_u64((double)slow_argc);
                            return 1;
                        }
                    }
                }
            } else if (!vm->gc_stress && ek == 1u && cap <= 32u) {
                uint32_t svs[16]; int all_ok = 1;
                for (uint32_t _i = 0; _i < slow_argc; _i++) {
                    if (!pack_sv_noalloc(slow_args[_i], &svs[_i])) { all_ok = 0; break; }
                }
                uint32_t ncap = cap * 2u; if (ncap < alen + slow_argc) ncap = alen + slow_argc;
                if (ncap < 4u) ncap = 4u;
                uint32_t sz = (16u + ncap * 4u + 7u) & ~7u;
                if (all_ok && ncap <= 64u && vm->nursery_ptr + sz <= vm->nursery_end) {
                    uint32_t noff = vm->nursery_ptr; vm->nursery_ptr = noff + sz;
                    uint8_t *nst = cage + noff;
                    uint32_t nl = alen + slow_argc;
                    uint64_t nh0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)ncap << 32);
                    uint64_t nh1 = (uint64_t)nl;
                    memcpy(nst, &nh0, 8); memcpy(nst + 8, &nh1, 8);
                    if (alen > 0u) memcpy(nst + 16, st + 16, (size_t)alen * 4u);
                    memcpy(nst + 16 + (size_t)alen * 4u, svs, (size_t)slow_argc * 4u);
                    uint32_t emp = SV_EMPTY;
                    for (uint32_t _i = nl; _i < ncap; _i++) {
                        memcpy(nst + 16 + (size_t)_i * 4u, &emp, 4);
                    }
                    memcpy(arr + 4, &nl, 4); memcpy(arr + 12, &noff, 4);
                    check_write_barrier(vm, cage, (uint32_t)slow_this, noff);
                    *out_res = f64_to_u64((double)nl);
                    return 1;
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
                    uint32_t emp = SV_EMPTY;
                    memcpy(st + 16 + (size_t)nl * 4u, &emp, 4);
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
        uint32_t smeta; memcpy(&smeta, sc, 4);
        const uint8_t *sdata; uint32_t slen, sbytes;
        if ((smeta & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, sc, smeta, &sdata, &slen, &sbytes) && slen <= 4096u) {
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
    } else if (((bid >= 424u && bid <= 431u) || (bid >= 434u && bid <= 441u))
        && vm->dataview_shape_id != 0u && (slow_this & PTAG_MASK) == PTAG_OBJECT) {
        /* DataView.prototype.{get,set}{Int8,Uint8,Int16,Uint16,Int32,Uint32,Float32,Float64} C fast path */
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
                    uint32_t ab_h; memcpy(&ab_h, ab + 16, 4);
                    uint8_t *ab_dp; uint32_t ab_ept_len;
                    uint32_t voff = (uint32_t)u64_to_f64(voff_v), vlen = (uint32_t)u64_to_f64(vlen_v);
                    uint32_t ab_len = (uint32_t)(abhdr >> 32), ugoff = (uint32_t)goff;
                    int is_get = (bid <= 431u);
                    uint32_t k = is_get ? (bid - 424u) : (bid - 434u);
                    uint32_t width = (k <= 1u) ? 1u : (k <= 3u) ? 2u : (k <= 6u) ? 4u : 8u;
                    if (__builtin_expect(((uint32_t)abhdr & 0xffu) == CELL_ARRAY_BUFFER
                        && ept_resolve(vm, ab_h, EPT_KIND_BUFFER, &ab_dp, &ab_ept_len)
                        && (uint64_t)voff + (uint64_t)vlen <= (uint64_t)ab_len
                        && (uint64_t)ugoff + (uint64_t)width <= (uint64_t)vlen
                        && (uint64_t)voff + (uint64_t)ugoff + (uint64_t)width <= (uint64_t)ab_ept_len, 1)) {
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
                                } else if (k <= 6u) {
                                    uint32_t raw; memcpy(&raw, cell_p, 4);
                                    if (!le) raw = __builtin_bswap32(raw);
                                    if (k == 4u) dv = (double)(int32_t)raw;
                                    else if (k == 5u) dv = (double)raw;
                                    else { float fv; memcpy(&fv, &raw, 4); dv = (double)fv; }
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
                                } else if (k <= 6u) {
                                    uint32_t raw;
                                    if (k == 6u) { float fv = (float)sv_d; memcpy(&raw, &fv, 4); }
                                    else raw = (uint32_t)js_to_i32(sv_d);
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
    } else if ((bid == 172u || bid == 171u)
        && (vm->fuel_remaining_u64 == UINT64_MAX || (budget_io != NULL && *budget_io > 1u))
        && (slow_this & PTAG_MASK) == PTAG_OBJECT
        && slow_argc >= 1u && (slow_args[0] & PTAG_MASK) == PTAG_STRING) {
        /* RegExp.prototype.test(172) / exec(171) C fast paths (kinds 1..6, /g /y /u, bounded-fuel exact parity) */
        uint8_t *re = cage + (uint32_t)slow_this;
        uint64_t rhdr; memcpy(&rhdr, re, 8);
        uint32_t rproto, rflags, rli, rprops;
        memcpy(&rproto, re + 8, 4); memcpy(&rflags, re + 16, 4);
        memcpy(&rli, re + 20, 4); memcpy(&rprops, re + 24, 4);
        uint32_t cid = (uint32_t)(rhdr >> 32);
        uint32_t is_g = (rflags & 1u) != 0u, is_y = (rflags & 32u) != 0u;
        uint32_t stateful = is_g | is_y;
        if (__builtin_expect(((uint32_t)rhdr & 0xffu) == CELL_REGEXP
            && rproto == vm->regexp_proto && rprops == 0u
            && (rli & 7u) == STAG_SMI
            && !(is_g && is_y)
            && (!stateful || ((uint32_t)rhdr & FLAG_FROZEN) == 0u)
            && cid < vm->num_regexp_fast, 1)) {
            const RegExpFastEntry *fe = &vm->regexp_fast[cid];
            if (fe->kind != 0u) {
                const uint8_t *sc = cage + (uint32_t)slow_args[0];
                uint32_t smeta; memcpy(&smeta, sc, 4);
                const uint8_t *sdata; uint32_t slen, sbytes;
                if ((smeta & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, sc, smeta, &sdata, &slen, &sbytes)
                    && (slen <= 4096u || (stateful && (fe->kind == 1u || fe->kind == 3u || fe->kind == 6u || fe->kind == 7u)))) {
                    int32_t li_s = stateful ? ((int32_t)rli >> 3) : 0;
                    uint32_t sp = (li_s > 0) ? (uint32_t)li_s : 0u;
                    uint32_t scan_lim = (slen <= 4096u) ? slen : ((sp + 256u < slen) ? (sp + 256u) : slen);
                    int partial_win = (scan_lim < slen);
                    int matched_fast = 0, bailed = 0, found = 0;
                    uint32_t match_end = 0u;
                    uint64_t fast_res = ETAG_FALSE;
                    if (fe->kind == 1u || fe->kind == 6u) {
                        uint64_t m0 = fe->mask_lo, m1 = fe->mask_hi;
                        uint32_t bail = fe->aux, ms = 0u;
                        if (sp < scan_lim) {
                            if (is_y) {
                                uint8_t ch = sdata[sp];
                                if (ch >= 128u) { if (bail) bailed = 1; }
                                else if ((((ch < 64u) ? m0 : m1) >> (ch & 63u)) & 1ull) { found = 1; ms = sp; }
                            } else {
                                for (uint32_t _i = sp; _i < scan_lim; _i++) {
                                    uint8_t ch = sdata[_i];
                                    if (ch < 128u) {
                                        if ((((ch < 64u) ? m0 : m1) >> (ch & 63u)) & 1ull) { found = 1; ms = _i; break; }
                                    } else if (bail) { bailed = 1; break; }
                                }
                            }
                            if (found) {
                                match_end = ms + 1u;
                                if (fe->kind == 6u && stateful) {
                                    while (match_end < scan_lim) {
                                        uint8_t ch = sdata[match_end];
                                        if (ch >= 128u) { if (bail) { bailed = 1; found = 0; } break; }
                                        if (((((ch < 64u) ? m0 : m1) >> (ch & 63u)) & 1ull) == 0ull) break;
                                        match_end++;
                                    }
                                    if (partial_win && match_end == scan_lim) bailed = 1;
                                }
                            } else if (partial_win && !is_y) { bailed = 1; }
                        }
                    } else if (fe->kind == 7u) {
                        uint64_t m0 = fe->mask_lo, m1 = fe->mask_hi;
                        uint8_t c1 = (uint8_t)(fe->aux & 0xffu), c2 = (uint8_t)((fe->aux >> 8) & 0xffu);
                        uint32_t bail = (fe->aux >> 16) & 1u;
                        if (sp < scan_lim) {
                            if (is_y) {
                                uint8_t ch = sdata[sp];
                                if (ch >= 128u) { if (bail) bailed = 1; }
                                else if (((((ch < 64u) ? m0 : m1) >> (ch & 63u)) & 1ull)
                                    || (ch == c1 && sp + 1u < slen && sdata[sp + 1u] == c2)) { found = 1; match_end = sp + 1u; }
                            } else {
                                for (uint32_t _i = sp; _i < scan_lim; _i++) {
                                    uint8_t ch = sdata[_i];
                                    if (ch < 128u) {
                                        if (((((ch < 64u) ? m0 : m1) >> (ch & 63u)) & 1ull)
                                            || (ch == c1 && _i + 1u < slen && sdata[_i + 1u] == c2)) { found = 1; match_end = _i + 1u; break; }
                                    } else if (bail) { bailed = 1; break; }
                                }
                            }
                            if (!found && partial_win && !is_y) bailed = 1;
                        }
                    } else if (fe->kind == 3u) {
                        if (sp < scan_lim) {
                            if (is_y) { if (sdata[sp] == (uint8_t)fe->aux) { found = 1; match_end = sp + 1u; } }
                            else {
                                const uint8_t *p = (const uint8_t *)memchr(sdata + sp, (int)fe->aux, (size_t)(scan_lim - sp));
                                if (p) { found = 1; match_end = (uint32_t)(p - sdata) + 1u; }
                                else if (partial_win) bailed = 1;
                            }
                        }
                    } else if (fe->kind == 4u) {
                        uint8_t lit[16]; memcpy(lit, &fe->mask_lo, 8); memcpy(lit + 8, &fe->mask_hi, 8);
                        uint32_t n = fe->aux;
                        if (n >= 2u && n <= 16u) {
                            if (sp + n <= slen) {
                                if (is_y) { if (memcmp(sdata + sp, lit, n) == 0) { found = 1; match_end = sp + n; } }
                                else {
                                    uint32_t pos = sp, lim = slen - n;
                                    while (pos <= lim) {
                                        const uint8_t *p = (const uint8_t *)memchr(sdata + pos, (int)lit[0], (size_t)(lim - pos + 1u));
                                        if (!p) break;
                                        uint32_t idx = (uint32_t)(p - sdata);
                                        if (memcmp(p + 1, lit + 1, (size_t)(n - 1u)) == 0) { found = 1; match_end = idx + n; break; }
                                        pos = idx + 1u;
                                    }
                                }
                            }
                        } else { bailed = 1; }
                    } else if (fe->kind == 2u && !stateful) {
                        if (slen == 0u) { found = 0; }
                        else if (sdata[0] < 128u && ((((sdata[0] < 64u) ? fe->mask_lo : fe->mask_hi) >> (sdata[0] & 63u)) & 1ull) == 0ull) { found = 0; }
                        else { bailed = 1; }
                    } else if (fe->kind == 5u && !stateful) {
                        uint32_t bail = fe->aux & 1u, allow_empty = (fe->aux >> 1) & 1u;
                        if (slen == 0u) { found = (int)allow_empty; match_end = 0u; }
                        else {
                            uint64_t m0 = fe->mask_lo, m1 = fe->mask_hi;
                            int all_ok = 1;
                            for (uint32_t _i = 0; _i < slen; _i++) {
                                uint8_t ch = sdata[_i];
                                if (ch >= 128u) { if (bail) { bailed = 1; break; } all_ok = 0; break; }
                                if (((((ch < 64u) ? m0 : m1) >> (ch & 63u)) & 1ull) == 0ull) { all_ok = 0; break; }
                            }
                            if (!bailed) { found = all_ok; match_end = slen; }
                        }
                    } else {
                        bailed = 1;
                    }
                    if (!bailed) {
                        if (!found) {
                            if (stateful) { uint32_t z = STAG_SMI; memcpy(re + 20, &z, 4); }
                            fast_res = (bid == 172u) ? ETAG_FALSE : ETAG_NULL;
                            matched_fast = 1;
                        } else if (bid == 172u) {
                            if (stateful) {
                                if (match_end <= 0x0fffffffu) {
                                    uint32_t nli = (match_end << 3) | STAG_SMI;
                                    memcpy(re + 20, &nli, 4);
                                    fast_res = ETAG_TRUE;
                                    matched_fast = 1;
                                }
                            } else {
                                fast_res = ETAG_TRUE;
                                matched_fast = 1;
                            }
                        }
                    }
                    if (matched_fast) {
                        if (vm->fuel_remaining_u64 == UINT64_MAX) vm->fuel_spent += 1u;
                        else *budget_io -= 1u;
                        *out_res = fast_res;
                        return 1;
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
                uint64_t ohdr; memcpy(&ohdr, o, 8);
                uint8_t k = (uint8_t)ohdr;
                if (k == CELL_OBJECT) {
                    uint32_t sh = (uint32_t)(ohdr >> 32), proto;
                    memcpy(&proto, o + 12, 4);
                    if (sh != 0u && (proto == vm->object_proto || proto == 0u) && vm->obj_to_str[7] != 0u) {
                        const ShapeAssignEntry *ae = &vm->shape_assign_cache[(sh * 2654435761u) & 255u];
                        if (ae->shape_id == sh && (ae->flags & 2u) != 0u) {
                            *out_res = PTAG_STRING | (uint64_t)vm->obj_to_str[7];
                            return 1;
                        }
                    }
                } else if (k == CELL_ARRAY) {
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
    } else if (bid == 11u && slow_argc >= 1u) {
        if (ibex_try_shape_keys_alloc(vm, cage, slow_args[0], out_res)) return 1;
    } else if (bid == 14u && slow_argc >= 2u && slow_argc <= 4u) {
        if (ibex_try_object_assign_fast(vm, cage, slow_args, slow_argc, out_res)) return 1;
    } else if (bid == 35u && (slow_this & PTAG_MASK) == PTAG_OBJECT && !vm->gc_stress
        && vm->array_species_clean_epoch == vm->proto_epoch) {
        /* Array.prototype.slice dense C fast path (<= 256 elems, 0 extra fuel, LLP 0021.001) */
        const uint8_t *ar = cage + (uint32_t)slow_this;
        uint64_t ah0, ah1; uint32_t aprops;
        memcpy(&ah0, ar, 8); memcpy(&ah1, ar + 8, 8); memcpy(&aprops, ar + 16, 4);
        uint32_t ameta = (uint32_t)ah0, alen = (uint32_t)(ah0 >> 32);
        uint32_t aproto = (uint32_t)ah1, st_off = (uint32_t)(ah1 >> 32);
        uint16_t ek = (uint16_t)(ameta >> 16);
        if ((ameta & 0xffu) == CELL_ARRAY && aproto == vm->array_proto && aprops == 0u && ek <= 1u) {
            int ok = 1;
            uint32_t s_idx = 0u, e_idx = alen;
            if (slow_argc >= 1u && slow_args[0] != ETAG_UNDEFINED) {
                if (slow_args[0] < FIRST_TAG_BITS) s_idx = clamp_slice_idx(u64_to_f64(slow_args[0]), alen);
                else ok = 0;
            }
            if (ok && slow_argc >= 2u && slow_args[1] != ETAG_UNDEFINED) {
                if (slow_args[1] < FIRST_TAG_BITS) e_idx = clamp_slice_idx(u64_to_f64(slow_args[1]), alen);
                else ok = 0;
            }
            uint32_t count = (e_idx > s_idx) ? (e_idx - s_idx) : 0u;
            if (ok && count <= 256u) {
                if (count == 0u) {
                    uint32_t st_sz = 32u;
                    if (vm->nursery_ptr + st_sz + 24u <= vm->nursery_end) {
                        uint32_t nst = vm->nursery_ptr, nar = nst + st_sz;
                        vm->nursery_ptr = nar + 24u;
                        uint8_t *sp = cage + nst;
                        uint64_t h0 = (uint64_t)CELL_SV_ARRAY | (4ull << 32), h1 = 0ull;
                        uint64_t emp2 = (uint64_t)SV_EMPTY | ((uint64_t)SV_EMPTY << 32);
                        memcpy(sp, &h0, 8); memcpy(sp + 8, &h1, 8); memcpy(sp + 16, &emp2, 8); memcpy(sp + 24, &emp2, 8);
                        uint8_t *ap = cage + nar;
                        uint64_t nh0 = (uint64_t)(CELL_ARRAY | (1u << 16));
                        uint64_t nh1 = (uint64_t)vm->array_proto | ((uint64_t)nst << 32);
                        uint64_t nh2 = ((uint64_t)vm->empty_shape_id) << 32;
                        memcpy(ap, &nh0, 8); memcpy(ap + 8, &nh1, 8); memcpy(ap + 16, &nh2, 8);
                        *out_res = PTAG_OBJECT | (uint64_t)nar;
                        return 1;
                    }
                } else if (st_off != 0u) {
                    const uint8_t *st = cage + st_off;
                    uint32_t st_len; memcpy(&st_len, st + 8, 4);
                    if (e_idx <= st_len) {
                        uint32_t cap = count < 4u ? 4u : count;
                        if (ek == 0u) {
                            uint32_t da_sz = (16u + cap * 8u + 7u) & ~7u;
                            if (vm->nursery_ptr + da_sz + 24u <= vm->nursery_end) {
                                uint32_t nst = vm->nursery_ptr, nar = nst + da_sz;
                                vm->nursery_ptr = nar + 24u;
                                uint8_t *dp = cage + nst;
                                uint64_t h0 = (uint64_t)CELL_DOUBLE_ARRAY | ((uint64_t)cap << 32);
                                uint64_t h1 = (uint64_t)count;
                                memcpy(dp, &h0, 8); memcpy(dp + 8, &h1, 8);
                                memcpy(dp + 16, st + 16 + (size_t)s_idx * 8u, (size_t)count * 8u);
                                uint8_t *ap = cage + nar;
                                uint64_t nh0 = (uint64_t)CELL_ARRAY | ((uint64_t)count << 32);
                                uint64_t nh1 = (uint64_t)vm->array_proto | ((uint64_t)nst << 32);
                                uint64_t nh2 = ((uint64_t)vm->empty_shape_id) << 32;
                                memcpy(ap, &nh0, 8); memcpy(ap + 8, &nh1, 8); memcpy(ap + 16, &nh2, 8);
                                *out_res = PTAG_OBJECT | (uint64_t)nar;
                                return 1;
                            }
                        } else {
                            int no_holes = 1;
                            const uint32_t *src_sv = (const uint32_t *)(st + 16) + s_idx;
                            for (uint32_t _i = 0; _i < count; _i++) {
                                if (src_sv[_i] == SV_EMPTY) { no_holes = 0; break; }
                            }
                            uint32_t sv_sz = (16u + cap * 4u + 7u) & ~7u;
                            if (no_holes && vm->nursery_ptr + sv_sz + 24u <= vm->nursery_end) {
                                uint32_t nst = vm->nursery_ptr, nar = nst + sv_sz;
                                vm->nursery_ptr = nar + 24u;
                                uint8_t *sp = cage + nst;
                                uint64_t h0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)cap << 32);
                                uint64_t h1 = (uint64_t)count;
                                memcpy(sp, &h0, 8); memcpy(sp + 8, &h1, 8);
                                memcpy(sp + 16, src_sv, (size_t)count * 4u);
                                for (uint32_t _i = count; _i < cap; _i++) {
                                    uint32_t emp = SV_EMPTY;
                                    memcpy(sp + 16 + (size_t)_i * 4u, &emp, 4);
                                }
                                uint8_t *ap = cage + nar;
                                uint64_t nh0 = (uint64_t)(CELL_ARRAY | (1u << 16)) | ((uint64_t)count << 32);
                                uint64_t nh1 = (uint64_t)vm->array_proto | ((uint64_t)nst << 32);
                                uint64_t nh2 = ((uint64_t)vm->empty_shape_id) << 32;
                                memcpy(ap, &nh0, 8); memcpy(ap + 8, &nh1, 8); memcpy(ap + 16, &nh2, 8);
                                *out_res = PTAG_OBJECT | (uint64_t)nar;
                                return 1;
                            }
                        }
                    }
                }
            }
        }
    } else if (bid == 36u && (slow_this & PTAG_MASK) == PTAG_OBJECT && !vm->gc_stress) {
        /* Array.prototype.join 1-byte string C fast path (len <= 256, total <= 2048, 0 extra fuel, LLP 0021.001) */
        const uint8_t *ar = cage + (uint32_t)slow_this;
        uint64_t ah0; uint32_t st_off, aprops;
        memcpy(&ah0, ar, 8); memcpy(&st_off, ar + 12, 4); memcpy(&aprops, ar + 16, 4);
        uint32_t ameta = (uint32_t)ah0, alen = (uint32_t)(ah0 >> 32);
        uint16_t ek = (uint16_t)(ameta >> 16);
        if ((ameta & 0xffu) == CELL_ARRAY && aprops == 0u && alen <= 256u) {
            static const uint8_t k_comma[1] = { ',' };
            const uint8_t *sep_d = k_comma;
            uint32_t sep_len = 1u;
            int sep_ok = 1;
            if (slow_argc >= 1u && slow_args[0] != ETAG_UNDEFINED) {
                if ((slow_args[0] & PTAG_MASK) == PTAG_STRING) {
                    const uint8_t *ssc = cage + (uint32_t)slow_args[0];
                    uint32_t sm; memcpy(&sm, ssc, 4);
                    uint32_t sb;
                    if ((sm & FLAG_TWO_BYTE) != 0u || !str_raw_view(vm, cage, ssc, sm, &sep_d, &sep_len, &sb) || sep_len >= 1024u) {
                        sep_ok = 0;
                    }
                } else {
                    sep_ok = 0;
                }
            }
            if (sep_ok) {
                if (alen == 0u) {
                    if (vm->empty_str != 0u) {
                        *out_res = PTAG_STRING | (uint64_t)vm->empty_str;
                        return 1;
                    }
                } else if (ek == 1u && st_off != 0u) {
                    const uint8_t *st = cage + st_off;
                    uint32_t st_len; memcpy(&st_len, st + 8, 4);
                    if (alen <= st_len) {
                        const uint8_t *ptrs[256];
                        uint32_t lens[256];
                        uint32_t total = (alen - 1u) * sep_len;
                        int ok = (total <= 2048u);
                        const uint32_t *svs = (const uint32_t *)(st + 16);
                        for (uint32_t _i = 0; ok && _i < alen; _i++) {
                            uint32_t sv = svs[_i];
                            uint32_t shere = (_i > 0u) ? sep_len : 0u;
                            if (sv == SV_UNDEFINED || sv == SV_NULL) {
                                ptrs[_i] = NULL; lens[_i] = 0u;
                            } else if ((sv & STAG_MASK) == STAG_STRING) {
                                const uint8_t *esc = cage + (sv & ~7u);
                                uint32_t em; memcpy(&em, esc, 4);
                                const uint8_t *ed; uint32_t el, eb;
                                if ((em & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, esc, em, &ed, &el, &eb)
                                    && shere + el < 1024u && total + el <= 2048u) {
                                    ptrs[_i] = ed; lens[_i] = el; total += el;
                                } else { ok = 0; }
                            } else { ok = 0; }
                        }
                        if (ok) {
                            if (total == 0u) {
                                if (vm->empty_str != 0u) { *out_res = PTAG_STRING | (uint64_t)vm->empty_str; return 1; }
                            } else {
                                uint32_t sz = (16u + total + 7u) & ~7u;
                                if (vm->nursery_ptr + sz <= vm->nursery_end) {
                                    uint32_t off = vm->nursery_ptr;
                                    vm->nursery_ptr = off + sz;
                                    uint8_t *dst = cage + off;
                                    uint64_t h0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)total << 32);
                                    uint64_t h1 = ((uint64_t)total) << 32;
                                    memcpy(dst, &h0, 8); memcpy(dst + 8, &h1, 8);
                                    uint8_t *w = dst + 16;
                                    for (uint32_t _i = 0; _i < alen; _i++) {
                                        if (_i > 0u && sep_len > 0u) { memcpy(w, sep_d, sep_len); w += sep_len; }
                                        if (lens[_i] > 0u) { memcpy(w, ptrs[_i], lens[_i]); w += lens[_i]; }
                                    }
                                    *out_res = PTAG_STRING | (uint64_t)off;
                                    return 1;
                                }
                            }
                        }
                    }
                }
            }
        }
    } else if (bid == 250u && slow_argc >= 2u && (slow_args[0] & PTAG_MASK) == PTAG_OBJECT) {
        /* Reflect.get(target, key[, receiver]) zero-FFI C fast path (LLP 0021.001).
         * For CELL_OBJECT, by_val_get/sym_val_get only cache non-accessor data & non-proxy absent
         * properties, where ES2024 OrdinaryGet never observes receiver. */
        const uint8_t *o = cage + (uint32_t)slow_args[0];
        uint64_t ohdr; memcpy(&ohdr, o, 8);
        uint32_t meta = (uint32_t)ohdr, ck = meta & 0xffu, extra = (uint32_t)(ohdr >> 32);
        uint64_t kv = slow_args[1];
        if (ck == CELL_OBJECT) {
            if ((kv & PTAG_MASK) == PTAG_STRING) {
                if (ibex_rt_by_val_get(vm, cage, o, meta, extra, (uint32_t)kv, out_res)) return 1;
            } else if ((kv & ETAG_MASK) == ETAG_SYMBOL) {
                if (ibex_rt_sym_val_get(vm, cage, o, meta, extra, (uint32_t)kv, out_res)) return 1;
            } else if (kv < UINT64_C(0x41e0000000000000)) {
                double kd = u64_to_f64(kv);
                int32_t si = (int32_t)kd;
                if ((double)si == kd) {
                    if (ibex_rt_sym_val_get(vm, cage, o, meta, extra, ((uint32_t)si) | 0x80000000u, out_res)) return 1;
                }
            }
        } else if (ck == CELL_ARRAY && (slow_argc == 2u || slow_args[2] == slow_args[0])) {
            if (kv < UINT64_C(0x41e0000000000000)) {
                double kd = u64_to_f64(kv);
                int32_t si = (int32_t)kd;
                if ((double)si == kd && (uint32_t)si < extra) {
                    uint32_t idx = (uint32_t)si, st_off; memcpy(&st_off, o + 12, 4);
                    if (st_off != 0u) {
                        const uint8_t *st = cage + st_off; uint32_t st_len; memcpy(&st_len, st + 8, 4);
                        if (idx < st_len) {
                            uint16_t ek = (uint16_t)(meta >> 16);
                            if (ek == 0u) { double dv; memcpy(&dv, st + 16 + (size_t)idx * 8u, 8); *out_res = f64_to_u64(dv); return 1; }
                            if (ek <= 2u) { uint32_t sv; memcpy(&sv, st + 16 + (size_t)idx * 4u, 4); if (sv != SV_EMPTY) { *out_res = unpack_sv(cage, sv); return 1; } }
                        }
                    }
                }
            } else if ((kv & ETAG_MASK) == ETAG_SYMBOL && (uint32_t)kv == vm->sym_iterator_id
                       && vm->fast_array_valid_epoch == vm->proto_epoch && vm->array_values_fn != 0u) {
                uint32_t aproto, aprops; memcpy(&aproto, o + 8, 4); memcpy(&aprops, o + 16, 4);
                if (aprops == 0u && aproto == vm->array_proto) { *out_res = PTAG_OBJECT | (uint64_t)vm->array_values_fn; return 1; }
            }
        }
    } else if ((bid == 20u && slow_argc >= 1u) || (bid == 19u && slow_argc >= 2u)) {
        /* Object.prototype.hasOwnProperty / Object.hasOwn fast hit via 2-way by_val_get cache */
        uint64_t ov = (bid == 20u) ? slow_this : slow_args[0];
        uint64_t kv = (bid == 20u) ? slow_args[0] : slow_args[1];
        if ((ov & PTAG_MASK) == PTAG_OBJECT && (kv & PTAG_MASK) == PTAG_STRING) {
            const uint8_t *o = cage + (uint32_t)ov;
            uint64_t ohdr; memcpy(&ohdr, o, 8);
            if (((uint32_t)ohdr & 0xffu) == CELL_OBJECT) {
                uint32_t sh = (uint32_t)(ohdr >> 32), kp = (uint32_t)kv;
                if (ibex_rt_by_val_has_own(vm, cage, sh, kp, out_res)) return 1;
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
