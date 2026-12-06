/*
 * Out-of-line zero-GC-safepoint C fast paths for hot native builtins and private brands.
 * Compiled alongside dispatch.c and linked by both the interpreter and ibex-aot.
 */

#include "dispatch_abi.h"
#include "dispatch_fast_inline.h"

/* @ref LLP 0007.009#2-register-abi-cap_fast_str_ret_1--hoisted-indexofincludes-cratesibex-vm — shared 1-arg 1-byte String.prototype.indexOf/includes fast path */
static inline int ibex_try_str_indexof_1_inline(
    const uint8_t *cage, uint32_t bid, uint64_t tv, uint64_t a0, uint64_t *out_res
) {
    if ((tv & PTAG_MASK) != PTAG_STRING || (a0 & PTAG_MASK) != PTAG_STRING) return 0;
    const uint8_t *sa = cage + (uint32_t)tv, *sb = cage + (uint32_t)a0;
    uint32_t ma, mb; memcpy(&ma, sa, 4); memcpy(&mb, sb, 4);
    if (__builtin_expect((ma & 0x04ffu) != CELL_STRING_INLINE || (mb & 0x04ffu) != CELL_STRING_INLINE, 0)) return 0;
    uint32_t la, lb; memcpy(&la, sa + 12, 4); memcpy(&lb, sb + 12, 4);
    if (__builtin_expect(la > 512u, 0)) return 0;
    int32_t found = -1;
    if (lb == 0u) {
        found = 0;
    } else if (lb <= la) {
        const uint8_t *da = sa + 16, *db = sb + 16;
        uint8_t first = db[0];
        const uint8_t *p = da, *end = da + (la - lb + 1u);
        while (p < end) {
            const uint8_t *hit = (const uint8_t *)memchr(p, first, (size_t)(end - p));
            if (!hit) break;
            if (lb == 1u || memcmp(hit + 1, db + 1, lb - 1u) == 0) { found = (int32_t)(hit - da); break; }
            p = hit + 1;
        }
    }
    *out_res = (bid == 65u) ? (ETAG_BOOL | (uint64_t)(found >= 0)) : f64_to_u64((double)found);
    return 1;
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
    if ((bid == 64u || bid == 65u) && slow_argc == 1u) {
        if (ibex_try_str_indexof_1_inline(cage, bid, slow_this, slow_args[0], out_res)) return 1;
    }
    if (bid == 131u && (slow_this & PTAG_MASK) == PTAG_OBJECT) {
        /* Function.prototype.call fast forward for zero-safepoint native builtins */
        const uint8_t *fn_c = cage + (uint32_t)slow_this;
        uint64_t fhdr; memcpy(&fhdr, fn_c, 8);
        if (((uint32_t)fhdr & 0xffu) == CELL_NATIVE_FN) {
            uint32_t nbid = (uint32_t)(fhdr >> 32);
            if (nbid != 131u && nbid != 132u && nbid != 459u && nbid != 7u) {
                uint64_t new_this = (slow_argc >= 1u) ? slow_args[0] : ETAG_UNDEFINED;
                const uint64_t *new_args = (slow_argc > 1u) ? (slow_args + 1) : NULL;
                uint32_t new_argc = (slow_argc > 1u) ? (slow_argc - 1u) : 0u;
                return ibex_try_call_native_fast(vm, cage, nbid, new_this, new_args, new_argc, out_res);
            }
        }
    }
    if ((bid >= 424u && bid <= 431u) || (bid >= 434u && bid <= 441u)) {
        return ibex_try_call_dataview_fast(vm, cage, bid, slow_this, slow_args, slow_argc, out_res);
    }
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
    } else if (bid == 33u && slow_argc >= 1u && slow_argc <= 16u && (slow_this & PTAG_MASK) == PTAG_OBJECT
        && __builtin_expect(vm->array_push_clean_epoch == vm->proto_epoch, 1)) {
        /* Array.prototype.push(x1..x16) inline C fast path */
        uint8_t *arr = cage + (uint32_t)slow_this;
        uint64_t ahdr; memcpy(&ahdr, arr, 8);
        uint32_t ameta = (uint32_t)ahdr;
        uint32_t alen = (uint32_t)(ahdr >> 32);
        uint32_t aproto, st_off, props;
        memcpy(&aproto, arr + 8, 4);
        memcpy(&st_off, arr + 12, 4);
        memcpy(&props, arr + 16, 4);
        if (__builtin_expect((ameta & 0xffu) == CELL_ARRAY && (ameta & FLAG_FROZEN) == 0u
            && aproto == vm->array_proto && props == 0u && st_off != 0u, 1)) {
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
            && (rflags & (1u | 32u)) == 0u
            && cid < vm->num_regexp_fast, 1)) {
            const RegExpFastEntry *fe = &vm->regexp_fast[cid];
            if (fe->kind != 0u) {
                const uint8_t *sc = cage + (uint32_t)slow_args[0];
                uint32_t smeta; memcpy(&smeta, sc, 4);
                const uint8_t *sdata; uint32_t slen, sbytes;
                if ((smeta & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, sc, smeta, &sdata, &slen, &sbytes) && slen <= 4096u) {
                    if (fe->kind == 1u || fe->kind == 6u) {
                        uint64_t m0 = fe->mask_lo, m1 = fe->mask_hi;
                        uint32_t bail = fe->aux;
                        int bailed = 0, hit = 0;
                        for (uint32_t _i = 0; _i < slen; _i++) {
                            uint8_t ch = sdata[_i];
                            if (ch < 128u) {
                                uint64_t m = (ch < 64u) ? m0 : m1;
                                if ((m >> (ch & 63u)) & 1ull) {
                                    hit = 1;
                                    break;
                                }
                            } else if (bail) {
                                bailed = 1;
                                break;
                            }
                        }
                        if (!hit && !bailed) {
                            *out_res = (bid == 172u) ? ETAG_FALSE : ETAG_NULL;
                            return 1;
                        }
                        if (hit && fe->kind == 1u && bid == 172u) {
                            *out_res = ETAG_TRUE;
                            return 1;
                        }
                    } else if (fe->kind == 3u) {
                        int hit = (slen > 0u && memchr(sdata, (int)fe->aux, slen) != NULL);
                        if (!hit) {
                            *out_res = (bid == 172u) ? ETAG_FALSE : ETAG_NULL;
                            return 1;
                        }
                        if (bid == 172u) {
                            *out_res = ETAG_TRUE;
                            return 1;
                        }
                    } else if (fe->kind == 4u) {
                        if (slen == 0u) {
                            if (fe->aux & 1u) {
                                *out_res = (bid == 172u) ? ETAG_FALSE : ETAG_NULL;
                                return 1;
                            }
                            if (bid == 172u) {
                                *out_res = ETAG_TRUE;
                                return 1;
                            }
                        } else {
                            uint64_t m0 = fe->mask_lo, m1 = fe->mask_hi;
                            uint32_t bail = fe->aux & 2u;
                            int bailed = 0, ok_all = 1;
                            for (uint32_t _i = 0; _i < slen; _i++) {
                                uint8_t ch = sdata[_i];
                                if (ch < 128u) {
                                    uint64_t m = (ch < 64u) ? m0 : m1;
                                    if (((m >> (ch & 63u)) & 1ull) == 0ull) {
                                        ok_all = 0;
                                        break;
                                    }
                                } else if (bail) {
                                    bailed = 1;
                                    break;
                                } else {
                                    ok_all = 0;
                                    break;
                                }
                            }
                            if (!ok_all) {
                                *out_res = (bid == 172u) ? ETAG_FALSE : ETAG_NULL;
                                return 1;
                            }
                            if (!bailed && bid == 172u) {
                                *out_res = ETAG_TRUE;
                                return 1;
                            }
                        }
                    } else if (fe->kind == 5u) {
                        if (slen == 0u || memchr(sdata, (int)fe->aux, slen) == NULL) {
                            *out_res = (bid == 172u) ? ETAG_FALSE : ETAG_NULL;
                            return 1;
                        }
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
    } else if ((bid == 20u && slow_argc >= 1u) || (bid == 19u && slow_argc >= 2u)) {
        /* Object.prototype.hasOwnProperty / Object.hasOwn fast hit via by_val_get cache */
        uint64_t ov = (bid == 20u) ? slow_this : slow_args[0];
        uint64_t kv = (bid == 20u) ? slow_args[0] : slow_args[1];
        if ((ov & PTAG_MASK) == PTAG_OBJECT && (kv & PTAG_MASK) == PTAG_STRING) {
            const uint8_t *o = cage + (uint32_t)ov;
            uint64_t ohdr; memcpy(&ohdr, o, 8);
            if (((uint32_t)ohdr & 0xffu) == CELL_OBJECT) {
                uint32_t sh = (uint32_t)(ohdr >> 32), kp = (uint32_t)kv;
                const ByValEntry *be = &vm->by_val_get[((sh * 2654435761u) ^ (kp * 40503u)) & 1023u];
                if (be->shape_id == sh && be->key_str == kp) {
                    uint32_t bk = be->slot_kind >> 24;
                    if (bk == PIC_OWN_INLINE) {
                        *out_res = ETAG_TRUE;
                        return 1;
                    } else if (bk == PIC_ABSENT) {
                        *out_res = ETAG_FALSE;
                        return 1;
                    }
                }
            }
        }
    } else if (bid == 18u && slow_argc >= 1u && (slow_args[0] & PTAG_MASK) == PTAG_OBJECT) {
        /* Object.getPrototypeOf C fast path for ordinary objects and arrays */
        const uint8_t *o = cage + (uint32_t)slow_args[0];
        uint32_t ometa; memcpy(&ometa, o, 4);
        uint32_t okind = ometa & 0xffu;
        if (okind == CELL_OBJECT) {
            uint32_t pr; memcpy(&pr, o + 12, 4);
            *out_res = (pr == 0u) ? ETAG_NULL : (PTAG_OBJECT | (uint64_t)pr);
            return 1;
        } else if (okind == CELL_ARRAY) {
            uint32_t pr; memcpy(&pr, o + 8, 4);
            *out_res = (pr == 0u) ? ETAG_NULL : (PTAG_OBJECT | (uint64_t)pr);
            return 1;
        }
    } else if (bid == 17u) {
        /* Object.isFrozen C fast path for primitives, frozen cells, and extensible ObjectCells */
        uint64_t v = (slow_argc >= 1u) ? slow_args[0] : ETAG_UNDEFINED;
        if ((v & PTAG_MASK) != PTAG_OBJECT) {
            *out_res = ETAG_TRUE;
            return 1;
        }
        const uint8_t *o = cage + (uint32_t)v;
        uint32_t ometa; memcpy(&ometa, o, 4);
        uint32_t okind = ometa & 0xffu;
        if (okind != CELL_PROXY && (ometa & FLAG_FROZEN) != 0u) {
            *out_res = ETAG_TRUE;
            return 1;
        }
        if (okind == CELL_OBJECT && (ometa & FLAG_NON_EXTENSIBLE) == 0u) {
            *out_res = ETAG_FALSE;
            return 1;
        }
    } else if (bid == 260u) {
        /* Object.is(a, b) C fast path */
        uint64_t a = (slow_argc >= 1u) ? slow_args[0] : ETAG_UNDEFINED;
        uint64_t b = (slow_argc >= 2u) ? slow_args[1] : ETAG_UNDEFINED;
        if (a < FIRST_TAG_BITS && b < FIRST_TAG_BITS) {
            double da = u64_to_f64(a), db = u64_to_f64(b);
            if (da != da && db != db) { *out_res = ETAG_TRUE; return 1; }
            if (da == 0.0 && db == 0.0) { *out_res = (a == b) ? ETAG_TRUE : ETAG_FALSE; return 1; }
            *out_res = (da == db) ? ETAG_TRUE : ETAG_FALSE;
            return 1;
        }
        if (a == b) { *out_res = ETAG_TRUE; return 1; }
        if ((a & PTAG_MASK) == PTAG_STRING && (b & PTAG_MASK) == PTAG_STRING) {
            *out_res = inline_str_strict_eq(vm, cage, a, b) ? ETAG_TRUE : ETAG_FALSE;
            return 1;
        }
        if ((a & PTAG_MASK) != PTAG_BIGINT || (b & PTAG_MASK) != PTAG_BIGINT) {
            *out_res = ETAG_FALSE;
            return 1;
        }
    } else if (bid == 85u && slow_this < FIRST_TAG_BITS && !vm->gc_stress) {
        /* Number.prototype.toString(radix=10) C fast path for 32-bit integers */
        int ok_r10 = (slow_argc == 0u || slow_args[0] == ETAG_UNDEFINED);
        if (!ok_r10 && slow_args[0] < FIRST_TAG_BITS && u64_to_f64(slow_args[0]) == 10.0) ok_r10 = 1;
        if (ok_r10) {
            double d = u64_to_f64(slow_this);
            if (d >= -2147483648.0 && d <= 2147483647.0) {
                int32_t iv = (int32_t)d;
                if ((double)iv == d) {
                    if (iv >= 0 && iv <= 9 && vm->ascii_chars[(uint8_t)('0' + iv)] != 0u) {
                        *out_res = PTAG_STRING | (uint64_t)vm->ascii_chars[(uint8_t)('0' + iv)];
                        return 1;
                    }
                    char buf[12];
                    uint32_t pos = 12u;
                    uint32_t n = (iv < 0) ? (uint32_t)(-(int64_t)iv) : (uint32_t)iv;
                    do { buf[--pos] = (char)('0' + (n % 10u)); n /= 10u; } while (n != 0u);
                    if (iv < 0) buf[--pos] = '-';
                    uint32_t nlen = 12u - pos;
                    uint32_t sz = (16u + nlen + 7u) & ~7u;
                    if (__builtin_expect(vm->nursery_ptr + sz <= vm->nursery_end, 1)) {
                        uint32_t off = vm->nursery_ptr;
                        vm->nursery_ptr = off + sz;
                        uint8_t *dst = cage + off;
                        uint64_t hdr0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)nlen << 32);
                        uint64_t hdr1 = (uint64_t)nlen << 32;
                        memcpy(dst, &hdr0, 8);
                        memcpy(dst + 8, &hdr1, 8);
                        memcpy(dst + 16, buf + pos, nlen);
                        *out_res = PTAG_STRING | (uint64_t)off;
                        return 1;
                    }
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

/* @ref LLP 0007.003#11-pre-spill-zero-safepoint-leaf-helper-ibex_try_call_native_or_cap_fast — pre-spill compact_ics native/cap/DataView leaf dispatch */
int ibex_try_call_native_or_cap_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t cv,
    uint64_t tv,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_res
) {
    if (__builtin_expect((cv & PTAG_MASK) != PTAG_OBJECT || argc > 4u, 0)) return 0;
    const uint8_t *cl = cage + (uint32_t)cv;
    uint64_t cw0;
    memcpy(&cw0, cl, 8);
    if (__builtin_expect(((uint32_t)cw0 & 0xffu) != CELL_NATIVE_FN, 0)) return 0;
    uint32_t nbid = (uint32_t)(cw0 >> 32);
    if (nbid == 7u) {
        return ibex_try_call_cap_fast(vm, cl, cw0, args, argc, out_res);
    }
    if (nbid == 97u && argc >= 1u && args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(sqrt(u64_to_f64(args[0])));
        return 1;
    }
    if (nbid == 90u && argc == 1u && args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(fabs(u64_to_f64(args[0])));
        return 1;
    }
    if (nbid == 91u && argc >= 1u && args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(floor(u64_to_f64(args[0])));
        return 1;
    }
    if (nbid == 92u && argc >= 1u && args[0] < FIRST_TAG_BITS) {
        *out_res = f64_to_u64(ceil(u64_to_f64(args[0])));
        return 1;
    }
    if ((nbid == 64u || nbid == 65u) && argc == 1u) {
        /* @ref LLP 0007.008#2-aot-inline-getbyval-cell_array--1-arg-stringprototypeindexofincludes — top-level 1-arg indexOf/includes */
        if (ibex_try_str_indexof_1_inline(cage, nbid, tv, args[0], out_res)) return 1;
    }
    if ((nbid >= 424u && nbid <= 431u) || (nbid >= 434u && nbid <= 441u)) {
        return ibex_try_call_dataview_fast(vm, cage, nbid, tv, args, argc, out_res);
    }
    if (nbid != 459u && argc <= 3u) {
        return ibex_try_call_native_fast(vm, cage, nbid, tv, args, argc, out_res);
    }
    return 0;
}
