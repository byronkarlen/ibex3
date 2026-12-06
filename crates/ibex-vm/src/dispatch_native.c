/*
 * Out-of-line zero-GC-safepoint C fast paths for hot native builtins and private brands.
 * Compiled alongside dispatch.c and linked by both the interpreter and ibex-aot.
 */

#include "dispatch_abi.h"
#include "dispatch_fast_inline.h"

extern int ibex_try_call_extra_fast(VmState *vm, uint8_t *cage, uint32_t bid, uint64_t slow_this, const uint64_t *slow_args, uint32_t slow_argc, uint64_t *out_res);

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
    if (bid == 14u || bid == 35u || bid == 49u || bid == 250u || (bid >= 231u && bid <= 233u)) {
        return ibex_try_call_extra_fast(vm, cage, bid, slow_this, slow_args, slow_argc, out_res);
    }
    if ((bid >= 211u && bid <= 230u) || bid == 283u || bid == 409u) {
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
    } else if (bid == 60u && slow_argc <= 1u) {
        if (inline_try_string_ctor_fast(vm, cage, slow_args, slow_argc, out_res)) return 1;
    } else if (bid == 30u && slow_argc == 1u) {
        if (inline_try_array_ctor_fast(vm, cage, slow_args, slow_argc, out_res)) return 1;
    } else if (bid == 68u && slow_argc == 1u) {
        if (inline_try_str_split_fast(vm, cage, slow_this, slow_args[0], out_res)) return 1;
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
        uint32_t st_off;
        memcpy(&st_off, arr + 12, 4);
        if (__builtin_expect((ameta & 0xffu) == CELL_ARRAY && (ameta & FLAG_ARRAY_HAS_INDEX_PROPS) == 0u, 1)) {
            double d = u64_to_f64(slow_args[0]);
            if (d == d && d >= -2147483648.0 && d <= 2147483647.0) {
                int64_t k = (int64_t)(int32_t)d;
                if (k < 0) k += (int64_t)alen;
                if (k < 0 || k >= (int64_t)alen) {
                    *out_res = ETAG_UNDEFINED;
                    return 1;
                }
                if (__builtin_expect(st_off != 0u, 1)) {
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
        uint32_t revoked, target;
        memcpy(&revoked, cage + obj_off + 4, 4);
        memcpy(&target, cage + obj_off + 8, 4);
        if (revoked == 0u && target != 0u) {
            uint8_t tk = cage[target];
            if (tk != CELL_PROXY) {
                *out_res = (tk == CELL_ARRAY || target == vm->array_proto) ? ETAG_TRUE : ETAG_FALSE;
                return 1;
            }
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
        uint32_t max_la = (vm->fuel_remaining_u64 == UINT64_MAX) ? 65536u : 4096u;
        if ((mb & FLAG_TWO_BYTE) == 0u
            && str_raw_view(vm, cage, sa, ma, &da, &la, &ba) && str_raw_view(vm, cage, sb, mb, &db, &lb, &bb)
            && la <= max_la) {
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
                    if ((ma & FLAG_TWO_BYTE) == 0u) {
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
                    } else {
                        uint32_t limit = la - lb + 1u;
                        for (uint32_t _i = from; _i < limit; _i++) {
                            uint16_t u0; memcpy(&u0, da + (size_t)_i * 2u, 2);
                            if (u0 == (uint16_t)first) {
                                int eq = 1;
                                for (uint32_t _j = 1u; _j < lb; _j++) {
                                    uint16_t uj; memcpy(&uj, da + (size_t)(_i + _j) * 2u, 2);
                                    if (uj != (uint16_t)db[_j]) { eq = 0; break; }
                                }
                                if (eq) { found = (int32_t)_i; break; }
                            }
                        }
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
                    if (two_b && nlen <= 64u) {
                        const uint8_t *src2 = sdata + ((size_t)(uint32_t)s0 << 1u);
                        uint16_t or_all = 0u;
                        for (uint32_t _i = 0; _i < nlen; _i++) {
                            uint16_t u; memcpy(&u, src2 + (size_t)_i * 2u, 2);
                            or_all |= u;
                        }
                        if (or_all <= 0xffu) {
                            uint32_t sz1 = (16u + nlen + 7u) & ~7u;
                            if (__builtin_expect(vm->nursery_ptr + sz1 <= vm->nursery_end, 1)) {
                                uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + sz1;
                                uint8_t *dst = cage + off;
                                uint64_t hdr0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)nlen << 32);
                                uint64_t hdr1 = (uint64_t)nlen << 32;
                                memcpy(dst, &hdr0, 8); memcpy(dst + 8, &hdr1, 8);
                                uint8_t *o1 = dst + 16;
                                for (uint32_t _i = 0; _i < nlen; _i++) o1[_i] = src2[(size_t)_i * 2u];
                                *out_res = PTAG_STRING | (uint64_t)off; return 1;
                            }
                        }
                    }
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
                if (cnt == 0u || slen == 0u) {
                    if (vm->empty_str != 0u) { *out_res = PTAG_STRING | (uint64_t)vm->empty_str; return 1; }
                } else if (cnt == 1u) {
                    *out_res = slow_this; return 1;
                } else {
                    uint64_t tot64 = (uint64_t)cnt * (uint64_t)slen;
                    if (tot64 <= 512ull) {
                        uint32_t tot = (uint32_t)tot64;
                        uint32_t sz = (16u + tot + 7u) & ~7u;
                        if (__builtin_expect(vm->nursery_ptr + sz <= vm->nursery_end, 1)) {
                            uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + sz;
                            uint8_t *dst = cage + off;
                            uint64_t hdr0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)tot << 32);
                            uint64_t hdr1 = (uint64_t)tot << 32;
                            memcpy(dst, &hdr0, 8); memcpy(dst + 8, &hdr1, 8);
                            if (slen == 1u) memset(dst + 16, sdata[0], tot);
                            else for (uint32_t _i = 0; _i < cnt; _i++) memcpy(dst + 16 + (size_t)_i * (size_t)slen, sdata, (size_t)slen);
                            *out_res = PTAG_STRING | (uint64_t)off; return 1;
                        }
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
    } else if (bid == 36u && !vm->gc_stress && slow_argc <= 1u && (slow_this & PTAG_MASK) == PTAG_OBJECT) {
        /* Array.prototype.join(sep) C fast path for dense Latin-1 string/nullish arrays */
        const uint8_t *arr = cage + (uint32_t)slow_this;
        uint64_t ahdr; memcpy(&ahdr, arr, 8);
        uint32_t ameta = (uint32_t)ahdr, alen = (uint32_t)(ahdr >> 32);
        uint32_t st_off, props; memcpy(&st_off, arr + 12, 4); memcpy(&props, arr + 16, 4);
        if (__builtin_expect((ameta & 0xffu) == CELL_ARRAY && (ameta & FLAG_ARRAY_HAS_INDEX_PROPS) == 0u && props == 0u && alen <= 256u, 1)) {
            const uint8_t *sep_p = (const uint8_t *)",";
            uint32_t sep_len = 1u;
            int sep_ok = 1;
            if (slow_argc == 1u && slow_args[0] != ETAG_UNDEFINED) {
                if ((slow_args[0] & PTAG_MASK) == PTAG_STRING) {
                    uint32_t sp_off = (uint32_t)slow_args[0], smeta, su;
                    memcpy(&smeta, cage + sp_off, 4);
                    if ((smeta & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, cage + sp_off, smeta, &sep_p, &su, &sep_len) && sep_len <= 2048u) {
                        sep_ok = 1;
                    } else sep_ok = 0;
                } else sep_ok = 0;
            }
            if (sep_ok) {
                if (alen == 0u) {
                    if (vm->nursery_end >= vm->nursery_ptr && vm->nursery_end - vm->nursery_ptr >= 16u) {
                        uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + 16u;
                        uint64_t h0 = (uint64_t)CELL_STRING_INLINE, h1 = 0ull;
                        memcpy(cage + off, &h0, 8); memcpy(cage + off + 8, &h1, 8);
                        *out_res = PTAG_STRING | (uint64_t)off;
                        return 1;
                    }
                } else if (st_off != 0u && ((uint16_t)(ameta >> 16)) == 1u) {
                    const uint8_t *st = cage + st_off;
                    uint32_t st_cap, st_len; memcpy(&st_cap, st + 4, 4); memcpy(&st_len, st + 8, 4);
                    if (st_len >= alen && st_cap >= alen) {
                        const uint32_t *svs = (const uint32_t *)(st + 16);
                        if (alen == 1u) {
                            uint32_t sv0 = svs[0];
                            if ((sv0 & STAG_MASK) == STAG_STRING) {
                                uint32_t sp0 = sv0 & ~7u;
                                if (sp0 != 0u) {
                                    *out_res = PTAG_STRING | (uint64_t)sp0;
                                    return 1;
                                }
                            } else if (sv0 == SV_NULL || sv0 == SV_UNDEFINED) {
                                if (vm->nursery_end >= vm->nursery_ptr && vm->nursery_end - vm->nursery_ptr >= 16u) {
                                    uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + 16u;
                                    uint64_t h0 = (uint64_t)CELL_STRING_INLINE, h1 = 0ull;
                                    memcpy(cage + off, &h0, 8); memcpy(cage + off + 8, &h1, 8);
                                    *out_res = PTAG_STRING | (uint64_t)off;
                                    return 1;
                                }
                            }
                        } else {
                            uint64_t total64 = (uint64_t)sep_len * (uint64_t)(alen - 1u);
                            int all_ok = (total64 <= 2048ull);
                            uint32_t total = all_ok ? (uint32_t)total64 : 0u;
                            for (uint32_t i = 0u; i < alen && all_ok; i++) {
                                uint32_t sv = svs[i];
                                if (sv == SV_NULL || sv == SV_UNDEFINED) continue;
                                if ((sv & STAG_MASK) == STAG_SMI) {
                                    uint8_t nb[12];
                                    uint32_t nl = inline_fmt_i32_ascii((int32_t)sv >> 3, nb);
                                    if (nl > 2048u - total) { all_ok = 0; break; }
                                    total += nl;
                                    continue;
                                }
                                if ((sv & STAG_MASK) != STAG_STRING) { all_ok = 0; break; }
                                uint32_t sp = sv & ~7u;
                                if (sp == 0u) { all_ok = 0; break; }
                                uint32_t em; memcpy(&em, cage + sp, 4);
                                if ((em & FLAG_TWO_BYTE) != 0u) { all_ok = 0; break; }
                                const uint8_t *ep; uint32_t eu, eb;
                                if (!str_raw_view(vm, cage, cage + sp, em, &ep, &eu, &eb)) { all_ok = 0; break; }
                                if (eb > 2048u - total) { all_ok = 0; break; }
                                total += eb;
                            }
                            if (all_ok) {
                                uint32_t sz = (16u + total + 7u) & ~7u;
                                if (vm->nursery_end >= vm->nursery_ptr && vm->nursery_end - vm->nursery_ptr >= sz) {
                                    uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + sz;
                                    uint8_t *dst = cage + off;
                                    uint64_t h0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)total << 32);
                                    uint64_t h1 = (uint64_t)total << 32;
                                    uint64_t z = 0ull;
                                    memcpy(dst + sz - 8u, &z, 8);
                                    memcpy(dst, &h0, 8); memcpy(dst + 8, &h1, 8);
                                    uint8_t *out = dst + 16;
                                    for (uint32_t i = 0u; i < alen; i++) {
                                        if (i > 0u && sep_len > 0u) { memcpy(out, sep_p, sep_len); out += sep_len; }
                                        uint32_t sv = svs[i];
                                        if (sv == SV_NULL || sv == SV_UNDEFINED) continue;
                                        if ((sv & STAG_MASK) == STAG_SMI) {
                                            uint8_t nb[12];
                                            uint32_t nl = inline_fmt_i32_ascii((int32_t)sv >> 3, nb);
                                            memcpy(out, nb, nl); out += nl;
                                            continue;
                                        }
                                        uint32_t sp = sv & ~7u;
                                        uint32_t em; memcpy(&em, cage + sp, 4);
                                        const uint8_t *ep; uint32_t eu, eb;
                                        str_raw_view(vm, cage, cage + sp, em, &ep, &eu, &eb);
                                        if (eb > 0u) { memcpy(out, ep, eb); out += eb; }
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
        uint32_t aproto, st_off;
        memcpy(&aproto, arr + 8, 4);
        memcpy(&st_off, arr + 12, 4);
        if (__builtin_expect((ameta & 0xffu) == CELL_ARRAY && (ameta & (FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) == 0u
            && aproto == vm->array_proto && st_off != 0u, 1)) {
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
            } else if (!vm->gc_stress && ek == 1u && cap <= 32u && alen <= cap) {
                uint32_t st_len; memcpy(&st_len, st + 8, 4);
                if (st_len != alen) return 0;
                uint32_t svs[16]; int all_ok = 1;
                for (uint32_t _i = 0; _i < slow_argc; _i++) {
                    if (!pack_sv_noalloc(slow_args[_i], &svs[_i])) { all_ok = 0; break; }
                }
                uint32_t ncap = cap * 2u; if (ncap < alen + slow_argc) ncap = alen + slow_argc;
                if (ncap < 4u) ncap = 4u;
                uint32_t sz = (16u + ncap * 4u + 7u) & ~7u;
                if (all_ok && alen + slow_argc <= ncap && ncap <= 64u && vm->nursery_ptr + sz <= vm->nursery_end) {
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
        uint32_t st_off;
        memcpy(&st_off, arr + 12, 4);
        if (__builtin_expect((ameta & 0xffu) == CELL_ARRAY && (ameta & (FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) == 0u
            && st_off != 0u, 1)) {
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
    } else if ((bid == 172u || bid == 171u || (bid == 174u && vm->regexp_replace_valid_epoch == vm->proto_epoch))
        && vm->fuel_remaining_u64 == UINT64_MAX && slow_argc >= 1u
        && ((bid == 174u)
            ? ((slow_this & PTAG_MASK) == PTAG_STRING && (slow_args[0] & PTAG_MASK) == PTAG_OBJECT)
            : ((slow_this & PTAG_MASK) == PTAG_OBJECT && (slow_args[0] & PTAG_MASK) == PTAG_STRING))) {
        /* RegExp.prototype.test(172) / exec(171) / String.prototype.match(174) C fast paths */
        uint64_t re_v = (bid == 174u) ? slow_args[0] : slow_this;
        uint64_t str_v = (bid == 174u) ? slow_this : slow_args[0];
        const uint8_t *re = cage + (uint32_t)re_v;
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
                const uint8_t *sc = cage + (uint32_t)str_v;
                uint32_t smeta; memcpy(&smeta, sc, 4);
                const uint8_t *sdata; uint32_t slen, sbytes;
                if ((smeta & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, sc, smeta, &sdata, &slen, &sbytes)
                    && (fe->kind == 2u || slen <= 65536u)) {
                    if (fe->kind == 1u || fe->kind == 6u || fe->kind == 7u) {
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
                        if (hit && (fe->kind == 1u || fe->kind == 7u) && bid == 172u) {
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
                        if (slen == 0u || (fe->aux != 0u && (slen < (fe->aux & 0xffu) || slen > ((fe->aux >> 8) & 0xffu)))) {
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
    } else if (bid == 75u && vm->fuel_remaining_u64 == UINT64_MAX
        && vm->regexp_replace_valid_epoch == vm->proto_epoch
        && (slow_this & PTAG_MASK) == PTAG_STRING
        && slow_argc >= 2u && (slow_args[0] & PTAG_MASK) == PTAG_OBJECT) {
        /* String.prototype.replace(re, str|fn) zero-match C fast path (unlimited-fuel only) */
        uint64_t rep_v = slow_args[1];
        int rep_safe = ((rep_v & PTAG_MASK) == PTAG_STRING);
        if (!rep_safe && (rep_v & PTAG_MASK) == PTAG_OBJECT) {
            uint8_t rk = cage[(uint32_t)rep_v];
            rep_safe = (rk == CELL_CLOSURE || rk == CELL_NATIVE_FN);
        }
        if (rep_safe) {
            uint8_t *re = cage + (uint32_t)slow_args[0];
            uint64_t rhdr; memcpy(&rhdr, re, 8);
            uint32_t rproto, rflags, rprops;
            memcpy(&rproto, re + 8, 4);
            memcpy(&rflags, re + 16, 4);
            memcpy(&rprops, re + 24, 4);
            uint32_t cid = (uint32_t)(rhdr >> 32);
            if (((uint32_t)rhdr & 0xffu) == CELL_REGEXP
                && rproto == vm->regexp_proto && rprops == 0u
                && (rflags & 32u) == 0u
                && cid < vm->num_regexp_fast) {
                const RegExpFastEntry *fe = &vm->regexp_fast[cid];
                if (fe->kind != 0u) {
                    const uint8_t *sc = cage + (uint32_t)slow_this;
                    uint32_t smeta; memcpy(&smeta, sc, 4);
                    const uint8_t *sdata; uint32_t slen, sbytes;
                    if ((smeta & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, sc, smeta, &sdata, &slen, &sbytes)
                        && (fe->kind == 2u || slen <= 65536u)) {
                        int no_match = 0;
                        if (fe->kind == 1u || fe->kind == 6u) {
                            uint64_t m0 = fe->mask_lo, m1 = fe->mask_hi;
                            uint32_t bail = fe->aux;
                            int hit_or_bail = 0;
                            for (uint32_t _i = 0; _i < slen; _i++) {
                                uint8_t ch = sdata[_i];
                                if (ch < 128u) {
                                    uint64_t m = (ch < 64u) ? m0 : m1;
                                    if ((m >> (ch & 63u)) & 1ull) { hit_or_bail = 1; break; }
                                } else if (bail) { hit_or_bail = 1; break; }
                            }
                            if (!hit_or_bail) no_match = 1;
                        } else if (fe->kind == 3u || fe->kind == 5u) {
                            if (slen == 0u || memchr(sdata, (int)fe->aux, slen) == NULL) no_match = 1;
                        } else if (fe->kind == 2u) {
                            if (slen == 0u) no_match = 1;
                            else {
                                uint8_t ch = sdata[0];
                                if (ch < 128u) {
                                    uint64_t m = (ch < 64u) ? fe->mask_lo : fe->mask_hi;
                                    if (((m >> (ch & 63u)) & 1ull) == 0ull) no_match = 1;
                                }
                            }
                        }
                        if (no_match) {
                            if ((rflags & 1u) != 0u) {
                                uint32_t sv0 = STAG_SMI;
                                memcpy(re + 20, &sv0, 4);
                            }
                            *out_res = slow_this;
                            return 1;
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
                } else if (k == CELL_OBJECT && vm->obj_to_str[7] != 0u) {
                    uint32_t osh, opr; memcpy(&osh, o + 4, 4); memcpy(&opr, o + 12, 4);
                    if (opr == vm->object_proto || opr == 0u) {
                        uint32_t kt = 0xfffffffeu;
                        uint32_t b2 = ((osh * 2654435761u) ^ (((kt >> 3) ^ kt) * 40503u)) & 1022u;
                        const ByValEntry *be = &vm->by_val_get[b2];
                        if ((be->shape_id == osh && be->key_str == kt && (be->slot_kind >> 24) == PIC_ABSENT)
                            || (be[1].shape_id == osh && be[1].key_str == kt && (be[1].slot_kind >> 24) == PIC_ABSENT)) {
                            *out_res = PTAG_STRING | (uint64_t)vm->obj_to_str[7];
                            return 1;
                        }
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
                const ByValEntry *be = inline_by_val_lookup_2way(vm, cage, vm->by_val_get, sh, kp);
                if (be != NULL) {
                    uint32_t bk = be->slot_kind >> 24;
                    if (bk == PIC_OWN_INLINE) {
                        *out_res = ETAG_TRUE;
                        return 1;
                    } else if (bk == PIC_ABSENT || bk == PIC_PROTO_INLINE) {
                        *out_res = ETAG_FALSE;
                        return 1;
                    }
                }
            } else if (((uint32_t)ohdr & 0xffu) == CELL_ARRAY && (((uint32_t)ohdr) & FLAG_ARRAY_HAS_INDEX_PROPS) == 0u) {
                uint32_t idx;
                if (parse_ascii_arr_idx(vm, cage, kv, &idx)) {
                    uint32_t alen = (uint32_t)(ohdr >> 32);
                    if (idx >= alen) { *out_res = ETAG_FALSE; return 1; }
                    uint32_t st_off; memcpy(&st_off, o + 12, 4);
                    if (st_off == 0u) { *out_res = ETAG_FALSE; return 1; }
                    uint32_t st_len; memcpy(&st_len, cage + st_off + 8, 4);
                    if (idx >= st_len) { *out_res = ETAG_FALSE; return 1; }
                    if ((((uint32_t)ohdr) >> 16) == 0u) { *out_res = ETAG_TRUE; return 1; }
                    uint32_t sv; memcpy(&sv, cage + st_off + 16 + (size_t)idx * 4u, 4);
                    *out_res = (sv != SV_EMPTY) ? ETAG_TRUE : ETAG_FALSE;
                    return 1;
                }
                const uint8_t *sc = cage + (uint32_t)kv; uint32_t sm; memcpy(&sm, sc, 4);
                const uint8_t *sd; uint32_t sl, sb;
                if ((sm & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, sc, sm, &sd, &sl, &sb) && sl == 6u && memcmp(sd, "length", 6) == 0) {
                    *out_res = ETAG_TRUE; return 1;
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
    } else if (bid == 16u) {
        /* Object.freeze(x) C fast path for primitives and already-frozen non-Proxy cells */
        uint64_t v = (slow_argc >= 1u) ? slow_args[0] : ETAG_UNDEFINED;
        if ((v & PTAG_MASK) != PTAG_OBJECT) {
            *out_res = v;
            return 1;
        }
        uint32_t ometa; memcpy(&ometa, cage + (uint32_t)v, 4);
        if ((ometa & 0xffu) != CELL_PROXY && (ometa & FLAG_FROZEN) != 0u) {
            *out_res = v;
            return 1;
        }
    } else if (bid == 17u) {
        /* Object.isFrozen(x) C fast path */
        uint64_t v = (slow_argc >= 1u) ? slow_args[0] : ETAG_UNDEFINED;
        if ((v & PTAG_MASK) != PTAG_OBJECT) { *out_res = ETAG_TRUE; return 1; }
        uint32_t om; memcpy(&om, cage + (uint32_t)v, 4);
        uint32_t ok = om & 0xffu;
        if (ok != CELL_PROXY) {
            if ((om & FLAG_FROZEN) != 0u) { *out_res = ETAG_TRUE; return 1; }
            if (ok == CELL_OBJECT && (om & FLAG_NON_EXTENSIBLE) == 0u) { *out_res = ETAG_FALSE; return 1; }
            if (ok == CELL_ARRAY && (om & FLAG_ARRAY_HAS_INDEX_PROPS) == 0u) {
                uint32_t ap; memcpy(&ap, cage + (uint32_t)v + 16, 4);
                if (ap == 0u) { *out_res = ETAG_FALSE; return 1; }
            }
        }
    } else if (bid == 154u && (slow_argc == 1u || slow_argc == 2u) && slow_args[0] == 0ull) {
        if (ibex_try_ta_fill_zero_fast(vm, cage, slow_this, slow_args, slow_argc, out_res)) return 1;
    } else if (bid == 11u && slow_argc >= 1u) {
        if (ibex_try_call_builtin_extra(vm, cage, 11u, slow_args, slow_argc, out_res)) return 1;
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
