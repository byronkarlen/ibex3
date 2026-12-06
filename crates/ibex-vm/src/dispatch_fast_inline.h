/*
 * Inline zero-safepoint C fast paths shared by dispatch.c, dispatch_native.c, and ibex-aot:
 * - CapTable fast leaf host calls (BuiltinId::InvokeHostCap = 7)
 * - DataView.prototype.{get,set}{Int8,Uint8,Int16,Uint16,Int32,Uint32,Float32,Float64} (424..=441)
 *
 * @ref LLP 0007.001#22-design-unified-capfastentry-inside-captable-no-new-builtinid — inline CapFastEntry dispatch
 * @ref LLP 0007.001#32-design — inline DataView C/AOT fast path with Float32 & RO EPT guard
 */

#ifndef IBEX_DISPATCH_FAST_INLINE_H
#define IBEX_DISPATCH_FAST_INLINE_H

/* Out-of-line generic descriptor CapFast helper in dispatch_native.c (zero AOT call-site bloat). */
extern int ibex_try_call_cap_fast_desc(
    VmState *vm,
    const CapFastEntry *e,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_res
);

/* Out-of-line UTF-8 fallback for register-ABI `(&str, ...)` CapFast leaves in dispatch_native.c. */
extern int ibex_try_call_cap_fast_str_slow(
    VmState *vm,
    const CapFastEntry *e,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_res
);

/* @ref LLP 0007.003#11-pre-spill-zero-safepoint-leaf-helper-ibex_try_call_native_or_cap_fast — pre-spill compact_ics leaf helper */
extern int ibex_try_call_native_or_cap_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t cv,
    uint64_t tv,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_res
);

IBEX_ALWAYS_INLINE int ibex_try_call_cap_fast(
    VmState *vm,
    const uint8_t *nf,
    uint64_t nhdr,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_res
) {
    uint32_t slot;
    memcpy(&slot, nf + 12, 4);
    if (__builtin_expect(slot >= vm->num_cap_fast, 0)) return 0;
    const CapFastEntry *e = &vm->cap_fast_entries[slot];
    uint32_t aux = ((uint32_t)nhdr) >> 16;
    if (__builtin_expect(e->fn_ptr == NULL || e->gen_tag != aux, 0)) return 0;
    uint32_t ka = e->kind_arity;
    if (__builtin_expect((ka & CAP_FAST_FLAG_DESC) != 0u, 0)) {
        return ibex_try_call_cap_fast_desc(vm, e, args, argc, out_res);
    }
    if (ka >= CAP_FAST_STR_VAL_1 && ka <= CAP_FAST_STR_RET_1) {
        return ibex_try_call_cap_fast_str_slow(vm, e, args, argc, out_res);
    }
    if (ka >= CAP_FAST_F64_VAL_1 && ka <= CAP_FAST_F64_VAL_4) {
        uint32_t ar = ka - CAP_FAST_F64_VAL_1 + 1u;
        if (__builtin_expect(argc < ar, 0)) return 0;
        if (ar == 3u) {
            if (__builtin_expect((args[0] >= FIRST_TAG_BITS) | (args[1] >= FIRST_TAG_BITS) | (args[2] >= FIRST_TAG_BITS), 0)) return 0;
            typedef uint64_t (*fnv3_t)(void *, double, double, double);
            *out_res = ((fnv3_t)e->fn_ptr)(e->ctx, u64_to_f64(args[0]), u64_to_f64(args[1]), u64_to_f64(args[2]));
            return 1;
        } else if (ar == 2u) {
            if (__builtin_expect((args[0] >= FIRST_TAG_BITS) | (args[1] >= FIRST_TAG_BITS), 0)) return 0;
            typedef uint64_t (*fnv2_t)(void *, double, double);
            *out_res = ((fnv2_t)e->fn_ptr)(e->ctx, u64_to_f64(args[0]), u64_to_f64(args[1]));
            return 1;
        } else if (ar == 1u) {
            if (__builtin_expect(args[0] >= FIRST_TAG_BITS, 0)) return 0;
            typedef uint64_t (*fnv1_t)(void *, double);
            *out_res = ((fnv1_t)e->fn_ptr)(e->ctx, u64_to_f64(args[0]));
            return 1;
        } else {
            if (__builtin_expect((args[0] >= FIRST_TAG_BITS) | (args[1] >= FIRST_TAG_BITS) | (args[2] >= FIRST_TAG_BITS) | (args[3] >= FIRST_TAG_BITS), 0)) return 0;
            typedef uint64_t (*fnv4_t)(void *, double, double, double, double);
            *out_res = ((fnv4_t)e->fn_ptr)(e->ctx, u64_to_f64(args[0]), u64_to_f64(args[1]), u64_to_f64(args[2]), u64_to_f64(args[3]));
            return 1;
        }
    }
    if (__builtin_expect(argc < ka, 0)) return 0;
    double r;
    if (__builtin_expect(ka == CAP_FAST_F64_2, 1)) {
        if (__builtin_expect((args[0] >= FIRST_TAG_BITS) | (args[1] >= FIRST_TAG_BITS), 0)) return 0;
        typedef double (*fn2_t)(void *, double, double);
        r = ((fn2_t)e->fn_ptr)(e->ctx, u64_to_f64(args[0]), u64_to_f64(args[1]));
    } else if (ka == CAP_FAST_F64_1) {
        if (__builtin_expect(args[0] >= FIRST_TAG_BITS, 0)) return 0;
        typedef double (*fn1_t)(void *, double);
        r = ((fn1_t)e->fn_ptr)(e->ctx, u64_to_f64(args[0]));
    } else if (ka == CAP_FAST_F64_3) {
        if (__builtin_expect((args[0] >= FIRST_TAG_BITS) | (args[1] >= FIRST_TAG_BITS) | (args[2] >= FIRST_TAG_BITS), 0)) return 0;
        typedef double (*fn3_t)(void *, double, double, double);
        r = ((fn3_t)e->fn_ptr)(e->ctx, u64_to_f64(args[0]), u64_to_f64(args[1]), u64_to_f64(args[2]));
    } else if (ka == CAP_FAST_F64_4) {
        if (__builtin_expect((args[0] >= FIRST_TAG_BITS) | (args[1] >= FIRST_TAG_BITS) | (args[2] >= FIRST_TAG_BITS) | (args[3] >= FIRST_TAG_BITS), 0)) return 0;
        typedef double (*fn4_t)(void *, double, double, double, double);
        r = ((fn4_t)e->fn_ptr)(e->ctx, u64_to_f64(args[0]), u64_to_f64(args[1]), u64_to_f64(args[2]), u64_to_f64(args[3]));
    } else {
        return 0;
    }
    *out_res = f64_to_u64(r);
    return 1;
}

/* Arity-specialized inline AOT leaf fast paths (register args, zero stack `_ca` on hit).
 * Handles exact-arity pure-f64 CapFast leaves (`CAP_FAST_F64[_VAL]_1..4`) and unary Math
 * (`sqrt`/`abs`/`floor`/`ceil`) inline, falling back to `ibex_try_call_native_or_cap_fast`
 * for descriptors, mismatched arity, or other builtins.
 * @ref LLP 0007.006#1-aot-inline-leaf-calls-monomorphic-getbyid-and-ctz-dead-register-clearing — arity-specialized inline AOT leaf dispatch
 */
IBEX_ALWAYS_INLINE int ibex_aot_call_leaf_1(
    VmState *vm, uint8_t *cage, uint64_t cv, uint64_t tv, uint64_t a0, uint64_t *out_res
) {
    const uint8_t *nf = cage + (uint32_t)cv;
    uint64_t nhdr; memcpy(&nhdr, nf, 8);
    uint32_t bid = (uint32_t)(nhdr >> 32);
    if (__builtin_expect(bid == 7u, 1)) {
        uint32_t slot; memcpy(&slot, nf + 12, 4);
        if (__builtin_expect(slot < vm->num_cap_fast, 1)) {
            const CapFastEntry *e = &vm->cap_fast_entries[slot];
            if (__builtin_expect(e->fn_ptr != NULL && e->gen_tag == (((uint32_t)nhdr) >> 16), 1)) {
                uint32_t ka = e->kind_arity;
                if (ka == CAP_FAST_F64_VAL_1 && a0 < FIRST_TAG_BITS) {
                    typedef uint64_t (*fnv1_t)(void *, double);
                    *out_res = ((fnv1_t)e->fn_ptr)(e->ctx, u64_to_f64(a0));
                    return 1;
                }
                if (ka == CAP_FAST_F64_1 && a0 < FIRST_TAG_BITS) {
                    typedef double (*fn1_t)(void *, double);
                    *out_res = f64_to_u64(((fn1_t)e->fn_ptr)(e->ctx, u64_to_f64(a0)));
                    return 1;
                }
                if (ka == CAP_FAST_STR_VAL_1 || ka == CAP_FAST_STR_RET_1) {
                    uint64_t ca[1] = { a0 };
                    return ibex_try_call_cap_fast_str_slow(vm, e, ca, 1u, out_res);
                }
            }
        }
    } else if (bid == 33u && (tv & PTAG_MASK) == PTAG_OBJECT
        && __builtin_expect(vm->array_push_clean_epoch == vm->proto_epoch, 1)) {
        /* @ref LLP 0007.007#3-final-runtime-polish — inline 1-arg Array.prototype.push fast path */
        uint8_t *arr = cage + (uint32_t)tv;
        uint64_t ahdr; memcpy(&ahdr, arr, 8);
        uint32_t ameta = (uint32_t)ahdr, alen = (uint32_t)(ahdr >> 32);
        uint32_t aproto, st_off, props;
        memcpy(&aproto, arr + 8, 4); memcpy(&st_off, arr + 12, 4); memcpy(&props, arr + 16, 4);
        if (__builtin_expect((ameta & 0xffu) == CELL_ARRAY
            && (ameta & (FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) == 0u
            && aproto == vm->array_proto && props == 0u && st_off != 0u, 1)) {
            uint16_t ek = (uint16_t)(ameta >> 16);
            uint8_t *st = cage + st_off;
            uint32_t cap; memcpy(&cap, st + 4, 4);
            if (__builtin_expect(alen < cap, 1)) {
                if (ek == 1u) {
                    uint32_t sv;
                    if (__builtin_expect(pack_sv_noalloc(a0, &sv), 1)) {
                        memcpy(st + 16 + (size_t)alen * 4u, &sv, 4);
                        check_write_barrier(vm, cage, st_off, sv);
                        uint32_t nl = alen + 1u;
                        memcpy(st + 8, &nl, 4); memcpy(arr + 4, &nl, 4);
                        *out_res = f64_to_u64((double)nl);
                        return 1;
                    }
                } else if (ek == 0u && a0 < FIRST_TAG_BITS) {
                    double dv = u64_to_f64(a0);
                    memcpy(st + 16 + (size_t)alen * 8u, &dv, 8);
                    uint32_t nl = alen + 1u;
                    memcpy(st + 8, &nl, 4); memcpy(arr + 4, &nl, 4);
                    *out_res = f64_to_u64((double)nl);
                    return 1;
                }
            }
        }
    } else if (__builtin_expect(a0 < FIRST_TAG_BITS, 1)) {
        if (bid == 97u) { *out_res = f64_to_u64(sqrt(u64_to_f64(a0))); return 1; }
        if (bid == 90u) { *out_res = f64_to_u64(fabs(u64_to_f64(a0))); return 1; }
        if (bid == 91u) { *out_res = f64_to_u64(floor(u64_to_f64(a0))); return 1; }
        if (bid == 92u) { *out_res = f64_to_u64(ceil(u64_to_f64(a0))); return 1; }
    }
    uint64_t ca[1] = { a0 };
    return ibex_try_call_native_or_cap_fast(vm, cage, cv, tv, ca, 1u, out_res);
}

IBEX_ALWAYS_INLINE int ibex_aot_call_leaf_2(
    VmState *vm, uint8_t *cage, uint64_t cv, uint64_t tv, uint64_t a0, uint64_t a1, uint64_t *out_res
) {
    const uint8_t *nf = cage + (uint32_t)cv;
    uint64_t nhdr; memcpy(&nhdr, nf, 8);
    if (__builtin_expect((uint32_t)(nhdr >> 32) == 7u, 1)) {
        uint32_t slot; memcpy(&slot, nf + 12, 4);
        if (__builtin_expect(slot < vm->num_cap_fast, 1)) {
            const CapFastEntry *e = &vm->cap_fast_entries[slot];
            if (__builtin_expect(e->fn_ptr != NULL && e->gen_tag == (((uint32_t)nhdr) >> 16), 1)) {
                uint32_t ka = e->kind_arity;
                if (ka == CAP_FAST_STR_F64_VAL) {
                    uint64_t ca[2] = { a0, a1 };
                    return ibex_try_call_cap_fast_str_slow(vm, e, ca, 2u, out_res);
                } else if ((a0 < FIRST_TAG_BITS) & (a1 < FIRST_TAG_BITS)) {
                    if (ka == CAP_FAST_F64_VAL_2) {
                        typedef uint64_t (*fnv2_t)(void *, double, double);
                        *out_res = ((fnv2_t)e->fn_ptr)(e->ctx, u64_to_f64(a0), u64_to_f64(a1));
                        return 1;
                    }
                    if (ka == CAP_FAST_F64_2) {
                        typedef double (*fn2_t)(void *, double, double);
                        *out_res = f64_to_u64(((fn2_t)e->fn_ptr)(e->ctx, u64_to_f64(a0), u64_to_f64(a1)));
                        return 1;
                    }
                }
            }
        }
    }
    uint64_t ca[2] = { a0, a1 };
    return ibex_try_call_native_or_cap_fast(vm, cage, cv, tv, ca, 2u, out_res);
}

IBEX_ALWAYS_INLINE int ibex_aot_call_leaf_3(
    VmState *vm, uint8_t *cage, uint64_t cv, uint64_t tv, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t *out_res
) {
    const uint8_t *nf = cage + (uint32_t)cv;
    uint64_t nhdr; memcpy(&nhdr, nf, 8);
    if (__builtin_expect((uint32_t)(nhdr >> 32) == 7u, 1)) {
        uint32_t slot; memcpy(&slot, nf + 12, 4);
        if (__builtin_expect(slot < vm->num_cap_fast, 1)) {
            const CapFastEntry *e = &vm->cap_fast_entries[slot];
            if (__builtin_expect(e->fn_ptr != NULL && e->gen_tag == (((uint32_t)nhdr) >> 16), 1)) {
                uint32_t ka = e->kind_arity;
                if (ka == CAP_FAST_STR_F64_2_VAL) {
                    uint64_t ca[3] = { a0, a1, a2 };
                    return ibex_try_call_cap_fast_str_slow(vm, e, ca, 3u, out_res);
                } else if ((a0 < FIRST_TAG_BITS) & (a1 < FIRST_TAG_BITS) & (a2 < FIRST_TAG_BITS)) {
                    if (ka == CAP_FAST_F64_VAL_3) {
                        typedef uint64_t (*fnv3_t)(void *, double, double, double);
                        *out_res = ((fnv3_t)e->fn_ptr)(e->ctx, u64_to_f64(a0), u64_to_f64(a1), u64_to_f64(a2));
                        return 1;
                    }
                    if (ka == CAP_FAST_F64_3) {
                        typedef double (*fn3_t)(void *, double, double, double);
                        *out_res = f64_to_u64(((fn3_t)e->fn_ptr)(e->ctx, u64_to_f64(a0), u64_to_f64(a1), u64_to_f64(a2)));
                        return 1;
                    }
                }
            }
        }
    }
    uint64_t ca[3] = { a0, a1, a2 };
    return ibex_try_call_native_or_cap_fast(vm, cage, cv, tv, ca, 3u, out_res);
}

IBEX_ALWAYS_INLINE int ibex_aot_call_leaf_4(
    VmState *vm, uint8_t *cage, uint64_t cv, uint64_t tv, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t *out_res
) {
    const uint8_t *nf = cage + (uint32_t)cv;
    uint64_t nhdr; memcpy(&nhdr, nf, 8);
    if (__builtin_expect((uint32_t)(nhdr >> 32) == 7u, 1)) {
        uint32_t slot; memcpy(&slot, nf + 12, 4);
        if (__builtin_expect(slot < vm->num_cap_fast, 1)) {
            const CapFastEntry *e = &vm->cap_fast_entries[slot];
            if (__builtin_expect(e->fn_ptr != NULL && e->gen_tag == (((uint32_t)nhdr) >> 16)
                && (a0 < FIRST_TAG_BITS) & (a1 < FIRST_TAG_BITS) & (a2 < FIRST_TAG_BITS) & (a3 < FIRST_TAG_BITS), 1)) {
                uint32_t ka = e->kind_arity;
                if (ka == CAP_FAST_F64_VAL_4) {
                    typedef uint64_t (*fnv4_t)(void *, double, double, double, double);
                    *out_res = ((fnv4_t)e->fn_ptr)(e->ctx, u64_to_f64(a0), u64_to_f64(a1), u64_to_f64(a2), u64_to_f64(a3));
                    return 1;
                }
                if (ka == CAP_FAST_F64_4) {
                    typedef double (*fn4_t)(void *, double, double, double, double);
                    *out_res = f64_to_u64(((fn4_t)e->fn_ptr)(e->ctx, u64_to_f64(a0), u64_to_f64(a1), u64_to_f64(a2), u64_to_f64(a3)));
                    return 1;
                }
            }
        }
    }
    uint64_t ca[4] = { a0, a1, a2, a3 };
    return ibex_try_call_native_or_cap_fast(vm, cage, cv, tv, ca, 4u, out_res);
}

IBEX_ALWAYS_INLINE int ibex_try_call_dataview_fast(
    const VmState *vm,
    const uint8_t *cage,
    uint32_t bid,
    uint64_t slow_this,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if (__builtin_expect(vm->dataview_shape_id == 0u || (slow_this & PTAG_MASK) != PTAG_OBJECT, 0)) {
        return 0;
    }
    const uint8_t *dvo = cage + (uint32_t)slow_this;
    uint64_t dhdr; memcpy(&dhdr, dvo, 8);
    if (__builtin_expect(((uint32_t)dhdr & 0xffu) != CELL_OBJECT
        || (uint32_t)(dhdr >> 32) != vm->dataview_shape_id
        || ((uint32_t)dhdr >> 16) < 3u, 0)) {
        return 0;
    }
    uint64_t off_v = slow_argc >= 1u ? slow_args[0] : ETAG_UNDEFINED;
    int32_t goff = 0;
    if (__builtin_expect(off_v < FIRST_TAG_BITS, 1)) {
        double od = u64_to_f64(off_v);
        if (__builtin_expect(od >= 0.0 && od <= 2147483632.0 && (double)(int32_t)od == od, 1)) {
            goff = (int32_t)od;
        } else {
            return 0;
        }
    } else if (off_v != ETAG_UNDEFINED) {
        return 0;
    }
    uint32_t sv0, sv1, sv2;
    memcpy(&sv0, dvo + 16, 4); memcpy(&sv1, dvo + 20, 4); memcpy(&sv2, dvo + 24, 4);
    uint64_t ab_v = unpack_sv(cage, sv0), voff_v = unpack_sv(cage, sv1), vlen_v = unpack_sv(cage, sv2);
    if (__builtin_expect((ab_v & PTAG_MASK) != PTAG_OBJECT
        || voff_v >= FIRST_TAG_BITS || vlen_v >= FIRST_TAG_BITS, 0)) {
        return 0;
    }
    const uint8_t *ab = cage + (uint32_t)ab_v;
    uint64_t abhdr; memcpy(&abhdr, ab, 8);
    if (__builtin_expect(((uint32_t)abhdr & 0xffu) != CELL_ARRAY_BUFFER, 0)) return 0;
    uint32_t ab_h; memcpy(&ab_h, ab + 16, 4);
    double voff_d = u64_to_f64(voff_v), vlen_d = u64_to_f64(vlen_v);
    if (__builtin_expect(!(voff_d >= 0.0 && voff_d <= 2147483647.0 && vlen_d >= 0.0 && vlen_d <= 2147483647.0), 0)) {
        return 0;
    }
    uint32_t voff = (uint32_t)voff_d, vlen = (uint32_t)vlen_d;
    uint32_t ab_len = (uint32_t)(abhdr >> 32), ugoff = (uint32_t)goff;
    int is_get = (bid <= 431u);
    uint32_t k = is_get ? (bid - 424u) : (bid - 434u);
    uint32_t width = (k <= 1u) ? 1u : (k <= 3u) ? 2u : (k <= 6u) ? 4u : 8u;
    if (is_get) {
        const uint8_t *ab_dp; uint32_t ab_ept_len;
        if (__builtin_expect(!ept_resolve_buffer_ro(vm, ab_h, &ab_dp, &ab_ept_len), 0)) return 0;
        if (__builtin_expect((uint64_t)voff + (uint64_t)vlen > (uint64_t)ab_len
            || (uint64_t)ugoff + (uint64_t)width > (uint64_t)vlen
            || (uint64_t)voff + (uint64_t)ugoff + (uint64_t)width > (uint64_t)ab_ept_len, 0)) {
            return 0;
        }
        int le = 0;
        if (width > 1u && slow_argc >= 2u) {
            uint64_t lev = slow_args[1];
            if (lev == ETAG_TRUE) le = 1;
            else if (lev != ETAG_FALSE && lev != ETAG_UNDEFINED) return 0;
        }
        const uint8_t *cell_p = ab_dp + voff + ugoff;
        double dv = 0.0;
        if (k == 6u) {
            uint32_t raw; memcpy(&raw, cell_p, 4);
            if (!le) raw = __builtin_bswap32(raw);
            float fv; memcpy(&fv, &raw, 4);
            dv = (double)fv;
        } else if (k == 5u) {
            uint32_t raw; memcpy(&raw, cell_p, 4);
            if (!le) raw = __builtin_bswap32(raw);
            dv = (double)raw;
        } else if (k == 4u) {
            uint32_t raw; memcpy(&raw, cell_p, 4);
            if (!le) raw = __builtin_bswap32(raw);
            dv = (double)(int32_t)raw;
        } else if (k == 0u) {
            dv = (double)(int8_t)cell_p[0];
        } else if (k == 1u) {
            dv = (double)cell_p[0];
        } else if (k <= 3u) {
            uint16_t raw; memcpy(&raw, cell_p, 2);
            if (!le) raw = __builtin_bswap16(raw);
            dv = (k == 2u) ? (double)(int16_t)raw : (double)raw;
        } else {
            uint64_t raw; memcpy(&raw, cell_p, 8);
            if (!le) raw = __builtin_bswap64(raw);
            memcpy(&dv, &raw, 8);
        }
        *out_res = f64_to_u64(dv);
        return 1;
    } else if (slow_argc >= 2u && slow_args[1] < FIRST_TAG_BITS) {
        uint8_t *ab_dp; uint32_t ab_ept_len;
        if (__builtin_expect(!ept_resolve_buffer_rw(vm, ab_h, &ab_dp, &ab_ept_len), 0)) return 0;
        if (__builtin_expect((uint64_t)voff + (uint64_t)vlen > (uint64_t)ab_len
            || (uint64_t)ugoff + (uint64_t)width > (uint64_t)vlen
            || (uint64_t)voff + (uint64_t)ugoff + (uint64_t)width > (uint64_t)ab_ept_len, 0)) {
            return 0;
        }
        int le = 0;
        if (width > 1u && slow_argc >= 3u) {
            uint64_t lev = slow_args[2];
            if (lev == ETAG_TRUE) le = 1;
            else if (lev != ETAG_FALSE && lev != ETAG_UNDEFINED) return 0;
        }
        uint8_t *cell_p = ab_dp + voff + ugoff;
        double sv_d = u64_to_f64(slow_args[1]);
        if (k == 6u) {
            float fv = (float)sv_d;
            uint32_t raw; memcpy(&raw, &fv, 4);
            if (!le) raw = __builtin_bswap32(raw);
            memcpy(cell_p, &raw, 4);
        } else if (k <= 1u) {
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
    return 0;
}

extern int ibex_try_add_str_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t a,
    uint64_t b,
    uint64_t *out_val
);

extern int ibex_try_regexp_lit_test_fast(
    const VmState *vm,
    const uint8_t *cage,
    uint64_t pat_v,
    uint64_t flg_v,
    uint64_t inp_v,
    uint64_t *out_val
);

extern int ibex_try_new_rest_array_fast(
    VmState *vm,
    uint8_t *cage,
    const CallFrame *fp,
    uint32_t start,
    uint64_t *out_val
);

extern int ibex_try_call_builtin_extra(
    VmState *vm,
    uint8_t *cage,
    uint32_t bid,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_val
);
int ibex_try_ta_fill_zero_fast(
    const VmState *vm,
    const uint8_t *cage,
    uint64_t this_v,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_res
);
int ibex_try_put_arr_append(
    VmState *vm,
    uint8_t *cage,
    uint32_t arr_off,
    uint8_t *obj,
    uint32_t meta,
    uint32_t len,
    uint64_t vv
);

/* Parse canonical 1-byte ASCII non-negative array index ("0", "1".."9999999"). */
IBEX_ALWAYS_INLINE int parse_ascii_arr_idx(
    const VmState *vm,
    const uint8_t *cage,
    uint64_t kv,
    uint32_t *out_idx
) {
    const uint8_t *sc = cage + (uint32_t)kv;
    uint32_t sm; memcpy(&sm, sc, 4);
    const uint8_t *sd; uint32_t sl, sb;
    if ((sm & FLAG_TWO_BYTE) != 0u || !str_raw_view(vm, cage, sc, sm, &sd, &sl, &sb) || sl == 0u || sl > 7u) {
        return 0;
    }
    uint8_t c0 = sd[0];
    if (c0 < (uint8_t)'0' || c0 > (uint8_t)'9') return 0;
    if (sl == 1u) { *out_idx = (uint32_t)(c0 - (uint8_t)'0'); return 1; }
    if (c0 == (uint8_t)'0') return 0;
    uint32_t v = (uint32_t)(c0 - (uint8_t)'0');
    for (uint32_t _i = 1u; _i < sl; _i++) {
        uint8_t c = sd[_i];
        if (c < (uint8_t)'0' || c > (uint8_t)'9') return 0;
        v = v * 10u + (uint32_t)(c - (uint8_t)'0');
    }
    *out_idx = v;
    return 1;
}

IBEX_ALWAYS_INLINE int inline_short_ascii_concat(
    VmState *vm,
    uint8_t *cage,
    uint64_t a,
    uint64_t b,
    uint64_t *out_val
) {
    if (__builtin_expect(vm->gc_stress != 0u, 0)) return 0;
    if (((a & PTAG_MASK) != PTAG_STRING) & ((b & PTAG_MASK) != PTAG_STRING)) return 0;
    return ibex_try_add_str_fast(vm, cage, a, b, out_val);
}

#endif /* IBEX_DISPATCH_FAST_INLINE_H */
