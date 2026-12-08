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
    uint32_t bid = (uint32_t)(nhdr >> 32);
    if (__builtin_expect(bid == 7u, 1)) {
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
    } else if ((bid == 95u || bid == 96u) && (a0 < FIRST_TAG_BITS) & (a1 < FIRST_TAG_BITS)) {
        /* @ref LLP 0007.023#24-aot-inline_prim_to_f64--inline-mathminmax--density-weighted---aot-select-auto-num_optrs-emitrs-dispatch_fast_inlineh-selectrs — inline AOT 2-arg Math.min/max */
        double x = u64_to_f64(a0), y = u64_to_f64(a1);
        if (__builtin_expect((x == x) & (y == y), 1)) {
            double r = (bid == 95u)
                ? ((x < y || (x == 0.0 && y == 0.0 && signbit(x))) ? x : y)
                : ((x > y || (x == 0.0 && y == 0.0 && !signbit(x))) ? x : y);
            *out_res = f64_to_u64(r);
            return 1;
        }
        *out_res = f64_to_u64(NAN);
        return 1;
    }
    uint64_t ca[2] = { a0, a1 };
    return ibex_try_call_native_or_cap_fast(vm, cage, cv, tv, ca, 2u, out_res);
}

IBEX_ALWAYS_INLINE int ibex_aot_call_leaf_3(
    VmState *vm, uint8_t *cage, uint64_t cv, uint64_t tv, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t *out_res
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
    } else if ((bid == 95u || bid == 96u) && (a0 < FIRST_TAG_BITS) & (a1 < FIRST_TAG_BITS) & (a2 < FIRST_TAG_BITS)) {
        /* @ref LLP 0007.023#24-aot-inline_prim_to_f64--inline-mathminmax--density-weighted---aot-select-auto-num_optrs-emitrs-dispatch_fast_inlineh-selectrs — inline AOT 3-arg Math.min/max */
        double x = u64_to_f64(a0), y = u64_to_f64(a1), z = u64_to_f64(a2);
        if (__builtin_expect((x == x) & (y == y) & (z == z), 1)) {
            double r;
            if (bid == 95u) {
                r = (x < y || (x == 0.0 && y == 0.0 && signbit(x))) ? x : y;
                r = (r < z || (r == 0.0 && z == 0.0 && signbit(r))) ? r : z;
            } else {
                r = (x > y || (x == 0.0 && y == 0.0 && !signbit(x))) ? x : y;
                r = (r > z || (r == 0.0 && z == 0.0 && !signbit(r))) ? r : z;
            }
            *out_res = f64_to_u64(r);
            return 1;
        }
        *out_res = f64_to_u64(NAN);
        return 1;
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
            float fv = f64_to_f32_safe(sv_d);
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

/* Shared fast path for ArrayCell PutByVal on SmallValueArray storage (ek == 1 or ek == 2, idx < len).
 * Caller already checked: (meta & (FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) == 0u and st_off != 0u.
 * For ek == 2 (HoleyValues), overwriting an existing non-hole slot is always safe; filling a hole
 * or advancing sv_len up to idx + 1 within sv_cap is gated on clean Array.prototype epoch + proto. */
static inline int inline_arr_sv_put_fast(
    VmState *vm,
    uint8_t *cage,
    const uint8_t *obj,
    uint16_t ek,
    uint32_t st_off,
    uint32_t idx,
    uint64_t vv
) {
    uint8_t *sva = cage + st_off;
    uint32_t sc, sl;
    memcpy(&sc, sva + 4, 4);
    memcpy(&sl, sva + 8, 4);
    if (__builtin_expect(idx >= sc, 0)) return 0;
    if (ek == 1u) {
        if (__builtin_expect(idx >= sl, 0)) return 0;
    } else if (ek == 2u) {
        int present = 0;
        if (idx < sl) {
            uint32_t cur;
            memcpy(&cur, sva + 16 + (size_t)idx * 4u, 4);
            present = (cur != SV_EMPTY);
        }
        if (!present) {
            if (__builtin_expect(vm->array_push_clean_epoch != vm->proto_epoch, 0)) return 0;
            uint32_t aproto; memcpy(&aproto, obj + 8, 4);
            if (__builtin_expect(aproto != vm->array_proto, 0)) return 0;
        }
    } else {
        return 0;
    }
    uint32_t sv;
    if (__builtin_expect(!try_pack_sv_fast(vm, cage, vv, &sv), 0)) return 0;
    if (__builtin_expect(idx >= sl, 0)) {
        for (uint32_t h = sl; h < idx; h++) {
            uint32_t emp = SV_EMPTY;
            memcpy(sva + 16 + (size_t)h * 4u, &emp, 4);
        }
        uint32_t nl = idx + 1u;
        memcpy(sva + 8, &nl, 4);
    }
    memcpy(sva + 16 + (size_t)idx * 4u, &sv, 4);
    check_write_barrier(vm, cage, st_off, sv);
    return 1;
}

/* Content-based hash slot for string-keyed by_val_get / by_val_put caches so dynamically
 * sliced/allocated Latin-1 key strings (<= 64 bytes) share the same bucket as interned keys. */
static inline uint32_t inline_by_val_str_slot(
    const VmState *vm,
    uint8_t *cage,
    uint32_t sh,
    uint32_t kptr
) {
    uint8_t *ks = cage + kptr;
    uint32_t km; memcpy(&km, ks, 4);
    uint32_t kh;
    if (__builtin_expect((km & FLAG_TWO_BYTE) == 0u, 1)) {
        uint32_t ch; memcpy(&ch, ks + 8, 4);
        if (__builtin_expect(ch != 0u, 1)) {
            kh = ch;
        } else if (__builtin_expect((km & 0xffu) == CELL_STRING_INLINE, 1)) {
            uint32_t blen; memcpy(&blen, ks + 12, 4);
            if (blen <= 64u) {
                uint32_t h = 0x811c9dc5u;
                const uint8_t *kd = ks + 16;
                for (uint32_t i = 0u; i < blen; i++) { h ^= (uint32_t)kd[i]; h *= 0x01000193u; }
                kh = h;
                if ((km & FLAG_COW) == 0u && kptr >= vm->nursery_start) memcpy(ks + 8, &kh, 4);
            } else {
                kh = (kptr >> 3) ^ kptr;
            }
        } else {
            const uint8_t *kd; uint32_t ku, kb;
            if (str_raw_view(vm, cage, ks, km, &kd, &ku, &kb) && kb <= 64u) {
                uint32_t h = 0x811c9dc5u;
                for (uint32_t i = 0u; i < kb; i++) { h ^= (uint32_t)kd[i]; h *= 0x01000193u; }
                kh = h;
            } else {
                kh = (kptr >> 3) ^ kptr;
            }
        }
    } else {
        kh = (kptr >> 3) ^ kptr;
    }
    return ((sh * 2654435761u) ^ (kh * 40503u)) & 4095u;
}

static inline int inline_by_val_str_eq(
    const VmState *vm,
    const uint8_t *cage,
    uint32_t cached_ptr,
    uint32_t kptr
) {
    if (__builtin_expect(cached_ptr == kptr, 1)) return 1;
    if (__builtin_expect((cached_ptr & 0x80000000u) != 0u || cached_ptr == 0u, 0)) return 0;
    const uint8_t *s1 = cage + cached_ptr, *s2 = cage + kptr;
    uint32_t m1, m2; memcpy(&m1, s1, 4); memcpy(&m2, s2, 4);
    if (__builtin_expect(((m1 | m2) & FLAG_TWO_BYTE) != 0u, 0)) return 0;
    const uint8_t *p1, *p2; uint32_t u1, u2, b1, b2;
    if (!str_raw_view(vm, cage, s1, m1, &p1, &u1, &b1)) return 0;
    if (!str_raw_view(vm, cage, s2, m2, &p2, &u2, &b2)) return 0;
    return b1 == b2 && (b1 == 0u || memcmp(p1, p2, b1) == 0);
}

/* @ref LLP 0007.016#25-2-way-dict-aware--proto-aware-by_val_getby_val_put--reflectget-c-fast-path-dispatch_fast_inlineh-dispatch_objincc-dispatch_nativec-dispatch_collc-dispatch_fast_extrac-emit_icrs-pic_cachers-slowrs-proxyrs-shapers-descriptorrs-objectrs — 512x2-way by_val lookup + PIC_PROTO_INLINE read */
static inline const ByValEntry *inline_by_val_lookup_2way(
    const VmState *vm,
    uint8_t *cage,
    const ByValEntry *table,
    uint32_t sh,
    uint32_t kptr
) {
    uint32_t base = inline_by_val_str_slot(vm, cage, sh, kptr) & 4094u;
    const ByValEntry *be = &table[base];
    if (__builtin_expect(be->shape_id == sh && inline_by_val_str_eq(vm, cage, be->key_str, kptr), 1)) return be;
    be++;
    if (__builtin_expect(be->shape_id == sh && inline_by_val_str_eq(vm, cage, be->key_str, kptr), 0)) return be;
    return NULL;
}

static inline int inline_by_val_get_read(
    const uint8_t *cage,
    const uint8_t *obj,
    uint32_t icap,
    const ByValEntry *be,
    uint64_t *out_val
) {
    uint32_t bk = be->slot_kind >> 24;
    if (__builtin_expect(bk == PIC_OWN_INLINE, 1)) {
        return inline_read_own_slot(cage, obj, icap, be->slot_kind & 0x00ffffffu, out_val);
    }
    if (bk == PIC_PROTO_INLINE) {
        uint32_t sv;
        memcpy(&sv, cage + be->new_shape_id + 16 + (size_t)(be->slot_kind & 0x00ffffffu) * 4u, 4);
        *out_val = unpack_sv(cage, sv);
        return 1;
    }
    if (bk == PIC_PROTO_OVERFLOW) {
        const uint8_t *holder = cage + be->new_shape_id;
        uint32_t hmeta; memcpy(&hmeta, holder, 4);
        return inline_read_own_slot(cage, holder, hmeta >> 16, be->slot_kind & 0x00ffffffu, out_val);
    }
    if (bk == PIC_ABSENT) {
        *out_val = ETAG_UNDEFINED;
        return 1;
    }
    return 0;
}

/* @ref LLP 0007.017#23-dict-shape-getbyidputbyid-numeric-objnum-by_val--symbol-op_put_by_val-shapers-slowrs-pic_cachers-dispatch_objincc-dispatchc-emit_icrs — 2-way raw-key lookup, by_val_put apply, and unified mega_put_key */
static inline const ByValEntry *inline_by_val_lookup_raw_2way(
    const ByValEntry *table,
    uint32_t sh,
    uint32_t key_raw
) {
    uint32_t base = ((sh * 2654435761u) ^ (((key_raw >> 3) ^ key_raw) * 40503u)) & 4094u;
    const ByValEntry *be = &table[base];
    if (__builtin_expect(be->shape_id == sh && be->key_str == key_raw, 1)) return be;
    be++;
    if (__builtin_expect(be->shape_id == sh && be->key_str == key_raw, 0)) return be;
    return NULL;
}

static inline int inline_by_val_put_apply(
    VmState *vm,
    uint8_t *cage,
    uint32_t obj_off,
    uint8_t *obj,
    uint32_t meta,
    const ByValEntry *be,
    uint64_t vv
) {
    uint32_t sk = be->slot_kind, slot = sk & 0x007fffffu, bkind = sk >> 24, sv;
    uint32_t icap = meta >> 16;
    if (__builtin_expect((meta & FLAG_FROZEN) != 0u, 0)) return 0;
    if (__builtin_expect(bkind == PIC_OWN_INLINE, 1)) {
        if (__builtin_expect(slot < icap, 1)) {
            if (!try_pack_sv_fast(vm, cage, vv, &sv)) return 0;
            memcpy(obj + 16 + (size_t)slot * 4u, &sv, 4);
            check_write_barrier(vm, cage, obj_off, sv);
            return 1;
        }
        uint32_t ov_off; memcpy(&ov_off, obj + 8, 4);
        if (ov_off != 0u) {
            uint32_t ov_len; memcpy(&ov_len, cage + ov_off + 8, 4);
            uint32_t ov_idx = slot - icap;
            if (ov_idx < ov_len && try_pack_sv_fast(vm, cage, vv, &sv)) {
                memcpy(cage + ov_off + 16 + (size_t)ov_idx * 4u, &sv, 4);
                check_write_barrier(vm, cage, ov_off, sv);
                return 1;
            }
        }
        return 0;
    }
    if (bkind == PIC_ADD_INLINE && slot < icap) {
        if (!try_pack_sv_fast(vm, cage, vv, &sv)) return 0;
        memcpy(obj + 16 + (size_t)slot * 4u, &sv, 4);
        memcpy(obj + 4, &be->new_shape_id, 4);
        check_write_barrier(vm, cage, obj_off, sv);
        return 1;
    }
    if (bkind == PIC_ADD_OVERFLOW) {
        return ibex_try_put_add_overflow(vm, cage, obj_off, obj, icap, slot, be->new_shape_id, vv);
    }
    return 0;
}

static inline int inline_mega_put_key(
    VmState *vm,
    uint8_t *cage,
    uint32_t obj_off,
    uint8_t *obj,
    uint32_t meta,
    uint32_t sh,
    uint32_t mkey,
    uint64_t vv
) {
    const MegaGetEntry *mp = &vm->mega_put[((sh * 2654435761u) ^ (mkey * 40503u)) & 1023u];
    if (__builtin_expect(mp->shape_id != sh || mp->mod_key != mkey, 0)) return 0;
    uint32_t kind = mp->kind_epoch & 0xffu, sl = mp->slot, icap = meta >> 16, sv;
    if (kind == PIC_OWN_INLINE || kind == PIC_OWN_OVERFLOW) {
        uint32_t rsl = (kind == PIC_OWN_INLINE) ? sl : (mp->aux_u32 + sl);
        if (!try_pack_sv_fast(vm, cage, vv, &sv)) return 0;
        if (rsl < icap) {
            memcpy(obj + 16 + (size_t)rsl * 4u, &sv, 4);
            check_write_barrier(vm, cage, obj_off, sv);
            return 1;
        }
        uint32_t ov_off; memcpy(&ov_off, obj + 8, 4);
        if (ov_off != 0u) {
            uint32_t ov_len; memcpy(&ov_len, cage + ov_off + 8, 4);
            if ((rsl - icap) < ov_len) {
                memcpy(cage + ov_off + 16 + (size_t)(rsl - icap) * 4u, &sv, 4);
                check_write_barrier(vm, cage, ov_off, sv);
                return 1;
            }
        }
    } else if (kind == PIC_ADD_INLINE && sl < icap
        && (mp->kind_epoch >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
        if (!try_pack_sv_fast(vm, cage, vv, &sv)) return 0;
        uint32_t nsh = mp->aux_u32;
        memcpy(obj + 16 + (size_t)sl * 4u, &sv, 4);
        memcpy(obj + 4, &nsh, 4);
        check_write_barrier(vm, cage, obj_off, sv);
        return 1;
    } else if (kind == PIC_ADD_OVERFLOW
        && (mp->kind_epoch >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
        return ibex_try_put_add_overflow(vm, cage, obj_off, obj, icap, sl, mp->aux_u32, vv);
    }
    return 0;
}

/* Format signed 32-bit integer into ASCII buffer (up to 11 bytes), returning byte length. */
static inline uint32_t inline_fmt_i32_ascii(int32_t v, uint8_t buf[12]) {
    uint8_t tmp[12];
    uint32_t n = 0u, neg = 0u;
    uint32_t u;
    if (v < 0) { neg = 1u; u = (uint32_t)(-(int64_t)v); }
    else { u = (uint32_t)v; }
    do { tmp[n++] = (uint8_t)('0' + (u % 10u)); u /= 10u; } while (u != 0u);
    uint32_t pos = 0u;
    if (neg) buf[pos++] = (uint8_t)'-';
    while (n > 0u) buf[pos++] = tmp[--n];
    return pos;
}

/* C nursery fast path for String(x) (BuiltinId 60, non-construct call). */
static inline int inline_try_string_ctor_fast(
    VmState *vm,
    uint8_t *cage,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_res
) {
    if (argc == 0u) {
        if (!vm->gc_stress && vm->nursery_end >= vm->nursery_ptr && vm->nursery_end - vm->nursery_ptr >= 16u) {
            uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + 16u;
            uint64_t h0 = (uint64_t)CELL_STRING_INLINE, h1 = 0ull;
            memcpy(cage + off, &h0, 8); memcpy(cage + off + 8, &h1, 8);
            *out_res = PTAG_STRING | (uint64_t)off;
            return 1;
        }
        return 0;
    }
    uint64_t a0 = args[0];
    if ((a0 & PTAG_MASK) == PTAG_STRING) { *out_res = a0; return 1; }
    if (vm->gc_stress) return 0;
    uint8_t buf[12];
    const uint8_t *src = NULL;
    uint32_t len = 0u;
    if (a0 < FIRST_TAG_BITS) {
        double d = u64_to_f64(a0);
        if (d >= -2147483647.0 && d <= 2147483647.0) {
            int32_t iv = (int32_t)d;
            if ((double)iv == d) {
                len = inline_fmt_i32_ascii(iv, buf);
                if (len == 1u && vm->ascii_chars[buf[0]] != 0u) {
                    *out_res = PTAG_STRING | (uint64_t)vm->ascii_chars[buf[0]];
                    return 1;
                }
                src = buf;
            }
        }
    } else if (a0 == ETAG_TRUE) { src = (const uint8_t *)"true"; len = 4u; }
    else if (a0 == ETAG_FALSE) { src = (const uint8_t *)"false"; len = 5u; }
    else if (a0 == ETAG_NULL) { src = (const uint8_t *)"null"; len = 4u; }
    else if (a0 == ETAG_UNDEFINED) { src = (const uint8_t *)"undefined"; len = 9u; }
    if (src == NULL) return 0;
    uint32_t sz = (16u + len + 7u) & ~7u;
    if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < sz) return 0;
    uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + sz;
    uint8_t *dst = cage + off;
    uint64_t h0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)len << 32);
    uint64_t h1 = (uint64_t)len << 32;
    uint64_t z = 0ull;
    memcpy(dst + sz - 8u, &z, 8);
    memcpy(dst, &h0, 8); memcpy(dst + 8, &h1, 8);
    memcpy(dst + 16, src, len);
    *out_res = PTAG_STRING | (uint64_t)off;
    return 1;
}

/* C nursery fast path for Array(n) / new Array(n) when 0 <= n <= 64. */
static inline int inline_try_array_ctor_fast(
    VmState *vm,
    uint8_t *cage,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_res
) {
    if (vm->gc_stress || argc != 1u || args[0] >= FIRST_TAG_BITS) return 0;
    double d = u64_to_f64(args[0]);
    if (!(d >= 0.0 && d <= 64.0)) return 0;
    uint32_t n = (uint32_t)d;
    if ((double)n != d) return 0;
    uint32_t cap = (n < 4u) ? 4u : n;
    uint32_t sva_sz = (16u + cap * 4u + 7u) & ~7u;
    uint32_t total_sz = sva_sz + 24u;
    if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < total_sz) return 0;
    uint32_t sva_off = vm->nursery_ptr;
    uint32_t arr_off = sva_off + sva_sz;
    vm->nursery_ptr = arr_off + 24u;
    uint8_t *sva = cage + sva_off;
    uint64_t sw0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)cap << 32), sw1 = 0ull;
    memcpy(sva, &sw0, 8); memcpy(sva + 8, &sw1, 8);
    uint32_t *slots = (uint32_t *)(sva + 16);
    for (uint32_t i = 0u; i < cap; i++) slots[i] = SV_EMPTY;
    uint8_t *ar = cage + arr_off;
    uint32_t ar_meta = CELL_ARRAY | (2u << 16);
    uint32_t aproto = vm->array_proto, zero = 0u, esh = vm->empty_shape_id;
    memcpy(ar, &ar_meta, 4); memcpy(ar + 4, &n, 4);
    memcpy(ar + 8, &aproto, 4); memcpy(ar + 12, &sva_off, 4);
    memcpy(ar + 16, &zero, 4); memcpy(ar + 20, &esh, 4);
    *out_res = PTAG_OBJECT | (uint64_t)arr_off;
    return 1;
}

/* C nursery fast path for Latin-1 String.prototype.split(sep):
 * - 1-char or 2-char Latin-1 string delimiter (e.g. '.', ' ', '||')
 * - ClassRun RegExp delimiter (fe->kind == 7u, e.g. /\s+/) when fuel is unlimited and RegExp.prototype is clean.
 * Handles up to 64 pieces and inputs <= 1024 bytes. */
static inline int inline_try_str_split_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t tv,
    uint64_t a0,
    uint64_t *out_res
) {
    if (vm->gc_stress || (tv & PTAG_MASK) != PTAG_STRING) return 0;
    const uint8_t *sc = cage + (uint32_t)tv;
    uint32_t sm; memcpy(&sm, sc, 4);
    if ((sm & FLAG_TWO_BYTE) != 0u) return 0;
    const uint8_t *sd; uint32_t su, sb;
    if (!str_raw_view(vm, cage, sc, sm, &sd, &su, &sb) || sb > 1024u) return 0;
    uint32_t starts[64], lens[64], count = 0u, str_bytes_need = 0u;
    if ((a0 & PTAG_MASK) == PTAG_STRING) {
        const uint8_t *dc = cage + (uint32_t)a0;
        uint32_t dm; memcpy(&dm, dc, 4);
        if ((dm & FLAG_TWO_BYTE) != 0u) return 0;
        const uint8_t *dd; uint32_t du, db;
        if (!str_raw_view(vm, cage, dc, dm, &dd, &du, &db)) return 0;
        if (db == 1u) {
            uint8_t sep = dd[0];
            uint32_t cur = 0u;
            for (uint32_t i = 0u; i <= sb; i++) {
                if (i == sb || sd[i] == sep) {
                    if (count >= 64u) return 0;
                    uint32_t plen = i - cur;
                    starts[count] = cur; lens[count] = plen;
                    if (!(plen == 1u && sd[cur] < 128u && vm->ascii_chars[sd[cur]] != 0u)) {
                        str_bytes_need += (16u + plen + 7u) & ~7u;
                    }
                    count++;
                    cur = i + 1u;
                }
            }
        } else if (db == 2u) {
            uint8_t d0 = dd[0], d1 = dd[1];
            uint32_t cur = 0u, i = 0u;
            while (i + 1u < sb) {
                if (sd[i] == d0 && sd[i + 1u] == d1) {
                    if (count >= 64u) return 0;
                    uint32_t plen = i - cur;
                    starts[count] = cur; lens[count] = plen;
                    if (!(plen == 1u && sd[cur] < 128u && vm->ascii_chars[sd[cur]] != 0u)) {
                        str_bytes_need += (16u + plen + 7u) & ~7u;
                    }
                    count++;
                    i += 2u; cur = i;
                } else {
                    i++;
                }
            }
            if (count >= 64u) return 0;
            uint32_t plen = sb - cur;
            starts[count] = cur; lens[count] = plen;
            if (!(plen == 1u && sd[cur] < 128u && vm->ascii_chars[sd[cur]] != 0u)) {
                str_bytes_need += (16u + plen + 7u) & ~7u;
            }
            count++;
        } else {
            return 0;
        }
    } else if ((a0 & PTAG_MASK) == PTAG_OBJECT
        && vm->fuel_remaining_u64 == UINT64_MAX
        && vm->regexp_replace_valid_epoch == vm->proto_epoch) {
        const uint8_t *re = cage + (uint32_t)a0;
        uint64_t rhdr; memcpy(&rhdr, re, 8);
        uint32_t rproto, rflags, rprops;
        memcpy(&rproto, re + 8, 4); memcpy(&rflags, re + 16, 4); memcpy(&rprops, re + 24, 4);
        uint32_t cid = (uint32_t)(rhdr >> 32);
        if (((uint32_t)rhdr & 0xffu) != CELL_REGEXP || rproto != vm->regexp_proto || rprops != 0u
            || (rflags & (1u | 32u)) != 0u || cid >= vm->num_regexp_fast) return 0;
        const RegExpFastEntry *fe = &vm->regexp_fast[cid];
        if (fe->kind != 7u) return 0;
        uint64_t m0 = fe->mask_lo, m1 = fe->mask_hi;
        uint32_t bail = fe->aux;
        uint32_t cur = 0u, pos = 0u;
        while (pos < sb) {
            uint8_t ch = sd[pos];
            if (ch >= 128u) { if (bail) return 0; pos++; continue; }
            uint64_t m = (ch < 64u) ? m0 : m1;
            if ((m >> (ch & 63u)) & 1ull) {
                if (count >= 64u) return 0;
                uint32_t plen = pos - cur;
                starts[count] = cur; lens[count] = plen;
                if (!(plen == 1u && sd[cur] < 128u && vm->ascii_chars[sd[cur]] != 0u)) {
                    str_bytes_need += (16u + plen + 7u) & ~7u;
                }
                count++;
                pos++;
                while (pos < sb) {
                    uint8_t c2 = sd[pos];
                    if (c2 >= 128u) { if (bail) return 0; break; }
                    uint64_t mm = (c2 < 64u) ? m0 : m1;
                    if (!((mm >> (c2 & 63u)) & 1ull)) break;
                    pos++;
                }
                cur = pos;
            } else {
                pos++;
            }
        }
        if (count >= 64u) return 0;
        uint32_t plen = sb - cur;
        starts[count] = cur; lens[count] = plen;
        if (!(plen == 1u && sd[cur] < 128u && vm->ascii_chars[sd[cur]] != 0u)) {
            str_bytes_need += (16u + plen + 7u) & ~7u;
        }
        count++;
    } else {
        return 0;
    }
    uint32_t cap = (count < 4u) ? 4u : count;
    uint32_t sva_sz = (16u + cap * 4u + 7u) & ~7u;
    uint32_t total_sz = str_bytes_need + sva_sz + 24u;
    if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < total_sz) return 0;
    uint32_t p_offs[64];
    for (uint32_t k = 0u; k < count; k++) {
        uint32_t plen = lens[k], pst = starts[k];
        if (plen == 1u && sd[pst] < 128u && vm->ascii_chars[sd[pst]] != 0u) {
            p_offs[k] = vm->ascii_chars[sd[pst]];
        } else {
            uint32_t sz = (16u + plen + 7u) & ~7u;
            uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + sz;
            uint8_t *dst = cage + off;
            uint64_t h0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)plen << 32);
            uint64_t h1 = (uint64_t)plen << 32;
            uint64_t z = 0ull;
            memcpy(dst + sz - 8u, &z, 8);
            memcpy(dst, &h0, 8); memcpy(dst + 8, &h1, 8);
            if (plen > 0u) memcpy(dst + 16, sd + pst, plen);
            p_offs[k] = off;
        }
    }
    uint32_t sva_off = vm->nursery_ptr;
    uint32_t arr_off = sva_off + sva_sz;
    vm->nursery_ptr = arr_off + 24u;
    uint8_t *sva = cage + sva_off;
    uint64_t sw0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)cap << 32), sw1 = (uint64_t)count;
    memcpy(sva, &sw0, 8); memcpy(sva + 8, &sw1, 8);
    uint32_t *slots = (uint32_t *)(sva + 16);
    for (uint32_t k = 0u; k < count; k++) slots[k] = p_offs[k] | STAG_STRING;
    for (uint32_t k = count; k < cap; k++) slots[k] = SV_EMPTY;
    uint8_t *ar = cage + arr_off;
    uint32_t ar_meta = CELL_ARRAY | (1u << 16);
    uint32_t aproto = vm->array_proto, zero = 0u, esh = vm->empty_shape_id;
    memcpy(ar, &ar_meta, 4); memcpy(ar + 4, &count, 4);
    memcpy(ar + 8, &aproto, 4); memcpy(ar + 12, &sva_off, 4);
    memcpy(ar + 16, &zero, 4); memcpy(ar + 20, &esh, 4);
    *out_res = PTAG_OBJECT | (uint64_t)arr_off;
    return 1;
}

IBEX_ALWAYS_INLINE int inline_try_call_super_get_proto(
    const uint8_t *cage,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_val
) {
    if (argc != 2u || args[1] != ETAG_UNDEFINED || (args[0] & PTAG_MASK) != PTAG_OBJECT) return 0;
    const uint8_t *o = cage + (uint32_t)args[0];
    uint32_t ometa; memcpy(&ometa, o, 4);
    uint32_t okind = ometa & 0xffu;
    if (okind == CELL_OBJECT) {
        uint32_t pr; memcpy(&pr, o + 12, 4);
        *out_val = (pr == 0u) ? ETAG_NULL : (PTAG_OBJECT | (uint64_t)pr);
        return 1;
    }
    if (okind == CELL_ARRAY || okind == CELL_CLOSURE) {
        uint32_t pr; memcpy(&pr, o + 8, 4);
        *out_val = (pr == 0u) ? ETAG_NULL : (PTAG_OBJECT | (uint64_t)pr);
        return 1;
    }
    return 0;
}

IBEX_ALWAYS_INLINE int inline_try_reflect_get_fast(
    const VmState *vm,
    uint8_t *cage,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_val
) {
    if (argc < 2u || (args[0] & PTAG_MASK) != PTAG_OBJECT || (args[1] & PTAG_MASK) != PTAG_STRING) return 0;
    const uint8_t *o = cage + (uint32_t)args[0];
    uint64_t ohdr; memcpy(&ohdr, o, 8);
    uint32_t meta = (uint32_t)ohdr;
    if ((meta & 0xffu) != CELL_OBJECT) return 0;
    uint32_t sh = (uint32_t)(ohdr >> 32), kp = (uint32_t)args[1];
    const ByValEntry *be = inline_by_val_lookup_2way(vm, cage, vm->by_val_get, sh, kp);
    return (be != NULL) ? inline_by_val_get_read(cage, o, meta >> 16, be, out_val) : 0;
}

/* Wave 18 out-of-line C fast paths (`dispatch_fast_w18.c`). */
extern int ibex_try_setter_entry(
    const VmState *vm,
    const uint8_t *cage,
    const uint8_t *obj,
    const PicEntry *e,
    uint64_t *out_setter
) IBEX_COLD;
extern int ibex_try_push_setter_frame(
    VmState *vm,
    const uint8_t *cage,
    CallFrame *fp,
    uint64_t *regs,
    Pic4 *ics,
    const uint8_t *ret_ip,
    uint64_t setter_v,
    uint64_t this_v,
    uint64_t arg_v,
    CallFrame **out_nxt,
    const uint8_t **out_code
) IBEX_COLD;
extern int ibex_try_apply_from_char_code_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t target,
    uint64_t arg_list,
    uint64_t *out_res
) IBEX_COLD;
extern int ibex_try_await_promise_pending_fast(
    VmState *vm,
    uint8_t *cage,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_val
) IBEX_COLD;
extern int ibex_try_coll_grow_and_insert_fast(
    VmState *vm,
    uint8_t *cage,
    uint32_t col_off,
    uint32_t is_map,
    uint32_t key_sv,
    uint32_t val_sv,
    uint32_t khash
) IBEX_COLD;
extern int ibex_try_new_set_from_array_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t arg0,
    uint64_t *out_res
) IBEX_COLD;
extern int ibex_try_new_map_from_array_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t arg0,
    uint64_t *out_res
) IBEX_COLD;
extern int ibex_try_ta_fill_byte_fast(
    const VmState *vm,
    const uint8_t *cage,
    uint64_t this_v,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_res
) IBEX_COLD;
extern int ibex_try_proxy_set_fast(
    VmState *vm, uint8_t *cage, CallFrame *fp, const uint8_t *ret_ip,
    uint64_t proxy_v, uint64_t key_v, uint64_t val_v, uint32_t *io_budget
) IBEX_COLD;
extern int ibex_try_array_sort_fast(
    VmState *vm, uint8_t *cage, CallFrame *fp, const uint8_t *ret_ip,
    uint64_t arr_v, const uint64_t *args, uint32_t argc, uint32_t *io_budget, uint64_t *out_res
) IBEX_COLD;
extern int ibex_try_bound_promise_resolve_fast(
    VmState *vm,
    uint8_t *cage,
    uint32_t p_off,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_res
) IBEX_COLD;
extern int ibex_try_object_rest_fast(
    VmState *vm,
    uint8_t *cage,
    const uint64_t *args,
    uint32_t argc,
    uint64_t *out_res
) IBEX_COLD;
extern int ibex_try_set_generator_proto_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t iter_v,
    uint64_t callee_v,
    uint64_t *out_res
) IBEX_COLD;

/* @ref LLP 0007.022#24-fast-booleannull-tonumber-in-num_binop--op_add--inline-mathminmax-dispatchc-dispatch_arithincc — shared primitive bool/null/undefined ToNumber */
/* @ref LLP 0007.023#24-aot-inline_prim_to_f64--inline-mathminmax--density-weighted---aot-select-auto-num_optrs-emitrs-dispatch_fast_inlineh-selectrs — shared with ibex-aot */
static inline int inline_prim_to_f64(uint64_t v, double *out) {
    if (v < FIRST_TAG_BITS) { *out = u64_to_f64(v); return 1; }
    if (v == ETAG_FALSE || v == ETAG_NULL) { *out = 0.0; return 1; }
    if (v == ETAG_TRUE) { *out = 1.0; return 1; }
    if (v == ETAG_UNDEFINED) { *out = NAN; return 1; }
    return 0;
}

/* Pure-C dense-array own-index fast check for OP_IN (returns 1 if definitely present, 0 to fall back). */
static inline int inline_in_dense_array(
    const VmState *vm,
    const uint8_t *cage,
    uint64_t kv,
    uint64_t ov
) {
    if (__builtin_expect((ov & PTAG_MASK) == PTAG_OBJECT && kv < UINT64_C(0x41e0000000000000), 1)) {
        double kd = u64_to_f64(kv);
        if (__builtin_expect(kd >= 0.0, 1)) {
            uint32_t ki = (uint32_t)kd;
            if (__builtin_expect((double)ki == kd, 1)) {
                const uint8_t *ao = cage + (uint32_t)ov;
                uint64_t ahdr; memcpy(&ahdr, ao, 8);
                uint32_t ameta = (uint32_t)ahdr, alen = (uint32_t)(ahdr >> 32), aek = ameta >> 16;
                uint32_t aproto, ast_off, aprops;
                memcpy(&aproto, ao + 8, 4); memcpy(&ast_off, ao + 12, 4); memcpy(&aprops, ao + 16, 4);
                if (__builtin_expect((ameta & (0xffu | FLAG_ARRAY_HAS_INDEX_PROPS)) == CELL_ARRAY
                    && aek <= 1u && aprops == 0u && aproto == vm->array_proto && ast_off != 0u && ki < alen, 1)) {
                    uint32_t st_len; memcpy(&st_len, cage + ast_off + 8, 4);
                    if (__builtin_expect(ki < st_len, 1)) {
                        if (aek == 0u) return 1;
                        uint32_t sv; memcpy(&sv, cage + ast_off + 16 + (size_t)ki * 4u, 4);
                        if (__builtin_expect(sv != SV_EMPTY, 1)) return 1;
                    }
                }
            }
        }
    }
    return 0;
}

/* `JTypeOf` test: does `typeof v` match tag `t` (`ibex_bc::spec::TYPEOF_TAG_*`, bit 7 negates)? */
IBEX_ALWAYS_INLINE uint32_t inline_typeof_matches(const VmState *vm, const uint8_t *cage, uint64_t v, uint32_t t) {
    uint32_t idx;
    if (v < FIRST_TAG_BITS) idx = 3u;
    else if ((v & PTAG_MASK) == PTAG_STRING) idx = 4u;
    else if ((v & ETAG_MASK) == ETAG_BOOL) idx = 2u;
    else if (v == ETAG_UNDEFINED || v == ETAG_EMPTY) idx = 0u;
    else if (v == ETAG_NULL) idx = 9u; /* typeof "object", but not an Object */
    else if ((v & PTAG_MASK) == PTAG_OBJECT) {
        uint32_t meta; memcpy(&meta, cage + (uint32_t)v, 4);
        uint32_t k = meta & 0xffu;
        int is_fn = (k == CELL_CLOSURE) || (k == CELL_NATIVE_FN)
                  || (k == CELL_PROXY && (meta >> 16) != 0u)
                  || ((uint32_t)v == vm->function_proto);
        idx = is_fn ? 7u : 1u;
    } else if ((v & ETAG_MASK) == ETAG_SYMBOL) idx = 5u;
    else if ((v & PTAG_MASK) == PTAG_BIGINT) idx = 6u;
    else idx = 1u;
    uint32_t tag = t & 0x7fu;
    uint32_t hit = tag == 8u ? (idx == 1u || idx == 7u)
                 : tag == 1u ? (idx == 1u || idx == 9u)
                 : (idx == tag);
    return hit ^ (t >> 7);
}

extern int ibex_rt_instanceof_fast(
    const VmState *vm,
    const uint8_t *cage,
    uint64_t lhs,
    uint64_t rhs,
    uint32_t *out_res
);

#ifdef IBEX_SHARED_MEMORY
#include "dispatch_shared_mem.h"
#else
#define IBEX_INLINE_TA_GET_SHARED(vm, obj, tk, idx, out) 0
#define IBEX_INLINE_TA_PUT_SHARED(vm, obj, tk, idx, vv) 0
#endif
IBEX_ALWAYS_INLINE int inline_ta_get(const VmState *vm, const uint8_t *cage, const uint8_t *obj, uint32_t meta, uint32_t idx, uint64_t *out_val) {
    if (__builtin_expect((meta & FLAG_TA_AUTO_LEN) != 0u, 0)) return 0;
    uint32_t ab_off, byte_off, ta_h;
    memcpy(&ab_off, obj + 8, 4);
    memcpy(&byte_off, obj + 12, 4);
    memcpy(&ta_h, obj + 24, 4);
    if (__builtin_expect(ab_off == 0u || ta_h == 0u, 0)) return 0;
    const uint8_t *ab = cage + ab_off;
    uint32_t ab_meta, ab_h;
    memcpy(&ab_meta, ab, 4);
    memcpy(&ab_h, ab + 16, 4);
    if (__builtin_expect((ab_meta & 0xffu) != CELL_ARRAY_BUFFER || (ab_meta & FLAG_AB_RESIZABLE) != 0u || ab_h != ta_h, 0)) return 0;
    const uint8_t *buf_ptr; uint32_t buf_len;
    uint16_t tk = (uint16_t)(meta >> 16);
    if (__builtin_expect(!ept_resolve_buffer_ro(vm, ta_h, &buf_ptr, &buf_len) || byte_off > buf_len, 0))
        return IBEX_INLINE_TA_GET_SHARED(vm, obj, tk, idx, out_val);
    const uint8_t *dp = buf_ptr + byte_off;
    uint32_t avail_bytes = buf_len - byte_off;
    double dv;
    if (__builtin_expect(tk == 0u || tk == 2u, 1)) {
        if (__builtin_expect(idx >= avail_bytes, 0)) return 0;
        dv = (double)dp[idx];
    } else if (tk == 4u) {
        if (__builtin_expect((uint64_t)idx * 2u + 2u > (uint64_t)avail_bytes, 0)) return 0;
        uint16_t uv; memcpy(&uv, dp + (size_t)idx * 2u, 2); dv = (double)uv;
    } else if (tk == 6u) {
        if (__builtin_expect((uint64_t)idx * 4u + 4u > (uint64_t)avail_bytes, 0)) return 0;
        uint32_t uv; memcpy(&uv, dp + (size_t)idx * 4u, 4); dv = (double)uv;
    } else if (tk == 5u) {
        if (__builtin_expect((uint64_t)idx * 4u + 4u > (uint64_t)avail_bytes, 0)) return 0;
        int32_t iv; memcpy(&iv, dp + (size_t)idx * 4u, 4); dv = (double)iv;
    } else if (tk == 3u) {
        if (__builtin_expect((uint64_t)idx * 2u + 2u > (uint64_t)avail_bytes, 0)) return 0;
        int16_t iv; memcpy(&iv, dp + (size_t)idx * 2u, 2); dv = (double)iv;
    } else if (tk == 1u) {
        if (__builtin_expect(idx >= avail_bytes, 0)) return 0;
        dv = (double)(int8_t)dp[idx];
    } else if (tk == 7u) {
        if (__builtin_expect((uint64_t)idx * 4u + 4u > (uint64_t)avail_bytes, 0)) return 0;
        float fv; memcpy(&fv, dp + (size_t)idx * 4u, 4); *out_val = f64_to_u64((double)fv); return 1;
    } else if (tk == 8u) {
        if (__builtin_expect((uint64_t)idx * 8u + 8u > (uint64_t)avail_bytes, 0)) return 0;
        memcpy(&dv, dp + (size_t)idx * 8u, 8); *out_val = f64_to_u64(dv); return 1;
    } else { return 0; }
    uint64_t u; memcpy(&u, &dv, 8); *out_val = u; return 1;
}

IBEX_ALWAYS_INLINE int inline_ta_put(const VmState *vm, const uint8_t *cage, uint8_t *obj, uint32_t meta, uint32_t idx, uint64_t vv) {
    if (__builtin_expect((meta & (FLAG_FROZEN | FLAG_TA_AUTO_LEN)) != 0u || vv >= FIRST_TAG_BITS, 0)) return 0;
    uint32_t ab_off, byte_off, ta_h;
    memcpy(&ab_off, obj + 8, 4);
    memcpy(&byte_off, obj + 12, 4);
    memcpy(&ta_h, obj + 24, 4);
    if (__builtin_expect(ab_off == 0u || ta_h == 0u, 0)) return 0;
    const uint8_t *ab = cage + ab_off;
    uint32_t ab_meta, ab_h;
    memcpy(&ab_meta, ab, 4);
    memcpy(&ab_h, ab + 16, 4);
    if (__builtin_expect((ab_meta & 0xffu) != CELL_ARRAY_BUFFER || (ab_meta & FLAG_AB_RESIZABLE) != 0u || ab_h != ta_h, 0)) return 0;
    uint8_t *buf_ptr; uint32_t buf_len;
    uint16_t tk = (uint16_t)(meta >> 16);
    if (__builtin_expect(!ept_resolve_buffer_rw(vm, ta_h, &buf_ptr, &buf_len) || byte_off > buf_len, 0))
        return IBEX_INLINE_TA_PUT_SHARED(vm, obj, tk, idx, vv);
    uint8_t *dp = buf_ptr + byte_off;
    uint32_t avail_bytes = buf_len - byte_off;
    double dv = u64_to_f64(vv);
    if (__builtin_expect(tk == 0u, 1)) {
        if (__builtin_expect(idx >= avail_bytes, 0)) return 0;
        dp[idx] = (uint8_t)js_to_i32(dv); return 1;
    } else if (tk == 4u) {
        if (__builtin_expect((uint64_t)idx * 2u + 2u > (uint64_t)avail_bytes, 0)) return 0;
        uint16_t uv = (uint16_t)js_to_i32(dv); memcpy(dp + (size_t)idx * 2u, &uv, 2); return 1;
    } else if (tk == 5u) {
        if (__builtin_expect((uint64_t)idx * 4u + 4u > (uint64_t)avail_bytes, 0)) return 0;
        int32_t iv = js_to_i32(dv); memcpy(dp + (size_t)idx * 4u, &iv, 4); return 1;
    } else if (tk == 6u) {
        if (__builtin_expect((uint64_t)idx * 4u + 4u > (uint64_t)avail_bytes, 0)) return 0;
        uint32_t uv = (uint32_t)js_to_i32(dv); memcpy(dp + (size_t)idx * 4u, &uv, 4); return 1;
    } else if (tk == 3u) {
        if (__builtin_expect((uint64_t)idx * 2u + 2u > (uint64_t)avail_bytes, 0)) return 0;
        int16_t iv = (int16_t)js_to_i32(dv); memcpy(dp + (size_t)idx * 2u, &iv, 2); return 1;
    } else if (tk == 1u) {
        if (__builtin_expect(idx >= avail_bytes, 0)) return 0;
        dp[idx] = (uint8_t)(int8_t)js_to_i32(dv); return 1;
    } else if (tk == 2u) {
        if (__builtin_expect(idx >= avail_bytes, 0)) return 0;
        uint8_t cv;
        if (!(dv > 0.0)) cv = 0u;
        else if (dv >= 255.0) cv = 255u;
        else {
            double f = floor(dv), diff = dv - f;
            int iv = (int)f;
            if (diff > 0.5 || (diff == 0.5 && (iv & 1) != 0)) iv += 1;
            cv = (uint8_t)iv;
        }
        dp[idx] = cv;
        return 1;
    } else if (tk == 7u) {
        if (__builtin_expect((uint64_t)idx * 4u + 4u > (uint64_t)avail_bytes, 0)) return 0;
        float fv = f64_to_f32_safe(dv); memcpy(dp + (size_t)idx * 4u, &fv, 4); return 1;
    } else if (tk == 8u) {
        if (__builtin_expect((uint64_t)idx * 8u + 8u > (uint64_t)avail_bytes, 0)) return 0;
        memcpy(dp + (size_t)idx * 8u, &dv, 8); return 1;
    }
    return 0;
}

#endif /* IBEX_DISPATCH_FAST_INLINE_H */
