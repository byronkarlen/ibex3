/*
 * Wave 16 (LLP 0007.018) zero-GC-safepoint C fast paths:
 * - OP_ARRAY_PUSH nursery growth & PackedDouble->PackedValues transition
 * - PIC_ADD_OVERFLOW nursery growth
 * - String.prototype.valueOf(499), ArrayBuffer.isView(331), isFinite(6),
 *   Number(80), parseFloat(4), String.prototype.substr(569),
 *   String.prototype.lastIndexOf(290), global RegExp.prototype.test(172),
 *   dense Array.prototype.concat(46), and Reflect.apply(254)
 * Compiled alongside dispatch.c and linked by both the interpreter and ibex-aot.
 */

#include "dispatch_abi.h"
#include "dispatch_fast_inline.h"
#include <math.h>
#include <string.h>

extern int ibex_try_array_append_dense_array(
    VmState *vm,
    uint8_t *cage,
    uint64_t dst_v,
    uint64_t src_v,
    uint32_t *out_nlen
);

/* @ref LLP 0007.018#22-pic_add_overflow-dictoverflow-reflectget250--reflectapply254--op_array_push-nursery-growth-abirs-dispatch_abih-objectrs-dispatch_objincc-dispatch_fast_inlineh-dispatch_fast_extrac-dispatch_fast_w16c-pic_cachers-emit_icrs — OP_ARRAY_PUSH nursery growth & PackedDouble transition */
int ibex_try_array_push_grow_1(
    VmState *vm,
    uint8_t *cage,
    uint32_t arr_off,
    uint8_t *ar,
    uint32_t meta,
    uint32_t len,
    uint32_t st_off,
    uint64_t vv
) {
    if (__builtin_expect(vm->gc_stress != 0u || len >= 256u, 0)) return 0;
    uint16_t ek = (uint16_t)(meta >> 16);
    if (ek > 2u) return 0;
    uint32_t nl = len + 1u;
    if (st_off == 0u) {
        if (len != 0u) return 0;
        if (ek == 0u && vv < FIRST_TAG_BITS) {
            uint32_t sz = (16u + 4u * 8u + 7u) & ~7u;
            if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < sz) return 0;
            uint32_t noff = vm->nursery_ptr; vm->nursery_ptr = noff + sz;
            uint8_t *nst = cage + noff;
            uint64_t nh0 = (uint64_t)CELL_DOUBLE_ARRAY | (4ull << 32);
            uint64_t nh1 = 1ull;
            double dv = u64_to_f64(vv);
            memcpy(nst, &nh0, 8); memcpy(nst + 8, &nh1, 8); memcpy(nst + 16, &dv, 8);
            memcpy(ar + 4, &nl, 4); memcpy(ar + 12, &noff, 4);
            check_write_barrier(vm, cage, arr_off, noff);
            return 1;
        }
        uint32_t sv;
        if (!try_pack_sv_fast(vm, cage, vv, &sv)) return 0;
        uint32_t sz = (16u + 4u * 4u + 7u) & ~7u;
        if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < sz) return 0;
        uint32_t noff = vm->nursery_ptr; vm->nursery_ptr = noff + sz;
        uint8_t *nst = cage + noff;
        uint64_t nh0 = (uint64_t)CELL_SV_ARRAY | (4ull << 32);
        uint64_t nh1 = 1ull;
        memcpy(nst, &nh0, 8); memcpy(nst + 8, &nh1, 8);
        uint32_t emp = SV_EMPTY;
        memcpy(nst + 16, &sv, 4);
        memcpy(nst + 20, &emp, 4); memcpy(nst + 24, &emp, 4); memcpy(nst + 28, &emp, 4);
        uint32_t nmeta = (meta & 0xffffu) | ((ek == 2u ? 2u : 1u) << 16);
        memcpy(ar, &nmeta, 4); memcpy(ar + 4, &nl, 4); memcpy(ar + 12, &noff, 4);
        check_write_barrier(vm, cage, arr_off, noff);
        return 1;
    }
    const uint8_t *st = cage + st_off;
    uint32_t cap, st_len;
    memcpy(&cap, st + 4, 4); memcpy(&st_len, st + 8, 4);
    if (len > cap || st_len > len) return 0;
    uint32_t ncap = cap * 2u;
    if (ncap < nl) ncap = nl;
    if (ncap < 4u) ncap = 4u;
    if (ncap > 256u) ncap = nl;
    if (ek == 0u) {
        if (st_len != len) return 0;
        if (vv < FIRST_TAG_BITS) {
            uint32_t sz = (16u + ncap * 8u + 7u) & ~7u;
            if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < sz) return 0;
            uint32_t noff = vm->nursery_ptr; vm->nursery_ptr = noff + sz;
            uint8_t *nst = cage + noff;
            uint64_t nh0 = (uint64_t)CELL_DOUBLE_ARRAY | ((uint64_t)ncap << 32);
            uint64_t nh1 = (uint64_t)nl;
            memcpy(nst, &nh0, 8); memcpy(nst + 8, &nh1, 8);
            if (len > 0u) memcpy(nst + 16, st + 16, (size_t)len * 8u);
            double dv = u64_to_f64(vv);
            memcpy(nst + 16 + (size_t)len * 8u, &dv, 8);
            memcpy(ar + 4, &nl, 4); memcpy(ar + 12, &noff, 4);
            check_write_barrier(vm, cage, arr_off, noff);
            return 1;
        }
        /* Transition PackedDouble -> PackedValues in nursery (len <= 64) */
        if (len > 64u) return 0;
        uint32_t svs[65];
        for (uint32_t i = 0u; i < len; i++) {
            double dv; memcpy(&dv, st + 16 + (size_t)i * 8u, 8);
            if (!try_pack_sv_fast(vm, cage, f64_to_u64(dv), &svs[i])) return 0;
        }
        if (!try_pack_sv_fast(vm, cage, vv, &svs[len])) return 0;
        uint32_t sz = (16u + ncap * 4u + 7u) & ~7u;
        if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < sz) return 0;
        uint32_t noff = vm->nursery_ptr; vm->nursery_ptr = noff + sz;
        uint8_t *nst = cage + noff;
        uint64_t nh0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)ncap << 32);
        uint64_t nh1 = (uint64_t)nl;
        memcpy(nst, &nh0, 8); memcpy(nst + 8, &nh1, 8);
        memcpy(nst + 16, svs, (size_t)nl * 4u);
        uint32_t emp = SV_EMPTY;
        for (uint32_t i = nl; i < ncap; i++) memcpy(nst + 16 + (size_t)i * 4u, &emp, 4);
        uint32_t nmeta = (meta & 0xffffu) | (1u << 16);
        memcpy(ar, &nmeta, 4); memcpy(ar + 4, &nl, 4); memcpy(ar + 12, &noff, 4);
        check_write_barrier(vm, cage, arr_off, noff);
        return 1;
    }
    uint32_t sv;
    if (!try_pack_sv_fast(vm, cage, vv, &sv)) return 0;
    uint32_t sz = (16u + ncap * 4u + 7u) & ~7u;
    if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < sz) return 0;
    uint32_t noff = vm->nursery_ptr; vm->nursery_ptr = noff + sz;
    uint8_t *nst = cage + noff;
    uint64_t nh0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)ncap << 32);
    uint64_t nh1 = (uint64_t)nl;
    memcpy(nst, &nh0, 8); memcpy(nst + 8, &nh1, 8);
    if (st_len > 0u) memcpy(nst + 16, st + 16, (size_t)st_len * 4u);
    uint32_t emp = SV_EMPTY;
    for (uint32_t i = st_len; i < len; i++) memcpy(nst + 16 + (size_t)i * 4u, &emp, 4);
    memcpy(nst + 16 + (size_t)len * 4u, &sv, 4);
    for (uint32_t i = nl; i < ncap; i++) memcpy(nst + 16 + (size_t)i * 4u, &emp, 4);
    memcpy(ar + 4, &nl, 4); memcpy(ar + 12, &noff, 4);
    check_write_barrier(vm, cage, arr_off, noff);
    return 1;
}

/* @ref LLP 0007.018#22-pic_add_overflow-dictoverflow-reflectget250--reflectapply254--op_array_push-nursery-growth-abirs-dispatch_abih-objectrs-dispatch_objincc-dispatch_fast_inlineh-dispatch_fast_extrac-dispatch_fast_w16c-pic_cachers-emit_icrs — PIC_ADD_OVERFLOW nursery fast path */
int ibex_try_put_add_overflow(
    VmState *vm,
    uint8_t *cage,
    uint32_t obj_off,
    uint8_t *obj,
    uint32_t icap,
    uint32_t rsl,
    uint32_t new_sh,
    uint64_t vv
) {
    if (__builtin_expect(rsl < icap, 0)) return 0;
    uint32_t ov_idx = rsl - icap;
    uint32_t sv;
    if (__builtin_expect(!try_pack_sv_fast(vm, cage, vv, &sv), 0)) return 0;
    uint32_t ov_off; memcpy(&ov_off, obj + 8, 4);
    if (__builtin_expect(ov_off != 0u, 1)) {
        uint8_t *ov = cage + ov_off;
        uint32_t ov_cap, ov_len;
        memcpy(&ov_cap, ov + 4, 4); memcpy(&ov_len, ov + 8, 4);
        if (__builtin_expect(ov_idx < ov_cap, 1)) {
            memcpy(ov + 16 + (size_t)ov_idx * 4u, &sv, 4);
            if (ov_idx >= ov_len) {
                uint32_t nl = ov_idx + 1u;
                memcpy(ov + 8, &nl, 4);
            }
            memcpy(obj + 4, &new_sh, 4);
            check_write_barrier(vm, cage, ov_off, sv);
            return 1;
        }
        if (vm->gc_stress != 0u || ov_idx >= 128u || ov_len > ov_cap) return 0;
        uint32_t ncap = ov_cap * 2u;
        if (ncap <= ov_idx) ncap = ov_idx + 1u;
        if (ncap < 4u) ncap = 4u;
        if (ncap > 128u) ncap = ov_idx + 1u;
        uint32_t sz = (16u + ncap * 4u + 7u) & ~7u;
        if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < sz) return 0;
        uint32_t noff = vm->nursery_ptr; vm->nursery_ptr = noff + sz;
        uint8_t *nov = cage + noff;
        uint32_t nl = (ov_idx + 1u > ov_len) ? (ov_idx + 1u) : ov_len;
        uint64_t nh0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)ncap << 32);
        uint64_t nh1 = (uint64_t)nl;
        memcpy(nov, &nh0, 8); memcpy(nov + 8, &nh1, 8);
        if (ov_len > 0u) memcpy(nov + 16, ov + 16, (size_t)ov_len * 4u);
        uint32_t emp = SV_EMPTY;
        for (uint32_t i = ov_len; i < ncap; i++) memcpy(nov + 16 + (size_t)i * 4u, &emp, 4);
        memcpy(nov + 16 + (size_t)ov_idx * 4u, &sv, 4);
        memcpy(obj + 8, &noff, 4);
        memcpy(obj + 4, &new_sh, 4);
        check_write_barrier(vm, cage, obj_off, noff);
        return 1;
    }
    if (vm->gc_stress != 0u || ov_idx >= 128u) return 0;
    uint32_t ncap = 4u;
    while (ncap <= ov_idx && ncap < 128u) ncap *= 2u;
    if (ncap <= ov_idx) ncap = ov_idx + 1u;
    uint32_t sz = (16u + ncap * 4u + 7u) & ~7u;
    if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < sz) return 0;
    uint32_t noff = vm->nursery_ptr; vm->nursery_ptr = noff + sz;
    uint8_t *nov = cage + noff;
    uint32_t nl = ov_idx + 1u;
    uint64_t nh0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)ncap << 32);
    uint64_t nh1 = (uint64_t)nl;
    memcpy(nov, &nh0, 8); memcpy(nov + 8, &nh1, 8);
    uint32_t emp = SV_EMPTY;
    for (uint32_t i = 0u; i < ncap; i++) memcpy(nov + 16 + (size_t)i * 4u, &emp, 4);
    memcpy(nov + 16 + (size_t)ov_idx * 4u, &sv, 4);
    memcpy(obj + 8, &noff, 4);
    memcpy(obj + 4, &new_sh, 4);
    check_write_barrier(vm, cage, obj_off, noff);
    return 1;
}

static inline int is_ascii_ws(uint8_t c) {
    return c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\f' || c == '\v';
}

/* Exact IEEE-754 fast parser for 1-byte ASCII decimal strings (<= 15 sig digits, <= 9 frac digits). */
static int parse_ascii_decimal_fast(const uint8_t *s, uint32_t len, int allow_trailing, double *out_d) {
    uint32_t i = 0u;
    while (i < len && is_ascii_ws(s[i])) i++;
    if (i == len) {
        if (allow_trailing) { *out_d = NAN; return 1; }
        *out_d = 0.0; return 1;
    }
    if (s[i] >= 128u) return 0;
    int neg = 0;
    if (s[i] == '-') { neg = 1; i++; }
    else if (s[i] == '+') { i++; }
    if (i == len) {
        *out_d = NAN; return 1;
    }
    /* Reject hex/bin/oct prefixes or Infinity/NaN -> let Rust handle. */
    if (s[i] == 'I' || s[i] == 'N' || (s[i] == '0' && i + 1u < len && (s[i + 1u] == 'x' || s[i + 1u] == 'X' || s[i + 1u] == 'b' || s[i + 1u] == 'B' || s[i + 1u] == 'o' || s[i + 1u] == 'O'))) {
        return 0;
    }
    uint64_t mant = 0ull;
    uint32_t sig_digits = 0u, any_digit = 0u, frac_digits = 0u;
    while (i < len && s[i] >= '0' && s[i] <= '9') {
        any_digit = 1u;
        uint8_t d = (uint8_t)(s[i] - '0');
        if (mant != 0ull || d != 0u) {
            if (++sig_digits > 15u) return 0;
            mant = mant * 10ull + (uint64_t)d;
        }
        i++;
    }
    if (i < len && s[i] == '.') {
        i++;
        while (i < len && s[i] >= '0' && s[i] <= '9') {
            any_digit = 1u;
            uint8_t d = (uint8_t)(s[i] - '0');
            if (++frac_digits > 9u) return 0;
            if (mant != 0ull || d != 0u) {
                if (++sig_digits > 15u) return 0;
                mant = mant * 10ull + (uint64_t)d;
            }
            i++;
        }
    }
    if (!any_digit) { *out_d = NAN; return 1; }
    if (i < len && (s[i] == 'e' || s[i] == 'E')) return 0;
    if (!allow_trailing) {
        while (i < len && is_ascii_ws(s[i])) i++;
        if (i < len) {
            if (s[i] >= 128u) return 0;
            *out_d = NAN; return 1;
        }
    }
    static const double POW10[10] = {
        1.0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9
    };
    double val = (frac_digits == 0u) ? (double)mant : ((double)mant / POW10[frac_digits]);
    if (neg) val = -val;
    *out_d = val;
    return 1;
}

/* @ref LLP 0007.018#23-protocols-high-frequency-c-builtins--by_val-fixes-dispatch_fast_w16c-dispatch_nativec-dispatch_objincc — String.prototype.substr(569) 1-byte C fast path */
static int ibex_try_str_substr_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t slow_this,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if (__builtin_expect((slow_this & PTAG_MASK) != PTAG_STRING, 0)) return 0;
    const uint8_t *sc = cage + (uint32_t)slow_this;
    uint32_t smeta; memcpy(&smeta, sc, 4);
    if ((smeta & FLAG_TWO_BYTE) != 0u) return 0;
    const uint8_t *sd; uint32_t slen, sb;
    if (!str_raw_view(vm, cage, sc, smeta, &sd, &slen, &sb)) return 0;
    int64_t start = 0;
    if (slow_argc >= 1u && slow_args[0] != ETAG_UNDEFINED) {
        if (slow_args[0] >= FIRST_TAG_BITS) return 0;
        double d = u64_to_f64(slow_args[0]);
        if (isnan(d)) start = 0;
        else if (d <= -(double)slen) start = 0;
        else if (d >= (double)slen) start = (int64_t)slen;
        else { start = (int64_t)trunc(d); if (start < 0) start += (int64_t)slen; }
    }
    if (start >= (int64_t)slen) {
        if (vm->empty_str == 0u) return 0;
        *out_res = PTAG_STRING | (uint64_t)vm->empty_str;
        return 1;
    }
    int64_t cnt = (int64_t)slen - start;
    if (slow_argc >= 2u && slow_args[1] != ETAG_UNDEFINED) {
        if (slow_args[1] >= FIRST_TAG_BITS) return 0;
        double d = u64_to_f64(slow_args[1]);
        if (isnan(d) || d <= 0.0) cnt = 0;
        else if (d < (double)cnt) cnt = (int64_t)trunc(d);
    }
    if (cnt <= 0) {
        if (vm->empty_str == 0u) return 0;
        *out_res = PTAG_STRING | (uint64_t)vm->empty_str;
        return 1;
    }
    if (start == 0 && (uint32_t)cnt == slen) { *out_res = slow_this; return 1; }
    uint32_t ustart = (uint32_t)start, ucnt = (uint32_t)cnt;
    if (ucnt == 1u && sd[ustart] < 128u && vm->ascii_chars[sd[ustart]] != 0u) {
        *out_res = PTAG_STRING | (uint64_t)vm->ascii_chars[sd[ustart]];
        return 1;
    }
    if (vm->gc_stress != 0u || ucnt > 512u) return 0;
    uint32_t sz = (16u + ucnt + 7u) & ~7u;
    if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < sz) return 0;
    uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + sz;
    uint8_t *dst = cage + off;
    uint64_t w0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)ucnt << 32);
    uint64_t w1 = (uint64_t)ucnt << 32;
    memcpy(dst, &w0, 8); memcpy(dst + 8, &w1, 8);
    memset(dst + 16, 0, sz - 16u);
    memcpy(dst + 16, sd + ustart, ucnt);
    *out_res = PTAG_STRING | (uint64_t)off;
    return 1;
}

/* @ref LLP 0007.018#23-protocols-high-frequency-c-builtins--by_val-fixes-dispatch_fast_w16c-dispatch_nativec-dispatch_objincc — String.prototype.lastIndexOf(290) 1-byte C fast path */
static int ibex_try_str_last_index_of_fast(
    VmState *vm,
    const uint8_t *cage,
    uint64_t slow_this,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if (__builtin_expect((slow_this & PTAG_MASK) != PTAG_STRING
                         || slow_argc < 1u || (slow_args[0] & PTAG_MASK) != PTAG_STRING, 0)) return 0;
    const uint8_t *hc = cage + (uint32_t)slow_this, *nc = cage + (uint32_t)slow_args[0];
    uint32_t hm, nm; memcpy(&hm, hc, 4); memcpy(&nm, nc, 4);
    if (((hm | nm) & FLAG_TWO_BYTE) != 0u) return 0;
    const uint8_t *hd, *nd; uint32_t hlen, hb, nlen, nb;
    if (!str_raw_view(vm, cage, hc, hm, &hd, &hlen, &hb)
        || !str_raw_view(vm, cage, nc, nm, &nd, &nlen, &nb)) return 0;
    if ((vm->fuel_remaining_u64 != UINT64_MAX && hlen > 256u) || hlen > 65536u
        || (nlen > 1u && (uint64_t)hlen * (uint64_t)nlen > 65536ull)) return 0;
    uint32_t max_pos = hlen;
    if (slow_argc >= 2u && slow_args[1] != ETAG_UNDEFINED) {
        if (slow_args[1] >= FIRST_TAG_BITS) return 0;
        double d = u64_to_f64(slow_args[1]);
        if (!isnan(d)) {
            if (d <= 0.0) max_pos = 0u;
            else if (d < (double)hlen) max_pos = (uint32_t)trunc(d);
        }
    }
    if (nlen == 0u) { *out_res = f64_to_u64((double)max_pos); return 1; }
    if (nlen > hlen) { *out_res = f64_to_u64(-1.0); return 1; }
    uint32_t start = hlen - nlen;
    if (max_pos < start) start = max_pos;
    if (nlen == 1u) {
        uint8_t ch = nd[0];
        for (int64_t i = (int64_t)start; i >= 0; i--) {
            if (hd[i] == ch) { *out_res = f64_to_u64((double)i); return 1; }
        }
        *out_res = f64_to_u64(-1.0);
        return 1;
    }
    uint8_t b0 = nd[0], blast = nd[nlen - 1u];
    for (int64_t i = (int64_t)start; i >= 0; i--) {
        if (hd[i] == b0 && hd[i + nlen - 1u] == blast
            && (nlen == 2u || memcmp(hd + i + 1, nd + 1, nlen - 2u) == 0)) {
            *out_res = f64_to_u64((double)i);
            return 1;
        }
    }
    *out_res = f64_to_u64(-1.0);
    return 1;
}

/* @ref LLP 0007.018#24-graphql-engine--postcss-gval-regexpprototypetest172--dense-arrayprototypeconcat46-dispatch_fast_w16c-dispatch_objincc-dispatch_nativec — global single-char-class RegExp.prototype.test(172) C fast path */
static int ibex_try_regexp_test_global_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t slow_this,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if (__builtin_expect(vm->fuel_remaining_u64 != UINT64_MAX
                         || vm->regexp_replace_valid_epoch != vm->proto_epoch
                         || slow_argc < 1u
                         || (slow_this & PTAG_MASK) != PTAG_OBJECT
                         || (slow_args[0] & PTAG_MASK) != PTAG_STRING, 0)) return 0;
    uint8_t *re = cage + (uint32_t)slow_this;
    uint64_t rhdr; memcpy(&rhdr, re, 8);
    uint32_t rproto, rflags, rli, rprops;
    memcpy(&rproto, re + 8, 4); memcpy(&rflags, re + 16, 4);
    memcpy(&rli, re + 20, 4); memcpy(&rprops, re + 24, 4);
    uint32_t cid = (uint32_t)(rhdr >> 32);
    if (((uint32_t)rhdr & (0xffu | FLAG_FROZEN)) != CELL_REGEXP || rproto != vm->regexp_proto || rprops != 0u
        || (rli & 7u) != STAG_SMI || (rflags & 1u) == 0u || (rflags & 32u) != 0u
        || cid >= vm->num_regexp_fast) return 0;
    const RegExpFastEntry *fe = &vm->regexp_fast[cid];
    if (fe->kind != 1u && fe->kind != 8u) return 0;
    const uint8_t *sc = cage + (uint32_t)slow_args[0];
    uint32_t smeta; memcpy(&smeta, sc, 4);
    const uint8_t *sdata; uint32_t slen, sbytes;
    if ((smeta & FLAG_TWO_BYTE) != 0u
        || !str_raw_view(vm, cage, sc, smeta, &sdata, &slen, &sbytes)
        || slen > 262144u) return 0;
    int32_t li = (int32_t)rli >> 3;
    if (li < 0) li = 0;
    if ((uint32_t)li > slen) {
        uint32_t zero_smi = STAG_SMI;
        memcpy(re + 20, &zero_smi, 4);
        *out_res = ETAG_FALSE;
        return 1;
    }
    uint64_t m0 = fe->mask_lo, m1 = fe->mask_hi;
    if (fe->kind == 1u) {
        uint32_t bail = fe->aux;
        for (uint32_t i = (uint32_t)li; i < slen; i++) {
            uint8_t ch = sdata[i];
            if (ch < 128u) {
                uint64_t m = (ch < 64u) ? m0 : m1;
                if ((m >> (ch & 63u)) & 1ull) {
                    uint32_t nli = ((i + 1u) << 3) | STAG_SMI;
                    memcpy(re + 20, &nli, 4);
                    *out_res = ETAG_TRUE;
                    return 1;
                }
            } else if (bail) {
                return 0;
            }
        }
    } else {
        uint32_t bail = fe->aux & 1u;
        uint8_t la_a = (uint8_t)((fe->aux >> 16) & 0x7fu);
        uint8_t la_b = (uint8_t)((fe->aux >> 8) & 0x7fu);
        for (uint32_t i = (uint32_t)li; i < slen; i++) {
            uint8_t ch = sdata[i];
            if (ch < 128u) {
                uint64_t m = (ch < 64u) ? m0 : m1;
                if (((m >> (ch & 63u)) & 1ull)
                    || (ch == la_a && i + 1u < slen && sdata[i + 1u] == la_b)) {
                    uint32_t nli = ((i + 1u) << 3) | STAG_SMI;
                    memcpy(re + 20, &nli, 4);
                    *out_res = ETAG_TRUE;
                    return 1;
                }
            } else if (bail) {
                return 0;
            }
        }
    }
    uint32_t zero_smi = STAG_SMI;
    memcpy(re + 20, &zero_smi, 4);
    *out_res = ETAG_FALSE;
    return 1;
}

/* @ref LLP 0007.018#24-graphql-engine--postcss-gval-regexpprototypetest172--dense-arrayprototypeconcat46-dispatch_fast_w16c-dispatch_objincc-dispatch_nativec — dense 1-arg Array.prototype.concat(46) C fast path */
static int ibex_try_array_concat_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t slow_this,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if (__builtin_expect(slow_argc != 1u || vm->gc_stress != 0u
                         || vm->array_push_clean_epoch != vm->proto_epoch
                         || vm->array_ctor_slot == 0xffffffffu
                         || (slow_this & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
    const uint8_t *a0 = cage + (uint32_t)slow_this;
    uint64_t h0; memcpy(&h0, a0, 8);
    uint32_t m0 = (uint32_t)h0, l0 = (uint32_t)(h0 >> 32);
    uint32_t p0, s0, pr0;
    memcpy(&p0, a0 + 8, 4); memcpy(&s0, a0 + 12, 4); memcpy(&pr0, a0 + 16, 4);
    if ((m0 & 0xffu) != CELL_ARRAY || (m0 & FLAG_ARRAY_HAS_INDEX_PROPS) != 0u
        || p0 != vm->array_proto || pr0 != 0u) return 0;
    uint16_t ek0 = (uint16_t)(m0 >> 16);
    if (ek0 > 1u) return 0;
    /* Verify Array.prototype.constructor is still intrinsic ArrayCtor (30) */
    const uint8_t *ap = cage + vm->array_proto;
    uint32_t ap_meta; memcpy(&ap_meta, ap, 4);
    uint64_t ctor_v;
    if (!inline_read_own_slot(cage, ap, ap_meta >> 16, vm->array_ctor_slot, &ctor_v)
        || (ctor_v & PTAG_MASK) != PTAG_OBJECT) return 0;
    uint64_t chdr; memcpy(&chdr, cage + (uint32_t)ctor_v, 8);
    if (((uint32_t)chdr & 0xffu) != CELL_NATIVE_FN || (uint32_t)(chdr >> 32) != 30u) return 0;

    uint64_t arg = slow_args[0];
    int arg_is_arr = 0;
    uint32_t l1 = 1u, s1 = 0u;
    uint16_t ek1 = 1u;
    if ((arg & PTAG_MASK) == PTAG_OBJECT) {
        const uint8_t *a1 = cage + (uint32_t)arg;
        uint64_t h1; memcpy(&h1, a1, 8);
        uint32_t m1 = (uint32_t)h1;
        if ((m1 & 0xffu) == CELL_ARRAY) {
            uint32_t p1, pr1;
            memcpy(&p1, a1 + 8, 4); memcpy(&s1, a1 + 12, 4); memcpy(&pr1, a1 + 16, 4);
            if ((m1 & FLAG_ARRAY_HAS_INDEX_PROPS) != 0u || p1 != vm->array_proto || pr1 != 0u) return 0;
            ek1 = (uint16_t)(m1 >> 16);
            if (ek1 > 1u) return 0;
            l1 = (uint32_t)(h1 >> 32);
            arg_is_arr = 1;
        } else {
            /* Non-array object might have Symbol.isConcatSpreadable -> bail to Rust */
            return 0;
        }
    }
    uint32_t total = l0 + l1;
    if (total > 128u) return 0;
    if (total == 0u) {
        if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < 24u) return 0;
        uint32_t aoff = vm->nursery_ptr; vm->nursery_ptr = aoff + 24u;
        uint8_t *na = cage + aoff;
        uint64_t aw0 = (uint64_t)CELL_ARRAY | (1ull << 16);
        uint32_t z = 0u;
        memcpy(na, &aw0, 8); memcpy(na + 8, &p0, 4); memcpy(na + 12, &z, 4);
        memcpy(na + 16, &z, 4); memcpy(na + 20, &z, 4);
        *out_res = PTAG_OBJECT | (uint64_t)aoff;
        return 1;
    }
    uint32_t out_svs[128];
    if (l0 > 0u) {
        if (s0 == 0u) return 0;
        const uint8_t *st0 = cage + s0;
        uint32_t st0_len; memcpy(&st0_len, st0 + 8, 4);
        if (st0_len < l0) return 0;
        if (ek0 == 1u) {
            memcpy(out_svs, st0 + 16, (size_t)l0 * 4u);
        } else {
            for (uint32_t i = 0u; i < l0; i++) {
                double dv; memcpy(&dv, st0 + 16 + (size_t)i * 8u, 8);
                if (!try_pack_sv_fast(vm, cage, f64_to_u64(dv), &out_svs[i])) return 0;
            }
        }
    }
    if (arg_is_arr) {
        if (l1 > 0u) {
            if (s1 == 0u) return 0;
            const uint8_t *st1 = cage + s1;
            uint32_t st1_len; memcpy(&st1_len, st1 + 8, 4);
            if (st1_len < l1) return 0;
            if (ek1 == 1u) {
                memcpy(out_svs + l0, st1 + 16, (size_t)l1 * 4u);
            } else {
                for (uint32_t i = 0u; i < l1; i++) {
                    double dv; memcpy(&dv, st1 + 16 + (size_t)i * 8u, 8);
                    if (!try_pack_sv_fast(vm, cage, f64_to_u64(dv), &out_svs[l0 + i])) return 0;
                }
            }
        }
    } else {
        if (!try_pack_sv_fast(vm, cage, arg, &out_svs[l0])) return 0;
    }
    uint32_t st_sz = (16u + total * 4u + 7u) & ~7u;
    if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < st_sz + 24u) return 0;
    uint32_t np = vm->nursery_ptr;
    vm->nursery_ptr = np + st_sz + 24u;
    uint8_t *nst = cage + np;
    uint64_t sw0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)total << 32);
    uint32_t z = 0u;
    memcpy(nst, &sw0, 8); memcpy(nst + 8, &total, 4); memcpy(nst + 12, &z, 4);
    memcpy(nst + 16, out_svs, (size_t)total * 4u);
    uint32_t aoff = np + st_sz;
    uint8_t *na = cage + aoff;
    uint64_t aw0 = (uint64_t)CELL_ARRAY | (1ull << 16) | ((uint64_t)total << 32);
    memcpy(na, &aw0, 8); memcpy(na + 8, &p0, 4); memcpy(na + 12, &np, 4);
    memcpy(na + 16, &z, 4); memcpy(na + 20, &z, 4);
    *out_res = PTAG_OBJECT | (uint64_t)aoff;
    return 1;
}

/* @ref LLP 0007.018#22-pic_add_overflow-dictoverflow-reflectget250--reflectapply254--op_array_push-nursery-growth-abirs-dispatch_abih-objectrs-dispatch_objincc-dispatch_fast_inlineh-dispatch_fast_extrac-dispatch_fast_w16c-pic_cachers-emit_icrs — C Reflect.apply(254) forwarding for native targets & Array.push */
static int ibex_try_reflect_apply_fast(
    VmState *vm,
    uint8_t *cage,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if (__builtin_expect(slow_argc != 3u
                         || (slow_args[0] & PTAG_MASK) != PTAG_OBJECT
                         || (slow_args[2] & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
    const uint8_t *fn = cage + (uint32_t)slow_args[0];
    uint64_t fhdr; memcpy(&fhdr, fn, 8);
    if (((uint32_t)fhdr & 0xffu) != CELL_NATIVE_FN) return 0;
    uint32_t bcap; memcpy(&bcap, fn + 12, 4);
    if (bcap != 0u) return 0;
    uint32_t nbid = (uint32_t)(fhdr >> 32);
    if (nbid == 459u || nbid == 254u) return 0;
    if (nbid == 33u && vm->array_push_clean_epoch == vm->proto_epoch) {
        uint32_t nlen;
        if (ibex_try_array_append_dense_array(vm, cage, slow_args[1], slow_args[2], &nlen)) {
            *out_res = f64_to_u64((double)nlen);
            return 1;
        }
    }
    const uint8_t *al = cage + (uint32_t)slow_args[2];
    uint64_t ahdr; memcpy(&ahdr, al, 8);
    uint32_t ameta = (uint32_t)ahdr, alen = (uint32_t)(ahdr >> 32);
    uint32_t aproto, ast, aprops;
    memcpy(&aproto, al + 8, 4); memcpy(&ast, al + 12, 4); memcpy(&aprops, al + 16, 4);
    if ((ameta & 0xffu) != CELL_ARRAY || (ameta & FLAG_ARRAY_HAS_INDEX_PROPS) != 0u
        || aproto != vm->array_proto || aprops != 0u || alen > 16u) return 0;
    uint16_t ek = (uint16_t)(ameta >> 16);
    if (ek > 1u) return 0;
    uint64_t tmp[16];
    if (alen > 0u) {
        if (ast == 0u) return 0;
        const uint8_t *st = cage + ast;
        uint32_t st_len; memcpy(&st_len, st + 8, 4);
        if (st_len < alen) return 0;
        if (ek == 1u) {
            const uint32_t *ss = (const uint32_t *)(st + 16);
            for (uint32_t i = 0u; i < alen; i++) tmp[i] = unpack_sv(cage, ss[i]);
        } else {
            for (uint32_t i = 0u; i < alen; i++) {
                double dv; memcpy(&dv, st + 16 + (size_t)i * 8u, 8);
                tmp[i] = f64_to_u64(dv);
            }
        }
    }
    return ibex_try_call_native_fast(vm, cage, nbid, slow_args[1], tmp, alen, out_res);
}

/* @ref LLP 0007.019#22-c-closure-forwarding-for-reflectapply--functionapply--c-new-map--new-set-dispatchc-dispatch_callincc-dispatch_fast_w16c — C nursery fast path for 0-arg new Map() / new Set() */
int ibex_try_new_coll_fast(
    VmState *vm,
    uint8_t *cage,
    uint32_t bid,
    uint64_t *out_res
) {
    if (__builtin_expect(vm->gc_stress != 0u, 0)) return 0;
    uint32_t ck = (bid == 210u) ? CELL_MAP : CELL_SET;
    uint32_t proto = (bid == 210u) ? vm->map_proto : vm->set_proto;
    if (__builtin_expect(proto == 0u, 0)) return 0;
    /* 48B SmallValueArrayCell (cap=8) + 32B CollectionCell = 80B */
    if (__builtin_expect(vm->nursery_end < vm->nursery_ptr
                         || vm->nursery_end - vm->nursery_ptr < 80u, 0)) return 0;
    uint32_t ent_off = vm->nursery_ptr;
    uint32_t col_off = ent_off + 48u;
    vm->nursery_ptr = col_off + 32u;
    uint8_t *ent = cage + ent_off;
    uint64_t eh0 = (uint64_t)CELL_SV_ARRAY | (8ull << 32);
    uint64_t eh1 = 0ull;
    uint64_t emp2 = (uint64_t)SV_EMPTY | ((uint64_t)SV_EMPTY << 32);
    memcpy(ent, &eh0, 8); memcpy(ent + 8, &eh1, 8);
    memcpy(ent + 16, &emp2, 8); memcpy(ent + 24, &emp2, 8);
    memcpy(ent + 32, &emp2, 8); memcpy(ent + 40, &emp2, 8);
    uint8_t *col = cage + col_off;
    uint64_t cw0 = (uint64_t)ck;
    uint64_t cw1 = (uint64_t)proto | ((uint64_t)ent_off << 32);
    uint64_t z = 0ull;
    memcpy(col, &cw0, 8); memcpy(col + 8, &cw1, 8);
    memcpy(col + 16, &z, 8); memcpy(col + 24, &z, 8);
    *out_res = PTAG_OBJECT | (uint64_t)col_off;
    return 1;
}

/* @ref LLP 0007.019#25-high-frequency-c-builtins--op_add-str--i32-dispatch_fast_w16c-dispatch_nativec-dispatch_arithincc — C OP_ADD str + i32 / i32 + str nursery concat */
int ibex_try_add_str_i32_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t a,
    uint64_t b,
    uint64_t *out_res
) {
    if (__builtin_expect(vm->gc_stress != 0u, 0)) return 0;
    int a_str = ((a & PTAG_MASK) == PTAG_STRING);
    int b_str = ((b & PTAG_MASK) == PTAG_STRING);
    if (a_str == b_str) return 0;
    uint64_t sv_v = a_str ? a : b;
    uint64_t nv_v = a_str ? b : a;
    if (nv_v >= FIRST_TAG_BITS) return 0;
    double dv = u64_to_f64(nv_v);
    if (dv != dv || dv < -2147483648.0 || dv > 2147483647.0) return 0;
    int32_t iv = (int32_t)dv;
    if ((double)iv != dv) return 0;
    const uint8_t *sc = cage + (uint32_t)sv_v;
    uint32_t sm; memcpy(&sm, sc, 4);
    if ((sm & FLAG_TWO_BYTE) != 0u) return 0;
    const uint8_t *sd; uint32_t sl, sb;
    if (!str_raw_view(vm, cage, sc, sm, &sd, &sl, &sb) || sl > 512u) return 0;
    uint8_t nbuf[12];
    uint32_t nl = inline_fmt_i32_ascii(iv, nbuf);
    uint32_t tot = sl + nl;
    uint32_t sz = (16u + tot + 7u) & ~7u;
    if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < sz) return 0;
    uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + sz;
    uint8_t *dst = cage + off;
    uint64_t w0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)tot << 32);
    uint64_t w1 = (uint64_t)tot << 32;
    memcpy(dst, &w0, 8); memcpy(dst + 8, &w1, 8);
    memset(dst + 16, 0, sz - 16u);
    if (a_str) {
        if (sl > 0u) memcpy(dst + 16, sd, sl);
        memcpy(dst + 16 + sl, nbuf, nl);
    } else {
        memcpy(dst + 16, nbuf, nl);
        if (sl > 0u) memcpy(dst + 16 + nl, sd, sl);
    }
    *out_res = PTAG_STRING | (uint64_t)off;
    return 1;
}

/* @ref LLP 0007.019#25-high-frequency-c-builtins--op_add-str--i32-dispatch_fast_w16c-dispatch_nativec-dispatch_arithincc — C Number.prototype.toFixed(0..6) fast path */
static int ibex_try_number_to_fixed_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t slow_this,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if (__builtin_expect(vm->gc_stress != 0u || slow_this >= FIRST_TAG_BITS, 0)) return 0;
    double x = u64_to_f64(slow_this);
    if (!isfinite(x) || fabs(x) >= 1e9) return 0;
    int32_t d = 0;
    if (slow_argc >= 1u && slow_args[0] != ETAG_UNDEFINED) {
        if (slow_args[0] >= FIRST_TAG_BITS) return 0;
        double dd = u64_to_f64(slow_args[0]);
        if (!(dd > -1.0 && dd < 7.0)) return 0;
        d = (int32_t)trunc(dd);
    }
    static const double POW10_D[7] = { 1.0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6 };
    static const uint64_t POW10_U[7] = { 1ull, 10ull, 100ull, 1000ull, 10000ull, 100000ull, 1000000ull };
    double scaled = fabs(x) * POW10_D[d];
    if (scaled >= 1e9) return 0;
    double fl = floor(scaled);
    double frac = scaled - fl;
    if (fabs(frac - 0.5) < 1e-6) return 0;
    uint64_t iv = (uint64_t)(fl + (frac >= 0.5 ? 1.0 : 0.0));
    if (x < 0.0 && iv == 0ull) return 0;
    uint8_t buf[32];
    uint32_t pos = 0u;
    if (x < 0.0) buf[pos++] = '-';
    uint64_t int_part = iv / POW10_U[d];
    uint64_t frac_part = iv % POW10_U[d];
    uint8_t tmp[20];
    uint32_t n = 0u;
    do { tmp[n++] = (uint8_t)('0' + (int_part % 10ull)); int_part /= 10ull; } while (int_part != 0ull);
    while (n > 0u) buf[pos++] = tmp[--n];
    if (d > 0) {
        buf[pos++] = '.';
        for (int32_t k = d - 1; k >= 0; k--) {
            buf[pos + (uint32_t)k] = (uint8_t)('0' + (frac_part % 10ull));
            frac_part /= 10ull;
        }
        pos += (uint32_t)d;
    }
    if (pos == 1u && vm->ascii_chars[buf[0]] != 0u) {
        *out_res = PTAG_STRING | (uint64_t)vm->ascii_chars[buf[0]];
        return 1;
    }
    uint32_t sz = (16u + pos + 7u) & ~7u;
    if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < sz) return 0;
    uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + sz;
    uint8_t *dst = cage + off;
    uint64_t w0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)pos << 32);
    uint64_t w1 = (uint64_t)pos << 32;
    memcpy(dst, &w0, 8); memcpy(dst + 8, &w1, 8);
    memset(dst + 16, 0, sz - 16u);
    memcpy(dst + 16, buf, pos);
    *out_res = PTAG_STRING | (uint64_t)off;
    return 1;
}

/* @ref LLP 0007.019#25-high-frequency-c-builtins--op_add-str--i32-dispatch_fast_w16c-dispatch_nativec-dispatch_arithincc — C String.prototype.search(176) via RegExpFastEntry */
static int ibex_try_str_search_fast(
    VmState *vm,
    const uint8_t *cage,
    uint64_t slow_this,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if (__builtin_expect(vm->fuel_remaining_u64 != UINT64_MAX
                         || vm->regexp_replace_valid_epoch != vm->proto_epoch
                         || slow_argc < 1u
                         || (slow_this & PTAG_MASK) != PTAG_STRING
                         || (slow_args[0] & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
    const uint8_t *re = cage + (uint32_t)slow_args[0];
    uint64_t rhdr; memcpy(&rhdr, re, 8);
    uint32_t rproto, rflags, rprops;
    memcpy(&rproto, re + 8, 4); memcpy(&rflags, re + 16, 4); memcpy(&rprops, re + 24, 4);
    uint32_t cid = (uint32_t)(rhdr >> 32);
    if (((uint32_t)rhdr & (0xffu | FLAG_FROZEN)) != CELL_REGEXP || rproto != vm->regexp_proto || rprops != 0u
        || (rflags & 32u) != 0u || cid >= vm->num_regexp_fast) return 0;
    const RegExpFastEntry *fe = &vm->regexp_fast[cid];
    if (fe->kind != 1u && fe->kind != 3u && fe->kind != 6u && fe->kind != 7u) return 0;
    const uint8_t *sc = cage + (uint32_t)slow_this;
    uint32_t sm; memcpy(&sm, sc, 4);
    const uint8_t *sd; uint32_t sl, sb;
    if ((sm & FLAG_TWO_BYTE) != 0u || !str_raw_view(vm, cage, sc, sm, &sd, &sl, &sb) || sl > 65536u) return 0;
    if (fe->kind == 3u) {
        const uint8_t *p = (sl > 0u) ? (const uint8_t *)memchr(sd, (int)fe->aux, sl) : NULL;
        *out_res = f64_to_u64(p ? (double)(p - sd) : -1.0);
        return 1;
    }
    uint64_t m0 = fe->mask_lo, m1 = fe->mask_hi;
    uint32_t bail = fe->aux;
    for (uint32_t i = 0u; i < sl; i++) {
        uint8_t ch = sd[i];
        if (ch < 128u) {
            uint64_t m = (ch < 64u) ? m0 : m1;
            if ((m >> (ch & 63u)) & 1ull) {
                if (fe->kind == 6u) return 0;
                *out_res = f64_to_u64((double)i);
                return 1;
            }
        } else if (bail) {
            return 0;
        }
    }
    *out_res = f64_to_u64(-1.0);
    return 1;
}

/* @ref LLP 0007.019#25-high-frequency-c-builtins--op_add-str--i32-dispatch_fast_w16c-dispatch_nativec-dispatch_arithincc — C String.prototype.localeCompare(382) 1-byte code-unit memcmp */
static int ibex_try_str_locale_compare_fast(
    VmState *vm,
    const uint8_t *cage,
    uint64_t slow_this,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if (__builtin_expect((slow_this & PTAG_MASK) != PTAG_STRING
                         || slow_argc < 1u || (slow_args[0] & PTAG_MASK) != PTAG_STRING, 0)) return 0;
    if (slow_this == slow_args[0]) { *out_res = f64_to_u64(0.0); return 1; }
    const uint8_t *sa = cage + (uint32_t)slow_this, *sb = cage + (uint32_t)slow_args[0];
    uint32_t ma, mb; memcpy(&ma, sa, 4); memcpy(&mb, sb, 4);
    if (((ma | mb) & FLAG_TWO_BYTE) != 0u) return 0;
    const uint8_t *da, *db; uint32_t la, ba, lb, bb;
    if (!str_raw_view(vm, cage, sa, ma, &da, &la, &ba)
        || !str_raw_view(vm, cage, sb, mb, &db, &lb, &bb)) return 0;
    if (vm->fuel_remaining_u64 != UINT64_MAX && (la > 256u || lb > 256u)) return 0;
    uint32_t ml = la < lb ? la : lb;
    int c = (ml > 0u) ? memcmp(da, db, ml) : 0;
    if (c < 0) *out_res = f64_to_u64(-1.0);
    else if (c > 0) *out_res = f64_to_u64(1.0);
    else *out_res = f64_to_u64(la < lb ? -1.0 : (la > lb ? 1.0 : 0.0));
    return 1;
}

/* @ref LLP 0007.019#25-high-frequency-c-builtins--op_add-str--i32-dispatch_fast_w16c-dispatch_nativec-dispatch_arithincc — C String.prototype.trimStart(293) 1-byte ASCII fast path */
static int ibex_try_str_trim_start_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t slow_this,
    uint64_t *out_res
) {
    if (__builtin_expect((slow_this & PTAG_MASK) != PTAG_STRING, 0)) return 0;
    const uint8_t *sc = cage + (uint32_t)slow_this;
    uint32_t sm; memcpy(&sm, sc, 4);
    if ((sm & FLAG_TWO_BYTE) != 0u) return 0;
    const uint8_t *sd; uint32_t sl, sb;
    if (!str_raw_view(vm, cage, sc, sm, &sd, &sl, &sb)) return 0;
    if (vm->fuel_remaining_u64 != UINT64_MAX && sl > 256u) return 0;
    uint32_t i = 0u;
    while (i < sl) {
        uint8_t c = sd[i];
        if (is_ascii_ws(c)) { i++; continue; }
        if (c >= 128u) return 0;
        break;
    }
    if (i == 0u) { *out_res = slow_this; return 1; }
    uint32_t rem = sl - i;
    if (rem == 0u) {
        if (vm->empty_str == 0u) return 0;
        *out_res = PTAG_STRING | (uint64_t)vm->empty_str;
        return 1;
    }
    if (rem == 1u && sd[i] < 128u && vm->ascii_chars[sd[i]] != 0u) {
        *out_res = PTAG_STRING | (uint64_t)vm->ascii_chars[sd[i]];
        return 1;
    }
    if (vm->gc_stress != 0u || rem > 512u) return 0;
    uint32_t sz = (16u + rem + 7u) & ~7u;
    if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < sz) return 0;
    uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + sz;
    uint8_t *dst = cage + off;
    uint64_t w0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)rem << 32);
    uint64_t w1 = (uint64_t)rem << 32;
    memcpy(dst, &w0, 8); memcpy(dst + 8, &w1, 8);
    memset(dst + 16, 0, sz - 16u);
    memcpy(dst + 16, sd + i, rem);
    *out_res = PTAG_STRING | (uint64_t)off;
    return 1;
}

int ibex_try_call_w16_fast(
    VmState *vm,
    uint8_t *cage,
    uint32_t bid,
    uint64_t slow_this,
    const uint64_t *slow_args,
    uint32_t slow_argc,
    uint64_t *out_res
) {
    if (bid == 499u) {
        if ((slow_this & PTAG_MASK) == PTAG_STRING) { *out_res = slow_this; return 1; }
        return 0;
    }
    if (bid == 331u) {
        if (slow_argc == 0u || (slow_args[0] & PTAG_MASK) != PTAG_OBJECT) {
            *out_res = ETAG_FALSE; return 1;
        }
        const uint8_t *o = cage + (uint32_t)slow_args[0];
        uint64_t hdr; memcpy(&hdr, o, 8);
        uint32_t ck = (uint32_t)hdr & 0xffu;
        if (ck == CELL_TYPED_ARRAY) { *out_res = ETAG_TRUE; return 1; }
        if (ck == CELL_OBJECT) {
            uint32_t sh = (uint32_t)(hdr >> 32);
            if (vm->dataview_shape_id != 0u && sh == vm->dataview_shape_id) {
                *out_res = ETAG_TRUE; return 1;
            }
            if (sh == vm->empty_shape_id) { *out_res = ETAG_FALSE; return 1; }
            return 0;
        }
        if (ck == CELL_ARRAY || ck == CELL_MAP || ck == CELL_SET || ck == CELL_WEAKMAP
            || ck == CELL_CLOSURE || ck == CELL_NATIVE_FN || ck == CELL_REGEXP
            || ck == CELL_PROMISE || ck == CELL_ARRAY_BUFFER) {
            *out_res = ETAG_FALSE; return 1;
        }
        return 0;
    }
    if (bid == 6u) {
        if (slow_argc == 0u) { *out_res = ETAG_FALSE; return 1; }
        uint64_t a0 = slow_args[0];
        if (a0 < FIRST_TAG_BITS) { *out_res = isfinite(u64_to_f64(a0)) ? ETAG_TRUE : ETAG_FALSE; return 1; }
        if (a0 == ETAG_NULL || a0 == ETAG_FALSE || a0 == ETAG_TRUE) { *out_res = ETAG_TRUE; return 1; }
        if (a0 == ETAG_UNDEFINED) { *out_res = ETAG_FALSE; return 1; }
        if ((a0 & PTAG_MASK) == PTAG_STRING) {
            const uint8_t *sc = cage + (uint32_t)a0;
            uint32_t sm; memcpy(&sm, sc, 4);
            const uint8_t *sd; uint32_t sl, sb;
            double dv;
            if ((sm & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, sc, sm, &sd, &sl, &sb)
                && parse_ascii_decimal_fast(sd, sl, 0, &dv)) {
                *out_res = isfinite(dv) ? ETAG_TRUE : ETAG_FALSE;
                return 1;
            }
        }
        return 0;
    }
    if (bid == 80u) {
        if (slow_argc == 0u) { *out_res = f64_to_u64(0.0); return 1; }
        uint64_t a0 = slow_args[0];
        if (a0 < FIRST_TAG_BITS) { *out_res = a0; return 1; }
        if (a0 == ETAG_NULL || a0 == ETAG_FALSE) { *out_res = f64_to_u64(0.0); return 1; }
        if (a0 == ETAG_TRUE) { *out_res = f64_to_u64(1.0); return 1; }
        if (a0 == ETAG_UNDEFINED) { *out_res = f64_to_u64(NAN); return 1; }
        if ((a0 & PTAG_MASK) == PTAG_STRING) {
            const uint8_t *sc = cage + (uint32_t)a0;
            uint32_t sm; memcpy(&sm, sc, 4);
            const uint8_t *sd; uint32_t sl, sb;
            double dv;
            if ((sm & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, sc, sm, &sd, &sl, &sb)
                && parse_ascii_decimal_fast(sd, sl, 0, &dv)) {
                *out_res = f64_to_u64(dv);
                return 1;
            }
        }
        return 0;
    }
    if (bid == 4u) {
        if (slow_argc == 0u) { *out_res = f64_to_u64(NAN); return 1; }
        uint64_t a0 = slow_args[0];
        if (a0 < FIRST_TAG_BITS) {
            double d = u64_to_f64(a0);
            *out_res = f64_to_u64(d == 0.0 ? 0.0 : d);
            return 1;
        }
        if ((a0 & PTAG_MASK) == PTAG_STRING) {
            const uint8_t *sc = cage + (uint32_t)a0;
            uint32_t sm; memcpy(&sm, sc, 4);
            const uint8_t *sd; uint32_t sl, sb;
            double dv;
            if ((sm & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, sc, sm, &sd, &sl, &sb)
                && parse_ascii_decimal_fast(sd, sl, 1, &dv)) {
                *out_res = f64_to_u64(dv);
                return 1;
            }
        }
        return 0;
    }
    if (bid == 569u) return ibex_try_str_substr_fast(vm, cage, slow_this, slow_args, slow_argc, out_res);
    if (bid == 290u) return ibex_try_str_last_index_of_fast(vm, cage, slow_this, slow_args, slow_argc, out_res);
    if (bid == 293u) return ibex_try_str_trim_start_fast(vm, cage, slow_this, out_res);
    if (bid == 84u) return ibex_try_number_to_fixed_fast(vm, cage, slow_this, slow_args, slow_argc, out_res);
    if (bid == 176u) return ibex_try_str_search_fast(vm, cage, slow_this, slow_args, slow_argc, out_res);
    if (bid == 382u) return ibex_try_str_locale_compare_fast(vm, cage, slow_this, slow_args, slow_argc, out_res);
    if (bid == 172u) return ibex_try_regexp_test_global_fast(vm, cage, slow_this, slow_args, slow_argc, out_res);
    if (bid == 46u) return ibex_try_array_concat_fast(vm, cage, slow_this, slow_args, slow_argc, out_res);
    if (bid == 254u) return ibex_try_reflect_apply_fast(vm, cage, slow_args, slow_argc, out_res);
    return 0;
}
