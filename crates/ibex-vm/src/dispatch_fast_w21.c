/*
 * Wave 21 C fast-path trampolines:
 *   1. `ibex_try_proxy_set_fast` — pure-C `CELL_PROXY` `[[Set]]` trap dispatch for
 *      `OP_PUT_BY_ID` / `OP_PUT_BY_VAL` on mutable ordinary/array targets (inline & overflow handler slots).
 *   2. `ibex_try_array_sort_fast` — pure-C stable insertion + bottom-up merge sort trampoline
 *      for `Array.prototype.sort(50)` with GC-rooted backing arrays (zero Rust FFI per comparison).
 */
#include "dispatch_abi.h"
#include "dispatch_fast_inline.h"
#include <math.h>
#include <string.h>

extern int32_t ibex_dispatch_enter(
    VmState *vm,
    const uint8_t *ip,
    uint64_t *regs,
    uint8_t *cage,
    Pic4 *ics,
    uint32_t budget
);
extern int ibex_try_array_hof_fast(
    VmState *vm, uint8_t *cage, CallFrame *fp, const uint8_t *ret_ip,
    uint32_t nbid, uint64_t arr_v, const uint64_t *args, uint32_t argc,
    uint32_t *io_budget, uint64_t *out_res
);
extern void ibex_slow_throw_proxy_set_falsy(VmState *vm) IBEX_COLD;
extern int32_t ibex_slow_check_proxy_set_invariants(VmState *vm, uint64_t target, uint64_t key, uint64_t val) IBEX_COLD;
extern double ibex_slow_to_number_raw(VmState *vm, uint64_t val_raw) IBEX_COLD;

static inline int w21_is_truthy(const uint8_t *cage, uint64_t v) {
    if (v == ETAG_TRUE) return 1;
    if (v == ETAG_FALSE || v == ETAG_UNDEFINED || v == ETAG_NULL) return 0;
    if (v < FIRST_TAG_BITS) {
        double d = u64_to_f64(v);
        return (d != 0.0 && d == d) ? 1 : 0;
    }
    uint64_t pt = v & PTAG_MASK;
    if (pt == PTAG_OBJECT) return 1;
    if (pt == PTAG_STRING) {
        uint32_t slen; memcpy(&slen, cage + (uint32_t)v + 4, 4);
        return slen != 0u;
    }
    if (pt == PTAG_BIGINT) {
        uint32_t blen; memcpy(&blen, cage + (uint32_t)v + 4, 4);
        return blen != 0u;
    }
    return ((v & ETAG_MASK) == ETAG_SYMBOL) ? 1 : 0;
}

/*
 * Pure-C `CELL_PROXY` `[[Set]]` trap trampoline (`OP_PUT_BY_ID` / `OP_PUT_BY_VAL`).
 * Returns: 0 = bail before calling trap, 1 = completed cleanly, 2 = threw/OOM/budget.
 */
int ibex_try_proxy_set_fast(
    VmState *vm,
    uint8_t *cage,
    CallFrame *fp,
    const uint8_t *ret_ip,
    uint64_t proxy_v,
    uint64_t key_v,
    uint64_t val_v,
    uint32_t *io_budget
) {
    if (__builtin_expect(vm->fuel_remaining_u64 != UINT64_MAX || vm->gc_stress, 0)) return 0;
    const uint8_t *px = cage + (uint32_t)proxy_v;
    uint32_t revoked, target, handler;
    memcpy(&revoked, px + 4, 4);
    memcpy(&target, px + 8, 4);
    memcpy(&handler, px + 12, 4);
    if (__builtin_expect(revoked != 0u || target == 0u || handler == 0u, 0)) return 0;

    const uint8_t *to = cage + target;
    uint32_t tmeta; memcpy(&tmeta, to, 4);
    uint32_t tkind = tmeta & 0xffu;
    if (tkind == CELL_OBJECT) {
        if (__builtin_expect((tmeta & (FLAG_FROZEN | FLAG_OBJ_NON_CONFIG)) != 0u, 0)) return 0;
    } else if (tkind == CELL_ARRAY) {
        uint32_t tprops; memcpy(&tprops, to + 16, 4);
        if (__builtin_expect(tprops != 0u || (tmeta & (FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) != 0u, 0)) return 0;
    } else {
        return 0;
    }

    const uint8_t *ho = cage + handler;
    uint64_t hhdr; memcpy(&hhdr, ho, 8);
    if (__builtin_expect(((uint32_t)hhdr & 0xffu) != CELL_OBJECT, 0)) return 0;
    uint32_t hsh = (uint32_t)(hhdr >> 32);
    uint32_t sl = 0xffffffffu;
    if (vm->proxy_set_shapes[0] == hsh) sl = vm->proxy_set_slots[0];
    else if (vm->proxy_set_shapes[1] == hsh) sl = vm->proxy_set_slots[1];
    else if (vm->proxy_set_shapes[2] == hsh) sl = vm->proxy_set_slots[2];
    else if (vm->proxy_set_shapes[3] == hsh) sl = vm->proxy_set_slots[3];
    if (__builtin_expect(sl == 0xffffffffu, 0)) return 0;

    uint32_t icap = (uint32_t)hhdr >> 16;
    uint32_t tsv;
    if (sl < icap) {
        memcpy(&tsv, ho + 16 + (size_t)sl * 4u, 4);
    } else {
        uint32_t ov_off; memcpy(&ov_off, ho + 8, 4);
        if (__builtin_expect(ov_off == 0u, 0)) return 0;
        uint32_t ov_len; memcpy(&ov_len, cage + ov_off + 8, 4);
        uint32_t oidx = sl - icap;
        if (__builtin_expect(oidx >= ov_len, 0)) return 0;
        memcpy(&tsv, cage + ov_off + 16 + (size_t)oidx * 4u, 4);
    }
    if (__builtin_expect((tsv & STAG_MASK) != STAG_OBJECT, 0)) return 0;
    uint32_t trap_off = tsv & ~7u;
    uint64_t trap_v = PTAG_OBJECT | (uint64_t)trap_off;
    uint64_t cl_hdr; memcpy(&cl_hdr, cage + trap_off, 8);
    if (__builtin_expect((uint8_t)cl_hdr != CELL_CLOSURE, 0)) return 0;
    uint32_t cl_mod; memcpy(&cl_mod, cage + trap_off + 20, 4);
    if (__builtin_expect(cl_mod != vm->cur_module_id, 0)) return 0;
    uint32_t fn_id = (uint32_t)(cl_hdr >> 32);
    if (__builtin_expect(fn_id >= vm->num_funcs, 0)) return 0;
    FuncExecMeta *cfm = &vm->funcs[fn_id];
    if (__builtin_expect((cfm->flags & FUNC_FLAG_CLASS_CTOR) != 0u || cfm->code == NULL
        || (cfm->aot_fn != NULL && vm->aot_depth >= IBEX_AOT_MAX_DEPTH), 0)) return 0;

    uint64_t norm_key = key_v;
    if ((key_v & PTAG_MASK) != PTAG_STRING && (key_v & ETAG_MASK) != ETAG_SYMBOL) {
        if (key_v < UINT64_C(0x41e0000000000000)) {
            double kd = u64_to_f64(key_v);
            if (!(kd >= 0.0 && kd <= 2147483647.0)) return 0;
            int32_t ki = (int32_t)kd;
            if ((double)ki != kd) return 0;
            if (ki <= 9 && vm->ascii_chars[(uint8_t)('0' + ki)] != 0u) {
                norm_key = PTAG_STRING | (uint64_t)vm->ascii_chars[(uint8_t)('0' + ki)];
            } else {
                char nb[12]; uint32_t p = 12u, n = (uint32_t)ki;
                do { nb[--p] = (char)('0' + (n % 10u)); n /= 10u; } while (n != 0u);
                uint32_t nl = 12u - p, sz = (16u + nl + 7u) & ~7u;
                if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < sz) return 0;
                uint32_t off = vm->nursery_ptr; vm->nursery_ptr = off + sz;
                uint8_t *d = cage + off;
                uint64_t h0 = (uint64_t)CELL_STRING_INLINE | ((uint64_t)nl << 32), h1 = (uint64_t)nl << 32;
                memcpy(d, &h0, 8); memcpy(d + 8, &h1, 8); memcpy(d + 16, nb + p, nl);
                norm_key = PTAG_STRING | (uint64_t)off;
            }
        } else {
            return 0;
        }
    }

    CallFrame *hfp = fp + 1;
    CallFrame *cfp = hfp + 1;
    uint64_t *hregs = fp->regs + fp->num_regs;
    uint16_t cnregs = cfm->num_regs < 4u ? 4u : cfm->num_regs;
    if (__builtin_expect(cfp >= vm->frames_end || (size_t)(vm->reg_stack_end - hregs) < (size_t)(3u + cnregs), 0)) return 0;

    CallFrame *prev_entry_fp = vm->entry_fp;
    const uint8_t *prev_cur_ip = vm->cur_ip;
    uint32_t budget = *io_budget;

    /* Root (target, norm_key, val) across the trap for post-trap ES2024 §10.5.9 invariant check. */
    hregs[0] = PTAG_OBJECT | (uint64_t)target;
    hregs[1] = norm_key;
    hregs[2] = val_v;
    hfp->saved_ip = ret_ip;
    hfp->saved_regs = fp->regs;
    hfp->saved_ics = NULL;
    hfp->regs = hregs;
    hfp->closure = fp->closure;
    hfp->this_val = fp->this_val;
    uint64_t hfmeta = (uint64_t)fp->fn_id | ((uint64_t)3u << 32);
    memcpy(&hfp->fn_id, &hfmeta, 8);
    hfp->argc = 0u;
    hfp->mod_id = fp->mod_id;

    uint64_t *cregs = hregs + 3;
    cregs[0] = hregs[0];
    cregs[1] = hregs[1];
    cregs[2] = hregs[2];
    cregs[3] = proxy_v;
    if (cnregs > 4u) fill_undef_regs(cregs, 4u, cnregs);
    cfp->saved_ip = ret_ip;
    cfp->saved_regs = hregs;
    cfp->saved_ics = NULL;
    cfp->regs = cregs;
    cfp->closure = trap_v;
    cfp->this_val = PTAG_OBJECT | (uint64_t)handler;
    uint64_t cfmeta = (uint64_t)fn_id | ((uint64_t)cnregs << 32) | ((uint64_t)0u << 48) | ((uint64_t)0u << 56);
    memcpy(&cfp->fn_id, &cfmeta, 8);
    cfp->argc = 4u;
    cfp->mod_id = cl_mod;
    vm->entry_fp = cfp;
    vm->fp = cfp;

    uint64_t trap_res = ETAG_UNDEFINED;
    int32_t rc;
    if (cfm->aot_fn != NULL) {
        vm->aot_depth++;
        vm->fuel_budget_left = budget;
        rc = cfm->aot_fn(vm, cfp, &trap_res);
        vm->aot_depth--;
        budget = vm->fuel_budget_left;
    } else {
        rc = ibex_dispatch_enter(vm, cfm->code, cregs, cage, cfm->ics, budget);
        trap_res = vm->return_val;
        budget = vm->fuel_budget_left;
    }
    cage = vm->cage_base;
    vm->entry_fp = prev_entry_fp;
    vm->fp = fp;
    vm->cur_ip = prev_cur_ip;
    *io_budget = budget;
    if (__builtin_expect(rc != DISPATCH_OK, 0)) return 2;

    if (__builtin_expect(!w21_is_truthy(cage, trap_res), 0)) {
        vm->cur_ip = ret_ip;
        vm->fuel_budget_left = budget;
        ibex_slow_throw_proxy_set_falsy(vm);
        *io_budget = vm->fuel_budget_left;
        return 2;
    }

    /* Post-trap ES2024 §10.5.9 invariant check if the trap froze/restricted `target`. */
    const uint8_t *to2 = cage + (uint32_t)hregs[0];
    uint32_t tmeta2; memcpy(&tmeta2, to2, 4);
    uint32_t tkind2 = tmeta2 & 0xffu;
    int need_inv = 0;
    if (tkind2 == CELL_OBJECT) {
        need_inv = (tmeta2 & (FLAG_FROZEN | FLAG_OBJ_NON_CONFIG)) != 0u;
    } else if (tkind2 == CELL_ARRAY) {
        uint32_t tprops2; memcpy(&tprops2, to2 + 16, 4);
        need_inv = tprops2 != 0u || (tmeta2 & (FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) != 0u;
    } else {
        need_inv = 1;
    }
    if (__builtin_expect(need_inv, 0)) {
        vm->fp = hfp;
        vm->cur_ip = ret_ip;
        vm->fuel_budget_left = budget;
        int32_t ok = ibex_slow_check_proxy_set_invariants(vm, hregs[0], hregs[1], hregs[2]);
        budget = vm->fuel_budget_left;
        vm->fp = fp;
        *io_budget = budget;
        if (!ok) return 2;
        vm->cur_ip = prev_cur_ip;
    }
    return 1;
}

static inline int sort_call_cmp(
    VmState *vm,
    CallFrame *hfp,
    uint64_t *hregs,
    const uint8_t *ret_ip,
    uint32_t cl_mod,
    uint32_t fn_id,
    FuncExecMeta *cfm,
    uint16_t cnregs,
    uint64_t a,
    uint64_t b,
    uint32_t *io_budget,
    int *out_gt
) {
    CallFrame *cfp = hfp + 1;
    uint64_t *cregs = hregs + 4;
    uint8_t *cage = vm->cage_base;
    cregs[0] = a;
    cregs[1] = b;
    if (cnregs > 2u) fill_undef_regs(cregs, 2u, cnregs);
    cfp->saved_ip = ret_ip;
    cfp->saved_regs = hregs;
    cfp->saved_ics = NULL;
    cfp->regs = cregs;
    cfp->closure = hregs[1];
    cfp->this_val = ETAG_UNDEFINED;
    uint64_t cfmeta = (uint64_t)fn_id | ((uint64_t)cnregs << 32);
    memcpy(&cfp->fn_id, &cfmeta, 8);
    cfp->argc = 2u;
    cfp->mod_id = cl_mod;
    vm->entry_fp = cfp;
    vm->fp = cfp;

    uint64_t rv = ETAG_UNDEFINED;
    int32_t rc;
    uint32_t budget = *io_budget;
    if (cfm->aot_fn != NULL) {
        vm->aot_depth++;
        vm->fuel_budget_left = budget;
        rc = cfm->aot_fn(vm, cfp, &rv);
        vm->aot_depth--;
        budget = vm->fuel_budget_left;
    } else {
        rc = ibex_dispatch_enter(vm, cfm->code, cregs, cage, cfm->ics, budget);
        rv = vm->return_val;
        budget = vm->fuel_budget_left;
    }
    *io_budget = budget;
    if (__builtin_expect(rc != DISPATCH_OK, 0)) return 0;
    if (__builtin_expect(rv < FIRST_TAG_BITS, 1)) {
        double d = u64_to_f64(rv);
        *out_gt = (d > 0.0) ? 1 : 0;
        return 1;
    }
    if (rv == ETAG_TRUE) { *out_gt = 1; return 1; }
    if (rv == ETAG_FALSE || rv == ETAG_UNDEFINED || rv == ETAG_NULL) { *out_gt = 0; return 1; }
    vm->fp = hfp;
    vm->cur_ip = ret_ip;
    vm->fuel_budget_left = budget;
    double d = ibex_slow_to_number_raw(vm, rv);
    *io_budget = vm->fuel_budget_left;
    if (__builtin_expect(vm->status != DISPATCH_OK, 0)) return 0;
    *out_gt = (d > 0.0) ? 1 : 0;
    return 1;
}

static inline uint32_t alloc_nursery_sv_arr(VmState *vm, uint8_t *cage, uint32_t len, uint32_t *out_st_off) {
    uint32_t sv_sz = (16u + len * 4u + 7u) & ~7u;
    uint32_t tot = sv_sz + 24u;
    if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < tot) return 0u;
    uint32_t st_off = vm->nursery_ptr;
    uint32_t arr_off = st_off + sv_sz;
    vm->nursery_ptr = arr_off + 24u;
    uint8_t *st = cage + st_off;
    uint64_t sw0 = (uint64_t)CELL_SV_ARRAY | ((uint64_t)len << 32);
    uint64_t sw1 = (uint64_t)len;
    memcpy(st, &sw0, 8);
    memcpy(st + 8, &sw1, 8);
    uint8_t *ar = cage + arr_off;
    uint64_t aw0 = (uint64_t)(CELL_ARRAY | (1u << 16)) | ((uint64_t)len << 32);
    uint64_t aw1 = (uint64_t)vm->array_proto | ((uint64_t)st_off << 32);
    uint64_t aw2 = ((uint64_t)vm->empty_shape_id) << 32;
    memcpy(ar, &aw0, 8);
    memcpy(ar + 8, &aw1, 8);
    memcpy(ar + 16, &aw2, 8);
    *out_st_off = st_off;
    return arr_off;
}

static inline uint32_t alloc_nursery_dbl_arr(VmState *vm, uint8_t *cage, uint32_t len, uint32_t *out_st_off) {
    uint32_t da_sz = (16u + len * 8u + 7u) & ~7u;
    uint32_t tot = da_sz + 24u;
    if (vm->nursery_end < vm->nursery_ptr || vm->nursery_end - vm->nursery_ptr < tot) return 0u;
    uint32_t st_off = vm->nursery_ptr;
    uint32_t arr_off = st_off + da_sz;
    vm->nursery_ptr = arr_off + 24u;
    uint8_t *st = cage + st_off;
    uint64_t sw0 = (uint64_t)CELL_DOUBLE_ARRAY | ((uint64_t)len << 32);
    uint64_t sw1 = (uint64_t)len;
    memcpy(st, &sw0, 8);
    memcpy(st + 8, &sw1, 8);
    uint8_t *ar = cage + arr_off;
    uint64_t aw0 = (uint64_t)CELL_ARRAY | ((uint64_t)len << 32);
    uint64_t aw1 = (uint64_t)vm->array_proto | ((uint64_t)st_off << 32);
    uint64_t aw2 = ((uint64_t)vm->empty_shape_id) << 32;
    memcpy(ar, &aw0, 8);
    memcpy(ar + 8, &aw1, 8);
    memcpy(ar + 16, &aw2, 8);
    *out_st_off = st_off;
    return arr_off;
}

static inline uint64_t read_sort_elem(const uint8_t *cage, uint32_t arr_off, uint32_t ek, uint32_t idx) {
    uint32_t st_off; memcpy(&st_off, cage + arr_off + 12, 4);
    if (ek == 0u) {
        uint64_t v; memcpy(&v, cage + st_off + 16 + (size_t)idx * 8u, 8);
        return v;
    }
    uint32_t sv; memcpy(&sv, cage + st_off + 16 + (size_t)idx * 4u, 4);
    return unpack_sv(cage, sv);
}

static inline uint64_t read_sort_raw(const uint8_t *cage, uint32_t arr_off, uint32_t ek, uint32_t idx) {
    uint32_t st_off; memcpy(&st_off, cage + arr_off + 12, 4);
    if (ek == 0u) {
        uint64_t v; memcpy(&v, cage + st_off + 16 + (size_t)idx * 8u, 8);
        return v;
    }
    uint32_t sv; memcpy(&sv, cage + st_off + 16 + (size_t)idx * 4u, 4);
    return (uint64_t)sv;
}

static inline void write_sort_raw(VmState *vm, uint8_t *cage, uint32_t arr_off, uint32_t ek, uint32_t idx, uint64_t raw) {
    uint32_t st_off; memcpy(&st_off, cage + arr_off + 12, 4);
    if (ek == 0u) {
        memcpy(cage + st_off + 16 + (size_t)idx * 8u, &raw, 8);
    } else {
        uint32_t sv = (uint32_t)raw;
        memcpy(cage + st_off + 16 + (size_t)idx * 4u, &sv, 4);
        check_write_barrier(vm, cage, st_off, sv);
    }
}

static inline int sort_ascii_str_gt(const VmState *vm, const uint8_t *cage, uint32_t sv_a, uint32_t sv_b) {
    uint32_t oa = sv_a & ~7u, ob = sv_b & ~7u;
    if (oa == ob) return 0;
    const uint8_t *sa = cage + oa, *sb = cage + ob;
    uint32_t ma, mb; memcpy(&ma, sa, 4); memcpy(&mb, sb, 4);
    const uint8_t *da, *db; uint32_t la, lb, ba, bb;
    str_raw_view(vm, cage, sa, ma, &da, &la, &ba);
    str_raw_view(vm, cage, sb, mb, &db, &lb, &bb);
    uint32_t mn = (la < lb) ? la : lb;
    int c = (mn > 0u) ? memcmp(da, db, mn) : 0;
    return (c != 0) ? (c > 0) : (la > lb);
}

/*
 * Pure-C default lexicographical sort for dense ASCII string arrays (`arr.sort()` with argc == 0).
 * Zero Rust FFI, zero callbacks, stable insertion + merge sort directly in the backing array.
 */
static int try_array_sort_ascii_default(VmState *vm, uint8_t *cage, uint64_t arr_v, uint32_t alen, uint32_t st_off, uint64_t *out_res) {
    if (alen > 512u) return 0;
    const uint32_t *sp = (const uint32_t *)(cage + st_off + 16);
    uint32_t buf_a[512], buf_b[512];
    for (uint32_t i = 0u; i < alen; i++) {
        uint32_t sv = sp[i];
        if ((sv & STAG_MASK) != STAG_STRING) return 0;
        const uint8_t *s = cage + (sv & ~7u);
        uint32_t sm; memcpy(&sm, s, 4);
        const uint8_t *sd; uint32_t sl, sb;
        if ((sm & FLAG_TWO_BYTE) != 0u || !str_raw_view(vm, cage, s, sm, &sd, &sl, &sb)) return 0;
        buf_a[i] = sv;
    }
    const uint32_t RUN = 16u;
    for (uint32_t start = 0u; start < alen; start += RUN) {
        uint32_t end = start + RUN;
        if (end > alen) end = alen;
        for (uint32_t i = start + 1u; i < end; i++) {
            uint32_t key = buf_a[i];
            uint32_t j = i;
            while (j > start && sort_ascii_str_gt(vm, cage, buf_a[j - 1u], key)) {
                buf_a[j] = buf_a[j - 1u];
                j--;
            }
            buf_a[j] = key;
        }
    }
    uint32_t *src = buf_a, *dst = buf_b;
    for (uint32_t width = RUN; width < alen; width <<= 1) {
        for (uint32_t left = 0u; left < alen; left += (width << 1)) {
            uint32_t mid = left + width; if (mid > alen) mid = alen;
            uint32_t right = left + (width << 1); if (right > alen) right = alen;
            uint32_t i = left, j = mid, k = left;
            while (i < mid && j < right) {
                dst[k++] = sort_ascii_str_gt(vm, cage, src[i], src[j]) ? src[j++] : src[i++];
            }
            while (i < mid) dst[k++] = src[i++];
            while (j < right) dst[k++] = src[j++];
        }
        uint32_t *t = src; src = dst; dst = t;
    }
    memcpy(cage + st_off + 16, src, (size_t)alen * 4u);
    *out_res = arr_v;
    return 1;
}

/*
 * Pure-C stable insertion + bottom-up merge sort trampoline for `Array.prototype.sort(50)`.
 * Eliminates Rust<->C FFI per comparison on dense `PackedDouble`/`PackedSmi` arrays (`len <= 4096`).
 * Returns: 0 = bail before running comparator, 1 = completed, 2 = threw/OOM/budget.
 */
int ibex_try_array_sort_fast(
    VmState *vm,
    uint8_t *cage,
    CallFrame *fp,
    const uint8_t *ret_ip,
    uint64_t arr_v,
    const uint64_t *args,
    uint32_t argc,
    uint32_t *io_budget,
    uint64_t *out_res
) {
    if (__builtin_expect(vm->fuel_remaining_u64 != UINT64_MAX || vm->gc_stress || argc > 1u, 0)) return 0;
    if (__builtin_expect((arr_v & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;

    uint32_t arr_off = (uint32_t)arr_v;
    const uint8_t *ao = cage + arr_off;
    uint64_t ahdr; memcpy(&ahdr, ao, 8);
    uint32_t ameta = (uint32_t)ahdr, alen = (uint32_t)(ahdr >> 32);
    uint32_t ek = ameta >> 16;
    if (__builtin_expect((ameta & (0xffu | FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) != CELL_ARRAY
        || ek > 1u || alen > 4096u, 0)) return 0;
    uint32_t aprops; memcpy(&aprops, ao + 16, 4);
    if (__builtin_expect(aprops != 0u, 0)) return 0;

    if (argc == 0u || args[0] == ETAG_UNDEFINED) {
        if (alen <= 1u) { *out_res = arr_v; return 1; }
        if (ek != 1u) return 0;
        uint32_t st_off; memcpy(&st_off, ao + 12, 4);
        if (st_off == 0u) return 0;
        uint32_t st_len; memcpy(&st_len, cage + st_off + 8, 4);
        if (alen > st_len) return 0;
        return try_array_sort_ascii_default(vm, cage, arr_v, alen, st_off, out_res);
    }

    uint64_t cmp_v = args[0];
    if (__builtin_expect((cmp_v & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;

    uint32_t cmp_off = (uint32_t)cmp_v;
    uint64_t cl_hdr; memcpy(&cl_hdr, cage + cmp_off, 8);
    if (__builtin_expect((uint8_t)cl_hdr != CELL_CLOSURE, 0)) return 0;
    uint32_t cl_mod; memcpy(&cl_mod, cage + cmp_off + 20, 4);
    if (__builtin_expect(cl_mod != vm->cur_module_id, 0)) return 0;
    uint32_t fn_id = (uint32_t)(cl_hdr >> 32);
    if (__builtin_expect(fn_id >= vm->num_funcs, 0)) return 0;
    FuncExecMeta *cfm = &vm->funcs[fn_id];
    if (__builtin_expect((cfm->flags & FUNC_FLAG_CLASS_CTOR) != 0u || cfm->code == NULL
        || (cfm->aot_fn != NULL && vm->aot_depth >= IBEX_AOT_MAX_DEPTH), 0)) return 0;

    if (alen <= 1u) {
        *out_res = arr_v;
        return 1;
    }

    uint32_t st_off; memcpy(&st_off, ao + 12, 4);
    if (__builtin_expect(st_off == 0u, 0)) return 0;
    uint32_t st_len; memcpy(&st_len, cage + st_off + 8, 4);
    if (__builtin_expect(alen > st_len, 0)) return 0;

    /* Pre-scan for holes or `undefined` (ES2024 sorts undefineds to end without calling cmp). */
    if (ek == 0u) {
        const uint64_t *dp = (const uint64_t *)(cage + st_off + 16);
        for (uint32_t i = 0u; i < alen; i++) {
            if (__builtin_expect(dp[i] == ETAG_EMPTY || dp[i] == ETAG_UNDEFINED, 0)) return 0;
        }
    } else {
        const uint32_t *sp = (const uint32_t *)(cage + st_off + 16);
        for (uint32_t i = 0u; i < alen; i++) {
            if (__builtin_expect(sp[i] == SV_EMPTY || sp[i] == SV_UNDEFINED, 0)) return 0;
        }
    }

    CallFrame *hfp = fp + 1;
    CallFrame *cfp = hfp + 1;
    uint64_t *hregs = fp->regs + fp->num_regs;
    uint16_t cnregs = cfm->num_regs < 2u ? 2u : cfm->num_regs;
    if (__builtin_expect(cfp >= vm->frames_end || (size_t)(vm->reg_stack_end - hregs) < (size_t)(4u + cnregs), 0)) return 0;

    /* Allocate GC-rooted items + tmp working arrays in nursery (bail cleanly before cmp if full). */
    uint32_t saved_np = vm->nursery_ptr;
    uint32_t items_st = 0u, tmp_st = 0u;
    uint32_t items_off = (ek == 0u)
        ? alloc_nursery_dbl_arr(vm, cage, alen, &items_st)
        : alloc_nursery_sv_arr(vm, cage, alen, &items_st);
    uint32_t tmp_off = (items_off != 0u)
        ? ((ek == 0u) ? alloc_nursery_dbl_arr(vm, cage, alen, &tmp_st)
                      : alloc_nursery_sv_arr(vm, cage, alen, &tmp_st))
        : 0u;
    if (__builtin_expect(tmp_off == 0u, 0)) {
        vm->nursery_ptr = saved_np;
        return 0;
    }

    size_t copy_bytes = (size_t)alen * (ek == 0u ? 8u : 4u);
    memcpy(cage + items_st + 16, cage + st_off + 16, copy_bytes);
    memcpy(cage + tmp_st + 16, cage + st_off + 16, copy_bytes);

    hregs[0] = arr_v;
    hregs[1] = cmp_v;
    hregs[2] = PTAG_OBJECT | (uint64_t)items_off;
    hregs[3] = PTAG_OBJECT | (uint64_t)tmp_off;

    hfp->saved_ip = ret_ip;
    hfp->saved_regs = fp->regs;
    hfp->saved_ics = NULL;
    hfp->regs = hregs;
    hfp->closure = fp->closure;
    hfp->this_val = arr_v;
    uint64_t hfmeta = (uint64_t)fp->fn_id | ((uint64_t)4u << 32);
    memcpy(&hfp->fn_id, &hfmeta, 8);
    hfp->argc = 0u;
    hfp->mod_id = fp->mod_id;

    CallFrame *prev_entry_fp = vm->entry_fp;
    const uint8_t *prev_cur_ip = vm->cur_ip;
    uint32_t budget = *io_budget;

    /* Phase 1: stable insertion sort on runs of size <= 16 directly in items_arr (hregs[2]). */
    const uint32_t RUN = 16u;
    for (uint32_t start = 0u; start < alen; start += RUN) {
        uint32_t end = start + RUN;
        if (end > alen) end = alen;
        for (uint32_t i = start + 1u; i < end; i++) {
            uint32_t j = i;
            while (j > start) {
                cage = vm->cage_base;
                uint32_t cur_items = (uint32_t)hregs[2];
                uint64_t a = read_sort_elem(cage, cur_items, ek, j - 1u);
                uint64_t b = read_sort_elem(cage, cur_items, ek, j);
                int gt = 0;
                if (!sort_call_cmp(vm, hfp, hregs, ret_ip, cl_mod, fn_id, cfm, cnregs, a, b, &budget, &gt)) {
                    goto L_sort_err;
                }
                if (!gt) break;
                cage = vm->cage_base;
                cur_items = (uint32_t)hregs[2];
                uint64_t ra = read_sort_raw(cage, cur_items, ek, j - 1u);
                uint64_t rb = read_sort_raw(cage, cur_items, ek, j);
                write_sort_raw(vm, cage, cur_items, ek, j - 1u, rb);
                write_sort_raw(vm, cage, cur_items, ek, j, ra);
                j--;
            }
        }
    }

    /* Phase 2: stable bottom-up merge sort ping-ponging between hregs[2] (src) and hregs[3] (dst). */
    int src_slot = 2;
    for (uint32_t width = RUN; width < alen; width <<= 1) {
        int dst_slot = src_slot ^ 1;
        for (uint32_t left = 0u; left < alen; left += (width << 1)) {
            uint32_t mid = left + width;
            if (mid > alen) mid = alen;
            uint32_t right = left + (width << 1);
            if (right > alen) right = alen;

            uint32_t i = left, j = mid, k = left;
            if (mid < right) {
                /* Fast check if already sorted across boundary: src[mid-1] <= src[mid]. */
                cage = vm->cage_base;
                uint32_t s_off = (uint32_t)hregs[src_slot];
                uint64_t a = read_sort_elem(cage, s_off, ek, mid - 1u);
                uint64_t b = read_sort_elem(cage, s_off, ek, mid);
                int gt = 0;
                if (!sort_call_cmp(vm, hfp, hregs, ret_ip, cl_mod, fn_id, cfm, cnregs, a, b, &budget, &gt)) {
                    goto L_sort_err;
                }
                if (!gt) {
                    cage = vm->cage_base;
                    uint32_t s_arr = (uint32_t)hregs[src_slot];
                    uint32_t d_arr = (uint32_t)hregs[dst_slot];
                    for (uint32_t t = left; t < right; t++) {
                        uint64_t r = read_sort_raw(cage, s_arr, ek, t);
                        write_sort_raw(vm, cage, d_arr, ek, t, r);
                    }
                    continue;
                }
                while (i < mid && j < right) {
                    cage = vm->cage_base;
                    uint32_t s_arr = (uint32_t)hregs[src_slot];
                    uint64_t va = read_sort_elem(cage, s_arr, ek, i);
                    uint64_t vb = read_sort_elem(cage, s_arr, ek, j);
                    int gt2 = 0;
                    if (!sort_call_cmp(vm, hfp, hregs, ret_ip, cl_mod, fn_id, cfm, cnregs, va, vb, &budget, &gt2)) {
                        goto L_sort_err;
                    }
                    cage = vm->cage_base;
                    s_arr = (uint32_t)hregs[src_slot];
                    uint32_t d_arr = (uint32_t)hregs[dst_slot];
                    if (gt2) {
                        uint64_t r = read_sort_raw(cage, s_arr, ek, j++);
                        write_sort_raw(vm, cage, d_arr, ek, k++, r);
                    } else {
                        uint64_t r = read_sort_raw(cage, s_arr, ek, i++);
                        write_sort_raw(vm, cage, d_arr, ek, k++, r);
                    }
                }
            }
            cage = vm->cage_base;
            uint32_t s_arr = (uint32_t)hregs[src_slot];
            uint32_t d_arr = (uint32_t)hregs[dst_slot];
            while (i < mid) {
                uint64_t r = read_sort_raw(cage, s_arr, ek, i++);
                write_sort_raw(vm, cage, d_arr, ek, k++, r);
            }
            while (j < right) {
                uint64_t r = read_sort_raw(cage, s_arr, ek, j++);
                write_sort_raw(vm, cage, d_arr, ek, k++, r);
            }
        }
        src_slot = dst_slot;
    }

    /* Phase 3: write sorted results back to target array (GC-safe; fallback if comparator mutated arr). */
    cage = vm->cage_base;
    uint32_t fin_arr = (uint32_t)hregs[0];
    uint32_t fin_src = (uint32_t)hregs[src_slot];
    uint8_t *fao = cage + fin_arr;
    uint64_t fhdr; memcpy(&fhdr, fao, 8);
    uint32_t fmeta = (uint32_t)fhdr, flen = (uint32_t)(fhdr >> 32);
    uint32_t fprops; memcpy(&fprops, fao + 16, 4);
    uint32_t fst_off; memcpy(&fst_off, fao + 12, 4);
    uint32_t fst_len = 0u;
    if (fst_off != 0u) memcpy(&fst_len, cage + fst_off + 8, 4);

    if (__builtin_expect((fmeta & (0xffu | FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) == CELL_ARRAY
        && (fmeta >> 16) == ek && fprops == 0u && fst_off != 0u && flen >= alen && fst_len >= alen, 1)) {
        uint32_t s_st; memcpy(&s_st, cage + fin_src + 12, 4);
        if (ek == 0u) {
            memcpy(cage + fst_off + 16, cage + s_st + 16, (size_t)alen * 8u);
        } else {
            const uint32_t *src_sv = (const uint32_t *)(cage + s_st + 16);
            uint32_t *dst_sv = (uint32_t *)(cage + fst_off + 16);
            for (uint32_t i = 0u; i < alen; i++) {
                uint32_t sv = src_sv[i];
                dst_sv[i] = sv;
                check_write_barrier(vm, cage, fst_off, sv);
            }
        }
    } else {
        for (uint32_t i = 0u; i < alen; i++) {
            cage = vm->cage_base;
            uint64_t v = read_sort_elem(cage, (uint32_t)hregs[src_slot], ek, i);
            vm->fp = hfp;
            vm->cur_ip = ret_ip;
            vm->fuel_budget_left = budget;
            int32_t perr = ibex_slow_put_by_val(vm, hregs[0], f64_to_u64((double)i), v);
            budget = vm->fuel_budget_left;
            if (__builtin_expect(perr != 0, 0)) goto L_sort_err;
        }
    }

    vm->entry_fp = prev_entry_fp;
    vm->fp = fp;
    vm->cur_ip = prev_cur_ip;
    *io_budget = budget;
    *out_res = hregs[0];
    return 1;

L_sort_err:
    vm->entry_fp = prev_entry_fp;
    vm->fp = fp;
    vm->cur_ip = prev_cur_ip;
    *io_budget = budget;
    return 2;
}

/*
 * AOT slow-call native wrapper: routes `Array.prototype.{map,filter,reduce,forEach,some,every,find,sort}`
 * through the C trampolines (`ibex_try_array_hof_fast` / `ibex_try_array_sort_fast`) before falling back
 * to `ibex_slow_call_native`, so AOT-compiled callers avoid Rust<->C callback re-entry too.
 */
uint64_t ibex_aot_call_native_or_hof(
    VmState *vm,
    uint64_t callee,
    uint64_t this_val,
    const uint64_t *args,
    uint32_t argc
) {
    uint8_t *cage = vm->cage_base;
    if (__builtin_expect((callee & PTAG_MASK) == PTAG_OBJECT && vm->fp != NULL && vm->aot_depth < 64u, 1)) {
        uint64_t nhdr; memcpy(&nhdr, cage + (uint32_t)callee, 8);
        if (((uint32_t)nhdr & 0xffu) == CELL_NATIVE_FN) {
            uint32_t nbid = (uint32_t)(nhdr >> 32);
            if ((nbid >= 39u && nbid <= 45u) || (nbid == 50u && argc <= 1u)) {
                uint32_t budget = vm->fuel_budget_left;
                uint64_t out_res = ETAG_UNDEFINED;
                int k = (nbid == 50u)
                    ? ibex_try_array_sort_fast(vm, cage, vm->fp, vm->cur_ip, this_val, args, argc, &budget, &out_res)
                    : ibex_try_array_hof_fast(vm, cage, vm->fp, vm->cur_ip, nbid, this_val, args, argc, &budget, &out_res);
                vm->fuel_budget_left = budget;
                if (k == 1) return out_res;
                if (k == 2) return ETAG_UNDEFINED;
            }
        }
    }
    return ibex_slow_call_native(vm, callee, this_val, args, argc);
}

/*
 * Zero-FFI, zero-{value,done}-allocation C fast path for `OP_ITER_NEXT` / `OP_ITER_NEXT8`.
 * Returns: 0 = fallback to `ibex_slow_iter_next`, 1 = stepped (*out_val written), 2 = exhausted.
 */
int ibex_try_iter_next_raw(
    VmState *vm,
    uint8_t *cage,
    uint64_t iter_v,
    uint64_t next_v,
    uint64_t *out_val
) {
    if (__builtin_expect(vm->gc_stress || vm->iter_obj_shape == 0u
        || (iter_v & PTAG_MASK) != PTAG_OBJECT
        || (next_v & PTAG_MASK) != PTAG_OBJECT, 0)) {
        return 0;
    }
    uint64_t nhdr; memcpy(&nhdr, cage + (uint32_t)next_v, 8);
    if (__builtin_expect(((uint32_t)nhdr & 0xffu) != CELL_NATIVE_FN
        || (uint32_t)(nhdr >> 32) != 409u, 0)) {
        return 0;
    }
    uint8_t *it = cage + (uint32_t)iter_v;
    uint64_t ihdr; memcpy(&ihdr, it, 8);
    if (__builtin_expect(((uint32_t)ihdr & 0xffu) != CELL_OBJECT
        || (uint32_t)(ihdr >> 32) != vm->iter_obj_shape, 0)) {
        return 0;
    }
    uint32_t *isl = (uint32_t *)(it + 16);
    uint32_t kind_sv = isl[2];
    if ((kind_sv & 7u) != STAG_SMI) return 0;
    int32_t kind_raw = (int32_t)kind_sv >> 3;
    if ((kind_raw & 256) != 0) return 2;
    if (kind_raw == 0) {
        uint32_t tgt_sv = isl[0];
        if ((tgt_sv & 7u) != STAG_OBJECT) return 0;
        const uint8_t *arr = cage + (tgt_sv & ~7u);
        uint64_t ahdr; memcpy(&ahdr, arr, 8);
        uint32_t ameta = (uint32_t)ahdr, alen = (uint32_t)(ahdr >> 32);
        uint32_t st_off, props; memcpy(&st_off, arr + 12, 4); memcpy(&props, arr + 16, 4);
        if ((ameta & 0xffu) != CELL_ARRAY || props != 0u || (ameta >> 16) > 1u) return 0;
        uint32_t idx = ((isl[1] & 7u) == STAG_SMI) ? (uint32_t)((int32_t)isl[1] >> 3) : 0u;
        if (idx >= alen) {
            isl[2] = (256u << 3) | STAG_SMI; isl[0] = SV_UNDEFINED;
            return 2;
        }
        if (st_off == 0u) return 0;
        const uint8_t *st = cage + st_off;
        uint32_t st_len; memcpy(&st_len, st + 8, 4);
        if (idx >= st_len) return 0;
        if ((ameta >> 16) == 0u) {
            double dv; memcpy(&dv, st + 16 + (size_t)idx * 8u, 8);
            *out_val = f64_to_u64(dv);
            isl[1] = ((idx + 1u) << 3) | STAG_SMI;
            return 1;
        }
        uint32_t sv; memcpy(&sv, st + 16 + (size_t)idx * 4u, 4);
        if (sv == SV_EMPTY) return 0;
        *out_val = unpack_sv(cage, sv);
        isl[1] = ((idx + 1u) << 3) | STAG_SMI;
        return 1;
    }
    if (kind_raw == 4 || kind_raw == 5 || kind_raw == 6 || kind_raw == 7) {
        uint32_t tgt_sv = isl[0];
        if ((tgt_sv & 7u) != STAG_OBJECT) return 0;
        if (kind_raw == 6 && vm->nursery_ptr + 48u > vm->nursery_end) return 0;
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
                            *out_val = PTAG_OBJECT | (uint64_t)ar_off;
                        } else {
                            uint32_t sv = (kind_raw == 5) ? eslots[i + 1u] : eslots[i];
                            *out_val = unpack_sv(cage, sv);
                        }
                        uint32_t ni = i / stride + 1u;
                        isl[1] = (ni << 3) | STAG_SMI;
                        isl[3] = (it_ep << 3) | STAG_SMI;
                        return 1;
                    }
                    if (++skips > 64u) return 0;
                }
            }
        }
        isl[2] = ((uint32_t)(kind_raw | 256) << 3) | STAG_SMI;
        return 2;
    }
    return 0;
}

/* Shape-keyed zero-FFI C instanceof fast path (LLP 0023). */
int ibex_rt_instanceof_fast(
    const VmState *vm,
    const uint8_t *cage,
    uint64_t lhs,
    uint64_t rhs,
    uint32_t *out_res
) {
    if (__builtin_expect((rhs & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
    const uint8_t *ro = cage + (uint32_t)rhs;
    uint64_t rh0; memcpy(&rh0, ro, 8);
    uint32_t rk = (uint32_t)rh0 & 0xffu;
    if (rk != CELL_CLOSURE) {
        if (rk != CELL_NATIVE_FN || (uint32_t)(rh0 >> 32) == 160u) return 0;
    }
    uint32_t rproto, rprops;
    memcpy(&rproto, ro + 8, 4);
    memcpy(&rprops, ro + 16, 4);
    if (rproto != vm->function_proto || rprops == 0u) return 0;
    const uint8_t *po = cage + rprops;
    uint64_t ph0; memcpy(&ph0, po, 8);
    uint32_t pmeta = (uint32_t)ph0, psh = (uint32_t)(ph0 >> 32);
    if ((pmeta & 0xffu) != CELL_OBJECT || psh == 0u) return 0;
    const InstanceOfEntry *e = &vm->instanceof_cache[(psh * 2654435761u) & 15u];
    if (__builtin_expect(
            e->rhs_props_shape != psh || e->proto_epoch != vm->proto_epoch
                || (uint32_t)e->proto_slot >= (pmeta >> 16),
            0)) {
        return 0;
    }
    /* ES2024 OrdinaryHasInstance checks Type(lhs) is Object BEFORE reading rhs.prototype. */
    if ((lhs & PTAG_MASK) != PTAG_OBJECT) {
        *out_res = 0u;
        return 1;
    }
    uint32_t psv; memcpy(&psv, po + 16 + (size_t)e->proto_slot * 4u, 4);
    if (__builtin_expect((psv & STAG_MASK) != STAG_OBJECT, 0)) return 0;
    uint32_t target_proto = psv & ~7u;
    const uint8_t *lo = cage + (uint32_t)lhs;
    uint32_t lmeta; memcpy(&lmeta, lo, 4);
    uint32_t lk = lmeta & 0xffu, cur;
    if (lk == CELL_OBJECT) {
        memcpy(&cur, lo + 12, 4);
    } else if (lk == CELL_ARRAY || lk == CELL_PROMISE || lk == CELL_MAP || lk == CELL_SET
               || lk == CELL_WEAKMAP || lk == CELL_REGEXP || lk == CELL_CLOSURE
               || lk == CELL_NATIVE_FN) {
        memcpy(&cur, lo + 8, 4);
    } else {
        return 0;
    }
    for (int hop = 0; hop < 8; hop++) {
        if (cur == target_proto) { *out_res = 1u; return 1; }
        if (cur == 0u) { *out_res = 0u; return 1; }
        const uint8_t *co = cage + cur;
        uint32_t cm; memcpy(&cm, co, 4);
        if (__builtin_expect((cm & 0xffu) != CELL_OBJECT, 0)) return 0;
        memcpy(&cur, co + 12, 4);
    }
    return 0;
}

/* @ref LLP 0007.026#3-settled-design — shared C CreateDataProperty fast path (OP_DEFINE_OWN flags==0x1c, builtin 571, AOT) */
int ibex_try_create_data_prop_fast(
    VmState *vm,
    uint8_t *cage,
    uint64_t obj_v,
    uint64_t key_v,
    uint64_t val_v
) {
    if (__builtin_expect((obj_v & PTAG_MASK) != PTAG_OBJECT
        || (key_v & PTAG_MASK) != PTAG_STRING, 0)) return 0;
    uint32_t obj_off = (uint32_t)obj_v;
    uint8_t *obj = cage + obj_off;
    uint64_t ohdr; memcpy(&ohdr, obj, 8);
    uint32_t meta = (uint32_t)ohdr;
    if (__builtin_expect((meta & (0xffu | FLAG_FROZEN)) != CELL_OBJECT, 0)) return 0;
    uint32_t sh = (uint32_t)(ohdr >> 32), kptr = (uint32_t)key_v;
    const ByValEntry *be = inline_by_val_lookup_2way(vm, cage, vm->by_val_put, sh, kptr);
    if (__builtin_expect(be == NULL, 0)) return 0;
    uint32_t sk = be->slot_kind, bkind = sk >> 24, slot = sk & 0x007fffffu, sv;
    uint32_t icap = meta >> 16;
    if (bkind == PIC_ADD_INLINE && slot < icap
        && try_pack_sv_fast(vm, cage, val_v, &sv)) {
        memcpy(obj + 16 + (size_t)slot * 4u, &sv, 4);
        memcpy(obj + 4, &be->new_shape_id, 4);
        check_write_barrier(vm, cage, obj_off, sv);
        return 1;
    }
    if (bkind == PIC_ADD_OVERFLOW
        && ibex_try_put_add_overflow(vm, cage, obj_off, obj, icap, slot, be->new_shape_id, val_v)) {
        return 1;
    }
    if (bkind == PIC_OWN_INLINE && (sk & 0x00800000u) != 0u
        && (meta & FLAG_OBJ_NON_CONFIG) == 0u) {
        if (slot < icap && try_pack_sv_fast(vm, cage, val_v, &sv)) {
            memcpy(obj + 16 + (size_t)slot * 4u, &sv, 4);
            check_write_barrier(vm, cage, obj_off, sv);
            return 1;
        }
        if (slot >= icap) {
            uint32_t ov_off; memcpy(&ov_off, obj + 8, 4);
            if (ov_off != 0u) {
                uint32_t ov_len; memcpy(&ov_len, cage + ov_off + 8, 4);
                uint32_t ov_idx = slot - icap;
                if (ov_idx < ov_len && try_pack_sv_fast(vm, cage, val_v, &sv)) {
                    memcpy(cage + ov_off + 16 + (size_t)ov_idx * 4u, &sv, 4);
                    check_write_barrier(vm, cage, ov_off, sv);
                    return 1;
                }
            }
        }
    }
    return 0;
}
