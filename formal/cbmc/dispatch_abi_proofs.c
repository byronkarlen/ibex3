/*
 * CBMC Bounded Model Checking harnesses verifying security-critical C inline
 * helpers in `crates/ibex-vm/src/dispatch_abi.h` directly under symbolic
 * attacker-corrupted guest-cage inputs (`T1b` containment & NaN-box soundness).
 *
 * Run via `./scripts/verify-cbmc.sh` (zero edits to `dispatch_abi.h` / `dispatch*.c`).
 *
 * @ref LLP 0015#41-t1b-in-cage-attacker-sandbox-model-primary-host-boundary — CBMC C EPT & Value boundary proofs
 * @ref LLP 0007.001#12-design-fail-closed-ept_kind_buffer_ro--strict-read-only-buffers — CBMC fail-closed RO buffer proof
 */

#include <assert.h>
#include <math.h>
#include <stdint.h>
#include <string.h>

/* Portable IEEE-754 isfinite() avoiding glibc's __builtin_isfinite (no body in CBMC 5.95). */
#ifdef isfinite
#  undef isfinite
#endif
#define isfinite(x) (((double)(x) - (double)(x)) == 0.0)

/* Force portable C11 path (no target-specific inline ARM64 assembly) under CBMC. */
#ifdef __ARM_FEATURE_JSCVT
#  undef __ARM_FEATURE_JSCVT
#endif
#ifdef __ARM_ARCH_8_3__
#  undef __ARM_ARCH_8_3__
#endif
#ifdef __aarch64__
#  undef __aarch64__
#endif

#include "../../crates/ibex-vm/src/dispatch_abi.h"

extern uint8_t nondet_u8(void);
extern uint32_t nondet_u32(void);
extern uint64_t nondet_u64(void);
extern int nondet_int(void);

#define N_SLOTS 4u
#define MAX_BACKING 32u

static void init_symbolic_ept(
    VmState *vm,
    EptEntry gc[N_SLOTS],
    EptEntry arena[N_SLOTS],
    uint8_t gc_buf[N_SLOTS][MAX_BACKING],
    uint8_t arena_buf[N_SLOTS][MAX_BACKING]
) {
    memset(vm, 0, sizeof(*vm));
    uint32_t gc_len = nondet_u32();
    __CPROVER_assume(gc_len <= N_SLOTS);
    uint32_t arena_len = nondet_u32();
    __CPROVER_assume(arena_len <= N_SLOTS);

    for (uint32_t i = 0; i < N_SLOTS; i++) {
        uint32_t len = nondet_u32();
        __CPROVER_assume(len <= MAX_BACKING);
        gc[i].ptr = nondet_int() ? &gc_buf[i][0] : NULL;
        gc[i].byte_len = len;
        gc[i].tag_flags = nondet_u32();

        uint32_t alen = nondet_u32();
        __CPROVER_assume(alen <= MAX_BACKING);
        arena[i].ptr = nondet_int() ? &arena_buf[i][0] : NULL;
        arena[i].byte_len = alen;
        arena[i].tag_flags = nondet_u32();
    }
    vm->ept_entries = gc;
    vm->ept_len = gc_len;
    vm->arena_ept_entries = arena;
    vm->arena_ept_len = arena_len;
}

/* 1. Prove ept_resolve() bounds, kind, non-null, and 8-bit generation soundness for all u32 handles. */
void proof_ept_resolve_sound(void) {
    VmState vm;
    EptEntry gc[N_SLOTS], arena[N_SLOTS];
    uint8_t gc_buf[N_SLOTS][MAX_BACKING], arena_buf[N_SLOTS][MAX_BACKING];
    init_symbolic_ept(&vm, gc, arena, gc_buf, arena_buf);

    uint32_t handle = nondet_u32();
    uint32_t expected_kind = nondet_u32();
    uint8_t *out_ptr = NULL;
    uint32_t out_len = 0u;

    int ok = ept_resolve(&vm, handle, expected_kind, &out_ptr, &out_len);

    if (handle == 0u) {
        __CPROVER_assert(!ok, "null handle 0 must be rejected");
    }
    if ((handle & EPT_ARENA_BIT) == 0u && (((handle >> EPT_GEN_SHIFT) & EPT_GEN_MASK) == 0u)) {
        __CPROVER_assert(!ok, "GC handle with generation 0 must be rejected");
    }
    if (ok) {
        __CPROVER_assert(handle != 0u, "ok implies non-zero handle");
        __CPROVER_assert(out_ptr != NULL, "ok implies non-null pointer");
        if ((handle & EPT_ARENA_BIT) == 0u) {
            uint32_t idx = handle & EPT_INDEX_MASK;
            uint32_t hgen = (handle >> EPT_GEN_SHIFT) & EPT_GEN_MASK;
            __CPROVER_assert(hgen != 0u, "GC hgen non-zero");
            __CPROVER_assert(idx < vm.ept_len, "GC idx in bounds");
            __CPROVER_assert(gc[idx].ptr == out_ptr, "GC ptr exact match");
            __CPROVER_assert(gc[idx].byte_len == out_len, "GC len exact match");
            __CPROVER_assert((gc[idx].tag_flags & 0xffu) == expected_kind, "GC kind exact match");
            __CPROVER_assert(((gc[idx].tag_flags >> 16u) & EPT_GEN_MASK) == hgen, "GC gen exact match");
        } else {
            uint32_t idx = handle & ~EPT_ARENA_BIT;
            __CPROVER_assert(idx < vm.arena_ept_len, "arena idx in bounds");
            __CPROVER_assert(arena[idx].ptr == out_ptr, "arena ptr exact match");
            __CPROVER_assert(arena[idx].byte_len == out_len, "arena len exact match");
            __CPROVER_assert((arena[idx].tag_flags & 0xffu) == expected_kind, "arena kind exact match");
        }
    }
}

/* 2. Prove fail-closed EPT_KIND_BUFFER_RO write rejection in ept_resolve_buffer_rw vs _ro. */
void proof_ept_buffer_ro_and_rw_fail_closed(void) {
    VmState vm;
    EptEntry gc[N_SLOTS], arena[N_SLOTS];
    uint8_t gc_buf[N_SLOTS][MAX_BACKING], arena_buf[N_SLOTS][MAX_BACKING];
    init_symbolic_ept(&vm, gc, arena, gc_buf, arena_buf);

    uint32_t handle = nondet_u32();
    const uint8_t *ro_ptr = NULL;
    uint8_t *rw_ptr = NULL;
    uint32_t ro_len = 0u, rw_len = 0u;

    int ok_ro = ept_resolve_buffer_ro(&vm, handle, &ro_ptr, &ro_len);
    int ok_rw = ept_resolve_buffer_rw(&vm, handle, &rw_ptr, &rw_len);

    if (ok_rw) {
        __CPROVER_assert(ok_ro, "writable buffer must also resolve read-only");
        __CPROVER_assert(rw_ptr == ro_ptr && rw_len == ro_len, "ro/rw return identical backing");
        const EptEntry *e = ((handle & EPT_ARENA_BIT) == 0u)
            ? &gc[handle & EPT_INDEX_MASK]
            : &arena[handle & ~EPT_ARENA_BIT];
        __CPROVER_assert((e->tag_flags & 0xffu) == EPT_KIND_BUFFER, "rw strictly requires EPT_KIND_BUFFER");
        __CPROVER_assert((e->tag_flags & 0xffu) != EPT_KIND_BUFFER_RO, "rw strictly rejects EPT_KIND_BUFFER_RO");
    }
    if (ok_ro) {
        const EptEntry *e = ((handle & EPT_ARENA_BIT) == 0u)
            ? &gc[handle & EPT_INDEX_MASK]
            : &arena[handle & ~EPT_ARENA_BIT];
        uint32_t k = e->tag_flags & 0xffu;
        __CPROVER_assert(k == EPT_KIND_BUFFER || k == EPT_KIND_BUFFER_RO, "ro accepts only BUFFER or BUFFER_RO");
        if (k == EPT_KIND_BUFFER_RO) {
            __CPROVER_assert(!ok_rw, "EPT_KIND_BUFFER_RO must fail closed in ept_resolve_buffer_rw");
        }
    }
}

/* 3. Prove ept_resolve_typed_array_ro / _rw bounds safety for arbitrary corrupted TypedArrayCell cage bytes. */
void proof_ept_typed_array_ro_and_rw_bounds(void) {
    VmState vm;
    EptEntry gc[N_SLOTS], arena[N_SLOTS];
    uint8_t gc_buf[N_SLOTS][MAX_BACKING], arena_buf[N_SLOTS][MAX_BACKING];
    init_symbolic_ept(&vm, gc, arena, gc_buf, arena_buf);

    /* Completely symbolic attacker-corrupted 32-byte TypedArrayCell inside cage. */
    uint8_t ta_obj[32];
    for (uint32_t i = 0; i < 32; i++) {
        ta_obj[i] = nondet_u8();
    }
    uint32_t handle, byte_off;
    memcpy(&handle, ta_obj + 24, 4);
    memcpy(&byte_off, ta_obj + 12, 4);

    const uint8_t *ro_dp = NULL;
    uint8_t *rw_dp = NULL;
    uint32_t ro_avail = 0u, rw_avail = 0u;

    int ok_ro = ept_resolve_typed_array_ro(&vm, ta_obj, &ro_dp, &ro_avail);
    int ok_rw = ept_resolve_typed_array_rw(&vm, ta_obj, &rw_dp, &rw_avail);

    if (ok_ro) {
        const EptEntry *e = ((handle & EPT_ARENA_BIT) == 0u)
            ? &gc[handle & EPT_INDEX_MASK]
            : &arena[handle & ~EPT_ARENA_BIT];
        __CPROVER_assert(byte_off <= e->byte_len, "TA byte_off clamped <= kernel byte_len");
        __CPROVER_assert(ro_avail == e->byte_len - byte_off, "TA avail exact");
        __CPROVER_assert(ro_dp == e->ptr + byte_off, "TA ptr exact");
        __CPROVER_assert(byte_off + ro_avail == e->byte_len, "TA slice strictly inside kernel buffer");
        if (ro_avail > 0u) {
            /* Dereference first and last byte to prove CBMC pointer-bounds soundness. */
            uint8_t first = ro_dp[0];
            uint8_t last = ro_dp[ro_avail - 1u];
            (void)first;
            (void)last;
        }
    }
    if (ok_rw) {
        __CPROVER_assert(ok_ro, "writable TA must also resolve read-only");
        const EptEntry *e = ((handle & EPT_ARENA_BIT) == 0u)
            ? &gc[handle & EPT_INDEX_MASK]
            : &arena[handle & ~EPT_ARENA_BIT];
        __CPROVER_assert((e->tag_flags & 0xffu) == EPT_KIND_BUFFER, "writable TA rejects BUFFER_RO");
        __CPROVER_assert(rw_dp == ro_dp && rw_avail == ro_avail, "TA rw matches ro slice");
    }
}

/* 4. Prove str_raw_view() clamps corrupted StringExternalCell & StringSliceCell(ext parent) strictly inside EPT. */
void proof_str_raw_view_ext_and_slice_clamped(void) {
    VmState vm;
    EptEntry gc[N_SLOTS], arena[N_SLOTS];
    uint8_t gc_buf[N_SLOTS][MAX_BACKING], arena_buf[N_SLOTS][MAX_BACKING];
    init_symbolic_ept(&vm, gc, arena, gc_buf, arena_buf);

    /* Simulated 64-byte guest cage containing:
     *   offset 0..32:  corrupted guest StringExternalCell or StringSliceCell
     *   offset 32..64: corrupted guest parent StringExternalCell (for StringSlice test) */
    uint8_t cage[64];
    for (uint32_t i = 0; i < 64; i++) {
        cage[i] = nondet_u8();
    }

    int test_slice = nondet_int();
    uint32_t meta = nondet_u32();
    const uint8_t *out_data = NULL;
    uint32_t out_units = 0u, out_bytes = 0u;

    if (!test_slice) {
        /* Case A: Corrupted StringExternalCell at cage[0..32]. */
        meta = (meta & ~0xffu) | CELL_STRING_EXT;
        memcpy(cage, &meta, 4);
        int ok = str_raw_view(&vm, cage, cage, meta, &out_data, &out_units, &out_bytes);
        if (ok) {
            uint32_t handle;
            memcpy(&handle, cage + 16, 4);
            const EptEntry *e = ((handle & EPT_ARENA_BIT) == 0u)
                ? &gc[handle & EPT_INDEX_MASK]
                : &arena[handle & ~EPT_ARENA_BIT];
            __CPROVER_assert((e->tag_flags & 0xffu) == EPT_KIND_STRING, "ext string requires EPT_KIND_STRING");
            __CPROVER_assert(out_data == e->ptr, "ext string starts at EPT ptr");
            __CPROVER_assert(out_bytes <= e->byte_len, "ext string bytes strictly <= kernel EPT byte_len");
            if (out_bytes > 0u) {
                uint8_t first = out_data[0];
                uint8_t last = out_data[out_bytes - 1u];
                (void)first;
                (void)last;
            }
        }
    } else {
        /* Case B: Corrupted StringSliceCell at cage[0..32] pointing to external parent at cage[32..64]. */
        meta = (meta & ~0xffu) | CELL_STRING_SLICE;
        memcpy(cage, &meta, 4);
        uint32_t parent_off = 32u;
        memcpy(cage + 20, &parent_off, 4);
        uint32_t pmeta = (nondet_u32() & ~0xffu) | CELL_STRING_EXT;
        memcpy(cage + 32, &pmeta, 4);

        int ok = str_raw_view(&vm, cage, cage, meta, &out_data, &out_units, &out_bytes);
        if (ok) {
            uint32_t handle, boff;
            memcpy(&handle, cage + 32 + 16, 4);
            memcpy(&boff, cage + 12, 4);
            const EptEntry *e = ((handle & EPT_ARENA_BIT) == 0u)
                ? &gc[handle & EPT_INDEX_MASK]
                : &arena[handle & ~EPT_ARENA_BIT];
            __CPROVER_assert((e->tag_flags & 0xffu) == EPT_KIND_STRING, "slice parent requires EPT_KIND_STRING");
            __CPROVER_assert((uint64_t)boff + (uint64_t)out_bytes <= (uint64_t)e->byte_len,
                             "slice [boff .. boff+out_bytes) strictly <= kernel EPT byte_len");
            __CPROVER_assert(out_data == e->ptr + boff, "slice ptr exact");
            if (out_bytes > 0u) {
                uint8_t first = out_data[0];
                uint8_t last = out_data[out_bytes - 1u];
                (void)first;
                (void)last;
            }
        }
    }
}

/* 5. Prove pack_sv_noalloc() rejects unaligned pointers & -0.0 and preserves tags across all u64 inputs. */
void proof_pack_sv_noalloc_sound(void) {
    uint64_t v = nondet_u64();
    uint32_t sv = 0u;

    int ok = pack_sv_noalloc(v, &sv);

    /* -0.0 must NEVER be packed as SmallInt(0). */
    if (v == UINT64_C(0x8000000000000000)) {
        __CPROVER_assert(!ok, "-0.0 must never pack into Smi");
    }

    /* Any pointer tag with unaligned low 3 bits MUST be rejected. */
    uint64_t ptag = v & PTAG_MASK;
    if ((ptag == PTAG_OBJECT || ptag == PTAG_STRING || ptag == PTAG_BIGINT || ptag == PTAG_CELL)
        && (((uint32_t)v & 7u) != 0u)) {
        __CPROVER_assert(!ok, "unaligned pointer must fail pack_sv_noalloc");
    }

    if (ok) {
        if (v < FIRST_TAG_BITS) {
            __CPROVER_assert((sv & STAG_MASK) == STAG_SMI, "packed number must have STAG_SMI");
            int32_t decoded = (int32_t)sv >> 3;
            __CPROVER_assert(decoded >= -268435456 && decoded <= 268435455, "Smi range exact");
            __CPROVER_assert((double)decoded == u64_to_f64(v), "Smi lossless roundtrip");
        } else if ((v & ETAG_MASK) == ETAG_HOST_CAP && ((uint32_t)v <= 268435455u)) {
            __CPROVER_assert((sv & STAG_MASK) == STAG_SYM_OR_CAP, "HostCap tag exact");
            __CPROVER_assert((sv & 8u) != 0u, "HostCap subtag bit set");
            __CPROVER_assert((sv >> 4) == (uint32_t)v, "HostCap id preserved");
        } else if ((v & ETAG_MASK) == ETAG_SYMBOL && ((uint32_t)v <= 268435455u)) {
            __CPROVER_assert((sv & STAG_MASK) == STAG_SYM_OR_CAP, "Symbol tag exact");
            __CPROVER_assert((sv & 8u) == 0u, "Symbol subtag bit clear");
            __CPROVER_assert((sv >> 4) == (uint32_t)v, "Symbol id preserved");
        }
    }
}

/* 6. Prove unpack_sv() never forges tags from corrupted BoxedDouble cage memory across all u32 SmallValues. */
void proof_unpack_sv_no_tag_forgery(void) {
    /* Corrupted 16-byte BoxedDoubleCell at cage offset 0 (payload at bytes 8..16). */
    uint8_t cage[16];
    for (uint32_t i = 0; i < 16; i++) {
        cage[i] = nondet_u8();
    }

    uint32_t sv = nondet_u32();
    uint32_t tag = sv & STAG_MASK;
    /* When BoxedDouble, constrain offset to 0 (our modeled 16-byte cage cell). */
    if (tag == STAG_BOXED_DOUBLE) {
        __CPROVER_assume((sv & ~7u) == 0u);
    }

    uint64_t v = unpack_sv(cage, sv);

    if (tag == STAG_BOXED_DOUBLE) {
        __CPROVER_assert(v < FIRST_TAG_BITS, "corrupted BoxedDouble can NEVER forge a tag or HostCap");
    } else if (tag == STAG_SMI) {
        __CPROVER_assert(v < FIRST_TAG_BITS, "unpacked Smi is always a number");
    } else if (tag == STAG_SYM_OR_CAP) {
        if ((sv & 8u) == 0u) {
            __CPROVER_assert((v & ETAG_MASK) == ETAG_SYMBOL, "Symbol stays Symbol");
            __CPROVER_assert((v & ETAG_MASK) != ETAG_HOST_CAP, "Symbol never becomes HostCap");
        } else {
            __CPROVER_assert((v & ETAG_MASK) == ETAG_HOST_CAP, "HostCap stays HostCap");
        }
    } else if (tag == STAG_OBJECT) {
        __CPROVER_assert((v & PTAG_MASK) == PTAG_OBJECT, "Object tag preserved");
    } else if (tag == STAG_STRING) {
        __CPROVER_assert((v & PTAG_MASK) == PTAG_STRING, "String tag preserved");
    } else if (tag == STAG_BIGINT) {
        __CPROVER_assert((v & PTAG_MASK) == PTAG_BIGINT, "BigInt tag preserved");
    } else if (tag == STAG_CELL) {
        __CPROVER_assert((v & PTAG_MASK) == PTAG_CELL, "Cell tag preserved");
    } else {
        __CPROVER_assert(
            v == ETAG_EMPTY || v == ETAG_UNDEFINED || v == ETAG_NULL || v == ETAG_FALSE || v == ETAG_TRUE,
            "Immediate tag yields only canonical immediates"
        );
    }
}

/* Stub for slow fallback called by inline_str_strict_eq when fast 1-byte EPT view is not taken. */
uint32_t ibex_slow_strict_eq(VmState *vm, uint64_t a, uint64_t b) {
    (void)vm;
    (void)a;
    (void)b;
    return nondet_u32() & 1u;
}

/* 7. Prove inline_ta_get() bounds safety and NaN-box non-forgery across all TypedArray kinds and u32 indices. */
void proof_inline_ta_get_bounds_and_nanbox_sound(void) {
    VmState vm;
    EptEntry gc[N_SLOTS], arena[N_SLOTS];
    uint8_t gc_buf[N_SLOTS][MAX_BACKING], arena_buf[N_SLOTS][MAX_BACKING];
    init_symbolic_ept(&vm, gc, arena, gc_buf, arena_buf);

    /* Model backing buffer contents symbolically so Float32/Float64 NaN payloads are adversarial. */
    for (uint32_t s = 0; s < N_SLOTS; s++) {
        for (uint32_t w = 0; w < MAX_BACKING / 8u; w++) {
            uint64_t gv = nondet_u64();
            uint64_t av = nondet_u64();
            memcpy(&gc_buf[s][w * 8u], &gv, 8);
            memcpy(&arena_buf[s][w * 8u], &av, 8);
        }
    }

    /* Simulated 64-byte guest cage: [0..32] TypedArrayCell, [32..64] ArrayBufferCell. */
    uint8_t cage[64];
    for (uint32_t w = 0; w < 8u; w++) {
        uint64_t v = nondet_u64();
        memcpy(cage + w * 8u, &v, 8);
    }
    uint32_t ab_off = nondet_int() ? 32u : 0u;
    memcpy(cage + 8, &ab_off, 4);

    uint32_t meta = nondet_u32();
    uint32_t idx = nondet_u32();
    uint64_t out_val = ETAG_UNDEFINED;

    int ok = inline_ta_get(&vm, cage, cage, meta, idx, &out_val);

    if ((meta & FLAG_TA_AUTO_LEN) != 0u) {
        __CPROVER_assert(!ok, "auto-length TypedArray must fall back");
    }
    uint16_t tk = (uint16_t)(meta >> 16);
    if (tk > 8u) {
        __CPROVER_assert(!ok, "BigInt or invalid TypedArray kind must fall back");
    }
    if (ok) {
        __CPROVER_assert(out_val < FIRST_TAG_BITS, "TypedArray read can NEVER forge a tagged value or HostCap");
        uint32_t handle, byte_off;
        memcpy(&handle, cage + 24, 4);
        memcpy(&byte_off, cage + 12, 4);
        const EptEntry *e = ((handle & EPT_ARENA_BIT) == 0u)
            ? &gc[handle & EPT_INDEX_MASK]
            : &arena[handle & ~EPT_ARENA_BIT];
        uint32_t k = e->tag_flags & 0xffu;
        __CPROVER_assert(k == EPT_KIND_BUFFER || k == EPT_KIND_BUFFER_RO, "TA read requires BUFFER or BUFFER_RO");
        uint64_t elem_w = (tk <= 2u) ? 1u : (tk <= 4u) ? 2u : (tk <= 7u) ? 4u : 8u;
        __CPROVER_assert((uint64_t)byte_off + (uint64_t)idx * elem_w + elem_w <= (uint64_t)e->byte_len,
                         "TA element read strictly inside kernel EPT backing buffer");
    }
}

/* 8. Prove inline_ta_put() fail-closed on frozen/non-number/BUFFER_RO and bounds-safe across all kinds. */
void proof_inline_ta_put_fail_closed_and_bounds(void) {
    VmState vm;
    EptEntry gc[N_SLOTS], arena[N_SLOTS];
    uint8_t gc_buf[N_SLOTS][MAX_BACKING], arena_buf[N_SLOTS][MAX_BACKING];
    init_symbolic_ept(&vm, gc, arena, gc_buf, arena_buf);

    uint32_t watch_slot = nondet_u32();
    uint32_t watch_byte = nondet_u32();
    __CPROVER_assume(watch_slot < N_SLOTS && watch_byte < MAX_BACKING);
    uint8_t orig_gc_b = nondet_u8();
    uint8_t orig_ar_b = nondet_u8();
    gc_buf[watch_slot][watch_byte] = orig_gc_b;
    arena_buf[watch_slot][watch_byte] = orig_ar_b;

    /* Simulated 64-byte guest cage: [0..32] TypedArrayCell, [32..64] ArrayBufferCell. */
    uint8_t cage[64];
    for (uint32_t i = 0; i < 64; i++) {
        cage[i] = nondet_u8();
    }
    uint32_t ab_off = nondet_int() ? 32u : 0u;
    memcpy(cage + 8, &ab_off, 4);

    uint32_t meta = nondet_u32();
    uint32_t idx = nondet_u32();
    uint64_t vv = nondet_u64();

    uint32_t handle, byte_off;
    memcpy(&handle, cage + 24, 4);
    memcpy(&byte_off, cage + 12, 4);

    int ok = inline_ta_put(&vm, cage, cage, meta, idx, vv);

    if ((meta & (FLAG_FROZEN | FLAG_TA_AUTO_LEN)) != 0u || vv >= FIRST_TAG_BITS) {
        __CPROVER_assert(!ok, "frozen, auto-len, or non-number value must fail closed");
    }
    if (!ok) {
        __CPROVER_assert(gc_buf[watch_slot][watch_byte] == orig_gc_b, "rejected put must not mutate GC buffer");
        __CPROVER_assert(arena_buf[watch_slot][watch_byte] == orig_ar_b, "rejected put must not mutate arena buffer");
    } else {
        uint16_t tk = (uint16_t)(meta >> 16);
        __CPROVER_assert(tk <= 8u, "accepted put must be a valid numeric TypedArray kind");
        __CPROVER_assert((meta & FLAG_FROZEN) == 0u, "accepted put requires unfrozen cell");
        __CPROVER_assert(vv < FIRST_TAG_BITS, "accepted put requires numeric value");
        const EptEntry *e = ((handle & EPT_ARENA_BIT) == 0u)
            ? &gc[handle & EPT_INDEX_MASK]
            : &arena[handle & ~EPT_ARENA_BIT];
        __CPROVER_assert((e->tag_flags & 0xffu) == EPT_KIND_BUFFER, "TA write strictly requires writable EPT_KIND_BUFFER");
        __CPROVER_assert((e->tag_flags & 0xffu) != EPT_KIND_BUFFER_RO, "TA write strictly rejects EPT_KIND_BUFFER_RO");
        uint64_t elem_w = (tk <= 2u) ? 1u : (tk <= 4u) ? 2u : (tk <= 7u) ? 4u : 8u;
        __CPROVER_assert((uint64_t)byte_off + (uint64_t)idx * elem_w + elem_w <= (uint64_t)e->byte_len,
                         "TA element write strictly inside kernel EPT backing buffer");
    }
}

/* 9. Prove inline_str_strict_eq() bounds safety under corrupted external/slice strings in guest cage. */
void proof_inline_str_strict_eq_clamped(void) {
    VmState vm;
    EptEntry gc[N_SLOTS], arena[N_SLOTS];
    uint8_t gc_buf[N_SLOTS][MAX_BACKING], arena_buf[N_SLOTS][MAX_BACKING];
    init_symbolic_ept(&vm, gc, arena, gc_buf, arena_buf);

    /* Simulated 96-byte guest cage: [0..32] str a, [32..64] str b, [64..96] parent ext string. */
    uint8_t cage[96];
    for (uint32_t w = 0; w < 12u; w++) {
        uint64_t v = nondet_u64();
        memcpy(cage + w * 8u, &v, 8);
    }
    uint32_t kind_a = nondet_int() ? CELL_STRING_EXT : CELL_STRING_SLICE;
    uint32_t kind_b = nondet_int() ? CELL_STRING_EXT : CELL_STRING_SLICE;
    uint32_t ma = (nondet_u32() & ~0xffu) | kind_a;
    uint32_t mb = (nondet_u32() & ~0xffu) | kind_b;
    uint32_t mp = (nondet_u32() & ~0xffu) | CELL_STRING_EXT;
    uint32_t parent_off = 64u;
    memcpy(cage + 0, &ma, 4);
    memcpy(cage + 20, &parent_off, 4);
    memcpy(cage + 32, &mb, 4);
    memcpy(cage + 52, &parent_off, 4);
    memcpy(cage + 64, &mp, 4);

    uint32_t eq = inline_str_strict_eq(&vm, cage, PTAG_STRING | 0u, PTAG_STRING | 32u);
    __CPROVER_assert(eq == 0u || eq == 1u, "inline_str_strict_eq returns strict boolean");

    /* Fast-path reflexivity: identical 1-byte valid external string compares equal to itself. */
    if (kind_a == CELL_STRING_EXT && (ma & FLAG_TWO_BYTE) == 0u) {
        const uint8_t *da = NULL;
        uint32_t la = 0u, ba = 0u;
        if (str_raw_view(&vm, cage, cage, ma, &da, &la, &ba)) {
            uint32_t self_eq = inline_str_strict_eq(&vm, cage, PTAG_STRING | 0u, PTAG_STRING | 0u);
            __CPROVER_assert(self_eq == 1u, "valid 1-byte string is strictly equal to itself");
        }
    }
}

/* 10. Prove inline_read_own_slot() inline/overflow bounds, SV_EMPTY rejection, and BoxedDouble non-forgery. */
void proof_inline_read_own_slot_bounds_and_no_tag_forgery(void) {
    /* Simulated 80-byte guest cage:
     *   [0..32]  ObjectCell with inline_cap <= 4 (header+proto+ov=16B + 4*4B inline slots)
     *   [32..64] Overflow SmallValueArrayCell with ov_len <= 4 (16B hdr + 4*4B overflow slots)
     *   [64..80] BoxedDoubleCell (16B) */
    uint8_t cage[80];
    for (uint32_t w = 0; w < 10u; w++) {
        uint64_t v = nondet_u64();
        memcpy(cage + w * 8u, &v, 8);
    }
    uint32_t icap = nondet_u32();
    __CPROVER_assume(icap <= 4u);
    uint32_t ov_off = nondet_int() ? 32u : 0u;
    memcpy(cage + 8, &ov_off, 4);
    uint32_t ov_len = nondet_u32();
    __CPROVER_assume(ov_len <= 4u);
    memcpy(cage + 32 + 8, &ov_len, 4);

    uint32_t slot = nondet_u32();

    /* If the targeted slot contains a BoxedDouble SmallValue, point it at our modeled cell at offset 64. */
    uint32_t target_sv = SV_EMPTY;
    int in_bounds = 0;
    if (slot < icap) {
        memcpy(&target_sv, cage + 16u + (size_t)slot * 4u, 4);
        in_bounds = 1;
    } else if (ov_off != 0u && (slot - icap) < ov_len) {
        memcpy(&target_sv, cage + ov_off + 16u + (size_t)(slot - icap) * 4u, 4);
        in_bounds = 1;
    }
    if (in_bounds && (target_sv & STAG_MASK) == STAG_BOXED_DOUBLE) {
        __CPROVER_assume((target_sv & ~7u) == 64u);
    }

    uint64_t out_val = ETAG_EMPTY;
    int ok = inline_read_own_slot(cage, cage, icap, slot, &out_val);

    if (!in_bounds || target_sv == SV_EMPTY) {
        __CPROVER_assert(!ok, "OOB slot, null overflow, or SV_EMPTY must fail closed");
    } else {
        __CPROVER_assert(ok, "in-bounds non-empty slot must succeed");
        if ((target_sv & STAG_MASK) == STAG_BOXED_DOUBLE) {
            __CPROVER_assert(out_val < FIRST_TAG_BITS, "corrupted BoxedDouble slot can NEVER forge tags");
        }
    }
}

/* =========================================================================
 * Proof 11: `f64_to_f32_safe` is UB-free across all 2^64 double bit patterns
 * and matches exact IEEE-754 round-to-nearest-even semantics at the FLT_MAX /
 * halfway / Inf / NaN / -0.0 boundaries without triggering C11 6.3.1.5 UB.
 * ========================================================================= */
void proof_f64_to_f32_safe_bounds_and_exact(void) {
    uint64_t raw = nondet_u64();
    double dv;
    memcpy(&dv, &raw, 8);

    float fv = f64_to_f32_safe(dv);
    uint32_t fb;
    memcpy(&fb, &fv, 4);

    if (dv != dv) {
        __CPROVER_assert(fv != fv, "NaN double must produce NaN float");
    } else if (dv >= 0x1.ffffffp+127) {
        __CPROVER_assert(fb == 0x7f800000u, "dv >= +halfway_above_FLT_MAX must round to +Infinity");
    } else if (dv <= -0x1.ffffffp+127) {
        __CPROVER_assert(fb == 0xff800000u, "dv <= -halfway_above_FLT_MAX must round to -Infinity");
    } else if (dv > 0x1.fffffep+127) {
        __CPROVER_assert(fb == 0x7f7fffffu, "FLT_MAX < dv < +halfway must round to +FLT_MAX");
    } else if (dv < -0x1.fffffep+127) {
        __CPROVER_assert(fb == 0xff7fffffu, "-halfway < dv < -FLT_MAX must round to -FLT_MAX");
    } else {
        float exact = (float)dv;
        uint32_t eb;
        memcpy(&eb, &exact, 4);
        __CPROVER_assert(fb == eb, "in-range finite double must match exact (float)dv bits");
        if (raw == UINT64_C(0x8000000000000000)) {
            __CPROVER_assert(fb == 0x80000000u, "-0.0 must preserve negative zero sign bit");
        }
    }
}
