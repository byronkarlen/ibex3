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
#include <stdint.h>
#include <string.h>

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
