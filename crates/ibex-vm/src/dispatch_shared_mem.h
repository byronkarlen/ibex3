/* Opt-in ISA-level relaxed atomic TypedArray element fast paths (LLP 0012, Option A).
 *
 * Included ONLY when built with `--features shared-memory` (`-DIBEX_SHARED_MEMORY=1`).
 * Default `ibex3` builds never compile this header (0 bytes, 0 instructions).
 *
 * `ept_resolve_buffer_ro` and `ept_resolve_buffer_rw` NEVER accept `EPT_KIND_BUFFER_SHARED`.
 * Every shared access goes exclusively through `ept_resolve_typed_array_shared` + aligned
 * hardware load/store inline assembly (TCB.md §4.11) with full EPT bounds + alignment checks.
 *
 * @ref LLP 0012#42-untyped-raw-sharedbacking--audited-isa-level-primitive-layer — opt-in SAB C fast path
 */
#ifndef IBEX_DISPATCH_SHARED_MEM_H
#define IBEX_DISPATCH_SHARED_MEM_H

#if defined(IBEX_SHARED_MEMORY) && (defined(__aarch64__) || defined(__x86_64__))

IBEX_ALWAYS_INLINE int ept_resolve_typed_array_shared(
    const VmState *vm,
    const uint8_t *ta_obj,
    uint8_t **out_dp,
    uint32_t *out_avail
) {
    uint32_t handle, byte_off;
    memcpy(&handle, ta_obj + 24, 4);
    memcpy(&byte_off, ta_obj + 12, 4);
    uint8_t *buf_ptr;
    uint32_t buf_len;
    if (__builtin_expect(!ept_resolve(vm, handle, EPT_KIND_BUFFER_SHARED, &buf_ptr, &buf_len), 0)) return 0;
    if (__builtin_expect(byte_off > buf_len, 0)) return 0;
    *out_dp = buf_ptr + byte_off;
    *out_avail = buf_len - byte_off;
    return 1;
}

#if defined(__aarch64__)
IBEX_ALWAYS_INLINE uint8_t ibex_shm_ld_u8(const uint8_t *p) {
    uint32_t v; __asm__ __volatile__("ldrb %w0, [%1]" : "=r"(v) : "r"(p) : "memory"); return (uint8_t)v;
}
IBEX_ALWAYS_INLINE uint16_t ibex_shm_ld_u16(const uint8_t *p) {
    uint32_t v; __asm__ __volatile__("ldrh %w0, [%1]" : "=r"(v) : "r"(p) : "memory"); return (uint16_t)v;
}
IBEX_ALWAYS_INLINE uint32_t ibex_shm_ld_u32(const uint8_t *p) {
    uint32_t v; __asm__ __volatile__("ldr %w0, [%1]" : "=r"(v) : "r"(p) : "memory"); return v;
}
IBEX_ALWAYS_INLINE uint64_t ibex_shm_ld_u64(const uint8_t *p) {
    uint64_t v; __asm__ __volatile__("ldr %x0, [%1]" : "=r"(v) : "r"(p) : "memory"); return v;
}
IBEX_ALWAYS_INLINE void ibex_shm_st_u8(uint8_t *p, uint8_t v) {
    uint32_t w = (uint32_t)v; __asm__ __volatile__("strb %w0, [%1]" : : "r"(w), "r"(p) : "memory");
}
IBEX_ALWAYS_INLINE void ibex_shm_st_u16(uint8_t *p, uint16_t v) {
    uint32_t w = (uint32_t)v; __asm__ __volatile__("strh %w0, [%1]" : : "r"(w), "r"(p) : "memory");
}
IBEX_ALWAYS_INLINE void ibex_shm_st_u32(uint8_t *p, uint32_t v) {
    __asm__ __volatile__("str %w0, [%1]" : : "r"(v), "r"(p) : "memory");
}
IBEX_ALWAYS_INLINE void ibex_shm_st_u64(uint8_t *p, uint64_t v) {
    __asm__ __volatile__("str %x0, [%1]" : : "r"(v), "r"(p) : "memory");
}
#elif defined(__x86_64__)
IBEX_ALWAYS_INLINE uint8_t ibex_shm_ld_u8(const uint8_t *p) {
    uint8_t v; __asm__ __volatile__("movb (%1), %0" : "=q"(v) : "r"(p) : "memory"); return v;
}
IBEX_ALWAYS_INLINE uint16_t ibex_shm_ld_u16(const uint8_t *p) {
    uint16_t v; __asm__ __volatile__("movw (%1), %0" : "=r"(v) : "r"(p) : "memory"); return v;
}
IBEX_ALWAYS_INLINE uint32_t ibex_shm_ld_u32(const uint8_t *p) {
    uint32_t v; __asm__ __volatile__("movl (%1), %0" : "=r"(v) : "r"(p) : "memory"); return v;
}
IBEX_ALWAYS_INLINE uint64_t ibex_shm_ld_u64(const uint8_t *p) {
    uint64_t v; __asm__ __volatile__("movq (%1), %0" : "=r"(v) : "r"(p) : "memory"); return v;
}
IBEX_ALWAYS_INLINE void ibex_shm_st_u8(uint8_t *p, uint8_t v) {
    __asm__ __volatile__("movb %0, (%1)" : : "q"(v), "r"(p) : "memory");
}
IBEX_ALWAYS_INLINE void ibex_shm_st_u16(uint8_t *p, uint16_t v) {
    __asm__ __volatile__("movw %0, (%1)" : : "r"(v), "r"(p) : "memory");
}
IBEX_ALWAYS_INLINE void ibex_shm_st_u32(uint8_t *p, uint32_t v) {
    __asm__ __volatile__("movl %0, (%1)" : : "r"(v), "r"(p) : "memory");
}
IBEX_ALWAYS_INLINE void ibex_shm_st_u64(uint8_t *p, uint64_t v) {
    __asm__ __volatile__("movq %0, (%1)" : : "r"(v), "r"(p) : "memory");
}
#endif

IBEX_ALWAYS_INLINE int inline_ta_get_shared(
    const VmState *vm,
    const uint8_t *obj,
    uint16_t tk,
    uint32_t idx,
    uint64_t *out_val
) {
    uint8_t *dp; uint32_t avail_bytes;
    if (__builtin_expect(!ept_resolve_typed_array_shared(vm, obj, &dp, &avail_bytes), 0)) return 0;
    double dv;
    if (tk == 0u || tk == 2u) {
        if (__builtin_expect(idx >= avail_bytes, 0)) return 0;
        dv = (double)ibex_shm_ld_u8(dp + idx);
    } else if (tk == 1u) {
        if (__builtin_expect(idx >= avail_bytes, 0)) return 0;
        dv = (double)(int8_t)ibex_shm_ld_u8(dp + idx);
    } else if (tk == 3u || tk == 4u) {
        if (__builtin_expect((((uintptr_t)dp) & 1u) != 0u || (uint64_t)idx * 2u + 2u > (uint64_t)avail_bytes, 0)) return 0;
        uint16_t bits = ibex_shm_ld_u16(dp + (size_t)idx * 2u);
        dv = (tk == 3u) ? (double)(int16_t)bits : (double)bits;
    } else if (tk == 5u || tk == 6u || tk == 7u) {
        if (__builtin_expect((((uintptr_t)dp) & 3u) != 0u || (uint64_t)idx * 4u + 4u > (uint64_t)avail_bytes, 0)) return 0;
        uint32_t bits = ibex_shm_ld_u32(dp + (size_t)idx * 4u);
        if (tk == 7u) {
            float fv; memcpy(&fv, &bits, 4);
            *out_val = f64_to_u64((double)fv);
            return 1;
        }
        dv = (tk == 5u) ? (double)(int32_t)bits : (double)bits;
    } else if (tk == 8u) {
        if (__builtin_expect((((uintptr_t)dp) & 7u) != 0u || (uint64_t)idx * 8u + 8u > (uint64_t)avail_bytes, 0)) return 0;
        uint64_t bits = ibex_shm_ld_u64(dp + (size_t)idx * 8u);
        memcpy(&dv, &bits, 8);
        *out_val = f64_to_u64(dv);
        return 1;
    } else {
        return 0;
    }
    uint64_t u; memcpy(&u, &dv, 8);
    *out_val = u;
    return 1;
}

IBEX_ALWAYS_INLINE int inline_ta_put_shared(
    const VmState *vm,
    const uint8_t *obj,
    uint16_t tk,
    uint32_t idx,
    uint64_t vv
) {
    uint8_t *dp; uint32_t avail_bytes;
    if (__builtin_expect(!ept_resolve_typed_array_shared(vm, obj, &dp, &avail_bytes), 0)) return 0;
    double dv = u64_to_f64(vv);
    if (tk == 0u) {
        if (__builtin_expect(idx >= avail_bytes, 0)) return 0;
        ibex_shm_st_u8(dp + idx, (uint8_t)js_to_i32(dv));
        return 1;
    } else if (tk == 1u) {
        if (__builtin_expect(idx >= avail_bytes, 0)) return 0;
        ibex_shm_st_u8(dp + idx, (uint8_t)(int8_t)js_to_i32(dv));
        return 1;
    } else if (tk == 2u) {
        if (__builtin_expect(idx >= avail_bytes, 0)) return 0;
        uint8_t cv;
        if (!(dv > 0.0)) cv = 0u;
        else if (dv >= 255.0) cv = 255u;
        else {
            double f = floor(dv);
            double diff = dv - f;
            int iv = (int)f;
            if (diff > 0.5 || (diff == 0.5 && (iv & 1) != 0)) iv += 1;
            cv = (uint8_t)iv;
        }
        ibex_shm_st_u8(dp + idx, cv);
        return 1;
    } else if (tk == 3u || tk == 4u) {
        if (__builtin_expect((((uintptr_t)dp) & 1u) != 0u || (uint64_t)idx * 2u + 2u > (uint64_t)avail_bytes, 0)) return 0;
        uint16_t bits = (uint16_t)js_to_i32(dv);
        ibex_shm_st_u16(dp + (size_t)idx * 2u, bits);
        return 1;
    } else if (tk == 5u || tk == 6u) {
        if (__builtin_expect((((uintptr_t)dp) & 3u) != 0u || (uint64_t)idx * 4u + 4u > (uint64_t)avail_bytes, 0)) return 0;
        uint32_t bits = (uint32_t)js_to_i32(dv);
        ibex_shm_st_u32(dp + (size_t)idx * 4u, bits);
        return 1;
    } else if (tk == 7u) {
        if (__builtin_expect((((uintptr_t)dp) & 3u) != 0u || (uint64_t)idx * 4u + 4u > (uint64_t)avail_bytes, 0)) return 0;
        float fv = f64_to_f32_safe(dv); uint32_t bits; memcpy(&bits, &fv, 4);
        ibex_shm_st_u32(dp + (size_t)idx * 4u, bits);
        return 1;
    } else if (tk == 8u) {
        if (__builtin_expect((((uintptr_t)dp) & 7u) != 0u || (uint64_t)idx * 8u + 8u > (uint64_t)avail_bytes, 0)) return 0;
        uint64_t bits; memcpy(&bits, &dv, 8);
        ibex_shm_st_u64(dp + (size_t)idx * 8u, bits);
        return 1;
    }
    return 0;
}

#define IBEX_INLINE_TA_GET_SHARED(vm, obj, tk, idx, out) inline_ta_get_shared((vm), (obj), (tk), (idx), (out))
#define IBEX_INLINE_TA_PUT_SHARED(vm, obj, tk, idx, vv)  inline_ta_put_shared((vm), (obj), (tk), (idx), (vv))
#else
#define IBEX_INLINE_TA_GET_SHARED(vm, obj, tk, idx, out) 0
#define IBEX_INLINE_TA_PUT_SHARED(vm, obj, tk, idx, vv)  0
#endif /* IBEX_SHARED_MEMORY && (__aarch64__ || __x86_64__) */
#endif /* IBEX_DISPATCH_SHARED_MEM_H */
