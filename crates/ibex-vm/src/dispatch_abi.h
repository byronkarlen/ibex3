/*
 * Shared C ABI constants, structs, slow-path prototypes, and inline NaN-box/SmallValue
 * helpers for `dispatch.c`.
 *
 * @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — Rust/C interpreter ABI
 */

#ifndef IBEX_DISPATCH_ABI_H
#define IBEX_DISPATCH_ABI_H

#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* Value & SmallValue Constants (exact lockstep with crates/ibex-value) */
#define CANONICAL_NAN_BITS  UINT64_C(0x7ff8000000000000)
#define FIRST_TAG_BITS      UINT64_C(0xfff9000000000000)
#define ETAG_EMPTY          UINT64_C(0xfff9000000000000)
#define ETAG_UNDEFINED      UINT64_C(0xfff9800000000000)
#define ETAG_NULL           UINT64_C(0xfffa000000000000)
#define ETAG_BOOL           UINT64_C(0xfffa800000000000)
#define ETAG_FALSE          (ETAG_BOOL)
#define ETAG_TRUE           (ETAG_BOOL | UINT64_C(1))
#define ETAG_SYMBOL         UINT64_C(0xfffb000000000000)
#define ETAG_HOST_CAP       UINT64_C(0xfffb800000000000)
#define ETAG_MASK           UINT64_C(0xffff800000000000)

#define PTAG_STRING         UINT64_C(0xfffc000000000000)
#define PTAG_BIGINT         UINT64_C(0xfffd000000000000)
#define PTAG_OBJECT         UINT64_C(0xfffe000000000000)
#define PTAG_CELL           UINT64_C(0xffff000000000000)
#define PTAG_MASK           UINT64_C(0xffff000000000000)

#define STAG_MASK           7u
#define STAG_OBJECT         0u
#define STAG_STRING         1u
#define STAG_BIGINT         2u
#define STAG_BOXED_DOUBLE   3u
#define STAG_SMI            4u
#define STAG_CELL           5u
#define STAG_SYM_OR_CAP     6u
#define STAG_IMMEDIATE      7u

#define SV_EMPTY            7u
#define SV_UNDEFINED        ((1u << 3) | 7u)
#define SV_NULL             ((2u << 3) | 7u)
#define SV_FALSE            ((3u << 3) | 7u)
#define SV_TRUE             ((4u << 3) | 7u)

/* CellKind (exact lockstep with crates/ibex-heap/src/cell.rs) */
#define CELL_BOXED_DOUBLE   1u
#define CELL_OBJECT         2u
#define CELL_SV_ARRAY       3u
#define CELL_DOUBLE_ARRAY   4u
#define CELL_ARRAY          5u
#define CELL_STRING_INLINE  6u
#define CELL_STRING_EXT     7u
#define CELL_CLOSURE        8u
#define CELL_UPVAL_CELL     9u
#define CELL_NATIVE_FN      10u
#define CELL_ARRAY_BUFFER   11u
#define CELL_TYPED_ARRAY    12u
#define FLAG_REMEMBERED     (1u << 14)

/* PIC kinds (exact lockstep with crates/ibex-vm/src/abi.rs) */
#define PIC_EMPTY           0u
#define PIC_OWN_INLINE      1u
#define PIC_OWN_OVERFLOW    2u
#define PIC_PROTO_INLINE    3u
#define PIC_ABSENT          4u
#define PIC_ADD_INLINE      5u

/* Dispatch statuses */
#define DISPATCH_OK         0
#define DISPATCH_THROW      1
#define DISPATCH_OOM        2
#define DISPATCH_BUDGET     3
#define DISPATCH_VERIFY_ERR 4

typedef struct {
    uint32_t shape_id;
    uint32_t aux_u32;
    uint32_t slot;
    uint32_t kind_epoch;
} PicEntry;

typedef struct __attribute__((aligned(64))) {
    PicEntry entries[4];
} Pic4;

typedef struct {
    uint32_t shape_id;
    uint32_t key_str;
    uint32_t slot_kind;
    uint32_t new_shape_id;
} ByValEntry;

typedef struct {
    const uint8_t *code;
    Pic4 *ics;
    const double *consts;
    uint16_t num_regs;
    uint16_t num_params;
    uint16_t num_upvalues;
    uint16_t num_ics;
} FuncExecMeta;

typedef struct {
    const uint32_t *slots;
    uint32_t shape_id;
    uint16_t inline_cap;
    uint16_t slot_count;
    uint32_t alloc_bytes;
    uint32_t ready;
} ObjTmplEntry;

typedef struct {
    const double *doubles;
    uint32_t elem_count;
    uint32_t cap;
    uint32_t da_bytes;
    uint32_t ready;
} ArrTmplEntry;

typedef struct {
    const uint8_t *saved_ip;
    uint64_t *saved_regs;
    Pic4 *saved_ics;
    uint64_t *regs;
    uint64_t closure;
    uint64_t this_val;
    uint32_t fn_id;
    uint16_t num_regs;
    uint8_t dst_reg;
    uint8_t is_construct;
} CallFrame;

typedef struct {
    void *vm_ptr;
    uint8_t *cage_base;
    uint32_t nursery_ptr;
    uint32_t nursery_start;
    uint32_t nursery_end;
    uint32_t nursery_size;
    CallFrame *fp;
    CallFrame *frames_base;
    CallFrame *frames_end;
    CallFrame *entry_fp;
    uint64_t *reg_stack_base;
    uint64_t *reg_stack_end;
    FuncExecMeta *funcs;
    uint32_t num_funcs;
    uint32_t proto_epoch;
    ObjTmplEntry *obj_tmpls;
    uint32_t num_obj_tmpls;
    uint32_t empty_shape_id;
    uint32_t global_obj;
    uint32_t object_proto;
    uint32_t array_proto;
    uint32_t function_proto;
    uint64_t exception;
    uint64_t return_val;
    int32_t status;
    uint32_t fuel_remaining;
    uint32_t gc_stress;
    uint32_t pad0;
    const uint8_t *cur_ip;
    const double *consts;
    uint32_t typeof_strs[8];
    uint64_t fuel_remaining_u64;
    uint64_t fuel_spent;
    uint32_t fuel_slice_granted;
    uint32_t fuel_budget_left;
    uint64_t *paused_regs;
    Pic4 *paused_ics;
    const uint32_t *mod_strings;
    uint32_t num_mod_strings;
    uint32_t pad1;
    ByValEntry *by_val_get;
    ByValEntry *by_val_put;
    ArrTmplEntry *arr_tmpls;
    uint32_t num_arr_tmpls;
    uint32_t pad2;
} VmState;

_Static_assert(sizeof(PicEntry) == 16, "PicEntry size mismatch");
_Static_assert(sizeof(Pic4) == 64, "Pic4 size mismatch");
_Static_assert(sizeof(ByValEntry) == 16, "ByValEntry size mismatch");
#if UINTPTR_MAX == UINT64_MAX
_Static_assert(sizeof(FuncExecMeta) == 32, "FuncExecMeta size mismatch");
_Static_assert(sizeof(ObjTmplEntry) == 24, "ObjTmplEntry size mismatch");
_Static_assert(sizeof(ArrTmplEntry) == 24, "ArrTmplEntry size mismatch");
_Static_assert(sizeof(CallFrame) == 56, "CallFrame size mismatch");
#endif

#if defined(__clang__) || defined(__GNUC__)
#  define IBEX_ALWAYS_INLINE static __attribute__((always_inline)) inline
#  define IBEX_COLD __attribute__((cold))
#else
#  define IBEX_ALWAYS_INLINE static inline
#  define IBEX_COLD
#endif

extern void ibex_slow_write_barrier(VmState *vm, uint32_t container_off) IBEX_COLD;
extern uint32_t ibex_slow_budget(VmState *vm) IBEX_COLD;
extern uint64_t ibex_slow_load_str(VmState *vm, uint32_t str_id) IBEX_COLD;
extern uint64_t ibex_slow_add(VmState *vm, uint64_t a, uint64_t b) IBEX_COLD;
extern double ibex_slow_to_number(VmState *vm, uint64_t v) IBEX_COLD;
extern uint32_t ibex_slow_to_bool(VmState *vm, uint64_t v) IBEX_COLD;
extern uint32_t ibex_slow_strict_eq(VmState *vm, uint64_t a, uint64_t b) IBEX_COLD;
extern uint32_t ibex_slow_abstract_eq(VmState *vm, uint64_t a, uint64_t b) IBEX_COLD;
extern uint32_t ibex_slow_lt(VmState *vm, uint64_t a, uint64_t b) IBEX_COLD;
extern uint32_t ibex_slow_le(VmState *vm, uint64_t a, uint64_t b) IBEX_COLD;
extern uint64_t ibex_slow_typeof(VmState *vm, uint64_t v) IBEX_COLD;
extern uint32_t ibex_slow_instanceof(VmState *vm, uint64_t lhs, uint64_t rhs) IBEX_COLD;
extern uint32_t ibex_slow_in(VmState *vm, uint64_t key, uint64_t obj) IBEX_COLD;
extern uint64_t ibex_slow_new_object(VmState *vm, uint32_t inline_cap) IBEX_COLD;
extern uint64_t ibex_slow_new_object_proto(VmState *vm, uint64_t proto, uint32_t inline_cap) IBEX_COLD;
extern uint64_t ibex_slow_new_object_buf(VmState *vm, uint32_t tmpl_id) IBEX_COLD;
extern uint64_t ibex_slow_new_array(VmState *vm, uint32_t cap) IBEX_COLD;
extern uint64_t ibex_slow_new_array_buf(VmState *vm, uint32_t tmpl_id) IBEX_COLD;
extern int32_t ibex_slow_array_push(VmState *vm, uint64_t arr, uint64_t val) IBEX_COLD;
extern uint64_t ibex_slow_get_length(VmState *vm, uint64_t obj) IBEX_COLD;
extern uint64_t ibex_slow_get_by_id(VmState *vm, uint64_t obj, uint32_t mod_str_id, Pic4 *pic) IBEX_COLD;
extern int32_t ibex_slow_put_by_id(VmState *vm, uint64_t obj, uint64_t val, uint32_t mod_str_id, Pic4 *pic) IBEX_COLD;
extern int32_t ibex_slow_put_own_slot(VmState *vm, uint64_t obj, uint32_t slot, uint64_t val) IBEX_COLD;
extern uint64_t ibex_slow_get_by_val(VmState *vm, uint64_t obj, uint64_t key) IBEX_COLD;
extern int32_t ibex_slow_put_by_val(VmState *vm, uint64_t obj, uint64_t key, uint64_t val) IBEX_COLD;
extern uint32_t ibex_slow_delete_by_id(VmState *vm, uint64_t obj, uint32_t mod_str_id) IBEX_COLD;
extern uint32_t ibex_slow_delete_by_val(VmState *vm, uint64_t obj, uint64_t key) IBEX_COLD;
extern uint64_t ibex_slow_new_closure(VmState *vm, uint32_t fn_id, uint32_t num_upvals) IBEX_COLD;
extern uint64_t ibex_slow_new_cell(VmState *vm, uint64_t init_val) IBEX_COLD;
extern int32_t ibex_slow_store_cell(VmState *vm, uint64_t cell, uint64_t val) IBEX_COLD;
extern uint32_t ibex_slow_box_double(VmState *vm, double val) IBEX_COLD;
extern const uint8_t *ibex_slow_verify_fn(VmState *vm, uint32_t fn_id) IBEX_COLD;
extern uint64_t ibex_slow_call_native(VmState *vm, uint64_t callee, uint64_t this_val, const uint64_t *args, uint32_t argc) IBEX_COLD;
extern uint64_t ibex_slow_construct(VmState *vm, uint64_t callee, const uint64_t *args, uint32_t argc) IBEX_COLD;
extern uint64_t ibex_slow_call_builtin(VmState *vm, uint32_t builtin_id, const uint64_t *args, uint32_t argc) IBEX_COLD;
extern const uint8_t *ibex_slow_throw(VmState *vm, uint64_t exc) IBEX_COLD;

IBEX_ALWAYS_INLINE uint16_t rd_u16(const uint8_t *p) { uint16_t v; memcpy(&v, p, 2); return v; }
IBEX_ALWAYS_INLINE int16_t rd_i16(const uint8_t *p) { int16_t v; memcpy(&v, p, 2); return v; }
IBEX_ALWAYS_INLINE uint32_t rd_u32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
IBEX_ALWAYS_INLINE int32_t rd_i32(const uint8_t *p) { int32_t v; memcpy(&v, p, 4); return v; }
IBEX_ALWAYS_INLINE double u64_to_f64(uint64_t u) { double d; memcpy(&d, &u, 8); return d; }

IBEX_ALWAYS_INLINE uint64_t f64_to_u64(double d) {
    if (__builtin_expect(d != d, 0)) return CANONICAL_NAN_BITS;
    uint64_t u;
    memcpy(&u, &d, 8);
    return u;
}

IBEX_ALWAYS_INLINE int32_t js_to_i32(double d) {
    if (!isfinite(d) || d == 0.0) return 0;
    double t = trunc(d);
    double m = fmod(t, 4294967296.0);
    if (m < 0.0) m += 4294967296.0;
    return (int32_t)(uint32_t)m;
}

IBEX_ALWAYS_INLINE uint64_t unpack_sv(const uint8_t *cage, uint32_t sv) {
    uint32_t tag = sv & STAG_MASK;
    if (__builtin_expect(tag == STAG_SMI, 1)) {
        double d = (double)((int32_t)sv >> 3);
        uint64_t u;
        memcpy(&u, &d, 8);
        return u;
    }
    if (tag == STAG_BOXED_DOUBLE) {
        uint64_t u;
        memcpy(&u, cage + (sv & ~7u) + 8, 8);
        return u;
    }
    switch (tag) {
    case STAG_OBJECT: return PTAG_OBJECT | (uint64_t)(sv & ~7u);
    case STAG_STRING: return PTAG_STRING | (uint64_t)(sv & ~7u);
    case STAG_BIGINT: return PTAG_BIGINT | (uint64_t)(sv & ~7u);
    case STAG_CELL:   return PTAG_CELL   | (uint64_t)(sv & ~7u);
    case STAG_SYM_OR_CAP: {
        uint64_t id = (uint64_t)(sv >> 4);
        return ((sv & 8u) ? ETAG_HOST_CAP : ETAG_SYMBOL) | id;
    }
    default: {
        uint32_t imm = sv >> 3;
        if (imm == 1u) return ETAG_UNDEFINED;
        if (imm == 2u) return ETAG_NULL;
        if (imm == 3u) return ETAG_FALSE;
        if (imm == 4u) return ETAG_TRUE;
        return ETAG_EMPTY;
    }
    }
}

IBEX_ALWAYS_INLINE uint32_t pack_sv(VmState *vm, CallFrame *fp, uint8_t **cage_io, uint64_t v) {
    if (v < FIRST_TAG_BITS) {
        double d = u64_to_f64(v);
        int32_t i = (int32_t)d;
        if (__builtin_expect((double)i == d && !(i == 0 && (v >> 63)) &&
                             i >= -(1 << 28) && i <= ((1 << 28) - 1), 1)) {
            return (((uint32_t)i) << 3) | STAG_SMI;
        }
        if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + 16u <= vm->nursery_end, 1)) {
            uint32_t off = vm->nursery_ptr;
            vm->nursery_ptr = off + 16u;
            uint8_t *p = (*cage_io) + off;
            uint64_t hdr64 = (uint64_t)CELL_BOXED_DOUBLE;
            memcpy(p, &hdr64, 8);
            memcpy(p + 8, &v, 8);
            return off | STAG_BOXED_DOUBLE;
        }
        vm->fp = fp;
        uint32_t sv = ibex_slow_box_double(vm, d);
        *cage_io = vm->cage_base;
        return sv;
    }
    uint64_t ptag = v & PTAG_MASK;
    if (ptag == PTAG_OBJECT) return ((uint32_t)v) | STAG_OBJECT;
    if (ptag == PTAG_STRING) return ((uint32_t)v) | STAG_STRING;
    if (ptag == PTAG_BIGINT) return ((uint32_t)v) | STAG_BIGINT;
    if (ptag == PTAG_CELL)   return ((uint32_t)v) | STAG_CELL;
    if (v == ETAG_UNDEFINED) return SV_UNDEFINED;
    if (v == ETAG_NULL)      return SV_NULL;
    if (v == ETAG_FALSE)     return SV_FALSE;
    if (v == ETAG_TRUE)      return SV_TRUE;
    if (v == ETAG_EMPTY)     return SV_EMPTY;
    uint64_t etag = v & ETAG_MASK;
    if (etag == ETAG_SYMBOL)   return (((uint32_t)v) << 4) | STAG_SYM_OR_CAP;
    if (etag == ETAG_HOST_CAP) return (((uint32_t)v) << 4) | 8u | STAG_SYM_OR_CAP;
    return SV_UNDEFINED;
}

IBEX_ALWAYS_INLINE void check_write_barrier(VmState *vm, uint8_t *cage, uint32_t container_off, uint32_t sv) {
    uint32_t tag = sv & STAG_MASK;
    if (__builtin_expect((container_off - vm->nursery_start) >= vm->nursery_size, 0)) {
        if (tag <= STAG_BOXED_DOUBLE || tag == STAG_CELL) {
            uint32_t target = sv & ~7u;
            if (target != 0 && (target - vm->nursery_start) < vm->nursery_size) {
                uint32_t meta;
                memcpy(&meta, cage + container_off, 4);
                if (__builtin_expect((meta & FLAG_REMEMBERED) == 0u, 0)) {
                    ibex_slow_write_barrier(vm, container_off);
                }
            }
        }
    }
}

IBEX_ALWAYS_INLINE uint32_t inline_truthy(VmState *vm, const uint8_t *cage, uint64_t v) {
    if (v < FIRST_TAG_BITS) {
        double d = u64_to_f64(v);
        return (d != 0.0 && d == d) ? 1u : 0u;
    }
    if (v == ETAG_TRUE) return 1u;
    if (v == ETAG_FALSE || v == ETAG_UNDEFINED || v == ETAG_NULL || v == ETAG_EMPTY) return 0u;
    if ((v & PTAG_MASK) == PTAG_STRING) {
        uint32_t len;
        memcpy(&len, cage + (uint32_t)v + 4, 4);
        return len != 0u;
    }
    return ibex_slow_to_bool(vm, v);
}

#endif
