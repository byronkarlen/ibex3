/*
 * Ibex 3 Bytecode Interpreter (`dispatch.c`)
 *
 * Single C source compiled with Clang `[[clang::musttail]]` (and `preserve_none` where
 * supported) on x86-64/aarch64, with a macro-selected portable `switch` fallback.
 *
 * All 6 hot interpreter values stay pinned in hardware argument registers across every
 * tail-called opcode handler:
 *   (VmState *vm, const uint8_t *ip, uint64_t *regs, uint8_t *cage, Pic4 *ics, uint32_t budget)
 *
 * @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — musttail dispatch & 4-entry PICs
 */

#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* ============================================================================
 * Value & SmallValue Constants (exact lockstep with crates/ibex-value)
 * ============================================================================ */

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

/* ============================================================================
 * Shared #[repr(C)] ABI Structs (verified by _Static_assert)
 * ============================================================================ */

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
} VmState;

_Static_assert(sizeof(PicEntry) == 16, "PicEntry size mismatch");
_Static_assert(sizeof(Pic4) == 64, "Pic4 size mismatch");
_Static_assert(sizeof(FuncExecMeta) == 32, "FuncExecMeta size mismatch");
_Static_assert(sizeof(ObjTmplEntry) == 24, "ObjTmplEntry size mismatch");
_Static_assert(sizeof(CallFrame) == 56, "CallFrame size mismatch");

/* ============================================================================
 * Rust Slow-Path Prototypes
 * ============================================================================ */

extern void ibex_slow_write_barrier(VmState *vm, uint32_t container_off);
extern uint32_t ibex_slow_budget(VmState *vm);
extern uint64_t ibex_slow_load_str(VmState *vm, uint32_t str_id);
extern uint64_t ibex_slow_add(VmState *vm, uint64_t a, uint64_t b);
extern double ibex_slow_to_number(VmState *vm, uint64_t v);
extern uint32_t ibex_slow_to_bool(VmState *vm, uint64_t v);
extern uint32_t ibex_slow_strict_eq(VmState *vm, uint64_t a, uint64_t b);
extern uint32_t ibex_slow_abstract_eq(VmState *vm, uint64_t a, uint64_t b);
extern uint32_t ibex_slow_lt(VmState *vm, uint64_t a, uint64_t b);
extern uint32_t ibex_slow_le(VmState *vm, uint64_t a, uint64_t b);
extern uint64_t ibex_slow_typeof(VmState *vm, uint64_t v);
extern uint32_t ibex_slow_instanceof(VmState *vm, uint64_t lhs, uint64_t rhs);
extern uint32_t ibex_slow_in(VmState *vm, uint64_t key, uint64_t obj);
extern uint64_t ibex_slow_new_object(VmState *vm, uint32_t inline_cap);
extern uint64_t ibex_slow_new_object_proto(VmState *vm, uint64_t proto, uint32_t inline_cap);
extern uint64_t ibex_slow_new_object_buf(VmState *vm, uint32_t tmpl_id);
extern uint64_t ibex_slow_new_array(VmState *vm, uint32_t cap);
extern uint64_t ibex_slow_new_array_buf(VmState *vm, uint32_t tmpl_id);
extern int32_t ibex_slow_array_push(VmState *vm, uint64_t arr, uint64_t val);
extern uint64_t ibex_slow_get_length(VmState *vm, uint64_t obj);
extern uint64_t ibex_slow_get_by_id(VmState *vm, uint64_t obj, uint32_t mod_str_id, Pic4 *pic);
extern int32_t ibex_slow_put_by_id(VmState *vm, uint64_t obj, uint64_t val, uint32_t mod_str_id, Pic4 *pic);
extern int32_t ibex_slow_put_own_slot(VmState *vm, uint64_t obj, uint32_t slot, uint64_t val);
extern uint64_t ibex_slow_get_by_val(VmState *vm, uint64_t obj, uint64_t key);
extern int32_t ibex_slow_put_by_val(VmState *vm, uint64_t obj, uint64_t key, uint64_t val);
extern uint32_t ibex_slow_delete_by_id(VmState *vm, uint64_t obj, uint32_t mod_str_id);
extern uint32_t ibex_slow_delete_by_val(VmState *vm, uint64_t obj, uint64_t key);
extern uint64_t ibex_slow_new_closure(VmState *vm, uint32_t fn_id, uint32_t num_upvals);
extern uint64_t ibex_slow_new_cell(VmState *vm, uint64_t init_val);
extern int32_t ibex_slow_store_cell(VmState *vm, uint64_t cell, uint64_t val);
extern uint32_t ibex_slow_box_double(VmState *vm, double val);
extern const uint8_t *ibex_slow_verify_fn(VmState *vm, uint32_t fn_id);
extern uint64_t ibex_slow_call_native(VmState *vm, uint64_t callee, uint64_t this_val, const uint64_t *args, uint32_t argc);
extern uint64_t ibex_slow_construct(VmState *vm, uint64_t callee, const uint64_t *args, uint32_t argc);
extern uint64_t ibex_slow_call_builtin(VmState *vm, uint32_t builtin_id, const uint64_t *args, uint32_t argc);
extern const uint8_t *ibex_slow_throw(VmState *vm, uint64_t exc);

/* ============================================================================
 * Inline Helpers (Unaligned Little-Endian Loads, NaN-boxing, SmallValue)
 * ============================================================================ */

static inline uint16_t rd_u16(const uint8_t *p) {
    uint16_t v;
    memcpy(&v, p, 2);
    return v;
}

static inline int16_t rd_i16(const uint8_t *p) {
    int16_t v;
    memcpy(&v, p, 2);
    return v;
}

static inline uint32_t rd_u32(const uint8_t *p) {
    uint32_t v;
    memcpy(&v, p, 4);
    return v;
}

static inline int32_t rd_i32(const uint8_t *p) {
    int32_t v;
    memcpy(&v, p, 4);
    return v;
}

static inline double u64_to_f64(uint64_t u) {
    double d;
    memcpy(&d, &u, 8);
    return d;
}

static inline uint64_t f64_to_u64(double d) {
    if (__builtin_expect(d != d, 0)) {
        return CANONICAL_NAN_BITS;
    }
    uint64_t u;
    memcpy(&u, &d, 8);
    return u;
}

static inline int32_t js_to_i32(double d) {
    if (!isfinite(d) || d == 0.0) return 0;
    double t = trunc(d);
    double m = fmod(t, 4294967296.0);
    if (m < 0.0) m += 4294967296.0;
    return (int32_t)(uint32_t)m;
}

static inline uint64_t unpack_sv(const uint8_t *cage, uint32_t sv) {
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

/* Pack 64-bit Value into 32-bit SmallValue, using inline nursery bump-alloc for BoxedDouble! */
static inline uint32_t pack_sv(VmState *vm, uint8_t **cage_io, uint64_t v) {
    if (v < FIRST_TAG_BITS) {
        double d = u64_to_f64(v);
        int32_t i = (int32_t)d;
        /* Check fits in signed 29-bit SMI and is not -0.0 */
        if (__builtin_expect((double)i == d && !(i == 0 && (v >> 63)) &&
                             i >= -(1 << 28) && i <= ((1 << 28) - 1), 1)) {
            return (((uint32_t)i) << 3) | STAG_SMI;
        }
        /* Inline nursery bump-alloc for 16-byte BoxedDoubleCell */
        if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + 16u <= vm->nursery_end, 1)) {
            uint32_t off = vm->nursery_ptr;
            vm->nursery_ptr = off + 16u;
            uint8_t *p = (*cage_io) + off;
            uint32_t hdr_meta = CELL_BOXED_DOUBLE;
            uint32_t hdr_extra = 0;
            memcpy(p, &hdr_meta, 4);
            memcpy(p + 4, &hdr_extra, 4);
            memcpy(p + 8, &v, 8);
            return off | STAG_BOXED_DOUBLE;
        }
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

static inline void check_write_barrier(VmState *vm, uint32_t container_off, uint32_t sv) {
    uint32_t tag = sv & STAG_MASK;
    if (__builtin_expect((container_off - vm->nursery_start) >= vm->nursery_size, 0)) {
        if (tag <= STAG_BOXED_DOUBLE || tag == STAG_CELL) {
            uint32_t target = sv & ~7u;
            if (target != 0 && (target - vm->nursery_start) < vm->nursery_size) {
                ibex_slow_write_barrier(vm, container_off);
            }
        }
    }
}

static inline uint32_t inline_truthy(VmState *vm, const uint8_t *cage, uint64_t v) {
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

/* ============================================================================
 * Dispatch Abstraction: Clang [[clang::musttail]] vs Portable switch
 * ============================================================================ */

#if defined(IBEX_USE_MUSTTAIL) && defined(__clang__)
#  if __has_attribute(preserve_none)
#    define IBEX_CC __attribute__((preserve_none))
#  else
#    define IBEX_CC
#  endif
#  define HANDLER_SIG (VmState *vm, const uint8_t *ip, uint64_t *regs, uint8_t *cage, Pic4 *ics, uint32_t budget)
typedef int32_t (IBEX_CC *OpHandler) HANDLER_SIG;
static const OpHandler g_dispatch[256];
#  define NEXT_AT(next_ip) \
    do { const uint8_t *_nip = (next_ip); \
         __attribute__((musttail)) return g_dispatch[*_nip](vm, _nip, regs, cage, ics, budget); } while (0)
#  define HANDLE_THROW(exc_val) \
    do { \
        vm->cur_ip = ip; \
        const uint8_t *_hip = ibex_slow_throw(vm, (exc_val)); \
        if (!_hip) return vm->status; \
        regs = vm->fp->regs; \
        ics = vm->funcs[vm->fp->fn_id].ics; \
        cage = vm->cage_base; \
        NEXT_AT(_hip); \
    } while (0)
#  define CHECK_SLOW_STATUS() \
    do { \
        cage = vm->cage_base; \
        if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { \
            if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception); \
            return vm->status; \
        } \
    } while (0)
#  define DEF_OP(name) static int32_t IBEX_CC op_##name HANDLER_SIG
#else
#  define IBEX_PORTABLE_SWITCH 1
#endif

/* ============================================================================
 * Shared Handler Bodies (identical semantics for musttail & switch!)
 * ============================================================================ */

#define BODY_RET() do { \
    uint64_t ret_v = regs[ip[1]]; \
    CallFrame *cur = vm->fp; \
    if (__builtin_expect(cur == vm->entry_fp, 0)) { \
        vm->return_val = ret_v; \
        return DISPATCH_OK; \
    } \
    const uint8_t *nip = cur->saved_ip; \
    uint64_t *pregs = cur->saved_regs; \
    Pic4 *pics = cur->saved_ics; \
    pregs[cur->dst_reg] = ret_v; \
    vm->fp = cur - 1; \
    regs = pregs; \
    ics = pics; \
    NEXT_AT(nip); \
} while (0)

#define BODY_RET_UNDEF() do { \
    CallFrame *cur = vm->fp; \
    if (__builtin_expect(cur == vm->entry_fp, 0)) { \
        vm->return_val = ETAG_UNDEFINED; \
        return DISPATCH_OK; \
    } \
    const uint8_t *nip = cur->saved_ip; \
    uint64_t *pregs = cur->saved_regs; \
    Pic4 *pics = cur->saved_ics; \
    pregs[cur->dst_reg] = ETAG_UNDEFINED; \
    vm->fp = cur - 1; \
    regs = pregs; \
    ics = pics; \
    NEXT_AT(nip); \
} while (0)

#define BODY_GET_BY_ID() do { \
    uint8_t dst = ip[1], obj_r = ip[2]; \
    uint64_t ov = regs[obj_r]; \
    if (__builtin_expect((ov & PTAG_MASK) == PTAG_OBJECT, 1)) { \
        uint8_t *obj = cage + (uint32_t)ov; \
        uint32_t meta; memcpy(&meta, obj, 4); \
        if (__builtin_expect((meta & 0xffu) == CELL_OBJECT, 1)) { \
            uint32_t sh; memcpy(&sh, obj + 4, 4); \
            Pic4 *pic = &ics[ip[5]]; \
            for (int _k = 0; _k < 4; _k++) { \
                if (pic->entries[_k].shape_id == sh) { \
                    uint32_t ke = pic->entries[_k].kind_epoch; \
                    uint32_t kind = ke & 0xffu; \
                    if (__builtin_expect(kind == PIC_OWN_INLINE, 1)) { \
                        uint32_t sv; memcpy(&sv, obj + 16 + pic->entries[_k].slot * 4u, 4); \
                        regs[dst] = unpack_sv(cage, sv); \
                        NEXT_AT(ip + 6); \
                    } else if (kind == PIC_OWN_OVERFLOW) { \
                        uint32_t ov_off; memcpy(&ov_off, obj + 8, 4); \
                        uint32_t sv; memcpy(&sv, cage + ov_off + 16 + pic->entries[_k].slot * 4u, 4); \
                        regs[dst] = unpack_sv(cage, sv); \
                        NEXT_AT(ip + 6); \
                    } else if (kind == PIC_PROTO_INLINE && (ke >> 8) == vm->proto_epoch) { \
                        uint8_t *holder = cage + pic->entries[_k].aux_u32; \
                        uint32_t sv; memcpy(&sv, holder + 16 + pic->entries[_k].slot * 4u, 4); \
                        regs[dst] = unpack_sv(cage, sv); \
                        NEXT_AT(ip + 6); \
                    } else if (kind == PIC_ABSENT && (ke >> 8) == vm->proto_epoch) { \
                        regs[dst] = ETAG_UNDEFINED; \
                        NEXT_AT(ip + 6); \
                    } \
                    break; \
                } \
            } \
        } \
    } \
    vm->cur_ip = ip; \
    uint64_t r = ibex_slow_get_by_id(vm, ov, rd_u16(ip + 3), &ics[ip[5]]); \
    CHECK_SLOW_STATUS(); \
    regs[dst] = r; \
    NEXT_AT(ip + 6); \
} while (0)

#define BODY_PUT_BY_ID() do { \
    uint8_t obj_r = ip[1], val_r = ip[2]; \
    uint64_t ov = regs[obj_r]; \
    uint64_t vv = regs[val_r]; \
    if (__builtin_expect((ov & PTAG_MASK) == PTAG_OBJECT, 1)) { \
        uint32_t obj_off = (uint32_t)ov; \
        uint8_t *obj = cage + obj_off; \
        uint32_t meta; memcpy(&meta, obj, 4); \
        if (__builtin_expect((meta & 0xffu) == CELL_OBJECT, 1)) { \
            uint32_t sh; memcpy(&sh, obj + 4, 4); \
            Pic4 *pic = &ics[ip[5]]; \
            for (int _k = 0; _k < 4; _k++) { \
                if (pic->entries[_k].shape_id == sh) { \
                    uint32_t kind = pic->entries[_k].kind_epoch & 0xffu; \
                    if (kind == PIC_OWN_INLINE) { \
                        uint32_t sv = pack_sv(vm, &cage, vv); \
                        if (__builtin_expect(vm->status != DISPATCH_OK, 0)) return vm->status; \
                        obj_off = (uint32_t)regs[obj_r]; /* reload in case GC moved obj */ \
                        memcpy(cage + obj_off + 16 + pic->entries[_k].slot * 4u, &sv, 4); \
                        check_write_barrier(vm, obj_off, sv); \
                        NEXT_AT(ip + 6); \
                    } else if (kind == PIC_ADD_INLINE) { \
                        uint32_t sv = pack_sv(vm, &cage, vv); \
                        if (__builtin_expect(vm->status != DISPATCH_OK, 0)) return vm->status; \
                        obj_off = (uint32_t)regs[obj_r]; \
                        uint8_t *obj2 = cage + obj_off; \
                        uint32_t new_sh = pic->entries[_k].aux_u32; \
                        memcpy(obj2 + 16 + pic->entries[_k].slot * 4u, &sv, 4); \
                        memcpy(obj2 + 4, &new_sh, 4); \
                        check_write_barrier(vm, obj_off, sv); \
                        NEXT_AT(ip + 6); \
                    } \
                    break; \
                } \
            } \
        } \
    } \
    vm->cur_ip = ip; \
    int32_t err = ibex_slow_put_by_id(vm, ov, vv, rd_u16(ip + 3), &ics[ip[5]]); \
    cage = vm->cage_base; \
    if (__builtin_expect(err != 0, 0)) { \
        if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception); \
        return vm->status; \
    } \
    NEXT_AT(ip + 6); \
} while (0)

#define BODY_GET_GLOBAL_BY_ID() do { \
    uint8_t dst = ip[1]; \
    uint32_t g_off = vm->global_obj; \
    uint8_t *gobj = cage + g_off; \
    uint32_t sh; memcpy(&sh, gobj + 4, 4); \
    Pic4 *pic = &ics[ip[4]]; \
    if (__builtin_expect(pic->entries[0].shape_id == sh, 1)) { \
        uint32_t kind = pic->entries[0].kind_epoch & 0xffu; \
        if (kind == PIC_OWN_INLINE) { \
            uint32_t sv; memcpy(&sv, gobj + 16 + pic->entries[0].slot * 4u, 4); \
            regs[dst] = unpack_sv(cage, sv); \
            NEXT_AT(ip + 5); \
        } else if (kind == PIC_OWN_OVERFLOW) { \
            uint32_t ov_off; memcpy(&ov_off, gobj + 8, 4); \
            uint32_t sv; memcpy(&sv, cage + ov_off + 16 + pic->entries[0].slot * 4u, 4); \
            regs[dst] = unpack_sv(cage, sv); \
            NEXT_AT(ip + 5); \
        } \
    } \
    vm->cur_ip = ip; \
    uint64_t r = ibex_slow_get_by_id(vm, PTAG_OBJECT | (uint64_t)g_off, rd_u16(ip + 2), pic); \
    CHECK_SLOW_STATUS(); \
    regs[dst] = r; \
    NEXT_AT(ip + 5); \
} while (0)

#define BODY_PUT_GLOBAL_BY_ID() do { \
    uint8_t val_r = ip[1]; \
    uint32_t g_off = vm->global_obj; \
    Pic4 *pic = &ics[ip[4]]; \
    vm->cur_ip = ip; \
    int32_t err = ibex_slow_put_by_id(vm, PTAG_OBJECT | (uint64_t)g_off, regs[val_r], rd_u16(ip + 2), pic); \
    cage = vm->cage_base; \
    if (__builtin_expect(err != 0, 0)) { \
        if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception); \
        return vm->status; \
    } \
    NEXT_AT(ip + 5); \
} while (0)

#define BODY_GET_BY_VAL() do { \
    uint8_t dst = ip[1], obj_r = ip[2], key_r = ip[3]; \
    uint64_t ov = regs[obj_r], kv = regs[key_r]; \
    if (__builtin_expect(((ov & PTAG_MASK) == PTAG_OBJECT) & (kv < FIRST_TAG_BITS), 1)) { \
        uint8_t *obj = cage + (uint32_t)ov; \
        uint32_t meta; memcpy(&meta, obj, 4); \
        uint32_t kind = meta & 0xffu; \
        double kd = u64_to_f64(kv); \
        uint32_t idx = (uint32_t)kd; \
        if (__builtin_expect((double)idx == kd, 1)) { \
            uint32_t len; memcpy(&len, obj + 4, 4); \
            if (kind == CELL_ARRAY && idx < len) { \
                uint32_t st_off; memcpy(&st_off, obj + 12, 4); \
                uint16_t ek = (uint16_t)(meta >> 16); \
                if (ek == 0u) { /* PackedDouble */ \
                    double dv; memcpy(&dv, cage + st_off + 16 + (size_t)idx * 8u, 8); \
                    regs[dst] = f64_to_u64(dv); \
                    NEXT_AT(ip + 4); \
                } else { \
                    uint32_t sv; memcpy(&sv, cage + st_off + 16 + (size_t)idx * 4u, 4); \
                    regs[dst] = (sv == SV_EMPTY) ? ETAG_UNDEFINED : unpack_sv(cage, sv); \
                    NEXT_AT(ip + 4); \
                } \
            } else if (kind == CELL_TYPED_ARRAY && idx < len && (meta >> 16) == 0u) { \
                /* Uint8Array ultra-fast load (j7-u8-16m!) */ \
                uint8_t *dp; memcpy(&dp, obj + 24, 8); \
                double dv = (double)dp[idx]; \
                uint64_t u; memcpy(&u, &dv, 8); \
                regs[dst] = u; \
                NEXT_AT(ip + 4); \
            } \
        } \
    } \
    vm->cur_ip = ip; \
    uint64_t r = ibex_slow_get_by_val(vm, ov, kv); \
    CHECK_SLOW_STATUS(); \
    regs[dst] = r; \
    NEXT_AT(ip + 4); \
} while (0)

#define BODY_PUT_BY_VAL() do { \
    uint8_t obj_r = ip[1], key_r = ip[2], val_r = ip[3]; \
    uint64_t ov = regs[obj_r], kv = regs[key_r], vv = regs[val_r]; \
    if (__builtin_expect(((ov & PTAG_MASK) == PTAG_OBJECT) & (kv < FIRST_TAG_BITS), 1)) { \
        uint8_t *obj = cage + (uint32_t)ov; \
        uint32_t meta; memcpy(&meta, obj, 4); \
        uint32_t kind = meta & 0xffu; \
        double kd = u64_to_f64(kv); \
        uint32_t idx = (uint32_t)kd; \
        if (__builtin_expect((double)idx == kd, 1)) { \
            uint32_t len; memcpy(&len, obj + 4, 4); \
            if (kind == CELL_TYPED_ARRAY && idx < len && (meta >> 16) == 0u && vv < FIRST_TAG_BITS) { \
                uint8_t *dp; memcpy(&dp, obj + 24, 8); \
                dp[idx] = (uint8_t)(int32_t)u64_to_f64(vv); \
                NEXT_AT(ip + 4); \
            } else if (kind == CELL_ARRAY && idx < len) { \
                uint32_t st_off; memcpy(&st_off, obj + 12, 4); \
                uint16_t ek = (uint16_t)(meta >> 16); \
                if (ek == 0u && vv < FIRST_TAG_BITS) { \
                    double dv = u64_to_f64(vv); \
                    memcpy(cage + st_off + 16 + (size_t)idx * 8u, &dv, 8); \
                    NEXT_AT(ip + 4); \
                } else if (ek != 0u) { \
                    uint32_t sv = pack_sv(vm, &cage, vv); \
                    if (__builtin_expect(vm->status != DISPATCH_OK, 0)) return vm->status; \
                    uint8_t *obj2 = cage + (uint32_t)regs[obj_r]; \
                    memcpy(&st_off, obj2 + 12, 4); \
                    memcpy(cage + st_off + 16 + (size_t)idx * 4u, &sv, 4); \
                    check_write_barrier(vm, st_off, sv); \
                    NEXT_AT(ip + 4); \
                } \
            } \
        } \
    } \
    vm->cur_ip = ip; \
    int32_t err = ibex_slow_put_by_val(vm, ov, kv, vv); \
    cage = vm->cage_base; \
    if (__builtin_expect(err != 0, 0)) { \
        if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception); \
        return vm->status; \
    } \
    NEXT_AT(ip + 4); \
} while (0)

#define BODY_CALL() do { \
    uint8_t dst = ip[1], base = ip[2], argc = ip[3]; \
    uint64_t callee_v = regs[base]; \
    if (__builtin_expect((callee_v & PTAG_MASK) == PTAG_OBJECT, 1)) { \
        uint8_t *cl = cage + (uint32_t)callee_v; \
        uint32_t meta; memcpy(&meta, cl, 4); \
        if (__builtin_expect((meta & 0xffu) == CELL_CLOSURE, 1)) { \
            uint32_t fn_id; memcpy(&fn_id, cl + 4, 4); \
            FuncExecMeta *fm = &vm->funcs[fn_id]; \
            const uint8_t *code = fm->code; \
            if (__builtin_expect(code == NULL, 0)) { \
                vm->cur_ip = ip; \
                code = ibex_slow_verify_fn(vm, fn_id); \
                if (!code) return vm->status; \
                cage = vm->cage_base; \
            } \
            CallFrame *cur = vm->fp; \
            CallFrame *nxt = cur + 1; \
            uint64_t *new_regs = regs + cur->num_regs; \
            if (__builtin_expect(nxt < vm->frames_end && new_regs + fm->num_regs <= vm->reg_stack_end, 1)) { \
                uint32_t ncopy = argc < fm->num_regs ? argc : fm->num_regs; \
                for (uint32_t _i = 0; _i < ncopy; _i++) new_regs[_i] = regs[base + 2 + _i]; \
                for (uint32_t _i = ncopy; _i < fm->num_regs; _i++) new_regs[_i] = ETAG_UNDEFINED; \
                nxt->saved_ip = ip + 4; \
                nxt->saved_regs = regs; \
                nxt->saved_ics = ics; \
                nxt->regs = new_regs; \
                nxt->closure = regs[base]; \
                nxt->this_val = regs[base + 1]; \
                nxt->fn_id = fn_id; \
                nxt->num_regs = fm->num_regs; \
                nxt->dst_reg = dst; \
                nxt->is_construct = 0; \
                vm->fp = nxt; \
                regs = new_regs; \
                ics = fm->ics; \
                if (__builtin_expect(--budget == 0u, 0)) { \
                    budget = ibex_slow_budget(vm); \
                    if (budget == 0u) return vm->status; \
                } \
                NEXT_AT(code); \
            } \
        } \
    } \
    vm->cur_ip = ip; \
    uint64_t res = ibex_slow_call_native(vm, callee_v, regs[base + 1], &regs[base + 2], argc); \
    CHECK_SLOW_STATUS(); \
    regs[dst] = res; \
    NEXT_AT(ip + 4); \
} while (0)

#define BODY_NEW_OBJECT() do { \
    uint8_t dst = ip[1]; \
    uint16_t cap = ip[2] < 4 ? 4 : ip[2]; \
    uint32_t sz = (16u + (uint32_t)cap * 4u + 7u) & ~7u; \
    if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + sz <= vm->nursery_end, 1)) { \
        uint32_t off = vm->nursery_ptr; \
        vm->nursery_ptr = off + sz; \
        uint8_t *p = cage + off; \
        uint32_t meta = CELL_OBJECT | ((uint32_t)cap << 16); \
        uint32_t sh = vm->empty_shape_id; \
        uint32_t zero = 0u; \
        uint32_t proto = vm->object_proto; \
        memcpy(p, &meta, 4); \
        memcpy(p + 4, &sh, 4); \
        memcpy(p + 8, &zero, 4); \
        memcpy(p + 12, &proto, 4); \
        uint32_t *slots = (uint32_t *)(p + 16); \
        for (uint16_t _i = 0; _i < cap; _i++) slots[_i] = SV_EMPTY; \
        regs[dst] = PTAG_OBJECT | (uint64_t)off; \
        NEXT_AT(ip + 3); \
    } \
    vm->cur_ip = ip; \
    uint64_t r = ibex_slow_new_object(vm, cap); \
    CHECK_SLOW_STATUS(); \
    regs[dst] = r; \
    NEXT_AT(ip + 3); \
} while (0)

#define BODY_NEW_OBJECT_BUF() do { \
    uint8_t dst = ip[1]; \
    uint16_t tid = rd_u16(ip + 2); \
    ObjTmplEntry *te = &vm->obj_tmpls[tid]; \
    if (__builtin_expect(!vm->gc_stress && te->ready && vm->nursery_ptr + te->alloc_bytes <= vm->nursery_end, 1)) { \
        uint32_t off = vm->nursery_ptr; \
        vm->nursery_ptr = off + te->alloc_bytes; \
        uint8_t *p = cage + off; \
        uint32_t meta = CELL_OBJECT | ((uint32_t)te->inline_cap << 16); \
        uint32_t zero = 0u; \
        uint32_t proto = vm->object_proto; \
        memcpy(p, &meta, 4); \
        memcpy(p + 4, &te->shape_id, 4); \
        memcpy(p + 8, &zero, 4); \
        memcpy(p + 12, &proto, 4); \
        memcpy(p + 16, te->slots, (size_t)te->slot_count * 4u); \
        uint32_t *slots = (uint32_t *)(p + 16); \
        for (uint16_t _i = te->slot_count; _i < te->inline_cap; _i++) slots[_i] = SV_EMPTY; \
        regs[dst] = PTAG_OBJECT | (uint64_t)off; \
        NEXT_AT(ip + 4); \
    } \
    vm->cur_ip = ip; \
    uint64_t r = ibex_slow_new_object_buf(vm, tid); \
    CHECK_SLOW_STATUS(); \
    regs[dst] = r; \
    NEXT_AT(ip + 4); \
} while (0)

#define BODY_PUT_OWN_SLOT() do { \
    uint8_t obj_r = ip[1], slot = ip[2], val_r = ip[3]; \
    uint64_t ov = regs[obj_r]; \
    uint64_t vv = regs[val_r]; \
    uint32_t obj_off = (uint32_t)ov; \
    uint32_t meta; memcpy(&meta, cage + obj_off, 4); \
    if (__builtin_expect((ov & PTAG_MASK) == PTAG_OBJECT && (meta & 0xffu) == CELL_OBJECT && slot < (meta >> 16), 1)) { \
        uint32_t sv = pack_sv(vm, &cage, vv); \
        if (__builtin_expect(vm->status != DISPATCH_OK, 0)) return vm->status; \
        obj_off = (uint32_t)regs[obj_r]; \
        memcpy(cage + obj_off + 16 + (size_t)slot * 4u, &sv, 4); \
        check_write_barrier(vm, obj_off, sv); \
        NEXT_AT(ip + 4); \
    } \
    vm->cur_ip = ip; \
    int32_t err = ibex_slow_put_own_slot(vm, ov, slot, vv); \
    cage = vm->cage_base; \
    if (err != 0) return vm->status; \
    NEXT_AT(ip + 4); \
} while (0)

#define BODY_NEW_CLOSURE() do { \
    uint8_t dst = ip[1]; \
    uint16_t fn_id = rd_u16(ip + 2); \
    uint8_t nuv = ip[4]; \
    uint32_t sz = (24u + (uint32_t)nuv * 4u + 7u) & ~7u; \
    if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + sz <= vm->nursery_end, 1)) { \
        uint32_t off = vm->nursery_ptr; \
        vm->nursery_ptr = off + sz; \
        uint8_t *p = cage + off; \
        uint32_t meta = CELL_CLOSURE | ((uint32_t)nuv << 16); \
        uint32_t fid32 = fn_id; \
        uint32_t zero = 0u; \
        uint32_t fproto = vm->function_proto; \
        memcpy(p, &meta, 4); \
        memcpy(p + 4, &fid32, 4); \
        memcpy(p + 8, &fproto, 4); \
        memcpy(p + 12, &zero, 4); \
        memcpy(p + 16, &zero, 4); \
        memcpy(p + 20, &zero, 4); \
        uint32_t *uvs = (uint32_t *)(p + 24); \
        for (uint8_t _i = 0; _i < nuv; _i++) uvs[_i] = SV_UNDEFINED; \
        regs[dst] = PTAG_OBJECT | (uint64_t)off; \
        NEXT_AT(ip + 5); \
    } \
    vm->cur_ip = ip; \
    uint64_t r = ibex_slow_new_closure(vm, fn_id, nuv); \
    CHECK_SLOW_STATUS(); \
    regs[dst] = r; \
    NEXT_AT(ip + 5); \
} while (0)

/* ============================================================================
 * Musttail Handler Definitions
 * ============================================================================ */

#ifndef IBEX_PORTABLE_SWITCH

DEF_OP(invalid) { vm->status = DISPATCH_VERIFY_ERR; return DISPATCH_VERIFY_ERR; }
DEF_OP(ret) { BODY_RET(); }
DEF_OP(ret_undef) { BODY_RET_UNDEF(); }
DEF_OP(mov) { regs[ip[1]] = regs[ip[2]]; NEXT_AT(ip + 3); }
DEF_OP(load_undef) { regs[ip[1]] = ETAG_UNDEFINED; NEXT_AT(ip + 2); }
DEF_OP(load_null) { regs[ip[1]] = ETAG_NULL; NEXT_AT(ip + 2); }
DEF_OP(load_true) { regs[ip[1]] = ETAG_TRUE; NEXT_AT(ip + 2); }
DEF_OP(load_false) { regs[ip[1]] = ETAG_FALSE; NEXT_AT(ip + 2); }
DEF_OP(load_zero) { regs[ip[1]] = 0; NEXT_AT(ip + 2); }
DEF_OP(load_i8) { double d = (double)(int8_t)ip[2]; uint64_t u; memcpy(&u, &d, 8); regs[ip[1]] = u; NEXT_AT(ip + 3); }
DEF_OP(load_i32) { double d = (double)rd_i32(ip + 2); uint64_t u; memcpy(&u, &d, 8); regs[ip[1]] = u; NEXT_AT(ip + 6); }
DEF_OP(load_const_f64) { regs[ip[1]] = f64_to_u64(vm->consts[rd_u16(ip + 2)]); NEXT_AT(ip + 4); }
DEF_OP(load_str) {
    vm->cur_ip = ip;
    uint64_t r = ibex_slow_load_str(vm, rd_u32(ip + 2));
    CHECK_SLOW_STATUS();
    regs[ip[1]] = r;
    NEXT_AT(ip + 6);
}
DEF_OP(load_global) { regs[ip[1]] = PTAG_OBJECT | (uint64_t)vm->global_obj; NEXT_AT(ip + 2); }
DEF_OP(load_this) { regs[ip[1]] = vm->fp->this_val; NEXT_AT(ip + 2); }

DEF_OP(add) {
    uint64_t a = regs[ip[2]], b = regs[ip[3]];
    if (__builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)) {
        regs[ip[1]] = f64_to_u64(u64_to_f64(a) + u64_to_f64(b));
        NEXT_AT(ip + 4);
    }
    vm->cur_ip = ip;
    uint64_t r = ibex_slow_add(vm, a, b);
    CHECK_SLOW_STATUS();
    regs[ip[1]] = r;
    NEXT_AT(ip + 4);
}
DEF_OP(add_n) {
    uint64_t a = regs[ip[2]], b = regs[ip[3]];
    if (__builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)) {
        regs[ip[1]] = f64_to_u64(u64_to_f64(a) + u64_to_f64(b));
        NEXT_AT(ip + 4);
    }
    double da = (a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a);
    double db = (b < FIRST_TAG_BITS) ? u64_to_f64(b) : ibex_slow_to_number(vm, b);
    regs[ip[1]] = f64_to_u64(da + db);
    NEXT_AT(ip + 4);
}
DEF_OP(sub) {
    uint64_t a = regs[ip[2]], b = regs[ip[3]];
    double da = __builtin_expect(a < FIRST_TAG_BITS, 1) ? u64_to_f64(a) : ibex_slow_to_number(vm, a);
    double db = __builtin_expect(b < FIRST_TAG_BITS, 1) ? u64_to_f64(b) : ibex_slow_to_number(vm, b);
    regs[ip[1]] = f64_to_u64(da - db);
    NEXT_AT(ip + 4);
}
DEF_OP(mul) {
    uint64_t a = regs[ip[2]], b = regs[ip[3]];
    double da = __builtin_expect(a < FIRST_TAG_BITS, 1) ? u64_to_f64(a) : ibex_slow_to_number(vm, a);
    double db = __builtin_expect(b < FIRST_TAG_BITS, 1) ? u64_to_f64(b) : ibex_slow_to_number(vm, b);
    regs[ip[1]] = f64_to_u64(da * db);
    NEXT_AT(ip + 4);
}
DEF_OP(div) {
    uint64_t a = regs[ip[2]], b = regs[ip[3]];
    double da = __builtin_expect(a < FIRST_TAG_BITS, 1) ? u64_to_f64(a) : ibex_slow_to_number(vm, a);
    double db = __builtin_expect(b < FIRST_TAG_BITS, 1) ? u64_to_f64(b) : ibex_slow_to_number(vm, b);
    regs[ip[1]] = f64_to_u64(da / db);
    NEXT_AT(ip + 4);
}
DEF_OP(mod) {
    uint64_t a = regs[ip[2]], b = regs[ip[3]];
    double da = __builtin_expect(a < FIRST_TAG_BITS, 1) ? u64_to_f64(a) : ibex_slow_to_number(vm, a);
    double db = __builtin_expect(b < FIRST_TAG_BITS, 1) ? u64_to_f64(b) : ibex_slow_to_number(vm, b);
    regs[ip[1]] = f64_to_u64(fmod(da, db));
    NEXT_AT(ip + 4);
}
DEF_OP(neg) {
    uint64_t a = regs[ip[2]];
    double da = __builtin_expect(a < FIRST_TAG_BITS, 1) ? u64_to_f64(a) : ibex_slow_to_number(vm, a);
    regs[ip[1]] = f64_to_u64(-da);
    NEXT_AT(ip + 3);
}
DEF_OP(bit_and) {
    uint64_t a = regs[ip[2]], b = regs[ip[3]];
    int32_t ia = js_to_i32((a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a));
    int32_t ib = js_to_i32((b < FIRST_TAG_BITS) ? u64_to_f64(b) : ibex_slow_to_number(vm, b));
    regs[ip[1]] = f64_to_u64((double)(ia & ib));
    NEXT_AT(ip + 4);
}
DEF_OP(bit_or) {
    uint64_t a = regs[ip[2]], b = regs[ip[3]];
    int32_t ia = js_to_i32((a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a));
    int32_t ib = js_to_i32((b < FIRST_TAG_BITS) ? u64_to_f64(b) : ibex_slow_to_number(vm, b));
    regs[ip[1]] = f64_to_u64((double)(ia | ib));
    NEXT_AT(ip + 4);
}
DEF_OP(bit_xor) {
    uint64_t a = regs[ip[2]], b = regs[ip[3]];
    int32_t ia = js_to_i32((a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a));
    int32_t ib = js_to_i32((b < FIRST_TAG_BITS) ? u64_to_f64(b) : ibex_slow_to_number(vm, b));
    regs[ip[1]] = f64_to_u64((double)(ia ^ ib));
    NEXT_AT(ip + 4);
}
DEF_OP(bit_not) {
    uint64_t a = regs[ip[2]];
    int32_t ia = js_to_i32((a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a));
    regs[ip[1]] = f64_to_u64((double)(~ia));
    NEXT_AT(ip + 3);
}
DEF_OP(shl) {
    uint64_t a = regs[ip[2]], b = regs[ip[3]];
    int32_t ia = js_to_i32((a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a));
    uint32_t ub = (uint32_t)js_to_i32((b < FIRST_TAG_BITS) ? u64_to_f64(b) : ibex_slow_to_number(vm, b)) & 31u;
    regs[ip[1]] = f64_to_u64((double)(int32_t)((uint32_t)ia << ub));
    NEXT_AT(ip + 4);
}
DEF_OP(shr) {
    uint64_t a = regs[ip[2]], b = regs[ip[3]];
    int32_t ia = js_to_i32((a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a));
    uint32_t ub = (uint32_t)js_to_i32((b < FIRST_TAG_BITS) ? u64_to_f64(b) : ibex_slow_to_number(vm, b)) & 31u;
    regs[ip[1]] = f64_to_u64((double)(ia >> ub));
    NEXT_AT(ip + 4);
}
DEF_OP(ushr) {
    uint64_t a = regs[ip[2]], b = regs[ip[3]];
    uint32_t ua = (uint32_t)js_to_i32((a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a));
    uint32_t ub = (uint32_t)js_to_i32((b < FIRST_TAG_BITS) ? u64_to_f64(b) : ibex_slow_to_number(vm, b)) & 31u;
    regs[ip[1]] = f64_to_u64((double)(ua >> ub));
    NEXT_AT(ip + 4);
}
DEF_OP(not_op) { regs[ip[1]] = inline_truthy(vm, cage, regs[ip[2]]) ? ETAG_FALSE : ETAG_TRUE; NEXT_AT(ip + 3); }
DEF_OP(typeof_op) {
    vm->cur_ip = ip;
    uint64_t r = ibex_slow_typeof(vm, regs[ip[2]]);
    CHECK_SLOW_STATUS();
    regs[ip[1]] = r;
    NEXT_AT(ip + 3);
}
DEF_OP(add_i8_n) {
    uint64_t a = regs[ip[2]];
    double da = __builtin_expect(a < FIRST_TAG_BITS, 1) ? u64_to_f64(a) : ibex_slow_to_number(vm, a);
    regs[ip[1]] = f64_to_u64(da + (double)(int8_t)ip[3]);
    NEXT_AT(ip + 4);
}
DEF_OP(bit_and_i8_n) {
    uint64_t a = regs[ip[2]];
    int32_t ia = __builtin_expect(a < FIRST_TAG_BITS, 1) ? (int32_t)u64_to_f64(a) : js_to_i32(ibex_slow_to_number(vm, a));
    regs[ip[1]] = f64_to_u64((double)(ia & (int32_t)(int8_t)ip[3]));
    NEXT_AT(ip + 4);
}

DEF_OP(eq) {
    uint64_t a = regs[ip[2]], b = regs[ip[3]];
    uint32_t r = ((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS))
        ? (uint32_t)(u64_to_f64(a) == u64_to_f64(b))
        : ibex_slow_abstract_eq(vm, a, b);
    regs[ip[1]] = ETAG_BOOL | r;
    NEXT_AT(ip + 4);
}
DEF_OP(neq) {
    uint64_t a = regs[ip[2]], b = regs[ip[3]];
    uint32_t r = ((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS))
        ? (uint32_t)(u64_to_f64(a) != u64_to_f64(b))
        : (ibex_slow_abstract_eq(vm, a, b) ^ 1u);
    regs[ip[1]] = ETAG_BOOL | r;
    NEXT_AT(ip + 4);
}
DEF_OP(strict_eq) {
    uint64_t a = regs[ip[2]], b = regs[ip[3]];
    uint32_t r;
    if ((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS)) r = (uint32_t)(u64_to_f64(a) == u64_to_f64(b));
    else if (a == b) r = 1u;
    else if (((a & PTAG_MASK) == PTAG_STRING) & ((b & PTAG_MASK) == PTAG_STRING)) r = ibex_slow_strict_eq(vm, a, b);
    else r = 0u;
    regs[ip[1]] = ETAG_BOOL | r;
    NEXT_AT(ip + 4);
}
DEF_OP(strict_neq) {
    uint64_t a = regs[ip[2]], b = regs[ip[3]];
    uint32_t r;
    if ((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS)) r = (uint32_t)(u64_to_f64(a) != u64_to_f64(b));
    else if (a == b) r = 0u;
    else if (((a & PTAG_MASK) == PTAG_STRING) & ((b & PTAG_MASK) == PTAG_STRING)) r = ibex_slow_strict_eq(vm, a, b) ^ 1u;
    else r = 1u;
    regs[ip[1]] = ETAG_BOOL | r;
    NEXT_AT(ip + 4);
}
DEF_OP(lt) {
    uint64_t a = regs[ip[2]], b = regs[ip[3]];
    uint32_t r = __builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)
        ? (uint32_t)(u64_to_f64(a) < u64_to_f64(b))
        : ibex_slow_lt(vm, a, b);
    regs[ip[1]] = ETAG_BOOL | r;
    NEXT_AT(ip + 4);
}
DEF_OP(le) {
    uint64_t a = regs[ip[2]], b = regs[ip[3]];
    uint32_t r = __builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)
        ? (uint32_t)(u64_to_f64(a) <= u64_to_f64(b))
        : ibex_slow_le(vm, a, b);
    regs[ip[1]] = ETAG_BOOL | r;
    NEXT_AT(ip + 4);
}
DEF_OP(gt) {
    uint64_t a = regs[ip[2]], b = regs[ip[3]];
    uint32_t r = __builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)
        ? (uint32_t)(u64_to_f64(a) > u64_to_f64(b))
        : ibex_slow_lt(vm, b, a);
    regs[ip[1]] = ETAG_BOOL | r;
    NEXT_AT(ip + 4);
}
DEF_OP(ge) {
    uint64_t a = regs[ip[2]], b = regs[ip[3]];
    uint32_t r = __builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)
        ? (uint32_t)(u64_to_f64(a) >= u64_to_f64(b))
        : ibex_slow_le(vm, b, a);
    regs[ip[1]] = ETAG_BOOL | r;
    NEXT_AT(ip + 4);
}

DEF_OP(jmp) {
    int16_t rel = rd_i16(ip + 1);
    if (rel < 0 && __builtin_expect(--budget == 0u, 0)) {
        budget = ibex_slow_budget(vm);
        if (budget == 0u) return vm->status;
    }
    NEXT_AT(ip + rel);
}
DEF_OP(jmp32) {
    int32_t rel = rd_i32(ip + 1);
    if (rel < 0 && __builtin_expect(--budget == 0u, 0)) {
        budget = ibex_slow_budget(vm);
        if (budget == 0u) return vm->status;
    }
    NEXT_AT(ip + rel);
}
DEF_OP(jtrue) {
    if (inline_truthy(vm, cage, regs[ip[1]])) {
        int16_t rel = rd_i16(ip + 2);
        if (rel < 0 && __builtin_expect(--budget == 0u, 0)) {
            budget = ibex_slow_budget(vm);
            if (budget == 0u) return vm->status;
        }
        NEXT_AT(ip + rel);
    }
    NEXT_AT(ip + 4);
}
DEF_OP(jfalse) {
    if (!inline_truthy(vm, cage, regs[ip[1]])) {
        int16_t rel = rd_i16(ip + 2);
        if (rel < 0 && __builtin_expect(--budget == 0u, 0)) {
            budget = ibex_slow_budget(vm);
            if (budget == 0u) return vm->status;
        }
        NEXT_AT(ip + rel);
    }
    NEXT_AT(ip + 4);
}
DEF_OP(jless) {
    uint64_t a = regs[ip[1]], b = regs[ip[2]];
    uint32_t cond = __builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)
        ? (uint32_t)(u64_to_f64(a) < u64_to_f64(b))
        : ibex_slow_lt(vm, a, b);
    if (cond) {
        int16_t rel = rd_i16(ip + 3);
        if (rel < 0 && __builtin_expect(--budget == 0u, 0)) {
            budget = ibex_slow_budget(vm);
            if (budget == 0u) return vm->status;
        }
        NEXT_AT(ip + rel);
    }
    NEXT_AT(ip + 5);
}
DEF_OP(jle_n) {
    uint64_t a = regs[ip[1]], b = regs[ip[2]];
    uint32_t cond = __builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)
        ? (uint32_t)(u64_to_f64(a) <= u64_to_f64(b))
        : ibex_slow_le(vm, a, b);
    if (cond) {
        int16_t rel = rd_i16(ip + 3);
        if (rel < 0 && __builtin_expect(--budget == 0u, 0)) {
            budget = ibex_slow_budget(vm);
            if (budget == 0u) return vm->status;
        }
        NEXT_AT(ip + rel);
    }
    NEXT_AT(ip + 5);
}
DEF_OP(jstrict_eq) {
    uint64_t a = regs[ip[1]], b = regs[ip[2]];
    uint32_t eq;
    if ((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS)) eq = (uint32_t)(u64_to_f64(a) == u64_to_f64(b));
    else if (a == b) eq = 1u;
    else if (((a & PTAG_MASK) == PTAG_STRING) & ((b & PTAG_MASK) == PTAG_STRING)) eq = ibex_slow_strict_eq(vm, a, b);
    else eq = 0u;
    if (eq) {
        int16_t rel = rd_i16(ip + 3);
        if (rel < 0 && __builtin_expect(--budget == 0u, 0)) {
            budget = ibex_slow_budget(vm);
            if (budget == 0u) return vm->status;
        }
        NEXT_AT(ip + rel);
    }
    NEXT_AT(ip + 5);
}
DEF_OP(jstrict_neq) {
    uint64_t a = regs[ip[1]], b = regs[ip[2]];
    uint32_t eq;
    if ((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS)) eq = (uint32_t)(u64_to_f64(a) == u64_to_f64(b));
    else if (a == b) eq = 1u;
    else if (((a & PTAG_MASK) == PTAG_STRING) & ((b & PTAG_MASK) == PTAG_STRING)) eq = ibex_slow_strict_eq(vm, a, b);
    else eq = 0u;
    if (!eq) {
        int16_t rel = rd_i16(ip + 3);
        if (rel < 0 && __builtin_expect(--budget == 0u, 0)) {
            budget = ibex_slow_budget(vm);
            if (budget == 0u) return vm->status;
        }
        NEXT_AT(ip + rel);
    }
    NEXT_AT(ip + 5);
}
DEF_OP(inc_and_jless_n) {
    uint8_t ra = ip[1], rb = ip[2];
    uint64_t a = regs[ra], b = regs[rb];
    if (__builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)) {
        double da = u64_to_f64(a) + 1.0;
        regs[ra] = f64_to_u64(da);
        if (__builtin_expect(da < u64_to_f64(b), 1)) {
            int16_t rel = rd_i16(ip + 3);
            if (__builtin_expect(--budget == 0u, 0)) {
                budget = ibex_slow_budget(vm);
                if (budget == 0u) return vm->status;
            }
            NEXT_AT(ip + rel);
        }
        NEXT_AT(ip + 5);
    }
    double da = ibex_slow_to_number(vm, a) + 1.0;
    double db = ibex_slow_to_number(vm, b);
    regs[ra] = f64_to_u64(da);
    if (da < db) {
        int16_t rel = rd_i16(ip + 3);
        if (__builtin_expect(--budget == 0u, 0)) {
            budget = ibex_slow_budget(vm);
            if (budget == 0u) return vm->status;
        }
        NEXT_AT(ip + rel);
    }
    NEXT_AT(ip + 5);
}

DEF_OP(new_object) { BODY_NEW_OBJECT(); }
DEF_OP(new_object_buf) { BODY_NEW_OBJECT_BUF(); }
DEF_OP(get_by_id) { BODY_GET_BY_ID(); }
DEF_OP(put_by_id) { BODY_PUT_BY_ID(); }
DEF_OP(get_global_by_id) { BODY_GET_GLOBAL_BY_ID(); }
DEF_OP(put_global_by_id) { BODY_PUT_GLOBAL_BY_ID(); }
DEF_OP(get_by_val) { BODY_GET_BY_VAL(); }
DEF_OP(put_by_val) { BODY_PUT_BY_VAL(); }
DEF_OP(new_array) {
    vm->cur_ip = ip;
    uint64_t r = ibex_slow_new_array(vm, rd_u16(ip + 2));
    CHECK_SLOW_STATUS();
    regs[ip[1]] = r;
    NEXT_AT(ip + 4);
}
DEF_OP(new_array_buf) {
    vm->cur_ip = ip;
    uint64_t r = ibex_slow_new_array_buf(vm, rd_u16(ip + 2));
    CHECK_SLOW_STATUS();
    regs[ip[1]] = r;
    NEXT_AT(ip + 4);
}
DEF_OP(array_push) {
    vm->cur_ip = ip;
    int32_t err = ibex_slow_array_push(vm, regs[ip[1]], regs[ip[2]]);
    cage = vm->cage_base;
    if (err != 0) return vm->status;
    NEXT_AT(ip + 3);
}
DEF_OP(get_length) {
    uint64_t ov = regs[ip[2]];
    if ((ov & PTAG_MASK) == PTAG_OBJECT) {
        uint8_t *obj = cage + (uint32_t)ov;
        uint32_t meta; memcpy(&meta, obj, 4);
        uint32_t kind = meta & 0xffu;
        if (kind == CELL_ARRAY || kind == CELL_TYPED_ARRAY) {
            uint32_t len; memcpy(&len, obj + 4, 4);
            double d = (double)len; uint64_t u; memcpy(&u, &d, 8);
            regs[ip[1]] = u;
            NEXT_AT(ip + 3);
        }
    } else if ((ov & PTAG_MASK) == PTAG_STRING) {
        uint32_t len; memcpy(&len, cage + (uint32_t)ov + 4, 4);
        double d = (double)len; uint64_t u; memcpy(&u, &d, 8);
        regs[ip[1]] = u;
        NEXT_AT(ip + 3);
    }
    vm->cur_ip = ip;
    uint64_t r = ibex_slow_get_length(vm, ov);
    CHECK_SLOW_STATUS();
    regs[ip[1]] = r;
    NEXT_AT(ip + 3);
}
DEF_OP(put_own_slot) { BODY_PUT_OWN_SLOT(); }
DEF_OP(new_object_proto) {
    vm->cur_ip = ip;
    uint64_t r = ibex_slow_new_object_proto(vm, regs[ip[2]], ip[3]);
    CHECK_SLOW_STATUS();
    regs[ip[1]] = r;
    NEXT_AT(ip + 4);
}
DEF_OP(delete_by_id) {
    vm->cur_ip = ip;
    uint32_t r = ibex_slow_delete_by_id(vm, regs[ip[2]], rd_u16(ip + 3));
    CHECK_SLOW_STATUS();
    regs[ip[1]] = ETAG_BOOL | r;
    NEXT_AT(ip + 5);
}
DEF_OP(delete_by_val) {
    vm->cur_ip = ip;
    uint32_t r = ibex_slow_delete_by_val(vm, regs[ip[2]], regs[ip[3]]);
    CHECK_SLOW_STATUS();
    regs[ip[1]] = ETAG_BOOL | r;
    NEXT_AT(ip + 4);
}

DEF_OP(new_closure) { BODY_NEW_CLOSURE(); }
DEF_OP(set_closure_upval) {
    uint8_t cl_r = ip[1], idx = ip[2], val_r = ip[3];
    uint32_t sv = pack_sv(vm, &cage, regs[val_r]);
    if (__builtin_expect(vm->status != DISPATCH_OK, 0)) return vm->status;
    uint32_t cl_off = (uint32_t)regs[cl_r];
    memcpy(cage + cl_off + 24 + (size_t)idx * 4u, &sv, 4);
    check_write_barrier(vm, cl_off, sv);
    NEXT_AT(ip + 4);
}
DEF_OP(get_upval) {
    uint32_t cl_off = (uint32_t)vm->fp->closure;
    uint32_t sv; memcpy(&sv, cage + cl_off + 24 + (size_t)ip[2] * 4u, 4);
    regs[ip[1]] = unpack_sv(cage, sv);
    NEXT_AT(ip + 3);
}
DEF_OP(new_cell) {
    vm->cur_ip = ip;
    uint64_t r = ibex_slow_new_cell(vm, regs[ip[2]]);
    CHECK_SLOW_STATUS();
    regs[ip[1]] = r;
    NEXT_AT(ip + 3);
}
DEF_OP(load_cell) {
    uint32_t cell_off = (uint32_t)regs[ip[2]];
    uint32_t sv; memcpy(&sv, cage + cell_off + 8, 4);
    regs[ip[1]] = unpack_sv(cage, sv);
    NEXT_AT(ip + 3);
}
DEF_OP(store_cell) {
    uint8_t cell_r = ip[1], val_r = ip[2];
    uint32_t sv = pack_sv(vm, &cage, regs[val_r]);
    if (__builtin_expect(vm->status != DISPATCH_OK, 0)) return vm->status;
    uint32_t cell_off = (uint32_t)regs[cell_r];
    memcpy(cage + cell_off + 8, &sv, 4);
    check_write_barrier(vm, cell_off, sv);
    NEXT_AT(ip + 3);
}
DEF_OP(call) { BODY_CALL(); }
DEF_OP(construct) {
    uint8_t dst = ip[1], base = ip[2], argc = ip[3];
    vm->cur_ip = ip;
    uint64_t r = ibex_slow_construct(vm, regs[base], &regs[base + 2], argc);
    CHECK_SLOW_STATUS();
    regs[dst] = r;
    NEXT_AT(ip + 4);
}
DEF_OP(call_builtin) {
    uint8_t dst = ip[1], base = ip[4], argc = ip[5];
    vm->cur_ip = ip;
    uint64_t r = ibex_slow_call_builtin(vm, rd_u16(ip + 2), &regs[base], argc);
    CHECK_SLOW_STATUS();
    regs[dst] = r;
    NEXT_AT(ip + 6);
}

DEF_OP(throw_op) { HANDLE_THROW(regs[ip[1]]); }
DEF_OP(instanceof_op) {
    vm->cur_ip = ip;
    uint32_t r = ibex_slow_instanceof(vm, regs[ip[2]], regs[ip[3]]);
    CHECK_SLOW_STATUS();
    regs[ip[1]] = ETAG_BOOL | r;
    NEXT_AT(ip + 4);
}
DEF_OP(in_op) {
    vm->cur_ip = ip;
    uint32_t r = ibex_slow_in(vm, regs[ip[2]], regs[ip[3]]);
    CHECK_SLOW_STATUS();
    regs[ip[1]] = ETAG_BOOL | r;
    NEXT_AT(ip + 4);
}

static const OpHandler g_dispatch[256] = {
    [0 ... 255] = op_invalid,
    [0x00] = op_ret,
    [0x01] = op_ret_undef,
    [0x02] = op_mov,
    [0x03] = op_load_undef,
    [0x04] = op_load_null,
    [0x05] = op_load_true,
    [0x06] = op_load_false,
    [0x07] = op_load_zero,
    [0x08] = op_load_i8,
    [0x09] = op_load_i32,
    [0x0A] = op_load_const_f64,
    [0x0B] = op_load_str,
    [0x0C] = op_load_global,
    [0x0D] = op_load_this,
    [0x10] = op_add,
    [0x11] = op_add_n,
    [0x12] = op_sub,
    [0x13] = op_sub,
    [0x14] = op_mul,
    [0x15] = op_mul,
    [0x16] = op_div,
    [0x17] = op_div,
    [0x18] = op_mod,
    [0x19] = op_neg,
    [0x1A] = op_bit_and,
    [0x1B] = op_bit_or,
    [0x1C] = op_bit_xor,
    [0x1D] = op_bit_not,
    [0x1E] = op_shl,
    [0x1F] = op_shr,
    [0x20] = op_ushr,
    [0x21] = op_not_op,
    [0x22] = op_typeof_op,
    [0x23] = op_add_i8_n,
    [0x24] = op_bit_and_i8_n,
    [0x28] = op_eq,
    [0x29] = op_neq,
    [0x2A] = op_strict_eq,
    [0x2B] = op_strict_neq,
    [0x2C] = op_lt,
    [0x2D] = op_le,
    [0x2E] = op_gt,
    [0x2F] = op_ge,
    [0x30] = op_jmp,
    [0x31] = op_jmp32,
    [0x32] = op_jtrue,
    [0x33] = op_jfalse,
    [0x34] = op_jless,
    [0x35] = op_jless,
    [0x36] = op_jle_n,
    [0x37] = op_jstrict_eq,
    [0x38] = op_jstrict_neq,
    [0x39] = op_inc_and_jless_n,
    [0x40] = op_new_object,
    [0x41] = op_new_object_buf,
    [0x42] = op_get_by_id,
    [0x43] = op_put_by_id,
    [0x44] = op_get_global_by_id,
    [0x45] = op_put_global_by_id,
    [0x46] = op_get_by_val,
    [0x47] = op_put_by_val,
    [0x48] = op_new_array,
    [0x49] = op_new_array_buf,
    [0x4A] = op_array_push,
    [0x4B] = op_get_length,
    [0x4C] = op_put_own_slot,
    [0x4D] = op_new_object_proto,
    [0x4E] = op_delete_by_id,
    [0x4F] = op_delete_by_val,
    [0x50] = op_new_closure,
    [0x51] = op_set_closure_upval,
    [0x52] = op_get_upval,
    [0x53] = op_new_cell,
    [0x54] = op_load_cell,
    [0x55] = op_store_cell,
    [0x56] = op_call,
    [0x57] = op_construct,
    [0x58] = op_call_builtin,
    [0x60] = op_throw_op,
    [0x61] = op_instanceof_op,
    [0x62] = op_in_op,
};

int32_t ibex_dispatch_enter(VmState *vm, const uint8_t *ip, uint64_t *regs, uint8_t *cage, Pic4 *ics, uint32_t budget) {
    return g_dispatch[*ip](vm, ip, regs, cage, ics, budget);
}

#else

/* Portable switch fallback when building without Clang musttail */
#define NEXT_AT(next_ip) do { ip = (next_ip); continue; } while (0)
#define HANDLE_THROW(exc_val) \
    do { \
        vm->cur_ip = ip; \
        const uint8_t *_hip = ibex_slow_throw(vm, (exc_val)); \
        if (!_hip) return vm->status; \
        regs = vm->fp->regs; \
        ics = vm->funcs[vm->fp->fn_id].ics; \
        cage = vm->cage_base; \
        ip = _hip; \
        continue; \
    } while (0)
#define CHECK_SLOW_STATUS() \
    do { \
        cage = vm->cage_base; \
        if (vm->status != DISPATCH_OK) { \
            if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception); \
            return vm->status; \
        } \
    } while (0)

int32_t ibex_dispatch_enter(VmState *vm, const uint8_t *ip, uint64_t *regs, uint8_t *cage, Pic4 *ics, uint32_t budget) {
    for (;;) {
        switch (*ip) {
        case 0x00: BODY_RET();
        case 0x01: BODY_RET_UNDEF();
        case 0x02: regs[ip[1]] = regs[ip[2]]; NEXT_AT(ip + 3);
        case 0x03: regs[ip[1]] = ETAG_UNDEFINED; NEXT_AT(ip + 2);
        case 0x04: regs[ip[1]] = ETAG_NULL; NEXT_AT(ip + 2);
        case 0x05: regs[ip[1]] = ETAG_TRUE; NEXT_AT(ip + 2);
        case 0x06: regs[ip[1]] = ETAG_FALSE; NEXT_AT(ip + 2);
        case 0x07: regs[ip[1]] = 0; NEXT_AT(ip + 2);
        case 0x08: { double d = (double)(int8_t)ip[2]; uint64_t u; memcpy(&u, &d, 8); regs[ip[1]] = u; NEXT_AT(ip + 3); }
        case 0x09: { double d = (double)rd_i32(ip + 2); uint64_t u; memcpy(&u, &d, 8); regs[ip[1]] = u; NEXT_AT(ip + 6); }
        case 0x0A: regs[ip[1]] = f64_to_u64(vm->consts[rd_u16(ip + 2)]); NEXT_AT(ip + 4);
        case 0x0B: { vm->cur_ip = ip; uint64_t r = ibex_slow_load_str(vm, rd_u32(ip + 2)); CHECK_SLOW_STATUS(); regs[ip[1]] = r; NEXT_AT(ip + 6); }
        case 0x0C: regs[ip[1]] = PTAG_OBJECT | (uint64_t)vm->global_obj; NEXT_AT(ip + 2);
        case 0x0D: regs[ip[1]] = vm->fp->this_val; NEXT_AT(ip + 2);
        case 0x10: {
            uint64_t a = regs[ip[2]], b = regs[ip[3]];
            if ((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS)) { regs[ip[1]] = f64_to_u64(u64_to_f64(a) + u64_to_f64(b)); NEXT_AT(ip + 4); }
            vm->cur_ip = ip; uint64_t r = ibex_slow_add(vm, a, b); CHECK_SLOW_STATUS(); regs[ip[1]] = r; NEXT_AT(ip + 4);
        }
        case 0x11: {
            uint64_t a = regs[ip[2]], b = regs[ip[3]];
            double da = (a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a);
            double db = (b < FIRST_TAG_BITS) ? u64_to_f64(b) : ibex_slow_to_number(vm, b);
            regs[ip[1]] = f64_to_u64(da + db); NEXT_AT(ip + 4);
        }
        case 0x12: case 0x13: {
            uint64_t a = regs[ip[2]], b = regs[ip[3]];
            double da = (a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a);
            double db = (b < FIRST_TAG_BITS) ? u64_to_f64(b) : ibex_slow_to_number(vm, b);
            regs[ip[1]] = f64_to_u64(da - db); NEXT_AT(ip + 4);
        }
        case 0x14: case 0x15: {
            uint64_t a = regs[ip[2]], b = regs[ip[3]];
            double da = (a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a);
            double db = (b < FIRST_TAG_BITS) ? u64_to_f64(b) : ibex_slow_to_number(vm, b);
            regs[ip[1]] = f64_to_u64(da * db); NEXT_AT(ip + 4);
        }
        case 0x16: case 0x17: {
            uint64_t a = regs[ip[2]], b = regs[ip[3]];
            double da = (a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a);
            double db = (b < FIRST_TAG_BITS) ? u64_to_f64(b) : ibex_slow_to_number(vm, b);
            regs[ip[1]] = f64_to_u64(da / db); NEXT_AT(ip + 4);
        }
        case 0x18: {
            uint64_t a = regs[ip[2]], b = regs[ip[3]];
            double da = (a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a);
            double db = (b < FIRST_TAG_BITS) ? u64_to_f64(b) : ibex_slow_to_number(vm, b);
            regs[ip[1]] = f64_to_u64(fmod(da, db)); NEXT_AT(ip + 4);
        }
        case 0x19: {
            uint64_t a = regs[ip[2]];
            double da = (a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a);
            regs[ip[1]] = f64_to_u64(-da); NEXT_AT(ip + 3);
        }
        case 0x23: {
            uint64_t a = regs[ip[2]];
            double da = (a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a);
            regs[ip[1]] = f64_to_u64(da + (double)(int8_t)ip[3]); NEXT_AT(ip + 4);
        }
        case 0x24: {
            uint64_t a = regs[ip[2]];
            int32_t ia = (a < FIRST_TAG_BITS) ? (int32_t)u64_to_f64(a) : js_to_i32(ibex_slow_to_number(vm, a));
            regs[ip[1]] = f64_to_u64((double)(ia & (int32_t)(int8_t)ip[3])); NEXT_AT(ip + 4);
        }
        case 0x39: {
            uint8_t ra = ip[1], rb = ip[2];
            double da = ((regs[ra] < FIRST_TAG_BITS) ? u64_to_f64(regs[ra]) : ibex_slow_to_number(vm, regs[ra])) + 1.0;
            double db = (regs[rb] < FIRST_TAG_BITS) ? u64_to_f64(regs[rb]) : ibex_slow_to_number(vm, regs[rb]);
            regs[ra] = f64_to_u64(da);
            if (da < db) NEXT_AT(ip + rd_i16(ip + 3));
            NEXT_AT(ip + 5);
        }
        case 0x40: BODY_NEW_OBJECT();
        case 0x41: BODY_NEW_OBJECT_BUF();
        case 0x42: BODY_GET_BY_ID();
        case 0x43: BODY_PUT_BY_ID();
        case 0x44: BODY_GET_GLOBAL_BY_ID();
        case 0x45: BODY_PUT_GLOBAL_BY_ID();
        case 0x46: BODY_GET_BY_VAL();
        case 0x47: BODY_PUT_BY_VAL();
        case 0x4C: BODY_PUT_OWN_SLOT();
        case 0x50: BODY_NEW_CLOSURE();
        case 0x56: BODY_CALL();
        case 0x60: HANDLE_THROW(regs[ip[1]]);
        default: vm->status = DISPATCH_VERIFY_ERR; return DISPATCH_VERIFY_ERR;
        }
    }
}
#endif
