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
#define CELL_PROMISE        15u
#define CELL_MAP            16u
#define CELL_SET            17u
#define CELL_WEAKMAP        18u
#define CELL_REGEXP         20u
#define CELL_PROXY          21u
#define CELL_STRING_SLICE   23u
#define FLAG_FROZEN         (1u << 9)
#define FLAG_OBJ_NON_CONFIG (1u << 11)
#define FLAG_EXTERNAL       (1u << 11)
#define FLAG_HOST_ARENA     (1u << 12)
#define FLAG_DATAVIEW       (1u << 12)
#define FLAG_NON_EXTENSIBLE (1u << 13)
#define FLAG_ARRAY_HAS_INDEX_PROPS (1u << 13)
#define FLAG_AB_RESIZABLE   (1u << 13)
#define FLAG_AB_SHARED      (1u << 15)
#define FLAG_TA_CUSTOM_PROTO (1u << 13)
#define FLAG_TA_AUTO_LEN    (1u << 15)
#define FLAG_TWO_BYTE       (1u << 10)
#define FLAG_IMMUTABLE_PROTO (1u << 10)
#define FLAG_COW            (1u << 13)
#define FLAG_REMEMBERED     (1u << 14)

/* PIC kinds (exact lockstep with crates/ibex-vm/src/abi.rs) */
#define PIC_EMPTY           0u
#define PIC_OWN_INLINE      1u
#define PIC_OWN_OVERFLOW    2u
#define PIC_PROTO_INLINE    3u
#define PIC_ABSENT          4u
#define PIC_ADD_INLINE      5u
#define PIC_PROTO_OVERFLOW  6u
#define PIC_REGEXP_LAST_INDEX 7u
#define PIC_COLL_SIZE       8u
#define PIC_DATAVIEW_BYTE_LEN 9u
#define PIC_OWN_GETTER      10u
#define PIC_PROTO_GETTER    11u
#define PIC_TA_BYTE_LEN     12u
#define PIC_TA_BYTE_OFFSET  13u
#define PIC_TA_BUFFER       14u
#define PIC_AB_BYTE_LEN     15u
#define PIC_ARRAY_LEN_PUT   16u
#define PIC_ADD_OVERFLOW    17u
#define PIC_OWN_SETTER      18u
#define PIC_PROTO_SETTER    19u
#define CALL_FRAME_SUPER_FLAG 0x40000000u
#define SYNTH_SHAPE_STRING  0xffffff01u
#define SYNTH_SHAPE_ARRAY   0xffffff02u
#define SYNTH_SHAPE_MAP     0xffffff03u
#define SYNTH_SHAPE_SET     0xffffff04u
#define SYNTH_SHAPE_REGEXP  0xffffff05u
#define SYNTH_SHAPE_FUNCTION 0xffffff06u
#define SYNTH_SHAPE_PROMISE 0xffffff07u
#define SYNTH_SHAPE_TYPED_ARRAY 0xffffff08u
#define SYNTH_SHAPE_ARRAY_BUFFER 0xffffff09u
#define SYNTH_SHAPE_WEAKMAP 0xffffff0au
#define SYNTH_SHAPE_NUMBER  0xffffff0bu
#define SYNTH_SHAPE_BOOLEAN 0xffffff0cu
#define SYNTH_SHAPE_SYMBOL  0xffffff0du

/* Dispatch statuses */
#define DISPATCH_OK         0
#define DISPATCH_THROW      1
#define DISPATCH_OOM        2
#define DISPATCH_BUDGET     3
#define DISPATCH_VERIFY_ERR 4

/* AOT ABI constants (exact lockstep with crates/ibex-vm/src/abi.rs) */
#define IBEX_AOT_ABI_VERSION 3u
#define FUNC_FLAG_CLASS_CTOR 1u
#define FUNC_FLAG_NEEDS_ARGC 2u
#define FUNC_FLAG_DERIVED_CTOR (1u << 7)
#define FUNC_FLAG_NON_CONSTRUCTOR_MASK ((1u << 2) | (1u << 3) | (1u << 5))
#define IBEX_AOT_MAX_DEPTH   256u

/* External Pointer Table constants & entry (exact lockstep with crates/ibex-heap/src/ept.rs) */
#define EPT_KIND_EMPTY      0u
#define EPT_KIND_STRING     1u
#define EPT_KIND_BUFFER     2u
#define EPT_KIND_BIGINT     3u
#define EPT_KIND_BUFFER_RO  4u
#define EPT_KIND_BUFFER_SHARED 5u
#define EPT_ARENA_BIT       0x80000000u
#define EPT_INDEX_MASK      0x007fffffu
#define EPT_GEN_SHIFT       23u
#define EPT_GEN_MASK        0xffu

typedef struct {
    uint8_t *ptr;
    uint32_t byte_len;
    uint32_t tag_flags;
} EptEntry;
#if UINTPTR_MAX > 0xffffffffu
_Static_assert(sizeof(EptEntry) == 16u, "EptEntry must be 16 bytes on 64-bit");
#endif

typedef struct VmState VmState;
typedef struct CallFrame CallFrame;
typedef int32_t (*IbexAotFn)(VmState *vm, CallFrame *fp, uint64_t *out_ret);

typedef struct { uint32_t shape_id, aux_u32, slot, kind_epoch; } PicEntry;
typedef struct __attribute__((aligned(64))) { PicEntry entries[4]; } Pic4;
typedef struct { uint32_t shape_id, key_str, slot_kind, new_shape_id; } ByValEntry;
typedef struct { uint32_t shape_id, mod_key, aux_u32, slot, kind_epoch, pad; } MegaGetEntry;
typedef struct { uint64_t mask_lo, mask_hi; uint32_t kind, aux; const uint8_t *lit_ptr; } RegExpFastEntry;
typedef struct { uint32_t pat_str, flags_str, src_str, compiled_id, flags, pad; } RegExpCtorEntry;

typedef struct { uint32_t shape_id; uint32_t count; uint32_t keys[16]; } ForInCacheEntry;
typedef struct { uint32_t dst_shape, src_shape, out_shape, epoch_count; uint8_t dst_slots[8]; } ObjectAssignEntry;
typedef struct { uint32_t src_shape, out_shape, excl[3]; uint16_t out_icap; uint8_t excl_cnt, copy_cnt, src_slots[8]; } ObjectRestEntry;
typedef struct { uint32_t props_shape, old_iter_shape, proto_slot, target_proto, new_iter_shape, proto_epoch; } GenProtoEntry;

#define CAP_FAST_NONE      0u
#define CAP_FAST_F64_1     1u
#define CAP_FAST_F64_2     2u
#define CAP_FAST_F64_3     3u
#define CAP_FAST_F64_4     4u
#define CAP_FAST_F64_VAL_1 5u
#define CAP_FAST_F64_VAL_2 6u
#define CAP_FAST_F64_VAL_3 7u
#define CAP_FAST_F64_VAL_4 8u
#define CAP_FAST_STR_VAL_1 9u
#define CAP_FAST_STR_F64_VAL 10u
#define CAP_FAST_STR_F64_2_VAL 11u
#define CAP_FAST_STR_RET_1 12u
#define CAP_FAST_FLAG_DESC (1u << 16)
#define CAP_FAST_FLAG_RET_STR (1u << 12)
#define CAP_ARG_F64        0u
#define CAP_ARG_STR        1u
#define CAP_ARG_BYTES      2u
#define CAP_FAST_MAX_STR_BYTES 65536u

typedef struct {
    const void *fn_ptr;
    void *ctx;
    uint32_t kind_arity;
    uint32_t gen_tag;
} CapFastEntry;

typedef struct {
    union {
        double f;
        const uint8_t *ptr;
    } u;
    uint32_t len;
    uint32_t flags;
} CapFastArg;

typedef struct {
    const uint8_t *code;
    Pic4 *ics;
    const double *consts;
    IbexAotFn aot_fn;
    uint16_t num_regs;
    uint16_t num_params;
    uint16_t num_upvalues;
    uint16_t num_ics;
    uint16_t flags;
    uint16_t pad0;
    uint32_t pad1;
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

struct CallFrame {
    const uint8_t *saved_ip;
    uint64_t *saved_regs;
    Pic4 *saved_ics;
    uint64_t *regs;
    uint64_t closure;
    uint64_t this_val;
    uint32_t fn_id;
    uint16_t num_regs;
    uint8_t dst_reg;
    uint8_t call_len;
    uint32_t argc;
    uint32_t mod_id;
};

typedef struct {
    uint32_t brand_shape;
    uint32_t target_shape;
    uint32_t slot;
    uint32_t pad;
} PrivBrandEntry;

typedef struct { uint64_t target, this_arg, arg0, arg1; uint32_t tag, pad; } BoundFnFast;
typedef struct { uint64_t callback, arg; } CMicrotaskJob;
typedef struct { uint32_t rhs_props_shape, proto_epoch; uint16_t proto_slot, flags; uint32_t pad; } InstanceOfEntry;

struct VmState {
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
    uint32_t aot_depth;
    uint32_t cur_module_id;
    const uint32_t *ascii_chars;
    uint32_t map_proto;
    uint32_t set_proto;
    uint32_t regexp_proto;
    uint32_t dataview_shape_id;
    MegaGetEntry *mega_get;
    uint32_t ctor_proto_shapes[4];
    uint32_t ctor_proto_slots[4];
    const RegExpFastEntry *regexp_fast;
    uint32_t num_regexp_fast;
    uint32_t fast_array_valid_epoch;
    uint32_t to_string_tag_clean_epoch;
    uint32_t iter_obj_shape;
    uint32_t obj_to_str[8];
    uint32_t iter_result_shape;
    uint32_t promise_proto;
    PrivBrandEntry *priv_brand_cache;
    uint32_t iter_protos[3];
    uint32_t array_buffer_proto;
    uint32_t weakmap_proto;
    uint32_t empty_str;
    uint32_t null_proto_shape_id;
    uint32_t array_push_clean_epoch;
    uint32_t obj_len_shapes[4];
    uint32_t obj_len_slots[4];
    const EptEntry *ept_entries;
    const EptEntry *arena_ept_entries;
    uint32_t ept_len;
    uint32_t arena_ept_len;
    const CapFastEntry *cap_fast_entries;
    uint32_t num_cap_fast;
    uint32_t cage_size;
    MegaGetEntry *mega_put;
    RegExpCtorEntry *regexp_ctor_cache;
    uint32_t regexp_replace_valid_epoch;
    uint32_t promise_clean_epoch;
    uint32_t proxy_get_shapes[4];
    uint32_t proxy_get_slots[4];
    ForInCacheEntry *for_in_cache;
    uint32_t for_in_clean_epoch;
    uint32_t args_cache_epoch;
    uint32_t args_iter_sv;
    uint32_t args_callee_sv;
    uint32_t args_shapes[9];
    uint32_t set_proto_shape;
    uint8_t *str_append_base;
    uint32_t str_append_ext_id, str_append_ept_handle, str_append_used, str_append_cap;
    ObjectAssignEntry *assign_cache;
    uint32_t array_ctor, array_ctor_slot;
    const BoundFnFast *bound_fn_fast; uint32_t num_bound_fn_fast, set_add_slot;
    uint32_t join_active, nursery_epoch_refs; CMicrotaskJob *c_microtasks; uint32_t c_microtasks_len, c_microtasks_cap, proxy_set_shapes[4], proxy_set_slots[4]; ObjectRestEntry *rest_cache; GenProtoEntry *gen_proto_cache; const InstanceOfEntry *instanceof_cache;
};

#if defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__)
_Static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "ibex3 fast paths assume little-endian");
#endif
_Static_assert(sizeof(PicEntry) == 16, "PicEntry size mismatch");
_Static_assert(sizeof(Pic4) == 64, "Pic4 size mismatch");
_Static_assert(sizeof(ByValEntry) == 16, "ByValEntry size mismatch");
_Static_assert(sizeof(MegaGetEntry) == 24, "MegaGetEntry size mismatch");
_Static_assert(sizeof(RegExpCtorEntry) == 24, "RegExpCtorEntry size mismatch");
_Static_assert(sizeof(ForInCacheEntry) == 72, "ForInCacheEntry size mismatch");
_Static_assert(sizeof(ObjectAssignEntry) == 24, "ObjectAssignEntry size mismatch");
_Static_assert(sizeof(ObjectRestEntry) == 32, "ObjectRestEntry size mismatch");
_Static_assert(sizeof(GenProtoEntry) == 24, "GenProtoEntry size mismatch");
_Static_assert(sizeof(InstanceOfEntry) == 16, "InstanceOfEntry size mismatch");
_Static_assert(sizeof(PrivBrandEntry) == 16, "PrivBrandEntry size mismatch");
_Static_assert(sizeof(BoundFnFast) == 40, "BoundFnFast size mismatch");
_Static_assert(sizeof(CMicrotaskJob) == 16, "CMicrotaskJob size mismatch");
#if UINTPTR_MAX == UINT64_MAX
_Static_assert(sizeof(RegExpFastEntry) == 32, "RegExpFastEntry size mismatch");
_Static_assert(sizeof(CapFastEntry) == 24, "CapFastEntry size mismatch");
_Static_assert(sizeof(CapFastArg) == 16, "CapFastArg size mismatch");
_Static_assert(sizeof(FuncExecMeta) == 48, "FuncExecMeta size mismatch");
_Static_assert(offsetof(FuncExecMeta, aot_fn) == 24, "FuncExecMeta aot_fn offset mismatch");
_Static_assert(sizeof(ObjTmplEntry) == 24, "ObjTmplEntry size mismatch");
_Static_assert(sizeof(ArrTmplEntry) == 24, "ArrTmplEntry size mismatch");
_Static_assert(sizeof(CallFrame) == 64, "CallFrame size mismatch");
_Static_assert(offsetof(VmState, aot_depth) == 292, "VmState aot_depth offset mismatch");
_Static_assert(offsetof(VmState, cur_module_id) == 296, "VmState cur_module_id offset mismatch");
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
extern void ibex_slow_throw_error(VmState *vm, uint32_t kind, uint32_t str_id) IBEX_COLD;
extern void ibex_slow_require_object(VmState *vm) IBEX_COLD;
extern uint64_t ibex_slow_iter_open(VmState *vm, uint64_t src);
extern uint32_t ibex_slow_iter_next(VmState *vm, uint64_t iter, uint64_t next, uint64_t *out);
extern void ibex_slow_iter_close(VmState *vm, uint64_t iter, uint32_t flags);
extern void ibex_slow_define_own(VmState *vm, uint64_t obj, uint64_t key, uint64_t val, uint32_t flags);
extern int ibex_try_iter_next_raw(VmState *vm, uint8_t *cage, uint64_t iter_v, uint64_t next_v, uint64_t *out_val);
extern uint64_t ibex_slow_add(VmState *vm, uint64_t a, uint64_t b) IBEX_COLD;
extern uint64_t ibex_slow_num_binop(VmState *vm, uint32_t op, uint64_t a, uint64_t b) IBEX_COLD;
extern uint64_t ibex_slow_num_unop(VmState *vm, uint32_t op, uint64_t a) IBEX_COLD;
extern double ibex_slow_to_number(VmState *vm, uint64_t v) IBEX_COLD;
extern uint32_t ibex_slow_to_bool(VmState *vm, uint64_t v) IBEX_COLD;
extern uint32_t ibex_slow_strict_eq(VmState *vm, uint64_t a, uint64_t b) IBEX_COLD;
extern uint32_t ibex_slow_abstract_eq(VmState *vm, uint64_t a, uint64_t b) IBEX_COLD;
extern uint32_t ibex_slow_lt(VmState *vm, uint64_t a, uint64_t b) IBEX_COLD;
extern uint32_t ibex_slow_le(VmState *vm, uint64_t a, uint64_t b) IBEX_COLD;
extern uint32_t ibex_slow_gt(VmState *vm, uint64_t a, uint64_t b) IBEX_COLD;
extern uint32_t ibex_slow_ge(VmState *vm, uint64_t a, uint64_t b) IBEX_COLD;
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
extern uint64_t ibex_slow_get_global_by_id(VmState *vm, uint64_t obj, uint32_t mod_str_id, Pic4 *pic) IBEX_COLD;
extern uint64_t ibex_slow_get_prop_for_call(VmState *vm, uint64_t *obj_io, uint32_t mod_str_id, Pic4 *pic) IBEX_COLD;
extern int32_t ibex_slow_put_by_id(VmState *vm, uint64_t obj, uint64_t val, uint32_t mod_str_id, Pic4 *pic) IBEX_COLD;
extern int32_t ibex_slow_put_own_slot(VmState *vm, uint64_t obj, uint32_t slot, uint64_t val) IBEX_COLD;
extern uint64_t ibex_slow_get_by_val(VmState *vm, uint64_t obj, uint64_t key) IBEX_COLD;
extern int32_t ibex_slow_put_by_val(VmState *vm, uint64_t obj, uint64_t key, uint64_t val) IBEX_COLD;
extern uint32_t ibex_slow_delete_by_id(VmState *vm, uint64_t obj, uint32_t mod_str_id) IBEX_COLD;
extern uint32_t ibex_slow_delete_by_val(VmState *vm, uint64_t obj, uint64_t key) IBEX_COLD;
extern uint64_t ibex_slow_new_closure(VmState *vm, uint32_t fn_id, uint32_t num_upvals) IBEX_COLD;
extern uint64_t ibex_slow_new_closure1(VmState *vm, uint32_t fn_id, uint64_t uv0) IBEX_COLD;
extern uint64_t ibex_slow_new_rest_array(VmState *vm, uint32_t start) IBEX_COLD;
extern uint64_t ibex_slow_new_cell(VmState *vm, uint64_t init_val) IBEX_COLD;
extern int32_t ibex_slow_store_cell(VmState *vm, uint64_t cell, uint64_t val) IBEX_COLD;
extern uint32_t ibex_slow_box_double(VmState *vm, double val) IBEX_COLD;
extern const uint8_t *ibex_slow_verify_fn(VmState *vm, uint32_t fn_id) IBEX_COLD;
extern uint64_t ibex_slow_call_native(VmState *vm, uint64_t callee, uint64_t this_val, const uint64_t *args, uint32_t argc) IBEX_COLD;
extern uint64_t ibex_aot_call_native_or_hof(VmState *vm, uint64_t callee, uint64_t this_val, const uint64_t *args, uint32_t argc) IBEX_COLD;
extern int ibex_try_call_native_fast(VmState *vm, uint8_t *cage, uint32_t bid, uint64_t this_val, const uint64_t *args, uint32_t argc, uint64_t *out_res);
extern int ibex_try_call_w16_fast(VmState *vm, uint8_t *cage, uint32_t bid, uint64_t this_val, const uint64_t *args, uint32_t argc, uint64_t *out_res);
extern int ibex_try_put_add_overflow(VmState *vm, uint8_t *cage, uint32_t obj_off, uint8_t *obj, uint32_t icap, uint32_t rsl, uint32_t new_sh, uint64_t vv);
extern int ibex_try_array_push_grow_1(VmState *vm, uint8_t *cage, uint32_t arr_off, uint8_t *ar, uint32_t meta, uint32_t len, uint32_t st_off, uint64_t vv);
extern int ibex_try_new_coll_fast(VmState *vm, uint8_t *cage, uint32_t bid, uint64_t *out_res) IBEX_COLD;
extern int ibex_try_add_str_i32_fast(VmState *vm, uint8_t *cage, uint64_t a, uint64_t b, uint64_t *out_res) IBEX_COLD;
extern int ibex_try_private_brand_get(const VmState *vm, const uint8_t *cage, uint64_t brand_v, uint64_t target_v, uint64_t *out_val);
extern uint64_t ibex_slow_construct(VmState *vm, uint64_t callee, const uint64_t *args, uint32_t argc) IBEX_COLD;
extern uint64_t ibex_slow_call_builtin(VmState *vm, uint32_t builtin_id, const uint64_t *args, uint32_t argc) IBEX_COLD;
extern const uint8_t *ibex_slow_throw(VmState *vm, uint64_t exc) IBEX_COLD;
extern uint32_t ibex_slow_find_handler_in_frame(VmState *vm, uint32_t fn_id, uint32_t bc_pc, uint32_t *out_exc_reg) IBEX_COLD;
extern int32_t ibex_slow_stack_overflow(VmState *vm) IBEX_COLD;
extern int32_t ibex_aot_dispatch_interpreted(VmState *vm, CallFrame *nxt, uint32_t fn_id, uint64_t *out_ret) IBEX_COLD;
extern int32_t ibex_aot_main(
    const uint8_t *ibc_ptr,
    size_t ibc_len,
    uint64_t expected_hash,
    uint32_t abi_version,
    const IbexAotFn *fns_ptr,
    size_t num_fns
);

IBEX_ALWAYS_INLINE uint16_t rd_u16(const uint8_t *p) { uint16_t v; memcpy(&v, p, 2); return v; }
IBEX_ALWAYS_INLINE int16_t rd_i16(const uint8_t *p) { int16_t v; memcpy(&v, p, 2); return v; }
IBEX_ALWAYS_INLINE uint32_t rd_u32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
IBEX_ALWAYS_INLINE int32_t rd_i32(const uint8_t *p) { int32_t v; memcpy(&v, p, 4); return v; }
IBEX_ALWAYS_INLINE double u64_to_f64(uint64_t u) { double d; memcpy(&d, &u, 8); return d; }

/* Constant-size inline SmallValue slot copy for object literal templates (avoids runtime-length libc memcpy). */
IBEX_ALWAYS_INLINE void copy_slots_fast(uint8_t *dst, const uint32_t *src, uint16_t n) {
    switch (n) {
    case 0: break;
    case 1: memcpy(dst, src, 4); break;
    case 2: memcpy(dst, src, 8); break;
    case 3: memcpy(dst, src, 12); break;
    case 4: memcpy(dst, src, 16); break;
    case 5: memcpy(dst, src, 20); break;
    case 6: memcpy(dst, src, 24); break;
    case 7: memcpy(dst, src, 28); break;
    case 8: memcpy(dst, src, 32); break;
    default: memcpy(dst, src, (size_t)n * 4u); break;
    }
}

IBEX_ALWAYS_INLINE uint64_t f64_to_u64(double d) {
    if (__builtin_expect(d != d, 0)) return CANONICAL_NAN_BITS;
    uint64_t u;
    memcpy(&u, &d, 8);
    return u;
}

/* Compile-time ARMv8.3-A FEAT_JSCVT (FJCVTZS) availability.
 * Guaranteed on Apple Silicon macOS (M1+ ARMv8.5-A) and whenever the target
 * enables ARMv8.3-A / +jscvt (e.g. -mcpu=apple-a12+ on iOS, -march=armv8.3-a+
 * on Linux/Android). Generic aarch64-linux-android and ARMv8.0 iOS stay on the
 * fast branchless-range int64 path so ARMv8.0/8.2 devices (e.g. Pixel 5, Note 9)
 * never emit an illegal FJCVTZS instruction. */
#if defined(__aarch64__) && ( \
    defined(__ARM_FEATURE_JSCVT) || \
    defined(__ARM_ARCH_8_3__) || \
    (defined(__APPLE__) && defined(__ENVIRONMENT_MAC_OS_X_VERSION_MIN_REQUIRED__)))
#  define IBEX_HAVE_JSCVT 1
#else
#  define IBEX_HAVE_JSCVT 0
#endif

#if IBEX_HAVE_JSCVT
IBEX_ALWAYS_INLINE int32_t ibex_fjcvtzs(double d) {
#if defined(__has_builtin)
#  if __has_builtin(__builtin_arm_jcvt)
    return __builtin_arm_jcvt(d);
#  else
    int32_t res;
    __asm__("fjcvtzs %w0, %d1" : "=r"(res) : "w"(d) : "cc");
    return res;
#  endif
#else
    int32_t res;
    __asm__("fjcvtzs %w0, %d1" : "=r"(res) : "w"(d) : "cc");
    return res;
#endif
}
#else
#if defined(__clang__) || defined(__GNUC__)
__attribute__((noinline, cold))
#endif
static int32_t js_to_i32_slow(double d) {
    if (!isfinite(d) || d == 0.0) return 0;
    /* For |d| >= 2^84, the IEEE-754 mantissa LSB is >= 2^32, so trunc(d) mod 2^32 == 0. */
    if (fabs(d) >= 19342813113834066795298816.0) return 0;
    double t = trunc(d);
    double m = fmod(t, 4294967296.0);
    if (m < 0.0) m += 4294967296.0;
    return (int32_t)(uint32_t)m;
}
#endif

IBEX_ALWAYS_INLINE int32_t js_to_i32(double d) {
#if IBEX_HAVE_JSCVT
    return ibex_fjcvtzs(d);
#else
    /* Exact ECMAScript ToInt32 for every finite double with |d| < 2^63:
     * fabs(NaN) < 2^63 is false; largest f64 < 2^63 is 2^63 - 1024 (fits int64_t).
     * Single fcvtzs / cvttsd2si with zero libm calls. */
    if (__builtin_expect(fabs(d) < 9223372036854775808.0, 1)) {
        return (int32_t)(uint32_t)(uint64_t)(int64_t)d;
    }
    return js_to_i32_slow(d);
#endif
}
/* Exact IEEE-754 double->float without C11 6.3.1.5 float-cast-overflow UB on |d| > FLT_MAX. */
IBEX_ALWAYS_INLINE float f64_to_f32_safe(double dv) {
    if (__builtin_expect(dv != dv, 0)) return NAN;
    if (__builtin_expect(dv > 0x1.fffffep+127, 0)) return (dv < 0x1.ffffffp+127) ? 0x1.fffffep+127f : INFINITY;
    if (__builtin_expect(dv < -0x1.fffffep+127, 0)) return (dv > -0x1.ffffffp+127) ? -0x1.fffffep+127f : -INFINITY;
    return (float)dv;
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
        if (__builtin_expect(u >= FIRST_TAG_BITS, 0)) u = CANONICAL_NAN_BITS;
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

IBEX_ALWAYS_INLINE int pack_sv_noalloc(uint64_t v, uint32_t *out_sv) {
    if (v < FIRST_TAG_BITS) {
        double d = u64_to_f64(v);
#if IBEX_HAVE_JSCVT
        /* FJCVTZS sets PSTATE.Z == 1 iff d is an exact non-(-0.0) int32. */
        int32_t i;
        uint32_t exact;
        __asm__("fjcvtzs %w0, %d2\n\tcset %w1, eq"
                : "=r"(i), "=r"(exact)
                : "w"(d)
                : "cc");
        if (__builtin_expect(exact && (((uint32_t)i + 268435456u) <= 536870911u), 1)) {
            *out_sv = (((uint32_t)i) << 3) | STAG_SMI;
            return 1;
        }
#else
        if (__builtin_expect(d >= -268435456.0 && d <= 268435455.0, 1)) {
            int32_t i = (int32_t)d;
            if (__builtin_expect((double)i == d && !(i == 0 && (v >> 63)), 1)) {
                *out_sv = (((uint32_t)i) << 3) | STAG_SMI;
                return 1;
            }
        }
#endif
        return 0;
    }
    uint64_t ptag = v & PTAG_MASK;
    if (ptag == PTAG_OBJECT) { if (__builtin_expect(((uint32_t)v & 7u) != 0u, 0)) return 0; *out_sv = ((uint32_t)v) | STAG_OBJECT; return 1; }
    if (ptag == PTAG_STRING) { if (__builtin_expect(((uint32_t)v & 7u) != 0u, 0)) return 0; *out_sv = ((uint32_t)v) | STAG_STRING; return 1; }
    if (ptag == PTAG_BIGINT) { if (__builtin_expect(((uint32_t)v & 7u) != 0u, 0)) return 0; *out_sv = ((uint32_t)v) | STAG_BIGINT; return 1; }
    if (ptag == PTAG_CELL)   { if (__builtin_expect(((uint32_t)v & 7u) != 0u, 0)) return 0; *out_sv = ((uint32_t)v) | STAG_CELL;   return 1; }
    if (v == ETAG_UNDEFINED) { *out_sv = SV_UNDEFINED; return 1; }
    if (v == ETAG_NULL)      { *out_sv = SV_NULL;      return 1; }
    if (v == ETAG_FALSE)     { *out_sv = SV_FALSE;     return 1; }
    if (v == ETAG_TRUE)      { *out_sv = SV_TRUE;      return 1; }
    if (v == ETAG_EMPTY)     { *out_sv = SV_EMPTY;     return 1; }
    uint64_t etag = v & ETAG_MASK;
    if (etag == ETAG_SYMBOL)   { *out_sv = (((uint32_t)v) << 4) | STAG_SYM_OR_CAP; return 1; }
    if (etag == ETAG_HOST_CAP) { *out_sv = (((uint32_t)v) << 4) | 8u | STAG_SYM_OR_CAP; return 1; }
    *out_sv = SV_UNDEFINED;
    return 1;
}

IBEX_ALWAYS_INLINE int try_pack_sv_fast(VmState *vm, uint8_t *cage, uint64_t v, uint32_t *out_sv) {
    if (__builtin_expect(pack_sv_noalloc(v, out_sv), 1)) return 1;
    if (__builtin_expect(v >= FIRST_TAG_BITS, 0)) __builtin_trap();
    if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + 16u <= vm->nursery_end, 1)) {
        uint32_t off = vm->nursery_ptr;
        vm->nursery_ptr = off + 16u;
        uint8_t *p = cage + off;
        uint64_t hdr64 = (uint64_t)CELL_BOXED_DOUBLE;
        memcpy(p, &hdr64, 8);
        memcpy(p + 8, &v, 8);
        *out_sv = off | STAG_BOXED_DOUBLE;
        return 1;
    }
    return 0;
}

IBEX_ALWAYS_INLINE uint32_t pack_sv(VmState *vm, CallFrame *fp, uint8_t **cage_io, uint64_t v) {
    uint32_t sv;
    if (__builtin_expect(try_pack_sv_fast(vm, *cage_io, v, &sv), 1)) {
        return sv;
    }
    vm->fp = fp;
    sv = ibex_slow_box_double(vm, u64_to_f64(v));
    *cage_io = vm->cage_base;
    return sv;
}

IBEX_ALWAYS_INLINE int32_t ibex_dispatch_call_aot(
    VmState *vm,
    CallFrame *caller_fp,
    CallFrame *nxt,
    const uint8_t *code,
    IbexAotFn aot_fn,
    uint32_t *budget_io,
    uint64_t *out_ret
) {
    if (__builtin_expect(--(*budget_io) == 0u, 0)) {
        vm->fp = nxt;
        vm->cur_ip = code;
        *budget_io = ibex_slow_budget(vm);
        if (__builtin_expect(*budget_io == 0u, 0)) {
            vm->paused_regs = nxt->regs;
            vm->paused_ics = vm->funcs[nxt->fn_id].ics;
            vm->fuel_budget_left = 0u;
            return vm->status;
        }
    }
    if (__builtin_expect(vm->aot_depth >= IBEX_AOT_MAX_DEPTH, 0)) {
        vm->fp = caller_fp;
        vm->fuel_budget_left = *budget_io;
        ibex_slow_stack_overflow(vm);
        return DISPATCH_THROW;
    }
    vm->fp = nxt;
    vm->fuel_budget_left = *budget_io;
    vm->aot_depth++;
    int32_t st = aot_fn(vm, nxt, out_ret);
    vm->aot_depth--;
    if (__builtin_expect(st == DISPATCH_BUDGET, 0)) return DISPATCH_BUDGET;
    *budget_io = vm->fuel_budget_left;
    return st;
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

/* @ref LLP 0015#41-t1b-in-cage-attacker-sandbox-model-primary-host-boundary — bounds/kind/generation-checked EPT lookup */
IBEX_ALWAYS_INLINE int ept_resolve(
    const VmState *vm,
    uint32_t handle,
    uint32_t expected_kind,
    uint8_t **out_ptr,
    uint32_t *out_len
) {
    if (__builtin_expect(handle == 0u, 0)) return 0;
    const EptEntry *e;
    if (__builtin_expect((handle & EPT_ARENA_BIT) == 0u, 1)) {
        uint32_t idx = handle & EPT_INDEX_MASK;
        uint32_t hgen = (handle >> EPT_GEN_SHIFT) & EPT_GEN_MASK;
        if (__builtin_expect(hgen == 0u || idx >= vm->ept_len, 0)) return 0;
        e = &vm->ept_entries[idx];
        if (__builtin_expect(
                e->ptr == NULL
                    || (e->tag_flags & 0xffu) != expected_kind
                    || ((e->tag_flags >> 16u) & EPT_GEN_MASK) != hgen,
                0)) {
            return 0;
        }
    } else {
        uint32_t idx = handle & ~EPT_ARENA_BIT;
        if (__builtin_expect(idx >= vm->arena_ept_len, 0)) return 0;
        e = &vm->arena_ept_entries[idx];
        if (__builtin_expect(e->ptr == NULL || (e->tag_flags & 0xffu) != expected_kind, 0)) return 0;
    }
    *out_ptr = e->ptr;
    *out_len = e->byte_len;
    return 1;
}

/* @ref LLP 0007.001#12-design-fail-closed-ept_kind_buffer_ro--strict-read-only-buffers — read-only buffer EPT lookup */
IBEX_ALWAYS_INLINE int ept_resolve_buffer_ro(
    const VmState *vm,
    uint32_t handle,
    const uint8_t **out_ptr,
    uint32_t *out_len
) {
    if (__builtin_expect(handle == 0u, 0)) return 0;
    const EptEntry *e;
    if (__builtin_expect((handle & EPT_ARENA_BIT) == 0u, 1)) {
        uint32_t idx = handle & EPT_INDEX_MASK;
        uint32_t hgen = (handle >> EPT_GEN_SHIFT) & EPT_GEN_MASK;
        if (__builtin_expect(hgen == 0u || idx >= vm->ept_len, 0)) return 0;
        e = &vm->ept_entries[idx];
        uint32_t kind = e->tag_flags & 0xffu;
        if (__builtin_expect(
                e->ptr == NULL
                    || (kind != EPT_KIND_BUFFER && kind != EPT_KIND_BUFFER_RO)
                    || ((e->tag_flags >> 16u) & EPT_GEN_MASK) != hgen,
                0)) {
            return 0;
        }
    } else {
        uint32_t idx = handle & ~EPT_ARENA_BIT;
        if (__builtin_expect(idx >= vm->arena_ept_len, 0)) return 0;
        e = &vm->arena_ept_entries[idx];
        uint32_t kind = e->tag_flags & 0xffu;
        if (__builtin_expect(
                e->ptr == NULL || (kind != EPT_KIND_BUFFER && kind != EPT_KIND_BUFFER_RO),
                0)) {
            return 0;
        }
    }
    *out_ptr = e->ptr;
    *out_len = e->byte_len;
    return 1;
}

/* @ref LLP 0007.001#12-design-fail-closed-ept_kind_buffer_ro--strict-read-only-buffers — writable buffer EPT lookup (rejects RO) */
IBEX_ALWAYS_INLINE int ept_resolve_buffer_rw(
    const VmState *vm,
    uint32_t handle,
    uint8_t **out_ptr,
    uint32_t *out_len
) {
    return ept_resolve(vm, handle, EPT_KIND_BUFFER, out_ptr, out_len);
}

IBEX_ALWAYS_INLINE int ept_resolve_typed_array_ro(
    const VmState *vm,
    const uint8_t *ta_obj,
    const uint8_t **out_dp,
    uint32_t *out_avail
) {
    uint32_t handle, byte_off;
    memcpy(&handle, ta_obj + 24, 4);
    memcpy(&byte_off, ta_obj + 12, 4);
    const uint8_t *buf_ptr;
    uint32_t buf_len;
    if (__builtin_expect(!ept_resolve_buffer_ro(vm, handle, &buf_ptr, &buf_len), 0)) return 0;
    if (__builtin_expect(byte_off > buf_len, 0)) return 0;
    *out_dp = buf_ptr + byte_off;
    *out_avail = buf_len - byte_off;
    return 1;
}

IBEX_ALWAYS_INLINE int ept_resolve_typed_array_rw(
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
    if (__builtin_expect(!ept_resolve_buffer_rw(vm, handle, &buf_ptr, &buf_len), 0)) return 0;
    if (__builtin_expect(byte_off > buf_len, 0)) return 0;
    *out_dp = buf_ptr + byte_off;
    *out_avail = buf_len - byte_off;
    return 1;
}

/* @ref LLP 0015#41-t1b-in-cage-attacker-sandbox-model-primary-host-boundary — EPT-clamped string view */
IBEX_ALWAYS_INLINE int str_raw_view(
    const VmState *vm,
    const uint8_t *cage,
    const uint8_t *cell,
    uint32_t meta,
    const uint8_t **out_data,
    uint32_t *out_units,
    uint32_t *out_bytes
) {
    uint32_t kind = meta & 0xffu;
    uint32_t units;
    memcpy(&units, cell + 4, 4);
    if (__builtin_expect(units > 0x7fffffffu, 0)) return 0;
    uint64_t need = (meta & FLAG_TWO_BYTE) ? ((uint64_t)units * 2u) : (uint64_t)units;
    if (__builtin_expect(kind == CELL_STRING_INLINE, 1)) {
        uint32_t cbytes;
        memcpy(&cbytes, cell + 12, 4);
        if (__builtin_expect(need > (uint64_t)cbytes || cbytes > 0x7fffffffu, 0)) return 0;
        *out_data = cell + 16;
        *out_units = units;
        *out_bytes = (uint32_t)need;
        return 1;
    }
    if (kind == CELL_STRING_EXT) {
        uint32_t handle, cbytes;
        memcpy(&handle, cell + 16, 4);
        memcpy(&cbytes, cell + 24, 4);
        uint8_t *ep;
        uint32_t elen;
        if (__builtin_expect(!ept_resolve(vm, handle, EPT_KIND_STRING, &ep, &elen), 0)) return 0;
        if (__builtin_expect(cbytes > elen || need > (uint64_t)cbytes, 0)) return 0;
        *out_data = ep;
        *out_units = units;
        *out_bytes = (uint32_t)need;
        return 1;
    }
    if (kind == CELL_STRING_SLICE) {
        uint32_t boff, blen, parent_off;
        memcpy(&boff, cell + 12, 4);
        memcpy(&blen, cell + 16, 4);
        memcpy(&parent_off, cell + 20, 4);
        if (__builtin_expect(need > (uint64_t)blen || blen > 0x7fffffffu, 0)) return 0;
        const uint8_t *p = cage + parent_off;
        uint32_t pmeta; memcpy(&pmeta, p, 4);
        uint32_t pk = pmeta & 0xffu;
        const uint8_t *pdata;
        if (pk == CELL_STRING_INLINE) {
            uint32_t pbytes;
            memcpy(&pbytes, p + 12, 4);
            if (__builtin_expect((uint64_t)boff + (uint64_t)blen > (uint64_t)pbytes, 0)) return 0;
            pdata = p + 16;
        } else if (pk == CELL_STRING_EXT) {
            uint32_t handle, cbytes;
            memcpy(&handle, p + 16, 4);
            memcpy(&cbytes, p + 24, 4);
            uint8_t *ep;
            uint32_t elen;
            if (__builtin_expect(!ept_resolve(vm, handle, EPT_KIND_STRING, &ep, &elen), 0)) return 0;
            uint32_t limit = cbytes < elen ? cbytes : elen;
            if (__builtin_expect((uint64_t)boff + (uint64_t)blen > (uint64_t)limit, 0)) return 0;
            pdata = ep;
        } else {
            return 0;
        }
        *out_data = pdata + boff;
        *out_units = units;
        *out_bytes = (uint32_t)need;
        return 1;
    }
    return 0;
}

IBEX_ALWAYS_INLINE uint32_t inline_str_strict_eq(VmState *vm, const uint8_t *cage, uint64_t a, uint64_t b) {
    const uint8_t *sa = cage + (uint32_t)a;
    const uint8_t *sb = cage + (uint32_t)b;
    uint32_t ma, mb;
    memcpy(&ma, sa, 4);
    memcpy(&mb, sb, 4);
    const uint8_t *da, *db;
    uint32_t la, lb, ba, bb;
    if (__builtin_expect(str_raw_view(vm, cage, sa, ma, &da, &la, &ba) && str_raw_view(vm, cage, sb, mb, &db, &lb, &bb), 1)) {
        if (la != lb) return 0u;
        if (la == 0u) return 1u;
        uint32_t tba = ma & FLAG_TWO_BYTE, tbb = mb & FLAG_TWO_BYTE;
        if (__builtin_expect((tba | tbb) == 0u, 1)) {
            if (la == 1u) return (uint32_t)(da[0] == db[0]);
            return (uint32_t)(memcmp(da, db, la) == 0);
        }
        if (tba && tbb) {
            return (uint32_t)(memcmp(da, db, (size_t)la * 2u) == 0);
        }
        const uint8_t *s1 = tba ? db : da;
        const uint8_t *s2 = tba ? da : db;
        for (uint32_t _i = 0; _i < la; _i++) {
            uint16_t u; memcpy(&u, s2 + (size_t)_i * 2u, 2);
            if (u != (uint16_t)s1[_i]) return 0u;
        }
        return 1u;
    }
    return ibex_slow_strict_eq(vm, a, b);
}

IBEX_ALWAYS_INLINE uint32_t inline_truthy(VmState *vm, const uint8_t *cage, uint64_t v) {
    if (v >= PTAG_OBJECT) return 1u;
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
    if (__builtin_expect((v & PTAG_MASK) != PTAG_BIGINT, 1)) return 1u;
    return ibex_slow_to_bool(vm, v);
}

IBEX_ALWAYS_INLINE uint64_t inline_typeof_val(const VmState *vm, const uint8_t *cage, uint64_t v) {
    uint32_t sid;
    if (v < FIRST_TAG_BITS) sid = vm->typeof_strs[3];
    else if ((v & PTAG_MASK) == PTAG_STRING) sid = vm->typeof_strs[4];
    else if ((v & ETAG_MASK) == ETAG_BOOL) sid = vm->typeof_strs[2];
    else if (v == ETAG_UNDEFINED || v == ETAG_EMPTY) sid = vm->typeof_strs[0];
    else if (v == ETAG_NULL) sid = vm->typeof_strs[1];
    else if ((v & PTAG_MASK) == PTAG_OBJECT) {
        uint32_t meta; memcpy(&meta, cage + (uint32_t)v, 4);
        uint32_t k = meta & 0xffu;
        int is_fn = (k == CELL_CLOSURE) || (k == CELL_NATIVE_FN) || (k == CELL_PROXY && (meta >> 16) != 0u) || ((uint32_t)v == vm->function_proto);
        sid = is_fn ? vm->typeof_strs[7] : vm->typeof_strs[1];
    } else if ((v & ETAG_MASK) == ETAG_SYMBOL) sid = vm->typeof_strs[5];
    else if ((v & PTAG_MASK) == PTAG_BIGINT) sid = vm->typeof_strs[6];
    else sid = vm->typeof_strs[1];
    return PTAG_STRING | (uint64_t)sid;
}

IBEX_ALWAYS_INLINE void fill_undef_regs(uint64_t *dst, uint32_t from, uint32_t to) {
    uint32_t n = to - from;
    uint64_t *p = dst + from;
    uint64_t u = ETAG_UNDEFINED;
    if (__builtin_expect(n <= 12u, 1)) {
        switch (n) {
            case 12: p[11] = u; /* fallthrough */
            case 11: p[10] = u; /* fallthrough */
            case 10: p[9] = u;  /* fallthrough */
            case 9:  p[8] = u;  /* fallthrough */
            case 8:  p[7] = u;  /* fallthrough */
            case 7:  p[6] = u;  /* fallthrough */
            case 6:  p[5] = u;  /* fallthrough */
            case 5:  p[4] = u;  /* fallthrough */
            case 4:  p[3] = u;  /* fallthrough */
            case 3:  p[2] = u;  /* fallthrough */
            case 2:  p[1] = u;  /* fallthrough */
            case 1:  p[0] = u;  /* fallthrough */
            default: break;
        }
        return;
    }
    for (uint32_t _i = 0u; _i < n; _i++) p[_i] = u;
}

IBEX_ALWAYS_INLINE int inline_pic_get_proto_synth(
    const VmState *vm,
    const uint8_t *cage,
    uint32_t synth_sh,
    const Pic4 *pic,
    uint64_t *out_val
) {
    const PicEntry *e = pic->entries;
    if (__builtin_expect(e->shape_id != synth_sh, 0)) {
        if (e[1].shape_id == synth_sh) e += 1;
        else if (e[2].shape_id == synth_sh) e += 2;
        else if (e[3].shape_id == synth_sh) e += 3;
        else return 0;
    }
    uint32_t ke = e->kind_epoch;
    uint32_t kd = ke & 0xffu;
    if (__builtin_expect((ke >> 8) == (vm->proto_epoch & 0x00ffffffu), 1)) {
        if (__builtin_expect(kd == PIC_PROTO_INLINE, 1)) {
            uint32_t sv;
            memcpy(&sv, cage + e->aux_u32 + 16 + e->slot * 4u, 4);
            *out_val = unpack_sv(cage, sv);
            return 1;
        } else if (kd == PIC_PROTO_OVERFLOW) {
            uint32_t ov_off, ov_len, sv;
            memcpy(&ov_off, cage + e->aux_u32 + 8, 4);
            if (__builtin_expect(ov_off != 0u, 1)) {
                memcpy(&ov_len, cage + ov_off + 8, 4);
                if (__builtin_expect(e->slot < ov_len, 1)) {
                    memcpy(&sv, cage + ov_off + 16 + (size_t)e->slot * 4u, 4);
                    *out_val = unpack_sv(cage, sv);
                    return 1;
                }
            }
        } else if (kd == PIC_ABSENT) {
            *out_val = ETAG_UNDEFINED;
            return 1;
        }
    }
    return 0;
}

IBEX_ALWAYS_INLINE int inline_pic_get_synth_cell(
    const VmState *vm,
    const uint8_t *cage,
    const uint8_t *obj,
    uint64_t ohdr,
    uint32_t synth_sh,
    const Pic4 *pic,
    uint64_t *out_val
) {
    const PicEntry *e = pic->entries;
    if (__builtin_expect(e->shape_id != synth_sh, 0)) {
        if (e[1].shape_id == synth_sh) e += 1;
        else if (e[2].shape_id == synth_sh) e += 2;
        else if (e[3].shape_id == synth_sh) e += 3;
        else return 0;
    }
    uint32_t ke = e->kind_epoch;
    uint32_t kd = ke & 0xffu;
    if (kd == PIC_REGEXP_LAST_INDEX) {
        uint32_t sv; memcpy(&sv, obj + 20, 4);
        *out_val = unpack_sv(cage, sv);
        return 1;
    }
    if (__builtin_expect((ke >> 8) == (vm->proto_epoch & 0x00ffffffu), 1)) {
        if (kd == PIC_COLL_SIZE) {
            *out_val = f64_to_u64((double)(uint32_t)(ohdr >> 32));
            return 1;
        } else if (kd == PIC_TA_BYTE_LEN) {
            uint32_t bl; memcpy(&bl, obj + 16, 4);
            *out_val = f64_to_u64((double)bl);
            return 1;
        } else if (kd == PIC_TA_BYTE_OFFSET) {
            uint32_t bo; memcpy(&bo, obj + 12, 4);
            *out_val = f64_to_u64((double)bo);
            return 1;
        } else if (kd == PIC_TA_BUFFER) {
            uint32_t ab_off; memcpy(&ab_off, obj + 8, 4);
            *out_val = PTAG_OBJECT | (uint64_t)ab_off;
            return 1;
        } else if (kd == PIC_AB_BYTE_LEN) {
            *out_val = f64_to_u64((double)(uint32_t)(ohdr >> 32));
            return 1;
        } else if (__builtin_expect(kd == PIC_PROTO_INLINE, 1)) {
            uint32_t sv;
            memcpy(&sv, cage + e->aux_u32 + 16 + e->slot * 4u, 4);
            *out_val = unpack_sv(cage, sv);
            return 1;
        } else if (kd == PIC_PROTO_OVERFLOW) {
            uint32_t ov_off, ov_len, sv;
            memcpy(&ov_off, cage + e->aux_u32 + 8, 4);
            if (__builtin_expect(ov_off != 0u, 1)) {
                memcpy(&ov_len, cage + ov_off + 8, 4);
                if (__builtin_expect(e->slot < ov_len, 1)) {
                    memcpy(&sv, cage + ov_off + 16 + (size_t)e->slot * 4u, 4);
                    *out_val = unpack_sv(cage, sv);
                    return 1;
                }
            }
        } else if (kd == PIC_ABSENT) {
            *out_val = ETAG_UNDEFINED;
            return 1;
        }
    }
    return 0;
}

IBEX_ALWAYS_INLINE int inline_read_own_slot(
    const uint8_t *cage,
    const uint8_t *obj,
    uint32_t icap,
    uint32_t slot,
    uint64_t *out_val
) {
    if (__builtin_expect(slot < icap, 1)) {
        uint32_t sv; memcpy(&sv, obj + 16 + (size_t)slot * 4u, 4);
        if (__builtin_expect(sv == SV_EMPTY, 0)) return 0;
        *out_val = unpack_sv(cage, sv);
        return 1;
    }
    uint32_t ov_off; memcpy(&ov_off, obj + 8, 4);
    if (__builtin_expect(ov_off == 0u, 0)) return 0;
    uint32_t ov_len; memcpy(&ov_len, cage + ov_off + 8, 4);
    uint32_t ov_idx = slot - icap;
    if (__builtin_expect(ov_idx >= ov_len, 0)) return 0;
    uint32_t sv; memcpy(&sv, cage + ov_off + 16 + (size_t)ov_idx * 4u, 4);
    if (__builtin_expect(sv == SV_EMPTY, 0)) return 0;
    *out_val = unpack_sv(cage, sv);
    return 1;
}

IBEX_ALWAYS_INLINE int inline_pic_get_own_props(
    const uint8_t *cage,
    uint32_t props_off,
    const Pic4 *pic,
    uint64_t *out_val
) {
    const uint8_t *po = cage + props_off;
    uint64_t phdr; memcpy(&phdr, po, 8);
    uint32_t sh = (uint32_t)(phdr >> 32), ic = ((uint32_t)phdr) >> 16;
    const PicEntry *e = pic->entries;
    if (__builtin_expect(e->shape_id != sh, 0)) {
        if (e[1].shape_id == sh) e += 1;
        else if (e[2].shape_id == sh) e += 2;
        else if (e[3].shape_id == sh) e += 3;
        else return 0;
    }
    uint32_t kd = e->kind_epoch & 0xffu;
    if (__builtin_expect(kd == PIC_OWN_INLINE, 1)) {
        return inline_read_own_slot(cage, po, ic, e->slot, out_val);
    } else if (kd == PIC_OWN_OVERFLOW) {
        return inline_read_own_slot(cage, po, ic, e->aux_u32 + e->slot, out_val);
    }
    return 0;
}

IBEX_ALWAYS_INLINE int inline_pic_get_obj(
    const VmState *vm,
    const uint8_t *cage,
    uint64_t ov,
    const Pic4 *pic,
    uint64_t *out_callee
) {
    if (__builtin_expect((ov & PTAG_MASK) == PTAG_STRING, 0)) {
        return inline_pic_get_proto_synth(vm, cage, SYNTH_SHAPE_STRING, pic, out_callee);
    }
    if (__builtin_expect(ov < FIRST_TAG_BITS, 0)) {
        return inline_pic_get_proto_synth(vm, cage, SYNTH_SHAPE_NUMBER, pic, out_callee);
    }
    if (__builtin_expect((ov & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
    const uint8_t *obj = cage + (uint32_t)ov;
    uint64_t ohdr; memcpy(&ohdr, obj, 8);
    uint32_t meta = (uint32_t)ohdr;
    uint32_t kind = meta & 0xffu;
    if (__builtin_expect(kind != CELL_OBJECT, 0)) {
        uint32_t synth = 0u;
        if (kind == CELL_ARRAY) {
            uint32_t proto, props;
            memcpy(&proto, obj + 8, 4);
            memcpy(&props, obj + 16, 4);
            if (props != 0u) {
                if (inline_pic_get_own_props(cage, props, pic, out_callee)) return 1;
                if (proto == vm->array_proto) {
                    uint32_t psh; memcpy(&psh, cage + props + 4, 4);
                    if (psh < 0x80000000u) synth = psh | 0x80000000u;
                }
            } else if (proto == vm->array_proto) synth = SYNTH_SHAPE_ARRAY;
        } else if (kind == CELL_MAP) {
            uint32_t proto, props;
            memcpy(&proto, obj + 8, 4);
            memcpy(&props, obj + 16, 4);
            if (props == 0u && proto != 0u) synth = (proto == vm->map_proto) ? SYNTH_SHAPE_MAP : (proto < 0x3fffff00u ? (0xc0000000u | proto) : 0u);
        } else if (kind == CELL_SET) {
            uint32_t proto, props;
            memcpy(&proto, obj + 8, 4);
            memcpy(&props, obj + 16, 4);
            if (props == 0u && proto != 0u) synth = (proto == vm->set_proto) ? SYNTH_SHAPE_SET : (proto < 0x3fffff00u ? (0xc0000001u | proto) : 0u);
        } else if (kind == CELL_REGEXP) {
            uint32_t proto, props;
            memcpy(&proto, obj + 8, 4);
            memcpy(&props, obj + 24, 4);
            if (props == 0u && proto == vm->regexp_proto) synth = SYNTH_SHAPE_REGEXP;
        } else if (kind == CELL_PROMISE) {
            uint32_t proto, props;
            memcpy(&proto, obj + 8, 4);
            memcpy(&props, obj + 20, 4);
            if (props == 0u && proto == vm->promise_proto) synth = SYNTH_SHAPE_PROMISE;
        } else if (kind == CELL_WEAKMAP) {
            uint32_t proto, props;
            memcpy(&proto, obj + 8, 4);
            memcpy(&props, obj + 16, 4);
            if (props == 0u && proto == vm->weakmap_proto) synth = SYNTH_SHAPE_WEAKMAP;
        } else if (kind == CELL_NATIVE_FN || kind == CELL_CLOSURE) {
            uint32_t proto, props;
            memcpy(&proto, obj + 8, 4);
            memcpy(&props, obj + 16, 4);
            if (props != 0u) {
                if (inline_pic_get_own_props(cage, props, pic, out_callee)) return 1;
                if (proto == vm->function_proto) {
                    uint32_t psh; memcpy(&psh, cage + props + 4, 4);
                    if (psh < 0x40000000u) synth = psh | 0x40000000u;
                }
            } else if (proto == vm->function_proto) synth = SYNTH_SHAPE_FUNCTION;
        }
        return synth ? inline_pic_get_proto_synth(vm, cage, synth, pic, out_callee) : 0;
    }
    uint32_t sh = (uint32_t)(ohdr >> 32);
    for (int _k = 0; _k < 4; _k++) {
        if (pic->entries[_k].shape_id == sh) {
            uint32_t ke = pic->entries[_k].kind_epoch, kind = ke & 0xffu, sv;
            if (kind == PIC_PROTO_INLINE && __builtin_expect((ke >> 8) == (vm->proto_epoch & 0x00ffffffu), 1)) {
                memcpy(&sv, cage + pic->entries[_k].aux_u32 + 16 + pic->entries[_k].slot * 4u, 4);
                if (__builtin_expect((sv & STAG_MASK) == STAG_OBJECT, 1)) {
                    *out_callee = PTAG_OBJECT | (uint64_t)(sv & ~7u);
                    return 1;
                }
            } else if (kind == PIC_PROTO_OVERFLOW && __builtin_expect((ke >> 8) == (vm->proto_epoch & 0x00ffffffu), 1)) {
                uint32_t ov_off, ov_len;
                memcpy(&ov_off, cage + pic->entries[_k].aux_u32 + 8, 4);
                if (__builtin_expect(ov_off != 0u, 1)) {
                    memcpy(&ov_len, cage + ov_off + 8, 4);
                    if (__builtin_expect(pic->entries[_k].slot < ov_len, 1)) {
                        memcpy(&sv, cage + ov_off + 16 + (size_t)pic->entries[_k].slot * 4u, 4);
                        if (__builtin_expect((sv & STAG_MASK) == STAG_OBJECT, 1)) {
                            *out_callee = PTAG_OBJECT | (uint64_t)(sv & ~7u);
                            return 1;
                        }
                    }
                }
            } else if (kind == PIC_OWN_INLINE || kind == PIC_OWN_OVERFLOW) {
                uint32_t rsl = (kind == PIC_OWN_INLINE) ? pic->entries[_k].slot : (pic->entries[_k].aux_u32 + pic->entries[_k].slot);
                uint64_t tmp;
                if (inline_read_own_slot(cage, obj, meta >> 16, rsl, &tmp) && __builtin_expect((tmp & PTAG_MASK) == PTAG_OBJECT, 1)) {
                    *out_callee = tmp;
                    return 1;
                }
            }
            return 0;
        }
    }
    return 0;
}

IBEX_ALWAYS_INLINE int inline_new_object_buf_fast(
    VmState *vm,
    uint8_t *cage,
    uint16_t tid,
    uint64_t *out_val
) {
    ObjTmplEntry *te = &vm->obj_tmpls[tid];
    if (__builtin_expect(vm->gc_stress || !te->ready || vm->nursery_ptr + te->alloc_bytes > vm->nursery_end, 0)) {
        return 0;
    }
    uint32_t off = vm->nursery_ptr;
    vm->nursery_ptr = off + te->alloc_bytes;
    uint8_t *p = cage + off;
    uint16_t icap = te->inline_cap;
    uint32_t meta = CELL_OBJECT | ((uint32_t)icap << 16);
    uint32_t zero = 0u;
    uint32_t proto = vm->object_proto;
    memcpy(p, &meta, 4);
    memcpy(p + 4, &te->shape_id, 4);
    memcpy(p + 8, &zero, 4);
    memcpy(p + 12, &proto, 4);
    uint32_t *dslots = (uint32_t *)(p + 16);
    const uint32_t *sslots = te->slots;
    if (__builtin_expect(icap == 4u, 1)) {
        uint64_t w0, w1;
        memcpy(&w0, sslots, 8);
        memcpy(&w1, sslots + 2, 8);
        memcpy(dslots, &w0, 8);
        memcpy(dslots + 2, &w1, 8);
    } else {
#if defined(__clang__)
#pragma clang loop vectorize(disable) unroll(disable)
#endif
        for (uint16_t _i = 0; _i < icap; _i++) dslots[_i] = sslots[_i];
    }
    *out_val = PTAG_OBJECT | (uint64_t)off;
    return 1;
}

IBEX_ALWAYS_INLINE int inline_new_array_buf_fast(
    VmState *vm,
    uint8_t *cage,
    uint16_t tid,
    uint64_t *out_val
) {
    ArrTmplEntry *ae = &vm->arr_tmpls[tid];
    if (__builtin_expect(vm->gc_stress || ae->ready != 1u || vm->nursery_ptr + ae->da_bytes + 24u > vm->nursery_end, 0)) {
        return 0;
    }
    uint32_t da_off = vm->nursery_ptr;
    uint32_t arr_off = da_off + ae->da_bytes;
    vm->nursery_ptr = arr_off + 24u;
    uint8_t *da = cage + da_off;
    uint32_t count = ae->elem_count;
    uint64_t dw0 = (uint64_t)CELL_DOUBLE_ARRAY | ((uint64_t)ae->cap << 32);
    uint64_t dw1 = (uint64_t)count;
    memcpy(da, &dw0, 8);
    memcpy(da + 8, &dw1, 8);
    double *ddata = (double *)(da + 16);
    const double *sdata = ae->doubles;
    if (__builtin_expect(count == 4u, 1)) {
        ddata[0] = sdata[0]; ddata[1] = sdata[1]; ddata[2] = sdata[2]; ddata[3] = sdata[3];
    } else {
        for (uint32_t _i = 0; _i < count; _i++) ddata[_i] = sdata[_i];
    }
    uint8_t *ar = cage + arr_off;
    uint64_t aw0 = (uint64_t)CELL_ARRAY | ((uint64_t)count << 32);
    uint64_t aw1 = (uint64_t)vm->array_proto | ((uint64_t)da_off << 32);
    uint64_t aw2 = (uint64_t)vm->empty_shape_id << 32;
    memcpy(ar, &aw0, 8);
    memcpy(ar + 8, &aw1, 8);
    memcpy(ar + 16, &aw2, 8);
    *out_val = PTAG_OBJECT | (uint64_t)arr_off;
    return 1;
}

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
static inline int str_key_eq_1b(const VmState *vm, const uint8_t *cage, uint32_t sv_k, uint32_t koff, const uint8_t *kd, uint32_t klen, int *fallback) {
    if ((sv_k & 7u) != STAG_STRING) return 0;
    uint32_t eoff = sv_k & ~7u;
    if (eoff == koff) return 1;
    const uint8_t *es = cage + eoff;
    uint32_t emeta; memcpy(&emeta, es, 4);
    const uint8_t *ed; uint32_t eslen, eb;
    if ((emeta & FLAG_TWO_BYTE) == 0u && str_raw_view(vm, cage, es, emeta, &ed, &eslen, &eb)) {
        if (eslen != klen) return 0;
        return klen == 0u || memcmp(ed, kd, klen) == 0;
    }
    *fallback = 1;
    return 0;
}

extern int ibex_try_call_coll_fast(VmState *vm, uint8_t *cage, uint32_t bid,
    uint64_t slow_this, const uint64_t *slow_args, uint32_t slow_argc, uint64_t *out_res);
extern void ibex_slow_derived_ctor_bad_ret(VmState *vm, uint64_t ret_raw) IBEX_COLD;
extern int ibex_try_get_by_val_int_fast(const VmState *vm, const uint8_t *cage, uint64_t ov, uint64_t kv, uint64_t *out_val);
extern int ibex_try_put_by_val_int_fast(VmState *vm, uint8_t *cage, uint64_t ov, uint64_t kv, uint64_t vv);
extern int ibex_try_array_join_double_fast(VmState *vm, uint8_t *cage, const uint8_t *st, uint32_t alen, const uint8_t *sep_p, uint32_t sep_len, uint64_t *out_res);
extern int ibex_try_construct_coll_fast(VmState *vm, uint8_t *cage, uint32_t nbid, const uint64_t *args, uint32_t argc, uint64_t *out_res);

#endif
