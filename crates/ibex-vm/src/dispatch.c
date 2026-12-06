/*
 * Ibex 3 Bytecode Interpreter (`dispatch.c`)
 *
 * Single C source compiled with zero-prologue computed-goto threaded dispatch
 * (`IBEX_USE_CGOTO`) on Clang/GCC x86-64 & aarch64, with a macro-selected
 * portable `switch` fallback.
 *
 * All 6 hot interpreter values (`vm`, `ip`, `regs`, `cage`, `ics`, `budget`) stay
 * pinned in hardware registers across opcodes with ZERO per-instruction stack pushes/pops.
 *
 * @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — threaded dispatch & 4-entry PICs
 */

#include "dispatch_abi.h"
#include "ibex_isa_gen.h"

/*
 * Shared zero-GC-safepoint C fast paths for hot native builtins.
 * Used by both `dispatch.c` (`L_call_native_slow`) and `ibex-aot` (avoiding
 * register spills and Rust FFI crossings on hot string/array/map/set/math calls).
 */
static __attribute__((noinline)) int ibex_try_mega_get(
    const VmState *vm,
    const uint8_t *cage,
    const uint8_t *obj,
    uint32_t meta,
    uint32_t sh,
    uint16_t mod_str_id,
    uint64_t *out_val
) {
    uint32_t mkey = (vm->cur_module_id << 16) | (uint32_t)mod_str_id;
    const MegaGetEntry *me = &vm->mega_get[((sh * 2654435761u) ^ (mkey * 40503u)) & 255u];
    if (__builtin_expect(me->shape_id != sh || me->mod_key != mkey, 0)) return 0;
    uint32_t ke = me->kind_epoch;
    uint32_t kind = ke & 0xffu;
    uint32_t sl = me->slot;
    if (__builtin_expect(kind == PIC_OWN_INLINE, 1)) {
        if (__builtin_expect(sl < (meta >> 16), 1)) {
            uint32_t sv; memcpy(&sv, obj + 16 + sl * 4u, 4);
            *out_val = unpack_sv(cage, sv);
            return 1;
        }
    } else if (kind == PIC_OWN_OVERFLOW && __builtin_expect((meta >> 16) == me->aux_u32, 1)) {
        uint32_t ov_off; memcpy(&ov_off, obj + 8, 4);
        uint32_t sv; memcpy(&sv, cage + ov_off + 16 + sl * 4u, 4);
        *out_val = unpack_sv(cage, sv);
        return 1;
    } else if (kind == PIC_PROTO_INLINE && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
        const uint8_t *holder = cage + me->aux_u32;
        uint32_t sv; memcpy(&sv, holder + 16 + sl * 4u, 4);
        *out_val = unpack_sv(cage, sv);
        return 1;
    } else if (kind == PIC_PROTO_OVERFLOW && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
        uint32_t ov_off, sv;
        memcpy(&ov_off, cage + me->aux_u32 + 8, 4);
        memcpy(&sv, cage + ov_off + 16 + sl * 4u, 4);
        *out_val = unpack_sv(cage, sv);
        return 1;
    } else if (kind == PIC_ABSENT && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
        *out_val = ETAG_UNDEFINED;
        return 1;
    }
    return 0;
}

static __attribute__((noinline)) int ibex_try_construct_fast(
    VmState *vm,
    uint8_t *cage,
    CallFrame *fp,
    uint64_t *regs,
    Pic4 *ics,
    const uint8_t *ret_ip,
    uint8_t dst,
    uint8_t base,
    uint8_t argc,
    CallFrame **out_nxt,
    const uint8_t **out_code
) {
    uint64_t callee_v = regs[base];
    if (__builtin_expect(vm->gc_stress || vm->nursery_ptr + 48u > vm->nursery_end
        || (callee_v & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
    const uint8_t *cl = cage + (uint32_t)callee_v;
    uint64_t cl_hdr; memcpy(&cl_hdr, cl, 8);
    if (__builtin_expect((uint8_t)cl_hdr != CELL_CLOSURE, 0)) return 0;
    uint32_t inst_sh, cl_props, cl_mod;
    memcpy(&inst_sh, cl + 12, 4);
    memcpy(&cl_props, cl + 16, 4);
    memcpy(&cl_mod, cl + 20, 4);
    if (__builtin_expect(inst_sh == 0u || cl_props == 0u || cl_mod != vm->cur_module_id, 0)) return 0;
    const uint8_t *pr = cage + cl_props;
    uint64_t phdr; memcpy(&phdr, pr, 8);
    uint32_t pmeta = (uint32_t)phdr, psh = (uint32_t)(phdr >> 32);
    uint32_t pslot = 0xffffffffu;
    if (psh != 0u) {
        if (vm->ctor_proto_shapes[0] == psh) pslot = vm->ctor_proto_slots[0];
        else if (vm->ctor_proto_shapes[1] == psh) pslot = vm->ctor_proto_slots[1];
        else if (vm->ctor_proto_shapes[2] == psh) pslot = vm->ctor_proto_slots[2];
        else if (vm->ctor_proto_shapes[3] == psh) pslot = vm->ctor_proto_slots[3];
    }
    if (__builtin_expect(pslot >= (pmeta >> 16), 0)) return 0;
    uint32_t psv; memcpy(&psv, pr + 16 + (size_t)pslot * 4u, 4);
    uint64_t proto_v = unpack_sv(cage, psv);
    if (__builtin_expect((proto_v & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;
    uint32_t fn_id = (uint32_t)(cl_hdr >> 32);
    FuncExecMeta *fm = &vm->funcs[fn_id];
    const uint8_t *code = fm->code;
    CallFrame *nxt = fp + 1;
    uint64_t *new_regs = regs + fp->num_regs;
    uint16_t nregs = fm->num_regs;
    uint16_t fregs = (uint32_t)argc > (uint32_t)nregs ? (uint16_t)argc : nregs;
    if (__builtin_expect(code == NULL || nxt >= vm->frames_end
        || (size_t)(vm->reg_stack_end - new_regs) < (size_t)fregs, 0)) return 0;
    uint32_t off = vm->nursery_ptr;
    vm->nursery_ptr = off + 48u;
    uint8_t *inst = cage + off;
    uint64_t iw0 = (uint64_t)(CELL_OBJECT | (8u << 16)) | ((uint64_t)inst_sh << 32);
    uint64_t iw1 = ((uint64_t)(uint32_t)proto_v) << 32;
    uint64_t emp2 = (uint64_t)SV_EMPTY | ((uint64_t)SV_EMPTY << 32);
    memcpy(inst, &iw0, 8);
    memcpy(inst + 8, &iw1, 8);
    memcpy(inst + 16, &emp2, 8);
    memcpy(inst + 24, &emp2, 8);
    memcpy(inst + 32, &emp2, 8);
    memcpy(inst + 40, &emp2, 8);
    for (uint32_t _i = 0; _i < (uint32_t)argc; _i++) new_regs[_i] = regs[base + 2 + _i];
    if ((uint32_t)argc < nregs) fill_undef_regs(new_regs, argc, nregs);
    nxt->saved_ip = ret_ip;
    nxt->saved_regs = regs;
    nxt->saved_ics = ics;
    nxt->regs = new_regs;
    nxt->closure = callee_v;
    nxt->this_val = PTAG_OBJECT | (uint64_t)off;
    uint64_t fmeta = (uint64_t)fn_id | ((uint64_t)fregs << 32) | ((uint64_t)dst << 48) | ((uint64_t)OP_LEN_CONSTRUCT << 56);
    memcpy(&nxt->fn_id, &fmeta, 8);
    nxt->argc = argc;
    nxt->mod_id = cl_mod | 0x80000000u;
    *out_nxt = nxt;
    *out_code = code;
    return 1;
}

static __attribute__((noinline)) int ibex_try_fn_call_fast(
    VmState *vm,
    uint8_t *cage,
    CallFrame *fp,
    uint64_t *regs,
    Pic4 *ics,
    const uint8_t *ret_ip,
    uint8_t dst,
    uint64_t target,
    const uint64_t *call_args,
    uint32_t call_argc,
    int is_apply,
    CallFrame **out_nxt,
    const uint8_t **out_code,
    uint64_t *out_native_res
) {
    uint64_t new_this = call_argc >= 1u ? call_args[0] : ETAG_UNDEFINED;
    uint64_t apply_buf[16];
    const uint64_t *new_args = NULL;
    uint32_t new_argc = 0u;
    if (!is_apply) {
        new_args = call_argc >= 1u ? (call_args + 1) : NULL;
        new_argc = call_argc >= 1u ? (call_argc - 1u) : 0u;
    } else if (call_argc >= 2u && call_args[1] != ETAG_UNDEFINED && call_args[1] != ETAG_NULL) {
        if ((call_args[1] & PTAG_MASK) != PTAG_OBJECT) return 0;
        const uint8_t *arr = cage + (uint32_t)call_args[1];
        uint64_t ahdr; memcpy(&ahdr, arr, 8);
        uint32_t ameta = (uint32_t)ahdr, alen = (uint32_t)(ahdr >> 32);
        uint32_t st_off, aprops; memcpy(&st_off, arr + 12, 4); memcpy(&aprops, arr + 16, 4);
        if ((ameta & 0xffu) != CELL_ARRAY || aprops != 0u || alen > 16u) return 0;
        if (alen > 0u) {
            if (st_off == 0u) return 0;
            const uint8_t *st = cage + st_off;
            uint32_t slen; memcpy(&slen, st + 8, 4);
            if (alen > slen) return 0;
            uint16_t ek = (uint16_t)(ameta >> 16);
            if (ek == 0u) {
                const double *dp = (const double *)(st + 16);
                for (uint32_t _i = 0; _i < alen; _i++) apply_buf[_i] = f64_to_u64(dp[_i]);
            } else if (ek == 1u) {
                const uint32_t *sp = (const uint32_t *)(st + 16);
                for (uint32_t _i = 0; _i < alen; _i++) {
                    if (sp[_i] == SV_EMPTY) return 0;
                    apply_buf[_i] = unpack_sv(cage, sp[_i]);
                }
            } else {
                return 0;
            }
            new_args = apply_buf;
            new_argc = alen;
        }
    }
    const uint8_t *tc = cage + (uint32_t)target;
    uint64_t thdr; memcpy(&thdr, tc, 8);
    uint8_t tk = (uint8_t)thdr;
    if (tk == CELL_CLOSURE) {
        uint32_t tmod; memcpy(&tmod, tc + 20, 4);
        if (tmod != vm->cur_module_id) return 0;
        uint32_t fn_id = (uint32_t)(thdr >> 32);
        FuncExecMeta *fm = &vm->funcs[fn_id];
        if ((fm->flags & FUNC_FLAG_CLASS_CTOR) != 0u || fm->code == NULL) return 0;
        CallFrame *nxt = fp + 1;
        uint64_t *new_regs = regs + fp->num_regs;
        uint16_t nregs = fm->num_regs;
        uint16_t fregs = new_argc > (uint32_t)nregs ? (uint16_t)new_argc : nregs;
        if (nxt >= vm->frames_end || (size_t)(vm->reg_stack_end - new_regs) < (size_t)fregs) return 0;
        for (uint32_t _i = 0; _i < new_argc; _i++) new_regs[_i] = new_args[_i];
        if (new_argc < nregs) fill_undef_regs(new_regs, new_argc, nregs);
        nxt->saved_ip = ret_ip;
        nxt->saved_regs = regs;
        nxt->saved_ics = ics;
        nxt->regs = new_regs;
        nxt->closure = target;
        nxt->this_val = new_this;
        uint64_t fmeta = (uint64_t)fn_id | ((uint64_t)fregs << 32) | ((uint64_t)dst << 48);
        memcpy(&nxt->fn_id, &fmeta, 8);
        nxt->argc = new_argc;
        nxt->mod_id = tmod;
        *out_nxt = nxt;
        *out_code = fm->code;
        return 1;
    }
    if (tk == CELL_NATIVE_FN) {
        if (ibex_try_call_native_fast(vm, cage, (uint32_t)(thdr >> 32), new_this, new_args, new_argc, out_native_res)) {
            return 2;
        }
    }
    return 0;
}

#if defined(IBEX_USE_CGOTO) && (defined(__clang__) || defined(__GNUC__))
#  define OP_LABEL(code, name) L_##name:
#  define NEXT_AT(next_ip) do { ip = (next_ip); goto *jt[*ip]; } while (0)
#else
#  define IBEX_PORTABLE_SWITCH 1
#  define OP_LABEL(code, name) case code:
#  define NEXT_AT(next_ip) do { ip = (next_ip); goto dispatch_top; } while (0)
#endif

#define PREP_SLOW() do { vm->cur_ip = ip; vm->fp = fp; vm->fuel_budget_left = budget; } while (0)

#define HANDLE_THROW(exc_val) \
    do { \
        vm->cur_ip = ip; \
        vm->fp = fp; \
        vm->fuel_budget_left = budget; \
        vm->exception = (exc_val); \
        goto L_handle_throw; \
    } while (0)

#define CHECK_SLOW_STATUS() \
    do { \
        cage = vm->cage_base; \
        budget = vm->fuel_budget_left; \
        if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { \
            if (vm->status == DISPATCH_THROW) { \
                vm->cur_ip = ip; vm->fp = fp; vm->fuel_budget_left = budget; \
                goto L_handle_throw; \
            } \
            vm->fp = fp; \
            vm->fuel_budget_left = budget; \
            return vm->status; \
        } \
    } while (0)

#define REFILL_BUDGET_AT(target_ip) \
    do { ip = (target_ip); goto L_refill_budget; } while (0)

#define TRY_CALL_CLOSURE(callee_v_, this_v_, ret_ip_, dst_, call_len_, argc_, allow_retry_, init_regs_) \
    do { \
        if (__builtin_expect(((callee_v_) & PTAG_MASK) == PTAG_OBJECT, 1)) { \
            uint64_t _cl_hdr; memcpy(&_cl_hdr, cage + (uint32_t)(callee_v_), 8); \
            if (__builtin_expect((uint8_t)_cl_hdr == CELL_CLOSURE, 1)) { \
                uint32_t _cl_mod; memcpy(&_cl_mod, cage + (uint32_t)(callee_v_) + 20, 4); \
                if (__builtin_expect(_cl_mod == vm->cur_module_id, 1)) { \
                    uint32_t _fn_id = (uint32_t)(_cl_hdr >> 32); \
                    FuncExecMeta *_fm = &vm->funcs[_fn_id]; \
                    if (__builtin_expect((_fm->flags & FUNC_FLAG_CLASS_CTOR) == 0u, 1)) { \
                    const uint8_t *_code = _fm->code; \
                    if (__builtin_expect(_code == NULL, 0)) { \
                        if (allow_retry_) { slow_fn_id = _fn_id; goto L_verify_and_retry; } \
                        PREP_SLOW(); _code = ibex_slow_verify_fn(vm, _fn_id); \
                        if (!_code) return vm->status; cage = vm->cage_base; \
                    } \
                    CallFrame *_nxt = fp + 1; \
                    uint64_t *new_regs = regs + fp->num_regs; \
                    uint16_t nregs = _fm->num_regs; \
                    uint32_t _argc = (uint32_t)(argc_); \
                    uint16_t _fregs = _argc > (uint32_t)nregs ? (uint16_t)_argc : nregs; \
                    if (__builtin_expect((_nxt < vm->frames_end) & ((size_t)(vm->reg_stack_end - new_regs) >= (size_t)_fregs), 1)) { \
                        init_regs_; \
                        _nxt->saved_ip = (ret_ip_); \
                        _nxt->saved_regs = regs; \
                        _nxt->saved_ics = ics; \
                        _nxt->regs = new_regs; \
                        _nxt->closure = (callee_v_); \
                        _nxt->this_val = (this_v_); \
                        uint64_t _fmeta = (uint64_t)_fn_id | ((uint64_t)_fregs << 32) | ((uint64_t)(dst_) << 48) | ((uint64_t)(call_len_) << 56); \
                        memcpy(&_nxt->fn_id, &_fmeta, 8); \
                        _nxt->argc = _argc; \
                        _nxt->mod_id = _cl_mod; \
                        if (__builtin_expect(_fm->aot_fn != NULL, 0)) { \
                            slow_aot_fn = _fm->aot_fn; slow_aot_nxt = _nxt; slow_aot_code = _code; \
                            goto L_call_aot_slow; \
                        } \
                        fp = _nxt; regs = new_regs; ics = _fm->ics; \
                        if (__builtin_expect(--budget == 0u, 0)) { REFILL_BUDGET_AT(_code); } \
                        NEXT_AT(_code); \
                    } \
                    } \
                } \
            } \
        } \
    } while (0)

#define NUM_BINOP(op_id_, expr_) \
    do { \
        uint64_t _a = regs[ip[2]], _b = regs[ip[3]]; \
        if (__builtin_expect((_a < FIRST_TAG_BITS) & (_b < FIRST_TAG_BITS), 1)) { \
            double da = u64_to_f64(_a), db = u64_to_f64(_b); \
            regs[ip[1]] = f64_to_u64(expr_); \
        } else { \
            PREP_SLOW(); \
            uint64_t _r = ibex_slow_num_binop(vm, (op_id_), _a, _b); \
            CHECK_SLOW_STATUS(); \
            regs[ip[1]] = _r; \
        } \
        NEXT_AT(ip + 4); \
    } while (0)

#define NUM_UNOP(op_id_, expr_) \
    do { \
        uint64_t _a = regs[ip[2]]; \
        if (__builtin_expect(_a < FIRST_TAG_BITS, 1)) { \
            double da = u64_to_f64(_a); \
            regs[ip[1]] = f64_to_u64(expr_); \
        } else { \
            PREP_SLOW(); \
            uint64_t _r = ibex_slow_num_unop(vm, (op_id_), _a); \
            CHECK_SLOW_STATUS(); \
            regs[ip[1]] = _r; \
        } \
        NEXT_AT(ip + 3); \
    } while (0)

#define TO_NUM(out_d, v_expr) \
    do { \
        uint64_t _tv = (v_expr); \
        if (__builtin_expect(_tv < FIRST_TAG_BITS, 1)) { \
            (out_d) = u64_to_f64(_tv); \
        } else { \
            PREP_SLOW(); \
            (out_d) = ibex_slow_to_number(vm, _tv); \
            CHECK_SLOW_STATUS(); \
        } \
    } while (0)

int32_t ibex_dispatch_enter(
    VmState *vm,
    const uint8_t *ip,
    uint64_t *regs,
    uint8_t *cage,
    Pic4 *ics,
    uint32_t budget
) {
    CallFrame *fp = vm->fp;
    uint32_t slow_fn_id = 0u;
    uint64_t slow_callee = ETAG_UNDEFINED, slow_this = ETAG_UNDEFINED;
    uint64_t slow_abuf[3];
    const uint64_t *slow_args = NULL;
    uint32_t slow_argc = 0u;
    const uint8_t *slow_ret_ip = NULL;
    uint8_t slow_dst = 0u;
    IbexAotFn slow_aot_fn = NULL;
    CallFrame *slow_aot_nxt = NULL;
    const uint8_t *slow_aot_code = NULL;
#ifndef IBEX_PORTABLE_SWITCH
    /* @ref LLP 0005.002#step-2--build-time-c-header-generation-cratesibex-vmbuildrs---out_diribex_isa_genh — generated dispatch table */
    static void *const jt[256] = IBEX_DISPATCH_TABLE_INIT;
    goto *jt[*ip];
#else
    dispatch_top:
    for (;;) {
        switch (*ip) {
#endif

#include "dispatch_arith.inc.c"
#include "dispatch_obj.inc.c"
#include "dispatch_call.inc.c"

#ifndef IBEX_PORTABLE_SWITCH
    L_bad:
#else
    default:
#endif
        vm->fp = fp;
        vm->status = DISPATCH_VERIFY_ERR;
        return DISPATCH_VERIFY_ERR;

#ifdef IBEX_PORTABLE_SWITCH
        }
    }
#endif

L_handle_throw: {
    const uint8_t *_hip = ibex_slow_throw(vm, vm->exception);
    if (!_hip) return vm->status;
    fp = vm->fp; regs = fp->regs; ics = vm->funcs[fp->fn_id].ics; cage = vm->cage_base;
    NEXT_AT(_hip);
}
L_refill_budget: {
    /* @ref LLP 0005.004#1-zero-abi-change-vm-hooks-cratesibex-vm — cold cur_ip publication at slice refill */
    vm->fp = fp; vm->cur_ip = ip; budget = ibex_slow_budget(vm);
    if (__builtin_expect(budget == 0u, 0)) {
        vm->paused_regs = regs; vm->paused_ics = ics; vm->fuel_budget_left = 0u;
        return vm->status;
    }
    NEXT_AT(ip);
}
L_verify_and_retry: {
    PREP_SLOW();
    if (!ibex_slow_verify_fn(vm, slow_fn_id)) return vm->status;
    cage = vm->cage_base; NEXT_AT(ip);
}
L_call_native_slow: {
    if (__builtin_expect((slow_callee & PTAG_MASK) == PTAG_OBJECT, 1)) {
        const uint8_t *nf = cage + (uint32_t)slow_callee;
        uint64_t nhdr; memcpy(&nhdr, nf, 8);
        if (__builtin_expect(((uint32_t)nhdr & 0xffu) == CELL_NATIVE_FN, 1)) {
            uint32_t nbid = (uint32_t)(nhdr >> 32);
            if (__builtin_expect((nbid == 131u || nbid == 132u) && (slow_this & PTAG_MASK) == PTAG_OBJECT, 0)) {
                CallFrame *fnxt = NULL; const uint8_t *fcode = NULL; uint64_t fres = ETAG_UNDEFINED;
                int fk = ibex_try_fn_call_fast(vm, cage, fp, regs, ics, slow_ret_ip, slow_dst, slow_this, slow_args, slow_argc, nbid == 132u, &fnxt, &fcode, &fres);
                if (fk == 1) {
                    FuncExecMeta *ffm = &vm->funcs[fnxt->fn_id];
                    if (__builtin_expect(ffm->aot_fn != NULL, 0)) {
                        slow_aot_fn = ffm->aot_fn; slow_aot_nxt = fnxt; slow_aot_code = fcode;
                        goto L_call_aot_slow;
                    }
                    fp = fnxt; regs = fnxt->regs; ics = ffm->ics;
                    if (__builtin_expect(--budget == 0u, 0)) { REFILL_BUDGET_AT(fcode); }
                    NEXT_AT(fcode);
                } else if (fk == 2) {
                    regs[slow_dst] = fres;
                    NEXT_AT(slow_ret_ip);
                }
            } else {
                uint64_t nres = ETAG_UNDEFINED;
                if (ibex_try_call_native_fast(vm, cage, nbid, slow_this, slow_args, slow_argc, &nres)) {
                    regs[slow_dst] = nres;
                    NEXT_AT(slow_ret_ip);
                }
            }
        }
    }
    PREP_SLOW(); vm->fuel_budget_left = budget;
    uint64_t res = ibex_slow_call_native(vm, slow_callee, slow_this, slow_args, slow_argc);
    budget = vm->fuel_budget_left; CHECK_SLOW_STATUS();
    regs[slow_dst] = res; NEXT_AT(slow_ret_ip);
}
L_call_aot_slow: {
    uint64_t aot_ret = ETAG_UNDEFINED;
    int32_t st = ibex_dispatch_call_aot(vm, fp, slow_aot_nxt, slow_aot_code, slow_aot_fn, &budget, &aot_ret);
    if (__builtin_expect(st == DISPATCH_BUDGET, 0)) return DISPATCH_BUDGET;
    cage = vm->cage_base;
    if (__builtin_expect(st == DISPATCH_OK, 1)) {
        if (__builtin_expect((int32_t)slow_aot_nxt->mod_id < 0 && (aot_ret & PTAG_MASK) != PTAG_OBJECT, 0)) {
            aot_ret = slow_aot_nxt->this_val;
        }
        vm->fp = fp; regs[slow_aot_nxt->dst_reg] = aot_ret; NEXT_AT(slow_aot_nxt->saved_ip);
    }
    if (st == DISPATCH_THROW) HANDLE_THROW(vm->exception);
    vm->fp = fp; return st;
}
}
