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

#define TRY_CALL_CLOSURE(callee_v_, this_v_, ret_ip_, dst_, call_len_, allow_retry_, init_regs_) \
    do { \
        if (__builtin_expect(((callee_v_) & PTAG_MASK) == PTAG_OBJECT, 1)) { \
            uint64_t _cl_hdr; memcpy(&_cl_hdr, cage + (uint32_t)(callee_v_), 8); \
            if (__builtin_expect((uint8_t)_cl_hdr == CELL_CLOSURE, 1)) { \
                uint32_t _cl_mod; memcpy(&_cl_mod, cage + (uint32_t)(callee_v_) + 20, 4); \
                if (__builtin_expect(_cl_mod == vm->cur_module_id, 1)) { \
                    uint32_t _fn_id = (uint32_t)(_cl_hdr >> 32); \
                    FuncExecMeta *_fm = &vm->funcs[_fn_id]; \
                    const uint8_t *_code = _fm->code; \
                    if (__builtin_expect(_code == NULL, 0)) { \
                        if (allow_retry_) { slow_fn_id = _fn_id; goto L_verify_and_retry; } \
                        PREP_SLOW(); _code = ibex_slow_verify_fn(vm, _fn_id); \
                        if (!_code) return vm->status; cage = vm->cage_base; \
                    } \
                    CallFrame *_nxt = fp + 1; \
                    uint64_t *new_regs = regs + fp->num_regs; \
                    uint16_t nregs = _fm->num_regs; \
                    if (__builtin_expect((_nxt < vm->frames_end) & ((size_t)(vm->reg_stack_end - new_regs) >= (size_t)nregs), 1)) { \
                        init_regs_; \
                        _nxt->saved_ip = (ret_ip_); \
                        _nxt->saved_regs = regs; \
                        _nxt->saved_ics = ics; \
                        _nxt->regs = new_regs; \
                        _nxt->closure = (callee_v_); \
                        _nxt->this_val = (this_v_); \
                        uint64_t _fmeta = (uint64_t)_fn_id | ((uint64_t)nregs << 32) | ((uint64_t)(dst_) << 48) | ((uint64_t)(call_len_) << 56); \
                        memcpy(&_nxt->fn_id, &_fmeta, 8); \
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
        vm->fp = fp; regs[slow_aot_nxt->dst_reg] = aot_ret; NEXT_AT(slow_aot_nxt->saved_ip);
    }
    if (st == DISPATCH_THROW) HANDLE_THROW(vm->exception);
    vm->fp = fp; return st;
}
}
