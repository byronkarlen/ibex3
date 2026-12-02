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

#if defined(IBEX_USE_CGOTO) && (defined(__clang__) || defined(__GNUC__))
#  define OP_LABEL(code, name) L_##name:
#  define NEXT_AT(next_ip) do { ip = (next_ip); goto *jt[*ip]; } while (0)
#else
#  define IBEX_PORTABLE_SWITCH 1
#  define OP_LABEL(code, name) case code:
#  define NEXT_AT(next_ip) do { ip = (next_ip); continue; } while (0)
#endif

#define HANDLE_THROW(exc_val) \
    do { \
        vm->cur_ip = ip; \
        const uint8_t *_hip = ibex_slow_throw(vm, (exc_val)); \
        if (!_hip) return vm->status; \
        regs = vm->fp->regs; \
        ics = vm->funcs[vm->fp->fn_id].ics; \
        cage = vm->cage_base; \
        NEXT_AT(_hip); \
    } while (0)

#define CHECK_SLOW_STATUS() \
    do { \
        cage = vm->cage_base; \
        if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { \
            if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception); \
            return vm->status; \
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
#ifndef IBEX_PORTABLE_SWITCH
    static void *const jt[256] = {
        [0 ... 255] = &&L_invalid,
        [0x00] = &&L_ret,
        [0x01] = &&L_ret_undef,
        [0x02] = &&L_mov,
        [0x03] = &&L_load_undef,
        [0x04] = &&L_load_null,
        [0x05] = &&L_load_true,
        [0x06] = &&L_load_false,
        [0x07] = &&L_load_zero,
        [0x08] = &&L_load_i8,
        [0x09] = &&L_load_i32,
        [0x0A] = &&L_load_const_f64,
        [0x0B] = &&L_load_str,
        [0x0C] = &&L_load_global,
        [0x0D] = &&L_load_this,
        [0x10] = &&L_add,
        [0x11] = &&L_add_n,
        [0x12] = &&L_sub,
        [0x13] = &&L_sub,
        [0x14] = &&L_mul,
        [0x15] = &&L_mul,
        [0x16] = &&L_div,
        [0x17] = &&L_div,
        [0x18] = &&L_mod,
        [0x19] = &&L_neg,
        [0x1A] = &&L_bit_and,
        [0x1B] = &&L_bit_or,
        [0x1C] = &&L_bit_xor,
        [0x1D] = &&L_bit_not,
        [0x1E] = &&L_shl,
        [0x1F] = &&L_shr,
        [0x20] = &&L_ushr,
        [0x21] = &&L_not_op,
        [0x22] = &&L_typeof_op,
        [0x23] = &&L_add_i8_n,
        [0x24] = &&L_bit_and_i8_n,
        [0x28] = &&L_eq,
        [0x29] = &&L_neq,
        [0x2A] = &&L_strict_eq,
        [0x2B] = &&L_strict_neq,
        [0x2C] = &&L_lt,
        [0x2D] = &&L_le,
        [0x2E] = &&L_gt,
        [0x2F] = &&L_ge,
        [0x30] = &&L_jmp,
        [0x31] = &&L_jmp32,
        [0x32] = &&L_jtrue,
        [0x33] = &&L_jfalse,
        [0x34] = &&L_jless,
        [0x35] = &&L_jless,
        [0x36] = &&L_jle_n,
        [0x37] = &&L_jstrict_eq,
        [0x38] = &&L_jstrict_neq,
        [0x39] = &&L_inc_and_jless_n,
        [0x40] = &&L_new_object,
        [0x41] = &&L_new_object_buf,
        [0x42] = &&L_get_by_id,
        [0x43] = &&L_put_by_id,
        [0x44] = &&L_get_global_by_id,
        [0x45] = &&L_put_global_by_id,
        [0x46] = &&L_get_by_val,
        [0x47] = &&L_put_by_val,
        [0x48] = &&L_new_array,
        [0x49] = &&L_new_array_buf,
        [0x4A] = &&L_array_push,
        [0x4B] = &&L_get_length,
        [0x4C] = &&L_put_own_slot,
        [0x4D] = &&L_new_object_proto,
        [0x4E] = &&L_delete_by_id,
        [0x4F] = &&L_delete_by_val,
        [0x50] = &&L_new_closure,
        [0x51] = &&L_set_closure_upval,
        [0x52] = &&L_get_upval,
        [0x53] = &&L_new_cell,
        [0x54] = &&L_load_cell,
        [0x55] = &&L_store_cell,
        [0x56] = &&L_call,
        [0x57] = &&L_construct,
        [0x58] = &&L_call_builtin,
        [0x60] = &&L_throw_op,
        [0x61] = &&L_instanceof_op,
        [0x62] = &&L_in_op,
    };
    goto *jt[*ip];
#else
    for (;;) {
        switch (*ip) {
#endif

    OP_LABEL(0x00, ret) {
        uint64_t ret_v = regs[ip[1]];
        CallFrame *cur = vm->fp;
        if (__builtin_expect(cur == vm->entry_fp, 0)) {
            vm->return_val = ret_v;
            return DISPATCH_OK;
        }
        const uint8_t *nip = cur->saved_ip;
        uint64_t *pregs = cur->saved_regs;
        Pic4 *pics = cur->saved_ics;
        pregs[cur->dst_reg] = ret_v;
        vm->fp = cur - 1;
        regs = pregs;
        ics = pics;
        NEXT_AT(nip);
    }

    OP_LABEL(0x01, ret_undef) {
        CallFrame *cur = vm->fp;
        if (__builtin_expect(cur == vm->entry_fp, 0)) {
            vm->return_val = ETAG_UNDEFINED;
            return DISPATCH_OK;
        }
        const uint8_t *nip = cur->saved_ip;
        uint64_t *pregs = cur->saved_regs;
        Pic4 *pics = cur->saved_ics;
        pregs[cur->dst_reg] = ETAG_UNDEFINED;
        vm->fp = cur - 1;
        regs = pregs;
        ics = pics;
        NEXT_AT(nip);
    }

    OP_LABEL(0x02, mov) { regs[ip[1]] = regs[ip[2]]; NEXT_AT(ip + 3); }
    OP_LABEL(0x03, load_undef) { regs[ip[1]] = ETAG_UNDEFINED; NEXT_AT(ip + 2); }
    OP_LABEL(0x04, load_null) { regs[ip[1]] = ETAG_NULL; NEXT_AT(ip + 2); }
    OP_LABEL(0x05, load_true) { regs[ip[1]] = ETAG_TRUE; NEXT_AT(ip + 2); }
    OP_LABEL(0x06, load_false) { regs[ip[1]] = ETAG_FALSE; NEXT_AT(ip + 2); }
    OP_LABEL(0x07, load_zero) { regs[ip[1]] = 0; NEXT_AT(ip + 2); }
    OP_LABEL(0x08, load_i8) {
        double d = (double)(int8_t)ip[2];
        uint64_t u; memcpy(&u, &d, 8);
        regs[ip[1]] = u;
        NEXT_AT(ip + 3);
    }
    OP_LABEL(0x09, load_i32) {
        double d = (double)rd_i32(ip + 2);
        uint64_t u; memcpy(&u, &d, 8);
        regs[ip[1]] = u;
        NEXT_AT(ip + 6);
    }
    OP_LABEL(0x0A, load_const_f64) {
        regs[ip[1]] = f64_to_u64(vm->consts[rd_u16(ip + 2)]);
        NEXT_AT(ip + 4);
    }
    OP_LABEL(0x0B, load_str) {
        vm->cur_ip = ip;
        uint64_t r = ibex_slow_load_str(vm, rd_u32(ip + 2));
        CHECK_SLOW_STATUS();
        regs[ip[1]] = r;
        NEXT_AT(ip + 6);
    }
    OP_LABEL(0x0C, load_global) {
        regs[ip[1]] = PTAG_OBJECT | (uint64_t)vm->global_obj;
        NEXT_AT(ip + 2);
    }
    OP_LABEL(0x0D, load_this) {
        regs[ip[1]] = vm->fp->this_val;
        NEXT_AT(ip + 2);
    }

    OP_LABEL(0x10, add) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        if (__builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)) {
            regs[ip[1]] = f64_to_u64(u64_to_f64(a) + u64_to_f64(b));
            NEXT_AT(ip + 4);
        }
        /* Inline nursery short 1-byte ASCII concat with lazy hash = 0! */
        if (((a & PTAG_MASK) == PTAG_STRING) & ((b & PTAG_MASK) == PTAG_STRING) & !vm->gc_stress) {
            uint8_t *pa = cage + (uint32_t)a;
            uint8_t *pb = cage + (uint32_t)b;
            uint32_t ma, mb;
            memcpy(&ma, pa, 4);
            memcpy(&mb, pb, 4);
            if ((ma & 0x05ffu) == CELL_STRING_INLINE && (mb & 0x05ffu) == CELL_STRING_INLINE) {
                uint32_t la, lb;
                memcpy(&la, pa + 12, 4);
                memcpy(&lb, pb + 12, 4);
                uint32_t total = la + lb;
                uint32_t sz = (16u + total + 7u) & ~7u;
                if (total <= 64u && vm->nursery_ptr + sz <= vm->nursery_end) {
                    uint32_t off = vm->nursery_ptr;
                    vm->nursery_ptr = off + sz;
                    uint8_t *dst = cage + off;
                    uint32_t hdr_meta = CELL_STRING_INLINE;
                    uint32_t zero_hash = 0u;
                    memcpy(dst, &hdr_meta, 4);
                    memcpy(dst + 4, &total, 4);
                    memcpy(dst + 8, &zero_hash, 4);
                    memcpy(dst + 12, &total, 4);
                    uint8_t *out = dst + 16;
                    const uint8_t *sa = pa + 16;
                    const uint8_t *sb = pb + 16;
                    /* Inline byte copy without calling libc memcpy@PLT! */
#if defined(__clang__)
#pragma clang loop vectorize(disable) unroll(disable)
#endif
                    for (uint32_t _i = 0; _i < la; _i++) out[_i] = sa[_i];
#if defined(__clang__)
#pragma clang loop vectorize(disable) unroll(disable)
#endif
                    for (uint32_t _i = 0; _i < lb; _i++) out[la + _i] = sb[_i];
                    regs[ip[1]] = PTAG_STRING | (uint64_t)off;
                    NEXT_AT(ip + 4);
                }
            }
        }
        vm->cur_ip = ip;
        uint64_t r = ibex_slow_add(vm, a, b);
        CHECK_SLOW_STATUS();
        regs[ip[1]] = r;
        NEXT_AT(ip + 4);
    }

    OP_LABEL(0x11, add_n) {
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

#ifdef IBEX_PORTABLE_SWITCH
    case 0x13:
#endif
    OP_LABEL(0x12, sub) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        double da = __builtin_expect(a < FIRST_TAG_BITS, 1) ? u64_to_f64(a) : ibex_slow_to_number(vm, a);
        double db = __builtin_expect(b < FIRST_TAG_BITS, 1) ? u64_to_f64(b) : ibex_slow_to_number(vm, b);
        regs[ip[1]] = f64_to_u64(da - db);
        NEXT_AT(ip + 4);
    }

#ifdef IBEX_PORTABLE_SWITCH
    case 0x15:
#endif
    OP_LABEL(0x14, mul) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        double da = __builtin_expect(a < FIRST_TAG_BITS, 1) ? u64_to_f64(a) : ibex_slow_to_number(vm, a);
        double db = __builtin_expect(b < FIRST_TAG_BITS, 1) ? u64_to_f64(b) : ibex_slow_to_number(vm, b);
        regs[ip[1]] = f64_to_u64(da * db);
        NEXT_AT(ip + 4);
    }

#ifdef IBEX_PORTABLE_SWITCH
    case 0x17:
#endif
    OP_LABEL(0x16, div) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        double da = __builtin_expect(a < FIRST_TAG_BITS, 1) ? u64_to_f64(a) : ibex_slow_to_number(vm, a);
        double db = __builtin_expect(b < FIRST_TAG_BITS, 1) ? u64_to_f64(b) : ibex_slow_to_number(vm, b);
        regs[ip[1]] = f64_to_u64(da / db);
        NEXT_AT(ip + 4);
    }

    OP_LABEL(0x18, mod) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        double da = __builtin_expect(a < FIRST_TAG_BITS, 1) ? u64_to_f64(a) : ibex_slow_to_number(vm, a);
        double db = __builtin_expect(b < FIRST_TAG_BITS, 1) ? u64_to_f64(b) : ibex_slow_to_number(vm, b);
        regs[ip[1]] = f64_to_u64(fmod(da, db));
        NEXT_AT(ip + 4);
    }
    OP_LABEL(0x19, neg) {
        uint64_t a = regs[ip[2]];
        double da = __builtin_expect(a < FIRST_TAG_BITS, 1) ? u64_to_f64(a) : ibex_slow_to_number(vm, a);
        regs[ip[1]] = f64_to_u64(-da);
        NEXT_AT(ip + 3);
    }
    OP_LABEL(0x1A, bit_and) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        int32_t ia = js_to_i32((a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a));
        int32_t ib = js_to_i32((b < FIRST_TAG_BITS) ? u64_to_f64(b) : ibex_slow_to_number(vm, b));
        regs[ip[1]] = f64_to_u64((double)(ia & ib));
        NEXT_AT(ip + 4);
    }
    OP_LABEL(0x1B, bit_or) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        int32_t ia = js_to_i32((a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a));
        int32_t ib = js_to_i32((b < FIRST_TAG_BITS) ? u64_to_f64(b) : ibex_slow_to_number(vm, b));
        regs[ip[1]] = f64_to_u64((double)(ia | ib));
        NEXT_AT(ip + 4);
    }
    OP_LABEL(0x1C, bit_xor) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        int32_t ia = js_to_i32((a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a));
        int32_t ib = js_to_i32((b < FIRST_TAG_BITS) ? u64_to_f64(b) : ibex_slow_to_number(vm, b));
        regs[ip[1]] = f64_to_u64((double)(ia ^ ib));
        NEXT_AT(ip + 4);
    }
    OP_LABEL(0x1D, bit_not) {
        uint64_t a = regs[ip[2]];
        int32_t ia = js_to_i32((a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a));
        regs[ip[1]] = f64_to_u64((double)(~ia));
        NEXT_AT(ip + 3);
    }
    OP_LABEL(0x1E, shl) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        int32_t ia = js_to_i32((a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a));
        uint32_t ub = (uint32_t)js_to_i32((b < FIRST_TAG_BITS) ? u64_to_f64(b) : ibex_slow_to_number(vm, b)) & 31u;
        regs[ip[1]] = f64_to_u64((double)(int32_t)((uint32_t)ia << ub));
        NEXT_AT(ip + 4);
    }
    OP_LABEL(0x1F, shr) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        int32_t ia = js_to_i32((a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a));
        uint32_t ub = (uint32_t)js_to_i32((b < FIRST_TAG_BITS) ? u64_to_f64(b) : ibex_slow_to_number(vm, b)) & 31u;
        regs[ip[1]] = f64_to_u64((double)(ia >> ub));
        NEXT_AT(ip + 4);
    }
    OP_LABEL(0x20, ushr) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        uint32_t ua = (uint32_t)js_to_i32((a < FIRST_TAG_BITS) ? u64_to_f64(a) : ibex_slow_to_number(vm, a));
        uint32_t ub = (uint32_t)js_to_i32((b < FIRST_TAG_BITS) ? u64_to_f64(b) : ibex_slow_to_number(vm, b)) & 31u;
        regs[ip[1]] = f64_to_u64((double)(ua >> ub));
        NEXT_AT(ip + 4);
    }
    OP_LABEL(0x21, not_op) {
        regs[ip[1]] = inline_truthy(vm, cage, regs[ip[2]]) ? ETAG_FALSE : ETAG_TRUE;
        NEXT_AT(ip + 3);
    }
    OP_LABEL(0x22, typeof_op) {
        uint64_t v = regs[ip[2]];
        uint32_t sid;
        if (v < FIRST_TAG_BITS) sid = vm->typeof_strs[3];
        else if ((v & PTAG_MASK) == PTAG_STRING) sid = vm->typeof_strs[4];
        else if ((v & ETAG_MASK) == ETAG_BOOL) sid = vm->typeof_strs[2];
        else if (v == ETAG_UNDEFINED || v == ETAG_EMPTY) sid = vm->typeof_strs[0];
        else if (v == ETAG_NULL) sid = vm->typeof_strs[1];
        else if ((v & PTAG_MASK) == PTAG_OBJECT) {
            uint32_t meta; memcpy(&meta, cage + (uint32_t)v, 4);
            uint32_t k = meta & 0xffu;
            sid = (k == CELL_CLOSURE || k == CELL_NATIVE_FN) ? vm->typeof_strs[7] : vm->typeof_strs[1];
        } else if ((v & ETAG_MASK) == ETAG_SYMBOL) sid = vm->typeof_strs[5];
        else if ((v & PTAG_MASK) == PTAG_BIGINT) sid = vm->typeof_strs[6];
        else sid = vm->typeof_strs[1];
        regs[ip[1]] = PTAG_STRING | (uint64_t)sid;
        NEXT_AT(ip + 3);
    }
    OP_LABEL(0x23, add_i8_n) {
        uint64_t a = regs[ip[2]];
        double da = __builtin_expect(a < FIRST_TAG_BITS, 1) ? u64_to_f64(a) : ibex_slow_to_number(vm, a);
        regs[ip[1]] = f64_to_u64(da + (double)(int8_t)ip[3]);
        NEXT_AT(ip + 4);
    }
    OP_LABEL(0x24, bit_and_i8_n) {
        uint64_t a = regs[ip[2]];
        int32_t ia = __builtin_expect(a < FIRST_TAG_BITS, 1) ? (int32_t)u64_to_f64(a) : js_to_i32(ibex_slow_to_number(vm, a));
        regs[ip[1]] = f64_to_u64((double)(ia & (int32_t)(int8_t)ip[3]));
        NEXT_AT(ip + 4);
    }

    OP_LABEL(0x28, eq) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        uint32_t r = ((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS))
            ? (uint32_t)(u64_to_f64(a) == u64_to_f64(b))
            : ibex_slow_abstract_eq(vm, a, b);
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + 4);
    }
    OP_LABEL(0x29, neq) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        uint32_t r = ((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS))
            ? (uint32_t)(u64_to_f64(a) != u64_to_f64(b))
            : (ibex_slow_abstract_eq(vm, a, b) ^ 1u);
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + 4);
    }
    OP_LABEL(0x2A, strict_eq) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        uint32_t r;
        if ((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS)) r = (uint32_t)(u64_to_f64(a) == u64_to_f64(b));
        else if (a == b) r = 1u;
        else if ((((a & PTAG_MASK) == PTAG_STRING) & ((b & PTAG_MASK) == PTAG_STRING))
              || (((a & PTAG_MASK) == PTAG_BIGINT) & ((b & PTAG_MASK) == PTAG_BIGINT))) r = ibex_slow_strict_eq(vm, a, b);
        else r = 0u;
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + 4);
    }
    OP_LABEL(0x2B, strict_neq) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        uint32_t r;
        if ((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS)) r = (uint32_t)(u64_to_f64(a) != u64_to_f64(b));
        else if (a == b) r = 0u;
        else if ((((a & PTAG_MASK) == PTAG_STRING) & ((b & PTAG_MASK) == PTAG_STRING))
              || (((a & PTAG_MASK) == PTAG_BIGINT) & ((b & PTAG_MASK) == PTAG_BIGINT))) r = ibex_slow_strict_eq(vm, a, b) ^ 1u;
        else r = 1u;
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + 4);
    }
    OP_LABEL(0x2C, lt) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        uint32_t r = __builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)
            ? (uint32_t)(u64_to_f64(a) < u64_to_f64(b))
            : ibex_slow_lt(vm, a, b);
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + 4);
    }
    OP_LABEL(0x2D, le) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        uint32_t r = __builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)
            ? (uint32_t)(u64_to_f64(a) <= u64_to_f64(b))
            : ibex_slow_le(vm, a, b);
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + 4);
    }
    OP_LABEL(0x2E, gt) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        uint32_t r = __builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)
            ? (uint32_t)(u64_to_f64(a) > u64_to_f64(b))
            : ibex_slow_lt(vm, b, a);
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + 4);
    }
    OP_LABEL(0x2F, ge) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        uint32_t r = __builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)
            ? (uint32_t)(u64_to_f64(a) >= u64_to_f64(b))
            : ibex_slow_le(vm, b, a);
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + 4);
    }

    OP_LABEL(0x30, jmp) {
        int16_t rel = rd_i16(ip + 1);
        if (rel < 0 && __builtin_expect(--budget == 0u, 0)) {
            budget = ibex_slow_budget(vm);
            if (budget == 0u) return vm->status;
        }
        NEXT_AT(ip + rel);
    }
    OP_LABEL(0x31, jmp32) {
        int32_t rel = rd_i32(ip + 1);
        if (rel < 0 && __builtin_expect(--budget == 0u, 0)) {
            budget = ibex_slow_budget(vm);
            if (budget == 0u) return vm->status;
        }
        NEXT_AT(ip + rel);
    }
    OP_LABEL(0x32, jtrue) {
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
    OP_LABEL(0x33, jfalse) {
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
#ifdef IBEX_PORTABLE_SWITCH
    case 0x35:
#endif
    OP_LABEL(0x34, jless) {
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
    OP_LABEL(0x36, jle_n) {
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
    OP_LABEL(0x37, jstrict_eq) {
        uint64_t a = regs[ip[1]], b = regs[ip[2]];
        uint32_t eq;
        if ((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS)) eq = (uint32_t)(u64_to_f64(a) == u64_to_f64(b));
        else if (a == b) eq = 1u;
        else if ((((a & PTAG_MASK) == PTAG_STRING) & ((b & PTAG_MASK) == PTAG_STRING))
              || (((a & PTAG_MASK) == PTAG_BIGINT) & ((b & PTAG_MASK) == PTAG_BIGINT))) eq = ibex_slow_strict_eq(vm, a, b);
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
    OP_LABEL(0x38, jstrict_neq) {
        uint64_t a = regs[ip[1]], b = regs[ip[2]];
        uint32_t eq;
        if ((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS)) eq = (uint32_t)(u64_to_f64(a) == u64_to_f64(b));
        else if (a == b) eq = 1u;
        else if ((((a & PTAG_MASK) == PTAG_STRING) & ((b & PTAG_MASK) == PTAG_STRING))
              || (((a & PTAG_MASK) == PTAG_BIGINT) & ((b & PTAG_MASK) == PTAG_BIGINT))) eq = ibex_slow_strict_eq(vm, a, b);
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
    OP_LABEL(0x39, inc_and_jless_n) {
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

    OP_LABEL(0x40, new_object) {
        uint8_t dst = ip[1];
        uint16_t cap = ip[2] < 4 ? 4 : ip[2];
        uint32_t sz = (16u + (uint32_t)cap * 4u + 7u) & ~7u;
        if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + sz <= vm->nursery_end, 1)) {
            uint32_t off = vm->nursery_ptr;
            vm->nursery_ptr = off + sz;
            uint8_t *p = cage + off;
            uint32_t meta = CELL_OBJECT | ((uint32_t)cap << 16);
            uint32_t sh = vm->empty_shape_id;
            uint32_t zero = 0u;
            uint32_t proto = vm->object_proto;
            memcpy(p, &meta, 4);
            memcpy(p + 4, &sh, 4);
            memcpy(p + 8, &zero, 4);
            memcpy(p + 12, &proto, 4);
            uint32_t *slots = (uint32_t *)(p + 16);
            for (uint16_t _i = 0; _i < cap; _i++) slots[_i] = SV_EMPTY;
            regs[dst] = PTAG_OBJECT | (uint64_t)off;
            NEXT_AT(ip + 3);
        }
        vm->cur_ip = ip;
        uint64_t r = ibex_slow_new_object(vm, cap);
        CHECK_SLOW_STATUS();
        regs[dst] = r;
        NEXT_AT(ip + 3);
    }

    OP_LABEL(0x41, new_object_buf) {
        uint8_t dst = ip[1];
        uint16_t tid = rd_u16(ip + 2);
        ObjTmplEntry *te = &vm->obj_tmpls[tid];
        if (__builtin_expect(!vm->gc_stress && te->ready && vm->nursery_ptr + te->alloc_bytes <= vm->nursery_end, 1)) {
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
            /* Inline word copy (zero libc memcpy@PLT calls!) — te->slots is pre-padded to inline_cap. */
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
            regs[dst] = PTAG_OBJECT | (uint64_t)off;
            NEXT_AT(ip + 4);
        }
        vm->cur_ip = ip;
        uint64_t r = ibex_slow_new_object_buf(vm, tid);
        CHECK_SLOW_STATUS();
        regs[dst] = r;
        NEXT_AT(ip + 4);
    }

    OP_LABEL(0x42, get_by_id) {
        uint8_t dst = ip[1], obj_r = ip[2];
        uint64_t ov = regs[obj_r];
        if (__builtin_expect((ov & PTAG_MASK) == PTAG_OBJECT, 1)) {
            uint8_t *obj = cage + (uint32_t)ov;
            uint32_t meta; memcpy(&meta, obj, 4);
            if (__builtin_expect((meta & 0xffu) == CELL_OBJECT, 1)) {
                uint32_t sh; memcpy(&sh, obj + 4, 4);
                Pic4 *pic = &ics[ip[5]];
                for (int _k = 0; _k < 4; _k++) {
                    if (pic->entries[_k].shape_id == sh) {
                        uint32_t ke = pic->entries[_k].kind_epoch;
                        uint32_t kind = ke & 0xffu;
                        if (__builtin_expect(kind == PIC_OWN_INLINE, 1)) {
                            uint32_t sv; memcpy(&sv, obj + 16 + pic->entries[_k].slot * 4u, 4);
                            regs[dst] = unpack_sv(cage, sv);
                            NEXT_AT(ip + 6);
                        } else if (kind == PIC_OWN_OVERFLOW) {
                            uint32_t ov_off; memcpy(&ov_off, obj + 8, 4);
                            uint32_t sv; memcpy(&sv, cage + ov_off + 16 + pic->entries[_k].slot * 4u, 4);
                            regs[dst] = unpack_sv(cage, sv);
                            NEXT_AT(ip + 6);
                        } else if (kind == PIC_PROTO_INLINE && (ke >> 8) == vm->proto_epoch) {
                            uint8_t *holder = cage + pic->entries[_k].aux_u32;
                            uint32_t sv; memcpy(&sv, holder + 16 + pic->entries[_k].slot * 4u, 4);
                            regs[dst] = unpack_sv(cage, sv);
                            NEXT_AT(ip + 6);
                        } else if (kind == PIC_ABSENT && (ke >> 8) == vm->proto_epoch) {
                            regs[dst] = ETAG_UNDEFINED;
                            NEXT_AT(ip + 6);
                        }
                        break;
                    }
                }
            }
        }
        vm->cur_ip = ip;
        uint64_t r = ibex_slow_get_by_id(vm, ov, rd_u16(ip + 3), &ics[ip[5]]);
        CHECK_SLOW_STATUS();
        regs[dst] = r;
        NEXT_AT(ip + 6);
    }

    OP_LABEL(0x43, put_by_id) {
        uint8_t obj_r = ip[1], val_r = ip[2];
        uint64_t ov = regs[obj_r];
        uint64_t vv = regs[val_r];
        if (__builtin_expect((ov & PTAG_MASK) == PTAG_OBJECT, 1)) {
            uint32_t obj_off = (uint32_t)ov;
            uint8_t *obj = cage + obj_off;
            uint32_t meta; memcpy(&meta, obj, 4);
            if (__builtin_expect((meta & 0xffu) == CELL_OBJECT, 1)) {
                uint32_t sh; memcpy(&sh, obj + 4, 4);
                Pic4 *pic = &ics[ip[5]];
                for (int _k = 0; _k < 4; _k++) {
                    if (pic->entries[_k].shape_id == sh) {
                        uint32_t kind = pic->entries[_k].kind_epoch & 0xffu;
                        if (kind == PIC_OWN_INLINE) {
                            uint32_t sv = pack_sv(vm, &cage, vv);
                            if (__builtin_expect(vm->status != DISPATCH_OK, 0)) return vm->status;
                            obj_off = (uint32_t)regs[obj_r];
                            memcpy(cage + obj_off + 16 + pic->entries[_k].slot * 4u, &sv, 4);
                            check_write_barrier(vm, cage, obj_off, sv);
                            NEXT_AT(ip + 6);
                        } else if (kind == PIC_ADD_INLINE) {
                            uint32_t sv = pack_sv(vm, &cage, vv);
                            if (__builtin_expect(vm->status != DISPATCH_OK, 0)) return vm->status;
                            obj_off = (uint32_t)regs[obj_r];
                            uint8_t *obj2 = cage + obj_off;
                            uint32_t new_sh = pic->entries[_k].aux_u32;
                            memcpy(obj2 + 16 + pic->entries[_k].slot * 4u, &sv, 4);
                            memcpy(obj2 + 4, &new_sh, 4);
                            check_write_barrier(vm, cage, obj_off, sv);
                            NEXT_AT(ip + 6);
                        }
                        break;
                    }
                }
            }
        }
        vm->cur_ip = ip;
        int32_t err = ibex_slow_put_by_id(vm, ov, vv, rd_u16(ip + 3), &ics[ip[5]]);
        cage = vm->cage_base;
        if (__builtin_expect(err != 0, 0)) {
            if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception);
            return vm->status;
        }
        NEXT_AT(ip + 6);
    }

    OP_LABEL(0x44, get_global_by_id) {
        uint8_t dst = ip[1];
        uint32_t g_off = vm->global_obj;
        uint8_t *gobj = cage + g_off;
        uint32_t sh; memcpy(&sh, gobj + 4, 4);
        Pic4 *pic = &ics[ip[4]];
        if (__builtin_expect(pic->entries[0].shape_id == sh, 1)) {
            uint32_t kind = pic->entries[0].kind_epoch & 0xffu;
            if (__builtin_expect(kind == PIC_OWN_INLINE, 1)) {
                uint32_t sv; memcpy(&sv, gobj + 16 + pic->entries[0].slot * 4u, 4);
                regs[dst] = unpack_sv(cage, sv);
                NEXT_AT(ip + 5);
            } else if (kind == PIC_OWN_OVERFLOW) {
                uint32_t ov_off; memcpy(&ov_off, gobj + 8, 4);
                uint32_t sv; memcpy(&sv, cage + ov_off + 16 + pic->entries[0].slot * 4u, 4);
                regs[dst] = unpack_sv(cage, sv);
                NEXT_AT(ip + 5);
            }
        }
        vm->cur_ip = ip;
        pic->entries[0].shape_id = 0;
        uint64_t r = ibex_slow_get_by_id(vm, PTAG_OBJECT | (uint64_t)g_off, rd_u16(ip + 2), pic);
        CHECK_SLOW_STATUS();
        regs[dst] = r;
        NEXT_AT(ip + 5);
    }

    OP_LABEL(0x45, put_global_by_id) {
        uint8_t val_r = ip[1];
        uint64_t vv = regs[val_r];
        uint32_t g_off = vm->global_obj;
        uint8_t *gobj = cage + g_off;
        uint32_t sh; memcpy(&sh, gobj + 4, 4);
        Pic4 *pic = &ics[ip[4]];
        if (__builtin_expect(pic->entries[0].shape_id == sh, 1)) {
            uint32_t kind = pic->entries[0].kind_epoch & 0xffu;
            if (__builtin_expect(kind == PIC_OWN_INLINE, 1)) {
                uint32_t sv = pack_sv(vm, &cage, vv);
                if (__builtin_expect(vm->status != DISPATCH_OK, 0)) return vm->status;
                g_off = vm->global_obj;
                memcpy(cage + g_off + 16 + pic->entries[0].slot * 4u, &sv, 4);
                check_write_barrier(vm, cage, g_off, sv);
                NEXT_AT(ip + 5);
            } else if (kind == PIC_OWN_OVERFLOW) {
                uint32_t sv = pack_sv(vm, &cage, vv);
                if (__builtin_expect(vm->status != DISPATCH_OK, 0)) return vm->status;
                g_off = vm->global_obj;
                uint32_t ov_off; memcpy(&ov_off, cage + g_off + 8, 4);
                memcpy(cage + ov_off + 16 + pic->entries[0].slot * 4u, &sv, 4);
                check_write_barrier(vm, cage, ov_off, sv);
                NEXT_AT(ip + 5);
            }
        }
        vm->cur_ip = ip;
        pic->entries[0].shape_id = 0;
        int32_t err = ibex_slow_put_by_id(vm, PTAG_OBJECT | (uint64_t)g_off, vv, rd_u16(ip + 2), pic);
        cage = vm->cage_base;
        if (__builtin_expect(err != 0, 0)) {
            if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception);
            return vm->status;
        }
        NEXT_AT(ip + 5);
    }

    OP_LABEL(0x46, get_by_val) {
        uint8_t dst = ip[1], obj_r = ip[2], key_r = ip[3];
        uint64_t ov = regs[obj_r], kv = regs[key_r];
        if (__builtin_expect(((ov & PTAG_MASK) == PTAG_OBJECT) & (kv < FIRST_TAG_BITS), 1)) {
            uint8_t *obj = cage + (uint32_t)ov;
            uint32_t meta; memcpy(&meta, obj, 4);
            uint32_t kind = meta & 0xffu;
            double kd = u64_to_f64(kv);
            uint32_t idx = (uint32_t)kd;
            if (__builtin_expect((double)idx == kd, 1)) {
                uint32_t len; memcpy(&len, obj + 4, 4);
                if (kind == CELL_ARRAY && idx < len) {
                    uint32_t st_off; memcpy(&st_off, obj + 12, 4);
                    uint16_t ek = (uint16_t)(meta >> 16);
                    if (ek == 0u) {
                        double dv; memcpy(&dv, cage + st_off + 16 + (size_t)idx * 8u, 8);
                        regs[dst] = f64_to_u64(dv);
                        NEXT_AT(ip + 4);
                    } else {
                        uint32_t sv; memcpy(&sv, cage + st_off + 16 + (size_t)idx * 4u, 4);
                        regs[dst] = (sv == SV_EMPTY) ? ETAG_UNDEFINED : unpack_sv(cage, sv);
                        NEXT_AT(ip + 4);
                    }
                } else if (kind == CELL_TYPED_ARRAY && idx < len) {
                    uint16_t tk = (uint16_t)(meta >> 16);
                    uint8_t *dp; memcpy(&dp, obj + 24, 8);
                    if (tk == 0u) {
                        regs[dst] = f64_to_u64((double)dp[idx]);
                        NEXT_AT(ip + 4);
                    } else if (tk == 5u) {
                        int32_t iv; memcpy(&iv, dp + (size_t)idx * 4u, 4);
                        regs[dst] = f64_to_u64((double)iv);
                        NEXT_AT(ip + 4);
                    } else if (tk == 8u) {
                        double dv; memcpy(&dv, dp + (size_t)idx * 8u, 8);
                        regs[dst] = f64_to_u64(dv);
                        NEXT_AT(ip + 4);
                    }
                }
            }
        }
        vm->cur_ip = ip;
        uint64_t r = ibex_slow_get_by_val(vm, ov, kv);
        CHECK_SLOW_STATUS();
        regs[dst] = r;
        NEXT_AT(ip + 4);
    }

    OP_LABEL(0x47, put_by_val) {
        uint8_t obj_r = ip[1], key_r = ip[2], val_r = ip[3];
        uint64_t ov = regs[obj_r], kv = regs[key_r], vv = regs[val_r];
        if (__builtin_expect(((ov & PTAG_MASK) == PTAG_OBJECT) & (kv < FIRST_TAG_BITS), 1)) {
            uint8_t *obj = cage + (uint32_t)ov;
            uint32_t meta; memcpy(&meta, obj, 4);
            uint32_t kind = meta & 0xffu;
            double kd = u64_to_f64(kv);
            uint32_t idx = (uint32_t)kd;
            if (__builtin_expect((double)idx == kd, 1)) {
                uint32_t len; memcpy(&len, obj + 4, 4);
                if (kind == CELL_TYPED_ARRAY && idx < len && (meta >> 16) == 0u && vv < FIRST_TAG_BITS) {
                    uint8_t *dp; memcpy(&dp, obj + 24, 8);
                    dp[idx] = (uint8_t)(int32_t)u64_to_f64(vv);
                    NEXT_AT(ip + 4);
                } else if (kind == CELL_ARRAY && idx < len) {
                    uint32_t st_off; memcpy(&st_off, obj + 12, 4);
                    uint16_t ek = (uint16_t)(meta >> 16);
                    if (ek == 0u && vv < FIRST_TAG_BITS) {
                        uint32_t da_len; memcpy(&da_len, cage + st_off + 8, 4);
                        if (idx < da_len) {
                            double dv = u64_to_f64(vv);
                            memcpy(cage + st_off + 16 + (size_t)idx * 8u, &dv, 8);
                            NEXT_AT(ip + 4);
                        }
                    } else if (ek != 0u) {
                        uint32_t sv_cap, sv_len;
                        memcpy(&sv_cap, cage + st_off + 4, 4);
                        memcpy(&sv_len, cage + st_off + 8, 4);
                        if (idx < sv_cap) {
                            uint32_t sv = pack_sv(vm, &cage, vv);
                            if (__builtin_expect(vm->status != DISPATCH_OK, 0)) return vm->status;
                            uint8_t *obj2 = cage + (uint32_t)regs[obj_r];
                            memcpy(&st_off, obj2 + 12, 4);
                            uint8_t *sva = cage + st_off;
                            memcpy(sva + 16 + (size_t)idx * 4u, &sv, 4);
                            if (idx >= sv_len) { uint32_t nl = idx + 1u; memcpy(sva + 8, &nl, 4); }
                            check_write_barrier(vm, cage, st_off, sv);
                            NEXT_AT(ip + 4);
                        }
                    }
                }
            }
        }
        vm->cur_ip = ip;
        int32_t err = ibex_slow_put_by_val(vm, ov, kv, vv);
        cage = vm->cage_base;
        if (__builtin_expect(err != 0, 0)) {
            if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception);
            return vm->status;
        }
        NEXT_AT(ip + 4);
    }

    OP_LABEL(0x48, new_array) {
        uint8_t dst = ip[1];
        uint32_t cap = rd_u16(ip + 2);
        if (cap < 4u) cap = 4u;
        uint32_t da_sz = (16u + cap * 8u + 7u) & ~7u;
        uint32_t total_sz = da_sz + 24u;
        if (__builtin_expect(!vm->gc_stress && cap <= 64u && vm->nursery_ptr + total_sz <= vm->nursery_end, 1)) {
            uint32_t da_off = vm->nursery_ptr;
            uint32_t arr_off = da_off + da_sz;
            vm->nursery_ptr = arr_off + 24u;
            uint8_t *da = cage + da_off;
            uint32_t da_meta = CELL_DOUBLE_ARRAY;
            uint32_t zero = 0u;
            memcpy(da, &da_meta, 4);
            memcpy(da + 4, &cap, 4);
            memcpy(da + 8, &zero, 4);
            memcpy(da + 12, &zero, 4);
            uint8_t *ar = cage + arr_off;
            uint32_t ar_meta = CELL_ARRAY;
            uint32_t aproto = vm->array_proto;
            uint32_t esh = vm->empty_shape_id;
            memcpy(ar, &ar_meta, 4);
            memcpy(ar + 4, &zero, 4);
            memcpy(ar + 8, &aproto, 4);
            memcpy(ar + 12, &da_off, 4);
            memcpy(ar + 16, &zero, 4);
            memcpy(ar + 20, &esh, 4);
            regs[dst] = PTAG_OBJECT | (uint64_t)arr_off;
            NEXT_AT(ip + 4);
        }
        vm->cur_ip = ip;
        uint64_t r = ibex_slow_new_array(vm, cap);
        CHECK_SLOW_STATUS();
        regs[dst] = r;
        NEXT_AT(ip + 4);
    }

    OP_LABEL(0x49, new_array_buf) {
        vm->cur_ip = ip;
        uint64_t r = ibex_slow_new_array_buf(vm, rd_u16(ip + 2));
        CHECK_SLOW_STATUS();
        regs[ip[1]] = r;
        NEXT_AT(ip + 4);
    }

    OP_LABEL(0x4A, array_push) {
        uint64_t av = regs[ip[1]], vv = regs[ip[2]];
        if (__builtin_expect((av & PTAG_MASK) == PTAG_OBJECT, 1)) {
            uint32_t arr_off = (uint32_t)av;
            uint8_t *ar = cage + arr_off;
            uint32_t meta; memcpy(&meta, ar, 4);
            if (__builtin_expect((meta & 0xffu) == CELL_ARRAY, 1)) {
                uint32_t len, st_off;
                memcpy(&len, ar + 4, 4);
                memcpy(&st_off, ar + 12, 4);
                uint16_t ek = (uint16_t)(meta >> 16);
                if (ek == 0u && vv < FIRST_TAG_BITS) {
                    uint8_t *da = cage + st_off;
                    uint32_t cap; memcpy(&cap, da + 4, 4);
                    if (__builtin_expect(len < cap, 1)) {
                        double d = u64_to_f64(vv);
                        uint32_t nlen = len + 1u;
                        memcpy(da + 16 + (size_t)len * 8u, &d, 8);
                        memcpy(da + 8, &nlen, 4);
                        memcpy(ar + 4, &nlen, 4);
                        NEXT_AT(ip + 3);
                    }
                } else if (ek != 0u) {
                    uint8_t *sva = cage + st_off;
                    uint32_t cap; memcpy(&cap, sva + 4, 4);
                    if (__builtin_expect(len < cap, 1)) {
                        uint32_t sv = pack_sv(vm, &cage, vv);
                        if (__builtin_expect(vm->status != DISPATCH_OK, 0)) return vm->status;
                        arr_off = (uint32_t)regs[ip[1]];
                        ar = cage + arr_off;
                        memcpy(&st_off, ar + 12, 4);
                        sva = cage + st_off;
                        uint32_t nlen = len + 1u;
                        memcpy(sva + 16 + (size_t)len * 4u, &sv, 4);
                        memcpy(sva + 8, &nlen, 4);
                        memcpy(ar + 4, &nlen, 4);
                        check_write_barrier(vm, cage, st_off, sv);
                        NEXT_AT(ip + 3);
                    }
                }
            }
        }
        vm->cur_ip = ip;
        int32_t err = ibex_slow_array_push(vm, av, vv);
        cage = vm->cage_base;
        if (err != 0) return vm->status;
        NEXT_AT(ip + 3);
    }

    OP_LABEL(0x4B, get_length) {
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

    OP_LABEL(0x4C, put_own_slot) {
        uint8_t obj_r = ip[1], slot = ip[2], val_r = ip[3];
        uint64_t ov = regs[obj_r];
        uint64_t vv = regs[val_r];
        uint32_t obj_off = (uint32_t)ov;
        uint32_t meta; memcpy(&meta, cage + obj_off, 4);
        if (__builtin_expect((ov & PTAG_MASK) == PTAG_OBJECT && (meta & 0xffu) == CELL_OBJECT && slot < (meta >> 16), 1)) {
            uint32_t sv = pack_sv(vm, &cage, vv);
            if (__builtin_expect(vm->status != DISPATCH_OK, 0)) return vm->status;
            obj_off = (uint32_t)regs[obj_r];
            memcpy(cage + obj_off + 16 + (size_t)slot * 4u, &sv, 4);
            check_write_barrier(vm, cage, obj_off, sv);
            NEXT_AT(ip + 4);
        }
        vm->cur_ip = ip;
        int32_t err = ibex_slow_put_own_slot(vm, ov, slot, vv);
        cage = vm->cage_base;
        if (err != 0) return vm->status;
        NEXT_AT(ip + 4);
    }

    OP_LABEL(0x4D, new_object_proto) {
        vm->cur_ip = ip;
        uint64_t r = ibex_slow_new_object_proto(vm, regs[ip[2]], ip[3]);
        CHECK_SLOW_STATUS();
        regs[ip[1]] = r;
        NEXT_AT(ip + 4);
    }
    OP_LABEL(0x4E, delete_by_id) {
        vm->cur_ip = ip;
        uint32_t r = ibex_slow_delete_by_id(vm, regs[ip[2]], rd_u16(ip + 3));
        CHECK_SLOW_STATUS();
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + 5);
    }
    OP_LABEL(0x4F, delete_by_val) {
        vm->cur_ip = ip;
        uint32_t r = ibex_slow_delete_by_val(vm, regs[ip[2]], regs[ip[3]]);
        CHECK_SLOW_STATUS();
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + 4);
    }

    OP_LABEL(0x50, new_closure) {
        uint8_t dst = ip[1];
        uint16_t fn_id = rd_u16(ip + 2);
        uint8_t nuv = ip[4];
        uint32_t sz = (24u + (uint32_t)nuv * 4u + 7u) & ~7u;
        if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + sz <= vm->nursery_end, 1)) {
            uint32_t off = vm->nursery_ptr;
            vm->nursery_ptr = off + sz;
            uint8_t *p = cage + off;
            uint32_t meta = CELL_CLOSURE | ((uint32_t)nuv << 16);
            uint32_t fid32 = fn_id;
            uint32_t zero = 0u;
            uint32_t fproto = vm->function_proto;
            memcpy(p, &meta, 4);
            memcpy(p + 4, &fid32, 4);
            memcpy(p + 8, &fproto, 4);
            memcpy(p + 12, &zero, 4);
            memcpy(p + 16, &zero, 4);
            memcpy(p + 20, &zero, 4);
            uint32_t *uvs = (uint32_t *)(p + 24);
            for (uint8_t _i = 0; _i < nuv; _i++) uvs[_i] = SV_UNDEFINED;
            regs[dst] = PTAG_OBJECT | (uint64_t)off;
            NEXT_AT(ip + 5);
        }
        vm->cur_ip = ip;
        uint64_t r = ibex_slow_new_closure(vm, fn_id, nuv);
        CHECK_SLOW_STATUS();
        regs[dst] = r;
        NEXT_AT(ip + 5);
    }

    OP_LABEL(0x51, set_closure_upval) {
        uint8_t cl_r = ip[1], idx = ip[2], val_r = ip[3];
        uint32_t sv = pack_sv(vm, &cage, regs[val_r]);
        if (__builtin_expect(vm->status != DISPATCH_OK, 0)) return vm->status;
        uint32_t cl_off = (uint32_t)regs[cl_r];
        memcpy(cage + cl_off + 24 + (size_t)idx * 4u, &sv, 4);
        check_write_barrier(vm, cage, cl_off, sv);
        NEXT_AT(ip + 4);
    }

    OP_LABEL(0x52, get_upval) {
        uint32_t cl_off = (uint32_t)vm->fp->closure;
        uint32_t sv; memcpy(&sv, cage + cl_off + 24 + (size_t)ip[2] * 4u, 4);
        regs[ip[1]] = unpack_sv(cage, sv);
        NEXT_AT(ip + 3);
    }

    OP_LABEL(0x53, new_cell) {
        uint8_t dst = ip[1], src = ip[2];
        if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + 16u <= vm->nursery_end, 1)) {
            uint32_t sv = pack_sv(vm, &cage, regs[src]);
            if (__builtin_expect(vm->status != DISPATCH_OK, 0)) return vm->status;
            if (__builtin_expect(vm->nursery_ptr + 16u <= vm->nursery_end, 1)) {
                uint32_t off = vm->nursery_ptr;
                vm->nursery_ptr = off + 16u;
                uint8_t *p = cage + off;
                uint32_t meta = CELL_UPVAL_CELL;
                uint32_t zero = 0u;
                memcpy(p, &meta, 4);
                memcpy(p + 4, &zero, 4);
                memcpy(p + 8, &sv, 4);
                memcpy(p + 12, &zero, 4);
                regs[dst] = PTAG_CELL | (uint64_t)off;
                NEXT_AT(ip + 3);
            }
        }
        vm->cur_ip = ip;
        uint64_t r = ibex_slow_new_cell(vm, regs[src]);
        CHECK_SLOW_STATUS();
        regs[dst] = r;
        NEXT_AT(ip + 3);
    }

    OP_LABEL(0x54, load_cell) {
        uint32_t cell_off = (uint32_t)regs[ip[2]];
        uint32_t sv; memcpy(&sv, cage + cell_off + 8, 4);
        regs[ip[1]] = unpack_sv(cage, sv);
        NEXT_AT(ip + 3);
    }

    OP_LABEL(0x55, store_cell) {
        uint8_t cell_r = ip[1], val_r = ip[2];
        uint32_t sv = pack_sv(vm, &cage, regs[val_r]);
        if (__builtin_expect(vm->status != DISPATCH_OK, 0)) return vm->status;
        uint32_t cell_off = (uint32_t)regs[cell_r];
        memcpy(cage + cell_off + 8, &sv, 4);
        check_write_barrier(vm, cage, cell_off, sv);
        NEXT_AT(ip + 3);
    }

    OP_LABEL(0x56, call) {
        uint8_t dst = ip[1], base = ip[2], argc = ip[3];
        uint64_t callee_v = regs[base];
        if (__builtin_expect((callee_v & PTAG_MASK) == PTAG_OBJECT, 1)) {
            uint8_t *cl = cage + (uint32_t)callee_v;
            uint32_t meta; memcpy(&meta, cl, 4);
            if (__builtin_expect((meta & 0xffu) == CELL_CLOSURE, 1)) {
                uint32_t fn_id; memcpy(&fn_id, cl + 4, 4);
                FuncExecMeta *fm = &vm->funcs[fn_id];
                const uint8_t *code = fm->code;
                if (__builtin_expect(code == NULL, 0)) {
                    vm->cur_ip = ip;
                    code = ibex_slow_verify_fn(vm, fn_id);
                    if (!code) return vm->status;
                    cage = vm->cage_base;
                }
                CallFrame *cur = vm->fp;
                CallFrame *nxt = cur + 1;
                uint64_t *new_regs = regs + cur->num_regs;
                uint16_t nregs = fm->num_regs;
                if (__builtin_expect(nxt < vm->frames_end && new_regs + nregs <= vm->reg_stack_end, 1)) {
                    uint32_t ncopy = argc < nregs ? argc : nregs;
                    if (__builtin_expect(ncopy <= 3u, 1)) {
                        if (ncopy >= 1u) new_regs[0] = regs[base + 2];
                        if (ncopy >= 2u) new_regs[1] = regs[base + 3];
                        if (ncopy >= 3u) new_regs[2] = regs[base + 4];
                    } else {
#if defined(__clang__)
#pragma clang loop vectorize(disable) unroll(disable)
#endif
                        for (uint32_t _i = 0; _i < ncopy; _i++) new_regs[_i] = regs[base + 2 + _i];
                    }
                    if (ncopy < nregs) {
#if defined(__clang__)
#pragma clang loop vectorize(disable) unroll(disable)
#endif
                        for (uint32_t _i = ncopy; _i < nregs; _i++) new_regs[_i] = ETAG_UNDEFINED;
                    }
                    nxt->saved_ip = ip + 4;
                    nxt->saved_regs = regs;
                    nxt->saved_ics = ics;
                    nxt->regs = new_regs;
                    nxt->closure = callee_v;
                    nxt->this_val = regs[base + 1];
                    nxt->fn_id = fn_id;
                    nxt->num_regs = nregs;
                    nxt->dst_reg = dst;
                    nxt->is_construct = 0;
                    vm->fp = nxt;
                    regs = new_regs;
                    ics = fm->ics;
                    if (__builtin_expect(--budget == 0u, 0)) {
                        budget = ibex_slow_budget(vm);
                        if (budget == 0u) return vm->status;
                    }
                    NEXT_AT(code);
                }
            }
        }
        vm->cur_ip = ip;
        uint64_t res = ibex_slow_call_native(vm, callee_v, regs[base + 1], &regs[base + 2], argc);
        CHECK_SLOW_STATUS();
        regs[dst] = res;
        NEXT_AT(ip + 4);
    }

    OP_LABEL(0x57, construct) {
        uint8_t dst = ip[1], base = ip[2], argc = ip[3];
        vm->cur_ip = ip;
        uint64_t r = ibex_slow_construct(vm, regs[base], &regs[base + 2], argc);
        CHECK_SLOW_STATUS();
        regs[dst] = r;
        NEXT_AT(ip + 4);
    }

    OP_LABEL(0x58, call_builtin) {
        uint8_t dst = ip[1], base = ip[4], argc = ip[5];
        vm->cur_ip = ip;
        uint64_t r = ibex_slow_call_builtin(vm, rd_u16(ip + 2), &regs[base], argc);
        CHECK_SLOW_STATUS();
        regs[dst] = r;
        NEXT_AT(ip + 6);
    }

    OP_LABEL(0x60, throw_op) { HANDLE_THROW(regs[ip[1]]); }
    OP_LABEL(0x61, instanceof_op) {
        vm->cur_ip = ip;
        uint32_t r = ibex_slow_instanceof(vm, regs[ip[2]], regs[ip[3]]);
        CHECK_SLOW_STATUS();
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + 4);
    }
    OP_LABEL(0x62, in_op) {
        vm->cur_ip = ip;
        uint32_t r = ibex_slow_in(vm, regs[ip[2]], regs[ip[3]]);
        CHECK_SLOW_STATUS();
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + 4);
    }

#ifndef IBEX_PORTABLE_SWITCH
    L_invalid:
#else
    default:
#endif
        vm->status = DISPATCH_VERIFY_ERR;
        return DISPATCH_VERIFY_ERR;

#ifdef IBEX_PORTABLE_SWITCH
        }
    }
#endif
}
