/*
 * Dispatch handler slice: moves, loads, globals, arithmetic, bitwise, comparisons, jumps.
 * Included inside `ibex_dispatch_enter` in `dispatch.c` (single computed-goto TU).
 *
 * @ref LLP 0005.002#step-0--pure-include-split-of-dispatchc-independent-zero-behavioral-change — arithmetic/control slice
 */

    OP_LABEL(OP_MOV, mov) { regs[ip[1]] = regs[ip[2]]; NEXT_AT(ip + OP_LEN_MOV); }
    OP_LABEL(OP_LOAD_UNDEF, load_undef) { regs[ip[1]] = ETAG_UNDEFINED; NEXT_AT(ip + OP_LEN_LOAD_UNDEF); }
    OP_LABEL(OP_LOAD_NULL, load_null) { regs[ip[1]] = ETAG_NULL; NEXT_AT(ip + OP_LEN_LOAD_NULL); }
    OP_LABEL(OP_LOAD_TRUE, load_true) { regs[ip[1]] = ETAG_TRUE; NEXT_AT(ip + OP_LEN_LOAD_TRUE); }
    OP_LABEL(OP_LOAD_FALSE, load_false) { regs[ip[1]] = ETAG_FALSE; NEXT_AT(ip + OP_LEN_LOAD_FALSE); }
    OP_LABEL(OP_LOAD_ZERO, load_zero) { regs[ip[1]] = 0; NEXT_AT(ip + OP_LEN_LOAD_ZERO); }
    OP_LABEL(OP_LOAD_ONE, load_one) { regs[ip[1]] = UINT64_C(0x3ff0000000000000); NEXT_AT(ip + OP_LEN_LOAD_ONE); }
    OP_LABEL(OP_LOAD_I8, load_i8) {
        double d = (double)(int8_t)ip[2];
        uint64_t u; memcpy(&u, &d, 8);
        regs[ip[1]] = u;
        NEXT_AT(ip + OP_LEN_LOAD_I8);
    }
    OP_LABEL(OP_LOAD_I16, load_i16) {
        double d = (double)rd_i16(ip + 2);
        uint64_t u; memcpy(&u, &d, 8);
        regs[ip[1]] = u;
        NEXT_AT(ip + OP_LEN_LOAD_I16);
    }
    OP_LABEL(OP_LOAD_I32, load_i32) {
        double d = (double)rd_i32(ip + 2);
        uint64_t u; memcpy(&u, &d, 8);
        regs[ip[1]] = u;
        NEXT_AT(ip + OP_LEN_LOAD_I32);
    }
    OP_LABEL(OP_LOAD_CONST_F64, load_const_f64) {
        regs[ip[1]] = f64_to_u64(vm->consts[rd_u16(ip + 2)]);
        NEXT_AT(ip + OP_LEN_LOAD_CONST_F64);
    }
    OP_LABEL(OP_LOAD_STR, load_str) { sh_u32 = rd_u32(ip + 2); sh_next = ip + OP_LEN_LOAD_STR; goto L_load_str_body; }
    OP_LABEL(OP_LOAD_STR8, load_str8) { sh_u32 = (uint32_t)ip[2]; sh_next = ip + OP_LEN_LOAD_STR8; goto L_load_str_body; }
    OP_LABEL(OP_LOAD_STR16, load_str16) { sh_u32 = (uint32_t)rd_u16(ip + 2); sh_next = ip + OP_LEN_LOAD_STR16; goto L_load_str_body; }
    OP_LABEL(OP_LOAD_GLOBAL, load_global) {
        regs[ip[1]] = PTAG_OBJECT | (uint64_t)vm->global_obj;
        NEXT_AT(ip + OP_LEN_LOAD_GLOBAL);
    }
    OP_LABEL(OP_LOAD_THIS, load_this) {
        regs[ip[1]] = fp->this_val;
        NEXT_AT(ip + OP_LEN_LOAD_THIS);
    }

    OP_LABEL(OP_GET_GLOBAL_BY_ID, get_global_by_id) { sh_u8 = ip[4]; sh_next = ip + OP_LEN_GET_GLOBAL_BY_ID; goto L_get_global_by_id_body; }
    OP_LABEL(OP_GET_GLOBAL_BY_ID8, get_global_by_id8) { sh_u8 = ip[3]; sh_next = ip + OP_LEN_GET_GLOBAL_BY_ID8; goto L_get_global_by_id_body; }
    OP_LABEL(OP_PUT_GLOBAL_BY_ID, put_global_by_id) { sh_u8 = ip[4]; sh_next = ip + OP_LEN_PUT_GLOBAL_BY_ID; goto L_put_global_by_id_body; }
    OP_LABEL(OP_PUT_GLOBAL_BY_ID8, put_global_by_id8) { sh_u8 = ip[3]; sh_next = ip + OP_LEN_PUT_GLOBAL_BY_ID8; goto L_put_global_by_id_body; }

    OP_LABEL(OP_ADD, add) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        if (__builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)) {
            regs[ip[1]] = f64_to_u64(u64_to_f64(a) + u64_to_f64(b));
            NEXT_AT(ip + OP_LEN_ADD);
        }
        uint64_t cat;
        if (inline_short_ascii_concat(vm, cage, a, b, &cat)
            || ibex_try_add_str_i32_fast(vm, cage, a, b, &cat)) {
            regs[ip[1]] = cat;
            NEXT_AT(ip + OP_LEN_ADD);
        }
        double da, db;
        if (inline_prim_to_f64(a, &da) && inline_prim_to_f64(b, &db)) {
            regs[ip[1]] = f64_to_u64(da + db);
            NEXT_AT(ip + OP_LEN_ADD);
        }
        PREP_SLOW();
        uint64_t r = ibex_slow_add(vm, a, b);
        CHECK_SLOW_STATUS();
        regs[ip[1]] = r;
        NEXT_AT(ip + OP_LEN_ADD);
    }

    OP_LABEL(OP_ADD_N, add_n) { NUM_BINOP(0u, da + db); }
#ifdef IBEX_PORTABLE_SWITCH
    case OP_SUB_N:
#endif
    OP_LABEL(OP_SUB, sub) { NUM_BINOP(1u, da - db); }
#ifdef IBEX_PORTABLE_SWITCH
    case OP_MUL_N:
#endif
    OP_LABEL(OP_MUL, mul) { NUM_BINOP(2u, da * db); }
#ifdef IBEX_PORTABLE_SWITCH
    case OP_DIV_N:
#endif
    OP_LABEL(OP_DIV, div) { NUM_BINOP(3u, da / db); }
    OP_LABEL(OP_MOD, mod) { NUM_BINOP(4u, fmod(da, db)); }
    OP_LABEL(OP_NEG, neg) { NUM_UNOP(0u, -da); }
    OP_LABEL(OP_BIT_AND, bit_and) { NUM_BINOP(5u, (double)(js_to_i32(da) & js_to_i32(db))); }
    OP_LABEL(OP_BIT_OR, bit_or) { NUM_BINOP(6u, (double)(js_to_i32(da) | js_to_i32(db))); }
    OP_LABEL(OP_BIT_XOR, bit_xor) { NUM_BINOP(7u, (double)(js_to_i32(da) ^ js_to_i32(db))); }
    OP_LABEL(OP_BIT_NOT, bit_not) { NUM_UNOP(1u, (double)(~js_to_i32(da))); }
    OP_LABEL(OP_SHL, shl) { NUM_BINOP(8u, (double)(int32_t)((uint32_t)js_to_i32(da) << ((uint32_t)js_to_i32(db) & 31u))); }
    OP_LABEL(OP_SHR, shr) { NUM_BINOP(9u, (double)(js_to_i32(da) >> ((uint32_t)js_to_i32(db) & 31u))); }
    OP_LABEL(OP_USHR, ushr) { NUM_BINOP(10u, (double)(((uint32_t)js_to_i32(da)) >> ((uint32_t)js_to_i32(db) & 31u))); }
    OP_LABEL(OP_NOT, not_op) {
        regs[ip[1]] = inline_truthy(vm, cage, regs[ip[2]]) ? ETAG_FALSE : ETAG_TRUE;
        NEXT_AT(ip + OP_LEN_NOT);
    }
    OP_LABEL(OP_TYPEOF, typeof_op) {
        regs[ip[1]] = inline_typeof_val(vm, cage, regs[ip[2]]);
        NEXT_AT(ip + OP_LEN_TYPEOF);
    }
    OP_LABEL(OP_ADD_I8_N, add_i8_n) {
        double da;
        TO_NUM(da, regs[ip[2]]);
        regs[ip[1]] = f64_to_u64(da + (double)(int8_t)ip[3]);
        NEXT_AT(ip + OP_LEN_ADD_I8_N);
    }
    OP_LABEL(OP_BIT_AND_I8_N, bit_and_i8_n) {
        double da;
        TO_NUM(da, regs[ip[2]]);
        int32_t ia = js_to_i32(da);
        double res = (double)(ia & (int32_t)(int8_t)ip[3]);
        uint64_t u; memcpy(&u, &res, 8);
        regs[ip[1]] = u;
        NEXT_AT(ip + OP_LEN_BIT_AND_I8_N);
    }
    OP_LABEL(OP_SHL_I8, shl_i8) {
        double da; TO_NUM(da, regs[ip[2]]);
        regs[ip[1]] = f64_to_u64((double)(int32_t)((uint32_t)js_to_i32(da) << (ip[3] & 31u)));
        NEXT_AT(ip + OP_LEN_SHL_I8);
    }
    OP_LABEL(OP_SHR_I8, shr_i8) {
        double da; TO_NUM(da, regs[ip[2]]);
        regs[ip[1]] = f64_to_u64((double)(js_to_i32(da) >> (ip[3] & 31u)));
        NEXT_AT(ip + OP_LEN_SHR_I8);
    }
    OP_LABEL(OP_USHR_I8, ushr_i8) {
        double da; TO_NUM(da, regs[ip[2]]);
        regs[ip[1]] = f64_to_u64((double)(((uint32_t)js_to_i32(da)) >> (ip[3] & 31u)));
        NEXT_AT(ip + OP_LEN_USHR_I8);
    }
    OP_LABEL(OP_BIT_AND_U16_N, bit_and_u16_n) {
        double da; TO_NUM(da, regs[ip[2]]);
        regs[ip[1]] = f64_to_u64((double)(js_to_i32(da) & (int32_t)(uint32_t)rd_u16(ip + 3)));
        NEXT_AT(ip + OP_LEN_BIT_AND_U16_N);
    }

    OP_LABEL(OP_EQ, eq) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        uint32_t r;
        if ((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS)) {
            r = (uint32_t)(u64_to_f64(a) == u64_to_f64(b));
        } else if (a == ETAG_NULL || a == ETAG_UNDEFINED || b == ETAG_NULL || b == ETAG_UNDEFINED) {
            r = (uint32_t)(((a == ETAG_NULL) | (a == ETAG_UNDEFINED)) & ((b == ETAG_NULL) | (b == ETAG_UNDEFINED)));
        } else if (a == b && a >= FIRST_TAG_BITS) {
            r = 1u;
        } else if (((a & PTAG_MASK) == PTAG_STRING) & ((b & PTAG_MASK) == PTAG_STRING)) {
            r = inline_str_strict_eq(vm, cage, a, b);
        } else if (((a & PTAG_MASK) == PTAG_OBJECT) & ((b & PTAG_MASK) == PTAG_OBJECT)) {
            r = 0u;
        } else {
            PREP_SLOW(); r = ibex_slow_abstract_eq(vm, a, b); CHECK_SLOW_STATUS();
        }
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + OP_LEN_EQ);
    }
    OP_LABEL(OP_NEQ, neq) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        uint32_t r;
        if ((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS)) {
            r = (uint32_t)(u64_to_f64(a) != u64_to_f64(b));
        } else if (a == ETAG_NULL || a == ETAG_UNDEFINED || b == ETAG_NULL || b == ETAG_UNDEFINED) {
            r = (uint32_t)(((a == ETAG_NULL) | (a == ETAG_UNDEFINED)) & ((b == ETAG_NULL) | (b == ETAG_UNDEFINED))) ^ 1u;
        } else if (a == b && a >= FIRST_TAG_BITS) {
            r = 0u;
        } else if (((a & PTAG_MASK) == PTAG_STRING) & ((b & PTAG_MASK) == PTAG_STRING)) {
            r = inline_str_strict_eq(vm, cage, a, b) ^ 1u;
        } else if (((a & PTAG_MASK) == PTAG_OBJECT) & ((b & PTAG_MASK) == PTAG_OBJECT)) {
            r = 1u;
        } else {
            PREP_SLOW(); r = ibex_slow_abstract_eq(vm, a, b) ^ 1u; CHECK_SLOW_STATUS();
        }
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + OP_LEN_NEQ);
    }
    OP_LABEL(OP_STRICT_EQ, strict_eq) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        uint32_t r;
        if ((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS)) r = (uint32_t)(u64_to_f64(a) == u64_to_f64(b));
        else if (a == b) r = 1u;
        else if (((a & PTAG_MASK) == PTAG_STRING) & ((b & PTAG_MASK) == PTAG_STRING)) r = inline_str_strict_eq(vm, cage, a, b);
        else if (((a & PTAG_MASK) == PTAG_BIGINT) & ((b & PTAG_MASK) == PTAG_BIGINT)) r = ibex_slow_strict_eq(vm, a, b);
        else r = 0u;
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + OP_LEN_STRICT_EQ);
    }
    OP_LABEL(OP_STRICT_NEQ, strict_neq) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        uint32_t r;
        if ((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS)) r = (uint32_t)(u64_to_f64(a) != u64_to_f64(b));
        else if (a == b) r = 0u;
        else if (((a & PTAG_MASK) == PTAG_STRING) & ((b & PTAG_MASK) == PTAG_STRING)) r = inline_str_strict_eq(vm, cage, a, b) ^ 1u;
        else if (((a & PTAG_MASK) == PTAG_BIGINT) & ((b & PTAG_MASK) == PTAG_BIGINT)) r = ibex_slow_strict_eq(vm, a, b) ^ 1u;
        else r = 1u;
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + OP_LEN_STRICT_NEQ);
    }
    OP_LABEL(OP_LT, lt) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        uint32_t r;
        if (__builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)) r = (uint32_t)(u64_to_f64(a) < u64_to_f64(b));
        else { PREP_SLOW(); r = ibex_slow_lt(vm, a, b); CHECK_SLOW_STATUS(); }
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + OP_LEN_LT);
    }
    OP_LABEL(OP_LE, le) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        uint32_t r;
        if (__builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)) r = (uint32_t)(u64_to_f64(a) <= u64_to_f64(b));
        else { PREP_SLOW(); r = ibex_slow_le(vm, a, b); CHECK_SLOW_STATUS(); }
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + OP_LEN_LE);
    }
    OP_LABEL(OP_GT, gt) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        uint32_t r;
        if (__builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)) r = (uint32_t)(u64_to_f64(a) > u64_to_f64(b));
        else { PREP_SLOW(); r = ibex_slow_gt(vm, a, b); CHECK_SLOW_STATUS(); }
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + OP_LEN_GT);
    }
    OP_LABEL(OP_GE, ge) {
        uint64_t a = regs[ip[2]], b = regs[ip[3]];
        uint32_t r;
        if (__builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)) r = (uint32_t)(u64_to_f64(a) >= u64_to_f64(b));
        else { PREP_SLOW(); r = ibex_slow_ge(vm, a, b); CHECK_SLOW_STATUS(); }
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + OP_LEN_GE);
    }

    OP_LABEL(OP_JMP, jmp) { sh_rel = rd_i16(ip + 1); goto L_jmp_body; }
    OP_LABEL(OP_JMP8, jmp8) { sh_rel = (int8_t)ip[1]; goto L_jmp_body; }
    OP_LABEL(OP_JMP32, jmp32) { sh_rel = rd_i32(ip + 1); goto L_jmp_body; }
    OP_LABEL(OP_JTRUE, jtrue) { sh_rel = rd_i16(ip + 2); sh_next = ip + OP_LEN_JTRUE; goto L_jtrue_body; }
    OP_LABEL(OP_JTRUE8, jtrue8) { sh_rel = (int8_t)ip[2]; sh_next = ip + OP_LEN_JTRUE8; goto L_jtrue_body; }
    OP_LABEL(OP_JFALSE, jfalse) { sh_rel = rd_i16(ip + 2); sh_next = ip + OP_LEN_JFALSE; goto L_jfalse_body; }
    OP_LABEL(OP_JFALSE8, jfalse8) { sh_rel = (int8_t)ip[2]; sh_next = ip + OP_LEN_JFALSE8; goto L_jfalse_body; }
    OP_LABEL(OP_JNULLISH, jnullish) { sh_rel = rd_i16(ip + 2); sh_next = ip + OP_LEN_JNULLISH; goto L_jnullish_body; }
    OP_LABEL(OP_JNULLISH8, jnullish8) { sh_rel = (int8_t)ip[2]; sh_next = ip + OP_LEN_JNULLISH8; goto L_jnullish_body; }
    OP_LABEL(OP_JNOT_NULLISH, jnot_nullish) { sh_rel = rd_i16(ip + 2); sh_next = ip + OP_LEN_JNOT_NULLISH; goto L_jnot_nullish_body; }
    OP_LABEL(OP_JNOT_NULLISH8, jnot_nullish8) { sh_rel = (int8_t)ip[2]; sh_next = ip + OP_LEN_JNOT_NULLISH8; goto L_jnot_nullish_body; }
    OP_LABEL(OP_JTYPEOF, jtypeof) { sh_rel = rd_i16(ip + 3); sh_next = ip + OP_LEN_JTYPEOF; goto L_jtypeof_body; }
    OP_LABEL(OP_JTYPEOF8, jtypeof8) { sh_rel = (int8_t)ip[3]; sh_next = ip + OP_LEN_JTYPEOF8; goto L_jtypeof_body; }
#ifdef IBEX_PORTABLE_SWITCH
    case OP_JLESS_N:
#endif
    OP_LABEL(OP_JLESS, jless) { sh_rel = rd_i16(ip + 3); sh_next = ip + OP_LEN_JLESS; goto L_jless_body; }
#ifdef IBEX_PORTABLE_SWITCH
    case OP_JLESS_N8:
#endif
    OP_LABEL(OP_JLESS8, jless8) { sh_rel = (int8_t)ip[3]; sh_next = ip + OP_LEN_JLESS8; goto L_jless_body; }
    OP_LABEL(OP_JLE_N, jle_n) { sh_rel = rd_i16(ip + 3); sh_next = ip + OP_LEN_JLE_N; goto L_jle_n_body; }
    OP_LABEL(OP_JLE_N8, jle_n8) { sh_rel = (int8_t)ip[3]; sh_next = ip + OP_LEN_JLE_N8; goto L_jle_n_body; }
    OP_LABEL(OP_JSTRICT_EQ, jstrict_eq) { sh_rel = rd_i16(ip + 3); sh_next = ip + OP_LEN_JSTRICT_EQ; goto L_jstrict_eq_body; }
    OP_LABEL(OP_JSTRICT_EQ8, jstrict_eq8) { sh_rel = (int8_t)ip[3]; sh_next = ip + OP_LEN_JSTRICT_EQ8; goto L_jstrict_eq_body; }
    OP_LABEL(OP_JSTRICT_NEQ, jstrict_neq) { sh_rel = rd_i16(ip + 3); sh_next = ip + OP_LEN_JSTRICT_NEQ; goto L_jstrict_neq_body; }
    OP_LABEL(OP_JSTRICT_NEQ8, jstrict_neq8) { sh_rel = (int8_t)ip[3]; sh_next = ip + OP_LEN_JSTRICT_NEQ8; goto L_jstrict_neq_body; }
    OP_LABEL(OP_JSTRICT_EQ_I8, jstrict_eq_i8) { sh_rel = rd_i16(ip + 3); sh_next = ip + OP_LEN_JSTRICT_EQ_I8; goto L_jstrict_eq_i8_body; }
    OP_LABEL(OP_JSTRICT_EQ_I8_8, jstrict_eq_i8_8) { sh_rel = (int8_t)ip[3]; sh_next = ip + OP_LEN_JSTRICT_EQ_I8_8; goto L_jstrict_eq_i8_body; }
    OP_LABEL(OP_JSTRICT_NEQ_I8, jstrict_neq_i8) { sh_rel = rd_i16(ip + 3); sh_next = ip + OP_LEN_JSTRICT_NEQ_I8; goto L_jstrict_neq_i8_body; }
    OP_LABEL(OP_JSTRICT_NEQ_I8_8, jstrict_neq_i8_8) { sh_rel = (int8_t)ip[3]; sh_next = ip + OP_LEN_JSTRICT_NEQ_I8_8; goto L_jstrict_neq_i8_body; }
    OP_LABEL(OP_INC_AND_JLESS_N, inc_and_jless_n) { sh_rel = rd_i16(ip + 3); sh_next = ip + OP_LEN_INC_AND_JLESS_N; goto L_inc_and_jless_n_body; }
    OP_LABEL(OP_INC_AND_JLESS_N8, inc_and_jless_n8) { sh_rel = (int8_t)ip[3]; sh_next = ip + OP_LEN_INC_AND_JLESS_N8; goto L_inc_and_jless_n_body; }
