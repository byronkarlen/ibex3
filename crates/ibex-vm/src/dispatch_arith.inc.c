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
    OP_LABEL(OP_LOAD_I8, load_i8) {
        double d = (double)(int8_t)ip[2];
        uint64_t u; memcpy(&u, &d, 8);
        regs[ip[1]] = u;
        NEXT_AT(ip + OP_LEN_LOAD_I8);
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
    OP_LABEL(OP_LOAD_STR, load_str) {
        uint32_t sid = rd_u32(ip + 2);
        uint32_t sp = vm->mod_strings[sid];
        if (__builtin_expect(sp != 0u, 1)) {
            regs[ip[1]] = PTAG_STRING | (uint64_t)sp;
            NEXT_AT(ip + OP_LEN_LOAD_STR);
        }
        PREP_SLOW();
        uint64_t r = ibex_slow_load_str(vm, sid);
        CHECK_SLOW_STATUS();
        regs[ip[1]] = r;
        NEXT_AT(ip + OP_LEN_LOAD_STR);
    }
    OP_LABEL(OP_LOAD_GLOBAL, load_global) {
        regs[ip[1]] = PTAG_OBJECT | (uint64_t)vm->global_obj;
        NEXT_AT(ip + OP_LEN_LOAD_GLOBAL);
    }
    OP_LABEL(OP_LOAD_THIS, load_this) {
        regs[ip[1]] = fp->this_val;
        NEXT_AT(ip + OP_LEN_LOAD_THIS);
    }

    OP_LABEL(OP_GET_GLOBAL_BY_ID, get_global_by_id) {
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
                NEXT_AT(ip + OP_LEN_GET_GLOBAL_BY_ID);
            } else if (kind == PIC_OWN_OVERFLOW) {
                uint32_t ov_off; memcpy(&ov_off, gobj + 8, 4);
                uint32_t sv; memcpy(&sv, cage + ov_off + 16 + pic->entries[0].slot * 4u, 4);
                regs[dst] = unpack_sv(cage, sv);
                NEXT_AT(ip + OP_LEN_GET_GLOBAL_BY_ID);
            }
        }
        PREP_SLOW();
        pic->entries[0].shape_id = 0;
        uint64_t r = ibex_slow_get_global_by_id(vm, PTAG_OBJECT | (uint64_t)g_off, rd_u16(ip + 2), pic);
        CHECK_SLOW_STATUS();
        regs[dst] = r;
        NEXT_AT(ip + OP_LEN_GET_GLOBAL_BY_ID);
    }

    OP_LABEL(OP_PUT_GLOBAL_BY_ID, put_global_by_id) {
        uint8_t val_r = ip[1];
        uint64_t vv = regs[val_r];
        uint32_t g_off = vm->global_obj;
        uint8_t *gobj = cage + g_off;
        uint32_t sh; memcpy(&sh, gobj + 4, 4);
        Pic4 *pic = &ics[ip[4]];
        if (__builtin_expect(pic->entries[0].shape_id == sh, 1)) {
            uint32_t kind = pic->entries[0].kind_epoch & 0xffu;
            if (__builtin_expect(kind == PIC_OWN_INLINE, 1)) {
                uint32_t sv;
                if (__builtin_expect((vv & PTAG_MASK) == PTAG_OBJECT, 1)) {
                    sv = (uint32_t)vv;
                    memcpy(gobj + 16 + pic->entries[0].slot * 4u, &sv, 4);
                    check_write_barrier(vm, cage, g_off, sv);
                    NEXT_AT(ip + OP_LEN_PUT_GLOBAL_BY_ID);
                }
                sv = pack_sv(vm, fp, &cage, vv);
                if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { vm->fp = fp; vm->fuel_budget_left = budget; return vm->status; }
                g_off = vm->global_obj;
                memcpy(cage + g_off + 16 + pic->entries[0].slot * 4u, &sv, 4);
                check_write_barrier(vm, cage, g_off, sv);
                NEXT_AT(ip + OP_LEN_PUT_GLOBAL_BY_ID);
            } else if (kind == PIC_OWN_OVERFLOW) {
                uint32_t sv = pack_sv(vm, fp, &cage, vv);
                if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { vm->fp = fp; vm->fuel_budget_left = budget; return vm->status; }
                g_off = vm->global_obj;
                uint32_t ov_off; memcpy(&ov_off, cage + g_off + 8, 4);
                memcpy(cage + ov_off + 16 + pic->entries[0].slot * 4u, &sv, 4);
                check_write_barrier(vm, cage, ov_off, sv);
                NEXT_AT(ip + OP_LEN_PUT_GLOBAL_BY_ID);
            }
        }
        PREP_SLOW();
        pic->entries[0].shape_id = 0;
        int32_t err = ibex_slow_put_by_id(vm, PTAG_OBJECT | (uint64_t)g_off, vv, rd_u16(ip + 2), pic);
        cage = vm->cage_base;
        budget = vm->fuel_budget_left;
        if (__builtin_expect(err != 0, 0)) {
            if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception);
            return vm->status;
        }
        NEXT_AT(ip + OP_LEN_PUT_GLOBAL_BY_ID);
    }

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

    OP_LABEL(OP_JMP, jmp) {
        int16_t rel = rd_i16(ip + 1);
        if (rel <= 0 && __builtin_expect(--budget == 0u, 0)) {
            REFILL_BUDGET_AT(ip + rel);
        }
        NEXT_AT(ip + rel);
    }
    OP_LABEL(OP_JMP32, jmp32) {
        int32_t rel = rd_i32(ip + 1);
        if (rel <= 0 && __builtin_expect(--budget == 0u, 0)) {
            REFILL_BUDGET_AT(ip + rel);
        }
        NEXT_AT(ip + rel);
    }
    OP_LABEL(OP_JTRUE, jtrue) {
        if (inline_truthy(vm, cage, regs[ip[1]])) {
            int16_t rel = rd_i16(ip + 2);
            if (rel <= 0 && __builtin_expect(--budget == 0u, 0)) {
                REFILL_BUDGET_AT(ip + rel);
            }
            NEXT_AT(ip + rel);
        }
        NEXT_AT(ip + OP_LEN_JTRUE);
    }
    OP_LABEL(OP_JFALSE, jfalse) {
        if (!inline_truthy(vm, cage, regs[ip[1]])) {
            int16_t rel = rd_i16(ip + 2);
            if (rel <= 0 && __builtin_expect(--budget == 0u, 0)) {
                REFILL_BUDGET_AT(ip + rel);
            }
            NEXT_AT(ip + rel);
        }
        NEXT_AT(ip + OP_LEN_JFALSE);
    }
#ifdef IBEX_PORTABLE_SWITCH
    case OP_JLESS_N:
#endif
    OP_LABEL(OP_JLESS, jless) {
        uint64_t a = regs[ip[1]], b = regs[ip[2]];
        uint32_t cond;
        if (__builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)) cond = (uint32_t)(u64_to_f64(a) < u64_to_f64(b));
        else { PREP_SLOW(); cond = ibex_slow_lt(vm, a, b); CHECK_SLOW_STATUS(); }
        if (cond) {
            int16_t rel = rd_i16(ip + 3);
            if (rel <= 0 && __builtin_expect(--budget == 0u, 0)) {
                REFILL_BUDGET_AT(ip + rel);
            }
            NEXT_AT(ip + rel);
        }
        NEXT_AT(ip + OP_LEN_JLESS);
    }
    OP_LABEL(OP_JLE_N, jle_n) {
        uint64_t a = regs[ip[1]], b = regs[ip[2]];
        uint32_t cond;
        if (__builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)) cond = (uint32_t)(u64_to_f64(a) <= u64_to_f64(b));
        else { PREP_SLOW(); cond = ibex_slow_le(vm, a, b); CHECK_SLOW_STATUS(); }
        if (cond) {
            int16_t rel = rd_i16(ip + 3);
            if (rel <= 0 && __builtin_expect(--budget == 0u, 0)) {
                REFILL_BUDGET_AT(ip + rel);
            }
            NEXT_AT(ip + rel);
        }
        NEXT_AT(ip + OP_LEN_JLE_N);
    }
    OP_LABEL(OP_JSTRICT_EQ, jstrict_eq) {
        uint64_t a = regs[ip[1]], b = regs[ip[2]];
        uint32_t eq;
        if ((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS)) eq = (uint32_t)(u64_to_f64(a) == u64_to_f64(b));
        else if (a == b) eq = 1u;
        else if (((a & PTAG_MASK) == PTAG_STRING) & ((b & PTAG_MASK) == PTAG_STRING)) eq = inline_str_strict_eq(vm, cage, a, b);
        else if (((a & PTAG_MASK) == PTAG_BIGINT) & ((b & PTAG_MASK) == PTAG_BIGINT)) eq = ibex_slow_strict_eq(vm, a, b);
        else eq = 0u;
        if (eq) {
            int16_t rel = rd_i16(ip + 3);
            if (rel <= 0 && __builtin_expect(--budget == 0u, 0)) {
                REFILL_BUDGET_AT(ip + rel);
            }
            NEXT_AT(ip + rel);
        }
        NEXT_AT(ip + OP_LEN_JSTRICT_EQ);
    }
    OP_LABEL(OP_JSTRICT_NEQ, jstrict_neq) {
        uint64_t a = regs[ip[1]], b = regs[ip[2]];
        uint32_t eq;
        if ((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS)) eq = (uint32_t)(u64_to_f64(a) == u64_to_f64(b));
        else if (a == b) eq = 1u;
        else if (((a & PTAG_MASK) == PTAG_STRING) & ((b & PTAG_MASK) == PTAG_STRING)) eq = inline_str_strict_eq(vm, cage, a, b);
        else if (((a & PTAG_MASK) == PTAG_BIGINT) & ((b & PTAG_MASK) == PTAG_BIGINT)) eq = ibex_slow_strict_eq(vm, a, b);
        else eq = 0u;
        if (!eq) {
            int16_t rel = rd_i16(ip + 3);
            if (rel <= 0 && __builtin_expect(--budget == 0u, 0)) {
                REFILL_BUDGET_AT(ip + rel);
            }
            NEXT_AT(ip + rel);
        }
        NEXT_AT(ip + OP_LEN_JSTRICT_NEQ);
    }
    OP_LABEL(OP_JSTRICT_EQ_I8, jstrict_eq_i8) {
        uint64_t a = regs[ip[1]];
        if (a < FIRST_TAG_BITS && u64_to_f64(a) == (double)(int8_t)ip[2]) {
            int16_t rel = rd_i16(ip + 3);
            if (rel <= 0 && __builtin_expect(--budget == 0u, 0)) {
                REFILL_BUDGET_AT(ip + rel);
            }
            NEXT_AT(ip + rel);
        }
        NEXT_AT(ip + OP_LEN_JSTRICT_EQ_I8);
    }
    OP_LABEL(OP_JSTRICT_NEQ_I8, jstrict_neq_i8) {
        uint64_t a = regs[ip[1]];
        if (!(a < FIRST_TAG_BITS && u64_to_f64(a) == (double)(int8_t)ip[2])) {
            int16_t rel = rd_i16(ip + 3);
            if (rel <= 0 && __builtin_expect(--budget == 0u, 0)) {
                REFILL_BUDGET_AT(ip + rel);
            }
            NEXT_AT(ip + rel);
        }
        NEXT_AT(ip + OP_LEN_JSTRICT_NEQ_I8);
    }
    OP_LABEL(OP_INC_AND_JLESS_N, inc_and_jless_n) {
        uint8_t ra = ip[1], rb = ip[2];
        uint64_t a = regs[ra], b = regs[rb];
        if (__builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)) {
            double da = u64_to_f64(a) + 1.0;
            regs[ra] = f64_to_u64(da);
            if (__builtin_expect(da < u64_to_f64(b), 1)) {
                int16_t rel = rd_i16(ip + 3);
                if (__builtin_expect(--budget == 0u, 0)) {
                    REFILL_BUDGET_AT(ip + rel);
                }
                NEXT_AT(ip + rel);
            }
            NEXT_AT(ip + OP_LEN_INC_AND_JLESS_N);
        }
        double da, db;
        TO_NUM(da, regs[ra]);
        TO_NUM(db, regs[rb]);
        da += 1.0;
        regs[ra] = f64_to_u64(da);
        if (da < db) {
            int16_t rel = rd_i16(ip + 3);
            if (__builtin_expect(--budget == 0u, 0)) {
                REFILL_BUDGET_AT(ip + rel);
            }
            NEXT_AT(ip + rel);
        }
        NEXT_AT(ip + OP_LEN_INC_AND_JLESS_N);
    }
