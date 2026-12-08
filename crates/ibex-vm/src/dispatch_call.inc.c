/*
 * Dispatch handler slice: returns, closures, upvalue cells, calls, exceptions, misc ops.
 * Included inside `ibex_dispatch_enter` in `dispatch.c` (single computed-goto TU).
 *
 * @ref LLP 0005.002#step-0--pure-include-split-of-dispatchc-independent-zero-behavioral-change — call/closure/exception slice
 */

    OP_LABEL(OP_RET, ret) {
        uint64_t ret_v = regs[ip[1]];
        if (__builtin_expect((int32_t)fp->mod_id < 0 && (ret_v & PTAG_MASK) != PTAG_OBJECT, 0)) {
            ret_v = fp->this_val;
        }
        if (__builtin_expect(fp == vm->entry_fp, 0)) {
            vm->fp = fp;
            vm->cur_ip = ip;
            vm->return_val = ret_v;
            vm->fuel_budget_left = budget;
            return DISPATCH_OK;
        }
        const uint8_t *nip = fp->saved_ip;
        uint64_t *pregs = fp->saved_regs;
        Pic4 *pics = fp->saved_ics;
        pregs[fp->dst_reg] = ret_v;
        fp--;
        regs = pregs;
        ics = pics;
        NEXT_AT(nip);
    }

    OP_LABEL(OP_RET_UNDEF, ret_undef) {
        uint64_t ret_v = __builtin_expect((int32_t)fp->mod_id < 0, 0) ? fp->this_val : ETAG_UNDEFINED;
        if (__builtin_expect(fp == vm->entry_fp, 0)) {
            vm->fp = fp;
            vm->cur_ip = ip;
            vm->return_val = ret_v;
            vm->fuel_budget_left = budget;
            return DISPATCH_OK;
        }
        const uint8_t *nip = fp->saved_ip;
        uint64_t *pregs = fp->saved_regs;
        Pic4 *pics = fp->saved_ics;
        pregs[fp->dst_reg] = ret_v;
        fp--;
        regs = pregs;
        ics = pics;
        NEXT_AT(nip);
    }

    OP_LABEL(OP_NEW_CLOSURE, new_closure) { sh_u32 = rd_u16(ip + 2); sh_u8 = ip[4]; sh_next = ip + OP_LEN_NEW_CLOSURE; goto L_new_closure_body; }
    OP_LABEL(OP_NEW_CLOSURE0, new_closure0) { sh_u32 = rd_u16(ip + 2); sh_u8 = 0u; sh_next = ip + OP_LEN_NEW_CLOSURE0; goto L_new_closure_body; }
    OP_LABEL(OP_NEW_CLOSURE8, new_closure8) { sh_u32 = ip[2]; sh_u8 = ip[3]; sh_next = ip + OP_LEN_NEW_CLOSURE8; goto L_new_closure_body; }
    OP_LABEL(OP_NEW_CLOSURE0_8, new_closure0_8) { sh_u32 = ip[2]; sh_u8 = 0u; sh_next = ip + OP_LEN_NEW_CLOSURE0_8; goto L_new_closure_body; }

    OP_LABEL(OP_SET_CLOSURE_UPVAL, set_closure_upval) {
        uint8_t cl_r = ip[1], idx = ip[2], val_r = ip[3];
        uint32_t sv = pack_sv(vm, fp, &cage, regs[val_r]);
        if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { vm->fp = fp; return vm->status; }
        uint32_t cl_off = (uint32_t)regs[cl_r];
        memcpy(cage + cl_off + 24 + (size_t)idx * 4u, &sv, 4);
        check_write_barrier(vm, cage, cl_off, sv);
        NEXT_AT(ip + OP_LEN_SET_CLOSURE_UPVAL);
    }

    OP_LABEL(OP_GET_UPVAL, get_upval) {
        uint32_t cl_off = (uint32_t)fp->closure;
        uint32_t sv; memcpy(&sv, cage + cl_off + 24 + (size_t)ip[2] * 4u, 4);
        regs[ip[1]] = unpack_sv(cage, sv);
        NEXT_AT(ip + OP_LEN_GET_UPVAL);
    }

    OP_LABEL(OP_NEW_CELL, new_cell) {
        uint8_t dst = ip[1], src = ip[2];
        if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + 16u <= vm->nursery_end, 1)) {
            uint32_t sv = pack_sv(vm, fp, &cage, regs[src]);
            if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { vm->fp = fp; return vm->status; }
            if (__builtin_expect(vm->nursery_ptr + 16u <= vm->nursery_end, 1)) {
                uint32_t off = vm->nursery_ptr;
                vm->nursery_ptr = off + 16u;
                uint8_t *p = cage + off;
                uint64_t w0 = (uint64_t)CELL_UPVAL_CELL;
                uint64_t w1 = (uint64_t)sv;
                memcpy(p, &w0, 8);
                memcpy(p + 8, &w1, 8);
                regs[dst] = PTAG_CELL | (uint64_t)off;
                NEXT_AT(ip + OP_LEN_NEW_CELL);
            }
        }
        PREP_SLOW();
        uint64_t r = ibex_slow_new_cell(vm, regs[src]);
        CHECK_SLOW_STATUS();
        regs[dst] = r;
        NEXT_AT(ip + OP_LEN_NEW_CELL);
    }

    OP_LABEL(OP_LOAD_CELL, load_cell) {
        uint64_t cv = regs[ip[2]];
        if (__builtin_expect((cv & PTAG_MASK) != PTAG_CELL || (uint32_t)cv == 0u, 0)) {
            vm->fp = fp; vm->status = DISPATCH_VERIFY_ERR; return DISPATCH_VERIFY_ERR;
        }
        uint32_t cell_off = (uint32_t)cv;
        uint8_t ck; memcpy(&ck, cage + cell_off, 1);
        if (__builtin_expect(ck != CELL_UPVAL_CELL, 0)) {
            vm->fp = fp; vm->status = DISPATCH_VERIFY_ERR; return DISPATCH_VERIFY_ERR;
        }
        uint32_t sv; memcpy(&sv, cage + cell_off + 8, 4);
        regs[ip[1]] = unpack_sv(cage, sv);
        NEXT_AT(ip + OP_LEN_LOAD_CELL);
    }

    OP_LABEL(OP_STORE_CELL, store_cell) {
        uint8_t cell_r = ip[1], val_r = ip[2];
        uint64_t cv = regs[cell_r];
        if (__builtin_expect((cv & PTAG_MASK) != PTAG_CELL || (uint32_t)cv == 0u, 0)) {
            vm->fp = fp; vm->status = DISPATCH_VERIFY_ERR; return DISPATCH_VERIFY_ERR;
        }
        uint32_t chk_off = (uint32_t)cv;
        uint8_t ck; memcpy(&ck, cage + chk_off, 1);
        if (__builtin_expect(ck != CELL_UPVAL_CELL, 0)) {
            vm->fp = fp; vm->status = DISPATCH_VERIFY_ERR; return DISPATCH_VERIFY_ERR;
        }
        uint32_t sv = pack_sv(vm, fp, &cage, regs[val_r]);
        if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { vm->fp = fp; return vm->status; }
        uint32_t cell_off = (uint32_t)regs[cell_r];
        memcpy(cage + cell_off + 8, &sv, 4);
        check_write_barrier(vm, cage, cell_off, sv);
        NEXT_AT(ip + OP_LEN_STORE_CELL);
    }

    OP_LABEL(OP_CALL, call) {
        uint8_t dst = ip[1], base = ip[2], argc = ip[3];
        uint64_t callee_v = regs[base];
        TRY_CALL_CLOSURE(callee_v, regs[base + 1], ip + OP_LEN_CALL, dst, OP_LEN_CALL, argc, 1, {
            if (__builtin_expect(argc <= 3u, 1)) {
                if (argc >= 1u) new_regs[0] = regs[base + 2];
                if (argc >= 2u) new_regs[1] = regs[base + 3];
                if (argc >= 3u) new_regs[2] = regs[base + 4];
            } else {
                for (uint32_t _i = 0; _i < argc; _i++) new_regs[_i] = regs[base + 2 + _i];
            }
            if ((uint32_t)argc < nregs) fill_undef_regs(new_regs, argc, nregs);
        });
        CALL_NATIVE_SLOW(callee_v, regs[base + 1], &regs[base + 2], argc, dst, ip + OP_LEN_CALL);
    }

    OP_LABEL(OP_CONSTRUCT, construct) {
        uint8_t dst = ip[1], base = ip[2], argc = ip[3];
        CallFrame *cnxt = NULL;
        const uint8_t *ccode = NULL;
        if (__builtin_expect(ibex_try_construct_fast(vm, cage, fp, regs, ics, ip + OP_LEN_CONSTRUCT, dst, base, argc, &cnxt, &ccode), 1)) {
            FuncExecMeta *cfm = &vm->funcs[cnxt->fn_id];
            if (__builtin_expect(cfm->aot_fn != NULL, 0)) {
                CALL_AOT_SLOW(cfm->aot_fn, cnxt, ccode);
            }
            fp = cnxt; regs = cnxt->regs; ics = cfm->ics;
            if (__builtin_expect(--budget == 0u, 0)) { REFILL_BUDGET_AT(ccode); }
            NEXT_AT(ccode);
        }
        PREP_SLOW(); vm->fuel_budget_left = budget;
        uint64_t r = ibex_slow_construct(vm, regs[base], &regs[base + 2], argc);
        budget = vm->fuel_budget_left; CHECK_SLOW_STATUS();
        regs[dst] = r; NEXT_AT(ip + OP_LEN_CONSTRUCT);
    }

    OP_LABEL(OP_CALL_BUILTIN, call_builtin) {
        uint8_t dst = ip[1], base = ip[4], argc = ip[5];
        uint16_t bid = rd_u16(ip + 2);
        if (__builtin_expect(bid == 550u && argc == 2u, 1)) {
            uint64_t a = regs[base], b = regs[base + 1];
            if (__builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)) {
                regs[dst] = f64_to_u64(u64_to_f64(a) + u64_to_f64(b));
                NEXT_AT(ip + OP_LEN_CALL_BUILTIN);
            }
        } else if (bid == 549u && argc >= 1u) {
            uint64_t a = regs[base];
            if (__builtin_expect((a & PTAG_MASK) != PTAG_OBJECT, 1)) {
                regs[dst] = a;
                NEXT_AT(ip + OP_LEN_CALL_BUILTIN);
            }
        } else if (bid == 408u && argc >= 1u) {
            uint64_t a = regs[base];
            if ((a & PTAG_MASK) != PTAG_OBJECT) {
                regs[dst] = ETAG_FALSE;
                NEXT_AT(ip + OP_LEN_CALL_BUILTIN);
            }
            const uint8_t *ap = cage + (uint32_t)a;
            uint32_t ameta, aproto, aprops;
            memcpy(&ameta, ap, 4);
            memcpy(&aproto, ap + 8, 4);
            memcpy(&aprops, ap + 16, 4);
            if ((ameta & 0xffu) != CELL_ARRAY || aproto != vm->array_proto || aprops != 0u
                || (argc >= 2u && regs[base + 1] == ETAG_TRUE && (ameta >> 16) > 1u)) {
                regs[dst] = ETAG_FALSE;
                NEXT_AT(ip + OP_LEN_CALL_BUILTIN);
            }
            if (__builtin_expect(vm->fast_array_valid_epoch == vm->proto_epoch, 1)) {
                regs[dst] = ETAG_TRUE;
                NEXT_AT(ip + OP_LEN_CALL_BUILTIN);
            }
        } else if (bid == 568u && argc >= 1u && !vm->gc_stress
            && vm->obj_proto_enum_clean_epoch == vm->proto_epoch
            && (regs[base] & PTAG_MASK) == PTAG_OBJECT) {
            const uint8_t *fo = cage + (uint32_t)regs[base];
            uint32_t fmeta, fproto;
            memcpy(&fmeta, fo, 4); memcpy(&fproto, fo + 12, 4);
            if ((fmeta & 0xffu) == CELL_OBJECT && (fproto == vm->object_proto || fproto == 0u)) {
                uint64_t fk;
                if (ibex_try_shape_keys_alloc(vm, cage, regs[base], &fk)) {
                    regs[dst] = fk;
                    NEXT_AT(ip + OP_LEN_CALL_BUILTIN);
                }
            }
        } else if (bid == 402u && argc == 2u) {
            uint64_t pbr;
            if (__builtin_expect(ibex_try_private_brand_get(vm, cage, regs[base], regs[base + 1], &pbr), 1)) {
                regs[dst] = pbr;
                NEXT_AT(ip + OP_LEN_CALL_BUILTIN);
            }
        } else if (bid == 576u && argc == 2u) {
            uint64_t next_v = regs[base + 1];
            if (__builtin_expect((next_v & PTAG_MASK) == PTAG_OBJECT, 1)) {
                uint64_t nhdr; memcpy(&nhdr, cage + (uint32_t)next_v, 8);
                if (__builtin_expect(((uint32_t)nhdr & 0xffu) == CELL_NATIVE_FN && (uint32_t)(nhdr >> 32) == 409u, 1)) {
                    uint64_t ires = ETAG_UNDEFINED;
                    if (__builtin_expect(ibex_try_call_coll_fast(vm, cage, 409u, regs[base], NULL, 0u, &ires), 1)) {
                        uint32_t done_sv; memcpy(&done_sv, cage + (uint32_t)ires + 20, 4);
                        regs[dst] = (done_sv == SV_TRUE) ? ETAG_UNDEFINED : ires;
                        NEXT_AT(ip + OP_LEN_CALL_BUILTIN);
                    }
                }
            }
        } else if (bid == 581u && argc == 1u) {
            uint64_t a = regs[base];
            if (__builtin_expect((a != ETAG_UNDEFINED) & (a != ETAG_NULL), 1)) {
                regs[dst] = ETAG_UNDEFINED;
                NEXT_AT(ip + OP_LEN_CALL_BUILTIN);
            }
        }
        PREP_SLOW(); vm->fuel_budget_left = budget;
        uint64_t r = ibex_slow_call_builtin(vm, bid, &regs[base], argc);
        budget = vm->fuel_budget_left; CHECK_SLOW_STATUS();
        regs[dst] = r; NEXT_AT(ip + OP_LEN_CALL_BUILTIN);
    }

    OP_LABEL(OP_NEW_CLOSURE1, new_closure1) { sh_u32 = rd_u16(ip + 2); sh_u8 = ip[4]; sh_next = ip + OP_LEN_NEW_CLOSURE1; goto L_new_closure1_body; }
    OP_LABEL(OP_NEW_CLOSURE1_8, new_closure1_8) { sh_u32 = ip[2]; sh_u8 = ip[3]; sh_next = ip + OP_LEN_NEW_CLOSURE1_8; goto L_new_closure1_body; }

    OP_LABEL(OP_CALL0, call0) {
        uint8_t dst = ip[1];
        uint64_t callee_v = regs[ip[2]];
        TRY_CALL_CLOSURE(callee_v, ETAG_UNDEFINED, ip + OP_LEN_CALL0, dst, OP_LEN_CALL0, 0u, 1, {
            if (nregs == 1u) { new_regs[0] = ETAG_UNDEFINED; }
            else if (nregs == 2u) { new_regs[0] = ETAG_UNDEFINED; new_regs[1] = ETAG_UNDEFINED; }
            else { fill_undef_regs(new_regs, 0, nregs); }
        });
        CALL_NATIVE_SLOW(callee_v, ETAG_UNDEFINED, NULL, 0u, dst, ip + OP_LEN_CALL0);
    }

    OP_LABEL(OP_CALL1, call1) {
        uint8_t dst = ip[1];
        uint64_t callee_v = regs[ip[2]];
        TRY_CALL_CLOSURE(callee_v, ETAG_UNDEFINED, ip + OP_LEN_CALL1, dst, OP_LEN_CALL1, 1u, 1, {
            new_regs[0] = regs[ip[3]];
            if (nregs > 1u) fill_undef_regs(new_regs, 1u, nregs);
        });
        uint64_t _ab[1] = { regs[ip[3]] };
        CALL_NATIVE_SLOW(callee_v, ETAG_UNDEFINED, _ab, 1u, dst, ip + OP_LEN_CALL1);
    }

    OP_LABEL(OP_CALL2, call2) {
        uint8_t dst = ip[1];
        uint64_t callee_v = regs[ip[2]];
        TRY_CALL_CLOSURE(callee_v, ETAG_UNDEFINED, ip + OP_LEN_CALL2, dst, OP_LEN_CALL2, 2u, 1, {
            new_regs[0] = regs[ip[3]];
            new_regs[1] = regs[ip[4]];
            if (nregs > 2u) fill_undef_regs(new_regs, 2u, nregs);
        });
        uint64_t _ab[2] = { regs[ip[3]], regs[ip[4]] };
        CALL_NATIVE_SLOW(callee_v, ETAG_UNDEFINED, _ab, 2u, dst, ip + OP_LEN_CALL2);
    }

    OP_LABEL(OP_CALL3, call3) {
        uint8_t dst = ip[1];
        uint64_t callee_v = regs[ip[2]];
        TRY_CALL_CLOSURE(callee_v, ETAG_UNDEFINED, ip + OP_LEN_CALL3, dst, OP_LEN_CALL3, 3u, 1, {
            new_regs[0] = regs[ip[3]]; new_regs[1] = regs[ip[4]]; new_regs[2] = regs[ip[5]];
            if (nregs > 3u) fill_undef_regs(new_regs, 3u, nregs);
        });
        uint64_t _ab[3] = { regs[ip[3]], regs[ip[4]], regs[ip[5]] };
        CALL_NATIVE_SLOW(callee_v, ETAG_UNDEFINED, _ab, 3u, dst, ip + OP_LEN_CALL3);
    }

    OP_LABEL(OP_CALL_PROP0, call_prop0) { sh_u8 = ip[5]; goto L_call_prop0_body; }
    OP_LABEL(OP_CALL_PROP0_8, call_prop0_8) { sh_u8 = ip[4]; goto L_call_prop0_body; }

    OP_LABEL(OP_NEW_REST_ARRAY, new_rest_array) {
        PREP_SLOW();
        uint64_t r = ibex_slow_new_rest_array(vm, ip[2]);
        CHECK_SLOW_STATUS();
        regs[ip[1]] = r;
        NEXT_AT(ip + OP_LEN_NEW_REST_ARRAY);
    }

    OP_LABEL(OP_THROW, throw_op) { HANDLE_THROW(regs[ip[1]]); }
    OP_LABEL(OP_INSTANCE_OF, instanceof_op) {
        uint32_t r = 0u;
        if (__builtin_expect(!ibex_rt_instanceof_fast(vm, cage, regs[ip[2]], regs[ip[3]], &r), 0)) {
            PREP_SLOW();
            r = ibex_slow_instanceof(vm, regs[ip[2]], regs[ip[3]]);
            CHECK_SLOW_STATUS();
        }
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + OP_LEN_INSTANCE_OF);
    }
    OP_LABEL(OP_IN, in_op) {
        PREP_SLOW();
        uint32_t r = ibex_slow_in(vm, regs[ip[2]], regs[ip[3]]);
        CHECK_SLOW_STATUS();
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + OP_LEN_IN);
    }
