/*
 * Dispatch handler slice: returns, closures, upvalue cells, calls, exceptions, misc ops.
 * Included inside `ibex_dispatch_enter` in `dispatch.c` (single computed-goto TU).
 *
 * @ref LLP 0005.002#step-0--pure-include-split-of-dispatchc-independent-zero-behavioral-change — call/closure/exception slice
 */

    OP_LABEL(OP_RET, ret) {
        uint64_t ret_v = regs[ip[1]];
        if (__builtin_expect((int32_t)fp->mod_id < 0 && (ret_v & PTAG_MASK) != PTAG_OBJECT, 0)) {
            if (__builtin_expect((vm->funcs[fp->fn_id].flags & FUNC_FLAG_DERIVED_CTOR) != 0u, 0)) {
                if (fp == vm->entry_fp) {
                    vm->fp = fp; vm->cur_ip = ip; vm->fuel_budget_left = budget;
                    ibex_slow_derived_ctor_bad_ret(vm, ret_v);
                    return DISPATCH_THROW;
                }
                const uint8_t *nip = fp->saved_ip;
                uint8_t op_len = fp->call_len;
                uint64_t *pregs = fp->saved_regs;
                Pic4 *pics = fp->saved_ics;
                fp--; regs = pregs; ics = pics; ip = nip - op_len;
                vm->fp = fp; vm->cur_ip = ip; vm->fuel_budget_left = budget;
                ibex_slow_derived_ctor_bad_ret(vm, ret_v);
                HANDLE_THROW(vm->exception);
            }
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
        if (__builtin_expect((int32_t)fp->mod_id < 0 && (vm->funcs[fp->fn_id].flags & FUNC_FLAG_DERIVED_CTOR) != 0u, 0)) {
            if (fp == vm->entry_fp) {
                vm->fp = fp; vm->cur_ip = ip; vm->fuel_budget_left = budget;
                ibex_slow_derived_ctor_bad_ret(vm, ETAG_UNDEFINED);
                return DISPATCH_THROW;
            }
            const uint8_t *nip = fp->saved_ip;
            uint8_t op_len = fp->call_len;
            uint64_t *pregs = fp->saved_regs;
            Pic4 *pics = fp->saved_ics;
            fp--; regs = pregs; ics = pics; ip = nip - op_len;
            vm->fp = fp; vm->cur_ip = ip; vm->fuel_budget_left = budget;
            ibex_slow_derived_ctor_bad_ret(vm, ETAG_UNDEFINED);
            HANDLE_THROW(vm->exception);
        }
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

    OP_LABEL(OP_NEW_CLOSURE, new_closure) {
        uint8_t dst = ip[1];
        uint16_t fn_id = rd_u16(ip + 2);
        uint8_t nuv = ip[4];
        uint32_t sz = (24u + (uint32_t)nuv * 4u + 7u) & ~7u;
        if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + sz <= vm->nursery_end, 1)) {
            uint32_t off = vm->nursery_ptr;
            vm->nursery_ptr = off + sz;
            uint8_t *p = cage + off;
            uint64_t w0 = (uint64_t)(CELL_CLOSURE | ((uint32_t)nuv << 16)) | ((uint64_t)fn_id << 32);
            uint64_t w1 = (uint64_t)vm->function_proto;
            uint64_t w2 = ((uint64_t)vm->cur_module_id) << 32;
            memcpy(p, &w0, 8);
            memcpy(p + 8, &w1, 8);
            memcpy(p + 16, &w2, 8);
            if (__builtin_expect(nuv <= 2u, 1)) {
                uint32_t *uvs = (uint32_t *)(p + 24);
                if (nuv >= 1u) uvs[0] = SV_UNDEFINED;
                if (nuv == 2u) uvs[1] = SV_UNDEFINED;
            } else {
                uint32_t *uvs = (uint32_t *)(p + 24);
                for (uint8_t _i = 0; _i < nuv; _i++) uvs[_i] = SV_UNDEFINED;
            }
            regs[dst] = PTAG_OBJECT | (uint64_t)off;
            NEXT_AT(ip + OP_LEN_NEW_CLOSURE);
        }
        PREP_SLOW();
        uint64_t r = ibex_slow_new_closure(vm, fn_id, nuv);
        CHECK_SLOW_STATUS();
        regs[dst] = r;
        NEXT_AT(ip + OP_LEN_NEW_CLOSURE);
    }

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
        slow_callee = callee_v; slow_this = regs[base + 1];
        slow_args = &regs[base + 2]; slow_argc = argc;
        slow_dst = dst; slow_ret_ip = ip + OP_LEN_CALL;
        goto L_call_native_slow;
    }

    OP_LABEL(OP_CONSTRUCT, construct) {
        uint8_t dst = ip[1], base = ip[2], argc = ip[3];
        CallFrame *cnxt = NULL;
        const uint8_t *ccode = NULL;
        if (__builtin_expect(ibex_try_construct_fast(vm, cage, fp, regs, ics, ip + OP_LEN_CONSTRUCT, dst, base, argc, &cnxt, &ccode), 1)) {
            FuncExecMeta *cfm = &vm->funcs[cnxt->fn_id];
            if (__builtin_expect(cfm->aot_fn != NULL, 0)) {
                slow_aot_fn = cfm->aot_fn; slow_aot_nxt = cnxt; slow_aot_code = ccode;
                goto L_call_aot_slow;
            }
            fp = cnxt; regs = cnxt->regs; ics = cfm->ics;
            if (__builtin_expect(--budget == 0u, 0)) { REFILL_BUDGET_AT(ccode); }
            NEXT_AT(ccode);
        }
        if ((regs[base] & PTAG_MASK) == PTAG_OBJECT) {
            uint64_t ch; memcpy(&ch, cage + (uint32_t)regs[base], 8);
            if (((uint32_t)ch & 0xffu) == CELL_NATIVE_FN) {
                uint32_t nbid = (uint32_t)(ch >> 32);
                uint64_t ar;
                if (argc == 1u && nbid == 30u
                    && inline_try_array_ctor_fast(vm, cage, &regs[base + 2], 1u, &ar)) {
                    regs[dst] = ar;
                    NEXT_AT(ip + OP_LEN_CONSTRUCT);
                } else if ((nbid == 230u || nbid == 210u || nbid == 220u) && argc <= 1u
                    && ibex_try_construct_coll_fast(vm, cage, nbid, &regs[base + 2], argc, &ar)) {
                    regs[dst] = ar;
                    NEXT_AT(ip + OP_LEN_CONSTRUCT);
                }
                if (argc == 1u && nbid == 220u
                    && ibex_try_new_set_from_array_fast(vm, cage, regs[base + 2], &ar)) {
                    regs[dst] = ar;
                    NEXT_AT(ip + OP_LEN_CONSTRUCT);
                }
            }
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
        } else if (bid == 402u && argc == 2u) {
            uint64_t pbr;
            if (__builtin_expect(ibex_try_private_brand_get(vm, cage, regs[base], regs[base + 1], &pbr), 1)) {
                regs[dst] = pbr;
                NEXT_AT(ip + OP_LEN_CALL_BUILTIN);
            }
        } else if (bid == 412u || bid == 413u || bid == 415u) {
            CallFrame *snxt = NULL;
            const uint8_t *scode = NULL;
            if (argc >= 2u && (regs[base + 1] & PTAG_MASK) == PTAG_OBJECT
                && ibex_try_call_super_fast(vm, cage, fp, regs, ics, ip + OP_LEN_CALL_BUILTIN, dst, bid, base, argc, &snxt, &scode)) {
                FuncExecMeta *sfm = &vm->funcs[snxt->fn_id];
                if (__builtin_expect(sfm->aot_fn != NULL, 0)) {
                    slow_aot_fn = sfm->aot_fn; slow_aot_nxt = snxt; slow_aot_code = scode;
                    goto L_call_aot_slow;
                }
                fp = snxt; regs = snxt->regs; ics = sfm->ics;
                if (__builtin_expect(--budget == 0u, 0)) { REFILL_BUDGET_AT(scode); }
                NEXT_AT(scode);
            }
            if (bid == 412u) {
                uint64_t br;
                if (__builtin_expect(ibex_try_call_builtin_extra(vm, cage, bid, &regs[base], argc, &br), 1)) {
                    regs[dst] = br;
                    NEXT_AT(ip + OP_LEN_CALL_BUILTIN);
                }
            }
        } else if (bid == 407u && argc >= 2u && argc <= 4u) {
            uint64_t rr;
            if (__builtin_expect(ibex_try_object_rest_fast(vm, cage, &regs[base], argc, &rr), 1)) {
                regs[dst] = rr;
                NEXT_AT(ip + OP_LEN_CALL_BUILTIN);
            }
        } else if (bid == 503u && argc == 1u) {
            uint64_t gpr;
            if (__builtin_expect(ibex_try_set_generator_proto_fast(vm, cage, regs[base], fp->closure, &gpr), 1)) {
                regs[dst] = gpr;
                NEXT_AT(ip + OP_LEN_CALL_BUILTIN);
            }
        } else if (bid == 572u && argc == 3u) {
            uint64_t awr;
            if (ibex_try_await_promise_pending_fast(vm, cage, &regs[base], argc, &awr)) {
                regs[dst] = awr;
                NEXT_AT(ip + OP_LEN_CALL_BUILTIN);
            }
        } else if (bid == 568u || bid == 502u || bid == 410u || bid == 170u || bid == 571u || bid == 411u || bid == 250u || bid == 574u) {
            uint64_t br;
            if (__builtin_expect(ibex_try_call_builtin_extra(vm, cage, bid, &regs[base], argc, &br), 1)) {
                regs[dst] = br;
                NEXT_AT(ip + OP_LEN_CALL_BUILTIN);
            }
        }
        PREP_SLOW(); vm->fuel_budget_left = budget;
        uint64_t r = ibex_slow_call_builtin(vm, bid, &regs[base], argc);
        budget = vm->fuel_budget_left; CHECK_SLOW_STATUS();
        regs[dst] = r; NEXT_AT(ip + OP_LEN_CALL_BUILTIN);
    }

    OP_LABEL(OP_NEW_CLOSURE1, new_closure1) {
        uint8_t dst = ip[1], uv_r = ip[4];
        uint16_t fn_id = rd_u16(ip + 2);
        uint32_t sv;
        if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + 32u <= vm->nursery_end && pack_sv_noalloc(regs[uv_r], &sv), 1)) {
            uint32_t off = vm->nursery_ptr;
            vm->nursery_ptr = off + 32u;
            uint8_t *p = cage + off;
            uint64_t w0 = (uint64_t)(CELL_CLOSURE | (1u << 16)) | ((uint64_t)fn_id << 32);
            uint64_t w1 = (uint64_t)vm->function_proto, w2 = ((uint64_t)vm->cur_module_id) << 32, w3 = (uint64_t)sv;
            memcpy(p, &w0, 8); memcpy(p + 8, &w1, 8);
            memcpy(p + 16, &w2, 8); memcpy(p + 24, &w3, 8);
            regs[dst] = PTAG_OBJECT | (uint64_t)off;
            NEXT_AT(ip + OP_LEN_NEW_CLOSURE1);
        }
        PREP_SLOW();
        uint64_t r = ibex_slow_new_closure1(vm, fn_id, regs[uv_r]);
        CHECK_SLOW_STATUS();
        regs[dst] = r; NEXT_AT(ip + OP_LEN_NEW_CLOSURE1);
    }

    OP_LABEL(OP_CALL0, call0) {
        uint8_t dst = ip[1];
        uint64_t callee_v = regs[ip[2]];
        TRY_CALL_CLOSURE(callee_v, ETAG_UNDEFINED, ip + OP_LEN_CALL0, dst, OP_LEN_CALL0, 0u, 1, {
            if (nregs == 1u) { new_regs[0] = ETAG_UNDEFINED; }
            else if (nregs == 2u) { new_regs[0] = ETAG_UNDEFINED; new_regs[1] = ETAG_UNDEFINED; }
            else { fill_undef_regs(new_regs, 0, nregs); }
        });
        slow_callee = callee_v; slow_this = ETAG_UNDEFINED;
        slow_args = NULL; slow_argc = 0u;
        slow_dst = dst; slow_ret_ip = ip + OP_LEN_CALL0;
        goto L_call_native_slow;
    }

    OP_LABEL(OP_CALL1, call1) {
        uint8_t dst = ip[1];
        uint64_t callee_v = regs[ip[2]];
        TRY_CALL_CLOSURE(callee_v, ETAG_UNDEFINED, ip + OP_LEN_CALL1, dst, OP_LEN_CALL1, 1u, 1, {
            new_regs[0] = regs[ip[3]];
            if (nregs > 1u) fill_undef_regs(new_regs, 1u, nregs);
        });
        slow_callee = callee_v; slow_this = ETAG_UNDEFINED;
        slow_abuf[0] = regs[ip[3]]; slow_args = slow_abuf; slow_argc = 1u;
        slow_dst = dst; slow_ret_ip = ip + OP_LEN_CALL1;
        goto L_call_native_slow;
    }

    OP_LABEL(OP_CALL2, call2) {
        uint8_t dst = ip[1];
        uint64_t callee_v = regs[ip[2]];
        TRY_CALL_CLOSURE(callee_v, ETAG_UNDEFINED, ip + OP_LEN_CALL2, dst, OP_LEN_CALL2, 2u, 1, {
            new_regs[0] = regs[ip[3]];
            new_regs[1] = regs[ip[4]];
            if (nregs > 2u) fill_undef_regs(new_regs, 2u, nregs);
        });
        slow_callee = callee_v; slow_this = ETAG_UNDEFINED;
        slow_abuf[0] = regs[ip[3]]; slow_abuf[1] = regs[ip[4]];
        slow_args = slow_abuf; slow_argc = 2u;
        slow_dst = dst; slow_ret_ip = ip + OP_LEN_CALL2;
        goto L_call_native_slow;
    }

    OP_LABEL(OP_CALL3, call3) {
        uint8_t dst = ip[1];
        uint64_t callee_v = regs[ip[2]];
        TRY_CALL_CLOSURE(callee_v, ETAG_UNDEFINED, ip + OP_LEN_CALL3, dst, OP_LEN_CALL3, 3u, 1, {
            new_regs[0] = regs[ip[3]]; new_regs[1] = regs[ip[4]]; new_regs[2] = regs[ip[5]];
            if (nregs > 3u) fill_undef_regs(new_regs, 3u, nregs);
        });
        slow_callee = callee_v; slow_this = ETAG_UNDEFINED;
        slow_abuf[0] = regs[ip[3]]; slow_abuf[1] = regs[ip[4]]; slow_abuf[2] = regs[ip[5]];
        slow_args = slow_abuf; slow_argc = 3u;
        slow_dst = dst; slow_ret_ip = ip + OP_LEN_CALL3;
        goto L_call_native_slow;
    }

    OP_LABEL(OP_CALL_PROP0, call_prop0) {
        uint8_t dst = ip[1];
        uint64_t ov = regs[ip[2]], callee_v = ETAG_UNDEFINED;
        if (__builtin_expect(!inline_pic_get_obj(vm, cage, ov, &ics[ip[5]], &callee_v), 0)) {
            if (!(ics[ip[5]].entries[3].shape_id != 0u && ibex_try_call_prop_mega_get(vm, cage, ov, rd_u16(ip + 3), &callee_v))) {
                PREP_SLOW();
                uint64_t ov_tmp = ov;
                callee_v = ibex_slow_get_prop_for_call(vm, &ov_tmp, rd_u16(ip + 3), &ics[ip[5]]);
                ov = ov_tmp;
                CHECK_SLOW_STATUS();
            }
        }
        TRY_CALL_CLOSURE(callee_v, ov, ip + OP_LEN_CALL_PROP0, dst, OP_LEN_CALL_PROP0, 0u, 0, {
            if (nregs == 1u) { new_regs[0] = ETAG_UNDEFINED; }
            else if (nregs == 2u) { new_regs[0] = ETAG_UNDEFINED; new_regs[1] = ETAG_UNDEFINED; }
            else { fill_undef_regs(new_regs, 0, nregs); }
        });
        slow_callee = callee_v; slow_this = ov;
        slow_args = NULL; slow_argc = 0u;
        slow_dst = dst; slow_ret_ip = ip + OP_LEN_CALL_PROP0;
        goto L_call_native_slow;
    }

    OP_LABEL(OP_CALL_PROP1, call_prop1) {
        uint8_t dst = ip[1], a0_r = ip[3];
        uint64_t ov = regs[ip[2]], a0 = regs[a0_r], callee_v = ETAG_UNDEFINED;
        if (__builtin_expect(!inline_pic_get_obj(vm, cage, ov, &ics[ip[6]], &callee_v), 0)) {
            if (!(ics[ip[6]].entries[3].shape_id != 0u && ibex_try_call_prop_mega_get(vm, cage, ov, rd_u16(ip + 4), &callee_v))) {
                PREP_SLOW();
                uint64_t ov_tmp = ov;
                callee_v = ibex_slow_get_prop_for_call(vm, &ov_tmp, rd_u16(ip + 4), &ics[ip[6]]);
                ov = ov_tmp;
                CHECK_SLOW_STATUS();
                a0 = regs[a0_r];
            }
        }
        TRY_CALL_CLOSURE(callee_v, ov, ip + OP_LEN_CALL_PROP1, dst, OP_LEN_CALL_PROP1, 1u, 0, {
            new_regs[0] = a0;
            if (nregs > 1u) fill_undef_regs(new_regs, 1u, nregs);
        });
        if (__builtin_expect(((ov & PTAG_MASK) == PTAG_STRING) & (a0 < FIRST_TAG_BITS) & ((callee_v & PTAG_MASK) == PTAG_OBJECT), 0)) {
            uint64_t nch; memcpy(&nch, cage + (uint32_t)callee_v, 8);
            if (__builtin_expect(((uint32_t)nch & 0xffu) == CELL_NATIVE_FN && (uint32_t)(nch >> 32) == 73u, 1)) {
                const uint8_t *sc = cage + (uint32_t)ov;
                uint64_t shdr; memcpy(&shdr, sc, 8);
                if (__builtin_expect(((uint32_t)shdr & (0xffu | FLAG_TWO_BYTE)) == CELL_STRING_INLINE, 1)) {
                    uint32_t slen = (uint32_t)(shdr >> 32);
                    double di = u64_to_f64(a0);
                    if (__builtin_expect(di >= 0.0 && di < (double)slen, 1)) {
                        uint32_t ii = (uint32_t)di;
                        if (__builtin_expect((double)ii == di, 1)) {
                            regs[dst] = f64_to_u64((double)sc[16 + ii]);
                            NEXT_AT(ip + OP_LEN_CALL_PROP1);
                        }
                    }
                }
            }
        }
        slow_callee = callee_v; slow_this = ov;
        slow_abuf[0] = a0;
        slow_args = slow_abuf; slow_argc = 1u;
        slow_dst = dst; slow_ret_ip = ip + OP_LEN_CALL_PROP1;
        goto L_call_native_slow;
    }

    OP_LABEL(OP_CALL_PROP2, call_prop2) {
        /* @ref LLP 0007.021#21-op_call_prop1-0x63--op_call_prop2-0x64--c-non-zero-typedarrayfill-ibex-bc-ibex-compile-ibex-vm-ibex-aot-formal — fused 2-arg property method call */
        uint8_t dst = ip[1], a0_r = ip[3], a1_r = ip[4];
        uint64_t ov = regs[ip[2]], a0 = regs[a0_r], a1 = regs[a1_r], callee_v = ETAG_UNDEFINED;
        if (__builtin_expect(!inline_pic_get_obj(vm, cage, ov, &ics[ip[7]], &callee_v), 0)) {
            if (!(ics[ip[7]].entries[3].shape_id != 0u && ibex_try_call_prop_mega_get(vm, cage, ov, rd_u16(ip + 5), &callee_v))) {
                PREP_SLOW();
                uint64_t ov_tmp = ov;
                callee_v = ibex_slow_get_prop_for_call(vm, &ov_tmp, rd_u16(ip + 5), &ics[ip[7]]);
                ov = ov_tmp;
                CHECK_SLOW_STATUS();
                a0 = regs[a0_r]; a1 = regs[a1_r];
            }
        }
        TRY_CALL_CLOSURE(callee_v, ov, ip + OP_LEN_CALL_PROP2, dst, OP_LEN_CALL_PROP2, 2u, 0, {
            new_regs[0] = a0; new_regs[1] = a1;
            if (nregs > 2u) fill_undef_regs(new_regs, 2u, nregs);
        });
        slow_callee = callee_v; slow_this = ov;
        slow_abuf[0] = a0; slow_abuf[1] = a1; slow_args = slow_abuf; slow_argc = 2u;
        slow_dst = dst; slow_ret_ip = ip + OP_LEN_CALL_PROP2;
        goto L_call_native_slow;
    }
    OP_LABEL(OP_NEW_REST_ARRAY, new_rest_array) {
        uint64_t r;
        if (__builtin_expect(ibex_try_new_rest_array_fast(vm, cage, fp, ip[2], &r), 1)) {
            regs[ip[1]] = r;
            NEXT_AT(ip + OP_LEN_NEW_REST_ARRAY);
        }
        PREP_SLOW();
        r = ibex_slow_new_rest_array(vm, ip[2]);
        CHECK_SLOW_STATUS();
        regs[ip[1]] = r;
        NEXT_AT(ip + OP_LEN_NEW_REST_ARRAY);
    }

    OP_LABEL(OP_THROW, throw_op) { HANDLE_THROW(regs[ip[1]]); }
    OP_LABEL(OP_INSTANCE_OF, instanceof_op) {
        PREP_SLOW();
        uint32_t r = ibex_slow_instanceof(vm, regs[ip[2]], regs[ip[3]]);
        CHECK_SLOW_STATUS();
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + OP_LEN_INSTANCE_OF);
    }
    OP_LABEL(OP_IN, in_op) {
        uint64_t kv = regs[ip[2]], ov = regs[ip[3]];
        if (__builtin_expect(inline_in_dense_array(vm, cage, kv, ov), 1)) {
            regs[ip[1]] = ETAG_TRUE;
            NEXT_AT(ip + OP_LEN_IN);
        }
        PREP_SLOW();
        uint32_t r = ibex_slow_in(vm, kv, ov);
        CHECK_SLOW_STATUS();
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + OP_LEN_IN);
    }
