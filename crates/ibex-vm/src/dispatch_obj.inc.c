/*
 * Dispatch handler slice: objects, shapes, arrays, PICs, properties.
 * Included inside `ibex_dispatch_enter` in `dispatch.c` (single computed-goto TU).
 *
 * @ref LLP 0005.002#step-0--pure-include-split-of-dispatchc-independent-zero-behavioral-change — object/array slice
 */

    OP_LABEL(OP_NEW_OBJECT, new_object) {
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
            NEXT_AT(ip + OP_LEN_NEW_OBJECT);
        }
        PREP_SLOW();
        uint64_t r = ibex_slow_new_object(vm, cap);
        CHECK_SLOW_STATUS();
        regs[dst] = r;
        NEXT_AT(ip + OP_LEN_NEW_OBJECT);
    }

    OP_LABEL(OP_NEW_OBJECT_WITH_BUFFER, new_object_buf) { sh_u32 = rd_u16(ip + 2); goto L_new_object_buf_body; }
    OP_LABEL(OP_NEW_OBJECT_WITH_BUFFER8, new_object_buf8) { sh_u32 = ip[2]; goto L_new_object_buf_body; }
    OP_LABEL(OP_GET_BY_ID, get_by_id) { sh_u8 = ip[5]; sh_next = ip + OP_LEN_GET_BY_ID; goto L_get_by_id_body; }
    OP_LABEL(OP_GET_BY_ID8, get_by_id8) { sh_u8 = ip[4]; sh_next = ip + OP_LEN_GET_BY_ID8; goto L_get_by_id_body; }
    OP_LABEL(OP_PUT_BY_ID, put_by_id) { sh_u8 = ip[5]; goto L_put_by_id_body; }
    OP_LABEL(OP_PUT_BY_ID8, put_by_id8) { sh_u8 = ip[4]; goto L_put_by_id_body; }

    OP_LABEL(OP_GET_BY_VAL, get_by_val) {
        uint8_t dst = ip[1], obj_r = ip[2], key_r = ip[3];
        uint64_t ov = regs[obj_r], kv = regs[key_r];
        /* IEEE-754 bits < 0x41e0000000000000 <=> finite +0.0 <= kd < 2^31 (excludes NaN, -0, neg, >=2^31, all tags). */
        if (__builtin_expect(((ov & PTAG_MASK) == PTAG_OBJECT) & (kv < UINT64_C(0x41e0000000000000)), 1)) {
            uint32_t idx;
            if (__builtin_expect(kv >= UINT64_C(0x3ff0000000000000), 1)) {
                uint32_t fexp = (uint32_t)(kv >> 52);
                if (__builtin_expect((kv << (fexp - 1011u)) != 0u, 0)) goto L_get_by_val_slow;
                uint64_t mant = (kv & UINT64_C(0x000fffffffffffff)) | UINT64_C(0x0010000000000000);
                idx = (uint32_t)(mant >> (1075u - fexp));
            } else if (__builtin_expect(kv == 0u, 1)) {
                idx = 0u;
            } else {
                goto L_get_by_val_slow;
            }
            uint8_t *obj = cage + (uint32_t)ov;
            uint64_t hdr; memcpy(&hdr, obj, 8);
            uint32_t meta = (uint32_t)hdr;
            uint32_t len = (uint32_t)(hdr >> 32);
            uint32_t kind = meta & 0xffu;
            if (__builtin_expect(kind == CELL_OBJECT, 0)) {
                uint64_t bv;
                if (ibex_rt_sym_val_get(vm, cage, obj, meta, len, idx | 0x80000000u, &bv)) {
                    regs[dst] = bv;
                    NEXT_AT(ip + OP_LEN_GET_BY_VAL);
                }
                goto L_get_by_val_slow;
            }
            /* Detached TypedArrays have len == 0, so idx < len checks both bounds and detached in one branch. */
            if (__builtin_expect(idx < len, 1)) {
                if (kind == CELL_ARRAY) {
                    uint32_t st_off; memcpy(&st_off, obj + 12, 4);
                    if (__builtin_expect(st_off != 0u, 1)) {
                        uint8_t *st = cage + st_off;
                        uint32_t st_len; memcpy(&st_len, st + 8, 4);
                        if (__builtin_expect(idx < st_len, 1)) {
                            if ((meta >> 16) == 0u) {
                                double dv; memcpy(&dv, st + 16 + (size_t)idx * 8u, 8);
                                regs[dst] = f64_to_u64(dv);
                                NEXT_AT(ip + OP_LEN_GET_BY_VAL);
                            } else {
                                uint32_t sv; memcpy(&sv, st + 16 + (size_t)idx * 4u, 4);
                                if (__builtin_expect(sv != SV_EMPTY, 1)) {
                                    regs[dst] = unpack_sv(cage, sv);
                                    NEXT_AT(ip + OP_LEN_GET_BY_VAL);
                                }
                            }
                        }
                    }
                    uint32_t aproto, aprops;
                    memcpy(&aproto, obj + 8, 4); memcpy(&aprops, obj + 16, 4);
                    if (aprops == 0u && aproto == vm->array_proto && vm->array_proto_clean_epoch == vm->proto_epoch) {
                        regs[dst] = ETAG_UNDEFINED;
                        NEXT_AT(ip + OP_LEN_GET_BY_VAL);
                    }
                } else if (kind == CELL_TYPED_ARRAY) {
                    uint64_t tv;
                    if (__builtin_expect(inline_ta_get(vm, cage, obj, meta, idx, &tv), 1)) {
                        regs[dst] = tv;
                        NEXT_AT(ip + OP_LEN_GET_BY_VAL);
                    }
                }
            } else if ((meta & 0xffu) == CELL_ARRAY) {
                uint32_t aproto, aprops;
                memcpy(&aproto, obj + 8, 4); memcpy(&aprops, obj + 16, 4);
                if (aprops == 0u && aproto == vm->array_proto && vm->array_proto_clean_epoch == vm->proto_epoch) {
                    regs[dst] = ETAG_UNDEFINED;
                    NEXT_AT(ip + OP_LEN_GET_BY_VAL);
                }
            }
        } else if (((ov & PTAG_MASK) == PTAG_STRING) & (kv < UINT64_C(0x41e0000000000000))) {
            uint32_t idx;
            if (__builtin_expect(kv >= UINT64_C(0x3ff0000000000000), 1)) {
                uint32_t fexp = (uint32_t)(kv >> 52);
                if (__builtin_expect((kv << (fexp - 1011u)) != 0u, 0)) goto L_get_by_val_slow;
                uint64_t mant = (kv & UINT64_C(0x000fffffffffffff)) | UINT64_C(0x0010000000000000);
                idx = (uint32_t)(mant >> (1075u - fexp));
            } else if (__builtin_expect(kv == 0u, 1)) {
                idx = 0u;
            } else {
                goto L_get_by_val_slow;
            }
            const uint8_t *sc = cage + (uint32_t)ov;
            uint32_t smeta; memcpy(&smeta, sc, 4);
            const uint8_t *sdata;
            uint32_t slen, sbytes;
            if (__builtin_expect(str_raw_view(vm, cage, sc, smeta, &sdata, &slen, &sbytes), 1)) {
                if (__builtin_expect(idx < slen, 1)) {
                    uint16_t cu;
                    if ((smeta & FLAG_TWO_BYTE) == 0u) {
                        cu = sdata[idx];
                    } else {
                        memcpy(&cu, sdata + (size_t)idx * 2u, 2);
                    }
                    if (__builtin_expect(cu < 128u, 1)) {
                        uint32_t cp = vm->ascii_chars[cu];
                        if (__builtin_expect(cp != 0u, 1)) {
                            regs[dst] = PTAG_STRING | (uint64_t)cp;
                            NEXT_AT(ip + OP_LEN_GET_BY_VAL);
                        }
                    }
                } else {
                    regs[dst] = ETAG_UNDEFINED;
                    NEXT_AT(ip + OP_LEN_GET_BY_VAL);
                }
            }
        } else if (((ov & PTAG_MASK) == PTAG_OBJECT) & ((kv & PTAG_MASK) == PTAG_STRING)) {
            uint8_t *obj = cage + (uint32_t)ov;
            uint64_t ohdr; memcpy(&ohdr, obj, 8);
            uint32_t meta = (uint32_t)ohdr;
            if (__builtin_expect((meta & 0xffu) == CELL_OBJECT, 1)) {
                uint64_t bv;
                if (ibex_rt_by_val_get(vm, cage, obj, meta, (uint32_t)(ohdr >> 32), (uint32_t)kv, &bv)) {
                    regs[dst] = bv;
                    NEXT_AT(ip + OP_LEN_GET_BY_VAL);
                }
            }
        } else if (((ov & PTAG_MASK) == PTAG_OBJECT) & ((kv & ETAG_MASK) == ETAG_SYMBOL)) {
            uint8_t *obj = cage + (uint32_t)ov;
            uint64_t ohdr; memcpy(&ohdr, obj, 8);
            uint32_t meta = (uint32_t)ohdr;
            uint32_t ck = meta & 0xffu;
            uint32_t sym_id = (uint32_t)kv;
            if (ck == CELL_OBJECT) {
                uint64_t bv;
                if (ibex_rt_sym_val_get(vm, cage, obj, meta, (uint32_t)(ohdr >> 32), sym_id, &bv)) {
                    regs[dst] = bv;
                    NEXT_AT(ip + OP_LEN_GET_BY_VAL);
                }
            } else if (ck == CELL_ARRAY && sym_id == vm->sym_iterator_id
                       && vm->fast_array_valid_epoch == vm->proto_epoch && vm->array_values_fn != 0u) {
                uint32_t aproto, aprops;
                memcpy(&aproto, obj + 8, 4); memcpy(&aprops, obj + 16, 4);
                if (aprops == 0u && aproto == vm->array_proto) {
                    regs[dst] = PTAG_OBJECT | (uint64_t)vm->array_values_fn;
                    NEXT_AT(ip + OP_LEN_GET_BY_VAL);
                }
            }
        }
    L_get_by_val_slow:
        PREP_SLOW();
        uint64_t r = ibex_slow_get_by_val(vm, ov, kv);
        CHECK_SLOW_STATUS();
        regs[dst] = r;
        NEXT_AT(ip + OP_LEN_GET_BY_VAL);
    }

    OP_LABEL(OP_PUT_BY_VAL, put_by_val) {
        uint8_t obj_r = ip[1], key_r = ip[2], val_r = ip[3];
        uint64_t ov = regs[obj_r], kv = regs[key_r], vv = regs[val_r];
        if (__builtin_expect(((ov & PTAG_MASK) == PTAG_OBJECT) & (kv < UINT64_C(0x41e0000000000000)), 1)) {
            uint32_t idx;
            if (__builtin_expect(kv >= UINT64_C(0x3ff0000000000000), 1)) {
                uint32_t fexp = (uint32_t)(kv >> 52);
                if (__builtin_expect((kv << (fexp - 1011u)) != 0u, 0)) goto L_put_by_val_slow;
                uint64_t mant = (kv & UINT64_C(0x000fffffffffffff)) | UINT64_C(0x0010000000000000);
                idx = (uint32_t)(mant >> (1075u - fexp));
            } else if (__builtin_expect(kv == 0u, 1)) {
                idx = 0u;
            } else {
                goto L_put_by_val_slow;
            }
            uint8_t *obj = cage + (uint32_t)ov;
            uint64_t hdr; memcpy(&hdr, obj, 8);
            uint32_t meta = (uint32_t)hdr;
            uint32_t len = (uint32_t)(hdr >> 32);
            uint32_t kind = meta & 0xffu;
            if (__builtin_expect(kind == CELL_OBJECT, 0)) {
                if (ibex_rt_sym_val_put(vm, cage, (uint32_t)ov, meta, len, idx | 0x80000000u, vv)) {
                    NEXT_AT(ip + OP_LEN_PUT_BY_VAL);
                }
                goto L_put_by_val_slow;
            }
            if (__builtin_expect(idx < len, 1)) {
                if (kind == CELL_TYPED_ARRAY) {
                    if (__builtin_expect(inline_ta_put(vm, cage, obj, meta, idx, vv), 1)) {
                        NEXT_AT(ip + OP_LEN_PUT_BY_VAL);
                    }
                } else if (kind == CELL_ARRAY && (meta & FLAG_FROZEN) == 0u) {
                    uint32_t props_off; memcpy(&props_off, obj + 16, 4);
                    if (props_off != 0u) { goto L_put_by_val_slow; }
                    uint32_t st_off; memcpy(&st_off, obj + 12, 4);
                    if (__builtin_expect(st_off == 0u, 0)) { goto L_put_by_val_slow; }
                    uint16_t ek = (uint16_t)(meta >> 16);
                    if (ek == 0u && vv < FIRST_TAG_BITS) {
                        uint32_t da_len; memcpy(&da_len, cage + st_off + 8, 4);
                        if (idx < da_len) {
                            double dv = u64_to_f64(vv);
                            memcpy(cage + st_off + 16 + (size_t)idx * 8u, &dv, 8);
                            NEXT_AT(ip + OP_LEN_PUT_BY_VAL);
                        }
                    } else if (ek == 1u || ek == 2u) {
                        uint32_t sv_cap, sv_len;
                        memcpy(&sv_cap, cage + st_off + 4, 4);
                        memcpy(&sv_len, cage + st_off + 8, 4);
                        if (idx < sv_cap) {
                            uint32_t sv = pack_sv(vm, fp, &cage, vv);
                            if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { vm->fp = fp; vm->fuel_budget_left = budget; return vm->status; }
                            uint8_t *obj2 = cage + (uint32_t)regs[obj_r];
                            memcpy(&st_off, obj2 + 12, 4);
                            uint8_t *sva = cage + st_off;
                            memcpy(sva + 16 + (size_t)idx * 4u, &sv, 4);
                            if (idx >= sv_len) { uint32_t nl = idx + 1u; memcpy(sva + 8, &nl, 4); }
                            check_write_barrier(vm, cage, st_off, sv);
                            NEXT_AT(ip + OP_LEN_PUT_BY_VAL);
                        }
                    }
                }
            } else if (idx == len && (meta & (0xffu | FLAG_FROZEN)) == CELL_ARRAY
                       && vm->array_proto_clean_epoch == vm->proto_epoch) {
                uint32_t aproto, st_off, props_off;
                memcpy(&aproto, obj + 8, 4); memcpy(&st_off, obj + 12, 4); memcpy(&props_off, obj + 16, 4);
                if (props_off == 0u && aproto == vm->array_proto && st_off != 0u) {
                    uint16_t ek = (uint16_t)(meta >> 16);
                    if (ek == 0u && vv < FIRST_TAG_BITS) {
                        uint32_t da_cap, da_len;
                        memcpy(&da_cap, cage + st_off + 4, 4); memcpy(&da_len, cage + st_off + 8, 4);
                        if (idx == da_len && idx < da_cap) {
                            double dv = u64_to_f64(vv); uint32_t nl = idx + 1u;
                            memcpy(cage + st_off + 16 + (size_t)idx * 8u, &dv, 8);
                            memcpy(cage + st_off + 8, &nl, 4); memcpy(obj + 4, &nl, 4);
                            NEXT_AT(ip + OP_LEN_PUT_BY_VAL);
                        }
                    } else if (ek == 1u) {
                        uint32_t sv_cap, sv_len;
                        memcpy(&sv_cap, cage + st_off + 4, 4); memcpy(&sv_len, cage + st_off + 8, 4);
                        if (idx == sv_len && idx < sv_cap) {
                            uint32_t sv = pack_sv(vm, fp, &cage, vv);
                            if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { vm->fp = fp; vm->fuel_budget_left = budget; return vm->status; }
                            uint8_t *obj2 = cage + (uint32_t)regs[obj_r];
                            memcpy(&st_off, obj2 + 12, 4);
                            uint8_t *sva = cage + st_off;
                            uint32_t nl = idx + 1u;
                            memcpy(sva + 16 + (size_t)idx * 4u, &sv, 4);
                            memcpy(sva + 8, &nl, 4); memcpy(obj2 + 4, &nl, 4);
                            check_write_barrier(vm, cage, st_off, sv);
                            NEXT_AT(ip + OP_LEN_PUT_BY_VAL);
                        }
                    }
                }
            }
        } else if (((ov & PTAG_MASK) == PTAG_OBJECT) & ((kv & PTAG_MASK) == PTAG_STRING)) {
            uint32_t obj_off = (uint32_t)ov;
            uint8_t *obj = cage + obj_off;
            uint64_t ohdr; memcpy(&ohdr, obj, 8);
            uint32_t meta = (uint32_t)ohdr;
            if (__builtin_expect((meta & 0xffu) == CELL_OBJECT, 1)) {
                if (ibex_rt_by_val_put(vm, cage, obj_off, meta, (uint32_t)(ohdr >> 32), (uint32_t)kv, vv)) {
                    NEXT_AT(ip + OP_LEN_PUT_BY_VAL);
                }
            }
        } else if (((ov & PTAG_MASK) == PTAG_OBJECT) & ((kv & ETAG_MASK) == ETAG_SYMBOL)) {
            uint32_t obj_off = (uint32_t)ov;
            uint8_t *obj = cage + obj_off;
            uint64_t ohdr; memcpy(&ohdr, obj, 8);
            uint32_t meta = (uint32_t)ohdr;
            if (__builtin_expect((meta & 0xffu) == CELL_OBJECT, 1)) {
                if (ibex_rt_sym_val_put(vm, cage, obj_off, meta, (uint32_t)(ohdr >> 32), (uint32_t)kv, vv)) {
                    NEXT_AT(ip + OP_LEN_PUT_BY_VAL);
                }
            }
        }
    L_put_by_val_slow:
        PREP_SLOW();
        int32_t err = ibex_slow_put_by_val(vm, ov, kv, vv);
        cage = vm->cage_base;
        budget = vm->fuel_budget_left;
        if (__builtin_expect(err != 0, 0)) {
            if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception);
            return vm->status;
        }
        NEXT_AT(ip + OP_LEN_PUT_BY_VAL);
    }

    OP_LABEL(OP_NEW_ARRAY, new_array) { sh_u32 = rd_u16(ip + 2); sh_next = ip + OP_LEN_NEW_ARRAY; goto L_new_array_body; }
    OP_LABEL(OP_NEW_ARRAY8, new_array8) { sh_u32 = ip[2]; sh_next = ip + OP_LEN_NEW_ARRAY8; goto L_new_array_body; }
    OP_LABEL(OP_NEW_ARRAY_WITH_BUFFER, new_array_buf) { sh_u32 = rd_u16(ip + 2); goto L_new_array_buf_body; }
    OP_LABEL(OP_NEW_ARRAY_WITH_BUFFER8, new_array_buf8) { sh_u32 = ip[2]; goto L_new_array_buf_body; }

    OP_LABEL(OP_ARRAY_PUSH, array_push) {
        uint64_t av = regs[ip[1]], vv = regs[ip[2]];
        if (__builtin_expect((av & PTAG_MASK) == PTAG_OBJECT, 1)) {
            uint32_t arr_off = (uint32_t)av;
            uint8_t *ar = cage + arr_off;
            uint32_t meta; memcpy(&meta, ar, 4);
            uint32_t props_off; memcpy(&props_off, ar + 16, 4);
            if (__builtin_expect((meta & (0xffu | FLAG_FROZEN)) == CELL_ARRAY && props_off == 0u, 1)) {
                uint32_t len, st_off;
                memcpy(&len, ar + 4, 4);
                memcpy(&st_off, ar + 12, 4);
                uint16_t ek = (uint16_t)(meta >> 16);
                if (st_off != 0u && ek == 0u && vv < FIRST_TAG_BITS) {
                    uint8_t *da = cage + st_off;
                    uint32_t cap; memcpy(&cap, da + 4, 4);
                    if (__builtin_expect(len < cap, 1)) {
                        double d = u64_to_f64(vv);
                        uint32_t nlen = len + 1u;
                        memcpy(da + 16 + (size_t)len * 8u, &d, 8);
                        memcpy(da + 8, &nlen, 4);
                        memcpy(ar + 4, &nlen, 4);
                        NEXT_AT(ip + OP_LEN_ARRAY_PUSH);
                    }
                } else if (ek == 0u && len == 0u) {
                    if (ibex_try_array_push_empty_sv(vm, cage, arr_off, ar, meta, vv)) {
                        NEXT_AT(ip + OP_LEN_ARRAY_PUSH);
                    }
                } else if (st_off != 0u && ek != 0u) {
                    uint8_t *sva = cage + st_off;
                    uint32_t cap; memcpy(&cap, sva + 4, 4);
                    if (__builtin_expect(len < cap, 1)) {
                        uint32_t sv = pack_sv(vm, fp, &cage, vv);
                        if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { vm->fp = fp; return vm->status; }
                        arr_off = (uint32_t)regs[ip[1]];
                        ar = cage + arr_off;
                        memcpy(&st_off, ar + 12, 4);
                        sva = cage + st_off;
                        uint32_t nlen = len + 1u;
                        memcpy(sva + 16 + (size_t)len * 4u, &sv, 4);
                        memcpy(sva + 8, &nlen, 4);
                        memcpy(ar + 4, &nlen, 4);
                        check_write_barrier(vm, cage, st_off, sv);
                        NEXT_AT(ip + OP_LEN_ARRAY_PUSH);
                    }
                }
            }
        }
        PREP_SLOW();
        (void)ibex_slow_array_push(vm, av, vv);
        CHECK_SLOW_STATUS();
        NEXT_AT(ip + OP_LEN_ARRAY_PUSH);
    }

    OP_LABEL(OP_GET_LENGTH, get_length) {
        uint64_t ov = regs[ip[2]];
        if ((ov & PTAG_MASK) == PTAG_OBJECT) {
            uint8_t *obj = cage + (uint32_t)ov;
            uint32_t meta; memcpy(&meta, obj, 4);
            uint32_t kind = meta & 0xffu;
            if (kind == CELL_ARRAY) {
                uint32_t len; memcpy(&len, obj + 4, 4);
                double d = (double)len; uint64_t u; memcpy(&u, &d, 8);
                regs[ip[1]] = u;
                NEXT_AT(ip + OP_LEN_GET_LENGTH);
            }
            if (kind == CELL_OBJECT || kind == CELL_CLOSURE) {
                uint64_t lv;
                int lr = ibex_rt_obj_get_length(vm, cage, obj, meta, &lv);
                if (lr == 1) {
                    regs[ip[1]] = lv;
                    NEXT_AT(ip + OP_LEN_GET_LENGTH);
                } else if (lr == 2) {
                    CallFrame *gnxt = NULL; const uint8_t *gcode = NULL;
                    if (__builtin_expect(ibex_try_push_getter_frame(vm, cage, fp, regs, ics, ip + OP_LEN_GET_LENGTH, ip[1], lv, ov, OP_LEN_GET_LENGTH, &gnxt, &gcode), 1)) {
                        FuncExecMeta *gfm = &vm->funcs[gnxt->fn_id];
                        if (__builtin_expect(gfm->aot_fn != NULL, 0)) {
                            CALL_AOT_SLOW(gfm->aot_fn, gnxt, gcode);
                        }
                        fp = gnxt; regs = gnxt->regs; ics = gfm->ics;
                        if (__builtin_expect(--budget == 0u, 0)) { REFILL_BUDGET_AT(gcode); }
                        NEXT_AT(gcode);
                    }
                }
            }
            if (kind == CELL_TYPED_ARRAY && (meta & FLAG_TA_AUTO_LEN) == 0u) {
                uint32_t ab_off, ta_props;
                memcpy(&ab_off, obj + 8, 4);
                memcpy(&ta_props, obj + 32, 4);
                if (ab_off != 0u && ta_props == 0u) {
                    uint8_t *ab = cage + ab_off;
                    uint32_t ab_meta, ab_h; memcpy(&ab_meta, ab, 4); memcpy(&ab_h, ab + 16, 4);
                    uint8_t *_ep; uint32_t _el;
                    if ((ab_meta & 0xffu) == CELL_ARRAY_BUFFER && (ab_meta & FLAG_AB_RESIZABLE) == 0u
                        && ept_resolve(vm, ab_h, EPT_KIND_BUFFER, &_ep, &_el)) {
                        uint32_t len; memcpy(&len, obj + 4, 4);
                        double d = (double)len; uint64_t u; memcpy(&u, &d, 8);
                        regs[ip[1]] = u;
                        NEXT_AT(ip + OP_LEN_GET_LENGTH);
                    }
                }
            }
        } else if ((ov & PTAG_MASK) == PTAG_STRING) {
            uint32_t len; memcpy(&len, cage + (uint32_t)ov + 4, 4);
            double d = (double)len; uint64_t u; memcpy(&u, &d, 8);
            regs[ip[1]] = u;
            NEXT_AT(ip + OP_LEN_GET_LENGTH);
        }
        PREP_SLOW();
        uint64_t r = ibex_slow_get_length(vm, ov);
        CHECK_SLOW_STATUS();
        regs[ip[1]] = r;
        NEXT_AT(ip + OP_LEN_GET_LENGTH);
    }

    OP_LABEL(OP_PUT_OWN_BY_SLOT, put_own_slot) {
        uint8_t obj_r = ip[1], slot = ip[2], val_r = ip[3];
        uint64_t ov = regs[obj_r];
        uint64_t vv = regs[val_r];
        if (__builtin_expect((ov & PTAG_MASK) == PTAG_OBJECT, 1)) {
            uint32_t obj_off = (uint32_t)ov;
            uint32_t meta; memcpy(&meta, cage + obj_off, 4);
            if (__builtin_expect((meta & 0xffu) == CELL_OBJECT && (meta & (FLAG_FROZEN | FLAG_IMMUTABLE_PROTO)) == 0 && slot < (meta >> 16), 1)) {
                uint32_t sv = pack_sv(vm, fp, &cage, vv);
                if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { vm->fp = fp; return vm->status; }
                obj_off = (uint32_t)regs[obj_r];
                memcpy(cage + obj_off + 16 + (size_t)slot * 4u, &sv, 4);
                check_write_barrier(vm, cage, obj_off, sv);
                NEXT_AT(ip + OP_LEN_PUT_OWN_BY_SLOT);
            }
        }
        PREP_SLOW();
        (void)ibex_slow_put_own_slot(vm, ov, slot, vv);
        CHECK_SLOW_STATUS();
        NEXT_AT(ip + OP_LEN_PUT_OWN_BY_SLOT);
    }

    OP_LABEL(OP_NEW_OBJECT_WITH_PROTO, new_object_proto) {
        PREP_SLOW();
        uint64_t r = ibex_slow_new_object_proto(vm, regs[ip[2]], ip[3]);
        CHECK_SLOW_STATUS();
        regs[ip[1]] = r;
        NEXT_AT(ip + OP_LEN_NEW_OBJECT_WITH_PROTO);
    }
    OP_LABEL(OP_DELETE_BY_ID, delete_by_id) {
        PREP_SLOW();
        uint32_t r = ibex_slow_delete_by_id(vm, regs[ip[2]], rd_u16(ip + 3));
        CHECK_SLOW_STATUS();
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + OP_LEN_DELETE_BY_ID);
    }
    OP_LABEL(OP_DELETE_BY_VAL, delete_by_val) {
        PREP_SLOW();
        uint32_t r = ibex_slow_delete_by_val(vm, regs[ip[2]], regs[ip[3]]);
        CHECK_SLOW_STATUS();
        regs[ip[1]] = ETAG_BOOL | r;
        NEXT_AT(ip + OP_LEN_DELETE_BY_VAL);
    }
    OP_LABEL(OP_DEFINE_OWN_BY_ID, define_own_by_id) { sh_u8 = ip[5]; goto L_define_own_by_id_body; }
    OP_LABEL(OP_DEFINE_OWN_BY_ID8, define_own_by_id8) { sh_u8 = ip[4]; goto L_define_own_by_id_body; }
