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

    OP_LABEL(OP_NEW_OBJECT_WITH_BUFFER, new_object_buf) {
        uint8_t dst = ip[1];
        uint16_t tid = rd_u16(ip + 2);
        uint64_t obj_v;
        if (__builtin_expect(inline_new_object_buf_fast(vm, cage, tid, &obj_v), 1)) {
            regs[dst] = obj_v;
            NEXT_AT(ip + OP_LEN_NEW_OBJECT_WITH_BUFFER);
        }
        PREP_SLOW();
        uint64_t r = ibex_slow_new_object_buf(vm, tid);
        CHECK_SLOW_STATUS();
        regs[dst] = r;
        NEXT_AT(ip + OP_LEN_NEW_OBJECT_WITH_BUFFER);
    }

    OP_LABEL(OP_GET_BY_ID, get_by_id) {
        uint8_t dst = ip[1], obj_r = ip[2];
        uint64_t ov = regs[obj_r];
        if (__builtin_expect((ov & PTAG_MASK) == PTAG_OBJECT, 1)) {
            uint8_t *obj = cage + (uint32_t)ov;
            uint64_t ohdr; memcpy(&ohdr, obj, 8);
            uint32_t meta = (uint32_t)ohdr;
            if (__builtin_expect((meta & 0xffu) == CELL_OBJECT, 1)) {
                uint32_t sh = (uint32_t)(ohdr >> 32);
                const PicEntry *e = ics[ip[5]].entries;
                if (__builtin_expect(e->shape_id != sh, 0)) {
                    if (e[1].shape_id == sh) e += 1;
                    else if (e[2].shape_id == sh) e += 2;
                    else if (e[3].shape_id == sh) e += 3;
                    else {
                        if (e[3].shape_id != 0u) {
                            uint64_t mv;
                            int mr = ibex_try_mega_get(vm, cage, obj, meta, sh, rd_u16(ip + 3), &mv);
                            if (mr == 1) {
                                regs[dst] = mv;
                                NEXT_AT(ip + OP_LEN_GET_BY_ID);
                            } else if (mr == 2) {
                                slow_callee = mv; slow_this = ov; slow_dst = dst; slow_ret_ip = ip + OP_LEN_GET_BY_ID;
                                goto L_call_getter_slow;
                            }
                        }
                        goto L_get_by_id_slow;
                    }
                }
                uint32_t ke = e->kind_epoch;
                uint32_t kind = ke & 0xffu;
                if (__builtin_expect(kind == PIC_OWN_INLINE, 1)) {
                    uint64_t val;
                    if (__builtin_expect(inline_read_own_slot(cage, obj, meta >> 16, e->slot, &val), 1)) {
                        regs[dst] = val;
                        NEXT_AT(ip + OP_LEN_GET_BY_ID);
                    }
                } else if (kind == PIC_OWN_OVERFLOW) {
                    uint64_t val;
                    if (__builtin_expect(inline_read_own_slot(cage, obj, meta >> 16, e->aux_u32 + e->slot, &val), 1)) {
                        regs[dst] = val;
                        NEXT_AT(ip + OP_LEN_GET_BY_ID);
                    }
                } else if (kind == PIC_PROTO_INLINE && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
                    uint8_t *holder = cage + e->aux_u32;
                    uint32_t sv; memcpy(&sv, holder + 16 + e->slot * 4u, 4);
                    regs[dst] = unpack_sv(cage, sv);
                    NEXT_AT(ip + OP_LEN_GET_BY_ID);
                } else if (kind == PIC_PROTO_OVERFLOW && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
                    uint32_t ov_off, ov_len, sv;
                    memcpy(&ov_off, cage + e->aux_u32 + 8, 4);
                    if (__builtin_expect(ov_off != 0u, 1)) {
                        memcpy(&ov_len, cage + ov_off + 8, 4);
                        if (__builtin_expect(e->slot < ov_len, 1)) {
                            memcpy(&sv, cage + ov_off + 16 + (size_t)e->slot * 4u, 4);
                            regs[dst] = unpack_sv(cage, sv);
                            NEXT_AT(ip + OP_LEN_GET_BY_ID);
                        }
                    }
                } else if (kind == PIC_ABSENT && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
                    regs[dst] = ETAG_UNDEFINED;
                    NEXT_AT(ip + OP_LEN_GET_BY_ID);
                } else {
                    uint64_t gv;
                    int gr = ibex_try_getter_entry(vm, cage, obj, e, &gv);
                    if (gr == 1) {
                        regs[dst] = gv;
                        NEXT_AT(ip + OP_LEN_GET_BY_ID);
                    } else if (gr == 2) {
                        slow_callee = gv; slow_this = ov; slow_dst = dst; slow_ret_ip = ip + OP_LEN_GET_BY_ID;
                        goto L_call_getter_slow;
                    }
                }
            } else if ((meta & 0xffu) == CELL_PROXY) {
                uint16_t kid = rd_u16(ip + 3);
                if (kid < vm->num_mod_strings && vm->mod_strings[kid] != 0u) {
                    slow_this = ov; slow_callee = PTAG_STRING | (uint64_t)vm->mod_strings[kid];
                    slow_dst = dst; slow_ret_ip = ip + OP_LEN_GET_BY_ID; slow_argc = OP_LEN_GET_BY_ID;
                    goto L_call_proxy_get_slow;
                }
            } else {
                uint64_t sv_val;
                if (ibex_try_get_non_obj_cell(vm, cage, obj, ohdr, rd_u16(ip + 3), &ics[ip[5]], &sv_val)) {
                    regs[dst] = sv_val;
                    NEXT_AT(ip + OP_LEN_GET_BY_ID);
                }
            }
        } else if ((ov & PTAG_MASK) == PTAG_STRING) {
            uint64_t sv_val;
            if (inline_pic_get_proto_synth(vm, cage, SYNTH_SHAPE_STRING, &ics[ip[5]], &sv_val)
                || (ics[ip[5]].entries[3].shape_id != 0u
                    && ibex_try_mega_get(vm, cage, NULL, 0u, SYNTH_SHAPE_STRING, rd_u16(ip + 3), &sv_val))) {
                regs[dst] = sv_val;
                NEXT_AT(ip + OP_LEN_GET_BY_ID);
            }
        } else if (ov < FIRST_TAG_BITS) {
            uint64_t sv_val;
            if (inline_pic_get_proto_synth(vm, cage, SYNTH_SHAPE_NUMBER, &ics[ip[5]], &sv_val)) {
                regs[dst] = sv_val;
                NEXT_AT(ip + OP_LEN_GET_BY_ID);
            }
        }
    L_get_by_id_slow:
        PREP_SLOW();
        uint64_t r = ibex_slow_get_by_id(vm, ov, rd_u16(ip + 3), &ics[ip[5]]);
        CHECK_SLOW_STATUS();
        regs[dst] = r;
        NEXT_AT(ip + OP_LEN_GET_BY_ID);
    }

    OP_LABEL(OP_PUT_BY_ID, put_by_id) {
        uint8_t obj_r = ip[1], val_r = ip[2];
        uint64_t ov = regs[obj_r];
        uint64_t vv = regs[val_r];
        if (__builtin_expect((ov & PTAG_MASK) == PTAG_OBJECT, 1)) {
            uint32_t obj_off = (uint32_t)ov;
            uint8_t *obj = cage + obj_off;
            uint64_t ohdr; memcpy(&ohdr, obj, 8);
            uint32_t meta = (uint32_t)ohdr;
            if (__builtin_expect((meta & 0xffu) == CELL_OBJECT, 1)) {
                uint32_t sh = (uint32_t)(ohdr >> 32);
                const PicEntry *e = ics[ip[5]].entries;
                if (__builtin_expect(e->shape_id != sh, 0)) {
                    if (e[1].shape_id == sh) e += 1;
                    else if (e[2].shape_id == sh) e += 2;
                    else if (e[3].shape_id == sh) e += 3;
                    else {
                        if (e[3].shape_id != 0u
                            && ibex_try_mega_put(vm, cage, obj_off, obj, meta, sh, rd_u16(ip + 3), vv)) {
                            NEXT_AT(ip + OP_LEN_PUT_BY_ID);
                        }
                        goto L_put_by_id_slow;
                    }
                }
                uint32_t ke = e->kind_epoch;
                uint32_t kind = ke & 0xffu;
                uint32_t sl = e->slot;
                uint32_t aux_u32 = e->aux_u32;
                uint32_t icap = meta >> 16;
                if (kind == PIC_OWN_INLINE || kind == PIC_OWN_OVERFLOW) {
                    uint32_t rsl = (kind == PIC_OWN_INLINE) ? sl : (aux_u32 + sl);
                    if (__builtin_expect(rsl < icap, 1)) {
                        uint32_t sv = pack_sv(vm, fp, &cage, vv);
                        if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { vm->fp = fp; vm->fuel_budget_left = budget; return vm->status; }
                        obj_off = (uint32_t)regs[obj_r];
                        memcpy(cage + obj_off + 16 + (size_t)rsl * 4u, &sv, 4);
                        check_write_barrier(vm, cage, obj_off, sv);
                        NEXT_AT(ip + OP_LEN_PUT_BY_ID);
                    } else {
                        uint32_t ov_off; memcpy(&ov_off, obj + 8, 4);
                        uint32_t ov_idx = rsl - icap;
                        if (__builtin_expect(ov_off != 0u, 1)) {
                            uint32_t ov_len; memcpy(&ov_len, cage + ov_off + 8, 4);
                            if (__builtin_expect(ov_idx < ov_len, 1)) {
                                uint32_t sv = pack_sv(vm, fp, &cage, vv);
                                if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { vm->fp = fp; vm->fuel_budget_left = budget; return vm->status; }
                                obj_off = (uint32_t)regs[obj_r];
                                memcpy(&ov_off, cage + obj_off + 8, 4);
                                memcpy(cage + ov_off + 16 + (size_t)ov_idx * 4u, &sv, 4);
                                check_write_barrier(vm, cage, ov_off, sv);
                                NEXT_AT(ip + OP_LEN_PUT_BY_ID);
                            }
                        }
                    }
                } else if (kind == PIC_ADD_INLINE && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu) && __builtin_expect(sl < icap, 1)) {
                    uint32_t new_sh = aux_u32;
                    uint32_t sv = pack_sv(vm, fp, &cage, vv);
                    if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { vm->fp = fp; vm->fuel_budget_left = budget; return vm->status; }
                    obj_off = (uint32_t)regs[obj_r];
                    uint8_t *obj2 = cage + obj_off;
                    memcpy(obj2 + 16 + sl * 4u, &sv, 4);
                    memcpy(obj2 + 4, &new_sh, 4);
                    check_write_barrier(vm, cage, obj_off, sv);
                    NEXT_AT(ip + OP_LEN_PUT_BY_ID);
                } else if (kind == PIC_ADD_OVERFLOW && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
                    if (ibex_try_put_add_overflow(vm, cage, obj_off, obj, icap, sl, aux_u32, vv)) {
                        NEXT_AT(ip + OP_LEN_PUT_BY_ID);
                    }
                } else if (kind == PIC_OWN_SETTER || kind == PIC_PROTO_SETTER) {
                    /* @ref LLP 0007.020#21-dict-shape-op_put_by_id--op_get_by_id--createdataproperty571-dispatch_objincc-dispatch_collc-pic_cachers-builtinsrs — setter PIC dispatch */
                    uint64_t sv_fn = ETAG_UNDEFINED;
                    if (__builtin_expect(ibex_try_setter_entry(vm, cage, obj, e, &sv_fn), 1)) {
                        slow_callee = sv_fn; slow_this = ov; slow_abuf[0] = vv;
                        slow_ret_ip = ip + OP_LEN_PUT_BY_ID;
                        goto L_call_setter_slow;
                    }
                }
            } else if ((meta & 0xffu) == CELL_ARRAY) {
                if (ibex_try_put_arr_len(cage, obj, ohdr, ics[ip[5]].entries, vv)) {
                    NEXT_AT(ip + OP_LEN_PUT_BY_ID);
                }
            } else if ((meta & 0xffu) == CELL_REGEXP && (meta & FLAG_FROZEN) == 0u) {
                uint32_t rprops; memcpy(&rprops, obj + 24, 4);
                const PicEntry *e = ics[ip[5]].entries;
                if (rprops == 0u && e->shape_id == SYNTH_SHAPE_REGEXP
                    && (e->kind_epoch & 0xffu) == PIC_REGEXP_LAST_INDEX) {
                    uint32_t sv;
                    if (pack_sv_noalloc(vv, &sv)) {
                        memcpy(obj + 20, &sv, 4);
                        check_write_barrier(vm, cage, obj_off, sv);
                        NEXT_AT(ip + OP_LEN_PUT_BY_ID);
                    }
                }
            }
        }
    L_put_by_id_slow:
        PREP_SLOW();
        int32_t err = ibex_slow_put_by_id(vm, ov, vv, rd_u16(ip + 3), &ics[ip[5]]);
        cage = vm->cage_base;
        budget = vm->fuel_budget_left;
        if (__builtin_expect(err != 0, 0)) {
            if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception);
            return vm->status;
        }
        NEXT_AT(ip + OP_LEN_PUT_BY_ID);
    }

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
            /* Detached TypedArrays have len == 0, so idx < len checks both bounds and detached in one branch. */
            if (__builtin_expect(idx < len, 1)) {
                uint32_t kind = meta & 0xffu;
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
                                if (__builtin_expect(sv == SV_EMPTY, 0)) goto L_get_by_val_slow;
                                regs[dst] = unpack_sv(cage, sv);
                                NEXT_AT(ip + OP_LEN_GET_BY_VAL);
                            }
                        }
                    }
                } else if (kind == CELL_TYPED_ARRAY) {
                    uint64_t tv;
                    if (__builtin_expect(inline_ta_get(vm, cage, obj, meta, idx, &tv), 1)) {
                        regs[dst] = tv;
                        NEXT_AT(ip + OP_LEN_GET_BY_VAL);
                    }
                } else if (kind == CELL_OBJECT && (meta & FLAG_OBJ_NON_CONFIG) != 0u && idx < 8u) {
                    uint64_t av;
                    if (ibex_try_get_args_idx(vm, cage, obj, meta, len, idx, &av)) {
                        regs[dst] = av;
                        NEXT_AT(ip + OP_LEN_GET_BY_VAL);
                    }
                }
            }
            if ((meta & 0xffu) == CELL_ARRAY && (meta & FLAG_ARRAY_HAS_INDEX_PROPS) == 0u
                && (meta >> 16) <= 2u && vm->array_push_clean_epoch == vm->proto_epoch) {
                uint32_t aproto, aprops;
                memcpy(&aproto, obj + 8, 4); memcpy(&aprops, obj + 16, 4);
                if (aproto == vm->array_proto && aprops == 0u) {
                    regs[dst] = ETAG_UNDEFINED;
                    NEXT_AT(ip + OP_LEN_GET_BY_VAL);
                }
            }
            if ((meta & 0xffu) == CELL_OBJECT && idx < 0x7ffffff0u) {
                const ByValEntry *be = inline_by_val_lookup_raw_2way(vm->by_val_get, len, 0x80000000u | idx);
                if (be != NULL) {
                    uint64_t val;
                    if (inline_by_val_get_read(cage, obj, meta >> 16, be, &val)) {
                        regs[dst] = val;
                        NEXT_AT(ip + OP_LEN_GET_BY_VAL);
                    }
                }
            } else if ((meta & 0xffu) == CELL_PROXY) {
                slow_this = ov; slow_callee = kv; slow_dst = dst;
                slow_ret_ip = ip + OP_LEN_GET_BY_VAL; slow_argc = OP_LEN_GET_BY_VAL;
                goto L_call_proxy_get_slow;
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
            uint32_t meta; memcpy(&meta, obj, 4);
            if (__builtin_expect((meta & 0xffu) == CELL_OBJECT, 1)) {
                uint32_t sh; memcpy(&sh, obj + 4, 4);
                uint32_t kptr = (uint32_t)kv;
                const ByValEntry *be = inline_by_val_lookup_2way(vm, cage, vm->by_val_get, sh, kptr);
                if (__builtin_expect(be != NULL, 1)) {
                    uint64_t val;
                    if (__builtin_expect(inline_by_val_get_read(cage, obj, meta >> 16, be, &val), 1)) {
                        regs[dst] = val;
                        NEXT_AT(ip + OP_LEN_GET_BY_VAL);
                    }
                }
            } else if ((meta & 0xffu) == CELL_ARRAY) {
                uint64_t av;
                if (ibex_try_get_arr_str_idx(vm, cage, obj, meta, kv, &av)) {
                    regs[dst] = av;
                    NEXT_AT(ip + OP_LEN_GET_BY_VAL);
                }
            } else if ((meta & 0xffu) == CELL_PROXY) {
                slow_this = ov; slow_callee = kv; slow_dst = dst;
                slow_ret_ip = ip + OP_LEN_GET_BY_VAL; slow_argc = OP_LEN_GET_BY_VAL;
                goto L_call_proxy_get_slow;
            }
        } else if (((ov & PTAG_MASK) == PTAG_OBJECT) & ((kv & ETAG_MASK) == ETAG_SYMBOL)) {
            if (cage[(uint32_t)ov] == CELL_PROXY) {
                slow_this = ov; slow_callee = kv; slow_dst = dst;
                slow_ret_ip = ip + OP_LEN_GET_BY_VAL; slow_argc = OP_LEN_GET_BY_VAL;
                goto L_call_proxy_get_slow;
            }
            uint64_t sv_v;
            if (ibex_try_get_by_val_sym(vm, cage, ov, kv, &sv_v)) {
                regs[dst] = sv_v;
                NEXT_AT(ip + OP_LEN_GET_BY_VAL);
            }
        }
    L_get_by_val_slow:
        if (((ov & PTAG_MASK) == PTAG_OBJECT) & (kv < FIRST_TAG_BITS)) {
            uint64_t iv;
            if (__builtin_expect(ibex_try_get_by_val_int_fast(vm, cage, ov, kv, &iv), 1)) {
                regs[dst] = iv;
                NEXT_AT(ip + OP_LEN_GET_BY_VAL);
            }
        }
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
            if (__builtin_expect(idx < len, 1)) {
                uint32_t kind = meta & 0xffu;
                if (kind == CELL_TYPED_ARRAY) {
                    if (__builtin_expect(inline_ta_put(vm, cage, obj, meta, idx, vv), 1)) {
                        NEXT_AT(ip + OP_LEN_PUT_BY_VAL);
                    }
                } else if (kind == CELL_ARRAY && (meta & (FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) == 0u) {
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
                        if (__builtin_expect(inline_arr_sv_put_fast(vm, cage, obj, ek, st_off, idx, vv), 1)) {
                            NEXT_AT(ip + OP_LEN_PUT_BY_VAL);
                        }
                    }
                }
            } else if (idx == len && (meta & (0xffu | FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) == CELL_ARRAY) {
                if (ibex_try_put_arr_append(vm, cage, (uint32_t)ov, obj, meta, len, vv)) {
                    NEXT_AT(ip + OP_LEN_PUT_BY_VAL);
                }
            }
            if ((meta & 0xffu) == CELL_OBJECT && idx < 0x7ffffff0u) {
                const ByValEntry *be = inline_by_val_lookup_raw_2way(vm->by_val_put, len, 0x80000000u | idx);
                if (be != NULL && inline_by_val_put_apply(vm, cage, (uint32_t)ov, obj, meta, be, vv)) {
                    NEXT_AT(ip + OP_LEN_PUT_BY_VAL);
                }
            }
        } else if (((ov & PTAG_MASK) == PTAG_OBJECT) & ((kv & PTAG_MASK) == PTAG_STRING)) {
            uint32_t obj_off = (uint32_t)ov;
            uint8_t *obj = cage + obj_off;
            uint32_t meta; memcpy(&meta, obj, 4);
            if (__builtin_expect((meta & (0xffu | FLAG_FROZEN)) == CELL_OBJECT, 1)) {
                uint32_t sh; memcpy(&sh, obj + 4, 4);
                uint32_t kptr = (uint32_t)kv;
                const ByValEntry *be = inline_by_val_lookup_2way(vm, cage, vm->by_val_put, sh, kptr);
                if (__builtin_expect(be != NULL, 1)) {
                    uint32_t sk = be->slot_kind;
                    uint32_t slot = sk & 0x00ffffffu;
                    uint32_t bkind = sk >> 24;
                    uint32_t icap = meta >> 16;
                    if (__builtin_expect((bkind == PIC_OWN_INLINE || bkind == PIC_ADD_INLINE) && slot < icap, 1)) {
                        uint32_t new_sh = be->new_shape_id;
                        uint32_t sv = pack_sv(vm, fp, &cage, vv);
                        if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { vm->fp = fp; vm->fuel_budget_left = budget; return vm->status; }
                        obj_off = (uint32_t)regs[obj_r];
                        uint8_t *obj2 = cage + obj_off;
                        memcpy(obj2 + 16 + (size_t)slot * 4u, &sv, 4);
                        if (bkind == PIC_ADD_INLINE) {
                            memcpy(obj2 + 4, &new_sh, 4);
                        }
                        check_write_barrier(vm, cage, obj_off, sv);
                        NEXT_AT(ip + OP_LEN_PUT_BY_VAL);
                    } else if (bkind == PIC_OWN_INLINE && slot >= icap) {
                        uint32_t ov_off; memcpy(&ov_off, obj + 8, 4);
                        uint32_t ov_idx = slot - icap;
                        if (ov_off != 0u) {
                            uint32_t ov_len; memcpy(&ov_len, cage + ov_off + 8, 4);
                            if (ov_idx < ov_len) {
                                uint32_t sv = pack_sv(vm, fp, &cage, vv);
                                if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { vm->fp = fp; vm->fuel_budget_left = budget; return vm->status; }
                                uint8_t *obj2 = cage + (uint32_t)regs[obj_r];
                                memcpy(&ov_off, obj2 + 8, 4);
                                memcpy(cage + ov_off + 16 + (size_t)ov_idx * 4u, &sv, 4);
                                check_write_barrier(vm, cage, ov_off, sv);
                                NEXT_AT(ip + OP_LEN_PUT_BY_VAL);
                            }
                        }
                    }
                }
            } else if ((meta & 0xffu) == CELL_ARRAY && (meta & (FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) == 0u) {
                if (ibex_try_put_arr_str_idx(vm, cage, obj, meta, kv, vv)) {
                    NEXT_AT(ip + OP_LEN_PUT_BY_VAL);
                }
            }
        } else if (((ov & PTAG_MASK) == PTAG_OBJECT) & ((kv & ETAG_MASK) == ETAG_SYMBOL)) {
            uint32_t sym_id = (uint32_t)kv;
            if (__builtin_expect(sym_id < 0x7fffffffu, 1)) {
                uint32_t obj_off = (uint32_t)ov;
                uint8_t *obj = cage + obj_off;
                uint64_t ohdr; memcpy(&ohdr, obj, 8);
                uint32_t meta = (uint32_t)ohdr;
                if (__builtin_expect((meta & 0xffu) == CELL_OBJECT, 1)) {
                    if (inline_mega_put_key(vm, cage, obj_off, obj, meta, (uint32_t)(ohdr >> 32), sym_id | 0x80000000u, vv)) {
                        NEXT_AT(ip + OP_LEN_PUT_BY_VAL);
                    }
                }
            }
        }
    L_put_by_val_slow:
        if (((ov & PTAG_MASK) == PTAG_OBJECT) & (kv < FIRST_TAG_BITS)) {
            if (__builtin_expect(ibex_try_put_by_val_int_fast(vm, cage, ov, kv, vv), 1)) {
                NEXT_AT(ip + OP_LEN_PUT_BY_VAL);
            }
        }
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

    OP_LABEL(OP_NEW_ARRAY, new_array) {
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
            NEXT_AT(ip + OP_LEN_NEW_ARRAY);
        }
        PREP_SLOW();
        uint64_t r = ibex_slow_new_array(vm, cap);
        CHECK_SLOW_STATUS();
        regs[dst] = r;
        NEXT_AT(ip + OP_LEN_NEW_ARRAY);
    }

    OP_LABEL(OP_NEW_ARRAY_WITH_BUFFER, new_array_buf) {
        uint8_t dst = ip[1];
        uint16_t tid = rd_u16(ip + 2);
        uint64_t arr_v;
        if (__builtin_expect(inline_new_array_buf_fast(vm, cage, tid, &arr_v), 1)) {
            regs[dst] = arr_v;
            NEXT_AT(ip + OP_LEN_NEW_ARRAY_WITH_BUFFER);
        }
        PREP_SLOW();
        uint64_t r = ibex_slow_new_array_buf(vm, tid);
        CHECK_SLOW_STATUS();
        regs[dst] = r;
        NEXT_AT(ip + OP_LEN_NEW_ARRAY_WITH_BUFFER);
    }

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
                if (ibex_try_array_push_grow_1(vm, cage, arr_off, ar, meta, len, st_off, vv)) {
                    NEXT_AT(ip + OP_LEN_ARRAY_PUSH);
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
            if (kind == CELL_OBJECT) {
                uint64_t lv;
                int lr = ibex_try_obj_get_length(vm, cage, obj, meta, &lv);
                if (lr == 1) {
                    regs[ip[1]] = lv;
                    NEXT_AT(ip + OP_LEN_GET_LENGTH);
                } else if (lr == 2) {
                    slow_callee = lv; slow_this = ov; slow_dst = ip[1]; slow_ret_ip = ip + OP_LEN_GET_LENGTH;
                    goto L_call_getter_slow;
                }
            }
            if (kind == CELL_TYPED_ARRAY && (meta & FLAG_TA_AUTO_LEN) == 0u) {
                uint32_t ab_off, ta_props;
                memcpy(&ab_off, obj + 8, 4);
                memcpy(&ta_props, obj + 32, 4);
                if (ab_off != 0u && ta_props == 0u) {
                    uint8_t *ab = cage + ab_off;
                    uint32_t ab_meta, ab_h; memcpy(&ab_meta, ab, 4); memcpy(&ab_h, ab + 16, 4);
                    const uint8_t *_ep; uint32_t _el;
                    if ((ab_meta & 0xffu) == CELL_ARRAY_BUFFER && (ab_meta & FLAG_AB_RESIZABLE) == 0u
                        && ept_resolve_buffer_ro(vm, ab_h, &_ep, &_el)) {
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
