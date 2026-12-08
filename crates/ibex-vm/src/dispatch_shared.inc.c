/*
 * Shared dispatch bodies for wide/short opcode pairs (`OP_*` and `OP_*8`).
 * Included inside `ibex_dispatch_enter` in `dispatch.c` alongside the cold slow-path labels.
 *
 * Each opcode stub in `dispatch_{arith,obj,call}.inc.c` sets `sh_u32` / `sh_u8` / `sh_rel`
 * / `sh_next` using its own `OP_LEN_*` constant and jumps here. Any slow path after a
 * C/Rust call reloads instruction length from `OP_LENGTHS[*ip]` (generated from `OPCODE_SPECS`)
 * so no scratch variable stays live across slow calls.
 */

L_load_str_body: {
    uint32_t sp = vm->mod_strings[sh_u32];
    if (__builtin_expect(sp != 0u, 1)) {
        regs[ip[1]] = PTAG_STRING | (uint64_t)sp;
        NEXT_AT(sh_next);
    }
    PREP_SLOW();
    uint64_t r = ibex_slow_load_str(vm, sh_u32);
    CHECK_SLOW_STATUS();
    regs[ip[1]] = r;
    NEXT_AT(ip + OP_LENGTHS[*ip]);
}

L_get_global_by_id_body: {
    uint8_t dst = ip[1];
    uint32_t g_off = vm->global_obj;
    uint8_t *gobj = cage + g_off;
    uint32_t sh; memcpy(&sh, gobj + 4, 4);
    Pic4 *pic = &ics[sh_u8];
    if (__builtin_expect(pic->entries[0].shape_id == sh, 1)) {
        uint32_t kind = pic->entries[0].kind_epoch & 0xffu;
        if (__builtin_expect(kind == PIC_OWN_INLINE, 1)) {
            uint32_t sv; memcpy(&sv, gobj + 16 + pic->entries[0].slot * 4u, 4);
            regs[dst] = unpack_sv(cage, sv);
            NEXT_AT(sh_next);
        } else if (kind == PIC_OWN_OVERFLOW) {
            uint32_t ov_off; memcpy(&ov_off, gobj + 8, 4);
            uint32_t sv; memcpy(&sv, cage + ov_off + 16 + pic->entries[0].slot * 4u, 4);
            regs[dst] = unpack_sv(cage, sv);
            NEXT_AT(sh_next);
        }
    }
    int is8 = (*ip == OP_GET_GLOBAL_BY_ID8);
    uint16_t atom = is8 ? (uint16_t)ip[2] : rd_u16(ip + 2);
    Pic4 *spic = &ics[is8 ? ip[3] : ip[4]];
    PREP_SLOW();
    spic->entries[0].shape_id = 0;
    uint64_t r = ibex_slow_get_global_by_id(vm, PTAG_OBJECT | (uint64_t)g_off, atom, spic);
    CHECK_SLOW_STATUS();
    regs[dst] = r;
    NEXT_AT(ip + OP_LENGTHS[*ip]);
}

L_put_global_by_id_body: {
    uint8_t val_r = ip[1];
    uint64_t vv = regs[val_r];
    uint32_t g_off = vm->global_obj;
    uint8_t *gobj = cage + g_off;
    uint32_t sh; memcpy(&sh, gobj + 4, 4);
    Pic4 *pic = &ics[sh_u8];
    if (__builtin_expect(pic->entries[0].shape_id == sh, 1)) {
        uint32_t kind = pic->entries[0].kind_epoch & 0xffu;
        if (__builtin_expect(kind == PIC_OWN_INLINE, 1)) {
            uint32_t sv;
            if (__builtin_expect((vv & PTAG_MASK) == PTAG_OBJECT, 1)) {
                sv = (uint32_t)vv;
                memcpy(gobj + 16 + pic->entries[0].slot * 4u, &sv, 4);
                check_write_barrier(vm, cage, g_off, sv);
                NEXT_AT(sh_next);
            }
            uint32_t slot = pic->entries[0].slot;
            sv = pack_sv(vm, fp, &cage, vv);
            if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { vm->fp = fp; vm->fuel_budget_left = budget; return vm->status; }
            g_off = vm->global_obj;
            memcpy(cage + g_off + 16 + slot * 4u, &sv, 4);
            check_write_barrier(vm, cage, g_off, sv);
            NEXT_AT(ip + OP_LENGTHS[*ip]);
        } else if (kind == PIC_OWN_OVERFLOW) {
            uint32_t slot = pic->entries[0].slot;
            uint32_t sv = pack_sv(vm, fp, &cage, vv);
            if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { vm->fp = fp; vm->fuel_budget_left = budget; return vm->status; }
            g_off = vm->global_obj;
            uint32_t ov_off; memcpy(&ov_off, cage + g_off + 8, 4);
            memcpy(cage + ov_off + 16 + slot * 4u, &sv, 4);
            check_write_barrier(vm, cage, ov_off, sv);
            NEXT_AT(ip + OP_LENGTHS[*ip]);
        }
    }
    int is8 = (*ip == OP_PUT_GLOBAL_BY_ID8);
    uint16_t atom = is8 ? (uint16_t)ip[2] : rd_u16(ip + 2);
    Pic4 *spic = &ics[is8 ? ip[3] : ip[4]];
    PREP_SLOW();
    spic->entries[0].shape_id = 0;
    int32_t err = ibex_slow_put_by_id(vm, PTAG_OBJECT | (uint64_t)g_off, vv, atom, spic);
    cage = vm->cage_base;
    budget = vm->fuel_budget_left;
    if (__builtin_expect(err != 0, 0)) {
        if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception);
        return vm->status;
    }
    NEXT_AT(ip + OP_LENGTHS[*ip]);
}

L_jmp_body:
    if (sh_rel <= 0 && __builtin_expect(--budget == 0u, 0)) {
        REFILL_BUDGET_AT(ip + sh_rel);
    }
    NEXT_AT(ip + sh_rel);

L_jtrue_body:
    if (inline_truthy(vm, cage, regs[ip[1]])) {
        if (sh_rel <= 0 && __builtin_expect(--budget == 0u, 0)) {
            REFILL_BUDGET_AT(ip + sh_rel);
        }
        NEXT_AT(ip + sh_rel);
    }
    NEXT_AT(sh_next);

L_jfalse_body:
    if (!inline_truthy(vm, cage, regs[ip[1]])) {
        if (sh_rel <= 0 && __builtin_expect(--budget == 0u, 0)) {
            REFILL_BUDGET_AT(ip + sh_rel);
        }
        NEXT_AT(ip + sh_rel);
    }
    NEXT_AT(sh_next);

L_jnullish_body: {
    uint64_t v = regs[ip[1]];
    if (v == ETAG_UNDEFINED || v == ETAG_NULL) {
        if (sh_rel <= 0 && __builtin_expect(--budget == 0u, 0)) {
            REFILL_BUDGET_AT(ip + sh_rel);
        }
        NEXT_AT(ip + sh_rel);
    }
    NEXT_AT(sh_next);
}

L_jnot_nullish_body: {
    uint64_t v = regs[ip[1]];
    if (v != ETAG_UNDEFINED && v != ETAG_NULL) {
        if (sh_rel <= 0 && __builtin_expect(--budget == 0u, 0)) {
            REFILL_BUDGET_AT(ip + sh_rel);
        }
        NEXT_AT(ip + sh_rel);
    }
    NEXT_AT(sh_next);
}

L_jtypeof_body:
    if (inline_typeof_matches(vm, cage, regs[ip[1]], ip[2])) {
        if (sh_rel <= 0 && __builtin_expect(--budget == 0u, 0)) {
            REFILL_BUDGET_AT(ip + sh_rel);
        }
        NEXT_AT(ip + sh_rel);
    }
    NEXT_AT(sh_next);

L_jless_body: {
    uint64_t a = regs[ip[1]], b = regs[ip[2]];
    if (__builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)) {
        if (u64_to_f64(a) < u64_to_f64(b)) {
            if (sh_rel <= 0 && __builtin_expect(--budget == 0u, 0)) { REFILL_BUDGET_AT(ip + sh_rel); }
            NEXT_AT(ip + sh_rel);
        }
        NEXT_AT(sh_next);
    }
    PREP_SLOW(); uint32_t cond = ibex_slow_lt(vm, a, b); CHECK_SLOW_STATUS();
    if (cond) {
        int32_t r = (*ip == OP_JLESS8 || *ip == OP_JLESS_N8) ? (int8_t)ip[3] : rd_i16(ip + 3);
        if (r <= 0 && __builtin_expect(--budget == 0u, 0)) { REFILL_BUDGET_AT(ip + r); }
        NEXT_AT(ip + r);
    }
    NEXT_AT(ip + OP_LENGTHS[*ip]);
}

L_jle_n_body: {
    uint64_t a = regs[ip[1]], b = regs[ip[2]];
    if (__builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)) {
        if (u64_to_f64(a) <= u64_to_f64(b)) {
            if (sh_rel <= 0 && __builtin_expect(--budget == 0u, 0)) { REFILL_BUDGET_AT(ip + sh_rel); }
            NEXT_AT(ip + sh_rel);
        }
        NEXT_AT(sh_next);
    }
    PREP_SLOW(); uint32_t cond = ibex_slow_le(vm, a, b); CHECK_SLOW_STATUS();
    if (cond) {
        int32_t r = (*ip == OP_JLE_N8) ? (int8_t)ip[3] : rd_i16(ip + 3);
        if (r <= 0 && __builtin_expect(--budget == 0u, 0)) { REFILL_BUDGET_AT(ip + r); }
        NEXT_AT(ip + r);
    }
    NEXT_AT(ip + OP_LENGTHS[*ip]);
}

L_jstrict_eq_body: {
    uint64_t a = regs[ip[1]], b = regs[ip[2]];
    uint32_t eq;
    if ((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS)) eq = (uint32_t)(u64_to_f64(a) == u64_to_f64(b));
    else if (a == b) eq = 1u;
    else if (((a & PTAG_MASK) == PTAG_STRING) & ((b & PTAG_MASK) == PTAG_STRING)) eq = inline_str_strict_eq(vm, cage, a, b);
    else if (((a & PTAG_MASK) == PTAG_BIGINT) & ((b & PTAG_MASK) == PTAG_BIGINT)) {
        eq = ibex_slow_strict_eq(vm, a, b);
        if (eq) {
            int32_t r = (*ip == OP_JSTRICT_EQ8) ? (int8_t)ip[3] : rd_i16(ip + 3);
            if (r <= 0 && __builtin_expect(--budget == 0u, 0)) { REFILL_BUDGET_AT(ip + r); }
            NEXT_AT(ip + r);
        }
        NEXT_AT(ip + OP_LENGTHS[*ip]);
    } else eq = 0u;
    if (eq) {
        if (sh_rel <= 0 && __builtin_expect(--budget == 0u, 0)) {
            REFILL_BUDGET_AT(ip + sh_rel);
        }
        NEXT_AT(ip + sh_rel);
    }
    NEXT_AT(sh_next);
}

L_jstrict_neq_body: {
    uint64_t a = regs[ip[1]], b = regs[ip[2]];
    uint32_t eq;
    if ((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS)) eq = (uint32_t)(u64_to_f64(a) == u64_to_f64(b));
    else if (a == b) eq = 1u;
    else if (((a & PTAG_MASK) == PTAG_STRING) & ((b & PTAG_MASK) == PTAG_STRING)) eq = inline_str_strict_eq(vm, cage, a, b);
    else if (((a & PTAG_MASK) == PTAG_BIGINT) & ((b & PTAG_MASK) == PTAG_BIGINT)) {
        eq = ibex_slow_strict_eq(vm, a, b);
        if (!eq) {
            int32_t r = (*ip == OP_JSTRICT_NEQ8) ? (int8_t)ip[3] : rd_i16(ip + 3);
            if (r <= 0 && __builtin_expect(--budget == 0u, 0)) { REFILL_BUDGET_AT(ip + r); }
            NEXT_AT(ip + r);
        }
        NEXT_AT(ip + OP_LENGTHS[*ip]);
    } else eq = 0u;
    if (!eq) {
        if (sh_rel <= 0 && __builtin_expect(--budget == 0u, 0)) {
            REFILL_BUDGET_AT(ip + sh_rel);
        }
        NEXT_AT(ip + sh_rel);
    }
    NEXT_AT(sh_next);
}

L_jstrict_eq_i8_body: {
    uint64_t a = regs[ip[1]];
    if (a < FIRST_TAG_BITS && u64_to_f64(a) == (double)(int8_t)ip[2]) {
        if (sh_rel <= 0 && __builtin_expect(--budget == 0u, 0)) {
            REFILL_BUDGET_AT(ip + sh_rel);
        }
        NEXT_AT(ip + sh_rel);
    }
    NEXT_AT(sh_next);
}

L_jstrict_neq_i8_body: {
    uint64_t a = regs[ip[1]];
    if (!(a < FIRST_TAG_BITS && u64_to_f64(a) == (double)(int8_t)ip[2])) {
        if (sh_rel <= 0 && __builtin_expect(--budget == 0u, 0)) {
            REFILL_BUDGET_AT(ip + sh_rel);
        }
        NEXT_AT(ip + sh_rel);
    }
    NEXT_AT(sh_next);
}

L_inc_and_jless_n_body: {
    uint8_t ra = ip[1], rb = ip[2];
    uint64_t a = regs[ra], b = regs[rb];
    if (__builtin_expect((a < FIRST_TAG_BITS) & (b < FIRST_TAG_BITS), 1)) {
        double da = u64_to_f64(a) + 1.0;
        regs[ra] = f64_to_u64(da);
        if (__builtin_expect(da < u64_to_f64(b), 1)) {
            if (__builtin_expect(--budget == 0u, 0)) {
                REFILL_BUDGET_AT(ip + sh_rel);
            }
            NEXT_AT(ip + sh_rel);
        }
        NEXT_AT(sh_next);
    }
    double da, db;
    TO_NUM(da, regs[ra]);
    TO_NUM(db, regs[rb]);
    da += 1.0;
    regs[ra] = f64_to_u64(da);
    if (da < db) {
        int32_t r = (*ip == OP_INC_AND_JLESS_N8) ? (int8_t)ip[3] : rd_i16(ip + 3);
        if (__builtin_expect(--budget == 0u, 0)) {
            REFILL_BUDGET_AT(ip + r);
        }
        NEXT_AT(ip + r);
    }
    NEXT_AT(ip + OP_LENGTHS[*ip]);
}

L_new_object_buf_body: {
    uint8_t dst = ip[1];
    uint16_t tid = (uint16_t)sh_u32;
    uint64_t obj_v;
    if (__builtin_expect(inline_new_object_buf_fast(vm, cage, tid, &obj_v), 1)) {
        regs[dst] = obj_v;
        NEXT_AT(ip + OP_LENGTHS[*ip]);
    }
    PREP_SLOW();
    uint64_t r = ibex_slow_new_object_buf(vm, tid);
    CHECK_SLOW_STATUS();
    regs[dst] = r;
    NEXT_AT(ip + OP_LENGTHS[*ip]);
}

L_get_by_id_body: {
    uint8_t dst = ip[1], obj_r = ip[2];
    uint64_t ov = regs[obj_r];
    if (__builtin_expect((ov & PTAG_MASK) == PTAG_OBJECT, 1)) {
        uint8_t *obj = cage + (uint32_t)ov;
        uint64_t ohdr; memcpy(&ohdr, obj, 8);
        uint32_t meta = (uint32_t)ohdr;
        if (__builtin_expect((meta & 0xffu) == CELL_OBJECT, 1)) {
            uint32_t sh = (uint32_t)(ohdr >> 32);
            const PicEntry *e = ics[sh_u8].entries;
            if (__builtin_expect(e->shape_id != sh, 0)) {
                if (e[1].shape_id == sh) e += 1;
                else if (e[2].shape_id == sh) e += 2;
                else if (e[3].shape_id == sh) e += 3;
                else {
                    if (e[3].shape_id != 0u) {
                        uint16_t atom = (*ip == OP_GET_BY_ID8) ? (uint16_t)ip[3] : rd_u16(ip + 3);
                        uint64_t mv;
                        int mr = ibex_try_mega_get(vm, cage, obj, meta, sh, atom, &mv);
                        const uint8_t *nx = ip + OP_LENGTHS[*ip];
                        if (mr == 1) { regs[dst] = mv; NEXT_AT(nx); }
                        else if (mr == 2) {
                            slow_callee = mv; slow_this = ov; slow_dst = dst; slow_ret_ip = nx;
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
                    NEXT_AT(sh_next);
                }
            } else if (kind == PIC_OWN_OVERFLOW) {
                uint64_t val;
                if (__builtin_expect(inline_read_own_slot(cage, obj, meta >> 16, e->aux_u32 + e->slot, &val), 1)) {
                    regs[dst] = val;
                    NEXT_AT(sh_next);
                }
            } else if (kind == PIC_PROTO_INLINE && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
                uint8_t *holder = cage + e->aux_u32;
                uint32_t sv; memcpy(&sv, holder + 16 + e->slot * 4u, 4);
                regs[dst] = unpack_sv(cage, sv);
                NEXT_AT(sh_next);
            } else if (kind == PIC_PROTO_OVERFLOW && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
                uint32_t ov_off, ov_len, sv;
                memcpy(&ov_off, cage + e->aux_u32 + 8, 4);
                if (__builtin_expect(ov_off != 0u, 1)) {
                    memcpy(&ov_len, cage + ov_off + 8, 4);
                    if (__builtin_expect(e->slot < ov_len, 1)) {
                        memcpy(&sv, cage + ov_off + 16 + (size_t)e->slot * 4u, 4);
                        regs[dst] = unpack_sv(cage, sv);
                        NEXT_AT(sh_next);
                    }
                }
            } else if (kind == PIC_ABSENT && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
                regs[dst] = ETAG_UNDEFINED;
                NEXT_AT(sh_next);
            } else {
                uint64_t gv;
                int gr = ibex_try_getter_entry(vm, cage, obj, e, &gv);
                const uint8_t *nx = ip + OP_LENGTHS[*ip];
                if (gr == 1) { regs[dst] = gv; NEXT_AT(nx); }
                else if (gr == 2) {
                    slow_callee = gv; slow_this = ov; slow_dst = dst; slow_ret_ip = nx;
                    goto L_call_getter_slow;
                }
            }
        } else if ((meta & 0xffu) == CELL_PROXY) {
            uint16_t kid = (*ip == OP_GET_BY_ID8) ? (uint16_t)ip[3] : rd_u16(ip + 3);
            if (kid < vm->num_mod_strings && vm->mod_strings[kid] != 0u) {
                uint8_t op_len = OP_LENGTHS[*ip];
                slow_this = ov; slow_callee = PTAG_STRING | (uint64_t)vm->mod_strings[kid];
                slow_dst = dst; slow_ret_ip = ip + op_len; slow_argc = op_len;
                goto L_call_proxy_get_slow;
            }
        } else {
            int is8 = (*ip == OP_GET_BY_ID8);
            uint16_t atom = is8 ? (uint16_t)ip[3] : rd_u16(ip + 3);
            uint8_t ic = is8 ? ip[4] : ip[5];
            uint64_t sv_val;
            if (ibex_try_get_non_obj_cell(vm, cage, obj, ohdr, atom, &ics[ic], &sv_val)) {
                regs[dst] = sv_val;
                NEXT_AT(ip + OP_LENGTHS[*ip]);
            }
        }
    } else if ((ov & PTAG_MASK) == PTAG_STRING) {
        int is8 = (*ip == OP_GET_BY_ID8);
        uint16_t atom = is8 ? (uint16_t)ip[3] : rd_u16(ip + 3);
        uint8_t ic = is8 ? ip[4] : ip[5];
        uint64_t sv_val;
        if (inline_pic_get_proto_synth(vm, cage, SYNTH_SHAPE_STRING, &ics[ic], &sv_val)
            || (ics[ic].entries[3].shape_id != 0u
                && ibex_try_mega_get(vm, cage, NULL, 0u, SYNTH_SHAPE_STRING, atom, &sv_val))) {
            regs[dst] = sv_val;
            NEXT_AT(ip + OP_LENGTHS[*ip]);
        }
    } else if (ov < FIRST_TAG_BITS) {
        int is8 = (*ip == OP_GET_BY_ID8);
        uint16_t atom = is8 ? (uint16_t)ip[3] : rd_u16(ip + 3);
        uint8_t ic = is8 ? ip[4] : ip[5];
        uint64_t sv_val;
        if (inline_pic_get_proto_synth(vm, cage, SYNTH_SHAPE_NUMBER, &ics[ic], &sv_val)
            || (ics[ic].entries[3].shape_id != 0u
                && ibex_try_mega_get(vm, cage, NULL, 0u, SYNTH_SHAPE_NUMBER, atom, &sv_val) == 1)) {
            regs[dst] = sv_val;
            NEXT_AT(ip + OP_LENGTHS[*ip]);
        }
    } else if (ov == ETAG_TRUE || ov == ETAG_FALSE || (ov & ETAG_MASK) == ETAG_SYMBOL) {
        int is8 = (*ip == OP_GET_BY_ID8);
        uint16_t atom = is8 ? (uint16_t)ip[3] : rd_u16(ip + 3);
        uint8_t ic = is8 ? ip[4] : ip[5];
        uint32_t synth = ((ov & ETAG_MASK) == ETAG_SYMBOL) ? SYNTH_SHAPE_SYMBOL : SYNTH_SHAPE_BOOLEAN;
        uint64_t sv_val;
        if (inline_pic_get_proto_synth(vm, cage, synth, &ics[ic], &sv_val)
            || (ics[ic].entries[3].shape_id != 0u
                && ibex_try_mega_get(vm, cage, NULL, 0u, synth, atom, &sv_val) == 1)) {
            regs[dst] = sv_val;
            NEXT_AT(ip + OP_LENGTHS[*ip]);
        }
    }
L_get_by_id_slow: {
    int is8 = (*ip == OP_GET_BY_ID8);
    uint16_t atom = is8 ? (uint16_t)ip[3] : rd_u16(ip + 3);
    uint8_t ic = is8 ? ip[4] : ip[5];
    PREP_SLOW();
    uint64_t r = ibex_slow_get_by_id(vm, ov, atom, &ics[ic]);
    CHECK_SLOW_STATUS();
    regs[dst] = r;
    NEXT_AT(ip + OP_LENGTHS[*ip]);
} }

L_put_by_id_body: {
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
            const PicEntry *e = ics[sh_u8].entries;
            if (__builtin_expect(e->shape_id != sh, 0)) {
                if (e[1].shape_id == sh) e += 1;
                else if (e[2].shape_id == sh) e += 2;
                else if (e[3].shape_id == sh) e += 3;
                else {
                    if (e[3].shape_id != 0u) {
                        uint16_t atom = (*ip == OP_PUT_BY_ID8) ? (uint16_t)ip[3] : rd_u16(ip + 3);
                        if (ibex_try_mega_put(vm, cage, obj_off, obj, meta, sh, atom, vv)) {
                            NEXT_AT(ip + OP_LENGTHS[*ip]);
                        }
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
                    NEXT_AT(ip + OP_LENGTHS[*ip]);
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
                            NEXT_AT(ip + OP_LENGTHS[*ip]);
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
                NEXT_AT(ip + OP_LENGTHS[*ip]);
            } else if (kind == PIC_ADD_OVERFLOW && (ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {
                if (ibex_try_put_add_overflow(vm, cage, obj_off, obj, icap, sl, aux_u32, vv)) {
                    NEXT_AT(ip + OP_LENGTHS[*ip]);
                }
            } else if (kind == PIC_OWN_SETTER || kind == PIC_PROTO_SETTER) {
                uint64_t sv_fn = ETAG_UNDEFINED;
                if (__builtin_expect(ibex_try_setter_entry(vm, cage, obj, e, &sv_fn), 1)) {
                    slow_callee = sv_fn; slow_this = ov; slow_abuf[0] = vv;
                    slow_ret_ip = ip + OP_LENGTHS[*ip];
                    goto L_call_setter_slow;
                }
            }
        } else if ((meta & 0xffu) == CELL_ARRAY) {
            if (ibex_try_put_arr_len(cage, obj, ohdr, ics[sh_u8].entries, vv)) {
                NEXT_AT(ip + OP_LENGTHS[*ip]);
            }
        } else if ((meta & 0xffu) == CELL_REGEXP && (meta & FLAG_FROZEN) == 0u) {
            uint32_t rprops; memcpy(&rprops, obj + 24, 4);
            const PicEntry *e = ics[sh_u8].entries;
            if (rprops == 0u && e->shape_id == SYNTH_SHAPE_REGEXP
                && (e->kind_epoch & 0xffu) == PIC_REGEXP_LAST_INDEX) {
                uint32_t sv;
                if (pack_sv_noalloc(vv, &sv)) {
                    memcpy(obj + 20, &sv, 4);
                    check_write_barrier(vm, cage, obj_off, sv);
                    NEXT_AT(ip + OP_LENGTHS[*ip]);
                }
            }
        } else if ((meta & 0xffu) == CELL_PROXY) {
            uint16_t kid = (*ip == OP_PUT_BY_ID8) ? (uint16_t)ip[3] : rd_u16(ip + 3);
            if (kid < vm->num_mod_strings && vm->mod_strings[kid] != 0u) {
                uint8_t op_len = OP_LENGTHS[*ip];
                slow_this = ov; slow_callee = PTAG_STRING | (uint64_t)vm->mod_strings[kid];
                slow_abuf[0] = vv; slow_ret_ip = ip + op_len; slow_argc = op_len;
                goto L_call_proxy_set_slow;
            }
        }
    }
L_put_by_id_slow: {
    int is8 = (*ip == OP_PUT_BY_ID8);
    uint16_t atom = is8 ? (uint16_t)ip[3] : rd_u16(ip + 3);
    uint8_t ic = is8 ? ip[4] : ip[5];
    PREP_SLOW();
    int32_t err = ibex_slow_put_by_id(vm, ov, vv, atom, &ics[ic]);
    cage = vm->cage_base;
    budget = vm->fuel_budget_left;
    if (__builtin_expect(err != 0, 0)) {
        if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception);
        return vm->status;
    }
    NEXT_AT(ip + OP_LENGTHS[*ip]);
} }

L_get_by_idx_body: {
    uint8_t dst = ip[1], obj_r = ip[2];
    uint32_t idx = sh_u32;
    uint64_t ov = regs[obj_r];
    if (__builtin_expect((ov & PTAG_MASK) == PTAG_OBJECT, 1)) {
        uint8_t *obj = cage + (uint32_t)ov;
        uint64_t hdr; memcpy(&hdr, obj, 8);
        uint32_t meta = (uint32_t)hdr, len = (uint32_t)(hdr >> 32);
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
                            NEXT_AT(sh_next);
                        } else {
                            uint32_t sv; memcpy(&sv, st + 16 + (size_t)idx * 4u, 4);
                            if (__builtin_expect(sv != SV_EMPTY, 1)) {
                                regs[dst] = unpack_sv(cage, sv);
                                NEXT_AT(sh_next);
                            }
                        }
                    }
                }
            } else if (kind == CELL_TYPED_ARRAY) {
                uint64_t tv;
                if (__builtin_expect(inline_ta_get(vm, cage, obj, meta, idx, &tv), 1)) {
                    regs[dst] = tv;
                    NEXT_AT(sh_next);
                }
            }
        } else if ((meta & 0xffu) == CELL_ARRAY && (meta & FLAG_ARRAY_HAS_INDEX_PROPS) == 0u
            && (meta >> 16) <= 2u && vm->array_push_clean_epoch == vm->proto_epoch) {
            uint32_t aproto, aprops;
            memcpy(&aproto, obj + 8, 4); memcpy(&aprops, obj + 16, 4);
            if (aproto == vm->array_proto && aprops == 0u) {
                regs[dst] = ETAG_UNDEFINED;
                NEXT_AT(sh_next);
            }
        }
    } else if ((ov & PTAG_MASK) == PTAG_STRING) {
        const uint8_t *sc = cage + (uint32_t)ov;
        uint32_t smeta; memcpy(&smeta, sc, 4);
        const uint8_t *sdata; uint32_t slen, sbytes;
        if (__builtin_expect(str_raw_view(vm, cage, sc, smeta, &sdata, &slen, &sbytes) && idx < slen, 1)) {
            uint16_t cu;
            if ((smeta & FLAG_TWO_BYTE) == 0u) cu = sdata[idx];
            else memcpy(&cu, sdata + (size_t)idx * 2u, 2);
            if (__builtin_expect(cu < 128u && vm->ascii_chars[cu] != 0u, 1)) {
                regs[dst] = PTAG_STRING | (uint64_t)vm->ascii_chars[cu];
                NEXT_AT(sh_next);
            }
        }
    }
    PREP_SLOW();
    uint64_t r = ibex_slow_get_by_val(vm, ov, f64_to_u64((double)idx));
    CHECK_SLOW_STATUS();
    regs[dst] = r;
    NEXT_AT(ip + OP_LENGTHS[*ip]);
}

L_put_by_idx_body: {
    uint8_t obj_r = ip[1], val_r = ip[2];
    uint32_t idx = sh_u32;
    uint64_t ov = regs[obj_r], vv = regs[val_r];
    if (__builtin_expect((ov & PTAG_MASK) == PTAG_OBJECT, 1)) {
        uint8_t *obj = cage + (uint32_t)ov;
        uint64_t hdr; memcpy(&hdr, obj, 8);
        uint32_t meta = (uint32_t)hdr, len = (uint32_t)(hdr >> 32);
        if (__builtin_expect(idx < len, 1)) {
            uint32_t kind = meta & 0xffu;
            if (kind == CELL_ARRAY && (meta & (FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) == 0u) {
                uint32_t st_off; memcpy(&st_off, obj + 12, 4);
                if (__builtin_expect(st_off != 0u, 1)) {
                    uint16_t ek = (uint16_t)(meta >> 16);
                    if (ek == 0u && vv < FIRST_TAG_BITS) {
                        uint32_t da_len; memcpy(&da_len, cage + st_off + 8, 4);
                        if (idx < da_len) {
                            double dv = u64_to_f64(vv);
                            memcpy(cage + st_off + 16 + (size_t)idx * 8u, &dv, 8);
                            NEXT_AT(sh_next);
                        }
                    } else if (ek == 1u || ek == 2u) {
                        if (__builtin_expect(inline_arr_sv_put_fast(vm, cage, obj, ek, st_off, idx, vv), 1)) {
                            NEXT_AT(sh_next);
                        }
                    }
                }
            } else if (kind == CELL_TYPED_ARRAY) {
                if (__builtin_expect(inline_ta_put(vm, cage, obj, meta, idx, vv), 1)) {
                    NEXT_AT(sh_next);
                }
            }
        } else if (idx == len && (meta & (0xffu | FLAG_FROZEN | FLAG_ARRAY_HAS_INDEX_PROPS)) == CELL_ARRAY) {
            if (ibex_try_put_arr_append(vm, cage, (uint32_t)ov, obj, meta, len, vv)) {
                NEXT_AT(sh_next);
            }
        }
    }
    PREP_SLOW();
    int32_t err = ibex_slow_put_by_val(vm, ov, f64_to_u64((double)idx), vv);
    cage = vm->cage_base;
    budget = vm->fuel_budget_left;
    if (__builtin_expect(err != 0, 0)) {
        if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception);
        return vm->status;
    }
    NEXT_AT(ip + OP_LENGTHS[*ip]);
}

L_new_array_body: {
    uint8_t dst = ip[1];
    uint32_t cap = sh_u32;
    if (cap < 4u) cap = 4u;
    uint32_t da_sz = (16u + cap * 8u + 7u) & ~7u;
    uint32_t total_sz = da_sz + 24u;
    if (__builtin_expect(!vm->gc_stress && cap <= 64u && vm->nursery_ptr + total_sz <= vm->nursery_end, 1)) {
        uint32_t da_off = vm->nursery_ptr;
        uint32_t arr_off = da_off + da_sz;
        vm->nursery_ptr = arr_off + 24u;
        uint8_t *da = cage + da_off;
        uint32_t da_meta = CELL_DOUBLE_ARRAY, zero = 0u;
        memcpy(da, &da_meta, 4); memcpy(da + 4, &cap, 4);
        memcpy(da + 8, &zero, 4); memcpy(da + 12, &zero, 4);
        uint8_t *ar = cage + arr_off;
        uint32_t ar_meta = CELL_ARRAY, aproto = vm->array_proto, esh = vm->empty_shape_id;
        memcpy(ar, &ar_meta, 4); memcpy(ar + 4, &zero, 4);
        memcpy(ar + 8, &aproto, 4); memcpy(ar + 12, &da_off, 4);
        memcpy(ar + 16, &zero, 4); memcpy(ar + 20, &esh, 4);
        regs[dst] = PTAG_OBJECT | (uint64_t)arr_off;
        NEXT_AT(sh_next);
    }
    PREP_SLOW();
    uint64_t r = ibex_slow_new_array(vm, cap);
    CHECK_SLOW_STATUS();
    regs[dst] = r;
    NEXT_AT(ip + OP_LENGTHS[*ip]);
}

L_new_array_buf_body: {
    uint8_t dst = ip[1];
    uint16_t tid = (uint16_t)sh_u32;
    uint64_t arr_v;
    if (__builtin_expect(inline_new_array_buf_fast(vm, cage, tid, &arr_v), 1)) {
        regs[dst] = arr_v;
        NEXT_AT(ip + OP_LENGTHS[*ip]);
    }
    PREP_SLOW();
    uint64_t r = ibex_slow_new_array_buf(vm, tid);
    CHECK_SLOW_STATUS();
    regs[dst] = r;
    NEXT_AT(ip + OP_LENGTHS[*ip]);
}

L_new_closure_body: {
    uint8_t dst = ip[1];
    uint16_t fn_id = (uint16_t)sh_u32;
    uint8_t nuv = sh_u8;
    uint32_t sz = (24u + (uint32_t)nuv * 4u + 7u) & ~7u;
    if (__builtin_expect(!vm->gc_stress && vm->nursery_ptr + sz <= vm->nursery_end, 1)) {
        uint32_t off = vm->nursery_ptr;
        vm->nursery_ptr = off + sz;
        uint8_t *p = cage + off;
        uint64_t w0 = (uint64_t)(CELL_CLOSURE | ((uint32_t)nuv << 16)) | ((uint64_t)fn_id << 32);
        uint64_t w1 = (uint64_t)vm->function_proto;
        uint64_t w2 = ((uint64_t)vm->cur_module_id) << 32;
        memcpy(p, &w0, 8); memcpy(p + 8, &w1, 8); memcpy(p + 16, &w2, 8);
        if (__builtin_expect(nuv <= 2u, 1)) {
            uint32_t *uvs = (uint32_t *)(p + 24);
            if (nuv >= 1u) uvs[0] = SV_UNDEFINED;
            if (nuv == 2u) uvs[1] = SV_UNDEFINED;
        } else {
            uint32_t *uvs = (uint32_t *)(p + 24);
            for (uint8_t _i = 0; _i < nuv; _i++) uvs[_i] = SV_UNDEFINED;
        }
        regs[dst] = PTAG_OBJECT | (uint64_t)off;
        NEXT_AT(sh_next);
    }
    PREP_SLOW();
    uint64_t r = ibex_slow_new_closure(vm, fn_id, nuv);
    CHECK_SLOW_STATUS();
    regs[dst] = r;
    NEXT_AT(ip + OP_LENGTHS[*ip]);
}

L_new_closure1_body: {
    uint8_t dst = ip[1], uv_r = sh_u8;
    uint16_t fn_id = (uint16_t)sh_u32;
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
        NEXT_AT(sh_next);
    }
    PREP_SLOW();
    uint64_t r = ibex_slow_new_closure1(vm, fn_id, regs[uv_r]);
    CHECK_SLOW_STATUS();
    regs[dst] = r;
    NEXT_AT(ip + OP_LENGTHS[*ip]);
}

L_call_prop0_body: {
    uint8_t dst = ip[1];
    uint64_t ov = regs[ip[2]], callee_v = ETAG_UNDEFINED;
    if (__builtin_expect(!inline_pic_get_obj(vm, cage, ov, &ics[sh_u8], &callee_v), 0)) {
        int is8 = (*ip == OP_CALL_PROP0_8);
        uint16_t atom = is8 ? (uint16_t)ip[3] : rd_u16(ip + 3);
        uint8_t ic = is8 ? ip[4] : ip[5];
        if (!(ics[ic].entries[3].shape_id != 0u && ibex_try_call_prop_mega_get(vm, cage, ov, atom, &callee_v))) {
            PREP_SLOW();
            uint64_t ov_tmp = ov;
            callee_v = ibex_slow_get_prop_for_call(vm, &ov_tmp, atom, &ics[ic]);
            ov = ov_tmp;
            CHECK_SLOW_STATUS();
        }
    }
    uint8_t step_len = OP_LENGTHS[*ip];
    const uint8_t *ret_ip = ip + step_len;
    TRY_CALL_CLOSURE(callee_v, ov, ret_ip, dst, step_len, 0u, 0, {
        if (nregs == 1u) { new_regs[0] = ETAG_UNDEFINED; }
        else if (nregs == 2u) { new_regs[0] = ETAG_UNDEFINED; new_regs[1] = ETAG_UNDEFINED; }
        else { fill_undef_regs(new_regs, 0, nregs); }
    });
    slow_callee = callee_v; slow_this = ov;
    slow_args = NULL; slow_argc = 0u;
    slow_dst = dst; slow_ret_ip = ret_ip;
    goto L_call_native_slow;
}

L_call_prop1_body: {
    uint8_t dst = ip[1], a0_r = ip[3];
    uint64_t ov = regs[ip[2]], a0 = regs[a0_r], callee_v = ETAG_UNDEFINED;
    if (__builtin_expect(!inline_pic_get_obj(vm, cage, ov, &ics[sh_u8], &callee_v), 0)) {
        int is8 = (*ip == OP_CALL_PROP1_8);
        uint16_t atom = is8 ? (uint16_t)ip[4] : rd_u16(ip + 4);
        uint8_t ic = is8 ? ip[5] : ip[6];
        if (!(ics[ic].entries[3].shape_id != 0u && ibex_try_call_prop_mega_get(vm, cage, ov, atom, &callee_v))) {
            PREP_SLOW();
            uint64_t ov_tmp = ov;
            callee_v = ibex_slow_get_prop_for_call(vm, &ov_tmp, atom, &ics[ic]);
            ov = ov_tmp;
            CHECK_SLOW_STATUS();
            a0 = regs[a0_r];
        }
    }
    uint8_t step_len = OP_LENGTHS[*ip];
    const uint8_t *ret_ip = ip + step_len;
    TRY_CALL_CLOSURE(callee_v, ov, ret_ip, dst, step_len, 1u, 0, {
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
                        NEXT_AT(ret_ip);
                    }
                }
            }
        }
    }
    slow_callee = callee_v; slow_this = ov;
    slow_abuf[0] = a0;
    slow_args = slow_abuf; slow_argc = 1u;
    slow_dst = dst; slow_ret_ip = ret_ip;
    goto L_call_native_slow;
}

L_call_prop2_body: {
    uint8_t dst = ip[1], a0_r = ip[3], a1_r = ip[4];
    uint64_t ov = regs[ip[2]], a0 = regs[a0_r], a1 = regs[a1_r], callee_v = ETAG_UNDEFINED;
    if (__builtin_expect(!inline_pic_get_obj(vm, cage, ov, &ics[sh_u8], &callee_v), 0)) {
        int is8 = (*ip == OP_CALL_PROP2_8);
        uint16_t atom = is8 ? (uint16_t)ip[5] : rd_u16(ip + 5);
        uint8_t ic = is8 ? ip[6] : ip[7];
        if (!(ics[ic].entries[3].shape_id != 0u && ibex_try_call_prop_mega_get(vm, cage, ov, atom, &callee_v))) {
            PREP_SLOW();
            uint64_t ov_tmp = ov;
            callee_v = ibex_slow_get_prop_for_call(vm, &ov_tmp, atom, &ics[ic]);
            ov = ov_tmp;
            CHECK_SLOW_STATUS();
            a0 = regs[a0_r]; a1 = regs[a1_r];
        }
    }
    uint8_t step_len = OP_LENGTHS[*ip];
    const uint8_t *ret_ip = ip + step_len;
    TRY_CALL_CLOSURE(callee_v, ov, ret_ip, dst, step_len, 2u, 0, {
        new_regs[0] = a0; new_regs[1] = a1;
        if (nregs > 2u) fill_undef_regs(new_regs, 2u, nregs);
    });
    slow_callee = callee_v; slow_this = ov;
    slow_abuf[0] = a0; slow_abuf[1] = a1; slow_args = slow_abuf; slow_argc = 2u;
    slow_dst = dst; slow_ret_ip = ret_ip;
    goto L_call_native_slow;
}

L_iter_next_body: {
    uint8_t dst = ip[1];
    uint64_t iter_v = regs[ip[2]], next_v = regs[ip[3]];
    uint64_t step_v = ETAG_UNDEFINED;
    int fk = ibex_try_iter_next_raw(vm, cage, iter_v, next_v, &step_v);
    if (__builtin_expect(fk == 1, 1)) {
        regs[dst] = step_v;
        NEXT_AT(sh_next);
    } else if (fk == 2) {
        if (sh_rel <= 0 && __builtin_expect(--budget == 0u, 0)) { REFILL_BUDGET_AT(ip + sh_rel); }
        NEXT_AT(ip + sh_rel);
    }
    PREP_SLOW(); vm->fuel_budget_left = budget;
    uint32_t done = ibex_slow_iter_next(vm, iter_v, next_v, &step_v);
    budget = vm->fuel_budget_left; CHECK_SLOW_STATUS();
    if (done) {
        int32_t r = (*ip == OP_ITER_NEXT8) ? (int8_t)ip[4] : rd_i16(ip + 4);
        if (r <= 0 && __builtin_expect(--budget == 0u, 0)) { REFILL_BUDGET_AT(ip + r); }
        NEXT_AT(ip + r);
    }
    regs[dst] = step_v;
    NEXT_AT(ip + OP_LENGTHS[*ip]);
}

L_throw_error_body: {
    PREP_SLOW();
    ibex_slow_throw_error(vm, ip[1], sh_u32);
    cage = vm->cage_base;
    budget = vm->fuel_budget_left;
    if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception);
    return vm->status;
}
