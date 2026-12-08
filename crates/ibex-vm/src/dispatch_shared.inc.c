/*
 * Shared dispatch bodies for wide/short opcode pairs (`OP_*` and `OP_*8`).
 * Included at the tail of `ibex_dispatch_enter` in `dispatch.c` alongside the cold
 * slow-path labels (`L_call_getter_slow`, `L_call_native_slow`, etc.).
 *
 * Each opcode stub in `dispatch_{arith,obj,call}.inc.c` sets `sh_u32` / `sh_u8` / `sh_rel`
 * / `sh_next` using its own `OP_LEN_*` constant and jumps here. Any slow path after a
 * C/Rust call reloads instruction length from `OP_LENGTHS[*ip]` (generated from
 * `OPCODE_SPECS`) so no scratch variable stays live across slow calls.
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
                    uint16_t atom = (*ip == OP_GET_BY_ID8) ? (uint16_t)ip[3] : rd_u16(ip + 3);
                    uint64_t mv;
                    int mr = ibex_rt_mega_get(vm, cage, obj, meta, sh, atom, &mv);
                    const uint8_t *nx = ip + OP_LENGTHS[*ip];
                    if (mr == 1) { regs[dst] = mv; NEXT_AT(nx); }
                    else if (mr == 2) { CALL_GETTER_SLOW(mv, ov, dst, nx); }
                    goto L_get_by_id_slow;
                }
            }
            uint32_t ke = e->kind_epoch;
            uint32_t kind = ke & 0xffu;
            if (__builtin_expect(kind == PIC_OWN_INLINE, 1)) {
                uint32_t sl = e->slot;
                if (__builtin_expect(sl < (meta >> 16), 1)) {
                    uint32_t sv; memcpy(&sv, obj + 16 + sl * 4u, 4);
                    regs[dst] = unpack_sv(cage, sv);
                    NEXT_AT(sh_next);
                }
            } else if (kind == PIC_OWN_OVERFLOW && __builtin_expect((meta >> 16) == e->aux_u32, 1)) {
                uint32_t ov_off, ov_len; memcpy(&ov_off, obj + 8, 4);
                if (__builtin_expect(ov_off != 0u, 1)) {
                    memcpy(&ov_len, cage + ov_off + 8, 4);
                    if (__builtin_expect(e->slot < ov_len, 1)) {
                        uint32_t sv; memcpy(&sv, cage + ov_off + 16 + (size_t)e->slot * 4u, 4);
                        regs[dst] = unpack_sv(cage, sv);
                        NEXT_AT(sh_next);
                    }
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
                else if (gr == 2) { CALL_GETTER_SLOW(gv, ov, dst, nx); }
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
            || ibex_rt_mega_get(vm, cage, NULL, 0u, SYNTH_SHAPE_STRING, atom, &sv_val) == 1) {
            regs[dst] = sv_val;
            NEXT_AT(ip + OP_LENGTHS[*ip]);
        }
    } else if (ov < FIRST_TAG_BITS) {
        int is8 = (*ip == OP_GET_BY_ID8);
        uint16_t atom = is8 ? (uint16_t)ip[3] : rd_u16(ip + 3);
        uint8_t ic = is8 ? ip[4] : ip[5];
        uint64_t sv_val;
        if (inline_pic_get_proto_synth(vm, cage, SYNTH_SHAPE_NUMBER, &ics[ic], &sv_val)
            || ibex_rt_mega_get(vm, cage, NULL, 0u, SYNTH_SHAPE_NUMBER, atom, &sv_val) == 1) {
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
                    uint16_t atom = (*ip == OP_PUT_BY_ID8) ? (uint16_t)ip[3] : rd_u16(ip + 3);
                    if (ibex_rt_mega_put(vm, cage, obj_off, meta, sh, atom, vv)) {
                        NEXT_AT(ip + OP_LENGTHS[*ip]);
                    }
                    goto L_put_by_id_slow;
                }
            }
            uint32_t ke = e->kind_epoch;
            uint32_t kind = ke & 0xffu;
            uint32_t sl = e->slot;
            if (kind == PIC_OWN_INLINE && __builtin_expect(sl < (meta >> 16), 1)) {
                uint32_t sv = pack_sv(vm, fp, &cage, vv);
                if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { vm->fp = fp; vm->fuel_budget_left = budget; return vm->status; }
                obj_off = (uint32_t)regs[obj_r];
                memcpy(cage + obj_off + 16 + sl * 4u, &sv, 4);
                check_write_barrier(vm, cage, obj_off, sv);
                NEXT_AT(ip + OP_LENGTHS[*ip]);
            } else if (kind == PIC_ADD_INLINE
                       && __builtin_expect((ke >> 8) == (vm->proto_epoch & 0x00ffffffu) && sl < (meta >> 16), 1)) {
                uint32_t new_sh = e->aux_u32;
                uint32_t sv = pack_sv(vm, fp, &cage, vv);
                if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { vm->fp = fp; vm->fuel_budget_left = budget; return vm->status; }
                obj_off = (uint32_t)regs[obj_r];
                uint8_t *obj2 = cage + obj_off;
                memcpy(obj2 + 16 + sl * 4u, &sv, 4);
                memcpy(obj2 + 4, &new_sh, 4);
                check_write_barrier(vm, cage, obj_off, sv);
                NEXT_AT(ip + OP_LENGTHS[*ip]);
            } else if (kind == PIC_OWN_OVERFLOW && __builtin_expect((meta >> 16) == e->aux_u32, 1)) {
                uint32_t ov_off; memcpy(&ov_off, obj + 8, 4);
                if (__builtin_expect(ov_off != 0u, 1)) {
                    uint32_t ov_cap; memcpy(&ov_cap, cage + ov_off + 4, 4);
                    if (__builtin_expect(sl < ov_cap, 1)) {
                        uint32_t sv = pack_sv(vm, fp, &cage, vv);
                        if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { vm->fp = fp; vm->fuel_budget_left = budget; return vm->status; }
                        obj_off = (uint32_t)regs[obj_r];
                        memcpy(&ov_off, cage + obj_off + 8, 4);
                        memcpy(cage + ov_off + 16 + sl * 4u, &sv, 4);
                        check_write_barrier(vm, cage, ov_off, sv);
                        NEXT_AT(ip + OP_LENGTHS[*ip]);
                    }
                }
            } else if (kind == PIC_ADD_OVERFLOW
                       && __builtin_expect((ke >> 8) == (vm->proto_epoch & 0x00ffffffu) && (meta >> 16) == (sl >> 16), 1)) {
                uint32_t ov_idx = sl & 0xffffu;
                uint32_t ov_off; memcpy(&ov_off, obj + 8, 4);
                if (__builtin_expect(ov_off != 0u, 1)) {
                    uint32_t ov_cap; memcpy(&ov_cap, cage + ov_off + 4, 4);
                    if (__builtin_expect(ov_idx < ov_cap, 1)) {
                        uint32_t new_sh = e->aux_u32;
                        uint32_t sv = pack_sv(vm, fp, &cage, vv);
                        if (__builtin_expect(vm->status != DISPATCH_OK, 0)) { vm->fp = fp; vm->fuel_budget_left = budget; return vm->status; }
                        obj_off = (uint32_t)regs[obj_r];
                        memcpy(&ov_off, cage + obj_off + 8, 4);
                        uint8_t *ovp = cage + ov_off;
                        uint32_t ov_len; memcpy(&ov_len, ovp + 8, 4);
                        memcpy(ovp + 16 + (size_t)ov_idx * 4u, &sv, 4);
                        if (ov_idx >= ov_len) { uint32_t nl = ov_idx + 1u; memcpy(ovp + 8, &nl, 4); }
                        memcpy(cage + obj_off + 4, &new_sh, 4);
                        check_write_barrier(vm, cage, ov_off, sv);
                        NEXT_AT(ip + OP_LENGTHS[*ip]);
                    }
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

L_define_own_by_id_body: {
    uint64_t ov = regs[ip[1]], vv = regs[ip[2]];
    if (__builtin_expect(ibex_rt_define_own_by_id(vm, cage, ov, vv, &ics[sh_u8]), 1)) {
        NEXT_AT(ip + OP_LENGTHS[*ip]);
    }
    int is8 = (*ip == OP_DEFINE_OWN_BY_ID8);
    uint16_t atom = is8 ? (uint16_t)ip[3] : rd_u16(ip + 3);
    uint8_t ic = is8 ? ip[4] : ip[5];
    PREP_SLOW();
    int32_t err = ibex_slow_define_own_by_id(vm, ov, vv, atom, &ics[ic]);
    cage = vm->cage_base;
    budget = vm->fuel_budget_left;
    if (__builtin_expect(err != 0, 0)) {
        if (vm->status == DISPATCH_THROW) HANDLE_THROW(vm->exception);
        return vm->status;
    }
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
            for (uint8_t i = 0; i < nuv; i++) uvs[i] = SV_UNDEFINED;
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
        PREP_SLOW();
        uint64_t ov_tmp = ov;
        callee_v = ibex_slow_get_prop_for_call(vm, &ov_tmp, atom, &ics[ic]);
        ov = ov_tmp;
        CHECK_SLOW_STATUS();
    }
    uint8_t step_len = OP_LENGTHS[*ip];
    const uint8_t *ret_ip = ip + step_len;
    TRY_CALL_CLOSURE(callee_v, ov, ret_ip, dst, step_len, 0u, 0, {
        if (nregs == 1u) { new_regs[0] = ETAG_UNDEFINED; }
        else if (nregs == 2u) { new_regs[0] = ETAG_UNDEFINED; new_regs[1] = ETAG_UNDEFINED; }
        else { fill_undef_regs(new_regs, 0, nregs); }
    });
    CALL_NATIVE_SLOW(callee_v, ov, NULL, 0u, dst, ret_ip);
}
