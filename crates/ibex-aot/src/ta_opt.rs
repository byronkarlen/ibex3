//! Loop-invariant `TypedArray` backing-pointer hoisting for `ibex-aot`.
//!
//! For natural loops with loop-invariant `TypedArray` registers accessed via `GetByVal`/`PutByVal`,
//! resolves the non-resizable `ArrayBuffer`, EPT backing pointer, clamped element length, and
//! element kind once per loop entry (re-validating lazily after any call/getter/slow-path that
//! could detach or freeze the buffer).

use crate::analyze::{DecodedOp, FuncAnalysis, op_use_def};
use std::collections::BTreeSet;
use std::fmt::Write;

#[derive(Copy, Clone, Debug)]
pub(crate) struct HoistedTaSlot {
    pub obj_reg: u8,
    pub needs_rw: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct HoistedTaLoop {
    pub id: usize,
    pub slots: Vec<HoistedTaSlot>,
}

/// Per-function loop-invariant `TypedArray` hoisting plan.
pub(crate) struct TaOptPlan {
    pub loops: Vec<HoistedTaLoop>,
    /// For each instruction index, `Some((loop_id, slot_idx))` if it is a hoisted `GetByVal`/`PutByVal`.
    pub sites: Vec<Option<(usize, usize)>>,
    /// Bitmask of hoisted loop IDs active at each instruction index (for invalidation).
    pub active_loop_mask: Vec<u64>,
    /// Bitmask of hoisted loop IDs to reset before `L_pc_{top_pc}:` (fallthrough preheader).
    pub reset_before_label: Vec<u64>,
    /// Bitmask of hoisted loop IDs to reset after `L_pc_{pc}:` (external jump to `top_pc`).
    pub reset_after_label: Vec<u64>,
}

impl TaOptPlan {
    pub fn empty(n: usize) -> Self {
        Self {
            loops: Vec::new(),
            sites: vec![None; n],
            active_loop_mask: vec![0; n],
            reset_before_label: vec![0; n],
            reset_after_label: vec![0; n],
        }
    }
}

pub(crate) fn plan_ta_opt(fa: &FuncAnalysis) -> TaOptPlan {
    let n = fa.insts.len();
    let mut plan = TaOptPlan::empty(n);
    if n == 0 {
        return plan;
    }
    let nregs = fa.meta.num_regs;
    let mut claimed = BTreeSet::new();

    for (back_idx, inst) in fa.insts.iter().enumerate() {
        if plan.loops.len() >= 8 {
            break;
        }
        let Some(target_pc) = inst.op.jump_target() else {
            continue;
        };
        if target_pc >= inst.pc {
            continue;
        }
        let Some(&top_idx) = fa.pc_to_idx.get(&target_pc) else {
            continue;
        };
        if top_idx == 0 || fa.counted_loops.contains_key(&target_pc) {
            continue;
        }
        if (top_idx..=back_idx).any(|idx| claimed.contains(&idx)) {
            continue;
        }
        let top_pc = fa.insts[top_idx].pc;
        let back_pc = fa.insts[back_idx].pc;

        // Reject irreducible loops and loops containing exception handler targets.
        let mut has_mid_jump = false;
        let mut entry_jumps = Vec::new();
        for (idx, other) in fa.insts.iter().enumerate() {
            if idx >= top_idx && idx <= back_idx {
                continue;
            }
            if let Some(t) = other.op.jump_target() {
                if t == top_pc {
                    entry_jumps.push(idx);
                } else if t > top_pc && t <= back_pc {
                    has_mid_jump = true;
                    break;
                }
            }
        }
        if has_mid_jump
            || fa
                .handlers
                .iter()
                .any(|h| (h.handler_pc as usize) >= top_pc && (h.handler_pc as usize) <= back_pc)
        {
            continue;
        }

        // Collect all registers modified anywhere inside the loop.
        let mut loop_defs = crate::analyze::RegSet::EMPTY;
        for idx in top_idx..=back_idx {
            let (_, defs) = op_use_def(fa.insts[idx].op, nregs);
            loop_defs = loop_defs.union(defs);
        }

        // Find loop-invariant `obj` registers accessed via `GetByVal`/`PutByVal`.
        let mut slots: Vec<HoistedTaSlot> = Vec::new();
        let mut loop_sites: Vec<(usize, usize)> = Vec::new();
        for idx in top_idx..=back_idx {
            let (obj, is_put) = match fa.insts[idx].op {
                DecodedOp::GetByVal { obj, .. } => (obj, false),
                DecodedOp::PutByVal { obj, .. } => (obj, true),
                _ => continue,
            };
            if loop_defs.contains(obj) {
                continue;
            }
            if let Some(pos) = slots.iter().position(|s| s.obj_reg == obj) {
                if is_put {
                    slots[pos].needs_rw = true;
                }
                loop_sites.push((idx, pos));
            } else if slots.len() < 4 {
                let pos = slots.len();
                slots.push(HoistedTaSlot {
                    obj_reg: obj,
                    needs_rw: is_put,
                });
                loop_sites.push((idx, pos));
            }
        }
        if loop_sites.is_empty() {
            continue;
        }

        let loop_id = plan.loops.len();
        let bit = 1u64 << loop_id;
        plan.loops.push(HoistedTaLoop { id: loop_id, slots });
        for (idx, s) in loop_sites {
            plan.sites[idx] = Some((loop_id, s));
        }
        for idx in top_idx..=back_idx {
            claimed.insert(idx);
            plan.active_loop_mask[idx] |= bit;
        }
        plan.reset_before_label[top_idx] |= bit;
        for ej in entry_jumps {
            plan.reset_after_label[ej] |= bit;
        }
    }

    plan
}

/// Emit module-level static helpers shared by all hoisted `TypedArray` loops.
pub(crate) fn emit_ta_hoist_helpers(out: &mut String, prefix: &str) {
    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int {prefix}_ta_hoist_resolve(const VmState *vm, const uint8_t *cage, uint64_t ov, int needs_rw, uint8_t **out_dp, uint32_t *out_len, uint16_t *out_tk) {{"
    );
    let _ = writeln!(out, "    if (__builtin_expect((ov & PTAG_MASK) != PTAG_OBJECT, 0)) return 0;");
    let _ = writeln!(out, "    const uint8_t *o = cage + (uint32_t)ov; uint32_t m, len; memcpy(&m, o, 4); memcpy(&len, o + 4, 4);");
    let _ = writeln!(out, "    if (__builtin_expect((m & 0xffu) != CELL_TYPED_ARRAY || (m & FLAG_TA_AUTO_LEN) != 0u || (needs_rw && (m & FLAG_FROZEN) != 0u), 0)) return 0;");
    let _ = writeln!(out, "    uint16_t tk = (uint16_t)(m >> 16); if (__builtin_expect(tk > 8u, 0)) return 0;");
    let _ = writeln!(out, "    uint32_t ab_off, ta_h; memcpy(&ab_off, o + 8, 4); memcpy(&ta_h, o + 24, 4);");
    let _ = writeln!(out, "    if (__builtin_expect(ab_off == 0u || ta_h == 0u, 0)) return 0;");
    let _ = writeln!(out, "    const uint8_t *ab = cage + ab_off; uint32_t ab_m, ab_h; memcpy(&ab_m, ab, 4); memcpy(&ab_h, ab + 16, 4);");
    let _ = writeln!(out, "    if (__builtin_expect((ab_m & 0xffu) != CELL_ARRAY_BUFFER || (ab_m & (FLAG_AB_RESIZABLE | FLAG_AB_SHARED)) != 0u || ab_h != ta_h, 0)) return 0;");
    let _ = writeln!(out, "    uint8_t *dp = NULL; uint32_t avail = 0u;");
    let _ = writeln!(out, "    if (needs_rw) {{ if (!ept_resolve_typed_array_rw(vm, o, &dp, &avail)) return 0; }}");
    let _ = writeln!(out, "    else {{ const uint8_t *cdp = NULL; if (!ept_resolve_typed_array_ro(vm, o, &cdp, &avail)) return 0; dp = (uint8_t *)cdp; }}");
    let _ = writeln!(out, "    uint32_t sh = (tk <= 2u) ? 0u : ((tk <= 4u) ? 1u : ((tk <= 7u) ? 2u : 3u));");
    let _ = writeln!(out, "    uint32_t max_e = avail >> sh;");
    let _ = writeln!(out, "    *out_dp = dp; *out_len = (len < max_e) ? len : max_e; *out_tk = tk; return 1;");
    let _ = writeln!(out, "}}");

    let _ = writeln!(
        out,
        "static __attribute__((always_inline, unused)) inline uint64_t {prefix}_ta_hoist_load(const uint8_t *dp, uint16_t tk, uint32_t idx) {{"
    );
    let _ = writeln!(out, "    double dv;");
    let _ = writeln!(out, "    if (__builtin_expect(tk == 0u || tk == 2u, 1)) {{ dv = (double)dp[idx]; }}");
    let _ = writeln!(out, "    else if (tk == 6u) {{ uint32_t uv; memcpy(&uv, dp + (size_t)idx * 4u, 4); dv = (double)uv; }}");
    let _ = writeln!(out, "    else if (tk == 4u) {{ uint16_t uv; memcpy(&uv, dp + (size_t)idx * 2u, 2); dv = (double)uv; }}");
    let _ = writeln!(out, "    else if (tk == 5u) {{ int32_t iv; memcpy(&iv, dp + (size_t)idx * 4u, 4); dv = (double)iv; }}");
    let _ = writeln!(out, "    else if (tk == 3u) {{ int16_t iv; memcpy(&iv, dp + (size_t)idx * 2u, 2); dv = (double)iv; }}");
    let _ = writeln!(out, "    else if (tk == 1u) {{ dv = (double)(int8_t)dp[idx]; }}");
    let _ = writeln!(out, "    else if (tk == 7u) {{ float fv; memcpy(&fv, dp + (size_t)idx * 4u, 4); return f64_to_u64((double)fv); }}");
    let _ = writeln!(out, "    else {{ memcpy(&dv, dp + (size_t)idx * 8u, 8); return f64_to_u64(dv); }}");
    let _ = writeln!(out, "    uint64_t u; memcpy(&u, &dv, 8); return u;");
    let _ = writeln!(out, "}}");

    let _ = writeln!(
        out,
        "static __attribute__((always_inline, unused)) inline void {prefix}_ta_hoist_store(uint8_t *dp, uint16_t tk, uint32_t idx, double dv) {{"
    );
    let _ = writeln!(out, "    if (__builtin_expect(tk == 0u, 1)) {{ dp[idx] = (uint8_t)js_to_i32(dv); }}");
    let _ = writeln!(out, "    else if (tk == 6u) {{ uint32_t uv = (uint32_t)js_to_i32(dv); memcpy(dp + (size_t)idx * 4u, &uv, 4); }}");
    let _ = writeln!(out, "    else if (tk == 4u) {{ uint16_t uv = (uint16_t)js_to_i32(dv); memcpy(dp + (size_t)idx * 2u, &uv, 2); }}");
    let _ = writeln!(out, "    else if (tk == 5u) {{ int32_t iv = js_to_i32(dv); memcpy(dp + (size_t)idx * 4u, &iv, 4); }}");
    let _ = writeln!(out, "    else if (tk == 3u) {{ int16_t iv = (int16_t)js_to_i32(dv); memcpy(dp + (size_t)idx * 2u, &iv, 2); }}");
    let _ = writeln!(out, "    else if (tk == 1u) {{ dp[idx] = (uint8_t)(int8_t)js_to_i32(dv); }}");
    let _ = writeln!(out, "    else if (tk == 2u) {{ uint8_t cv; if (!(dv > 0.0)) cv = 0u; else if (dv >= 255.0) cv = 255u; else {{ double f = floor(dv), diff = dv - f; int iv = (int)f; if (diff > 0.5 || (diff == 0.5 && (iv & 1) != 0)) iv++; cv = (uint8_t)iv; }} dp[idx] = cv; }}");
    let _ = writeln!(out, "    else if (tk == 7u) {{ float fv = f64_to_f32_safe(dv); memcpy(dp + (size_t)idx * 4u, &fv, 4); }}");
    let _ = writeln!(out, "    else {{ memcpy(dp + (size_t)idx * 8u, &dv, 8); }}");
    let _ = writeln!(out, "}}\n");
}

pub(crate) fn emit_ta_decls(out: &mut String, plan: &TaOptPlan) {
    for lp in &plan.loops {
        let id = lp.id;
        let _ = writeln!(out, "    uint32_t _tah_ok_{id} = 0u;");
        for (s, _) in lp.slots.iter().enumerate() {
            let _ = writeln!(
                out,
                "    uint8_t *_tah_dp_{id}_{s} = NULL; uint32_t _tah_len_{id}_{s} = 0u; uint16_t _tah_tk_{id}_{s} = 0u;"
            );
        }
    }
}

pub(crate) fn emit_ta_preheader(out: &mut String, plan: &TaOptPlan, inst_idx: usize) {
    let mut m = plan.reset_before_label[inst_idx];
    while m != 0 {
        let id = m.trailing_zeros();
        m &= m - 1;
        let _ = writeln!(out, "    _tah_ok_{id} = 0u;");
    }
}

pub(crate) fn emit_ta_entry_reset(out: &mut String, plan: &TaOptPlan, inst_idx: usize) {
    let mut m = plan.reset_after_label[inst_idx];
    while m != 0 {
        let id = m.trailing_zeros();
        m &= m - 1;
        let _ = writeln!(out, "    _tah_ok_{id} = 0u;");
    }
}

pub(crate) fn emit_ta_invalidate(out: &mut String, plan: &TaOptPlan, inst_idx: usize) {
    let mut m = plan.active_loop_mask[inst_idx];
    while m != 0 {
        let id = m.trailing_zeros();
        m &= m - 1;
        let _ = write!(out, " _tah_ok_{id} = 0u;");
    }
}
