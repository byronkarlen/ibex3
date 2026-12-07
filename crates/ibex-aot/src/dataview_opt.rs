//! Multi-block loop-invariant `DataView` descriptor hoisting and fused method emission for `ibex-aot`.
//!
//! Works on both single-block and multi-block natural loops (including loops with internal `if`/`else`
//! branches such as `w2_ab` and `w2_ab_f32`), hoisting `dataview_shape_id`, `ArrayBuffer` non-resizable
//! check, `ept_resolve_buffer_ro`/`_rw`, `[voff .. voff + vlen]` bounds, and `vm->proto_epoch`-checked
//! `DataView.prototype.{get,set}*` callee identity out of the loop body.
//!
//! @ref LLP 0007.002#3-aot-dataview-optimization-cratesibex-aotsrcdataview_optrs — AOT DataView hoisting

use crate::analyze::{DecodedOp, FuncAnalysis, op_use_def};
use ibex_bc::ModuleView;
use std::collections::BTreeSet;
use std::fmt::Write;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub(crate) struct DvMethod {
    pub bid: u32,
    pub k: u32,
    pub width: u32,
    pub is_get: bool,
}

fn dv_method_from_name(name: &str) -> Option<DvMethod> {
    let (bid, is_get) = match name {
        "getInt8" => (424, true),
        "getUint8" => (425, true),
        "getInt16" => (426, true),
        "getUint16" => (427, true),
        "getInt32" => (428, true),
        "getUint32" => (429, true),
        "getFloat32" => (430, true),
        "getFloat64" => (431, true),
        "setInt8" => (434, false),
        "setUint8" => (435, false),
        "setInt16" => (436, false),
        "setUint16" => (437, false),
        "setInt32" => (438, false),
        "setUint32" => (439, false),
        "setFloat32" => (440, false),
        "setFloat64" => (441, false),
        _ => return None,
    };
    let k = if is_get { bid - 424 } else { bid - 434 };
    let width = if k <= 1 {
        1
    } else if k <= 3 {
        2
    } else if k <= 6 {
        4
    } else {
        8
    };
    Some(DvMethod {
        bid,
        k,
        width,
        is_get,
    })
}

#[derive(Copy, Clone, Debug)]
struct MatchedDvCall {
    get_idx: usize,
    call_idx: usize,
    dv_reg: u8,
    base: u8,
    dst: u8,
    ic: u8,
    method: DvMethod,
    const_le: Option<bool>,
}

/// One hoisted `DataView` natural loop descriptor (`_dvh_dp_{id}`, `_dvh_len_{id}`, `_dvh_ok_{id}`).
#[derive(Clone, Debug)]
pub(crate) struct HoistedDvLoop {
    pub id: usize,
    pub top_idx: usize,
    pub dv_reg: u8,
    pub needs_rw: bool,
    /// Distinct `(ic, expected_bid)` method lookups validated once in the loop header guard.
    pub method_ics: Vec<(u8, u32)>,
}

/// Fused `GetById` site inside a hoisted `DataView` loop.
#[derive(Copy, Clone, Debug)]
pub(crate) struct HoistedDvGetSite {
    pub loop_id: usize,
    pub method_slot: usize,
}

/// Fused `Call` site inside a hoisted `DataView` loop.
#[derive(Copy, Clone, Debug)]
pub(crate) struct HoistedDvCallSite {
    pub loop_id: usize,
    pub base: u8,
    pub dst: u8,
    pub method: DvMethod,
    pub const_le: Option<bool>,
}

/// Per-function AOT `DataView` loop-hoisting plan.
pub(crate) struct DataViewOptPlan {
    pub loops: Vec<HoistedDvLoop>,
    pub get_sites: Vec<Option<HoistedDvGetSite>>,
    pub call_sites: Vec<Option<HoistedDvCallSite>>,
    /// Bitmask of hoisted loop IDs active at each instruction index (for `check_slow` invalidation).
    pub active_loop_mask: Vec<u64>,
    /// Bitmask of hoisted loop IDs to reset before `L_pc_{top_pc}:` (fallthrough preheader).
    pub reset_before_label: Vec<u64>,
    /// Bitmask of hoisted loop IDs to reset after `L_pc_{pc}:` (before external jump to `top_pc`).
    pub reset_after_label: Vec<u64>,
}

impl DataViewOptPlan {
    pub fn empty(n: usize) -> Self {
        Self {
            loops: Vec::new(),
            get_sites: vec![None; n],
            call_sites: vec![None; n],
            active_loop_mask: vec![0; n],
            reset_before_label: vec![0; n],
            reset_after_label: vec![0; n],
        }
    }
}

/// Match `Mov base+1, dv` + `GetById base, base+1, atom, ic` + `...` + `Call dst, base, argc`
/// within the same basic block.
fn match_dv_calls(view: &ModuleView<'_>, fa: &FuncAnalysis) -> Vec<MatchedDvCall> {
    let n = fa.insts.len();
    let nregs = fa.meta.num_regs;
    let mut out = Vec::new();
    for call_idx in 0..n {
        let DecodedOp::Call { dst, base, argc } = fa.insts[call_idx].op else {
            continue;
        };
        if argc == 0 || argc > 3 {
            continue;
        }
        // Scan backwards in the same basic block for the `GetById` populating `base`.
        let mut get_idx_opt = None;
        let mut i = call_idx;
        while i > 0 {
            if fa.label_pcs.contains(&fa.insts[i].pc) {
                break;
            }
            i -= 1;
            let op = fa.insts[i].op;
            match op {
                DecodedOp::GetById {
                    dst: gd,
                    obj,
                    atom,
                    ic,
                } if gd == base => {
                    if let Some(name) = view.string_to_rust(atom as u32)
                        && let Some(method) = dv_method_from_name(&name)
                    {
                        let argc_ok = if method.is_get {
                            argc == 1 || argc == 2
                        } else {
                            argc == 2 || argc == 3
                        };
                        if argc_ok {
                            get_idx_opt = Some((i, obj, ic, method));
                        }
                    }
                    break;
                }
                // Any intervening call/construct or write to `base`/`base+1` breaks the match.
                DecodedOp::Call { .. }
                | DecodedOp::Call0 { .. }
                | DecodedOp::Call1 { .. }
                | DecodedOp::Call2 { .. }
                | DecodedOp::Call3 { .. }
                | DecodedOp::CallThis0 { .. }
                | DecodedOp::CallThis1 { .. }
                | DecodedOp::CallThis2 { .. }
                | DecodedOp::CallProp0 { .. }
                | DecodedOp::CallProp1 { .. }
                | DecodedOp::CallProp2 { .. }
                | DecodedOp::CallBuiltin { .. }
                | DecodedOp::IterOpen { .. }
                | DecodedOp::IterNext { .. }
                | DecodedOp::IterClose { .. }
                | DecodedOp::DefineOwn { .. }
                | DecodedOp::Construct { .. } => break,
                _ => {
                    let (uses, defs) = op_use_def(op, nregs);
                    if defs.contains(base) || defs.contains(base + 1) || uses.contains(base) {
                        break;
                    }
                }
            }
        }
        let Some((get_idx, get_obj, ic, method)) = get_idx_opt else {
            continue;
        };
        // Resolve the invariant `dv_reg`: either `get_obj == base + 1` populated by `Mov base+1, dv`,
        // or `get_obj` directly if `Mov base+1, get_obj` occurred.
        let mut dv_reg_opt = None;
        if get_obj == base + 1 {
            let mut j = get_idx;
            while j > 0 {
                if fa.label_pcs.contains(&fa.insts[j].pc) {
                    break;
                }
                j -= 1;
                let op = fa.insts[j].op;
                if let DecodedOp::Mov { dst: md, src } = op
                    && md == base + 1
                {
                    dv_reg_opt = Some(src);
                    break;
                }
                let (_, defs) = op_use_def(op, nregs);
                if defs.contains(base + 1) {
                    break;
                }
            }
        }
        let Some(dv_reg) = dv_reg_opt else {
            continue;
        };
        // Verify `dv_reg` is not overwritten between `get_idx` and `call_idx`, and `base` is dead
        // after `call_idx` (normal temporary callee slot).
        if fa.live_after[call_idx].contains(base) {
            continue;
        }
        let mut dv_clobbered = false;
        for k in get_idx..call_idx {
            let (_, defs) = op_use_def(fa.insts[k].op, nregs);
            if defs.contains(dv_reg) {
                dv_clobbered = true;
                break;
            }
        }
        if dv_clobbered {
            continue;
        }
        // Determine constant `littleEndian` accurately for the exact method arity.
        let const_le = if method.width == 1 {
            Some(true) // 8-bit ops ignore endianness
        } else if (method.is_get && argc == 1) || (!method.is_get && argc == 2) {
            Some(false) // omitted littleEndian defaults to false (big-endian)
        } else {
            let le_reg = if method.is_get { base + 3 } else { base + 4 };
            let mut found = None;
            for k in (get_idx + 1..call_idx).rev() {
                match fa.insts[k].op {
                    DecodedOp::LoadTrue(r) if r == le_reg => {
                        found = Some(true);
                        break;
                    }
                    DecodedOp::LoadFalse(r) if r == le_reg => {
                        found = Some(false);
                        break;
                    }
                    DecodedOp::LoadUndef(r) if r == le_reg => {
                        found = Some(false);
                        break;
                    }
                    op => {
                        let (_, defs) = op_use_def(op, nregs);
                        if defs.contains(le_reg) {
                            break;
                        }
                    }
                }
            }
            found
        };
        out.push(MatchedDvCall {
            get_idx,
            call_idx,
            dv_reg,
            base,
            dst,
            ic,
            method,
            const_le,
        });
    }
    out
}

/// Returns `true` if `op` cannot mutate prototypes, resize/detach buffers, or run arbitrary JS
/// on its fast path (slow paths, getters, and JS closure calls trigger `emit_dv_invalidate`).
///
/// @ref LLP 0007.004#1-mixed-call-aot-dataview-loop-hoisting-dataview_optrs-emitrs-emit_icrs — allow CapFast/native calls in hoisted DataView loops
fn is_dv_loop_safe_op(op: DecodedOp) -> bool {
    matches!(
        op,
        DecodedOp::Mov { .. }
            | DecodedOp::LoadUndef(_)
            | DecodedOp::LoadNull(_)
            | DecodedOp::LoadTrue(_)
            | DecodedOp::LoadFalse(_)
            | DecodedOp::LoadZero(_)
            | DecodedOp::LoadI8 { .. }
            | DecodedOp::LoadI32 { .. }
            | DecodedOp::LoadConstF64 { .. }
            | DecodedOp::LoadStr { .. }
            | DecodedOp::LoadGlobal(_)
            | DecodedOp::LoadThis(_)
            | DecodedOp::GetUpval { .. }
            | DecodedOp::GetUpvals { .. }
            | DecodedOp::LoadCell { .. }
            | DecodedOp::TypeOf { .. }
            | DecodedOp::GetById { .. }
            | DecodedOp::GetGlobalById { .. }
            | DecodedOp::GetByVal { .. }
            | DecodedOp::GetByIdx { .. }
            | DecodedOp::GetLength { .. }
            | DecodedOp::Call { .. }
            | DecodedOp::Call0 { .. }
            | DecodedOp::Call1 { .. }
            | DecodedOp::Call2 { .. }
            | DecodedOp::Call3 { .. }
            | DecodedOp::CallThis0 { .. }
            | DecodedOp::CallThis1 { .. }
            | DecodedOp::CallThis2 { .. }
            | DecodedOp::CallProp0 { .. }
            | DecodedOp::CallProp1 { .. }
            | DecodedOp::CallProp2 { .. }
            | DecodedOp::Add { .. }
            | DecodedOp::AddN { .. }
            | DecodedOp::Sub { .. }
            | DecodedOp::SubN { .. }
            | DecodedOp::Mul { .. }
            | DecodedOp::MulN { .. }
            | DecodedOp::Div { .. }
            | DecodedOp::DivN { .. }
            | DecodedOp::Mod { .. }
            | DecodedOp::Neg { .. }
            | DecodedOp::BitAnd { .. }
            | DecodedOp::BitOr { .. }
            | DecodedOp::BitXor { .. }
            | DecodedOp::BitNot { .. }
            | DecodedOp::Shl { .. }
            | DecodedOp::Shr { .. }
            | DecodedOp::UShr { .. }
            | DecodedOp::Not { .. }
            | DecodedOp::AddI8N { .. }
            | DecodedOp::BitAndI8N { .. }
            | DecodedOp::BitAndU16N { .. }
            | DecodedOp::ShlI8 { .. }
            | DecodedOp::ShrI8 { .. }
            | DecodedOp::UShrI8 { .. }
            | DecodedOp::Eq { .. }
            | DecodedOp::Neq { .. }
            | DecodedOp::StrictEq { .. }
            | DecodedOp::StrictNeq { .. }
            | DecodedOp::Lt { .. }
            | DecodedOp::Le { .. }
            | DecodedOp::Gt { .. }
            | DecodedOp::Ge { .. }
            | DecodedOp::Jmp { .. }
            | DecodedOp::Jmp32 { .. }
            | DecodedOp::JTrue { .. }
            | DecodedOp::JFalse { .. }
            | DecodedOp::JNullish { .. }
            | DecodedOp::JNotNullish { .. }
            | DecodedOp::JTypeOf { .. }
            | DecodedOp::JLess { .. }
            | DecodedOp::JLessN { .. }
            | DecodedOp::JLeN { .. }
            | DecodedOp::JStrictEq { .. }
            | DecodedOp::JStrictNeq { .. }
            | DecodedOp::JStrictEqI8 { .. }
            | DecodedOp::JStrictNeqI8 { .. }
            | DecodedOp::IncAndJLessN { .. }
    )
}

/// Analyze `fa` for natural loops (single-block or multi-block) operating on an invariant
/// `DataView` receiver register and build a sound hoisting plan.
///
/// @ref LLP 0007.003#12-decoupling-plan_dataview_opt-from-compact_ics — allow DataView hoisting in compact_ics functions
pub(crate) fn plan_dataview_opt(
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
    _compact_ics: bool,
) -> DataViewOptPlan {
    let n = fa.insts.len();
    if !fa.has_loops || !fa.needs_ics || !fa.needs_cage || n == 0 {
        return DataViewOptPlan::empty(n);
    }
    let matched = match_dv_calls(view, fa);
    if matched.is_empty() {
        return DataViewOptPlan::empty(n);
    }

    let nregs = fa.meta.num_regs;
    let mut plan = DataViewOptPlan::empty(n);
    let mut claimed_insts = BTreeSet::new();

    for (back_idx, inst) in fa.insts.iter().enumerate() {
        if plan.loops.len() >= 16 {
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
        // Require fallthrough preheader strictly before `top_idx` (`top_idx > 0`) and no counted
        // loop already specializing `target_pc`.
        if top_idx == 0 || fa.counted_loops.contains_key(&target_pc) {
            continue;
        }
        // Require no overlapping with an already-hoisted loop range.
        if (top_idx..=back_idx).any(|idx| claimed_insts.contains(&idx)) {
            continue;
        }
        // Verify no external jump enters the interior `(top_pc ..= back_pc]` (irreducible loop).
        // External jumps to `top_pc` itself (e.g. `JLessN -> loop_top`) are normal loop entries
        // and get a pre-jump `_dvh_ok = 0; _dvh_ret = 4;` reset via `reset_before_mask`.
        let top_pc = fa.insts[top_idx].pc;
        let back_pc = fa.insts[back_idx].pc;
        let mut has_external_mid_jump = false;
        let mut entry_jump_idxs = Vec::new();
        for (idx, other) in fa.insts.iter().enumerate() {
            if idx >= top_idx && idx <= back_idx {
                continue;
            }
            if let Some(t) = other.op.jump_target() {
                if t == top_pc {
                    entry_jump_idxs.push(idx);
                } else if t > top_pc && t <= back_pc {
                    has_external_mid_jump = true;
                    break;
                }
            }
        }
        if has_external_mid_jump {
            continue;
        }
        // Verify no exception handler lands inside `[top_idx..=back_idx]`.
        if fa
            .handlers
            .iter()
            .any(|h| (h.handler_pc as usize) >= top_pc && (h.handler_pc as usize) <= back_pc)
        {
            continue;
        }

        // Collect all matched `DataView` calls inside `[top_idx..back_idx]`.
        let loop_calls: Vec<&MatchedDvCall> = matched
            .iter()
            .filter(|m| m.get_idx >= top_idx && m.call_idx < back_idx)
            .collect();
        if loop_calls.is_empty() {
            continue;
        }
        // Require a single invariant `dv_reg` for all `DataView` calls in this loop.
        let dv_reg = loop_calls[0].dv_reg;
        if loop_calls.iter().any(|m| m.dv_reg != dv_reg) {
            continue;
        }

        let mut dv_get_set = BTreeSet::new();
        let mut dv_call_set = BTreeSet::new();
        for m in &loop_calls {
            dv_get_set.insert(m.get_idx);
            dv_call_set.insert(m.call_idx);
        }

        // Verify every instruction in `[top_idx..=back_idx]` is loop-safe and never writes `dv_reg`.
        let mut loop_safe = true;
        for idx in top_idx..=back_idx {
            let op = fa.insts[idx].op;
            let (_, defs) = op_use_def(op, nregs);
            if defs.contains(dv_reg) {
                loop_safe = false;
                break;
            }
            if dv_get_set.contains(&idx) || dv_call_set.contains(&idx) {
                continue;
            }
            if !is_dv_loop_safe_op(op) {
                loop_safe = false;
                break;
            }
        }
        if !loop_safe {
            continue;
        }

        let loop_id = plan.loops.len();
        let needs_rw = loop_calls.iter().any(|m| !m.method.is_get);
        let mut method_ics: Vec<(u8, u32)> = Vec::new();
        for m in &loop_calls {
            let key = (m.ic, m.method.bid);
            let method_slot = if let Some(pos) = method_ics.iter().position(|&k| k == key) {
                pos
            } else {
                let pos = method_ics.len();
                method_ics.push(key);
                pos
            };
            plan.get_sites[m.get_idx] = Some(HoistedDvGetSite {
                loop_id,
                method_slot,
            });
            plan.call_sites[m.call_idx] = Some(HoistedDvCallSite {
                loop_id,
                base: m.base,
                dst: m.dst,
                method: m.method,
                const_le: m.const_le,
            });
        }

        let bit = 1u64 << loop_id;
        for idx in top_idx..=back_idx {
            claimed_insts.insert(idx);
            plan.active_loop_mask[idx] |= bit;
        }
        plan.reset_before_label[top_idx] |= bit;
        for ej in entry_jump_idxs {
            plan.reset_after_label[ej] |= bit;
        }
        plan.loops.push(HoistedDvLoop {
            id: loop_id,
            top_idx,
            dv_reg,
            needs_rw,
            method_ics,
        });
    }

    plan
}

/// Emit local C variables for all hoisted `DataView` loops in the function prologue.
pub(crate) fn emit_dv_decls(out: &mut String, plan: &DataViewOptPlan) {
    for lp in &plan.loops {
        let id = lp.id;
        let ptr_ty = if lp.needs_rw {
            "uint8_t *"
        } else {
            "const uint8_t *"
        };
        let _ = writeln!(
            out,
            "    {ptr_ty}_dvh_dp_{id} = NULL; uint32_t _dvh_len_{id} = 0u, _dvh_ok_{id} = 0u, _dvh_ret_{id} = 0u;"
        );
        for m in 0..lp.method_ics.len() {
            let _ = writeln!(out, "    uint64_t _dvh_cal_{id}_{m} = ETAG_UNDEFINED;");
        }
    }
}

/// Emit fallthrough preheader reset strictly BEFORE `L_pc_{top_pc}:`.
pub(crate) fn emit_dv_preheader(out: &mut String, plan: &DataViewOptPlan, inst_idx: usize) {
    let mut m = plan.reset_before_label[inst_idx];
    while m != 0 {
        let id = m.trailing_zeros();
        m &= m - 1;
        let _ = writeln!(out, "    _dvh_ok_{id} = 0u; _dvh_ret_{id} = 4u;");
    }
}

/// Emit entry-jump reset AFTER `L_pc_{pc}:` and before an external branch targeting `top_pc`.
pub(crate) fn emit_dv_entry_reset(out: &mut String, plan: &DataViewOptPlan, inst_idx: usize) {
    let mut m = plan.reset_after_label[inst_idx];
    while m != 0 {
        let id = m.trailing_zeros();
        m &= m - 1;
        let _ = writeln!(out, "    _dvh_ok_{id} = 0u; _dvh_ret_{id} = 4u;");
    }
}

/// Emit the loop-header invariant guard right AFTER `L_pc_{top_pc}:` (runs at most 4 times until
/// all ICs in the loop are warm, then 0 times for all remaining iterations!).
pub(crate) fn emit_dv_header_guard(out: &mut String, plan: &DataViewOptPlan, inst_idx: usize) {
    for lp in &plan.loops {
        if lp.top_idx != inst_idx {
            continue;
        }
        let id = lp.id;
        let dv = lp.dv_reg;
        let ptr_ty = if lp.needs_rw {
            "uint8_t *"
        } else {
            "const uint8_t *"
        };
        let resolve_fn = if lp.needs_rw {
            "ept_resolve_buffer_rw"
        } else {
            "ept_resolve_buffer_ro"
        };
        let _ = writeln!(
            out,
            "    if (__builtin_expect(_dvh_ok_{id} == 0u && _dvh_ret_{id} > 0u, 0)) {{"
        );
        let _ = writeln!(out, "        _dvh_ret_{id}--;");
        let _ = writeln!(
            out,
            "        if (vm->dataview_shape_id != 0u && (r{dv} & PTAG_MASK) == PTAG_OBJECT) {{"
        );
        let _ = writeln!(
            out,
            "            const uint8_t *_dvo = cage + (uint32_t)r{dv}; uint64_t _dhdr; memcpy(&_dhdr, _dvo, 8);"
        );
        let _ = writeln!(
            out,
            "            if (((uint32_t)_dhdr & 0xffu) == CELL_OBJECT && (uint32_t)(_dhdr >> 32) == vm->dataview_shape_id && ((uint32_t)_dhdr >> 16) >= 3u) {{"
        );
        let _ = writeln!(
            out,
            "                uint32_t _sv0, _sv1, _sv2; memcpy(&_sv0, _dvo + 16, 4); memcpy(&_sv1, _dvo + 20, 4); memcpy(&_sv2, _dvo + 24, 4);"
        );
        let _ = writeln!(
            out,
            "                uint64_t _abv = unpack_sv(cage, _sv0), _voffv = unpack_sv(cage, _sv1), _vlenv = unpack_sv(cage, _sv2);"
        );
        let _ = writeln!(
            out,
            "                if ((_abv & PTAG_MASK) == PTAG_OBJECT && _voffv < FIRST_TAG_BITS && _vlenv < FIRST_TAG_BITS) {{"
        );
        let _ = writeln!(
            out,
            "                    const uint8_t *_ab = cage + (uint32_t)_abv; uint64_t _abhdr; memcpy(&_abhdr, _ab, 8);"
        );
        let _ = writeln!(
            out,
            "                    uint32_t _abm = (uint32_t)_abhdr;"
        );
        let _ = writeln!(
            out,
            "                    if ((_abm & 0xffu) == CELL_ARRAY_BUFFER && (_abm & FLAG_AB_RESIZABLE) == 0u) {{"
        );
        let _ = writeln!(
            out,
            "                        uint32_t _abh; memcpy(&_abh, _ab + 16, 4); {ptr_ty}_abdp; uint32_t _abept;"
        );
        let _ = writeln!(
            out,
            "                        double _vod = u64_to_f64(_voffv), _vld = u64_to_f64(_vlenv);"
        );
        let _ = writeln!(
            out,
            "                        if (_vod >= 0.0 && _vod <= 2147483647.0 && _vld >= 0.0 && _vld <= 2147483647.0 && {resolve_fn}(vm, _abh, &_abdp, &_abept)) {{"
        );
        let _ = writeln!(
            out,
            "                            uint32_t _voff = (uint32_t)_vod, _vlen = (uint32_t)_vld, _ablen = (uint32_t)(_abhdr >> 32);"
        );
        let _ = writeln!(
            out,
            "                            if ((uint64_t)_voff + (uint64_t)_vlen <= (uint64_t)_ablen && (uint64_t)_voff + (uint64_t)_vlen <= (uint64_t)_abept) {{"
        );
        let _ = writeln!(out, "                                int _m_ok = 1;");
        for (m, &(ic, bid)) in lp.method_ics.iter().enumerate() {
            let _ = writeln!(
                out,
                "                                if (_m_ok) {{ uint64_t _cv = ETAG_UNDEFINED; if (inline_pic_get_obj(vm, cage, r{dv}, &ics[{ic}u], &_cv) && (_cv & PTAG_MASK) == PTAG_OBJECT) {{ uint64_t _cw; memcpy(&_cw, cage + (uint32_t)_cv, 8); if (((uint32_t)_cw & 0xffu) == CELL_NATIVE_FN && (uint32_t)(_cw >> 32) == {bid}u) {{ _dvh_cal_{id}_{m} = _cv; }} else _m_ok = 0; }} else _m_ok = 0; }}"
            );
        }
        let _ = writeln!(
            out,
            "                                if (_m_ok) {{ _dvh_dp_{id} = _abdp + _voff; _dvh_len_{id} = _vlen; _dvh_ok_{id} = 1u; }}"
        );
        let _ = writeln!(out, "                            }}");
        let _ = writeln!(out, "                        }}");
        let _ = writeln!(out, "                    }}");
        let _ = writeln!(out, "                }}");
        let _ = writeln!(out, "            }}");
        let _ = writeln!(out, "        }}");
        let _ = writeln!(out, "    }}");
    }
}

/// Invalidate any hoisted `DataView` loops active at `inst_idx` inside `check_slow`
/// (only if already hoisted so cold-IC warmup on iteration 0 preserves remaining retries).
pub(crate) fn emit_dv_invalidate(out: &mut String, plan: &DataViewOptPlan, inst_idx: usize) {
    let mut m = plan.active_loop_mask[inst_idx];
    while m != 0 {
        let id = m.trailing_zeros();
        m &= m - 1;
        let _ = write!(out, " if (_dvh_ok_{id}) {{ _dvh_ok_{id} = 0u; _dvh_ret_{id} = 0u; }}");
    }
}

/// Emit the fused inline bounds-checked `memcpy` fast path for a hoisted `DataView` method `Call`.
/// Returns `true` if emitted (caller must emit the normal `emit_call` inside `else { ... }`!).
pub(crate) fn emit_dv_hoisted_call_fast(
    out: &mut String,
    site: HoistedDvCallSite,
    off_is_num: bool,
    val_is_num: bool,
) {
    let id = site.loop_id;
    let base = site.base;
    let dst = site.dst;
    let off_r = base + 2;
    let m = site.method;
    let w = m.width;
    let k = m.k;

    let _ = writeln!(out, "    {{ int _dvh_done = 0;");
    let _ = writeln!(out, "      if (__builtin_expect(_dvh_ok_{id} != 0u, 1)) {{");
    // Validate integer offset in [0 .. 2147483632] (or undefined -> 0).
    let _ = writeln!(out, "          uint32_t _dvo_u = 0u; int _dvo_ok = 0;");
    if off_is_num {
        let _ = writeln!(out, "          {{ double _od = u64_to_f64(r{off_r});");
        let _ = writeln!(out, "            if (__builtin_expect(_od >= 0.0 && _od <= 2147483632.0, 1)) {{");
        let _ = writeln!(out, "                int32_t _oi = (int32_t)_od;");
        let _ = writeln!(out, "                if (__builtin_expect((double)_oi == _od, 1)) {{ _dvo_u = (uint32_t)_oi; _dvo_ok = 1; }}");
        let _ = writeln!(out, "            }} }}");
    } else {
        let _ = writeln!(out, "          if (__builtin_expect(r{off_r} < FIRST_TAG_BITS, 1)) {{");
        let _ = writeln!(out, "              double _od = u64_to_f64(r{off_r});");
        let _ = writeln!(out, "              if (__builtin_expect(_od >= 0.0 && _od <= 2147483632.0, 1)) {{");
        let _ = writeln!(out, "                  int32_t _oi = (int32_t)_od;");
        let _ = writeln!(out, "                  if (__builtin_expect((double)_oi == _od, 1)) {{ _dvo_u = (uint32_t)_oi; _dvo_ok = 1; }}");
        let _ = writeln!(out, "              }}");
        let _ = writeln!(out, "          }} else if (r{off_r} == ETAG_UNDEFINED) {{ _dvo_ok = 1; }}");
    }

    // Endianness check (statically folded to constant when LoadTrue/LoadFalse/omitted!).
    let le_expr = match site.const_le {
        Some(true) => "1",
        Some(false) => "0",
        None => {
            let le_r = if m.is_get { base + 3 } else { base + 4 };
            let _ = writeln!(
                out,
                "          int _dv_le = 0; if (r{le_r} == ETAG_TRUE) _dv_le = 1; else if (r{le_r} != ETAG_FALSE && r{le_r} != ETAG_UNDEFINED) _dvo_ok = 0;"
            );
            "_dv_le"
        }
    };

    if m.is_get {
        let _ = writeln!(
            out,
            "          if (__builtin_expect(_dvo_ok && (uint64_t)_dvo_u + {w}u <= (uint64_t)_dvh_len_{id}, 1)) {{"
        );
        let _ = writeln!(out, "              const uint8_t *_cp = _dvh_dp_{id} + _dvo_u;");
        match k {
            0 => {
                let _ = writeln!(out, "              r{dst} = f64_to_u64((double)(int8_t)_cp[0]);");
            }
            1 => {
                let _ = writeln!(out, "              r{dst} = f64_to_u64((double)_cp[0]);");
            }
            2 | 3 => {
                let _ = writeln!(out, "              uint16_t _raw; memcpy(&_raw, _cp, 2);");
                if le_expr == "0" {
                    let _ = writeln!(out, "              _raw = __builtin_bswap16(_raw);");
                } else if le_expr != "1" {
                    let _ = writeln!(out, "              if (!{le_expr}) _raw = __builtin_bswap16(_raw);");
                }
                let cast = if k == 2 { "(double)(int16_t)_raw" } else { "(double)_raw" };
                let _ = writeln!(out, "              r{dst} = f64_to_u64({cast});");
            }
            4 | 5 => {
                let _ = writeln!(out, "              uint32_t _raw; memcpy(&_raw, _cp, 4);");
                if le_expr == "0" {
                    let _ = writeln!(out, "              _raw = __builtin_bswap32(_raw);");
                } else if le_expr != "1" {
                    let _ = writeln!(out, "              if (!{le_expr}) _raw = __builtin_bswap32(_raw);");
                }
                let cast = if k == 4 { "(double)(int32_t)_raw" } else { "(double)_raw" };
                let _ = writeln!(out, "              r{dst} = f64_to_u64({cast});");
            }
            6 => {
                let _ = writeln!(out, "              uint32_t _raw; memcpy(&_raw, _cp, 4);");
                if le_expr == "0" {
                    let _ = writeln!(out, "              _raw = __builtin_bswap32(_raw);");
                } else if le_expr != "1" {
                    let _ = writeln!(out, "              if (!{le_expr}) _raw = __builtin_bswap32(_raw);");
                }
                let _ = writeln!(out, "              float _fv; memcpy(&_fv, &_raw, 4);");
                let _ = writeln!(out, "              r{dst} = f64_to_u64((double)_fv);");
            }
            _ => {
                let _ = writeln!(out, "              uint64_t _raw; memcpy(&_raw, _cp, 8);");
                if le_expr == "0" {
                    let _ = writeln!(out, "              _raw = __builtin_bswap64(_raw);");
                } else if le_expr != "1" {
                    let _ = writeln!(out, "              if (!{le_expr}) _raw = __builtin_bswap64(_raw);");
                }
                let _ = writeln!(out, "              double _dv; memcpy(&_dv, &_raw, 8);");
                let _ = writeln!(out, "              r{dst} = f64_to_u64(_dv);");
            }
        }
        let _ = writeln!(out, "              _dvh_done = 1;");
        let _ = writeln!(out, "          }}");
    } else {
        let val_r = base + 3;
        if val_is_num {
            let _ = writeln!(
                out,
                "          if (__builtin_expect(_dvo_ok && (uint64_t)_dvo_u + {w}u <= (uint64_t)_dvh_len_{id}, 1)) {{"
            );
        } else {
            let _ = writeln!(
                out,
                "          if (__builtin_expect(_dvo_ok && r{val_r} < FIRST_TAG_BITS && (uint64_t)_dvo_u + {w}u <= (uint64_t)_dvh_len_{id}, 1)) {{"
            );
        }
        let _ = writeln!(
            out,
            "              uint8_t *_cp = _dvh_dp_{id} + _dvo_u; double _svd = u64_to_f64(r{val_r});"
        );
        match k {
            0 | 1 => {
                let _ = writeln!(out, "              _cp[0] = (uint8_t)(uint32_t)js_to_i32(_svd);");
            }
            2 | 3 => {
                let _ = writeln!(out, "              uint16_t _raw = (uint16_t)(uint32_t)js_to_i32(_svd);");
                if le_expr == "0" {
                    let _ = writeln!(out, "              _raw = __builtin_bswap16(_raw);");
                } else if le_expr != "1" {
                    let _ = writeln!(out, "              if (!{le_expr}) _raw = __builtin_bswap16(_raw);");
                }
                let _ = writeln!(out, "              memcpy(_cp, &_raw, 2);");
            }
            4 | 5 => {
                let _ = writeln!(out, "              uint32_t _raw = (uint32_t)js_to_i32(_svd);");
                if le_expr == "0" {
                    let _ = writeln!(out, "              _raw = __builtin_bswap32(_raw);");
                } else if le_expr != "1" {
                    let _ = writeln!(out, "              if (!{le_expr}) _raw = __builtin_bswap32(_raw);");
                }
                let _ = writeln!(out, "              memcpy(_cp, &_raw, 4);");
            }
            6 => {
                let _ = writeln!(out, "              float _fv = f64_to_f32_safe(_svd); uint32_t _raw; memcpy(&_raw, &_fv, 4);");
                if le_expr == "0" {
                    let _ = writeln!(out, "              _raw = __builtin_bswap32(_raw);");
                } else if le_expr != "1" {
                    let _ = writeln!(out, "              if (!{le_expr}) _raw = __builtin_bswap32(_raw);");
                }
                let _ = writeln!(out, "              memcpy(_cp, &_raw, 4);");
            }
            _ => {
                let _ = writeln!(out, "              uint64_t _raw; memcpy(&_raw, &_svd, 8);");
                if le_expr == "0" {
                    let _ = writeln!(out, "              _raw = __builtin_bswap64(_raw);");
                } else if le_expr != "1" {
                    let _ = writeln!(out, "              if (!{le_expr}) _raw = __builtin_bswap64(_raw);");
                }
                let _ = writeln!(out, "              memcpy(_cp, &_raw, 8);");
            }
        }
        let _ = writeln!(out, "              r{dst} = ETAG_UNDEFINED; _dvh_done = 1;");
        let _ = writeln!(out, "          }}");
    }
    let _ = writeln!(out, "      }}");
    let _ = writeln!(out, "      if (__builtin_expect(!_dvh_done, 0)) {{");
    let _ = writeln!(out, "          if (_dvh_ok_{id}) {{ _dvh_ok_{id} = 0u; _dvh_ret_{id} = 0u; }}");
}
