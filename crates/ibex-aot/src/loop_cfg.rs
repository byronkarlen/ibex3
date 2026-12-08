//! Lean bytecode-CFG natural-loop analyzer for `ibex-aot` (`LLP 0018.001`).
//!
//! Recognizes single-header multi-block natural loops (with forward internal `if`/`else`
//! diamonds, early `break`/`return` exits, `GetLength` hoisting, homogeneous TypedArray /
//! PackedDoubles accesses, locked pristine `Math.*` calls, and hoisted pure `!has_alloc`
//! `fast_leaf` calls) plus pure direct-buffer `ABC` + deduplicated `restrict` counted sub-loops.
//!
//! @ref LLP 0018.001#2-settled-design-lean-bytecode-cfg-unboxer-feeding-clang--o3 — bytecode-CFG loop unboxer

use crate::analyze::{DecodedOp, FuncAnalysis, Inst, RegSet, op_use_def};
use crate::math_opt::{MathOp, ascii_string_at, match_math_op};
use ibex_bc::ModuleView;
use std::collections::{BTreeMap, BTreeSet};

/// Maximum decoded instructions in a single specialized multi-block loop.
pub const MAX_CFG_LOOP_INSTS: usize = 96;

/// Maximum internal basic-block labels inside a specialized multi-block loop.
pub const MAX_CFG_LOOP_LABELS: usize = 16;

/// Direct-buffer single-block counted loop eligible for preheader `ABC` + deduplicated `restrict`
/// chunked auto-vectorization (strictly ZERO calls and ZERO `cage` accesses inside the helper!).
#[derive(Clone, Debug)]
pub struct AbcRestrictPlan {
    /// `true` if top-tested (`JLess`/`JLessN` + `Jmp(exit)` at header + `Jmp(loop_top)` backedge -> `N` fuel for `N` iters);
    /// `false` if bottom-tested (`IncAndJLessN` -> `N - 1` fuel for `N` iters).
    pub top_tested: bool,
    pub iv_reg: u8,
    /// `Some(arr)` if limit comes from `GetLength(lim_reg, arr)`, else `None` (invariant `lim_reg`).
    pub lim_from_arr_len: Option<u8>,
    pub lim_reg: u8,
    pub exit_pc: usize,
    /// Exclusive slice `[body_start_idx..body_end_idx]` of pure arithmetic + `GetByVal`/`PutByVal` ops.
    pub body_start_idx: usize,
    pub body_end_idx: usize,
    /// Scalar `double` accumulators modified across iterations (e.g. `s += a[i]`).
    pub written_scalars: Vec<u8>,
    /// Array registers written via `PutByVal`.
    pub written_arrs: Vec<u8>,
}

/// Hoisted `GetGlobalById` inside a specialized loop (either `"Math"` or a pure `fast_leaf` callee).
#[derive(Clone, Debug)]
pub struct LoopHoistedGlobal {
    pub slot: usize,
    pub atom: u16,
    pub ic: u8,
    pub is_math: bool,
}

/// Hoisted `GetUpval` inside a specialized loop (closure upvalues are write-once).
#[derive(Clone, Debug)]
pub struct LoopHoistedUpval {
    pub slot: usize,
    pub upval_idx: u8,
}

/// Hoisted `LoadCell` inside a specialized loop (zero `StoreCell`s in loop body).
#[derive(Clone, Debug)]
pub struct LoopHoistedCell {
    pub slot: usize,
    pub upval_slot: Option<usize>,
    pub cell_reg: u8,
    pub used_as_callee: bool,
}

/// Hoisted `CallProp0` method call inside a specialized loop (`LLP 0019.000` §2.3).
#[derive(Clone, Debug)]
pub struct LoopMethodCall {
    pub slot: usize,
    pub inst_idx: usize,
    pub dst: u8,
    pub obj_reg: u8,
    pub obj_cell_slot: Option<usize>,
    pub atom: u16,
    pub ic: u8,
}

/// Pure non-allocating `fast_leaf` call site inside a specialized loop.
#[derive(Clone, Debug)]
pub struct LoopLeafCall {
    pub inst_idx: usize,
    pub dst: u8,
    pub callee_reg: u8,
    /// `Some(slot)` if callee came from a hoisted `GetGlobalById` inside the loop; `None` if invariant reg.
    pub global_slot: Option<usize>,
    /// `Some(slot)` if callee came from a hoisted `LoadCell` inside the loop.
    pub cell_slot: Option<usize>,
    /// If `Call { base, .. }` had `LoadUndef(base + 1)` as `this`, records `Some(base + 1)`.
    pub undef_this_reg: Option<u8>,
    pub args: Vec<u8>,
}

/// Paired `Math.*` call inside a specialized loop.
#[derive(Clone, Debug)]
pub struct LoopMathCall {
    pub op: MathOp,
    pub dst: u8,
    pub fn_reg: u8,
    pub obj_reg: u8,
    pub atom: u16,
    pub ic: u8,
    pub a0: u8,
    pub a1: Option<u8>,
}

/// Multi-block natural loop ready for unboxed C11 code emission (`loop_emit_cfg.rs`).
#[derive(Clone, Debug)]
pub struct CfgUnboxedLoop {
    pub loop_top: usize,
    pub top_idx: usize,
    pub back_idx: usize,
    pub after_pc: usize,
    /// `(arr_reg, is_written, uses_len)` for each loop-invariant TypedArray / PackedDoubles reg.
    pub arr_regs: Vec<(u8, bool, bool)>,
    /// `(arr_reg, uses_len)` for each loop-invariant read-only `PackedValues` object array (`0019.000`).
    pub packed_val_arrs: Vec<(u8, bool)>,
    /// Object registers loaded from `packed_val_arrs` (`_obj_{r}`, `_ohdr_{r}`).
    pub obj_regs: Vec<u8>,
    /// `GetByVal` instructions producing `obj_regs` (`inst_idx -> (dst_obj, pv_arr, key)`).
    pub obj_get_by_val: BTreeMap<usize, (u8, u8, u8)>,
    /// Shape-fused numeric `GetById` instructions on `obj_regs` (`inst_idx -> (dst_num, obj, atom, ic)`).
    pub obj_get_by_id: BTreeMap<usize, (u8, u8, u16, u8)>,
    /// Deduplicated IC indices referenced by `obj_get_by_id`.
    pub obj_pic_ics: Vec<u8>,
    /// Hoisted `GetUpval` entries.
    pub hoisted_upvals: Vec<LoopHoistedUpval>,
    pub upval_insts: BTreeMap<usize, (usize, u8)>,
    /// Hoisted `LoadCell` entries.
    pub hoisted_cells: Vec<LoopHoistedCell>,
    pub cell_insts: BTreeMap<usize, (usize, u8)>,
    /// Hoisted `CallProp0` method calls (`inst_idx -> LoopMethodCall`).
    pub method_calls: BTreeMap<usize, LoopMethodCall>,
    /// Hoisted `GetGlobalById` entries (`Math` or pure `fast_leaf` global).
    pub hoisted_globals: Vec<LoopHoistedGlobal>,
    /// Map `inst_idx` of `GetGlobalById` -> `(slot, dst_reg)`.
    pub global_insts: BTreeMap<usize, (usize, u8)>,
    /// Loop-invariant registers holding `Math` directly (from outside loop).
    pub invariant_math_regs: Vec<u8>,
    /// Loop-invariant callee registers (from outside loop) called as pure `fast_leaf`s.
    pub invariant_callee_regs: Vec<u8>,
    /// Loop-invariant boxed registers passed verbatim to `fast_leaf` (not in `arr_regs`/`num_regs`).
    pub passthrough_regs: Vec<u8>,
    /// Registers written solely by `LoadUndef` to feed `this` of a `Call`.
    pub undef_this_insts: BTreeMap<usize, u8>,
    /// Registers written solely by `Mov(base, inv_callee)` to feed a `Call`.
    pub callee_mov_insts: BTreeMap<usize, (u8, u8)>,
    /// `Math.*` `GetById` instructions elided inside the loop (`inst_idx -> (fn_reg, obj_reg, atom, ic)`).
    pub math_get_insts: BTreeMap<usize, (u8, u8, u16, u8)>,
    /// `Math.*` `Call` instructions (`call_idx -> LoopMathCall`).
    pub math_calls: BTreeMap<usize, LoopMathCall>,
    /// Hoisted pure non-allocating `fast_leaf` call sites (`call_idx -> LoopLeafCall`).
    pub leaf_calls: BTreeMap<usize, LoopLeafCall>,
    /// All unboxed numeric (`double`) registers touched inside the loop.
    pub num_regs: Vec<u8>,
    /// Subset of `num_regs` that are live entering `loop_top` (verified `< FIRST_TAG_BITS` in preheader).
    pub preheader_num_regs: Vec<u8>,
    /// Unboxed boolean (`uint32_t`) registers produced by comparisons inside the loop.
    pub bool_regs: Vec<u8>,
    /// Instruction indices (`JTrue`/`JFalse`/`Not`) whose source operand is currently a `bool` (`_b{r}`).
    pub cond_is_bool: BTreeSet<usize>,
    /// Internal jump targets strictly inside `(loop_top..=pc_back]`.
    pub internal_labels: BTreeSet<usize>,
    /// Optional pure direct-buffer `ABC` + `restrict` vectorized plan.
    pub abc_restrict: Option<AbcRestrictPlan>,
}

fn jump_target(op: &DecodedOp) -> Option<usize> {
    match *op {
        DecodedOp::Jmp { target }
        | DecodedOp::Jmp32 { target }
        | DecodedOp::JTrue { target, .. }
        | DecodedOp::JFalse { target, .. }
        | DecodedOp::JLess { target, .. }
        | DecodedOp::JLessN { target, .. }
        | DecodedOp::JLeN { target, .. }
        | DecodedOp::IncAndJLessN { target, .. }
        | DecodedOp::JStrictEq { target, .. }
        | DecodedOp::JStrictNeq { target, .. } => Some(target),
        _ => None,
    }
}

/// Analyze a natural loop `[top_idx..=back_idx]` (`insts[back_idx]` jumps back to `loop_top`).
/// Returns `Ok(loop)` if specialized, or `Err(reason)` with an actionable blocker string for `--aot-explain`.
pub fn analyze_cfg_unboxed_loop(
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
    top_idx: usize,
    back_idx: usize,
    pure_fast_leaves: &[u32],
) -> Result<CfgUnboxedLoop, String> {
    let has_pure_fast_leaves = !pure_fast_leaves.is_empty() && pure_fast_leaves.len() <= 16;
    let insts = &fa.insts;
    let loop_top = insts[top_idx].pc;
    let pc_back = insts[back_idx].pc;
    let after_pc = pc_back + insts[back_idx].len;
    let body_len = back_idx - top_idx + 1;
    if body_len > MAX_CFG_LOOP_INSTS {
        return Err("exceeds_max_loop_insts".into());
    }

    // 1. Verify no exception handler lands inside `(loop_top..=pc_back]` and no nested inner
    //    backedges exist. External jumps into `(loop_top..=pc_back]` (such as loop-rotated
    //    `while (cond)` pre-checks `Jmp(L_cond)` entering generic `L_pc_{cond}` -> `L_pc_{loop_top}`)
    //    are 100% sound because specialized labels `L_cl_{loop_top}_*` are strictly private!
    for (idx, inst) in insts.iter().enumerate() {
        let in_loop = idx >= top_idx && idx <= back_idx;
        if let Some(t) = jump_target(&inst.op)
            && in_loop
            && t <= inst.pc
            && t != loop_top
        {
            return Err("nested_inner_loop".into());
        }
    }
    for h in &fa.handlers {
        let hpc = h.handler_pc as usize;
        if hpc > loop_top && hpc <= pc_back {
            return Err("exception_handler_in_loop".into());
        }
    }

    let mut internal_labels = BTreeSet::new();
    for inst in &insts[(top_idx + 1)..=back_idx] {
        if fa.label_pcs.contains(&inst.pc) {
            internal_labels.insert(inst.pc);
        }
    }
    if internal_labels.len() > MAX_CFG_LOOP_LABELS {
        return Err("exceeds_max_loop_labels".into());
    }

    // Collect all registers written anywhere inside the loop body & coarse effect summary.
    let mut written_any = RegSet::EMPTY;
    let mut has_put_global = false;
    let mut has_store_cell = false;
    let mut has_prop_write = false;
    let mut written_arr_set = RegSet::EMPTY;
    for inst in &insts[top_idx..=back_idx] {
        match inst.op {
            DecodedOp::PutGlobalById { .. } => {
                has_put_global = true;
                has_prop_write = true;
            }
            DecodedOp::StoreCell { .. } => {
                has_store_cell = true;
                has_prop_write = true;
            }
            DecodedOp::PutByVal { obj, .. } => {
                written_arr_set.insert(obj);
                has_prop_write = true;
            }
            DecodedOp::PutById { .. }
            | DecodedOp::DefineOwnById { .. }
            | DecodedOp::DeleteById { .. }
            | DecodedOp::DeleteByVal { .. }
            | DecodedOp::ArrayPush { .. } => {
                has_prop_write = true;
            }
            _ => {}
        }
        let (_, defs) = op_use_def(inst.op, fa.meta.num_regs);
        written_any.union_with(defs);
    }

    // 1b. Pre-identify read-only `PackedValues` object-array element registers (`LLP 0019.000` §2.1):
    //     a register `o` written inside the loop solely by `GetByVal(o, inv_ro_arr, _)` and
    //     read inside the loop solely as `GetById.obj`!
    let mut candidate_obj_regs = BTreeSet::new();
    for inst in &insts[top_idx..=back_idx] {
        if let DecodedOp::GetById { obj, .. } = inst.op
            && written_any.contains(obj)
        {
            candidate_obj_regs.insert(obj);
        }
    }
    let mut obj_regs_set = BTreeSet::new();
    let mut pv_arr_set = BTreeSet::new();
    for &oreg in &candidate_obj_regs {
        if fa.live_in[top_idx].contains(oreg) {
            continue;
        }
        let mut ok = true;
        let mut src_arrs = BTreeSet::new();
        for inst in &insts[top_idx..=back_idx] {
            let (uses, defs) = op_use_def(inst.op, fa.meta.num_regs);
            if defs.contains(oreg) {
                if let DecodedOp::GetByVal { dst, obj: arr, .. } = inst.op
                    && dst == oreg
                    && !written_any.contains(arr)
                    && !written_arr_set.contains(arr)
                {
                    src_arrs.insert(arr);
                } else {
                    ok = false;
                    break;
                }
            }
            if uses.contains(oreg)
                && !matches!(inst.op, DecodedOp::GetById { obj, .. } if obj == oreg)
            {
                ok = false;
                break;
            }
        }
        if ok && !src_arrs.is_empty() {
            obj_regs_set.insert(oreg);
            pv_arr_set.extend(src_arrs);
        }
    }
    let mut obj_get_by_val: BTreeMap<usize, (u8, u8, u8)> = BTreeMap::new();
    let mut obj_get_by_id: BTreeMap<usize, (u8, u8, u16, u8)> = BTreeMap::new();
    let mut obj_pic_ics_set: BTreeSet<u8> = BTreeSet::new();
    let mut pv_uses_len: BTreeMap<u8, bool> = pv_arr_set.iter().map(|&a| (a, false)).collect();

    // 2. Identify `GetGlobalById`, `GetUpval`, `LoadCell`, `Math.*` `GetById`+`Call`,
    //    `PackedValues` `GetByVal`+`GetById`, `CallProp0`, and pure `fast_leaf` calls.
    let mut hoisted_upvals: Vec<LoopHoistedUpval> = Vec::new();
    let mut upval_by_idx: BTreeMap<u8, usize> = BTreeMap::new();
    let mut upval_insts: BTreeMap<usize, (usize, u8)> = BTreeMap::new();
    let mut hoisted_cells: Vec<LoopHoistedCell> = Vec::new();
    let mut cell_by_key: BTreeMap<(Option<usize>, u8), usize> = BTreeMap::new();
    let mut cell_insts: BTreeMap<usize, (usize, u8)> = BTreeMap::new();
    let mut method_calls: BTreeMap<usize, LoopMethodCall> = BTreeMap::new();
    let mut hoisted_globals: Vec<LoopHoistedGlobal> = Vec::new();
    let mut global_by_key: BTreeMap<(u16, u8), usize> = BTreeMap::new();
    let mut global_insts: BTreeMap<usize, (usize, u8)> = BTreeMap::new();
    let mut math_get_insts: BTreeMap<usize, (u8, u8, u16, u8)> = BTreeMap::new();
    let mut math_calls: BTreeMap<usize, LoopMathCall> = BTreeMap::new();
    let mut leaf_calls: BTreeMap<usize, LoopLeafCall> = BTreeMap::new();
    let mut undef_this_insts: BTreeMap<usize, u8> = BTreeMap::new();
    let mut callee_mov_insts: BTreeMap<usize, (u8, u8)> = BTreeMap::new();
    let mut invariant_math_regs_set: BTreeSet<u8> = BTreeSet::new();
    let mut invariant_callee_regs_set: BTreeSet<u8> = BTreeSet::new();

    // Track register -> hoisted global/upval/cell slot in current straight-line block.
    let mut cur_global_reg: BTreeMap<u8, (usize, bool)> = BTreeMap::new();
    let mut cur_upval_reg: BTreeMap<u8, usize> = BTreeMap::new();
    let mut cur_cell_reg: BTreeMap<u8, usize> = BTreeMap::new();
    let mut cur_undef_reg: BTreeMap<u8, usize> = BTreeMap::new();
    let mut cur_callee_mov: BTreeMap<u8, (u8, usize)> = BTreeMap::new();
    let mut pending_math_get: BTreeMap<u8, (usize, u8, u16, u8, &str)> = BTreeMap::new();

    let mut special_regs = RegSet::EMPTY; // Math obj/fn temps, global callee regs, undef-this regs
    let mut arr_info: BTreeMap<u8, (bool, bool)> = BTreeMap::new(); // reg -> (is_written, uses_len)

    for (idx, inst) in insts.iter().enumerate().take(back_idx + 1).skip(top_idx) {
        if idx > top_idx && fa.label_pcs.contains(&inst.pc) {
            cur_global_reg.clear();
            cur_upval_reg.clear();
            cur_cell_reg.clear();
            cur_undef_reg.clear();
            cur_callee_mov.clear();
            pending_math_get.clear();
        }
        match inst.op {
            DecodedOp::GetUpval { dst, idx: uv } if !has_store_cell => {
                let slot = *upval_by_idx.entry(uv).or_insert_with(|| {
                    let s = hoisted_upvals.len();
                    hoisted_upvals.push(LoopHoistedUpval {
                        slot: s,
                        upval_idx: uv,
                    });
                    s
                });
                upval_insts.insert(idx, (slot, dst));
                cur_upval_reg.insert(dst, slot);
                special_regs.insert(dst);
                continue;
            }
            DecodedOp::LoadCell { dst, cell } if !has_store_cell => {
                let key = if let Some(&us) = cur_upval_reg.get(&cell) {
                    Some((Some(us), 0u8))
                } else if !written_any.contains(cell) {
                    Some((None, cell))
                } else {
                    None
                };
                if let Some((us, cr)) = key {
                    let slot = *cell_by_key.entry((us, cr)).or_insert_with(|| {
                        let s = hoisted_cells.len();
                        hoisted_cells.push(LoopHoistedCell {
                            slot: s,
                            upval_slot: us,
                            cell_reg: cr,
                            used_as_callee: false,
                        });
                        s
                    });
                    cell_insts.insert(idx, (slot, dst));
                    cur_cell_reg.insert(dst, slot);
                    special_regs.insert(dst);
                    continue;
                }
            }
            DecodedOp::GetGlobalById { dst, atom, ic } => {
                if has_put_global {
                    return Err("global_mutated_in_loop".into());
                }
                let is_math = ascii_string_at(view, atom) == Some("Math");
                // Do not speculatively hoist a global whose name matches a known non-leaf function
                // in this module (avoids repeatedly failing the preheader on every outer-loop iter,
                // e.g. `benchMain` calling `setHeight`/`findOffset`/`prefixOffset`!).
                if !is_math && is_known_non_leaf_module_fn(view, atom, pure_fast_leaves) {
                    return Err("callee_not_fast_leaf".into());
                }
                let slot = *global_by_key.entry((atom, ic)).or_insert_with(|| {
                    let s = hoisted_globals.len();
                    hoisted_globals.push(LoopHoistedGlobal {
                        slot: s,
                        atom,
                        ic,
                        is_math,
                    });
                    s
                });
                global_insts.insert(idx, (slot, dst));
                cur_global_reg.insert(dst, (slot, is_math));
                special_regs.insert(dst);
                continue;
            }
            DecodedOp::GetById {
                dst,
                obj,
                atom,
                ic,
            } => {
                if obj_regs_set.contains(&obj) {
                    obj_get_by_id.insert(idx, (dst, obj, atom, ic));
                    obj_pic_ics_set.insert(ic);
                    continue;
                }
                let Some(name) = ascii_string_at(view, atom) else {
                    return Err("unsupported_op(GetById)".into());
                };
                if match_math_op(name, 1).is_none() && match_math_op(name, 2).is_none() {
                    return Err(format!("unsupported_op(GetById:{name})"));
                }
                let obj_is_math = cur_global_reg.get(&obj).is_some_and(|&(_, m)| m)
                    || (!written_any.contains(obj) && {
                        invariant_math_regs_set.insert(obj);
                        true
                    });
                if !obj_is_math {
                    return Err("non_math_get_by_id".into());
                }
                pending_math_get.insert(dst, (idx, obj, atom, ic, name));
                math_get_insts.insert(idx, (dst, obj, atom, ic));
                special_regs.insert(dst);
                continue;
            }
            DecodedOp::CallProp0 { dst, obj, atom, ic } => {
                if !has_pure_fast_leaves || has_prop_write {
                    return Err("unsupported_op(CallProp0)".into());
                }
                let obj_cell_slot = if let Some(&cs) = cur_cell_reg.get(&obj) {
                    Some(cs)
                } else if !written_any.contains(obj) {
                    None
                } else {
                    return Err("non_invariant_method_receiver".into());
                };
                let slot = method_calls.len();
                method_calls.insert(
                    idx,
                    LoopMethodCall {
                        slot,
                        inst_idx: idx,
                        dst,
                        obj_reg: obj,
                        obj_cell_slot,
                        atom,
                        ic,
                    },
                );
                continue;
            }
            DecodedOp::LoadUndef(dst) => {
                // Only valid if consumed as `this` (`base + 1`) of a following `Call`.
                cur_undef_reg.insert(dst, idx);
                continue;
            }
            DecodedOp::Call { dst, base, argc } => {
                if let Some((_gidx, obj_r, atom, ic, name)) = pending_math_get.remove(&base) {
                    let Some(mop) = match_math_op(name, argc) else {
                        return Err(format!("unsupported_math_arity({name}/{argc})"));
                    };
                    let a0 = base + 2;
                    let a1 = if argc == 2 { Some(base + 3) } else { None };
                    math_calls.insert(
                        idx,
                        LoopMathCall {
                            op: mop,
                            dst,
                            fn_reg: base,
                            obj_reg: obj_r,
                            atom,
                            ic,
                            a0,
                            a1,
                        },
                    );
                    continue;
                }
                if !has_pure_fast_leaves || argc > 4 {
                    return Err("contains_unknown_call".into());
                }
                let this_r = base + 1;
                let Some(undef_idx) = cur_undef_reg.remove(&this_r) else {
                    return Err("non_undef_this_call".into());
                };
                undef_this_insts.insert(undef_idx, this_r);
                special_regs.insert(this_r);

                let (callee_reg, global_slot, cell_slot) =
                    if let Some(&(slot, is_math)) = cur_global_reg.get(&base) {
                        if is_math {
                            return Err("call_on_math_obj".into());
                        }
                        (base, Some(slot), None)
                    } else if let Some(&cs) = cur_cell_reg.get(&base) {
                        hoisted_cells[cs].used_as_callee = true;
                        (base, None, Some(cs))
                    } else if let Some((orig, mov_idx)) = cur_callee_mov.remove(&base) {
                        callee_mov_insts.insert(mov_idx, (base, orig));
                        invariant_callee_regs_set.insert(orig);
                        special_regs.insert(base);
                        (orig, None, None)
                    } else if !written_any.contains(base) {
                        invariant_callee_regs_set.insert(base);
                        (base, None, None)
                    } else {
                        return Err("non_invariant_callee".into());
                    };
                let mut args: Vec<u8> = Vec::with_capacity(argc as usize);
                for k in 0..argc {
                    let ar = base + 2 + k;
                    if let Some((orig, mov_idx)) = cur_callee_mov.remove(&ar)
                        && !fa.live_after[idx].contains(ar)
                    {
                        callee_mov_insts.insert(mov_idx, (ar, orig));
                        special_regs.insert(ar);
                        args.push(orig);
                    } else {
                        args.push(ar);
                    }
                }
                leaf_calls.insert(
                    idx,
                    LoopLeafCall {
                        inst_idx: idx,
                        dst,
                        callee_reg,
                        global_slot,
                        cell_slot,
                        undef_this_reg: Some(this_r),
                        args,
                    },
                );
                continue;
            }
            DecodedOp::Call0 { dst, callee }
            | DecodedOp::Call1 { dst, callee, .. }
            | DecodedOp::Call2 { dst, callee, .. }
            | DecodedOp::Call3 { dst, callee, .. } => {
                if !has_pure_fast_leaves {
                    return Err("contains_unknown_call".into());
                }
                let (callee_reg, global_slot, cell_slot) =
                    if let Some(&(slot, is_math)) = cur_global_reg.get(&callee) {
                        if is_math {
                            return Err("call_on_math_obj".into());
                        }
                        (callee, Some(slot), None)
                    } else if let Some(&cs) = cur_cell_reg.get(&callee) {
                        hoisted_cells[cs].used_as_callee = true;
                        (callee, None, Some(cs))
                    } else if !written_any.contains(callee) {
                        invariant_callee_regs_set.insert(callee);
                        (callee, None, None)
                    } else {
                        return Err("non_invariant_callee".into());
                    };
                let args = match inst.op {
                    DecodedOp::Call0 { .. } => vec![],
                    DecodedOp::Call1 { a0, .. } => vec![a0],
                    DecodedOp::Call2 { a0, a1, .. } => vec![a0, a1],
                    DecodedOp::Call3 { a0, a1, a2, .. } => vec![a0, a1, a2],
                    _ => unreachable!(),
                };
                leaf_calls.insert(
                    idx,
                    LoopLeafCall {
                        inst_idx: idx,
                        dst,
                        callee_reg,
                        global_slot,
                        cell_slot,
                        undef_this_reg: None,
                        args,
                    },
                );
                continue;
            }
            DecodedOp::Mov { dst, src } => {
                if !written_any.contains(src) {
                    cur_callee_mov.insert(dst, (src, idx));
                }
            }
            DecodedOp::GetByVal { dst, obj, key } => {
                if obj_regs_set.contains(&dst) && pv_arr_set.contains(&obj) {
                    obj_get_by_val.insert(idx, (dst, obj, key));
                    continue;
                }
                if written_any.contains(obj) {
                    return Err("non_invariant_array".into());
                }
                arr_info.entry(obj).or_insert((false, false));
            }
            DecodedOp::PutByVal { obj, .. } => {
                if written_any.contains(obj) {
                    return Err("non_invariant_array".into());
                }
                let e = arr_info.entry(obj).or_insert((false, false));
                e.0 = true;
            }
            DecodedOp::GetLength { obj, .. } => {
                if let Some(ul) = pv_uses_len.get_mut(&obj) {
                    *ul = true;
                    continue;
                }
                if written_any.contains(obj) {
                    return Err("non_invariant_array_length".into());
                }
                let e = arr_info.entry(obj).or_insert((false, false));
                e.1 = true;
            }
            _ => {}
        }
        // Invalidate straight-line trackers on use/def or jump.
        let (uses, defs) = op_use_def(inst.op, fa.meta.num_regs);
        for r in uses.iter() {
            // If an arg-mov temp is read by a non-Call op before the Call, do not elide its Mov.
            cur_callee_mov.remove(&r);
        }
        for r in defs.iter() {
            if !matches!(inst.op, DecodedOp::Mov { .. }) {
                cur_callee_mov.remove(&r);
            }
            cur_global_reg.remove(&r);
            cur_upval_reg.remove(&r);
            cur_cell_reg.remove(&r);
            cur_undef_reg.remove(&r);
            pending_math_get.remove(&r);
        }
        if jump_target(&inst.op).is_some() {
            cur_global_reg.clear();
            cur_upval_reg.clear();
            cur_cell_reg.clear();
            cur_undef_reg.clear();
            cur_callee_mov.clear();
            pending_math_get.clear();
        }
    }

    // Any unmatched `GetById` (Math) or `LoadUndef` is rejected.
    if math_get_insts.len() != math_calls.len() {
        return Err("unpaired_math_get".into());
    }
    if arr_info.len() > 4 {
        return Err("too_many_arrays".into());
    }

    // 3. Classify every remaining op and partition registers into `Arr` / `Num` / `Bool` / `PassThrough`.
    //    Temp registers may be reused between elided `Math`/call-setup ops, bools, and numbers across
    //    different instructions within the loop (`_d{r}` and `_b{r}` are distinct C variables!).
    let mut num_regs_set: BTreeSet<u8> = BTreeSet::new();
    let mut bool_regs_set: BTreeSet<u8> = BTreeSet::new();
    let mut cond_is_bool: BTreeSet<usize> = BTreeSet::new();
    let mut cur_bool_regs = RegSet::EMPTY;
    let mut passthrough_set: BTreeSet<u8> = BTreeSet::new();
    let mut non_arr_used = RegSet::EMPTY;

    let is_arr = |r: u8, arr_info: &BTreeMap<u8, (bool, bool)>| arr_info.contains_key(&r);

    // First pass: check all opcodes are supported & track per-instruction bool vs num operand types.
    for (idx, inst) in insts.iter().enumerate().take(back_idx + 1).skip(top_idx) {
        if idx > top_idx && fa.label_pcs.contains(&inst.pc) {
            cur_bool_regs = RegSet::EMPTY;
        }
        if global_insts.contains_key(&idx)
            || upval_insts.contains_key(&idx)
            || cell_insts.contains_key(&idx)
            || math_get_insts.contains_key(&idx)
            || undef_this_insts.contains_key(&idx)
            || callee_mov_insts.contains_key(&idx)
        {
            continue;
        }
        if let Some(&(_dst, _arr, key)) = obj_get_by_val.get(&idx) {
            num_regs_set.insert(key);
            non_arr_used.insert(key);
            continue;
        }
        if let Some(&(dst, _obj, _atom, _ic)) = obj_get_by_id.get(&idx) {
            num_regs_set.insert(dst);
            cur_bool_regs.remove(dst);
            continue;
        }
        if let Some(mc) = method_calls.get(&idx) {
            num_regs_set.insert(mc.dst);
            cur_bool_regs.remove(mc.dst);
            continue;
        }
        let op = inst.op;
        if let Some(mc) = math_calls.get(&idx) {
            num_regs_set.insert(mc.dst);
            cur_bool_regs.remove(mc.dst);
            num_regs_set.insert(mc.a0);
            non_arr_used.insert(mc.a0);
            if let Some(a1) = mc.a1 {
                num_regs_set.insert(a1);
                non_arr_used.insert(a1);
            }
            continue;
        }
        if let Some(lc) = leaf_calls.get(&idx) {
            num_regs_set.insert(lc.dst);
            cur_bool_regs.remove(lc.dst);
            for &ar in &lc.args {
                if is_arr(ar, &arr_info) {
                    continue;
                }
                if written_any.contains(ar) || num_regs_set.contains(&ar) {
                    num_regs_set.insert(ar);
                    non_arr_used.insert(ar);
                } else {
                    passthrough_set.insert(ar);
                }
            }
            continue;
        }
        match op {
            DecodedOp::LoadZero(dst)
            | DecodedOp::LoadI8 { dst, .. }
            | DecodedOp::LoadI32 { dst, .. }
            | DecodedOp::LoadConstF64 { dst, .. } => {
                num_regs_set.insert(dst);
                cur_bool_regs.remove(dst);
            }
            DecodedOp::Mov { dst, src } => {
                num_regs_set.insert(dst);
                num_regs_set.insert(src);
                cur_bool_regs.remove(dst);
                non_arr_used.insert(src);
            }
            DecodedOp::Add { dst, a, b }
            | DecodedOp::AddN { dst, a, b }
            | DecodedOp::Sub { dst, a, b }
            | DecodedOp::SubN { dst, a, b }
            | DecodedOp::Mul { dst, a, b }
            | DecodedOp::MulN { dst, a, b }
            | DecodedOp::Div { dst, a, b }
            | DecodedOp::DivN { dst, a, b }
            | DecodedOp::Mod { dst, a, b }
            | DecodedOp::BitAnd { dst, a, b }
            | DecodedOp::BitOr { dst, a, b }
            | DecodedOp::BitXor { dst, a, b }
            | DecodedOp::Shl { dst, a, b }
            | DecodedOp::Shr { dst, a, b }
            | DecodedOp::UShr { dst, a, b } => {
                num_regs_set.insert(dst);
                cur_bool_regs.remove(dst);
                num_regs_set.insert(a);
                num_regs_set.insert(b);
                non_arr_used.insert(a);
                non_arr_used.insert(b);
            }
            DecodedOp::Neg { dst, src }
            | DecodedOp::BitNot { dst, src }
            | DecodedOp::AddI8N { dst, src, .. }
            | DecodedOp::BitAndI8N { dst, src, .. } => {
                num_regs_set.insert(dst);
                cur_bool_regs.remove(dst);
                num_regs_set.insert(src);
                non_arr_used.insert(src);
            }
            DecodedOp::Lt { dst, a, b }
            | DecodedOp::Le { dst, a, b }
            | DecodedOp::Gt { dst, a, b }
            | DecodedOp::Ge { dst, a, b }
            | DecodedOp::StrictEq { dst, a, b }
            | DecodedOp::StrictNeq { dst, a, b } => {
                bool_regs_set.insert(dst);
                cur_bool_regs.insert(dst);
                num_regs_set.insert(a);
                num_regs_set.insert(b);
                non_arr_used.insert(a);
                non_arr_used.insert(b);
            }
            DecodedOp::Not { dst, src } => {
                bool_regs_set.insert(dst);
                if cur_bool_regs.contains(src) {
                    cond_is_bool.insert(idx);
                } else {
                    num_regs_set.insert(src);
                    non_arr_used.insert(src);
                }
                cur_bool_regs.insert(dst);
            }
            DecodedOp::GetByVal { dst, key, .. } => {
                num_regs_set.insert(dst);
                cur_bool_regs.remove(dst);
                num_regs_set.insert(key);
                non_arr_used.insert(key);
            }
            DecodedOp::PutByVal { key, val, .. } => {
                num_regs_set.insert(key);
                num_regs_set.insert(val);
                non_arr_used.insert(key);
                non_arr_used.insert(val);
            }
            DecodedOp::GetLength { dst, .. } => {
                num_regs_set.insert(dst);
                cur_bool_regs.remove(dst);
            }
            DecodedOp::Jmp { .. } | DecodedOp::Jmp32 { .. } => {}
            DecodedOp::JTrue { cond, .. } | DecodedOp::JFalse { cond, .. } => {
                if cur_bool_regs.contains(cond) {
                    cond_is_bool.insert(idx);
                } else {
                    num_regs_set.insert(cond);
                    non_arr_used.insert(cond);
                }
            }
            DecodedOp::JLess { a, b, .. }
            | DecodedOp::JLessN { a, b, .. }
            | DecodedOp::JLeN { a, b, .. }
            | DecodedOp::IncAndJLessN { ra: a, rb: b, .. }
            | DecodedOp::JStrictEq { a, b, .. }
            | DecodedOp::JStrictNeq { a, b, .. } => {
                num_regs_set.insert(a);
                num_regs_set.insert(b);
                non_arr_used.insert(a);
                non_arr_used.insert(b);
            }
            DecodedOp::Ret(r) => {
                num_regs_set.insert(r);
                non_arr_used.insert(r);
            }
            DecodedOp::RetUndef => {}
            _ => return Err(format!("unsupported_op({:?})", std::mem::discriminant(&op))),
        }
    }

    // Disjointness checks: invariant arrays / packed-val arrays / obj_regs / invariant Math / callees / method receivers cannot be numeric.
    for &r in &num_regs_set {
        passthrough_set.remove(&r);
        if arr_info.contains_key(&r)
            || pv_arr_set.contains(&r)
            || obj_regs_set.contains(&r)
            || invariant_math_regs_set.contains(&r)
            || invariant_callee_regs_set.contains(&r)
            || method_calls.values().any(|m| m.obj_cell_slot.is_none() && m.obj_reg == r)
        {
            return Err("mixed_arr_or_invariant_reg".into());
        }
    }
    for &r in arr_info.keys() {
        if non_arr_used.contains(r) || pv_arr_set.contains(&r) {
            return Err("array_used_as_scalar".into());
        }
        passthrough_set.remove(&r);
    }
    for &r in &pv_arr_set {
        if non_arr_used.contains(r) {
            return Err("array_used_as_scalar".into());
        }
        passthrough_set.remove(&r);
    }
    // Check hoisted cells/upvals were actually consumed by a call or method receiver.
    let mut used_cells = BTreeSet::new();
    for lc in leaf_calls.values() {
        if let Some(cs) = lc.cell_slot {
            used_cells.insert(cs);
        }
    }
    for mc in method_calls.values() {
        if let Some(cs) = mc.obj_cell_slot {
            used_cells.insert(cs);
        }
    }
    if used_cells.len() != hoisted_cells.len() {
        return Err("unsupported_cell_use".into());
    }
    let mut used_upvals = BTreeSet::new();
    for hc in &hoisted_cells {
        if let Some(us) = hc.upval_slot {
            used_upvals.insert(us);
        }
    }
    if used_upvals.len() != hoisted_upvals.len() {
        return Err("unsupported_upval_use".into());
    }
    let _ = special_regs;
    // Check hoisted globals were actually used by a Math or leaf call (avoid dead/unsupported globals).
    let mut used_globals = BTreeSet::new();
    for g in &hoisted_globals {
        if g.is_math && !math_calls.is_empty() {
            used_globals.insert(g.slot);
        }
    }
    for lc in leaf_calls.values() {
        if let Some(s) = lc.global_slot {
            used_globals.insert(s);
        }
    }
    if used_globals.len() != hoisted_globals.len() {
        return Err("unsupported_global_use".into());
    }

    // Pure bool-only regs must not be live entering `loop_top`.
    let live_top = fa.live_in[top_idx];
    for &br in &bool_regs_set {
        if live_top.contains(br) && !num_regs_set.contains(&br) {
            return Err("live_in_bool_reg".into());
        }
    }

    // Preheader numeric registers = all `num_regs` live entering `loop_top`.
    let preheader_num_regs: Vec<u8> = num_regs_set
        .iter()
        .copied()
        .filter(|&r| live_top.contains(r))
        .collect();

    // 4. Definite-definition dataflow across the forward-only internal loop DAG to verify
    //    that at EVERY exit / bailout PC, any live unboxed reg is either preheader-initialized
    //    or definitely defined on all paths from `loop_top` to that exit!
    let mut def_in: Vec<RegSet> = vec![RegSet::all_below(fa.meta.num_regs as usize); body_len];
    let mut init_def = RegSet::EMPTY;
    for &r in &preheader_num_regs {
        init_def.insert(r);
    }
    def_in[0] = init_def;
    let mut reachable = vec![false; body_len];
    reachable[0] = true;
    let pc_to_rel: BTreeMap<usize, usize> = (top_idx..=back_idx)
        .map(|i| (insts[i].pc, i - top_idx))
        .collect();

    for rel in 0..body_len {
        if !reachable[rel] {
            continue;
        }
        let idx = top_idx + rel;
        let op = insts[idx].op;
        let mut after_def = def_in[rel];
        let (_, defs) = op_use_def(op, fa.meta.num_regs);
        after_def.union_with(defs);
        let is_uncond = matches!(
            op,
            DecodedOp::Jmp { .. } | DecodedOp::Jmp32 { .. } | DecodedOp::Ret(_) | DecodedOp::RetUndef
        );
        // Check exit target if any.
        if let Some(t) = jump_target(&op) {
            if t > pc_back || t < loop_top {
                // Early exit! Every live numeric/bool reg at `t` must be definitely defined!
                let live_t = fa.live_in_at_pc(t);
                for &r in &num_regs_set {
                    if live_t.contains(r) && !after_def.contains(r) {
                        return Err("undef_reg_on_exit".into());
                    }
                }
                for &r in &bool_regs_set {
                    if live_t.contains(r) && !after_def.contains(r) {
                        return Err("undef_bool_on_exit".into());
                    }
                }
                for &r in &obj_regs_set {
                    if live_t.contains(r) && !after_def.contains(r) {
                        return Err("undef_obj_on_exit".into());
                    }
                }
            } else if let Some(&t_rel) = pc_to_rel.get(&t)
                && t_rel > rel
            {
                if !reachable[t_rel] {
                    def_in[t_rel] = after_def;
                    reachable[t_rel] = true;
                } else {
                    // Intersection of definitely-defined sets at merge point.
                    def_in[t_rel] = intersect_regset(def_in[t_rel], after_def);
                }
            }
        }
        // Check bailout sites (GetByVal, PutByVal, GetById on obj_reg, leaf Call, CallProp0) against `def_in[rel]`.
        if matches!(op, DecodedOp::GetByVal { .. } | DecodedOp::PutByVal { .. })
            || obj_get_by_id.contains_key(&idx)
            || leaf_calls.contains_key(&idx)
            || method_calls.contains_key(&idx)
        {
            let live_here = fa.live_in[idx];
            for &r in &num_regs_set {
                if live_here.contains(r) && !def_in[rel].contains(r) {
                    return Err("undef_reg_on_bail".into());
                }
            }
            for &r in &bool_regs_set {
                if live_here.contains(r) && !def_in[rel].contains(r) {
                    return Err("undef_bool_on_bail".into());
                }
            }
            for &r in &obj_regs_set {
                if live_here.contains(r) && !def_in[rel].contains(r) {
                    return Err("undef_obj_on_bail".into());
                }
            }
        }
        if !is_uncond {
            if rel + 1 < body_len {
                let n_rel = rel + 1;
                if !reachable[n_rel] {
                    def_in[n_rel] = after_def;
                    reachable[n_rel] = true;
                } else {
                    def_in[n_rel] = intersect_regset(def_in[n_rel], after_def);
                }
            } else {
                // Normal fallthrough exit after `back_idx`.
                let live_after = fa.live_in_at_pc(after_pc);
                for &r in &num_regs_set {
                    if live_after.contains(r) && !after_def.contains(r) {
                        return Err("undef_reg_on_fallthrough".into());
                    }
                }
                for &r in &bool_regs_set {
                    if live_after.contains(r) && !after_def.contains(r) {
                        return Err("undef_bool_on_fallthrough".into());
                    }
                }
                for &r in &obj_regs_set {
                    if live_after.contains(r) && !after_def.contains(r) {
                        return Err("undef_obj_on_fallthrough".into());
                    }
                }
            }
        }
    }

    let arr_regs: Vec<(u8, bool, bool)> = arr_info
        .into_iter()
        .map(|(r, (w, l))| (r, w, l))
        .collect();

    // 5. Try to build a pure direct-buffer `AbcRestrictPlan` (ZERO calls, ZERO Math, ZERO internal branches!).
    let abc_restrict = if leaf_calls.is_empty()
        && math_calls.is_empty()
        && method_calls.is_empty()
        && pv_arr_set.is_empty()
        && !arr_regs.is_empty()
        && arr_regs.len() <= 4
        && bool_regs_set.is_empty()
    {
        detect_abc_restrict_plan(insts, top_idx, back_idx, &arr_regs, &written_any)
    } else {
        None
    };

    Ok(CfgUnboxedLoop {
        loop_top,
        top_idx,
        back_idx,
        after_pc,
        arr_regs,
        packed_val_arrs: pv_uses_len.into_iter().collect(),
        obj_regs: obj_regs_set.into_iter().collect(),
        obj_get_by_val,
        obj_get_by_id,
        obj_pic_ics: obj_pic_ics_set.into_iter().collect(),
        hoisted_upvals,
        upval_insts,
        hoisted_cells,
        cell_insts,
        method_calls,
        hoisted_globals,
        global_insts,
        invariant_math_regs: invariant_math_regs_set.into_iter().collect(),
        invariant_callee_regs: invariant_callee_regs_set.into_iter().collect(),
        passthrough_regs: passthrough_set.into_iter().collect(),
        undef_this_insts,
        callee_mov_insts,
        math_get_insts,
        math_calls,
        leaf_calls,
        num_regs: num_regs_set.into_iter().collect(),
        preheader_num_regs,
        bool_regs: bool_regs_set.into_iter().collect(),
        cond_is_bool,
        internal_labels,
        abc_restrict,
    })
}

fn intersect_regset(a: RegSet, b: RegSet) -> RegSet {
    let mut out = RegSet::EMPTY;
    for r in a.iter() {
        if b.contains(r) {
            out.insert(r);
        }
    }
    out
}

fn is_known_non_leaf_module_fn(
    view: &ModuleView<'_>,
    atom: u16,
    pure_fast_leaves: &[u32],
) -> bool {
    let Some(se) = view.string_entry(u32::from(atom)) else {
        return false;
    };
    if se.raw.is_empty() {
        return false;
    }
    let mut matched_any = false;
    for fid in 0..view.header.num_functions {
        if let Some(meta) = view.function_meta(fid)
            && let Some(fse) = view.string_entry(meta.name_str)
            && fse.is_two_byte == se.is_two_byte
            && fse.raw == se.raw
        {
            if pure_fast_leaves.contains(&fid) {
                return false;
            }
            matched_any = true;
        }
    }
    matched_any
}

/// Discover and attach `CfgUnboxedLoop` plans (and blocker diagnostics for `--aot-explain`)
/// on `fa` for every natural loop not already handled by `Uint8Sum`/`PureNumeric`/`DenseArrayReadLoop`.
pub fn populate_cfg_loops(
    view: &ModuleView<'_>,
    fa: &mut FuncAnalysis,
    pure_fast_leaves: &[u32],
) {
    if !fa.has_loops {
        return;
    }
    let mut backedges: Vec<(usize, usize)> = Vec::new();
    for (idx, inst) in fa.insts.iter().enumerate() {
        if let Some(t) = jump_target(&inst.op)
            && t <= inst.pc
            && let Some(&top_idx) = fa.pc_to_idx.get(&t)
        {
            backedges.push((top_idx, idx));
        }
    }
    // Group by loop_top (taking the furthest backedge for each header, e.g. if `continue` exists).
    let mut by_top: BTreeMap<usize, usize> = BTreeMap::new();
    for (top_idx, back_idx) in backedges {
        by_top
            .entry(top_idx)
            .and_modify(|b| {
                if back_idx > *b {
                    *b = back_idx;
                }
            })
            .or_insert(back_idx);
    }
    for (top_idx, back_idx) in by_top {
        let loop_top = fa.insts[top_idx].pc;
        // Preserve existing specialized `Uint8Sum` / `PureNumeric` / `DenseArrayReadLoop` untouched.
        if let Some(cl) = fa.counted_loops.get(&loop_top)
            && !matches!(cl, crate::analyze::CountedLoop::TypedNumericLoop { .. })
        {
            continue;
        }
        match analyze_cfg_unboxed_loop(view, fa, top_idx, back_idx, pure_fast_leaves) {
            Ok(cfg_loop) => {
                // Upgrade `TypedNumericLoop` only if `CfgUnboxedLoop` has `abc_restrict`, `GetLength`,
                // `Math`, `fast_leaf`, or multi-block CFG (or if there was no `TypedNumericLoop` at all).
                let has_old_tnl = matches!(
                    fa.counted_loops.get(&loop_top),
                    Some(crate::analyze::CountedLoop::TypedNumericLoop { .. })
                );
                let upgrades_tnl = cfg_loop.abc_restrict.is_some()
                    || cfg_loop.arr_regs.iter().any(|&(_, _, ul)| ul)
                    || !cfg_loop.packed_val_arrs.is_empty()
                    || !cfg_loop.math_calls.is_empty()
                    || !cfg_loop.leaf_calls.is_empty()
                    || !cfg_loop.method_calls.is_empty()
                    || !cfg_loop.internal_labels.is_empty();
                if !has_old_tnl || upgrades_tnl {
                    fa.counted_loops.remove(&loop_top);
                    // Register every generic bytecode label jumped to from the specialized loop
                    // (`after_pc`, `abc_restrict.exit_pc`, and every bailout PC) so `emit.rs` emits
                    // `L_pc_{pc}:` AND `plan_get_by_id_cse`/`plan_alloc_opts` treat bailout entries
                    // as basic-block boundaries.
                    if fa.pc_to_idx.contains_key(&cfg_loop.after_pc) {
                        fa.label_pcs.insert(cfg_loop.after_pc);
                    }
                    if let Some(ref plan) = cfg_loop.abc_restrict
                        && fa.pc_to_idx.contains_key(&plan.exit_pc)
                    {
                        fa.label_pcs.insert(plan.exit_pc);
                    }
                    for idx in cfg_loop.top_idx..=cfg_loop.back_idx {
                        if matches!(
                            fa.insts[idx].op,
                            DecodedOp::GetByVal { .. } | DecodedOp::PutByVal { .. }
                        ) || cfg_loop.obj_get_by_id.contains_key(&idx)
                            || cfg_loop.leaf_calls.contains_key(&idx)
                            || cfg_loop.method_calls.contains_key(&idx)
                        {
                            fa.label_pcs.insert(fa.insts[idx].pc);
                        }
                    }
                    fa.cfg_loops.insert(loop_top, cfg_loop);
                }
            }
            Err(reason) => {
                if !fa.counted_loops.contains_key(&loop_top) {
                    fa.loop_blockers.insert(loop_top, reason);
                }
            }
        }
    }
}

/// Detect a straight-line counted loop (top-tested `for (i = 0; i < arr.length; i++)` OR
/// bottom-tested `IncAndJLessN`) where EVERY `GetByVal`/`PutByVal` indexes by `iv` directly.
fn detect_abc_restrict_plan(
    insts: &[Inst],
    top_idx: usize,
    back_idx: usize,
    arr_regs: &[(u8, bool, bool)],
    written_any: &RegSet,
) -> Option<AbcRestrictPlan> {
    let loop_top = insts[top_idx].pc;
    let pc_back = insts[back_idx].pc;
    let after_pc = pc_back + insts[back_idx].len;

    // Pattern A: Top-tested `for (i = 0; i < x.length; i++)` or `for (i = 0; i < n; i++)`:
    //   [optional GetLength(lim_r, len_arr)]
    //   JLess / JLessN { a: iv, b: lim_r, target: body_pc }
    //   Jmp { target: exit_pc }   (exit_pc >= after_pc)
    //   <straight-line body (no jumps!)>
    //   AddI8N { dst: iv, src: iv, imm: 1 }
    //   Jmp { target: loop_top }
    if matches!(insts[back_idx].op, DecodedOp::Jmp { target } | DecodedOp::Jmp32 { target } if target == loop_top)
        && back_idx >= top_idx + 4
    {
        let (hdr_j_idx, lim_from_arr_len, lim_reg) = match insts[top_idx].op {
            DecodedOp::GetLength { dst, obj } => (top_idx + 1, Some(obj), dst),
            _ => (top_idx, None, 0),
        };
        if hdr_j_idx + 2 < back_idx
            && let DecodedOp::JLess { a, b, target: body_pc }
            | DecodedOp::JLessN { a, b, target: body_pc } = insts[hdr_j_idx].op
        {
            let (lim_ok, lim_r) = if lim_from_arr_len.is_some() {
                (b == lim_reg, lim_reg)
            } else {
                (!written_any.contains(b), b)
            };
            if lim_ok
                && body_pc == insts[hdr_j_idx + 2].pc
                && let DecodedOp::Jmp { target: exit_pc } | DecodedOp::Jmp32 { target: exit_pc } =
                    insts[hdr_j_idx + 1].op
                && exit_pc >= after_pc
                && let DecodedOp::AddI8N { dst, src, imm: 1 } = insts[back_idx - 1].op
                && dst == a
                && src == a
            {
                let body_start = hdr_j_idx + 2;
                let body_end = back_idx - 1;
                return validate_abc_body(
                    insts,
                    true,
                    a,
                    lim_from_arr_len,
                    lim_r,
                    exit_pc,
                    body_start,
                    body_end,
                    arr_regs,
                );
            }
        }
    }

    // Pattern B: Bottom-tested `IncAndJLessN { ra: iv, rb: lim, target: loop_top }`
    if let DecodedOp::IncAndJLessN { ra, rb, target } = insts[back_idx].op
        && target == loop_top
        && !written_any.contains(rb)
    {
        return validate_abc_body(
            insts,
            false,
            ra,
            None,
            rb,
            after_pc,
            top_idx,
            back_idx,
            arr_regs,
        );
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn validate_abc_body(
    insts: &[Inst],
    top_tested: bool,
    iv_reg: u8,
    lim_from_arr_len: Option<u8>,
    lim_reg: u8,
    exit_pc: usize,
    body_start_idx: usize,
    body_end_idx: usize,
    arr_regs: &[(u8, bool, bool)],
) -> Option<AbcRestrictPlan> {
    if body_start_idx >= body_end_idx {
        return None;
    }
    let mut written_scalars = BTreeSet::new();
    let mut has_mem = false;
    for inst in &insts[body_start_idx..body_end_idx] {
        let op = inst.op;
        if jump_target(&op).is_some()
            || matches!(op, DecodedOp::Ret(_) | DecodedOp::RetUndef | DecodedOp::GetLength { .. })
        {
            return None;
        }
        let (_, defs) = op_use_def(op, 256);
        if defs.contains(iv_reg) {
            return None; // IV mutated inside body!
        }
        match op {
            DecodedOp::GetByVal { dst, key, .. } => {
                if key != iv_reg {
                    return None;
                }
                has_mem = true;
                written_scalars.insert(dst);
            }
            DecodedOp::PutByVal { key, .. } => {
                if key != iv_reg {
                    return None;
                }
                has_mem = true;
            }
            _ => {
                for r in defs.iter() {
                    written_scalars.insert(r);
                }
            }
        }
    }
    if !has_mem {
        return None;
    }
    let written_arrs: Vec<u8> = arr_regs
        .iter()
        .filter_map(|&(r, w, _)| if w { Some(r) } else { None })
        .collect();
    Some(AbcRestrictPlan {
        top_tested,
        iv_reg,
        lim_from_arr_len,
        lim_reg,
        exit_pc,
        body_start_idx,
        body_end_idx,
        written_scalars: written_scalars.into_iter().collect(),
        written_arrs,
    })
}
