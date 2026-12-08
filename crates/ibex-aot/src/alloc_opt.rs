//! Sound local allocation, own-slot forwarding, and string-concat fast paths (`LLP 0018.002`).
//!
//! Four self-contained, GC-safe basic-block transforms consulted by `emit.rs`:
//! 1. **Upfront-reserved fused `NewObjectWithBuffer` + immediate `PutOwnBySlot`s** (pre-checking
//!    intervening pure numeric op `< FIRST_TAG_BITS` guards BEFORE bumping `nursery_ptr`, reserving
//!    `alloc_bytes + k * 16` bytes upfront so barrier-free `PutOwnBySlot`s inside the fast arm have
//!    ZERO GC safepoints and ZERO remembered-set risk).
//! 2. **Intra-block fresh-object & fresh-array own-slot forwarding** (verifying unique template keys,
//!    strictly clearing on labels, escapes, or any mutation/slow path).
//! 3. **Dead `(a + b).length` string-concat peephole** (zero nursery allocation while preserving
//!    `MAX_STRING_LEN` and `max_heap_bytes` OOM semantics).
//! 4. **Fused 3-part inline string concatenation** (`a + b + c` single nursery allocation `<= 128 B`,
//!    explicitly requiring `c != t1` to prevent register-aliasing corruption).
//!
//! @ref LLP 0018.002#2-settled-design-post-pass-1-panel — sound local alloc & concat fast paths

use crate::analyze::{DecodedOp, FuncAnalysis, RegSet, op_use_def};
use crate::loop_opt::canonical_f64_bits;
use ibex_bc::{LiteralConst, ModuleView};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// A fused `NewObjectWithBuffer` + `1..=8` `PutOwnBySlot` sequence in one straight-line block.
#[derive(Clone, Debug)]
pub struct FusedObjInit {
    pub start_idx: usize,
    /// Exclusive end instruction index (all insts in `start_idx..end_idx` are emitted together).
    pub end_idx: usize,
    pub dst: u8,
    pub tid: u16,
    pub num_puts: usize,
    pub max_slot: u8,
    /// Pre-existing registers read by intervening numeric ops (must all be `< FIRST_TAG_BITS`).
    pub ext_num_inputs: Vec<u8>,
}

/// Forwarded value for a freshly allocated literal object/array read within the same basic block.
#[derive(Copy, Clone, Debug)]
pub enum ForwardVal {
    ConstBits(u64),
    Reg(u8),
}

/// Dead `(a + b).length` pair (`insts[idx] = Add`, `insts[idx+1] = GetLength`).
#[derive(Copy, Clone, Debug)]
pub struct DeadConcatLen {
    pub a: u8,
    pub b: u8,
    pub dst: u8,
}

/// Fused 3-part string concat (`insts[idx] = Add(t1, a, b)`, `insts[idx+1] = Add(dst, t1, c)`).
#[derive(Copy, Clone, Debug)]
pub struct FusedConcat3 {
    pub a: u8,
    pub b: u8,
    pub c: u8,
    pub dst: u8,
}

/// A fused `NewArrayWithBuffer` + `1..=8` constant-index `PutByVal` sequence (`LLP 0019.002`).
#[derive(Clone, Debug)]
pub struct FusedArrInit {
    pub start_idx: usize,
    pub end_idx: usize,
    pub dst: u8,
    pub tid: u16,
    pub max_idx: u16,
    /// `(inst_idx, const_elem_idx, val_reg)` for each fused `PutByVal`.
    pub puts: Vec<(usize, u16, u8)>,
    /// Pre-existing registers that must all be `< FIRST_TAG_BITS` before bumping `nursery_ptr`.
    pub ext_num_inputs: Vec<u8>,
}

/// All planned `LLP 0018.002` + `LLP 0019.002` local transforms for one function.
#[derive(Default, Clone, Debug)]
pub struct AllocOptPlan {
    pub fused_inits: BTreeMap<usize, FusedObjInit>,
    pub fused_arr_inits: BTreeMap<usize, FusedArrInit>,
    pub forwarded_reads: BTreeMap<usize, (u8, ForwardVal)>,
    pub direct_fresh_closures: BTreeMap<usize, u32>,
    pub dead_concat_lens: BTreeMap<usize, DeadConcatLen>,
    pub fused_concats: BTreeMap<usize, FusedConcat3>,
}

#[inline]
fn is_pure_fusable_intervening_op(op: &DecodedOp) -> bool {
    matches!(
        op,
        DecodedOp::LoadZero(_)
            | DecodedOp::LoadI8 { .. }
            | DecodedOp::LoadI32 { .. }
            | DecodedOp::LoadConstF64 { .. }
            | DecodedOp::LoadUndef(_)
            | DecodedOp::LoadNull(_)
            | DecodedOp::LoadTrue(_)
            | DecodedOp::LoadFalse(_)
            | DecodedOp::Mov { .. }
            | DecodedOp::AddI8N { .. }
            | DecodedOp::BitAndI8N { .. }
            | DecodedOp::Add { .. }
            | DecodedOp::AddN { .. }
            | DecodedOp::Sub { .. }
            | DecodedOp::SubN { .. }
            | DecodedOp::Mul { .. }
            | DecodedOp::MulN { .. }
            | DecodedOp::BitAnd { .. }
            | DecodedOp::BitOr { .. }
            | DecodedOp::BitXor { .. }
            | DecodedOp::BitNot { .. }
            | DecodedOp::Shl { .. }
            | DecodedOp::Shr { .. }
            | DecodedOp::UShr { .. }
            | DecodedOp::Neg { .. }
    )
}

#[inline]
fn op_requires_numeric_inputs(op: &DecodedOp) -> bool {
    matches!(
        op,
        DecodedOp::AddI8N { .. }
            | DecodedOp::BitAndI8N { .. }
            | DecodedOp::Add { .. }
            | DecodedOp::AddN { .. }
            | DecodedOp::Sub { .. }
            | DecodedOp::SubN { .. }
            | DecodedOp::Mul { .. }
            | DecodedOp::MulN { .. }
            | DecodedOp::BitAnd { .. }
            | DecodedOp::BitOr { .. }
            | DecodedOp::BitXor { .. }
            | DecodedOp::BitNot { .. }
            | DecodedOp::Shl { .. }
            | DecodedOp::Shr { .. }
            | DecodedOp::UShr { .. }
            | DecodedOp::Neg { .. }
    )
}

fn literal_const_bits(lc: &LiteralConst) -> Option<u64> {
    match *lc {
        LiteralConst::Undefined => Some(0xfffc_0000_0000_0000u64), // ETAG_UNDEFINED
        LiteralConst::Null => Some(0xfffb_0000_0000_0000u64),      // ETAG_NULL
        LiteralConst::Bool(false) => Some(0xfff9_0000_0000_0000u64),
        LiteralConst::Bool(true) => Some(0xfff9_0000_0000_0001u64),
        LiteralConst::F64(v) => Some(canonical_f64_bits(v)),
        LiteralConst::Str(_) => None,
    }
}

fn handler_covers_with_live(fa: &FuncAnalysis, pc: usize, reg: u8) -> bool {
    for h in &fa.handlers {
        if pc >= h.try_start as usize
            && pc < h.try_end as usize
            && fa.live_in_at_pc(h.handler_pc as usize).contains(reg)
        {
            return true;
        }
    }
    false
}

struct FreshObj {
    by_atom: BTreeMap<u16, ForwardVal>,
    slot_to_atom: Vec<Option<u16>>,
}

struct FreshArr {
    elems: Vec<Option<ForwardVal>>,
}

impl ClearRegRef for FreshObj {
    fn clear_reg_ref(&mut self, reg: u8) {
        self.by_atom
            .retain(|_, v| !matches!(*v, ForwardVal::Reg(r) if r == reg));
    }
}

impl ClearRegRef for FreshArr {
    fn clear_reg_ref(&mut self, reg: u8) {
        for slot in &mut self.elems {
            if matches!(*slot, Some(ForwardVal::Reg(r)) if r == reg) {
                *slot = None;
            }
        }
    }
}

/// Analyze `fa` and produce a 100% sound `AllocOptPlan`.
pub fn plan_alloc_opts(view: &ModuleView<'_>, fa: &FuncAnalysis) -> AllocOptPlan {
    let mut plan = AllocOptPlan::default();
    let insts = &fa.insts;
    let n = insts.len();

    // Pass 1: Fused `NewObjectWithBuffer` + `PutOwnBySlot`s, Dead `(a+b).length`, Fused 3-part concat.
    let mut i = 0usize;
    while i < n {
        match insts[i].op {
            DecodedOp::NewObjectWithBuffer { dst, tid } => {
                if let Some(fused) = try_plan_fused_obj_init(view, fa, i, dst, tid) {
                    let end = fused.end_idx;
                    plan.fused_inits.insert(i, fused);
                    i = end;
                    continue;
                }
            }
            DecodedOp::NewArrayWithBuffer { dst, tid } => {
                if let Some(fused) = try_plan_fused_arr_init(view, fa, i, dst, tid) {
                    let end = fused.end_idx;
                    plan.fused_arr_inits.insert(i, fused);
                    i = end;
                    continue;
                }
            }
            DecodedOp::Add { dst: tmp, a, b } if i + 1 < n && !fa.label_pcs.contains(&insts[i + 1].pc) => {
                match insts[i + 1].op {
                    DecodedOp::GetLength { dst, obj }
                        if obj == tmp
                            && (dst == tmp || !fa.live_after[i + 1].contains(tmp))
                            && !handler_covers_with_live(fa, insts[i].pc, tmp) =>
                    {
                        plan.dead_concat_lens.insert(i, DeadConcatLen { a, b, dst });
                        i += 2;
                        continue;
                    }
                    DecodedOp::Add { dst, a: a2, b: c }
                        if a2 == tmp
                            && c != tmp
                            && (dst == tmp || !fa.live_after[i + 1].contains(tmp))
                            && !handler_covers_with_live(fa, insts[i].pc, tmp) =>
                    {
                        plan.fused_concats.insert(i, FusedConcat3 { a, b, c, dst });
                        i += 2;
                        continue;
                    }
                    _ => {}
                }
            }
            _ => {}
        }
        i += 1;
    }

    // Pass 2: Fall-through fresh-object, fresh-array & fresh-closure forwarding (`LLP 0019.002`).
    // Every `fa.label_pcs` entry (merge, loop header, bailout, OSR, handler) is a FULL barrier.
    let frame_backed = crate::emit::is_frame_backed(fa);
    let mut fresh_objs: BTreeMap<u8, FreshObj> = BTreeMap::new();
    let mut fresh_arrs: BTreeMap<u8, FreshArr> = BTreeMap::new();
    let mut fresh_closures: BTreeMap<u8, u32> = BTreeMap::new();
    let mut block_const_idx: BTreeMap<u8, usize> = BTreeMap::new();
    let mut known_non_heap = RegSet::EMPTY;

    for (idx, inst) in insts.iter().enumerate() {
        if fa.label_pcs.contains(&inst.pc) {
            fresh_objs.clear();
            fresh_arrs.clear();
            fresh_closures.clear();
            block_const_idx.clear();
            known_non_heap = RegSet::EMPTY;
        }
        // Skip instructions consumed as the second op of a dead-concat-len or fused-concat3.
        if idx > 0
            && (plan.dead_concat_lens.contains_key(&(idx - 1))
                || plan.fused_concats.contains_key(&(idx - 1)))
        {
            fresh_objs.clear();
            fresh_arrs.clear();
            fresh_closures.clear();
            block_const_idx.clear();
            known_non_heap = RegSet::EMPTY;
            continue;
        }
        // If this is a GetById on a tracked fresh unescaped object:
        // - If the own slot has a live ForwardVal -> forward it!
        // - If `atom` is a known own data slot of the literal object (whose value reg was
        //   overwritten), reading it cannot invoke a prototype getter or escape `obj`, so keep
        //   `fresh_objs[obj]` alive and only invalidate `dst`.
        // - Otherwise `atom` might walk `Object.prototype` (possible getter!) -> kill all tracking!
        if let DecodedOp::GetById { dst, obj, atom, .. } = inst.op {
            if let Some(fo) = fresh_objs.get(&obj) {
                if let Some(&fv) = fo.by_atom.get(&atom) {
                    plan.forwarded_reads.insert(idx, (dst, fv));
                    invalidate_written_reg(dst, &mut fresh_objs, &mut fresh_arrs, &mut block_const_idx);
                    match fv {
                        ForwardVal::ConstBits(_) => known_non_heap.insert(dst),
                        ForwardVal::Reg(sr) => {
                            if known_non_heap.contains(sr) {
                                known_non_heap.insert(dst);
                            } else {
                                known_non_heap.remove(dst);
                            }
                        }
                    }
                    continue;
                }
                if fo.slot_to_atom.contains(&Some(atom)) {
                    invalidate_written_reg(dst, &mut fresh_objs, &mut fresh_arrs, &mut block_const_idx);
                    known_non_heap.remove(dst);
                    // Own-slot GetById can still take slow path / GC (e.g. cold IC), so drop any
                    // forwarded Reg(r) that isn't guaranteed GC-rooted or safe in a scalar local!
                    prune_unrooted_reg_refs(
                        &mut fresh_objs,
                        &mut fresh_arrs,
                        fa.live_after[idx],
                        known_non_heap,
                        frame_backed,
                    );
                    continue;
                }
            }
            // Arbitrary GetById on a non-fresh object or non-own key may invoke a getter!
            fresh_objs.clear();
            fresh_arrs.clear();
            block_const_idx.clear();
            known_non_heap = RegSet::EMPTY;
            continue;
        }
        // If this is a GetByVal on a tracked fresh unescaped numeric array with known const index -> forward!
        if let DecodedOp::GetByVal { dst, obj, key } = inst.op
            && let Some(fa_arr) = fresh_arrs.get(&obj)
            && let Some(&ci) = block_const_idx.get(&key)
            && let Some(Some(fv)) = fa_arr.elems.get(ci).copied()
        {
            plan.forwarded_reads.insert(idx, (dst, fv));
            fresh_closures.remove(&dst);
            invalidate_written_reg(dst, &mut fresh_objs, &mut fresh_arrs, &mut block_const_idx);
            match fv {
                ForwardVal::ConstBits(_) => known_non_heap.insert(dst),
                ForwardVal::Reg(sr) => {
                    if known_non_heap.contains(sr) {
                        known_non_heap.insert(dst);
                    } else {
                        known_non_heap.remove(dst);
                    }
                }
            }
            continue;
        }
        // @ref LLP 0019.002#2-settled-design-post-5-seat-panel — track PutByVal on fresh_arrs
        if let DecodedOp::PutByVal { obj, key, val } = inst.op
            && fresh_arrs.contains_key(&obj)
            && let Some(&ci) = block_const_idx.get(&key)
            && ci < fresh_arrs[&obj].elems.len()
        {
            fresh_objs.remove(&val);
            fresh_arrs.remove(&val);
            prune_unrooted_reg_refs(
                &mut fresh_objs,
                &mut fresh_arrs,
                fa.live_after[idx],
                known_non_heap,
                frame_backed,
            );
            if let Some(fa_arr) = fresh_arrs.get_mut(&obj) {
                fa_arr.elems[ci] = Some(ForwardVal::Reg(val));
            }
            continue;
        }
        // Track direct fast-leaf calls on a fresh `NewClosure1` before killing state on the call.
        if let DecodedOp::Call0 { callee, .. }
        | DecodedOp::Call1 { callee, .. }
        | DecodedOp::Call2 { callee, .. }
        | DecodedOp::Call3 { callee, .. } = inst.op
            && let Some(&cfid) = fresh_closures.get(&callee)
        {
            plan.direct_fresh_closures.insert(idx, cfid);
        }

        // Track new fresh literals & slot initializations.
        match inst.op {
            DecodedOp::NewObjectWithBuffer { dst, tid } => {
                invalidate_written_reg(dst, &mut fresh_objs, &mut fresh_arrs, &mut block_const_idx);
                known_non_heap.remove(dst);
                prune_unrooted_reg_refs(
                    &mut fresh_objs,
                    &mut fresh_arrs,
                    fa.live_after[idx],
                    known_non_heap,
                    frame_backed,
                );
                if let Some(tmpl) = view.obj_template(tid) {
                    // Require unique keys in template (Pass 2 Neon catch!).
                    let mut keys = BTreeSet::new();
                    let mut unique = true;
                    let mut by_atom = BTreeMap::new();
                    let mut slot_to_atom = Vec::with_capacity(tmpl.len());
                    for (k, lc) in &tmpl {
                        if !keys.insert(*k) || *k > u16::MAX as u32 {
                            unique = false;
                            break;
                        }
                        let a = *k as u16;
                        slot_to_atom.push(Some(a));
                        if let Some(bits) = literal_const_bits(lc) {
                            by_atom.insert(a, ForwardVal::ConstBits(bits));
                        }
                    }
                    if unique {
                        fresh_objs.insert(dst, FreshObj { by_atom, slot_to_atom });
                    }
                }
                continue;
            }
            DecodedOp::PutOwnBySlot { obj, slot, val } => {
                // Any fresh object/array stored as `val` has now escaped!
                fresh_objs.remove(&val);
                fresh_arrs.remove(&val);
                prune_unrooted_reg_refs(
                    &mut fresh_objs,
                    &mut fresh_arrs,
                    fa.live_after[idx],
                    known_non_heap,
                    frame_backed,
                );
                if let Some(fo) = fresh_objs.get_mut(&obj) {
                    if let Some(Some(atom)) = fo.slot_to_atom.get(slot as usize).copied() {
                        fo.by_atom.insert(atom, ForwardVal::Reg(val));
                    } else {
                        fresh_objs.remove(&obj);
                    }
                }
                continue;
            }
            DecodedOp::NewArrayWithBuffer { dst, tid } => {
                invalidate_written_reg(dst, &mut fresh_objs, &mut fresh_arrs, &mut block_const_idx);
                known_non_heap.remove(dst);
                prune_unrooted_reg_refs(
                    &mut fresh_objs,
                    &mut fresh_arrs,
                    fa.live_after[idx],
                    known_non_heap,
                    frame_backed,
                );
                if let Some(tmpl) = view.arr_template(tid)
                    && tmpl.len() <= 16
                    && tmpl.iter().all(|lc| matches!(lc, LiteralConst::F64(_)))
                {
                    let elems: Vec<Option<ForwardVal>> = tmpl
                        .iter()
                        .map(|lc| literal_const_bits(lc).map(ForwardVal::ConstBits))
                        .collect();
                    fresh_arrs.insert(dst, FreshArr { elems });
                }
                continue;
            }
            DecodedOp::LoadZero(dst) => {
                invalidate_written_reg(dst, &mut fresh_objs, &mut fresh_arrs, &mut block_const_idx);
                known_non_heap.insert(dst);
                block_const_idx.insert(dst, 0);
                continue;
            }
            DecodedOp::LoadI8 { dst, imm } => {
                invalidate_written_reg(dst, &mut fresh_objs, &mut fresh_arrs, &mut block_const_idx);
                known_non_heap.insert(dst);
                if imm >= 0 {
                    block_const_idx.insert(dst, imm as usize);
                }
                continue;
            }
            DecodedOp::LoadI32 { dst, imm } => {
                invalidate_written_reg(dst, &mut fresh_objs, &mut fresh_arrs, &mut block_const_idx);
                known_non_heap.insert(dst);
                if (0..=16).contains(&imm) {
                    block_const_idx.insert(dst, imm as usize);
                }
                continue;
            }
            DecodedOp::Mov { dst, src } => {
                // Propagate fresh unescaped object/array ownership across `const o = tmp` when `src` is dead!
                let moved_obj = if dst != src && !fa.live_after[idx].contains(src) {
                    fresh_objs.remove(&src)
                } else {
                    fresh_objs.remove(&src);
                    None
                };
                let moved_arr = if dst != src && !fa.live_after[idx].contains(src) {
                    fresh_arrs.remove(&src)
                } else {
                    fresh_arrs.remove(&src);
                    None
                };
                let moved_ci = block_const_idx.get(&src).copied();
                let src_non_heap = known_non_heap.contains(src);
                invalidate_written_reg(dst, &mut fresh_objs, &mut fresh_arrs, &mut block_const_idx);
                if src_non_heap {
                    known_non_heap.insert(dst);
                } else {
                    known_non_heap.remove(dst);
                }
                if let Some(fo) = moved_obj {
                    fresh_objs.insert(dst, fo);
                }
                if let Some(fa_a) = moved_arr {
                    fresh_arrs.insert(dst, fa_a);
                }
                if let Some(ci) = moved_ci {
                    block_const_idx.insert(dst, ci);
                }
                continue;
            }
            DecodedOp::NewClosure1 { dst, fn_id, uv } => {
                fresh_objs.remove(&uv);
                fresh_arrs.remove(&uv);
                fresh_closures.remove(&dst);
                invalidate_written_reg(dst, &mut fresh_objs, &mut fresh_arrs, &mut block_const_idx);
                known_non_heap.remove(dst);
                prune_unrooted_reg_refs(
                    &mut fresh_objs,
                    &mut fresh_arrs,
                    fa.live_after[idx],
                    known_non_heap,
                    frame_backed,
                );
                fresh_closures.insert(dst, u32::from(fn_id));
                continue;
            }
            // @ref LLP 0019.002#2-settled-design-post-5-seat-panel — pure conditional fall-through preserves state (every label clears!)
            DecodedOp::JTrue { .. }
            | DecodedOp::JFalse { .. }
            | DecodedOp::JLessN { .. }
            | DecodedOp::JLeN { .. }
            | DecodedOp::JStrictEq { .. }
            | DecodedOp::JStrictNeq { .. } => {
                continue;
            }
            // Control flow with effects/backedges, calls, mutations, slow-path-escaping ops: kill all!
            DecodedOp::Jmp { .. }
            | DecodedOp::Jmp32 { .. }
            | DecodedOp::JLess { .. }
            | DecodedOp::IncAndJLessN { .. }
            | DecodedOp::Call { .. }
            | DecodedOp::Call0 { .. }
            | DecodedOp::Call1 { .. }
            | DecodedOp::Call2 { .. }
            | DecodedOp::Call3 { .. }
            | DecodedOp::CallProp0 { .. }
            | DecodedOp::CallBuiltin { .. }
            | DecodedOp::Construct { .. }
            | DecodedOp::PutById { .. }
            | DecodedOp::DefineOwnById { .. }
            | DecodedOp::PutByVal { .. }
            | DecodedOp::DeleteById { .. }
            | DecodedOp::DeleteByVal { .. }
            | DecodedOp::ArrayPush { .. }
            | DecodedOp::PutGlobalById { .. }
            | DecodedOp::SetClosureUpval { .. }
            | DecodedOp::StoreCell { .. }
            | DecodedOp::Ret(_)
            | DecodedOp::RetUndef
            | DecodedOp::Throw(_) => {
                fresh_objs.clear();
                fresh_arrs.clear();
                fresh_closures.clear();
                block_const_idx.clear();
                known_non_heap = RegSet::EMPTY;
                continue;
            }
            _ => {
                let (uses, defs) = op_use_def(inst.op, fa.meta.num_regs);
                for r in uses.iter() {
                    fresh_objs.remove(&r);
                    fresh_arrs.remove(&r);
                }
                for r in defs.iter() {
                    fresh_closures.remove(&r);
                    invalidate_written_reg(r, &mut fresh_objs, &mut fresh_arrs, &mut block_const_idx);
                    if op_produces_non_heap(&inst.op) {
                        known_non_heap.insert(r);
                    } else {
                        known_non_heap.remove(r);
                    }
                }
                if op_may_gc(&inst.op) {
                    prune_unrooted_reg_refs(
                        &mut fresh_objs,
                        &mut fresh_arrs,
                        fa.live_after[idx],
                        known_non_heap,
                        frame_backed,
                    );
                }
            }
        }
    }

    plan
}

fn op_produces_non_heap(op: &DecodedOp) -> bool {
    matches!(
        op,
        DecodedOp::LoadZero(_)
            | DecodedOp::LoadI8 { .. }
            | DecodedOp::LoadI32 { .. }
            | DecodedOp::LoadConstF64 { .. }
            | DecodedOp::LoadUndef(_)
            | DecodedOp::LoadNull(_)
            | DecodedOp::LoadTrue(_)
            | DecodedOp::LoadFalse(_)
            | DecodedOp::AddN { .. }
            | DecodedOp::SubN { .. }
            | DecodedOp::MulN { .. }
            | DecodedOp::DivN { .. }
            | DecodedOp::AddI8N { .. }
            | DecodedOp::BitAndI8N { .. }
            | DecodedOp::Sub { .. }
            | DecodedOp::Mul { .. }
            | DecodedOp::Div { .. }
            | DecodedOp::Mod { .. }
            | DecodedOp::Neg { .. }
            | DecodedOp::BitAnd { .. }
            | DecodedOp::BitOr { .. }
            | DecodedOp::BitXor { .. }
            | DecodedOp::BitNot { .. }
            | DecodedOp::Shl { .. }
            | DecodedOp::Shr { .. }
            | DecodedOp::UShr { .. }
            | DecodedOp::Lt { .. }
            | DecodedOp::Le { .. }
            | DecodedOp::Gt { .. }
            | DecodedOp::Ge { .. }
            | DecodedOp::Eq { .. }
            | DecodedOp::Neq { .. }
            | DecodedOp::StrictEq { .. }
            | DecodedOp::StrictNeq { .. }
            | DecodedOp::Not { .. }
    )
}

fn op_may_gc(op: &DecodedOp) -> bool {
    !matches!(
        op,
        DecodedOp::LoadZero(_)
            | DecodedOp::LoadI8 { .. }
            | DecodedOp::LoadI32 { .. }
            | DecodedOp::LoadConstF64 { .. }
            | DecodedOp::LoadUndef(_)
            | DecodedOp::LoadNull(_)
            | DecodedOp::LoadTrue(_)
            | DecodedOp::LoadFalse(_)
            | DecodedOp::Mov { .. }
            | DecodedOp::Not { .. }
            | DecodedOp::StrictEq { .. }
            | DecodedOp::StrictNeq { .. }
    )
}

fn prune_unrooted_reg_refs(
    fresh_objs: &mut BTreeMap<u8, FreshObj>,
    fresh_arrs: &mut BTreeMap<u8, FreshArr>,
    live_after: RegSet,
    known_non_heap: RegSet,
    frame_backed: bool,
) {
    let keep = |r: u8| live_after.contains(r) || (!frame_backed && known_non_heap.contains(r));
    for fo in fresh_objs.values_mut() {
        fo.by_atom
            .retain(|_, v| !matches!(*v, ForwardVal::Reg(r) if !keep(r)));
    }
    for fa in fresh_arrs.values_mut() {
        for slot in &mut fa.elems {
            if matches!(*slot, Some(ForwardVal::Reg(r)) if !keep(r)) {
                *slot = None;
            }
        }
    }
}

fn invalidate_written_reg<FO, FA>(
    reg: u8,
    fresh_objs: &mut BTreeMap<u8, FO>,
    fresh_arrs: &mut BTreeMap<u8, FA>,
    block_const_idx: &mut BTreeMap<u8, usize>,
) where
    FO: ClearRegRef,
    FA: ClearRegRef,
{
    fresh_objs.remove(&reg);
    fresh_arrs.remove(&reg);
    block_const_idx.remove(&reg);
    for fo in fresh_objs.values_mut() {
        fo.clear_reg_ref(reg);
    }
    for fa in fresh_arrs.values_mut() {
        fa.clear_reg_ref(reg);
    }
}

trait ClearRegRef {
    fn clear_reg_ref(&mut self, reg: u8);
}

fn try_plan_fused_obj_init(
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
    start_idx: usize,
    dst: u8,
    tid: u16,
) -> Option<FusedObjInit> {
    let tmpl = view.obj_template(tid)?;
    if tmpl.is_empty() || tmpl.len() > 16 {
        return None;
    }
    let insts = &fa.insts;
    let n = insts.len();
    let mut num_puts = 0usize;
    let mut max_slot = 0u8;
    let mut last_put_end = start_idx + 1;
    let mut defined_numeric = RegSet::EMPTY;
    let mut defined_non_numeric = RegSet::EMPTY;
    let mut ext_num_inputs = BTreeSet::new();

    let max_scan = (start_idx + 20).min(n);
    for j in (start_idx + 1)..max_scan {
        if fa.label_pcs.contains(&insts[j].pc) {
            break;
        }
        match insts[j].op {
            DecodedOp::PutOwnBySlot { obj, slot, val } => {
                if obj != dst || val == dst || (slot as usize) >= tmpl.len() || num_puts >= 8 {
                    break;
                }
                num_puts += 1;
                max_slot = max_slot.max(slot);
                last_put_end = j + 1;
            }
            op if is_pure_fusable_intervening_op(&op) => {
                let (uses, defs) = op_use_def(op, fa.meta.num_regs);
                if uses.contains(dst) || defs.contains(dst) {
                    break;
                }
                // Check if another `PutOwnBySlot(dst, ...)` actually follows before the block ends!
                let has_later_put = ((j + 1)..max_scan).any(|k| {
                    if fa.label_pcs.contains(&insts[k].pc) {
                        return false;
                    }
                    matches!(insts[k].op, DecodedOp::PutOwnBySlot { obj, .. } if obj == dst)
                });
                if !has_later_put {
                    break;
                }
                if op_requires_numeric_inputs(&op) {
                    for u in uses.iter() {
                        if defined_non_numeric.contains(u) {
                            return None;
                        }
                        if !defined_numeric.contains(u) {
                            ext_num_inputs.insert(u);
                        }
                    }
                    for d in defs.iter() {
                        defined_numeric.insert(d);
                        defined_non_numeric.remove(d);
                    }
                } else if matches!(
                    op,
                    DecodedOp::LoadZero(_)
                        | DecodedOp::LoadI8 { .. }
                        | DecodedOp::LoadI32 { .. }
                        | DecodedOp::LoadConstF64 { .. }
                ) {
                    for d in defs.iter() {
                        defined_numeric.insert(d);
                        defined_non_numeric.remove(d);
                    }
                } else {
                    for d in defs.iter() {
                        defined_non_numeric.insert(d);
                        defined_numeric.remove(d);
                    }
                }
            }
            _ => break,
        }
    }

    if num_puts == 0 {
        return None;
    }
    Some(FusedObjInit {
        start_idx,
        end_idx: last_put_end,
        dst,
        tid,
        num_puts,
        max_slot,
        ext_num_inputs: ext_num_inputs.into_iter().collect(),
    })
}

/// Emit the fast arm of a `FusedObjInit` (`NewObjectWithBuffer` + pre-checked intervening numeric
/// ops + barrier-free `PutOwnBySlot`s inside one upfront nursery reservation!).
/// Caller emits the `else { <unfused insts> }` arm if this fast arm guard fails!
pub fn emit_fused_obj_init_fast_arm(
    out: &mut String,
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
    fused: &FusedObjInit,
) {
    let tid = fused.tid;
    let dst = fused.dst;
    let reserve_extra = (fused.num_puts as u32) * 16u32;
    let max_slot = fused.max_slot as u32;
    let mut cond = format!(
        "!vm->gc_stress && _te->ready && {max_slot}u < (uint32_t)_te->inline_cap && (uint64_t)vm->nursery_ptr + (uint64_t)_te->alloc_bytes + {reserve_extra}u <= (uint64_t)vm->nursery_end"
    );
    for &er in &fused.ext_num_inputs {
        let _ = write!(cond, " && (r{er} < FIRST_TAG_BITS)");
    }
    let _ = writeln!(out, "    {{ ObjTmplEntry *_te = &vm->obj_tmpls[{tid}u];");
    let _ = writeln!(out, "      if (__builtin_expect({cond}, 1)) {{");
    // 1. Bump-allocate the object cell & initialize template slots (all `ext_num_inputs` and
    //    `alloc_bytes + num_puts * 16` nursery space were already verified above, so zero GC or
    //    bailout can happen in step 2!).
    let _ = writeln!(out, "          uint32_t _off = vm->nursery_ptr; vm->nursery_ptr = _off + _te->alloc_bytes;");
    let _ = writeln!(out, "          uint8_t *_p = cage + _off; uint16_t _ic = _te->inline_cap;");
    let _ = writeln!(out, "          uint32_t _m = CELL_OBJECT | ((uint32_t)_ic << 16), _z = 0u, _pr = vm->object_proto;");
    let _ = writeln!(out, "          memcpy(_p, &_m, 4); memcpy(_p + 4, &_te->shape_id, 4); memcpy(_p + 8, &_z, 4); memcpy(_p + 12, &_pr, 4);");
    let _ = writeln!(out, "          copy_slots_fast(_p + 16, _te->slots, _ic);");
    // 2. Execute intervening pure ops and barrier-free `PutOwnBySlot`s in EXACT program order so
    //    reused temporary registers (e.g. `r6` reused across slots 0, 1, 3) store their exact values!
    for j in (fused.start_idx + 1)..fused.end_idx {
        let op = fa.insts[j].op;
        if let DecodedOp::PutOwnBySlot { slot, val, .. } = op {
            let _ = writeln!(out, "          {{ uint32_t _sv = 0u; (void)try_pack_sv_fast(vm, cage, r{val}, &_sv); memcpy(_p + 16 + (size_t){slot}u * 4u, &_sv, 4); }}");
        } else {
            emit_fused_pure_op(out, view, op);
        }
    }
    let _ = writeln!(out, "          r{dst} = PTAG_OBJECT | (uint64_t)_off;");
    let _ = writeln!(out, "      }} else {{");
}

// @ref LLP 0019.002#2-settled-design-post-5-seat-panel — Neon #4 numeric pre-check on FusedArrInit
fn try_plan_fused_arr_init(
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
    start_idx: usize,
    dst: u8,
    tid: u16,
) -> Option<FusedArrInit> {
    let tmpl = view.arr_template(tid)?;
    if tmpl.is_empty()
        || tmpl.len() > 16
        || !tmpl.iter().all(|lc| matches!(lc, LiteralConst::F64(_)))
    {
        return None;
    }
    let insts = &fa.insts;
    let n = insts.len();
    let mut puts: Vec<(usize, u16, u8)> = Vec::new();
    let mut max_idx = 0u16;
    let mut last_put_end = start_idx + 1;
    let mut const_idx: BTreeMap<u8, usize> = BTreeMap::new();
    let mut defined_numeric = RegSet::EMPTY;
    let mut defined_non_numeric = RegSet::EMPTY;
    let mut ext_num_inputs = BTreeSet::new();

    let max_scan = (start_idx + 24).min(n);
    for j in (start_idx + 1)..max_scan {
        if fa.label_pcs.contains(&insts[j].pc) {
            break;
        }
        match insts[j].op {
            DecodedOp::PutByVal { obj, key, val } => {
                if obj != dst || val == dst || key == dst || puts.len() >= 8 {
                    break;
                }
                let Some(&ci) = const_idx.get(&key) else {
                    break;
                };
                if ci >= tmpl.len() || defined_non_numeric.contains(val) {
                    break;
                }
                if !defined_numeric.contains(val) {
                    ext_num_inputs.insert(val);
                }
                max_idx = max_idx.max(ci as u16);
                puts.push((j, ci as u16, val));
                last_put_end = j + 1;
            }
            op if is_pure_fusable_intervening_op(&op) => {
                let (uses, defs) = op_use_def(op, fa.meta.num_regs);
                if uses.contains(dst) || defs.contains(dst) {
                    break;
                }
                let has_later_put = ((j + 1)..max_scan).any(|k| {
                    if fa.label_pcs.contains(&insts[k].pc) {
                        return false;
                    }
                    matches!(insts[k].op, DecodedOp::PutByVal { obj, .. } if obj == dst)
                });
                if !has_later_put {
                    break;
                }
                if op_requires_numeric_inputs(&op) {
                    for u in uses.iter() {
                        if defined_non_numeric.contains(u) {
                            return None;
                        }
                        if !defined_numeric.contains(u) {
                            ext_num_inputs.insert(u);
                        }
                    }
                    for d in defs.iter() {
                        const_idx.remove(&d);
                        defined_numeric.insert(d);
                        defined_non_numeric.remove(d);
                    }
                } else {
                    for d in defs.iter() {
                        const_idx.remove(&d);
                    }
                    match op {
                        DecodedOp::LoadZero(d) => {
                            const_idx.insert(d, 0);
                            defined_numeric.insert(d);
                            defined_non_numeric.remove(d);
                        }
                        DecodedOp::LoadI8 { dst: d, imm } => {
                            if imm >= 0 {
                                const_idx.insert(d, imm as usize);
                            }
                            defined_numeric.insert(d);
                            defined_non_numeric.remove(d);
                        }
                        DecodedOp::LoadI32 { dst: d, imm } => {
                            if (0..=16).contains(&imm) {
                                const_idx.insert(d, imm as usize);
                            }
                            defined_numeric.insert(d);
                            defined_non_numeric.remove(d);
                        }
                        DecodedOp::LoadConstF64 { dst: d, .. } => {
                            defined_numeric.insert(d);
                            defined_non_numeric.remove(d);
                        }
                        DecodedOp::Mov { dst: d, src } => {
                            if let Some(&ci) = const_idx.get(&src) {
                                const_idx.insert(d, ci);
                            }
                            if defined_numeric.contains(src) {
                                defined_numeric.insert(d);
                                defined_non_numeric.remove(d);
                            } else {
                                defined_non_numeric.insert(d);
                                defined_numeric.remove(d);
                            }
                        }
                        _ => {
                            for d in defs.iter() {
                                defined_non_numeric.insert(d);
                                defined_numeric.remove(d);
                            }
                        }
                    }
                }
            }
            _ => break,
        }
    }

    if puts.is_empty() {
        return None;
    }
    Some(FusedArrInit {
        start_idx,
        end_idx: last_put_end,
        dst,
        tid,
        max_idx,
        puts,
        ext_num_inputs: ext_num_inputs.into_iter().collect(),
    })
}

/// Emit the fast arm of a `FusedArrInit` (`NewArrayWithBuffer` + pre-checked numeric intervening
/// ops + direct `CELL_DOUBLE_ARRAY` element stores). Caller emits `else { <unfused insts> }`.
pub fn emit_fused_arr_init_fast_arm(
    out: &mut String,
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
    fused: &FusedArrInit,
) {
    let tid = fused.tid;
    let dst = fused.dst;
    let max_idx = fused.max_idx as u32;
    let mut cond = format!(
        "!vm->gc_stress && _ae->ready == 1u && {max_idx}u < _ae->elem_count && (uint64_t)vm->nursery_ptr + (uint64_t)_ae->da_bytes + 24u <= (uint64_t)vm->nursery_end"
    );
    for &er in &fused.ext_num_inputs {
        let _ = write!(cond, " && (r{er} < FIRST_TAG_BITS)");
    }
    let _ = writeln!(out, "    {{ ArrTmplEntry *_ae = &vm->arr_tmpls[{tid}u];");
    let _ = writeln!(out, "      if (__builtin_expect({cond}, 1)) {{");
    let _ = writeln!(out, "          uint32_t _da_off = vm->nursery_ptr, _ar_off = _da_off + _ae->da_bytes; vm->nursery_ptr = _ar_off + 24u;");
    let _ = writeln!(out, "          uint8_t *_da = cage + _da_off, *_ar = cage + _ar_off;");
    let _ = writeln!(out, "          uint32_t _cnt = _ae->elem_count;");
    let _ = writeln!(out, "          uint64_t _dw0 = (uint64_t)CELL_DOUBLE_ARRAY | ((uint64_t)_ae->cap << 32), _dw1 = (uint64_t)_cnt;");
    let _ = writeln!(out, "          memcpy(_da, &_dw0, 8); memcpy(_da + 8, &_dw1, 8);");
    let _ = writeln!(out, "          if (_cnt > 0u) memcpy(_da + 16, _ae->doubles, (size_t)_cnt * 8u);");
    let _ = writeln!(out, "          uint64_t _aw0 = (uint64_t)CELL_ARRAY | ((uint64_t)_cnt << 32), _aw1 = (uint64_t)vm->array_proto | ((uint64_t)_da_off << 32), _aw2 = (uint64_t)vm->empty_shape_id << 32;");
    let _ = writeln!(out, "          memcpy(_ar, &_aw0, 8); memcpy(_ar + 8, &_aw1, 8); memcpy(_ar + 16, &_aw2, 8);");
    let mut put_idx = 0usize;
    for j in (fused.start_idx + 1)..fused.end_idx {
        if put_idx < fused.puts.len() && fused.puts[put_idx].0 == j {
            let (_, ci, val) = fused.puts[put_idx];
            put_idx += 1;
            let _ = writeln!(out, "          {{ double _dv = u64_to_f64(r{val}); memcpy(_da + 16 + (size_t){ci}u * 8u, &_dv, 8); }}");
        } else {
            emit_fused_pure_op(out, view, fa.insts[j].op);
        }
    }
    let _ = writeln!(out, "          r{dst} = PTAG_OBJECT | (uint64_t)_ar_off;");
    let _ = writeln!(out, "      }} else {{");
}

fn emit_fused_pure_op(out: &mut String, view: &ModuleView<'_>, op: DecodedOp) {
    match op {
        DecodedOp::LoadZero(d) => { let _ = writeln!(out, "          r{d} = UINT64_C(0);"); }
        DecodedOp::LoadI8 { dst, imm } => {
            let bits = canonical_f64_bits(imm as f64);
            let _ = writeln!(out, "          r{dst} = UINT64_C(0x{bits:016x});");
        }
        DecodedOp::LoadI32 { dst, imm } => {
            let bits = canonical_f64_bits(imm as f64);
            let _ = writeln!(out, "          r{dst} = UINT64_C(0x{bits:016x});");
        }
        DecodedOp::LoadConstF64 { dst, idx } => {
            let bits = canonical_f64_bits(view.const_f64(idx).unwrap_or(f64::NAN));
            let _ = writeln!(out, "          r{dst} = UINT64_C(0x{bits:016x});");
        }
        DecodedOp::LoadUndef(d) => { let _ = writeln!(out, "          r{d} = ETAG_UNDEFINED;"); }
        DecodedOp::LoadNull(d) => { let _ = writeln!(out, "          r{d} = ETAG_NULL;"); }
        DecodedOp::LoadTrue(d) => { let _ = writeln!(out, "          r{d} = ETAG_TRUE;"); }
        DecodedOp::LoadFalse(d) => { let _ = writeln!(out, "          r{d} = ETAG_FALSE;"); }
        DecodedOp::Mov { dst, src } => { let _ = writeln!(out, "          r{dst} = r{src};"); }
        DecodedOp::AddI8N { dst, src, imm } => {
            let _ = writeln!(out, "          r{dst} = f64_to_u64(u64_to_f64(r{src}) + (double)({imm}));");
        }
        DecodedOp::BitAndI8N { dst, src, imm } => {
            let _ = writeln!(out, "          r{dst} = f64_to_u64((double)(js_to_i32(u64_to_f64(r{src})) & ({imm})));");
        }
        DecodedOp::Add { dst, a, b } | DecodedOp::AddN { dst, a, b } => {
            let _ = writeln!(out, "          r{dst} = f64_to_u64(u64_to_f64(r{a}) + u64_to_f64(r{b}));");
        }
        DecodedOp::Sub { dst, a, b } | DecodedOp::SubN { dst, a, b } => {
            let _ = writeln!(out, "          r{dst} = f64_to_u64(u64_to_f64(r{a}) - u64_to_f64(r{b}));");
        }
        DecodedOp::Mul { dst, a, b } | DecodedOp::MulN { dst, a, b } => {
            let _ = writeln!(out, "          r{dst} = f64_to_u64(u64_to_f64(r{a}) * u64_to_f64(r{b}));");
        }
        DecodedOp::Neg { dst, src } => {
            let _ = writeln!(out, "          r{dst} = f64_to_u64(-u64_to_f64(r{src}));");
        }
        DecodedOp::BitAnd { dst, a, b } => {
            let _ = writeln!(out, "          r{dst} = f64_to_u64((double)(js_to_i32(u64_to_f64(r{a})) & js_to_i32(u64_to_f64(r{b}))));");
        }
        DecodedOp::BitOr { dst, a, b } => {
            let _ = writeln!(out, "          r{dst} = f64_to_u64((double)(js_to_i32(u64_to_f64(r{a})) | js_to_i32(u64_to_f64(r{b}))));");
        }
        DecodedOp::BitXor { dst, a, b } => {
            let _ = writeln!(out, "          r{dst} = f64_to_u64((double)(js_to_i32(u64_to_f64(r{a})) ^ js_to_i32(u64_to_f64(r{b}))));");
        }
        DecodedOp::BitNot { dst, src } => {
            let _ = writeln!(out, "          r{dst} = f64_to_u64((double)(~js_to_i32(u64_to_f64(r{src}))));");
        }
        DecodedOp::Shl { dst, a, b } => {
            let _ = writeln!(out, "          r{dst} = f64_to_u64((double)(int32_t)((uint32_t)js_to_i32(u64_to_f64(r{a})) << ((uint32_t)js_to_i32(u64_to_f64(r{b})) & 31u)));");
        }
        DecodedOp::Shr { dst, a, b } => {
            let _ = writeln!(out, "          r{dst} = f64_to_u64((double)(js_to_i32(u64_to_f64(r{a})) >> ((uint32_t)js_to_i32(u64_to_f64(r{b})) & 31u)));");
        }
        DecodedOp::UShr { dst, a, b } => {
            let _ = writeln!(out, "          r{dst} = f64_to_u64((double)(((uint32_t)js_to_i32(u64_to_f64(r{a}))) >> ((uint32_t)js_to_i32(u64_to_f64(r{b})) & 31u)));");
        }
        _ => unreachable!("unexpected fused pure op: {op:?}"),
    }
}

/// Emit the fast arm of a dead `(a + b).length` peephole (caller emits `else { Add; GetLength; }`).
pub fn emit_dead_concat_len_fast(out: &mut String, dcl: DeadConcatLen) {
    let DeadConcatLen { a, b, dst } = dcl;
    let _ = writeln!(out, "    {{ int _dcl_ok = 0;");
    let _ = writeln!(out, "      if (__builtin_expect(((r{a} & PTAG_MASK) == PTAG_STRING) & ((r{b} & PTAG_MASK) == PTAG_STRING), 1)) {{");
    let _ = writeln!(out, "          uint32_t _la, _lb; memcpy(&_la, cage + (uint32_t)r{a} + 4, 4); memcpy(&_lb, cage + (uint32_t)r{b} + 4, 4);");
    let _ = writeln!(out, "          uint64_t _tot = (uint64_t)_la + (uint64_t)_lb;");
    let _ = writeln!(out, "          if (__builtin_expect(_tot <= 65536u && (uint64_t)vm->nursery_ptr + _tot * 2u + 32u <= (uint64_t)vm->nursery_end, 1)) {{");
    let _ = writeln!(out, "              r{dst} = f64_to_u64((double)_tot); _dcl_ok = 1;");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }}");
    let _ = writeln!(out, "      if (__builtin_expect(!_dcl_ok, 0)) {{");
}

/// Emit the fast arm of a fused 3-part inline 1-byte string concatenation `a + b + c`
/// (`c != t1` guaranteed; caller emits fallback `Add(t1, a, b); Add(dst, t1, c);`).
pub fn emit_fused_concat3_fast(out: &mut String, fc: FusedConcat3) {
    let FusedConcat3 { a, b, c, dst } = fc;
    let _ = writeln!(out, "    {{ int _fc3_ok = 0;");
    let _ = writeln!(out, "      if (__builtin_expect(!vm->gc_stress && ((r{a} & PTAG_MASK) == PTAG_STRING) & ((r{b} & PTAG_MASK) == PTAG_STRING) & ((r{c} & PTAG_MASK) == PTAG_STRING), 1)) {{");
    let _ = writeln!(out, "          const uint8_t *_sa = cage + (uint32_t)r{a}, *_sb = cage + (uint32_t)r{b}, *_sc = cage + (uint32_t)r{c};");
    let _ = writeln!(out, "          uint32_t _ma, _mb, _mc; memcpy(&_ma, _sa, 4); memcpy(&_mb, _sb, 4); memcpy(&_mc, _sc, 4);");
    let _ = writeln!(out, "          if (__builtin_expect(((_ma & 0x05ffu) == CELL_STRING_INLINE) & ((_mb & 0x05ffu) == CELL_STRING_INLINE) & ((_mc & 0x05ffu) == CELL_STRING_INLINE), 1)) {{");
    let _ = writeln!(out, "              uint32_t _la, _lb, _lc; memcpy(&_la, _sa + 12, 4); memcpy(&_lb, _sb + 12, 4); memcpy(&_lc, _sc + 12, 4);");
    let _ = writeln!(out, "              uint32_t _tot = _la + _lb + _lc;");
    let _ = writeln!(out, "              uint32_t _sz = (16u + _tot + 7u) & ~7u;");
    let _ = writeln!(out, "              if (__builtin_expect(_tot <= 128u && (uint64_t)vm->nursery_ptr + (uint64_t)_sz <= (uint64_t)vm->nursery_end, 1)) {{");
    let _ = writeln!(out, "                  uint32_t _off = vm->nursery_ptr; vm->nursery_ptr = _off + _sz;");
    let _ = writeln!(out, "                  uint8_t *_p = cage + _off;");
    let _ = writeln!(out, "                  uint32_t _hdr = CELL_STRING_INLINE, _z = 0u;");
    let _ = writeln!(out, "                  memcpy(_p, &_hdr, 4); memcpy(_p + 4, &_tot, 4); memcpy(_p + 8, &_z, 4); memcpy(_p + 12, &_tot, 4);");
    let _ = writeln!(out, "                  if (_la) memcpy(_p + 16, _sa + 16, _la);");
    let _ = writeln!(out, "                  if (_lb) memcpy(_p + 16 + _la, _sb + 16, _lb);");
    let _ = writeln!(out, "                  if (_lc) memcpy(_p + 16 + _la + _lb, _sc + 16, _lc);");
    let _ = writeln!(out, "                  r{dst} = PTAG_STRING | (uint64_t)_off; _fc3_ok = 1;");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "      }}");
    let _ = writeln!(out, "      if (__builtin_expect(!_fc3_ok, 0)) {{");
}
