//! Counted hot-loop detection and fuel-chunked vectorizable/unboxed C11 emission.
//!
//! @ref LLP 0004#settled-decisions-post-blind-panel — sound fuel-chunked hot-loop specialization

use crate::analyze::{CountedLoop, DecodedOp, Inst, RegSet};
use ibex_bc::ModuleView;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// Scan a function's decoded instructions for single-block counted loops ending in `IncAndJLessN`
/// that can be safely specialized into fuel-chunked vectorized or unboxed native C loops.
pub fn detect_counted_loops(
    insts: &[Inst],
    label_pcs: &mut BTreeSet<usize>,
) -> BTreeMap<usize, CountedLoop> {
    let mut out = BTreeMap::new();
    let mut pc_to_idx = BTreeMap::new();
    for (idx, inst) in insts.iter().enumerate() {
        pc_to_idx.insert(inst.pc, idx);
    }

    for (inc_idx, inst) in insts.iter().enumerate() {
        // Pattern 1b: top-tested `for (let i = 0; i < obj.length; i++) acc += obj[i]` loop:
        //   GetLength rb, obj
        //   JLess/JLessN ra, rb, -> body_pc
        //   Jmp/Jmp32 -> exit_pc
        //   body_pc: GetByVal elem, obj, ra
        //   Add/AddN acc, acc, elem
        //   AddI8N ra, ra, 1
        //   Jmp/Jmp32 -> loop_top
        if let DecodedOp::Jmp { target } | DecodedOp::Jmp32 { target } = inst.op
            && target < inst.pc
            && let Some(&top_idx) = pc_to_idx.get(&target)
            && inc_idx >= top_idx + 5
        {
            let full = &insts[top_idx..inc_idx];
            if let DecodedOp::GetLength { dst: rb, obj: len_obj } = full[0].op
                && let DecodedOp::JLess { a: ra, b: rb2, target: body_pc }
                | DecodedOp::JLessN { a: ra, b: rb2, target: body_pc } = full[1].op
                && rb2 == rb
                && body_pc == full[3].pc
                && let DecodedOp::Jmp { target: exit_pc } | DecodedOp::Jmp32 { target: exit_pc } =
                    full[2].op
                && pc_to_idx.contains_key(&exit_pc)
                && let DecodedOp::AddI8N { dst: ra3, src: ra4, imm: 1 } = full[full.len() - 1].op
                && ra3 == ra
                && ra4 == ra
                && ra != rb
                && len_obj != ra
                && len_obj != rb
                && label_pcs.range((target + 1)..=inst.pc).all(|&p| p == body_pc)
            {
                let inner = &full[3..full.len() - 1];
                if inner.len() == 2
                    && let DecodedOp::GetByVal { dst: elem, obj: obj2, key: ra2 } = inner[0].op
                    && obj2 == len_obj
                    && ra2 == ra
                    && let DecodedOp::Add { dst: acc, a, b } | DecodedOp::AddN { dst: acc, a, b } =
                        inner[1].op
                    && ((a == acc && b == elem) || (a == elem && b == acc))
                    && len_obj != acc
                    && len_obj != elem
                    && acc != ra
                    && acc != rb
                    && acc != elem
                    && ra != elem
                {
                    label_pcs.insert(exit_pc);
                    out.insert(
                        target,
                        CountedLoop::Uint8Sum {
                            loop_top: target,
                            after_pc: exit_pc,
                            obj: len_obj,
                            ra,
                            rb,
                            acc,
                            elem,
                            top_tested: true,
                        },
                    );
                    continue;
                }
                if let Some(tnl) = analyze_typed_numeric_loop(
                    inner,
                    target,
                    inc_idx,
                    exit_pc,
                    ra,
                    rb,
                    true,
                    false,
                    Some(len_obj),
                ) {
                    label_pcs.insert(exit_pc);
                    for bi in inner {
                        if matches!(bi.op, DecodedOp::GetByVal { .. } | DecodedOp::PutByVal { .. }) {
                            label_pcs.insert(bi.pc);
                        }
                    }
                    out.insert(target, tnl);
                    continue;
                }
            }
        }
        let (ra, rb, target, inc_at_backedge, is_le) = match inst.op {
            DecodedOp::IncAndJLessN { ra, rb, target } => (ra, rb, target, true, false),
            DecodedOp::JLessN { a, b, target } => (a, b, target, false, false),
            DecodedOp::JLeN { a, b, target } => (a, b, target, false, true),
            _ => continue,
        };
        if target >= inst.pc || ra == rb {
            continue;
        }
        let Some(&top_idx) = pc_to_idx.get(&target) else {
            continue;
        };
        let after_pc = inst.pc + inst.len;
        let body = &insts[top_idx..inc_idx];
        if body.is_empty() {
            continue;
        }
        // Check for hoisted 1-byte string `charCodeAt(i)` loops (which may have an internal
        // conditional skip jumping directly to `inst.pc`, e.g. `if (s.charCodeAt(i) === 10) c++`).
        if inc_at_backedge {
            let has_non_inc_label = label_pcs.range((target + 1)..inst.pc).next().is_some();
            if let Some(sbl) = crate::loop_opt_str::analyze_string_byte_loop(
                body,
                target,
                inst.pc,
                after_pc,
                ra,
                rb,
                has_non_inc_label,
            ) {
                out.insert(target, sbl);
                continue;
            }
        }
        // Require no internal jump/handler target inside (target ..= inst.pc].
        if label_pcs.range((target + 1)..=inst.pc).next().is_some() {
            continue;
        }

        if inc_at_backedge {
            // Pattern 1: Uint8Array accumulation loop (`j7-u8-16m`):
            //   GetByVal elem, obj, ra
            //   Add/AddN acc, acc, elem (or acc, elem, acc)
            //   IncAndJLessN ra, rb, -> target
            if body.len() == 2
                && let DecodedOp::GetByVal { dst: elem, obj, key } = body[0].op
                && key == ra
                && let DecodedOp::Add { dst: acc, a, b } | DecodedOp::AddN { dst: acc, a, b } =
                    body[1].op
                && ((a == acc && b == elem) || (a == elem && b == acc))
                && obj != ra
                && obj != rb
                && obj != acc
                && obj != elem
                && acc != ra
                && acc != rb
                && acc != elem
                && elem != ra
                && elem != rb
            {
                label_pcs.insert(after_pc);
                out.insert(
                    target,
                    CountedLoop::Uint8Sum {
                        loop_top: target,
                        after_pc,
                        obj,
                        ra,
                        rb,
                        acc,
                        elem,
                        top_tested: false,
                    },
                );
                continue;
            }

            // Pattern 2: Pure single-block numeric loop (`m-loop`, tight numeric kernels).
            if let Some(pure) = analyze_pure_numeric_loop(body, target, inc_idx, after_pc, ra, rb) {
                label_pcs.insert(after_pc);
                out.insert(target, pure);
                continue;
            }

            // Pattern 3: Read-only dense array + GetById PIC numeric reduction loop (`j1-*`).
            if let Some(dar) = analyze_dense_array_read_loop(body, target, inc_idx, ra, rb) {
                out.insert(target, dar);
                continue;
            }

            // Pattern 3b: Single-block counted loop calling an invariant pure-numeric leaf
            // (`Call0..3` or `CallProp0`, e.g. `m-call0`, `m-call1`, `m-call3`, `m-call-method`).
            if let Some(cll) =
                crate::loop_opt_call::analyze_call_leaf_loop(body, target, inc_idx, ra, rb)
            {
                out.insert(target, cll);
                continue;
            }
        }

        // Pattern 4: TypedArray / PackedDoubles read+write unboxed numeric/bitwise loop
        // (supports IncAndJLessN, JLessN, and JLeN backedges + arbitrary numeric indices).
        if let Some(tnl) =
            analyze_typed_numeric_loop(body, target, inc_idx, after_pc, ra, rb, inc_at_backedge, is_le, None)
        {
            label_pcs.insert(after_pc);
            for bi in body {
                if matches!(bi.op, DecodedOp::GetByVal { .. } | DecodedOp::PutByVal { .. }) {
                    label_pcs.insert(bi.pc);
                }
            }
            out.insert(target, tnl);
        }
    }

    out
}

fn analyze_dense_array_read_loop(
    body: &[Inst],
    loop_top: usize,
    inc_idx: usize,
    ra: u8,
    rb: u8,
) -> Option<CountedLoop> {
    if body.len() > 32 {
        return None;
    }
    let mut arr_reg: Option<u8> = None;
    let mut elem_regs = BTreeSet::new();
    let mut written_nums = BTreeSet::new();
    let mut live_in_nums = BTreeSet::new();
    let mut all_num_regs = BTreeSet::new();
    let mut has_get_by_id = false;

    for inst in body {
        match inst.op {
            DecodedOp::GetByVal { dst, obj, key } => {
                if key != ra || obj == ra || obj == rb || dst == ra || dst == rb || dst == obj {
                    return None;
                }
                if let Some(prev) = arr_reg {
                    if prev != obj {
                        return None;
                    }
                } else {
                    arr_reg = Some(obj);
                }
                if written_nums.contains(&dst) || live_in_nums.contains(&dst) {
                    return None;
                }
                elem_regs.insert(dst);
            }
            DecodedOp::GetById { dst, obj, .. } => {
                if !elem_regs.contains(&obj) || dst == ra || dst == rb || Some(dst) == arr_reg {
                    return None;
                }
                if elem_regs.contains(&dst) {
                    return None;
                }
                has_get_by_id = true;
                written_nums.insert(dst);
                all_num_regs.insert(dst);
            }
            DecodedOp::Mov { dst, src } => {
                if elem_regs.contains(&src)
                    || elem_regs.contains(&dst)
                    || dst == ra
                    || dst == rb
                    || Some(dst) == arr_reg
                    || Some(src) == arr_reg
                {
                    return None;
                }
                if !written_nums.contains(&src) && src != ra {
                    live_in_nums.insert(src);
                }
                all_num_regs.insert(src);
                written_nums.insert(dst);
                all_num_regs.insert(dst);
            }
            DecodedOp::LoadZero(dst)
            | DecodedOp::LoadI8 { dst, .. }
            | DecodedOp::LoadI32 { dst, .. }
            | DecodedOp::LoadConstF64 { dst, .. } => {
                if elem_regs.contains(&dst) || dst == ra || dst == rb || Some(dst) == arr_reg {
                    return None;
                }
                written_nums.insert(dst);
                all_num_regs.insert(dst);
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
                if elem_regs.contains(&a)
                    || elem_regs.contains(&b)
                    || elem_regs.contains(&dst)
                    || dst == ra
                    || dst == rb
                    || Some(dst) == arr_reg
                    || Some(a) == arr_reg
                    || Some(b) == arr_reg
                {
                    return None;
                }
                if !written_nums.contains(&a) && a != ra {
                    live_in_nums.insert(a);
                }
                if !written_nums.contains(&b) && b != ra {
                    live_in_nums.insert(b);
                }
                all_num_regs.insert(a);
                all_num_regs.insert(b);
                written_nums.insert(dst);
                all_num_regs.insert(dst);
            }
            DecodedOp::Neg { dst, src }
            | DecodedOp::BitNot { dst, src }
            | DecodedOp::AddI8N { dst, src, .. }
            | DecodedOp::BitAndI8N { dst, src, .. }
            | DecodedOp::BitAndU16N { dst, src, .. }
            | DecodedOp::ShlI8 { dst, src, .. }
            | DecodedOp::ShrI8 { dst, src, .. }
            | DecodedOp::UShrI8 { dst, src, .. } => {
                if elem_regs.contains(&src)
                    || elem_regs.contains(&dst)
                    || dst == ra
                    || dst == rb
                    || Some(dst) == arr_reg
                    || Some(src) == arr_reg
                {
                    return None;
                }
                if !written_nums.contains(&src) && src != ra {
                    live_in_nums.insert(src);
                }
                all_num_regs.insert(src);
                written_nums.insert(dst);
                all_num_regs.insert(dst);
            }
            _ => return None,
        }
    }

    let arr = arr_reg?;
    if !has_get_by_id || live_in_nums.contains(&arr) || written_nums.contains(&arr) {
        return None;
    }
    let carried_nums: Vec<u8> = written_nums.intersection(&live_in_nums).copied().collect();
    Some(CountedLoop::DenseArrayReadLoop {
        loop_top,
        inc_idx,
        ra,
        rb,
        arr,
        elem_regs: elem_regs.into_iter().collect(),
        live_in_nums: live_in_nums.into_iter().collect(),
        carried_nums,
        all_num_regs: all_num_regs.into_iter().collect(),
    })
}

fn analyze_pure_numeric_loop(
    body: &[Inst],
    loop_top: usize,
    inc_idx: usize,
    after_pc: usize,
    ra: u8,
    rb: u8,
) -> Option<CountedLoop> {
    let mut written = BTreeSet::new();
    let mut live_in = BTreeSet::new();
    let mut all_regs = BTreeSet::new();
    let mut ra_add1_count: u32 = 0;
    let mut ra_simple = true;
    let mut rb_written = false;

    let note_read = |r: u8, written: &BTreeSet<u8>, live_in: &mut BTreeSet<u8>, all: &mut BTreeSet<u8>| {
        all.insert(r);
        if !written.contains(&r) {
            live_in.insert(r);
        }
    };

    for inst in body {
        match inst.op {
            DecodedOp::Mov { dst, src } => {
                note_read(src, &written, &mut live_in, &mut all_regs);
                if dst == ra { ra_simple = false; }
                if dst == rb { rb_written = true; }
                written.insert(dst);
                all_regs.insert(dst);
            }
            DecodedOp::LoadZero(dst)
            | DecodedOp::LoadI8 { dst, .. }
            | DecodedOp::LoadI32 { dst, .. }
            | DecodedOp::LoadConstF64 { dst, .. } => {
                if dst == ra { ra_simple = false; }
                if dst == rb { rb_written = true; }
                written.insert(dst);
                all_regs.insert(dst);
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
                note_read(a, &written, &mut live_in, &mut all_regs);
                note_read(b, &written, &mut live_in, &mut all_regs);
                if dst == ra { ra_simple = false; }
                if dst == rb { rb_written = true; }
                written.insert(dst);
                all_regs.insert(dst);
            }
            DecodedOp::Neg { dst, src }
            | DecodedOp::BitNot { dst, src }
            | DecodedOp::BitAndI8N { dst, src, .. }
            | DecodedOp::BitAndU16N { dst, src, .. }
            | DecodedOp::ShlI8 { dst, src, .. }
            | DecodedOp::ShrI8 { dst, src, .. }
            | DecodedOp::UShrI8 { dst, src, .. } => {
                note_read(src, &written, &mut live_in, &mut all_regs);
                if dst == ra { ra_simple = false; }
                if dst == rb { rb_written = true; }
                written.insert(dst);
                all_regs.insert(dst);
            }
            DecodedOp::AddI8N { dst, src, imm } => {
                note_read(src, &written, &mut live_in, &mut all_regs);
                if dst == ra {
                    if src == ra && imm == 1 {
                        ra_add1_count += 1;
                    } else {
                        ra_simple = false;
                    }
                }
                if dst == rb { rb_written = true; }
                written.insert(dst);
                all_regs.insert(dst);
            }
            _ => return None,
        }
    }

    live_in.insert(ra);
    live_in.insert(rb);
    written.insert(ra);
    all_regs.insert(ra);
    all_regs.insert(rb);

    let step = if ra_simple && !rb_written {
        Some(ra_add1_count + 1)
    } else {
        None
    };

    Some(CountedLoop::PureNumeric {
        loop_top,
        inc_idx,
        after_pc,
        ra,
        rb,
        step,
        live_in: live_in.into_iter().collect(),
        written: written.into_iter().collect(),
        all_regs: all_regs.into_iter().collect(),
    })
}

#[allow(clippy::too_many_arguments)]
fn analyze_typed_numeric_loop(
    body: &[Inst],
    loop_top: usize,
    back_idx: usize,
    after_pc: usize,
    ra: u8,
    rb: u8,
    inc_at_backedge: bool,
    is_le: bool,
    top_tested_len_obj: Option<u8>,
) -> Option<CountedLoop> {
    if body.is_empty() || body.len() > 64 {
        return None;
    }
    let mut arr_map: BTreeMap<u8, bool> = BTreeMap::new();
    let mut written = BTreeSet::new();
    let mut live_in = BTreeSet::new();
    let mut all_nums = BTreeSet::new();

    for inst in body {
        match inst.op {
            DecodedOp::GetByVal { obj, .. } => {
                arr_map.entry(obj).or_insert(false);
            }
            DecodedOp::PutByVal { obj, .. } => {
                arr_map.insert(obj, true);
            }
            _ => {}
        }
    }
    if let Some(len_obj) = top_tested_len_obj {
        arr_map.entry(len_obj).or_insert(false);
    }
    if arr_map.is_empty() || arr_map.len() > 4 || arr_map.contains_key(&ra) || arr_map.contains_key(&rb) {
        return None;
    }

    let note_read = |r: u8, arr_map: &BTreeMap<u8, bool>, written: &BTreeSet<u8>, live_in: &mut BTreeSet<u8>, all: &mut BTreeSet<u8>| -> bool {
        if arr_map.contains_key(&r) {
            return false;
        }
        all.insert(r);
        if !written.contains(&r) {
            live_in.insert(r);
        }
        true
    };
    let note_write = |r: u8, arr_map: &BTreeMap<u8, bool>, written: &mut BTreeSet<u8>, all: &mut BTreeSet<u8>| -> bool {
        if arr_map.contains_key(&r) {
            return false;
        }
        written.insert(r);
        all.insert(r);
        true
    };

    let mut math_calls: Vec<crate::analyze::HoistedMathCall> = Vec::new();
    let mut pending_math: BTreeMap<u8, (u16, u16, u16)> = BTreeMap::new();
    let mut idx = 0usize;
    while idx < body.len() {
        let inst = &body[idx];
        match inst.op {
            DecodedOp::GetGlobalById { dst: r_m, ic: ic_g, .. } if idx + 1 < body.len() => {
                if let DecodedOp::GetById { dst: r_fn, obj, atom: atom_p, ic: ic_p } = body[idx + 1].op
                    && obj == r_m
                    && r_m == r_fn.wrapping_add(1)
                    && !arr_map.contains_key(&r_m)
                    && !arr_map.contains_key(&r_fn)
                    && r_m != ra
                    && (top_tested_len_obj.is_some() || r_m != rb)
                    && r_fn != ra
                    && (top_tested_len_obj.is_some() || r_fn != rb)
                {
                    pending_math.insert(r_fn, (u16::from(ic_g), u16::from(ic_p), atom_p));
                    idx += 2;
                    continue;
                }
                return None;
            }
            DecodedOp::Call { dst, base, argc } if argc == 1 || argc == 2 => {
                let (ic_g, ic_p, atom_p) = pending_math.remove(&base)?;
                let arg0 = base.wrapping_add(2);
                if !note_read(arg0, &arr_map, &written, &mut live_in, &mut all_nums) {
                    return None;
                }
                if argc == 2 {
                    let arg1 = base.wrapping_add(3);
                    if !note_read(arg1, &arr_map, &written, &mut live_in, &mut all_nums) {
                        return None;
                    }
                }
                if !note_write(dst, &arr_map, &mut written, &mut all_nums) {
                    return None;
                }
                math_calls.push(crate::analyze::HoistedMathCall {
                    call_pc: inst.pc,
                    ic_g,
                    ic_p,
                    atom_p,
                    base,
                    dst,
                    argc,
                });
            }
            DecodedOp::GetByVal { dst, obj: _, key } => {
                if !note_read(key, &arr_map, &written, &mut live_in, &mut all_nums)
                    || !note_write(dst, &arr_map, &mut written, &mut all_nums)
                {
                    return None;
                }
            }
            DecodedOp::PutByVal { obj: _, key, val } => {
                if !note_read(key, &arr_map, &written, &mut live_in, &mut all_nums)
                    || !note_read(val, &arr_map, &written, &mut live_in, &mut all_nums)
                {
                    return None;
                }
            }
            DecodedOp::Mov { dst, src } => {
                if !note_read(src, &arr_map, &written, &mut live_in, &mut all_nums)
                    || !note_write(dst, &arr_map, &mut written, &mut all_nums)
                {
                    return None;
                }
            }
            DecodedOp::LoadZero(dst)
            | DecodedOp::LoadI8 { dst, .. }
            | DecodedOp::LoadI32 { dst, .. }
            | DecodedOp::LoadConstF64 { dst, .. } => {
                if !note_write(dst, &arr_map, &mut written, &mut all_nums) {
                    return None;
                }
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
                if !note_read(a, &arr_map, &written, &mut live_in, &mut all_nums)
                    || !note_read(b, &arr_map, &written, &mut live_in, &mut all_nums)
                    || !note_write(dst, &arr_map, &mut written, &mut all_nums)
                {
                    return None;
                }
            }
            DecodedOp::Neg { dst, src }
            | DecodedOp::BitNot { dst, src }
            | DecodedOp::AddI8N { dst, src, .. }
            | DecodedOp::BitAndI8N { dst, src, .. }
            | DecodedOp::BitAndU16N { dst, src, .. }
            | DecodedOp::ShlI8 { dst, src, .. }
            | DecodedOp::ShrI8 { dst, src, .. }
            | DecodedOp::UShrI8 { dst, src, .. } => {
                if !note_read(src, &arr_map, &written, &mut live_in, &mut all_nums)
                    || !note_write(dst, &arr_map, &mut written, &mut all_nums)
                {
                    return None;
                }
            }
            _ => return None,
        }
        idx += 1;
    }
    if !pending_math.is_empty() {
        return None;
    }

    if top_tested_len_obj.is_some() && live_in.contains(&rb) {
        return None;
    }
    live_in.insert(ra);
    if top_tested_len_obj.is_none() {
        live_in.insert(rb);
        all_nums.insert(rb);
    }
    if inc_at_backedge {
        written.insert(ra);
    }
    all_nums.insert(ra);

    Some(CountedLoop::TypedNumericLoop {
        loop_top,
        back_idx,
        after_pc,
        ra,
        rb,
        inc_at_backedge,
        is_le,
        top_tested_len_obj,
        arr_regs: arr_map.into_iter().collect(),
        live_in_nums: live_in.into_iter().collect(),
        written_nums: written.into_iter().collect(),
        all_num_regs: all_nums.into_iter().collect(),
        math_calls,
    })
}

/// Emit the guarded specialized fast loop right after `L_pc_{loop_top}:`.
/// If the runtime guard fails, execution falls through seamlessly to the generic bytecode C body!
#[allow(clippy::too_many_arguments)]
pub fn emit_counted_loop(
    out: &mut String,
    view: &ModuleView<'_>,
    insts: &[Inst],
    cl: &CountedLoop,
    live_at_loop_top: RegSet,
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
    num_leaves: &[(u32, u16, Option<u64>)],
) {
    match *cl {
        CountedLoop::Uint8Sum {
            loop_top,
            after_pc,
            obj,
            ra,
            rb,
            acc,
            elem,
            top_tested,
        } => {
            crate::loop_opt_typed::emit_typed_sum_loop(
                out,
                loop_top,
                after_pc,
                obj,
                ra,
                rb,
                acc,
                elem,
                top_tested,
                live_at_loop_top,
                nregs,
                frame_backed,
                prefix,
            );
        }
        CountedLoop::PureNumeric {
            loop_top,
            inc_idx,
            after_pc,
            ra,
            rb,
            step,
            ref live_in,
            ref written,
            ref all_regs,
        } => {
            let top_idx = insts.iter().position(|i| i.pc == loop_top).unwrap();
            let body = &insts[top_idx..inc_idx];
            emit_pure_numeric_loop(
                out,
                view,
                body,
                loop_top,
                after_pc,
                ra,
                rb,
                step,
                live_in,
                written,
                all_regs,
                live_at_loop_top,
                nregs,
                frame_backed,
                prefix,
            );
        }
        CountedLoop::DenseArrayReadLoop {
            loop_top,
            inc_idx,
            ra,
            rb,
            arr,
            ref elem_regs,
            ref live_in_nums,
            ref carried_nums,
            ref all_num_regs,
        } => {
            let top_idx = insts.iter().position(|i| i.pc == loop_top).unwrap();
            let body = &insts[top_idx..inc_idx];
            emit_dense_array_read_loop(
                out,
                view,
                body,
                loop_top,
                ra,
                rb,
                arr,
                elem_regs,
                live_in_nums,
                carried_nums,
                all_num_regs,
                live_at_loop_top,
                nregs,
                frame_backed,
                prefix,
            );
        }
        CountedLoop::TypedNumericLoop {
            loop_top,
            back_idx,
            after_pc,
            ra,
            rb,
            inc_at_backedge,
            is_le,
            top_tested_len_obj,
            ref arr_regs,
            ref live_in_nums,
            ref written_nums,
            ref all_num_regs,
            ref math_calls,
        } => {
            let top_idx = insts.iter().position(|i| i.pc == loop_top).unwrap();
            let body = if top_tested_len_obj.is_some() {
                &insts[(top_idx + 3)..(back_idx - 1)]
            } else {
                &insts[top_idx..back_idx]
            };
            crate::loop_opt_typed::emit_typed_numeric_loop(
                out,
                view,
                body,
                loop_top,
                after_pc,
                ra,
                rb,
                inc_at_backedge,
                is_le,
                top_tested_len_obj,
                arr_regs,
                live_in_nums,
                written_nums,
                all_num_regs,
                math_calls,
                live_at_loop_top,
                nregs,
                frame_backed,
                prefix,
            );
        }
        CountedLoop::CallLeafLoop {
            loop_top,
            inc_idx,
            ra,
            rb,
            call,
            ref live_in_nums,
            ref carried_nums,
            ref all_num_regs,
        } => {
            crate::loop_opt_call::emit_call_leaf_loop(
                out,
                view,
                insts,
                loop_top,
                inc_idx,
                ra,
                rb,
                call,
                live_in_nums,
                carried_nums,
                all_num_regs,
                live_at_loop_top,
                prefix,
                num_leaves,
            );
        }
        CountedLoop::StringByteLoop {
            loop_top,
            ra,
            rb,
            str_reg,
            acc,
            ic,
            kind,
            ..
        } => {
            crate::loop_opt_str::emit_string_byte_loop(
                out,
                loop_top,
                ra,
                rb,
                str_reg,
                acc,
                ic,
                kind,
                live_at_loop_top,
                nregs,
                frame_backed,
                prefix,
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_dense_array_read_loop(
    out: &mut String,
    view: &ModuleView<'_>,
    body: &[Inst],
    loop_top: usize,
    ra: u8,
    rb: u8,
    arr: u8,
    elem_regs: &[u8],
    live_in_nums: &[u8],
    carried_nums: &[u8],
    all_num_regs: &[u8],
    live_at_loop_top: RegSet,
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
) {
    // Soundness guard for exception handlers (`try`/`catch` enclosing the loop):
    // If any non-carried written register (including `elem_regs`) is live at `loop_top`
    // (e.g. observable by a `catch` handler if a subsequent iteration throws on replay),
    // skip the specialized fast loop rather than dropping its committed write on bailout.
    for &er in elem_regs {
        if live_at_loop_top.contains(er) {
            return;
        }
    }
    for &r in all_num_regs {
        if r != ra && r != rb && !live_in_nums.contains(&r) && live_at_loop_top.contains(r) {
            return;
        }
    }

    let mut guard = format!(
        "((r{arr} & PTAG_MASK) == PTAG_OBJECT) & (r{ra} < FIRST_TAG_BITS) & (r{rb} < FIRST_TAG_BITS)"
    );
    for &r in live_in_nums {
        if r != ra && r != rb {
            let _ = write!(guard, " & (r{r} < FIRST_TAG_BITS)");
        }
    }
    let _ = writeln!(out, "    if (__builtin_expect({guard}, 1)) {{");
    let _ = writeln!(out, "        const uint8_t *_ao = cage + (uint32_t)r{arr};");
    let _ = writeln!(out, "        uint32_t _am; memcpy(&_am, _ao, 4);");
    let _ = writeln!(
        out,
        "        if (__builtin_expect((_am & 0xffu) == CELL_ARRAY && ((_am >> 16) == 1u || (_am >> 16) == 2u), 1)) {{"
    );
    let _ = writeln!(
        out,
        "            double _di = u64_to_f64(r{ra}), _dlim = u64_to_f64(r{rb});"
    );
    let _ = writeln!(
        out,
        "            if (__builtin_expect(_di >= 0.0 && _di <= 2147483646.0 && _dlim >= 0.0 && _dlim <= 2147483647.0 && r{ra} != UINT64_C(0x8000000000000000), 1)) {{"
    );
    let _ = writeln!(
        out,
        "                uint32_t _i = (uint32_t)_di, _lim = (uint32_t)_dlim, _alen, _st_off;"
    );
    let _ = writeln!(
        out,
        "                memcpy(&_alen, _ao + 4, 4); memcpy(&_st_off, _ao + 12, 4);"
    );
    let _ = writeln!(
        out,
        "                if (__builtin_expect(budget > 0u && _st_off != 0u && (double)_i == _di && (double)_lim == _dlim && _i + 1u < _lim && _lim <= _alen, 1)) {{"
    );
    let _ = writeln!(
        out,
        "                    uint32_t _sva_len; memcpy(&_sva_len, cage + _st_off + 8, 4);"
    );
    let _ = writeln!(
        out,
        "                    if (__builtin_expect(_lim <= _sva_len, 1)) {{"
    );
    let _ = writeln!(
        out,
        "                    const uint8_t *_sva_data = cage + _st_off + 16;"
    );
    for &r in all_num_regs {
        if r == ra {
            continue;
        }
        if live_in_nums.contains(&r) {
            let _ = writeln!(out, "                    double _d{r} = u64_to_f64(r{r});");
        } else {
            let _ = writeln!(out, "                    double _d{r} = 0.0;");
        }
    }
    let _ = writeln!(out, "                    int _bailed = 0;");
    let _ = writeln!(out, "                    while (_i + 1u < _lim) {{");
    let _ = writeln!(out, "                        uint32_t _rem = (_lim - 1u) - _i;");
    let _ = writeln!(
        out,
        "                        uint32_t _chunk = _rem < budget ? _rem : budget;"
    );
    let _ = writeln!(out, "                        uint32_t _end = _i + _chunk;");
    let _ = writeln!(out, "                        uint32_t _k = _i;");
    let _ = writeln!(out, "                        for (; _k < _end; _k++) {{");
    let _ = writeln!(out, "                            int32_t _ic = (int32_t)_k;");
    let _ = writeln!(out, "                            (void)_ic;");
    for &r in carried_nums {
        let _ = writeln!(out, "                            double _snap_{r} = _d{r};");
    }
    for &er in elem_regs {
        let _ = writeln!(
            out,
            "                            const uint8_t *_eo_{er} = NULL; uint32_t _esh_{er} = 0u, _eic_{er} = 0u;"
        );
    }
    for inst in body {
        match inst.op {
            DecodedOp::GetByVal { dst, .. } => {
                let _ = writeln!(
                    out,
                    "                            {{ uint32_t _esv; memcpy(&_esv, _sva_data + (size_t)_k * 4u, 4);"
                );
                let _ = writeln!(
                    out,
                    "                              if (__builtin_expect((_esv & STAG_MASK) != STAG_OBJECT, 0)) goto L_dar_bail_{loop_top};"
                );
                let _ = writeln!(
                    out,
                    "                              _eo_{dst} = cage + (_esv & ~7u); uint32_t _em; memcpy(&_em, _eo_{dst}, 4);"
                );
                let _ = writeln!(
                    out,
                    "                              if (__builtin_expect((_em & 0xffu) != CELL_OBJECT, 0)) goto L_dar_bail_{loop_top};"
                );
                let _ = writeln!(
                    out,
                    "                              _eic_{dst} = _em >> 16; memcpy(&_esh_{dst}, _eo_{dst} + 4, 4); }}"
                );
            }
            DecodedOp::GetById { dst, obj, ic, .. } => {
                let _ = writeln!(
                    out,
                    "                            {{ const Pic4 *_p = &ics[{ic}u]; uint32_t _slot;"
                );
                let _ = writeln!(
                    out,
                    "                              if (__builtin_expect(_p->entries[0].shape_id == _esh_{obj} && (_p->entries[0].kind_epoch & 0xffu) == PIC_OWN_INLINE, 1)) {{ _slot = _p->entries[0].slot; }}"
                );
                let _ = writeln!(
                    out,
                    "                              else if (_p->entries[1].shape_id == _esh_{obj} && (_p->entries[1].kind_epoch & 0xffu) == PIC_OWN_INLINE) {{ _slot = _p->entries[1].slot; }}"
                );
                let _ = writeln!(
                    out,
                    "                              else if (_p->entries[2].shape_id == _esh_{obj} && (_p->entries[2].kind_epoch & 0xffu) == PIC_OWN_INLINE) {{ _slot = _p->entries[2].slot; }}"
                );
                let _ = writeln!(
                    out,
                    "                              else if (_p->entries[3].shape_id == _esh_{obj} && (_p->entries[3].kind_epoch & 0xffu) == PIC_OWN_INLINE) {{ _slot = _p->entries[3].slot; }}"
                );
                let _ = writeln!(
                    out,
                    "                              else goto L_dar_bail_{loop_top};"
                );
                let _ = writeln!(
                    out,
                    "                              if (__builtin_expect(_slot >= _eic_{obj}, 0)) goto L_dar_bail_{loop_top};"
                );
                let _ = writeln!(
                    out,
                    "                              uint32_t _psv; memcpy(&_psv, _eo_{obj} + 16 + (size_t)_slot * 4u, 4);"
                );
                let _ = writeln!(
                    out,
                    "                              if (__builtin_expect((_psv & STAG_MASK) == STAG_SMI, 1)) {{ _d{dst} = (double)((int32_t)_psv >> 3); }}"
                );
                let _ = writeln!(
                    out,
                    "                              else if ((_psv & STAG_MASK) == STAG_BOXED_DOUBLE) {{ memcpy(&_d{dst}, cage + (_psv & ~7u) + 8, 8); }}"
                );
                let _ = writeln!(
                    out,
                    "                              else goto L_dar_bail_{loop_top}; }}"
                );
            }
            _ => {
                emit_unboxed_body(
                    out,
                    view,
                    core::slice::from_ref(inst),
                    Some(ra),
                    "                            ",
                );
            }
        }
    }
    let _ = writeln!(out, "                            continue;");
    let _ = writeln!(out, "                        L_dar_bail_{loop_top}: ;");
    for &r in carried_nums {
        let _ = writeln!(out, "                            _d{r} = _snap_{r};");
    }
    let _ = writeln!(out, "                            budget -= (_k - _i);");
    let _ = writeln!(out, "                            _i = _k;");
    let _ = writeln!(out, "                            _bailed = 1;");
    let _ = writeln!(out, "                            break;");
    let _ = writeln!(out, "                        }}");
    let _ = writeln!(out, "                        if (_bailed) break;");
    let _ = writeln!(out, "                        _i = _end;");
    let _ = writeln!(out, "                        budget -= _chunk;");
    let _ = writeln!(
        out,
        "                        if (__builtin_expect(budget == 0u, 0)) {{"
    );
    let _ = writeln!(out, "                            r{ra} = f64_to_u64((double)_i);");
    for &r in carried_nums {
        let _ = writeln!(out, "                            r{r} = f64_to_u64(_d{r});");
    }
    emit_live_spill_line(
        out,
        "                            ",
        live_at_loop_top,
        loop_top,
        nregs,
        frame_backed,
        prefix,
    );
    let _ = writeln!(out, "                            budget = ibex_slow_budget(vm);");
    let _ = writeln!(
        out,
        "                            if (__builtin_expect(budget == 0u, 0)) {{"
    );
    let _ = writeln!(out, "                                vm->paused_regs = fp->regs;");
    let _ = writeln!(out, "                                vm->paused_ics = fm->ics;");
    let _ = writeln!(out, "                                vm->fuel_budget_left = 0u;");
    let _ = writeln!(out, "                                return DISPATCH_BUDGET;");
    let _ = writeln!(out, "                            }}");
    let _ = writeln!(out, "                            cage = vm->cage_base;");
    if !frame_backed {
        for r in live_at_loop_top.iter() {
            let _ = writeln!(out, "                            r{r} = fp->regs[{r}];");
        }
    }
    let _ = writeln!(
        out,
        "                            const uint8_t *_ao2 = cage + (uint32_t)r{arr};"
    );
    let _ = writeln!(
        out,
        "                            memcpy(&_st_off, _ao2 + 12, 4); _sva_data = cage + _st_off + 16;"
    );
    let _ = writeln!(out, "                        }}");
    let _ = writeln!(out, "                    }}");
    // Write back committed state and fall through to general body (either for bailout iter `_k` or final iter `_lim - 1`).
    let _ = writeln!(out, "                    r{ra} = f64_to_u64((double)_i);");
    for &r in carried_nums {
        let _ = writeln!(out, "                    r{r} = f64_to_u64(_d{r});");
    }
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
}

pub(crate) fn emit_live_spill_line(
    out: &mut String,
    ind: &str,
    regs: RegSet,
    pc: usize,
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
) {
    let _ = write!(out, "{ind}{{ uint64_t *_sr = fp->regs; ");
    if !frame_backed {
        for r in regs.iter() {
            let _ = write!(out, "_sr[{r}] = r{r}; ");
        }
    }
    crate::emit::emit_clear_dead(out, "_sr", nregs, regs, prefix);
    let _ = writeln!(out, "vm->fp = fp; vm->cur_ip = fm->code + {pc}u; }}");
}

#[allow(clippy::too_many_arguments)]
fn emit_pure_numeric_loop(
    out: &mut String,
    view: &ModuleView<'_>,
    body: &[Inst],
    loop_top: usize,
    after_pc: usize,
    ra: u8,
    rb: u8,
    step: Option<u32>,
    live_in: &[u8],
    written: &[u8],
    all_regs: &[u8],
    live_at_loop_top: RegSet,
    nregs: usize,
    frame_backed: bool,
    prefix: &str,
) {
    // Guard that every live-in register is a NaN-boxed double (`< FIRST_TAG_BITS`).
    let mut guard = String::new();
    for (idx, &r) in live_in.iter().enumerate() {
        if idx > 0 {
            guard.push_str(" & ");
        }
        let _ = write!(guard, "(r{r} < FIRST_TAG_BITS)");
    }
    let _ = writeln!(out, "    if (__builtin_expect({guard}, 1)) {{");
    for &r in all_regs {
        if live_in.contains(&r) {
            let _ = writeln!(out, "        double _d{r} = u64_to_f64(r{r});");
        } else {
            let _ = writeln!(out, "        double _d{r} = 0.0;");
        }
    }

    if let Some(st) = step {
        // Chunked exact integer-step fast path (eliminates per-iteration `--budget` & float->int on `ra`)!
        let max_lim = 2_147_483_647u32.saturating_sub(st);
        let _ = writeln!(
            out,
            "        if (__builtin_expect(_d{ra} >= 0.0 && _d{ra} <= {max_lim}.0 && _d{rb} >= 0.0 && _d{rb} <= {max_lim}.0 && r{ra} != UINT64_C(0x8000000000000000), 1)) {{"
        );
        let _ = writeln!(
            out,
            "            int32_t _ic = (int32_t)_d{ra}, _ilim = (int32_t)_d{rb};"
        );
        let _ = writeln!(
            out,
            "            if (__builtin_expect(budget > 0u && (double)_ic == _d{ra} && (double)_ilim == _d{rb} && _ic < _ilim, 1)) {{"
        );
        let _ = writeln!(
            out,
            "                uint32_t _total = (((uint32_t)(_ilim - _ic)) + {}u) / {st}u;",
            st - 1
        );
        let _ = writeln!(out, "                uint32_t _rem_be = _total - 1u;");
        if let Some(int_plan) =
            crate::loop_opt_int::analyze_int_pure_loop(view, body, ra, rb, live_in, written)
        {
            crate::loop_opt_int::emit_int_pure_fast_path(
                out,
                view,
                body,
                &int_plan,
                loop_top,
                after_pc,
                ra,
                live_in,
                written,
                all_regs,
                live_at_loop_top,
                nregs,
                frame_backed,
                prefix,
            );
        }
        let _ = writeln!(out, "                while (_rem_be > 0u) {{");
        let _ = writeln!(out, "                    uint32_t _chunk = _rem_be < budget ? _rem_be : budget;");
        let _ = writeln!(out, "                    for (uint32_t _c = 0; _c < _chunk; _c++) {{");
        emit_unboxed_body(out, view, body, Some(ra), "                        ");
        let _ = writeln!(out, "                        _ic += 1;");
        let _ = writeln!(out, "                    }}");
        let _ = writeln!(out, "                    _rem_be -= _chunk;");
        let _ = writeln!(out, "                    budget -= _chunk;");
        let _ = writeln!(out, "                    if (__builtin_expect(budget == 0u, 0)) {{");
        let _ = writeln!(out, "                        vm->fp = fp; vm->cur_ip = fm->code + {loop_top}u;");
        let _ = writeln!(out, "                        budget = ibex_slow_budget(vm);");
        let _ = writeln!(out, "                        if (__builtin_expect(budget == 0u, 0)) {{");
        let _ = writeln!(out, "                            _d{ra} = (double)_ic;");
        for &r in written {
            let _ = writeln!(out, "                            r{r} = f64_to_u64(_d{r});");
        }
        emit_live_spill_line(
            out,
            "                            ",
            live_at_loop_top,
            loop_top,
            nregs,
            frame_backed,
            prefix,
        );
        let _ = writeln!(out, "                            vm->paused_regs = fp->regs;");
        let _ = writeln!(out, "                            vm->paused_ics = fm->ics;");
        let _ = writeln!(out, "                            vm->fuel_budget_left = 0u;");
        let _ = writeln!(out, "                            return DISPATCH_BUDGET;");
        let _ = writeln!(out, "                        }}");
        let _ = writeln!(out, "                    }}");
        let _ = writeln!(out, "                }}");
        // Final iteration (no backedge taken, 0 fuel charged).
        emit_unboxed_body(out, view, body, Some(ra), "                ");
        let _ = writeln!(out, "                _ic += 1;");
        let _ = writeln!(out, "                _d{ra} = (double)_ic;");
        for &r in written {
            let _ = writeln!(out, "                r{r} = f64_to_u64(_d{r});");
        }
        let _ = writeln!(out, "                goto L_pc_{after_pc};");
        let _ = writeln!(out, "            }}");
        let _ = writeln!(out, "        }}");
    }

    // General unboxed numeric loop fallback (handles negative / float / large / dynamic bounds).
    let _ = writeln!(out, "        for (;;) {{");
    emit_unboxed_body(out, view, body, None, "            ");
    let _ = writeln!(out, "            _d{ra} += 1.0;");
    let _ = writeln!(out, "            if (__builtin_expect(_d{ra} < _d{rb}, 1)) {{");
    let _ = writeln!(out, "                if (__builtin_expect(--budget == 0u, 0)) {{");
    let _ = writeln!(out, "                    vm->fp = fp; vm->cur_ip = fm->code + {loop_top}u;");
    let _ = writeln!(out, "                    budget = ibex_slow_budget(vm);");
    let _ = writeln!(out, "                    if (__builtin_expect(budget == 0u, 0)) {{");
    for &r in written {
        let _ = writeln!(out, "                        r{r} = f64_to_u64(_d{r});");
    }
    emit_live_spill_line(
        out,
        "                        ",
        live_at_loop_top,
        loop_top,
        nregs,
        frame_backed,
        prefix,
    );
    let _ = writeln!(out, "                        vm->paused_regs = fp->regs;");
    let _ = writeln!(out, "                        vm->paused_ics = fm->ics;");
    let _ = writeln!(out, "                        vm->fuel_budget_left = 0u;");
    let _ = writeln!(out, "                        return DISPATCH_BUDGET;");
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "                continue;");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "            break;");
    let _ = writeln!(out, "        }}");
    for &r in written {
        let _ = writeln!(out, "        r{r} = f64_to_u64(_d{r});");
    }
    let _ = writeln!(out, "        goto L_pc_{after_pc};");
    let _ = writeln!(out, "    }}");
}

fn d_ref(r: u8, int_ra: Option<u8>) -> String {
    if Some(r) == int_ra {
        "(double)_ic".to_owned()
    } else {
        format!("_d{r}")
    }
}

pub(crate) fn emit_unboxed_body(
    out: &mut String,
    view: &ModuleView<'_>,
    body: &[Inst],
    int_ra: Option<u8>,
    ind: &str,
) {
    for inst in body {
        match inst.op {
            DecodedOp::Mov { dst, src } => {
                let s = d_ref(src, int_ra);
                let _ = writeln!(out, "{ind}_d{dst} = {s};");
            }
            DecodedOp::LoadZero(dst) => {
                let _ = writeln!(out, "{ind}_d{dst} = 0.0;");
            }
            DecodedOp::LoadI8 { dst, imm } => {
                let _ = writeln!(out, "{ind}_d{dst} = (double)({imm});");
            }
            DecodedOp::LoadI32 { dst, imm } => {
                let _ = writeln!(out, "{ind}_d{dst} = (double)({imm});");
            }
            DecodedOp::LoadConstF64 { dst, idx } => {
                let bits = canonical_f64_bits(view.const_f64(idx).unwrap_or(f64::NAN));
                let _ = writeln!(out, "{ind}_d{dst} = u64_to_f64(UINT64_C(0x{bits:016x}));");
            }
            DecodedOp::Add { dst, a, b } | DecodedOp::AddN { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(out, "{ind}_d{dst} = {sa} + {sb};");
            }
            DecodedOp::Sub { dst, a, b } | DecodedOp::SubN { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(out, "{ind}_d{dst} = {sa} - {sb};");
            }
            DecodedOp::Mul { dst, a, b } | DecodedOp::MulN { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(out, "{ind}_d{dst} = {sa} * {sb};");
            }
            DecodedOp::Div { dst, a, b } | DecodedOp::DivN { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(out, "{ind}_d{dst} = {sa} / {sb};");
            }
            DecodedOp::Mod { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(out, "{ind}_d{dst} = fmod({sa}, {sb});");
            }
            DecodedOp::Neg { dst, src } => {
                let s = d_ref(src, int_ra);
                let _ = writeln!(out, "{ind}_d{dst} = -{s};");
            }
            DecodedOp::AddI8N { dst, src, imm } => {
                if Some(dst) == int_ra && Some(src) == int_ra && imm == 1 {
                    let _ = writeln!(out, "{ind}_ic += 1;");
                } else {
                    let s = d_ref(src, int_ra);
                    let _ = writeln!(out, "{ind}_d{dst} = {s} + (double)({imm});");
                }
            }
            DecodedOp::BitAndI8N { dst, src, imm } => {
                if Some(src) == int_ra {
                    let _ = writeln!(out, "{ind}_d{dst} = (double)(_ic & (int32_t)({imm}));");
                } else {
                    let _ = writeln!(
                        out,
                        "{ind}_d{dst} = (double)(js_to_i32(_d{src}) & (int32_t)({imm}));"
                    );
                }
            }
            DecodedOp::BitAndU16N { dst, src, imm } => {
                let s = if Some(src) == int_ra { "_ic".to_owned() } else { format!("js_to_i32(_d{src})") };
                let _ = writeln!(out, "{ind}_d{dst} = (double)({s} & (int32_t)({imm}u));");
            }
            DecodedOp::ShlI8 { dst, src, imm } => {
                let s = if Some(src) == int_ra { "_ic".to_owned() } else { format!("js_to_i32(_d{src})") };
                let _ = writeln!(out, "{ind}_d{dst} = (double)(int32_t)((uint32_t)({s}) << {}u);", imm & 31);
            }
            DecodedOp::ShrI8 { dst, src, imm } => {
                let s = if Some(src) == int_ra { "_ic".to_owned() } else { format!("js_to_i32(_d{src})") };
                let _ = writeln!(out, "{ind}_d{dst} = (double)(({s}) >> {}u);", imm & 31);
            }
            DecodedOp::UShrI8 { dst, src, imm } => {
                let s = if Some(src) == int_ra { "_ic".to_owned() } else { format!("js_to_i32(_d{src})") };
                let _ = writeln!(out, "{ind}_d{dst} = (double)(((uint32_t)({s})) >> {}u);", imm & 31);
            }
            DecodedOp::BitAnd { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(out, "{ind}_d{dst} = (double)(js_to_i32({sa}) & js_to_i32({sb}));");
            }
            DecodedOp::BitOr { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(out, "{ind}_d{dst} = (double)(js_to_i32({sa}) | js_to_i32({sb}));");
            }
            DecodedOp::BitXor { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(out, "{ind}_d{dst} = (double)(js_to_i32({sa}) ^ js_to_i32({sb}));");
            }
            DecodedOp::BitNot { dst, src } => {
                let s = d_ref(src, int_ra);
                let _ = writeln!(out, "{ind}_d{dst} = (double)(~js_to_i32({s}));");
            }
            DecodedOp::Shl { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(
                    out,
                    "{ind}_d{dst} = (double)(int32_t)((uint32_t)js_to_i32({sa}) << ((uint32_t)js_to_i32({sb}) & 31u));"
                );
            }
            DecodedOp::Shr { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(
                    out,
                    "{ind}_d{dst} = (double)(js_to_i32({sa}) >> ((uint32_t)js_to_i32({sb}) & 31u));"
                );
            }
            DecodedOp::UShr { dst, a, b } => {
                let (sa, sb) = (d_ref(a, int_ra), d_ref(b, int_ra));
                let _ = writeln!(
                    out,
                    "{ind}_d{dst} = (double)(((uint32_t)js_to_i32({sa})) >> ((uint32_t)js_to_i32({sb}) & 31u));"
                );
            }
            _ => unreachable!("non-numeric op in pure numeric loop"),
        }
    }
}

pub fn canonical_f64_bits(v: f64) -> u64 {
    if v.is_nan() {
        0x7ff8_0000_0000_0000u64
    } else {
        v.to_bits()
    }
}
