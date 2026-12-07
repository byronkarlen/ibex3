//! Conservative number facts: every initializer and every write must preserve Number.

use ibex_bc::{LiteralConst, ModuleBuilder, Opcode};
use oxc_ast::{AstKind, ast::*};
use oxc_semantic::{AstNodes, SymbolId};
use oxc_span::GetSpan;

use crate::ir::{Instruction, Ir, Label, operands};
use crate::pool::{FxHashMap, FxHashSet};
use crate::scope::Analysis;

fn encode_literal_const(dst: u8, lit: LiteralConst, module: &mut ModuleBuilder) -> Option<Vec<u8>> {
    match lit {
        LiteralConst::Undefined => Some(vec![Opcode::LoadUndef as u8, dst]),
        LiteralConst::Null => Some(vec![Opcode::LoadNull as u8, dst]),
        LiteralConst::Bool(true) => Some(vec![Opcode::LoadTrue as u8, dst]),
        LiteralConst::Bool(false) => Some(vec![Opcode::LoadFalse as u8, dst]),
        LiteralConst::F64(n) => {
            if n.to_bits() == 0.0f64.to_bits() {
                Some(vec![Opcode::LoadZero as u8, dst])
            } else if n.fract() == 0.0
                && !n.is_sign_negative()
                && n >= i8::MIN as f64
                && n <= i8::MAX as f64
                || (n.fract() == 0.0 && n < 0.0 && n >= i8::MIN as f64 && n <= i8::MAX as f64)
            {
                Some(vec![Opcode::LoadI8 as u8, dst, (n as i8) as u8])
            } else if n.fract() == 0.0
                && n != 0.0
                && n >= i32::MIN as f64
                && n <= i32::MAX as f64
            {
                let mut out = vec![Opcode::LoadI32 as u8, dst];
                out.extend_from_slice(&(n as i32).to_le_bytes());
                Some(out)
            } else {
                let idx = module.add_const_f64(n);
                let mut out = vec![Opcode::LoadConstF64 as u8, dst];
                out.extend_from_slice(&idx.to_le_bytes());
                Some(out)
            }
        }
        LiteralConst::Str(sid) => {
            if let Ok(sid16) = u16::try_from(sid) {
                let mut out = vec![Opcode::LoadStr16 as u8, dst];
                out.extend_from_slice(&sid16.to_le_bytes());
                Some(out)
            } else {
                let mut out = vec![Opcode::LoadStr as u8, dst];
                out.extend_from_slice(&sid.to_le_bytes());
                Some(out)
            }
        }
    }
}

/// Intrablock scalar replacement for strictly non-escaping `NewObjectWithBuffer` literals whose
/// only uses are `PutOwnBySlot` and `GetById` on statically known own data keys.
///
/// @ref LLP 0021.004#32-narrow-intrablock-dead-literal-scalar-replacement-cratesibex-compilesrcoptrs — dead-literal scalar replacement
pub(crate) fn scalar_replace_dead_literals(
    ir: &mut Ir,
    module: &mut ModuleBuilder,
    max_regs: &mut u16,
) {
    #[derive(Clone)]
    enum LitSlot {
        Const(LiteralConst),
        Reg { reg: u8, put_idx: usize },
    }

    let count = ir.instructions.len();
    if count == 0 {
        return;
    }
    let live = ir.liveness();
    let mut labels = vec![0usize; ir.labels];
    for (idx, inst) in ir.instructions.iter().enumerate() {
        if let Instruction::Label(Label(id)) = inst {
            labels[*id] = idx;
        }
    }
    let handler_ranges: Vec<(usize, usize, usize, u8)> = ir
        .handlers
        .iter()
        .map(|(s, e, h, exc)| (labels[s.0], labels[e.0], labels[h.0], *exc))
        .collect();

    let mut blk_start = 0usize;
    while blk_start < count {
        let mut blk_end = blk_start;
        while blk_end < count {
            match &ir.instructions[blk_end] {
                Instruction::Label(_) | Instruction::Branch { .. } => break,
                Instruction::Bytes(b) if !b.is_empty() => {
                    let op = Opcode::from_u8(b[0]).unwrap();
                    blk_end += 1;
                    if matches!(
                        op,
                        Opcode::Ret
                            | Opcode::RetUndef
                            | Opcode::Throw
                            | Opcode::ThrowError
                            | Opcode::ThrowError8
                    ) {
                        break;
                    }
                }
                Instruction::Bytes(_) => blk_end += 1,
            }
        }

        for alloc_idx in blk_start..blk_end {
            let (obj_reg, tid) = match &ir.instructions[alloc_idx] {
                Instruction::Bytes(b)
                    if b.len() >= 4 && b[0] == Opcode::NewObjectWithBuffer as u8 =>
                {
                    (b[1], u16::from_le_bytes([b[2], b[3]]))
                }
                _ => continue,
            };

            let Some(entries) = module.obj_template_entries(tid) else {
                continue;
            };
            if entries.is_empty() || entries.len() >= 256 {
                continue;
            }
            let mut atom_to_slot: FxHashMap<u16, usize> = FxHashMap::default();
            let mut valid_tmpl = true;
            for (slot_idx, &(str_id, _)) in entries.iter().enumerate() {
                let Ok(atom) = u16::try_from(str_id) else {
                    valid_tmpl = false;
                    break;
                };
                if module.is_proto_key_str(str_id)
                    || atom_to_slot.insert(atom, slot_idx).is_some()
                {
                    valid_tmpl = false;
                    break;
                }
            }
            if !valid_tmpl {
                continue;
            }

            let mut slot_vals: Vec<LitSlot> = entries
                .iter()
                .map(|&(_, lit)| LitSlot::Const(lit))
                .collect();
            let mut put_indices: Vec<(usize, u8)> = Vec::new();
            let mut snapshots: FxHashMap<usize, (u8, u8)> = FxHashMap::default();
            let mut get_replacements: Vec<(usize, u8, LitSlot)> = Vec::new();
            let mut next_snap_reg = *max_regs;
            let mut escaped = false;
            let mut redefined = false;

            for k in (alloc_idx + 1)..blk_end {
                if handler_ranges.iter().any(|&(s, e, h, exc)| {
                    k >= s && k < e && exc != obj_reg && live[h].contains(obj_reg)
                }) {
                    escaped = true;
                    break;
                }
                let Instruction::Bytes(b) = &ir.instructions[k] else {
                    escaped = true;
                    break;
                };
                if b.is_empty() {
                    continue;
                }
                let op = Opcode::from_u8(b[0]).unwrap();
                if matches!(op, Opcode::Call | Opcode::Construct) {
                    let start = b[2] as usize;
                    let end = start + 2 + b[3] as usize;
                    if (start..end).contains(&(obj_reg as usize)) {
                        escaped = true;
                        break;
                    }
                } else if op == Opcode::CallBuiltin {
                    let start = b[4] as usize;
                    let end = start + b[5] as usize;
                    if (start..end).contains(&(obj_reg as usize)) {
                        escaped = true;
                        break;
                    }
                }

                let (reads, write) = operands(b);
                let reads_obj = reads.iter().any(|&pos| b[pos] == obj_reg);
                if reads_obj {
                    if op == Opcode::PutOwnBySlot
                        && b[1] == obj_reg
                        && b[3] != obj_reg
                        && (b[2] as usize) < slot_vals.len()
                    {
                        let slot = b[2] as usize;
                        put_indices.push((k, b[3]));
                        slot_vals[slot] = LitSlot::Reg {
                            reg: b[3],
                            put_idx: k,
                        };
                    } else if op == Opcode::GetById && b[2] == obj_reg {
                        let atom = u16::from_le_bytes([b[3], b[4]]);
                        let Some(&slot_idx) = atom_to_slot.get(&atom) else {
                            escaped = true;
                            break;
                        };
                        get_replacements.push((k, b[1], slot_vals[slot_idx].clone()));
                    } else {
                        escaped = true;
                        break;
                    }
                }

                if let Some(wpos) = write {
                    let wreg = b[wpos];
                    if wreg == obj_reg {
                        redefined = true;
                        break;
                    }
                    for sv in &mut slot_vals {
                        if let LitSlot::Reg { reg, put_idx } = sv
                            && *reg == wreg
                        {
                            if let Some(&(snap_r, _)) = snapshots.get(put_idx) {
                                *reg = snap_r;
                            } else if next_snap_reg < 256 {
                                let snap_r = next_snap_reg as u8;
                                next_snap_reg += 1;
                                snapshots.insert(*put_idx, (snap_r, *reg));
                                *reg = snap_r;
                            } else {
                                escaped = true;
                                break;
                            }
                        }
                    }
                    if escaped {
                        break;
                    }
                }
            }

            if escaped || get_replacements.is_empty() {
                continue;
            }
            if !redefined && live.get(blk_end).is_some_and(|l| l.contains(obj_reg)) {
                continue;
            }

            let mut encoded_gets = Vec::with_capacity(get_replacements.len());
            let mut encode_ok = true;
            for (get_idx, dst, val) in get_replacements {
                let bytes = match val {
                    LitSlot::Const(lit) => encode_literal_const(dst, lit, module),
                    LitSlot::Reg { reg, put_idx } => {
                        let actual = snapshots.get(&put_idx).map_or(reg, |&(s, _)| s);
                        Some(vec![Opcode::Mov as u8, dst, actual])
                    }
                };
                if let Some(bytes) = bytes {
                    encoded_gets.push((get_idx, bytes));
                } else {
                    encode_ok = false;
                    break;
                }
            }
            if !encode_ok {
                continue;
            }

            *max_regs = (*max_regs).max(next_snap_reg);
            ir.instructions[alloc_idx] = Instruction::Bytes(Vec::new());
            for (put_idx, _) in put_indices {
                if let Some(&(snap_r, orig_val)) = snapshots.get(&put_idx) {
                    ir.instructions[put_idx] =
                        Instruction::Bytes(vec![Opcode::Mov as u8, snap_r, orig_val]);
                } else {
                    ir.instructions[put_idx] = Instruction::Bytes(Vec::new());
                }
            }
            for (get_idx, bytes) in encoded_gets {
                ir.instructions[get_idx] = Instruction::Bytes(bytes);
            }
        }

        blk_start = if blk_end == blk_start {
            blk_start + 1
        } else {
            blk_end
        };
    }
}

// @ref LLP 0001#35-typescript-frontend-and-aot-compiler-ibex-compile — local data-property CSE
pub(crate) fn property_cse(ir: &mut Ir, max_regs: &mut u16) {
    let pure_reads = std::mem::take(&mut ir.pure_prop_reads);
    if pure_reads.len() < 2 {
        return;
    }
    let original = std::mem::take(&mut ir.instructions);
    let orig_spans = std::mem::take(&mut ir.spans);
    let mut output = Vec::with_capacity(original.len());
    let mut out_spans = Vec::with_capacity(orig_spans.len());
    let base = *max_regs;
    let mut block: Vec<(Instruction, Option<u32>, Option<bool>)> = Vec::new();
    let mut is_prim = [false; 256];
    for (index, instruction) in original.into_iter().enumerate() {
        let span = orig_spans.get(index).copied().flatten();
        let pure_res_prim = pure_reads.get(&index).copied();
        let step: Option<Option<(u8, bool)>> = match &instruction {
            Instruction::Bytes(b) if !b.is_empty() => {
                let op = Opcode::from_u8(b[0]).unwrap();
                match op {
                    Opcode::Mov => Some(Some((b[1], is_prim[b[2] as usize]))),
                    Opcode::LoadUndef
                    | Opcode::LoadNull
                    | Opcode::LoadTrue
                    | Opcode::LoadFalse
                    | Opcode::LoadZero
                    | Opcode::LoadOne
                    | Opcode::LoadI8
                    | Opcode::LoadI16
                    | Opcode::LoadI32
                    | Opcode::LoadConstF64
                    | Opcode::LoadStr
                    | Opcode::LoadStr8
                    | Opcode::LoadStr16
                    | Opcode::Not
                    | Opcode::TypeOf
                    | Opcode::StrictEq
                    | Opcode::StrictNeq => Some(Some((b[1], true))),
                    Opcode::LoadGlobal
                    | Opcode::LoadThis
                    | Opcode::NewObject
                    | Opcode::NewObjectWithBuffer
                    | Opcode::NewObjectWithBuffer8
                    | Opcode::NewArray
                    | Opcode::NewArray8
                    | Opcode::NewArrayWithBuffer
                    | Opcode::NewArrayWithBuffer8
                    | Opcode::NewObjectWithProto
                    | Opcode::NewClosure
                    | Opcode::NewClosure0
                    | Opcode::NewClosure0_8
                    | Opcode::NewClosure8
                    | Opcode::NewClosure1
                    | Opcode::NewClosure1_8
                    | Opcode::NewCell
                    | Opcode::LoadCell
                    | Opcode::GetUpval
                    | Opcode::NewRestArray => Some(Some((b[1], false))),
                    Opcode::GetById => pure_res_prim.map(|p| Some((b[1], p))),
                    Opcode::Add
                    | Opcode::AddN
                    | Opcode::Sub
                    | Opcode::SubN
                    | Opcode::Mul
                    | Opcode::MulN
                    | Opcode::Div
                    | Opcode::DivN
                    | Opcode::Mod
                    | Opcode::Neg
                    | Opcode::BitAnd
                    | Opcode::BitOr
                    | Opcode::BitXor
                    | Opcode::BitNot
                    | Opcode::Shl
                    | Opcode::Shr
                    | Opcode::UShr
                    | Opcode::AddI8N
                    | Opcode::BitAndI8N
                    | Opcode::ShlI8
                    | Opcode::ShrI8
                    | Opcode::UShrI8
                    | Opcode::BitAndU16N
                    | Opcode::Eq
                    | Opcode::Neq
                    | Opcode::Lt
                    | Opcode::Le
                    | Opcode::Gt
                    | Opcode::Ge => {
                        let (reads, write) = operands(b);
                        if reads.iter().all(|&p| is_prim[b[p] as usize]) {
                            Some(write.map(|w| (b[w], true)))
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            }
            Instruction::Bytes(_) => Some(None),
            _ => None,
        };
        if let Some(write_prim) = step {
            if let Some((dst, p)) = write_prim {
                is_prim[dst as usize] = p;
            }
            block.push((instruction, span, pure_res_prim));
        } else {
            cse_block(&mut block, &mut output, &mut out_spans, base, max_regs);
            is_prim = [false; 256];
            output.push(instruction);
            out_spans.push(span);
        }
    }
    cse_block(&mut block, &mut output, &mut out_spans, base, max_regs);
    ir.instructions = output;
    ir.spans = out_spans;
}

fn cse_block(
    block: &mut Vec<(Instruction, Option<u32>, Option<bool>)>,
    output: &mut Vec<Instruction>,
    out_spans: &mut Vec<Option<u32>>,
    base: u16,
    max_regs: &mut u16,
) {
    if block.is_empty() {
        return;
    }
    let mut pure_get_count = 0usize;
    for (_, _, pure) in block.iter() {
        if pure.is_some() {
            pure_get_count += 1;
            if pure_get_count >= 2 {
                break;
            }
        }
    }
    if pure_get_count < 2 {
        for (instruction, span, _) in block.drain(..) {
            output.push(instruction);
            out_spans.push(span);
        }
        return;
    }
    let mut values: [usize; 256] = std::array::from_fn(|i| i);
    let mut properties = FxHashMap::<(usize, u16), Vec<usize>>::default();
    for (index, (instruction, _, pure)) in block.iter().enumerate() {
        let Instruction::Bytes(b) = instruction else {
            unreachable!()
        };
        if b.is_empty() {
            continue;
        }
        let op = Opcode::from_u8(b[0]).unwrap();
        if op == Opcode::GetById && pure.is_some() {
            properties
                .entry((values[b[2] as usize], u16::from_le_bytes([b[3], b[4]])))
                .or_default()
                .push(index);
        }
        if let (_, Some(write)) = operands(b) {
            values[b[write] as usize] = if op == Opcode::Mov {
                values[b[2] as usize]
            } else {
                256 + index
            };
        }
    }
    let mut replacements = FxHashMap::default();
    // Keep allocation deterministic; HashMap iteration order must not affect artifacts.
    let mut repeated = properties
        .into_values()
        .filter(|uses| uses.len() > 1)
        .collect::<Vec<_>>();
    repeated.sort_by_key(|uses| uses[0]);
    for (slot, uses) in repeated.into_iter().take((256 - base) as usize).enumerate() {
        let reg = (base + slot as u16) as u8;
        *max_regs = (*max_regs).max(reg as u16 + 1);
        for (nth, index) in uses.into_iter().enumerate() {
            replacements.insert(index, (reg, nth == 0));
        }
    }
    for (index, (mut instruction, span, _)) in block.drain(..).enumerate() {
        if let Some(&(reg, first)) = replacements.get(&index) {
            let Instruction::Bytes(b) = &mut instruction else {
                unreachable!()
            };
            let dst = b[1];
            if first {
                b[1] = reg;
                output.push(instruction);
                out_spans.push(span);
            }
            output.push(Instruction::Bytes(vec![Opcode::Mov as u8, dst, reg]));
            out_spans.push(span);
        } else {
            output.push(instruction);
            out_spans.push(span);
        }
    }
}

/// Per basic block: fuse `typeof x === "<type>"` branches into `JTypeOf`, and element accesses
/// with a known non-negative integer key (`0..=65535`) into `GetByIdx`/`GetByIdx16` and
/// `PutByIdx`/`PutByIdx16`. Producers that become unused are swept by [`peephole`].
///
/// @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — compact fused forms
pub(crate) fn fuse(ir: &mut Ir) {
    use ibex_bc::spec::TYPEOF_TAG_NEGATE;
    let mut typeof_of: FxHashMap<u8, u8> = FxHashMap::default();
    let mut str_of: FxHashMap<u8, u32> = FxHashMap::default();
    let mut const_of: [Option<u16>; 256] = [None; 256];
    let invalidate = |r: u8,
                      typeof_of: &mut FxHashMap<u8, u8>,
                      str_of: &mut FxHashMap<u8, u32>,
                      const_of: &mut [Option<u16>; 256]| {
        typeof_of.retain(|&t, &mut x| t != r && x != r);
        str_of.remove(&r);
        const_of[r as usize] = None;
    };
    for instruction in &mut ir.instructions {
        match instruction {
            Instruction::Label(_) => {
                typeof_of.clear();
                str_of.clear();
                const_of = [None; 256];
            }
            Instruction::Branch { op, regs, imm, .. } => {
                if matches!(*op, Opcode::JStrictEq | Opcode::JStrictNeq) && imm.is_none() {
                    let hit = [(regs[0], regs[1]), (regs[1], regs[0])]
                        .into_iter()
                        .find_map(|(t, s)| {
                            Some((*typeof_of.get(&t)?, *ir.typeof_strs.get(str_of.get(&s)?)?))
                        });
                    if let Some((x, tag)) = hit {
                        let neg = if *op == Opcode::JStrictNeq {
                            TYPEOF_TAG_NEGATE
                        } else {
                            0
                        };
                        *op = Opcode::JTypeOf;
                        *regs = vec![x];
                        *imm = Some(tag | neg);
                    }
                }
                if matches!(*op, Opcode::IncAndJLessN | Opcode::IterNext) {
                    invalidate(regs[0], &mut typeof_of, &mut str_of, &mut const_of);
                }
            }
            Instruction::Bytes(b) if !b.is_empty() => {
                let op = Opcode::from_u8(b[0]).unwrap();
                match op {
                    Opcode::GetByVal => {
                        let (dst, obj, key) = (b[1], b[2], b[3]);
                        if let Some(k) = const_of[key as usize] {
                            if k <= u8::MAX as u16 {
                                *b = vec![Opcode::GetByIdx as u8, dst, obj, k as u8];
                            } else {
                                let [lo, hi] = k.to_le_bytes();
                                *b = vec![Opcode::GetByIdx16 as u8, dst, obj, lo, hi];
                            }
                        }
                    }
                    Opcode::PutByVal => {
                        // PutByVal: [op, obj, key, val] -> PutByIdx(16): [op, obj, val, idx]
                        let (obj, key, val) = (b[1], b[2], b[3]);
                        if let Some(k) = const_of[key as usize] {
                            if k <= u8::MAX as u16 {
                                *b = vec![Opcode::PutByIdx as u8, obj, val, k as u8];
                            } else {
                                let [lo, hi] = k.to_le_bytes();
                                *b = vec![Opcode::PutByIdx16 as u8, obj, val, lo, hi];
                            }
                        }
                    }
                    _ => {}
                }
                let (_, write) = operands(b);
                let Some(w) = write.map(|p| b[p]) else {
                    continue;
                };
                let prev_const = if op == Opcode::Mov {
                    const_of[b[2] as usize]
                } else {
                    None
                };
                let prev_str = if op == Opcode::Mov {
                    str_of.get(&b[2]).copied()
                } else {
                    None
                };
                let prev_typeof = if op == Opcode::Mov {
                    typeof_of.get(&b[2]).copied()
                } else {
                    None
                };
                invalidate(w, &mut typeof_of, &mut str_of, &mut const_of);
                match Opcode::from_u8(b[0]).unwrap() {
                    Opcode::Mov => {
                        const_of[w as usize] = prev_const;
                        if let Some(s) = prev_str {
                            str_of.insert(w, s);
                        }
                        if let Some(t) = prev_typeof
                            && t != w
                        {
                            typeof_of.insert(w, t);
                        }
                    }
                    Opcode::TypeOf if b[2] != w => {
                        typeof_of.insert(w, b[2]);
                    }
                    Opcode::LoadStr => {
                        str_of.insert(w, u32::from_le_bytes([b[2], b[3], b[4], b[5]]));
                    }
                    Opcode::LoadStr16 => {
                        str_of.insert(w, u32::from(u16::from_le_bytes([b[2], b[3]])));
                    }
                    Opcode::LoadStr8 => {
                        str_of.insert(w, u32::from(b[2]));
                    }
                    Opcode::LoadZero => {
                        const_of[w as usize] = Some(0);
                    }
                    Opcode::LoadOne => {
                        const_of[w as usize] = Some(1);
                    }
                    Opcode::LoadI8 => {
                        let v = b[2] as i8;
                        const_of[w as usize] = u16::try_from(v).ok();
                    }
                    Opcode::LoadI16 => {
                        let v = i16::from_le_bytes([b[2], b[3]]);
                        const_of[w as usize] = u16::try_from(v).ok();
                    }
                    Opcode::LoadI32 => {
                        let v = i32::from_le_bytes([b[2], b[3], b[4], b[5]]);
                        const_of[w as usize] = u16::try_from(v).ok();
                    }
                    _ => {}
                }
            }
            Instruction::Bytes(_) => {}
        }
    }
}

/// Drop a constant load (`LoadUndef`, `LoadNull`, `LoadTrue`, `LoadFalse`, `LoadZero`, `LoadOne`,
/// `LoadI8`) whose register already holds that constant from an earlier load in the same
/// straight-line run.
pub(crate) fn dedupe_constant_loads(ir: &mut Ir) {
    use ibex_bc::spec::OperandKind;
    let mut known: [Option<[u8; 2]>; 256] = [None; 256];
    for instruction in &mut ir.instructions {
        let Instruction::Bytes(b) = instruction else {
            known = [None; 256];
            continue;
        };
        let Some(op) = b.first().and_then(|&o| Opcode::from_u8(o)) else {
            continue;
        };
        let constant = match op {
            Opcode::LoadUndef
            | Opcode::LoadNull
            | Opcode::LoadTrue
            | Opcode::LoadFalse
            | Opcode::LoadZero
            | Opcode::LoadOne => Some([op as u8, 0]),
            Opcode::LoadI8 => Some([op as u8, b[2]]),
            _ => None,
        };
        if let Some(c) = constant {
            let dst = b[1] as usize;
            if known[dst] == Some(c) {
                b.clear();
            } else {
                known[dst] = Some(c);
            }
            continue;
        }
        let writes_declared_only = matches!(
            op,
            Opcode::NewCell
                | Opcode::StoreCell
                | Opcode::LoadCell
                | Opcode::GetUpval
                | Opcode::SetClosureUpval
                | Opcode::NewClosure
                | Opcode::NewClosure0
                | Opcode::NewClosure1
                | Opcode::Mov
                | Opcode::LoadStr
                | Opcode::LoadStr8
                | Opcode::LoadStr16
                | Opcode::LoadI16
                | Opcode::LoadI32
                | Opcode::NewObject
                | Opcode::NewObjectWithBuffer
                | Opcode::NewArray
                | Opcode::NewArrayWithBuffer
                | Opcode::ArrayPush
                | Opcode::PutById
                | Opcode::PutByIdx
                | Opcode::PutByIdx16
                | Opcode::PutOwnBySlot
                | Opcode::GetById
                | Opcode::GetByIdx
                | Opcode::GetByIdx16
                | Opcode::DefineOwn
        );
        if !writes_declared_only {
            known = [None; 256];
            continue;
        }
        for opnd in op.spec().operands {
            if matches!(opnd.kind, OperandKind::RegDst | OperandKind::RegInOut) {
                known[b[opnd.byte_offset as usize] as usize] = None;
            }
        }
    }
}

/// Fuse straight-line runs of `GetUpval r(d+i), uv#(u+i)` (closure prologue) into one
/// 4-byte `GetUpvals d, u, n`. Runs after register counting and never across a label.
pub(crate) fn fuse_upval_runs(ir: &mut Ir) {
    let mut run: Option<(usize, u8, u8, u8)> = None;
    for i in 0..ir.instructions.len() {
        let Instruction::Bytes(b) = &ir.instructions[i] else {
            run = None;
            continue;
        };
        if b.is_empty() {
            continue;
        }
        if b[0] != Opcode::GetUpval as u8 {
            run = None;
            continue;
        }
        let (dst, idx) = (b[1], b[2]);
        if let Some((first, d0, u0, n)) = run
            && n < u8::MAX
            && u16::from(d0) + u16::from(n) == u16::from(dst)
            && u16::from(u0) + u16::from(n) == u16::from(idx)
        {
            if let Instruction::Bytes(f) = &mut ir.instructions[first] {
                *f = vec![Opcode::GetUpvals as u8, d0, u0, n + 1];
            }
            if let Instruction::Bytes(b) = &mut ir.instructions[i] {
                b.clear();
            }
            run = Some((first, d0, u0, n + 1));
        } else {
            run = Some((i, dst, idx, 1));
        }
    }
}

pub(crate) fn peephole(ir: &mut Ir, temp_start: u16) {
    let live = ir.liveness();
    for i in 1..ir.instructions.len() {
        let (before, after) = ir.instructions.split_at_mut(i);
        let Instruction::Bytes(mov) = &mut after[0] else {
            continue;
        };
        if mov.first() != Some(&(Opcode::Mov as u8)) || (mov[2] as u16) < temp_start {
            continue;
        }
        let Instruction::Bytes(producer) = &mut before[i - 1] else {
            continue;
        };
        if producer.is_empty() || producer[1] != mov[2] {
            continue;
        }
        let (reads, write) = operands(producer);
        if write != Some(1) || reads.contains(&1) {
            continue;
        }
        if live.get(i + 1).is_some_and(|l| l.contains(mov[2])) {
            continue;
        }
        producer[1] = mov[1];
        mov.clear();
    }
    let live = ir.liveness();
    for i in 0..ir.instructions.len() {
        let Instruction::Bytes(b) = &mut ir.instructions[i] else {
            continue;
        };
        if b.is_empty() {
            continue;
        }
        let op = Opcode::from_u8(b[0]).unwrap();
        if pure(op)
            && let (_, Some(write)) = operands(b)
            && !live.get(i + 1).is_some_and(|l| l.contains(b[write]))
        {
            b.clear();
        }
    }
}

fn pure(op: Opcode) -> bool {
    use Opcode::*;
    matches!(
        op,
        Mov | LoadZero
            | LoadOne
            | LoadI8
            | LoadI16
            | LoadI32
            | LoadConstF64
            | LoadUndef
            | LoadNull
            | LoadTrue
            | LoadFalse
            | LoadStr
            | LoadStr8
            | LoadStr16
            | AddN
            | SubN
            | MulN
            | DivN
            | StrictEq
            | StrictNeq
            | Not
            | TypeOf
            | GetUpval
            | LoadThis
            | LoadGlobal
    )
}

pub(crate) fn number_locals(analysis: &Analysis<'_>, nodes: &AstNodes<'_>) -> FxHashSet<SymbolId> {
    let mut initializers = FxHashMap::default();
    for node in nodes.iter() {
        if let AstKind::VariableDeclarator(d) = node.kind()
            && let BindingPattern::BindingIdentifier(id) = &d.id
            && let (Some(symbol), Some(init)) = (id.symbol_id.get(), &d.init)
            && analysis.owners.contains_key(&symbol)
        {
            let declaration = nodes.parent_node(node.id());
            if matches!(declaration.kind(), AstKind::VariableDeclaration(d) if d.kind == VariableDeclarationKind::Var) {
                let parent = nodes.parent_kind(declaration.id());
                let dominated_span = match parent {
                    AstKind::FunctionBody(_) | AstKind::Program(_)
                        if !analysis.captured.contains(&symbol) =>
                    {
                        None
                    }
                    AstKind::ForStatement(f)
                        if f.init.as_ref().is_some_and(|i| i.span() == declaration.kind().span())
                            && !analysis.captured.contains(&symbol) =>
                    {
                        Some(f.span)
                    }
                    AstKind::BlockStatement(b) if !analysis.captured.contains(&symbol) => {
                        Some(b.span)
                    }
                    _ => continue,
                };
                if let Some(dom) = dominated_span
                    && (initializers.contains_key(&symbol)
                        || analysis.scoping.get_resolved_references(symbol).any(|r| {
                            let s = nodes.kind(r.node_id()).span();
                            s.start < dom.start || s.end > dom.end
                        }))
                {
                    continue;
                }
            }
            if analysis
                .scoping
                .get_resolved_references(symbol)
                .any(|reference| nodes.kind(reference.node_id()).span().start < init.span().end)
            {
                continue;
            }
            initializers.insert(symbol, init);
        }
    }
    let mut numbers = FxHashSet::default();
    loop {
        let before = numbers.len();
        for (&symbol, init) in &initializers {
            if is_number(init, analysis, &numbers) {
                numbers.insert(symbol);
            }
        }
        if numbers.len() == before {
            break;
        }
    }
    loop {
        let mut invalid = FxHashSet::default();
        for node in nodes.iter() {
            match node.kind() {
                AstKind::VariableDeclarator(d) => {
                    if let BindingPattern::BindingIdentifier(id) = &d.id {
                        if let Some(symbol) = id.symbol_id.get()
                            && !d
                                .init
                                .as_ref()
                                .is_some_and(|e| is_number(e, analysis, &numbers))
                        {
                            invalid.insert(symbol);
                        }
                    } else {
                        collect_binding_symbols(&d.id, &mut invalid);
                    }
                }
                AstKind::AssignmentExpression(e) => {
                    if let AssignmentTarget::AssignmentTargetIdentifier(id) = &e.left
                        && let Some(symbol) = analysis.symbol(id)
                    {
                        let op = e.operator.as_str();
                        let safe = match op {
                            "=" => is_number(&e.right, analysis, &numbers),
                            "+=" | "&&=" | "||=" | "??=" => {
                                numbers.contains(&symbol) && is_number(&e.right, analysis, &numbers)
                            }
                            _ => numbers.contains(&symbol),
                        };
                        if !safe {
                            invalid.insert(symbol);
                        }
                    }
                }
                AstKind::IdentifierReference(id) => {
                    // Destructuring and for-in writes are not number-preserving.
                    if let Some(reference) = id.reference_id.get()
                        && analysis.scoping.get_reference(reference).is_write()
                        && !matches!(
                            nodes.parent_kind(node.id()),
                            AstKind::UpdateExpression(_) | AstKind::AssignmentExpression(_)
                        )
                        && let Some(symbol) = analysis.symbol(id)
                    {
                        invalid.insert(symbol);
                    }
                }
                _ => {}
            }
        }
        for (&symbol, init) in &initializers {
            if !is_number(init, analysis, &numbers) {
                invalid.insert(symbol);
            }
        }
        let before = numbers.len();
        numbers.retain(|symbol| !invalid.contains(symbol));
        if before == numbers.len() {
            break;
        }
    }
    numbers
}

fn collect_binding_symbols(pat: &BindingPattern<'_>, out: &mut FxHashSet<SymbolId>) {
    match pat {
        BindingPattern::BindingIdentifier(id) => {
            if let Some(sym) = id.symbol_id.get() {
                out.insert(sym);
            }
        }
        BindingPattern::ObjectPattern(obj) => {
            for prop in &obj.properties {
                collect_binding_symbols(&prop.value, out);
            }
            if let Some(rest) = &obj.rest {
                collect_binding_symbols(&rest.argument, out);
            }
        }
        BindingPattern::ArrayPattern(arr) => {
            for elem in arr.elements.iter().flatten() {
                collect_binding_symbols(elem, out);
            }
            if let Some(rest) = &arr.rest {
                collect_binding_symbols(&rest.argument, out);
            }
        }
        BindingPattern::AssignmentPattern(ap) => {
            collect_binding_symbols(&ap.left, out);
        }
    }
}

pub(crate) fn is_number(
    e: &Expression<'_>,
    analysis: &Analysis<'_>,
    numbers: &FxHashSet<SymbolId>,
) -> bool {
    number_expression(e, analysis, numbers, 0)
}

fn number_expression(
    e: &Expression<'_>,
    analysis: &Analysis<'_>,
    numbers: &FxHashSet<SymbolId>,
    depth: usize,
) -> bool {
    if depth > 8 {
        return false;
    }
    let number = |e: &Expression<'_>| number_expression(e, analysis, numbers, depth + 1);
    match e {
        Expression::NumericLiteral(_) => true,
        Expression::Identifier(id) => analysis.symbol(id).is_some_and(|s| numbers.contains(&s)),
        Expression::ParenthesizedExpression(e) => number(&e.expression),
        Expression::TSAsExpression(e) => number(&e.expression),
        Expression::TSSatisfiesExpression(e) => number(&e.expression),
        Expression::TSTypeAssertion(e) => number(&e.expression),
        Expression::TSNonNullExpression(e) => number(&e.expression),
        Expression::TSInstantiationExpression(e) => number(&e.expression),
        Expression::UnaryExpression(e) => match e.operator.as_str() {
            "+" => true,
            "-" | "~" => number(&e.argument),
            _ => false,
        },
        Expression::BinaryExpression(e) => match e.operator.as_str() {
            "+" => number(&e.left) && number(&e.right),
            ">>>" => true,
            "-" | "*" | "/" | "%" | "**" | "&" | "|" | "^" | "<<" | ">>" => {
                number(&e.left) || number(&e.right)
            }
            _ => false,
        },
        Expression::ConditionalExpression(e) => number(&e.consequent) && number(&e.alternate),
        Expression::StaticMemberExpression(e) if e.property.name == "length" => {
            matches!(&e.object, Expression::Identifier(id) if analysis.symbol(id).is_some_and(|s| analysis.facts.arrays.contains(&s)))
        }
        Expression::CallExpression(call) => {
            let function = match call.callee.without_parentheses() {
                Expression::Identifier(id) => analysis
                    .symbol(id)
                    .and_then(|s| analysis.facts.callables.get(&s)),
                Expression::StaticMemberExpression(m) => match &m.object {
                    Expression::Identifier(id) => analysis.symbol(id).and_then(|s| {
                        analysis
                            .facts
                            .methods
                            .get(&(s, m.property.name.to_string()))
                    }),
                    _ => None,
                },
                _ => None,
            };
            let Some(&function) = function else {
                return false;
            };
            let Some(body) = analysis.facts.returns[function as usize] else {
                return false;
            };
            let mut callee_numbers = numbers.clone();
            if let Some(params) = analysis.functions[function as usize].params() {
                let mut saw_spread = false;
                for (index, param) in params.items.iter().enumerate() {
                    if matches!(call.arguments.get(index), Some(oxc_ast::ast::Argument::SpreadElement(_))) {
                        saw_spread = true;
                    }
                    if let BindingPattern::BindingIdentifier(id) = &param.pattern
                        && let Some(symbol) = id.symbol_id.get()
                    {
                        callee_numbers.remove(&symbol);
                        if !saw_spread
                            && call
                                .arguments
                                .get(index)
                                .and_then(|a| a.as_expression())
                                .is_some_and(number)
                            && param.initializer.is_none()
                        {
                            callee_numbers.insert(symbol);
                        }
                    }
                }
            }
            number_expression(body, analysis, &callee_numbers, depth + 1)
        }
        _ => false,
    }
}

pub(crate) fn static_truthiness(e: &Expression<'_>, check_boundaries: bool) -> Option<bool> {
    let mut cur = e;
    loop {
        match cur {
            Expression::ParenthesizedExpression(p) => cur = &p.expression,
            Expression::TSSatisfiesExpression(p) => cur = &p.expression,
            Expression::TSInstantiationExpression(p) => cur = &p.expression,
            Expression::TSAsExpression(p) if !check_boundaries => cur = &p.expression,
            Expression::TSTypeAssertion(p) if !check_boundaries => cur = &p.expression,
            Expression::TSNonNullExpression(p) if !check_boundaries => cur = &p.expression,
            _ => break,
        }
    }
    match cur {
        Expression::BooleanLiteral(b) => Some(b.value),
        Expression::NumericLiteral(n) => Some(n.value != 0.0 && !n.value.is_nan()),
        Expression::StringLiteral(s) => Some(!s.value.is_empty()),
        Expression::NullLiteral(_) => Some(false),
        _ => None,
    }
}

pub(crate) fn numeric_constant(e: &Expression<'_>, check_boundaries: bool) -> Option<f64> {
    match e {
        Expression::NumericLiteral(n) => Some(n.value),
        Expression::ParenthesizedExpression(e) => numeric_constant(&e.expression, check_boundaries),
        Expression::TSAsExpression(e) if !check_boundaries => {
            numeric_constant(&e.expression, check_boundaries)
        }
        Expression::TSSatisfiesExpression(e) => numeric_constant(&e.expression, check_boundaries),
        Expression::TSTypeAssertion(e) if !check_boundaries => {
            numeric_constant(&e.expression, check_boundaries)
        }
        Expression::TSNonNullExpression(e) if !check_boundaries => {
            numeric_constant(&e.expression, check_boundaries)
        }
        Expression::TSInstantiationExpression(e) => {
            numeric_constant(&e.expression, check_boundaries)
        }
        Expression::UnaryExpression(e) => {
            let n = numeric_constant(&e.argument, check_boundaries)?;
            match e.operator.as_str() {
                "-" => Some(-n),
                "+" => Some(n),
                "~" => Some((!to_i32(n)) as f64),
                _ => None,
            }
        }
        Expression::BinaryExpression(e) => {
            let (a, b) = (
                numeric_constant(&e.left, check_boundaries)?,
                numeric_constant(&e.right, check_boundaries)?,
            );
            Some(match e.operator.as_str() {
                "+" => a + b,
                "-" => a - b,
                "*" => a * b,
                "/" => a / b,
                "%" => a % b,
                "**" => {
                    if b.is_nan() {
                        f64::NAN
                    } else if b == 0.0 {
                        1.0
                    } else if a.abs() == 1.0 && b.is_infinite() {
                        f64::NAN
                    } else {
                        a.powf(b)
                    }
                }
                "&" => (to_i32(a) & to_i32(b)) as f64,
                "|" => (to_i32(a) | to_i32(b)) as f64,
                "^" => (to_i32(a) ^ to_i32(b)) as f64,
                "<<" => to_i32(a).wrapping_shl(to_i32(b) as u32 & 31) as f64,
                ">>" => (to_i32(a) >> (to_i32(b) as u32 & 31)) as f64,
                ">>>" => ((to_i32(a) as u32) >> (to_i32(b) as u32 & 31)) as f64,
                _ => return None,
            })
        }
        _ => None,
    }
}

fn to_i32(n: f64) -> i32 {
    if !n.is_finite() || n == 0.0 {
        return 0;
    }
    n.trunc().rem_euclid(4294967296.0) as u32 as i32
}

pub(crate) fn binary_opcode(op: &str, numeric: bool) -> Option<Opcode> {
    use Opcode::*;
    Some(match op {
        "+" => {
            if numeric {
                AddN
            } else {
                Add
            }
        }
        "-" => {
            if numeric {
                SubN
            } else {
                Sub
            }
        }
        "*" => {
            if numeric {
                MulN
            } else {
                Mul
            }
        }
        "/" => {
            if numeric {
                DivN
            } else {
                Div
            }
        }
        "%" => Mod,
        "&" => BitAnd,
        "|" => BitOr,
        "^" => BitXor,
        "<<" => Shl,
        ">>" => Shr,
        ">>>" => UShr,
        "==" => Eq,
        "!=" => Neq,
        "===" => StrictEq,
        "!==" => StrictNeq,
        "<" => Lt,
        "<=" => Le,
        ">" => Gt,
        ">=" => Ge,
        "instanceof" => InstanceOf,
        "in" => In,
        _ => return None,
    })
}

pub(crate) fn args_write_local(arguments: &[Argument<'_>]) -> bool {
    arguments
        .iter()
        .any(|a| a.as_expression().is_none_or(expr_writes_local))
}

/// Conservative check: could evaluating `expr` mutate an un-captured local register
/// in the *current* function?
pub(crate) fn expr_writes_local(expr: &Expression<'_>) -> bool {
    match expr {
        Expression::NumericLiteral(_)
        | Expression::BooleanLiteral(_)
        | Expression::NullLiteral(_)
        | Expression::StringLiteral(_)
        | Expression::BigIntLiteral(_)
        | Expression::RegExpLiteral(_)
        | Expression::Identifier(_)
        | Expression::ThisExpression(_)
        | Expression::FunctionExpression(_)
        | Expression::ArrowFunctionExpression(_) => false,
        Expression::AssignmentExpression(_)
        | Expression::UpdateExpression(_)
        | Expression::YieldExpression(_)
        | Expression::AwaitExpression(_) => true,
        Expression::ParenthesizedExpression(e) => expr_writes_local(&e.expression),
        Expression::TSAsExpression(e) => expr_writes_local(&e.expression),
        Expression::TSSatisfiesExpression(e) => expr_writes_local(&e.expression),
        Expression::TSTypeAssertion(e) => expr_writes_local(&e.expression),
        Expression::TSNonNullExpression(e) => expr_writes_local(&e.expression),
        Expression::TSInstantiationExpression(e) => expr_writes_local(&e.expression),
        Expression::UnaryExpression(e) => expr_writes_local(&e.argument),
        Expression::BinaryExpression(e) => expr_writes_local(&e.left) || expr_writes_local(&e.right),
        Expression::LogicalExpression(e) => {
            expr_writes_local(&e.left) || expr_writes_local(&e.right)
        }
        Expression::ConditionalExpression(e) => {
            expr_writes_local(&e.test)
                || expr_writes_local(&e.consequent)
                || expr_writes_local(&e.alternate)
        }
        Expression::SequenceExpression(e) => e.expressions.iter().any(expr_writes_local),
        Expression::StaticMemberExpression(e) => expr_writes_local(&e.object),
        Expression::ComputedMemberExpression(e) => {
            expr_writes_local(&e.object) || expr_writes_local(&e.expression)
        }
        Expression::PrivateFieldExpression(e) => expr_writes_local(&e.object),
        Expression::TemplateLiteral(t) => t.expressions.iter().any(expr_writes_local),
        Expression::ArrayExpression(a) => a.elements.iter().any(|el| match el {
            ArrayExpressionElement::SpreadElement(s) => expr_writes_local(&s.argument),
            ArrayExpressionElement::Elision(_) => false,
            other => other.as_expression().is_none_or(expr_writes_local),
        }),
        Expression::ObjectExpression(o) => o.properties.iter().any(|p| match p {
            ObjectPropertyKind::ObjectProperty(prop) => {
                prop.key.as_expression().is_some_and(expr_writes_local)
                    || expr_writes_local(&prop.value)
            }
            ObjectPropertyKind::SpreadProperty(s) => expr_writes_local(&s.argument),
        }),
        Expression::CallExpression(c) => {
            expr_writes_local(&c.callee) || args_write_local(&c.arguments)
        }
        Expression::NewExpression(c) => {
            expr_writes_local(&c.callee) || args_write_local(&c.arguments)
        }
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::CallExpression(call) => {
                expr_writes_local(&call.callee) || args_write_local(&call.arguments)
            }
            ChainElement::StaticMemberExpression(m) => expr_writes_local(&m.object),
            ChainElement::ComputedMemberExpression(m) => {
                expr_writes_local(&m.object) || expr_writes_local(&m.expression)
            }
            ChainElement::PrivateFieldExpression(m) => expr_writes_local(&m.object),
            ChainElement::TSNonNullExpression(e) => expr_writes_local(&e.expression),
        },
        _ => true,
    }
}
