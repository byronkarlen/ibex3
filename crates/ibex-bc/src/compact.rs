//! Whole-module bytecode compaction pass (`ModuleBuilder::optimize_layout`):
//! 1. Dead string pruning & frequency sorting (keeping all property atoms and `ThrowError`
//!    strings `< 65536` and placing the 256 hottest strings/atoms in `0..=255` for 1-byte operands).
//! 2. Exact deduplication & frequency sorting of object and array literal templates.
//! 3. Instruction narrowing (`LoadStr8`/`16`, `LoadI16`, `LoadOne`, `*ById8`, `CallProp{0,1,2}_8`,
//!    `ThrowError8`, `NewObjectWithBuffer8`, `NewArrayWithBuffer8`, `NewArray8`,
//!    `NewClosure0`/`0_8`/`8`/`1_8`, `GetByIdx16`->`GetByIdx`, `PutByIdx16`->`PutByIdx`)
//!    with monotone fixed-point 8-bit branch relaxation (`Jmp8`, `JTrue8`, `JFalse8`,
//!    `JLess8`, `JLessN8`, `JLeN8`, `JStrictEq8`, `JStrictNeq8`, `IncAndJLessN8`,
//!    `JStrictEqI8_8`, `JStrictNeqI8_8`, `JTypeOf8`, `IterNext8`, `JNullish8`, `JNotNullish8`)
//!    and exact PC remapping of exception handlers and debug line entries.

use std::collections::HashMap;

use crate::decode::decode_inst;
use crate::format::{LiteralConst, ModuleBuilder, rd_u16, rd_u32};
use crate::opcode::Opcode;
use crate::spec::OperandKind;

#[derive(Hash, Eq, PartialEq, Clone)]
enum CanonLit {
    Undefined,
    Null,
    Bool(bool),
    F64(u64),
    Str(u32),
}

impl From<LiteralConst> for CanonLit {
    fn from(v: LiteralConst) -> Self {
        match v {
            LiteralConst::Undefined => Self::Undefined,
            LiteralConst::Null => Self::Null,
            LiteralConst::Bool(b) => Self::Bool(b),
            LiteralConst::F64(n) => Self::F64(n.to_bits()),
            LiteralConst::Str(id) => Self::Str(id),
        }
    }
}

struct ParsedInst {
    old_pc: usize,
    op: Opcode,
    raw: Vec<u8>,
    target_idx: Option<usize>,
}

pub(crate) fn optimize_module_layout(mb: &mut ModuleBuilder) {
    let nstr = mb.strings.len();
    let nobj = mb.obj_tmpls.len();
    let narr = mb.arr_tmpls.len();

    let mut str_used = vec![false; nstr];
    let mut str_needs_u16 = vec![false; nstr];
    let mut str_hot_weight = vec![0u64; nstr];
    let mut str_key_refs = vec![0u64; nstr];
    let mut obj_refs = vec![0u64; nobj];
    let mut arr_refs = vec![0u64; narr];

    if let Some(sf) = mb.source_file
        && (sf as usize) < nstr
    {
        str_used[sf as usize] = true;
    }
    for sf in mb.func_source_files.iter().flatten() {
        if (*sf as usize) < nstr {
            str_used[*sf as usize] = true;
        }
    }
    for &pk in &mb.func_packages {
        if pk != u32::MAX && (pk as usize) < nstr {
            str_used[pk as usize] = true;
        }
    }
    for f in &mb.funcs {
        if (f.name_str as usize) < nstr {
            str_used[f.name_str as usize] = true;
        }
        let code = &f.code;
        let mut pc = 0usize;
        while pc < code.len() {
            let Ok(inst) = decode_inst(code, pc) else {
                return;
            };
            let ins = &code[pc..pc + inst.len];
            let spec = inst.opcode.spec();
            for opnd in spec.operands {
                let off = opnd.byte_offset as usize;
                match opnd.kind {
                    OperandKind::StrU8 => {
                        let sid = ins[off] as usize;
                        if sid < nstr {
                            str_used[sid] = true;
                            str_hot_weight[sid] += 1;
                            if matches!(inst.opcode, Opcode::ThrowError | Opcode::ThrowError8) {
                                str_needs_u16[sid] = true;
                            }
                        }
                    }
                    OperandKind::StrU16 => {
                        let sid = rd_u16(ins, off) as usize;
                        if sid < nstr {
                            str_used[sid] = true;
                            str_hot_weight[sid] += 1;
                            if matches!(inst.opcode, Opcode::ThrowError | Opcode::ThrowError8) {
                                str_needs_u16[sid] = true;
                            }
                        }
                    }
                    OperandKind::StrU32 => {
                        let sid = rd_u32(ins, off) as usize;
                        if sid < nstr {
                            str_used[sid] = true;
                            str_hot_weight[sid] += 1;
                        }
                    }
                    OperandKind::AtomU8 => {
                        let aid = ins[off] as usize;
                        if aid < nstr {
                            str_used[aid] = true;
                            str_needs_u16[aid] = true;
                            str_hot_weight[aid] += 1;
                        }
                    }
                    OperandKind::AtomU16 => {
                        let aid = rd_u16(ins, off) as usize;
                        if aid < nstr {
                            str_used[aid] = true;
                            str_needs_u16[aid] = true;
                            if inst.opcode != Opcode::DeleteById {
                                str_hot_weight[aid] += 1;
                            }
                        }
                    }
                    OperandKind::ObjTmplU8 => {
                        let tid = ins[off] as usize;
                        if tid < nobj {
                            obj_refs[tid] += 1;
                        }
                    }
                    OperandKind::ObjTmplU16 => {
                        let tid = rd_u16(ins, off) as usize;
                        if tid < nobj {
                            obj_refs[tid] += 1;
                        }
                    }
                    OperandKind::ArrTmplU8 => {
                        let tid = ins[off] as usize;
                        if tid < narr {
                            arr_refs[tid] += 1;
                        }
                    }
                    OperandKind::ArrTmplU16 => {
                        let tid = rd_u16(ins, off) as usize;
                        if tid < narr {
                            arr_refs[tid] += 1;
                        }
                    }
                    _ => {}
                }
            }
            pc += inst.len;
        }
    }

    for (tid, tmpl) in mb.obj_tmpls.iter().enumerate() {
        if obj_refs[tid] == 0 {
            continue;
        }
        for &(k, v) in tmpl {
            if (k as usize) < nstr {
                str_used[k as usize] = true;
                str_key_refs[k as usize] += 1;
            }
            if let LiteralConst::Str(sid) = v
                && (sid as usize) < nstr
            {
                str_used[sid as usize] = true;
                str_hot_weight[sid as usize] += 1;
            }
        }
    }
    for (tid, tmpl) in mb.arr_tmpls.iter().enumerate() {
        if arr_refs[tid] == 0 {
            continue;
        }
        for &v in tmpl {
            if let LiteralConst::Str(sid) = v
                && (sid as usize) < nstr
            {
                str_used[sid as usize] = true;
                str_hot_weight[sid as usize] += 1;
            }
        }
    }

    // Build optimal deterministic string remap (keeping all u16-constrained strings < 65536).
    let mut live_strs: Vec<usize> = (0..nstr).filter(|&i| str_used[i]).collect();
    if live_strs.len() <= 65536 {
        live_strs.sort_by(|&a, &b| {
            str_hot_weight[b]
                .cmp(&str_hot_weight[a])
                .then_with(|| str_key_refs[b].cmp(&str_key_refs[a]))
                .then_with(|| a.cmp(&b))
        });
    } else {
        let mut atoms: Vec<usize> = live_strs
            .iter()
            .copied()
            .filter(|&i| str_needs_u16[i])
            .collect();
        let mut non_atoms: Vec<usize> = live_strs
            .iter()
            .copied()
            .filter(|&i| !str_needs_u16[i])
            .collect();
        let cmp_hot = |a: &usize, b: &usize| {
            str_hot_weight[*b]
                .cmp(&str_hot_weight[*a])
                .then_with(|| str_key_refs[*b].cmp(&str_key_refs[*a]))
                .then_with(|| a.cmp(b))
        };
        atoms.sort_by(cmp_hot);
        non_atoms.sort_by(cmp_hot);
        let non_atom_budget = 65536usize.saturating_sub(atoms.len());
        let mut ordered = Vec::with_capacity(live_strs.len());
        let (mut ai, mut ni, mut non_atoms_placed) = (0usize, 0usize, 0usize);
        while ordered.len() < 65536
            && (ai < atoms.len() || (ni < non_atoms.len() && non_atoms_placed < non_atom_budget))
        {
            let take_atom = if ai >= atoms.len() {
                false
            } else if ni >= non_atoms.len() || non_atoms_placed >= non_atom_budget {
                true
            } else {
                cmp_hot(&atoms[ai], &non_atoms[ni]).is_le()
            };
            if take_atom {
                ordered.push(atoms[ai]);
                ai += 1;
            } else {
                ordered.push(non_atoms[ni]);
                ni += 1;
                non_atoms_placed += 1;
            }
        }
        ordered.extend_from_slice(&atoms[ai..]);
        ordered.extend_from_slice(&non_atoms[ni..]);
        live_strs = ordered;
    }

    let mut str_remap = vec![u32::MAX; nstr];
    let mut new_strings = Vec::with_capacity(live_strs.len());
    let mut new_string_map = HashMap::with_capacity(live_strs.len());
    for (new_id, &old_id) in live_strs.iter().enumerate() {
        str_remap[old_id] = new_id as u32;
        let ps = mb.strings[old_id].clone();
        new_string_map.insert(ps.clone(), new_id as u32);
        new_strings.push(ps);
    }
    mb.strings = new_strings;
    mb.string_map = new_string_map;

    let remap_str = |id: u32| -> u32 {
        if (id as usize) < str_remap.len() && str_remap[id as usize] != u32::MAX {
            str_remap[id as usize]
        } else {
            id
        }
    };

    if let Some(sf) = mb.source_file {
        mb.source_file = Some(remap_str(sf));
    }
    for sf in &mut mb.func_source_files {
        if let Some(id) = *sf {
            *sf = Some(remap_str(id));
        }
    }
    for pk in &mut mb.func_packages {
        if *pk != u32::MAX {
            *pk = remap_str(*pk);
        }
    }
    for f in &mut mb.funcs {
        f.name_str = remap_str(f.name_str);
    }

    // Deduplicate & frequency-sort object and array literal templates.
    type ObjTmplGroup = (Vec<(u32, LiteralConst)>, u64, usize);
    let mut obj_canon_map: HashMap<Vec<(u32, CanonLit)>, usize> = HashMap::new();
    let mut obj_groups: Vec<ObjTmplGroup> = Vec::new();
    let mut obj_old_to_group: Vec<Option<usize>> = vec![None; nobj];
    for (old_id, tmpl) in mb.obj_tmpls.iter().enumerate() {
        if obj_refs[old_id] == 0 {
            continue;
        }
        let remapped: Vec<(u32, LiteralConst)> = tmpl
            .iter()
            .map(|&(k, v)| {
                let rv = match v {
                    LiteralConst::Str(sid) => LiteralConst::Str(remap_str(sid)),
                    other => other,
                };
                (remap_str(k), rv)
            })
            .collect();
        let key: Vec<(u32, CanonLit)> = remapped
            .iter()
            .map(|&(k, v)| (k, CanonLit::from(v)))
            .collect();
        let gid = if let Some(&g) = obj_canon_map.get(&key) {
            obj_groups[g].1 += obj_refs[old_id];
            g
        } else {
            let g = obj_groups.len();
            obj_canon_map.insert(key, g);
            obj_groups.push((remapped, obj_refs[old_id], old_id));
            g
        };
        obj_old_to_group[old_id] = Some(gid);
    }
    let mut obj_order: Vec<usize> = (0..obj_groups.len()).collect();
    obj_order.sort_by(|&a, &b| {
        obj_groups[b]
            .1
            .cmp(&obj_groups[a].1)
            .then_with(|| obj_groups[a].2.cmp(&obj_groups[b].2))
    });
    let mut obj_group_to_new = vec![0u16; obj_groups.len()];
    let mut new_obj_tmpls = Vec::with_capacity(obj_groups.len());
    for (new_id, &gid) in obj_order.iter().enumerate() {
        obj_group_to_new[gid] = new_id as u16;
        new_obj_tmpls.push(std::mem::take(&mut obj_groups[gid].0));
    }
    let obj_remap: Vec<u16> = obj_old_to_group
        .into_iter()
        .map(|g| g.map_or(0, |gid| obj_group_to_new[gid]))
        .collect();
    mb.obj_tmpls = new_obj_tmpls;

    let mut arr_canon_map: HashMap<Vec<CanonLit>, usize> = HashMap::new();
    let mut arr_groups: Vec<(Vec<LiteralConst>, u64, usize)> = Vec::new();
    let mut arr_old_to_group: Vec<Option<usize>> = vec![None; narr];
    for (old_id, tmpl) in mb.arr_tmpls.iter().enumerate() {
        if arr_refs[old_id] == 0 {
            continue;
        }
        let remapped: Vec<LiteralConst> = tmpl
            .iter()
            .map(|&v| match v {
                LiteralConst::Str(sid) => LiteralConst::Str(remap_str(sid)),
                other => other,
            })
            .collect();
        let key: Vec<CanonLit> = remapped.iter().map(|&v| CanonLit::from(v)).collect();
        let gid = if let Some(&g) = arr_canon_map.get(&key) {
            arr_groups[g].1 += arr_refs[old_id];
            g
        } else {
            let g = arr_groups.len();
            arr_canon_map.insert(key, g);
            arr_groups.push((remapped, arr_refs[old_id], old_id));
            g
        };
        arr_old_to_group[old_id] = Some(gid);
    }
    let mut arr_order: Vec<usize> = (0..arr_groups.len()).collect();
    arr_order.sort_by(|&a, &b| {
        arr_groups[b]
            .1
            .cmp(&arr_groups[a].1)
            .then_with(|| arr_groups[a].2.cmp(&arr_groups[b].2))
    });
    let mut arr_group_to_new = vec![0u16; arr_groups.len()];
    let mut new_arr_tmpls = Vec::with_capacity(arr_groups.len());
    for (new_id, &gid) in arr_order.iter().enumerate() {
        arr_group_to_new[gid] = new_id as u16;
        new_arr_tmpls.push(std::mem::take(&mut arr_groups[gid].0));
    }
    let arr_remap: Vec<u16> = arr_old_to_group
        .into_iter()
        .map(|g| g.map_or(0, |gid| arr_group_to_new[gid]))
        .collect();
    mb.arr_tmpls = new_arr_tmpls;

    // Rewrite & narrow every function's bytecode + remap handlers & lines.
    for fn_idx in 0..mb.funcs.len() {
        let old_code = &mb.funcs[fn_idx].code;
        if old_code.is_empty() {
            continue;
        }
        let mut old_pc_to_idx: HashMap<usize, usize> = HashMap::new();
        let mut raw_insts: Vec<(usize, Opcode, Vec<u8>, Option<usize>)> = Vec::new();
        let mut pc = 0usize;
        while pc < old_code.len() {
            let Ok(dec) = decode_inst(old_code, pc) else {
                break;
            };
            let idx = raw_insts.len();
            old_pc_to_idx.insert(pc, idx);
            let target_pc = dec.op.jump_target();
            raw_insts.push((
                pc,
                dec.opcode,
                old_code[pc..pc + dec.len].to_vec(),
                target_pc,
            ));
            pc += dec.len;
        }
        if pc != old_code.len() {
            continue;
        }

        let mut insts: Vec<ParsedInst> = Vec::with_capacity(raw_insts.len());
        let mut ok = true;
        for (old_pc, op, bytes, target_pc) in raw_insts {
            let target_idx = match target_pc {
                Some(tpc) => match old_pc_to_idx.get(&tpc) {
                    Some(&ti) => Some(ti),
                    None => {
                        ok = false;
                        break;
                    }
                },
                None => None,
            };
            let (new_op, new_raw) =
                narrow_non_branch(op, &bytes, &str_remap, &obj_remap, &arr_remap);
            insts.push(ParsedInst {
                old_pc,
                op: new_op,
                raw: new_raw,
                target_idx,
            });
        }
        if !ok {
            continue;
        }

        let mut new_pcs = vec![0usize; insts.len() + 1];
        loop {
            let mut off = 0usize;
            for (i, inst) in insts.iter().enumerate() {
                new_pcs[i] = off;
                off += inst.raw.len();
            }
            new_pcs[insts.len()] = off;

            let mut changed = false;
            for (i, inst) in insts.iter_mut().enumerate() {
                let Some(tidx) = inst.target_idx else {
                    continue;
                };
                let delta = (new_pcs[tidx] as isize) - (new_pcs[i] as isize);
                match inst.op {
                    Opcode::Jmp32 => {
                        if let Ok(d8) = i8::try_from(delta) {
                            inst.op = Opcode::Jmp8;
                            inst.raw = vec![Opcode::Jmp8 as u8, d8 as u8];
                            changed = true;
                        } else if let Ok(d16) = i16::try_from(delta) {
                            let [a, b] = d16.to_le_bytes();
                            inst.op = Opcode::Jmp;
                            inst.raw = vec![Opcode::Jmp as u8, a, b];
                            changed = true;
                        }
                    }
                    Opcode::Jmp => {
                        if let Ok(d8) = i8::try_from(delta) {
                            inst.op = Opcode::Jmp8;
                            inst.raw = vec![Opcode::Jmp8 as u8, d8 as u8];
                            changed = true;
                        }
                    }
                    Opcode::JTrue | Opcode::JFalse | Opcode::JNullish | Opcode::JNotNullish => {
                        if let Ok(d8) = i8::try_from(delta) {
                            let sop = match inst.op {
                                Opcode::JTrue => Opcode::JTrue8,
                                Opcode::JFalse => Opcode::JFalse8,
                                Opcode::JNullish => Opcode::JNullish8,
                                Opcode::JNotNullish => Opcode::JNotNullish8,
                                _ => unreachable!(),
                            };
                            inst.op = sop;
                            inst.raw = vec![sop as u8, inst.raw[1], d8 as u8];
                            changed = true;
                        }
                    }
                    Opcode::JLess
                    | Opcode::JLessN
                    | Opcode::JLeN
                    | Opcode::JStrictEq
                    | Opcode::JStrictNeq
                    | Opcode::IncAndJLessN
                    | Opcode::JStrictEqI8
                    | Opcode::JStrictNeqI8
                    | Opcode::JTypeOf => {
                        if let Ok(d8) = i8::try_from(delta) {
                            let sop = match inst.op {
                                Opcode::JLess => Opcode::JLess8,
                                Opcode::JLessN => Opcode::JLessN8,
                                Opcode::JLeN => Opcode::JLeN8,
                                Opcode::JStrictEq => Opcode::JStrictEq8,
                                Opcode::JStrictNeq => Opcode::JStrictNeq8,
                                Opcode::IncAndJLessN => Opcode::IncAndJLessN8,
                                Opcode::JStrictEqI8 => Opcode::JStrictEqI8_8,
                                Opcode::JStrictNeqI8 => Opcode::JStrictNeqI8_8,
                                Opcode::JTypeOf => Opcode::JTypeOf8,
                                _ => unreachable!(),
                            };
                            inst.op = sop;
                            inst.raw = vec![sop as u8, inst.raw[1], inst.raw[2], d8 as u8];
                            changed = true;
                        }
                    }
                    Opcode::IterNext => {
                        if let Ok(d8) = i8::try_from(delta) {
                            inst.op = Opcode::IterNext8;
                            inst.raw = vec![
                                Opcode::IterNext8 as u8,
                                inst.raw[1],
                                inst.raw[2],
                                inst.raw[3],
                                d8 as u8,
                            ];
                            changed = true;
                        }
                    }
                    _ => {}
                }
            }
            if !changed {
                break;
            }
        }

        let mut new_code = Vec::with_capacity(new_pcs[insts.len()]);
        for (i, inst) in insts.iter_mut().enumerate() {
            if let Some(tidx) = inst.target_idx {
                let delta = (new_pcs[tidx] as isize) - (new_pcs[i] as isize);
                match inst.op {
                    Opcode::Jmp8 => inst.raw[1] = (delta as i8) as u8,
                    Opcode::JTrue8 | Opcode::JFalse8 | Opcode::JNullish8 | Opcode::JNotNullish8 => {
                        inst.raw[2] = (delta as i8) as u8;
                    }
                    Opcode::JLess8
                    | Opcode::JLessN8
                    | Opcode::JLeN8
                    | Opcode::JStrictEq8
                    | Opcode::JStrictNeq8
                    | Opcode::IncAndJLessN8
                    | Opcode::JStrictEqI8_8
                    | Opcode::JStrictNeqI8_8
                    | Opcode::JTypeOf8 => inst.raw[3] = (delta as i8) as u8,
                    Opcode::IterNext8 => inst.raw[4] = (delta as i8) as u8,
                    Opcode::Jmp => {
                        inst.raw[1..3].copy_from_slice(&(delta as i16).to_le_bytes());
                    }
                    Opcode::JTrue | Opcode::JFalse | Opcode::JNullish | Opcode::JNotNullish => {
                        inst.raw[2..4].copy_from_slice(&(delta as i16).to_le_bytes());
                    }
                    Opcode::JLess
                    | Opcode::JLessN
                    | Opcode::JLeN
                    | Opcode::JStrictEq
                    | Opcode::JStrictNeq
                    | Opcode::IncAndJLessN
                    | Opcode::JStrictEqI8
                    | Opcode::JStrictNeqI8
                    | Opcode::JTypeOf => {
                        inst.raw[3..5].copy_from_slice(&(delta as i16).to_le_bytes());
                    }
                    Opcode::IterNext => {
                        inst.raw[4..6].copy_from_slice(&(delta as i16).to_le_bytes());
                    }
                    Opcode::Jmp32 => {
                        inst.raw[1..5].copy_from_slice(&(delta as i32).to_le_bytes());
                    }
                    _ => {}
                }
            }
            new_code.extend_from_slice(&inst.raw);
        }

        let old_len = mb.funcs[fn_idx].code.len();
        let new_len = new_code.len();
        let map_pc = |old_p: u32| -> u32 {
            let op = old_p as usize;
            if op == old_len {
                return new_len as u32;
            }
            if let Some(&idx) = old_pc_to_idx.get(&op) {
                return new_pcs[idx] as u32;
            }
            let pos = insts.partition_point(|ins| ins.old_pc <= op);
            if pos == 0 {
                0
            } else {
                new_pcs[(pos - 1).min(insts.len() - 1)] as u32
            }
        };

        for h in &mut mb.funcs[fn_idx].handlers {
            h.try_start = map_pc(h.try_start);
            h.try_end = map_pc(h.try_end);
            h.handler_pc = map_pc(h.handler_pc);
        }
        if let Some(lines) = mb.func_lines.get_mut(fn_idx) {
            for e in lines.iter_mut() {
                e.pc = map_pc(e.pc);
            }
            lines.sort_by_key(|e| e.pc);
            lines.dedup_by(|b, a| a.pc == b.pc && a.line == b.line && a.col == b.col);
        }
        mb.funcs[fn_idx].code = new_code;
    }
}

fn narrow_non_branch(
    op: Opcode,
    ins: &[u8],
    str_remap: &[u32],
    obj_remap: &[u16],
    arr_remap: &[u16],
) -> (Opcode, Vec<u8>) {
    let rstr = |id: u32| -> u32 {
        str_remap
            .get(id as usize)
            .copied()
            .filter(|&v| v != u32::MAX)
            .unwrap_or(id)
    };
    let robj = |id: u16| -> u16 { obj_remap.get(id as usize).copied().unwrap_or(id) };
    let rarr = |id: u16| -> u16 { arr_remap.get(id as usize).copied().unwrap_or(id) };

    match op {
        Opcode::LoadI8 if ins[2] as i8 == 1 => {
            (Opcode::LoadOne, vec![Opcode::LoadOne as u8, ins[1]])
        }
        Opcode::LoadI8 if ins[2] as i8 == 0 => {
            (Opcode::LoadZero, vec![Opcode::LoadZero as u8, ins[1]])
        }
        Opcode::LoadI32 => {
            let imm = i32::from_le_bytes([ins[2], ins[3], ins[4], ins[5]]);
            if imm == 0 {
                (Opcode::LoadZero, vec![Opcode::LoadZero as u8, ins[1]])
            } else if imm == 1 {
                (Opcode::LoadOne, vec![Opcode::LoadOne as u8, ins[1]])
            } else if let Ok(v8) = i8::try_from(imm) {
                (Opcode::LoadI8, vec![Opcode::LoadI8 as u8, ins[1], v8 as u8])
            } else if let Ok(v16) = i16::try_from(imm) {
                let [a, b] = v16.to_le_bytes();
                (Opcode::LoadI16, vec![Opcode::LoadI16 as u8, ins[1], a, b])
            } else {
                (op, ins.to_vec())
            }
        }
        Opcode::LoadI16 => {
            let imm = i16::from_le_bytes([ins[2], ins[3]]);
            if imm == 0 {
                (Opcode::LoadZero, vec![Opcode::LoadZero as u8, ins[1]])
            } else if imm == 1 {
                (Opcode::LoadOne, vec![Opcode::LoadOne as u8, ins[1]])
            } else if let Ok(v8) = i8::try_from(imm) {
                (Opcode::LoadI8, vec![Opcode::LoadI8 as u8, ins[1], v8 as u8])
            } else {
                (op, ins.to_vec())
            }
        }
        Opcode::LoadStr | Opcode::LoadStr16 | Opcode::LoadStr8 => {
            let old_sid = match op {
                Opcode::LoadStr => rd_u32(ins, 2),
                Opcode::LoadStr16 => rd_u16(ins, 2) as u32,
                Opcode::LoadStr8 => ins[2] as u32,
                _ => unreachable!(),
            };
            let sid = rstr(old_sid);
            if sid <= u8::MAX as u32 {
                (
                    Opcode::LoadStr8,
                    vec![Opcode::LoadStr8 as u8, ins[1], sid as u8],
                )
            } else if sid <= u16::MAX as u32 {
                let [a, b] = (sid as u16).to_le_bytes();
                (Opcode::LoadStr16, vec![Opcode::LoadStr16 as u8, ins[1], a, b])
            } else {
                let [a, b, c, d] = sid.to_le_bytes();
                (
                    Opcode::LoadStr,
                    vec![Opcode::LoadStr as u8, ins[1], a, b, c, d],
                )
            }
        }
        Opcode::ThrowError | Opcode::ThrowError8 => {
            let old_sid = if op == Opcode::ThrowError {
                rd_u16(ins, 2) as u32
            } else {
                ins[2] as u32
            };
            let sid = rstr(old_sid);
            if sid <= u8::MAX as u32 {
                (
                    Opcode::ThrowError8,
                    vec![Opcode::ThrowError8 as u8, ins[1], sid as u8],
                )
            } else {
                let [a, b] = (sid as u16).to_le_bytes();
                (
                    Opcode::ThrowError,
                    vec![Opcode::ThrowError as u8, ins[1], a, b],
                )
            }
        }
        Opcode::GetById | Opcode::GetById8 => {
            let (old_a, ic) = if op == Opcode::GetById {
                (rd_u16(ins, 3) as u32, ins[5])
            } else {
                (ins[3] as u32, ins[4])
            };
            let atom = rstr(old_a);
            if atom <= u8::MAX as u32 {
                (
                    Opcode::GetById8,
                    vec![Opcode::GetById8 as u8, ins[1], ins[2], atom as u8, ic],
                )
            } else {
                let [a, b] = (atom as u16).to_le_bytes();
                (
                    Opcode::GetById,
                    vec![Opcode::GetById as u8, ins[1], ins[2], a, b, ic],
                )
            }
        }
        Opcode::PutById | Opcode::PutById8 => {
            let (old_a, ic) = if op == Opcode::PutById {
                (rd_u16(ins, 3) as u32, ins[5])
            } else {
                (ins[3] as u32, ins[4])
            };
            let atom = rstr(old_a);
            if atom <= u8::MAX as u32 {
                (
                    Opcode::PutById8,
                    vec![Opcode::PutById8 as u8, ins[1], ins[2], atom as u8, ic],
                )
            } else {
                let [a, b] = (atom as u16).to_le_bytes();
                (
                    Opcode::PutById,
                    vec![Opcode::PutById as u8, ins[1], ins[2], a, b, ic],
                )
            }
        }
        Opcode::CallProp0 | Opcode::CallProp0_8 => {
            let (old_a, ic) = if op == Opcode::CallProp0 {
                (rd_u16(ins, 3) as u32, ins[5])
            } else {
                (ins[3] as u32, ins[4])
            };
            let atom = rstr(old_a);
            if atom <= u8::MAX as u32 {
                (
                    Opcode::CallProp0_8,
                    vec![Opcode::CallProp0_8 as u8, ins[1], ins[2], atom as u8, ic],
                )
            } else {
                let [a, b] = (atom as u16).to_le_bytes();
                (
                    Opcode::CallProp0,
                    vec![Opcode::CallProp0 as u8, ins[1], ins[2], a, b, ic],
                )
            }
        }
        Opcode::CallProp1 | Opcode::CallProp1_8 => {
            let (old_a, ic) = if op == Opcode::CallProp1 {
                (rd_u16(ins, 4) as u32, ins[6])
            } else {
                (ins[4] as u32, ins[5])
            };
            let atom = rstr(old_a);
            if atom <= u8::MAX as u32 {
                (
                    Opcode::CallProp1_8,
                    vec![
                        Opcode::CallProp1_8 as u8,
                        ins[1],
                        ins[2],
                        ins[3],
                        atom as u8,
                        ic,
                    ],
                )
            } else {
                let [a, b] = (atom as u16).to_le_bytes();
                (
                    Opcode::CallProp1,
                    vec![Opcode::CallProp1 as u8, ins[1], ins[2], ins[3], a, b, ic],
                )
            }
        }
        Opcode::CallProp2 | Opcode::CallProp2_8 => {
            let (old_a, ic) = if op == Opcode::CallProp2 {
                (rd_u16(ins, 5) as u32, ins[7])
            } else {
                (ins[5] as u32, ins[6])
            };
            let atom = rstr(old_a);
            if atom <= u8::MAX as u32 {
                (
                    Opcode::CallProp2_8,
                    vec![
                        Opcode::CallProp2_8 as u8,
                        ins[1],
                        ins[2],
                        ins[3],
                        ins[4],
                        atom as u8,
                        ic,
                    ],
                )
            } else {
                let [a, b] = (atom as u16).to_le_bytes();
                (
                    Opcode::CallProp2,
                    vec![
                        Opcode::CallProp2 as u8,
                        ins[1],
                        ins[2],
                        ins[3],
                        ins[4],
                        a,
                        b,
                        ic,
                    ],
                )
            }
        }
        Opcode::GetGlobalById | Opcode::GetGlobalById8 => {
            let (old_a, ic) = if op == Opcode::GetGlobalById {
                (rd_u16(ins, 2) as u32, ins[4])
            } else {
                (ins[2] as u32, ins[3])
            };
            let atom = rstr(old_a);
            if atom <= u8::MAX as u32 {
                (
                    Opcode::GetGlobalById8,
                    vec![Opcode::GetGlobalById8 as u8, ins[1], atom as u8, ic],
                )
            } else {
                let [a, b] = (atom as u16).to_le_bytes();
                (
                    Opcode::GetGlobalById,
                    vec![Opcode::GetGlobalById as u8, ins[1], a, b, ic],
                )
            }
        }
        Opcode::PutGlobalById | Opcode::PutGlobalById8 => {
            let (old_a, ic) = if op == Opcode::PutGlobalById {
                (rd_u16(ins, 2) as u32, ins[4])
            } else {
                (ins[2] as u32, ins[3])
            };
            let atom = rstr(old_a);
            if atom <= u8::MAX as u32 {
                (
                    Opcode::PutGlobalById8,
                    vec![Opcode::PutGlobalById8 as u8, ins[1], atom as u8, ic],
                )
            } else {
                let [a, b] = (atom as u16).to_le_bytes();
                (
                    Opcode::PutGlobalById,
                    vec![Opcode::PutGlobalById as u8, ins[1], a, b, ic],
                )
            }
        }
        Opcode::DeleteById => {
            let atom = rstr(rd_u16(ins, 3) as u32) as u16;
            let [a, b] = atom.to_le_bytes();
            (
                Opcode::DeleteById,
                vec![Opcode::DeleteById as u8, ins[1], ins[2], a, b],
            )
        }
        Opcode::NewObjectWithBuffer | Opcode::NewObjectWithBuffer8 => {
            let old_t = if op == Opcode::NewObjectWithBuffer {
                rd_u16(ins, 2)
            } else {
                ins[2] as u16
            };
            let tid = robj(old_t);
            if tid <= u8::MAX as u16 {
                (
                    Opcode::NewObjectWithBuffer8,
                    vec![Opcode::NewObjectWithBuffer8 as u8, ins[1], tid as u8],
                )
            } else {
                let [a, b] = tid.to_le_bytes();
                (
                    Opcode::NewObjectWithBuffer,
                    vec![Opcode::NewObjectWithBuffer as u8, ins[1], a, b],
                )
            }
        }
        Opcode::NewArrayWithBuffer | Opcode::NewArrayWithBuffer8 => {
            let old_t = if op == Opcode::NewArrayWithBuffer {
                rd_u16(ins, 2)
            } else {
                ins[2] as u16
            };
            let tid = rarr(old_t);
            if tid <= u8::MAX as u16 {
                (
                    Opcode::NewArrayWithBuffer8,
                    vec![Opcode::NewArrayWithBuffer8 as u8, ins[1], tid as u8],
                )
            } else {
                let [a, b] = tid.to_le_bytes();
                (
                    Opcode::NewArrayWithBuffer,
                    vec![Opcode::NewArrayWithBuffer as u8, ins[1], a, b],
                )
            }
        }
        Opcode::NewArray => {
            let cap = rd_u16(ins, 2);
            if cap <= u8::MAX as u16 {
                (
                    Opcode::NewArray8,
                    vec![Opcode::NewArray8 as u8, ins[1], cap as u8],
                )
            } else {
                (op, ins.to_vec())
            }
        }
        Opcode::GetByIdx16 => {
            let idx = rd_u16(ins, 3);
            if idx <= u8::MAX as u16 {
                (
                    Opcode::GetByIdx,
                    vec![Opcode::GetByIdx as u8, ins[1], ins[2], idx as u8],
                )
            } else {
                (op, ins.to_vec())
            }
        }
        Opcode::PutByIdx16 => {
            let idx = rd_u16(ins, 3);
            if idx <= u8::MAX as u16 {
                (
                    Opcode::PutByIdx,
                    vec![Opcode::PutByIdx as u8, ins[1], ins[2], idx as u8],
                )
            } else {
                (op, ins.to_vec())
            }
        }
        Opcode::NewClosure => {
            let fid = rd_u16(ins, 2);
            let nuv = ins[4];
            if nuv == 0 {
                if fid <= u8::MAX as u16 {
                    (
                        Opcode::NewClosure0_8,
                        vec![Opcode::NewClosure0_8 as u8, ins[1], fid as u8],
                    )
                } else {
                    let [a, b] = fid.to_le_bytes();
                    (
                        Opcode::NewClosure0,
                        vec![Opcode::NewClosure0 as u8, ins[1], a, b],
                    )
                }
            } else if fid <= u8::MAX as u16 {
                (
                    Opcode::NewClosure8,
                    vec![Opcode::NewClosure8 as u8, ins[1], fid as u8, nuv],
                )
            } else {
                (op, ins.to_vec())
            }
        }
        Opcode::NewClosure0 => {
            let fid = rd_u16(ins, 2);
            if fid <= u8::MAX as u16 {
                (
                    Opcode::NewClosure0_8,
                    vec![Opcode::NewClosure0_8 as u8, ins[1], fid as u8],
                )
            } else {
                (op, ins.to_vec())
            }
        }
        Opcode::NewClosure1 => {
            let fid = rd_u16(ins, 2);
            if fid <= u8::MAX as u16 {
                (
                    Opcode::NewClosure1_8,
                    vec![Opcode::NewClosure1_8 as u8, ins[1], fid as u8, ins[4]],
                )
            } else {
                (op, ins.to_vec())
            }
        }
        _ => (op, ins.to_vec()),
    }
}
