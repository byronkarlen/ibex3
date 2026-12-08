//! Control-flow and register type analysis pass for `.ibc` bytecode verification.

use super::*;

fn is_closure_initialized(
    fn_id: u32,
    cell_init: UpvalMask,
    child_demands: &HashMap<u32, UpvalDemands>,
) -> bool {
    let req = child_demands.get(&fn_id).copied().unwrap_or_default().cell;
    req.is_subset_of(cell_init)
}

fn join_reg_type(a: RegType, b: RegType, child_demands: &HashMap<u32, UpvalDemands>) -> RegType {
    if a == b {
        return a;
    }
    let a_init = match a {
        RegType::Closure {
            fn_id, cell_init, ..
        } => is_closure_initialized(fn_id, cell_init, child_demands),
        _ => true,
    };
    let b_init = match b {
        RegType::Closure {
            fn_id, cell_init, ..
        } => is_closure_initialized(fn_id, cell_init, child_demands),
        _ => true,
    };
    join_reg_type_core(a, b, a_init, b_init)
}

fn op_can_throw_catchable(op: Opcode) -> bool {
    !matches!(
        op,
        Opcode::LoadUndef
            | Opcode::LoadNull
            | Opcode::LoadTrue
            | Opcode::LoadFalse
            | Opcode::LoadZero
            | Opcode::LoadOne
            | Opcode::LoadThis
            | Opcode::LoadI8
            | Opcode::LoadI16
            | Opcode::LoadI32
            | Opcode::LoadConstF64
            | Opcode::LoadStr
            | Opcode::LoadStr8
            | Opcode::LoadStr16
            | Opcode::LoadGlobal
            | Opcode::Mov
            | Opcode::Jmp
            | Opcode::Jmp8
            | Opcode::Jmp32
            | Opcode::JTrue
            | Opcode::JTrue8
            | Opcode::JFalse
            | Opcode::JFalse8
            | Opcode::JNullish
            | Opcode::JNullish8
            | Opcode::JNotNullish
            | Opcode::JNotNullish8
            | Opcode::JTypeOf
            | Opcode::JTypeOf8
            | Opcode::Ret
            | Opcode::RetUndef
            | Opcode::LoadCell
            | Opcode::StoreCell
            | Opcode::GetUpval
            | Opcode::GetUpvals
            | Opcode::SetClosureUpval
            | Opcode::NewCell
            | Opcode::NewClosure
            | Opcode::NewClosure0
            | Opcode::NewClosure0_8
            | Opcode::NewClosure8
            | Opcode::NewClosure1
            | Opcode::NewClosure1_8
    )
}

/// Pass 4: Prove heap-operand and closure-layout invariants across all reachable paths.
pub(super) fn verify_heap_operands(
    module: &ModuleView<'_>,
    func_id: u32,
    decoded: &DecodedFunction,
    mut cache: Option<&mut VerifyCache>,
) -> Result<(), VerifyError> {
    if !decoded.needs_type_analysis {
        if decoded.num_upvalues > 0
            && let Some(c) = cache.as_deref_mut()
        {
            c.set(func_id, UpvalDemands::default());
        }
        return Ok(());
    }
    let mut child_demands: HashMap<u32, UpvalDemands> = HashMap::new();
    let mut scratch = AnalyzeScratch::default();
    if !decoded.closure_targets.is_empty() {
        // Discover reachable uncached closure targets that declare upvalues and compute their
        // upvalue-kind demands to a monotone fixpoint using a bottom-up dependency worklist.
        let mut target_decoded: HashMap<u32, DecodedFunction> = HashMap::new();
        let mut dependents: HashMap<u32, Vec<u32>> = HashMap::new();
        let mut reaches_root = false;
        let mut queue: VecDeque<u32> = VecDeque::new();
        for &tid in &decoded.closure_targets {
            if tid == func_id {
                reaches_root = true;
                if decoded.num_upvalues > 0 {
                    dependents.entry(func_id).or_default().push(func_id);
                }
                continue;
            }
            if !module.function_meta(tid).is_some_and(|m| m.num_upvalues > 0) {
                continue;
            }
            if decoded.num_upvalues > 0 {
                dependents.entry(tid).or_default().push(func_id);
            }
            if let Some(d) = cache.as_deref().and_then(|c| c.get(tid)) {
                child_demands.insert(tid, d);
            } else {
                queue.push_back(tid);
            }
        }
        while let Some(tid) = queue.pop_front() {
            if tid == func_id {
                reaches_root = true;
                continue;
            }
            if target_decoded.contains_key(&tid) || child_demands.contains_key(&tid) {
                continue;
            }
            let td = verify_function_structure(module, tid)?;
            for &sub in &td.closure_targets {
                if sub == func_id {
                    reaches_root = true;
                    dependents.entry(func_id).or_default().push(tid);
                } else if module.function_meta(sub).is_some_and(|m| m.num_upvalues > 0) {
                    dependents.entry(sub).or_default().push(tid);
                    if !target_decoded.contains_key(&sub) && !child_demands.contains_key(&sub) {
                        if let Some(d) = cache.as_deref().and_then(|c| c.get(sub)) {
                            child_demands.insert(sub, d);
                        } else {
                            queue.push_back(sub);
                        }
                    }
                }
            }
            target_decoded.insert(tid, td);
        }

        // Worklist fixpoint seeded in reverse fn_id order (inner closures first -> 1 pass on DAGs).
        if !target_decoded.is_empty() || (decoded.num_upvalues > 0 && reaches_root) {
            let mut ids: Vec<u32> = target_decoded.keys().copied().collect();
            ids.sort_unstable_by(|a, b| b.cmp(a));
            if decoded.num_upvalues > 0 && reaches_root {
                ids.push(func_id);
            }
            let mut wl: VecDeque<u32> = VecDeque::with_capacity(ids.len());
            let mut in_wl: HashMap<u32, bool> = HashMap::with_capacity(ids.len());
            for &id in &ids {
                wl.push_back(id);
                in_wl.insert(id, true);
            }
            while let Some(id) = wl.pop_front() {
                in_wl.insert(id, false);
                let d = if id == func_id { decoded } else { &target_decoded[&id] };
                let cur = analyze_fn_types(module, id, d, &child_demands, false, &mut scratch)?;
                let prev = child_demands.get(&id).copied().unwrap_or_default();
                let next = prev.union(cur);
                if !next.cell.bitand(next.value).is_empty() {
                    return Err(VerifyError::new(
                        "inst.upval_type",
                        format!("fn {id}: upvalue demanded as both cell and value"),
                    ));
                }
                if next != prev {
                    child_demands.insert(id, next);
                    if let Some(deps) = dependents.get(&id) {
                        for &dep in deps {
                            if !in_wl.get(&dep).copied().unwrap_or(false) {
                                in_wl.insert(dep, true);
                                wl.push_back(dep);
                            }
                        }
                    }
                }
            }
            if !reaches_root
                && let Some(c) = cache.as_deref_mut()
            {
                for &tid in target_decoded.keys() {
                    c.set(tid, child_demands.get(&tid).copied().unwrap_or_default());
                }
            }
        }
    }

    let my_demands = analyze_fn_types(module, func_id, decoded, &child_demands, true, &mut scratch)?;
    if decoded.num_upvalues > 0
        && let Some(c) = cache
    {
        c.set(func_id, my_demands);
    }
    Ok(())
}

#[derive(Default)]
struct AnalyzeScratch {
    leader_states: Vec<RegType>,
    leader_non_any: Vec<[u64; 4]>,
    leader_visited: Vec<bool>,
    in_worklist: Vec<bool>,
    worklist: VecDeque<usize>,
    state_regs: Vec<RegType>,
}

struct RegState<'a> {
    regs: &'a mut [RegType],
    non_any: [u64; 4],
}

impl<'a> RegState<'a> {
    fn reset(buf: &'a mut Vec<RegType>, nr: usize) -> Self {
        buf.clear();
        buf.resize(nr, RegType::Any);
        Self { regs: buf.as_mut_slice(), non_any: [0; 4] }
    }
    #[inline(always)]
    fn get(&self, r: usize) -> RegType { self.regs[r] }
    #[inline(always)]
    fn set(&mut self, r: usize, ty: RegType) {
        self.regs[r] = ty;
        let bit = 1u64 << (r & 63);
        if matches!(ty, RegType::Any) { self.non_any[r >> 6] &= !bit; } else { self.non_any[r >> 6] |= bit; }
    }
    #[inline(always)]
    fn load_from(&mut self, src: &[RegType], src_mask: [u64; 4]) {
        for (w, &sm) in src_mask.iter().enumerate() {
            let mut clear = self.non_any[w] & !sm;
            while clear != 0 { self.regs[(w << 6) | (clear.trailing_zeros() as usize)] = RegType::Any; clear &= clear - 1; }
            let mut copy = sm;
            while copy != 0 { let r = (w << 6) | (copy.trailing_zeros() as usize); self.regs[r] = src[r]; copy &= copy - 1; }
            self.non_any[w] = sm;
        }
    }
}

fn analyze_fn_types(
    module: &ModuleView<'_>,
    func_id: u32,
    decoded: &DecodedFunction,
    child_demands: &HashMap<u32, UpvalDemands>,
    enforce_complete: bool,
    scratch: &mut AnalyzeScratch,
) -> Result<UpvalDemands, VerifyError> {
    if !decoded.needs_type_analysis {
        return Ok(UpvalDemands::default());
    }
    let meta = module
        .function_meta(func_id)
        .ok_or_else(|| VerifyError::new("func.id", format!("bad function id {func_id}")))?;
    let code = module
        .function_code(&meta)
        .ok_or_else(|| VerifyError::new("func.code", "code range out of bounds"))?;

    let n_insts = decoded.inst_pcs.len();
    let nr = decoded.num_regs;
    let nl = decoded.num_leaders;
    let single_block = !decoded.has_jumps && decoded.handlers.is_empty();
    let leader_states = &mut scratch.leader_states;
    let leader_non_any = &mut scratch.leader_non_any;
    let leader_visited = &mut scratch.leader_visited;
    let in_worklist = &mut scratch.in_worklist;
    let worklist = &mut scratch.worklist;
    worklist.clear();
    if !single_block {
        leader_states.clear();
        leader_states.resize(nl * nr, RegType::Any);
        leader_non_any.clear();
        leader_non_any.resize(nl, [0; 4]);
        leader_visited.clear();
        leader_visited.resize(nl, false);
        in_worklist.clear();
        in_worklist.resize(nl, false);
        leader_visited[0] = true;
        in_worklist[0] = true;
    }
    worklist.push_back(0usize);
    let mut my_demands = UpvalDemands::default();
    let mut state = RegState::reset(&mut scratch.state_regs, nr);

    let join_into = |target_idx: usize,
                     incoming: &RegState,
                     leader_states: &mut [RegType],
                     leader_non_any: &mut [[u64; 4]],
                     leader_visited: &mut [bool],
                     in_worklist: &mut [bool],
                     worklist: &mut VecDeque<usize>| {
        debug_assert!(!single_block, "join_into called on single_block function");
        let lid = decoded.leader_id[target_idx] as usize;
        let base = lid * nr;
        let dst = &mut leader_states[base..base + nr];
        if !leader_visited[lid] {
            leader_visited[lid] = true;
            leader_non_any[lid] = incoming.non_any;
            for w in 0..4 {
                let mut m = incoming.non_any[w];
                while m != 0 { let r = (w << 6) | (m.trailing_zeros() as usize); dst[r] = incoming.regs[r]; m &= m - 1; }
            }
            if !in_worklist[lid] {
                in_worklist[lid] = true;
                worklist.push_back(target_idx);
            }
        } else {
            let dst_mask = &mut leader_non_any[lid];
            let mut changed = false;
            for (w, dm) in dst_mask.iter_mut().enumerate() {
                let mut active = *dm | incoming.non_any[w];
                while active != 0 {
                    let b = active.trailing_zeros() as usize;
                    let r = (w << 6) | b;
                    let joined = join_reg_type(dst[r], incoming.regs[r], child_demands);
                    if joined != dst[r] {
                        dst[r] = joined;
                        if matches!(joined, RegType::Any) {
                            *dm &= !(1u64 << b);
                        } else {
                            *dm |= 1u64 << b;
                        }
                        changed = true;
                    }
                    active &= active - 1;
                }
            }
            if changed && !in_worklist[lid] {
                in_worklist[lid] = true;
                worklist.push_back(target_idx);
            }
        }
    };

    while let Some(mut idx) = worklist.pop_front() {
        if !single_block {
            let lid = decoded.leader_id[idx] as usize;
            in_worklist[lid] = false;
            let base = lid * nr;
            state.load_from(&leader_states[base..base + nr], leader_non_any[lid]);
        }
        loop {
            let pc = decoded.inst_pcs[idx] as usize;
            let op = Opcode::from_u8(code[pc]).unwrap();
            let len = op.byte_len();
            let ins = &code[pc..pc + len];

            // Propagate exception edges from pre-instruction state for instructions that can
            // throw a catchable JS exception. Strictly infallible opcodes (e.g. GetUpval,
            // SetClosureUpval, Mov, Load*, Jmp*) cannot enter a catch handler mid-initialization.
            if !decoded.handlers.is_empty() && op_can_throw_catchable(op) {
                for &(ts, te, hidx, exc_reg) in &decoded.handlers {
                    if pc >= ts && pc < te {
                        let prev = state.get(exc_reg as usize);
                        state.set(exc_reg as usize, RegType::Any);
                        join_into(
                            hidx,
                            &state,
                            leader_states,
                            leader_non_any,
                            leader_visited,
                            in_worklist,
                            worklist,
                        );
                        state.set(exc_reg as usize, prev);
                    }
                }
            }

            let check_js_val = |ty: RegType,
                                demands: &mut UpvalDemands|
             -> Result<(), VerifyError> {
                let closure_init = match ty {
                    RegType::Closure {
                        fn_id: cfn,
                        cell_init,
                        ..
                    } => is_closure_initialized(cfn, cell_init, child_demands),
                    _ => true,
                };
                match check_js_val_operand_kind(ty, demands.cell, enforce_complete, closure_init) {
                    JsValCheckResult::Ok => Ok(()),
                    JsValCheckResult::DemandUpvalValue(u) => {
                        demands.value.set(u);
                        Ok(())
                    }
                    JsValCheckResult::DemandUpvalValues(m) => {
                        demands.value = demands.value.bitor(m);
                        Ok(())
                    }
                    JsValCheckResult::UpvalConflict(u) => Err(VerifyError::new(
                        "inst.upval_type",
                        format!("fn {func_id} pc {pc}: upval {u} used as both cell and value"),
                    )),
                    JsValCheckResult::UpvalMaskConflict => Err(VerifyError::new(
                        "inst.upval_type",
                        format!("fn {func_id} pc {pc}: merged upvalue used as both cell and value"),
                    )),
                    JsValCheckResult::CellEscape => Err(VerifyError::new(
                        "inst.cell_escape",
                        format!("fn {func_id} pc {pc}: UpvalCell cannot be used as a JS value"),
                    )),
                    JsValCheckResult::ClosureUninit => Err(VerifyError::new(
                        "inst.closure_uninit",
                        format!("fn {func_id} pc {pc}: uninitialized closure escaped"),
                    )),
                    JsValCheckResult::ClosureMissingCells(cfn) => Err(VerifyError::new(
                        "inst.closure_uninit",
                        format!("fn {func_id} pc {pc}: closure for fn {cfn} missing cell upvalues"),
                    )),
                }
            };

            let check_cell = |ty: RegType, demands: &mut UpvalDemands| -> Result<(), VerifyError> {
                match check_cell_operand_kind(ty, demands.value) {
                    CellCheckResult::OkCell => Ok(()),
                    CellCheckResult::DemandUpvalCell(u) => {
                        demands.cell.set(u);
                        Ok(())
                    }
                    CellCheckResult::UpvalConflict(u) => Err(VerifyError::new(
                        "inst.upval_type",
                        format!("fn {func_id} pc {pc}: upval {u} used as both cell and value"),
                    )),
                    CellCheckResult::WrongType => Err(VerifyError::new(
                        "inst.cell_type",
                        format!("fn {func_id} pc {pc}: expected UpvalCell operand"),
                    )),
                }
            };

            let check_not_uninit = |ty: RegType| -> Result<(), VerifyError> {
                match ty {
                    RegType::Conflict => Err(VerifyError::new(
                        "inst.cell_escape",
                        format!("fn {func_id} pc {pc}: conflicting cell/value type cannot be captured"),
                    )),
                    RegType::UninitClosure => Err(VerifyError::new(
                        "inst.closure_uninit",
                        format!("fn {func_id} pc {pc}: uninitialized closure escaped"),
                    )),
                    RegType::Closure {
                        fn_id: cfn,
                        cell_init,
                        ..
                    } if enforce_complete
                        && !is_closure_initialized(cfn, cell_init, child_demands) =>
                    {
                        Err(VerifyError::new(
                            "inst.closure_uninit",
                            format!(
                                "fn {func_id} pc {pc}: closure for fn {cfn} missing cell upvalues"
                            ),
                        ))
                    }
                    _ => Ok(()),
                }
            };

            let mut jump_target: Option<usize> = None;
            let mut falls_through = true;

            match op {
                Opcode::RetUndef | Opcode::ThrowError | Opcode::ThrowError8 => {
                    falls_through = false;
                }
                Opcode::Ret | Opcode::Throw => {
                    check_js_val(state.get(ins[1] as usize), &mut my_demands)?;
                    falls_through = false;
                }
                Opcode::LoadUndef
                | Opcode::LoadNull
                | Opcode::LoadTrue
                | Opcode::LoadFalse
                | Opcode::LoadZero
                | Opcode::LoadOne
                | Opcode::LoadThis
                | Opcode::LoadI8
                | Opcode::LoadI16
                | Opcode::LoadI32
                | Opcode::LoadConstF64
                | Opcode::GetGlobalById
                | Opcode::GetGlobalById8 => {
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::LoadStr => {
                    state.set(ins[1] as usize, RegType::ConstStr(rd_u32(ins, 2)));
                }
                Opcode::LoadStr16 => {
                    state.set(ins[1] as usize, RegType::ConstStr(rd_u16(ins, 2) as u32));
                }
                Opcode::LoadStr8 => {
                    state.set(ins[1] as usize, RegType::ConstStr(ins[2] as u32));
                }
                Opcode::LoadGlobal
                | Opcode::NewArray
                | Opcode::NewArray8
                | Opcode::NewArrayWithBuffer
                | Opcode::NewArrayWithBuffer8 => {
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::NewRestArray => {
                    // NewRestArray reads incoming frame slots `fp->regs[start..fp->argc]`, where
                    // `argc` can exceed `num_params` and reach any frame register >= `start`.
                    // Prove no `UpvalCell` or uninitialized closure can leak into the rest array.
                    let start = (ins[2] as usize).min(decoded.num_regs);
                    for &ty in &state.regs[start..decoded.num_regs] {
                        check_js_val(ty, &mut my_demands)?;
                    }
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::NewObject
                | Opcode::NewObjectWithBuffer
                | Opcode::NewObjectWithBuffer8 => {
                    state.set(ins[1] as usize, RegType::Object);
                }
                Opcode::NewObjectWithProto => {
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    state.set(ins[1] as usize, RegType::Object);
                }
                Opcode::Mov => {
                    let src_ty = state.get(ins[2] as usize);
                    state.set(ins[1] as usize, src_ty);
                }
                Opcode::Neg
                | Opcode::BitNot
                | Opcode::Not
                | Opcode::TypeOf
                | Opcode::GetLength
                | Opcode::AddI8N
                | Opcode::BitAndI8N
                | Opcode::ShlI8
                | Opcode::ShrI8
                | Opcode::UShrI8
                | Opcode::BitAndU16N
                | Opcode::GetById
                | Opcode::GetById8
                | Opcode::DeleteById
                | Opcode::IterOpen
                | Opcode::GetByIdx
                | Opcode::GetByIdx16 => {
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::ArrayPush
                | Opcode::PutById
                | Opcode::PutById8
                | Opcode::PutByIdx
                | Opcode::PutByIdx16 => {
                    check_js_val(state.get(ins[1] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                }
                Opcode::PutGlobalById
                | Opcode::PutGlobalById8
                | Opcode::IterClose
                | Opcode::RequireObject => {
                    check_js_val(state.get(ins[1] as usize), &mut my_demands)?;
                }
                Opcode::DefineOwn => {
                    check_js_val(state.get(ins[1] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[3] as usize), &mut my_demands)?;
                }
                Opcode::PutOwnBySlot => {
                    let obj_ty = state.get(ins[1] as usize);
                    if !is_valid_put_own_by_slot_obj(obj_ty) {
                        return Err(VerifyError::new(
                            "inst.object_type",
                            format!(
                                "fn {func_id} pc {pc}: PutOwnBySlot requires verified ordinary object"
                            ),
                        ));
                    }
                    check_js_val(state.get(ins[3] as usize), &mut my_demands)?;
                }
                Opcode::Add
                | Opcode::AddN
                | Opcode::Sub
                | Opcode::SubN
                | Opcode::Mul
                | Opcode::MulN
                | Opcode::Div
                | Opcode::DivN
                | Opcode::Mod
                | Opcode::BitAnd
                | Opcode::BitOr
                | Opcode::BitXor
                | Opcode::Shl
                | Opcode::Shr
                | Opcode::UShr
                | Opcode::Eq
                | Opcode::Neq
                | Opcode::StrictEq
                | Opcode::StrictNeq
                | Opcode::Lt
                | Opcode::Le
                | Opcode::Gt
                | Opcode::Ge
                | Opcode::GetByVal
                | Opcode::DeleteByVal
                | Opcode::InstanceOf
                | Opcode::In => {
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[3] as usize), &mut my_demands)?;
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::PutByVal => {
                    check_js_val(state.get(ins[1] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[3] as usize), &mut my_demands)?;
                }
                Opcode::Jmp => {
                    let rel = i16::from_le_bytes([ins[1], ins[2]]) as isize;
                    let tgt = ((pc as isize) + rel) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                    falls_through = false;
                }
                Opcode::Jmp8 => {
                    let rel = (ins[1] as i8) as isize;
                    let tgt = ((pc as isize) + rel) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                    falls_through = false;
                }
                Opcode::Jmp32 => {
                    let rel = i32::from_le_bytes([ins[1], ins[2], ins[3], ins[4]]) as isize;
                    let tgt = ((pc as isize) + rel) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                    falls_through = false;
                }
                Opcode::JTrue | Opcode::JFalse | Opcode::JNullish | Opcode::JNotNullish => {
                    check_js_val(state.get(ins[1] as usize), &mut my_demands)?;
                    let rel = i16::from_le_bytes([ins[2], ins[3]]) as isize;
                    let tgt = ((pc as isize) + rel) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                }
                Opcode::JTrue8 | Opcode::JFalse8 | Opcode::JNullish8 | Opcode::JNotNullish8 => {
                    check_js_val(state.get(ins[1] as usize), &mut my_demands)?;
                    let rel = (ins[2] as i8) as isize;
                    let tgt = ((pc as isize) + rel) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                }
                Opcode::JLess | Opcode::JLessN | Opcode::JLeN | Opcode::JStrictEq | Opcode::JStrictNeq => {
                    check_js_val(state.get(ins[1] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    let tgt = ((pc as isize) + i16::from_le_bytes([ins[3], ins[4]]) as isize) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                }
                Opcode::JLess8 | Opcode::JLessN8 | Opcode::JLeN8 | Opcode::JStrictEq8 | Opcode::JStrictNeq8 => {
                    check_js_val(state.get(ins[1] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    let tgt = ((pc as isize) + (ins[3] as i8) as isize) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                }
                Opcode::JStrictEqI8 | Opcode::JStrictNeqI8 | Opcode::JTypeOf => {
                    check_js_val(state.get(ins[1] as usize), &mut my_demands)?;
                    let tgt = ((pc as isize) + i16::from_le_bytes([ins[3], ins[4]]) as isize) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                }
                Opcode::JStrictEqI8_8 | Opcode::JStrictNeqI8_8 | Opcode::JTypeOf8 => {
                    check_js_val(state.get(ins[1] as usize), &mut my_demands)?;
                    let tgt = ((pc as isize) + (ins[3] as i8) as isize) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                }
                Opcode::IncAndJLessN => {
                    check_js_val(state.get(ins[1] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    state.set(ins[1] as usize, RegType::Any);
                    let rel = i16::from_le_bytes([ins[3], ins[4]]) as isize;
                    let tgt = ((pc as isize) + rel) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                }
                Opcode::IncAndJLessN8 => {
                    check_js_val(state.get(ins[1] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    state.set(ins[1] as usize, RegType::Any);
                    let rel = (ins[3] as i8) as isize;
                    let tgt = ((pc as isize) + rel) as usize;
                    jump_target = Some(decoded.pc_to_idx[tgt] as usize);
                }
                Opcode::IterNext | Opcode::IterNext8 => {
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[3] as usize), &mut my_demands)?;
                    let rel = if op == Opcode::IterNext {
                        i16::from_le_bytes([ins[4], ins[5]]) as isize
                    } else {
                        (ins[4] as i8) as isize
                    };
                    let tgt = ((pc as isize) + rel) as usize;
                    // On the taken (`done`) edge, C dispatch & AOT jump WITHOUT writing `dst`.
                    // Join the pre-write `state` into `tidx` so internal cells/uninit closures
                    // in `dst` cannot be silently coerced to `RegType::Any` along the taken edge.
                    join_into(
                        decoded.pc_to_idx[tgt] as usize,
                        &state,
                        leader_states,
                        leader_non_any,
                        leader_visited,
                        in_worklist,
                        worklist,
                    );
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::NewCell => {
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    state.set(ins[1] as usize, RegType::Cell);
                }
                Opcode::LoadCell => {
                    check_cell(state.get(ins[2] as usize), &mut my_demands)?;
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::StoreCell => {
                    check_cell(state.get(ins[1] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                }
                Opcode::GetUpval => {
                    state.set(ins[1] as usize, RegType::Upval(ins[2]));
                }
                Opcode::GetUpvals => {
                    let dst = ins[1] as usize;
                    let start = ins[2] as usize;
                    for i in 0..(ins[3] as usize) {
                        state.set(dst + i, RegType::Upval((start + i) as u8));
                    }
                }
                Opcode::NewClosure
                | Opcode::NewClosure0
                | Opcode::NewClosure0_8
                | Opcode::NewClosure8 => {
                    let (target_fn, nuv) = match op {
                        Opcode::NewClosure => (rd_u16(ins, 2) as u32, ins[4]),
                        Opcode::NewClosure0 => (rd_u16(ins, 2) as u32, 0),
                        Opcode::NewClosure0_8 => (ins[2] as u32, 0),
                        Opcode::NewClosure8 => (ins[2] as u32, ins[3]),
                        _ => unreachable!(),
                    };
                    state.set(
                        ins[1] as usize,
                        RegType::Closure {
                            fn_id: target_fn,
                            nuv,
                            cell_init: UpvalMask::default(),
                        },
                    );
                }
                Opcode::NewClosure1 | Opcode::NewClosure1_8 => {
                    let (target_fn, uv_reg) = if op == Opcode::NewClosure1 {
                        (rd_u16(ins, 2) as u32, ins[4] as usize)
                    } else {
                        (ins[2] as u32, ins[3] as usize)
                    };
                    let uv_ty = state.get(uv_reg);
                    let req = child_demands.get(&target_fn).copied().unwrap_or_default();
                    let mut cell_init = UpvalMask::default();
                    if req.cell.contains(0) {
                        check_cell(uv_ty, &mut my_demands)?;
                        cell_init.set(0);
                    } else if req.value.contains(0) {
                        check_js_val(uv_ty, &mut my_demands)?;
                    } else {
                        check_not_uninit(uv_ty)?;
                        if matches!(uv_ty, RegType::Cell) {
                            cell_init.set(0);
                        }
                    }
                    state.set(
                        ins[1] as usize,
                        RegType::Closure {
                            fn_id: target_fn,
                            nuv: 1,
                            cell_init,
                        },
                    );
                }
                Opcode::SetClosureUpval => {
                    let cl_r = ins[1] as usize;
                    let uv_idx = ins[2];
                    let val_ty = state.get(ins[3] as usize);
                    match state.get(cl_r) {
                        RegType::Closure {
                            fn_id: target_fn,
                            nuv,
                            mut cell_init,
                        } => {
                            if uv_idx >= nuv {
                                return Err(VerifyError::new(
                                    "inst.upval",
                                    format!(
                                        "fn {func_id} pc {pc}: SetClosureUpval slot {uv_idx} >= closure upvals {nuv}"
                                    ),
                                ));
                            }
                            let req = child_demands.get(&target_fn).copied().unwrap_or_default();
                            if req.cell.contains(uv_idx) {
                                check_cell(val_ty, &mut my_demands)?;
                                cell_init.set(uv_idx);
                            } else if req.value.contains(uv_idx) {
                                check_js_val(val_ty, &mut my_demands)?;
                            } else {
                                check_not_uninit(val_ty)?;
                                if matches!(val_ty, RegType::Cell) {
                                    cell_init.set(uv_idx);
                                }
                            }
                            state.set(
                                cl_r,
                                RegType::Closure {
                                    fn_id: target_fn,
                                    nuv,
                                    cell_init,
                                },
                            );
                        }
                        _ => {
                            return Err(VerifyError::new(
                                "inst.closure_type",
                                format!(
                                    "fn {func_id} pc {pc}: SetClosureUpval requires verified closure"
                                ),
                            ));
                        }
                    }
                }
                Opcode::Call | Opcode::Construct => {
                    let base = ins[2] as usize;
                    let argc = ins[3] as usize;
                    for &ty in &state.regs[base..base + 2 + argc] {
                        check_js_val(ty, &mut my_demands)?;
                    }
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::Call0 | Opcode::CallProp0 | Opcode::CallProp0_8 => {
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::Call1 | Opcode::CallProp1 | Opcode::CallProp1_8 | Opcode::CallThis0 => {
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[3] as usize), &mut my_demands)?;
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::Call2 | Opcode::CallProp2 | Opcode::CallProp2_8 | Opcode::CallThis1 => {
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[3] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[4] as usize), &mut my_demands)?;
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::Call3 | Opcode::CallThis2 => {
                    check_js_val(state.get(ins[2] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[3] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[4] as usize), &mut my_demands)?;
                    check_js_val(state.get(ins[5] as usize), &mut my_demands)?;
                    state.set(ins[1] as usize, RegType::Any);
                }
                Opcode::CallBuiltin => {
                    let bid = u16::from_le_bytes([ins[2], ins[3]]);
                    let base = ins[4] as usize;
                    let argc = ins[5] as usize;
                    // Enforce the explicit compiler-emitted CallBuiltin allowlist (ID + arity).
                    if !is_allowed_call_builtin(bid, argc as u8) {
                        return Err(VerifyError::new(
                            "inst.forbidden_builtin",
                            format!("fn {func_id} pc {pc}: forbidden CallBuiltin id {bid} argc {argc}"),
                        ));
                    }
                    if bid == 405 {
                        // HostCapResolve(pkg_id, cap_spec): operands MUST be static string constants
                        // matching `meta.package_str` (when attributed) and declared in `CapManifest`.
                        let (RegType::ConstStr(pkg_sid), RegType::ConstStr(cap_sid)) =
                            (state.get(base), state.get(base + 1))
                        else {
                            return Err(VerifyError::new(
                                "inst.cap_operand",
                                format!(
                                    "fn {func_id} pc {pc}: HostCapResolve requires constant string operands"
                                ),
                            ));
                        };
                        if meta.package_str != u32::MAX && pkg_sid != meta.package_str {
                            return Err(VerifyError::new(
                                "inst.cap_package",
                                format!(
                                    "fn {func_id} pc {pc}: HostCapResolve package_str {pkg_sid} does not match function package_str {}",
                                    meta.package_str
                                ),
                            ));
                        }
                        let pkg_s = module.string_to_rust(pkg_sid).ok_or_else(|| {
                            VerifyError::new("inst.cap_operand", "invalid HostCapResolve package string")
                        })?;
                        let cap_s = module.string_to_rust(cap_sid).ok_or_else(|| {
                            VerifyError::new("inst.cap_operand", "invalid HostCapResolve capability string")
                        })?;
                        let declared = module
                            .cap_manifest()
                            .is_some_and(|m| m.capabilities.iter().any(|(p, c)| p == &pkg_s && c == &cap_s));
                        if !declared {
                            return Err(VerifyError::new(
                                "inst.cap_undeclared",
                                format!(
                                    "fn {func_id} pc {pc}: HostCapResolve({pkg_s:?}, {cap_s:?}) not declared in CapManifest"
                                ),
                            ));
                        }
                    }
                    if bid == 415 {
                        // CallSuperForward reads `fp->regs[0..fp->argc]`; prove every frame register
                        // holds a valid JS value (no UpvalCell or uninitialized closure).
                        for &ty in &state.regs[0..decoded.num_regs] {
                            check_js_val(ty, &mut my_demands)?;
                        }
                    }
                    for &ty in &state.regs[base..base + argc] {
                        check_js_val(ty, &mut my_demands)?;
                    }
                    state.set(ins[1] as usize, RegType::Any);
                }
            }

            if let Some(tidx) = jump_target {
                join_into(
                    tidx,
                    &state,
                    leader_states,
                    leader_non_any,
                    leader_visited,
                    in_worklist,
                    worklist,
                );
            }
            if falls_through && idx + 1 < n_insts {
                let next_idx = idx + 1;
                if decoded.leader_id[next_idx] != u32::MAX {
                    join_into(
                        next_idx,
                        &state,
                        leader_states,
                        leader_non_any,
                        leader_visited,
                        in_worklist,
                        worklist,
                    );
                    break;
                }
                idx = next_idx;
            } else {
                break;
            }
        }
    }

    Ok(my_demands)
}

