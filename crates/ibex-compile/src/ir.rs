//! Flat control flow with symbolic labels. Byte offsets exist only after relaxation.
//!
//! @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — instruction-relative branches

use ibex_bc::{ExceptionHandler, LineEntry, Opcode};

use crate::{CompileError, Result, debug_info::{LineIndex, build_line_table}};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Label(pub(crate) usize);

#[derive(Clone)]
pub(crate) enum Instruction {
    Bytes(Vec<u8>),
    Branch {
        op: Opcode,
        regs: Vec<u8>,
        /// Optional non-register immediate encoded right after `regs` (e.g. `JTypeOf` tag).
        imm: Option<u8>,
        target: Label,
        wide: bool,
    },
    Label(Label),
}

#[inline]
fn branch_reg_count(op: Opcode, len: usize) -> usize {
    if matches!(op, Opcode::JStrictEqI8 | Opcode::JStrictNeqI8) {
        1
    } else {
        len
    }
}

#[derive(Default)]
pub(crate) struct Ir {
    pub(crate) instructions: Vec<Instruction>,
    pub(crate) spans: Vec<Option<u32>>,
    pub(crate) current_span: Option<u32>,
    pub(crate) unit_start: Option<u32>,
    pub(crate) labels: usize,
    pub(crate) handlers: Vec<(Label, Label, Label, u8)>,
    /// Instruction index of proven-pure `GetById` -> whether the own data property value is provably primitive.
    pub(crate) pure_prop_reads: crate::pool::FxHashMap<usize, bool>,
    pub(crate) private_cells: Registers,
    /// Module string ids of `typeof` result names, mapped to their `JTypeOf` tags.
    pub(crate) typeof_strs: crate::pool::FxHashMap<u32, u8>,
}

impl Ir {
    pub fn set_span(&mut self, span: Option<u32>) -> Option<u32> {
        std::mem::replace(&mut self.current_span, span)
    }

    pub fn set_unit_start(&mut self, span: Option<u32>) {
        self.unit_start = span;
    }

    pub fn label(&mut self) -> Label {
        let label = Label(self.labels);
        self.labels += 1;
        label
    }

    pub fn bind(&mut self, label: Label) {
        self.instructions.push(Instruction::Label(label));
        self.spans.push(self.current_span);
    }

    pub fn emit(&mut self, op: Opcode, operands: &[u8]) {
        debug_assert_eq!(op.byte_len(), operands.len() + 1, "{op:?}");
        let mut bytes = vec![op as u8];
        bytes.extend_from_slice(operands);
        self.instructions.push(Instruction::Bytes(bytes));
        self.spans.push(self.current_span);
    }

    pub fn branch(&mut self, op: Opcode, regs: &[u8], target: Label) {
        self.instructions.push(Instruction::Branch {
            op,
            regs: regs.to_vec(),
            imm: None,
            target,
            wide: false,
        });
        self.spans.push(self.current_span);
    }

    /// `IterNext dst, iterator, next` branch to `done` (see `ibex_bc::Opcode::IterNext`).
    pub fn branch_iter_next(&mut self, dst: u8, iterator: u8, next: u8, done: Label) {
        self.branch(Opcode::IterNext, &[dst, iterator, next], done);
    }

    /// `JTypeOf value, tag` branch (see `ibex_bc::spec::TYPEOF_TAG_*`).
    pub fn branch_typeof(&mut self, value: u8, tag: u8, target: Label) {
        self.instructions.push(Instruction::Branch {
            op: Opcode::JTypeOf,
            regs: vec![value],
            imm: Some(tag),
            target,
            wide: false,
        });
        self.spans.push(self.current_span);
    }

    pub fn jump(&mut self, target: Label) {
        self.branch(Opcode::Jmp, &[], target);
    }

    pub fn handler(&mut self, start: Label, end: Label, handler: Label, reg: u8) {
        self.handlers.push((start, end, handler, reg));
    }

    fn positions(&self) -> (Vec<usize>, Vec<usize>) {
        let mut labels = vec![usize::MAX; self.labels];
        let mut positions = Vec::with_capacity(self.instructions.len());
        let mut offset = 0;
        for instruction in &self.instructions {
            positions.push(offset);
            match instruction {
                Instruction::Label(Label(id)) => labels[*id] = offset,
                Instruction::Bytes(bytes) => offset += bytes.len(),
                Instruction::Branch { op, wide, .. } => {
                    offset += if !wide {
                        op.byte_len()
                    } else if *op == Opcode::Jmp {
                        5
                    } else {
                        op.byte_len() + 8
                    };
                }
            }
        }
        (positions, labels)
    }

    pub fn finish(
        self,
        temp_start: u16,
        num_params: u16,
        max_regs: &mut u16,
        line_index: &LineIndex<'_>,
    ) -> Result<(Vec<u8>, Vec<ExceptionHandler>, Vec<LineEntry>)> {
        self.finish_with_module(temp_start, num_params, max_regs, line_index, None)
    }

    pub fn finish_with_module(
        mut self,
        temp_start: u16,
        num_params: u16,
        max_regs: &mut u16,
        line_index: &LineIndex<'_>,
        module: Option<&mut ibex_bc::ModuleBuilder>,
    ) -> Result<(Vec<u8>, Vec<ExceptionHandler>, Vec<LineEntry>)> {
        if self.pure_prop_reads.len() >= 2 {
            crate::opt::property_cse(&mut self, max_regs);
        }
        let private_cells = self.private_cells;
        crate::peephole::optimize_cells(&mut self, private_cells, max_regs);
        let hoisted_this = self.hoist_load_this(temp_start, max_regs);
        self.forward_moves(temp_start);
        if let Some(r_this) = hoisted_this {
            self.revert_unforwarded_load_this(r_this);
        }
        if let Some(module) = module {
            crate::opt::scalar_replace_dead_literals(&mut self, module, max_regs);
            self.forward_moves(temp_start);
        }
        crate::opt::fuse(&mut self);
        crate::opt::peephole(&mut self, temp_start);
        crate::opt::dedupe_constant_loads(&mut self);
        if self.fold_const_branches_and_dce() {
            self.remove_fallthrough_jumps();
            crate::opt::peephole(&mut self, temp_start);
        } else {
            self.remove_fallthrough_jumps();
        }
        *max_regs = self.compute_max_regs(num_params);
        crate::opt::fuse_upval_runs(&mut self);
        loop {
            let (positions, labels) = self.positions();
            let mut changed = false;
            for (index, instruction) in self.instructions.iter_mut().enumerate() {
                if let Instruction::Branch {
                    target: Label(target),
                    wide,
                    ..
                } = instruction
                {
                    if labels[*target] == usize::MAX {
                        return Err(CompileError::new("unbound control-flow label"));
                    }
                    let delta = labels[*target] as i64 - positions[index] as i64;
                    if !*wide && i16::try_from(delta).is_err() {
                        *wide = true;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let (positions, labels) = self.positions();
        let mut code = Vec::new();
        for (index, instruction) in self.instructions.iter().enumerate() {
            match instruction {
                Instruction::Label(_) => {}
                Instruction::Bytes(bytes) => code.extend_from_slice(bytes),
                Instruction::Branch {
                    op,
                    regs,
                    imm,
                    target: Label(target),
                    wide,
                } => {
                    let start = positions[index];
                    if !wide {
                        code.push(*op as u8);
                        code.extend_from_slice(regs);
                        code.extend(*imm);
                        code.extend_from_slice(
                            &((labels[*target] as i64 - start as i64) as i16).to_le_bytes(),
                        );
                    } else {
                        // Conditional branches have no wide encoding. A nearby trampoline
                        // preserves even the side effect of IncAndJLessN / IterNext exactly once.
                        let long_start = if *op == Opcode::Jmp {
                            start
                        } else {
                            code.push(*op as u8);
                            code.extend_from_slice(regs);
                            code.extend(*imm);
                            code.extend_from_slice(&((op.byte_len() + 3) as i16).to_le_bytes());
                            code.extend_from_slice(&[Opcode::Jmp as u8, 8, 0]);
                            start + op.byte_len() + 3
                        };
                        let delta = i32::try_from(labels[*target] as i64 - long_start as i64)
                            .map_err(|_| {
                                CompileError::new("function jump exceeds signed 32-bit range")
                            })?;
                        code.push(Opcode::Jmp32 as u8);
                        code.extend_from_slice(&delta.to_le_bytes());
                    }
                }
            }
        }
        if self.handlers.len() > u16::MAX as usize {
            return Err(CompileError::new(
                "more than 65535 exception handlers in a function",
            ));
        }
        let handlers = self
            .handlers
            .iter()
            .map(|(start, end, handler, reg)| ExceptionHandler {
                try_start: labels[start.0] as u32,
                try_end: labels[end.0] as u32,
                handler_pc: labels[handler.0] as u32,
                exc_reg: *reg as u16,
                pad: 0,
            })
            .collect();
        let lines = build_line_table(
            &positions,
            &labels,
            &self.instructions,
            &self.spans,
            self.unit_start,
            line_index,
        );
        Ok((code, handlers, lines))
    }

    fn forward_moves(&mut self, temp_start: u16) {
        let live = self.liveness();
        let mut labels = vec![0; self.labels];
        for (index, instruction) in self.instructions.iter().enumerate() {
            if let Instruction::Label(Label(label)) = instruction {
                labels[*label] = index;
            }
        }
        let handler_ranges: Vec<(usize, usize, usize, u8)> = self
            .handlers
            .iter()
            .map(|(s, e, h, exc)| (labels[s.0], labels[e.0], labels[h.0], *exc))
            .collect();
        for i in 0..self.instructions.len() {
            let (dst, src) = match &self.instructions[i] {
                Instruction::Bytes(b)
                    if b.first() == Some(&(Opcode::Mov as u8)) && b[1] as u16 >= temp_start =>
                {
                    (b[1], b[2])
                }
                _ => continue,
            };
            if dst == src {
                self.instructions[i] = Instruction::Bytes(Vec::new());
                continue;
            }
            let mut uses = Vec::new();
            let mut crossed_edge = false;
            let mut unsafe_move = false;
            for (j, live_at) in live.iter().enumerate().skip(i + 1) {
                // If an enclosing exception handler reads `dst`, we cannot elide the Mov.
                if handler_ranges
                    .iter()
                    .any(|&(s, e, h, exc)| j >= s && j < e && dst != exc && live[h].contains(dst))
                {
                    unsafe_move = true;
                    break;
                }
                match &self.instructions[j] {
                    Instruction::Bytes(b) if !b.is_empty() => {
                        if matches!(
                            Opcode::from_u8(b[0]),
                            Some(Opcode::Call | Opcode::Construct)
                        ) && (b[2] as usize..b[2] as usize + 2 + b[3] as usize)
                            .contains(&(dst as usize))
                        {
                            unsafe_move = true;
                            break;
                        }
                        if Opcode::from_u8(b[0]) == Some(Opcode::CallBuiltin)
                            && (b[4] as usize..b[4] as usize + b[5] as usize)
                                .contains(&(dst as usize))
                        {
                            unsafe_move = true;
                            break;
                        }
                        let (reads, write) = operands(b);
                        if reads.iter().any(|&p| b[p] == dst) {
                            if crossed_edge {
                                unsafe_move = true;
                                break;
                            }
                            // Calls read an implicit contiguous window; its layout is pinned.
                            if matches!(
                                Opcode::from_u8(b[0]),
                                Some(Opcode::Call | Opcode::Construct)
                            ) {
                                unsafe_move = true;
                                break;
                            }
                            uses.push(j);
                        }
                        if let Some(position) = write {
                            if b[position] == dst {
                                break;
                            }
                            if b[position] == src {
                                crossed_edge = true;
                            }
                        }
                        if matches!(
                            Opcode::from_u8(b[0]),
                            Some(
                                Opcode::Ret
                                    | Opcode::RetUndef
                                    | Opcode::Throw
                                    | Opcode::ThrowError
                                    | Opcode::ThrowError8
                            )
                        ) {
                            break;
                        }
                    }
                    Instruction::Bytes(_) => {}
                    Instruction::Branch {
                        op,
                        regs,
                        target: Label(target),
                        ..
                    } => {
                        let reg_n = branch_reg_count(*op, regs.len());
                        let branch_reads = if *op == Opcode::IterNext {
                            &regs[1..reg_n]
                        } else {
                            &regs[..reg_n]
                        };
                        let writes_dst =
                            matches!(*op, Opcode::IncAndJLessN | Opcode::IterNext) && regs[0] == dst;
                        let live_after = live[labels[*target]].contains(dst)
                            || (*op != Opcode::Jmp
                                && live.get(j + 1).is_some_and(|l| l.contains(dst)));
                        if live_after
                            || writes_dst
                            || (branch_reads.contains(&dst) && crossed_edge)
                        {
                            unsafe_move = true;
                        } else if branch_reads.contains(&dst) {
                            uses.push(j);
                        }
                        break;
                    }
                    Instruction::Label(_) => {
                        if live_at.contains(dst) {
                            unsafe_move = true;
                        }
                        break;
                    }
                }
            }
            if unsafe_move {
                continue;
            }
            for j in uses {
                if let Instruction::Bytes(b) = &mut self.instructions[j] {
                    let (reads, _) = operands(b);
                    for &position in reads {
                        if b[position] == dst {
                            b[position] = src;
                        }
                    }
                } else if let Instruction::Branch { op, regs, .. } = &mut self.instructions[j] {
                    let reg_n = branch_reg_count(*op, regs.len());
                    let start = if *op == Opcode::IterNext { 1 } else { 0 };
                    for reg in &mut regs[start..reg_n] {
                        if *reg == dst {
                            *reg = src;
                        }
                    }
                }
            }
            self.instructions[i] = Instruction::Bytes(Vec::new());
        }
    }

    fn hoist_load_this(&mut self, temp_start: u16, max_regs: &mut u16) -> Option<u8> {
        if *max_regs >= 256 {
            return None;
        }
        let mut count = 0usize;
        for inst in &self.instructions {
            if let Instruction::Bytes(b) = inst
                && b.len() == 2
                && b[0] == Opcode::LoadThis as u8
                && b[1] as u16 >= temp_start
            {
                count += 1;
            }
        }
        if count < 2 {
            return None;
        }
        let r_this = *max_regs as u8;
        *max_regs += 1;
        let mut ins_at = 0usize;
        while ins_at < self.instructions.len() {
            match &self.instructions[ins_at] {
                Instruction::Bytes(b) if b.first() == Some(&(Opcode::NewRestArray as u8)) => {
                    ins_at += 1;
                }
                Instruction::Bytes(b) if b.is_empty() => {
                    ins_at += 1;
                }
                _ => break,
            }
        }
        for inst in &mut self.instructions {
            if let Instruction::Bytes(b) = inst
                && b.len() == 2
                && b[0] == Opcode::LoadThis as u8
                && b[1] as u16 >= temp_start
            {
                let dst = b[1];
                *b = vec![Opcode::Mov as u8, dst, r_this];
            }
        }
        self.instructions
            .insert(ins_at, Instruction::Bytes(vec![Opcode::LoadThis as u8, r_this]));
        if ins_at <= self.spans.len() {
            self.spans.insert(ins_at, None);
        }
        Some(r_this)
    }

    fn revert_unforwarded_load_this(&mut self, r_this: u8) {
        for inst in &mut self.instructions {
            if let Instruction::Bytes(b) = inst
                && b.len() == 3
                && b[0] == Opcode::Mov as u8
                && b[2] == r_this
            {
                let dst = b[1];
                *b = vec![Opcode::LoadThis as u8, dst];
            }
        }
    }

    fn fold_const_branches_and_dce(&mut self) -> bool {
        let mut changed = false;
        let mut known = [None::<bool>; 256];
        for inst in &mut self.instructions {
            match inst {
                Instruction::Label(_) => {
                    known = [None; 256];
                }
                Instruction::Bytes(b) if !b.is_empty() => {
                    let op = Opcode::from_u8(b[0]).unwrap();
                    if let (_, Some(wpos)) = operands(b) {
                        let wreg = b[wpos] as usize;
                        known[wreg] = match op {
                            Opcode::LoadTrue | Opcode::LoadOne => Some(true),
                            Opcode::LoadFalse
                            | Opcode::LoadZero
                            | Opcode::LoadNull
                            | Opcode::LoadUndef => Some(false),
                            Opcode::LoadI8 => Some(b[2] != 0),
                            Opcode::Mov => known[b[2] as usize],
                            _ => None,
                        };
                    }
                }
                Instruction::Bytes(_) => {}
                Instruction::Branch { op, regs, target, .. } => match *op {
                    Opcode::JTrue => {
                        if let Some(val) = known[regs[0] as usize] {
                            let tgt = *target;
                            if val {
                                *inst = Instruction::Branch {
                                    op: Opcode::Jmp,
                                    regs: Vec::new(),
                                    imm: None,
                                    target: tgt,
                                    wide: false,
                                };
                            } else {
                                *inst = Instruction::Bytes(Vec::new());
                            }
                            changed = true;
                        }
                    }
                    Opcode::JFalse => {
                        if let Some(val) = known[regs[0] as usize] {
                            let tgt = *target;
                            if !val {
                                *inst = Instruction::Branch {
                                    op: Opcode::Jmp,
                                    regs: Vec::new(),
                                    imm: None,
                                    target: tgt,
                                    wide: false,
                                };
                            } else {
                                *inst = Instruction::Bytes(Vec::new());
                            }
                            changed = true;
                        }
                    }
                    Opcode::IncAndJLessN | Opcode::IterNext => {
                        known[regs[0] as usize] = None;
                    }
                    _ => {}
                },
            }
        }

        let count = self.instructions.len();
        if count == 0 {
            return changed;
        }
        let mut label_pos = vec![usize::MAX; self.labels];
        for (idx, inst) in self.instructions.iter().enumerate() {
            if let Instruction::Label(Label(l)) = inst {
                label_pos[*l] = idx;
            }
        }
        let mut reachable = vec![false; count];
        let mut worklist = vec![0usize];
        let mut handler_added = vec![false; self.handlers.len()];
        loop {
            while let Some(mut idx) = worklist.pop() {
                while idx < count && !reachable[idx] {
                    reachable[idx] = true;
                    match &self.instructions[idx] {
                        Instruction::Bytes(b) if !b.is_empty() => {
                            if matches!(
                                Opcode::from_u8(b[0]),
                                Some(
                                    Opcode::Ret
                                        | Opcode::RetUndef
                                        | Opcode::Throw
                                        | Opcode::ThrowError
                                        | Opcode::ThrowError8
                                )
                            ) {
                                break;
                            }
                        }
                        Instruction::Branch { op, target, .. } => {
                            let tgt = label_pos[target.0];
                            if tgt < count && !reachable[tgt] {
                                worklist.push(tgt);
                            }
                            if *op == Opcode::Jmp {
                                break;
                            }
                        }
                        _ => {}
                    }
                    idx += 1;
                }
            }
            let mut added_any = false;
            for (hi, &(s, e, h, _)) in self.handlers.iter().enumerate() {
                if handler_added[hi] {
                    continue;
                }
                let sp = label_pos[s.0];
                let ep = label_pos[e.0];
                let hp = label_pos[h.0];
                if sp < ep
                    && ep <= count
                    && hp < count
                    && (sp..ep).any(|i| {
                        reachable[i]
                            && match &self.instructions[i] {
                                Instruction::Bytes(b) => !b.is_empty(),
                                Instruction::Branch { .. } => true,
                                Instruction::Label(_) => false,
                            }
                    })
                {
                    handler_added[hi] = true;
                    if !reachable[hp] {
                        worklist.push(hp);
                        added_any = true;
                    }
                }
            }
            if !added_any {
                break;
            }
        }

        for (inst, &is_reach) in self.instructions.iter_mut().zip(&reachable) {
            if !is_reach && !matches!(inst, Instruction::Label(_)) {
                let was_nonempty = match inst {
                    Instruction::Bytes(b) => !b.is_empty(),
                    _ => true,
                };
                if was_nonempty {
                    *inst = Instruction::Bytes(Vec::new());
                    changed = true;
                }
            }
        }
        if !self.handlers.is_empty() {
            let mut idx = 0usize;
            self.handlers.retain(|_| {
                let keep = handler_added[idx];
                idx += 1;
                keep
            });
        }
        changed
    }

    fn remove_fallthrough_jumps(&mut self) {
        for i in 0..self.instructions.len() {
            let Instruction::Branch {
                op: Opcode::Jmp,
                target,
                ..
            } = self.instructions[i]
            else {
                continue;
            };
            for next in &self.instructions[i + 1..] {
                match next {
                    Instruction::Bytes(b) if b.is_empty() => {}
                    Instruction::Label(label) if *label == target => {
                        self.instructions[i] = Instruction::Bytes(Vec::new());
                        break;
                    }
                    Instruction::Label(_) => {}
                    _ => break,
                }
            }
        }
    }

    fn compute_max_regs(&self, num_params: u16) -> u16 {
        let mut needed = num_params.max(1);
        for instruction in &self.instructions {
            match instruction {
                Instruction::Bytes(b) if !b.is_empty() => {
                    let (reads, write) = operands(b);
                    for &pos in reads {
                        needed = needed.max(b[pos] as u16 + 1);
                    }
                    if let Some(pos) = write {
                        needed = needed.max(b[pos] as u16 + 1);
                    }
                    match Opcode::from_u8(b[0]) {
                        Some(Opcode::Call | Opcode::Construct) => {
                            needed = needed.max(b[2] as u16 + 2 + b[3] as u16);
                        }
                        Some(Opcode::CallBuiltin) => {
                            needed = needed.max(b[4] as u16 + b[5] as u16);
                        }
                        _ => {}
                    }
                }
                Instruction::Branch { op, regs, .. } => {
                    for &r in &regs[..branch_reg_count(*op, regs.len())] {
                        needed = needed.max(r as u16 + 1);
                    }
                }
                _ => {}
            }
        }
        for &(_, _, _, exc_reg) in &self.handlers {
            needed = needed.max(exc_reg as u16 + 1);
        }
        needed.min(256)
    }

    /// @ref LLP 0007.013#23-faster-ibex-compile-precomputed-irliveness-ascii-lineindex--fast-limitsrs-irrs-debug_infors-limitsrs — precomputed InstMeta & single-pass acyclic liveness
    /// @ref LLP 0007.014#24-basic-block-backward-dataflow-in-irliveness-cratesibex-compilesrcirrs — basic-block fixpoint for cyclic/handler IR
    pub(crate) fn liveness(&self) -> Vec<Registers> {
        #[derive(Clone, Copy)]
        struct InstMeta {
            uses: Registers,
            def: u16,
            fallthrough: bool,
            branch_target: u32,
        }

        let count = self.instructions.len();
        if count == 0 {
            return Vec::new();
        }
        let mut labels = vec![0usize; self.labels];
        for (index, instruction) in self.instructions.iter().enumerate() {
            if let Instruction::Label(Label(label)) = instruction {
                labels[*label] = index;
            }
        }
        let handler_ranges: Vec<(usize, usize, usize, u8)> = self
            .handlers
            .iter()
            .map(|(s, e, h, exc)| (labels[s.0], labels[e.0], labels[h.0], *exc))
            .collect();
        let mut metas = Vec::with_capacity(count);
        let mut has_backedge = !handler_ranges.is_empty();
        for (index, instruction) in self.instructions.iter().enumerate() {
            let mut uses = Registers::default();
            let mut def = u16::MAX;
            let mut fallthrough = true;
            let mut branch_target = u32::MAX;
            match instruction {
                Instruction::Branch {
                    op,
                    regs,
                    target: Label(target),
                    ..
                } => {
                    if *op == Opcode::Jmp {
                        fallthrough = false;
                    }
                    let tgt = labels[*target];
                    branch_target = tgt as u32;
                    if tgt <= index {
                        has_backedge = true;
                    }
                    if matches!(*op, Opcode::IncAndJLessN | Opcode::IterNext) {
                        def = regs[0] as u16;
                    }
                    let reg_n = branch_reg_count(*op, regs.len());
                    let reads = if *op == Opcode::IterNext {
                        &regs[1..reg_n]
                    } else {
                        &regs[..reg_n]
                    };
                    for &reg in reads {
                        uses.insert(reg);
                    }
                }
                Instruction::Bytes(bytes) if !bytes.is_empty() => {
                    let op = Opcode::from_u8(bytes[0]);
                    if matches!(
                        op,
                        Some(
                            Opcode::Ret
                                | Opcode::RetUndef
                                | Opcode::Throw
                                | Opcode::ThrowError
                                | Opcode::ThrowError8
                        )
                    ) {
                        fallthrough = false;
                    }
                    let (reads, write) = operands(bytes);
                    if let Some(position) = write {
                        def = bytes[position] as u16;
                    }
                    for &position in reads {
                        uses.insert(bytes[position]);
                    }
                    if matches!(op, Some(Opcode::Call | Opcode::Construct)) {
                        for register in
                            bytes[2] as usize..bytes[2] as usize + 2 + bytes[3] as usize
                        {
                            uses.insert(register as u8);
                        }
                    } else if op == Some(Opcode::CallBuiltin) {
                        for register in
                            bytes[4] as usize..bytes[4] as usize + bytes[5] as usize
                        {
                            uses.insert(register as u8);
                        }
                    }
                }
                _ => {}
            }
            metas.push(InstMeta {
                uses,
                def,
                fallthrough,
                branch_target,
            });
        }

        let mut live = vec![Registers::default(); count];
        if !has_backedge {
            for index in (0..count).rev() {
                let m = metas[index];
                let mut next = if m.fallthrough && index + 1 < count {
                    live[index + 1]
                } else {
                    Registers::default()
                };
                if m.branch_target != u32::MAX {
                    next.union(live[m.branch_target as usize]);
                }
                if m.def != u16::MAX {
                    next.remove(m.def as u8);
                }
                next.union(m.uses);
                live[index] = next;
            }
            return live;
        }

        // Partition instructions into basic blocks (also splitting on exception handler
        // boundaries so every instruction in a block shares the exact same covering handlers).
        let mut is_leader = vec![false; count];
        is_leader[0] = true;
        for (index, m) in metas.iter().enumerate() {
            if matches!(self.instructions[index], Instruction::Label(_)) {
                is_leader[index] = true;
            }
            if m.branch_target != u32::MAX {
                is_leader[m.branch_target as usize] = true;
                if index + 1 < count {
                    is_leader[index + 1] = true;
                }
            } else if !m.fallthrough && index + 1 < count {
                is_leader[index + 1] = true;
            }
        }
        for &(s, e, h, _) in &handler_ranges {
            if s < count {
                is_leader[s] = true;
            }
            if e < count {
                is_leader[e] = true;
            }
            if h < count {
                is_leader[h] = true;
            }
        }

        struct Block {
            start: u32,
            end: u32,
            bb_use: Registers,
            bb_kill: Registers,
            fallthrough_succ: u32,
            branch_succ: u32,
        }

        let mut inst_to_block = vec![0u32; count];
        let mut block_starts = Vec::new();
        for (i, &lead) in is_leader.iter().enumerate() {
            if lead {
                inst_to_block[i] = block_starts.len() as u32;
                block_starts.push(i as u32);
            }
        }
        let n_blocks = block_starts.len();
        let mut blocks = Vec::with_capacity(n_blocks);
        for b in 0..n_blocks {
            let start = block_starts[b] as usize;
            let end = if b + 1 < n_blocks {
                block_starts[b + 1] as usize
            } else {
                count
            };
            let mut bb_use = Registers::default();
            let mut bb_kill = Registers::default();
            for idx in (start..end).rev() {
                let m = metas[idx];
                if m.def != u16::MAX {
                    let d = m.def as u8;
                    bb_use.remove(d);
                    bb_kill.insert(d);
                }
                bb_use.union(m.uses);
            }
            let last_m = metas[end - 1];
            let fallthrough_succ = if last_m.fallthrough && end < count {
                (b + 1) as u32
            } else {
                u32::MAX
            };
            let branch_succ = if last_m.branch_target != u32::MAX {
                inst_to_block[last_m.branch_target as usize]
            } else {
                u32::MAX
            };
            blocks.push(Block {
                start: start as u32,
                end: end as u32,
                bb_use,
                bb_kill,
                fallthrough_succ,
                branch_succ,
            });
        }

        let has_handlers = !handler_ranges.is_empty();
        let block_handlers: Vec<(u32, u32, u32, u8)> = handler_ranges
            .iter()
            .map(|&(s, e, h, exc)| (s as u32, e as u32, inst_to_block[h], exc))
            .collect();
        let mut bb_live_in = vec![Registers::default(); n_blocks];
        loop {
            let mut changed = false;
            for b in (0..n_blocks).rev() {
                let blk = &blocks[b];
                let mut out = if blk.fallthrough_succ != u32::MAX {
                    bb_live_in[blk.fallthrough_succ as usize]
                } else {
                    Registers::default()
                };
                if blk.branch_succ != u32::MAX {
                    out.union(bb_live_in[blk.branch_succ as usize]);
                }
                let mut in_set = out.diff(blk.bb_kill);
                in_set.union(blk.bb_use);
                if has_handlers {
                    for &(s, e, h_bb, exc_reg) in &block_handlers {
                        if blk.start >= s && blk.start < e {
                            let mut h_live = bb_live_in[h_bb as usize];
                            h_live.remove(exc_reg);
                            in_set.union(h_live);
                        }
                    }
                }
                if in_set != bb_live_in[b] {
                    bb_live_in[b] = in_set;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        // Expand converged per-block liveness back to per-instruction `live` in one reverse pass.
        for b in 0..n_blocks {
            let blk = &blocks[b];
            let mut cur = if blk.fallthrough_succ != u32::MAX {
                bb_live_in[blk.fallthrough_succ as usize]
            } else {
                Registers::default()
            };
            if blk.branch_succ != u32::MAX {
                cur.union(bb_live_in[blk.branch_succ as usize]);
            }
            let mut exc_union = Registers::default();
            if has_handlers {
                for &(s, e, h_bb, exc_reg) in &block_handlers {
                    if blk.start >= s && blk.start < e {
                        let mut h_live = bb_live_in[h_bb as usize];
                        h_live.remove(exc_reg);
                        exc_union.union(h_live);
                    }
                }
            }
            for idx in (blk.start as usize..blk.end as usize).rev() {
                let m = metas[idx];
                if m.def != u16::MAX {
                    cur.remove(m.def as u8);
                }
                cur.union(m.uses);
                if has_handlers {
                    cur.union(exc_union);
                }
                live[idx] = cur;
            }
            debug_assert!(live[blk.start as usize] == bb_live_in[b]);
        }
        live
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct Registers([u64; 4]);

impl Registers {
    pub(crate) fn insert(&mut self, register: u8) {
        self.0[register as usize / 64] |= 1 << (register % 64);
    }
    fn remove(&mut self, register: u8) {
        self.0[register as usize / 64] &= !(1 << (register % 64));
    }
    pub(crate) fn contains(self, register: u8) -> bool {
        self.0[register as usize / 64] & (1 << (register % 64)) != 0
    }
    fn union(&mut self, other: Self) {
        for (a, b) in self.0.iter_mut().zip(other.0) {
            *a |= b;
        }
    }
    fn diff(self, kill: Self) -> Self {
        Self([
            self.0[0] & !kill.0[0],
            self.0[1] & !kill.0[1],
            self.0[2] & !kill.0[2],
            self.0[3] & !kill.0[3],
        ])
    }
}

/// Byte positions of register reads and the optional register write, derived
/// directly from [`ibex_bc::spec::OPCODE_SPECS`] with zero catch-all fallback.
///
/// @ref LLP 0005.002#step-1--const-rust-isa-descriptor-table--unified-decodeencode-in-cratesibex-bc — spec-derived liveness operands
pub(crate) fn operands(b: &[u8]) -> (&'static [usize], Option<usize>) {
    let op = Opcode::from_u8(b[0]).expect("valid opcode byte in IR");
    ibex_bc::spec::reg_offsets(op)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CompileOptions, compile_source};
    use ibex_bc::spec::{OPCODE_SPECS, OperandKind};
    use ibex_bc::verify_module_header;

    #[test]
    fn ir_operands_covers_every_opcode_without_catchall() {
        for spec in OPCODE_SPECS {
            let mut buf = vec![0u8; spec.byte_len as usize];
            buf[0] = spec.byte;
            let (reads, write) = operands(&buf);
            let expected_reads: Vec<usize> = spec
                .operands
                .iter()
                .filter(|o| o.kind.is_reg_read())
                .map(|o| o.byte_offset as usize)
                .collect();
            let expected_write = spec
                .operands
                .iter()
                .find(|o| o.kind.is_reg_write())
                .map(|o| o.byte_offset as usize);
            assert_eq!(reads, expected_reads.as_slice(), "{}", spec.name);
            assert_eq!(write, expected_write, "{}", spec.name);
        }
        // Non-writing control-flow ops must never default to `Some(1)`.
        assert_eq!(operands(&[Opcode::Jmp as u8, 0, 0]), (&[] as &[usize], None));
        assert_eq!(operands(&[Opcode::JTrue as u8, 0, 0, 0]), (&[1][..], None));
        assert_eq!(
            operands(&[Opcode::JLess as u8, 0, 0, 0, 0]),
            (&[1, 2][..], None)
        );
    }

    #[test]
    fn canonical_benchmarks_isa_headroom_telemetry() {
        let output = std::process::Command::new("node")
            .args([
                "--input-type=module",
                "-e",
                "import {allWorkloads} from './bench/workloads.mjs';for(const w of allWorkloads()){process.stdout.write(w.id+' '+Buffer.byteLength(w.src)+'\\n');process.stdout.write(w.src);}",
            ])
            .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let mut remaining = output.stdout.as_slice();
        let mut max_strings = 0u32;
        let mut max_atoms = 0u16;
        let mut max_consts = 0u32;
        let mut max_regs = 0u16;
        let mut workloads = 0usize;

        while !remaining.is_empty() {
            let newline = remaining.iter().position(|&b| b == b'\n').unwrap();
            let header = std::str::from_utf8(&remaining[..newline]).unwrap();
            let (id, len_str) = header.split_once(' ').unwrap();
            let length = len_str.parse::<usize>().unwrap();
            let source =
                std::str::from_utf8(&remaining[newline + 1..newline + 1 + length]).unwrap();
            let bytes = compile_source(
                source,
                &CompileOptions {
                    filename: format!("{id}.js"),
                    is_typescript: false,
                    ..Default::default()
                },
            )
            .unwrap_or_else(|e| panic!("{id}: {e}"));
            let module = verify_module_header(&bytes).unwrap();
            max_strings = max_strings.max(module.header.num_strings);
            max_consts = max_consts.max(module.header.num_consts);
            for fn_id in 0..module.header.num_functions {
                let meta = module.function_meta(fn_id).unwrap();
                max_regs = max_regs.max(meta.num_regs);
                let code = module.function_code(&meta).unwrap();
                let mut pc = 0usize;
                while pc < code.len() {
                    let op = Opcode::from_u8(code[pc]).unwrap();
                    let spec = op.spec();
                    let ins = &code[pc..pc + spec.byte_len as usize];
                    for opnd in spec.operands {
                        if opnd.kind == OperandKind::AtomU16 {
                            let off = opnd.byte_offset as usize;
                            let atom = u16::from_le_bytes([ins[off], ins[off + 1]]);
                            max_atoms = max_atoms.max(atom.saturating_add(1));
                        }
                    }
                    pc += spec.byte_len as usize;
                }
            }
            workloads += 1;
            remaining = &remaining[newline + 1 + length..];
        }

        println!(
            "ISA headroom telemetry ({workloads} canonical workloads): max_strings={max_strings}, max_atom_id+1={max_atoms}, max_consts={max_consts}, max_regs_per_fn={max_regs}"
        );
        assert!(workloads >= 21);
        assert!(max_regs <= 256);
        assert!(max_consts <= u16::MAX as u32);
    }

    #[test]
    fn basic_block_liveness_matches_instruction_fixpoint() {
        // Construct cyclic IR with nested loop + try/catch handler and compare
        // `Ir::liveness()` bit-for-bit against a naive per-instruction fixpoint.
        let mut ir = Ir::default();
        let l_try = ir.label();
        let l_loop = ir.label();
        let l_end_try = ir.label();
        let l_catch = ir.label();
        let l_exit = ir.label();

        ir.emit(Opcode::LoadUndef, &[1]);
        ir.emit(Opcode::LoadUndef, &[2]);
        ir.emit(Opcode::LoadUndef, &[5]);
        ir.bind(l_try);
        ir.bind(l_loop);
        ir.emit(Opcode::Add, &[3, 1, 2]);
        ir.emit(Opcode::Mov, &[1, 3]);
        ir.branch(Opcode::JTrue, &[3], l_loop);
        ir.jump(l_end_try);
        ir.bind(l_end_try);
        ir.jump(l_exit);
        ir.bind(l_catch);
        // Handler reads r5 (live across try body) and overwrites exc reg r4.
        ir.emit(Opcode::Add, &[1, 4, 5]);
        ir.bind(l_exit);
        ir.emit(Opcode::Ret, &[1]);
        ir.handler(l_try, l_end_try, l_catch, 4);

        let actual = ir.liveness();

        // Naive instruction-level reference fixpoint.
        let count = ir.instructions.len();
        let mut labels = vec![0usize; ir.labels];
        for (i, inst) in ir.instructions.iter().enumerate() {
            if let Instruction::Label(Label(l)) = inst {
                labels[*l] = i;
            }
        }
        let mut expected = vec![Registers::default(); count];
        loop {
            let mut changed = false;
            for i in (0..count).rev() {
                let mut next = Registers::default();
                let mut fallthrough = true;
                let mut def = u16::MAX;
                let mut uses = Registers::default();
                match &ir.instructions[i] {
                    Instruction::Branch { op, regs, target, .. } => {
                        if *op == Opcode::Jmp {
                            fallthrough = false;
                        }
                        next.union(expected[labels[target.0]]);
                        for &r in regs {
                            uses.insert(r);
                        }
                    }
                    Instruction::Bytes(b) if !b.is_empty() => {
                        let op = Opcode::from_u8(b[0]);
                        if matches!(op, Some(Opcode::Ret | Opcode::RetUndef | Opcode::Throw)) {
                            fallthrough = false;
                        }
                        let (reads, write) = operands(b);
                        if let Some(p) = write {
                            def = b[p] as u16;
                        }
                        for &p in reads {
                            uses.insert(b[p]);
                        }
                    }
                    _ => {}
                }
                if fallthrough && i + 1 < count {
                    next.union(expected[i + 1]);
                }
                if def != u16::MAX {
                    next.remove(def as u8);
                }
                next.union(uses);
                for &(s, e, h, exc) in &ir.handlers {
                    if i >= labels[s.0] && i < labels[e.0] {
                        let mut hl = expected[labels[h.0]];
                        hl.remove(exc);
                        next.union(hl);
                    }
                }
                if next != expected[i] {
                    expected[i] = next;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        assert_eq!(actual.len(), expected.len());
        for (i, (a, e)) in actual.iter().zip(expected.iter()).enumerate() {
            assert!(a == e, "liveness mismatch at instruction {i}");
        }
    }
}
