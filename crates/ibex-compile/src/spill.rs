//! Frame-overflow spilling for functions whose owned locals or upvalues exceed
//! the 256-register bytecode window (e.g., large bundled IIFEs).
//!
//! Functions with `<= MAX_FIXED_REGS` fixed registers use zero spilling and emit
//! identical bytecode. Overflowing functions allocate one `ArrayCell` register
//! (`frame_spill.array_reg`) and store excess locals/cells/TDZ flags by slot index.
//!
//! Because `ibex-bc` Pass 4 forbids storing VM-internal `UpvalCell`s inside JS Arrays
//! (`inst.cell_escape`), any captured binding belonging to or captured by an overflowing
//! function is marked in `Analysis::array_boxed_cells` and boxed in a 1-element JS Array
//! (`[value]`) instead of `Opcode::NewCell`.

use std::collections::HashMap;

use ibex_bc::Opcode;
use oxc_ast::ast::BindingPattern;
use oxc_semantic::SymbolId;

use crate::{
    CompileError, Result,
    lower::Lower,
    scope::{Analysis, SynthId, Unit},
};

#[derive(Clone, Copy)]
pub(crate) enum CaptureSlot {
    Binding(SymbolId),
    TdzCell(SymbolId),
    ArrowThis,
    Synth(SynthId),
}

pub(crate) fn capture_slots(analysis: &Analysis<'_>, id: u16) -> Vec<CaptureSlot> {
    let mut slots = Vec::new();
    for &symbol in &analysis.upvalues[id as usize] {
        slots.push(CaptureSlot::Binding(symbol));
        if analysis.is_cell(symbol) && analysis.needs_tdz(symbol) {
            slots.push(CaptureSlot::TdzCell(symbol));
        }
    }
    if analysis.facts.arrow_this[id as usize] {
        slots.push(CaptureSlot::ArrowThis);
    }
    for &synth in &analysis.synth_upvalues[id as usize] {
        slots.push(CaptureSlot::Synth(synth));
    }
    slots
}

pub(crate) const MAX_FIXED_REGS: u16 = 180;

#[derive(Clone, Copy)]
pub(crate) enum SpillLoc {
    Local(u32),
    UpvalPack(u32),
}

impl From<u32> for SpillLoc {
    #[inline]
    fn from(slot: u32) -> Self {
        Self::Local(slot)
    }
}

pub(crate) struct UpvalLayout {
    pub direct: Vec<CaptureSlot>,
    pub packed: Vec<CaptureSlot>,
}

impl UpvalLayout {
    #[inline]
    pub fn vm_upval_count(&self) -> usize {
        self.direct.len() + usize::from(!self.packed.is_empty())
    }
}

/// Split closure capture slots into direct VM upvalues (`<= 255`) and an optional packed
/// JS-Array upvalue when a closure (e.g. top-level `await` driver on a large bundle)
/// captures more than 255 bindings.
pub(crate) fn closure_upval_layout(analysis: &Analysis<'_>, id: u16) -> UpvalLayout {
    let slots = capture_slots(analysis, id);
    if slots.len() <= 255 {
        return UpvalLayout {
            direct: slots,
            packed: Vec::new(),
        };
    }
    let mut direct = Vec::new();
    let mut packed = Vec::new();
    for slot in slots {
        let must_be_direct = matches!(
            slot,
            CaptureSlot::Synth(s) if synth_must_stay_in_reg(s) && analysis.is_synth_cell(s)
        );
        if must_be_direct {
            direct.push(slot);
        } else {
            packed.push(slot);
        }
    }
    UpvalLayout { direct, packed }
}

#[derive(Default)]
pub(crate) struct FrameSpill {
    pub array_reg: Option<u8>,
    pub upval_pack_reg: Option<u8>,
    pub next_slot: u32,
    pub locals: HashMap<SymbolId, u32>,
    pub tdz: HashMap<SymbolId, u32>,
    pub upvalues: HashMap<SymbolId, SpillLoc>,
    pub tdz_upvalues: HashMap<SymbolId, SpillLoc>,
    pub synths: HashMap<SynthId, u32>,
    pub synth_upvalues: HashMap<SynthId, SpillLoc>,
}

impl FrameSpill {
    #[inline]
    pub fn alloc_slot(&mut self) -> u32 {
        let s = self.next_slot;
        self.next_slot += 1;
        s
    }

    #[inline]
    pub fn binding_slot(&self, symbol: SymbolId) -> Option<SpillLoc> {
        self.locals
            .get(&symbol)
            .copied()
            .map(SpillLoc::Local)
            .or_else(|| self.upvalues.get(&symbol).copied())
    }

    #[inline]
    pub fn tdz_slot(&self, symbol: SymbolId) -> Option<SpillLoc> {
        self.tdz
            .get(&symbol)
            .copied()
            .map(SpillLoc::Local)
            .or_else(|| self.tdz_upvalues.get(&symbol).copied())
    }

    #[inline]
    pub fn synth_slot(&self, synth: SynthId) -> Option<SpillLoc> {
        self.synths
            .get(&synth)
            .copied()
            .map(SpillLoc::Local)
            .or_else(|| self.synth_upvalues.get(&synth).copied())
    }
}

fn synth_must_stay_in_reg(synth: SynthId) -> bool {
    matches!(
        synth,
        SynthId::ModulesArray
            | SynthId::ImportMeta
            | SynthId::ResumableSpill(_)
            | SynthId::ResumableThis(_)
            | SynthId::AsyncRawParam(_, _)
            | SynthId::AsyncRawRest(_)
    )
}

impl<'a> Analysis<'a> {
    /// Identify every function whose fixed locals + upvalues exceed `MAX_FIXED_REGS`, and
    /// mark all cell-backed symbols owned by or captured by those functions as array-boxed
    /// (`[val]`) so Pass 4 bytecode verification accepts spilling them into a JS Array.
    pub(crate) fn finalize_frame_spills(&mut self) {
        let mut owned_by: Vec<Vec<SymbolId>> = vec![Vec::new(); self.functions.len()];
        let root_scope = self.scoping.root_scope_id();
        let mut root_const_globals = Vec::new();
        for symbol in self.scoping.symbol_ids() {
            if let Some(&owner) = self.owners.get(&symbol) {
                owned_by[owner as usize].push(symbol);
            } else if self.scoping.symbol_scope_id(symbol) == root_scope
                && self.scoping.symbol_flags(symbol).is_const_variable()
                && !self
                    .writes
                    .get(&symbol)
                    .is_some_and(|w| !w.is_empty())
            {
                root_const_globals.push((symbol, self.scoping.symbol_name(symbol).to_string()));
            }
        }
        let mut owned_synths_by: Vec<Vec<SynthId>> = vec![Vec::new(); self.functions.len()];
        for (&synth, &owner) in &self.synth_owners {
            owned_synths_by[owner as usize].push(synth);
        }
        for synths in &mut owned_synths_by {
            synths.sort_unstable();
        }
        for id in 0..self.functions.len() {
            let unit = self.functions[id];
            if unit.fixed_signature().is_some() {
                continue;
            }
            let num_params = if matches!(unit, Unit::ResumableDriver(_)) {
                2
            } else if matches!(unit, Unit::Script(_)) && self.is_module {
                1
            } else if matches!(unit, Unit::DerivedEmptyConstructor(_)) {
                0
            } else {
                unit.params().map_or(0, |p| p.items.len())
            };
            let mut param_direct = 0usize;
            if let Some(params) = unit.params() {
                for param in &params.items {
                    if let BindingPattern::BindingIdentifier(b) = &param.pattern
                        && let Some(sym) = b.symbol_id.get()
                        && !self.is_cell(sym)
                    {
                        param_direct += 1;
                    }
                }
            }
            let owned_sym_regs: usize = owned_by[id]
                .iter()
                .map(|&s| 1 + usize::from(self.needs_tdz(s)))
                .sum::<usize>()
                .saturating_sub(param_direct);
            let has_rest = unit.params().is_some_and(|p| p.rest.is_some());
            let slots = capture_slots(self, id as u16);
            let fixed_est = num_params
                + owned_sym_regs
                + owned_synths_by[id].len()
                + usize::from(has_rest)
                + slots.len();
            if fixed_est > MAX_FIXED_REGS as usize {
                for &sym in &owned_by[id] {
                    if self.is_cell(sym) {
                        self.array_boxed_cells.insert(sym);
                    }
                }
                for &synth in &owned_synths_by[id] {
                    if !synth_must_stay_in_reg(synth) && self.is_synth_cell(synth) {
                        self.array_boxed_synths.insert(synth);
                    }
                }
                for slot in &slots {
                    match *slot {
                        CaptureSlot::Binding(sym) | CaptureSlot::TdzCell(sym) => {
                            if self.is_cell(sym) {
                                self.array_boxed_cells.insert(sym);
                            }
                        }
                        CaptureSlot::Synth(synth) => {
                            if !synth_must_stay_in_reg(synth) && self.is_synth_cell(synth) {
                                self.array_boxed_synths.insert(synth);
                            }
                        }
                        CaptureSlot::ArrowThis => {}
                    }
                }
            }
        }
        self.owned_by_fn = owned_by;
        self.owned_synths_by_fn = owned_synths_by;
        self.root_const_globals = root_const_globals;
    }
}

impl<'m, 's, 'a> Lower<'m, 's, 'a> {
    #[inline]
    pub(crate) fn is_array_boxed(&self, symbol: SymbolId) -> bool {
        self.analysis.array_boxed_cells.contains(&symbol)
    }

    #[inline]
    pub(crate) fn is_synth_array_boxed(&self, synth: SynthId) -> bool {
        self.analysis.array_boxed_synths.contains(&synth)
    }

    pub(crate) fn emit_cell_new(&mut self, dst: u8, init_val: u8, array_boxed: bool) -> Result<()> {
        if array_boxed {
            self.emit_u16(Opcode::NewArray, dst, 1);
            self.emit(Opcode::ArrayPush, &[dst, init_val]);
        } else {
            self.emit(Opcode::NewCell, &[dst, init_val]);
        }
        Ok(())
    }

    pub(crate) fn emit_cell_load(&mut self, dst: u8, cell: u8, array_boxed: bool) -> Result<()> {
        if array_boxed {
            self.emit(Opcode::GetByIdx, &[dst, cell, 0]);
        } else {
            self.emit(Opcode::LoadCell, &[dst, cell]);
        }
        Ok(())
    }

    pub(crate) fn emit_cell_store(&mut self, cell: u8, value: u8, array_boxed: bool) -> Result<()> {
        if array_boxed {
            self.emit(Opcode::PutByIdx, &[cell, value, 0]);
        } else {
            self.emit(Opcode::StoreCell, &[cell, value]);
        }
        Ok(())
    }

    pub(crate) fn allocate_frame_slots(&mut self, unit: Unit<'a>, id: u16) -> Result<()> {
        let analysis = self.analysis;
        let owned_synths = &analysis.owned_synths_by_fn[id as usize];
        let owned_syms = &analysis.owned_by_fn[id as usize];
        let layout = closure_upval_layout(analysis, id);
        if layout.vm_upval_count() > 255 {
            return Err(CompileError::new("more than 255 unboxed closure upvalues"));
        }
        let owned_sym_regs: usize = owned_syms
            .iter()
            .map(|&s| usize::from(!self.locals.contains_key(&s)) + usize::from(analysis.needs_tdz(s)))
            .sum();
        let has_rest = unit.params().is_some_and(|p| p.rest.is_some());
        let is_derived_empty_ctor = matches!(unit, Unit::DerivedEmptyConstructor(_));
        let has_raw_args = (analysis.fns_using_arguments.contains(&id)
            && !matches!(unit, Unit::Script(_) | Unit::ResumableDriver(_)))
            || is_derived_empty_ctor;
        let fixed_est = self.next_reg as usize
            + owned_sym_regs
            + owned_synths.len()
            + usize::from(has_rest)
            + usize::from(has_raw_args)
            + layout.direct.len()
            + usize::from(!layout.packed.is_empty());
        // Capture incoming frame arguments at instruction 0 BEFORE any local/spill init writes
        // to registers >= num_params (which would clobber extra args when argc > num_params).
        if has_raw_args {
            let reg = self.alloc()?;
            self.emit(Opcode::NewRestArray, &[reg, 0]);
            self.raw_args_reg = Some(reg);
            self.needs_argc = true;
            if has_rest {
                let rreg = self.alloc()?;
                self.emit_u16(Opcode::NewArray, rreg, 0);
                let mark = self.mark();
                let len = self.alloc()?;
                self.emit(Opcode::GetLength, &[len, reg]);
                let idx = self.alloc()?;
                self.number(idx, self.num_params as f64)?;
                let body = self.ir.label();
                let end = self.ir.label();
                self.ir.branch(Opcode::JLess, &[idx, len], body);
                self.ir.jump(end);
                self.ir.bind(body);
                let item = self.alloc()?;
                self.emit(Opcode::GetByVal, &[item, reg, idx]);
                self.emit(Opcode::ArrayPush, &[rreg, item]);
                self.emit(Opcode::AddI8N, &[idx, idx, 1]);
                self.ir.branch(Opcode::JLess, &[idx, len], body);
                self.ir.bind(end);
                self.release(mark);
                self.rest_reg = Some(rreg);
            }
        } else if has_rest {
            let reg = self.alloc()?;
            self.emit(Opcode::NewRestArray, &[reg, self.num_params as u8]);
            self.rest_reg = Some(reg);
            self.needs_argc = true;
        }
        if fixed_est > MAX_FIXED_REGS as usize {
            let spill_reg = self.alloc()?;
            self.emit_u16(Opcode::NewArray, spill_reg, 0);
            self.frame_spill.array_reg = Some(spill_reg);
        }
        for &synth in owned_synths {
            if synth == SynthId::ModulesArray && analysis.is_module && id == 0 {
                self.synth_locals.insert(synth, 0);
            } else if !synth_must_stay_in_reg(synth)
                && self.frame_spill.array_reg.is_some()
                && self.next_reg + 16 >= MAX_FIXED_REGS
            {
                let slot = self.frame_spill.alloc_slot();
                self.frame_spill.synths.insert(synth, slot);
            } else {
                let reg = self.alloc()?;
                self.synth_locals.insert(synth, reg);
            }
        }
        for &symbol in owned_syms {
            let spill_now =
                self.frame_spill.array_reg.is_some() && self.next_reg + 16 >= MAX_FIXED_REGS;
            if !self.locals.contains_key(&symbol) {
                if spill_now {
                    let slot = self.frame_spill.alloc_slot();
                    self.frame_spill.locals.insert(symbol, slot);
                } else {
                    let reg = self.alloc()?;
                    self.locals.insert(symbol, reg);
                }
            }
            if analysis.needs_tdz(symbol) {
                if spill_now {
                    let slot = self.frame_spill.alloc_slot();
                    self.frame_spill.tdz.insert(symbol, slot);
                } else {
                    let reg = self.alloc()?;
                    self.tdz_regs.insert(symbol, reg);
                }
            }
        }
        let direct_len = layout.direct.len();
        // Collect hoisted immutable-cell loads until AFTER all `GetUpval` instructions so
        // `opt::fuse_upval_runs` collapses the entire closure prologue into a single `GetUpvals`.
        let mut pending_hoists: Vec<(SymbolId, u8, bool)> = Vec::new();
        for (index, slot) in layout.direct.into_iter().enumerate() {
            let spill_uv = self.frame_spill.array_reg.is_some()
                && self.next_reg + 4 >= MAX_FIXED_REGS
                && match slot {
                    CaptureSlot::Binding(_) | CaptureSlot::TdzCell(_) => true,
                    CaptureSlot::Synth(s) => !synth_must_stay_in_reg(s),
                    CaptureSlot::ArrowThis => false,
                };
            if spill_uv {
                let mark = self.mark();
                let tmp = self.alloc()?;
                self.emit(Opcode::GetUpval, &[tmp, index as u8]);
                let s = self.frame_spill.alloc_slot();
                self.write_frame_spill(s, tmp)?;
                self.release(mark);
                match slot {
                    CaptureSlot::Binding(symbol) => {
                        self.frame_spill.upvalues.insert(symbol, SpillLoc::Local(s));
                    }
                    CaptureSlot::TdzCell(symbol) => {
                        self.frame_spill.tdz_upvalues.insert(symbol, SpillLoc::Local(s));
                    }
                    CaptureSlot::Synth(synth) => {
                        self.frame_spill.synth_upvalues.insert(synth, SpillLoc::Local(s));
                    }
                    CaptureSlot::ArrowThis => unreachable!(),
                }
            } else {
                let reg = self.alloc()?;
                self.emit(Opcode::GetUpval, &[reg, index as u8]);
                match slot {
                    CaptureSlot::Binding(symbol) => {
                        self.upvalue_regs.insert(symbol, reg);
                        if !analysis.resumable.contains_key(&id)
                            && !matches!(unit, Unit::ResumableDriver(_))
                            && analysis.is_cell(symbol)
                            && analysis.immutable_upvalues.contains(&(id, symbol))
                            && !analysis.needs_tdz(symbol)
                        {
                            let forwarded_to_child = analysis
                                .upvalues
                                .iter()
                                .enumerate()
                                .any(|(fid, uvs)| {
                                    fid != id as usize
                                        && analysis.parent_function(fid as u16) == Some(id)
                                        && uvs.contains(&symbol)
                                });
                            pending_hoists.push((symbol, reg, forwarded_to_child));
                        }
                    }
                    CaptureSlot::TdzCell(symbol) => {
                        self.tdz_regs.insert(symbol, reg);
                    }
                    CaptureSlot::ArrowThis => {
                        self.this_upvalue = Some(reg);
                    }
                    CaptureSlot::Synth(synth) => {
                        self.synth_upvalues.insert(synth, reg);
                    }
                }
            }
        }
        if !layout.packed.is_empty() {
            let pack_reg = self.alloc()?;
            self.emit(Opcode::GetUpval, &[pack_reg, direct_len as u8]);
            self.frame_spill.upval_pack_reg = Some(pack_reg);
            for (pack_idx, slot) in layout.packed.into_iter().enumerate() {
                let loc = SpillLoc::UpvalPack(pack_idx as u32);
                match slot {
                    CaptureSlot::ArrowThis => {
                        let reg = self.alloc()?;
                        self.read_frame_spill(reg, loc)?;
                        self.this_upvalue = Some(reg);
                    }
                    CaptureSlot::Synth(synth) if synth_must_stay_in_reg(synth) => {
                        let reg = self.alloc()?;
                        self.read_frame_spill(reg, loc)?;
                        self.synth_upvalues.insert(synth, reg);
                    }
                    CaptureSlot::Binding(symbol) => {
                        self.frame_spill.upvalues.insert(symbol, loc);
                    }
                    CaptureSlot::TdzCell(symbol) => {
                        self.frame_spill.tdz_upvalues.insert(symbol, loc);
                    }
                    CaptureSlot::Synth(synth) => {
                        self.frame_spill.synth_upvalues.insert(synth, loc);
                    }
                }
            }
        }
        for (symbol, reg, forwarded_to_child) in pending_hoists {
            if !forwarded_to_child {
                self.emit(Opcode::LoadCell, &[reg, reg]);
                self.bindings.insert(symbol, reg);
            } else if self.next_reg < 160 {
                let vreg = self.alloc()?;
                self.emit(Opcode::LoadCell, &[vreg, reg]);
                self.bindings.insert(symbol, vreg);
            }
        }
        Ok(())
    }

    pub(crate) fn read_frame_spill(&mut self, dst: u8, loc: impl Into<SpillLoc>) -> Result<()> {
        let (arr, slot) = match loc.into() {
            SpillLoc::Local(s) => (
                self.frame_spill
                    .array_reg
                    .ok_or_else(|| CompileError::new("missing frame spill array"))?,
                s,
            ),
            SpillLoc::UpvalPack(s) => (
                self.frame_spill
                    .upval_pack_reg
                    .ok_or_else(|| CompileError::new("missing upvalue pack array"))?,
                s,
            ),
        };
        if slot <= u8::MAX as u32 {
            self.emit(Opcode::GetByIdx, &[dst, arr, slot as u8]);
            return Ok(());
        }
        if slot <= u16::MAX as u32 {
            let [lo, hi] = (slot as u16).to_le_bytes();
            self.emit(Opcode::GetByIdx16, &[dst, arr, lo, hi]);
            return Ok(());
        }
        let mark = self.mark();
        let idx = self.alloc()?;
        self.number(idx, slot as f64)?;
        self.emit(Opcode::GetByVal, &[dst, arr, idx]);
        self.release(mark);
        Ok(())
    }

    pub(crate) fn write_frame_spill(&mut self, loc: impl Into<SpillLoc>, value: u8) -> Result<()> {
        let SpillLoc::Local(slot) = loc.into() else {
            return Err(CompileError::new("cannot write to read-only packed upvalue slot"));
        };
        let arr = self
            .frame_spill
            .array_reg
            .ok_or_else(|| CompileError::new("missing frame spill array"))?;
        if slot <= u8::MAX as u32 {
            self.emit(Opcode::PutByIdx, &[arr, value, slot as u8]);
            return Ok(());
        }
        if slot <= u16::MAX as u32 {
            let [lo, hi] = (slot as u16).to_le_bytes();
            self.emit(Opcode::PutByIdx16, &[arr, value, lo, hi]);
            return Ok(());
        }
        let mark = self.mark();
        let idx = self.alloc()?;
        self.number(idx, slot as f64)?;
        self.emit(Opcode::PutByVal, &[arr, idx, value]);
        self.release(mark);
        Ok(())
    }

    pub(crate) fn init_local_regs_prologue(&mut self, mark: u16) -> Result<()> {
        let locals = self.analysis.owned_by_fn[self.id as usize]
            .iter()
            .filter_map(|&s| self.locals.get(&s).map(|&r| (s, r)))
            .collect::<Vec<_>>();
        let mut shared_undef: Option<u8> = None;
        let mut shared_false: Option<u8> = None;
        for (symbol, reg) in locals {
            let boxed = self.is_array_boxed(symbol);
            if self.analysis.resumable_boxed_lets.contains(&symbol) {
                let box_reg = self.alloc()?;
                self.emit_u16(Opcode::NewArray, box_reg, 1);
                self.emit_cell_new(reg, box_reg, boxed)?;
            } else if self.analysis.is_cell(symbol) {
                let undefined = match shared_undef {
                    Some(r) => r,
                    None => {
                        let r = self.alloc()?;
                        self.emit(Opcode::LoadUndef, &[r]);
                        shared_undef = Some(r);
                        r
                    }
                };
                self.emit_cell_new(reg, undefined, boxed)?;
            } else if reg as u16 >= self.num_params {
                self.emit(Opcode::LoadUndef, &[reg]);
            }
            if let Some(&tdz_reg) = self.tdz_regs.get(&symbol) {
                if self.analysis.is_cell(symbol) {
                    let flag = match shared_false {
                        Some(r) => r,
                        None => {
                            let r = self.alloc()?;
                            self.emit(Opcode::LoadFalse, &[r]);
                            shared_false = Some(r);
                            r
                        }
                    };
                    self.emit_cell_new(tdz_reg, flag, boxed)?;
                } else {
                    self.emit(Opcode::LoadFalse, &[tdz_reg]);
                }
            }
            let keep = shared_undef
                .into_iter()
                .chain(shared_false)
                .map(|r| r as u16 + 1)
                .max()
                .unwrap_or(mark);
            self.release(mark.max(keep));
        }
        self.release(mark);
        Ok(())
    }

    pub(crate) fn init_spilled_locals_prologue(&mut self) -> Result<()> {
        if self.frame_spill.locals.is_empty()
            && self.frame_spill.tdz.is_empty()
            && self.frame_spill.synths.is_empty()
        {
            return Ok(());
        }
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum SpillInit {
            Undef,
            False,
            ArrayBoxUndef,
            ArrayBoxFalse,
            CellUndef,
            CellFalse,
            ResumableBoxedLet(bool),
        }
        let mut items: Vec<(u32, SpillInit)> = Vec::new();
        let mut spilled_synths: Vec<(SynthId, u32)> = self
            .frame_spill
            .synths
            .iter()
            .map(|(&s, &sl)| (s, sl))
            .collect();
        spilled_synths.sort_by_key(|(s, _)| *s);
        for (synth, slot) in spilled_synths {
            let kind = if self.analysis.is_synth_cell(synth) {
                if self.is_synth_array_boxed(synth) {
                    SpillInit::ArrayBoxUndef
                } else {
                    SpillInit::CellUndef
                }
            } else {
                SpillInit::Undef
            };
            items.push((slot, kind));
        }
        for &symbol in &self.analysis.owned_by_fn[self.id as usize] {
            if let Some(&slot) = self.frame_spill.locals.get(&symbol) {
                let boxed = self.is_array_boxed(symbol);
                let kind = if self.analysis.resumable_boxed_lets.contains(&symbol) {
                    SpillInit::ResumableBoxedLet(boxed)
                } else if self.analysis.is_cell(symbol) {
                    if boxed {
                        SpillInit::ArrayBoxUndef
                    } else {
                        SpillInit::CellUndef
                    }
                } else {
                    SpillInit::Undef
                };
                items.push((slot, kind));
            }
            if let Some(&tdz_slot) = self.frame_spill.tdz.get(&symbol) {
                let boxed = self.is_array_boxed(symbol);
                let kind = if self.analysis.is_cell(symbol) {
                    if boxed {
                        SpillInit::ArrayBoxFalse
                    } else {
                        SpillInit::CellFalse
                    }
                } else {
                    SpillInit::False
                };
                items.push((tdz_slot, kind));
            }
        }
        items.sort_by_key(|&(slot, _)| slot);

        let arr = self
            .frame_spill
            .array_reg
            .ok_or_else(|| CompileError::new("missing frame spill array"))?;
        let outer_mark = self.mark();
        let mut undefined_reg: Option<u8> = None;
        let mut false_reg: Option<u8> = None;
        let mut undef_box_tmpl: Option<u16> = None;
        let mut false_box_tmpl: Option<u16> = None;

        let mut i = 0usize;
        while i < items.len() {
            let (start_slot, kind) = items[i];
            let mut run = 1usize;
            while i + run < items.len()
                && items[i + run].1 == kind
                && items[i + run].0 == start_slot + run as u32
            {
                run += 1;
            }
            let can_loop = run >= 4
                && matches!(
                    kind,
                    SpillInit::Undef
                        | SpillInit::False
                        | SpillInit::ArrayBoxUndef
                        | SpillInit::ArrayBoxFalse
                );
            if can_loop {
                let val_reg = match kind {
                    SpillInit::Undef => {
                        let r = match undefined_reg {
                            Some(r) => r,
                            None => {
                                let r = self.alloc()?;
                                self.emit(Opcode::LoadUndef, &[r]);
                                undefined_reg = Some(r);
                                r
                            }
                        };
                        Some(r)
                    }
                    SpillInit::False => {
                        let r = match false_reg {
                            Some(r) => r,
                            None => {
                                let r = self.alloc()?;
                                self.emit(Opcode::LoadFalse, &[r]);
                                false_reg = Some(r);
                                r
                            }
                        };
                        Some(r)
                    }
                    _ => None,
                };
                let mark = self.mark();
                let idx = self.alloc()?;
                let end = self.alloc()?;
                self.number(idx, start_slot as f64)?;
                self.number(end, (start_slot + run as u32) as f64)?;
                let top = self.ir.label();
                self.ir.bind(top);
                match kind {
                    SpillInit::Undef | SpillInit::False => {
                        self.emit(Opcode::PutByVal, &[arr, idx, val_reg.unwrap()]);
                    }
                    SpillInit::ArrayBoxUndef => {
                        let tid = *undef_box_tmpl.get_or_insert_with(|| {
                            self.module
                                .add_arr_template(vec![ibex_bc::LiteralConst::Undefined])
                        });
                        let cell = self.alloc()?;
                        self.emit_u16(Opcode::NewArrayWithBuffer, cell, tid);
                        self.emit(Opcode::PutByVal, &[arr, idx, cell]);
                    }
                    SpillInit::ArrayBoxFalse => {
                        let tid = *false_box_tmpl.get_or_insert_with(|| {
                            self.module
                                .add_arr_template(vec![ibex_bc::LiteralConst::Bool(false)])
                        });
                        let cell = self.alloc()?;
                        self.emit_u16(Opcode::NewArrayWithBuffer, cell, tid);
                        self.emit(Opcode::PutByVal, &[arr, idx, cell]);
                    }
                    _ => unreachable!(),
                }
                self.ir.branch(Opcode::IncAndJLessN, &[idx, end], top);
                self.release(mark);
                i += run;
                continue;
            }
            for &(slot, k) in &items[i..i + run] {
                let mark = self.mark();
                match k {
                    SpillInit::Undef => {
                        let r = match undefined_reg {
                            Some(r) => r,
                            None => {
                                let r = self.alloc()?;
                                self.emit(Opcode::LoadUndef, &[r]);
                                undefined_reg = Some(r);
                                r
                            }
                        };
                        self.write_frame_spill(slot, r)?;
                    }
                    SpillInit::False => {
                        let r = match false_reg {
                            Some(r) => r,
                            None => {
                                let r = self.alloc()?;
                                self.emit(Opcode::LoadFalse, &[r]);
                                false_reg = Some(r);
                                r
                            }
                        };
                        self.write_frame_spill(slot, r)?;
                    }
                    SpillInit::ArrayBoxUndef => {
                        let tid = *undef_box_tmpl.get_or_insert_with(|| {
                            self.module
                                .add_arr_template(vec![ibex_bc::LiteralConst::Undefined])
                        });
                        let cell = self.alloc()?;
                        self.emit_u16(Opcode::NewArrayWithBuffer, cell, tid);
                        self.write_frame_spill(slot, cell)?;
                    }
                    SpillInit::ArrayBoxFalse => {
                        let tid = *false_box_tmpl.get_or_insert_with(|| {
                            self.module
                                .add_arr_template(vec![ibex_bc::LiteralConst::Bool(false)])
                        });
                        let cell = self.alloc()?;
                        self.emit_u16(Opcode::NewArrayWithBuffer, cell, tid);
                        self.write_frame_spill(slot, cell)?;
                    }
                    SpillInit::CellUndef => {
                        let u = match undefined_reg {
                            Some(r) => r,
                            None => {
                                let r = self.alloc()?;
                                self.emit(Opcode::LoadUndef, &[r]);
                                undefined_reg = Some(r);
                                r
                            }
                        };
                        let cell = self.alloc()?;
                        self.emit(Opcode::NewCell, &[cell, u]);
                        self.write_frame_spill(slot, cell)?;
                    }
                    SpillInit::CellFalse => {
                        let f = match false_reg {
                            Some(r) => r,
                            None => {
                                let r = self.alloc()?;
                                self.emit(Opcode::LoadFalse, &[r]);
                                false_reg = Some(r);
                                r
                            }
                        };
                        let cell = self.alloc()?;
                        self.emit(Opcode::NewCell, &[cell, f]);
                        self.write_frame_spill(slot, cell)?;
                    }
                    SpillInit::ResumableBoxedLet(boxed) => {
                        let box_reg = self.alloc()?;
                        let cell = self.alloc()?;
                        self.emit_u16(Opcode::NewArray, box_reg, 1);
                        self.emit_cell_new(cell, box_reg, boxed)?;
                        self.write_frame_spill(slot, cell)?;
                    }
                }
                if undefined_reg.is_none() && false_reg.is_none() {
                    self.release(mark);
                } else {
                    let keep = undefined_reg
                        .into_iter()
                        .chain(false_reg)
                        .map(|r| r as u16 + 1)
                        .max()
                        .unwrap_or(mark);
                    self.release(mark.max(keep));
                }
            }
            i += run;
        }
        self.release(outer_mark);
        Ok(())
    }

    pub(crate) fn load_spilled_binding(
        &mut self,
        dst: u8,
        symbol: SymbolId,
        slot: SpillLoc,
        name: &str,
    ) -> Result<()> {
        self.check_tdz(symbol, name)?;
        let boxed = self.is_array_boxed(symbol);
        if self.analysis.resumable_boxed_lets.contains(&symbol) {
            let mark = self.mark();
            let reg = self.alloc()?;
            self.read_frame_spill(reg, slot)?;
            self.load_boxed_let(dst, symbol, reg)?;
            self.release(mark);
        } else if self.analysis.is_cell(symbol) {
            let mark = self.mark();
            let cell = self.alloc()?;
            self.read_frame_spill(cell, slot)?;
            self.emit_cell_load(dst, cell, boxed)?;
            self.release(mark);
        } else {
            self.read_frame_spill(dst, slot)?;
        }
        Ok(())
    }

    pub(crate) fn store_spilled_binding(
        &mut self,
        symbol: SymbolId,
        slot: SpillLoc,
        value: u8,
    ) -> Result<()> {
        let boxed = self.is_array_boxed(symbol);
        if self.analysis.resumable_boxed_lets.contains(&symbol) {
            let mark = self.mark();
            let reg = self.alloc()?;
            self.read_frame_spill(reg, slot)?;
            self.store_boxed_let(symbol, reg, value)?;
            self.release(mark);
        } else if self.analysis.is_cell(symbol) {
            let mark = self.mark();
            let cell = self.alloc()?;
            self.read_frame_spill(cell, slot)?;
            self.emit_cell_store(cell, value, boxed)?;
            self.release(mark);
        } else {
            self.write_frame_spill(slot, value)?;
        }
        Ok(())
    }

    pub(crate) fn mark_initialized_spilled(&mut self, symbol: SymbolId, tdz_slot: SpillLoc) -> Result<()> {
        let mark = self.mark();
        let boxed = self.is_array_boxed(symbol);
        if self.analysis.is_cell(symbol) {
            let cell = self.alloc()?;
            let flag = self.alloc()?;
            self.read_frame_spill(cell, tdz_slot)?;
            self.emit(Opcode::LoadTrue, &[flag]);
            self.emit_cell_store(cell, flag, boxed)?;
        } else {
            let flag = self.alloc()?;
            self.emit(Opcode::LoadTrue, &[flag]);
            self.write_frame_spill(tdz_slot, flag)?;
        }
        self.release(mark);
        Ok(())
    }

    pub(crate) fn check_tdz_spilled(
        &mut self,
        symbol: SymbolId,
        tdz_slot: SpillLoc,
        name: &str,
    ) -> Result<()> {
        let ok = self.ir.label();
        let mark = self.mark();
        let flag = self.alloc()?;
        let boxed = self.is_array_boxed(symbol);
        if self.analysis.is_cell(symbol) {
            let cell = self.alloc()?;
            self.read_frame_spill(cell, tdz_slot)?;
            self.emit_cell_load(flag, cell, boxed)?;
        } else {
            self.read_frame_spill(flag, tdz_slot)?;
        }
        self.ir.branch(Opcode::JTrue, &[flag], ok);
        self.release(mark);
        self.throw_error(
            "ReferenceError",
            &format!("Cannot access '{name}' before initialization"),
        )?;
        self.ir.bind(ok);
        Ok(())
    }

    pub(crate) fn enter_scope_spilled(&mut self, symbol: SymbolId) -> Result<()> {
        let mark = self.mark();
        let boxed = self.is_array_boxed(symbol);
        if let Some(&slot) = self.frame_spill.locals.get(&symbol) {
            if self.analysis.is_cell(symbol) {
                let undefined = self.alloc()?;
                let cell = self.alloc()?;
                self.emit(Opcode::LoadUndef, &[undefined]);
                self.emit_cell_new(cell, undefined, boxed)?;
                self.write_frame_spill(slot, cell)?;
                self.release(mark);
            }
            if let Some(&tdz_slot) = self.frame_spill.tdz.get(&symbol) {
                let flag = self.alloc()?;
                self.emit(Opcode::LoadFalse, &[flag]);
                if self.analysis.is_cell(symbol) {
                    let cell = self.alloc()?;
                    self.emit_cell_new(cell, flag, boxed)?;
                    self.write_frame_spill(tdz_slot, cell)?;
                } else {
                    self.write_frame_spill(tdz_slot, flag)?;
                }
                self.release(mark);
            }
        }
        Ok(())
    }

    pub(crate) fn clone_loop_cell_spilled(&mut self, symbol: SymbolId, slot: u32) -> Result<()> {
        let mark = self.mark();
        let boxed = self.is_array_boxed(symbol);
        let old_cell = self.alloc()?;
        let value = self.alloc()?;
        let new_cell = self.alloc()?;
        self.read_frame_spill(old_cell, slot)?;
        self.emit_cell_load(value, old_cell, boxed)?;
        self.emit_cell_new(new_cell, value, boxed)?;
        self.write_frame_spill(slot, new_cell)?;
        self.release(mark);
        Ok(())
    }

    pub(crate) fn load_cell_or_spilled(&mut self, symbol: SymbolId) -> Result<u8> {
        if let Some(slot) = self.frame_spill.binding_slot(symbol) {
            let tmp = self.alloc()?;
            self.read_frame_spill(tmp, slot)?;
            Ok(tmp)
        } else {
            self.cell(symbol)
        }
    }
}
