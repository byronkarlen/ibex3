//! Frame layout, binding access, and common instruction construction.

use std::collections::{HashMap, HashSet};

use ibex_bc::{FuncBuild, LineEntry, LiteralConst, ModuleBuilder, Opcode};
use oxc_ast::ast::*;
use oxc_semantic::{ScopeId, SymbolId};

use crate::{
    CompileError, Result,
    debug_info::LineIndex,
    ir::{Ir, Label},
    pool::Pools,
    resumable::ResumableCtx,
    scope::{Analysis, ImportTarget, ModuleExport, SynthId, Unit},
};

#[derive(Clone)]
pub(crate) enum Key {
    Id(u16),
    Register(u8),
}

#[derive(Clone)]
pub(crate) enum Place {
    Binding(Option<SymbolId>, String),
    Property(u8, Key),
    PrivateField(u8, u16, u16),
    SuperProperty(Key),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Abrupt {
    Return,
    Jump(Label, usize),
}

pub(crate) struct Finally {
    pub entry: Label,
    pub kind: u8,
    pub value: u8,
    pub kind_slot: Option<u32>,
    pub value_slot: Option<u32>,
    pub actions: Vec<Abrupt>,
}

pub(crate) struct Control {
    pub labels: Vec<String>,
    pub break_to: Label,
    pub continue_to: Option<Label>,
    pub break_finally_depth: usize,
    pub continue_finally_depth: usize,
    pub unlabeled_break: bool,
}

pub(crate) struct Lower<'m, 's, 'a> {
    pub module: &'m mut ModuleBuilder,
    pub pools: &'m mut Pools,
    pub analysis: &'s Analysis<'a>,
    pub id: u16,
    pub fn_base: u16,
    pub ir: Ir,
    pub locals: HashMap<SymbolId, u8>,
    pub tdz_regs: HashMap<SymbolId, u8>,
    pub bindings: HashMap<SymbolId, u8>,
    pub numbers: HashSet<SymbolId>,
    pub(crate) upvalue_regs: HashMap<SymbolId, u8>,
    pub synth_locals: HashMap<SynthId, u8>,
    pub synth_upvalues: HashMap<SynthId, u8>,
    pub frame_spill: crate::spill::FrameSpill,
    pub this_upvalue: Option<u8>,
    pub rest_reg: Option<u8>,
    pub raw_args_reg: Option<u8>,
    pub next_reg: u16,
    max_regs: u16,
    pub(crate) local_top: u16,
    pub num_params: u16,
    num_ics: u16,
    pub controls: Vec<Control>,
    pub finalizers: Vec<Finally>,
    pub pending_labels: Vec<String>,
    pub resumable: Option<ResumableCtx>,
    pub active_enum: Option<(u8, HashSet<String>)>,
    pub needs_argc: bool,
    pub(crate) boundary: Option<&'s crate::boundary_check::BoundaryCtx<'s, 'a>>,
    pub(crate) type_shadows: Vec<String>,
    pub(crate) return_epilogue: Option<crate::boundary_check::ReturnEpilogue>,
}

use crate::spill::CaptureSlot;

impl<'m, 's, 'a> Lower<'m, 's, 'a> {
    pub fn new(
        module: &'m mut ModuleBuilder,
        pools: &'m mut Pools,
        analysis: &'s Analysis<'a>,
        id: u16,
    ) -> Result<Self> {
        Self::new_with_base(module, pools, analysis, id, 0)
    }

    pub fn new_with_base(
        module: &'m mut ModuleBuilder,
        pools: &'m mut Pools,
        analysis: &'s Analysis<'a>,
        id: u16,
        fn_base: u16,
    ) -> Result<Self> {
        let unit = analysis.functions[id as usize];
        let num_params = if let Some((p, _)) = unit.fixed_signature() {
            p as usize
        } else if matches!(unit, Unit::ResumableDriver(_)) {
            2
        } else if matches!(unit, Unit::Script(_)) && analysis.is_module {
            1
        } else if matches!(unit, Unit::DerivedEmptyConstructor(_)) {
            0
        } else {
            unit.params().map_or(0, |p| p.items.len())
        };
        if num_params > 255 {
            return Err(CompileError::new("more than 255 incoming parameters"));
        }
        let mut result = Self {
            module,
            pools,
            analysis,
            id,
            fn_base,
            ir: Ir::default(),
            locals: HashMap::new(),
            tdz_regs: HashMap::new(),
            bindings: HashMap::new(),
            numbers: analysis.numeric.clone(),
            upvalue_regs: HashMap::new(),
            synth_locals: HashMap::new(),
            synth_upvalues: HashMap::new(),
            frame_spill: crate::spill::FrameSpill::default(),
            this_upvalue: None,
            rest_reg: None,
            raw_args_reg: None,
            next_reg: num_params as u16,
            max_regs: (num_params as u16).max(1),
            local_top: 0,
            num_params: num_params as u16,
            num_ics: 0,
            controls: Vec::new(),
            finalizers: Vec::new(),
            pending_labels: Vec::new(),
            resumable: None,
            active_enum: None,
            needs_argc: false,
            boundary: None,
            type_shadows: Vec::new(),
            return_epilogue: None,
        };
        result.ir.effectful_properties = analysis.effectful_properties;
        if unit.fixed_signature().is_some() {
            result.local_top = result.next_reg;
            return Ok(result);
        }
        if let Some(params) = unit.params() {
            for (index, param) in params.items.iter().enumerate() {
                if let BindingPattern::BindingIdentifier(binding) = &param.pattern
                    && let Some(symbol) = binding.symbol_id.get()
                    && !analysis.is_cell(symbol)
                {
                    result.locals.insert(symbol, index as u8);
                }
            }
        }
        result.allocate_frame_slots(unit, id)?;
        result.local_top = result.next_reg;
        if let Unit::ResumableDriver(outer_id) = unit {
            if let Some(&state_reg) = result.synth_upvalues.get(&SynthId::ResumableState(outer_id)) {
                result.ir.private_cells.insert(state_reg);
            }
            for (&sym, &reg) in &result.upvalue_regs {
                if analysis.is_cell(sym)
                    && analysis.owners.get(&sym) == Some(&outer_id)
                    && !analysis.resumable_boxed_lets.contains(&sym)
                    && !analysis.array_boxed_cells.contains(&sym)
                    && !analysis.module_exports.iter().any(|(e, _)| {
                        matches!(e, ModuleExport::Local { symbol, .. } if *symbol == sym)
                    })
                    && !analysis.upvalues.iter().enumerate().any(|(fid, uvs)| {
                        fid != outer_id as usize && fid != id as usize && uvs.contains(&sym)
                    })
                {
                    result.ir.private_cells.insert(reg);
                }
            }
        }
        Ok(result)
    }

    pub fn compile(
        mut self,
        unit: Unit<'a>,
        line_index: &LineIndex<'_>,
    ) -> Result<(FuncBuild, Vec<LineEntry>)> {
        if let Some((_, fixed_upvals)) = unit.fixed_signature() {
            self.ir.set_span(None);
            match unit {
                Unit::IterSelf | Unit::GenReturn | Unit::GenThrow => {
                    self.compile_gen_helper(unit)?
                }
                Unit::AsyncRun
                | Unit::AsyncExecutor
                | Unit::AsyncStep
                | Unit::AsyncFulfilled
                | Unit::AsyncRejected => self.compile_async_helper(unit)?,
                Unit::AsyncGenNext
                | Unit::AsyncGenReturn
                | Unit::AsyncGenThrow
                | Unit::AsyncGenRun
                | Unit::AsyncGenExecutor
                | Unit::AsyncGenStep => self.compile_async_gen_helper(unit)?,
                _ => unreachable!(),
            }
            let (code, handlers, lines) = self.ir.finish(
                self.local_top,
                self.num_params,
                &mut self.max_regs,
                line_index,
            )?;
            return Ok((
                FuncBuild {
                    name_str: self.module.intern_string(self.analysis.unit_name(self.id)),
                    num_regs: self.max_regs.max(1),
                    num_params: self.num_params,
                    num_ics: self.num_ics,
                    num_upvalues: fixed_upvals,
                    flags: 0,
                    code,
                    handlers,
                },
                lines,
            ));
        }
        let unit_start = match unit {
            Unit::Script(p) => Some(p.span.start),
            Unit::Function(f) => Some(f.span.start),
            Unit::Arrow(f) => Some(f.span.start),
            Unit::EmptyConstructor(c) => Some(c.span.start),
            Unit::DerivedEmptyConstructor(cid) => {
                Some(self.analysis.classes[cid as usize].class.span.start)
            }
            Unit::ClassFieldInit(cid) => {
                Some(self.analysis.classes[cid as usize].class.span.start)
            }
            Unit::ClassStaticField(cid, idx) => {
                use oxc_span::GetSpan;
                Some(
                    self.analysis.classes[cid as usize].class.body.body[idx as usize]
                        .span()
                        .start,
                )
            }
            Unit::ClassStaticBlock(cid, idx) => self.analysis.classes[cid as usize]
                .class
                .body
                .body
                .iter()
                .filter_map(|e| match e {
                    ClassElement::StaticBlock(b) => Some(b.span.start),
                    _ => None,
                })
                .nth(idx as usize),
            Unit::ResumableDriver(outer_id) => match self.analysis.functions[outer_id as usize] {
                Unit::Function(f) => Some(f.span.start),
                Unit::Arrow(f) => Some(f.span.start),
                _ => None,
            },
            _ => None,
        };
        self.ir.set_span(unit_start);
        self.init_boundary_unit(unit)?;
        let mark = self.mark();
        let mut owned_synths: Vec<(SynthId, u8)> =
            self.synth_locals.iter().map(|(&s, &r)| (s, r)).collect();
        owned_synths.sort_by_key(|(s, _)| *s);
        for (synth, reg) in owned_synths {
            if matches!(synth, SynthId::DerivedRawThis(fid) if fid == self.id) {
                self.emit(Opcode::LoadThis, &[reg]);
                continue;
            }
            if matches!(
                synth,
                SynthId::ModulesArray
                    | SynthId::ResumableSpill(_)
                    | SynthId::ResumableThis(_)
                    | SynthId::AsyncRawParam(_, _)
                    | SynthId::AsyncRawRest(_)
            ) {
                continue;
            }
            if self.analysis.is_synth_cell(synth) {
                let undefined = self.alloc()?;
                self.emit(Opcode::LoadUndef, &[undefined]);
                self.emit_cell_new(reg, undefined, self.is_synth_array_boxed(synth))?;
                self.release(mark);
            } else {
                self.emit(Opcode::LoadUndef, &[reg]);
            }
        }
        let locals = self.analysis.owned_by_fn[self.id as usize]
            .iter()
            .filter_map(|&s| self.locals.get(&s).map(|&r| (s, r)))
            .collect::<Vec<_>>();
        for (symbol, reg) in locals {
            let boxed = self.is_array_boxed(symbol);
            if self.analysis.resumable_boxed_lets.contains(&symbol) {
                let box_reg = self.alloc()?;
                self.emit_u16(Opcode::NewArray, box_reg, 1);
                self.emit_cell_new(reg, box_reg, boxed)?;
                self.release(mark);
            } else if self.analysis.is_cell(symbol) {
                let undefined = self.alloc()?;
                self.emit(Opcode::LoadUndef, &[undefined]);
                self.emit_cell_new(reg, undefined, boxed)?;
                self.release(mark);
            } else if reg as u16 >= self.num_params {
                self.emit(Opcode::LoadUndef, &[reg]);
            }
            if let Some(&tdz_reg) = self.tdz_regs.get(&symbol) {
                if self.analysis.is_cell(symbol) {
                    let flag = self.alloc()?;
                    self.emit(Opcode::LoadFalse, &[flag]);
                    self.emit_cell_new(tdz_reg, flag, boxed)?;
                    self.release(mark);
                } else {
                    self.emit(Opcode::LoadFalse, &[tdz_reg]);
                }
            }
        }
        self.init_spilled_locals_prologue()?;
        if let Unit::ResumableDriver(outer_id) = unit {
            self.compile_resumable_driver(outer_id)?;
        } else if self.analysis.resumable.contains_key(&self.id) {
            self.compile_resumable_outer(unit)?;
        } else if let Unit::DerivedEmptyConstructor(cid) = unit {
            self.compile_derived_empty_ctor(cid)?;
        } else if let Unit::ClassFieldInit(cid) = unit {
            self.compile_class_field_init(cid)?;
        } else if let Unit::ClassStaticField(cid, idx) = unit {
            self.compile_class_static_field(cid, idx)?;
        } else if let Unit::ClassStaticBlock(cid, idx) = unit {
            self.compile_class_static_block(cid, idx)?;
        } else if let Unit::ModuleExportGetter(idx) = unit {
            self.compile_module_export_getter(idx)?;
        } else {
            self.init_fn_arguments(unit)?;
            if let Some(params) = unit.params() {
                for (index, param) in params.items.iter().enumerate() {
                    let input = index as u8;
                    if let Some(default) = &param.initializer {
                        self.default_value(input, default)?;
                    }
                    self.check_param_boundary(unit, index, param, input)?;
                    self.bind_pattern(&param.pattern, input)?;
                    self.release(mark);
                }
                if let Some(rest) = &params.rest {
                    let array = self.rest_reg.expect("rest_reg allocated in Lower::new");
                    self.check_rest_param_boundary(unit, rest, array)?;
                    self.bind_pattern(&rest.rest.argument, array)?;
                    self.release(mark);
                }
            }
            self.emit_base_ctor_prologue(unit)?;
            let mut fell_through = true;
            match unit {
                Unit::Script(program) => {
                    if self.analysis.uses_import_meta {
                        self.init_import_meta()?;
                    }
                    if self.analysis.is_module {
                        if self.analysis.is_cjs {
                            self.init_cjs_bindings()?;
                        }
                        self.emit_module_export_defs()?;
                        self.emit_module_dep_prologue()?;
                    } else {
                        self.emit_script_var_hoists()?;
                    }
                    self.statements(&program.body)?;
                    if self.analysis.is_cjs {
                        self.emit_cjs_export_bridge()?;
                    } else if self.analysis.is_module && self.analysis.freeze_cjs_exports {
                        self.emit_harden_module_exports()?;
                    }
                }
                Unit::Function(f) => {
                    self.statements_with_type_shadows(&f.body.as_ref().unwrap().statements)?;
                }
                Unit::Arrow(f) => match &f.body {
                    ArrowFunctionBody::FunctionBody(body) => {
                        self.statements_with_type_shadows(&body.statements)?;
                    }
                    expression => {
                        let value = self.expr(expression.to_expression())?;
                        self.emit_arrow_expr_return(value);
                        fell_through = false;
                    }
                },
                Unit::EmptyConstructor(_) => {}
                _ => unreachable!(),
            }
            if !self.finish_return_epilogue(fell_through)? {
                if self.analysis.is_derived_ctor(self.id) {
                    let self_val = self.alloc()?;
                    self.emit_derived_this(self_val, self.id)?;
                    self.emit(Opcode::Ret, &[self_val]);
                } else {
                    self.emit(Opcode::RetUndef, &[]);
                }
            }
        }
        let (code, handlers, lines) =
            self.ir
                .finish(self.local_top, self.num_params, &mut self.max_regs, line_index)?;
        let fn_flags = crate::class_scope::compute_fn_flags(
            unit,
            self.analysis.ctor_class.contains_key(&self.id),
            self.analysis.non_constructors.contains(&self.id),
            self.needs_argc,
        );
        Ok((
            FuncBuild {
                name_str: self.module.intern_string(self.analysis.unit_name(self.id)),
                num_regs: self.max_regs.max(1),
                num_params: self.num_params,
                num_ics: self.num_ics,
                num_upvalues: crate::spill::closure_upval_layout(self.analysis, self.id)
                    .vm_upval_count() as u16,
                flags: fn_flags,
                code,
                handlers,
            },
            lines,
        ))
    }

    pub fn alloc(&mut self) -> Result<u8> {
        self.alloc_n(1)
    }

    pub fn alloc_n(&mut self, count: usize) -> Result<u8> {
        let end = self.next_reg as usize + count;
        if end > 256 {
            return Err(CompileError::new(format!(
                "function {} exceeds the 256-register window",
                self.analysis.functions[self.id as usize].name()
            )));
        }
        let start = self.next_reg;
        self.next_reg = end as u16;
        self.max_regs = self.max_regs.max(self.next_reg);
        Ok(start as u8)
    }

    pub fn mark(&self) -> u16 {
        self.next_reg
    }
    pub fn is_temp(&self, reg: u8) -> bool {
        reg as u16 >= self.local_top
    }
    pub fn release(&mut self, mark: u16) {
        self.next_reg = mark;
    }
    pub fn emit(&mut self, op: Opcode, args: &[u8]) {
        self.ir.emit(op, args);
    }
    pub fn mov(&mut self, dst: u8, src: u8) {
        if dst != src {
            self.emit(Opcode::Mov, &[dst, src]);
        }
    }

    pub fn emit_u16(&mut self, op: Opcode, reg: u8, imm: u16) {
        let [a, b] = imm.to_le_bytes();
        self.emit(op, &[reg, a, b]);
    }

    pub fn atom(&mut self, name: &str) -> Result<u16> {
        u16::try_from(self.module.intern_string(name)).map_err(|_| {
            CompileError::new(format!("property atom {name:?} exceeds 16-bit string id"))
        })
    }

    pub fn try_ic(&mut self) -> Option<u8> {
        if self.num_ics >= 256 {
            return None;
        }
        let slot = self.num_ics as u8;
        self.num_ics += 1;
        Some(slot)
    }

    pub fn get_global(&mut self, dst: u8, name: &str) -> Result<()> {
        let atom = self.atom(name)?;
        if let Some(ic) = self.try_ic() {
            let [a, b] = atom.to_le_bytes();
            self.emit(Opcode::GetGlobalById, &[dst, a, b, ic]);
        } else {
            let mark = self.mark();
            let global = self.alloc()?;
            let key = self.alloc()?;
            self.emit(Opcode::LoadGlobal, &[global]);
            let [a, b, c, d] = (atom as u32).to_le_bytes();
            self.emit(Opcode::LoadStr, &[key, a, b, c, d]);
            self.emit(Opcode::GetByVal, &[dst, global, key]);
            self.release(mark);
        }
        Ok(())
    }

    pub fn put_global(&mut self, value: u8, name: &str) -> Result<()> {
        let atom = self.atom(name)?;
        if let Some(ic) = self.try_ic() {
            let [a, b] = atom.to_le_bytes();
            self.emit(Opcode::PutGlobalById, &[value, a, b, ic]);
        } else {
            let mark = self.mark();
            let global = self.alloc()?;
            let key = self.alloc()?;
            self.emit(Opcode::LoadGlobal, &[global]);
            let [a, b, c, d] = (atom as u32).to_le_bytes();
            self.emit(Opcode::LoadStr, &[key, a, b, c, d]);
            self.emit(Opcode::PutByVal, &[global, key, value]);
            self.release(mark);
        }
        Ok(())
    }

    pub fn get_id(&mut self, dst: u8, obj: u8, name: &str) -> Result<()> {
        if name == "length" {
            self.emit(Opcode::GetLength, &[dst, obj]);
            return Ok(());
        }
        let key = Key::Id(self.atom(name)?);
        self.get_key(dst, obj, &key)
    }

    pub fn get_key(&mut self, dst: u8, obj: u8, key: &Key) -> Result<()> {
        match *key {
            Key::Register(key) => self.emit(Opcode::GetByVal, &[dst, obj, key]),
            Key::Id(atom) => {
                if let Some(ic) = self.try_ic() {
                    let [a, b] = atom.to_le_bytes();
                    self.emit(Opcode::GetById, &[dst, obj, a, b, ic]);
                } else {
                    let mark = self.mark();
                    let key = self.alloc()?;
                    let [a, b, c, d] = (atom as u32).to_le_bytes();
                    self.emit(Opcode::LoadStr, &[key, a, b, c, d]);
                    self.emit(Opcode::GetByVal, &[dst, obj, key]);
                    self.release(mark);
                }
            }
        }
        Ok(())
    }

    pub fn put_key(&mut self, obj: u8, key: &Key, value: u8) -> Result<()> {
        match *key {
            Key::Register(key) => self.emit(Opcode::PutByVal, &[obj, key, value]),
            Key::Id(atom) => {
                if let Some(ic) = self.try_ic() {
                    let [a, b] = atom.to_le_bytes();
                    self.emit(Opcode::PutById, &[obj, value, a, b, ic]);
                } else {
                    let mark = self.mark();
                    let key = self.alloc()?;
                    let [a, b, c, d] = (atom as u32).to_le_bytes();
                    self.emit(Opcode::LoadStr, &[key, a, b, c, d]);
                    self.emit(Opcode::PutByVal, &[obj, key, value]);
                    self.release(mark);
                }
            }
        }
        Ok(())
    }

    pub fn put_id(&mut self, obj: u8, name: &str, value: u8) -> Result<()> {
        let key = Key::Id(self.atom(name)?);
        self.put_key(obj, &key, value)
    }

    pub fn cell(&self, symbol: SymbolId) -> Result<u8> {
        self.locals
            .get(&symbol)
            .or_else(|| self.upvalue_regs.get(&symbol))
            .copied()
            .ok_or_else(|| CompileError::new("missing captured binding"))
    }

    pub fn synth_reg(&self, synth: SynthId) -> Result<u8> {
        self.synth_locals
            .get(&synth)
            .or_else(|| self.synth_upvalues.get(&synth))
            .copied()
            .ok_or_else(|| CompileError::new(format!("missing synthetic binding {synth:?}")))
    }

    pub fn load_synth(&mut self, dst: u8, synth: SynthId) -> Result<()> {
        if let Some(slot) = self.frame_spill.synth_slot(synth) {
            if self.analysis.is_synth_cell(synth) {
                let mark = self.mark();
                let cell = self.alloc()?;
                self.read_frame_spill(cell, slot)?;
                self.emit_cell_load(dst, cell, self.is_synth_array_boxed(synth))?;
                self.release(mark);
            } else {
                self.read_frame_spill(dst, slot)?;
            }
            return Ok(());
        }
        let reg = self.synth_reg(synth)?;
        if self.analysis.is_synth_cell(synth) {
            self.emit_cell_load(dst, reg, self.is_synth_array_boxed(synth))?;
        } else {
            self.mov(dst, reg);
        }
        Ok(())
    }

    pub fn store_synth(&mut self, synth: SynthId, value: u8) -> Result<()> {
        if let Some(slot) = self.frame_spill.synth_slot(synth) {
            if self.analysis.is_synth_cell(synth) {
                let mark = self.mark();
                let cell = self.alloc()?;
                self.read_frame_spill(cell, slot)?;
                self.emit_cell_store(cell, value, self.is_synth_array_boxed(synth))?;
                self.release(mark);
            } else {
                self.write_frame_spill(slot, value)?;
            }
            return Ok(());
        }
        let reg = self.synth_reg(synth)?;
        if self.analysis.is_synth_cell(synth) {
            self.emit_cell_store(reg, value, self.is_synth_array_boxed(synth))?;
        } else {
            self.mov(reg, value);
        }
        Ok(())
    }

    pub fn mark_initialized(&mut self, symbol: SymbolId) -> Result<()> {
        if let Some(tdz_slot) = self.frame_spill.tdz_slot(symbol) {
            return self.mark_initialized_spilled(symbol, tdz_slot);
        }
        if let Some(&tdz_reg) = self.tdz_regs.get(&symbol) {
            if self.analysis.is_cell(symbol) {
                let mark = self.mark();
                let flag = self.alloc()?;
                self.emit(Opcode::LoadTrue, &[flag]);
                self.emit_cell_store(tdz_reg, flag, self.is_array_boxed(symbol))?;
                self.release(mark);
            } else {
                self.emit(Opcode::LoadTrue, &[tdz_reg]);
            }
        }
        Ok(())
    }

    pub(crate) fn check_tdz(&mut self, symbol: SymbolId, name: &str) -> Result<()> {
        if let Some(tdz_slot) = self.frame_spill.tdz_slot(symbol) {
            return self.check_tdz_spilled(symbol, tdz_slot, name);
        }
        if let Some(&tdz_reg) = self.tdz_regs.get(&symbol) {
            let ok = self.ir.label();
            if self.analysis.is_cell(symbol) {
                let mark = self.mark();
                let flag = self.alloc()?;
                self.emit_cell_load(flag, tdz_reg, self.is_array_boxed(symbol))?;
                self.ir.branch(Opcode::JTrue, &[flag], ok);
                self.release(mark);
            } else {
                self.ir.branch(Opcode::JTrue, &[tdz_reg], ok);
            }
            self.throw_error(
                "ReferenceError",
                &format!("Cannot access '{name}' before initialization"),
            )?;
            self.ir.bind(ok);
        }
        Ok(())
    }

    pub fn load_binding(&mut self, dst: u8, symbol: Option<SymbolId>, name: &str) -> Result<()> {
        if let Some((enum_obj, members)) = &self.active_enum
            && members.contains(name)
        {
            let obj = *enum_obj;
            self.get_id(dst, obj, name)?;
            return Ok(());
        }
        if let Some(reg) = symbol.and_then(|s| self.bindings.get(&s).copied()) {
            self.mov(dst, reg);
            return Ok(());
        }
        if let Some(symbol) = symbol
            && let Some(target) = self.analysis.module_imports.get(&symbol).cloned()
        {
            let mark = self.mark();
            let mods = self.synth_reg(SynthId::ModulesArray)?;
            let idx = self.alloc()?;
            match target {
                ImportTarget::Namespace { dep_mod } => {
                    self.number(idx, dep_mod as f64)?;
                    self.emit(Opcode::GetByVal, &[dst, mods, idx]);
                }
                ImportTarget::Named {
                    dep_mod,
                    remote_name,
                } => {
                    self.number(idx, dep_mod as f64)?;
                    let ns = self.alloc()?;
                    self.emit(Opcode::GetByVal, &[ns, mods, idx]);
                    self.get_id(dst, ns, &remote_name)?;
                }
                ImportTarget::CjsDefault { dep_mod } => {
                    self.number(idx, (self.analysis.num_modules + 2) as f64)?;
                    let cjs_arr = self.alloc()?;
                    self.emit(Opcode::GetByVal, &[cjs_arr, mods, idx]);
                    self.number(idx, dep_mod as f64)?;
                    let mod_obj = self.alloc()?;
                    self.emit(Opcode::GetByVal, &[mod_obj, cjs_arr, idx]);
                    self.get_id(dst, mod_obj, "exports")?;
                }
                ImportTarget::CjsNamed { dep_mod, prop_name } => {
                    self.number(idx, (self.analysis.num_modules + 2) as f64)?;
                    let cjs_arr = self.alloc()?;
                    self.emit(Opcode::GetByVal, &[cjs_arr, mods, idx]);
                    self.number(idx, dep_mod as f64)?;
                    let mod_obj = self.alloc()?;
                    self.emit(Opcode::GetByVal, &[mod_obj, cjs_arr, idx]);
                    let exp = self.alloc()?;
                    self.get_id(exp, mod_obj, "exports")?;
                    self.get_id(dst, exp, &prop_name)?;
                }
                ImportTarget::VirtualCapDefault { dep_mod } => {
                    self.number(idx, dep_mod as f64)?;
                    let cap_ns = self.alloc()?;
                    self.emit(Opcode::GetByVal, &[cap_ns, mods, idx]);
                    let def_v = self.alloc()?;
                    self.get_id(def_v, cap_ns, "default")?;
                    let undef = self.alloc()?;
                    self.emit(Opcode::LoadUndef, &[undef]);
                    let use_ns = self.ir.label();
                    let done = self.ir.label();
                    self.ir.branch(Opcode::JStrictEq, &[def_v, undef], use_ns);
                    self.mov(dst, def_v);
                    self.ir.jump(done);
                    self.ir.bind(use_ns);
                    self.mov(dst, cap_ns);
                    self.ir.bind(done);
                }
            }
            self.release(mark);
            return Ok(());
        }
        if let Some(symbol) = symbol
            && self.analysis.owners.contains_key(&symbol)
        {
            if let Some(slot) = self.frame_spill.binding_slot(symbol) {
                return self.load_spilled_binding(dst, symbol, slot, name);
            }
            let reg = self.cell(symbol)?;
            self.check_tdz(symbol, name)?;
            if self.analysis.resumable_boxed_lets.contains(&symbol) {
                self.load_boxed_let(dst, symbol, reg)?;
            } else if self.analysis.is_cell(symbol) {
                self.emit_cell_load(dst, reg, self.is_array_boxed(symbol))?;
            } else {
                self.mov(dst, reg);
            }
        } else if symbol.is_none() && self.analysis.is_cjs && name == "module" {
            self.load_synth(dst, SynthId::CjsModule)?;
        } else if symbol.is_none() && self.analysis.is_cjs && name == "exports" {
            self.load_synth(dst, SynthId::CjsExports)?;
        } else if symbol.is_none()
            && let Some((cap_mod, prop_name)) = self.analysis.injected_globals.get(name).cloned()
        {
            let mark = self.mark();
            let mods = self.synth_reg(SynthId::ModulesArray)?;
            let idx = self.alloc()?;
            self.number(idx, cap_mod as f64)?;
            let ns = self.alloc()?;
            self.emit(Opcode::GetByVal, &[ns, mods, idx]);
            self.get_id(dst, ns, &prop_name)?;
            self.release(mark);
        } else if name == "arguments"
            && symbol.is_none()
            && let Some(&target_fn) = self.analysis.fn_arguments_target.get(&self.id)
        {
            self.load_synth(dst, SynthId::FnArguments(target_fn))?;
        } else if name == "globalThis" && symbol.is_none() {
            self.emit(Opcode::LoadGlobal, &[dst]);
        } else if name == "undefined" && symbol.is_none() {
            self.emit(Opcode::LoadUndef, &[dst]);
        } else {
            self.get_global(dst, name)?;
        }
        Ok(())
    }

    pub fn init_binding(&mut self, symbol: Option<SymbolId>, name: &str, value: u8) -> Result<()> {
        if let Some(symbol) = symbol
            && self.analysis.owners.contains_key(&symbol)
        {
            if let Some(slot) = self.frame_spill.binding_slot(symbol) {
                self.store_spilled_binding(symbol, slot, value)?;
                self.mark_initialized(symbol)?;
                return Ok(());
            }
            let reg = self.cell(symbol)?;
            if self.analysis.resumable_boxed_lets.contains(&symbol) {
                self.store_boxed_let(symbol, reg, value)?;
            } else if self.analysis.is_cell(symbol) {
                self.emit_cell_store(reg, value, self.is_array_boxed(symbol))?;
            } else {
                self.mov(reg, value);
            }
            self.mark_initialized(symbol)?;
        } else {
            if symbol.is_none() && self.analysis.is_cjs && name == "exports" {
            self.store_synth(SynthId::CjsExports, value)?;
            return Ok(());
        }
        if symbol.is_none() && self.analysis.is_cjs && name == "module" {
            self.store_synth(SynthId::CjsModule, value)?;
            return Ok(());
        }
        if symbol.is_none()
            && name == "arguments"
            && let Some(&target_fn) = self.analysis.fn_arguments_target.get(&self.id)
        {
            self.store_synth(SynthId::FnArguments(target_fn), value)?;
            return Ok(());
        }
        self.put_global(value, name)?;
        }
        Ok(())
    }

    pub fn store_binding(&mut self, symbol: Option<SymbolId>, name: &str, value: u8) -> Result<()> {
        if let Some(symbol) = symbol {
            if self.analysis.module_imports.contains_key(&symbol) {
                self.throw_error("TypeError", "Assignment to constant variable.")?;
                return Ok(());
            }
            if self.analysis.owners.contains_key(&symbol) && self.analysis.needs_tdz(symbol) {
                self.check_tdz(symbol, name)?;
            }
            if self.analysis.scoping.symbol_flags(symbol).is_const_variable()
                || self.analysis.immutable_fn_names.contains(&symbol)
            {
                self.throw_error("TypeError", "Assignment to constant variable.")?;
                return Ok(());
            }
            if self.analysis.owners.contains_key(&symbol) {
                if let Some(slot) = self.frame_spill.binding_slot(symbol) {
                    return self.store_spilled_binding(symbol, slot, value);
                }
                let reg = self.cell(symbol)?;
                if self.analysis.resumable_boxed_lets.contains(&symbol) {
                    self.store_boxed_let(symbol, reg, value)?;
                } else if self.analysis.is_cell(symbol) {
                    self.emit_cell_store(reg, value, self.is_array_boxed(symbol))?;
                } else {
                    self.mov(reg, value);
                }
                return Ok(());
            }
        }
        if symbol.is_none() && self.analysis.is_cjs && name == "exports" {
            self.store_synth(SynthId::CjsExports, value)?;
            return Ok(());
        }
        if symbol.is_none() && self.analysis.is_cjs && name == "module" {
            self.store_synth(SynthId::CjsModule, value)?;
            return Ok(());
        }
        if symbol.is_none()
            && name == "arguments"
            && let Some(&target_fn) = self.analysis.fn_arguments_target.get(&self.id)
        {
            self.store_synth(SynthId::FnArguments(target_fn), value)?;
            return Ok(());
        }
        self.put_global(value, name)?;
        Ok(())
    }

    pub fn load_place(&mut self, dst: u8, place: &Place) -> Result<()> {
        match place {
            Place::Binding(symbol, name) => self.load_binding(dst, *symbol, name),
            Place::Property(obj, key) => self.get_key(dst, *obj, key),
            Place::PrivateField(obj, class_id, priv_idx) => {
                self.emit_private_get(dst, *obj, *class_id, *priv_idx)
            }
            Place::SuperProperty(key) => self.emit_super_get(dst, key),
        }
    }

    pub fn store_place(&mut self, place: &Place, value: u8) -> Result<()> {
        match place {
            Place::Binding(symbol, name) => self.store_binding(*symbol, name, value),
            Place::Property(obj, key) => self.put_key(*obj, key, value),
            Place::PrivateField(obj, class_id, priv_idx) => {
                self.emit_private_set(*obj, *class_id, *priv_idx, value)
            }
            Place::SuperProperty(key) => self.emit_super_set(key, value),
        }
    }

    pub fn enter_scope(&mut self, scope: ScopeId) -> Result<()> {
        let mark = self.mark();
        let mut symbols = self
            .analysis
            .scoping
            .get_bindings(scope)
            .values()
            .copied()
            .collect::<Vec<_>>();
        symbols.sort_by_key(|s| self.analysis.scoping.symbol_span(*s).start);
        for symbol in symbols {
            if !self
                .analysis
                .scoping
                .symbol_flags(symbol)
                .is_function_scoped_declaration()
            {
                if self.locals.contains_key(&symbol) {
                    let boxed = self.is_array_boxed(symbol);
                    if self.analysis.is_cell(symbol) {
                        let undefined = self.alloc()?;
                        self.emit(Opcode::LoadUndef, &[undefined]);
                        self.emit_cell_new(self.locals[&symbol], undefined, boxed)?;
                        self.release(mark);
                    }
                    if let Some(&tdz_reg) = self.tdz_regs.get(&symbol) {
                        if self.analysis.is_cell(symbol) {
                            let flag = self.alloc()?;
                            self.emit(Opcode::LoadFalse, &[flag]);
                            self.emit_cell_new(tdz_reg, flag, boxed)?;
                            self.release(mark);
                        } else {
                            self.emit(Opcode::LoadFalse, &[tdz_reg]);
                        }
                    }
                } else if self.frame_spill.locals.contains_key(&symbol) {
                    self.enter_scope_spilled(symbol)?;
                } else if self.is_resumable() {
                    let boxed = self.is_array_boxed(symbol);
                    if self.analysis.resumable_boxed_lets.contains(&symbol) {
                        let cell = self.load_cell_or_spilled(symbol)?;
                        let box_reg = self.alloc()?;
                        self.emit_u16(Opcode::NewArray, box_reg, 1);
                        self.emit_cell_store(cell, box_reg, boxed)?;
                        self.release(mark);
                    }
                    if let Some(&tdz_reg) = self.tdz_regs.get(&symbol)
                        && self.analysis.is_cell(symbol)
                    {
                        let flag = self.alloc()?;
                        self.emit(Opcode::LoadFalse, &[flag]);
                        self.emit_cell_store(tdz_reg, flag, boxed)?;
                        self.release(mark);
                    } else if let Some(tdz_slot) = self.frame_spill.tdz_slot(symbol)
                        && self.analysis.is_cell(symbol)
                    {
                        let cell = self.alloc()?;
                        let flag = self.alloc()?;
                        self.read_frame_spill(cell, tdz_slot)?;
                        self.emit(Opcode::LoadFalse, &[flag]);
                        self.emit_cell_store(cell, flag, boxed)?;
                        self.release(mark);
                    }
                }
            }
        }
        Ok(())
    }

    pub(crate) fn is_resumable_boxed_owner_or_driver(&self, symbol: SymbolId) -> bool {
        let Some(&owner) = self.analysis.owners.get(&symbol) else {
            return false;
        };
        self.id == owner
            || self
                .analysis
                .resumable
                .get(&owner)
                .is_some_and(|info| info.driver_id == self.id)
    }

    pub(crate) fn load_boxed_let(&mut self, dst: u8, symbol: SymbolId, reg: u8) -> Result<()> {
        let mark = self.mark();
        let box_reg = if self.is_resumable_boxed_owner_or_driver(symbol) {
            let b = self.alloc()?;
            self.emit_cell_load(b, reg, self.is_array_boxed(symbol))?;
            b
        } else {
            reg
        };
        let zero = self.alloc()?;
        self.emit(Opcode::LoadZero, &[zero]);
        self.emit(Opcode::GetByVal, &[dst, box_reg, zero]);
        self.release(mark);
        Ok(())
    }

    pub(crate) fn store_boxed_let(&mut self, symbol: SymbolId, reg: u8, value: u8) -> Result<()> {
        let mark = self.mark();
        let box_reg = if self.is_resumable_boxed_owner_or_driver(symbol) {
            let b = self.alloc()?;
            self.emit_cell_load(b, reg, self.is_array_boxed(symbol))?;
            b
        } else {
            reg
        };
        let zero = self.alloc()?;
        self.emit(Opcode::LoadZero, &[zero]);
        self.emit(Opcode::PutByVal, &[box_reg, zero, value]);
        self.release(mark);
        Ok(())
    }

    pub fn number(&mut self, dst: u8, number: f64) -> Result<()> {
        if number == 0.0 && number.is_sign_positive() {
            self.emit(Opcode::LoadZero, &[dst]);
        } else if number != 0.0
            && number >= i8::MIN as f64
            && number <= i8::MAX as f64
            && number.fract() == 0.0
        {
            self.emit(Opcode::LoadI8, &[dst, number as i8 as u8]);
        } else if number != 0.0
            && number >= i32::MIN as f64
            && number <= i32::MAX as f64
            && number.fract() == 0.0
        {
            let [a, b, c, d] = (number as i32).to_le_bytes();
            self.emit(Opcode::LoadI32, &[dst, a, b, c, d]);
        } else {
            let constant = self.pools.constant(self.module, number)?;
            self.emit_u16(Opcode::LoadConstF64, dst, constant);
        }
        Ok(())
    }

    pub fn string(&mut self, dst: u8, string: &str) {
        let [a, b, c, d] = self.module.intern_string(string).to_le_bytes();
        self.emit(Opcode::LoadStr, &[dst, a, b, c, d]);
    }

    pub fn string_wtf8(&mut self, dst: u8, bytes: &[u8]) {
        let [a, b, c, d] = self.module.intern_wtf8_bytes(bytes).to_le_bytes();
        self.emit(Opcode::LoadStr, &[dst, a, b, c, d]);
    }

    pub fn literal(&mut self, expression: &Expression<'_>) -> Option<LiteralConst> {
        use LiteralConst::*;
        if let Some(n) = crate::opt::numeric_constant(expression, self.boundary.is_some()) {
            return Some(F64(n));
        }
        match expression {
            Expression::BooleanLiteral(b) => Some(Bool(b.value)),
            Expression::NullLiteral(_) => Some(Null),
            Expression::StringLiteral(s) => {
                Some(Str(self.module.intern_wtf8_bytes(s.value.as_bytes())))
            }
            _ => None,
        }
    }

    pub fn load_this(&mut self, dst: u8) -> Result<()> {
        if let Some(&ctor_fn_id) = self.analysis.derived_this_target.get(&self.id) {
            return self.emit_derived_this(dst, ctor_fn_id);
        }
        if let Some(reg) = self.this_upvalue {
            self.mov(dst, reg);
        } else {
            self.emit(Opcode::LoadThis, &[dst]);
        }
        Ok(())
    }

    pub fn closure(&mut self, dst: u8, id: u16) -> Result<()> {
        let unit = self.analysis.functions[id as usize];
        let self_binding = match unit {
            Unit::Function(f) if f.r#type == FunctionType::FunctionExpression => {
                f.id.as_ref().and_then(|b| b.symbol_id.get())
            }
            _ => None,
        };
        let outer_mark = self.mark();
        let fresh_self_binding_cell = if let Some(symbol) = self_binding {
            let boxed = self.is_array_boxed(symbol);
            if let Some(&local_reg) = self.locals.get(&symbol) {
                let mark = self.mark();
                let undefined = self.alloc()?;
                self.emit(Opcode::LoadUndef, &[undefined]);
                self.emit_cell_new(local_reg, undefined, boxed)?;
                self.release(mark);
                None
            } else if let Some(&slot) = self.frame_spill.locals.get(&symbol) {
                let cell = self.alloc()?;
                let mark = self.mark();
                let undefined = self.alloc()?;
                self.emit(Opcode::LoadUndef, &[undefined]);
                self.emit_cell_new(cell, undefined, boxed)?;
                self.write_frame_spill(slot, cell)?;
                self.release(mark);
                Some((symbol, cell))
            } else {
                // Inside a resumable driver, allocate a fresh temp cell so we never
                // overwrite an Upval register (preserving Pass 4 verifier invariants).
                let cell = self.alloc()?;
                let mark = self.mark();
                let undefined = self.alloc()?;
                self.emit(Opcode::LoadUndef, &[undefined]);
                self.emit_cell_new(cell, undefined, boxed)?;
                self.release(mark);
                Some((symbol, cell))
            }
        } else {
            None
        };
        let layout = crate::spill::closure_upval_layout(self.analysis, id);
        let [a, b] = (self.fn_base + id).to_le_bytes();
        let resolve_slot = |this: &mut Self, slot: CaptureSlot| -> Result<(u8, u16)> {
            let m = this.mark();
            let reg = match slot {
                CaptureSlot::Binding(symbol) => {
                    if let Some((sb, cell)) = fresh_self_binding_cell
                        && sb == symbol
                    {
                        cell
                    } else if this.analysis.resumable_boxed_lets.contains(&symbol)
                        && this.is_resumable_boxed_owner_or_driver(symbol)
                        && this
                            .analysis
                            .owners
                            .get(&symbol)
                            .and_then(|o| this.analysis.resumable.get(o))
                            .is_none_or(|info| info.driver_id != id)
                    {
                        let cell = this.load_cell_or_spilled(symbol)?;
                        let box_reg = this.alloc()?;
                        this.emit_cell_load(box_reg, cell, this.is_array_boxed(symbol))?;
                        box_reg
                    } else {
                        this.load_cell_or_spilled(symbol)?
                    }
                }
                CaptureSlot::TdzCell(symbol) => {
                    if let Some(slot) = this.frame_spill.tdz_slot(symbol) {
                        let tmp = this.alloc()?;
                        this.read_frame_spill(tmp, slot)?;
                        tmp
                    } else {
                        *this
                            .tdz_regs
                            .get(&symbol)
                            .ok_or_else(|| CompileError::new("missing TDZ cell"))?
                    }
                }
                CaptureSlot::ArrowThis => {
                    let this_reg = this.alloc()?;
                    this.load_this(this_reg)?;
                    this_reg
                }
                CaptureSlot::Synth(synth) => {
                    if let Some(slot) = this.frame_spill.synth_slot(synth) {
                        let tmp = this.alloc()?;
                        this.read_frame_spill(tmp, slot)?;
                        tmp
                    } else {
                        this.synth_reg(synth)?
                    }
                }
            };
            Ok((reg, m))
        };
        let pack_reg = if !layout.packed.is_empty() {
            let pack = self.alloc()?;
            self.emit_u16(Opcode::NewArray, pack, 0);
            for slot in layout.packed {
                let (uv, m) = resolve_slot(self, slot)?;
                self.emit(Opcode::ArrayPush, &[pack, uv]);
                self.release(m);
            }
            Some(pack)
        } else {
            None
        };
        let total = layout.direct.len() + usize::from(pack_reg.is_some());
        if total == 1 {
            if let Some(pack) = pack_reg {
                self.emit(Opcode::NewClosure1, &[dst, a, b, pack]);
            } else {
                let (uv0, m) = resolve_slot(self, layout.direct[0])?;
                self.emit(Opcode::NewClosure1, &[dst, a, b, uv0]);
                self.release(m);
            }
        } else {
            self.emit(Opcode::NewClosure, &[dst, a, b, total as u8]);
            for (index, slot) in layout.direct.into_iter().enumerate() {
                let (uv, m) = resolve_slot(self, slot)?;
                self.emit(Opcode::SetClosureUpval, &[dst, index as u8, uv]);
                self.release(m);
            }
            if let Some(pack) = pack_reg {
                self.emit(Opcode::SetClosureUpval, &[dst, (total - 1) as u8, pack]);
            }
        }
        if let Some(symbol) = self_binding {
            let target = match fresh_self_binding_cell {
                Some((_, cell)) => cell,
                None => self.load_cell_or_spilled(symbol)?,
            };
            self.emit_cell_store(target, dst, self.is_array_boxed(symbol))?;
        }
        self.release(outer_mark);
        Ok(())
    }

    pub fn call_registers(
        &mut self,
        dst: u8,
        callee: u8,
        receiver: Option<u8>,
        args: &[u8],
    ) -> Result<()> {
        if receiver.is_none() && args.len() <= 3 {
            match args.len() {
                0 => self.emit(Opcode::Call0, &[dst, callee]),
                1 => self.emit(Opcode::Call1, &[dst, callee, args[0]]),
                2 => self.emit(Opcode::Call2, &[dst, callee, args[0], args[1]]),
                3 => self.emit(Opcode::Call3, &[dst, callee, args[0], args[1], args[2]]),
                _ => unreachable!(),
            }
            return Ok(());
        }
        let mark = self.mark();
        let base = self.alloc_n(args.len() + 2)?;
        self.mov(base, callee);
        if let Some(this) = receiver {
            self.mov(base + 1, this);
        } else {
            self.emit(Opcode::LoadUndef, &[base + 1]);
        }
        for (index, value) in args.iter().enumerate() {
            self.mov(base + 2 + index as u8, *value);
        }
        self.emit(Opcode::Call, &[dst, base, args.len() as u8]);
        self.release(mark);
        Ok(())
    }

    pub(crate) fn init_import_meta(&mut self) -> Result<()> {
        let meta_reg = self.synth_locals[&SynthId::ImportMeta];
        let mark = self.mark();
        let obj_ctor = self.alloc()?;
        self.get_global(obj_ctor, "Object")?;
        let create_fn = self.alloc()?;
        self.get_id(create_fn, obj_ctor, "create")?;
        let null_reg = self.alloc()?;
        self.emit(Opcode::LoadNull, &[null_reg]);
        self.call_registers(meta_reg, create_fn, Some(obj_ctor), &[null_reg])?;
        let url_reg = self.alloc()?;
        let url = self.analysis.module_url.clone();
        self.string(url_reg, &url);
        self.put_id(meta_reg, "url", url_reg)?;
        self.release(mark);
        Ok(())
    }

    pub(crate) fn emit_module_dep_prologue(&mut self) -> Result<()> {
        if self.analysis.module_static_deps.is_empty() {
            return Ok(());
        }
        let deps = self.analysis.module_static_deps.clone();
        let num_modules = self.analysis.num_modules;
        let mark = self.mark();
        let mods = self.synth_reg(SynthId::ModulesArray)?;
        let run_idx = self.alloc()?;
        self.number(run_idx, num_modules as f64)?;
        let run_dep = self.alloc()?;
        self.emit(Opcode::GetByVal, &[run_dep, mods, run_idx]);

        let mut async_slots = Vec::new();
        let step_mark = self.mark();
        for (dep_id, dep_is_async) in deps {
            let id_reg = self.alloc()?;
            self.number(id_reg, dep_id as f64)?;
            let res = self.alloc()?;
            self.emit(Opcode::Call1, &[res, run_dep, id_reg]);
            if dep_is_async {
                let slot = self.spill(res)?;
                async_slots.push(slot);
            }
            self.release(step_mark);
        }
        self.release(mark);

        for slot in async_slots {
            let m = self.mark();
            let p_reg = self.alloc()?;
            self.load_spill(p_reg, slot)?;
            let ign = self.alloc()?;
            self.emit_suspend_reg(p_reg, ign, 0)?;
            self.release(m);
        }
        Ok(())
    }

    pub(crate) fn emit_import_expr(&mut self, ie: &ImportExpression<'a>, dst: u8) -> Result<()> {
        if let Some(&target_mod_id) = self.analysis.module_dynamic_imports.get(&ie.span.start) {
            let mark = self.mark();
            let mods = self.synth_reg(SynthId::ModulesArray)?;
            let fn_idx = self.alloc()?;
            self.number(fn_idx, (self.analysis.num_modules + 1) as f64)?;
            let loader = self.alloc()?;
            self.emit(Opcode::GetByVal, &[loader, mods, fn_idx]);
            let id_reg = self.alloc()?;
            self.number(id_reg, target_mod_id as f64)?;
            self.emit(Opcode::Call1, &[dst, loader, id_reg]);
            self.release(mark);
            return Ok(());
        }
        // Non-literal or unbundled dynamic import(expr): evaluate specifier inside try/catch,
        // then reject with TypeError per capability-safe mode.
        let mark = self.mark();
        let try_start = self.ir.label();
        let try_end = self.ir.label();
        let catch_lbl = self.ir.label();
        let err_reg = self.alloc()?;

        self.ir.bind(try_start);
        let spec_reg = self.alloc()?;
        self.expr_into(&ie.source, spec_reg)?;
        self.throw_error(
            "TypeError",
            "dynamic runtime module loading is disabled in capability-safe mode",
        )?;
        self.ir.bind(try_end);

        self.ir.bind(catch_lbl);
        let p_ctor = self.alloc()?;
        self.get_global(p_ctor, "Promise")?;
        let rej_fn = self.alloc()?;
        self.get_id(rej_fn, p_ctor, "reject")?;
        self.call_registers(dst, rej_fn, Some(p_ctor), &[err_reg])?;
        self.ir.handler(try_start, try_end, catch_lbl, err_reg);
        self.release(mark);
        Ok(())
    }

    pub(crate) fn emit_module_export_defs(&mut self) -> Result<()> {
        if self.analysis.is_cjs {
            return Ok(());
        }
        let mark = self.mark();
        let mods = self.synth_reg(SynthId::ModulesArray)?;
        let idx = self.alloc()?;
        self.number(idx, self.analysis.module_id as f64)?;
        let ns = self.alloc()?;
        self.emit(Opcode::GetByVal, &[ns, mods, idx]);

        let exports = self.analysis.module_exports.clone();
        let item_mark = self.mark();
        for (exp, getter_fn) in exports {
            let exported_name = match &exp {
                ModuleExport::Local { exported_name, .. } => exported_name.as_str(),
                ModuleExport::DefaultExpr => "default",
                ModuleExport::Indirect { exported_name, .. } => exported_name.as_str(),
                ModuleExport::Namespace { exported_name, .. } => exported_name.as_str(),
                ModuleExport::CjsDefault { exported_name, .. } => exported_name.as_str(),
                ModuleExport::CjsNamed { exported_name, .. } => exported_name.as_str(),
            };
            let key = self.alloc()?;
            self.string(key, exported_name);
            let getter = self.alloc()?;
            self.closure(getter, getter_fn)?;
            let desc = self.alloc()?;
            self.emit(Opcode::NewObject, &[desc, 2]);
            let t = self.alloc()?;
            self.emit(Opcode::LoadTrue, &[t]);
            self.put_id(desc, "enumerable", t)?;
            self.put_id(desc, "get", getter)?;
            let ign = self.alloc()?;
            self.call_builtin(ign, crate::class::BUILTIN_OBJECT_DEFINE_PROP, &[ns, key, desc])?;
            self.release(item_mark);
        }
        // Freeze the ES module namespace exotic object so no importer can mutate or extend it
        // (e.g. planting a `.then` property for cross-package thenable hijacking). Live getter
        // accessors continue reading current bindings after freeze.
        let ign = self.alloc()?;
        self.call_builtin(ign, crate::class::BUILTIN_OBJECT_FREEZE, &[ns])?;
        self.release(mark);
        Ok(())
    }

    /// Transitively freeze all exported values (including class constructors, `.prototype`
    /// objects, methods, and nested exported records) after an ES module body finishes under
    /// `PackagePolicy::strict()`.
    pub(crate) fn emit_harden_module_exports(&mut self) -> Result<()> {
        if !self.analysis.is_module || !self.analysis.freeze_cjs_exports {
            return Ok(());
        }
        let mark = self.mark();
        let mods = self.synth_reg(SynthId::ModulesArray)?;
        let mod_idx = self.alloc()?;
        self.number(mod_idx, self.analysis.module_id as f64)?;
        let ns = self.alloc()?;
        self.emit(Opcode::GetByVal, &[ns, mods, mod_idx]);
        let ign = self.alloc()?;
        self.call_builtin(ign, crate::class::BUILTIN_HARDEN_EXPORT_GRAPH, &[ns])?;
        self.release(mark);
        Ok(())
    }

    fn compile_module_export_getter(&mut self, idx: u16) -> Result<()> {
        let exp = self.analysis.module_exports[idx as usize].0.clone();
        let dst = self.alloc()?;
        match exp {
            ModuleExport::Local { symbol, .. } => {
                let name = self.analysis.scoping.symbol_name(symbol).to_string();
                self.load_binding(dst, Some(symbol), &name)?;
            }
            ModuleExport::DefaultExpr => {
                self.load_synth(dst, SynthId::ModuleDefault)?;
            }
            ModuleExport::Indirect {
                dep_mod,
                remote_name,
                ..
            } => {
                let mods = self.synth_reg(SynthId::ModulesArray)?;
                let i = self.alloc()?;
                self.number(i, dep_mod as f64)?;
                let ns = self.alloc()?;
                self.emit(Opcode::GetByVal, &[ns, mods, i]);
                self.get_id(dst, ns, &remote_name)?;
            }
            ModuleExport::Namespace { dep_mod, .. } => {
                let mods = self.synth_reg(SynthId::ModulesArray)?;
                let i = self.alloc()?;
                self.number(i, dep_mod as f64)?;
                self.emit(Opcode::GetByVal, &[dst, mods, i]);
            }
            ModuleExport::CjsDefault { dep_mod, .. } => {
                let mods = self.synth_reg(SynthId::ModulesArray)?;
                let ci = self.alloc()?;
                self.number(ci, (self.analysis.num_modules + 2) as f64)?;
                let cjs_arr = self.alloc()?;
                self.emit(Opcode::GetByVal, &[cjs_arr, mods, ci]);
                let i = self.alloc()?;
                self.number(i, dep_mod as f64)?;
                let mod_obj = self.alloc()?;
                self.emit(Opcode::GetByVal, &[mod_obj, cjs_arr, i]);
                self.get_id(dst, mod_obj, "exports")?;
            }
            ModuleExport::CjsNamed {
                dep_mod, prop_name, ..
            } => {
                let mods = self.synth_reg(SynthId::ModulesArray)?;
                let ci = self.alloc()?;
                self.number(ci, (self.analysis.num_modules + 2) as f64)?;
                let cjs_arr = self.alloc()?;
                self.emit(Opcode::GetByVal, &[cjs_arr, mods, ci]);
                let i = self.alloc()?;
                self.number(i, dep_mod as f64)?;
                let mod_obj = self.alloc()?;
                self.emit(Opcode::GetByVal, &[mod_obj, cjs_arr, i]);
                let exp = self.alloc()?;
                self.get_id(exp, mod_obj, "exports")?;
                self.get_id(dst, exp, &prop_name)?;
            }
        }
        self.emit(Opcode::Ret, &[dst]);
        Ok(())
    }
}
