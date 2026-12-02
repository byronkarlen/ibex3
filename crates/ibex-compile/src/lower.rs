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
    scope::{Analysis, Unit},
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
    pub actions: Vec<Abrupt>,
}

pub(crate) struct Control {
    pub labels: Vec<String>,
    pub break_to: Label,
    pub continue_to: Option<Label>,
    pub finally_depth: usize,
    pub unlabeled_break: bool,
}

pub(crate) struct Lower<'m, 's, 'a> {
    pub module: &'m mut ModuleBuilder,
    pub pools: &'m mut Pools,
    pub analysis: &'s Analysis<'a>,
    pub id: u16,
    pub ir: Ir,
    pub locals: HashMap<SymbolId, u8>,
    pub tdz_regs: HashMap<SymbolId, u8>,
    pub bindings: HashMap<SymbolId, u8>,
    pub numbers: HashSet<SymbolId>,
    upvalue_regs: HashMap<SymbolId, u8>,
    pub this_upvalue: Option<u8>,
    pub next_reg: u16,
    max_regs: u16,
    local_top: u16,
    num_params: u16,
    num_ics: u16,
    pub controls: Vec<Control>,
    pub finalizers: Vec<Finally>,
    pub pending_labels: Vec<String>,
}

enum CaptureSlot {
    Binding(SymbolId),
    TdzCell(SymbolId),
    ArrowThis,
}

fn capture_slots(analysis: &Analysis<'_>, id: u16) -> Vec<CaptureSlot> {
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
    slots
}

impl<'m, 's, 'a> Lower<'m, 's, 'a> {
    pub fn new(
        module: &'m mut ModuleBuilder,
        pools: &'m mut Pools,
        analysis: &'s Analysis<'a>,
        id: u16,
    ) -> Result<Self> {
        let unit = analysis.functions[id as usize];
        let num_params = analysis
            .rest_arity
            .get(&id)
            .copied()
            .unwrap_or_else(|| unit.params().map_or(0, |p| p.items.len()));
        if num_params > 256 {
            return Err(CompileError::new("more than 256 incoming parameters"));
        }
        let mut result = Self {
            module,
            pools,
            analysis,
            id,
            ir: Ir::default(),
            locals: HashMap::new(),
            tdz_regs: HashMap::new(),
            bindings: HashMap::new(),
            numbers: analysis.numeric.clone(),
            upvalue_regs: HashMap::new(),
            this_upvalue: None,
            next_reg: num_params as u16,
            max_regs: (num_params as u16).max(1),
            local_top: 0,
            num_params: num_params as u16,
            num_ics: 0,
            controls: Vec::new(),
            finalizers: Vec::new(),
            pending_labels: Vec::new(),
        };
        result.ir.effectful_properties = analysis.effectful_properties;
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
        for symbol in analysis.scoping.symbol_ids() {
            if analysis.owners.get(&symbol) == Some(&id) {
                if !result.locals.contains_key(&symbol) {
                    let reg = result.alloc()?;
                    result.locals.insert(symbol, reg);
                }
                if analysis.needs_tdz(symbol) {
                    let reg = result.alloc()?;
                    result.tdz_regs.insert(symbol, reg);
                }
            }
        }
        let slots = capture_slots(analysis, id);
        if slots.len() > 255 {
            return Err(CompileError::new("more than 255 closure upvalues"));
        }
        for (index, slot) in slots.into_iter().enumerate() {
            let reg = result.alloc()?;
            result.emit(Opcode::GetUpval, &[reg, index as u8]);
            match slot {
                CaptureSlot::Binding(symbol) => {
                    result.upvalue_regs.insert(symbol, reg);
                }
                CaptureSlot::TdzCell(symbol) => {
                    result.tdz_regs.insert(symbol, reg);
                }
                CaptureSlot::ArrowThis => {
                    result.this_upvalue = Some(reg);
                }
            }
        }
        result.local_top = result.next_reg;
        Ok(result)
    }

    pub fn compile(
        mut self,
        unit: Unit<'a>,
        line_index: &LineIndex<'_>,
    ) -> Result<(FuncBuild, Vec<LineEntry>)> {
        let unit_start = match unit {
            Unit::Script(p) => p.span.start,
            Unit::Function(f) => f.span.start,
            Unit::Arrow(f) => f.span.start,
            Unit::EmptyConstructor(c) => c.span.start,
        };
        self.ir.set_span(Some(unit_start));
        let mark = self.mark();
        let locals = self
            .analysis
            .scoping
            .symbol_ids()
            .filter_map(|s| self.locals.get(&s).map(|&r| (s, r)))
            .collect::<Vec<_>>();
        for (symbol, reg) in locals {
            if self.analysis.is_cell(symbol) {
                let undefined = self.alloc()?;
                self.emit(Opcode::LoadUndef, &[undefined]);
                self.emit(Opcode::NewCell, &[reg, undefined]);
                self.release(mark);
            } else if reg as u16 >= self.num_params {
                self.emit(Opcode::LoadUndef, &[reg]);
            }
            if let Some(&tdz_reg) = self.tdz_regs.get(&symbol) {
                if self.analysis.is_cell(symbol) {
                    let flag = self.alloc()?;
                    self.emit(Opcode::LoadFalse, &[flag]);
                    self.emit(Opcode::NewCell, &[tdz_reg, flag]);
                    self.release(mark);
                } else {
                    self.emit(Opcode::LoadFalse, &[tdz_reg]);
                }
            }
        }
        if let Some(params) = unit.params() {
            for (index, param) in params.items.iter().enumerate() {
                let input = index as u8;
                if let Some(default) = &param.initializer {
                    self.default_value(input, default)?;
                }
                self.bind_pattern(&param.pattern, input)?;
                self.release(mark);
            }
            if let Some(rest) = &params.rest {
                let array = self.alloc()?;
                self.emit_u16(
                    Opcode::NewArray,
                    array,
                    self.num_params - params.items.len() as u16,
                );
                for index in params.items.len()..self.num_params as usize {
                    self.emit(Opcode::ArrayPush, &[array, index as u8]);
                }
                self.bind_pattern(&rest.rest.argument, array)?;
                self.release(mark);
            }
        }
        match unit {
            Unit::Script(program) => self.statements(&program.body)?,
            Unit::Function(f) => self.statements(&f.body.as_ref().unwrap().statements)?,
            Unit::Arrow(f) => match &f.body {
                ArrowFunctionBody::FunctionBody(body) => self.statements(&body.statements)?,
                expression => {
                    let value = self.expr(expression.to_expression())?;
                    self.emit(Opcode::Ret, &[value]);
                }
            },
            Unit::EmptyConstructor(_) => {}
        }
        self.emit(Opcode::RetUndef, &[]);
        let (code, handlers, lines) =
            self.ir
                .finish(self.local_top, self.num_params, &mut self.max_regs, line_index)?;
        Ok((
            FuncBuild {
                name_str: self.module.intern_string(unit.name()),
                num_regs: self.max_regs.max(1),
                num_params: self.num_params,
                num_ics: self.num_ics,
                num_upvalues: capture_slots(self.analysis, self.id).len() as u16,
                flags: 0,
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

    pub fn mark_initialized(&mut self, symbol: SymbolId) -> Result<()> {
        if let Some(&tdz_reg) = self.tdz_regs.get(&symbol) {
            if self.analysis.is_cell(symbol) {
                let mark = self.mark();
                let flag = self.alloc()?;
                self.emit(Opcode::LoadTrue, &[flag]);
                self.emit(Opcode::StoreCell, &[tdz_reg, flag]);
                self.release(mark);
            } else {
                self.emit(Opcode::LoadTrue, &[tdz_reg]);
            }
        }
        Ok(())
    }

    fn check_tdz(&mut self, symbol: SymbolId, name: &str) -> Result<()> {
        if let Some(&tdz_reg) = self.tdz_regs.get(&symbol) {
            let ok = self.ir.label();
            if self.analysis.is_cell(symbol) {
                let mark = self.mark();
                let flag = self.alloc()?;
                self.emit(Opcode::LoadCell, &[flag, tdz_reg]);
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
        if let Some(reg) = symbol.and_then(|s| self.bindings.get(&s).copied()) {
            self.mov(dst, reg);
            return Ok(());
        }
        if let Some(symbol) = symbol
            && self.analysis.owners.contains_key(&symbol)
        {
            let reg = self.cell(symbol)?;
            self.check_tdz(symbol, name)?;
            if self.analysis.is_cell(symbol) {
                self.emit(Opcode::LoadCell, &[dst, reg]);
            } else {
                self.mov(dst, reg);
            }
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
            let reg = self.cell(symbol)?;
            if self.analysis.is_cell(symbol) {
                self.emit(Opcode::StoreCell, &[reg, value]);
            } else {
                self.mov(reg, value);
            }
            self.mark_initialized(symbol)?;
        } else {
            self.put_global(value, name)?;
        }
        Ok(())
    }

    pub fn store_binding(&mut self, symbol: Option<SymbolId>, name: &str, value: u8) -> Result<()> {
        if let Some(symbol) = symbol {
            if self.analysis.owners.contains_key(&symbol) && self.analysis.needs_tdz(symbol) {
                self.check_tdz(symbol, name)?;
            }
            if self.analysis.scoping.symbol_flags(symbol).is_const_variable() {
                self.throw_error("TypeError", "Assignment to constant variable.")?;
                return Ok(());
            }
            if self.analysis.owners.contains_key(&symbol) {
                let reg = self.cell(symbol)?;
                if self.analysis.is_cell(symbol) {
                    self.emit(Opcode::StoreCell, &[reg, value]);
                } else {
                    self.mov(reg, value);
                }
                return Ok(());
            }
        }
        self.put_global(value, name)?;
        Ok(())
    }

    pub fn load_place(&mut self, dst: u8, place: &Place) -> Result<()> {
        match place {
            Place::Binding(symbol, name) => self.load_binding(dst, *symbol, name),
            Place::Property(obj, key) => self.get_key(dst, *obj, key),
        }
    }

    pub fn store_place(&mut self, place: &Place, value: u8) -> Result<()> {
        match place {
            Place::Binding(symbol, name) => self.store_binding(*symbol, name, value),
            Place::Property(obj, key) => self.put_key(*obj, key, value),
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
            if self.locals.contains_key(&symbol)
                && !self
                    .analysis
                    .scoping
                    .symbol_flags(symbol)
                    .is_function_scoped_declaration()
            {
                if self.analysis.is_cell(symbol) {
                    let undefined = self.alloc()?;
                    self.emit(Opcode::LoadUndef, &[undefined]);
                    self.emit(Opcode::NewCell, &[self.locals[&symbol], undefined]);
                    self.release(mark);
                }
                if let Some(&tdz_reg) = self.tdz_regs.get(&symbol) {
                    if self.analysis.is_cell(symbol) {
                        let flag = self.alloc()?;
                        self.emit(Opcode::LoadFalse, &[flag]);
                        self.emit(Opcode::NewCell, &[tdz_reg, flag]);
                        self.release(mark);
                    } else {
                        self.emit(Opcode::LoadFalse, &[tdz_reg]);
                    }
                }
            }
        }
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

    pub fn literal(&mut self, expression: &Expression<'_>) -> Option<LiteralConst> {
        use LiteralConst::*;
        if let Some(n) = crate::opt::numeric_constant(expression) {
            return Some(F64(n));
        }
        match expression {
            Expression::BooleanLiteral(b) => Some(Bool(b.value)),
            Expression::NullLiteral(_) => Some(Null),
            Expression::StringLiteral(s) => Some(Str(self
                .module
                .intern_string(&s.value.display().to_string()))),
            _ => None,
        }
    }

    pub fn load_this(&mut self, dst: u8) {
        if let Some(reg) = self.this_upvalue {
            self.mov(dst, reg);
        } else {
            self.emit(Opcode::LoadThis, &[dst]);
        }
    }

    pub fn closure(&mut self, dst: u8, id: u16) -> Result<()> {
        let unit = self.analysis.functions[id as usize];
        let self_binding = match unit {
            Unit::Function(f) if f.r#type == FunctionType::FunctionExpression => {
                f.id.as_ref().and_then(|b| b.symbol_id.get())
            }
            _ => None,
        };
        if let Some(symbol) = self_binding {
            let mark = self.mark();
            let undefined = self.alloc()?;
            self.emit(Opcode::LoadUndef, &[undefined]);
            self.emit(Opcode::NewCell, &[self.cell(symbol)?, undefined]);
            self.release(mark);
        }
        let slots = capture_slots(self.analysis, id);
        let count = slots.len();
        let [a, b] = id.to_le_bytes();
        if count == 1 {
            match slots[0] {
                CaptureSlot::Binding(symbol) => {
                    let uv0 = self.cell(symbol)?;
                    self.emit(Opcode::NewClosure1, &[dst, a, b, uv0]);
                }
                CaptureSlot::TdzCell(symbol) => {
                    let uv0 = *self
                        .tdz_regs
                        .get(&symbol)
                        .ok_or_else(|| CompileError::new("missing TDZ cell"))?;
                    self.emit(Opcode::NewClosure1, &[dst, a, b, uv0]);
                }
                CaptureSlot::ArrowThis => {
                    let mark = self.mark();
                    let this = self.alloc()?;
                    self.load_this(this);
                    self.emit(Opcode::NewClosure1, &[dst, a, b, this]);
                    self.release(mark);
                }
            }
        } else {
            self.emit(Opcode::NewClosure, &[dst, a, b, count as u8]);
            for (index, slot) in slots.into_iter().enumerate() {
                match slot {
                    CaptureSlot::Binding(symbol) => {
                        self.emit(
                            Opcode::SetClosureUpval,
                            &[dst, index as u8, self.cell(symbol)?],
                        );
                    }
                    CaptureSlot::TdzCell(symbol) => {
                        let uv = *self
                            .tdz_regs
                            .get(&symbol)
                            .ok_or_else(|| CompileError::new("missing TDZ cell"))?;
                        self.emit(Opcode::SetClosureUpval, &[dst, index as u8, uv]);
                    }
                    CaptureSlot::ArrowThis => {
                        let mark = self.mark();
                        let this = self.alloc()?;
                        self.load_this(this);
                        self.emit(Opcode::SetClosureUpval, &[dst, index as u8, this]);
                        self.release(mark);
                    }
                }
            }
        }
        if let Some(symbol) = self_binding {
            self.emit(Opcode::StoreCell, &[self.cell(symbol)?, dst]);
        }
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
}
