//! Frame layout, binding access, and common instruction construction.

use std::collections::{HashMap, HashSet};

use ibex_bc::{FuncBuild, LiteralConst, ModuleBuilder, Opcode};
use oxc_ast::ast::*;
use oxc_semantic::{ScopeId, SymbolId};

use crate::{
    CompileError, Result,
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
            if analysis.owners.get(&symbol) == Some(&id) && !result.locals.contains_key(&symbol) {
                let reg = result.alloc()?;
                result.locals.insert(symbol, reg);
            }
        }
        let captures = &analysis.upvalues[id as usize];
        let count = captures.len() + usize::from(analysis.facts.arrow_this[id as usize]);
        if count > 255 {
            return Err(CompileError::new("more than 255 closure upvalues"));
        }
        for (index, &symbol) in captures.iter().enumerate() {
            let reg = result.alloc()?;
            result.upvalue_regs.insert(symbol, reg);
            result.emit(Opcode::GetUpval, &[reg, index as u8]);
        }
        if analysis.facts.arrow_this[id as usize] {
            let reg = result.alloc()?;
            result.emit(Opcode::GetUpval, &[reg, captures.len() as u8]);
            result.this_upvalue = Some(reg);
        }
        result.local_top = result.next_reg;
        Ok(result)
    }

    pub fn compile(mut self, unit: Unit<'a>) -> Result<FuncBuild> {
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
        let (code, handlers) = self.ir.finish(self.local_top, self.num_params, &mut self.max_regs)?;
        Ok(FuncBuild {
            name_str: self.module.intern_string(unit.name()),
            num_regs: self.max_regs.max(1),
            num_params: self.num_params,
            num_ics: self.num_ics,
            num_upvalues: (self.analysis.upvalues[self.id as usize].len()
                + usize::from(self.analysis.facts.arrow_this[self.id as usize]))
                as u16,
            flags: 0,
            code,
            handlers,
        })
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

    pub fn ic(&mut self) -> u8 {
        let slot = self.num_ics.min(255) as u8;
        self.num_ics = (self.num_ics + 1).min(256);
        slot
    }

    pub fn get_global(&mut self, dst: u8, name: &str) -> Result<()> {
        let [a, b] = self.atom(name)?.to_le_bytes();
        let ic = self.ic();
        self.emit(Opcode::GetGlobalById, &[dst, a, b, ic]);
        Ok(())
    }

    pub fn put_global(&mut self, value: u8, name: &str) -> Result<()> {
        let [a, b] = self.atom(name)?.to_le_bytes();
        let ic = self.ic();
        self.emit(Opcode::PutGlobalById, &[value, a, b, ic]);
        Ok(())
    }

    pub fn get_id(&mut self, dst: u8, obj: u8, name: &str) -> Result<()> {
        if name == "length" {
            self.emit(Opcode::GetLength, &[dst, obj]);
            return Ok(());
        }
        let [a, b] = self.atom(name)?.to_le_bytes();
        let ic = self.ic();
        self.emit(Opcode::GetById, &[dst, obj, a, b, ic]);
        Ok(())
    }

    pub fn get_key(&mut self, dst: u8, obj: u8, key: &Key) {
        match *key {
            Key::Register(key) => self.emit(Opcode::GetByVal, &[dst, obj, key]),
            Key::Id(atom) => {
                let [a, b] = atom.to_le_bytes();
                let ic = self.ic();
                self.emit(Opcode::GetById, &[dst, obj, a, b, ic]);
            }
        }
    }

    pub fn put_key(&mut self, obj: u8, key: &Key, value: u8) {
        match *key {
            Key::Register(key) => self.emit(Opcode::PutByVal, &[obj, key, value]),
            Key::Id(atom) => {
                let [a, b] = atom.to_le_bytes();
                let ic = self.ic();
                self.emit(Opcode::PutById, &[obj, value, a, b, ic]);
            }
        }
    }

    pub fn put_id(&mut self, obj: u8, name: &str, value: u8) -> Result<()> {
        let key = Key::Id(self.atom(name)?);
        self.put_key(obj, &key, value);
        Ok(())
    }

    pub fn cell(&self, symbol: SymbolId) -> Result<u8> {
        self.locals
            .get(&symbol)
            .or_else(|| self.upvalue_regs.get(&symbol))
            .copied()
            .ok_or_else(|| CompileError::new("missing captured binding"))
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

    pub fn store_binding(&mut self, symbol: Option<SymbolId>, name: &str, value: u8) -> Result<()> {
        if let Some(symbol) = symbol
            && self.analysis.owners.contains_key(&symbol)
        {
            let reg = self.cell(symbol)?;
            if self.analysis.is_cell(symbol) {
                self.emit(Opcode::StoreCell, &[reg, value]);
            } else {
                self.mov(reg, value);
            }
        } else {
            self.put_global(value, name)?;
        }
        Ok(())
    }

    pub fn load_place(&mut self, dst: u8, place: &Place) -> Result<()> {
        match place {
            Place::Binding(symbol, name) => self.load_binding(dst, *symbol, name),
            Place::Property(obj, key) => {
                self.get_key(dst, *obj, key);
                Ok(())
            }
        }
    }

    pub fn store_place(&mut self, place: &Place, value: u8) -> Result<()> {
        match place {
            Place::Binding(symbol, name) => self.store_binding(*symbol, name, value),
            Place::Property(obj, key) => {
                self.put_key(*obj, key, value);
                Ok(())
            }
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
            if self.analysis.is_cell(symbol)
                && self.locals.contains_key(&symbol)
                && !self
                    .analysis
                    .scoping
                    .symbol_flags(symbol)
                    .is_function_scoped_declaration()
            {
                let undefined = self.alloc()?;
                self.emit(Opcode::LoadUndef, &[undefined]);
                self.emit(Opcode::NewCell, &[self.locals[&symbol], undefined]);
                self.release(mark);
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
        let captures = self.analysis.upvalues[id as usize].clone();
        let arrow_this = self.analysis.facts.arrow_this[id as usize];
        let count = captures.len() + usize::from(arrow_this);
        let [a, b] = id.to_le_bytes();
        if count == 1 {
            if captures.len() == 1 {
                let uv0 = self.cell(captures[0])?;
                self.emit(Opcode::NewClosure1, &[dst, a, b, uv0]);
            } else {
                let mark = self.mark();
                let this = self.alloc()?;
                self.load_this(this);
                self.emit(Opcode::NewClosure1, &[dst, a, b, this]);
                self.release(mark);
            }
        } else {
            self.emit(Opcode::NewClosure, &[dst, a, b, count as u8]);
            for (index, symbol) in captures.iter().enumerate() {
                self.emit(
                    Opcode::SetClosureUpval,
                    &[dst, index as u8, self.cell(*symbol)?],
                );
            }
            if arrow_this {
                let mark = self.mark();
                let this = self.alloc()?;
                self.load_this(this);
                self.emit(Opcode::SetClosureUpval, &[dst, captures.len() as u8, this]);
                self.release(mark);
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
