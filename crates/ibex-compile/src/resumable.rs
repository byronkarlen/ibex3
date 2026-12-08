//! Unified AST-direct state-machine lowering for generators and `async`/`await`.
//!
//! Generators and `async` functions share ONE suspension/resumption IR mechanism:
//! - Only actual `yield`/`await` points receive state numbers; normal control flow
//!   (if/else, loops, break/continue, try/catch/finally) lowers directly to IR jumps
//!   and native `.ibc` exception handlers with original source `Span`s intact.
//! - User locals live in closure cells allocated by the outer factory function and
//!   loaded via `GetUpval` at driver entry, so all paths verify statically.
//!
//! @ref LLP 0005.003#step-1--reverse-pipeline-direct-lowering-green-at-every-step — unified AST-direct generator and async state machine

use ibex_bc::{LiteralConst, Opcode};
use oxc_ast::ast::*;

use crate::{
    CompileError, Result,
    ir::Label,
    lower::{Abrupt, Lower},
    scope::{ResumableKind, SynthId, Unit},
};

pub(crate) struct ResumableCtx {
    pub outer_id: u16,
    pub kind: ResumableKind,
    pub resume_points: Vec<(i32, Label)>,
    pub spill_top: u32,
}

impl ResumableCtx {
    pub fn new(outer_id: u16, kind: ResumableKind) -> Self {
        Self {
            outer_id,
            kind,
            resume_points: Vec::new(),
            spill_top: 0,
        }
    }
}

/// Returns true if `expr` contains a `yield` or `await` in the current function body
/// (without crossing nested function/arrow/class boundaries).
pub(crate) fn expr_suspends(expr: &Expression<'_>) -> bool {
    match expr {
        Expression::YieldExpression(_) | Expression::AwaitExpression(_) => true,
        Expression::FunctionExpression(_)
        | Expression::ArrowFunctionExpression(_)
        | Expression::NumericLiteral(_)
        | Expression::BooleanLiteral(_)
        | Expression::NullLiteral(_)
        | Expression::StringLiteral(_)
        | Expression::BigIntLiteral(_)
        | Expression::RegExpLiteral(_)
        | Expression::Identifier(_)
        | Expression::ThisExpression(_)
        | Expression::Super(_)
        | Expression::NewTarget(_)
        | Expression::ImportMeta(_) => false,
        Expression::ClassExpression(c) => class_suspends(c),
        Expression::JSXElement(e) => jsx_element_suspends(e),
        Expression::JSXFragment(f) => jsx_children_suspend(&f.children),
        Expression::ParenthesizedExpression(e) => expr_suspends(&e.expression),
        Expression::TSAsExpression(e) => expr_suspends(&e.expression),
        Expression::TSSatisfiesExpression(e) => expr_suspends(&e.expression),
        Expression::TSTypeAssertion(e) => expr_suspends(&e.expression),
        Expression::TSNonNullExpression(e) => expr_suspends(&e.expression),
        Expression::TSInstantiationExpression(e) => expr_suspends(&e.expression),
        Expression::UnaryExpression(e) => expr_suspends(&e.argument),
        Expression::UpdateExpression(e) => simple_target_suspends(&e.argument),
        Expression::BinaryExpression(e) => expr_suspends(&e.left) || expr_suspends(&e.right),
        Expression::LogicalExpression(e) => expr_suspends(&e.left) || expr_suspends(&e.right),
        Expression::ConditionalExpression(e) => {
            expr_suspends(&e.test) || expr_suspends(&e.consequent) || expr_suspends(&e.alternate)
        }
        Expression::SequenceExpression(e) => e.expressions.iter().any(expr_suspends),
        Expression::AssignmentExpression(e) => {
            target_suspends(&e.left) || expr_suspends(&e.right)
        }
        Expression::StaticMemberExpression(e) => expr_suspends(&e.object),
        Expression::ComputedMemberExpression(e) => {
            expr_suspends(&e.object) || expr_suspends(&e.expression)
        }
        Expression::PrivateFieldExpression(e) => expr_suspends(&e.object),
        Expression::PrivateInExpression(e) => expr_suspends(&e.right),
        Expression::CallExpression(e) => {
            expr_suspends(&e.callee) || args_suspend(&e.arguments)
        }
        Expression::NewExpression(e) => {
            expr_suspends(&e.callee) || args_suspend(&e.arguments)
        }
        Expression::ArrayExpression(e) => array_suspends(e),
        Expression::ObjectExpression(e) => object_suspends(e),
        Expression::TemplateLiteral(t) => t.expressions.iter().any(expr_suspends),
        Expression::TaggedTemplateExpression(t) => {
            expr_suspends(&t.tag) || t.quasi.expressions.iter().any(expr_suspends)
        }
        Expression::ChainExpression(e) => chain_suspends(&e.expression),
        Expression::ImportExpression(e) => expr_suspends(&e.source),
        _ => false,
    }
}

pub(crate) fn args_suspend(args: &[Argument<'_>]) -> bool {
    args.iter().any(|a| match a {
        Argument::SpreadElement(s) => expr_suspends(&s.argument),
        other => expr_suspends(other.to_expression()),
    })
}

pub(crate) fn array_suspends(a: &ArrayExpression<'_>) -> bool {
    a.elements.iter().any(|el| match el {
        ArrayExpressionElement::SpreadElement(s) => expr_suspends(&s.argument),
        ArrayExpressionElement::Elision(_) => false,
        other => expr_suspends(other.to_expression()),
    })
}

pub(crate) fn object_suspends(o: &ObjectExpression<'_>) -> bool {
    o.properties.iter().any(|p| match p {
        ObjectPropertyKind::ObjectProperty(p) => {
            p.key.as_expression().is_some_and(expr_suspends)
                || (p.kind == PropertyKind::Init && !p.method && expr_suspends(&p.value))
        }
        ObjectPropertyKind::SpreadProperty(p) => expr_suspends(&p.argument),
    })
}

fn chain_suspends(e: &ChainElement<'_>) -> bool {
    match e {
        ChainElement::CallExpression(c) => expr_suspends(&c.callee) || args_suspend(&c.arguments),
        ChainElement::StaticMemberExpression(m) => expr_suspends(&m.object),
        ChainElement::ComputedMemberExpression(m) => {
            expr_suspends(&m.object) || expr_suspends(&m.expression)
        }
        ChainElement::PrivateFieldExpression(m) => expr_suspends(&m.object),
        ChainElement::TSNonNullExpression(e) => expr_suspends(&e.expression),
    }
}

pub(crate) fn simple_target_suspends(t: &SimpleAssignmentTarget<'_>) -> bool {
    match t {
        SimpleAssignmentTarget::StaticMemberExpression(m) => expr_suspends(&m.object),
        SimpleAssignmentTarget::ComputedMemberExpression(m) => {
            expr_suspends(&m.object) || expr_suspends(&m.expression)
        }
        SimpleAssignmentTarget::PrivateFieldExpression(m) => expr_suspends(&m.object),
        SimpleAssignmentTarget::TSAsExpression(e) => expr_suspends(&e.expression),
        SimpleAssignmentTarget::TSSatisfiesExpression(e) => expr_suspends(&e.expression),
        SimpleAssignmentTarget::TSTypeAssertion(e) => expr_suspends(&e.expression),
        SimpleAssignmentTarget::TSNonNullExpression(e) => expr_suspends(&e.expression),
        _ => false,
    }
}

pub(crate) fn target_suspends(t: &AssignmentTarget<'_>) -> bool {
    if let Some(simple) = t.as_simple_assignment_target() {
        return simple_target_suspends(simple);
    }
    match t {
        AssignmentTarget::ArrayAssignmentTarget(a) => {
            a.elements.iter().flatten().any(maybe_default_suspends)
                || a.rest.as_ref().is_some_and(|r| target_suspends(&r.target))
        }
        AssignmentTarget::ObjectAssignmentTarget(o) => {
            o.properties.iter().any(|p| match p {
                AssignmentTargetProperty::AssignmentTargetPropertyIdentifier(p) => {
                    p.init.as_ref().is_some_and(expr_suspends)
                }
                AssignmentTargetProperty::AssignmentTargetPropertyProperty(p) => {
                    p.name.as_expression().is_some_and(expr_suspends)
                        || maybe_default_suspends(&p.binding)
                }
            }) || o.rest.as_ref().is_some_and(|r| target_suspends(&r.target))
        }
        _ => false,
    }
}

fn maybe_default_suspends(t: &AssignmentTargetMaybeDefault<'_>) -> bool {
    match t {
        AssignmentTargetMaybeDefault::AssignmentTargetWithDefault(d) => {
            target_suspends(&d.binding) || expr_suspends(&d.init)
        }
        other => target_suspends(other.to_assignment_target()),
    }
}

pub(crate) fn pattern_suspends(p: &BindingPattern<'_>) -> bool {
    match p {
        BindingPattern::BindingIdentifier(_) => false,
        BindingPattern::AssignmentPattern(a) => {
            pattern_suspends(&a.left) || expr_suspends(&a.right)
        }
        BindingPattern::ArrayPattern(a) => {
            a.elements.iter().flatten().any(pattern_suspends)
                || a.rest.as_ref().is_some_and(|r| pattern_suspends(&r.argument))
        }
        BindingPattern::ObjectPattern(o) => {
            o.properties.iter().any(|prop| {
                prop.key.as_expression().is_some_and(expr_suspends)
                    || pattern_suspends(&prop.value)
            }) || o.rest.as_ref().is_some_and(|r| pattern_suspends(&r.argument))
        }
    }
}

fn class_suspends(c: &Class<'_>) -> bool {
    c.heritage
        .as_ref()
        .is_some_and(|h| expr_suspends(&h.expression))
        || c.body.body.iter().any(|el| match el {
            ClassElement::MethodDefinition(m) => {
                m.key.as_expression().is_some_and(expr_suspends)
            }
            ClassElement::PropertyDefinition(p) => {
                p.key.as_expression().is_some_and(expr_suspends)
            }
            _ => false,
        })
}

pub(crate) fn jsx_element_suspends(e: &JSXElement<'_>) -> bool {
    e.opening_element.attributes.iter().any(|attr| match attr {
        JSXAttributeItem::Attribute(a) => match &a.value {
            Some(JSXAttributeValue::ExpressionContainer(c)) => {
                !matches!(c.expression, JSXExpression::EmptyExpression(_))
                    && expr_suspends(c.expression.to_expression())
            }
            Some(JSXAttributeValue::Element(inner)) => jsx_element_suspends(inner),
            Some(JSXAttributeValue::Fragment(f)) => jsx_children_suspend(&f.children),
            _ => false,
        },
        JSXAttributeItem::SpreadAttribute(s) => expr_suspends(&s.argument),
    }) || jsx_children_suspend(&e.children)
}

pub(crate) fn jsx_children_suspend(children: &[JSXChild<'_>]) -> bool {
    children.iter().any(|child| match child {
        JSXChild::Text(_) => false,
        JSXChild::ExpressionContainer(c) => {
            !matches!(c.expression, JSXExpression::EmptyExpression(_))
                && expr_suspends(c.expression.to_expression())
        }
        JSXChild::Element(e) => jsx_element_suspends(e),
        JSXChild::Fragment(f) => jsx_children_suspend(&f.children),
        JSXChild::Spread(s) => expr_suspends(&s.expression),
    })
}

impl<'a> Lower<'_, '_, 'a> {
    pub(crate) fn is_resumable(&self) -> bool {
        self.resumable.is_some()
    }

    pub(crate) fn spill_mark(&self) -> u32 {
        self.resumable.as_ref().map_or(0, |r| r.spill_top)
    }

    pub(crate) fn release_spill(&mut self, mark: u32) {
        if let Some(r) = &mut self.resumable {
            r.spill_top = mark;
        }
    }

    pub(crate) fn alloc_spill_slot(&mut self) -> u32 {
        let r = self.resumable.as_mut().expect("alloc_spill_slot outside resumable");
        let slot = r.spill_top;
        r.spill_top += 1;
        slot
    }

    pub(crate) fn store_spill(&mut self, slot: u32, reg: u8) -> Result<()> {
        let outer_id = self.resumable.as_ref().unwrap().outer_id;
        let spill_arr = self.synth_reg(SynthId::ResumableSpill(outer_id))?;
        let mark = self.mark();
        let idx = self.alloc()?;
        self.number(idx, slot as f64)?;
        self.emit(Opcode::PutByVal, &[spill_arr, idx, reg]);
        self.release(mark);
        Ok(())
    }

    pub(crate) fn load_spill(&mut self, dst: u8, slot: u32) -> Result<()> {
        let outer_id = self.resumable.as_ref().unwrap().outer_id;
        let spill_arr = self.synth_reg(SynthId::ResumableSpill(outer_id))?;
        let mark = self.mark();
        let idx = self.alloc()?;
        self.number(idx, slot as f64)?;
        self.emit(Opcode::GetByVal, &[dst, spill_arr, idx]);
        self.release(mark);
        Ok(())
    }

    pub(crate) fn spill(&mut self, reg: u8) -> Result<u32> {
        let slot = self.alloc_spill_slot();
        self.store_spill(slot, reg)?;
        Ok(slot)
    }

    /// Build `{ value: val_reg, done }` using a compact object literal template.
    fn emit_iter_result(&mut self, dst: u8, val_reg: u8, done: bool) -> Result<()> {
        let val_key = self.module.intern_string("value");
        let done_key = self.module.intern_string("done");
        self.pools.object()?;
        let tmpl = self.module.add_obj_template(vec![
            (val_key, LiteralConst::Undefined),
            (done_key, LiteralConst::Bool(done)),
        ]);
        self.emit_u16(Opcode::NewObjectWithBuffer, dst, tmpl);
        self.emit(Opcode::PutOwnBySlot, &[dst, 0, val_reg]);
        Ok(())
    }

    /// Compile the outer factory function for a generator or `async` function.
    pub(crate) fn compile_resumable_outer(&mut self, unit: Unit<'a>) -> Result<()> {
        let info = self.analysis.resumable[&self.id];
        let mark = self.mark();

        // Initialize state cell = 0 (generators encode running as state = -2)
        let zero = self.alloc()?;
        self.emit(Opcode::LoadZero, &[zero]);
        self.store_synth(SynthId::ResumableState(self.id), zero)?;

        if info.needs_spill {
            let spill_reg = self.synth_locals[&SynthId::ResumableSpill(self.id)];
            self.emit_u16(Opcode::NewArray, spill_reg, 0);
        }

        if info.uses_this && !unit.is_arrow() {
            let this_reg = self.synth_locals[&SynthId::ResumableThis(self.id)];
            self.load_this(this_reg)?;
        }

        // Capture `arguments` before defaults run.
        self.init_fn_arguments(unit)?;
        if matches!(unit, Unit::Script(_)) {
            if self.analysis.uses_import_meta {
                self.init_import_meta()?;
            }
            if self.analysis.is_module {
                self.emit_module_export_defs()?;
            }
        }

        // Bind parameters:
        // - Generators evaluate parameter defaults/destructuring synchronously in outer.
        // - Async functions defer non-simple parameter defaults/destructuring into driver
        //   so any error rejects the returned Promise instead of throwing synchronously.
        if let Some(params) = unit.params() {
            if info.kind == ResumableKind::Async && info.defer_params {
                for index in 0..params.items.len() {
                    let raw_reg = self.synth_locals[&SynthId::AsyncRawParam(self.id, index as u16)];
                    self.mov(raw_reg, index as u8);
                }
                if params.rest.is_some() {
                    let rest_reg = self.synth_locals[&SynthId::AsyncRawRest(self.id)];
                    let src = self.rest_reg.expect("rest_reg allocated in Lower::new");
                    self.mov(rest_reg, src);
                }
            } else {
                for (index, param) in params.items.iter().enumerate() {
                    let input = index as u8;
                    if let Some(default) = &param.initializer {
                        self.default_value(input, default)?;
                    }
                    self.bind_pattern(&param.pattern, input)?;
                    self.release(mark);
                }
                if let Some(rest) = &params.rest {
                    let array = self.rest_reg.expect("rest_reg allocated in Lower::new");
                    self.bind_pattern(&rest.rest.argument, array)?;
                    self.release(mark);
                }
            }
        }
        self.release(mark);

        // Instantiate the state-machine driver closure.
        let driver = self.alloc()?;
        self.closure(driver, info.driver_id)?;

        match info.kind {
            ResumableKind::Generator => {
                let iter = self.alloc()?;
                let next_k = self.module.intern_string("next");
                let ret_k = self.module.intern_string("return");
                let thr_k = self.module.intern_string("throw");
                self.pools.object()?;
                let tmpl = self.module.add_obj_template(vec![
                    (next_k, LiteralConst::Undefined),
                    (ret_k, LiteralConst::Undefined),
                    (thr_k, LiteralConst::Undefined),
                ]);
                self.emit_u16(Opcode::NewObjectWithBuffer, iter, tmpl);
                self.emit(Opcode::PutOwnBySlot, &[iter, 0, driver]);

                let ret_fn = self.alloc()?;
                let [a, b] = (self.fn_base + self.analysis.gen_helpers.unwrap().gen_return).to_le_bytes();
                self.emit(Opcode::NewClosure1, &[ret_fn, a, b, driver]);
                self.emit(Opcode::PutOwnBySlot, &[iter, 1, ret_fn]);

                let thr_fn = self.alloc()?;
                let [a, b] = (self.fn_base + self.analysis.gen_helpers.unwrap().gen_throw).to_le_bytes();
                self.emit(Opcode::NewClosure1, &[thr_fn, a, b, driver]);
                self.emit(Opcode::PutOwnBySlot, &[iter, 2, thr_fn]);

                // iter[Symbol.iterator] = iter_self
                let sym = self.alloc()?;
                self.get_global(sym, "Symbol")?;
                let sym_iter = self.alloc()?;
                self.get_id(sym_iter, sym, "iterator")?;
                let iter_self = self.alloc()?;
                let [a, b] = (self.fn_base + self.analysis.gen_helpers.unwrap().iter_self).to_le_bytes();
                self.emit(Opcode::NewClosure, &[iter_self, a, b, 0]);
                self.emit(Opcode::PutByVal, &[iter, sym_iter, iter_self]);

                // Set generator instance prototype from `callee.prototype` (fallback %GeneratorPrototype%)
                let tmp_gp = self.alloc()?;
                self.call_builtin(tmp_gp, 503, &[iter])?;

                self.emit(Opcode::Ret, &[iter]);
            }
            ResumableKind::Async => {
                let runner = self.alloc()?;
                let [a, b] = (self.fn_base + self.analysis.async_helpers.unwrap().run).to_le_bytes();
                self.emit(Opcode::NewClosure, &[runner, a, b, 0]);
                let promise = self.alloc()?;
                self.emit(Opcode::Call1, &[promise, runner, driver]);
                self.emit(Opcode::Ret, &[promise]);
            }
            ResumableKind::AsyncGenerator => {
                self.compile_async_gen_outer(driver)?;
            }
        }
        Ok(())
    }

    /// Compile the unified state-machine driver function `driver(input: r0, mode: r1)`.
    pub(crate) fn compile_resumable_driver(&mut self, outer_id: u16) -> Result<()> {
        let info = self.analysis.resumable[&outer_id];
        let outer_unit = self.analysis.functions[outer_id as usize];
        self.resumable = Some(ResumableCtx::new(outer_id, info.kind));

        if info.uses_this && !outer_unit.is_arrow() {
            self.this_upvalue = Some(self.synth_reg(SynthId::ResumableThis(outer_id))?);
        }

        let input = 0u8;
        let mode = 1u8;
        let prologue_end = self.ir.instructions.len();
        let body_mark = self.mark();

        let outer_try_start = self.ir.label();
        let outer_try_end = self.ir.label();
        let outer_catch = self.ir.label();

        // 1. Body inside outer catch-all handler
        self.ir.bind(outer_try_start);

        // Async deferred parameter defaults/destructuring
        if info.kind == ResumableKind::Async
            && info.defer_params
            && let Some(params) = outer_unit.params()
        {
            let mark = self.mark();
            for (index, param) in params.items.iter().enumerate() {
                let raw = self.alloc()?;
                self.load_synth(raw, SynthId::AsyncRawParam(outer_id, index as u16))?;
                if let Some(default) = &param.initializer {
                    self.default_value(raw, default)?;
                }
                self.bind_pattern(&param.pattern, raw)?;
                self.release(mark);
            }
            if let Some(rest) = &params.rest {
                let raw_rest = self.alloc()?;
                self.load_synth(raw_rest, SynthId::AsyncRawRest(outer_id))?;
                self.bind_pattern(&rest.rest.argument, raw_rest)?;
                self.release(mark);
            }
        }

        match outer_unit {
            Unit::Script(program) => {
                if self.analysis.is_module {
                    self.emit_module_dep_prologue()?;
                }
                self.statements(&program.body)?;
                if self.analysis.is_module && !self.analysis.is_cjs && self.analysis.freeze_cjs_exports {
                    self.emit_harden_module_exports()?;
                }
            }
            Unit::Function(f) => {
                self.statements(&f.body.as_ref().unwrap().statements)?;
            }
            Unit::Arrow(f) => match &f.body {
                ArrowFunctionBody::FunctionBody(body) => self.statements(&body.statements)?,
                expression => {
                    let value = self.expr(expression.to_expression())?;
                    self.emit_resumable_return(value)?;
                }
            },
            _ => unreachable!(),
        }

        // Normal fallthrough return undefined
        let undef = self.alloc()?;
        self.emit(Opcode::LoadUndef, &[undef]);
        self.emit_resumable_return(undef)?;
        self.release(body_mark);

        self.ir.bind(outer_try_end);

        // 2. Uncaught exception catch-all handler (pushed AFTER all inner try/catch/finally handlers!)
        let exc = self.alloc()?;
        self.ir.bind(outer_catch);
        self.ir.handler(outer_try_start, outer_try_end, outer_catch, exc);
        let neg1 = self.alloc()?;
        self.number(neg1, -1.0)?;
        self.store_synth(SynthId::ResumableState(outer_id), neg1)?;
        self.emit(Opcode::Throw, &[exc]);
        self.release(body_mark);

        // 3. State dispatch table (spliced right after GetUpval prologue so hot resumes
        //    execute zero unconditional jumps and state == 0 falls through into body).
        let dispatch_start = self.ir.instructions.len();
        let entry_0 = self.ir.label();
        let already_running = self.ir.label();

        let st = self.alloc()?;
        self.load_synth(st, SynthId::ResumableState(outer_id))?;
        let tag = self.alloc()?;

        // Check resume points first (hot path in loops like j5-gen!)
        let resume_points = self.resumable.as_ref().unwrap().resume_points.clone();
        for (state_num, label) in resume_points {
            self.number(tag, state_num as f64)?;
            self.ir.branch(Opcode::JStrictEq, &[st, tag], label);
        }

        // Check state == 0 (initial entry, not yet started)
        self.emit(Opcode::LoadZero, &[tag]);
        self.ir.branch(Opcode::JStrictEq, &[st, tag], entry_0);

        let is_gen_like = matches!(
            info.kind,
            ResumableKind::Generator | ResumableKind::AsyncGenerator
        );
        // Check state == -2 (already running, generator re-entrancy guard)
        if info.kind == ResumableKind::Generator {
            self.number(tag, -2.0)?;
            self.ir.branch(Opcode::JStrictEq, &[st, tag], already_running);
        }

        // Completed state (state == -1): never mutates state_cell.
        if is_gen_like {
            let not_throw = self.ir.label();
            let not_ret = self.ir.label();
            self.ir.branch(Opcode::JFalse, &[mode], not_ret);
            self.number(tag, 1.0)?;
            self.ir.branch(Opcode::JStrictNeq, &[mode, tag], not_throw);
            self.emit(Opcode::Throw, &[input]);

            self.ir.bind(not_throw);
            self.number(tag, 2.0)?;
            self.ir.branch(Opcode::JStrictNeq, &[mode, tag], not_ret);
            let res = self.alloc()?;
            if info.kind == ResumableKind::AsyncGenerator {
                self.emit_iter_result_const(res, input, LiteralConst::F64(3.0))?;
            } else {
                self.emit_iter_result(res, input, true)?;
            }
            self.emit(Opcode::Ret, &[res]);

            self.ir.bind(not_ret);
        }
        let u = self.alloc()?;
        self.emit(Opcode::LoadUndef, &[u]);
        let res = self.alloc()?;
        self.emit_iter_result(res, u, true)?;
        self.emit(Opcode::Ret, &[res]);
        self.release(body_mark);

        if info.kind == ResumableKind::Generator {
            self.ir.bind(already_running);
            self.throw_error("TypeError", "Generator is already running")?;
            self.release(body_mark);
        }

        self.ir.bind(entry_0);
        if is_gen_like {
            let not_throw = self.ir.label();
            let start_run = self.ir.label();
            let tag = self.alloc()?;
            self.ir.branch(Opcode::JFalse, &[mode], start_run);
            self.number(tag, 1.0)?;
            self.ir.branch(Opcode::JStrictNeq, &[mode, tag], not_throw);
            // throw() before first next() finishes generator and rethrows without entering try/catch
            self.number(tag, -1.0)?;
            self.store_synth(SynthId::ResumableState(outer_id), tag)?;
            self.emit(Opcode::Throw, &[input]);

            self.ir.bind(not_throw);
            self.number(tag, 2.0)?;
            self.ir.branch(Opcode::JStrictNeq, &[mode, tag], start_run);
            // return() before first next() finishes generator without entering finally
            if info.kind == ResumableKind::AsyncGenerator {
                self.number(tag, -1.0)?;
                self.store_synth(SynthId::ResumableState(outer_id), tag)?;
                let res = self.alloc()?;
                self.emit_iter_result_const(res, input, LiteralConst::F64(3.0))?;
                self.emit(Opcode::Ret, &[res]);
            } else {
                self.emit_resumable_return(input)?;
            }

            self.ir.bind(start_run);
            if info.kind == ResumableKind::Generator {
                self.number(tag, -2.0)?;
                self.store_synth(SynthId::ResumableState(outer_id), tag)?;
            }
            self.release(body_mark);
        }
        // Falls straight through into `outer_try_start`!

        let dispatch_len = self.ir.instructions.len() - dispatch_start;
        self.ir.instructions[prologue_end..].rotate_right(dispatch_len);
        self.ir.spans[prologue_end..].rotate_right(dispatch_len);

        self.resumable = None;
        Ok(())
    }

    /// Emit completion return `{ value: val_reg, done: true }` from a resumable driver.
    pub(crate) fn emit_resumable_return(&mut self, val_reg: u8) -> Result<()> {
        let outer_id = self.resumable.as_ref().unwrap().outer_id;
        let mark = self.mark();
        let neg1 = self.alloc()?;
        self.number(neg1, -1.0)?;
        self.store_synth(SynthId::ResumableState(outer_id), neg1)?;
        let res = self.alloc()?;
        self.emit_iter_result(res, val_reg, true)?;
        self.emit(Opcode::Ret, &[res]);
        self.release(mark);
        Ok(())
    }

    /// Emit a suspension point (`yield` or `await`), storing `state_num`, returning
    /// `{ value, done: false }`, and handling resumed `next`/`throw`/`return` modes.
    pub(crate) fn emit_suspend_kind(
        &mut self,
        arg: Option<&Expression<'a>>,
        dst: u8,
        span_start: u32,
        is_await: bool,
    ) -> Result<()> {
        let mark = self.mark();
        let val = self.alloc()?;
        if let Some(expr) = arg {
            self.expr_into(expr, val)?;
        } else {
            self.emit(Opcode::LoadUndef, &[val]);
        }
        let kind = self.resumable.as_ref().map(|r| r.kind);
        if kind == Some(ResumableKind::AsyncGenerator) && !is_await {
            // Per ES2024 AsyncGeneratorYield: await the yielded expression first, then yield it.
            let awaited = self.alloc()?;
            self.emit_suspend_reg_mode(val, awaited, span_start, true)?;
            self.emit_suspend_reg_mode(awaited, dst, span_start, false)?;
        } else {
            self.emit_suspend_reg_mode(val, dst, span_start, is_await)?;
        }
        self.release(mark);
        Ok(())
    }

    pub(crate) fn emit_suspend_reg(&mut self, val: u8, dst: u8, span_start: u32) -> Result<()> {
        self.emit_suspend_reg_mode(val, dst, span_start, true)
    }

    pub(crate) fn emit_suspend_reg_mode(
        &mut self,
        val: u8,
        dst: u8,
        span_start: u32,
        is_await: bool,
    ) -> Result<()> {
        let (outer_id, kind) = {
            let Some(r) = self.resumable.as_ref() else {
                return Err(CompileError::new("yield/await outside resumable function"));
            };
            (r.outer_id, r.kind)
        };
        let mark = self.mark();

        let prev_span = self.ir.set_span(Some(span_start));
        let resume_label = self.ir.label();
        let state_num = {
            let r = self.resumable.as_mut().unwrap();
            let num = (r.resume_points.len() as i32) + 1;
            r.resume_points.push((num, resume_label));
            num
        };

        let st = self.alloc()?;
        self.number(st, state_num as f64)?;
        self.store_synth(SynthId::ResumableState(outer_id), st)?;
        let res = self.alloc()?;
        let done_const = if kind == ResumableKind::AsyncGenerator && is_await {
            LiteralConst::F64(2.0)
        } else {
            LiteralConst::Bool(false)
        };
        self.emit_iter_result_const(res, val, done_const)?;
        self.emit(Opcode::Ret, &[res]);
        self.release(mark);

        // Resumption point (lexically inside any enclosing try/catch/finally!)
        self.ir.bind(resume_label);
        let input = 0u8;
        let mode = 1u8;
        let tag = self.alloc()?;
        let normal = self.ir.label();

        if kind == ResumableKind::Generator {
            self.number(tag, -2.0)?;
            self.store_synth(SynthId::ResumableState(outer_id), tag)?;
        }

        // Fast-skip mode === 1 (throw) and mode === 2 (return) on normal .next() / await
        // where mode is undefined or 0 (falsy; both 1 and 2 are truthy).
        self.ir.branch(Opcode::JFalse, &[mode], normal);

        let is_gen_like = matches!(kind, ResumableKind::Generator | ResumableKind::AsyncGenerator);
        let check_ret = if is_gen_like {
            self.ir.label()
        } else {
            normal
        };
        self.number(tag, 1.0)?;
        self.ir.branch(Opcode::JStrictNeq, &[mode, tag], check_ret);
        self.emit(Opcode::LoadZero, &[mode]);
        self.emit(Opcode::Throw, &[input]);

        if is_gen_like {
            self.ir.bind(check_ret);
            self.number(tag, 2.0)?;
            self.ir.branch(Opcode::JStrictNeq, &[mode, tag], normal);
            self.emit(Opcode::LoadZero, &[mode]);
            if kind == ResumableKind::AsyncGenerator && !is_await {
                let awaited = self.alloc()?;
                self.emit_suspend_reg_mode(input, awaited, span_start, true)?;
                self.abrupt(Abrupt::Return, Some(awaited))?;
            } else {
                self.abrupt(Abrupt::Return, Some(input))?;
            }
        }

        self.ir.bind(normal);
        self.mov(dst, input);
        self.ir.set_span(prev_span);
        self.release(mark);
        Ok(())
    }

    /// Lower an `AssignmentExpression` when either target or RHS contains a suspension point.
    pub(crate) fn resumable_assignment(
        &mut self,
        expression: &AssignmentExpression<'a>,
        dst: u8,
    ) -> Result<()> {
        let spill_mark = self.spill_mark();
        let mark = self.mark();
        if expression.operator.as_str() == "=" && expression.left.as_simple_assignment_target().is_none() {
            self.expr_into(&expression.right, dst)?;
            if target_suspends(&expression.left) {
                let val_slot = self.spill(dst)?;
                self.assign_pattern(&expression.left, dst)?;
                self.load_spill(dst, val_slot)?;
            } else {
                self.assign_pattern(&expression.left, dst)?;
            }
            self.release(mark);
            self.release_spill(spill_mark);
            return Ok(());
        }
        enum SpilledPlace {
            Binding(Option<oxc_semantic::SymbolId>, String),
            StaticProp(u32, u16),
            ComputedProp(u32, u32),
            PrivateField(u32, u16, u16),
            SuperStatic(u16),
            SuperComputed(u32),
        }
        let simple = expression
            .left
            .as_simple_assignment_target()
            .ok_or_else(|| CompileError::new("destructuring target used as a single reference"))?;
        let place = match simple {
            SimpleAssignmentTarget::AssignmentTargetIdentifier(id) => {
                SpilledPlace::Binding(self.analysis.symbol(id), id.name.to_string())
            }
            SimpleAssignmentTarget::StaticMemberExpression(m) => {
                if matches!(m.object, Expression::Super(_)) {
                    SpilledPlace::SuperStatic(self.atom(m.property.name.as_str())?)
                } else {
                    let obj = self.expr(&m.object)?;
                    let obj_slot = self.spill(obj)?;
                    SpilledPlace::StaticProp(obj_slot, self.atom(m.property.name.as_str())?)
                }
            }
            SimpleAssignmentTarget::ComputedMemberExpression(m) => {
                if matches!(m.object, Expression::Super(_)) {
                    let key = self.expr(&m.expression)?;
                    let key_slot = self.spill(key)?;
                    SpilledPlace::SuperComputed(key_slot)
                } else {
                    let obj = self.expr(&m.object)?;
                    let obj_slot = self.spill(obj)?;
                    let key = self.expr(&m.expression)?;
                    let key_slot = self.spill(key)?;
                    SpilledPlace::ComputedProp(obj_slot, key_slot)
                }
            }
            SimpleAssignmentTarget::PrivateFieldExpression(m) => {
                let obj = self.expr(&m.object)?;
                let obj_slot = self.spill(obj)?;
                let (class_id, priv_idx) = self.analysis.private_refs[&m.span.start];
                SpilledPlace::PrivateField(obj_slot, class_id, priv_idx)
            }
            _ => return Err(CompileError::new("unsupported assignment reference")),
        };
        let load_spilled = |this: &mut Self, out: u8, place: &SpilledPlace| -> Result<()> {
            let m = this.mark();
            match place {
                SpilledPlace::Binding(sym, name) => this.load_binding(out, *sym, name)?,
                SpilledPlace::StaticProp(obj_slot, atom) => {
                    let obj = this.alloc()?;
                    this.load_spill(obj, *obj_slot)?;
                    this.get_key(out, obj, &crate::lower::Key::Id(*atom))?;
                }
                SpilledPlace::ComputedProp(obj_slot, key_slot) => {
                    let obj = this.alloc()?;
                    let key = this.alloc()?;
                    this.load_spill(obj, *obj_slot)?;
                    this.load_spill(key, *key_slot)?;
                    this.emit(Opcode::GetByVal, &[out, obj, key]);
                }
                SpilledPlace::PrivateField(obj_slot, class_id, priv_idx) => {
                    let obj = this.alloc()?;
                    this.load_spill(obj, *obj_slot)?;
                    this.emit_private_get(out, obj, *class_id, *priv_idx)?;
                }
                SpilledPlace::SuperStatic(atom) => {
                    this.emit_super_get(out, &crate::lower::Key::Id(*atom))?;
                }
                SpilledPlace::SuperComputed(key_slot) => {
                    let key = this.alloc()?;
                    this.load_spill(key, *key_slot)?;
                    this.emit_super_get(out, &crate::lower::Key::Register(key))?;
                }
            }
            this.release(m);
            Ok(())
        };
        let store_spilled = |this: &mut Self, place: &SpilledPlace, val: u8| -> Result<()> {
            let m = this.mark();
            match place {
                SpilledPlace::Binding(sym, name) => this.store_binding(*sym, name, val)?,
                SpilledPlace::StaticProp(obj_slot, atom) => {
                    let obj = this.alloc()?;
                    this.load_spill(obj, *obj_slot)?;
                    this.put_key(obj, &crate::lower::Key::Id(*atom), val)?;
                }
                SpilledPlace::ComputedProp(obj_slot, key_slot) => {
                    let obj = this.alloc()?;
                    let key = this.alloc()?;
                    this.load_spill(obj, *obj_slot)?;
                    this.load_spill(key, *key_slot)?;
                    this.emit(Opcode::PutByVal, &[obj, key, val]);
                }
                SpilledPlace::PrivateField(obj_slot, class_id, priv_idx) => {
                    let obj = this.alloc()?;
                    this.load_spill(obj, *obj_slot)?;
                    this.emit_private_set(obj, *class_id, *priv_idx, val)?;
                }
                SpilledPlace::SuperStatic(atom) => {
                    this.emit_super_set(&crate::lower::Key::Id(*atom), val)?;
                }
                SpilledPlace::SuperComputed(key_slot) => {
                    let key = this.alloc()?;
                    this.load_spill(key, *key_slot)?;
                    this.emit_super_set(&crate::lower::Key::Register(key), val)?;
                }
            }
            this.release(m);
            Ok(())
        };

        self.release(mark);
        if expression.operator.as_str() == "=" {
            self.expr_into(&expression.right, dst)?;
            store_spilled(self, &place, dst)?;
        } else if let Some(operator) = expression.operator.to_logical_operator() {
            let old = self.alloc()?;
            load_spilled(self, old, &place)?;
            let end = self.ir.label();
            self.mov(dst, old);
            match operator.as_str() {
                "&&" => self.ir.branch(Opcode::JFalse, &[old], end),
                "||" => self.ir.branch(Opcode::JTrue, &[old], end),
                "??" => {
                    let rhs = self.ir.label();
                    self.branch_nullish(old, rhs)?;
                    self.ir.jump(end);
                    self.ir.bind(rhs);
                }
                _ => unreachable!(),
            }
            self.expr_into(&expression.right, dst)?;
            store_spilled(self, &place, dst)?;
            self.ir.bind(end);
        } else {
            let old = self.alloc()?;
            load_spilled(self, old, &place)?;
            let old_slot = self.spill(old)?;
            let right = self.expr(&expression.right)?;
            let old2 = self.alloc()?;
            self.load_spill(old2, old_slot)?;
            let operator = expression.operator.to_binary_operator().unwrap();
            self.binary_regs(operator.as_str(), dst, old2, right, false)?;
            store_spilled(self, &place, dst)?;
        }
        self.release(mark);
        self.release_spill(spill_mark);
        Ok(())
    }

    /// Lower a `CallExpression` or `NewExpression` when `callee` or any argument suspends.
    pub(crate) fn resumable_call(
        &mut self,
        callee: &Expression<'a>,
        arguments: &[Argument<'a>],
        dst: u8,
        construct: bool,
        optional: bool,
    ) -> Result<()> {
        let spill_mark = self.spill_mark();
        let mark = self.mark();
        let has_spread = arguments.iter().any(|a| a.as_expression().is_none());

        let callee_slot;
        let recv_slot;
        if !construct {
            match callee.without_parentheses() {
                Expression::StaticMemberExpression(m) => {
                    if matches!(m.object, Expression::Super(_)) {
                        let recv = self.alloc()?;
                        self.load_this(recv)?;
                        recv_slot = self.spill(recv)?;
                        let fn_reg = self.alloc()?;
                        let key = crate::lower::Key::Id(self.atom(m.property.name.as_str())?);
                        self.emit_super_get(fn_reg, &key)?;
                        callee_slot = self.spill(fn_reg)?;
                    } else {
                        let obj = self.expr(&m.object)?;
                        recv_slot = self.spill(obj)?;
                        let fn_reg = self.alloc()?;
                        self.get_id(fn_reg, obj, m.property.name.as_str())?;
                        callee_slot = self.spill(fn_reg)?;
                    }
                }
                Expression::ComputedMemberExpression(m) => {
                    if matches!(m.object, Expression::Super(_)) {
                        let key = self.expr(&m.expression)?;
                        let recv = self.alloc()?;
                        self.load_this(recv)?;
                        recv_slot = self.spill(recv)?;
                        let fn_reg = self.alloc()?;
                        self.emit_super_get(fn_reg, &crate::lower::Key::Register(key))?;
                        callee_slot = self.spill(fn_reg)?;
                    } else {
                        let obj = self.expr(&m.object)?;
                        recv_slot = self.spill(obj)?;
                        let key = self.expr(&m.expression)?;
                        let obj2 = self.alloc()?;
                        self.load_spill(obj2, recv_slot)?;
                        let fn_reg = self.alloc()?;
                        self.emit(Opcode::GetByVal, &[fn_reg, obj2, key]);
                        callee_slot = self.spill(fn_reg)?;
                    }
                }
                Expression::PrivateFieldExpression(m) => {
                    let obj = self.expr(&m.object)?;
                    recv_slot = self.spill(obj)?;
                    let fn_reg = self.alloc()?;
                    let (class_id, priv_idx) = self.analysis.private_refs[&m.span.start];
                    self.emit_private_get(fn_reg, obj, class_id, priv_idx)?;
                    callee_slot = self.spill(fn_reg)?;
                }
                Expression::ChainExpression(ch) => {
                    let (fn_reg, recv_reg) = self.chain_with_receiver(&ch.expression)?;
                    callee_slot = self.spill(fn_reg)?;
                    recv_slot = self.spill(recv_reg)?;
                }
                _ => {
                    let fn_reg = self.expr(callee)?;
                    callee_slot = self.spill(fn_reg)?;
                    let u = self.alloc()?;
                    self.emit(Opcode::LoadUndef, &[u]);
                    recv_slot = self.spill(u)?;
                }
            }
        } else {
            let fn_reg = self.expr(callee)?;
            callee_slot = self.spill(fn_reg)?;
            let u = self.alloc()?;
            self.emit(Opcode::LoadUndef, &[u]);
            recv_slot = self.spill(u)?;
        }
        self.release(mark);

        let skip = self.ir.label();
        let end = self.ir.label();
        if optional {
            let fn_reg = self.alloc()?;
            self.load_spill(fn_reg, callee_slot)?;
            self.branch_nullish(fn_reg, skip)?;
            self.release(mark);
        }

        self.resumable_finish_call(callee_slot, recv_slot, arguments, dst, construct, has_spread)?;

        if optional {
            self.ir.jump(end);
            self.ir.bind(skip);
            self.emit(Opcode::LoadUndef, &[dst]);
            self.ir.bind(end);
        }
        self.release(mark);
        self.release_spill(spill_mark);
        Ok(())
    }

    pub(crate) fn resumable_finish_call(
        &mut self,
        callee_slot: u32,
        recv_slot: u32,
        arguments: &[Argument<'a>],
        dst: u8,
        construct: bool,
        has_spread: bool,
    ) -> Result<()> {
        let spill_mark = self.spill_mark();
        let mark = self.mark();
        if has_spread {
            let arr = self.alloc()?;
            self.emit_u16(Opcode::NewArray, arr, 0);
            let arr_slot = self.spill(arr)?;
            self.release(mark);
            for arg in arguments {
                match arg {
                    Argument::SpreadElement(s) => {
                        let v = self.expr(&s.argument)?;
                        let a = self.alloc()?;
                        self.load_spill(a, arr_slot)?;
                        self.append_iterable(a, v)?;
                    }
                    other => {
                        let v = self.expr(other.to_expression())?;
                        let a = self.alloc()?;
                        self.load_spill(a, arr_slot)?;
                        self.emit(Opcode::ArrayPush, &[a, v]);
                    }
                }
                self.release(mark);
            }
            let fn_reg = self.alloc()?;
            self.load_spill(fn_reg, callee_slot)?;
            let recv_reg = self.alloc()?;
            self.load_spill(recv_reg, recv_slot)?;
            let arr_reg = self.alloc()?;
            self.load_spill(arr_reg, arr_slot)?;
            let method = self.alloc()?;
            if construct {
                let reflect = self.alloc()?;
                self.get_global(reflect, "Reflect")?;
                self.get_id(method, reflect, "construct")?;
                self.call_registers(dst, method, Some(reflect), &[fn_reg, arr_reg])?;
            } else {
                self.get_id(method, fn_reg, "apply")?;
                self.call_registers(dst, method, Some(fn_reg), &[recv_reg, arr_reg])?;
            }
        } else {
            let mut arg_slots = Vec::with_capacity(arguments.len());
            for arg in arguments {
                let v = self.expr(arg.to_expression())?;
                arg_slots.push(self.spill(v)?);
                self.release(mark);
            }
            let base = self.alloc_n(arguments.len() + 2)?;
            self.load_spill(base, callee_slot)?;
            self.load_spill(base + 1, recv_slot)?;
            for (i, slot) in arg_slots.into_iter().enumerate() {
                self.load_spill(base + 2 + i as u8, slot)?;
            }
            self.emit(
                if construct {
                    Opcode::Construct
                } else {
                    Opcode::Call
                },
                &[dst, base, arguments.len() as u8],
            );
        }
        self.release(mark);
        self.release_spill(spill_mark);
        Ok(())
    }

    /// Lower an `ArrayExpression` containing suspension points, preserving evaluation and spread order.
    pub(crate) fn resumable_array(&mut self, array: &ArrayExpression<'a>, dst: u8) -> Result<()> {
        let spill_mark = self.spill_mark();
        let mark = self.mark();
        let holes = array
            .elements
            .iter()
            .any(|e| matches!(e, ArrayExpressionElement::Elision(_)));
        let spread = array
            .elements
            .iter()
            .any(|e| matches!(e, ArrayExpressionElement::SpreadElement(_)));
        let arr = self.alloc()?;
        self.emit_u16(Opcode::NewArray, arr, array.elements.len().min(65535) as u16);
        let arr_slot = self.spill(arr)?;
        self.release(mark);
        for (index, element) in array.elements.iter().enumerate() {
            match element {
                ArrayExpressionElement::Elision(_) => {
                    if spread {
                        let a = self.alloc()?;
                        self.load_spill(a, arr_slot)?;
                        let len = self.alloc()?;
                        self.emit(Opcode::GetLength, &[len, a]);
                        self.emit(Opcode::AddI8N, &[len, len, 1]);
                        self.put_id(a, "length", len)?;
                    }
                }
                ArrayExpressionElement::SpreadElement(s) => {
                    let v = self.expr(&s.argument)?;
                    let a = self.alloc()?;
                    self.load_spill(a, arr_slot)?;
                    self.append_iterable(a, v)?;
                }
                e => {
                    let v = self.expr(e.to_expression())?;
                    let a = self.alloc()?;
                    self.load_spill(a, arr_slot)?;
                    if holes && !spread {
                        let key = self.alloc()?;
                        self.number(key, index as f64)?;
                        self.emit(Opcode::PutByVal, &[a, key, v]);
                    } else {
                        self.emit(Opcode::ArrayPush, &[a, v]);
                    }
                }
            }
            self.release(mark);
        }
        self.load_spill(dst, arr_slot)?;
        if holes && !spread {
            let len = self.alloc()?;
            self.number(len, array.elements.len() as f64)?;
            self.put_id(dst, "length", len)?;
            self.release(mark);
        }
        self.release_spill(spill_mark);
        Ok(())
    }

    /// Lower an `ObjectExpression` containing suspension points, preserving evaluation & spread order.
    pub(crate) fn resumable_object(&mut self, object: &ObjectExpression<'a>, dst: u8) -> Result<()> {
        let spill_mark = self.spill_mark();
        let mark = self.mark();
        let obj = self.alloc()?;
        self.emit(Opcode::NewObject, &[obj, object.properties.len().min(255) as u8]);
        let obj_slot = self.spill(obj)?;
        self.release(mark);
        for property in &object.properties {
            match property {
                ObjectPropertyKind::ObjectProperty(p) => {
                    let static_k = crate::aggregate::static_key(&p.key);
                    let key_slot = if static_k.is_none() {
                        let raw_k = self.expr(p.key.as_expression().unwrap())?;
                        // ToPropertyKey before evaluating value if value suspends
                        let k = if expr_suspends(&p.value) {
                            let tmp_obj = self.alloc()?;
                            self.emit(Opcode::NewObject, &[tmp_obj, 1]);
                            let zero = self.alloc()?;
                            self.emit(Opcode::LoadZero, &[zero]);
                            self.emit(Opcode::PutByVal, &[tmp_obj, raw_k, zero]);
                            let reflect = self.alloc()?;
                            self.get_global(reflect, "Reflect")?;
                            let own_keys = self.alloc()?;
                            self.get_id(own_keys, reflect, "ownKeys")?;
                            let keys = self.alloc()?;
                            self.call_registers(keys, own_keys, Some(reflect), &[tmp_obj])?;
                            self.emit(Opcode::GetByVal, &[raw_k, keys, zero]);
                            raw_k
                        } else {
                            raw_k
                        };
                        Some(self.spill(k)?)
                    } else {
                        None
                    };
                    let val = self.expr(&p.value)?;
                    let o = self.alloc()?;
                    self.load_spill(o, obj_slot)?;
                    if p.kind != PropertyKind::Init {
                        let key = if let Some(name) = static_k {
                            crate::lower::Key::Id(self.atom(&name)?)
                        } else {
                            let k = self.alloc()?;
                            self.load_spill(k, key_slot.unwrap())?;
                            crate::lower::Key::Register(k)
                        };
                        self.define_accessor(o, key, val, p.kind == PropertyKind::Get)?;
                    } else if static_k.as_deref() == Some("__proto__") && !p.shorthand {
                        let ob = self.alloc()?;
                        self.get_global(ob, "Object")?;
                        let set_proto = self.alloc()?;
                        self.get_id(set_proto, ob, "setPrototypeOf")?;
                        let ign = self.alloc()?;
                        self.call_registers(ign, set_proto, Some(ob), &[o, val])?;
                    } else if let Some(name) = static_k {
                        self.put_id(o, &name, val)?;
                    } else {
                        let k = self.alloc()?;
                        self.load_spill(k, key_slot.unwrap())?;
                        self.emit(Opcode::PutByVal, &[o, k, val]);
                    }
                }
                ObjectPropertyKind::SpreadProperty(p) => {
                    let val = self.expr(&p.argument)?;
                    let o = self.alloc()?;
                    self.load_spill(o, obj_slot)?;
                    let ob = self.alloc()?;
                    self.get_global(ob, "Object")?;
                    let assign = self.alloc()?;
                    self.get_id(assign, ob, "assign")?;
                    let ign = self.alloc()?;
                    self.call_registers(ign, assign, Some(ob), &[o, val])?;
                }
            }
            self.release(mark);
        }
        self.load_spill(dst, obj_slot)?;
        self.release_spill(spill_mark);
        Ok(())
    }

    /// Lower a `TemplateLiteral` containing suspension points, stringifying each chunk before the next suspension.
    pub(crate) fn resumable_template(
        &mut self,
        t: &TemplateLiteral<'a>,
        dst: u8,
    ) -> Result<()> {
        let spill_mark = self.spill_mark();
        let mark = self.mark();
        let acc = self.alloc()?;
        if let Some(c) = t.quasis[0].value.cooked {
            self.string_wtf8(acc, c.as_bytes());
        } else {
            self.string(acc, t.quasis[0].value.raw.as_str());
        }
        let acc_slot = self.spill(acc)?;
        self.release(mark);
        for (index, expression) in t.expressions.iter().enumerate() {
            let value = self.expr(expression)?;
            let a = self.alloc()?;
            self.load_spill(a, acc_slot)?;
            self.emit(Opcode::Add, &[a, a, value]);
            let q = &t.quasis[index + 1].value;
            let bytes = q.cooked.map(|s| s.as_bytes()).unwrap_or(q.raw.as_bytes());
            if !bytes.is_empty() {
                let text_reg = self.alloc()?;
                self.string_wtf8(text_reg, bytes);
                self.emit(Opcode::Add, &[a, a, text_reg]);
            }
            self.store_spill(acc_slot, a)?;
            self.release(mark);
        }
        self.load_spill(dst, acc_slot)?;
        self.release_spill(spill_mark);
        Ok(())
    }

    /// Compile the 3 tiny shared generator helpers (`IterSelf`, `GenReturn`, `GenThrow`).
    pub(crate) fn compile_gen_helper(&mut self, unit: Unit<'a>) -> Result<()> {
        match unit {
            Unit::IterSelf => {
                let t = self.alloc()?;
                self.emit(Opcode::LoadThis, &[t]);
                self.emit(Opcode::Ret, &[t]);
            }
            Unit::GenReturn | Unit::GenThrow => {
                let mode_val = if matches!(unit, Unit::GenThrow) { 1.0 } else { 2.0 };
                let driver = self.alloc()?;
                self.emit(Opcode::GetUpval, &[driver, 0]);
                let mode = self.alloc()?;
                self.number(mode, mode_val)?;
                let res = self.alloc()?;
                self.emit(Opcode::Call2, &[res, driver, 0, mode]);
                self.emit(Opcode::Ret, &[res]);
            }
            _ => unreachable!(),
        }
        Ok(())
    }

    /// Compile the shared `async` Promise driver helpers using non-reentrant leaf builtins (`LLP 0020.004`).
    ///
    /// @ref LLP 0020.004#2-settled-design-post-5-seat-panel — non-reentrant leaf-builtin async trampoline
    pub(crate) fn compile_async_helper(&mut self, unit: Unit<'a>) -> Result<()> {
        const BUILTIN_ASYNC_ALLOC_PROMISE: u16 = 571;
        const BUILTIN_ASYNC_RESOLVE_TRY_FAST: u16 = 572;
        const BUILTIN_ASYNC_REJECT: u16 = 573;
        const BUILTIN_ASYNC_AWAIT_TRY_FAST: u16 = 574;
        let helpers = self.analysis.async_helpers.unwrap();
        match unit {
            Unit::AsyncRun => {
                // fn(driver: r0) -> Promise (synchronous completion allocates 0 helper closures!)
                let promise = self.alloc()?;
                self.call_builtin(promise, BUILTIN_ASYNC_ALLOC_PROMISE, &[])?;
                let try_start = self.ir.label();
                let try_end = self.ir.label();
                let caught = self.ir.label();
                let suspended = self.ir.label();
                let ret_p = self.ir.label();
                let exc = self.alloc()?;
                let ign = self.alloc()?;

                self.ir.bind(try_start);
                let undef = self.alloc()?;
                self.emit(Opcode::LoadUndef, &[undef]);
                let zero = self.alloc()?;
                self.emit(Opcode::LoadZero, &[zero]);
                let result = self.alloc()?;
                self.emit(Opcode::Call2, &[result, 0, undef, zero]);
                let done = self.alloc()?;
                self.get_id(done, result, "done")?;
                let val = self.alloc()?;
                self.get_id(val, result, "value")?;
                self.ir.branch(Opcode::JFalse, &[done], suspended);
                self.call_builtin(ign, BUILTIN_ASYNC_RESOLVE_TRY_FAST, &[promise, val])?;
                self.emit(Opcode::Ret, &[promise]);

                self.ir.bind(suspended);
                let step_cell = self.alloc()?;
                self.emit(Opcode::NewCell, &[step_cell, undef]);
                let fulfilled = self.alloc()?;
                let [a, b] = (self.fn_base + helpers.fulfilled).to_le_bytes();
                self.emit(Opcode::NewClosure1, &[fulfilled, a, b, step_cell]);
                let rejected = self.alloc()?;
                let [a, b] = (self.fn_base + helpers.rejected).to_le_bytes();
                self.emit(Opcode::NewClosure1, &[rejected, a, b, step_cell]);
                let step = self.alloc()?;
                let [a, b] = (self.fn_base + helpers.step).to_le_bytes();
                self.emit(Opcode::NewClosure, &[step, a, b, 4]);
                self.emit(Opcode::SetClosureUpval, &[step, 0, 0]); // driver
                self.emit(Opcode::SetClosureUpval, &[step, 1, promise]);
                self.emit(Opcode::SetClosureUpval, &[step, 2, fulfilled]);
                self.emit(Opcode::SetClosureUpval, &[step, 3, rejected]);
                self.emit(Opcode::StoreCell, &[step_cell, step]);

                let ok = self.alloc()?;
                self.call_builtin(ok, BUILTIN_ASYNC_AWAIT_TRY_FAST, &[val, fulfilled, rejected])?;
                self.ir.branch(Opcode::JTrue, &[ok], ret_p);
                let p_ctor = self.alloc()?;
                self.get_global(p_ctor, "Promise")?;
                let p_resolve = self.alloc()?;
                self.get_id(p_resolve, p_ctor, "resolve")?;
                let wrapped = self.alloc()?;
                self.call_registers(wrapped, p_resolve, Some(p_ctor), &[val])?;
                let then_fn = self.alloc()?;
                self.get_id(then_fn, wrapped, "then")?;
                self.call_registers(ign, then_fn, Some(wrapped), &[fulfilled, rejected])?;
                self.ir.bind(ret_p);
                self.emit(Opcode::Ret, &[promise]);
                self.ir.bind(try_end);

                self.ir.bind(caught);
                self.ir.handler(try_start, try_end, caught, exc);
                self.call_builtin(ign, BUILTIN_ASYNC_REJECT, &[promise, exc])?;
                self.emit(Opcode::Ret, &[promise]);
            }
            Unit::AsyncExecutor => {
                self.emit(Opcode::RetUndef, &[]);
            }
            Unit::AsyncStep => {
                // fn(mode: r0, val: r1), upvals: 0=driver, 1=promise, 2=fulfilled, 3=rejected
                let driver = self.alloc()?;
                let promise = self.alloc()?;
                let fulfilled = self.alloc()?;
                let rejected = self.alloc()?;
                self.emit(Opcode::GetUpval, &[driver, 0]);
                self.emit(Opcode::GetUpval, &[promise, 1]);
                self.emit(Opcode::GetUpval, &[fulfilled, 2]);
                self.emit(Opcode::GetUpval, &[rejected, 3]);

                let try_start = self.ir.label();
                let try_end = self.ir.label();
                let caught = self.ir.label();
                let not_done = self.ir.label();
                let done_ret = self.ir.label();
                let exc = self.alloc()?;
                let ign = self.alloc()?;

                self.ir.bind(try_start);
                let result = self.alloc()?;
                self.emit(Opcode::Call2, &[result, driver, 1, 0]); // driver(val, mode)
                let done = self.alloc()?;
                self.get_id(done, result, "done")?;
                let val = self.alloc()?;
                self.get_id(val, result, "value")?;
                self.ir.branch(Opcode::JFalse, &[done], not_done);
                self.call_builtin(ign, BUILTIN_ASYNC_RESOLVE_TRY_FAST, &[promise, val])?;
                self.emit(Opcode::RetUndef, &[]);

                self.ir.bind(not_done);
                let ok = self.alloc()?;
                self.call_builtin(ok, BUILTIN_ASYNC_AWAIT_TRY_FAST, &[val, fulfilled, rejected])?;
                self.ir.branch(Opcode::JTrue, &[ok], done_ret);
                let p_ctor = self.alloc()?;
                self.get_global(p_ctor, "Promise")?;
                let p_resolve = self.alloc()?;
                self.get_id(p_resolve, p_ctor, "resolve")?;
                let wrapped = self.alloc()?;
                self.call_registers(wrapped, p_resolve, Some(p_ctor), &[val])?;
                let then_fn = self.alloc()?;
                self.get_id(then_fn, wrapped, "then")?;
                self.call_registers(ign, then_fn, Some(wrapped), &[fulfilled, rejected])?;
                self.ir.bind(done_ret);
                self.emit(Opcode::RetUndef, &[]);
                self.ir.bind(try_end);

                self.ir.bind(caught);
                self.ir.handler(try_start, try_end, caught, exc);
                self.call_builtin(ign, BUILTIN_ASYNC_REJECT, &[promise, exc])?;
                self.emit(Opcode::RetUndef, &[]);
            }
            Unit::AsyncFulfilled => {
                // fn(v: r0), upval[0] = step_cell
                let cell = self.alloc()?;
                self.emit(Opcode::GetUpval, &[cell, 0]);
                let step = self.alloc()?;
                self.emit(Opcode::LoadCell, &[step, cell]);
                let zero = self.alloc()?;
                self.emit(Opcode::LoadZero, &[zero]);
                let ign = self.alloc()?;
                self.emit(Opcode::Call2, &[ign, step, zero, 0]);
                self.emit(Opcode::RetUndef, &[]);
            }
            Unit::AsyncRejected => {
                // fn(e: r0), upval[0] = step_cell
                let cell = self.alloc()?;
                self.emit(Opcode::GetUpval, &[cell, 0]);
                let step = self.alloc()?;
                self.emit(Opcode::LoadCell, &[step, cell]);
                let one = self.alloc()?;
                self.number(one, 1.0)?;
                let ign = self.alloc()?;
                self.emit(Opcode::Call2, &[ign, step, one, 0]);
                self.emit(Opcode::RetUndef, &[]);
            }
            _ => unreachable!(),
        }
        Ok(())
    }
}
