//! Guarded compiler-level inlining of `Array.prototype.{map,filter,some,every,forEach}`
//! for inline arrow and anonymous function-expression callbacks (`LLP 0007.021` §2.2).
//!
//! Guards on `IsFastArray(arr, true)` (which verifies `CELL_ARRAY`, `proto === Array.prototype`,
//! zero own properties, packed `PackedDouble`/`PackedValues` storage with zero holes, and
//! unmodified `Array.prototype.{map,filter,some,every,forEach,constructor}` + `Array[Symbol.species]`).
//! On any guard miss (holes, proxies, non-arrays, overridden prototypes), falls back to the
//! standard method call so ES2024 semantics are preserved identically.

use crate::Result;
use crate::lower::Lower;
use ibex_bc::Opcode;
use oxc_ast::ast::{
    Argument, BindingPattern, Expression, FunctionBody, PropertyKey, Statement, UnaryOperator,
};
use oxc_semantic::SymbolId;

const BUILTIN_IS_FAST_ARRAY: u16 = 408;

#[derive(Copy, Clone, Eq, PartialEq)]
enum HofKind {
    Map,
    Filter,
    Some,
    Every,
    ForEach,
    Reduce,
}

impl HofKind {
    fn from_name(name: &str) -> Option<Self> {
        match name {
            "map" => Some(Self::Map),
            "filter" => Some(Self::Filter),
            "some" => Some(Self::Some),
            "every" => Some(Self::Every),
            "forEach" => Some(Self::ForEach),
            "reduce" => Some(Self::Reduce),
            _ => None,
        }
    }
}

fn extract_block_expr<'b, 'a>(
    body: &'b FunctionBody<'a>,
    kind: HofKind,
) -> Option<&'b Expression<'a>> {
    if !body.directives.is_empty() {
        return None;
    }
    match body.statements.as_slice() {
        [Statement::ReturnStatement(r)] if kind != HofKind::ForEach => r.argument.as_ref(),
        [Statement::ExpressionStatement(es)] if kind == HofKind::ForEach => Some(&es.expression),
        _ => None,
    }
}

/// Conservative AST safety check: rejects nested functions/classes, `this`/`super`/`arguments`,
/// `yield`/`await`, `delete`, and direct `eval`.
fn expr_ok(expr: &Expression<'_>) -> bool {
    match expr.without_parentheses() {
        Expression::NumericLiteral(_)
        | Expression::StringLiteral(_)
        | Expression::BooleanLiteral(_)
        | Expression::NullLiteral(_)
        | Expression::BigIntLiteral(_)
        | Expression::RegExpLiteral(_) => true,
        Expression::Identifier(id) => id.name != "arguments",
        Expression::UnaryExpression(u) => {
            !matches!(u.operator, UnaryOperator::Delete) && expr_ok(&u.argument)
        }
        Expression::BinaryExpression(b) => expr_ok(&b.left) && expr_ok(&b.right),
        Expression::LogicalExpression(l) => expr_ok(&l.left) && expr_ok(&l.right),
        Expression::ConditionalExpression(c) => {
            expr_ok(&c.test) && expr_ok(&c.consequent) && expr_ok(&c.alternate)
        }
        Expression::StaticMemberExpression(m) => expr_ok(&m.object),
        Expression::ComputedMemberExpression(m) => expr_ok(&m.object) && expr_ok(&m.expression),
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::CallExpression(call) => {
                !matches!(&call.callee, Expression::Identifier(id) if id.name == "eval")
                    && expr_ok(&call.callee)
                    && call.arguments.iter().all(|a| match a {
                        Argument::SpreadElement(s) => expr_ok(&s.argument),
                        _ => expr_ok(a.to_expression()),
                    })
            }
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => expr_ok(&m.object),
            oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => {
                expr_ok(&m.object) && expr_ok(&m.expression)
            }
            _ => false,
        },
        Expression::CallExpression(call) => {
            !matches!(&call.callee, Expression::Identifier(id) if id.name == "eval")
                && expr_ok(&call.callee)
                && call.arguments.iter().all(|a| match a {
                    Argument::SpreadElement(s) => expr_ok(&s.argument),
                    _ => expr_ok(a.to_expression()),
                })
        }
        Expression::NewExpression(ne) => {
            expr_ok(&ne.callee)
                && ne.arguments.iter().all(|a| match a {
                    Argument::SpreadElement(s) => expr_ok(&s.argument),
                    _ => expr_ok(a.to_expression()),
                })
        }
        Expression::ArrayExpression(arr) => arr.elements.iter().all(|el| match el {
            oxc_ast::ast::ArrayExpressionElement::SpreadElement(s) => expr_ok(&s.argument),
            oxc_ast::ast::ArrayExpressionElement::Elision(_) => true,
            _ => expr_ok(el.to_expression()),
        }),
        Expression::ObjectExpression(obj) => obj.properties.iter().all(|p| match p {
            oxc_ast::ast::ObjectPropertyKind::ObjectProperty(op) => {
                !op.method
                    && matches!(op.kind, oxc_ast::ast::PropertyKind::Init)
                    && match &op.key {
                        PropertyKey::StaticIdentifier(_)
                        | PropertyKey::NumericLiteral(_)
                        | PropertyKey::StringLiteral(_) => true,
                        _ if op.computed => op.key.as_expression().is_some_and(expr_ok),
                        _ => false,
                    }
                    && expr_ok(&op.value)
            }
            oxc_ast::ast::ObjectPropertyKind::SpreadProperty(sp) => expr_ok(&sp.argument),
        }),
        Expression::TemplateLiteral(t) => t.expressions.iter().all(expr_ok),
        Expression::SequenceExpression(s) => s.expressions.iter().all(expr_ok),
        Expression::AssignmentExpression(a) => match &a.left {
            oxc_ast::ast::AssignmentTarget::AssignmentTargetIdentifier(id) => {
                id.name != "arguments" && expr_ok(&a.right)
            }
            oxc_ast::ast::AssignmentTarget::StaticMemberExpression(m) => {
                expr_ok(&m.object) && expr_ok(&a.right)
            }
            oxc_ast::ast::AssignmentTarget::ComputedMemberExpression(m) => {
                expr_ok(&m.object) && expr_ok(&m.expression) && expr_ok(&a.right)
            }
            _ => false,
        },
        Expression::UpdateExpression(u) => match &u.argument {
            oxc_ast::ast::SimpleAssignmentTarget::AssignmentTargetIdentifier(id) => {
                id.name != "arguments"
            }
            oxc_ast::ast::SimpleAssignmentTarget::StaticMemberExpression(m) => expr_ok(&m.object),
            oxc_ast::ast::SimpleAssignmentTarget::ComputedMemberExpression(m) => {
                expr_ok(&m.object) && expr_ok(&m.expression)
            }
            _ => false,
        },
        _ => false,
    }
}

impl<'m, 's, 'a> Lower<'m, 's, 'a> {
    /// Attempt guarded compiler inlining of `arr.{map,filter,some,every,forEach,reduce}(inlineCb[, init])`.
    ///
    /// @ref LLP 0007.021#22-guarded-array-hof-compiler-inlining-ibex-compilesrcarray_hof_inliners-exprrs-fast_pathsrs — guarded Array HOF loop lowering
    /// @ref LLP 0007.022#23-c-objectrest407-shape-transition-cache--guarded-arrayprototypereduce-inlining-abirs-dispatch_abih-vmrs-realm_templaters-iter_opsrs-dispatch_callincc-dispatch_fast_w18c-array_hof_inliners — guarded Array.prototype.reduce(cb, init) inlining
    pub(crate) fn try_inline_array_hof(
        &mut self,
        member: &oxc_ast::ast::StaticMemberExpression<'a>,
        arguments: &[Argument<'a>],
        dst: u8,
    ) -> Result<bool> {
        if self.boundary.is_some() || self.active_enum.is_some() || self.next_reg > 216 {
            return Ok(false);
        }
        let Some(kind) = HofKind::from_name(member.property.name.as_str()) else {
            return Ok(false);
        };
        let is_reduce = kind == HofKind::Reduce;
        if is_reduce {
            if arguments.len() != 2 {
                return Ok(false);
            }
            let init_expr = arguments[1].to_expression();
            let init_pure = self.is_pure_call_prop_arg(init_expr)
                || matches!(
                    init_expr.without_parentheses(),
                    Expression::ObjectExpression(o) if o.properties.is_empty()
                )
                || matches!(
                    init_expr.without_parentheses(),
                    Expression::ArrayExpression(a) if a.elements.is_empty()
                );
            if !init_pure {
                return Ok(false);
            }
        } else if arguments.len() != 1 {
            return Ok(false);
        }
        let max_params = if is_reduce { 3 } else { 2 };
        let cb_expr = arguments[0].to_expression();
        let (params, body_expr) = match cb_expr.without_parentheses() {
            Expression::ArrowFunctionExpression(arrow) => {
                if arrow.r#async
                    || arrow.params.rest.is_some()
                    || arrow.params.items.len() > max_params
                {
                    return Ok(false);
                }
                let expr = match &arrow.body {
                    oxc_ast::ast::ArrowFunctionBody::FunctionBody(body) => {
                        extract_block_expr(body, kind)
                    }
                    other => Some(other.to_expression()),
                };
                let Some(expr) = expr else {
                    return Ok(false);
                };
                (&arrow.params, expr)
            }
            Expression::FunctionExpression(f) => {
                if f.r#async
                    || f.generator
                    || f.id.is_some()
                    || f.params.rest.is_some()
                    || f.params.items.len() > max_params
                {
                    return Ok(false);
                }
                let Some(body) = f.body.as_deref() else {
                    return Ok(false);
                };
                let Some(expr) = extract_block_expr(body, kind) else {
                    return Ok(false);
                };
                (&f.params, expr)
            }
            _ => return Ok(false),
        };
        let mut param_syms: [Option<SymbolId>; 3] = [None, None, None];
        for (i, item) in params.items.iter().enumerate() {
            if item.initializer.is_some() {
                return Ok(false);
            }
            let BindingPattern::BindingIdentifier(ident) = &item.pattern else {
                return Ok(false);
            };
            let Some(sym) = ident.symbol_id.get() else {
                return Ok(false);
            };
            if self.analysis.captured.contains(&sym)
                || self.analysis.writes.get(&sym).is_some_and(|w| !w.is_empty())
            {
                return Ok(false);
            }
            param_syms[i] = Some(sym);
        }
        let arr_sym = match member.object.without_parentheses() {
            Expression::Identifier(id) => self.analysis.symbol(id),
            _ => None,
        };
        if !expr_ok(body_expr) {
            return Ok(false);
        }
        // Reject if callback references `arr_sym` directly (could mutate `arr` during iteration).
        if let Some(asym) = arr_sym
            && self.expr_references_symbol(body_expr, asym)
        {
            return Ok(false);
        }

        let mark = self.mark();
        let arr_reg = self.expr(&member.object)?;
        let guard_reg = self.alloc()?;
        let true_reg = self.alloc()?;
        self.emit(Opcode::LoadTrue, &[true_reg]);
        self.call_builtin(guard_reg, BUILTIN_IS_FAST_ARRAY, &[arr_reg, true_reg])?;
        let slow_lbl = self.ir.label();
        let end_lbl = self.ir.label();
        self.ir.branch(Opcode::JFalse, &[guard_reg], slow_lbl);

        // Fast path: clean packed array (`ek <= 1`), unmodified Array.prototype methods & species.
        let len_reg = self.alloc()?;
        self.emit(Opcode::GetLength, &[len_reg, arr_reg]);
        let idx_reg = self.alloc()?;
        self.emit(Opcode::LoadZero, &[idx_reg]);
        match kind {
            HofKind::Map | HofKind::Filter => {
                self.emit(Opcode::NewArray, &[dst, 0, 0]);
            }
            HofKind::Some => self.emit(Opcode::LoadFalse, &[dst]),
            HofKind::Every => self.emit(Opcode::LoadTrue, &[dst]),
            HofKind::ForEach => self.emit(Opcode::LoadUndef, &[dst]),
            HofKind::Reduce => self.expr_into(arguments[1].to_expression(), dst)?,
        }
        let skipped_reg = if kind == HofKind::Map {
            let r = self.alloc()?;
            self.emit(Opcode::LoadFalse, &[r]);
            Some(r)
        } else {
            None
        };
        let body_lbl = self.ir.label();
        let next_lbl = self.ir.label();
        let map_skip_lbl = self.ir.label();
        self.ir.branch(Opcode::JLessN, &[idx_reg, len_reg], body_lbl);
        self.ir.jump(end_lbl);

        self.ir.bind(body_lbl);
        // ES2024: verify `idx in arr` before reading element / invoking callback so mid-loop
        // mutations via aliases, getters, or `valueOf` skip deleted/shrunken holes faithfully.
        let has_reg = self.alloc()?;
        self.emit(Opcode::In, &[has_reg, idx_reg, arr_reg]);
        self.ir.branch(
            Opcode::JFalse,
            &[has_reg],
            if kind == HofKind::Map { map_skip_lbl } else { next_lbl },
        );
        let elem_reg = self.alloc()?;
        self.emit(Opcode::GetByVal, &[elem_reg, arr_reg, idx_reg]);
        let saved_numbers = self.numbers.clone();
        let mut saved_bindings = Vec::with_capacity(3);
        if is_reduce {
            if let Some(asym) = param_syms[0] {
                saved_bindings.push((asym, self.bindings.insert(asym, dst)));
            }
            if let Some(esym) = param_syms[1] {
                saved_bindings.push((esym, self.bindings.insert(esym, elem_reg)));
            }
            if let Some(isym) = param_syms[2] {
                self.numbers.insert(isym);
                saved_bindings.push((isym, self.bindings.insert(isym, idx_reg)));
            }
        } else {
            if let Some(esym) = param_syms[0] {
                saved_bindings.push((esym, self.bindings.insert(esym, elem_reg)));
            }
            if let Some(isym) = param_syms[1] {
                self.numbers.insert(isym);
                saved_bindings.push((isym, self.bindings.insert(isym, idx_reg)));
            }
        }
        let val_reg = self.alloc()?;
        self.expr_into(body_expr, val_reg)?;
        self.numbers = saved_numbers;
        for (sym, prev) in saved_bindings.into_iter().rev() {
            if let Some(r) = prev {
                self.bindings.insert(sym, r);
            } else {
                self.bindings.remove(&sym);
            }
        }
        match kind {
            HofKind::Map => {
                let sreg = skipped_reg.unwrap();
                let sparse_lbl = self.ir.label();
                self.ir.branch(Opcode::JTrue, &[sreg], sparse_lbl);
                self.emit(Opcode::ArrayPush, &[dst, val_reg]);
                self.ir.jump(next_lbl);
                self.ir.bind(sparse_lbl);
                let ign = self.alloc()?;
                self.call_builtin(ign, 571, &[dst, idx_reg, val_reg])?;
            }
            HofKind::Filter => {
                self.ir.branch(Opcode::JFalse, &[val_reg], next_lbl);
                self.emit(Opcode::ArrayPush, &[dst, elem_reg]);
            }
            HofKind::Some => {
                self.ir.branch(Opcode::JFalse, &[val_reg], next_lbl);
                self.emit(Opcode::LoadTrue, &[dst]);
                self.ir.jump(end_lbl);
            }
            HofKind::Every => {
                self.ir.branch(Opcode::JTrue, &[val_reg], next_lbl);
                self.emit(Opcode::LoadFalse, &[dst]);
                self.ir.jump(end_lbl);
            }
            HofKind::ForEach => {}
            HofKind::Reduce => self.mov(dst, val_reg),
        }
        if let Some(sreg) = skipped_reg {
            self.ir.jump(next_lbl);
            self.ir.bind(map_skip_lbl);
            self.emit(Opcode::LoadTrue, &[sreg]);
        }
        self.ir.bind(next_lbl);
        self.ir.branch(Opcode::IncAndJLessN, &[idx_reg, len_reg], body_lbl);
        if let Some(sreg) = skipped_reg {
            self.ir.branch(Opcode::JFalse, &[sreg], end_lbl);
            self.put_id(dst, "length", len_reg)?;
        }
        self.ir.jump(end_lbl);

        // Cold fallback: standard `arr.<method>(cb[, init])` call (allocates closure ONLY on fallback).
        self.ir.bind(slow_lbl);
        if is_reduce {
            let base = self.alloc_n(4)?;
            self.get_id(base, arr_reg, member.property.name.as_str())?;
            self.mov(base + 1, arr_reg);
            self.expr_into(cb_expr, base + 2)?;
            self.expr_into(arguments[1].to_expression(), base + 3)?;
            self.emit(Opcode::Call, &[dst, base, 2]);
        } else {
            let base = self.alloc_n(3)?;
            self.get_id(base, arr_reg, member.property.name.as_str())?;
            self.mov(base + 1, arr_reg);
            self.expr_into(cb_expr, base + 2)?;
            self.emit(Opcode::Call, &[dst, base, 1]);
        }

        self.ir.bind(end_lbl);
        self.release(mark);
        Ok(true)
    }

    fn expr_references_symbol(&self, expr: &Expression<'a>, target: SymbolId) -> bool {
        match expr.without_parentheses() {
            Expression::Identifier(id) => self.analysis.symbol(id) == Some(target),
            Expression::UnaryExpression(u) => self.expr_references_symbol(&u.argument, target),
            Expression::BinaryExpression(b) => {
                self.expr_references_symbol(&b.left, target)
                    || self.expr_references_symbol(&b.right, target)
            }
            Expression::LogicalExpression(l) => {
                self.expr_references_symbol(&l.left, target)
                    || self.expr_references_symbol(&l.right, target)
            }
            Expression::ConditionalExpression(c) => {
                self.expr_references_symbol(&c.test, target)
                    || self.expr_references_symbol(&c.consequent, target)
                    || self.expr_references_symbol(&c.alternate, target)
            }
            Expression::StaticMemberExpression(m) => self.expr_references_symbol(&m.object, target),
            Expression::ComputedMemberExpression(m) => {
                self.expr_references_symbol(&m.object, target)
                    || self.expr_references_symbol(&m.expression, target)
            }
            Expression::CallExpression(call) => {
                self.expr_references_symbol(&call.callee, target)
                    || call.arguments.iter().any(|a| match a {
                        Argument::SpreadElement(s) => {
                            self.expr_references_symbol(&s.argument, target)
                        }
                        _ => self.expr_references_symbol(a.to_expression(), target),
                    })
            }
            Expression::NewExpression(ne) => {
                self.expr_references_symbol(&ne.callee, target)
                    || ne.arguments.iter().any(|a| match a {
                        Argument::SpreadElement(s) => {
                            self.expr_references_symbol(&s.argument, target)
                        }
                        _ => self.expr_references_symbol(a.to_expression(), target),
                    })
            }
            Expression::ArrayExpression(arr) => arr.elements.iter().any(|el| match el {
                oxc_ast::ast::ArrayExpressionElement::SpreadElement(s) => {
                    self.expr_references_symbol(&s.argument, target)
                }
                oxc_ast::ast::ArrayExpressionElement::Elision(_) => false,
                _ => self.expr_references_symbol(el.to_expression(), target),
            }),
            Expression::ObjectExpression(obj) => obj.properties.iter().any(|p| match p {
                oxc_ast::ast::ObjectPropertyKind::ObjectProperty(op) => {
                    self.expr_references_symbol(&op.value, target)
                        || (op.computed
                            && op
                                .key
                                .as_expression()
                                .is_some_and(|e| self.expr_references_symbol(e, target)))
                }
                oxc_ast::ast::ObjectPropertyKind::SpreadProperty(sp) => {
                    self.expr_references_symbol(&sp.argument, target)
                }
            }),
            Expression::TemplateLiteral(t) => t
                .expressions
                .iter()
                .any(|e| self.expr_references_symbol(e, target)),
            Expression::SequenceExpression(s) => s
                .expressions
                .iter()
                .any(|e| self.expr_references_symbol(e, target)),
            Expression::AssignmentExpression(a) => {
                let lhs = match &a.left {
                    oxc_ast::ast::AssignmentTarget::AssignmentTargetIdentifier(id) => {
                        id.reference_id
                            .get()
                            .and_then(|r| self.analysis.scoping.get_reference(r).symbol_id())
                            == Some(target)
                    }
                    oxc_ast::ast::AssignmentTarget::StaticMemberExpression(m) => {
                        self.expr_references_symbol(&m.object, target)
                    }
                    oxc_ast::ast::AssignmentTarget::ComputedMemberExpression(m) => {
                        self.expr_references_symbol(&m.object, target)
                            || self.expr_references_symbol(&m.expression, target)
                    }
                    _ => true,
                };
                lhs || self.expr_references_symbol(&a.right, target)
            }
            Expression::UpdateExpression(u) => match &u.argument {
                oxc_ast::ast::SimpleAssignmentTarget::AssignmentTargetIdentifier(id) => {
                    id.reference_id
                        .get()
                        .and_then(|r| self.analysis.scoping.get_reference(r).symbol_id())
                        == Some(target)
                }
                oxc_ast::ast::SimpleAssignmentTarget::StaticMemberExpression(m) => {
                    self.expr_references_symbol(&m.object, target)
                }
                oxc_ast::ast::SimpleAssignmentTarget::ComputedMemberExpression(m) => {
                    self.expr_references_symbol(&m.object, target)
                        || self.expr_references_symbol(&m.expression, target)
                }
                _ => true,
            },
            Expression::ChainExpression(c) => match &c.expression {
                oxc_ast::ast::ChainElement::CallExpression(call) => {
                    self.expr_references_symbol(&call.callee, target)
                        || call.arguments.iter().any(|a| match a {
                            Argument::SpreadElement(s) => {
                                self.expr_references_symbol(&s.argument, target)
                            }
                            _ => self.expr_references_symbol(a.to_expression(), target),
                        })
                }
                oxc_ast::ast::ChainElement::StaticMemberExpression(m) => {
                    self.expr_references_symbol(&m.object, target)
                }
                oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => {
                    self.expr_references_symbol(&m.object, target)
                        || self.expr_references_symbol(&m.expression, target)
                }
                _ => true,
            },
            _ => false,
        }
    }
}
