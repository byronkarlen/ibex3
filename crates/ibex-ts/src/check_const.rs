//! Erasable `as const` constant namespaces, single-semantics `const` folding, and `typeof` range bounds
//! (`LLP 0020.009 M1.4`).
//!
//! @ref LLP 0020.009#m14-erasable-as-const-constant-namespaces-single-semantics-const-folding--contiguous-ranged-exhaustive-switch

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::check::Checker;
use crate::types::*;

impl Checker {
    /// Pre-collect top-level `const` scalar constants and erasable `as const` constant namespaces
    /// before Pass 1 type alias resolution (`LLP 0020.009 M1.4`).
    pub(crate) fn precollect_const_namespaces_and_scalars<'a>(
        &mut self,
        top_vars: &[(&'a VariableDeclaration<'a>, bool)],
    ) {
        for (vdecl, _exported) in top_vars {
            if vdecl.kind != VariableDeclarationKind::Const {
                continue;
            }
            for d in &vdecl.declarations {
                let BindingPattern::BindingIdentifier(id) = &d.id else {
                    continue;
                };
                let Some(init_ast) = &d.init else {
                    continue;
                };
                let sym = self.interner.intern(id.name.as_str());
                // Detect `const Token = { Ident: 0, Number: 1, Eof: 2 } as const;`.
                if let Some(obj) = unwrap_as_const_object(init_ast) {
                    let mut members = rustc_hash::FxHashMap::default();
                    let mut vals = Vec::new();
                    let mut ok = !obj.properties.is_empty();
                    for prop in &obj.properties {
                        let ObjectPropertyKind::ObjectProperty(p) = prop else {
                            self.diags.error(
                                "IBX1005",
                                prop.span().start,
                                "Spread properties are not allowed in `as const` constant namespaces",
                                "`as const` constant namespaces must list flat compile-time `i32` members.",
                                "List each constant member explicitly.",
                            );
                            ok = false;
                            continue;
                        };
                        let key_name = match &p.key {
                            PropertyKey::StaticIdentifier(kid) => kid.name.as_str(),
                            _ => {
                                self.diags.error(
                                    "IBX1005",
                                    p.span.start,
                                    "Keys in `as const` constant namespaces must be plain identifiers",
                                    "Namespace member accesses fold statically at compile time.",
                                    "Use plain identifier keys.",
                                );
                                ok = false;
                                continue;
                            }
                        };
                        let ksym = self.interner.intern(key_name);
                        match self.eval_const_scalar_ast(&p.value, true) {
                            Some(ConstScalar::I32(v)) => {
                                members.insert(ksym, v);
                                vals.push(v);
                            }
                            Some(ConstScalar::U32(v)) if v <= i32::MAX as u32 => {
                                members.insert(ksym, v as i32);
                                vals.push(v as i32);
                            }
                            _ => {
                                ok = false;
                            }
                        }
                    }
                    if ok {
                        vals.sort_unstable();
                        vals.dedup();
                        let contiguous_range = if !vals.is_empty()
                            && (vals[vals.len() - 1] as i128 - vals[0] as i128 + 1)
                                == vals.len() as i128
                        {
                            Some((vals[0] as i128, vals[vals.len() - 1] as i128))
                        } else {
                            None
                        };
                        self.const_namespaces.insert(
                            sym,
                            ConstNamespace {
                                members,
                                contiguous_range,
                            },
                        );
                    }
                    continue;
                }
                // Try single-semantics constant scalar folding (emit overflow diagnostics in Pass 4).
                if let Some(cs) = self.eval_const_scalar_ast(init_ast, false) {
                    self.const_scalars.insert(sym, cs);
                    if let ConstScalar::I32(v) = cs {
                        self.const_i32_globals.insert(sym, v);
                    } else if let ConstScalar::U32(v) = cs
                        && v <= i32::MAX as u32
                    {
                        self.const_i32_globals.insert(sym, v as i32);
                    }
                }
            }
        }
    }

    /// Evaluate a compile-time constant integer expression using the EXACT single semantics of Ibex TS runtime:
    /// - `+`, `-`, `*` use exact-or-trap checked integer semantics (rejecting overflow with `IBX1005`),
    /// - `<<`, `>>`, `>>>`, `&`, `|`, `^`, `~` use JS `ToInt32` / `ToUint32` wrapping semantics (`LLP 0020.009 M1.4`).
    pub(crate) fn eval_const_scalar_ast(
        &mut self,
        expr: &Expression<'_>,
        emit_overflow_err: bool,
    ) -> Option<ConstScalar> {
        const I53_MIN: i128 = -9_007_199_254_740_991;
        const I53_MAX: i128 = 9_007_199_254_740_991;
        match expr {
            Expression::ParenthesizedExpression(p) => {
                self.eval_const_scalar_ast(&p.expression, emit_overflow_err)
            }
            Expression::NumericLiteral(n) => {
                if n.value.fract() != 0.0 || !n.value.is_finite() {
                    return None;
                }
                let v = n.value as i128;
                if v >= i32::MIN as i128 && v <= i32::MAX as i128 {
                    Some(ConstScalar::I32(v as i32))
                } else if v >= 0 && v <= u32::MAX as i128 {
                    Some(ConstScalar::U32(v as u32))
                } else if (I53_MIN..=I53_MAX).contains(&v) {
                    Some(ConstScalar::I53(v as i64))
                } else {
                    None
                }
            }
            Expression::Identifier(id) => {
                let sym = self.interner.get(id.name.as_str())?;
                self.const_scalars.get(&sym).copied().or_else(|| {
                    self.const_i32_globals.get(&sym).copied().map(ConstScalar::I32)
                })
            }
            Expression::StaticMemberExpression(m) => {
                if let Expression::Identifier(obj) = &m.object
                    && let Some(ns_sym) = self.interner.get(obj.name.as_str())
                    && let Some(ns) = self.const_namespaces.get(&ns_sym)
                    && let Some(prop_sym) = self.interner.get(m.property.name.as_str())
                {
                    return ns.members.get(&prop_sym).copied().map(ConstScalar::I32);
                }
                None
            }
            Expression::CallExpression(c) => {
                let Expression::Identifier(id) = &c.callee else {
                    return None;
                };
                if c.arguments.len() != 1 {
                    return None;
                }
                let arg = c.arguments[0].as_expression()?;
                let inner = self.eval_const_scalar_ast(arg, emit_overflow_err)?;
                let v = inner.as_i128();
                match id.name.as_str() {
                    "i32" => Some(ConstScalar::I32(v as i32)),
                    "u32" => Some(ConstScalar::U32(v as u32)),
                    "i53" => {
                        if (I53_MIN..=I53_MAX).contains(&v) {
                            Some(ConstScalar::I53(v as i64))
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            }
            Expression::UnaryExpression(u) => match u.operator {
                UnaryOperator::UnaryPlus => {
                    self.eval_const_scalar_ast(&u.argument, emit_overflow_err)
                }
                UnaryOperator::UnaryNegation => {
                    // Handle literal `-2147483648` cleanly without false overflow.
                    if let Expression::NumericLiteral(n) = &u.argument
                        && n.value == 2147483648.0
                    {
                        return Some(ConstScalar::I32(i32::MIN));
                    }
                    let inner = self.eval_const_scalar_ast(&u.argument, emit_overflow_err)?;
                    match inner {
                        ConstScalar::I32(v) => {
                            if let Some(neg) = v.checked_neg() {
                                Some(ConstScalar::I32(neg))
                            } else {
                                if emit_overflow_err {
                                    self.diags.error(
                                        "IBX1005",
                                        u.span.start,
                                        "Compile-time `i32` negation overflow (`-(-2147483648)`)",
                                        "Ibex TS constant folding matches runtime exact-or-trap integer semantics.",
                                        "Use `i53` or explicit wrapping `((-x) | 0)`.",
                                    );
                                }
                                None
                            }
                        }
                        ConstScalar::I53(v) => {
                            let neg = -(v as i128);
                            if (I53_MIN..=I53_MAX).contains(&neg) {
                                Some(ConstScalar::I53(neg as i64))
                            } else {
                                if emit_overflow_err {
                                    self.diags.error(
                                        "IBX1005",
                                        u.span.start,
                                        "Compile-time `i53` negation overflow",
                                        "Ibex TS constant folding matches runtime exact-or-trap integer semantics.",
                                        "Keep constant values within safe integer bounds.",
                                    );
                                }
                                None
                            }
                        }
                        ConstScalar::U32(_) => None,
                    }
                }
                UnaryOperator::BitwiseNot => {
                    let inner = self.eval_const_scalar_ast(&u.argument, emit_overflow_err)?;
                    Some(ConstScalar::I32(!(inner.as_i128() as i32)))
                }
                _ => None,
            },
            Expression::BinaryExpression(b) => {
                // Explicit wrapping `(a + b) | 0` / `(a - b) | 0` matches runtime `try_check_wrapping_arith`.
                if b.operator == BinaryOperator::BitwiseOR
                    && matches!(&b.right, Expression::NumericLiteral(n) if n.value == 0.0)
                {
                    let inner = match &b.left {
                        Expression::ParenthesizedExpression(p) => &p.expression,
                        other => other,
                    };
                    if let Expression::BinaryExpression(ib) = inner
                        && matches!(ib.operator, BinaryOperator::Addition | BinaryOperator::Subtraction)
                    {
                        let l = self.eval_const_scalar_ast(&ib.left, emit_overflow_err)?;
                        let r = self.eval_const_scalar_ast(&ib.right, emit_overflow_err)?;
                        let li = l.as_i128() as i32;
                        let ri = r.as_i128() as i32;
                        let v = if ib.operator == BinaryOperator::Addition {
                            li.wrapping_add(ri)
                        } else {
                            li.wrapping_sub(ri)
                        };
                        return Some(ConstScalar::I32(v));
                    }
                }
                let l = self.eval_const_scalar_ast(&b.left, emit_overflow_err)?;
                let r = self.eval_const_scalar_ast(&b.right, emit_overflow_err)?;
                match b.operator {
                    BinaryOperator::Addition
                    | BinaryOperator::Subtraction
                    | BinaryOperator::Multiplication => {
                        let lv = l.as_i128();
                        let rv = r.as_i128();
                        let res = match b.operator {
                            BinaryOperator::Addition => lv.checked_add(rv),
                            BinaryOperator::Subtraction => lv.checked_sub(rv),
                            BinaryOperator::Multiplication => lv.checked_mul(rv),
                            _ => None,
                        };
                        let mut overflow = || {
                            self.diags.error(
                                "IBX1005",
                                b.span.start,
                                "Compile-time integer overflow in `const` expression",
                                "Ibex TS folds `+`, `-`, and `*` using exact-or-trap runtime semantics (`LLP 0020.009 M1.4`).",
                                "Use explicit wrapping `((a + b) | 0)` or widen to `i53` if wrapping/wider arithmetic is intended.",
                            );
                        };
                        let Some(res_val) = res else {
                            if emit_overflow_err {
                                overflow();
                            }
                            return None;
                        };
                        match (l, r) {
                            (ConstScalar::I32(_), ConstScalar::I32(_)) => {
                                if res_val >= i32::MIN as i128 && res_val <= i32::MAX as i128 {
                                    Some(ConstScalar::I32(res_val as i32))
                                } else {
                                    if emit_overflow_err {
                                        overflow();
                                    }
                                    None
                                }
                            }
                            (ConstScalar::U32(_), ConstScalar::U32(_)) => {
                                if res_val >= 0 && res_val <= u32::MAX as i128 {
                                    Some(ConstScalar::U32(res_val as u32))
                                } else {
                                    if emit_overflow_err {
                                        overflow();
                                    }
                                    None
                                }
                            }
                            _ => {
                                if (I53_MIN..=I53_MAX).contains(&res_val) {
                                    Some(ConstScalar::I53(res_val as i64))
                                } else {
                                    if emit_overflow_err {
                                        overflow();
                                    }
                                    None
                                }
                            }
                        }
                    }
                    BinaryOperator::ShiftLeft => {
                        let lv = l.as_i128() as i32;
                        let sh = (r.as_i128() as u32) & 31;
                        Some(ConstScalar::I32(lv.wrapping_shl(sh)))
                    }
                    BinaryOperator::ShiftRight => {
                        let lv = l.as_i128() as i32;
                        let sh = (r.as_i128() as u32) & 31;
                        Some(ConstScalar::I32(lv.wrapping_shr(sh)))
                    }
                    BinaryOperator::ShiftRightZeroFill => {
                        let lv = l.as_i128() as i32 as u32;
                        let sh = (r.as_i128() as u32) & 31;
                        Some(ConstScalar::U32(lv.wrapping_shr(sh)))
                    }
                    BinaryOperator::BitwiseAnd => match (l, r) {
                        (ConstScalar::U32(a), ConstScalar::U32(b)) => Some(ConstScalar::U32(a & b)),
                        _ => Some(ConstScalar::I32((l.as_i128() as i32) & (r.as_i128() as i32))),
                    },
                    BinaryOperator::BitwiseOR => match (l, r) {
                        (ConstScalar::U32(a), ConstScalar::U32(b)) => Some(ConstScalar::U32(a | b)),
                        _ => Some(ConstScalar::I32((l.as_i128() as i32) | (r.as_i128() as i32))),
                    },
                    BinaryOperator::BitwiseXOR => match (l, r) {
                        (ConstScalar::U32(a), ConstScalar::U32(b)) => Some(ConstScalar::U32(a ^ b)),
                        _ => Some(ConstScalar::I32((l.as_i128() as i32) ^ (r.as_i128() as i32))),
                    },
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Match `(typeof Name)[keyof typeof Name]` where `Name` is a declared `as const` constant namespace.
    pub(crate) fn match_const_ns_indexed_access(&self, ty: &TSType<'_>) -> Option<SymId> {
        let TSType::TSIndexedAccessType(ia) = ty else {
            return None;
        };
        let obj_ty = unwrap_paren_type(&ia.object_type);
        let TSType::TSTypeQuery(obj_q) = obj_ty else {
            return None;
        };
        let TSTypeQueryExprName::IdentifierReference(obj_id) = &obj_q.expr_name else {
            return None;
        };
        let idx_ty = unwrap_paren_type(&ia.index_type);
        let TSType::TSTypeOperatorType(op) = idx_ty else {
            return None;
        };
        if op.operator != TSTypeOperatorOperator::Keyof {
            return None;
        }
        let inner_idx = unwrap_paren_type(&op.type_annotation);
        let TSType::TSTypeQuery(idx_q) = inner_idx else {
            return None;
        };
        let TSTypeQueryExprName::IdentifierReference(idx_id) = &idx_q.expr_name else {
            return None;
        };
        if obj_id.name != idx_id.name {
            return None;
        }
        let sym = self.interner.get(obj_id.name.as_str())?;
        self.const_namespaces.contains_key(&sym).then_some(sym)
    }

    /// Resolve a `Ranged<LO, HI>` bound that is either an integer literal type or `typeof CONST` / `typeof Ns.Member`.
    pub(crate) fn extract_ranged_bound_i128(&self, ty: &TSType<'_>) -> Option<i128> {
        let inner = unwrap_paren_type(ty);
        if let TSType::TSTypeQuery(q) = inner {
            match &q.expr_name {
                TSTypeQueryExprName::IdentifierReference(id) => {
                    let sym = self.interner.get(id.name.as_str())?;
                    return self
                        .const_scalars
                        .get(&sym)
                        .map(|c| c.as_i128())
                        .or_else(|| self.const_i32_globals.get(&sym).map(|&v| v as i128));
                }
                TSTypeQueryExprName::QualifiedName(qn) => {
                    if let TSTypeName::IdentifierReference(obj) = &qn.left
                        && let Some(ns_sym) = self.interner.get(obj.name.as_str())
                        && let Some(ns) = self.const_namespaces.get(&ns_sym)
                        && let Some(prop_sym) = self.interner.get(qn.right.name.as_str())
                    {
                        return ns.members.get(&prop_sym).map(|&v| v as i128);
                    }
                }
                _ => {}
            }
            return None;
        }
        crate::check_refine::extract_i128_literal_type_pub(inner)
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub(crate) enum ConstScalar {
    I32(i32),
    U32(u32),
    I53(i64),
}

impl ConstScalar {
    #[inline]
    pub(crate) fn as_i128(self) -> i128 {
        match self {
            Self::I32(v) => v as i128,
            Self::U32(v) => v as i128,
            Self::I53(v) => v as i128,
        }
    }

    pub(crate) fn to_expr(self, span: u32) -> crate::ir::Expr {
        match self {
            Self::I32(v) => crate::ir::Expr::unbranded(Ty::I32, span, crate::ir::ExprKind::LitI32(v)),
            Self::U32(v) => crate::ir::Expr::unbranded(Ty::U32, span, crate::ir::ExprKind::LitU32(v)),
            Self::I53(v) => crate::ir::Expr::unbranded(Ty::I53, span, crate::ir::ExprKind::LitI53(v)),
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct ConstNamespace {
    pub members: rustc_hash::FxHashMap<SymId, i32>,
    /// Inclusive `[lo, hi]` if all member values form a contiguous integer range.
    pub contiguous_range: Option<(i128, i128)>,
}

fn unwrap_paren_type<'a>(mut ty: &'a TSType<'a>) -> &'a TSType<'a> {
    while let TSType::TSParenthesizedType(p) = ty {
        ty = &p.type_annotation;
    }
    ty
}

/// Detect `{ K: V, ... } as const` (including parenthesized object literals).
pub(crate) fn unwrap_as_const_object<'a>(expr: &'a Expression<'a>) -> Option<&'a ObjectExpression<'a>> {
    let mut cur = expr;
    while let Expression::ParenthesizedExpression(p) = cur {
        cur = &p.expression;
    }
    let Expression::TSAsExpression(as_e) = cur else {
        return None;
    };
    let TSType::TSTypeReference(tr) = unwrap_paren_type(&as_e.type_annotation) else {
        return None;
    };
    let TSTypeName::IdentifierReference(id) = &tr.type_name else {
        return None;
    };
    if id.name != "const" {
        return None;
    }
    let mut inner = &as_e.expression;
    while let Expression::ParenthesizedExpression(p) = inner {
        inner = &p.expression;
    }
    if let Expression::ObjectExpression(obj) = inner {
        Some(obj)
    } else {
        None
    }
}

pub(crate) fn extract_const_i32_expr(expr: &Expression<'_>) -> Option<i32> {
    match expr {
        Expression::NumericLiteral(n)
            if n.value.fract() == 0.0
                && n.value >= i32::MIN as f64
                && n.value <= i32::MAX as f64 =>
        {
            Some(n.value as i32)
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => {
            if let Expression::NumericLiteral(n) = &u.argument {
                let v = -n.value;
                if v.fract() == 0.0 && v >= i32::MIN as f64 && v <= i32::MAX as f64 {
                    return Some(v as i32);
                }
            }
            None
        }
        Expression::ParenthesizedExpression(p) => extract_const_i32_expr(&p.expression),
        _ => None,
    }
}

pub(crate) fn is_integer_literal(expr: &Expression<'_>) -> bool {
    extract_const_i32_expr(expr).is_some()
}
