//! Sound compile-time inlining of pure single-expression leaf `FunctionDeclaration`s.

use ibex_bc::Opcode;
use oxc_ast::{AstKind, ast::*};
use oxc_semantic::{AstNodes, Scoping, SymbolId};

use crate::{
    Result,
    lower::Lower,
    opt,
    pool::{FxHashMap, FxHashSet},
};

#[derive(Clone)]
pub(crate) struct InlineLeaf<'a> {
    pub params: Vec<SymbolId>,
    pub expr: &'a Expression<'a>,
}

/// Collect pure, single-expression, never-reassigned, hoisted `FunctionDeclaration`s at the top
/// level of a function body or module that can be soundly inlined at direct `Identifier(...)`
/// call sites without changing ES2024 semantics. Also returns `immutable_upvalues`: `(fn_id, sym)`
/// pairs for captured cell-backed symbols whose value cannot change during a single invocation of
/// `fn_id` and that are read either inside a loop or multiple times in `fn_id`, so hoisting
/// `LoadCell` to function entry avoids redundant cell loads without hurting single-use call args
/// or cold branches.
pub(crate) fn collect_inline_leaves<'a>(
    analysis: &crate::scope::Analysis<'a>,
    nodes: &AstNodes<'a>,
) -> (FxHashMap<SymbolId, InlineLeaf<'a>>, FxHashSet<(u16, SymbolId)>) {
    let scoping = &analysis.scoping;
    // Bail out conservatively if the file contains direct `eval(...)` or `with`, which could
    // dynamically shadow or rebind lexical function declarations or captured bindings.
    for node in nodes.iter() {
        match node.kind() {
            AstKind::WithStatement(_) => return (FxHashMap::default(), FxHashSet::default()),
            AstKind::CallExpression(call) => {
                if let Expression::Identifier(id) = &call.callee
                    && id.name == "eval"
                    && scoping.get_reference(id.reference_id()).symbol_id().is_none()
                {
                    return (FxHashMap::default(), FxHashSet::default());
                }
            }
            _ => {}
        }
    }

    let mut exported_syms: FxHashSet<SymbolId> = analysis
        .module_exports
        .iter()
        .filter_map(|(e, _)| match e {
            crate::scope::ModuleExport::Local { symbol, .. } => Some(*symbol),
            _ => None,
        })
        .collect();
    for node in nodes.iter() {
        if let AstKind::ExportDefaultDeclaration(decl) = node.kind()
            && let Some(expr) = decl.declaration.as_expression()
            && let Expression::Identifier(id) = expr.without_parentheses()
            && let Some(sym) = scoping.get_reference(id.reference_id()).symbol_id()
        {
            exported_syms.insert(sym);
        }
    }

    let mut imm_upvals: FxHashSet<(u16, SymbolId)> = FxHashSet::default();
    for &sym in &analysis.captured {
        let Some(&owner) = analysis.owners.get(&sym) else {
            continue;
        };
        if analysis.resumable.contains_key(&owner)
            || analysis.tdz.contains(&sym)
            || analysis.resumable_boxed_lets.contains(&sym)
            || analysis.array_boxed_cells.contains(&sym)
            || analysis.module_imports.contains_key(&sym)
            || exported_syms.contains(&sym)
            || analysis.writes.get(&sym).is_some_and(|w| !w.is_empty())
            || !scoping.symbol_redeclarations(sym).is_empty()
        {
            continue;
        }
        let mut fn_uses: FxHashMap<u16, (u32, bool)> = FxHashMap::default();
        for r in scoping.get_resolved_references(sym) {
            let fid = analysis.owner(r.scope_id());
            if fid == owner {
                continue;
            }
            let mut in_loop = false;
            for anc in nodes.ancestors(r.node_id()).skip(1) {
                match anc.kind() {
                    AstKind::ForStatement(_)
                    | AstKind::WhileStatement(_)
                    | AstKind::DoWhileStatement(_)
                    | AstKind::ForInStatement(_)
                    | AstKind::ForOfStatement(_) => {
                        in_loop = true;
                        break;
                    }
                    AstKind::Function(_)
                    | AstKind::ArrowFunctionExpression(_)
                    | AstKind::StaticBlock(_) => {
                        break;
                    }
                    _ => {}
                }
            }
            let entry = fn_uses.entry(fid).or_insert((0, false));
            entry.0 += 1;
            entry.1 |= in_loop;
        }
        for (fid, (count, in_loop)) in fn_uses {
            if count >= 2 || in_loop {
                imm_upvals.insert((fid, sym));
            }
        }
    }

    let mut out = FxHashMap::default();
    for node in nodes.iter() {
        let (sym, params_ast, body_expr): (SymbolId, &FormalParameters<'a>, &'a Expression<'a>) =
            match node.kind() {
                AstKind::Function(f) => {
                    if !f.is_function_declaration() || f.r#async || f.generator {
                        continue;
                    }
                    // Only hoist-guaranteed function declarations directly inside a Program or FunctionBody
                    // (avoids Annex B block-scoped function declarations inside `if`/`try`/blocks).
                    let parent_kind = nodes.parent_kind(node.id());
                    if !matches!(parent_kind, AstKind::Program(_) | AstKind::FunctionBody(_)) {
                        continue;
                    }
                    let Some(id) = f.id.as_ref() else {
                        continue;
                    };
                    let Some(sym) = id.symbol_id.get() else {
                        continue;
                    };
                    // Non-module top-level `function f()` binds a writable global property that dynamic code
                    // (`globalThis.f = ...`) could overwrite; only inline module-scoped or nested declarations.
                    if !analysis.is_module && analysis.owners.get(&sym).copied().unwrap_or(0) == 0 {
                        continue;
                    }
                    let Some(body) = f.body.as_ref() else {
                        continue;
                    };
                    if body.statements.len() != 1 || !body.directives.is_empty() {
                        continue;
                    }
                    let Statement::ReturnStatement(ret) = &body.statements[0] else {
                        continue;
                    };
                    let Some(expr) = ret.argument.as_ref() else {
                        continue;
                    };
                    (sym, &f.params, expr)
                }
                AstKind::VariableDeclarator(decl) => {
                    let parent_id = nodes.parent_id(node.id());
                    let AstKind::VariableDeclaration(vd) = nodes.kind(parent_id) else {
                        continue;
                    };
                    if vd.kind != VariableDeclarationKind::Const {
                        continue;
                    }
                    // Only top-level `const f = (...) => expr` inside Program or FunctionBody
                    // whose TDZ check proved no reference can execute before initialization.
                    if !matches!(
                        nodes.parent_kind(parent_id),
                        AstKind::Program(_) | AstKind::FunctionBody(_)
                    ) {
                        continue;
                    }
                    let BindingPattern::BindingIdentifier(id) = &decl.id else {
                        continue;
                    };
                    let Some(sym) = id.symbol_id.get() else {
                        continue;
                    };
                    if !analysis.owners.contains_key(&sym) || analysis.tdz.contains(&sym) {
                        continue;
                    }
                    let Some(init) = decl.init.as_ref() else {
                        continue;
                    };
                    match init.without_parentheses() {
                        Expression::ArrowFunctionExpression(af) => {
                            if af.r#async {
                                continue;
                            }
                            let expr = match &af.body {
                                ArrowFunctionBody::FunctionBody(body) => {
                                    if body.statements.len() != 1 || !body.directives.is_empty() {
                                        continue;
                                    }
                                    match &body.statements[0] {
                                        Statement::ReturnStatement(ret) => match ret.argument.as_ref() {
                                            Some(e) => e,
                                            None => continue,
                                        },
                                        _ => continue,
                                    }
                                }
                                other => other.to_expression(),
                            };
                            (sym, &af.params, expr)
                        }
                        Expression::FunctionExpression(fe) => {
                            if fe.r#async || fe.generator {
                                continue;
                            }
                            let Some(body) = fe.body.as_ref() else {
                                continue;
                            };
                            if body.statements.len() != 1 || !body.directives.is_empty() {
                                continue;
                            }
                            let Statement::ReturnStatement(ret) = &body.statements[0] else {
                                continue;
                            };
                            let Some(expr) = ret.argument.as_ref() else {
                                continue;
                            };
                            (sym, &fe.params, expr)
                        }
                        _ => continue,
                    }
                }
                _ => continue,
            };
        if analysis.module_imports.contains_key(&sym) || exported_syms.contains(&sym) {
            continue;
        }
        if analysis.writes.get(&sym).is_some_and(|w| !w.is_empty()) {
            continue;
        }
        if !scoping.symbol_redeclarations(sym).is_empty() {
            continue;
        }
        if params_ast.rest.is_some() || params_ast.items.len() > 4 {
            continue;
        }
        let mut params = Vec::with_capacity(params_ast.items.len());
        let mut param_set = FxHashSet::with_capacity_and_hasher(
            params_ast.items.len(),
            crate::pool::FxBuildHasher,
        );
        let mut params_ok = true;
        for item in &params_ast.items {
            if item.initializer.is_some() {
                params_ok = false;
                break;
            }
            if let BindingPattern::BindingIdentifier(pid) = &item.pattern
                && let Some(psym) = pid.symbol_id.get()
                && param_set.insert(psym)
            {
                params.push(psym);
            } else {
                params_ok = false;
                break;
            }
        }
        if !params_ok {
            continue;
        }
        let mut budget = 24usize;
        if is_pure_leaf_expr(body_expr, &param_set, scoping, &mut budget, 0) {
            out.insert(sym, InlineLeaf { params, expr: body_expr });
        }
    }
    (out, imm_upvals)
}

fn is_pure_leaf_expr(
    expr: &Expression<'_>,
    params: &FxHashSet<SymbolId>,
    scoping: &Scoping,
    budget: &mut usize,
    depth: usize,
) -> bool {
    if *budget == 0 || depth > 8 {
        return false;
    }
    *budget -= 1;
    match expr {
        Expression::NumericLiteral(_)
        | Expression::BooleanLiteral(_)
        | Expression::NullLiteral(_)
        | Expression::StringLiteral(_) => true,
        Expression::Identifier(id) => scoping
            .get_reference(id.reference_id())
            .symbol_id()
            .is_some_and(|s| params.contains(&s)),
        Expression::ParenthesizedExpression(p) => {
            is_pure_leaf_expr(&p.expression, params, scoping, budget, depth + 1)
        }
        Expression::UnaryExpression(u) => {
            matches!(
                u.operator,
                UnaryOperator::UnaryPlus
                    | UnaryOperator::UnaryNegation
                    | UnaryOperator::BitwiseNot
                    | UnaryOperator::LogicalNot
                    | UnaryOperator::Typeof
                    | UnaryOperator::Void
            ) && is_pure_leaf_expr(&u.argument, params, scoping, budget, depth + 1)
        }
        Expression::BinaryExpression(b) => {
            !matches!(
                b.operator,
                BinaryOperator::In | BinaryOperator::Instanceof
            ) && is_pure_leaf_expr(&b.left, params, scoping, budget, depth + 1)
                && is_pure_leaf_expr(&b.right, params, scoping, budget, depth + 1)
        }
        Expression::LogicalExpression(l) => {
            is_pure_leaf_expr(&l.left, params, scoping, budget, depth + 1)
                && is_pure_leaf_expr(&l.right, params, scoping, budget, depth + 1)
        }
        Expression::ConditionalExpression(c) => {
            is_pure_leaf_expr(&c.test, params, scoping, budget, depth + 1)
                && is_pure_leaf_expr(&c.consequent, params, scoping, budget, depth + 1)
                && is_pure_leaf_expr(&c.alternate, params, scoping, budget, depth + 1)
        }
        _ => false,
    }
}

fn eval_const_num(
    expr: &Expression<'_>,
    const_nums: &FxHashMap<SymbolId, f64>,
    scoping: &Scoping,
) -> Option<f64> {
    match expr {
        Expression::NumericLiteral(n) => Some(n.value),
        Expression::ParenthesizedExpression(p) => eval_const_num(&p.expression, const_nums, scoping),
        Expression::Identifier(id) => {
            let sym = scoping.get_reference(id.reference_id()).symbol_id()?;
            const_nums.get(&sym).copied()
        }
        Expression::UnaryExpression(u) => {
            let v = eval_const_num(&u.argument, const_nums, scoping)?;
            match u.operator {
                UnaryOperator::UnaryPlus => Some(v),
                UnaryOperator::UnaryNegation => Some(-v),
                UnaryOperator::BitwiseNot => Some((!js_to_i32(v)) as f64),
                _ => None,
            }
        }
        Expression::BinaryExpression(b) => {
            let l = eval_const_num(&b.left, const_nums, scoping)?;
            let r = eval_const_num(&b.right, const_nums, scoping)?;
            match b.operator {
                BinaryOperator::Addition => Some(l + r),
                BinaryOperator::Subtraction => Some(l - r),
                BinaryOperator::Multiplication => Some(l * r),
                BinaryOperator::BitwiseOR => Some((js_to_i32(l) | js_to_i32(r)) as f64),
                BinaryOperator::BitwiseAnd => Some((js_to_i32(l) & js_to_i32(r)) as f64),
                BinaryOperator::BitwiseXOR => Some((js_to_i32(l) ^ js_to_i32(r)) as f64),
                BinaryOperator::ShiftLeft => {
                    Some((js_to_i32(l).wrapping_shl(js_to_u32(r) & 31)) as f64)
                }
                BinaryOperator::ShiftRight => {
                    Some((js_to_i32(l).wrapping_shr(js_to_u32(r) & 31)) as f64)
                }
                BinaryOperator::ShiftRightZeroFill => {
                    Some((js_to_u32(l).wrapping_shr(js_to_u32(r) & 31)) as f64)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn js_to_u32(n: f64) -> u32 {
    if !n.is_finite() || n == 0.0 {
        return 0;
    }
    let t = n.trunc().rem_euclid(4_294_967_296.0);
    t as u32
}

fn js_to_i32(n: f64) -> i32 {
    js_to_u32(n) as i32
}

impl<'m, 's, 'a> Lower<'m, 's, 'a> {
    /// Attempt to inline a direct `CallExpression` to a pure single-expression leaf function.
    /// Returns `Ok(true)` if inlined into `dst`, `Ok(false)` to fall back to normal call emission.
    pub(crate) fn try_inline_leaf_call(
        &mut self,
        call: &CallExpression<'a>,
        dst: u8,
    ) -> Result<bool> {
        if call.optional || self.is_resumable() || self.next_reg > 220 || self.boundary.is_some() {
            return Ok(false);
        }
        let Expression::Identifier(id) = &call.callee else {
            return Ok(false);
        };
        let Some(sym) = self.analysis.symbol(id) else {
            return Ok(false);
        };
        if self.bindings.contains_key(&sym)
            && !self.analysis.immutable_upvalues.contains(&(self.id, sym))
        {
            return Ok(false);
        }
        if let Some((_, members)) = &self.active_enum
            && members.contains(id.name.as_str())
        {
            return Ok(false);
        }
        let Some(leaf) = self.analysis.inline_leaves.get(&sym) else {
            return Ok(false);
        };
        if call
            .arguments
            .iter()
            .any(|a| matches!(a, Argument::SpreadElement(_)))
        {
            return Ok(false);
        }

        // Check if every call argument is side-effect-free (identifier/literal) so plain local
        // register arguments can be referenced directly without redundant `Mov`s.
        let all_simple_args = call.arguments.len() <= leaf.params.len()
            && call.arguments.iter().all(|a| {
                a.as_expression().is_some_and(|e| {
                    matches!(
                        e,
                        Expression::Identifier(_)
                            | Expression::NumericLiteral(_)
                            | Expression::BooleanLiteral(_)
                            | Expression::NullLiteral(_)
                            | Expression::StringLiteral(_)
                    )
                })
            });

        let mark = self.mark();
        let mut param_regs: Vec<(SymbolId, u8)> = Vec::with_capacity(leaf.params.len());
        let mut const_nums: FxHashMap<SymbolId, f64> = FxHashMap::default();
        for (i, &psym) in leaf.params.iter().enumerate() {
            if let Some(arg) = call.arguments.get(i).and_then(Argument::as_expression) {
                if let Some(n) = opt::numeric_constant(arg, self.boundary.is_some()) {
                    const_nums.insert(psym, n);
                    let r = self.alloc()?;
                    self.number(r, n)?;
                    param_regs.push((psym, r));
                } else if all_simple_args
                    && let Expression::Identifier(aid) = arg
                    && let Some(asym) = self.analysis.symbol(aid)
                    && let Some(&lreg) = self.locals.get(&asym)
                    && !self.analysis.captured.contains(&asym)
                    && !self.analysis.tdz.contains(&asym)
                    && !self.analysis.module_imports.contains_key(&asym)
                    && !self.bindings.contains_key(&asym)
                    && lreg != dst
                {
                    param_regs.push((psym, lreg));
                } else {
                    let r = self.alloc()?;
                    self.expr_into(arg, r)?;
                    param_regs.push((psym, r));
                }
            } else {
                let r = self.alloc()?;
                self.emit(Opcode::LoadUndef, &[r]);
                param_regs.push((psym, r));
            }
        }
        // Evaluate any extra arguments strictly left-to-right for side effects.
        for arg in call.arguments.iter().skip(leaf.params.len()) {
            if let Some(e) = arg.as_expression() {
                let tmp_mark = self.mark();
                let tmp = self.alloc()?;
                self.expr_into(e, tmp)?;
                self.release(tmp_mark);
            }
        }
        let mut saved_bindings = Vec::with_capacity(param_regs.len());
        let mut saved_plain = Vec::with_capacity(param_regs.len());
        for (i, &(psym, reg)) in param_regs.iter().enumerate() {
            if let Some(arg) = call.arguments.get(i).and_then(Argument::as_expression)
                && let Some(shape) = self.expr_plain_shape(arg)
            {
                saved_plain.push((psym, self.plain_object_bindings.insert(psym, shape)));
            } else if let Some(prev) = self.plain_object_bindings.remove(&psym) {
                saved_plain.push((psym, Some(prev)));
            }
            saved_bindings.push((psym, self.bindings.insert(psym, reg)));
        }
        self.emit_inlined_expr(leaf.expr, dst, &const_nums)?;
        for (psym, prev) in saved_plain.into_iter().rev() {
            if let Some(shape) = prev {
                self.plain_object_bindings.insert(psym, shape);
            } else {
                self.plain_object_bindings.remove(&psym);
            }
        }
        for (psym, prev) in saved_bindings {
            if let Some(r) = prev {
                self.bindings.insert(psym, r);
            } else {
                self.bindings.remove(&psym);
            }
        }
        self.release(mark);
        Ok(true)
    }

    fn bound_param_reg(&self, expr: &Expression<'a>, const_nums: &FxHashMap<SymbolId, f64>) -> Option<u8> {
        let mut cur = expr;
        while let Expression::ParenthesizedExpression(p) = cur {
            cur = &p.expression;
        }
        if let Expression::Identifier(id) = cur
            && let Some(sym) = self.analysis.symbol(id)
            && !const_nums.contains_key(&sym)
        {
            return self.bindings.get(&sym).copied();
        }
        None
    }

    fn emit_inlined_expr(
        &mut self,
        expr: &Expression<'a>,
        dst: u8,
        const_nums: &FxHashMap<SymbolId, f64>,
    ) -> Result<()> {
        if let Some(n) = eval_const_num(expr, const_nums, &self.analysis.scoping) {
            self.number(dst, n)?;
            return Ok(());
        }
        match expr {
            Expression::ParenthesizedExpression(p) => {
                self.emit_inlined_expr(&p.expression, dst, const_nums)
            }
            Expression::UnaryExpression(u) => {
                let mark = self.mark();
                let a = if let Some(r) = self.bound_param_reg(&u.argument, const_nums) {
                    r
                } else {
                    let r = self.alloc()?;
                    self.emit_inlined_expr(&u.argument, r, const_nums)?;
                    r
                };
                match u.operator {
                    UnaryOperator::BitwiseNot => self.emit(Opcode::BitNot, &[dst, a]),
                    UnaryOperator::UnaryNegation => self.emit(Opcode::Neg, &[dst, a]),
                    UnaryOperator::UnaryPlus => {
                        let zero = self.alloc()?;
                        self.number(zero, 0.0)?;
                        self.emit(Opcode::Sub, &[dst, a, zero]);
                    }
                    UnaryOperator::LogicalNot => self.emit(Opcode::Not, &[dst, a]),
                    UnaryOperator::Typeof => self.emit(Opcode::TypeOf, &[dst, a]),
                    UnaryOperator::Void => self.emit(Opcode::LoadUndef, &[dst]),
                    _ => {
                        self.release(mark);
                        return self.expr_into(expr, dst);
                    }
                }
                self.release(mark);
                Ok(())
            }
            Expression::BinaryExpression(b) => {
                let op = b.operator.as_str();
                let mark = self.mark();
                let a = if let Some(r) = self.bound_param_reg(&b.left, const_nums) {
                    r
                } else if self.is_temp(dst) {
                    self.emit_inlined_expr(&b.left, dst, const_nums)?;
                    dst
                } else {
                    let r = self.alloc()?;
                    self.emit_inlined_expr(&b.left, r, const_nums)?;
                    r
                };
                if let Some(n) = eval_const_num(&b.right, const_nums, &self.analysis.scoping)
                    && n.fract() == 0.0
                {
                    if op == "&" && (-128.0..=127.0).contains(&n) {
                        self.emit(Opcode::BitAndI8N, &[dst, a, (n as i8) as u8]);
                        self.release(mark);
                        return Ok(());
                    }
                    if op == "&" && (128.0..=65535.0).contains(&n) {
                        let [lo, hi] = (n as u16).to_le_bytes();
                        self.emit(Opcode::BitAndU16N, &[dst, a, lo, hi]);
                        self.release(mark);
                        return Ok(());
                    }
                    if matches!(op, "<<" | ">>" | ">>>") && (-2147483648.0..=4294967295.0).contains(&n) {
                        let sh = ((n as i64) as u32 & 31) as u8;
                        let opc = match op { "<<" => Opcode::ShlI8, ">>" => Opcode::ShrI8, _ => Opcode::UShrI8 };
                        self.emit(opc, &[dst, a, sh]);
                        self.release(mark);
                        return Ok(());
                    }
                    if op == "-" && (-127.0..=127.0).contains(&n) && n != 0.0 {
                        self.emit(Opcode::AddI8N, &[dst, a, (-(n as i8)) as u8]);
                        self.release(mark);
                        return Ok(());
                    }
                }
                let br = if let Some(r) = self.bound_param_reg(&b.right, const_nums) {
                    r
                } else {
                    let r = self.alloc()?;
                    self.emit_inlined_expr(&b.right, r, const_nums)?;
                    r
                };
                self.binary_regs(op, dst, a, br, false)?;
                self.release(mark);
                Ok(())
            }
            _ => self.expr_into(expr, dst),
        }
    }
}
