//! Statement type-checking and counted-loop / union-switch lowering (split from `check.rs`).
//!
//! @ref LLP 0017#1-settled-language-design-v01-typed-kernel-core — statement checking

use rustc_hash::FxHashSet as HashSet;

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::check::{Checker, FnCtx, extract_const_i32_expr, is_integer_literal};
use crate::ir::*;
use crate::types::*;

impl Checker {
    pub fn check_stmt(&mut self, stmt: &Statement<'_>, ctx: &mut FnCtx, out: &mut Vec<Stmt>) {
        match stmt {
            Statement::BlockStatement(b) => {
                ctx.push_scope();
                for s in &b.body {
                    self.check_stmt(s, ctx, out);
                }
                ctx.pop_scope();
            }
            Statement::VariableDeclaration(vdecl) => {
                if vdecl.kind == VariableDeclarationKind::Var {
                    self.diags.error(
                        "IBX1005",
                        vdecl.span.start,
                        "`var` is forbidden in Ibex TS",
                        "Use block-scoped `let` or `const`.",
                        "Replace `var` with `let` or `const`.",
                    );
                }
                for d in &vdecl.declarations {
                    let BindingPattern::BindingIdentifier(id) = &d.id else {
                        self.diags.error(
                            "IBX1005",
                            d.span.start,
                            "Destructuring `let`/`const` is not supported in v0.1",
                            "Bind the struct to a local variable and read its fields.",
                            "Replace `const { x, y } = p` with `const x = p.x; const y = p.y;`.",
                        );
                        continue;
                    };
                    let name = id.name.to_string();
                    let sym = self.interner.intern(&name);
                    let declared = d
                        .type_annotation
                        .as_ref()
                        .map(|a| self.resolve_type(&a.type_annotation));
                    let Some(init_ast) = &d.init else {
                        self.diags.error(
                            "IBX1002",
                            d.span.start,
                            format!("Local variable `{name}` must have an initializer"),
                            "Definite initialization prevents uninitialized reads.",
                            format!("Initialize `{name}` at declaration (e.g. `let {name}: i32 = 0;`)."),
                        );
                        continue;
                    };
                    let init = self.check_expr(init_ast, declared, ctx);
                    let ty = declared.unwrap_or(init.ty);
                    if let Some(dt) = declared {
                        self.expect_type(dt, init.ty, d.span.start, "variable initializer");
                    }
                    let lid =
                        ctx.add_local(name, sym, ty, vdecl.kind == VariableDeclarationKind::Const, false);
                    out.push(Stmt::Let {
                        local: lid,
                        init,
                        span: d.span.start,
                    });
                }
            }
            Statement::IfStatement(ifs) => {
                // Support `if (u.kind === TAG)` narrowing on discriminated unions!
                let narrow = self.detect_union_tag_check(&ifs.test, ctx);
                let cond = self.check_expr(&ifs.test, Some(Ty::Bool), ctx);
                self.expect_type(Ty::Bool, cond.ty, ifs.test.span().start, "`if` condition");

                let mut then_body = Vec::new();
                ctx.push_scope();
                let prev_narrow = narrow.and_then(|(lid, uid, tag, sid)| {
                    ctx.narrowed.insert(lid, (uid, tag, sid))
                });
                self.check_stmt(&ifs.consequent, ctx, &mut then_body);
                if let Some((lid, _, _, _)) = narrow {
                    if let Some(prev) = prev_narrow {
                        ctx.narrowed.insert(lid, prev);
                    } else {
                        ctx.narrowed.remove(&lid);
                    }
                }
                ctx.pop_scope();

                let mut else_body = Vec::new();
                if let Some(alt) = &ifs.alternate {
                    ctx.push_scope();
                    self.check_stmt(alt, ctx, &mut else_body);
                    ctx.pop_scope();
                }
                out.push(Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    span: ifs.span.start,
                });
            }
            Statement::WhileStatement(w) => {
                let req = self.req_for_span(w.span.start);
                let cond = self.check_expr(&w.test, Some(Ty::Bool), ctx);
                self.expect_type(Ty::Bool, cond.ty, w.test.span().start, "`while` condition");
                let mut body = Vec::new();
                ctx.loop_depth += 1;
                ctx.push_scope();
                self.check_stmt(&w.body, ctx, &mut body);
                ctx.pop_scope();
                ctx.loop_depth -= 1;
                out.push(Stmt::While {
                    cond,
                    body,
                    req,
                    span: w.span.start,
                });
            }
            Statement::ForStatement(for_s) => {
                self.check_for_stmt(for_s, ctx, out);
            }
            Statement::SwitchStatement(sw) => {
                self.check_switch_stmt(sw, ctx, out);
            }
            Statement::ReturnStatement(ret) => {
                let value = if let Some(arg) = &ret.argument {
                    let e = self.check_expr(arg, Some(ctx.ret_ty), ctx);
                    self.expect_type(ctx.ret_ty, e.ty, ret.span.start, "`return` value");
                    Some(e)
                } else {
                    if ctx.ret_ty != Ty::Void && ctx.ret_ty != Ty::Error {
                        self.expect_type(ctx.ret_ty, Ty::Void, ret.span.start, "`return` value");
                    }
                    None
                };
                out.push(Stmt::Return {
                    value,
                    span: ret.span.start,
                });
            }
            Statement::BreakStatement(b) => {
                out.push(Stmt::Break { span: b.span.start });
            }
            Statement::ContinueStatement(c) => {
                if ctx.loop_depth == 0 {
                    self.diags.error(
                        "IBX1005",
                        c.span.start,
                        "`continue` outside of a loop",
                        "`continue` is only valid inside `for` or `while` loops.",
                        "Remove or move `continue` inside a loop.",
                    );
                }
                out.push(Stmt::Continue { span: c.span.start });
            }
            Statement::ExpressionStatement(es) => {
                self.check_expr_stmt(&es.expression, ctx, out);
            }
            Statement::EmptyStatement(_) => {}
            Statement::TryStatement(t) => {
                self.diags.error(
                    "IBX1005",
                    t.span.start,
                    "`try`/`catch` is outside the v0.1 zero-runtime Ibex TS kernel core",
                    "Exceptions require unwind tables and inhibit register allocation across loops.",
                    "Return an explicit tagged `Value` union (`{ kind: 0, value } | { kind: 1, code }`) for error handling.",
                );
            }
            other => {
                self.diags.error(
                    "IBX1005",
                    other.span().start,
                    "Unsupported statement in `.ibx.ts` v0.1",
                    "Admitted statements: `let`/`const`, assignments, `if`/`else`, `for`, `while`, `switch`, `return`, `break`, `continue`.",
                    "Rewrite using standard structured control flow (`for`/`while`/`if`/`switch`).",
                );
            }
        }
    }

    fn check_for_stmt(&mut self, f: &ForStatement<'_>, ctx: &mut FnCtx, out: &mut Vec<Stmt>) {
        let req = self.req_for_span(f.span.start);
        // Attempt canonical counted-for match: `for (let i[: i32|u32] = init; i < lim; i++ | i += k)`
        if let Some(counted) = self.try_lower_counted_for(f, req, ctx) {
            out.push(Stmt::ForCounted(counted));
            return;
        }
        // Fallback: lower general `for (init; test; update) body` into block + `while`.
        ctx.push_scope();
        if let Some(init) = &f.init {
            match init {
                ForStatementInit::VariableDeclaration(vd) => {
                    // Reuse variable declaration handling via inline check.
                    if vd.kind == VariableDeclarationKind::Var {
                        self.diags.error(
                            "IBX1005",
                            vd.span.start,
                            "`var` is forbidden in `for` loop",
                            "Use `let`.",
                            "Replace `var` with `let`.",
                        );
                    }
                    for d in &vd.declarations {
                        if let (BindingPattern::BindingIdentifier(id), Some(init_ast)) = (&d.id, &d.init) {
                            let name = id.name.to_string();
                            let sym = self.interner.intern(&name);
                            let declared = d
                                .type_annotation
                                .as_ref()
                                .map(|a| self.resolve_type(&a.type_annotation));
                            let hint = declared.or_else(|| is_integer_literal(init_ast).then_some(Ty::I32));
                            let init_e = self.check_expr(init_ast, hint, ctx);
                            let ty = declared.unwrap_or(init_e.ty);
                            if let Some(dt) = declared {
                                self.expect_type(dt, init_e.ty, d.span.start, "`for` initializer");
                            }
                            let lid = ctx.add_local(name, sym, ty, false, false);
                            out.push(Stmt::Let {
                                local: lid,
                                init: init_e,
                                span: d.span.start,
                            });
                        }
                    }
                }
                init_expr => {
                    if let Some(e) = init_expr.as_expression() {
                        self.check_expr_stmt(e, ctx, out);
                    }
                }
            }
        }
        let cond = match &f.test {
            Some(t) => {
                let e = self.check_expr(t, Some(Ty::Bool), ctx);
                self.expect_type(Ty::Bool, e.ty, t.span().start, "`for` condition");
                e
            }
            None => Expr {
                ty: Ty::Bool,
                span: f.span.start,
                kind: ExprKind::LitBool(true),
            },
        };
        let mut body = Vec::new();
        ctx.loop_depth += 1;
        self.check_stmt(&f.body, ctx, &mut body);
        let mut upd_stmts = Vec::new();
        if let Some(upd) = &f.update {
            self.check_expr_stmt(upd, ctx, &mut upd_stmts);
        }
        ctx.loop_depth -= 1;
        ctx.pop_scope();
        if !upd_stmts.is_empty() {
            // Preserve JS/C `for` semantics: every `continue` targeting THIS loop runs `update` first!
            rewrite_continues_with_update(&mut body, &upd_stmts);
            body.extend(upd_stmts);
        }
        out.push(Stmt::While {
            cond,
            body,
            req,
            span: f.span.start,
        });
    }

    fn try_lower_counted_for(
        &mut self,
        f: &ForStatement<'_>,
        req: CertReq,
        ctx: &mut FnCtx,
    ) -> Option<CountedFor> {
        let Some(ForStatementInit::VariableDeclaration(vd)) = &f.init else {
            return None;
        };
        if vd.kind != VariableDeclarationKind::Let || vd.declarations.len() != 1 {
            return None;
        }
        let decl = &vd.declarations[0];
        let BindingPattern::BindingIdentifier(iv_id) = &decl.id else {
            return None;
        };
        let init_ast = decl.init.as_ref()?;
        let test_ast = f.test.as_ref()?;
        let upd_ast = f.update.as_ref()?;

        let Expression::BinaryExpression(test_bin) = test_ast else {
            return None;
        };
        let (inclusive, downward) = match test_bin.operator {
            BinaryOperator::LessThan => (false, false),
            BinaryOperator::LessEqualThan => (true, false),
            BinaryOperator::GreaterThan => (false, true),
            BinaryOperator::GreaterEqualThan => (true, true),
            _ => return None,
        };
        let Expression::Identifier(lhs_id) = &test_bin.left else {
            return None;
        };
        if lhs_id.name != iv_id.name {
            return None;
        }
        let step = if !downward {
            match upd_ast {
                Expression::UpdateExpression(u) if u.operator == UpdateOperator::Increment => {
                    match &u.argument {
                        SimpleAssignmentTarget::AssignmentTargetIdentifier(id)
                            if id.name == iv_id.name =>
                        {
                            1i32
                        }
                        _ => return None,
                    }
                }
                Expression::AssignmentExpression(a)
                    if a.operator == AssignmentOperator::Addition =>
                {
                    match (&a.left, &a.right) {
                        (
                            AssignmentTarget::AssignmentTargetIdentifier(id),
                            Expression::NumericLiteral(n),
                        ) if id.name == iv_id.name
                            && n.value.fract() == 0.0
                            && n.value >= 1.0
                            && n.value <= 1024.0 =>
                        {
                            n.value as i32
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            }
        } else {
            match upd_ast {
                Expression::UpdateExpression(u) if u.operator == UpdateOperator::Decrement => {
                    match &u.argument {
                        SimpleAssignmentTarget::AssignmentTargetIdentifier(id)
                            if id.name == iv_id.name =>
                        {
                            -1i32
                        }
                        _ => return None,
                    }
                }
                Expression::AssignmentExpression(a)
                    if a.operator == AssignmentOperator::Subtraction =>
                {
                    match (&a.left, &a.right) {
                        (
                            AssignmentTarget::AssignmentTargetIdentifier(id),
                            Expression::NumericLiteral(n),
                        ) if id.name == iv_id.name
                            && n.value.fract() == 0.0
                            && n.value >= 1.0
                            && n.value <= 1024.0 =>
                        {
                            -(n.value as i32)
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            }
        };

        // Determine iv type: downward loops require signed `i32` (never unsigned underflow).
        let declared_ty = decl
            .type_annotation
            .as_ref()
            .map(|a| self.resolve_type(&a.type_annotation));
        let iv_ty = match declared_ty {
            Some(Ty::I32) => Ty::I32,
            Some(Ty::U32) if !downward => Ty::U32,
            Some(_) => return None,
            None => {
                if downward || is_integer_literal(init_ast) {
                    Ty::I32
                } else {
                    return None;
                }
            }
        };

        let init = self.check_expr(init_ast, Some(iv_ty), ctx);
        self.expect_type(iv_ty, init.ty, init_ast.span().start, "counted `for` init");

        // Evaluate limit expression (accepting `.length` u32 cleanly against i32 counter!).
        let mut limit = self.check_expr(&test_bin.right, Some(iv_ty), ctx);
        let limit_buf = match &limit.kind {
            ExprKind::LengthGet { buf } => match &buf.kind {
                ExprKind::Local(lid) => Some(BufRef::Local(*lid)),
                ExprKind::Global(gid) => Some(BufRef::Global(*gid)),
                _ => None,
            },
            _ => None,
        };
        if iv_ty == Ty::I32 && limit.ty == Ty::U32 {
            // Length is u32; cast to i32 safely for loop bound comparison (checked in pre-loop guard).
            let span = limit.span;
            limit = Expr {
                ty: Ty::I32,
                span,
                kind: ExprKind::Cast {
                    to: Ty::I32,
                    arg: Box::new(limit),
                },
            };
        } else {
            self.expect_type(iv_ty, limit.ty, test_bin.right.span().start, "counted `for` limit");
        }

        let iv_name = iv_id.name.to_string();
        let iv_sym = self.interner.intern(&iv_name);
        // Semantic correspondence: counted-`for` snapshots `limit` once at loop entry.
        // If the AST body mutates any identifier referenced by `limit` (or `iv`), fall back to `While`
        // BEFORE checking `f.body` (zero duplicate diagnostics) so compiled C11 and TypeScript agree 100%!
        let mut lim_names: HashSet<String> = HashSet::default();
        collect_ast_expr_idents(&test_bin.right, &mut lim_names);
        lim_names.insert(iv_name.clone());
        if ast_stmt_mutates_any(&f.body, &lim_names) {
            return None;
        }
        ctx.push_scope();
        let iv = ctx.add_local(iv_name, iv_sym, iv_ty, false, false);
        let mut body = Vec::new();
        ctx.loop_depth += 1;
        self.check_stmt(&f.body, ctx, &mut body);
        ctx.loop_depth -= 1;
        ctx.pop_scope();

        Some(CountedFor {
            iv,
            iv_ty,
            init,
            limit,
            limit_buf,
            inclusive,
            step,
            body,
            req,
            cert: LoopCert::default(),
            span: f.span.start,
        })
    }

    fn check_switch_stmt(&mut self, sw: &SwitchStatement<'_>, ctx: &mut FnCtx, out: &mut Vec<Stmt>) {
        // Check for discriminated union `switch (u.kind)`!
        if let Expression::StaticMemberExpression(m) = &sw.discriminant
            && m.property.name == "kind"
                && let Expression::Identifier(id) = &m.object
                    && let Some(sym) = self.interner.get(id.name.as_str())
                        && let Some(lid) = ctx.lookup(sym)
                            && let Ty::Union(uid) = ctx.local(lid).ty {
                                self.check_union_switch(sw, lid, uid, ctx, out);
                                return;
                            }

        // Ordinary integer `switch (expr)`.
        let disc = self.check_expr(&sw.discriminant, Some(Ty::I32), ctx);
        if !disc.ty.is_int() && disc.ty != Ty::Error {
            self.diags.error(
                "IBX1003",
                sw.discriminant.span().start,
                format!("`switch` discriminant must be `i32`/`u32` or `<union>.kind`, found `{}`", disc.ty.display(&self.types)),
                "Ibex TS lowers `switch` to dense C integer jump tables.",
                "Switch on an `i32`/`u32` expression or a discriminated union's `.kind` tag.",
            );
        }
        let mut arms = Vec::new();
        let mut default_body = Vec::new();
        let n_cases = sw.cases.len();
        for (idx, case) in sw.cases.iter().enumerate() {
            ctx.push_scope();
            let mut body = Vec::new();
            for s in &case.consequent {
                self.check_stmt(s, ctx, &mut body);
            }
            ctx.pop_scope();
            let is_last = idx + 1 == n_cases;
            if let Some(test) = &case.test {
                if !body.is_empty() && !is_last && !stmts_end_with_terminator(&body) {
                    self.diags.error(
                        "IBX1011",
                        case.span.start,
                        "Implicit fallthrough in non-empty `switch` case is forbidden",
                        "Matches TypeScript `noFallthroughCasesInSwitch` and prevents accidental cross-case execution.",
                        "End this `case` with `break;`, `return`, or `continue;`.",
                    );
                }
                let const_val = extract_const_i32_expr(test).or_else(|| {
                    if let Expression::Identifier(id) = test
                        && let Some(sym) = self.interner.get(id.name.as_str())
                    {
                        self.const_i32_globals.get(&sym).copied()
                    } else {
                        None
                    }
                });
                if let Some(v) = const_val {
                    arms.push((v, body));
                } else {
                    self.diags.error(
                        "IBX1005",
                        test.span().start,
                        "`switch` case labels must be integer literals or `const i32` globals",
                        "C `switch` requires compile-time integer constants.",
                        "Use a literal integer or a top-level `const OP: i32 = ...`.",
                    );
                }
            } else {
                if !is_last {
                    self.diags.error(
                        "IBX1005",
                        case.span.start,
                        "`default:` clause in `switch` must appear last",
                        "Reordering a middle `default:` changes fallthrough behavior relative to TypeScript.",
                        "Move `default:` to the end of the `switch` statement.",
                    );
                }
                default_body = body;
            }
        }
        out.push(Stmt::SwitchInt {
            scrutinee: disc,
            arms,
            default_body,
            span: sw.span.start,
        });
    }

    fn check_union_switch(
        &mut self,
        sw: &SwitchStatement<'_>,
        lid: LocalId,
        uid: UnionId,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) {
        let mut arms = Vec::new();
        let mut default_body = Vec::new();
        let mut covered = HashSet::default();
        let mut has_default = false;

        let n_cases = sw.cases.len();
        for (idx, case) in sw.cases.iter().enumerate() {
            let is_last = idx + 1 == n_cases;
            if let Some(test) = &case.test {
                let tag_opt = extract_const_i32_expr(test).or_else(|| {
                    if let Expression::Identifier(id) = test
                        && let Some(sym) = self.interner.get(id.name.as_str())
                    {
                        self.const_i32_globals.get(&sym).copied()
                    } else {
                        None
                    }
                });
                let Some(tag) = tag_opt else {
                    self.diags.error(
                        "IBX1005",
                        test.span().start,
                        "Union `switch` case must be an integer `kind` literal or `const i32` global",
                        "Union arms are discriminated by compile-time tags.",
                        "Match one of the union's declared `kind` values (e.g. `case 0:`).",
                    );
                    continue;
                };
                let Some(arm_sid) = self.types.union_def(uid).find_arm(tag).map(|a| a.struct_id) else {
                    self.diags.error(
                        "IBX1009",
                        test.span().start,
                        format!("Union `{}` has no arm with `kind: {tag}`", self.types.union_def(uid).name),
                        "Every case tag must correspond to a declared union variant.",
                        "Check the `kind` values declared on this union.",
                    );
                    continue;
                };
                covered.insert(tag);
                ctx.push_scope();
                let prev = ctx.narrowed.insert(lid, (uid, tag, arm_sid));
                let mut body = Vec::new();
                for s in &case.consequent {
                    self.check_stmt(s, ctx, &mut body);
                }
                if let Some(p) = prev {
                    ctx.narrowed.insert(lid, p);
                } else {
                    ctx.narrowed.remove(&lid);
                }
                ctx.pop_scope();
                // Soundness: union `switch` narrows each case to a distinct union variant, so falling
                // through into the next case would execute arm-B field reads on an arm-A value!
                if !is_last && !stmts_end_with_terminator(&body) {
                    self.diags.error(
                        "IBX1011",
                        case.span.start,
                        "Fallthrough in discriminated union `switch` case is forbidden for type soundness",
                        "Each union `case` narrows the scrutinee to a distinct variant layout; falling through reads wrong union fields.",
                        "End this `case` with `break;`, `return`, or `continue;`.",
                    );
                }
                arms.push(UnionSwitchArm {
                    tag,
                    struct_id: arm_sid,
                    body,
                });
            } else {
                if !is_last {
                    self.diags.error(
                        "IBX1005",
                        case.span.start,
                        "`default:` clause in union `switch` must appear last",
                        "Reordering a middle `default:` changes fallthrough behavior relative to TypeScript.",
                        "Move `default:` to the end of the `switch` statement.",
                    );
                }
                has_default = true;
                ctx.push_scope();
                for s in &case.consequent {
                    self.check_stmt(s, ctx, &mut default_body);
                }
                ctx.pop_scope();
            }
        }

        if !has_default {
            let missing: Vec<String> = self
                .types
                .union_def(uid)
                .arms
                .iter()
                .filter(|a| !covered.contains(&a.tag))
                .map(|a| a.tag.to_string())
                .collect();
            if !missing.is_empty() {
                self.diags.error(
                    "IBX1011",
                    sw.span.start,
                    format!(
                        "Non-exhaustive `switch` on union `{}`: missing `kind` case(s) {}",
                        self.types.union_def(uid).name,
                        missing.join(", ")
                    ),
                    "Exhaustive union matching ensures every variant is statically handled with no missing fallthrough.",
                    format!("Add `case {}:` or a `default:` arm.", missing[0]),
                );
            }
        }

        out.push(Stmt::SwitchUnion {
            scrutinee: lid,
            union_id: uid,
            arms,
            default_body,
            span: sw.span.start,
        });
    }

    fn detect_union_tag_check(
        &self,
        expr: &Expression<'_>,
        ctx: &FnCtx,
    ) -> Option<(LocalId, UnionId, i32, StructId)> {
        let Expression::BinaryExpression(b) = expr else {
            return None;
        };
        if b.operator != BinaryOperator::StrictEquality {
            return None;
        }
        let (member_expr, tag_expr) = match (&b.left, &b.right) {
            (Expression::StaticMemberExpression(m), r) => (m, r),
            (l, Expression::StaticMemberExpression(m)) => (m, l),
            _ => return None,
        };
        if member_expr.property.name != "kind" {
            return None;
        }
        let Expression::Identifier(id) = &member_expr.object else {
            return None;
        };
        let sym = self.interner.get(id.name.as_str())?;
        let lid = ctx.lookup(sym)?;
        let Ty::Union(uid) = ctx.local(lid).ty else {
            return None;
        };
        let tag = extract_const_i32_expr(tag_expr)?;
        let arm = self.types.union_def(uid).find_arm(tag)?;
        Some((lid, uid, tag, arm.struct_id))
    }
}

fn stmts_end_with_terminator(stmts: &[Stmt]) -> bool {
    let Some(last) = stmts.last() else {
        return false;
    };
    match last {
        Stmt::Break { .. } | Stmt::Continue { .. } | Stmt::Return { .. } => true,
        Stmt::If {
            then_body,
            else_body,
            ..
        } => {
            !else_body.is_empty()
                && stmts_end_with_terminator(then_body)
                && stmts_end_with_terminator(else_body)
        }
        _ => false,
    }
}

/// Insert `update` before every `continue` targeting the enclosing fallback `for` loop (not inner loops).
fn rewrite_continues_with_update(stmts: &mut Vec<Stmt>, upd: &[Stmt]) {
    let mut out = Vec::with_capacity(stmts.len());
    for mut s in std::mem::take(stmts) {
        match &mut s {
            Stmt::Continue { .. } => {
                out.extend(upd.iter().cloned());
                out.push(s);
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                rewrite_continues_with_update(then_body, upd);
                rewrite_continues_with_update(else_body, upd);
                out.push(s);
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    rewrite_continues_with_update(&mut a.body, upd);
                }
                rewrite_continues_with_update(default_body, upd);
                out.push(s);
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    rewrite_continues_with_update(b, upd);
                }
                rewrite_continues_with_update(default_body, upd);
                out.push(s);
            }
            // Do NOT descend into nested loops: their `continue` targets the inner loop!
            Stmt::ForCounted(_) | Stmt::While { .. } => out.push(s),
            _ => out.push(s),
        }
    }
    *stmts = out;
}

fn collect_ast_expr_idents(e: &Expression<'_>, out: &mut HashSet<String>) {
    match e {
        Expression::Identifier(id) => {
            out.insert(id.name.to_string());
        }
        Expression::ParenthesizedExpression(p) => collect_ast_expr_idents(&p.expression, out),
        Expression::UnaryExpression(u) => collect_ast_expr_idents(&u.argument, out),
        Expression::BinaryExpression(b) => {
            collect_ast_expr_idents(&b.left, out);
            collect_ast_expr_idents(&b.right, out);
        }
        Expression::StaticMemberExpression(m) => collect_ast_expr_idents(&m.object, out),
        Expression::ComputedMemberExpression(m) => {
            collect_ast_expr_idents(&m.object, out);
            collect_ast_expr_idents(&m.expression, out);
        }
        Expression::CallExpression(c) => {
            for a in &c.arguments {
                if let Some(ae) = a.as_expression() {
                    collect_ast_expr_idents(ae, out);
                }
            }
        }
        _ => {}
    }
}

fn ast_stmt_mutates_any(stmt: &Statement<'_>, names: &HashSet<String>) -> bool {
    match stmt {
        Statement::BlockStatement(b) => b.body.iter().any(|s| ast_stmt_mutates_any(s, names)),
        Statement::IfStatement(i) => {
            ast_stmt_mutates_any(&i.consequent, names)
                || i.alternate
                    .as_ref()
                    .is_some_and(|a| ast_stmt_mutates_any(a, names))
        }
        Statement::WhileStatement(w) => ast_stmt_mutates_any(&w.body, names),
        Statement::ForStatement(f) => ast_stmt_mutates_any(&f.body, names),
        Statement::SwitchStatement(sw) => sw
            .cases
            .iter()
            .any(|c| c.consequent.iter().any(|s| ast_stmt_mutates_any(s, names))),
        Statement::ExpressionStatement(es) => ast_expr_mutates_any(&es.expression, names),
        Statement::VariableDeclaration(vd) => vd.declarations.iter().any(|d| {
            d.init
                .as_ref()
                .is_some_and(|e| ast_expr_mutates_any(e, names))
        }),
        Statement::ReturnStatement(r) => r
            .argument
            .as_ref()
            .is_some_and(|e| ast_expr_mutates_any(e, names)),
        _ => false,
    }
}

fn ast_expr_mutates_any(e: &Expression<'_>, names: &HashSet<String>) -> bool {
    match e {
        Expression::AssignmentExpression(a) => {
            let lhs_hit = matches!(
                &a.left,
                AssignmentTarget::AssignmentTargetIdentifier(id) if names.contains(id.name.as_str())
            );
            lhs_hit || ast_expr_mutates_any(&a.right, names)
        }
        Expression::UpdateExpression(u) => matches!(
            &u.argument,
            SimpleAssignmentTarget::AssignmentTargetIdentifier(id) if names.contains(id.name.as_str())
        ),
        Expression::CallExpression(c) => {
            let push_hit = matches!(
                &c.callee,
                Expression::StaticMemberExpression(m)
                    if m.property.name == "push"
                        && matches!(&m.object, Expression::Identifier(id) if names.contains(id.name.as_str()))
            );
            push_hit
                || c.arguments
                    .iter()
                    .any(|a| a.as_expression().is_some_and(|ae| ast_expr_mutates_any(ae, names)))
        }
        Expression::ParenthesizedExpression(p) => ast_expr_mutates_any(&p.expression, names),
        Expression::BinaryExpression(b) => {
            ast_expr_mutates_any(&b.left, names) || ast_expr_mutates_any(&b.right, names)
        }
        Expression::LogicalExpression(l) => {
            ast_expr_mutates_any(&l.left, names) || ast_expr_mutates_any(&l.right, names)
        }
        Expression::ConditionalExpression(c) => {
            ast_expr_mutates_any(&c.test, names)
                || ast_expr_mutates_any(&c.consequent, names)
                || ast_expr_mutates_any(&c.alternate, names)
        }
        _ => false,
    }
}
