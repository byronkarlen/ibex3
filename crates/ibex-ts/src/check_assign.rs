//! Assignment and update statement lowering for Ibex TS (split from `check_expr.rs`).

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::check::{Binding, Checker, FnCtx};
use crate::check_expr::is_print_call;
use crate::ir::*;
use crate::types::*;

impl Checker {
    pub(crate) fn check_expr_stmt(
        &mut self,
        expr: &Expression<'_>,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) {
        match expr {
            Expression::AssignmentExpression(a) => {
                self.check_assign_stmt(a, ctx, out);
            }
            Expression::UpdateExpression(u) => {
                self.check_update_stmt(u, ctx, out);
            }
            Expression::CallExpression(c) => {
                // `console.log(...)` / `print(...)`
                if is_print_call(&c.callee) {
                    let mut args = Vec::with_capacity(c.arguments.len());
                    for a in &c.arguments {
                        if let Some(ae) = a.as_expression() {
                            args.push(self.check_expr(ae, None, ctx));
                        }
                    }
                    out.push(Stmt::Print {
                        args,
                        span: c.span.start,
                    });
                    return;
                }
                if self.try_check_contract_stmt(c, ctx, out) {
                    return;
                }
                if self.try_check_binary_write_stmt(c, ctx, out) {
                    return;
                }
                if self.try_check_simd_store_stmt(c, ctx, out) {
                    return;
                }
                if self.try_check_sha256_compress_stmt(c, ctx, out) {
                    return;
                }
                if self.try_check_va_set_stmt(expr, ctx, out) {
                    return;
                }
                if self.try_check_struct_view_set_stmt(c, ctx, out) {
                    return;
                }
                let e = self.check_call_expr(c, None, ctx);
                out.push(Stmt::ExprStmt {
                    expr: e,
                    span: c.span.start,
                });
            }
            Expression::TaggedTemplateExpression(_) => {
                if let Some(fe) = self.try_lower_tagged_fmt_stmt(expr, None, ctx, out) {
                    if fe.ty != Ty::Error {
                        // Statements already emitted into `out`.
                    }
                    return;
                }
                let e = self.check_expr(expr, None, ctx);
                out.push(Stmt::ExprStmt {
                    expr: e,
                    span: expr.span().start,
                });
            }
            other => {
                let e = self.check_expr(other, None, ctx);
                out.push(Stmt::ExprStmt {
                    expr: e,
                    span: other.span().start,
                });
            }
        }
    }

    fn check_assign_stmt(
        &mut self,
        a: &AssignmentExpression<'_>,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) {
        let compound_op = match a.operator {
            AssignmentOperator::Assign => None,
            AssignmentOperator::Addition => Some(BinOp::Add),
            AssignmentOperator::Subtraction => Some(BinOp::Sub),
            AssignmentOperator::Multiplication => Some(BinOp::Mul),
            AssignmentOperator::Division => Some(BinOp::Div),
            AssignmentOperator::Remainder => Some(BinOp::Mod),
            AssignmentOperator::BitwiseAnd => Some(BinOp::BitAnd),
            AssignmentOperator::BitwiseOR => Some(BinOp::BitOr),
            AssignmentOperator::BitwiseXOR => Some(BinOp::BitXor),
            AssignmentOperator::ShiftLeft => Some(BinOp::Shl),
            AssignmentOperator::ShiftRight => Some(BinOp::Shr),
            AssignmentOperator::ShiftRightZeroFill => Some(BinOp::UShr),
            _ => {
                self.diags.error(
                    "IBX1005",
                    a.span.start,
                    "Unsupported assignment operator in v0.1",
                    "Use standard `=`, `+=`, `-=`, `*=`, `/=`, `&=`, `|=`, `^=`, `<<=`, `>>=`, `>>>=`.",
                    "Rewrite using an explicit binary assignment.",
                );
                return;
            }
        };

        match &a.left {
            AssignmentTarget::AssignmentTargetIdentifier(id) => {
                let Some(sym) = self.interner.get(id.name.as_str()) else {
                    self.diags.error(
                        "IBX1009",
                        id.span.start,
                        format!("Assignment to undeclared variable `{}`", id.name),
                        "All variables must be declared before use.",
                        format!("Declare `let {}` before assigning to it.", id.name),
                    );
                    return;
                };
                if ctx.lookup_bundle(sym).is_some() {
                    self.diags.error(
                        "IBX1160",
                        id.span.start,
                        format!("Cannot reassign `ViewBundle` binding `{}`", id.name),
                        "`ViewBundle<T>` handles are compile-time SROA views and cannot be rebound (`LLP 0020.021 §2.2`).",
                        "Mutate elements inside the bundle's writable views instead of reassigning the bundle.",
                    );
                    return;
                }
                if ctx.lookup_arena(sym).is_some() {
                    self.diags.error(
                        "IBX1162",
                        id.span.start,
                        format!("Cannot reassign `BumpArena` handle `{}`", id.name),
                        "`BumpArena` handles are non-escaping compile-time cursor bindings (`LLP 0020.021 §3.3`).",
                        "Carve slices using `arenaAlloc(...)` without reassigning the arena handle.",
                    );
                    return;
                }
                let Some((binding, lhs_ty, is_const)) = self.lookup_binding(sym, ctx) else {
                    if self.capture_env.as_ref().is_some_and(|ce| ce.outer_locals.contains_key(&sym)) {
                        self.diags.error(
                            "IBX1019",
                            id.span.start,
                            format!("Callback cannot mutate captured outer binding `{}`", id.name),
                            "Downward capturing callbacks in Ibex TS are strictly read-only (`LLP 0020.009 M1.3`).",
                            "Use a `for` loop or return a value from the callback instead of mutating outer variables.",
                        );
                        return;
                    }
                    self.diags.error(
                        "IBX1009",
                        id.span.start,
                        format!("Assignment to undeclared variable `{}`", id.name),
                        "All variables must be declared before use.",
                        format!("Declare `let {}` before assigning to it.", id.name),
                    );
                    return;
                };
                if let Binding::Local(lid) = binding
                    && ctx.locals[lid.0 as usize].is_capture
                {
                    self.diags.error(
                        "IBX1019",
                        id.span.start,
                        format!("Callback cannot mutate captured outer binding `{}`", id.name),
                        "Downward capturing callbacks in Ibex TS are strictly read-only (`LLP 0020.009 M1.3`).",
                        "Use a `for` loop or return a value from the callback instead of mutating outer variables.",
                    );
                    return;
                }
                if is_const {
                    self.diags.error(
                        "IBX1008",
                        id.span.start,
                        format!("Cannot reassign `const` binding `{}`", id.name),
                        "`const` bindings are immutable.",
                        "Declare the variable with `let` if it needs to be mutated.",
                    );
                    return;
                }
                let Binding::Local(lid) = binding else {
                    self.diags.error(
                        "IBX1008",
                        id.span.start,
                        format!("Mutating top-level scalar global `{}` is forbidden in v0.1", id.name),
                        "Pure kernels take state via parameters or typed buffers for thread-safety and determinism.",
                        "Pass mutable state via a function parameter or `TypedArray`.",
                    );
                    return;
                };
                if ctx.arena_owned_bufs.contains(&lid) {
                    self.diags.error(
                        "IBX1162",
                        id.span.start,
                        format!("Cannot reassign `BumpArena`-owned backing buffer `{}`", id.name),
                        "Rebinding an arena's backing buffer breaks slice ownership (`LLP 0020.021 §3.3`).",
                        "Leave the backing buffer parameter bound while the arena is in scope.",
                    );
                    return;
                }
                let rhs = if compound_op.is_none()
                    && let Some(fe) = self.try_lower_tagged_fmt_stmt(&a.right, Some(lid), ctx, out)
                {
                    fe
                } else {
                    self.check_expr(&a.right, Some(lhs_ty), ctx)
                };
                let lhs_brand = ctx.local_brands.get(&lid).copied();
                let rhs_brand = self.infer_expr_brand(&rhs, ctx);
                let value = if let Some(op) = compound_op {
                    self.expect_brand(None, lhs_brand, lhs_ty, a.span.start, "compound assignment");
                    self.expect_brand(None, rhs_brand, lhs_ty, a.span.start, "compound assignment");
                    self.check_bin_op(
                        op,
                        Expr::branded(lhs_ty, id.span.start, ExprKind::Local(lid), lhs_brand),
                        rhs,
                        a.span.start,
                        ctx.in_spec,
                    )
                } else {
                    self.expect_brand(lhs_brand, rhs_brand, lhs_ty, a.span.start, "assignment");
                    self.expect_type(lhs_ty, rhs.ty, a.span.start, "assignment");
                    rhs
                };
                self.check_va_assign_ownership(lid, lhs_ty, &value, a.span.start, ctx);
                ctx.narrowed.remove(&lid);
                if !matches!(value.kind, ExprKind::Local(src) if src == lid) {
                    out.push(Stmt::Assign {
                        local: lid,
                        value,
                        span: a.span.start,
                    });
                }
            }
            AssignmentTarget::ComputedMemberExpression(m) => {
                let buf = self.check_expr(&m.object, None, ctx);
                if matches!(&buf.kind, ExprKind::Local(l) if ctx.locals[l.0 as usize].is_capture) {
                    self.diags.error(
                        "IBX1019",
                        m.span.start,
                        "Callback cannot mutate captured outer buffer",
                        "Captured outer buffers are lifted as read-only `In<T>` views (`LLP 0020.009 M1.3`).",
                        "Pass writable output buffers as explicit parameters to the higher-order helper.",
                    );
                    return;
                }
                if self.is_readonly_buf(&buf, ctx) {
                    self.diags.error(
                        "IBX1040",
                        m.span.start,
                        "Cannot mutate read-only (`Readonly<T>` / `In<T>` / `ConstTable`) buffer",
                        "FDAVS forbids mutating read-only buffers so frames are syntactically determined by parameter modes (LLP 0020.005 G5).",
                        "Pass an `Out<T>` or `InOut<T>` mutable buffer parameter instead.",
                    );
                    return;
                }
                let elem_ty = match buf.ty {
                    Ty::TypedArray(k) => k.elem_ty(),
                    Ty::ValueArray(elem) => elem.ty(),
                    Ty::FixedArray(_, _) => {
                        self.diags.error(
                            "IBX1082",
                            m.span.start,
                            format!("Cannot mutate immutable `{}` element", buf.ty.display(&self.types)),
                            "`FixedArray<T, N>` is strictly immutable by value (`LLP 0020.014 §2.3`).",
                            "Use a stack-promoted `const scratch = new TypedArray(N)` for local mutable fixed-size scratch arrays.",
                        );
                        return;
                    }
                    Ty::SlabView(_) | Ty::BytesView => {
                        self.diags.error(
                            "IBX1008",
                            m.span.start,
                            format!("Cannot write into read-only `{}`", buf.ty.display(&self.types)),
                            "`SlabView<T>` and `BytesView` are immutable zero-copy borrows (LLP 0007).",
                            "Write outputs to an exclusive `TypedArray` or `ValueArray<T>` buffer.",
                        );
                        return;
                    }
                    Ty::Error => return,
                    other => {
                        self.diags.error(
                            "IBX1005",
                            m.span.start,
                            format!("Cannot index-assign into `{}`", other.display(&self.types)),
                            "Only `TypedArray` and `ValueArray<T>` support indexed writes.",
                            "Use a `Float64Array`, `Int32Array`, `Uint32Array`, `Uint8Array`, or `ValueArray<T>`.",
                        );
                        return;
                    }
                };
                let idx = self.check_index_expr(&m.expression, ctx);
                let rhs = self.check_expr(&a.right, Some(elem_ty), ctx);
                let value = if let Some(op) = compound_op {
                    let cur = Expr {
                        ty: elem_ty,
                        span: m.span.start,
                        brand: None,
                        kind: ExprKind::IndexGet {
                            buf: Box::new(buf.clone()),
                            index: Box::new(idx.clone()),
                            unchecked: false,
                        },
                    };
                    self.expect_brand(
                        None,
                        self.infer_expr_brand(&rhs, ctx),
                        elem_ty,
                        a.span.start,
                        "element assignment",
                    );
                    self.check_bin_op(op, cur, rhs, a.span.start, ctx.in_spec)
                } else {
                    self.expect_type(elem_ty, rhs.ty, a.span.start, "element assignment");
                    self.expect_brand(
                        None,
                        self.infer_expr_brand(&rhs, ctx),
                        elem_ty,
                        a.span.start,
                        "element assignment",
                    );
                    rhs
                };
                out.push(Stmt::IndexAssign {
                    buf,
                    index: idx,
                    value,
                    unchecked: false,
                    span: a.span.start,
                });
            }
            AssignmentTarget::StaticMemberExpression(m) => {
                if self.try_check_struct_view_assign_stmt(m, compound_op, &a.right, a.span.start, ctx, out) {
                    return;
                }
                if self.try_resolve_bundle_member_expr(m, ctx).is_some() {
                    self.diags.error(
                        "IBX1160",
                        m.span.start,
                        format!("Cannot reassign `readonly` field `.{}` of `ViewBundle<T>`", m.property.name),
                        "`ViewBundle<T>` field bindings are strictly immutable (`LLP 0020.021 §2.2`).",
                        "Mutate elements inside the view (e.g. `st.keys[i] = v`) rather than reassigning `st.keys`.",
                    );
                    return;
                }
                self.diags.error(
                    "IBX1008",
                    m.span.start,
                    format!("Cannot mutate field `.{}` on immutable `Value<T>` record", m.property.name),
                    "`Value<T>` records are deeply immutable PODs so they can live in registers and `#[repr(C)]` arrays without aliasing bugs.",
                    "Construct a new record `{ ... }` and assign the whole value (e.g. `arr[i] = { x: newX, y: p.y }`).",
                );
            }
            _ => {
                self.diags.error(
                    "IBX1005",
                    a.span.start,
                    "Unsupported assignment target in v0.1",
                    "Assign only to local variables or `TypedArray` / `ValueArray<T>` elements.",
                    "Assign to a local variable or indexed buffer element.",
                );
            }
        }
    }

    fn check_update_stmt(
        &mut self,
        u: &UpdateExpression<'_>,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) {
        if self.try_check_struct_view_update_stmt(u, ctx, out) {
            return;
        }
        let SimpleAssignmentTarget::AssignmentTargetIdentifier(id) = &u.argument else {
            self.diags.error(
                "IBX1005",
                u.span.start,
                "`++`/`--` is only supported on local variables in v0.1",
                "Keep mutations explicit.",
                "Use `arr[i] += 1` for array elements.",
            );
            return;
        };
        let Some(sym) = self.interner.get(id.name.as_str()) else {
            self.diags.error(
                "IBX1009",
                id.span.start,
                format!("Undeclared variable `{}`", id.name),
                "Variables must be declared before use.",
                format!("Declare `let {}` first.", id.name),
            );
            return;
        };
        let Some((Binding::Local(lid), ty, is_const)) = self.lookup_binding(sym, ctx) else {
            if self.capture_env.as_ref().is_some_and(|ce| ce.outer_locals.contains_key(&sym)) {
                self.diags.error(
                    "IBX1019",
                    id.span.start,
                    format!("Callback cannot mutate captured outer binding `{}`", id.name),
                    "Downward capturing callbacks in Ibex TS are strictly read-only (`LLP 0020.009 M1.3`).",
                    "Use a `for` loop or return a value from the callback instead of mutating outer variables.",
                );
                return;
            }
            self.diags.error(
                "IBX1008",
                id.span.start,
                format!("Cannot increment/decrement `{}`", id.name),
                "Only mutable local numeric variables support `++`/`--`.",
                "Use a mutable local `let` variable.",
            );
            return;
        };
        if ctx.locals[lid.0 as usize].is_capture {
            self.diags.error(
                "IBX1019",
                id.span.start,
                format!("Callback cannot mutate captured outer binding `{}`", id.name),
                "Downward capturing callbacks in Ibex TS are strictly read-only (`LLP 0020.009 M1.3`).",
                "Use a `for` loop or return a value from the callback instead of mutating outer variables.",
            );
            return;
        }
        if let Some(b) = ctx.local_brands.get(&lid).copied() {
            self.expect_brand(Some(b), None, ty, u.span.start, "`++`/`--` update");
            return;
        }
        if is_const || !ty.is_numeric() {
            self.diags.error(
                "IBX1008",
                id.span.start,
                format!("Cannot apply `++`/`--` to `{}`", id.name),
                "Target must be a mutable numeric local (`i32`, `u32`, or `f64`).",
                "Declare as `let` with a numeric type.",
            );
            return;
        }
        let op = if u.operator == UpdateOperator::Increment {
            BinOp::Add
        } else {
            BinOp::Sub
        };
        let one = match ty {
            Ty::I32 => ExprKind::LitI32(1),
            Ty::U32 => ExprKind::LitU32(1),
            Ty::I53 => ExprKind::LitI53(1),
            Ty::I64 => ExprKind::LitI64(1),
            Ty::U64 => ExprKind::LitU64(1),
            _ => ExprKind::LitF64(1.0),
        };
        let lhs = Box::new(Expr {
            ty,
            span: id.span.start,
            brand: None,
            kind: ExprKind::Local(lid),
        });
        let rhs = Box::new(Expr {
            ty,
            span: u.span.start,
            brand: None,
            kind: one,
        });
        let kind = if ty.is_int() {
            ExprKind::I53Bin {
                op,
                left: lhs,
                right: rhs,
                unchecked: false,
                spec_exact: false,
            }
        } else {
            ExprKind::Bin {
                op,
                left: lhs,
                right: rhs,
            }
        };
        out.push(Stmt::Assign {
            local: lid,
            value: Expr {
                ty,
                span: u.span.start,
                brand: None,
                kind,
            },
            span: u.span.start,
        });
    }

}
