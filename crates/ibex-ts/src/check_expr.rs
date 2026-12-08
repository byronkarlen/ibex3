//! Expression type-checking and TypedIR lowering for Ibex TS (split from `check.rs`).
//!
//! Enforces strict nominal soundness, explicit `idiv`/`udiv` on integers (no silent `/` truncation),
//! bidirectional `i32`/`u32` literal inference, and zero-copy `SlabView<T>` / `ValueArray<T>` lowering.
//!
//! @ref LLP 0020#12-operators-arithmetic--bounds-semantics — sound expression checking

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::check::{Binding, Checker, FnCtx, extract_const_i32_expr};
use crate::diag::TextEdit;
use crate::ir::*;
use crate::types::*;

impl Checker {
    pub(crate) fn check_expr(
        &mut self,
        expr: &Expression<'_>,
        expected: Option<Ty>,
        ctx: &mut FnCtx,
    ) -> Expr {
        let span = expr.span().start;
        match expr {
            Expression::ParenthesizedExpression(p) => self.check_expr(&p.expression, expected, ctx),
            Expression::NumericLiteral(n) => {
                let v = n.value;
                let looks_int = n
                    .raw
                    .as_ref()
                    .is_none_or(|r| !r.contains('.') && !r.contains('e') && !r.contains('E'));
                match expected {
                    Some(Ty::I32) if v.fract() == 0.0 && v >= i32::MIN as f64 && v <= i32::MAX as f64 => {
                        Expr {
                            ty: Ty::I32,
                            span,
                            brand: None,
                            kind: ExprKind::LitI32(v as i32),
                        }
                    }
                    Some(Ty::U32) if v.fract() == 0.0 && v >= 0.0 && v <= u32::MAX as f64 => Expr {
                        ty: Ty::U32,
                        span,
                        brand: None,
                        kind: ExprKind::LitU32(v as u32),
                    },
                    Some(Ty::I53)
                        if v.fract() == 0.0
                            && (-9_007_199_254_740_991.0..=9_007_199_254_740_991.0).contains(&v) =>
                    {
                        Expr {
                            ty: Ty::I53,
                            span,
                            brand: None,
                            kind: ExprKind::LitI53(v as i64),
                        }
                    }
                    None if looks_int
                        && v.fract() == 0.0
                        && v >= i32::MIN as f64
                        && v <= i32::MAX as f64 =>
                    {
                        Expr {
                            ty: Ty::I32,
                            span,
                            brand: None,
                            kind: ExprKind::LitI32(v as i32),
                        }
                    }
                    _ => Expr {
                        ty: Ty::F64,
                        span,
                        brand: None,
                        kind: ExprKind::LitF64(v),
                    },
                }
            }
            Expression::BigIntLiteral(bl) => {
                self.check_bigint_lit(bl.value.as_str(), false, expected, span)
            }
            Expression::BooleanLiteral(b) => Expr {
                ty: Ty::Bool,
                span,
                brand: None,
                kind: ExprKind::LitBool(b.value),
            },
            Expression::Identifier(id) => {
                let name = id.name.as_str();
                if name == "Infinity" {
                    return Expr {
                        ty: Ty::F64,
                        span,
                        brand: None,
                        kind: ExprKind::LitF64(f64::INFINITY),
                    };
                }
                if name == "NaN" {
                    return Expr {
                        ty: Ty::F64,
                        span,
                        brand: None,
                        kind: ExprKind::LitF64(f64::NAN),
                    };
                }
                if let Some(sym) = self.interner.get(name) {
                    if ctx.result_alias == Some(sym) {
                        return Expr::branded(ctx.ret_ty, span, ExprKind::ResultVal, ctx.ret_brand);
                    }
                    if let Some(cursor) = ctx.lookup_slab_cursor(sym).cloned() {
                        let sdef = self.types.struct_def(cursor.struct_id).clone();
                        let fields = sdef
                            .fields
                            .iter()
                            .enumerate()
                            .map(|(fidx, f)| Expr::branded(
                                f.ty,
                                span,
                                ExprKind::SlabAtField {
                                    slab: Box::new(cursor.slab.clone()),
                                    struct_id: cursor.struct_id,
                                    index: Box::new(cursor.index.clone()),
                                    field_idx: fidx,
                                    unchecked: false,
                                    range: f.range,
                                },
                                f.brand,
                            ))
                            .collect();
                        return Expr::unbranded(
                            Ty::Struct(cursor.struct_id),
                            span,
                            ExprKind::StructLit {
                                struct_id: cursor.struct_id,
                                fields,
                                eval_order: Vec::new(),
                            },
                        );
                    }
                    if let Some((binding, ty, _)) = self.lookup_binding(sym, ctx) {
                        return match binding {
                            Binding::Local(lid) => {
                                if ctx.arena_owned_bufs.contains(&lid) && !ctx.in_spec {
                                    self.diags.error(
                                        "IBX1162",
                                        span,
                                        format!("Buffer `{name}` is exclusively owned by a `BumpArena` and cannot be accessed directly"),
                                        "Direct reads, writes, or subviews on an arena's backing buffer would alias carved arena slices (`LLP 0020.021 §3.3`).",
                                        "Access scratch memory strictly through slices returned by `arenaAlloc(...)`.",
                                    );
                                }
                                Expr::branded(
                                    ty,
                                    span,
                                    ExprKind::Local(lid),
                                    ctx.local_brands.get(&lid).copied(),
                                )
                            }
                            Binding::Global(gid) => {
                                let g = &self.globals[gid.0 as usize];
                                let gb = self.global_brands.get(&gid).copied();
                                if g.is_const {
                                    match g.init.kind {
                                        ExprKind::LitI32(v) if ty == Ty::I32 => {
                                            return Expr::branded(ty, span, ExprKind::LitI32(v), gb);
                                        }
                                        ExprKind::LitU32(v) if ty == Ty::U32 => {
                                            return Expr::branded(ty, span, ExprKind::LitU32(v), gb);
                                        }
                                        ExprKind::LitI53(v) if ty == Ty::I53 => {
                                            return Expr::branded(ty, span, ExprKind::LitI53(v), gb);
                                        }
                                        _ => {}
                                    }
                                }
                                Expr::branded(ty, span, ExprKind::Global(gid), gb)
                            }
                        };
                    }
                    if ctx.lookup_bundle(sym).is_some() {
                        self.diags.error(
                            "IBX1160",
                            span,
                            format!("`ViewBundle` binding `{name}` cannot escape as a standalone value"),
                            "`ViewBundle<T>` values are non-escaping compile-time buffer groups (`LLP 0020.021 §2.2`).",
                            format!("Access a leaf field (`{name}.field`) or pass `{name}` directly to a callee taking the bundle."),
                        );
                        return err_expr(span);
                    }
                    if ctx.lookup_arena(sym).is_some() {
                        self.diags.error(
                            "IBX1162",
                            span,
                            format!("`BumpArena` handle `{name}` cannot escape as a standalone value"),
                            "Arena handles are non-escaping local cursor bindings (`LLP 0020.021 §3.3`).",
                            format!("Pass `{name}` only as the first argument to `arenaAlloc({name}, count)`."),
                        );
                        return err_expr(span);
                    }
                    if ctx.lookup_struct_view(sym).is_some() {
                        self.diags.error(
                            "IBX1087",
                            span,
                            format!("`StructView` binding `{name}` cannot be passed or returned as a standalone value"),
                            "Pass the backing `In<Uint8Array>` / `InOut<Uint8Array>` / `Out<Uint8Array>` across functions and open a zero-cost `StructView` inside the callee (`LLP 0020.015 §2.1`).",
                            format!("Use `{name}.length`, `{name}[i].field`, `{name}.get(i)`, or `{name}.set(i, row)`."),
                        );
                        return err_expr(span);
                    }
                    if self.lookup_slab_layout(sym, ctx).is_some()
                        || self.lookup_struct_view_layout(sym, ctx).is_some()
                    {
                        self.diags.error(
                            "IBX1005",
                            span,
                            format!("Compile-time layout `{name}` cannot be used as a runtime value"),
                            "Named `const` layout descriptors exist only for compile-time validation and `@ibex/prelude` Stock-Node parity.",
                            format!("Pass `{name}` only as the second argument of `openSlab` or `openStructView`."),
                        );
                        return err_expr(span);
                    }
                    if let Some(&fn_id) = self.fn_by_sym.get(&sym)
                        && matches!(expected, Some(Ty::Fn(_)))
                    {
                        let sig = self.fn_sigs[fn_id.0 as usize].clone();
                        let ptys: Vec<QualTy> = sig
                            .params
                            .iter()
                            .enumerate()
                            .map(|(i, p)| {
                                QualTy::new(
                                    p.2,
                                    sig.param_brands.get(i).copied().flatten(),
                                    sig.param_ranges.get(i).copied().flatten(),
                                )
                            })
                            .collect();
                        if ptys.iter().any(|t| matches!(t.nom.ty, Ty::Fn(_))) {
                            self.diags.error(
                                "IBX1005",
                                span,
                                format!("Higher-order function `{name}` cannot itself be passed as a callback"),
                                "Monomorphized callback arguments must be concrete functions.",
                                "Pass a concrete function or callback.",
                            );
                            return err_expr(span);
                        }
                        let ret_q = QualTy::new(sig.ret_ty, sig.ret_brand, sig.ret_range);
                        let sig_id = self.types.intern_fn_sig_qual(ptys, ret_q);
                        return Expr {
                            ty: Ty::Fn(sig_id),
                            span,
                            brand: None,
                            kind: ExprKind::FnRef(fn_id),
                        };
                    }
                    if let Some(cap_expr) = self.try_capture_outer_local(sym, name, span, ctx) {
                        return cap_expr;
                    }
                    if self.outer_capture_syms.contains(&sym) {
                        self.diags.error(
                            "IBX1019",
                            span,
                            format!("Callback cannot capture outer local `{name}`"),
                            "Callbacks may only capture scalars, view-free PODs, and direct read-only buffers.",
                            format!("Pass `{name}` as an explicit parameter to the higher-order helper instead of capturing it."),
                        );
                        return err_expr(span);
                    }
                }
                self.diags.error(
                    "IBX1009",
                    span,
                    format!("Unknown identifier `{name}`"),
                    "All identifiers in `.ibx.ts` must resolve statically to a declared local, parameter, or top-level constant.",
                    format!("Declare `{name}` or pass it as a typed parameter."),
                );
                err_expr(span)
            }
            Expression::UnaryExpression(u) => self.check_unary(u, expected, ctx),
            Expression::BinaryExpression(b) => self.check_binary(b, expected, ctx),
            Expression::LogicalExpression(l) => {
                let op = match l.operator {
                    LogicalOperator::And => BinOp::And,
                    LogicalOperator::Or => BinOp::Or,
                    LogicalOperator::Coalesce => {
                        self.diags.error(
                            "IBX1005",
                            span,
                            "`??` nullish coalescing is not needed on non-nullable POD values in v0.1",
                            "v0.1 scalars and `Value<T>` structs are never `null`/`undefined`.",
                            "Use an explicit `if` / ternary condition.",
                        );
                        return err_expr(span);
                    }
                };
                let left = self.check_expr(&l.left, Some(Ty::Bool), ctx);
                let right = self.check_expr(&l.right, Some(Ty::Bool), ctx);
                self.expect_type(Ty::Bool, left.ty, left.span, "logical operand");
                self.expect_type(Ty::Bool, right.ty, right.span, "logical operand");
                Expr::unbranded(
                    Ty::Bool,
                    span,
                    ExprKind::Bin {
                        op,
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                )
            }
            Expression::ConditionalExpression(c) => {
                let cond = self.check_expr(&c.test, Some(Ty::Bool), ctx);
                self.expect_type(Ty::Bool, cond.ty, cond.span, "ternary condition");
                let then_e = self.check_expr(&c.consequent, expected, ctx);
                let else_e = self.check_expr(&c.alternate, expected.or(Some(then_e.ty)), ctx);
                self.expect_type(then_e.ty, else_e.ty, c.alternate.span().start, "ternary branches");
                let tb = self.infer_expr_brand(&then_e, ctx);
                let eb = self.infer_expr_brand(&else_e, ctx);
                self.expect_brand(tb, eb, then_e.ty, c.alternate.span().start, "ternary branches");
                Expr::branded(
                    then_e.ty,
                    span,
                    ExprKind::Ternary {
                        cond: Box::new(cond),
                        then_expr: Box::new(then_e),
                        else_expr: Box::new(else_e),
                    },
                    if tb == eb { tb } else { None },
                )
            }
            Expression::CallExpression(c) => self.check_call_expr(c, expected, ctx),
            Expression::NewExpression(n) => self.check_new_expr(n, expected, ctx),
            Expression::ObjectExpression(obj) => self.check_object_lit(obj, expected, ctx),
            Expression::StaticMemberExpression(m) => self.check_static_member(m, ctx),
            Expression::ComputedMemberExpression(m) => self.check_computed_member(m, ctx),
            Expression::TSAsExpression(e) => {
                let target_ty = self.resolve_type(&e.type_annotation);
                let inner_span = e.expression.span();
                if matches!(target_ty, Ty::I32 | Ty::U32 | Ty::F64)
                    && let Some(inner_src) = self.src.get(inner_span.start as usize..inner_span.end as usize)
                {
                    let conv = match target_ty {
                        Ty::I32 => "i32",
                        Ty::U32 => "u32",
                        _ => "f64",
                    };
                    self.diags.error_with_edit(
                        "IBX1004",
                        span,
                        "Unsafe `as` type assertions are forbidden in Ibex TS",
                        "TypeScript `as` assertions are unchecked and break native soundness.",
                        format!("Use checked scalar conversion `{conv}({inner_src})`."),
                        TextEdit {
                            start: e.span.start,
                            end: e.span.end,
                            replacement: format!("{conv}({inner_src})"),
                        },
                    );
                } else {
                    self.diags.error(
                        "IBX1004",
                        span,
                        "Unsafe `as` type assertions are forbidden in Ibex TS",
                        "TypeScript `as` assertions are unchecked and break native soundness.",
                        "Use checked scalar conversions `i32(x)`, `u32(x)`, `f64(x)` (or `x | 0`, `x >>> 0`) instead.",
                    );
                }
                self.check_expr(&e.expression, expected, ctx)
            }
            Expression::TSTypeAssertion(e) => {
                self.diags.error(
                    "IBX1004",
                    span,
                    "Unsafe `<T>expr` assertions are forbidden in Ibex TS",
                    "Unchecked assertions break native soundness.",
                    "Use `i32(x)`, `u32(x)`, `f64(x)` instead.",
                );
                self.check_expr(&e.expression, expected, ctx)
            }
            Expression::TSNonNullExpression(e) => {
                let inner_span = e.expression.span();
                if let Some(inner_src) = self.src.get(inner_span.start as usize..inner_span.end as usize) {
                    self.diags.error_with_edit(
                        "IBX1004",
                        span,
                        "Unsafe `!` non-null assertions are forbidden in Ibex TS",
                        "Non-null assertions bypass static verification.",
                        "Remove `!` (Ibex TS values are non-nullable).",
                        TextEdit {
                            start: e.span.start,
                            end: e.span.end,
                            replacement: inner_src.to_owned(),
                        },
                    );
                } else {
                    self.diags.error(
                        "IBX1004",
                        span,
                        "Unsafe `!` non-null assertions are forbidden in Ibex TS",
                        "Non-null assertions bypass static verification.",
                        "Narrow explicitly with an `if` check.",
                    );
                }
                self.check_expr(&e.expression, expected, ctx)
            }
            Expression::ArrowFunctionExpression(arrow) => {
                self.check_non_capturing_arrow(arrow, expected, ctx)
            }
            Expression::FunctionExpression(_) => {
                self.diags.error(
                    "IBX1005",
                    span,
                    "Inline `function(...)` expressions are forbidden in Ibex TS",
                    "Use a named top-level `function` or a non-capturing arrow callback `(a: T) => R`.",
                    "Replace with a top-level function or non-capturing arrow.",
                );
                err_expr(span)
            }
            Expression::StringLiteral(sl) => {
                if let Some(raw_lit) = self.src.get(sl.span.start as usize..sl.span.end as usize) {
                    self.diags.error_with_edit(
                        "IBX1005",
                        span,
                        "Bare UTF-16 string literals are outside the zero-runtime Ibex TS kernel core",
                        "Ibex TS uses zero-allocation UTF-8 byte slices (`StrSlice`) instead of GC strings.",
                        format!("Wrap literal text in `bytes({raw_lit})`."),
                        TextEdit {
                            start: sl.span.start,
                            end: sl.span.end,
                            replacement: format!("bytes({raw_lit})"),
                        },
                    );
                } else {
                    self.diags.error(
                        "IBX1005",
                        span,
                        "Bare UTF-16 string literals are outside the zero-runtime Ibex TS kernel core",
                        "Ibex TS uses zero-allocation UTF-8 byte slices (`StrSlice`) instead of GC strings.",
                        "Wrap literal text in `bytes(\"...\")` for compile-time UTF-8 `StrSlice` literals.",
                    );
                }
                err_expr(span)
            }
            Expression::TaggedTemplateExpression(tt) => {
                self.diags.error(
                    "IBX1142",
                    tt.span.start,
                    "Tagged template expression is only allowed as statement-level `fmt(out, pos)\\`...\\`` or `jsonFmt(out, pos)\\`...\\``",
                    "Curried tagged formatters lower inline to sequential `BufFormatWrite` statements (`LLP 0020.018 §3.2`) and cannot appear nested inside sub-expressions.",
                    "Move the tagged template into a statement-level `const`/`let`, assignment (`pos = fmt(...)`), `return`, or expression statement.",
                );
                err_expr(span)
            }
            other => {
                self.diags.error(
                    "IBX1005",
                    other.span().start,
                    "Unsupported expression construct in `.ibx.ts`",
                    "Only statically typed scalar, `Value<T>`, union, `FixedArray`, and buffer expressions are admitted (run `ibex3c --ibx --guide` for supported syntax).",
                    "Rewrite using supported arithmetic, field access, indexing, `matchBytes`, `fmt`/`jsonFmt`, and function calls.",
                );
                err_expr(span)
            }
        }
    }

    fn check_unary(
        &mut self,
        u: &UnaryExpression<'_>,
        expected: Option<Ty>,
        ctx: &mut FnCtx,
    ) -> Expr {
        let span = u.span.start;
        match u.operator {
            UnaryOperator::UnaryNegation => {
                if let Expression::NumericLiteral(n) = &u.argument {
                    let v = -n.value;
                    let looks_int = n
                        .raw
                        .as_ref()
                        .is_none_or(|r| !r.contains('.') && !r.contains('e') && !r.contains('E'));
                    if (expected == Some(Ty::I32) || (expected.is_none() && looks_int))
                        && v.fract() == 0.0
                        && v >= i32::MIN as f64
                        && v <= i32::MAX as f64
                    {
                        return Expr {
                            ty: Ty::I32,
                            span,
                            brand: None,
                            kind: ExprKind::LitI32(v as i32),
                        };
                    }
                    if expected == Some(Ty::I53)
                        && v.fract() == 0.0
                        && (-9_007_199_254_740_991.0..=9_007_199_254_740_991.0).contains(&v)
                    {
                        return Expr {
                            ty: Ty::I53,
                            span,
                            brand: None,
                            kind: ExprKind::LitI53(v as i64),
                        };
                    }
                    return Expr {
                        ty: Ty::F64,
                        span,
                        brand: None,
                        kind: ExprKind::LitF64(v),
                    };
                }
                if let Expression::BigIntLiteral(bl) = &u.argument {
                    return self.check_bigint_lit(bl.value.as_str(), true, expected, span);
                }
                let arg = self.check_expr(&u.argument, expected, ctx);
                if arg.ty == Ty::U64 {
                    self.diags.error(
                        "IBX1090",
                        span,
                        "Unary `-` is forbidden on `u64`",
                        "In JavaScript, `-x` on a positive `BigInt` yields a negative value outside `[0, 2^64 - 1]`.",
                        "Use `u64SubWrap(0n, x)` for modular 64-bit negation or convert to `i64`.",
                    );
                    return err_expr(span);
                }
                if !arg.ty.is_numeric() && arg.ty != Ty::Error {
                    self.diags.error(
                        "IBX1003",
                        span,
                        format!("Unary `-` requires numeric operand, found `{}`", arg.ty.display(&self.types)),
                        "Only `i32`, `u32`, `i53`, `i64`, and `f64` support negation.",
                        "Pass a numeric expression.",
                    );
                    return err_expr(span);
                }
                // Strict opaque nominal brands reject unary `-` without `unbrand(...)`.
                self.expect_brand(None, self.infer_expr_brand(&arg, ctx), arg.ty, span, "unary `-`");
                // Exact-or-trap negation on `i32` / `i53` / `i64` (`0 - x` traps on `-MIN` unless proven safe!).
                if matches!(arg.ty, Ty::I32 | Ty::I53 | Ty::I64) {
                    let zero = Expr {
                        ty: arg.ty,
                        span,
                        brand: None,
                        kind: match arg.ty {
                            Ty::I32 => ExprKind::LitI32(0),
                            Ty::I53 => ExprKind::LitI53(0),
                            _ => ExprKind::LitI64(0),
                        },
                    };
                    return Expr {
                        ty: arg.ty,
                        span,
                        brand: None,
                        kind: ExprKind::I53Bin {
                            op: BinOp::Sub,
                            left: Box::new(zero),
                            right: Box::new(arg),
                            unchecked: ctx.in_spec,
                            spec_exact: ctx.in_spec,
                        },
                    };
                }
                Expr {
                    ty: arg.ty,
                    span,
                    brand: None,
                    kind: ExprKind::Un {
                        op: UnOp::Neg,
                        arg: Box::new(arg),
                    },
                }
            }
            UnaryOperator::UnaryPlus => {
                let arg = self.check_expr(&u.argument, Some(Ty::F64), ctx);
                if arg.ty.is_int64() {
                    self.diags.error(
                        "IBX1090",
                        span,
                        "Unary `+` is forbidden on `i64`/`u64`",
                        "In JavaScript, unary `+x` on a `BigInt` throws `TypeError`.",
                        "Use `f64(x)` to convert a 64-bit integer to `f64`.",
                    );
                    return err_expr(span);
                }
                self.expect_brand(None, self.infer_expr_brand(&arg, ctx), arg.ty, span, "unary `+`");
                arg
            }
            UnaryOperator::LogicalNot => {
                let arg = self.check_expr(&u.argument, Some(Ty::Bool), ctx);
                self.expect_type(Ty::Bool, arg.ty, span, "logical `!` operand");
                Expr {
                    ty: Ty::Bool,
                    span,
                    brand: None,
                    kind: ExprKind::Un {
                        op: UnOp::Not,
                        arg: Box::new(arg),
                    },
                }
            }
            UnaryOperator::BitwiseNot => {
                let hint = match expected {
                    Some(Ty::I64) => Some(Ty::I64),
                    Some(Ty::U64) => Some(Ty::U64),
                    _ => Some(Ty::I32),
                };
                let arg = self.check_expr(&u.argument, hint, ctx);
                self.expect_brand(None, self.infer_expr_brand(&arg, ctx), arg.ty, span, "bitwise `~`");
                if arg.ty == Ty::U64 {
                    self.diags.error(
                        "IBX1090",
                        span,
                        "Raw bitwise `~` is forbidden on `u64`",
                        "In JavaScript, `~0n === -1n` (outside `[0, 2^64 - 1]`).",
                        "Use `u64Not(x)` or `BigInt.asUintN(64, ~x)`.",
                    );
                    return err_expr(span);
                }
                if arg.ty == Ty::I64 {
                    return Expr::unbranded(
                        Ty::I64,
                        span,
                        ExprKind::Bit64Un {
                            op: Bit64UnOp::Not,
                            arg: Box::new(arg),
                        },
                    );
                }
                let coerced = if arg.ty == Ty::I32 || arg.ty == Ty::U32 {
                    arg
                } else {
                    Expr {
                        ty: Ty::I32,
                        span,
                        brand: None,
                        kind: ExprKind::Cast {
                            to: Ty::I32,
                            arg: Box::new(arg),
                            mode: CastMode::Wrap,
                        },
                    }
                };
                Expr {
                    ty: Ty::I32,
                    span,
                    brand: None,
                    kind: ExprKind::Un {
                        op: UnOp::BitNot,
                        arg: Box::new(coerced),
                    },
                }
            }
            UnaryOperator::Delete => {
                self.diags.error(
                    "IBX1005",
                    span,
                    "`delete` is forbidden in Ibex TS",
                    "`delete` mutates object shapes and creates array holes.",
                    "Remove `delete`; all structs and buffers have fixed layouts.",
                );
                err_expr(span)
            }
            _ => {
                self.diags.error(
                    "IBX1005",
                    span,
                    "Unsupported unary operator in `.ibx.ts` v0.1",
                    "Admitted unary operators: `-`, `+`, `!`, `~`.",
                    "Rewrite using explicit typed expressions.",
                );
                err_expr(span)
            }
        }
    }

    fn check_binary(
        &mut self,
        b: &BinaryExpression<'_>,
        expected: Option<Ty>,
        ctx: &mut FnCtx,
    ) -> Expr {
        let span = b.span.start;

        // Explicit JS wrapping points: `(a + b) | 0`, `(a - b) | 0`, `(a * b) | 0` -> wrapping `i32`;
        // `(a + b) >>> 0`, `(a - b) >>> 0`, `(a * b) >>> 0` -> wrapping `u32`;
        // `x | 0` / `x >>> 0` -> explicit modular conversion (`CastMode::Wrap`)!
        if b.operator == BinaryOperator::BitwiseOR && extract_const_i32_expr(&b.right) == Some(0) {
            if let Some(wrapped) = self.try_check_wrapping_arith(&b.left, Ty::I32, span, ctx) {
                return wrapped;
            }
            let lhs = self.check_expr(&b.left, Some(Ty::I32), ctx);
            if lhs.ty.is_int64() {
                self.diags.error(
                    "IBX1090",
                    span,
                    "Bitwise `x | 0` is forbidden on `i64`/`u64`",
                    "In JavaScript, `BigInt | 0` throws `TypeError`.",
                    "Use `i32Wrap(x)` or `i32(x)` to convert a 64-bit integer to `i32`.",
                );
                return err_expr(span);
            }
            self.expect_brand(None, self.infer_expr_brand(&lhs, ctx), lhs.ty, span, "bitwise `| 0`");
            if lhs.ty == Ty::I32 {
                return Expr::unbranded(lhs.ty, span, lhs.kind);
            }
            if lhs.ty.is_numeric() {
                return Expr {
                    ty: Ty::I32,
                    span,
                    brand: None,
                    kind: ExprKind::Cast {
                        to: Ty::I32,
                        arg: Box::new(lhs),
                        mode: CastMode::Wrap,
                    },
                };
            }
        }
        if b.operator == BinaryOperator::ShiftRightZeroFill
            && extract_const_i32_expr(&b.right) == Some(0)
        {
            if let Some(wrapped) = self.try_check_wrapping_arith(&b.left, Ty::U32, span, ctx) {
                return wrapped;
            }
            let lhs = self.check_expr(&b.left, Some(Ty::U32), ctx);
            if lhs.ty.is_int64() {
                self.diags.error(
                    "IBX1091",
                    span,
                    "Bitwise `x >>> 0` is forbidden on `i64`/`u64`",
                    "In JavaScript, `BigInt >>> 0` throws `TypeError`.",
                    "Use `u32Wrap(x)` or `u32(x)` to convert a 64-bit integer to `u32`.",
                );
                return err_expr(span);
            }
            self.expect_brand(None, self.infer_expr_brand(&lhs, ctx), lhs.ty, span, "bitwise `>>> 0`");
            if lhs.ty == Ty::U32 {
                return lhs;
            }
            if lhs.ty.is_numeric() {
                return Expr {
                    ty: Ty::U32,
                    span,
                    brand: None,
                    kind: ExprKind::Cast {
                        to: Ty::U32,
                        arg: Box::new(lhs),
                        mode: CastMode::Wrap,
                    },
                };
            }
        }

        let op = match b.operator {
            BinaryOperator::Addition => BinOp::Add,
            BinaryOperator::Subtraction => BinOp::Sub,
            BinaryOperator::Multiplication => BinOp::Mul,
            BinaryOperator::Division => BinOp::Div,
            BinaryOperator::Remainder => BinOp::Mod,
            BinaryOperator::BitwiseAnd => BinOp::BitAnd,
            BinaryOperator::BitwiseOR => BinOp::BitOr,
            BinaryOperator::BitwiseXOR => BinOp::BitXor,
            BinaryOperator::ShiftLeft => BinOp::Shl,
            BinaryOperator::ShiftRight => BinOp::Shr,
            BinaryOperator::ShiftRightZeroFill => BinOp::UShr,
            BinaryOperator::StrictEquality => BinOp::Eq,
            BinaryOperator::StrictInequality => BinOp::Neq,
            BinaryOperator::LessThan => BinOp::Lt,
            BinaryOperator::LessEqualThan => BinOp::Le,
            BinaryOperator::GreaterThan => BinOp::Gt,
            BinaryOperator::GreaterEqualThan => BinOp::Ge,
            BinaryOperator::Equality | BinaryOperator::Inequality => {
                let strict_op = if b.operator == BinaryOperator::Equality { "===" } else { "!==" };
                let ls = b.left.span();
                let rs = b.right.span();
                if let (Some(l_src), Some(r_src)) = (
                    self.src.get(ls.start as usize..ls.end as usize),
                    self.src.get(rs.start as usize..rs.end as usize),
                ) {
                    self.diags.error_with_edit(
                        "IBX1005",
                        span,
                        "Loose `==`/`!=` is forbidden in Ibex TS",
                        "Loose equality performs implicit runtime JS coercions.",
                        format!("Use strict `{strict_op}` (or run `ibex3c --ibx --fix`)."),
                        TextEdit {
                            start: b.span.start,
                            end: b.span.end,
                            replacement: format!("{l_src} {strict_op} {r_src}"),
                        },
                    );
                } else {
                    self.diags.error(
                        "IBX1005",
                        span,
                        "Loose `==`/`!=` is forbidden in Ibex TS",
                        "Loose equality performs implicit runtime JS coercions.",
                        "Use strict `===` or `!==`.",
                    );
                }
                return err_expr(span);
            }
            _ => {
                self.diags.error(
                    "IBX1005",
                    span,
                    "Unsupported binary operator in `.ibx.ts` v0.1",
                    "Use standard arithmetic, bitwise, or comparison operators.",
                    "Rewrite using explicit arithmetic or `Math.pow`.",
                );
                return err_expr(span);
            }
        };

        // Support string-literal union tag comparisons: `u.kind === "credit"` / `"credit" !== u.kind`!
        if matches!(op, BinOp::Eq | BinOp::Neq) {
            if let Expression::StringLiteral(sl) = &b.right {
                let left = self.check_expr(&b.left, None, ctx);
                if let ExprKind::UnionTag { union_id, .. } = left.kind {
                    let s = sl.value.as_str().unwrap_or("");
                    if let Some(arm) = self.types.union_def(union_id).find_arm_by_str(s) {
                        let right = Expr {
                            ty: Ty::I32,
                            span: sl.span.start,
                            brand: None,
                            kind: ExprKind::LitI32(arm.tag),
                        };
                        return self.check_bin_op(op, left, right, span, ctx.in_spec);
                    }
                    self.diags.error(
                        "IBX1009",
                        sl.span.start,
                        format!(
                            "Union `{}` has no arm with `kind: \"{s}\"`",
                            self.types.union_def(union_id).name
                        ),
                        "String-literal `kind` comparisons must match a declared variant tag.",
                        "Use one of the union's declared `kind` string literals.",
                    );
                    return err_expr(span);
                }
            } else if let Expression::StringLiteral(sl) = &b.left {
                let right = self.check_expr(&b.right, None, ctx);
                if let ExprKind::UnionTag { union_id, .. } = right.kind {
                    let s = sl.value.as_str().unwrap_or("");
                    if let Some(arm) = self.types.union_def(union_id).find_arm_by_str(s) {
                        let left = Expr {
                            ty: Ty::I32,
                            span: sl.span.start,
                            brand: None,
                            kind: ExprKind::LitI32(arm.tag),
                        };
                        return self.check_bin_op(op, left, right, span, ctx.in_spec);
                    }
                    self.diags.error(
                        "IBX1009",
                        sl.span.start,
                        format!(
                            "Union `{}` has no arm with `kind: \"{s}\"`",
                            self.types.union_def(union_id).name
                        ),
                        "String-literal `kind` comparisons must match a declared variant tag.",
                        "Use one of the union's declared `kind` string literals.",
                    );
                    return err_expr(span);
                }
            }
        }

        let is_bit = matches!(
            op,
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr | BinOp::UShr
        );
        let is_cmp = matches!(
            op,
            BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
        );

        let hint = if is_bit {
            match expected {
                Some(Ty::U32) => Some(Ty::U32),
                Some(Ty::I64) => Some(Ty::I64),
                Some(Ty::U64) => Some(Ty::U64),
                _ => Some(Ty::I32),
            }
        } else if is_cmp {
            None
        } else {
            expected.filter(|t| t.is_numeric())
        };

        // Bidirectional check: if one side is an integer/BigInt literal and the other
        // is a typed variable/expression, infer the literal's type from the typed side!
        let left_is_lit = is_numeric_or_neg_lit(&b.left) || is_bigint_or_neg_lit(&b.left);
        let right_is_lit = is_numeric_or_neg_lit(&b.right) || is_bigint_or_neg_lit(&b.right);
        let (left, right) = if left_is_lit && !right_is_lit && (hint.is_none() || is_bit) {
            let r = self.check_expr(&b.right, if is_bit { hint } else { None }, ctx);
            let l_hint = if is_bit {
                if r.ty.is_int64() {
                    Some(r.ty)
                } else if expected == Some(Ty::U32) || r.ty == Ty::U32 {
                    Some(Ty::U32)
                } else {
                    Some(Ty::I32)
                }
            } else {
                Some(r.ty)
            };
            let l = self.check_expr(&b.left, l_hint, ctx);
            (l, r)
        } else {
            let l = self.check_expr(
                &b.left,
                if is_bit {
                    expected.filter(|t| matches!(t, Ty::I32 | Ty::U32 | Ty::I64 | Ty::U64))
                } else {
                    hint
                },
                ctx,
            );
            let r_hint = if right_is_lit || is_bit {
                Some(l.ty)
            } else {
                hint.or(Some(l.ty))
            };
            let r = self.check_expr(&b.right, r_hint, ctx);
            (l, r)
        };

        if matches!(op, BinOp::Div | BinOp::Mod) && (left.ty.is_int64() || right.ty.is_int64()) {
            self.expect_type(left.ty, right.ty, span, "64-bit integer division");
            let div_op = match (left.ty, op) {
                (Ty::I64, BinOp::Div) => IntDivOp::CheckedI64Div,
                (Ty::I64, BinOp::Mod) => IntDivOp::CheckedI64Mod,
                (Ty::U64, BinOp::Div) => IntDivOp::CheckedU64Div,
                _ => IntDivOp::CheckedU64Mod,
            };
            return Expr::unbranded(
                left.ty,
                span,
                ExprKind::IntDiv {
                    op: div_op,
                    left: Box::new(left),
                    right: Box::new(right),
                    unchecked: false,
                },
            );
        }
        if matches!(op, BinOp::Div | BinOp::Mod)
            && (left.ty.is_index_int() || right.ty.is_index_int())
        {
            let fn_name = match (op, left.ty) {
                (BinOp::Div, Ty::U32) => "udiv",
                (BinOp::Div, _) => "idiv",
                (BinOp::Mod, Ty::U32) => "umod",
                (BinOp::Mod, _) => "imod",
                _ => "idiv",
            };
            let ls = b.left.span();
            let rs = b.right.span();
            if let (Some(l_src), Some(r_src)) = (
                self.src.get(ls.start as usize..ls.end as usize),
                self.src.get(rs.start as usize..rs.end as usize),
            ) {
                self.diags.error_with_edit(
                    "IBX1012",
                    span,
                    "Bare `/` and `%` are forbidden on `i32`/`u32` operands",
                    "In TypeScript/JavaScript `/` is floating-point division; silently truncating `/` on `i32` causes subtle bugs and breaks JS intuition.",
                    format!("Use explicit `{fn_name}({l_src}, {r_src})` for truncating 32-bit integer arithmetic, or `f64(a) / f64(b)` for floating-point division."),
                    TextEdit {
                        start: b.span.start,
                        end: b.span.end,
                        replacement: format!("{fn_name}({l_src}, {r_src})"),
                    },
                );
                return err_expr(span);
            }
        }

        if left.ty != Ty::Error && right.ty != Ty::Error {
            let lb = self.infer_expr_brand(&left, ctx);
            let rb = self.infer_expr_brand(&right, ctx);
            let is_cmp = matches!(op, BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge);
            if is_cmp {
                let l_lit = matches!(left.kind, ExprKind::LitI32(_) | ExprKind::LitU32(_) | ExprKind::LitI53(_) | ExprKind::LitF64(_));
                let r_lit = matches!(right.kind, ExprKind::LitI32(_) | ExprKind::LitU32(_) | ExprKind::LitI53(_) | ExprKind::LitF64(_));
                if lb != rb && !((lb.is_some() && r_lit) || (rb.is_some() && l_lit)) {
                    self.expect_brand(lb, rb, left.ty, span, "comparison");
                }
            } else {
                self.expect_brand(None, lb, left.ty, left.span, "arithmetic operation");
                self.expect_brand(None, rb, right.ty, right.span, "arithmetic operation");
            }
        }
        self.check_bin_op(op, left, right, span, ctx.in_spec)
    }

    fn try_check_wrapping_arith(
        &mut self,
        expr: &Expression<'_>,
        target_ty: Ty,
        span: u32,
        ctx: &mut FnCtx,
    ) -> Option<Expr> {
        let mut inner = expr;
        while let Expression::ParenthesizedExpression(p) = inner {
            inner = &p.expression;
        }
        let wrapped = match inner {
            Expression::UnaryExpression(u)
                if u.operator == UnaryOperator::UnaryNegation
                    && !matches!(u.argument, Expression::NumericLiteral(_)) =>
            {
                let arg = self.check_wrapping_operand(&u.argument, target_ty, ctx);
                self.expect_brand(None, self.infer_expr_brand(&arg, ctx), arg.ty, u.span.start, "wrapping negation");
                if !matches!(arg.ty, Ty::I32 | Ty::U32) {
                    return None;
                }
                Expr {
                    ty: arg.ty,
                    span: u.span.start,
                    brand: None,
                    kind: ExprKind::Un {
                        op: UnOp::Neg,
                        arg: Box::new(arg),
                    },
                }
            }
            Expression::BinaryExpression(b)
                if matches!(
                    b.operator,
                    BinaryOperator::Addition
                        | BinaryOperator::Subtraction
                        | BinaryOperator::Multiplication
                ) =>
            {
                self.check_wrapping_bin(b, target_ty, ctx)
            }
            _ => return None,
        };
        if wrapped.ty == target_ty {
            Some(wrapped)
        } else {
            Some(Expr {
                ty: target_ty,
                span,
                brand: None,
                kind: ExprKind::Cast {
                    to: target_ty,
                    arg: Box::new(wrapped),
                    mode: CastMode::Wrap,
                },
            })
        }
    }

    fn check_wrapping_operand(
        &mut self,
        expr: &Expression<'_>,
        target_ty: Ty,
        ctx: &mut FnCtx,
    ) -> Expr {
        let mut inner = expr;
        while let Expression::ParenthesizedExpression(p) = inner {
            inner = &p.expression;
        }
        match inner {
            Expression::BinaryExpression(b)
                if matches!(
                    b.operator,
                    BinaryOperator::Addition
                        | BinaryOperator::Subtraction
                        | BinaryOperator::Multiplication
                ) =>
            {
                self.check_wrapping_bin(b, target_ty, ctx)
            }
            Expression::UnaryExpression(u)
                if u.operator == UnaryOperator::UnaryNegation
                    && !matches!(u.argument, Expression::NumericLiteral(_)) =>
            {
                let arg = self.check_wrapping_operand(&u.argument, target_ty, ctx);
                self.expect_brand(None, self.infer_expr_brand(&arg, ctx), arg.ty, u.span.start, "wrapping negation");
                if matches!(arg.ty, Ty::I32 | Ty::U32) {
                    Expr {
                        ty: arg.ty,
                        span: u.span.start,
                        brand: None,
                        kind: ExprKind::Un {
                            op: UnOp::Neg,
                            arg: Box::new(arg),
                        },
                    }
                } else {
                    self.check_expr(expr, Some(target_ty), ctx)
                }
            }
            _ => self.check_expr(expr, Some(target_ty), ctx),
        }
    }

    fn check_wrapping_bin(
        &mut self,
        b: &BinaryExpression<'_>,
        target_ty: Ty,
        ctx: &mut FnCtx,
    ) -> Expr {
        let op = match b.operator {
            BinaryOperator::Addition => BinOp::Add,
            BinaryOperator::Subtraction => BinOp::Sub,
            BinaryOperator::Multiplication => BinOp::Mul,
            _ => unreachable!(),
        };
        let left_is_lit = is_numeric_or_neg_lit(&b.left);
        let right_is_lit = is_numeric_or_neg_lit(&b.right);
        let (left, right) = if left_is_lit && !right_is_lit {
            let r = self.check_wrapping_operand(&b.right, target_ty, ctx);
            let l = self.check_expr(&b.left, Some(r.ty), ctx);
            (l, r)
        } else {
            let l = self.check_wrapping_operand(&b.left, target_ty, ctx);
            let r = if right_is_lit {
                self.check_expr(&b.right, Some(l.ty), ctx)
            } else {
                self.check_wrapping_operand(&b.right, l.ty, ctx)
            };
            (l, r)
        };
        if left.ty != Ty::Error && right.ty != Ty::Error {
            let lb = self.infer_expr_brand(&left, ctx);
            let rb = self.infer_expr_brand(&right, ctx);
            self.expect_brand(None, lb, left.ty, left.span, "wrapping arithmetic");
            self.expect_brand(None, rb, right.ty, right.span, "wrapping arithmetic");
        }
        if !matches!(left.ty, Ty::I32 | Ty::U32) || left.ty != right.ty {
            return self.check_bin_op(op, left, right, b.span.start, ctx.in_spec);
        }
        Expr {
            ty: left.ty,
            span: b.span.start,
            brand: None,
            kind: ExprKind::Bin {
                op,
                left: Box::new(left),
                right: Box::new(right),
            },
        }
    }

    pub(crate) fn is_readonly_buf(&self, buf: &Expr, ctx: &FnCtx) -> bool {
        match &buf.kind {
            ExprKind::Local(lid) => ctx.local(*lid).is_readonly,
            ExprKind::Global(gid) => self.globals[gid.0 as usize].is_readonly,
            ExprKind::Subarray { base, .. } | ExprKind::StrSlice { base, .. } => {
                self.is_readonly_buf(base, ctx)
            }
            ExprKind::ConstTable(_) | ExprKind::BytesLit(_) => true,
            _ => matches!(buf.ty, Ty::BytesView | Ty::StrSlice | Ty::SlabView(_)),
        }
    }

    pub(crate) fn check_bin_op(
        &mut self,
        op: BinOp,
        left: Expr,
        right: Expr,
        span: u32,
        in_spec: bool,
    ) -> Expr {
        if left.ty == Ty::Error || right.ty == Ty::Error {
            return err_expr(span);
        }

        // Forbid `===` / `!==` on `Value<T>` structs, unions, and `FixedArray<T, N>`!
        if matches!(op, BinOp::Eq | BinOp::Neq) {
            if matches!(left.ty, Ty::Simd(_)) || matches!(right.ty, Ty::Simd(_)) {
                self.diags.error(
                    "IBX1008",
                    span,
                    format!(
                        "Reference equality (`===`/`!==`) is forbidden on SIMD vector `{}`",
                        left.ty.display(&self.types)
                    ),
                    "SIMD vectors have no object identity; use lane-wise comparison intrinsics (`i32x4Eq`, `u8x16Eq` + `u8x16Bitmask`).",
                    "Compare vectors using lane-wise SIMD comparison intrinsics.",
                );
                return err_expr(span);
            }
            if matches!(left.ty, Ty::FixedArray(_, _)) || matches!(right.ty, Ty::FixedArray(_, _)) {
                self.diags.error(
                    "IBX1083",
                    span,
                    format!(
                        "Reference equality (`===`/`!==`) is forbidden on immutable value array `{}`",
                        left.ty.display(&self.types)
                    ),
                    "`FixedArray<T, N>` is passed by value in native/Wasm and has no object identity (`LLP 0020.014 §2.3`).",
                    "Compare individual elements explicitly in a loop.",
                );
                return err_expr(span);
            }
            if matches!(left.ty, Ty::Struct(_) | Ty::Union(_))
                || matches!(right.ty, Ty::Struct(_) | Ty::Union(_))
            {
                self.diags.error(
                    "IBX1007",
                    span,
                    format!(
                        "Reference equality (`===`/`!==`) is forbidden on `Value<T>` type `{}`",
                        left.ty.display(&self.types)
                    ),
                    "`Value<T>` structs have no pointer identity so native AOT can pass them in registers/stack without `SC6001` divergence from JS objects.",
                    "Compare individual fields explicitly (e.g. `a.x === b.x && a.y === b.y`).",
                );
                return err_expr(span);
            }
            self.expect_type(left.ty, right.ty, span, "equality comparison");
            return Expr {
                ty: Ty::Bool,
                span,
                brand: None,
                kind: ExprKind::Bin {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
            };
        }

        // Reject bare `/` and `%` on `i32`/`u32` (LLP 0020 §1.2 — panel unanimous amendment!).
        if matches!(op, BinOp::Div | BinOp::Mod) && (left.ty.is_int64() || right.ty.is_int64()) {
            self.expect_type(left.ty, right.ty, span, "64-bit integer division");
            let div_op = match (left.ty, op) {
                (Ty::I64, BinOp::Div) => IntDivOp::CheckedI64Div,
                (Ty::I64, BinOp::Mod) => IntDivOp::CheckedI64Mod,
                (Ty::U64, BinOp::Div) => IntDivOp::CheckedU64Div,
                _ => IntDivOp::CheckedU64Mod,
            };
            return Expr::unbranded(
                left.ty,
                span,
                ExprKind::IntDiv {
                    op: div_op,
                    left: Box::new(left),
                    right: Box::new(right),
                    unchecked: false,
                },
            );
        }
        if matches!(op, BinOp::Div | BinOp::Mod)
            && (left.ty.is_index_int() || right.ty.is_index_int())
        {
            let fn_hint = match (op, left.ty) {
                (BinOp::Div, Ty::U32) => "udiv(a, b)",
                (BinOp::Div, _) => "idiv(a, b)",
                (BinOp::Mod, Ty::U32) => "umod(a, b)",
                (BinOp::Mod, _) => "imod(a, b)",
                _ => "idiv(a, b)",
            };
            self.diags.error(
                "IBX1012",
                span,
                "Bare `/` and `%` are forbidden on `i32`/`u32` operands",
                "In TypeScript/JavaScript `/` is floating-point division; silently truncating `/` on `i32` causes subtle bugs and breaks JS intuition.",
                format!("Use explicit `{fn_hint}` for truncating 32-bit integer arithmetic, or `f64(a) / f64(b)` for floating-point division."),
            );
            return err_expr(span);
        }

        let is_bit = matches!(
            op,
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr | BinOp::UShr
        );
        if is_bit {
            if left.ty.is_int64() || right.ty.is_int64() {
                if matches!(op, BinOp::Shl | BinOp::Shr | BinOp::UShr) {
                    let code = if op == BinOp::UShr && left.ty == Ty::U64 {
                        "IBX1090"
                    } else {
                        "IBX1091"
                    };
                    self.diags.error(
                        code,
                        span,
                        "Raw `<<`, `>>`, and `>>>` are forbidden on `i64`/`u64`",
                        "JS BigInt shifts throw on `>>>` and do not mask shift counts mod 64.",
                        "Use `i64Shl`, `i64Shr`, `u64Shl`, `u64Shr`, `u64Rotl`, or `u64Rotr`.",
                    );
                    return err_expr(span);
                }
                self.expect_type(left.ty, right.ty, span, "64-bit bitwise operation");
                return Expr::unbranded(
                    left.ty,
                    span,
                    ExprKind::Bin {
                        op,
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                );
            }
            if !matches!(left.ty, Ty::I32 | Ty::U32) || !matches!(right.ty, Ty::I32 | Ty::U32) {
                self.diags.error(
                    "IBX1003",
                    span,
                    format!(
                        "Bitwise operator requires `i32`/`u32` operands, found `{}` and `{}`",
                        left.ty.display(&self.types),
                        right.ty.display(&self.types)
                    ),
                    "Convert floats explicitly with `i32(x)` or `u32(x)` before bitwise operations.",
                    "Wrap operands with `i32(...)` or `u32(...)`.",
                );
                return err_expr(span);
            }
            // JS-faithful bitwise result domain (universal erased-TS correspondence):
            // - `>>>` is always unsigned `u32` (JS logical right shift)
            // - `& | ^ << >>` ALWAYS produce signed `i32` (matching JS ToInt32 semantics identically;
            //   wrap with `>>> 0` to obtain `u32`). Constant-masked `x & 1023` yields `i32` directly
            //   with zero cast ceremony and Tnum proves `[0, 1023]` for downstream casts/bounds!
            let out_ty = match op {
                BinOp::UShr => Ty::U32,
                _ => Ty::I32,
            };
            return Expr {
                ty: out_ty,
                span,
                brand: None,
                kind: ExprKind::Bin {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
            };
        }

        if !left.ty.is_numeric() || !right.ty.is_numeric() {
            self.diags.error(
                "IBX1003",
                span,
                format!(
                    "Numeric operator requires numeric operands, found `{}` and `{}`",
                    left.ty.display(&self.types),
                    right.ty.display(&self.types)
                ),
                "Arithmetic and ordering operators operate only on `i32`, `u32`, and `f64`.",
                "Ensure both operands have matching numeric types.",
            );
            return err_expr(span);
        }

        self.expect_type(left.ty, right.ty, span, "binary operation");
        let res_ty = if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
            Ty::Bool
        } else {
            left.ty
        };
        // Option A (v0.7.0): ALL integer `+`, `-`, `*` on `i32`, `u32`, `i53` are exact-or-trap
        // (and mathematical exact inside specs)! Explicit wrapping uses `| 0`, `>>> 0`, or `Math.imul`.
        if res_ty.is_int() && matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
            let res = Expr {
                ty: res_ty,
                span,
                brand: None,
                kind: ExprKind::I53Bin {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                    unchecked: in_spec,
                    spec_exact: in_spec,
                },
            };
            if in_spec {
                let (bits, has64) = crate::check_i64::spec_int_magnitude_bits(&res);
                if has64 && bits > 128 {
                    self.diags.error(
                        "IBX1093",
                        span,
                        "64-bit contract expression exceeds exact 128-bit magnitude representability",
                        "Mathematical contract arithmetic (`IbxI128`) represents exact signed values up to `±(2^128 - 1)`; wider chains cannot preserve exact BigInt parity.",
                        "Simplify the contract or split into bounded sub-properties.",
                    );
                    return err_expr(span);
                }
            }
            return res;
        }
        Expr {
            ty: res_ty,
            span,
            brand: None,
            kind: ExprKind::Bin {
                op,
                left: Box::new(left),
                right: Box::new(right),
            },
        }
    }

}

fn is_bigint_or_neg_lit(e: &Expression<'_>) -> bool {
    match e {
        Expression::BigIntLiteral(_) => true,
        Expression::UnaryExpression(u)
            if u.operator == UnaryOperator::UnaryNegation
                && matches!(u.argument, Expression::BigIntLiteral(_)) =>
        {
            true
        }
        _ => false,
    }
}

fn is_numeric_or_neg_lit(e: &Expression<'_>) -> bool {
    match e {
        Expression::NumericLiteral(_) => true,
        Expression::UnaryExpression(u)
            if u.operator == UnaryOperator::UnaryNegation
                && matches!(u.argument, Expression::NumericLiteral(_)) =>
        {
            true
        }
        _ => false,
    }
}

pub(crate) fn is_print_call(callee: &Expression<'_>) -> bool {
    match callee {
        Expression::Identifier(id) => id.name == "print",
        Expression::StaticMemberExpression(m) => {
            matches!(&m.object, Expression::Identifier(o) if o.name == "console")
                && matches!(m.property.name.as_str(), "log" | "info" | "warn" | "error")
        }
        _ => false,
    }
}

#[inline]
pub(crate) fn err_expr(span: u32) -> Expr {
    Expr {
        ty: Ty::Error,
        span,
        brand: None,
        kind: ExprKind::LitI32(0),
    }
}
