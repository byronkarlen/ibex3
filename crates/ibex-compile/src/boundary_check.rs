//! Opt-in compile-time TypeScript boundary truth checks (`ibex3c --check-boundaries`,
//! `LLP 0018.004 §2.2`).
//!
//! Emits ONLY existing verified `.ibc` opcodes into opt-in dev/test `.ibc` builds:
//! - Zero new VM opcodes, zero `dispatch*.c` edits, byte-identical `.ibc` when disabled.
//! - Strictly TS-faithful semantics: `number` == `typeof v === "number"` (includes `NaN`),
//!   `{}` == non-nullish (`v !== null && v !== undefined`), `void` ignored, no `Object.freeze`,
//!   no sync return check on `async` functions, skips `as any`/`as unknown`/`as const` and
//!   empty-literal accumulators (`{} as Acc`, `[] as T[]`).
//! - Never pretends to be `tsc`: generics, imported cross-file types, mapped/conditional/
//!   indexed-access/function types, and shadowed local types are recorded honestly in
//!   [`BoundaryReport::unchecked`].
//!
//! @ref LLP 0018.004#22-focused-opt-in---check-boundaries-cratesibex-compilesrcboundary_checkrs — TS boundary truth lowering & unchecked diagnostics

use std::collections::HashSet;

use ibex_bc::Opcode;
use oxc_ast::ast::*;

pub(crate) use crate::boundary_types::{
    BoundaryCtx, CheckType, LoweredType, ReturnEpilogue, collect_local_type_names, describe_type,
    exceeds_inline_depth, has_checked_ts_wrapper, is_empty_literal_idiom, is_trust_boundary_expr,
};
use crate::lower::Lower;
use crate::scope::Unit;
use crate::Result;

/// Controls which `as T` / `<T>expr` assertions are instrumented under `--check-boundaries`.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub enum BoundaryCastScope {
    /// Default: check `x!` everywhere, concrete exported non-async params/returns, and `as T`
    /// casts wrapping trust boundaries (`JSON.parse(...)`, `tools.*(...)`, `await ...`, or
    /// function call results). Avoids false positives on internal cast idioms.
    #[default]
    TrustBoundaries,
    /// Check all concrete `as T` / `<T>expr` casts (still skipping `as any`/`as unknown`/
    /// `as const` and empty-literal accumulators `{} as Acc`, `[] as T[]`).
    AllConcrete,
}

/// First-order plain-data TypeScript type representation lowered from in-file AST syntax.
#[derive(Clone, Debug, PartialEq)]
pub enum BoundaryType {
    String,
    Number,
    Boolean,
    Null,
    Undefined,
    Void,
    BigInt,
    Symbol,
    LiteralString(String),
    LiteralNumber(f64),
    LiteralBool(bool),
    Array(Box<BoundaryType>),
    Tuple(Vec<BoundaryType>),
    Object(Vec<BoundaryField>),
    Union(Vec<BoundaryType>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct BoundaryField {
    pub name: String,
    pub ty: BoundaryType,
    pub optional: bool,
}

/// Diagnostic recording a TS type annotation or cast that `--check-boundaries` honestly skipped.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UncheckedBoundaryDiagnostic {
    pub file: String,
    pub line: u32,
    pub col: u32,
    pub kind: String,
    pub type_name: String,
    pub reason: String,
}

/// Extracted concrete signature of an exported function (reused by `ibex-verify` `SchemaExplorer`).
#[derive(Clone, Debug, PartialEq)]
pub struct ExportedFunctionSignature {
    pub name: String,
    pub is_async: bool,
    pub params: Vec<(String, Option<BoundaryType>)>,
    pub return_type: Option<BoundaryType>,
}

/// Summary emitted alongside a `--check-boundaries` compilation.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct BoundaryReport {
    pub instrumented_non_null: usize,
    pub instrumented_casts: usize,
    pub instrumented_params: usize,
    pub instrumented_returns: usize,
    pub exported_signatures: Vec<ExportedFunctionSignature>,
    pub unchecked: Vec<UncheckedBoundaryDiagnostic>,
}

impl BoundaryReport {
    /// Merge another module's boundary report into `self`.
    pub fn merge(&mut self, other: BoundaryReport) {
        self.instrumented_non_null += other.instrumented_non_null;
        self.instrumented_casts += other.instrumented_casts;
        self.instrumented_params += other.instrumented_params;
        self.instrumented_returns += other.instrumented_returns;
        self.exported_signatures.extend(other.exported_signatures);
        self.unchecked.extend(other.unchecked);
    }
}

impl<'a> Lower<'_, '_, 'a> {
    /// Initialize per-unit generic/local type shadows and (for exported units with a concrete
    /// return annotation) a shared return epilogue placed outside all `try`/`catch`/`finally` pads.
    pub(crate) fn init_boundary_unit(&mut self, unit: Unit<'a>) -> Result<()> {
        let Some(bctx) = self.boundary else {
            return Ok(());
        };
        let shadow_span = match unit {
            Unit::Function(f) => Some(f.span.start),
            Unit::Arrow(f) => Some(f.span.start),
            Unit::ResumableDriver(outer_id) => match self.analysis.functions[outer_id as usize] {
                Unit::Function(f) => Some(f.span.start),
                Unit::Arrow(f) => Some(f.span.start),
                _ => None,
            },
            Unit::EmptyConstructor(c) => Some(c.span.start),
            Unit::DerivedEmptyConstructor(cid)
            | Unit::ClassFieldInit(cid)
            | Unit::ClassStaticField(cid, _)
            | Unit::ClassStaticBlock(cid, _) => {
                Some(self.analysis.classes[cid as usize].class.span.start)
            }
            _ => None,
        };
        if let Some(span) = shadow_span {
            self.type_shadows
                .extend(bctx.shadows_for_span(span).iter().cloned());
        }
        if !bctx.is_exported_unit(unit) {
            return Ok(());
        }
        let ret_ann = match unit {
            Unit::Function(f) => f.return_type.as_deref(),
            Unit::Arrow(f) => f.return_type.as_deref(),
            _ => None,
        };
        let Some(ann) = ret_ann else {
            return Ok(());
        };
        let mut visiting = HashSet::new();
        match bctx.lower_ts_type(&ann.type_annotation, 0, &mut visiting, &self.type_shadows) {
            LoweredType::Ignore => {}
            LoweredType::Unchecked { type_name, reason } => {
                bctx.record_unchecked(ann.span.start, "return", type_name, reason);
            }
            LoweredType::Concrete(ct) => {
                if exceeds_inline_depth(&ct, 0) {
                    bctx.record_unchecked(
                        ann.span.start,
                        "return",
                        describe_type(&ct),
                        "inline boundary check depth limit (4) exceeded".into(),
                    );
                } else {
                    let reg = self.alloc()?;
                    self.local_top = self.next_reg;
                    self.emit(Opcode::LoadUndef, &[reg]);
                    let label = self.ir.label();
                    self.return_epilogue = Some(ReturnEpilogue {
                        label,
                        reg,
                        ty: ct,
                        span_start: ann.span.start,
                    });
                }
            }
        }
        Ok(())
    }

    pub(crate) fn push_local_type_shadows(&mut self, stmts: &[Statement<'a>]) -> usize {
        let saved = self.type_shadows.len();
        if self.boundary.is_some() {
            collect_local_type_names(stmts, &mut self.type_shadows);
        }
        saved
    }

    pub(crate) fn pop_type_shadows(&mut self, saved: usize) {
        self.type_shadows.truncate(saved);
    }

    pub(crate) fn statements_with_type_shadows(&mut self, stmts: &[Statement<'a>]) -> Result<()> {
        let saved = self.push_local_type_shadows(stmts);
        let res = self.statements(stmts);
        self.pop_type_shadows(saved);
        res
    }

    pub(crate) fn emit_arrow_expr_return(&mut self, value: u8) {
        if let Some(epi) = &self.return_epilogue {
            let (reg, lbl) = (epi.reg, epi.label);
            self.mov(reg, value);
            self.ir.jump(lbl);
        } else {
            self.emit(Opcode::Ret, &[value]);
        }
    }

    /// Emit the shared function return boundary epilogue outside all exception handlers,
    /// including fallthrough `undefined` validation. Returns `true` if a `Ret` was emitted.
    pub(crate) fn finish_return_epilogue(&mut self, fell_through: bool) -> Result<bool> {
        let Some(epi) = self.return_epilogue.take() else {
            return Ok(false);
        };
        let Some(bctx) = self.boundary else {
            return Ok(false);
        };
        if fell_through {
            self.emit(Opcode::LoadUndef, &[epi.reg]);
        }
        self.ir.bind(epi.label);
        let prev_span = self.ir.set_span(Some(epi.span_start));
        let (_, _, site) = bctx.format_site(epi.span_start);
        bctx.report.borrow_mut().instrumented_returns += 1;
        let res = self.emit_type_assert(epi.reg, &epi.ty, "return", "return value", &site);
        self.ir.set_span(prev_span);
        res?;
        self.emit(Opcode::Ret, &[epi.reg]);
        Ok(true)
    }

    pub(crate) fn lower_ts_non_null(
        &mut self,
        e: &TSNonNullExpression<'a>,
        dst: u8,
    ) -> Result<()> {
        self.expr_into(&e.expression, dst)?;
        self.emit_non_null_guard(dst, e.span.start)
    }

    pub(crate) fn emit_non_null_guard(&mut self, reg: u8, span_start: u32) -> Result<()> {
        let Some(bctx) = self.boundary else {
            return Ok(());
        };
        let (_, _, site) = bctx.format_site(span_start);
        bctx.report.borrow_mut().instrumented_non_null += 1;
        let mark = self.mark();
        let ok = self.ir.label();
        let fail = self.ir.label();
        self.branch_nullish(reg, fail)?;
        self.ir.jump(ok);
        self.ir.bind(fail);
        self.emit_boundary_type_error(&format!(
            "BoundaryTruthError [non-null] at {site}: expected non-nullish value"
        ))?;
        self.ir.bind(ok);
        self.release(mark);
        Ok(())
    }

    pub(crate) fn lower_ts_as(&mut self, e: &TSAsExpression<'a>, dst: u8) -> Result<()> {
        self.expr_into(&e.expression, dst)?;
        self.maybe_emit_cast_check(&e.expression, &e.type_annotation, dst, e.span.start)
    }

    pub(crate) fn lower_ts_type_assertion(
        &mut self,
        e: &TSTypeAssertion<'a>,
        dst: u8,
    ) -> Result<()> {
        self.expr_into(&e.expression, dst)?;
        self.maybe_emit_cast_check(&e.expression, &e.type_annotation, dst, e.span.start)
    }

    fn maybe_emit_cast_check(
        &mut self,
        inner_expr: &Expression<'a>,
        type_ann: &TSType<'_>,
        val_reg: u8,
        span_start: u32,
    ) -> Result<()> {
        let Some(bctx) = self.boundary else {
            return Ok(());
        };
        if is_empty_literal_idiom(inner_expr) {
            return Ok(());
        }
        if bctx.scope == BoundaryCastScope::TrustBoundaries && !is_trust_boundary_expr(inner_expr) {
            return Ok(());
        }
        let mut visiting = HashSet::new();
        match bctx.lower_ts_type(type_ann, 0, &mut visiting, &self.type_shadows) {
            LoweredType::Ignore => Ok(()),
            LoweredType::Unchecked { type_name, reason } => {
                bctx.record_unchecked(span_start, "cast", type_name, reason);
                Ok(())
            }
            LoweredType::Concrete(ct) => {
                if exceeds_inline_depth(&ct, 0) {
                    bctx.record_unchecked(
                        span_start,
                        "cast",
                        describe_type(&ct),
                        "inline boundary check depth limit (4) exceeded".into(),
                    );
                    return Ok(());
                }
                let (_, _, site) = bctx.format_site(span_start);
                bctx.report.borrow_mut().instrumented_casts += 1;
                self.emit_type_assert(val_reg, &ct, "$", &format!("as {}", describe_type(&ct)), &site)
            }
        }
    }

    pub(crate) fn check_param_boundary(
        &mut self,
        unit: Unit<'a>,
        index: usize,
        param: &FormalParameter<'a>,
        reg: u8,
    ) -> Result<()> {
        let Some(bctx) = self.boundary else {
            return Ok(());
        };
        if !bctx.is_exported_unit(unit) {
            return Ok(());
        }
        let Some(ann) = &param.type_annotation else {
            return Ok(());
        };
        let mut visiting = HashSet::new();
        let lowered = bctx.lower_ts_type(&ann.type_annotation, 0, &mut visiting, &self.type_shadows);
        match lowered {
            LoweredType::Ignore => Ok(()),
            LoweredType::Unchecked { type_name, reason } => {
                bctx.record_unchecked(param.span.start, "param", type_name, reason);
                Ok(())
            }
            LoweredType::Concrete(mut ct) => {
                if param.optional {
                    ct = CheckType::Union(vec![ct, CheckType::Undefined]);
                }
                if exceeds_inline_depth(&ct, 0) {
                    bctx.record_unchecked(
                        param.span.start,
                        "param",
                        describe_type(&ct),
                        "inline boundary check depth limit (4) exceeded".into(),
                    );
                    return Ok(());
                }
                let (_, _, site) = bctx.format_site(param.span.start);
                bctx.report.borrow_mut().instrumented_params += 1;
                let pname = match &param.pattern {
                    BindingPattern::BindingIdentifier(id) => id.name.as_str().to_owned(),
                    _ => format!("param#{index}"),
                };
                self.emit_type_assert(reg, &ct, &pname, &format!("param {pname}"), &site)
            }
        }
    }

    pub(crate) fn check_rest_param_boundary(
        &mut self,
        unit: Unit<'a>,
        rest: &FormalParameterRest<'a>,
        reg: u8,
    ) -> Result<()> {
        let Some(bctx) = self.boundary else {
            return Ok(());
        };
        if !bctx.is_exported_unit(unit) {
            return Ok(());
        }
        let Some(ann) = &rest.type_annotation else {
            return Ok(());
        };
        let mut visiting = HashSet::new();
        match bctx.lower_ts_type(&ann.type_annotation, 0, &mut visiting, &self.type_shadows) {
            LoweredType::Ignore => Ok(()),
            LoweredType::Unchecked { type_name, reason } => {
                bctx.record_unchecked(rest.span.start, "param", type_name, reason);
                Ok(())
            }
            LoweredType::Concrete(ct) => {
                if exceeds_inline_depth(&ct, 0) {
                    bctx.record_unchecked(
                        rest.span.start,
                        "param",
                        describe_type(&ct),
                        "inline boundary check depth limit (4) exceeded".into(),
                    );
                    return Ok(());
                }
                let (_, _, site) = bctx.format_site(rest.span.start);
                bctx.report.borrow_mut().instrumented_params += 1;
                let pname = match &rest.rest.argument {
                    BindingPattern::BindingIdentifier(id) => format!("...{}", id.name.as_str()),
                    _ => "...rest".to_owned(),
                };
                self.emit_type_assert(reg, &ct, &pname, &format!("param {pname}"), &site)
            }
        }
    }

    /// Check outer TS boundary wrappers matching `unwrap_ts` (stops at parentheses).
    pub(crate) fn emit_outer_ts_wrappers(&mut self, expr: &Expression<'a>, reg: u8) -> Result<()> {
        self.emit_outer_ts_wrappers_inner(expr, reg, false)
    }

    /// Check outer TS boundary wrappers matching `unwrap_parens_and_ts` (traverses parentheses).
    pub(crate) fn emit_outer_ts_wrappers_parens(
        &mut self,
        expr: &Expression<'a>,
        reg: u8,
    ) -> Result<()> {
        self.emit_outer_ts_wrappers_inner(expr, reg, true)
    }

    fn emit_outer_ts_wrappers_inner(
        &mut self,
        expr: &Expression<'a>,
        reg: u8,
        include_parens: bool,
    ) -> Result<()> {
        if self.boundary.is_none() {
            return Ok(());
        }
        // Collect wrappers outermost -> innermost, then validate innermost -> outermost.
        let mut cur = expr;
        let mut wrappers: Vec<&Expression<'a>> = Vec::new();
        loop {
            match cur {
                Expression::ParenthesizedExpression(e) if include_parens => cur = &e.expression,
                Expression::TSNonNullExpression(e) => {
                    wrappers.push(cur);
                    cur = &e.expression;
                }
                Expression::TSAsExpression(e) => {
                    wrappers.push(cur);
                    cur = &e.expression;
                }
                Expression::TSTypeAssertion(e) => {
                    wrappers.push(cur);
                    cur = &e.expression;
                }
                Expression::TSSatisfiesExpression(e) => cur = &e.expression,
                Expression::TSInstantiationExpression(e) => cur = &e.expression,
                _ => break,
            }
        }
        for w in wrappers.into_iter().rev() {
            match w {
                Expression::TSNonNullExpression(e) => {
                    self.emit_non_null_guard(reg, e.span.start)?;
                }
                Expression::TSAsExpression(e) => {
                    self.maybe_emit_cast_check(&e.expression, &e.type_annotation, reg, e.span.start)?;
                }
                Expression::TSTypeAssertion(e) => {
                    self.maybe_emit_cast_check(&e.expression, &e.type_annotation, reg, e.span.start)?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Check `!` / `as T` / `<T>` wrappers on the loaded value of a compound assignment or update
    /// target (`x!++`, `x! += 1`, `obj.n!++`, etc.).
    pub(crate) fn emit_simple_target_ts_wrappers(
        &mut self,
        target: &SimpleAssignmentTarget<'a>,
        reg: u8,
    ) -> Result<()> {
        if self.boundary.is_none() {
            return Ok(());
        }
        match target {
            SimpleAssignmentTarget::TSNonNullExpression(e) => {
                self.emit_outer_ts_wrappers_parens(&e.expression, reg)?;
                self.emit_non_null_guard(reg, e.span.start)?;
            }
            SimpleAssignmentTarget::TSAsExpression(e) => {
                self.emit_outer_ts_wrappers_parens(&e.expression, reg)?;
                self.maybe_emit_cast_check(&e.expression, &e.type_annotation, reg, e.span.start)?;
            }
            SimpleAssignmentTarget::TSTypeAssertion(e) => {
                self.emit_outer_ts_wrappers_parens(&e.expression, reg)?;
                self.maybe_emit_cast_check(&e.expression, &e.type_annotation, reg, e.span.start)?;
            }
            SimpleAssignmentTarget::TSSatisfiesExpression(e) => {
                self.emit_outer_ts_wrappers_parens(&e.expression, reg)?;
            }
            _ => {}
        }
        Ok(())
    }

    fn emit_boundary_type_error(&mut self, msg: &str) -> Result<()> {
        self.throw_internal_type_error(msg)
    }

    fn emit_type_assert(
        &mut self,
        val_reg: u8,
        ty: &CheckType,
        path: &str,
        context: &str,
        site: &str,
    ) -> Result<()> {
        // For concrete objects, check each field individually so error reports the exact failing field path.
        if let CheckType::Object(fields) = ty {
            let mark = self.mark();
            let obj_ok = self.ir.label();
            let obj_fail = self.ir.label();
            self.emit_is_plain_object(val_reg, obj_ok, obj_fail)?;
            self.ir.bind(obj_fail);
            self.emit_boundary_type_error(&format!(
                "BoundaryTruthError [{context}] at {site} ({path}): expected object"
            ))?;
            self.ir.bind(obj_ok);
            for field in fields {
                let fmark = self.mark();
                let fval = self.alloc()?;
                self.get_id(fval, val_reg, &field.name)?;
                let fpath = format!("{path}.{}", field.name);
                if field.optional {
                    let skip_opt = self.ir.label();
                    let undef = self.alloc()?;
                    self.emit(Opcode::LoadUndef, &[undef]);
                    self.ir.branch(Opcode::JStrictEq, &[fval, undef], skip_opt);
                    self.emit_type_assert(fval, &field.ty, &fpath, context, site)?;
                    self.ir.bind(skip_opt);
                } else {
                    self.emit_type_assert(fval, &field.ty, &fpath, context, site)?;
                }
                self.release(fmark);
            }
            self.release(mark);
            return Ok(());
        }

        let mark = self.mark();
        let ok_lbl = self.ir.label();
        let fail_lbl = self.ir.label();
        self.emit_type_predicate(val_reg, ty, ok_lbl, fail_lbl)?;
        self.ir.bind(fail_lbl);
        self.emit_boundary_type_error(&format!(
            "BoundaryTruthError [{context}] at {site} ({path}): expected {}",
            describe_type(ty)
        ))?;
        self.ir.bind(ok_lbl);
        self.release(mark);
        Ok(())
    }

    fn emit_is_plain_object(
        &mut self,
        val_reg: u8,
        ok_lbl: crate::ir::Label,
        fail_lbl: crate::ir::Label,
    ) -> Result<()> {
        let mark = self.mark();
        let tmp = self.alloc()?;
        let expected = self.alloc()?;
        self.emit(Opcode::LoadNull, &[tmp]);
        self.ir.branch(Opcode::JStrictEq, &[val_reg, tmp], fail_lbl);
        self.emit(Opcode::TypeOf, &[tmp, val_reg]);
        self.string(expected, "object");
        self.ir.branch(Opcode::JStrictNeq, &[tmp, expected], fail_lbl);
        let is_arr = self.emit_array_is_array(val_reg)?;
        self.ir.branch(Opcode::JTrue, &[is_arr], fail_lbl);
        self.ir.jump(ok_lbl);
        self.release(mark);
        Ok(())
    }

    /// Unspoofable fast path via `BuiltinId::IsFastArray` (408) with zero-IC fallback to
    /// `Array.isArray` only for non-fast object candidates (subclasses, proxies, tagged arrays).
    fn emit_array_is_array(&mut self, val_reg: u8) -> Result<u8> {
        let res = self.alloc()?;
        let mark = self.mark();
        self.call_builtin(res, crate::class::BUILTIN_IS_FAST_ARRAY, &[val_reg])?;
        let done = self.ir.label();
        self.ir.branch(Opcode::JTrue, &[res], done);
        let tmp = self.alloc()?;
        let obj_str = self.alloc()?;
        self.emit(Opcode::LoadNull, &[tmp]);
        self.ir.branch(Opcode::JStrictEq, &[val_reg, tmp], done);
        self.emit(Opcode::TypeOf, &[tmp, val_reg]);
        self.string(obj_str, "object");
        self.ir.branch(Opcode::JStrictNeq, &[tmp, obj_str], done);
        let global = self.alloc()?;
        let key = self.alloc()?;
        let arr_ctor = self.alloc()?;
        let is_arr_fn = self.alloc()?;
        self.emit(Opcode::LoadGlobal, &[global]);
        self.string(key, "Array");
        self.emit(Opcode::GetByVal, &[arr_ctor, global, key]);
        self.string(key, "isArray");
        self.emit(Opcode::GetByVal, &[is_arr_fn, arr_ctor, key]);
        self.call_registers(res, is_arr_fn, Some(arr_ctor), &[val_reg])?;
        self.ir.bind(done);
        self.release(mark);
        Ok(res)
    }

    fn emit_type_predicate(
        &mut self,
        val_reg: u8,
        ty: &CheckType,
        ok_lbl: crate::ir::Label,
        fail_lbl: crate::ir::Label,
    ) -> Result<()> {
        let mark = self.mark();
        match ty {
            CheckType::String
            | CheckType::Number
            | CheckType::Boolean
            | CheckType::BigInt
            | CheckType::Symbol => {
                let tag = match ty {
                    CheckType::String => "string",
                    CheckType::Number => "number",
                    CheckType::Boolean => "boolean",
                    CheckType::BigInt => "bigint",
                    CheckType::Symbol => "symbol",
                    _ => unreachable!(),
                };
                let got = self.alloc()?;
                let exp = self.alloc()?;
                self.emit(Opcode::TypeOf, &[got, val_reg]);
                self.string(exp, tag);
                self.ir.branch(Opcode::JStrictEq, &[got, exp], ok_lbl);
                self.ir.jump(fail_lbl);
            }
            CheckType::Null => {
                let null_r = self.alloc()?;
                self.emit(Opcode::LoadNull, &[null_r]);
                self.ir.branch(Opcode::JStrictEq, &[val_reg, null_r], ok_lbl);
                self.ir.jump(fail_lbl);
            }
            CheckType::Undefined => {
                let undef_r = self.alloc()?;
                self.emit(Opcode::LoadUndef, &[undef_r]);
                self.ir.branch(Opcode::JStrictEq, &[val_reg, undef_r], ok_lbl);
                self.ir.jump(fail_lbl);
            }
            CheckType::NonNullish => {
                self.branch_nullish(val_reg, fail_lbl)?;
                self.ir.jump(ok_lbl);
            }
            CheckType::LiteralString(s) => {
                let lit = self.alloc()?;
                self.string(lit, s);
                self.ir.branch(Opcode::JStrictEq, &[val_reg, lit], ok_lbl);
                self.ir.jump(fail_lbl);
            }
            CheckType::LiteralNumber(n) => {
                let lit = self.alloc()?;
                self.number(lit, *n)?;
                self.ir.branch(Opcode::JStrictEq, &[val_reg, lit], ok_lbl);
                self.ir.jump(fail_lbl);
            }
            CheckType::LiteralBool(b) => {
                let lit = self.alloc()?;
                self.emit(if *b { Opcode::LoadTrue } else { Opcode::LoadFalse }, &[lit]);
                self.ir.branch(Opcode::JStrictEq, &[val_reg, lit], ok_lbl);
                self.ir.jump(fail_lbl);
            }
            CheckType::Array(elem_ty) => {
                let is_arr = self.emit_array_is_array(val_reg)?;
                self.ir.branch(Opcode::JFalse, &[is_arr], fail_lbl);
                let idx = self.alloc()?;
                let len = self.alloc()?;
                let one = self.alloc()?;
                let cond = self.alloc()?;
                let elem = self.alloc()?;
                self.number(idx, 0.0)?;
                self.get_id(len, val_reg, "length")?;
                self.number(one, 1.0)?;
                let loop_hdr = self.ir.label();
                let elem_ok = self.ir.label();
                self.ir.bind(loop_hdr);
                self.emit(Opcode::Lt, &[cond, idx, len]);
                self.ir.branch(Opcode::JFalse, &[cond], ok_lbl);
                self.emit(Opcode::GetByVal, &[elem, val_reg, idx]);
                self.emit_type_predicate(elem, elem_ty, elem_ok, fail_lbl)?;
                self.ir.bind(elem_ok);
                self.emit(Opcode::Add, &[idx, idx, one]);
                self.ir.jump(loop_hdr);
            }
            CheckType::Tuple(elems) => {
                let is_arr = self.emit_array_is_array(val_reg)?;
                self.ir.branch(Opcode::JFalse, &[is_arr], fail_lbl);
                let len = self.alloc()?;
                let exp_len = self.alloc()?;
                self.get_id(len, val_reg, "length")?;
                self.number(exp_len, elems.len() as f64)?;
                self.ir.branch(Opcode::JStrictNeq, &[len, exp_len], fail_lbl);
                for (i, ety) in elems.iter().enumerate() {
                    let imark = self.mark();
                    let k = self.alloc()?;
                    let elem = self.alloc()?;
                    self.number(k, i as f64)?;
                    self.emit(Opcode::GetByVal, &[elem, val_reg, k]);
                    let next_lbl = self.ir.label();
                    self.emit_type_predicate(elem, ety, next_lbl, fail_lbl)?;
                    self.ir.bind(next_lbl);
                    self.release(imark);
                }
                self.ir.jump(ok_lbl);
            }
            CheckType::Object(fields) => {
                let obj_ok = self.ir.label();
                self.emit_is_plain_object(val_reg, obj_ok, fail_lbl)?;
                self.ir.bind(obj_ok);
                for field in fields {
                    let fmark = self.mark();
                    let fval = self.alloc()?;
                    self.get_id(fval, val_reg, &field.name)?;
                    let next_lbl = self.ir.label();
                    if field.optional {
                        let undef = self.alloc()?;
                        self.emit(Opcode::LoadUndef, &[undef]);
                        self.ir.branch(Opcode::JStrictEq, &[fval, undef], next_lbl);
                    }
                    self.emit_type_predicate(fval, &field.ty, next_lbl, fail_lbl)?;
                    self.ir.bind(next_lbl);
                    self.release(fmark);
                }
                self.ir.jump(ok_lbl);
            }
            CheckType::Union(arms) => {
                for arm in arms {
                    let next_arm = self.ir.label();
                    self.emit_type_predicate(val_reg, arm, ok_lbl, next_arm)?;
                    self.ir.bind(next_arm);
                }
                self.ir.jump(fail_lbl);
            }
        }
        self.release(mark);
        Ok(())
    }
}
