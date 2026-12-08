//! Parametric generic functions via Skolemized single-checker reuse (`LLP 0020.009 M2.1`).
//!
//! Design:
//! 1. **Pass 3.5 (Skolemized parametric check):** Every generic function template is checked ONCE
//!    at declaration time by binding each type parameter `T_k` to a fresh opaque rigid Skolem
//!    `StructDef { is_skolem: true }` and running the existing concrete `Checker` unchanged.
//!    Duck-typed operations (`+`, `===`, field access, `{}` construction, `ValueArray<T>`,
//!    `SlabView<T>`, `print`) fail at declaration time even if the function is never called.
//! 2. **Theorem-lock surface:** Before discarding the throwaway Skolem IR and restoring
//!    `TypeArena`, a canonical positional `TemplateSpecSurface` is snapshotted onto
//!    `Module::template_specs` so `--spec-lock` detects contract weakening, tier drops, or
//!    uninstantiation (`IBX4001`) across all concrete specializations.
//! 3. **Demand-driven monomorphization:** Concrete calls (`unwrapOr(opt, def)` or explicit
//!    `unwrapOr<UserId>(opt, def)`) infer nominal `NomTy` type arguments (with 2-pass value-first
//!    then callback-arrow inference), enforce `MAX_GENERIC_DEPTH`/`MAX_GENERIC_INSTANCES`
//!    (`IBX1047`), and lower deterministic C++17-safe specializations (`c_safe_mangle`).
//!
//! @ref LLP 0020.009#4-milestone-2--v011b-parametric-generic-functions-skolemized-checker-reuse

use oxc_allocator::Allocator;
use oxc_ast::ast::*;
use oxc_parser::{ParseOptions, Parser};
use oxc_span::{GetSpan, SourceType};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::check::{Checker, FnCtx, FnSig};
use crate::check_expr::err_expr;
use crate::check_v011::{
    MAX_GENERIC_DEPTH, MAX_GENERIC_INSTANCES, c_safe_mangle, nom_ty_mangle_part,
};
use crate::ir::*;
use crate::types::*;

/// Parsed metadata for a top-level generic function template `function f<T, U>(...): ...`.
#[derive(Clone, Debug)]
pub(crate) struct GenericFnDef {
    pub name: String,
    pub sym: SymId,
    pub type_params: Vec<SymId>,
    pub src_start: u32,
    pub src_end: u32,
    pub decl_span: u32,
}

impl Checker {
    /// Register a top-level generic function declaration in Pass 3 (validating type parameters
    /// and rejecting entry-file `export function f<T>` with `IBX1014`).
    pub(crate) fn register_generic_fn(
        &mut self,
        f: &oxc_ast::ast::Function<'_>,
        exported: bool,
        decl_span: u32,
    ) {
        if f.r#async || f.generator {
            self.diags.error(
                "IBX1005",
                f.span.start,
                "`async` and generator functions are outside the Ibex TS kernel core",
                "Synchronous kernels compile to unboxed native code with zero state-machine allocation.",
                "Remove `async` / `*` from this generic function.",
            );
        }
        let Some(id) = &f.id else {
            self.diags.error(
                "IBX1005",
                f.span.start,
                "Anonymous top-level generic functions are forbidden in `.ibx.ts`",
                "Every top-level function must have a static symbol name.",
                "Give the function an explicit name.",
            );
            return;
        };
        let name = id.name.to_string();
        if crate::check_v010::is_reserved_intrinsic_name(&name) {
            self.diags.error(
                "IBX1006",
                f.span.start,
                format!("Generic function `{name}` shadows a reserved Ibex TS built-in intrinsic"),
                "Built-in intrinsics cannot be redefined by user functions.",
                format!("Rename `{name}` to a non-reserved identifier."),
            );
        }
        if exported {
            self.diags.error(
                "IBX1014",
                decl_span,
                format!(
                    "Exported generic function `{name}` cannot cross the flat FFI boundary (`LLP 0020.009 M2.1`)"
                ),
                "Generic functions monomorphize per call site and have no single flat C/Rust/Swift/Kotlin ABI symbol.",
                format!(
                    "Keep `{name}` internal (remove `export`) or wrap concrete instantiations in non-generic `export function` entrypoints."
                ),
            );
        }
        let sym = self.interner.intern(&name);
        if self.fn_by_sym.contains_key(&sym) || self.generic_fns.contains_key(&sym) {
            self.diags.error(
                "IBX1009",
                f.span.start,
                format!("Duplicate function definition `{name}`"),
                "Every top-level function in a compiled `.ibx.ts` unit must have a unique name.",
                format!("Rename one of the `{name}` definitions."),
            );
            return;
        }
        let Some(tp_decl) = &f.type_parameters else {
            return;
        };
        let mut type_params = Vec::with_capacity(tp_decl.params.len());
        let mut seen = HashSet::default();
        for tp in &tp_decl.params {
            if tp.constraint.is_some() {
                self.diags.error(
                    "IBX1005",
                    tp.span.start,
                    format!(
                        "`extends` constraint on generic function parameter `{}` is not supported (`LLP 0020.009 M2.1`)",
                        tp.name.name
                    ),
                    "Ibex TS v0.11 admits unconstrained parametric polymorphism only; pass operations explicitly as callback parameters.",
                    format!("Remove `extends ...` from `{}` and pass any required operation as a callback parameter.", tp.name.name),
                );
            }
            if tp.default.is_some() {
                self.diags.error(
                    "IBX1005",
                    tp.span.start,
                    format!(
                        "Default type argument on generic function parameter `{}` is not supported",
                        tp.name.name
                    ),
                    "Generic function type parameters must be unconstrained and without defaults.",
                    format!("Remove the default type argument from `{}`.", tp.name.name),
                );
            }
            let psym = self.interner.intern(tp.name.name.as_str());
            if !seen.insert(psym) {
                self.diags.error(
                    "IBX1005",
                    tp.span.start,
                    format!("Duplicate type parameter `{}` on generic function `{name}`", tp.name.name),
                    "Each generic type parameter must have a distinct name.",
                    "Rename the duplicate type parameter.",
                );
                continue;
            }
            type_params.push(psym);
        }
        let def = GenericFnDef {
            name,
            sym,
            type_params,
            src_start: f.span.start,
            src_end: f.span.end,
            decl_span,
        };
        self.generic_fns.insert(sym, def);
        self.generic_fn_order.push(sym);
    }

    /// Build a space-padded source buffer whose `[src_start..src_end]` matches `self.src` byte-for-byte,
    /// guaranteeing every Oxc span inside the re-parsed generic function equals the original file span!
    fn padded_generic_fn_source(&self, def: &GenericFnDef) -> String {
        let start = def.src_start as usize;
        let end = def.src_end as usize;
        let slice = self.src.get(start..end).unwrap_or("");
        let mut buf = String::with_capacity(end);
        for _ in 0..start {
            buf.push(' ');
        }
        buf.push_str(slice);
        buf
    }

    /// Pass 3.5: Skolemized single-checker parametric verification of every generic function template.
    /// Runs ONCE per template (even if uncalled!), snapshots its canonical `TemplateSpecSurface` for
    /// `--spec-lock`, and restores `TypeArena` + caches cleanly so zero Skolem state leaks out.
    pub(crate) fn check_generic_fn_templates(&mut self) {
        let order = self.generic_fn_order.clone();
        for sym in order {
            let Some(def) = self.generic_fns.get(&sym).cloned() else {
                continue;
            };
            let padded = self.padded_generic_fn_source(&def);
            let allocator = Allocator::default();
            let parsed = Parser::new(&allocator, &padded, SourceType::ts().with_module(true))
                .with_options(ParseOptions::default())
                .parse();
            let Some(Statement::FunctionDeclaration(f)) = parsed.program.body.first() else {
                continue;
            };

            // Snapshot ALL checker state that Skolemized checking may touch.
            let ty_snap = self.types.snapshot();
            let saved_syn_fns = self.synthetic_fns.len();
            let saved_anon = self.anon_struct_cache.clone();
            let saved_gen_ty_cache = self.generic_type_cache.clone();
            let saved_gen_ty_origin = self.generic_type_origin.clone();
            let saved_gen_ty_count = self.generic_inst_count;
            let saved_gen_fn_cache = self.generic_fn_cache.clone();
            let saved_gen_fn_sigs = self.generic_fn_sigs.clone();
            let saved_gen_fn_count = self.generic_fn_inst_count;
            let saved_cb_counts = self.cb_name_counts.clone();
            let prev_in_skolem = self.in_skolem_check;
            self.in_skolem_check = true;

            // Bind each `T_k` to a fresh opaque rigid Skolem struct with deterministic positional name.
            let saved_tp_len = self.active_type_params.len();
            for (k, &tp_sym) in def.type_params.iter().enumerate() {
                let sk_name = format!("ibx_tparam_{k}");
                let sk_sym = self.interner.intern(&sk_name);
                let sid = self.types.add_struct(StructDef {
                    id: StructId(0),
                    name: sk_name,
                    sym: sk_sym,
                    fields: Vec::new(),
                    kind_tag: None,
                    kind_str_tag: None,
                    c_size: 8,
                    c_align: 8,
                    slab_stride: None,
                    is_internal_only: true,
                    is_skolem: true,
                    span_start: def.decl_span,
                });
                self.active_type_params
                    .push((tp_sym, NomTy::plain(Ty::Struct(sid))));
            }

            let skolem_id = FnId((self.fn_sigs.len() + self.synthetic_fns.len()) as u32);
            if let Some(skolem_sig) = self.build_fn_sig(f, false, def.decl_span, skolem_id, None) {
                let skolem_fn = self.check_fn_body(skolem_sig, f);
                // Snapshot canonical pre-monomorph TemplateSpecSurface for `--spec-lock` BEFORE restoring TypeArena!
                let tmp_mod = Module {
                    filename: self.filename.clone(),
                    interner: std::mem::take(&mut self.interner),
                    types: std::mem::take(&mut self.types),
                    globals: std::mem::take(&mut self.globals),
                    functions: Vec::new(),
                    template_specs: Vec::new(),
                    gen_sms: Vec::new(),
                };
                let surface =
                    crate::spec_guard::snapshot_template_spec(&skolem_fn, &tmp_mod, &self.diags);
                self.interner = tmp_mod.interner;
                self.types = tmp_mod.types;
                self.globals = tmp_mod.globals;
                self.generic_template_specs.push(surface);
            }

            // Restore snapshots so ZERO Skolem structs, Skolem unions, or throwaway fns leak!
            self.active_type_params.truncate(saved_tp_len);
            self.in_skolem_check = prev_in_skolem;
            self.types.restore_snapshot(ty_snap);
            self.synthetic_fns.truncate(saved_syn_fns);
            self.anon_struct_cache = saved_anon;
            self.generic_type_cache = saved_gen_ty_cache;
            self.generic_type_origin = saved_gen_ty_origin;
            self.generic_inst_count = saved_gen_ty_count;
            self.generic_fn_cache = saved_gen_fn_cache;
            self.generic_fn_sigs = saved_gen_fn_sigs;
            self.generic_fn_inst_count = saved_gen_fn_count;
            self.cb_name_counts = saved_cb_counts;
        }
    }

    /// Type-check and monomorphize a call to a generic function template `fn_name<A, B>(args)`
    /// or inferred `fn_name(args)`.
    pub(crate) fn check_generic_fn_call(
        &mut self,
        tmpl_sym: SymId,
        c: &CallExpression<'_>,
        expected: Option<Ty>,
        ctx: &mut FnCtx,
    ) -> Expr {
        let span = c.span.start;
        let Some(def) = self.generic_fns.get(&tmpl_sym).cloned() else {
            return err_expr(span);
        };
        let padded = self.padded_generic_fn_source(&def);
        let allocator = Allocator::default();
        let parsed = Parser::new(&allocator, &padded, SourceType::ts().with_module(true))
            .with_options(ParseOptions::default())
            .parse();
        let Some(Statement::FunctionDeclaration(f)) = parsed.program.body.first() else {
            return err_expr(span);
        };

        if c.arguments.len() != f.params.items.len() {
            self.diags.error(
                "IBX1010",
                span,
                format!(
                    "Generic function `{}` expects {} argument(s), got {}",
                    def.name,
                    f.params.items.len(),
                    c.arguments.len()
                ),
                "Calls must match the exact parameter count.",
                format!("Pass {} argument(s) to `{}`.", f.params.items.len(), def.name),
            );
            return err_expr(span);
        }

        // Step 1: Resolve explicit `<A, B>` type arguments OR infer them from call arguments (2-pass).
        let mut prechecked_args: Vec<Option<Expr>> = vec![None; c.arguments.len()];
        let nom_args: Vec<NomTy> = if let Some(ta) = &c.type_arguments {
            if ta.params.len() != def.type_params.len() {
                self.diags.error(
                    "IBX1010",
                    span,
                    format!(
                        "Generic function `{}` expects {} type argument(s), got {}",
                        def.name,
                        def.type_params.len(),
                        ta.params.len()
                    ),
                    "Explicit type argument count must match the generic function declaration.",
                    format!("Provide exactly {} type argument(s) to `{}`.", def.type_params.len(), def.name),
                );
                return err_expr(span);
            }
            let mut resolved = Vec::with_capacity(ta.params.len());
            for arg_ty in &ta.params {
                let q = self.resolve_qual_type(arg_ty);
                if !self.validate_generic_value_arg(q, arg_ty.span().start, &def.name) {
                    return err_expr(span);
                }
                resolved.push(q.nom);
            }
            resolved
        } else {
            match self.infer_generic_fn_type_args(&def, f, c, expected, ctx, &mut prechecked_args) {
                Some(inferred) => inferred,
                None => return err_expr(span),
            }
        };

        // Step 2: Specialize (or fetch cached) concrete `FnId` for `(tmpl_sym, nom_args)`.
        let Some(fn_id) = self.instantiate_generic_fn(&def, f, nom_args, span) else {
            return err_expr(span);
        };
        let Some(sig) = self.lookup_fn_sig(fn_id).cloned() else {
            return err_expr(span);
        };

        // Step 3: If the specialized signature has `ViewBundle<T>` params, expand bundles cleanly!
        if let Some(flat_args) = self.check_fn_call_with_bundles(&sig, c, ctx) {
            return Expr::branded(
                sig.ret_ty,
                span,
                ExprKind::Call {
                    callee: fn_id,
                    args: flat_args,
                },
                sig.ret_brand,
            );
        }
        // Check any remaining arguments (e.g. callbacks / literals needing expected type) and validate brands/types!
        let mut args = Vec::with_capacity(sig.params.len());
        for (idx, a) in c.arguments.iter().enumerate() {
            let expected_ty = sig.params[idx].2;
            let expr = if let Some(prev) = prechecked_args[idx].take() {
                prev
            } else {
                self.check_arg(a, Some(expected_ty), ctx)
            };
            self.expect_type(
                expected_ty,
                expr.ty,
                expr.span,
                &format!("argument {} of `{}`", idx + 1, def.name),
            );
            self.expect_brand(
                sig.param_brands.get(idx).copied().flatten(),
                self.infer_expr_brand(&expr, ctx),
                expected_ty,
                expr.span,
                &format!("argument {} of `{}`", idx + 1, def.name),
            );
            self.check_va_call_arg(expected_ty, &expr);
            args.push(expr);
        }
        Expr::branded(
            sig.ret_ty,
            span,
            ExprKind::Call {
                callee: fn_id,
                args,
            },
            sig.ret_brand,
        )
    }

    /// 2-pass call-site type argument inference:
    ///   Pass A: Check concrete non-callback arguments and unify them with parameter AST types.
    ///   Pass B: Use solved params to check callback arguments (arrows or named fns) and solve
    ///           remaining return type params (e.g. `U` in `mapOption(opt, (x) => ...)`).
    fn infer_generic_fn_type_args(
        &mut self,
        def: &GenericFnDef,
        f: &oxc_ast::ast::Function<'_>,
        c: &CallExpression<'_>,
        expected: Option<Ty>,
        ctx: &mut FnCtx,
        prechecked_args: &mut [Option<Expr>],
    ) -> Option<Vec<NomTy>> {
        let mut bindings: HashMap<SymId, NomTy> = HashMap::default();
        let tp_set: HashSet<SymId> = def.type_params.iter().copied().collect();

        // Pass A: non-function-typed parameters first!
        for (idx, p) in f.params.items.iter().enumerate() {
            let Some(ann) = &p.type_annotation else {
                continue;
            };
            if is_ts_fn_type(&ann.type_annotation)
                || crate::check_view_bundle::named_view_bundle_sym(self, &ann.type_annotation)
                    .is_some()
            {
                continue;
            }
            let arg_expr = self.check_arg(&c.arguments[idx], None, ctx);
            if arg_expr.ty == Ty::Error {
                return None;
            }
            let arg_brand = self.infer_expr_brand(&arg_expr, ctx);
            let arg_nom = NomTy::new(arg_expr.ty, arg_brand);
            self.unify_ts_type_with_nom(
                &ann.type_annotation,
                arg_nom,
                &tp_set,
                &mut bindings,
                arg_expr.span,
                &def.name,
            );
            prechecked_args[idx] = Some(arg_expr);
        }

        // Pass B: callback / function-typed parameters (`(x: T) => U`)!
        for (idx, p) in f.params.items.iter().enumerate() {
            let Some(ann) = &p.type_annotation else {
                continue;
            };
            let Some(fn_ty) = unwrap_ts_fn_type(&ann.type_annotation) else {
                continue;
            };
            let Some(arg_ast) = c.arguments[idx].as_expression() else {
                continue;
            };
            // Push currently solved type params so callback param types resolve cleanly.
            let saved_tp = self.active_type_params.len();
            for (&psym, &nom) in &bindings {
                self.active_type_params.push((psym, nom));
            }
            let mut cb_param_qs = Vec::with_capacity(fn_ty.params.items.len());
            let mut all_cb_params_known = true;
            for cp in &fn_ty.params.items {
                if let Some(cp_ann) = &cp.type_annotation {
                    if self.ts_type_mentions_unbound_tp(&cp_ann.type_annotation, &tp_set, &bindings) {
                        all_cb_params_known = false;
                        break;
                    }
                    cb_param_qs.push(self.resolve_qual_type(&cp_ann.type_annotation));
                } else {
                    all_cb_params_known = false;
                    break;
                }
            }
            if all_cb_params_known {
                // Determine callback return QualTy either from a named fn ref or by checking the arrow with inferred return.
                let ret_nom_opt: Option<(NomTy, Option<Expr>)> = match arg_ast {
                    Expression::Identifier(id) => {
                        let fsym = self.interner.get(id.name.as_str());
                        fsym.and_then(|s| self.fn_by_sym.get(&s).copied())
                            .map(|fid| {
                                let fsig = &self.fn_sigs[fid.0 as usize];
                                (NomTy::new(fsig.ret_ty, fsig.ret_brand), None)
                            })
                    }
                    Expression::ArrowFunctionExpression(arrow) => {
                        let ret_already_known = !self.ts_type_mentions_unbound_tp(
                            &fn_ty.return_type.type_annotation,
                            &tp_set,
                            &bindings,
                        );
                        let exp_ret_q = if ret_already_known {
                            self.resolve_qual_type(&fn_ty.return_type.type_annotation)
                        } else {
                            QualTy::plain(Ty::Error)
                        };
                        let exp_sig_id = self.types.intern_fn_sig_qual(cb_param_qs, exp_ret_q);
                        let prev_in = self.in_fn_call_arg;
                        self.in_fn_call_arg = true;
                        let arrow_expr =
                            self.check_non_capturing_arrow(arrow, Some(Ty::Fn(exp_sig_id)), ctx);
                        self.in_fn_call_arg = prev_in;
                        if let Ty::Fn(actual_sig_id) = arrow_expr.ty {
                            let actual_ret = self.types.fn_sig(actual_sig_id).ret.nom;
                            Some((actual_ret, Some(arrow_expr)))
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                self.active_type_params.truncate(saved_tp);
                if let Some((ret_nom, maybe_expr)) = ret_nom_opt {
                    self.unify_ts_type_with_nom(
                        &fn_ty.return_type.type_annotation,
                        ret_nom,
                        &tp_set,
                        &mut bindings,
                        arg_ast.span().start,
                        &def.name,
                    );
                    if let Some(ae) = maybe_expr {
                        prechecked_args[idx] = Some(ae);
                    }
                }
            } else {
                self.active_type_params.truncate(saved_tp);
            }
        }

        // Optional Pass C: if an expected return type was provided (e.g. `const x: Option<i32> = none()`), unify return type!
        if bindings.len() < def.type_params.len()
            && let Some(exp_ty) = expected
            && let Some(rt) = &f.return_type
        {
            self.unify_ts_type_with_nom(
                &rt.type_annotation,
                NomTy::plain(exp_ty),
                &tp_set,
                &mut bindings,
                c.span.start,
                &def.name,
            );
        }

        let mut out = Vec::with_capacity(def.type_params.len());
        for &tp_sym in &def.type_params {
            let Some(&nom) = bindings.get(&tp_sym) else {
                let tp_name = self.interner.resolve(tp_sym).to_owned();
                self.diags.error(
                    "IBX1005",
                    c.span.start,
                    format!(
                        "Cannot infer type argument `{tp_name}` for generic function `{}`",
                        def.name
                    ),
                    "Every generic type parameter must be determined by the call arguments or explicit `<...>` type arguments.",
                    format!("Pass explicit type arguments: `{}<...>(...)`.", def.name),
                );
                return None;
            };
            let q = QualTy::new(nom.ty, nom.brand, None);
            if !self.validate_generic_value_arg(q, c.span.start, &def.name) {
                return None;
            }
            out.push(nom);
        }
        Some(out)
    }

    fn ts_type_mentions_unbound_tp(
        &self,
        ty: &TSType<'_>,
        tp_set: &HashSet<SymId>,
        bindings: &HashMap<SymId, NomTy>,
    ) -> bool {
        match ty {
            TSType::TSParenthesizedType(p) => {
                self.ts_type_mentions_unbound_tp(&p.type_annotation, tp_set, bindings)
            }
            TSType::TSTypeReference(r) => {
                if let TSTypeName::IdentifierReference(id) = &r.type_name
                    && let Some(sym) = self.interner.get(id.name.as_str())
                    && tp_set.contains(&sym)
                    && !bindings.contains_key(&sym)
                {
                    return true;
                }
                if let Some(ta) = &r.type_arguments {
                    return ta
                        .params
                        .iter()
                        .any(|a| self.ts_type_mentions_unbound_tp(a, tp_set, bindings));
                }
                false
            }
            TSType::TSTypeLiteral(lit) => lit.members.iter().any(|m| {
                if let TSSignature::TSPropertySignature(p) = m
                    && let Some(ann) = &p.type_annotation
                {
                    self.ts_type_mentions_unbound_tp(&ann.type_annotation, tp_set, bindings)
                } else {
                    false
                }
            }),
            TSType::TSUnionType(u) => u
                .types
                .iter()
                .any(|t| self.ts_type_mentions_unbound_tp(t, tp_set, bindings)),
            TSType::TSFunctionType(ft) => {
                ft.params.items.iter().any(|p| {
                    p.type_annotation.as_ref().is_some_and(|a| {
                        self.ts_type_mentions_unbound_tp(&a.type_annotation, tp_set, bindings)
                    })
                }) || self.ts_type_mentions_unbound_tp(
                    &ft.return_type.type_annotation,
                    tp_set,
                    bindings,
                )
            }
            _ => false,
        }
    }

    /// Structurally match a generic parameter AST type against a concrete argument `NomTy`.
    fn unify_ts_type_with_nom(
        &mut self,
        pat: &TSType<'_>,
        actual: NomTy,
        tp_set: &HashSet<SymId>,
        bindings: &mut HashMap<SymId, NomTy>,
        span: u32,
        fn_name: &str,
    ) {
        if actual.ty == Ty::Error {
            return;
        }
        match pat {
            TSType::TSParenthesizedType(p) => {
                self.unify_ts_type_with_nom(&p.type_annotation, actual, tp_set, bindings, span, fn_name);
            }
            TSType::TSTypeReference(r) => {
                let TSTypeName::IdentifierReference(id) = &r.type_name else {
                    return;
                };
                let name = id.name.as_str();
                if matches!(name, "In" | "Out" | "InOut" | "Readonly" | "Value")
                    && let Some(inner) = r.type_arguments.as_ref().and_then(|a| a.params.first())
                {
                    self.unify_ts_type_with_nom(inner, actual, tp_set, bindings, span, fn_name);
                    return;
                }
                if name == "FixedArray"
                    && let Some(ta) = &r.type_arguments
                    && let Some(elem_pat) = ta.params.first()
                    && let Ty::FixedArray(fid, _) = actual.ty
                {
                    let elem_ty = self.types.fixed_array_def(fid).elem;
                    self.unify_ts_type_with_nom(
                        elem_pat,
                        NomTy::plain(elem_ty),
                        tp_set,
                        bindings,
                        span,
                        fn_name,
                    );
                    return;
                }
                let Some(sym) = self.interner.get(name) else {
                    return;
                };
                if tp_set.contains(&sym) {
                    if let Some(&prev) = bindings.get(&sym) {
                        if prev != actual {
                            let tp_name = self.interner.resolve(sym).to_owned();
                            if prev.ty == actual.ty && prev.brand != actual.brand {
                                self.expect_brand(
                                    prev.brand,
                                    actual.brand,
                                    prev.ty,
                                    span,
                                    &format!("inferred type parameter `{tp_name}` of `{fn_name}`"),
                                );
                            } else {
                                self.expect_type(
                                    prev.ty,
                                    actual.ty,
                                    span,
                                    &format!("inferred type parameter `{tp_name}` of `{fn_name}`"),
                                );
                            }
                        }
                    } else {
                        bindings.insert(sym, actual);
                    }
                    return;
                }
                // Generic POD container match: e.g. `Option<T>` against `Option_UserId` via `generic_type_origin`!
                if let Some(ta) = &r.type_arguments
                    && let Some((orig_sym, orig_args)) =
                        self.generic_type_origin.get(&actual.ty).cloned()
                    && orig_sym == sym
                    && orig_args.len() == ta.params.len()
                {
                    for (pat_arg, actual_arg) in ta.params.iter().zip(orig_args) {
                        self.unify_ts_type_with_nom(
                            pat_arg, actual_arg, tp_set, bindings, span, fn_name,
                        );
                    }
                }
            }
            _ => {}
        }
    }

    /// Instantiate (or look up cached) concrete specialization of `def` at `nom_args`.
    fn instantiate_generic_fn(
        &mut self,
        def: &GenericFnDef,
        f: &oxc_ast::ast::Function<'_>,
        nom_args: Vec<NomTy>,
        span: u32,
    ) -> Option<FnId> {
        let key = (def.sym, nom_args.clone());
        if let Some(&fid) = self.generic_fn_cache.get(&key) {
            return Some(fid);
        }
        if self.generic_fn_inst_stack.contains(&key)
            || self.generic_fn_inst_stack.len() >= MAX_GENERIC_DEPTH
        {
            self.diags.error(
                "IBX1047",
                span,
                format!(
                    "Cyclic or excessively deep generic function instantiation involving `{}` (max depth {MAX_GENERIC_DEPTH})",
                    def.name
                ),
                "AOT monomorphization forbids unbounded polymorphic recursion across expanding type arguments.",
                "Break the polymorphic type-argument recursion.",
            );
            return None;
        }
        if self.generic_fn_inst_count >= MAX_GENERIC_INSTANCES {
            self.diags.error(
                "IBX1047",
                span,
                format!(
                    "Generic function instantiation budget exceeded ({MAX_GENERIC_INSTANCES} distinct specializations)"
                ),
                "AOT monomorphization bounds total specialized functions per module.",
                "Reduce the number of distinct generic function instantiations in this module.",
            );
            return None;
        }

        let parts: Vec<String> = nom_args
            .iter()
            .map(|&a| nom_ty_mangle_part(a, &self.types, &self.interner))
            .collect();
        let mangled_name = c_safe_mangle(&def.name, &parts);

        let slot = self.synthetic_fns.len();
        let fn_id = FnId((self.fn_sigs.len() + slot) as u32);

        // Bind type parameters before building the concrete signature.
        let saved_tp = self.active_type_params.len();
        for (&tp_sym, &nom) in def.type_params.iter().zip(&nom_args) {
            self.active_type_params.push((tp_sym, nom));
        }

        let Some(sig) = self.build_fn_sig(f, false, def.decl_span, fn_id, Some(mangled_name)) else {
            self.active_type_params.truncate(saved_tp);
            return None;
        };

        // Reserve `synthetic_fns[slot]` + cache BEFORE lowering body so self-recursion at the same
        // `nom_args` and nested arrows/specializations get unique, collision-free `FnId`s!
        let placeholder_sym = sig.sym;
        self.synthetic_fns.push(crate::ir::Function {
            id: fn_id,
            name: sig.name.clone(),
            sym: placeholder_sym,
            exported: false,
            params: Vec::new(),
            ret_ty: sig.ret_ty,
            ret_range: sig.ret_range,
            ret_brand: sig.ret_brand,
            body_open_brace_end: def.decl_span,
            locals: Vec::new(),
            body: Vec::new(),
            req: sig.req,
            entry_exclusivity_pairs: Vec::new(),
            guaranteed_disjoint_pairs: Vec::new(),
            written_params: Vec::new(),
            unchecked_depends_on_requires: false,
            unchecked_ok_under_boundary: false,
            is_monomorph_clone: true,
            is_synthetic_cb: false,
            is_comptime_only: false,
            max_out_specs: Vec::new(),
            bundle_params: Vec::new(),
            source_template_sym: Some(def.sym),
            span: def.decl_span,
        });
        self.generic_fn_cache.insert(key.clone(), fn_id);
        self.generic_fn_sigs.insert(fn_id, sig.clone());
        self.generic_fn_inst_stack.push(key);
        self.generic_fn_inst_count += 1;

        let mut func = self.check_fn_body(sig, f);
        func.is_monomorph_clone = true;
        func.source_template_sym = Some(def.sym);
        self.synthetic_fns[slot] = func;

        self.generic_fn_inst_stack.pop();
        self.active_type_params.truncate(saved_tp);
        Some(fn_id)
    }

    /// Look up either a top-level concrete `FnSig` or a specialized generic `FnSig`.
    pub(crate) fn lookup_fn_sig(&self, fn_id: FnId) -> Option<&FnSig> {
        let idx = fn_id.0 as usize;
        if idx < self.fn_sigs.len() {
            Some(&self.fn_sigs[idx])
        } else {
            self.generic_fn_sigs.get(&fn_id)
        }
    }
}

fn unwrap_ts_fn_type<'a>(mut ty: &'a TSType<'a>) -> Option<&'a TSFunctionType<'a>> {
    while let TSType::TSParenthesizedType(p) = ty {
        ty = &p.type_annotation;
    }
    if let TSType::TSFunctionType(ft) = ty {
        Some(ft)
    } else {
        None
    }
}

fn is_ts_fn_type(ty: &TSType<'_>) -> bool {
    unwrap_ts_fn_type(ty).is_some()
}
