//! Pure-Rust sound type checker and TypedIR lowerer directly over Oxc's AST (`oxc_parser`).
//!
//! Zero external `tsc` process; collects all `IBXxxxx` diagnostics in one pass without fail-fast.
//!
//! @ref LLP 0020#1-settled-language-design-v01-typed-kernel-core — pure-Rust Oxc checker

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use oxc_allocator::Allocator;
use oxc_ast::ast::*;
use oxc_parser::{ParseOptions, Parser};
use oxc_span::{GetSpan, SourceType};

use crate::check_refine::unwrap_value_struct_literal;
use crate::check_spec::scan_pragmas;
use crate::diag::{DiagBag, Diagnostic};
use crate::ir::*;
use crate::types::*;

/// Check and lower an `.ibx.ts` source string into a `TypedIR` [`Module`].
pub fn check_source(filename: &str, src: &str) -> Result<Module, Vec<Diagnostic>> {
    let (module, diags) = check_source_with_partial(filename, src, false);
    if !diags.is_empty() {
        Err(diags)
    } else {
        Ok(module.expect("module present when no diagnostics"))
    }
}

/// Check and lower an `.ibx.ts` source string, returning the partial `TypedIR` [`Module`]
/// even when type errors occurred (so structural certification diagnostics can run in one pass).
pub(crate) fn check_source_with_partial(
    filename: &str,
    src: &str,
    allow_mangled_imports: bool,
) -> (Option<Module>, Vec<Diagnostic>) {
    let allocator = Allocator::default();
    let source_type = SourceType::ts().with_module(true);
    let parsed = Parser::new(&allocator, src, source_type)
        .with_options(ParseOptions::default())
        .parse();

    let mut diags = DiagBag::new(filename, src);
    if !parsed.diagnostics.is_empty() {
        for d in &parsed.diagnostics {
            let off = d
                .labels
                .first()
                .map(|l| l.offset())
                .unwrap_or(0);
            diags.error(
                "IBX0001",
                off,
                format!("Syntax error: {}", d.message),
                "Ibex TS source must parse cleanly as valid TypeScript.",
                "Fix the syntax error at this span.",
            );
        }
        return (None, diags.into_vec());
    }

    let (req_by_line, allow_lines, pragma_errors) = scan_pragmas(src);
    for (line, col) in allow_lines {
        diags.error_at_line(
            "IBX1013",
            line,
            col,
            "`@ibx:allow` dynamic escape hatches are forbidden inside `.ibx.ts` files",
            "Escape hatches inside `.ibx.ts` break native soundness and bit-identical lowering.",
            "Remove `@ibx:allow`; keep dynamic/untyped code in a regular `.ts` file that calls this `.ibx.ts` kernel across the typed seam.",
        );
    }
    for (line, col, msg) in pragma_errors {
        diags.error_at_line(
            "IBX1043",
            line,
            col,
            msg,
            "Every certification property must be recognized and enforced; silent drops are forbidden.",
            "Use a valid property (`no-alloc`, `bounds-eliminated`, `disjoint-buffers`, `terminates`/`total`, `no-trap`, `pure`, `bit-exact`, `trap-atomic`, `finite`, `no-mutable-global`), or use `certify(...)`.",
        );
    }

    let mut checker = Checker::new(filename, src, diags, req_by_line, allow_mangled_imports);
    let module = checker.check_program(&parsed.program);
    (Some(module), checker.diags.into_vec())
}

#[derive(Clone)]
pub(crate) struct FnSig {
    pub id: FnId,
    pub name: String,
    pub sym: SymId,
    pub exported: bool,
    pub params: Vec<(String, SymId, Ty, ParamMode, u32)>,
    pub param_brands: Vec<Option<SymId>>,
    pub param_ranges: Vec<Option<(i128, i128)>>,
    pub logical_params: Vec<crate::check_view_bundle::LogicalParam>,
    pub bundle_params: Vec<BundleParamMeta>,
    pub ret_ty: Ty,
    pub ret_brand: Option<SymId>,
    pub ret_range: Option<(i128, i128)>,
    pub req: CertReq,
    pub span: u32,
}

#[derive(Clone, Copy)]
pub(crate) enum Binding {
    Local(LocalId),
    Global(GlobalId),
}

#[derive(Clone)]
pub(crate) struct SlabRowCursor {
    pub slab: Expr,
    pub struct_id: StructId,
    pub index: Expr,
}

pub(crate) struct FnCtx {
    pub locals: Vec<LocalDecl>,
    pub scopes: Vec<HashMap<SymId, LocalId>>,
    pub slab_cursors: Vec<HashMap<SymId, SlabRowCursor>>,
    pub slab_layouts: Vec<HashMap<SymId, Vec<crate::check_v010::SlabLayoutEntry>>>,
    pub struct_views: Vec<HashMap<SymId, crate::check_struct_view::StructViewBinding>>,
    pub struct_view_layouts: Vec<HashMap<SymId, Vec<crate::check_struct_view::StructViewLayoutEntry>>>,
    pub string_keys: Vec<HashMap<SymId, Vec<Vec<u8>>>>,
    pub bundle_locals: Vec<HashMap<SymId, crate::check_view_bundle::LocalBundleBinding>>,
    pub arenas: Vec<HashMap<SymId, crate::check_arena::ArenaBinding>>,
    pub arena_owned_bufs: HashSet<LocalId>,
    pub immutable_ivs: HashSet<LocalId>,
    pub narrowed: HashMap<LocalId, (UnionId, i32, StructId)>,
    pub local_brands: HashMap<LocalId, SymId>,
    pub ret_ty: Ty,
    pub ret_brand: Option<SymId>,
    pub loop_depth: u32,
    pub in_spec: bool,
    pub allow_old: bool,
    pub allow_result: bool,
    pub result_alias: Option<SymId>,
    pub fn_req: CertReq,
    pub max_out_specs: Vec<MaxOutSpec>,
    pub loop_req_stack: Vec<CertReq>,
}

impl FnCtx {
    pub fn new(ret_ty: Ty) -> Self {
        Self {
            locals: Vec::new(),
            scopes: vec![HashMap::default()],
            slab_cursors: vec![HashMap::default()],
            slab_layouts: vec![HashMap::default()],
            struct_views: vec![HashMap::default()],
            struct_view_layouts: vec![HashMap::default()],
            string_keys: vec![HashMap::default()],
            bundle_locals: vec![HashMap::default()],
            arenas: vec![HashMap::default()],
            arena_owned_bufs: HashSet::default(),
            immutable_ivs: HashSet::default(),
            narrowed: HashMap::default(),
            local_brands: HashMap::default(),
            ret_ty,
            ret_brand: None,
            loop_depth: 0,
            in_spec: false,
            allow_old: false,
            allow_result: false,
            result_alias: None,
            fn_req: CertReq::default(),
            max_out_specs: Vec::new(),
            loop_req_stack: Vec::new(),
        }
    }

    pub fn push_scope(&mut self) {
        self.scopes.push(HashMap::default());
        self.slab_cursors.push(HashMap::default());
        self.slab_layouts.push(HashMap::default());
        self.struct_views.push(HashMap::default());
        self.struct_view_layouts.push(HashMap::default());
        self.string_keys.push(HashMap::default());
        self.bundle_locals.push(HashMap::default());
        self.arenas.push(HashMap::default());
    }

    pub fn pop_scope(&mut self) {
        self.scopes.pop();
        self.slab_cursors.pop();
        self.slab_layouts.pop();
        self.struct_views.pop();
        self.struct_view_layouts.pop();
        self.string_keys.pop();
        self.bundle_locals.pop();
        self.arenas.pop();
    }

    pub fn lookup_struct_view(&self, sym: SymId) -> Option<&crate::check_struct_view::StructViewBinding> {
        for scope in self.struct_views.iter().rev() {
            if let Some(sv) = scope.get(&sym) {
                return Some(sv);
            }
        }
        None
    }

    pub fn lookup_struct_view_layout(
        &self,
        sym: SymId,
    ) -> Option<&[crate::check_struct_view::StructViewLayoutEntry]> {
        for scope in self.struct_view_layouts.iter().rev() {
            if let Some(entries) = scope.get(&sym) {
                return Some(entries);
            }
        }
        None
    }

    pub fn lookup_slab_layout(&self, sym: SymId) -> Option<&[crate::check_v010::SlabLayoutEntry]> {
        for scope in self.slab_layouts.iter().rev() {
            if let Some(entries) = scope.get(&sym) {
                return Some(entries);
            }
        }
        None
    }

    pub fn lookup_string_keys(&self, sym: SymId) -> Option<&[Vec<u8>]> {
        for scope in self.string_keys.iter().rev() {
            if let Some(keys) = scope.get(&sym) {
                return Some(keys);
            }
        }
        None
    }

    pub fn lookup_slab_cursor(&self, sym: SymId) -> Option<&SlabRowCursor> {
        for scope in self.slab_cursors.iter().rev() {
            if let Some(c) = scope.get(&sym) {
                return Some(c);
            }
        }
        None
    }

    pub fn add_local(&mut self, name: String, sym: SymId, ty: Ty, is_const: bool, is_param: bool) -> LocalId {
        self.add_local_with_mode(name, sym, ty, is_const, is_param, ParamMode::InOut, false)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn add_local_with_mode(
        &mut self,
        name: String,
        sym: SymId,
        ty: Ty,
        is_const: bool,
        is_param: bool,
        param_mode: ParamMode,
        is_readonly: bool,
    ) -> LocalId {
        let id = LocalId(self.locals.len() as u32);
        self.locals.push(LocalDecl {
            id,
            name,
            sym,
            ty,
            is_const,
            is_param,
            is_readonly,
            param_mode,
            range: None,
            brand: None,
            is_capture: false,
            arena_origin: None,
        });
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(sym, id);
        }
        id
    }

    pub fn lookup(&self, sym: SymId) -> Option<LocalId> {
        for scope in self.scopes.iter().rev() {
            if let Some(&id) = scope.get(&sym) {
                return Some(id);
            }
        }
        None
    }

    pub fn local(&self, id: LocalId) -> &LocalDecl {
        &self.locals[id.0 as usize]
    }
}

pub(crate) struct Checker {
    pub filename: String,
    pub src: String,
    pub diags: DiagBag,
    pub interner: Interner,
    pub types: TypeArena,
    pub type_aliases: HashMap<SymId, Ty>,
    /// Preserved ownership mode for buffer type aliases (e.g. `type Input = In<Int32Array>`).
    pub type_alias_modes: HashMap<SymId, ParamMode>,
    /// Preserved refinement range for `Ranged<...>` type aliases.
    pub type_alias_ranges: HashMap<SymId, (i128, i128)>,
    /// Preserved nominal brand tag for `Brand<T, "Tag">` type aliases.
    pub type_alias_brands: HashMap<SymId, SymId>,
    pub global_brands: HashMap<GlobalId, SymId>,
    pub globals: Vec<GlobalDecl>,
    pub global_by_sym: HashMap<SymId, GlobalId>,
    pub fn_sigs: Vec<FnSig>,
    pub fn_by_sym: HashMap<SymId, FnId>,
    pub req_by_line: HashMap<u32, CertReq>,
    pub kind_sym: SymId,
    pub synthetic_fns: Vec<crate::ir::Function>,
    pub outer_capture_syms: HashSet<SymId>,
    /// Active downward capture environment while type-checking an inline arrow callback (`LLP 0020.009 M1.3`).
    pub capture_env: Option<crate::check_v02::CaptureEnv>,
    /// Current enclosing function name (used for deterministic content-hashed arrow callback naming).
    pub cur_fn_name: String,
    /// Per-enclosing-function arrow name disambiguator when identical arrow text appears twice.
    pub cb_name_counts: HashMap<String, u32>,
    /// `true` strictly while checking a direct call argument whose expected type is `Ty::Fn`.
    pub in_fn_call_arg: bool,
    pub const_i32_globals: HashMap<SymId, i32>,
    /// Single-semantics folded `const` scalar globals (`i32`/`u32`/`i53`) for `typeof CONST` & folding (`LLP 0020.009 M1.4`).
    pub const_scalars: HashMap<SymId, crate::check_v011::ConstScalar>,
    /// Erasable `as const` constant namespaces (`const Token = { Ident: 0, ... } as const`).
    pub const_namespaces: HashMap<SymId, crate::check_v011::ConstNamespace>,
    pub global_slab_layouts: HashMap<SymId, Vec<crate::check_v010::SlabLayoutEntry>>,
    pub global_struct_view_layouts: HashMap<SymId, Vec<crate::check_struct_view::StructViewLayoutEntry>>,
    pub global_string_keys: HashMap<SymId, Vec<Vec<u8>>>,
    pub match_bytes_cache: HashMap<String, FnId>,
    /// Generic POD type alias parameter name tables (`LLP 0020.009 M1.1`).
    pub generic_type_param_names: HashMap<SymId, Vec<SymId>>,
    /// Lowered generic POD type alias templates.
    pub generic_type_defs: HashMap<SymId, crate::check_v011::GenericTypeDef>,
    /// Demand-driven concrete generic type instantiation cache keyed strictly on `NomTy`.
    pub generic_type_cache: HashMap<(SymId, Vec<NomTy>), Ty>,
    /// Reverse map from specialized generic POD `Ty` back to `(template_sym, nom_args)` for M2 inference.
    pub generic_type_origin: HashMap<Ty, (SymId, Vec<NomTy>)>,
    /// Active instantiation stack for generic POD cycle & depth detection (`IBX1047`).
    pub generic_inst_stack: Vec<(SymId, Vec<NomTy>)>,
    pub generic_inst_count: usize,
    /// Structural intern cache for inline anonymous `Value<{ readonly ... }>` structs (`LLP 0020.009 M1.2`).
    pub anon_struct_cache: HashMap<Vec<(String, QualTy)>, StructId>,
    /// Active generic function type-parameter bindings (used by Skolemized & concrete M2 checking).
    pub active_type_params: Vec<(SymId, NomTy)>,
    /// Generic function templates (`LLP 0020.009 M2.1`).
    pub generic_fns: HashMap<SymId, crate::check_v011_gen::GenericFnDef>,
    pub generic_fn_order: Vec<SymId>,
    pub generic_fn_cache: HashMap<(SymId, Vec<NomTy>), FnId>,
    pub generic_fn_sigs: HashMap<FnId, FnSig>,
    pub generic_fn_inst_stack: Vec<(SymId, Vec<NomTy>)>,
    pub generic_fn_inst_count: usize,
    pub generic_template_specs: Vec<crate::ir::TemplateSpecSurface>,
    pub in_skolem_check: bool,
    /// On-demand builtin `ParseF64Result` struct ID (`LLP 0020.011`).
    pub parse_f64_result_struct: Option<StructId>,
    /// Registered `type X = ViewBundle<{ ... }>` definitions (`LLP 0020.021`).
    pub view_bundles: HashMap<SymId, crate::check_view_bundle::ViewBundleDef>,
    pub pending_view_bundle_syms: HashSet<SymId>,
    /// Lowered zero-alloc `function*` state-machine metadata (`LLP 0020.022`).
    pub gen_sms: Vec<GenSmMeta>,
    /// True only when `src` was emitted by `module_link` (`LLP 0020.010 §4.1`).
    pub allow_mangled_imports: bool,
}

impl Checker {
    fn new(
        filename: &str,
        src: &str,
        diags: DiagBag,
        req_by_line: HashMap<u32, CertReq>,
        allow_mangled_imports: bool,
    ) -> Self {
        let mut interner = Interner::new();
        let kind_sym = interner.intern("kind");
        Self {
            filename: filename.to_owned(),
            src: src.to_owned(),
            diags,
            interner,
            types: TypeArena::new(),
            type_aliases: HashMap::default(),
            type_alias_modes: HashMap::default(),
            type_alias_ranges: HashMap::default(),
            type_alias_brands: HashMap::default(),
            global_brands: HashMap::default(),
            globals: Vec::new(),
            global_by_sym: HashMap::default(),
            fn_sigs: Vec::new(),
            fn_by_sym: HashMap::default(),
            req_by_line,
            kind_sym,
            synthetic_fns: Vec::new(),
            outer_capture_syms: HashSet::default(),
            capture_env: None,
            cur_fn_name: String::new(),
            cb_name_counts: HashMap::default(),
            in_fn_call_arg: false,
            const_i32_globals: HashMap::default(),
            const_scalars: HashMap::default(),
            const_namespaces: HashMap::default(),
            global_slab_layouts: HashMap::default(),
            global_struct_view_layouts: HashMap::default(),
            global_string_keys: HashMap::default(),
            match_bytes_cache: HashMap::default(),
            generic_type_param_names: HashMap::default(),
            generic_type_defs: HashMap::default(),
            generic_type_cache: HashMap::default(),
            generic_type_origin: HashMap::default(),
            generic_inst_stack: Vec::new(),
            generic_inst_count: 0,
            anon_struct_cache: HashMap::default(),
            active_type_params: Vec::new(),
            generic_fns: HashMap::default(),
            generic_fn_order: Vec::new(),
            generic_fn_cache: HashMap::default(),
            generic_fn_sigs: HashMap::default(),
            generic_fn_inst_stack: Vec::new(),
            generic_fn_inst_count: 0,
            generic_template_specs: Vec::new(),
            in_skolem_check: false,
            parse_f64_result_struct: None,
            view_bundles: HashMap::default(),
            pending_view_bundle_syms: HashSet::default(),
            gen_sms: Vec::new(),
            allow_mangled_imports,
        }
    }

    pub(crate) fn ensure_parse_f64_result_struct(&mut self) -> StructId {
        if let Some(sid) = self.parse_f64_result_struct {
            return sid;
        }
        let name = "ParseF64Result".to_owned();
        let sym = self.interner.intern(&name);
        let ok_sym = self.interner.intern("ok");
        let val_sym = self.interner.intern("value");
        let next_sym = self.interner.intern("next");
        let sid = self.types.add_struct(StructDef {
            id: StructId(0),
            name,
            sym,
            fields: vec![
                FieldDef {
                    name: "ok".to_owned(),
                    sym: ok_sym,
                    ty: Ty::Bool,
                    brand: None,
                    range: None,
                    c_offset: 0,
                    slab_offset: 0,
                },
                FieldDef {
                    name: "value".to_owned(),
                    sym: val_sym,
                    ty: Ty::F64,
                    brand: None,
                    range: None,
                    c_offset: 8,
                    slab_offset: 8,
                },
                FieldDef {
                    name: "next".to_owned(),
                    sym: next_sym,
                    ty: Ty::I32,
                    brand: None,
                    range: None,
                    c_offset: 16,
                    slab_offset: 16,
                },
            ],
            kind_tag: None,
            kind_str_tag: None,
            c_size: 24,
            c_align: 8,
            slab_stride: Some(24),
            is_internal_only: false,
            is_skolem: false,
            span_start: 0,
        });
        self.parse_f64_result_struct = Some(sid);
        sid
    }

    pub(crate) fn lookup_slab_layout<'a>(
        &'a self,
        sym: SymId,
        ctx: &'a FnCtx,
    ) -> Option<&'a [crate::check_v010::SlabLayoutEntry]> {
        ctx.lookup_slab_layout(sym).or_else(|| {
            if ctx.lookup(sym).is_some() {
                None
            } else {
                self.global_slab_layouts.get(&sym).map(Vec::as_slice)
            }
        })
    }

    pub fn req_for_span(&self, span_start: u32) -> CertReq {
        let (line, _) = self.diags.line_col(span_start);
        self.req_by_line.get(&line).copied().unwrap_or_default()
    }

    fn check_program<'a>(&mut self, program: &'a Program<'a>) -> Module {
        if !self.allow_mangled_imports {
            let empty_s = HashSet::default();
            let empty_m = HashMap::default();
            let mut no_edits = Vec::new();
            crate::module_scope::rewrite_module_scope(
                program,
                "",
                &empty_s,
                &empty_s,
                &empty_m,
                &empty_m,
                &empty_s,
                &empty_s,
                &mut no_edits,
                &mut self.diags,
            );
        }
        // Pass 0: Pre-declare struct & union names so forward references resolve cleanly.
        let mut pending_structs: Vec<(StructId, &'a [TSSignature<'a>])> = Vec::new();
        let mut pending_unions: Vec<(UnionId, &'a [TSType<'a>])> = Vec::new();
        let mut pending_aliases: Vec<(SymId, &'a TSType<'a>, u32)> = Vec::new();
        let mut pending_generic_types: Vec<(SymId, &'a TSTypeAliasDeclaration<'a>)> = Vec::new();
        let mut pending_view_bundles: Vec<(SymId, String, &'a [TSSignature<'a>], u32)> = Vec::new();
        let mut top_fns: Vec<(&'a oxc_ast::ast::Function<'a>, bool, u32)> = Vec::new();
        let mut top_vars: Vec<(&'a VariableDeclaration<'a>, bool)> = Vec::new();

        for stmt in &program.body {
            if let Statement::TSTypeAliasDeclaration(alias) = stmt
                && let Some(members) = crate::check_view_bundle::unwrap_view_bundle_literal(&alias.type_annotation)
            {
                let n = alias.id.name.to_string();
                let s = self.interner.intern(&n);
                self.pending_view_bundle_syms.insert(s);
                pending_view_bundles.push((s, n, members, alias.span.start));
                continue;
            }
            if let Statement::ExportDeclaration(exp) = stmt
                && let Declaration::TSTypeAliasDeclaration(alias) = &exp.declaration
                && let Some(members) = crate::check_view_bundle::unwrap_view_bundle_literal(&alias.type_annotation)
            {
                let n = alias.id.name.to_string();
                let s = self.interner.intern(&n);
                self.pending_view_bundle_syms.insert(s);
                pending_view_bundles.push((s, n, members, alias.span.start));
                continue;
            }
            self.collect_top_decl(
                stmt,
                false,
                &mut pending_structs,
                &mut pending_unions,
                &mut pending_aliases,
                &mut pending_generic_types,
                &mut top_fns,
                &mut top_vars,
            );
        }

        // Pre-collect `as const` constant namespaces and compile-time `const` scalars BEFORE Pass 1 aliases (`LLP 0020.009 M1.4`).
        self.precollect_const_namespaces_and_scalars(&top_vars);

        // Resolve non-generic type aliases first (e.g. `Brand`, `Ranged`, `In<T>`), then lower
        // generic POD templates, then resolve aliases that instantiate generic templates (`type UserOpt = Option<UserId>`).
        let gen_names: HashSet<String> = self
            .generic_type_param_names
            .keys()
            .map(|s| self.interner.resolve(*s).to_owned())
            .collect();
        let (gen_dep_aliases, plain_aliases): (Vec<_>, Vec<_>) = pending_aliases
            .into_iter()
            .partition(|(_, ts_ty, _)| Checker::ts_type_mentions_unresolved_pub(ts_ty, &gen_names));
        self.resolve_pending_aliases(plain_aliases);
        self.lower_pending_generic_types(pending_generic_types);
        self.resolve_pending_aliases(gen_dep_aliases);

        // Pass 1: Populate struct fields and union arms.
        for (sid, members) in pending_structs {
            let (fields, kind_tag, kind_str_tag) = self.resolve_struct_members(members);
            let s = self.types.struct_def_mut(sid);
            s.fields = fields;
            s.kind_tag = kind_tag;
            s.kind_str_tag = kind_str_tag;
        }
        for (uid, variants) in pending_unions {
            let arms = self.resolve_union_arms(uid, variants);
            self.types.unions[uid.0 as usize].arms = arms;
        }

        // Pass 2: Check acyclicity & compute deterministic #[repr(C)] + IBSL v1 layouts.
        let cycles = self.types.solve_layouts();
        for (name, span) in cycles {
            self.diags.error(
                "IBX1006",
                span,
                format!("Recursive `Value<T>` type `{name}` has infinite inline size"),
                "`Value<T>` structs and unions must be strictly acyclic flat PODs so they can live in registers, `#[repr(C)]` C structs, and contiguous `ValueArray<T>` buffers.",
                format!("Store child nodes in a `ValueArray<{name}>` and reference children by `i32` pool index instead of direct self-recursion."),
            );
        }
        self.resolve_pending_view_bundles(&pending_view_bundles);

        // Pass 3: Collect concrete function signatures, generic templates (`M2.1`), and `function*` plans (`LLP 0020.022`).
        let mut concrete_fns: Vec<(usize, &'a oxc_ast::ast::Function<'a>)> = Vec::new();
        let mut raw_gen_fns: Vec<(&'a oxc_ast::ast::Function<'a>, bool, u32)> = Vec::new();
        for (f, exported, decl_span) in top_fns {
            if f.type_parameters
                .as_ref()
                .is_some_and(|tp| !tp.params.is_empty())
            {
                self.register_generic_fn(f, exported, decl_span);
            } else if f.generator && !f.r#async {
                raw_gen_fns.push((f, exported, decl_span));
            } else {
                let sig_idx = self.fn_sigs.len();
                self.collect_fn_sig(f, exported, decl_span);
                if self.fn_sigs.len() > sig_idx {
                    concrete_fns.push((sig_idx, f));
                }
            }
        }
        let mut pending_gen_sms = Vec::with_capacity(raw_gen_fns.len());
        for (f, exported, decl_span) in raw_gen_fns {
            if let Some(plan) = self.prepare_gen_sm(f, exported, decl_span) {
                pending_gen_sms.push(plan);
            }
        }

        // Pass 4: Check top-level globals (`const` / `let`).
        for (vdecl, exported) in top_vars {
            self.check_top_var(vdecl, exported);
        }

        // Pass 3.5 (`LLP 0020.009 M2.1`): Skolemized single-checker parametric verification of
        // every generic function template (runs even if uncalled, snapshots `--spec-lock` surface).
        self.check_generic_fn_templates();

        // Pass 5: Check and lower concrete function bodies & zero-alloc `function*` state machines.
        let mut functions = Vec::with_capacity(self.fn_sigs.len());
        for (sig_idx, f) in concrete_fns {
            let sig = self.fn_sigs[sig_idx].clone();
            let func = self.check_fn_body(sig, f);
            functions.push(func);
        }
        for plan in &pending_gen_sms {
            self.lower_gen_sm(plan, &mut functions);
        }
        functions.extend(std::mem::take(&mut self.synthetic_fns));
        functions.sort_by_key(|f| f.id.0);

        let mut module = Module {
            filename: self.filename.clone(),
            interner: std::mem::take(&mut self.interner),
            types: std::mem::take(&mut self.types),
            globals: std::mem::take(&mut self.globals),
            functions,
            template_specs: std::mem::take(&mut self.generic_template_specs),
            gen_sms: std::mem::take(&mut self.gen_sms),
        };
        crate::monomorph::monomorphize_module(&mut module, &self.diags);
        if !self.diags.has_errors() {
            crate::comptime_eval::eval_comptime_tables(&mut module, &mut self.diags);
        }
        self.canonicalize_exported_boundary_types(&mut module);
        self.validate_cross_target_names(&module);
        module
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_top_decl<'a>(
        &mut self,
        stmt: &'a Statement<'a>,
        exported: bool,
        pending_structs: &mut Vec<(StructId, &'a [TSSignature<'a>])>,
        pending_unions: &mut Vec<(UnionId, &'a [TSType<'a>])>,
        pending_aliases: &mut Vec<(SymId, &'a TSType<'a>, u32)>,
        pending_generic_types: &mut Vec<(SymId, &'a TSTypeAliasDeclaration<'a>)>,
        top_fns: &mut Vec<(&'a oxc_ast::ast::Function<'a>, bool, u32)>,
        top_vars: &mut Vec<(&'a VariableDeclaration<'a>, bool)>,
    ) {
        match stmt {
            Statement::ExportDeclaration(exp) => {
                let decl_span = exp.span.start;
                self.collect_declaration(
                    &exp.declaration,
                    true,
                    decl_span,
                    pending_structs,
                    pending_unions,
                    pending_aliases,
                    pending_generic_types,
                    top_fns,
                    top_vars,
                );
            }
            Statement::ExportNamedDeclaration(_) => {}
            Statement::ImportDeclaration(imp) => {
                if crate::check_v011::validate_prelude_import(imp, &mut self.diags) {
                    return;
                }
                // Allow `import type { ... }` for IDE prelude imports (zero runtime import).
                if imp.import_kind != ImportOrExportKind::Type {
                    self.diags.error(
                        "IBX1015",
                        imp.span.start,
                        "Non-prelude value imports are not supported in single-file Ibex TS kernels",
                        "Single-module kernels admit `import { ... } from \"@ibex/prelude\"` (with `type` on pure types) and `import type` editor imports.",
                        "Import runtime helpers from `\"@ibex/prelude\"`, use `import type`, or link multi-file modules via relative imports.",
                    );
                }
            }
            Statement::TSTypeAliasDeclaration(alias) => {
                self.register_type_alias(
                    alias,
                    pending_structs,
                    pending_unions,
                    pending_aliases,
                    pending_generic_types,
                );
            }
            Statement::TSInterfaceDeclaration(iface) => {
                self.register_interface(iface, pending_structs);
            }
            Statement::FunctionDeclaration(f) => {
                top_fns.push((f, exported, f.span.start));
            }
            Statement::VariableDeclaration(v) => {
                top_vars.push((v, exported));
            }
            Statement::TSEnumDeclaration(e) => {
                self.diags.error(
                    "IBX1005",
                    e.span.start,
                    format!("TypeScript `enum` `{}` is non-erasable and forbidden in Ibex TS (`LLP 0020.009`)", e.id.name),
                    "`enum` and `const enum` break Node native type-stripping (`--erasableSyntaxOnly`) and generate runtime objects.",
                    format!(
                        "Replace with an erasable `const {} = {{ ... }} as const;` namespace and `type {} = (typeof {})[keyof typeof {}];`.",
                        e.id.name, e.id.name, e.id.name, e.id.name
                    ),
                );
            }
            Statement::ClassDeclaration(c) => {
                self.diags.error(
                    "IBX1005",
                    c.span.start,
                    "ES `class` declarations are outside the v0.1 zero-runtime Ibex TS kernel core",
                    "v0.1 kernels avoid heap-allocated mutable objects and second GCs.",
                    "Model data as acyclic `type MyData = Value<{ readonly ... }>` structs stored in `ValueArray<MyData>` or `TypedArray`s.",
                );
            }
            Statement::ExpressionStatement(e) => {
                // Allow `"use strict";` directive cleanly.
                if matches!(e.expression, Expression::StringLiteral(_)) {
                    return;
                }
                self.diags.error(
                    "IBX1005",
                    e.span.start,
                    "Top-level side-effect statements are forbidden in `.ibx.ts`",
                    "Ibex TS modules declare pure types, constants, and functions with explicit entrypoints.",
                    "Move execution inside an exported `main()` or `benchMain()` function.",
                );
            }
            Statement::EmptyStatement(_) => {}
            other => {
                self.diags.error(
                    "IBX1005",
                    other.span().start,
                    "Unsupported top-level statement in `.ibx.ts`",
                    "Ibex TS modules admit `type`, `interface`, `const`/`let`, and `function` declarations.",
                    "Move executable logic into a typed function.",
                );
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_declaration<'a>(
        &mut self,
        decl: &'a Declaration<'a>,
        exported: bool,
        decl_span: u32,
        pending_structs: &mut Vec<(StructId, &'a [TSSignature<'a>])>,
        pending_unions: &mut Vec<(UnionId, &'a [TSType<'a>])>,
        pending_aliases: &mut Vec<(SymId, &'a TSType<'a>, u32)>,
        pending_generic_types: &mut Vec<(SymId, &'a TSTypeAliasDeclaration<'a>)>,
        top_fns: &mut Vec<(&'a oxc_ast::ast::Function<'a>, bool, u32)>,
        top_vars: &mut Vec<(&'a VariableDeclaration<'a>, bool)>,
    ) {
        match decl {
            Declaration::TSTypeAliasDeclaration(alias) => {
                self.register_type_alias(
                    alias,
                    pending_structs,
                    pending_unions,
                    pending_aliases,
                    pending_generic_types,
                );
            }
            Declaration::TSInterfaceDeclaration(iface) => {
                self.register_interface(iface, pending_structs);
            }
            Declaration::FunctionDeclaration(f) => {
                top_fns.push((f, exported, decl_span));
            }
            Declaration::VariableDeclaration(v) => {
                top_vars.push((v, exported));
            }
            Declaration::TSEnumDeclaration(e) => {
                self.diags.error(
                    "IBX1005",
                    e.span.start,
                    format!("TypeScript `enum` `{}` is non-erasable and forbidden in Ibex TS (`LLP 0020.009`)", e.id.name),
                    "`enum` and `const enum` break Node native type-stripping (`--erasableSyntaxOnly`) and generate runtime objects.",
                    format!(
                        "Replace with an erasable `const {} = {{ ... }} as const;` namespace and `type {} = (typeof {})[keyof typeof {}];`.",
                        e.id.name, e.id.name, e.id.name, e.id.name
                    ),
                );
            }
            other => {
                self.diags.error(
                    "IBX1005",
                    other.span().start,
                    "Unsupported exported declaration in `.ibx.ts`",
                    "Only `type`, `interface`, `const`/`let`, and `function` declarations are admitted in v0.1.",
                    "Use `Value<T>` types and top-level `export function` declarations.",
                );
            }
        }
    }

    fn register_interface<'a>(
        &mut self,
        iface: &'a TSInterfaceDeclaration<'a>,
        pending_structs: &mut Vec<(StructId, &'a [TSSignature<'a>])>,
    ) {
        if !iface.extends.is_empty() {
            self.diags.error(
                "IBX1005",
                iface.span.start,
                format!("Interface inheritance on `{}` is forbidden in v0.1", iface.id.name),
                "Ibex TS v0.1 is strictly nominal with exact flat POD layouts.",
                "Declare all fields explicitly on the interface or use a nested `Value<T>` field.",
            );
        }
        let name = iface.id.name.to_string();
        let sym = self.interner.intern(&name);
        let sid = self.types.add_struct(StructDef {
            id: StructId(0),
            name,
            sym,
            fields: Vec::new(),
            kind_tag: None,
            kind_str_tag: None,
            c_size: 0,
            c_align: 1,
            slab_stride: None,
            is_internal_only: false,
            is_skolem: false,
            span_start: iface.span.start,
        });
        pending_structs.push((sid, &iface.body.body));
    }

    fn register_type_alias<'a>(
        &mut self,
        alias: &'a TSTypeAliasDeclaration<'a>,
        pending_structs: &mut Vec<(StructId, &'a [TSSignature<'a>])>,
        pending_unions: &mut Vec<(UnionId, &'a [TSType<'a>])>,
        pending_aliases: &mut Vec<(SymId, &'a TSType<'a>, u32)>,
        pending_generic_types: &mut Vec<(SymId, &'a TSTypeAliasDeclaration<'a>)>,
    ) {
        if let Some(gsym) = self.preregister_generic_type_alias(alias) {
            pending_generic_types.push((gsym, alias));
            return;
        }
        let name = alias.id.name.to_string();
        let sym = self.interner.intern(&name);
        if let Some(members) = unwrap_value_struct_literal(&alias.type_annotation) {
            let sid = self.types.add_struct(StructDef {
                id: StructId(0),
                name,
                sym,
                fields: Vec::new(),
                kind_tag: None,
                kind_str_tag: None,
                c_size: 0,
                c_align: 1,
                slab_stride: None,
                is_internal_only: false,
                is_skolem: false,
                span_start: alias.span.start,
            });
            pending_structs.push((sid, members));
        } else if let TSType::TSUnionType(u) = &alias.type_annotation {
            let uid = self.types.add_union(UnionDef {
                id: UnionId(0),
                name,
                sym,
                tag_field: self.kind_sym,
                arms: Vec::new(),
                c_size: 0,
                c_align: 4,
                is_internal_only: false,
                span_start: alias.span.start,
            });
            pending_unions.push((uid, &u.types));
        } else {
            pending_aliases.push((sym, &alias.type_annotation, alias.span.start));
        }
    }

    fn collect_fn_sig(&mut self, f: &oxc_ast::ast::Function<'_>, exported: bool, decl_span: u32) {
        let fn_id = FnId(self.fn_sigs.len() as u32);
        let Some(sig) = self.build_fn_sig(f, exported, decl_span, fn_id, None) else {
            return;
        };
        if self.fn_by_sym.contains_key(&sig.sym) || self.generic_fns.contains_key(&sig.sym) {
            self.diags.error(
                "IBX1009",
                f.span.start,
                format!("Duplicate function definition `{}`", sig.name),
                "Every top-level function in a compiled `.ibx.ts` unit (including linked relative imports) must have a unique name.",
                format!("Rename one of the `{}` definitions.", sig.name),
            );
            return;
        }
        self.fn_by_sym.insert(sig.sym, fn_id);
        self.fn_sigs.push(sig);
    }

    pub(crate) fn build_fn_sig(
        &mut self,
        f: &oxc_ast::ast::Function<'_>,
        exported: bool,
        decl_span: u32,
        fn_id: FnId,
        name_override: Option<String>,
    ) -> Option<FnSig> {
        if f.r#async || f.generator {
            self.diags.error(
                "IBX1005",
                f.span.start,
                "`async` and generator functions are outside the v0.1 Ibex TS kernel core",
                "Synchronous kernels compile to unboxed register/stack native code with zero state-machine allocation.",
                "Keep async orchestration in standard `.ts` and call synchronous `.ibx.ts` kernels from it.",
            );
        }
        let Some(id) = &f.id else {
            self.diags.error(
                "IBX1005",
                f.span.start,
                "Anonymous top-level functions are forbidden in `.ibx.ts`",
                "Every kernel function must have a static C symbol name.",
                "Give the function an explicit name.",
            );
            return None;
        };
        let orig_name = id.name.to_string();
        if name_override.is_none() && crate::check_v010::is_reserved_intrinsic_name(&orig_name) {
            self.diags.error("IBX1006", f.span.start, format!("Function `{orig_name}` shadows a reserved Ibex TS built-in intrinsic"), "Built-in intrinsics cannot be redefined by user functions without creating TS/AOT divergence.", format!("Rename `{orig_name}` to a non-reserved identifier."));
        }
        let name = name_override.unwrap_or(orig_name);
        let sym = self.interner.intern(&name);
        let mut params = Vec::with_capacity(f.params.items.len());
        let mut param_brands = Vec::with_capacity(f.params.items.len());
        let mut param_ranges = Vec::with_capacity(f.params.items.len());
        let mut logical_params = Vec::with_capacity(f.params.items.len());
        let mut bundle_params = Vec::new();
        if f.params.rest.is_some() {
            self.diags.error(
                "IBX1005",
                f.span.start,
                format!("Rest parameters are forbidden on `{name}`"),
                "Fixed-arity calls compile directly to C ABI register arguments.",
                "Pass a fixed number of arguments or a `TypedArray` / `ValueArray<T>`.",
            );
        }
        for p in &f.params.items {
            let BindingPattern::BindingIdentifier(pid) = &p.pattern else {
                self.diags.error(
                    "IBX1005",
                    p.span.start,
                    "Destructuring parameters are not supported in v0.1",
                    "Use plain named parameters.",
                    "Name the parameter directly (e.g. `p: Point`) and read `p.x`, `p.y`.",
                );
                continue;
            };
            let pname = pid.name.to_string();
            let psym = self.interner.intern(&pname);
            if let Some(ann) = &p.type_annotation
                && self.try_expand_bundle_param_in_sig(
                    &pname,
                    p.span.start,
                    &ann.type_annotation,
                    logical_params.len(),
                    &mut params,
                    &mut param_brands,
                    &mut param_ranges,
                    &mut logical_params,
                    &mut bundle_params,
                )
            {
                continue;
            }
            let (pty, pmode, pbrand, prange) = match &p.type_annotation {
                Some(ann) => {
                    let ty = self.resolve_type(&ann.type_annotation);
                    let mode = self.resolve_param_mode(&ann.type_annotation, ty);
                    let brand = self.extract_type_brand(&ann.type_annotation);
                    let range = self.extract_type_range(&ann.type_annotation);
                    (ty, mode, brand, range)
                }
                None => {
                    self.diags.error(
                        "IBX1002",
                        p.span.start,
                        format!("Parameter `{pname}` of `{name}` is missing an explicit type annotation"),
                        "Function boundaries in Ibex TS require explicit types for sound, sub-millisecond checking.",
                        format!("Annotate `{pname}: f64` (or `i32`, `u32`, `Float64Array`, `SlabView<Row>`, etc.)."),
                    );
                    (Ty::Error, ParamMode::In, None, None)
                }
            };
            let has_fixed = self.types.contains_fixed_array(pty);
            let has_simd = self.types.contains_simd(pty);
            let slab_internal = matches!(pty, Ty::SlabView(sid) if self.types.struct_def(sid).is_internal_only);
            if exported && has_simd {
                self.diags.error(
                    "IBX1085",
                    p.span.start,
                    format!(
                        "Exported kernel parameter `{pname}` of `{name}` cannot contain SIMD vector type `{}`",
                        pty.display(&self.types)
                    ),
                    "Portable SIMD types (`f32x4`, `i32x4`, `u8x16`) are internal-only ABI (`LLP 0020.013 §2`).",
                    "Pass flat `Float32Array`/`Int32Array`/`Uint8Array` buffers at the export boundary and load SIMD vectors inside the kernel.",
                );
            } else if exported && has_fixed {
                self.diags.error(
                    "IBX1084",
                    p.span.start,
                    format!(
                        "Exported kernel parameter `{pname}` of `{name}` cannot contain `FixedArray` (`{}`)",
                        pty.display(&self.types)
                    ),
                    "`FixedArray<T, N>` is internal-only in v0.12 (`LLP 0020.014 §2.3`); pass flat `TypedArray` buffers across FFI and load into `FixedArray` inside the kernel.",
                    "Accept a caller-owned `TypedArray` parameter at the export boundary.",
                );
            } else if exported
                && (slab_internal || (!pty.is_export_param() && !pty.is_flat_pod_struct(&self.types)))
            {
                self.diags.error(
                    "IBX1014",
                    p.span.start,
                    format!(
                        "Exported kernel parameter `{pname}` of `{name}` cannot have type `{}` (LLP 0020.001 §2.1)",
                        pty.display(&self.types)
                    ),
                    "Exported kernel ABIs allow scalars, flat scalar-only POD structs, and flat caller-owned buffer views (`TypedArray`, `Bytes`, `SlabView<Row>`) so C11 and JS share one zero-GC representation.",
                    "Pass a flat scalar-only POD struct, `TypedArray`, or `SlabView<Row>` instead of nested structs, unions, or `ValueArray<T>` across exports.",
                );
            }
            logical_params.push(crate::check_view_bundle::LogicalParam::Single(params.len()));
            params.push((pname, psym, pty, pmode, p.span.start));
            param_brands.push(pbrand);
            param_ranges.push(prange);
        }
        let (ret_ty, ret_brand, ret_range) = match &f.return_type {
            Some(rt) => (
                self.resolve_type(&rt.type_annotation),
                self.extract_type_brand(&rt.type_annotation),
                self.extract_type_range(&rt.type_annotation),
            ),
            None => {
                self.diags.error(
                    "IBX1002",
                    f.span.start,
                    format!("Function `{name}` is missing an explicit return type annotation"),
                    "Explicit return types enable single-pass bidirectional checking and direct C ABI generation.",
                    format!("Add `: f64`, `: i32`, `: void`, etc. to `function {name}(...)`."),
                );
                (Ty::Error, None, None)
            }
        };
        if matches!(ret_ty, Ty::Fn(_)) {
            self.diags.error(
                "IBX1005",
                f.span.start,
                format!("Function `{name}` cannot return a function type `{}`", ret_ty.display(&self.types)),
                "Ibex TS callbacks are strictly downward-only and cannot escape via function returns (`LLP 0020.009 M1.3`).",
                "Pass callbacks downward as direct call arguments instead of returning functions.",
            );
        }
        if exported && self.types.contains_simd(ret_ty) {
            self.diags.error(
                "IBX1085",
                f.span.start,
                format!(
                    "Exported kernel `{name}` cannot return a type containing SIMD vector `{}`",
                    ret_ty.display(&self.types)
                ),
                "Portable SIMD types (`f32x4`, `i32x4`, `u8x16`) are internal-only ABI (`LLP 0020.013 §2`).",
                "Write SIMD results into a caller-owned `TypedArray` parameter or reduce to a scalar before returning.",
            );
        } else if exported && self.types.contains_fixed_array(ret_ty) {
            self.diags.error(
                "IBX1084",
                f.span.start,
                format!(
                    "Exported kernel `{name}` cannot return a type containing `FixedArray` (`{}`)",
                    ret_ty.display(&self.types)
                ),
                "`FixedArray<T, N>` is internal-only in v0.12 (`LLP 0020.014 §2.3`).",
                "Write results into a caller-owned `TypedArray` parameter or return a scalar / flat scalar POD struct.",
            );
        } else if exported && !ret_ty.is_export_return() && !ret_ty.is_flat_pod_struct(&self.types) {
            self.diags.error(
                "IBX1014",
                f.span.start,
                format!(
                    "Exported kernel `{name}` cannot return `{}` (LLP 0020.001 §2.1)",
                    ret_ty.display(&self.types)
                ),
                "Exported kernels may return scalars, `void`, or flat scalar-only POD `Value<T>` structs (not buffers, unions, or structs containing slices).",
                "Return a scalar, a flat scalar POD `Value<T>` struct, or write results into caller-owned buffer parameters.",
            );
        }
        let req = self.req_for_span(decl_span);
        Some(FnSig {
            id: fn_id,
            name,
            sym,
            exported,
            params,
            param_brands,
            param_ranges,
            logical_params,
            bundle_params,
            ret_ty,
            ret_brand,
            ret_range,
            req,
            span: f.span.start,
        })
    }

    fn check_top_var(&mut self, vdecl: &VariableDeclaration<'_>, exported: bool) {
        if vdecl.kind == VariableDeclarationKind::Var {
            self.diags.error(
                "IBX1005",
                vdecl.span.start,
                "`var` is forbidden in Ibex TS",
                "Function-scoped hoisted `var` bindings break lexical soundness.",
                "Use `const` or `let`.",
            );
        }
        for d in &vdecl.declarations {
            let BindingPattern::BindingIdentifier(id) = &d.id else {
                self.diags.error(
                    "IBX1005",
                    d.span.start,
                    "Destructuring declarations are not supported in v0.1",
                    "Use plain variable identifiers.",
                    "Declare each variable explicitly.",
                );
                continue;
            };
            let name = id.name.to_string();
            let sym = self.interner.intern(&name);
            let Some(init_ast) = &d.init else {
                self.diags.error(
                    "IBX1002",
                    d.span.start,
                    format!("Top-level variable `{name}` must be initialized"),
                    "Uninitialized globals can observe `undefined`.",
                    format!("Provide an explicit initializer for `{name}`."),
                );
                continue;
            };
            if vdecl.kind == VariableDeclarationKind::Const
                && self.const_namespaces.contains_key(&sym)
            {
                // Erasable `as const` constant namespace — folded statically with zero runtime object!
                continue;
            }
            if vdecl.kind == VariableDeclarationKind::Const {
                let mut matched_layout = false;
                if crate::check_v010::is_slab_layout_type_ann(d.type_annotation.as_deref())
                    && let Some(entries) = crate::check_v010::try_parse_slab_layout_literal(init_ast)
                {
                    self.global_slab_layouts.insert(sym, entries);
                    matched_layout = true;
                }
                if crate::check_struct_view::is_struct_view_layout_type_ann(d.type_annotation.as_deref())
                    && let Some(entries) = crate::check_struct_view::try_parse_struct_view_layout_literal(init_ast)
                {
                    self.global_struct_view_layouts.insert(sym, entries);
                    matched_layout = true;
                }
                if !matched_layout
                    && crate::check_v014_match::is_string_keys_type_ann(d.type_annotation.as_deref())
                    && let Some(keys) = crate::check_v014_match::try_parse_string_keys_literal(init_ast)
                {
                    self.global_string_keys.insert(sym, keys);
                    matched_layout = true;
                }
                if matched_layout {
                    continue;
                }
            }
            let declared_ty = d
                .type_annotation
                .as_ref()
                .map(|a| self.resolve_type(&a.type_annotation));
            let declared_range = d
                .type_annotation
                .as_ref()
                .and_then(|a| self.extract_type_range(&a.type_annotation));
            let declared_brand = d
                .type_annotation
                .as_ref()
                .and_then(|a| self.extract_type_brand(&a.type_annotation));
            let mut dummy = FnCtx::new(Ty::Void);
            let folded_const = if vdecl.kind == VariableDeclarationKind::Const
                && declared_brand.is_none()
                && !matches!(declared_ty, Some(Ty::F64 | Ty::Bool))
            {
                let before_errs = self.diags.len();
                let res = self.eval_const_scalar_ast(init_ast, true);
                if self.diags.len() > before_errs {
                    continue;
                }
                res
            } else {
                None
            };
            let init = if let Some(cs) = folded_const {
                if let Some(dt) = declared_ty {
                    match (dt, cs) {
                        (Ty::I32, crate::check_v011::ConstScalar::I32(v)) => {
                            Expr::unbranded(Ty::I32, init_ast.span().start, ExprKind::LitI32(v))
                        }
                        (Ty::U32, crate::check_v011::ConstScalar::I32(v)) if v >= 0 => {
                            Expr::unbranded(Ty::U32, init_ast.span().start, ExprKind::LitU32(v as u32))
                        }
                        (Ty::U32, crate::check_v011::ConstScalar::U32(v)) => {
                            Expr::unbranded(Ty::U32, init_ast.span().start, ExprKind::LitU32(v))
                        }
                        (Ty::I53, c) => Expr::unbranded(
                            Ty::I53,
                            init_ast.span().start,
                            ExprKind::LitI53(c.as_i128() as i64),
                        ),
                        _ => cs.to_expr(init_ast.span().start),
                    }
                } else {
                    cs.to_expr(init_ast.span().start)
                }
            } else {
                self.check_expr(init_ast, declared_ty, &mut dummy)
            };
            let ty = declared_ty.unwrap_or(init.ty);
            if let Some(dt) = declared_ty {
                self.expect_type(dt, init.ty, d.span.start, "top-level initializer");
                self.expect_brand(
                    declared_brand,
                    self.infer_expr_brand(&init, &dummy),
                    dt,
                    d.span.start,
                    "top-level initializer",
                );
            }
            let eff_brand = if declared_ty.is_some() {
                declared_brand
            } else {
                self.infer_expr_brand(&init, &dummy)
            };
            if !ty.is_scalar()
                && !matches!(
                    ty,
                    Ty::TypedArray(_)
                        | Ty::ValueArray(_)
                        | Ty::BytesView
                        | Ty::StrSlice
                        | Ty::Error
                )
            {
                self.diags.error(
                    "IBX1005",
                    d.span.start,
                    format!("Global `{name}` of type `{}` is not supported", ty.display(&self.types)),
                    "Top-level globals support scalars, constant tables, `StrSlice`, and `TypedArray`/`ValueArray` buffers.",
                    "Use a scalar constant, `bytes(\"...\")`, `f64Table([...])`, or `TypedArray`.",
                );
            }
            let is_const = vdecl.kind == VariableDeclarationKind::Const;
            if exported
                && matches!(
                    init.kind,
                    ExprKind::ConstTable(_) | ExprKind::ComptimeTable { .. }
                )
            {
                self.diags.error(
                    "IBX1154",
                    d.span.start,
                    format!("Constant table `{name}` cannot be exported from an entry module (`LLP 0020.019 §3.1A`)"),
                    "Exporting a `ConstTable` leaks a writable `TypedArray` view on Stock Node, breaking cross-arm ROM immutability.",
                    format!("Remove `export` from `{name}` (module-private `const` tables remain sealed across all 7 arms)."),
                );
            }
            if is_const {
                match init.kind {
                    ExprKind::LitI32(v) => {
                        self.const_i32_globals.insert(sym, v);
                    }
                    ExprKind::LitU32(v) if v <= i32::MAX as u32 => {
                        self.const_i32_globals.insert(sym, v as i32);
                    }
                    _ => {}
                }
            }
            let gid = GlobalId(self.globals.len() as u32);
            self.global_by_sym.insert(sym, gid);
            if let Some(b) = eff_brand {
                self.global_brands.insert(gid, b);
            }
            let is_readonly = self.expr_is_readonly_global_init(&init)
                || matches!(ty, Ty::BytesView | Ty::StrSlice | Ty::SlabView(_));
            let inferred_range = if is_const
                && let ExprKind::RangedCheck { lo, hi, .. } = init.kind
            {
                Some((lo, hi))
            } else {
                None
            };
            let eff_range = declared_range.or(inferred_range);
            self.globals.push(GlobalDecl {
                id: gid,
                name,
                sym,
                ty,
                is_const,
                exported,
                is_readonly,
                range: eff_range,
                brand: eff_brand,
                init,
                span: d.span.start,
            });
        }
    }

    fn expr_is_readonly_global_init(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::ConstTable(_) | ExprKind::ComptimeTable { .. } | ExprKind::BytesLit(_) => true,
            ExprKind::Global(g) => self.globals[g.0 as usize].is_readonly,
            ExprKind::Subarray { base, .. }
            | ExprKind::StrSlice { base, .. }
            | ExprKind::OpenSlab { bytes: base, .. }
            | ExprKind::SlabAtField { slab: base, .. } => self.expr_is_readonly_global_init(base),
            ExprKind::Ternary {
                then_expr,
                else_expr,
                ..
            } => {
                self.expr_is_readonly_global_init(then_expr)
                    || self.expr_is_readonly_global_init(else_expr)
            }
            _ => false,
        }
    }

    pub(crate) fn check_fn_body(&mut self, sig: FnSig, f: &oxc_ast::ast::Function<'_>) -> crate::ir::Function {
        let prev_fn_name = std::mem::replace(&mut self.cur_fn_name, sig.name.clone());
        let mut ctx = FnCtx::new(sig.ret_ty);
        ctx.ret_brand = sig.ret_brand;
        ctx.fn_req = sig.req;
        let mut param_ids = Vec::with_capacity(sig.params.len());
        for (idx, (pname, psym, pty, pmode, _)) in sig.params.iter().enumerate() {
            let is_ro = *pmode == ParamMode::In && pty.is_buffer();
            let lid = ctx.add_local_with_mode(pname.clone(), *psym, *pty, false, true, *pmode, is_ro);
            if let Some(r) = sig.param_ranges.get(idx).copied().flatten() {
                ctx.locals[lid.0 as usize].range = Some(r);
            }
            if let Some(b) = sig.param_brands.get(idx).copied().flatten() {
                ctx.locals[lid.0 as usize].brand = Some(b);
                ctx.local_brands.insert(lid, b);
            }
            param_ids.push(lid);
        }
        self.bind_bundle_params_in_ctx(&sig, &param_ids, &mut ctx);
        let mut body = Vec::new();
        let mut body_open_brace_end = sig.span;
        if let Some(fb) = &f.body {
            body_open_brace_end = fb.span.start.saturating_add(1);
            for stmt in &fb.statements {
                if let Statement::ExpressionStatement(es) = stmt
                    && let Expression::CallExpression(c) = &es.expression
                    && let Expression::Identifier(id) = &c.callee
                    && matches!(id.name.as_str(), "certify" | "requires")
                {
                    body_open_brace_end = es.span.end;
                } else {
                    break;
                }
            }
            for stmt in &fb.statements {
                self.check_stmt(stmt, &mut ctx, &mut body);
            }
        }
        self.validate_contract_placement(&body, &ctx.locals);
        self.cur_fn_name = prev_fn_name;
        crate::ir::Function {
            id: sig.id,
            name: sig.name,
            sym: sig.sym,
            exported: sig.exported,
            params: param_ids,
            ret_ty: sig.ret_ty,
            ret_range: sig.ret_range,
            ret_brand: sig.ret_brand,
            body_open_brace_end,
            locals: ctx.locals,
            body,
            req: ctx.fn_req,
            entry_exclusivity_pairs: Vec::new(),
            guaranteed_disjoint_pairs: Vec::new(),
            written_params: Vec::new(),
            unchecked_depends_on_requires: false,
            is_monomorph_clone: false,
            is_synthetic_cb: false,
            is_comptime_only: false,
            max_out_specs: ctx.max_out_specs,
            bundle_params: sig.bundle_params,
            source_template_sym: None,
            span: sig.span,
        }
    }

    pub fn lookup_binding(&self, sym: SymId, ctx: &FnCtx) -> Option<(Binding, Ty, bool)> {
        if let Some(lid) = ctx.lookup(sym) {
            let l = ctx.local(lid);
            return Some((Binding::Local(lid), l.ty, l.is_const));
        }
        if let Some(&gid) = self.global_by_sym.get(&sym) {
            let g = &self.globals[gid.0 as usize];
            return Some((Binding::Global(gid), g.ty, g.is_const));
        }
        None
    }

    pub fn expect_type(&mut self, expected: Ty, actual: Ty, span: u32, where_msg: &str) {
        if expected == Ty::Error || actual == Ty::Error || expected == actual {
            return;
        }
        if let (Ty::Fn(exp_id), Ty::Fn(act_id)) = (expected, actual) {
            self.expect_fn_sig(exp_id, act_id, span, where_msg);
            return;
        }
        if matches!(
            (expected, actual),
            (Ty::BytesView, Ty::StrSlice) | (Ty::StrSlice, Ty::BytesView)
        ) {
            return;
        }
        let exp_s = expected.display(&self.types);
        let act_s = actual.display(&self.types);
        let hint = match (expected, actual) {
            (Ty::I32, Ty::F64 | Ty::U32) => "Wrap with `i32(expr)` or `(expr) | 0`.",
            (Ty::U32, Ty::F64 | Ty::I32) => "Wrap with `u32(expr)` or `(expr) >>> 0`.",
            (Ty::F64, Ty::U32) if where_msg.contains("binary") => {
                "If comparing a loop index against `.length`, annotate the counter as `let i: i32 = 0` (or `u32`) rather than widening `.length` with `f64(expr)`."
            }
            (Ty::F64, Ty::I32 | Ty::U32) => "Wrap with `f64(expr)` for explicit float widening.",
            _ => "Make both sides match the same declared Ibex TS type.",
        };
        self.diags.error(
            "IBX1003",
            span,
            format!("Type mismatch in {where_msg}: expected `{exp_s}`, found `{act_s}`"),
            "Ibex TS performs no implicit coercions between `i32`, `u32`, `f64`, and nominal structs.",
            hint,
        );
    }

}

pub(crate) use crate::check_const::{extract_const_i32_expr, is_integer_literal};
