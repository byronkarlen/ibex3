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

use crate::check_refine::{
    extract_int_literal_type, extract_str_literal_type, unwrap_value_struct_literal,
};
use crate::check_spec::scan_pragmas;
use crate::diag::{DiagBag, Diagnostic, TextEdit};
use crate::ir::*;
use crate::types::*;

/// Check and lower an `.ibx.ts` source string into a `TypedIR` [`Module`].
pub fn check_source(filename: &str, src: &str) -> Result<Module, Vec<Diagnostic>> {
    let (module, diags) = check_source_with_partial(filename, src);
    if !diags.is_empty() {
        Err(diags)
    } else {
        Ok(module.expect("module present when no diagnostics"))
    }
}

/// Check and lower an `.ibx.ts` source string, returning the partial `TypedIR` [`Module`]
/// even when type errors occurred (so structural certification diagnostics can run in one pass).
pub(crate) fn check_source_with_partial(filename: &str, src: &str) -> (Option<Module>, Vec<Diagnostic>) {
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

    let mut checker = Checker::new(filename, src, diags, req_by_line);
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
    pub loop_req_stack: Vec<CertReq>,
}

impl FnCtx {
    pub fn new(ret_ty: Ty) -> Self {
        Self {
            locals: Vec::new(),
            scopes: vec![HashMap::default()],
            slab_cursors: vec![HashMap::default()],
            slab_layouts: vec![HashMap::default()],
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
            loop_req_stack: Vec::new(),
        }
    }

    pub fn push_scope(&mut self) {
        self.scopes.push(HashMap::default());
        self.slab_cursors.push(HashMap::default());
        self.slab_layouts.push(HashMap::default());
    }

    pub fn pop_scope(&mut self) {
        self.scopes.pop();
        self.slab_cursors.pop();
        self.slab_layouts.pop();
    }

    pub fn lookup_slab_layout(&self, sym: SymId) -> Option<&[crate::check_v010::SlabLayoutEntry]> {
        for scope in self.slab_layouts.iter().rev() {
            if let Some(entries) = scope.get(&sym) {
                return Some(entries);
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
    pub const_i32_globals: HashMap<SymId, i32>,
    pub global_slab_layouts: HashMap<SymId, Vec<crate::check_v010::SlabLayoutEntry>>,
}

impl Checker {
    fn new(
        filename: &str,
        src: &str,
        diags: DiagBag,
        req_by_line: HashMap<u32, CertReq>,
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
            const_i32_globals: HashMap::default(),
            global_slab_layouts: HashMap::default(),
        }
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
        // Pass 0: Pre-declare struct & union names so forward references resolve cleanly.
        let mut pending_structs: Vec<(StructId, &'a [TSSignature<'a>])> = Vec::new();
        let mut pending_unions: Vec<(UnionId, &'a [TSType<'a>])> = Vec::new();
        let mut pending_aliases: Vec<(SymId, &'a TSType<'a>, u32)> = Vec::new();
        let mut top_fns: Vec<(&'a oxc_ast::ast::Function<'a>, bool, u32)> = Vec::new();
        let mut top_vars: Vec<(&'a VariableDeclaration<'a>, bool)> = Vec::new();

        for stmt in &program.body {
            self.collect_top_decl(
                stmt,
                false,
                &mut pending_structs,
                &mut pending_unions,
                &mut pending_aliases,
                &mut top_fns,
                &mut top_vars,
            );
        }

        // Resolve type aliases order-independently (fixpoint over forward alias references).
        self.resolve_pending_aliases(pending_aliases);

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

        // Pass 3: Collect function signatures.
        for (f, exported, decl_span) in &top_fns {
            self.collect_fn_sig(f, *exported, *decl_span);
        }

        // Pass 4: Check top-level globals (`const` / `let`).
        for (vdecl, _exported) in top_vars {
            self.check_top_var(vdecl);
        }

        // Pass 5: Check and lower function bodies.
        let mut functions = Vec::with_capacity(self.fn_sigs.len());
        for (idx, (f, _, _)) in top_fns.iter().enumerate() {
            if idx < self.fn_sigs.len() {
                let sig = self.fn_sigs[idx].clone();
                let func = self.check_fn_body(sig, f);
                functions.push(func);
            }
        }
        functions.extend(std::mem::take(&mut self.synthetic_fns));

        let mut module = Module {
            filename: self.filename.clone(),
            interner: std::mem::take(&mut self.interner),
            types: std::mem::take(&mut self.types),
            globals: std::mem::take(&mut self.globals),
            functions,
        };
        crate::monomorph::monomorphize_module(&mut module);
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
                    top_fns,
                    top_vars,
                );
            }
            Statement::ExportNamedDeclaration(_) => {}
            Statement::ImportDeclaration(imp) => {
                // Allow `import type { ... }` for IDE prelude imports (zero runtime import in v0.1).
                if imp.import_kind != ImportOrExportKind::Type {
                    self.diags.error(
                        "IBX1005",
                        imp.span.start,
                        "Value imports are not yet supported in v0.1 single-file Ibex TS kernels",
                        "v0.1 compiles single-module kernels; only `import type` editor prelude imports are ignored.",
                        "Change to `import type { ... }` for type markers, or inline helper functions in this `.ibx.ts` module.",
                    );
                }
            }
            Statement::TSTypeAliasDeclaration(alias) => {
                self.register_type_alias(alias, pending_structs, pending_unions, pending_aliases);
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
        top_fns: &mut Vec<(&'a oxc_ast::ast::Function<'a>, bool, u32)>,
        top_vars: &mut Vec<(&'a VariableDeclaration<'a>, bool)>,
    ) {
        match decl {
            Declaration::TSTypeAliasDeclaration(alias) => {
                self.register_type_alias(alias, pending_structs, pending_unions, pending_aliases);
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
    ) {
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
                span_start: alias.span.start,
            });
            pending_unions.push((uid, &u.types));
        } else {
            pending_aliases.push((sym, &alias.type_annotation, alias.span.start));
        }
    }

    fn resolve_struct_members(
        &mut self,
        members: &[TSSignature<'_>],
    ) -> (Vec<FieldDef>, Option<i32>, Option<String>) {
        let mut fields = Vec::with_capacity(members.len());
        let mut seen = HashSet::default();
        let mut kind_tag = None;
        let mut kind_str_tag = None;

        for sig in members {
            let TSSignature::TSPropertySignature(prop) = sig else {
                self.diags.error(
                    "IBX1005",
                    sig.span().start,
                    "Methods, call signatures, and index signatures are forbidden inside `Value<T>` structs",
                    "`Value<T>` is a pure flat POD data layout (`#[repr(C)]`).",
                    "Write standalone typed functions taking the `Value<T>` struct as a parameter.",
                );
                continue;
            };
            if prop.computed {
                self.diags.error(
                    "IBX1005",
                    prop.span.start,
                    "Computed property names are forbidden in `Value<T>` structs",
                    "Field offsets must be statically known at compile time.",
                    "Use a fixed identifier field name.",
                );
                continue;
            }
            if prop.optional {
                self.diags.error(
                    "IBX1005",
                    prop.span.start,
                    "Optional fields (`?`) are not supported in flat POD `Value<T>` structs in v0.1",
                    "Flat POD fields have fixed presence and zero-overhead offsets.",
                    "Use an explicit `boolean` flag field or a flat discriminated union (`kind: 0 | 1`).",
                );
                continue;
            }
            let fname = match &prop.key {
                PropertyKey::StaticIdentifier(id) => id.name.to_string(),
                _ => {
                    self.diags.error(
                        "IBX1005",
                        prop.span.start,
                        "Struct field keys must be plain identifiers",
                        "C11 field identifiers require static ASCII names.",
                        "Rename the field to a plain identifier.",
                    );
                    continue;
                }
            };
            let fsym = self.interner.intern(&fname);
            if !seen.insert(fsym) {
                self.diags.error(
                    "IBX1006",
                    prop.span.start,
                    format!("Duplicate field `{fname}` in struct"),
                    "Struct fields must be unique.",
                    "Remove the duplicate field.",
                );
                continue;
            }
            let Some(ann) = &prop.type_annotation else {
                self.diags.error(
                    "IBX1002",
                    prop.span.start,
                    format!("Field `{fname}` is missing an explicit type annotation"),
                    "Every `Value<T>` field requires a concrete POD type.",
                    format!("Annotate `{fname}: f64` (or `i32`, `u32`, `boolean`, or another `Value<T>`)."),
                );
                continue;
            };
            // Check for literal integer `kind: N` or string-literal `kind: "tag"` field on union arms.
            if fsym == self.kind_sym {
                if let Some(tag) = extract_int_literal_type(&ann.type_annotation) {
                    kind_tag = Some(tag);
                    fields.push(FieldDef {
                        name: fname,
                        sym: fsym,
                        ty: Ty::I32,
                        brand: None,
                        range: None,
                        c_offset: 0,
                        slab_offset: 0,
                    });
                    continue;
                }
                if let Some(stag) = extract_str_literal_type(&ann.type_annotation) {
                    kind_str_tag = Some(stag);
                    fields.push(FieldDef {
                        name: fname,
                        sym: fsym,
                        ty: Ty::I32,
                        brand: None,
                        range: None,
                        c_offset: 0,
                        slab_offset: 0,
                    });
                    continue;
                }
            }
            let fty = self.resolve_type(&ann.type_annotation);
            let fbrand = self.extract_type_brand(&ann.type_annotation);
            let frange = self.extract_type_range(&ann.type_annotation);
            if fty != Ty::Error
                && !fty.is_pod()
                && !matches!(fty, Ty::StrSlice | Ty::BytesView)
            {
                let tname = fty.display(&self.types);
                self.diags.error(
                    "IBX1006",
                    prop.span.start,
                    format!("Field `{fname}` has non-POD type `{tname}` inside `Value<T>`"),
                    "`Value<T>` must contain only flat scalars, `StrSlice`, nested `Value<U>` structs, or flat tagged unions (no mutable heap/buffer references).",
                    "Keep mutable buffers (`TypedArray`/`ValueArray`/`SlabView`) as function parameters or top-level buffers and store `i32` indices inside `Value<T>`.",
                );
            }
            fields.push(FieldDef {
                name: fname,
                sym: fsym,
                ty: fty,
                brand: fbrand,
                range: frange,
                c_offset: 0,
                slab_offset: 0,
            });
        }
        (fields, kind_tag, kind_str_tag)
    }

    fn resolve_union_arms(&mut self, uid: UnionId, variants: &[TSType<'_>]) -> Vec<UnionArm> {
        let uname = self.types.union_def(uid).name.clone();
        let mut arms = Vec::with_capacity(variants.len());
        let mut seen_tags = HashSet::default();
        let mut seen_str_tags: HashSet<String> = HashSet::default();
        let mut next_str_tag: i32 = 0;

        for (idx, vty) in variants.iter().enumerate() {
            let sid = if let Some(members) = unwrap_value_struct_literal(vty) {
                let arm_name = format!("{uname}__Arm{idx}");
                let sym = self.interner.intern(&arm_name);
                let (fields, kind_tag, kind_str_tag) = self.resolve_struct_members(members);
                self.types.add_struct(StructDef {
                    id: StructId(0),
                    name: arm_name,
                    sym,
                    fields,
                    kind_tag,
                    kind_str_tag,
                    c_size: 0,
                    c_align: 1,
                    slab_stride: None,
                    span_start: vty.span().start,
                })
            } else {
                match self.resolve_type(vty) {
                    Ty::Struct(sid) => sid,
                    _ => {
                        self.diags.error(
                            "IBX1006",
                            vty.span().start,
                            format!("Union `{uname}` arm must be a `Value<T>` struct with a literal `kind` tag"),
                            "Ibex TS only admits flat tagged discriminated unions of POD `Value<T>` arms.",
                            "Define each arm as `Value<{ readonly kind: \"a\"; ... }>` or `Value<{ readonly kind: 0; ... }>`.",
                        );
                        continue;
                    }
                }
            };

            let (tag, tag_str) = if let Some(t) = self.types.struct_def(sid).kind_tag {
                if !seen_str_tags.is_empty() {
                    self.diags.error(
                        "IBX1006",
                        vty.span().start,
                        format!("Union `{uname}` cannot mix integer and string-literal `kind` tags"),
                        "All arms of one union must use either string-literal tags or integer tags consistently.",
                        "Use all string-literal tags (`\"a\" | \"b\"`) or all integer tags (`0 | 1`).",
                    );
                    continue;
                }
                if !seen_tags.insert(t) {
                    self.diags.error(
                        "IBX1006",
                        vty.span().start,
                        format!("Duplicate discriminant tag `kind: {t}` in union `{uname}`"),
                        "Every arm of a discriminated union must have a distinct `kind`.",
                        "Assign a unique tag to each arm's `kind` field.",
                    );
                    continue;
                }
                (t, None)
            } else if let Some(s) = self.types.struct_def(sid).kind_str_tag.clone() {
                if !seen_tags.is_empty() && seen_str_tags.is_empty() {
                    self.diags.error(
                        "IBX1006",
                        vty.span().start,
                        format!("Union `{uname}` cannot mix integer and string-literal `kind` tags"),
                        "All arms of one union must use either string-literal tags or integer tags consistently.",
                        "Use all string-literal tags (`\"a\" | \"b\"`) or all integer tags (`0 | 1`).",
                    );
                    continue;
                }
                if !seen_str_tags.insert(s.clone()) {
                    self.diags.error(
                        "IBX1006",
                        vty.span().start,
                        format!("Duplicate discriminant tag `kind: \"{s}\"` in union `{uname}`"),
                        "Every arm of a discriminated union must have a distinct `kind`.",
                        "Assign a unique string literal to each arm's `kind` field.",
                    );
                    continue;
                }
                let t = next_str_tag;
                next_str_tag += 1;
                seen_tags.insert(t);
                (t, Some(s))
            } else {
                self.diags.error(
                    "IBX1006",
                    vty.span().start,
                    format!("Union `{uname}` arm `{}` is missing a literal `readonly kind` tag", self.types.struct_def(sid).name),
                    "Discriminated unions compile to C tagged unions + dense `switch` tables.",
                    "Add `readonly kind: \"arm\"` or `readonly kind: 0` as a field.",
                );
                continue;
            };
            arms.push(UnionArm { tag, tag_str, struct_id: sid });
        }
        arms
    }

    pub fn resolve_type(&mut self, ty: &TSType<'_>) -> Ty {
        match ty {
            TSType::TSParenthesizedType(p) => self.resolve_type(&p.type_annotation),
            TSType::TSNumberKeyword(_) => Ty::F64,
            TSType::TSBooleanKeyword(_) => Ty::Bool,
            TSType::TSVoidKeyword(_) => Ty::Void,
            TSType::TSAnyKeyword(k) => {
                self.diags.error(
                    "IBX1001",
                    k.span.start,
                    "`any` is forbidden in Ibex TS",
                    "Dynamic `any` values require runtime tag checks and defeat static AOT specialization.",
                    "Replace `any` with a concrete scalar (`i32`, `u32`, `f64`, `boolean`), `Value<T>`, or typed buffer.",
                );
                Ty::Error
            }
            TSType::TSUnknownKeyword(k) => {
                self.diags.error(
                    "IBX1001",
                    k.span.start,
                    "`unknown` is forbidden inside `.ibx.ts` kernels",
                    "Validate untrusted data once at the outer `.ts` / `TypedSlab` boundary before calling `.ibx.ts`.",
                    "Pass a concrete `SlabView<Row>`, `TypedArray`, or `Value<T>` instead of `unknown`.",
                );
                Ty::Error
            }
            TSType::TSObjectKeyword(k) => {
                self.diags.error(
                    "IBX1001",
                    k.span.start,
                    "Open `object` type is forbidden in Ibex TS",
                    "Open objects have unknown layout and require dynamic property caches.",
                    "Declare a closed `type MyRec = Value<{ readonly ... }>` struct.",
                );
                Ty::Error
            }
            TSType::TSStringKeyword(k) => {
                self.diags.error_with_edit(
                    "IBX1005",
                    k.span.start,
                    "`string` is outside the zero-runtime Ibex TS kernel core",
                    "Ibex TS kernels avoid linking a UTF-16 string runtime/GC; UTF-8 text crosses via `StrSlice` / `BytesView`.",
                    "Replace `string` with `StrSlice` (UTF-8 byte slice).",
                    TextEdit {
                        start: k.span.start,
                        end: k.span.end,
                        replacement: "StrSlice".into(),
                    },
                );
                Ty::Error
            }
            TSType::TSTypeReference(r) => {
                let TSTypeName::IdentifierReference(id) = &r.type_name else {
                    self.diags.error(
                        "IBX1009",
                        r.span.start,
                        "Qualified type names are not supported in v0.1",
                        "Use flat top-level type identifiers.",
                        "Use a direct type name such as `i32`, `f64`, `Float64Array`, or a declared `Value<T>` type.",
                    );
                    return Ty::Error;
                };
                let name = id.name.as_str();
                match name {
                    "i32" => Ty::I32,
                    "u32" => Ty::U32,
                    "i53" => Ty::I53,
                    "f64" => Ty::F64,
                    "Bytes" | "BytesView" => Ty::BytesView,
                    "StrSlice" => Ty::StrSlice,
                    "Function" => {
                        self.diags.error(
                            "IBX1001",
                            r.span.start,
                            "`Function` type is forbidden in Ibex TS",
                            "Indirect untyped function values prevent static call resolution and inlining.",
                            "Call named top-level functions directly.",
                        );
                        Ty::Error
                    }
                    "Readonly" | "In" | "Out" | "InOut" | "Value" => {
                        if let Some(arg) = r.type_arguments.as_ref().and_then(|a| a.params.first()) {
                            self.resolve_type(arg)
                        } else {
                            Ty::Error
                        }
                    }
                    "Ranged" => self.resolve_ranged_type(r),
                    "Brand" => self.resolve_brand_type(r),
                    "ValueArray" | "SlabView" => {
                        let Some(arg) = r.type_arguments.as_ref().and_then(|a| a.params.first()) else {
                            self.diags.error(
                                "IBX1010",
                                r.span.start,
                                format!("`{name}<T>` requires exactly one `Value<T>` struct type argument"),
                                "Contiguous struct arrays and slab views require a statically known row layout.",
                                format!("Write `{name}<MyRow>` where `MyRow` is a `Value<{{ ... }}>` type."),
                            );
                            return Ty::Error;
                        };
                        match self.resolve_type(arg) {
                            Ty::Struct(sid) => {
                                if name == "ValueArray" {
                                    Ty::ValueArray(ValueElem::Struct(sid))
                                } else {
                                    Ty::SlabView(sid)
                                }
                            }
                            Ty::Union(uid) if name == "ValueArray" => {
                                Ty::ValueArray(ValueElem::Union(uid))
                            }
                            Ty::Error => Ty::Error,
                            other => {
                                self.diags.error(
                                    "IBX1006",
                                    r.span.start,
                                    format!("`{name}<T>` element type must be a flat `Value<T>` struct{}, got `{}`", if name == "ValueArray" { " or discriminated union" } else { "" }, other.display(&self.types)),
                                    "For scalar arrays use `Float64Array`/`Int32Array`/`Uint32Array`/`Uint8Array`.",
                                    if name == "ValueArray" {
                                        "Use a `TypedArray` for scalars, or a `Value<{ ... }>` struct or discriminated union for records."
                                    } else {
                                        "Use a flat `Value<{ ... }>` struct type with scalar columns for `SlabView<Row>`."
                                    },
                                );
                                Ty::Error
                            }
                        }
                    }
                    _ => {
                        if let Some(ta) = TaKind::from_name(name) {
                            return Ty::TypedArray(ta);
                        }
                        if let Some(sym) = self.interner.get(name) {
                            if let Some(sid) = self.types.lookup_struct(sym) {
                                return Ty::Struct(sid);
                            }
                            if let Some(uid) = self.types.lookup_union(sym) {
                                return Ty::Union(uid);
                            }
                            if let Some(&aliased) = self.type_aliases.get(&sym) {
                                return aliased;
                            }
                        }
                        self.diags.error(
                            "IBX1009",
                            r.span.start,
                            format!("Unknown type `{name}`"),
                            "Every type used in `.ibx.ts` must be a primitive (`i32`, `u32`, `f64`, `boolean`), `TypedArray`, `ValueArray<T>`, `SlabView<T>`, `BytesView`, or declared `Value<T>` / tagged union.",
                            format!("Declare `type {name} = Value<{{ ... }}>` or replace with a supported Ibex TS type."),
                        );
                        Ty::Error
                    }
                }
            }
            TSType::TSArrayType(arr) => {
                let elem = self.resolve_type(&arr.element_type);
                match elem {
                    Ty::Struct(sid) => Ty::ValueArray(ValueElem::Struct(sid)),
                    Ty::Union(uid) => Ty::ValueArray(ValueElem::Union(uid)),
                    Ty::F64 => {
                        self.diags.error_with_edit(
                            "IBX1005",
                            arr.span.start,
                            "Use `Float64Array` instead of `number[]` for scalar arrays",
                            "TypedArrays have exact packed memory layout, zero holes, and direct Rust FFI sharing.",
                            "Replace `number[]` / `f64[]` with `Float64Array`.",
                            TextEdit {
                                start: arr.span.start,
                                end: arr.span.end,
                                replacement: "Float64Array".into(),
                            },
                        );
                        Ty::Error
                    }
                    Ty::I32 => {
                        self.diags.error_with_edit(
                            "IBX1005",
                            arr.span.start,
                            "Use `Int32Array` instead of `i32[]` for packed integer arrays",
                            "TypedArrays guarantee contiguous 32-bit storage and zero holes on Native and Web.",
                            "Replace `i32[]` with `Int32Array`.",
                            TextEdit {
                                start: arr.span.start,
                                end: arr.span.end,
                                replacement: "Int32Array".into(),
                            },
                        );
                        Ty::Error
                    }
                    Ty::U32 => {
                        self.diags.error_with_edit(
                            "IBX1005",
                            arr.span.start,
                            "Use `Uint32Array` instead of `u32[]` for packed unsigned arrays",
                            "TypedArrays guarantee contiguous 32-bit storage and zero holes on Native and Web.",
                            "Replace `u32[]` with `Uint32Array`.",
                            TextEdit {
                                start: arr.span.start,
                                end: arr.span.end,
                                replacement: "Uint32Array".into(),
                            },
                        );
                        Ty::Error
                    }
                    Ty::Error => Ty::Error,
                    other => {
                        self.diags.error(
                            "IBX1005",
                            arr.span.start,
                            format!("Array of `{}` is not supported in v0.1", other.display(&self.types)),
                            "Use `TypedArray`s for scalars or `ValueArray<T>` for `Value<T>` structs.",
                            "Change to `Float64Array`, `Int32Array`, `Uint8Array`, or `ValueArray<MyStruct>`.",
                        );
                        Ty::Error
                    }
                }
            }
            TSType::TSFunctionType(ft) => {
                if ft.params.rest.is_some() {
                    self.diags.error(
                        "IBX1005",
                        ft.span.start,
                        "Rest parameters in function parameter types are forbidden",
                        "Compile-time monomorphized callbacks require fixed arity.",
                        "Declare explicit fixed parameter types.",
                    );
                }
                let mut params = Vec::with_capacity(ft.params.items.len());
                for p in &ft.params.items {
                    let pty = match &p.type_annotation {
                        Some(ann) => self.resolve_type(&ann.type_annotation),
                        None => {
                            self.diags.error(
                                "IBX1002",
                                p.span.start,
                                "Callback parameter type is missing an explicit annotation",
                                "Function types must declare concrete parameter types.",
                                "Annotate each callback parameter, e.g. `(a: i32, b: i32) => i32`.",
                            );
                            Ty::Error
                        }
                    };
                    params.push(pty);
                }
                let ret = self.resolve_type(&ft.return_type.type_annotation);
                Ty::Fn(self.types.intern_fn_sig(params, ret))
            }
            other => {
                self.diags.error(
                    "IBX1005",
                    other.span().start,
                    "Unsupported TypeScript type construct in `.ibx.ts`",
                    "Ibex TS v0.1 admits only concrete nominal POD types, flat tagged unions, and typed buffers.",
                    "Replace with a concrete named `Value<T>` type, scalar, or `TypedArray`.",
                );
                Ty::Error
            }
        }
    }

    fn collect_fn_sig(&mut self, f: &oxc_ast::ast::Function<'_>, exported: bool, decl_span: u32) {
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
            return;
        };
        let name = id.name.to_string();
        if crate::check_v010::is_reserved_intrinsic_name(&name) {
            self.diags.error("IBX1006", f.span.start, format!("Function `{name}` shadows a reserved Ibex TS built-in intrinsic"), "Built-in intrinsics cannot be redefined by user functions without creating TS/AOT divergence.", format!("Rename `{name}` to a non-reserved identifier."));
        }
        let sym = self.interner.intern(&name);
        let mut params = Vec::with_capacity(f.params.items.len());
        let mut param_brands = Vec::with_capacity(f.params.items.len());
        let mut param_ranges = Vec::with_capacity(f.params.items.len());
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
            if exported && !pty.is_export_param() && !pty.is_flat_pod_struct(&self.types) {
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
        if exported && !ret_ty.is_export_return() && !ret_ty.is_flat_pod_struct(&self.types) {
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
        if self.fn_by_sym.contains_key(&sym) {
            self.diags.error(
                "IBX1009",
                f.span.start,
                format!("Duplicate function definition `{name}`"),
                "Every top-level function in a compiled `.ibx.ts` unit (including linked relative imports) must have a unique name.",
                format!("Rename one of the `{name}` definitions."),
            );
            return;
        }
        let fn_id = FnId(self.fn_sigs.len() as u32);
        self.fn_by_sym.insert(sym, fn_id);
        self.fn_sigs.push(FnSig {
            id: fn_id,
            name,
            sym,
            exported,
            params,
            param_brands,
            param_ranges,
            ret_ty,
            ret_brand,
            ret_range,
            req,
            span: f.span.start,
        });
    }

    fn check_top_var(&mut self, vdecl: &VariableDeclaration<'_>) {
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
                && crate::check_v010::is_slab_layout_type_ann(d.type_annotation.as_deref())
                && let Some(entries) = crate::check_v010::try_parse_slab_layout_literal(init_ast)
            {
                self.global_slab_layouts.insert(sym, entries);
                continue;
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
            let init = self.check_expr(init_ast, declared_ty, &mut dummy);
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
            ExprKind::ConstTable(_) | ExprKind::BytesLit(_) => true,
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

    fn check_fn_body(&mut self, sig: FnSig, f: &oxc_ast::ast::Function<'_>) -> crate::ir::Function {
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

pub(crate) fn extract_const_i32_expr(expr: &Expression<'_>) -> Option<i32> {
    match expr {
        Expression::NumericLiteral(n)
            if n.value.fract() == 0.0 && n.value >= i32::MIN as f64 && n.value <= i32::MAX as f64 =>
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
