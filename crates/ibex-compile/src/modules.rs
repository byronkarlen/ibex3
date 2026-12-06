//! Per-file AST-direct ES module compilation with static `ResolveExport` validation,
//! cell-backed live-export getters, and per-function `source_file_str` debug attribution.
//!
//! Zero source concatenation and zero `Codegen` round-trips: each file is parsed once
//! into a shared arena with its true `SourceType` and its own original `LineIndex`.
//!
//! @ref LLP 0003#3-compiler-lowering-for-full-es2024--typescript-ibex-compile — static modules and standalone exports
//! @ref LLP 0005.003#step-0--delete-syntaxnormalize-codegen-round-trip--add-per-function-file-attribution — per-file AST module compilation

use std::{
    collections::{HashMap, HashSet},
    path::{Path, PathBuf},
};

use ibex_bc::{FuncBuild, ModuleBuilder, verify_function, verify_module_header};
use oxc_allocator::Allocator;
use oxc_ast::{AstKind, ast::*};
use oxc_parser::Parser;
use oxc_semantic::{Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, SourceType};

use crate::{
    CancelPoint, CompileError, CompileOptions, Result,
    debug_info::LineIndex,
    lower::Lower,
    modules_bundle::{
        BundleHelperIds, build_bundle_entry, build_import_lazy_fn, build_resolve_ns_fn,
        build_run_dep_fn, path_to_file_url,
    },
    pool::Pools,
    scope::{Analysis, ImportTarget, ModuleExport, ModulePlan, Unit},
};

/// Compile an entry file and its relative static & lazy-literal `import("./...")` dependencies
/// directly from per-file Oxc ASTs into a single zero-duplication `.ibc` bundle.
///
/// @ref LLP 0005.005#1-static-bundle-lazy-import-acyclic-top-level-await-and-importmeta — static-bundle lazy import & acyclic TLA
pub fn compile_file(path: &Path, options: &CompileOptions) -> Result<Vec<u8>> {
    options.check_cancelled(CancelPoint::Entry)?;
    let allocator = Allocator::default();
    let mut graph = Graph::new(&allocator);
    let entry = graph.load_graph(path, options)?;
    let entry_is_mjs = path
        .extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| e.eq_ignore_ascii_case("mjs") || e.eq_ignore_ascii_case("mts"));
    if !options.return_module_namespace
        && !entry_is_mjs
        && options.required_profiles == 0
        && graph.files.len() == 1
        && graph.files[entry].dependencies.is_empty()
        && graph.files[entry].dynamic_imports.is_empty()
    {
        let file = graph.files.pop().unwrap();
        let entry_name = path.to_string_lossy().into_owned();
        let url = path_to_file_url(&file.path);
        let source_map = options
            .source_map
            .as_deref()
            .and_then(crate::sourcemap::SourceMapV3::parse)
            .or_else(|| crate::sourcemap::SourceMapV3::from_source_inline(file.source));
        return crate::compile_parsed_with_url(
            file.source,
            file.program,
            file.semantic,
            &entry_name,
            url,
            source_map,
            options,
        )
        .map_err(|mut e| {
            e.message = format!("{entry_name}: {}", e.message);
            e
        });
    }
    graph.compile_bundle(path, entry, options)
}

struct Graph<'a> {
    allocator: &'a Allocator,
    files: Vec<File<'a>>,
    ids: HashMap<PathBuf, usize>,
    visiting: HashSet<PathBuf>,
    visiting_tla: Vec<(PathBuf, bool)>,
    pending_dynamic: Vec<(usize, u32, PathBuf)>,
}

struct File<'a> {
    path: PathBuf,
    source: &'a str,
    program: &'a Program<'a>,
    semantic: Semantic<'a>,
    dependencies: HashMap<String, usize>,
    static_dep_order: Vec<usize>,
    dynamic_imports: HashMap<u32, usize>,
    has_own_tla: bool,
}

fn has_top_level_await(semantic: &Semantic<'_>) -> bool {
    let scoping = semantic.scoping();
    semantic.nodes().iter().any(|n| {
        if !matches!(n.kind(), AstKind::AwaitExpression(_)) {
            return false;
        }
        !scoping.scope_ancestors(n.scope_id()).any(|s| {
            let flags = scoping.scope_flags(s);
            flags.is_function() || flags.is_class_static_block()
        })
    })
}

fn collect_literal_dynamic_imports(semantic: &Semantic<'_>) -> Vec<(u32, String)> {
    let mut out = Vec::new();
    for node in semantic.nodes().iter() {
        if let AstKind::ImportExpression(ie) = node.kind()
            && let Expression::StringLiteral(s) = &ie.source
        {
            out.push((ie.span.start, s.value.display().to_string()));
        }
    }
    out
}

fn io_error(path: &Path, error: impl std::fmt::Display) -> CompileError {
    CompileError::new(format!("{}: {error}", path.display()))
}

impl<'a> Graph<'a> {
    fn new(allocator: &'a Allocator) -> Self {
        Self {
            allocator,
            files: Vec::new(),
            ids: HashMap::new(),
            visiting: HashSet::new(),
            visiting_tla: Vec::new(),
            pending_dynamic: Vec::new(),
        }
    }

    fn load_graph(&mut self, entry_path: &Path, options: &CompileOptions) -> Result<usize> {
        let entry = self.load(
            entry_path,
            options.is_typescript,
            options.is_script,
            options,
        )?;
        while let Some((from_id, span_start, resolved)) = self.pending_dynamic.pop() {
            let target_id = self.load(&resolved, false, false, options)?;
            self.files[from_id]
                .dynamic_imports
                .insert(span_start, target_id);
        }
        Ok(entry)
    }

    fn load(
        &mut self,
        path: &Path,
        typescript: bool,
        is_script: bool,
        options: &CompileOptions,
    ) -> Result<usize> {
        options.check_cancelled(CancelPoint::Load)?;
        let admit_policy = options.admit_policy.as_ref();
        let path = path.canonicalize().map_err(|e| io_error(path, e))?;
        if self.visiting.contains(&path) {
            let cycle_start = self
                .visiting_tla
                .iter()
                .position(|(p, _)| *p == path)
                .unwrap_or(0);
            let cycle_has_tla = self.visiting_tla[cycle_start..].iter().any(|&(_, tla)| tla);
            let msg = if cycle_has_tla {
                "cyclic top-level await is not supported in static bundles"
            } else {
                "cyclic static imports require a host module loader"
            };
            return Err(io_error(&path, msg));
        }
        if let Some(&id) = self.ids.get(&path) {
            return Ok(id);
        }
        let raw = std::fs::read_to_string(&path).map_err(|e| io_error(&path, e))?;
        let source: &'a str = self.allocator.alloc_str(&raw);
        let base_ty = SourceType::from_path(&path).unwrap_or_default();
        let ty = if is_script {
            base_ty.with_script(true)
        } else {
            base_ty.with_module(true)
        };
        let ty = if typescript {
            ty.with_typescript(true)
        } else {
            ty
        };
        let path_str = path.to_string_lossy();
        crate::limits::check_source_limits(source, &path_str, &options.limits)?;
        let parsed = Parser::new(self.allocator, source, ty).parse();
        if !parsed.diagnostics.is_empty() {
            let diags = crate::limits::oxc_diagnostics_to_structured(
                source,
                &path_str,
                "E_SYNTAX",
                &parsed.diagnostics,
            );
            let mut err = io_error(
                &path,
                parsed
                    .diagnostics
                    .iter()
                    .map(|d| d.clone().render_with_source_code(source).to_string())
                    .collect::<Vec<_>>()
                    .join("\n"),
            );
            err.diagnostics = diags;
            return Err(err);
        }
        let program: &'a Program<'a> = self.allocator.alloc(parsed.program);
        let built = SemanticBuilder::new()
            .with_build_nodes(true)
            .with_check_syntax_error(true)
            .build(program);
        if !built.diagnostics.is_empty() {
            let diags = crate::limits::oxc_diagnostics_to_structured(
                source,
                &path_str,
                "E_SEMANTIC",
                &built.diagnostics,
            );
            let mut err = io_error(
                &path,
                built
                    .diagnostics
                    .iter()
                    .map(|d| d.clone().render_with_source_code(source).to_string())
                    .collect::<Vec<_>>()
                    .join("\n"),
            );
            err.diagnostics = diags;
            return Err(err);
        }
        crate::limits::check_semantic_ast_depth(
            source,
            &path_str,
            &built.semantic,
            &options.limits,
        )?;
        if let Some(policy) = admit_policy {
            let line_index = LineIndex::new(source);
            let label = path.to_string_lossy();
            let report =
                crate::admit::check_program(program, &built.semantic, &line_index, &label, policy);
            if report.is_rejected() {
                return Err(report.into_compile_error());
            }
        }
        let own_tla = has_top_level_await(&built.semantic);
        let dyn_literals = collect_literal_dynamic_imports(&built.semantic);

        self.visiting.insert(path.clone());
        self.visiting_tla.push((path.clone(), own_tla));

        let mut dependencies = HashMap::new();
        let mut static_dep_order = Vec::new();
        for statement in &program.body {
            let specifier = match statement {
                Statement::ImportDeclaration(d) if !d.import_kind.is_type() => Some(&d.source),
                Statement::ExportFromDeclaration(d) if !d.export_kind.is_type() => Some(&d.source),
                Statement::ExportAllDeclaration(d) if !d.export_kind.is_type() => Some(&d.source),
                _ => None,
            };
            if let Some(specifier) = specifier {
                let specifier = specifier.value.display().to_string();
                if !specifier.starts_with('.') {
                    self.visiting.remove(&path);
                    self.visiting_tla.pop();
                    return Err(io_error(
                        &path,
                        format!("package import {specifier:?} requires a host module resolver"),
                    ));
                }
                let base = path.parent().unwrap().join(&specifier);
                let resolved = match resolve(&base) {
                    Some(r) => r,
                    None => {
                        self.visiting.remove(&path);
                        self.visiting_tla.pop();
                        return Err(io_error(&path, format!("cannot resolve {specifier:?}")));
                    }
                };
                let dep_id = self.load(&resolved, false, false, options)?;
                dependencies.insert(specifier, dep_id);
                if !static_dep_order.contains(&dep_id) {
                    static_dep_order.push(dep_id);
                }
            }
        }
        self.visiting.remove(&path);
        self.visiting_tla.pop();

        let id = self.files.len();
        for (span_start, spec) in dyn_literals {
            if spec.starts_with('.') {
                let base = path.parent().unwrap().join(&spec);
                let resolved = resolve(&base)
                    .ok_or_else(|| io_error(&path, format!("cannot resolve {spec:?}")))?;
                self.pending_dynamic.push((id, span_start, resolved));
            }
        }

        self.ids.insert(path.clone(), id);
        self.files.push(File {
            path,
            source,
            program,
            semantic: built.semantic,
            dependencies,
            static_dep_order,
            dynamic_imports: HashMap::new(),
            has_own_tla: own_tla,
        });
        Ok(id)
    }

    fn compile_bundle(
        self,
        entry_path: &Path,
        entry_idx: usize,
        options: &CompileOptions,
    ) -> Result<Vec<u8>> {
        let num_files = self.files.len();
        // 1. Validate static export/import graph (Lane C ResolveExport).
        let meta: Vec<ModuleMeta> = self
            .files
            .iter()
            .enumerate()
            .map(|(id, file)| analyze_module(file, id))
            .collect::<Result<Vec<_>>>()?;
        validate_graph(&self.files, &meta)?;

        // 2. Arguments are captured directly from `CallFrame` (`NewRestArray` + `FUNC_FLAG_NEEDS_ARGC`),
        // so bundled modules do not need a shared `ArgsState` side-channel.
        let any_uses_arguments = false;

        // 2b. Propagate async-module status across the static dependency DAG.
        let mut is_async: Vec<bool> = self.files.iter().map(|f| f.has_own_tla).collect();
        let mut changed = true;
        while changed {
            changed = false;
            for (id, file) in self.files.iter().enumerate() {
                if !is_async[id] && file.static_dep_order.iter().any(|&dep| is_async[dep]) {
                    is_async[id] = true;
                    changed = true;
                }
            }
        }

        // 3. Build per-file ModulePlans.
        let mut plans = Vec::with_capacity(num_files);
        for (id, file) in self.files.iter().enumerate() {
            let star_bindings = resolved_star_exports(&meta, id);
            plans.push(build_module_plan(
                file,
                id,
                num_files,
                &meta,
                &star_bindings,
                &is_async,
                any_uses_arguments,
            )?);
        }

        let mut sources = Vec::with_capacity(num_files);
        let mut paths = Vec::with_capacity(num_files);
        let mut file_programs = Vec::with_capacity(num_files);
        let mut semantics = Vec::with_capacity(num_files);
        for file in self.files {
            sources.push(file.source);
            paths.push(file.path);
            file_programs.push(file.program);
            semantics.push(file.semantic);
        }

        // 4. Analyze each module AST independently, then share bundle-wide `max_ctor_arity`
        //    so implicit derived constructors exported across modules forward all arguments.
        let mut analyses = Vec::with_capacity(num_files);
        for ((prog, sem), plan) in file_programs.into_iter().zip(semantics).zip(plans) {
            analyses.push(Analysis::new_with_module(
                prog,
                sem,
                Some(plan),
                String::new(),
            )?);
        }
        let bundle_max_ctor_arity = analyses.iter().map(|a| a.max_ctor_arity).max().unwrap_or(0);
        for analysis in &mut analyses {
            analysis.max_ctor_arity = bundle_max_ctor_arity;
        }

        // 5. Reserve ALL atoms across ALL modules before arbitrary string literals.
        let mut module = ModuleBuilder::new();
        let mut pools = Pools::default();
        let mut all_atoms = Vec::<String>::new();
        all_atoms.extend(
            [
                "Object",
                "create",
                "defineProperty",
                "enumerable",
                "get",
                "Promise",
                "withResolvers",
                "promise",
                "resolve",
                "reject",
                "then",
                "TypeError",
                "url",
            ]
            .map(str::to_string),
        );
        if any_uses_arguments {
            all_atoms
                .extend(["Function", "prototype", "call", "apply", "Reflect"].map(str::to_string));
        }
        for analysis in &analyses {
            all_atoms.extend(analysis.atom_names());
        }
        all_atoms.sort();
        all_atoms.dedup();
        for name in all_atoms {
            if module.intern_string(&name) > u16::MAX as u32 {
                return Err(CompileError::new(
                    "more than 65536 identifier/property atoms",
                ));
            }
        }

        let entry_name = entry_path.to_string_lossy().into_owned();
        let entry_file_str = module.set_source_file(&entry_name);

        // 6. Compute function ID bases:
        //    fn#0 = bundle bootstrap
        //    fn#1 = shared ArgsPrepare (only if any_uses_arguments)
        //    next 3 = bundle runtime helpers (run_dep, import_lazy, resolve_ns)
        //    then each module's functions contiguously.
        let args_prep_fn_id: Option<u16> = any_uses_arguments.then_some(1);
        let helper_base: u16 = if any_uses_arguments { 2 } else { 1 };
        let helpers = BundleHelperIds {
            run_dep: helper_base,
            import_lazy: helper_base + 1,
            resolve_ns: helper_base + 2,
        };
        let mut cursor: usize = (helper_base + 3) as usize;
        let mut fn_bases = Vec::with_capacity(num_files);
        for analysis in &analyses {
            if cursor + analysis.functions.len() > u16::MAX as usize + 1 {
                return Err(CompileError::new(
                    "more than 65536 functions across modules",
                ));
            }
            fn_bases.push(cursor as u16);
            cursor += analysis.functions.len();
        }
        crate::limits::check_function_count(&entry_name, cursor, &options.limits)?;

        // 7. Emit fn#0: bundle bootstrap entry function.
        let bootstrap = build_bundle_entry(
            &mut module,
            &mut pools,
            &fn_bases,
            &is_async,
            entry_idx,
            args_prep_fn_id,
            helpers,
            false,
            options.return_module_namespace,
        )?;
        let boot_id = module.add_function(bootstrap);
        debug_assert_eq!(boot_id, 0);
        module.set_func_source_file_id(boot_id, entry_file_str);

        // 8. Emit fn#1: shared ArgsPrepare helper (if any module uses `arguments`).
        if any_uses_arguments {
            let empty_line_index = LineIndex::new("");
            let prep_fn = build_shared_args_prepare(&mut module, &mut pools, &empty_line_index)?;
            let prep_id = module.add_function(prep_fn);
            debug_assert_eq!(prep_id, 1);
            module.set_func_source_file_id(prep_id, entry_file_str);
        }

        // 8b. Emit bundle module-loader helpers (run_dep, import_lazy, resolve_ns).
        let run_dep_fn = build_run_dep_fn(&mut module, any_uses_arguments)?;
        let run_dep_id = module.add_function(run_dep_fn);
        debug_assert_eq!(run_dep_id, helpers.run_dep);
        module.set_func_source_file_id(run_dep_id, entry_file_str);

        let import_lazy_fn = build_import_lazy_fn(&mut module, helpers.resolve_ns)?;
        let import_lazy_id = module.add_function(import_lazy_fn);
        debug_assert_eq!(import_lazy_id, helpers.import_lazy);
        module.set_func_source_file_id(import_lazy_id, entry_file_str);

        let resolve_ns_fn = build_resolve_ns_fn(&mut module)?;
        let resolve_ns_id = module.add_function(resolve_ns_fn);
        debug_assert_eq!(resolve_ns_id, helpers.resolve_ns);
        module.set_func_source_file_id(resolve_ns_id, entry_file_str);

        // 9. Compile each module directly from its own AST, LineIndex, and source_file_str.
        let entry_canon = &paths[entry_idx];
        for mod_idx in 0..num_files {
            let line_index = LineIndex::new(sources[mod_idx]);
            let file_label = if mod_idx == entry_idx {
                entry_name.clone()
            } else {
                display_module_path(entry_path, entry_canon, &paths[mod_idx])
            };
            let file_str_id = module.intern_string(&file_label);
            let fn_base = fn_bases[mod_idx];
            let analysis = &analyses[mod_idx];
            for (local_id, unit) in analysis.functions.iter().enumerate() {
                options.check_cancelled(CancelPoint::Lower)?;
                let (function, lines) = Lower::new_with_base(
                    &mut module,
                    &mut pools,
                    analysis,
                    local_id as u16,
                    fn_base,
                )?
                .compile(*unit, &line_index)?;
                let actual_id = module.add_function(function);
                debug_assert_eq!(actual_id, fn_base + local_id as u16);
                module.set_func_source_file_id(actual_id, file_str_id);
                if !lines.is_empty() {
                    module.set_func_line_table(actual_id, lines);
                }
            }
        }

        if options.required_profiles != 0 {
            module.require_profile(options.required_profiles);
        }
        module.set_entry(0);
        let bytes = module.finish();
        let view = verify_module_header(&bytes).map_err(|e| CompileError::new(e.to_string()))?;
        for id in 0..view.header.num_functions {
            options.check_cancelled(CancelPoint::Verify)?;
            verify_function(&view, id).map_err(|e| CompileError::new(e.to_string()))?;
        }
        Ok(bytes)
    }
}

pub(crate) fn build_shared_args_prepare_pub(
    module: &mut ModuleBuilder,
    pools: &mut Pools,
    line_index: &LineIndex<'_>,
) -> Result<FuncBuild> {
    build_shared_args_prepare(module, pools, line_index)
}

fn build_shared_args_prepare(
    module: &mut ModuleBuilder,
    pools: &mut Pools,
    line_index: &LineIndex<'_>,
) -> Result<FuncBuild> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, "", SourceType::mjs()).parse();
    let semantic = SemanticBuilder::new()
        .with_build_nodes(true)
        .build(&parsed.program)
        .semantic;
    let mut analysis = Analysis::new(&parsed.program, semantic)?;
    let prep_local = analysis.push_helper_unit(Unit::ArgsPrepare);
    let (func, _) =
        Lower::new(module, pools, &analysis, prep_local)?.compile(Unit::ArgsPrepare, line_index)?;
    Ok(func)
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum ExportEntry {
    Local(usize, String),
    Namespace(usize),
    Indirect(usize, String),
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum ResolvedBinding {
    Local(usize, String),
    Namespace(usize),
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Resolution {
    Resolved(ResolvedBinding),
    Ambiguous,
    NotFound,
}

#[derive(Default)]
struct ModuleMeta {
    exports: HashMap<String, ExportEntry>,
    type_exports: HashMap<String, ExportEntry>,
    star_exports: Vec<usize>,
    imports_to_check: Vec<(usize, String)>,
    indirects_to_check: Vec<(usize, String)>,
}

fn type_declaration_name(decl: &Declaration<'_>) -> Option<String> {
    match decl {
        Declaration::TSTypeAliasDeclaration(t) => Some(t.id.name.to_string()),
        Declaration::TSInterfaceDeclaration(i) => Some(i.id.name.to_string()),
        Declaration::VariableDeclaration(d) if d.declare => {
            d.declarations.first().and_then(|v| match &v.id {
                BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
                _ => None,
            })
        }
        Declaration::ClassDeclaration(c) if c.declare => c.id.as_ref().map(|i| i.name.to_string()),
        Declaration::TSEnumDeclaration(e) if e.declare => Some(e.id.name.to_string()),
        Declaration::TSNamespaceDeclaration(m) if m.declare => Some(m.id.name.to_string()),
        _ => None,
    }
}

fn is_value_declaration(decl: &Declaration<'_>) -> bool {
    match decl {
        Declaration::VariableDeclaration(d) => !d.declare,
        Declaration::FunctionDeclaration(f) => f.body.is_some(),
        Declaration::ClassDeclaration(c) => !c.declare,
        Declaration::TSEnumDeclaration(e) => !e.declare,
        Declaration::TSNamespaceDeclaration(m) => !m.declare,
        Declaration::TSTypeAliasDeclaration(_)
        | Declaration::TSInterfaceDeclaration(_)
        | Declaration::TSImportEqualsDeclaration(_)
        | Declaration::TSExternalModuleDeclaration(_)
        | Declaration::TSGlobalDeclaration(_) => false,
    }
}

fn declaration_root_symbols(
    decl: &Declaration<'_>,
    semantic: &Semantic<'_>,
) -> Vec<(String, SymbolId)> {
    if !is_value_declaration(decl) {
        return Vec::new();
    }
    let span = decl.span();
    let root = semantic.scoping().root_scope_id();
    let mut out = Vec::new();
    for symbol in semantic.scoping().symbol_ids() {
        let s = semantic.scoping().symbol_span(symbol);
        if semantic.scoping().symbol_scope_id(symbol) == root
            && s.start >= span.start
            && s.end <= span.end
        {
            out.push((semantic.scoping().symbol_name(symbol).to_string(), symbol));
        }
    }
    out
}

fn analyze_module(file: &File<'_>, id: usize) -> Result<ModuleMeta> {
    let semantic = &file.semantic;
    let mut meta = ModuleMeta::default();
    let mut local_imports = HashMap::<SymbolId, ExportEntry>::new();
    let mut root_symbols = HashMap::<String, SymbolId>::new();
    for symbol in semantic.scoping().symbol_ids() {
        if semantic.scoping().symbol_scope_id(symbol) == semantic.scoping().root_scope_id() {
            root_symbols.insert(semantic.scoping().symbol_name(symbol).to_string(), symbol);
        }
    }
    let insert_export = |meta: &mut ModuleMeta, name: String, entry: ExportEntry| -> Result<()> {
        if meta.exports.insert(name.clone(), entry).is_some() {
            return Err(io_error(
                &file.path,
                format!("SyntaxError: duplicate export {name:?}"),
            ));
        }
        Ok(())
    };
    for statement in &file.program.body {
        if let Statement::ImportDeclaration(d) = statement {
            if d.import_kind.is_type() {
                continue;
            }
            let dep = file.dependencies[&d.source.value.display().to_string()];
            for specifier in d.specifiers.iter().flatten() {
                match specifier {
                    ImportDeclarationSpecifier::ImportSpecifier(s) => {
                        if s.import_kind.is_type() {
                            continue;
                        }
                        let imported = export_name(&s.imported);
                        meta.imports_to_check.push((dep, imported.clone()));
                        local_imports.insert(
                            s.local.symbol_id.get().unwrap(),
                            ExportEntry::Indirect(dep, imported),
                        );
                    }
                    ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                        meta.imports_to_check.push((dep, "default".into()));
                        local_imports.insert(
                            s.local.symbol_id.get().unwrap(),
                            ExportEntry::Indirect(dep, "default".into()),
                        );
                    }
                    ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                        local_imports.insert(
                            s.local.symbol_id.get().unwrap(),
                            ExportEntry::Namespace(dep),
                        );
                    }
                }
            }
        }
    }
    for statement in &file.program.body {
        match statement {
            Statement::ExportDeclaration(d) => {
                let syms = declaration_root_symbols(&d.declaration, semantic);
                if syms.is_empty() {
                    if let Some(name) = type_declaration_name(&d.declaration) {
                        meta.type_exports
                            .insert(name.clone(), ExportEntry::Local(id, name));
                    }
                } else {
                    for (name, _) in syms {
                        insert_export(&mut meta, name.clone(), ExportEntry::Local(id, name))?;
                    }
                }
            }
            Statement::ExportNamedDeclaration(d) => {
                for s in &d.specifiers {
                    let local = export_name(&s.local);
                    let exported = export_name(&s.exported);
                    if d.export_kind.is_type() || s.export_kind.is_type() {
                        let entry = root_symbols
                            .get(&local)
                            .and_then(|sym| local_imports.get(sym))
                            .cloned()
                            .unwrap_or(ExportEntry::Local(id, local));
                        meta.type_exports.insert(exported, entry);
                        continue;
                    }
                    let Some(&symbol) = root_symbols.get(&local) else {
                        return Err(io_error(
                            &file.path,
                            format!("SyntaxError: export {local:?} is not defined"),
                        ));
                    };
                    if semantic.scoping().symbol_flags(symbol).is_type()
                        && !semantic.scoping().symbol_flags(symbol).is_value()
                    {
                        meta.type_exports
                            .insert(exported, ExportEntry::Local(id, local));
                        continue;
                    }
                    let entry = local_imports
                        .get(&symbol)
                        .cloned()
                        .unwrap_or(ExportEntry::Local(id, local));
                    insert_export(&mut meta, exported, entry)?;
                }
            }
            Statement::ExportDefaultDeclaration(d) => {
                if matches!(
                    d.declaration,
                    ExportDefaultDeclarationKind::TSInterfaceDeclaration(_)
                ) {
                    meta.type_exports
                        .insert("default".into(), ExportEntry::Local(id, "default".into()));
                    continue;
                }
                insert_export(
                    &mut meta,
                    "default".into(),
                    ExportEntry::Local(id, "default".into()),
                )?;
            }
            Statement::ExportFromDeclaration(d) => {
                let source = d.source.value.display().to_string();
                if d.export_kind.is_type() {
                    for s in &d.specifiers {
                        let exported = export_name(&s.exported);
                        let entry = file
                            .dependencies
                            .get(&source)
                            .map(|&dep| ExportEntry::Indirect(dep, export_name(&s.local)))
                            .unwrap_or_else(|| ExportEntry::Local(id, exported.clone()));
                        meta.type_exports.insert(exported, entry);
                    }
                    continue;
                }
                let dep = file.dependencies[&source];
                for s in &d.specifiers {
                    let local = export_name(&s.local);
                    let exported = export_name(&s.exported);
                    if s.export_kind.is_type() {
                        meta.type_exports
                            .insert(exported, ExportEntry::Indirect(dep, local));
                        continue;
                    }
                    meta.indirects_to_check.push((dep, local.clone()));
                    insert_export(&mut meta, exported, ExportEntry::Indirect(dep, local))?;
                }
            }
            Statement::ExportAllDeclaration(d) => {
                if d.export_kind.is_type() {
                    continue;
                }
                let dep = file.dependencies[&d.source.value.display().to_string()];
                if let Some(name) = &d.exported {
                    insert_export(&mut meta, export_name(name), ExportEntry::Namespace(dep))?;
                } else {
                    meta.star_exports.push(dep);
                }
            }
            _ => {}
        }
    }
    Ok(meta)
}

fn build_module_plan(
    file: &File<'_>,
    id: usize,
    num_modules: usize,
    meta: &[ModuleMeta],
    star_bindings: &[(String, usize)],
    is_async_table: &[bool],
    shared_args_state: bool,
) -> Result<ModulePlan> {
    let semantic = &file.semantic;
    let root = semantic.scoping().root_scope_id();
    let mut root_symbols = HashMap::<String, SymbolId>::new();
    for symbol in semantic.scoping().symbol_ids() {
        if semantic.scoping().symbol_scope_id(symbol) == root {
            root_symbols.insert(semantic.scoping().symbol_name(symbol).to_string(), symbol);
        }
    }
    let mut imports = HashMap::<SymbolId, ImportTarget>::new();
    let mut elided_type_imports = HashSet::<SymbolId>::new();
    let mut exports = Vec::<ModuleExport>::new();

    for statement in &file.program.body {
        let Statement::ImportDeclaration(d) = statement else {
            continue;
        };
        if d.import_kind.is_type() {
            continue;
        }
        let dep = file.dependencies[&d.source.value.display().to_string()];
        for specifier in d.specifiers.iter().flatten() {
            match specifier {
                ImportDeclarationSpecifier::ImportSpecifier(s) => {
                    if s.import_kind.is_type() {
                        continue;
                    }
                    let remote_name = export_name(&s.imported);
                    let local_sym = s.local.symbol_id.get().unwrap();
                    if !matches!(
                        resolve_export(meta, dep, &remote_name),
                        Resolution::Resolved(_)
                    ) {
                        elided_type_imports.insert(local_sym);
                        continue;
                    }
                    imports.insert(
                        local_sym,
                        ImportTarget::Named {
                            dep_mod: dep,
                            remote_name,
                        },
                    );
                }
                ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                    let local_sym = s.local.symbol_id.get().unwrap();
                    if !matches!(
                        resolve_export(meta, dep, "default"),
                        Resolution::Resolved(_)
                    ) {
                        elided_type_imports.insert(local_sym);
                        continue;
                    }
                    imports.insert(
                        local_sym,
                        ImportTarget::Named {
                            dep_mod: dep,
                            remote_name: "default".into(),
                        },
                    );
                }
                ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                    imports.insert(
                        s.local.symbol_id.get().unwrap(),
                        ImportTarget::Namespace { dep_mod: dep },
                    );
                }
            }
        }
    }

    for statement in &file.program.body {
        match statement {
            Statement::ExportDeclaration(d) => {
                for (name, symbol) in declaration_root_symbols(&d.declaration, semantic) {
                    exports.push(ModuleExport::Local {
                        exported_name: name,
                        symbol,
                    });
                }
            }
            Statement::ExportNamedDeclaration(d) => {
                if d.export_kind.is_type() {
                    continue;
                }
                for s in &d.specifiers {
                    if s.export_kind.is_type() {
                        continue;
                    }
                    let local = export_name(&s.local);
                    let exported_name = export_name(&s.exported);
                    let symbol = root_symbols[&local];
                    if elided_type_imports.contains(&symbol)
                        || (semantic.scoping().symbol_flags(symbol).is_type()
                            && !semantic.scoping().symbol_flags(symbol).is_value())
                    {
                        continue;
                    }
                    if let Some(target) = imports.get(&symbol) {
                        match target {
                            ImportTarget::Named {
                                dep_mod,
                                remote_name,
                            } => exports.push(ModuleExport::Indirect {
                                exported_name,
                                dep_mod: *dep_mod,
                                remote_name: remote_name.clone(),
                            }),
                            ImportTarget::Namespace { dep_mod }
                            | ImportTarget::VirtualCapDefault { dep_mod } => {
                                exports.push(ModuleExport::Namespace {
                                    exported_name,
                                    dep_mod: *dep_mod,
                                })
                            }
                            ImportTarget::CjsDefault { dep_mod } => {
                                exports.push(ModuleExport::CjsDefault {
                                    exported_name,
                                    dep_mod: *dep_mod,
                                })
                            }
                            ImportTarget::CjsNamed { dep_mod, prop_name } => {
                                exports.push(ModuleExport::CjsNamed {
                                    exported_name,
                                    dep_mod: *dep_mod,
                                    prop_name: prop_name.clone(),
                                })
                            }
                        }
                    } else {
                        exports.push(ModuleExport::Local {
                            exported_name,
                            symbol,
                        });
                    }
                }
            }
            Statement::ExportDefaultDeclaration(d) => {
                if matches!(
                    d.declaration,
                    ExportDefaultDeclarationKind::TSInterfaceDeclaration(_)
                ) {
                    continue;
                }
                let local_sym = match &d.declaration {
                    ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                        f.id.as_ref().and_then(|i| i.symbol_id.get())
                    }
                    ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                        c.id.as_ref().and_then(|i| i.symbol_id.get())
                    }
                    _ => None,
                };
                if let Some(symbol) = local_sym {
                    exports.push(ModuleExport::Local {
                        exported_name: "default".into(),
                        symbol,
                    });
                } else {
                    exports.push(ModuleExport::DefaultExpr);
                }
            }
            Statement::ExportFromDeclaration(d) => {
                if d.export_kind.is_type() {
                    continue;
                }
                let dep_mod = file.dependencies[&d.source.value.display().to_string()];
                for s in &d.specifiers {
                    if s.export_kind.is_type() {
                        continue;
                    }
                    let remote_name = export_name(&s.local);
                    if !matches!(
                        resolve_export(meta, dep_mod, &remote_name),
                        Resolution::Resolved(_)
                    ) {
                        continue;
                    }
                    exports.push(ModuleExport::Indirect {
                        exported_name: export_name(&s.exported),
                        dep_mod,
                        remote_name,
                    });
                }
            }
            Statement::ExportAllDeclaration(d) => {
                if d.export_kind.is_type() {
                    continue;
                }
                let dep_mod = file.dependencies[&d.source.value.display().to_string()];
                if let Some(name) = &d.exported {
                    exports.push(ModuleExport::Namespace {
                        exported_name: export_name(name),
                        dep_mod,
                    });
                }
            }
            _ => {}
        }
    }

    for (key, dep_mod) in star_bindings {
        exports.push(ModuleExport::Indirect {
            exported_name: key.clone(),
            dep_mod: *dep_mod,
            remote_name: key.clone(),
        });
    }

    let static_deps = file
        .static_dep_order
        .iter()
        .map(|&dep| (dep, is_async_table[dep]))
        .collect();

    Ok(ModulePlan {
        mod_id: id,
        num_modules,
        module_url: path_to_file_url(&file.path),
        imports,
        exports,
        static_deps,
        dynamic_imports: file.dynamic_imports.clone(),
        is_async: is_async_table[id],
        shared_args_state,
        ..ModulePlan::default()
    })
}

fn resolve_export(modules: &[ModuleMeta], id: usize, name: &str) -> Resolution {
    if let Some(entry) = modules[id].exports.get(name) {
        return match entry {
            ExportEntry::Local(m, local) => {
                Resolution::Resolved(ResolvedBinding::Local(*m, local.clone()))
            }
            ExportEntry::Namespace(m) => Resolution::Resolved(ResolvedBinding::Namespace(*m)),
            ExportEntry::Indirect(dep, remote) => resolve_export(modules, *dep, remote),
        };
    }
    if name == "default" {
        return Resolution::NotFound;
    }
    let mut star: Option<ResolvedBinding> = None;
    for &dep in &modules[id].star_exports {
        match resolve_export(modules, dep, name) {
            Resolution::NotFound => {}
            Resolution::Ambiguous => return Resolution::Ambiguous,
            Resolution::Resolved(binding) => {
                if let Some(existing) = &star {
                    if *existing != binding {
                        return Resolution::Ambiguous;
                    }
                } else {
                    star = Some(binding);
                }
            }
        }
    }
    star.map_or(Resolution::NotFound, Resolution::Resolved)
}

fn exported_names(modules: &[ModuleMeta], id: usize) -> Vec<String> {
    let mut names = HashSet::new();
    for key in modules[id].exports.keys() {
        names.insert(key.clone());
    }
    for &dep in &modules[id].star_exports {
        for key in exported_names(modules, dep) {
            if key != "default" {
                names.insert(key);
            }
        }
    }
    let mut list = names.into_iter().collect::<Vec<_>>();
    list.sort();
    list
}

fn resolved_star_exports(modules: &[ModuleMeta], id: usize) -> Vec<(String, usize)> {
    let mut out = Vec::new();
    for name in exported_names(modules, id) {
        if modules[id].exports.contains_key(&name) {
            continue;
        }
        if let Resolution::Resolved(_) = resolve_export(modules, id, &name)
            && let Some(&dep) = modules[id].star_exports.iter().find(|&&dep| {
                matches!(resolve_export(modules, dep, &name), Resolution::Resolved(_))
            })
        {
            out.push((name, dep));
        }
    }
    out
}

fn resolve_type_export(modules: &[ModuleMeta], id: usize, name: &str) -> bool {
    if let Some(entry) = modules[id].type_exports.get(name) {
        return match entry {
            ExportEntry::Local(_, _) | ExportEntry::Namespace(_) => true,
            ExportEntry::Indirect(dep, remote) => {
                matches!(
                    resolve_export(modules, *dep, remote),
                    Resolution::Resolved(_)
                ) || resolve_type_export(modules, *dep, remote)
            }
        };
    }
    if let Some(ExportEntry::Indirect(dep, remote)) = modules[id].exports.get(name)
        && resolve_type_export(modules, *dep, remote)
    {
        return true;
    }
    if name == "default" {
        return false;
    }
    modules[id]
        .star_exports
        .iter()
        .any(|&dep| resolve_type_export(modules, dep, name))
}

fn validate_graph(files: &[File<'_>], modules: &[ModuleMeta]) -> Result<()> {
    for (id, meta) in modules.iter().enumerate() {
        for (dep, imported) in meta
            .imports_to_check
            .iter()
            .chain(meta.indirects_to_check.iter())
        {
            match resolve_export(modules, *dep, imported) {
                Resolution::Resolved(_) => {}
                Resolution::NotFound => {
                    if resolve_type_export(modules, *dep, imported) {
                        continue;
                    }
                    return Err(io_error(
                        &files[id].path,
                        format!(
                            "SyntaxError: module {:?} does not provide an export named {imported:?}",
                            files[*dep].path.file_name().unwrap_or_default()
                        ),
                    ));
                }
                Resolution::Ambiguous => {
                    return Err(io_error(
                        &files[id].path,
                        format!(
                            "SyntaxError: module {:?} has ambiguous star export {imported:?}",
                            files[*dep].path.file_name().unwrap_or_default()
                        ),
                    ));
                }
            }
        }
    }
    Ok(())
}

/// Format a dependency module path for debug metadata matching the style of `entry_path`
/// (relative when `entry_path` is relative, preserving `entry_path`'s directory prefix).
fn display_module_path(entry_path: &Path, entry_canon: &Path, mod_canon: &Path) -> String {
    let Some(entry_canon_dir) = entry_canon.parent() else {
        return mod_canon.to_string_lossy().into_owned();
    };
    let rel = relative_path(entry_canon_dir, mod_canon);
    let joined = match entry_path.parent() {
        Some(base) if !base.as_os_str().is_empty() => normalize_rel(base.join(&rel)),
        _ => normalize_rel(rel),
    };
    joined.to_string_lossy().into_owned()
}

fn relative_path(from_dir: &Path, to: &Path) -> PathBuf {
    use std::path::Component;
    let from_c: Vec<Component<'_>> = from_dir.components().collect();
    let to_c: Vec<Component<'_>> = to.components().collect();
    let mut common = 0;
    while common < from_c.len() && common < to_c.len() && from_c[common] == to_c[common] {
        common += 1;
    }
    let mut out = PathBuf::new();
    for _ in common..from_c.len() {
        out.push("..");
    }
    for comp in &to_c[common..] {
        out.push(comp.as_os_str());
    }
    out
}

fn normalize_rel(path: PathBuf) -> PathBuf {
    use std::path::Component;
    let mut stack: Vec<Component<'_>> = Vec::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                if matches!(stack.last(), Some(Component::Normal(_))) {
                    stack.pop();
                } else if !matches!(stack.last(), Some(Component::RootDir)) {
                    stack.push(comp);
                }
            }
            other => stack.push(other),
        }
    }
    let mut out = PathBuf::new();
    for comp in stack {
        out.push(comp.as_os_str());
    }
    out
}

fn resolve(path: &Path) -> Option<PathBuf> {
    if path.is_file() {
        return Some(path.into());
    }
    for extension in ["js", "mjs", "jsx", "ts", "tsx"] {
        let candidate = path.with_extension(extension);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    for name in [
        "index.js",
        "index.mjs",
        "index.jsx",
        "index.ts",
        "index.tsx",
    ] {
        let candidate = path.join(name);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

fn export_name(name: &ModuleExportName<'_>) -> String {
    match name {
        ModuleExportName::IdentifierName(i) => i.name.to_string(),
        ModuleExportName::IdentifierReference(i) => i.name.to_string(),
        ModuleExportName::StringLiteral(s) => s.value.display().to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn relative_modules_reexports_and_live_bindings() {
        let directory = std::env::temp_dir().join(format!("ibex-modules-{}", std::process::id()));
        std::fs::create_dir(&directory).unwrap();
        struct Cleanup(PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) {
                let _ = std::fs::remove_dir_all(&self.0);
            }
        }
        let _cleanup = Cleanup(directory.clone());
        std::fs::write(directory.join("counter.ts"),"export let count:number=1;export function inc(){count++;}export default function value(){return count;}").unwrap();
        std::fs::write(
            directory.join("reexport.mjs"),
            "export {count as n,inc,value as default};import value,{count,inc} from './counter.ts';",
        )
        .unwrap();
        let main = directory.join("main.mjs");
        std::fs::write(&main,"import value,{n,inc} from './reexport.mjs';import * as counter from './counter.ts';globalThis.benchMain=function(){inc();return n+value()+counter.count;};").unwrap();
        let bytes = compile_file(&main, &CompileOptions::default()).unwrap();
        crate::es2024_tests::check_bytes(&bytes, "6");
        std::fs::write(&main, "import {bad} from './missing.js';").unwrap();
        assert!(
            compile_file(&main, &CompileOptions::default())
                .unwrap_err()
                .message
                .contains("cannot resolve")
        );
        std::fs::write(&main, "import 'ambient-package';").unwrap();
        assert!(
            compile_file(&main, &CompileOptions::default())
                .unwrap_err()
                .message
                .contains("host module resolver")
        );
    }

    #[test]
    fn ts_type_only_imports_elide_and_cross_module_derived_ctor_forwards_args() {
        let directory =
            std::env::temp_dir().join(format!("ibex-modules-ts-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir(&directory).unwrap();
        struct Cleanup(PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) {
                let _ = std::fs::remove_dir_all(&self.0);
            }
        }
        let _cleanup = Cleanup(directory.clone());

        // B2: `types.ts` exports interfaces + type aliases + values; `reexport.ts` re-exports
        // them without `type` keyword; `main.ts` imports them without `type` keyword.
        // M2: `sub.ts` defines `export class Sub extends Base {}` with ZERO `new` calls in `sub.ts`,
        // while `main.ts` constructs `new Sub(10, 20, 30)`.
        std::fs::write(
            directory.join("types.ts"),
            "export interface User { id: number; }\nexport type Tag = string;\nexport const VER = 7;\nexport class Base { sum: number; constructor(a: number, b: number, c: number) { this.sum = a + b + c; } }\n",
        )
        .unwrap();
        std::fs::write(
            directory.join("reexport.ts"),
            "export { User, VER } from './types';\nexport type { Tag } from './types';\n",
        )
        .unwrap();
        std::fs::write(
            directory.join("sub.ts"),
            "import { Base } from './types';\nexport class Sub extends Base {}\n",
        )
        .unwrap();
        let main = directory.join("main.ts");
        std::fs::write(
            &main,
            "import { User, Tag, VER } from './reexport';\nimport { Sub } from './sub';\nconst u: User = { id: 3 };\nconst t: Tag = 'ok';\nconst s = new Sub(10, 20, 30);\nglobalThis.benchMain = function () { return u.id + VER + s.sum + (t === 'ok' ? 1 : 0); };\n",
        )
        .unwrap();

        let bytes = compile_file(&main, &CompileOptions::default()).unwrap();
        crate::es2024_tests::check_bytes(&bytes, "71");

        // Relative entry path must produce relative dependency debug paths (no build-machine abs leak).
        let view = verify_module_header(&bytes).unwrap();
        assert!(view.debug_func_source_file(0).is_some());
        let rel_display = display_module_path(
            Path::new("src/main.ts"),
            Path::new("/repo/src/main.ts"),
            Path::new("/repo/src/sub.ts"),
        );
        assert_eq!(rel_display, "src/sub.ts");
        let sibling_display = display_module_path(
            Path::new("src/main.ts"),
            Path::new("/repo/src/main.ts"),
            Path::new("/repo/lib/util.ts"),
        );
        assert_eq!(sibling_display, "lib/util.ts");

        // Genuinely missing export must STILL be rejected!
        std::fs::write(
            &main,
            "import { DoesNotExist } from './reexport';\nconsole.log(DoesNotExist);\n",
        )
        .unwrap();
        assert!(
            compile_file(&main, &CompileOptions::default())
                .unwrap_err()
                .message
                .contains("does not provide an export named \"DoesNotExist\"")
        );
    }

    #[test]
    fn resolve_extensionless_jsx_and_tsx_index_modules() {
        let directory =
            std::env::temp_dir().join(format!("ibex-modules-jsx-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(directory.join("dir_jsx")).unwrap();
        std::fs::create_dir_all(directory.join("dir_tsx")).unwrap();
        struct Cleanup(PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) {
                let _ = std::fs::remove_dir_all(&self.0);
            }
        }
        let _cleanup = Cleanup(directory.clone());

        std::fs::write(
            directory.join("widget.jsx"),
            "export function Widget(React) { return <span id=\"w\">hi</span>; }\n",
        )
        .unwrap();
        std::fs::write(
            directory.join("dir_jsx/index.jsx"),
            "export function JsxBox(React) { return <div />; }\n",
        )
        .unwrap();
        std::fs::write(
            directory.join("dir_tsx/index.tsx"),
            "export function TsxBox(React: any, n: number) { return <p>{n}</p>; }\n",
        )
        .unwrap();
        let main = directory.join("main.tsx");
        std::fs::write(
            &main,
            "import { Widget } from './widget';\nimport { JsxBox } from './dir_jsx';\nimport { TsxBox } from './dir_tsx';\nconst React = { createElement(tag: any, props: any, ...children: any[]) { return tag + ':' + (props?.id ?? '') + ':' + children.join(''); } };\nglobalThis.benchMain = function () { return [Widget(React), JsxBox(React), TsxBox(React, 42)].join('|'); };\n",
        )
        .unwrap();

        let bytes = compile_file(&main, &CompileOptions::default()).unwrap();
        crate::es2024_tests::check_bytes(&bytes, "span:w:hi|div::|p::42");
    }
}
