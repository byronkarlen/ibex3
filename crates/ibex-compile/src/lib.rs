//! Ahead-of-time JS/TS compilation with Oxc symbol resolution, flat closures and labeled IR.
//!
//! @ref LLP 0001#35-typescript-frontend-and-aot-compiler-ibex-compile — Oxc frontend and AOT compiler

pub mod admit;
mod aggregate;
mod arguments;
mod array_hof_inline;
mod async_gen;
pub mod boundary_check;
mod boundary_types;
pub mod cap_manifest;
mod cjs;
mod class;
mod class_scope;
mod debug_info;
pub mod dts;
mod expr;
mod facts;
mod inline;
mod ir;
mod jsx_auto;
pub mod limits;
mod loops;
mod lower;
mod modules;
mod modules_bundle;
mod object_rest;
mod opt;
pub mod package_policy_core;
mod pattern;
mod peephole;
mod pool;
mod power;
pub mod regexp_validate;
mod resolver;
mod resolver_graph;
mod resumable;
mod resumable_scope;
mod scope;
mod sourcemap;
mod spill;
mod spread;
mod stmt;
mod ts;

use std::{fmt, path::Path};

use ibex_bc::{ModuleBuilder, VerifyCache, verify_function_cached, verify_module_header};
use oxc_allocator::Allocator;
use oxc_ast::ast::Program;
use oxc_parser::Parser;
use oxc_semantic::{Semantic, SemanticBuilder};
use oxc_span::SourceType;

pub use admit::{
    AdmitDisposition, AdmitFinding, AdmitPolicy, AdmitReport, GrantedCapabilities, ModuleOrigin,
    admit_source, is_node_builtin_specifier,
};
pub use boundary_check::{
    BoundaryCastScope, BoundaryField, BoundaryReport, BoundaryType, ExportedFunctionSignature,
    UncheckedBoundaryDiagnostic,
};
pub use cap_manifest::PackagePolicy;
pub use dts::{
    ExtractedModuleDts, extract_module_dts, extract_module_dts_with_ts,
    parse_dts_ibc_sha256_header,
};
pub use limits::CompileLimits;
pub use modules::{compile_file, compile_file_with_boundary_report};
pub use resolver::{
    ImportKind, ModuleFormat, ModuleResolver, ResolveError, ResolveRequest, ResolvedModule,
    compile_with_resolver,
};

/// JSX lowering mode (`LLP 0006.003`).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub enum JsxRuntime {
    #[default]
    Classic,
    Automatic {
        import_source: String,
    },
}

#[derive(Clone, Debug)]
pub struct CompileOptions {
    pub is_typescript: bool,
    pub is_script: bool,
    pub filename: String,
    /// When `true`, the module entry function returns its exports namespace object directly
    /// (with live-binding getters and zero `globalThis` pollution) (`LLP 0006.001`).
    pub return_module_namespace: bool,
    /// JSX transform mode (`Classic` default, or `Automatic { import_source }`) (`LLP 0006.003`).
    pub jsx_runtime: JsxRuntime,
    /// Optional single-parse static admission policy run directly on Oxc's AST (`LLP 0006.003`).
    pub admit_policy: Option<AdmitPolicy>,
    /// Optional package import-edge & capability policy (`LLP 0006.005`).
    pub package_policy: Option<PackagePolicy>,
    /// Optional explicit `.ibc` required native runtime profile bitmask (`LLP 0006.004`).
    pub required_profiles: u32,
    /// Optional ECMA-426 / Source Map v3 JSON string for remapping pre-bundled JS/TS stack traces.
    pub source_map: Option<String>,
    /// Optional cooperative cancellation flag polled between compilation stages.
    pub cancel: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,
    /// Hostile-source compilation bounds (`max_source_bytes`, `max_ast_depth`, `max_functions`).
    ///
    /// @ref LLP 0014.000#26-structured-compilediagnostic--hostile-input-compilelimits — CompileLimits on CompileOptions
    pub limits: CompileLimits,
    /// Optional line-number offset subtracted from 1-based lines of the **entry module only**
    /// (used when a host wraps an agent snippet with a synthetic line-0 header so user line 1
    /// has zero column shift and exact diagnostics/stack frames). Never applied to imported modules.
    ///
    /// @ref LLP 0016.000#22-entry-only-compileoptionsline_offset-cratesibex-compilesrclibrsdebug_inforslimitsrsresolverrs — CompileOptions::line_offset
    pub line_offset: i32,
    /// Optional original unwrapped user source text for the entry module only, used when
    /// extracting `CompileDiagnostic::source_line` so synthetic wrappers never leak into diagnostics.
    pub raw_source_for_diagnostics: Option<String>,
    /// Opt-in compile-time TS boundary truth checks (`LLP 0018.004`; default `false`, 0 bytes in release `.ibc`).
    pub check_boundaries: bool,
    /// Controls which `as T` / `<T>expr` assertions are checked when `check_boundaries == true`.
    pub boundary_cast_scope: BoundaryCastScope,
    /// Called at every poll of `cancel`, before the flag is read, so a test can set the flag
    /// at a chosen point once compilation is under way.
    #[cfg(test)]
    pub(crate) poll_hook: Option<PollHook>,
}

/// Where compilation polls `CompileOptions::cancel`: on entry, before loading each module,
/// and before lowering and before verifying each function.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CancelPoint {
    Entry,
    Load,
    Lower,
    Verify,
}

#[cfg(test)]
#[derive(Clone)]
pub(crate) struct PollHook(pub(crate) std::sync::Arc<dyn Fn(CancelPoint) + Send + Sync>);

#[cfg(test)]
impl fmt::Debug for PollHook {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("PollHook")
    }
}

impl CompileOptions {
    pub(crate) fn check_cancelled(&self, at: CancelPoint) -> Result<()> {
        #[cfg(test)]
        if let Some(hook) = &self.poll_hook {
            (hook.0)(at);
        }
        #[cfg(not(test))]
        let _ = at;
        if self
            .cancel
            .as_ref()
            .is_some_and(|flag| flag.load(std::sync::atomic::Ordering::Acquire))
        {
            return Err(CompileError::new("compilation cancelled"));
        }
        Ok(())
    }
}

impl Default for CompileOptions {
    fn default() -> Self {
        Self {
            is_typescript: false,
            is_script: false,
            filename: "input.js".into(),
            return_module_namespace: false,
            jsx_runtime: JsxRuntime::Classic,
            admit_policy: None,
            package_policy: None,
            required_profiles: 0,
            source_map: None,
            cancel: None,
            limits: CompileLimits::default(),
            line_offset: 0,
            raw_source_for_diagnostics: None,
            check_boundaries: false,
            boundary_cast_scope: BoundaryCastScope::TrustBoundaries,
            #[cfg(test)]
            poll_hook: None,
        }
    }
}

/// Machine-readable compiler diagnostic with 1-based `(line, col)`, error code, and source line.
///
/// @ref LLP 0014.000#26-structured-compilediagnostic--hostile-input-compilelimits — CompileDiagnostic
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompileDiagnostic {
    pub file: String,
    pub line: u32,
    pub col: u32,
    pub end_line: Option<u32>,
    pub end_col: Option<u32>,
    pub code: String,
    pub message: String,
    pub source_line: Option<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompileError {
    pub message: String,
    pub diagnostics: Vec<CompileDiagnostic>,
}

impl CompileError {
    pub fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            diagnostics: Vec::new(),
        }
    }

    pub fn with_diagnostics(
        message: impl Into<String>,
        diagnostics: Vec<CompileDiagnostic>,
    ) -> Self {
        Self {
            message: message.into(),
            diagnostics,
        }
    }
}

impl fmt::Display for CompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for CompileError {}

pub(crate) type Result<T> = std::result::Result<T, CompileError>;

/// Returns a complete artifact only after both verifier stages accept every function.
///
/// Rest parameters currently require nonescaping direct calls of one known arity.
/// Generators and async functions share closure-backed suspension and exception
/// states. Delegated yields, async generators and top-level await are not lowered.
pub fn compile_source(
    source: &str,
    opts: &CompileOptions,
) -> std::result::Result<Vec<u8>, CompileError> {
    if opts.return_module_namespace {
        return resolver::compile_single_module_with_exports(source, opts);
    }
    compile(source, opts).map_err(|mut error| {
        error.message = format!("{}: {}", opts.filename, error.message);
        error
    })
}

/// Compile a single-file ES/TS module whose entry function directly returns its exports
/// namespace object (with live-binding getters and zero `globalThis` pollution) (`LLP 0006.001`).
pub fn compile_module_with_exports(
    source: &str,
    opts: &CompileOptions,
) -> std::result::Result<Vec<u8>, CompileError> {
    resolver::compile_single_module_with_exports(source, opts)
}

/// Compile a file (and its relative module graph) whose entry function directly returns its
/// exports namespace object (`LLP 0006.001`).
pub fn compile_file_with_exports(
    path: &Path,
    opts: &CompileOptions,
) -> std::result::Result<Vec<u8>, CompileError> {
    let mut cloned = opts.clone();
    cloned.return_module_namespace = true;
    compile_file(path, &cloned)
}

/// Compile source with `--check-boundaries` enabled and return both `.ibc` bytes and the
/// structured [`BoundaryReport`] (instrumented counts, exported signatures, and unchecked types).
///
/// @ref LLP 0018.004#22-focused-opt-in---check-boundaries-cratesibex-compilesrcboundary_checkrs — compile_source_with_boundary_report
pub fn compile_source_with_boundary_report(
    source: &str,
    opts: &CompileOptions,
) -> std::result::Result<(Vec<u8>, BoundaryReport), CompileError> {
    let mut cloned = opts.clone();
    cloned.check_boundaries = true;
    if cloned.return_module_namespace {
        return resolver::compile_single_module_with_exports_and_report(source, &cloned);
    }
    compile_with_report(source, &cloned)
}

fn compile(source: &str, opts: &CompileOptions) -> Result<Vec<u8>> {
    compile_with_report(source, opts).map(|(bytes, _)| bytes)
}

fn strip_shebang(source: &str) -> std::borrow::Cow<'_, str> {
    if !source.starts_with("#!") {
        return std::borrow::Cow::Borrowed(source);
    }
    let rest = match source.find('\n') {
        Some(nl) => &source[nl..],
        None => "",
    };
    let mut out = String::with_capacity(rest.len());
    out.push_str(rest);
    std::borrow::Cow::Owned(out)
}

fn compile_with_report(source: &str, opts: &CompileOptions) -> Result<(Vec<u8>, BoundaryReport)> {
    // @ref LLP 0022#22-in-process-ibex-run-fixed-stub-lookup-and-shared-aot-linker — uniform shebang stripping
    let stripped = strip_shebang(source);
    let source = stripped.as_ref();
    opts.check_cancelled(CancelPoint::Entry)?;
    limits::check_source_limits_with_offset(
        source,
        &opts.filename,
        &opts.limits,
        opts.line_offset,
        opts.raw_source_for_diagnostics.as_deref(),
    )?;
    if matches!(opts.jsx_runtime, JsxRuntime::Automatic { .. }) {
        return Err(CompileError::new(
            "automatic JSX runtime requires compile_with_resolver to resolve '<import_source>/jsx-runtime'",
        ));
    }
    let mut source_type = if opts.is_script {
        SourceType::script()
    } else {
        SourceType::from_path(&opts.filename)
            .unwrap_or_else(|_| SourceType::default().with_module(false))
    };
    if opts.is_typescript {
        source_type = source_type.with_typescript(true);
    }
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        let diags = limits::oxc_diagnostics_to_structured_with_offset(
            source,
            &opts.filename,
            "E_SYNTAX",
            &parsed.diagnostics,
            opts.line_offset,
            opts.raw_source_for_diagnostics.as_deref(),
        );
        let msg = parsed
            .diagnostics
            .iter()
            .map(|d| d.clone().render_with_source_code(source).to_string())
            .collect::<Vec<_>>()
            .join("\n");
        return Err(CompileError::with_diagnostics(msg, diags));
    }
    let program = parsed.program;
    let semantic = SemanticBuilder::new()
        .with_build_nodes(true)
        .with_check_syntax_error(true)
        .build(&program);
    if !semantic.diagnostics.is_empty() {
        let diags = limits::oxc_diagnostics_to_structured_with_offset(
            source,
            &opts.filename,
            "E_SEMANTIC",
            &semantic.diagnostics,
            opts.line_offset,
            opts.raw_source_for_diagnostics.as_deref(),
        );
        let msg = semantic
            .diagnostics
            .iter()
            .map(|d| d.clone().render_with_source_code(source).to_string())
            .collect::<Vec<_>>()
            .join("\n");
        return Err(CompileError::with_diagnostics(msg, diags));
    }
    limits::check_semantic_ast_depth_with_offset(
        source,
        &opts.filename,
        &semantic.semantic,
        &opts.limits,
        opts.line_offset,
        opts.raw_source_for_diagnostics.as_deref(),
    )?;
    if let Some(policy) = &opts.admit_policy {
        let line_index = debug_info::LineIndex::with_line_offset(source, opts.line_offset);
        let report = admit::check_program(
            &program,
            &semantic.semantic,
            &line_index,
            &opts.filename,
            policy,
        );
        if report.is_rejected() {
            return Err(report.into_compile_error());
        }
    }
    let source_map = opts
        .source_map
        .as_deref()
        .and_then(sourcemap::SourceMapV3::parse)
        .or_else(|| {
            // Do not allow untrusted wrapped host snippets (`line_offset != 0`) to forge
            // stack-frame file/line numbers via inline `//# sourceMappingURL=data:...`!
            if opts.line_offset == 0 {
                sourcemap::SourceMapV3::from_source_inline(source)
            } else {
                None
            }
        });
    compile_parsed_with_report(
        source,
        &program,
        semantic.semantic,
        &opts.filename,
        modules_bundle::filename_to_url(&opts.filename),
        source_map,
        opts,
    )
}

pub(crate) fn compile_parsed_with_url_and_report<'a>(
    source: &str,
    program: &'a Program<'a>,
    semantic: Semantic<'a>,
    filename: &str,
    module_url: String,
    source_map: Option<sourcemap::SourceMapV3>,
    opts: &CompileOptions,
) -> Result<(Vec<u8>, BoundaryReport)> {
    let opts = CompileOptions {
        required_profiles: 0,
        ..opts.clone()
    };
    compile_parsed_with_report(
        source, program, semantic, filename, module_url, source_map, &opts,
    )
}

fn compile_parsed_with_report<'a>(
    source: &str,
    program: &'a Program<'a>,
    semantic: Semantic<'a>,
    filename: &str,
    module_url: String,
    source_map: Option<sourcemap::SourceMapV3>,
    opts: &CompileOptions,
) -> Result<(Vec<u8>, BoundaryReport)> {
    opts.check_cancelled(CancelPoint::Entry)?;
    let line_index =
        debug_info::LineIndex::with_source_map_and_offset(source, source_map, opts.line_offset);
    let boundary_ctx = opts.check_boundaries.then(|| {
        boundary_check::BoundaryCtx::from_program(
            program,
            filename,
            &line_index,
            opts.boundary_cast_scope,
        )
    });
    let analysis = scope::Analysis::new_single(program, semantic, module_url)?;
    limits::check_function_count(filename, analysis.functions.len(), &opts.limits)?;
    let mut module = ModuleBuilder::new();
    let mut pools = pool::Pools::default();
    // Atom operands have only 16 bits. Reserve all names before arbitrary string literals.
    for name in analysis.atom_names() {
        if module.intern_string(&name) > u16::MAX as u32 {
            return Err(CompileError::new(
                "more than 65536 identifier/property atoms",
            ));
        }
    }
    module.set_source_file(filename);
    for (id, unit) in analysis.functions.iter().enumerate() {
        opts.check_cancelled(CancelPoint::Lower)?;
        let mut lower = lower::Lower::new(&mut module, &mut pools, &analysis, id as u16)?;
        lower.boundary = boundary_ctx.as_ref();
        let (function, lines) = lower.compile(*unit, &line_index)?;
        let actual_id = module.add_function(function);
        debug_assert_eq!(actual_id as usize, id);
        if let Some(orig_file) = line_index.mapped_unit_file(*unit, &analysis) {
            let sid = module.intern_string(orig_file);
            module.set_func_source_file_id(actual_id, sid);
        }
        if !lines.is_empty() {
            module.set_func_line_table(actual_id, lines);
        }
    }
    if opts.required_profiles != 0 {
        module.require_profile(opts.required_profiles);
    }
    module.set_entry(0);
    module.optimize_layout();
    let bytes = module.finish();
    let view = verify_module_header(&bytes).map_err(|e| CompileError::new(e.to_string()))?;
    let mut verify_cache = VerifyCache::new(view.header.num_functions as usize);
    for id in 0..view.header.num_functions {
        opts.check_cancelled(CancelPoint::Verify)?;
        verify_function_cached(&view, id, &mut verify_cache)
            .map_err(|e| CompileError::new(e.to_string()))?;
    }
    let report = boundary_ctx
        .map(boundary_check::BoundaryCtx::into_report)
        .unwrap_or_default();
    Ok((bytes, report))
}

#[cfg(test)]
mod es2024_tests;
#[cfg(test)]
mod hardening_tests;
#[cfg(test)]
mod modules_tests;
#[cfg(test)]
mod optimization_tests;
#[cfg(test)]
mod oracle;
#[cfg(test)]
mod tests;
