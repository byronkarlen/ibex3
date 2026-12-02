//! Ahead-of-time JS/TS compilation with Oxc symbol resolution, flat closures and labeled IR.
//!
//! @ref LLP 0001#35-typescript-frontend-and-aot-compiler-ibex-compile — Oxc frontend and AOT compiler

mod aggregate;
mod arguments_lower;
mod async_fn;
mod class_lower;
mod debug_info;
mod expr;
mod facts;
mod generator;
mod generator_expr;
mod generator_flow;
mod ir;
mod iter_lower;
mod loops;
mod lower;
mod modules;
mod object_rest;
mod opt;
mod pattern;
mod pool;
mod power;
mod scope;
mod spread;
mod stmt;
mod syntax;

use std::fmt;

use ibex_bc::{ModuleBuilder, verify_function, verify_module_header};
use oxc_allocator::Allocator;
use oxc_parser::Parser;
use oxc_semantic::SemanticBuilder;
use oxc_span::SourceType;

pub use modules::compile_file;

#[derive(Clone, Debug)]
pub struct CompileOptions {
    pub is_typescript: bool,
    pub filename: String,
}

impl Default for CompileOptions {
    fn default() -> Self {
        Self {
            is_typescript: false,
            filename: "input.js".into(),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompileError {
    pub message: String,
}

impl CompileError {
    pub(crate) fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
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
    compile(source, opts).map_err(|error| CompileError::new(format!("{}: {error}", opts.filename)))
}

fn compile(source: &str, opts: &CompileOptions) -> Result<Vec<u8>> {
    let mut source_type = SourceType::from_path(&opts.filename)
        .unwrap_or_else(|_| SourceType::default().with_module(false));
    if opts.is_typescript {
        source_type = source_type.with_typescript(true);
    }
    let source = lower_syntax(source, source_type, &opts.filename)?;
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, &source, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return Err(CompileError::new(
            parsed
                .diagnostics
                .iter()
                .map(|d| {
                    d.clone()
                        .render_with_source_code(source.as_str())
                        .to_string()
                })
                .collect::<Vec<_>>()
                .join("\n"),
        ));
    }
    let program = parsed.program;
    let semantic = SemanticBuilder::new()
        .with_build_nodes(true)
        .with_check_syntax_error(true)
        .build(&program);
    if !semantic.diagnostics.is_empty() {
        return Err(CompileError::new(
            semantic
                .diagnostics
                .iter()
                .map(|d| {
                    d.clone()
                        .render_with_source_code(source.as_str())
                        .to_string()
                })
                .collect::<Vec<_>>()
                .join("\n"),
        ));
    }
    let line_index = debug_info::LineIndex::new(&source);
    let analysis = scope::Analysis::new(&program, semantic.semantic)?;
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
    module.set_source_file(&opts.filename);
    for (id, unit) in analysis.functions.iter().enumerate() {
        let (function, lines) =
            lower::Lower::new(&mut module, &mut pools, &analysis, id as u16)?
                .compile(*unit, &line_index)?;
        let actual_id = module.add_function(function);
        debug_assert_eq!(actual_id as usize, id);
        if !lines.is_empty() {
            module.set_func_line_table(actual_id, lines);
        }
    }
    module.set_entry(0);
    let bytes = module.finish();
    let view = verify_module_header(&bytes).map_err(|e| CompileError::new(e.to_string()))?;
    for id in 0..view.header.num_functions {
        verify_function(&view, id).map_err(|e| CompileError::new(e.to_string()))?;
    }
    Ok(bytes)
}

fn lower_syntax(source: &str, ty: SourceType, filename: &str) -> Result<String> {
    let source = syntax::normalize(source, ty, filename)?;
    let source = class_lower::lower(&source, ty)?;
    let source = syntax::methods(&source, ty)?;
    let source = iter_lower::lower(&source, ty)?;
    let source = async_fn::lower(&source, ty)?;
    let source = generator::lower(&source, ty)?;
    arguments_lower::lower(&source, ty)
}

#[cfg(test)]
mod es2024_tests;
#[cfg(test)]
mod hardening_tests;
#[cfg(test)]
mod optimization_tests;
#[cfg(test)]
mod oracle;
#[cfg(test)]
mod tests;
