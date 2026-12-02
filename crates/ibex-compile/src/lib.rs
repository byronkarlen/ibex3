//! Ahead-of-time JS/TS compilation with Oxc symbol resolution, flat closures and labeled IR.
//!
//! @ref LLP 0001#35-typescript-frontend-and-aot-compiler-ibex-compile — Oxc frontend and AOT compiler

mod aggregate;
mod expr;
mod facts;
mod generator;
mod ir;
mod loops;
mod lower;
mod opt;
mod pattern;
mod pool;
mod scope;
mod stmt;

use std::{fmt, path::Path};

use ibex_bc::{ModuleBuilder, verify_function, verify_module_header};
use oxc_allocator::Allocator;
use oxc_parser::Parser;
use oxc_semantic::SemanticBuilder;
use oxc_span::SourceType;
use oxc_transformer::{JsxRuntime, TransformOptions, Transformer};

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
/// Structured synchronous generators support direct yields and `.next`/`.return`/`.throw`;
/// delegated yields and suspension through try/finally require further lowering.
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
    let source = generator::lower(source, source_type)?;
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
    let mut program = parsed.program;
    if source_type.is_typescript() || source_type.is_jsx() {
        let semantic = SemanticBuilder::new().with_enum_eval(true).build(&program);
        if !semantic.diagnostics.is_empty() {
            return Err(CompileError::new(format!("{:?}", semantic.diagnostics)));
        }
        let mut options = TransformOptions::default();
        options.jsx.runtime = JsxRuntime::Classic;
        let transformed = Transformer::new(&allocator, Path::new(&opts.filename), &options)
            .build_with_scoping(semantic.semantic.into_scoping(), &mut program);
        if !transformed.diagnostics.is_empty() {
            return Err(CompileError::new(format!(
                "TypeScript transform: {:?}",
                transformed.diagnostics
            )));
        }
    }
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
    for (id, unit) in analysis.functions.iter().enumerate() {
        let function =
            lower::Lower::new(&mut module, &mut pools, &analysis, id as u16)?.compile(*unit)?;
        let actual_id = module.add_function(function);
        debug_assert_eq!(actual_id as usize, id);
    }
    module.set_entry(0);
    let bytes = module.finish();
    let view = verify_module_header(&bytes).map_err(|e| CompileError::new(e.to_string()))?;
    for id in 0..view.header.num_functions {
        verify_function(&view, id).map_err(|e| CompileError::new(e.to_string()))?;
    }
    Ok(bytes)
}

#[cfg(test)]
mod optimization_tests;
#[cfg(test)]
mod oracle;
#[cfg(test)]
mod tests;
