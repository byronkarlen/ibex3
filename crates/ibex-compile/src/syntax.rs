//! Source edits used only by the AOT syntax passes, before bytecode scope analysis.

use std::path::Path;

use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_codegen::Codegen;
use oxc_parser::Parser;
use oxc_semantic::SemanticBuilder;
use oxc_span::{SourceType, Span};
use oxc_transformer::{JsxRuntime, TransformOptions, Transformer};

use crate::{CompileError, Result};

pub(crate) fn text(source: &str, span: Span) -> &str {
    &source[span.start as usize..span.end as usize]
}

pub(crate) fn edit(source: &str, span: Span, edits: &[(Span, String)]) -> String {
    let mut edits = edits
        .iter()
        .filter(|(s, _)| s.start >= span.start && s.end <= span.end)
        .collect::<Vec<_>>();
    edits.sort_by_key(|(s, _)| (s.start, std::cmp::Reverse(s.end)));
    let mut result = String::new();
    let mut cursor = span.start;
    for (s, replacement) in edits {
        if s.start < cursor {
            continue;
        }
        result.push_str(text(source, Span::new(cursor, s.start)));
        result.push_str(replacement);
        cursor = s.end;
    }
    result.push_str(text(source, Span::new(cursor, span.end)));
    result
}

pub(crate) fn replace(source: &str, edits: &[(Span, String)]) -> String {
    edit(source, Span::new(0, source.len() as u32), edits)
}

pub(crate) fn prefix(source: &str, feature: &str) -> String {
    let mut name = format!("__ibex_{feature}_");
    while source.contains(&name) {
        name.push('_');
    }
    name
}

pub(crate) fn quote(value: &str) -> String {
    let mut result = String::from("\"");
    for c in value.chars() {
        match c {
            '"' => result.push_str("\\\""),
            '\\' => result.push_str("\\\\"),
            '\n' => result.push_str("\\n"),
            '\r' => result.push_str("\\r"),
            '\0' => result.push_str("\\x00"),
            c if c.is_control() => result.push_str(&format!("\\u{:04x}", c as u32)),
            c => result.push(c),
        }
    }
    result.push('"');
    result
}

// Let Oxc erase TS before source lowering, so generated functions never contain
// interfaces/enums or class parameter properties. Its optional-chain transform
// preserves a single short-circuit boundary and the receiver of optional calls.
pub(crate) fn normalize(source: &str, ty: SourceType, filename: &str) -> Result<String> {
    if !ty.is_typescript() && !ty.is_jsx() && !source.contains("?.") {
        return Ok(source.into());
    }
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, ty).parse();
    if !parsed.diagnostics.is_empty() {
        return Err(CompileError::new(format!("{:?}", parsed.diagnostics)));
    }
    let mut program = parsed.program;
    let built = SemanticBuilder::new().with_enum_eval(true).build(&program);
    if !built.diagnostics.is_empty() {
        return Err(CompileError::new(format!("{:?}", built.diagnostics)));
    }
    let mut options = TransformOptions::default();
    options.jsx.runtime = JsxRuntime::Classic;
    options.env.es2020.optional_chaining = true;
    let transformed = Transformer::new(&allocator, Path::new(filename), &options)
        .build_with_scoping(built.semantic.into_scoping(), &mut program);
    if !transformed.diagnostics.is_empty() {
        return Err(CompileError::new(format!("{:?}", transformed.diagnostics)));
    }
    Ok(Codegen::new().build(&program).code)
}

pub(crate) fn methods(source: &str, ty: SourceType) -> Result<String> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, ty).parse();
    if !parsed.diagnostics.is_empty() {
        return Err(CompileError::new(format!("{:?}", parsed.diagnostics)));
    }
    let built = SemanticBuilder::new()
        .with_build_nodes(true)
        .build(&parsed.program);
    let mut edits = Vec::new();
    for node in built
        .semantic
        .nodes()
        .iter()
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
    {
        let AstKind::ObjectMethodProperty(method) = node.kind() else {
            continue;
        };
        let f = &method.value;
        let uses_arguments = built.semantic.nodes().iter().any(|n| {
            matches!(n.kind(), AstKind::IdentifierReference(id)
                if id.name == "arguments"
                    && id.span.start >= f.span.start
                    && id.span.end <= f.span.end
                    && id.reference_id.get().and_then(|r| built.semantic.scoping().get_reference(r).symbol_id()).is_none())
        });
        if !f.r#async && !f.generator && !uses_arguments {
            continue;
        }
        let key = if let Some(key) = crate::aggregate::static_key(&method.key) {
            quote(&key)
        } else {
            use oxc_span::GetSpan;
            format!("[{}]", edit(source, method.key.span(), &edits))
        };
        let params = edit(source, f.params.span, &edits);
        let body = edit(source, f.body.as_ref().unwrap().span, &edits);
        let asynchronous = if f.r#async { "async " } else { "" };
        let star = if f.generator { "*" } else { "" };
        edits.push((
            method.span,
            format!("{key}:{asynchronous}function{star}{params}{body}"),
        ));
    }
    Ok(replace(source, &edits))
}
