//! Async functions share the generator state machine and a standard Promise driver.
//!
//! @ref LLP 0003#3-compiler-lowering-for-full-es2024--typescript-ibex-compile — Promise resolve/reject resumes the same machine

use oxc_allocator::Allocator;
use oxc_ast::{AstKind, ast::*};
use oxc_parser::Parser;
use oxc_semantic::SemanticBuilder;
use oxc_span::{GetSpan, SourceType};

use crate::{CompileError, Result, syntax};

pub(crate) fn lower(source: &str, ty: SourceType) -> Result<String> {
    let p = syntax::prefix(source, "async");
    let mut source = source.to_string();
    let mut used = false;
    for _ in 0..64 {
        let allocator = Allocator::default();
        let parsed = Parser::new(&allocator, &source, ty).parse();
        if !parsed.diagnostics.is_empty() {
            return Err(CompileError::new(format!("{:?}", parsed.diagnostics)));
        }
        let built = SemanticBuilder::new()
            .with_build_nodes(true)
            .build(&parsed.program);
        let nodes = built.semantic.nodes();
        let functions = nodes
            .iter()
            .filter_map(|n| match n.kind() {
                AstKind::Function(f) if f.r#async && f.body.is_some() => {
                    Some((f.span, Some(f), None))
                }
                AstKind::ArrowFunctionExpression(f) if f.r#async => Some((f.span, None, Some(f))),
                _ => None,
            })
            .collect::<Vec<_>>();
        if functions.is_empty() {
            if used {
                source.push_str(&driver(&p));
            }
            return Ok(source);
        }
        used = true;
        let mut replacements = Vec::new();
        for &(span, function, arrow) in &functions {
            if functions
                .iter()
                .any(|(s, _, _)| s.start > span.start && s.end < span.end)
            {
                continue;
            }
            if function.is_some_and(|f| f.generator) {
                return Err(CompileError::new(
                    "async generators require the async iterator protocol",
                ));
            }
            let mut edits = Vec::new();
            let mut uses_arguments = false;
            let arg_name = format!("{p}args_{}", span.start);
            let scoping = built.semantic.scoping();
            let outer_non_arrow = if let Some(f) = function {
                f.scope_id.get()
            } else {
                let arrow_scope = arrow.unwrap().scope_id.get().unwrap();
                scoping
                    .scope_ancestors(arrow_scope)
                    .find(|&s| scoping.scope_flags(s).is_function() && !scoping.scope_flags(s).is_arrow())
            };
            for node in nodes.iter().collect::<Vec<_>>().into_iter().rev() {
                match node.kind() {
                    AstKind::AwaitExpression(a)
                        if a.span.start >= span.start && a.span.end <= span.end =>
                    {
                        let argument = syntax::edit(&source, a.argument.span(), &edits);
                        edits.push((a.span, format!("(yield ({argument}))")));
                    }
                    AstKind::IdentifierReference(id)
                        if id.name == "arguments"
                            && id.span.start >= span.start
                            && id.span.end <= span.end
                            && id
                                .reference_id
                                .get()
                                .and_then(|r| scoping.get_reference(r).symbol_id())
                                .is_none()
                            && scoping.scope_ancestors(node.scope_id()).find(|&s| {
                                scoping.scope_flags(s).is_function()
                                    && !scoping.scope_flags(s).is_arrow()
                            }) == outer_non_arrow =>
                    {
                        uses_arguments = true;
                        let replacement = if matches!(
                            nodes.parent_kind(node.id()),
                            AstKind::ObjectProperty(prop) if prop.shorthand
                        ) {
                            format!("arguments:{arg_name}")
                        } else {
                            arg_name.clone()
                        };
                        edits.push((id.span, replacement));
                    }
                    _ => {}
                }
            }
            let (mut params, mut body) = if let Some(f) = function {
                (
                    syntax::text(&source, f.params.span).to_string(),
                    syntax::edit(&source, f.body.as_ref().unwrap().span, &edits),
                )
            } else {
                let f = arrow.unwrap();
                let params = syntax::text(&source, f.params.span);
                let params = if params.starts_with('(') {
                    params.into()
                } else {
                    format!("({params})")
                };
                let body = match &f.body {
                    ArrowFunctionBody::FunctionBody(b) => syntax::edit(&source, b.span, &edits),
                    expression => format!(
                        "{{return {};}}",
                        syntax::edit(&source, expression.span(), &edits)
                    ),
                };
                (params, body)
            };
            let formal = function
                .map(|f| f.params.as_ref())
                .unwrap_or_else(|| &arrow.unwrap().params);
            if formal.items.iter().any(|p| {
                p.initializer.is_some()
                    || !matches!(p.pattern, BindingPattern::BindingIdentifier(_))
            }) {
                let mut incoming = Vec::new();
                let mut bindings = String::new();
                for (i, param) in formal.items.iter().enumerate() {
                    let name = format!("{p}arg_{}_{i}", span.start);
                    let value = if let Some(default) = &param.initializer {
                        format!(
                            "{name}===void 0?({}):{name}",
                            syntax::edit(&source, default.span(), &edits)
                        )
                    } else {
                        name.clone()
                    };
                    bindings.push_str(&format!(
                        "var {}=({value});",
                        syntax::text(&source, param.pattern.span())
                    ));
                    incoming.push(name);
                }
                if let Some(rest) = &formal.rest {
                    incoming.push(format!(
                        "...{}",
                        syntax::text(&source, rest.rest.argument.span())
                    ));
                }
                params = format!("({})", incoming.join(","));
                body.insert_str(1, &bindings);
            }
            let outer = if let Some(f) = function {
                let name = f.id.as_ref().map(|id| id.name.as_str()).unwrap_or("");
                format!("function {name}{params}")
            } else {
                format!("{params}=>")
            };
            let args_bind = if uses_arguments {
                format!("const {arg_name}=arguments;")
            } else {
                String::new()
            };
            replacements.push((
                span,
                format!("{outer}{{{args_bind}return {p}run((function*(){body}).call(this));}}"),
            ));
        }
        source = syntax::replace(&source, &replacements);
    }
    Err(CompileError::new("async nesting exceeds 64 levels"))
}

fn driver(p: &str) -> String {
    format!(
        r#"
        function {p}run(iterator) {{
            return new Promise(function(resolve, reject) {{
                function step(method, value) {{
                    try {{
                        const result = iterator[method](value);
                        if (result.done) resolve(result.value);
                        else Promise.resolve(result.value).then(fulfilled, rejected);
                    }} catch (error) {{ reject(error); }}
                }}
                function fulfilled(value) {{ step("next", value); }}
                function rejected(error) {{ step("throw", error); }}
                step("next", void 0);
            }});
        }}
    "#
    )
}
