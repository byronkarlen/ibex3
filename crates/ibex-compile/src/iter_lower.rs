//! Iterator protocol lowering, including abrupt completion and IteratorClose.
//!
//! @ref LLP 0003#3-compiler-lowering-for-full-es2024--typescript-ibex-compile — iterator cleanup without new opcodes

use oxc_allocator::Allocator;
use oxc_ast::{AstKind, ast::*};
use oxc_parser::Parser;
use oxc_semantic::SemanticBuilder;
use oxc_span::{GetSpan, SourceType};

use crate::{CompileError, Result, syntax};

pub(crate) fn lower(source: &str, ty: SourceType) -> Result<String> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, ty).parse();
    if !parsed.diagnostics.is_empty() {
        return Err(CompileError::new(format!("{:?}", parsed.diagnostics)));
    }
    let built = SemanticBuilder::new()
        .with_build_nodes(true)
        .build(&parsed.program);
    let nodes = built.semantic.nodes();
    let prefix = syntax::prefix(source, "iter");
    let mut edits = Vec::new();
    for node in nodes.iter().collect::<Vec<_>>().into_iter().rev() {
        let AstKind::ForOfStatement(f) = node.kind() else {
            continue;
        };
        if f.r#await {
            return Err(CompileError::new(
                "for await requires an async iterator driver",
            ));
        }
        let p = format!("{prefix}{}_", f.span.start);
        let mut span = f.span;
        let mut parent = nodes.parent_node(node.id());
        let mut labels = String::new();
        while let AstKind::LabeledStatement(label) = parent.kind() {
            labels = format!("{}:{labels}", label.label.name);
            span = label.span;
            parent = nodes.parent_node(parent.id());
        }
        let binding = match &f.left {
            ForStatementLeft::VariableDeclaration(d) => {
                format!(
                    "{} {} = {p}value;",
                    d.kind.as_str(),
                    syntax::edit(source, d.declarations[0].id.span(), &edits)
                )
            }
            target => format!(
                "({} = {p}value);",
                syntax::edit(source, target.span(), &edits)
            ),
        };
        let body = syntax::edit(source, f.body.span(), &edits);
        let iterable = syntax::edit(source, f.right.span(), &edits);
        // Mark the iterator done while executing next()/done/value, since failures
        // there do not close it. A body/binding failure must close it, preserving
        // the original exception even if return() or its getter throws.
        let replacement = format!(
            r#"{{
            const {p}iterator = ({iterable})[Symbol.iterator]();
            const {p}next = {p}iterator.next;
            let {p}done = true, {p}throwing = false;
            try {{
                {labels} for (;;) {{
                    {p}done = true;
                    const {p}result = {p}next.call({p}iterator);
                    if ({p}result === null || (typeof {p}result !== "object" && typeof {p}result !== "function"))
                        throw new TypeError("Iterator result is not an object");
                    if ({p}result.done) break;
                    const {p}value = {p}result.value;
                    {p}done = false;
                    {binding}
                    {body}
                }}
            }} catch ({p}error) {{ {p}throwing = true; throw {p}error; }}
            finally {{
                if (!{p}done) {{
                    try {{
                        const {p}close = {p}iterator.return;
                        if ({p}close !== null && {p}close !== void 0) {{
                            if (typeof {p}close !== "function") throw new TypeError("Iterator return is not callable");
                            const {p}closed = {p}close.call({p}iterator);
                            if ({p}closed === null || (typeof {p}closed !== "object" && typeof {p}closed !== "function"))
                                throw new TypeError("Iterator return result is not an object");
                        }}
                    }} catch ({p}closeError) {{ if (!{p}throwing) throw {p}closeError; }}
                }}
            }}
        }}"#
        );
        edits.push((span, replacement));
    }
    Ok(syntax::replace(source, &edits))
}
