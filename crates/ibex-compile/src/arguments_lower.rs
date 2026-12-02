//! Implicit `arguments` binding lowering for ordinary functions, arrows, and constructors.
//!
//! Runs after class, method, for-of, async, and generator lowering. Programs that never
//! reference an unresolved `arguments` binding inside a function are returned untouched.

use std::collections::{HashMap, HashSet};

use oxc_allocator::Allocator;
use oxc_ast::{AstKind, ast::*};
use oxc_parser::Parser;
use oxc_semantic::{ScopeId, Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, SourceType, Span};

use crate::{CompileError, Result, syntax};

pub(crate) fn lower(source: &str, ty: SourceType) -> Result<String> {
    if !source.contains("arguments") {
        return Ok(source.to_string());
    }
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, ty).parse();
    if !parsed.diagnostics.is_empty() {
        return Err(CompileError::new(format!("{:?}", parsed.diagnostics)));
    }
    let built = SemanticBuilder::new()
        .with_build_nodes(true)
        .build(&parsed.program);
    let semantic = &built.semantic;
    let scoping = semantic.scoping();

    // Map each unresolved `arguments` reference to its nearest enclosing non-arrow function scope.
    let mut arg_refs_by_fn = HashMap::<ScopeId, Vec<(Span, bool)>>::new();
    for node in semantic.nodes().iter() {
        let AstKind::IdentifierReference(id) = node.kind() else {
            continue;
        };
        if id.name != "arguments" {
            continue;
        }
        let resolved = id
            .reference_id
            .get()
            .and_then(|r| scoping.get_reference(r).symbol_id());
        if resolved.is_some() {
            continue;
        }
        let Some(fn_scope) = scoping
            .scope_ancestors(node.scope_id())
            .find(|&s| scoping.scope_flags(s).is_function() && !scoping.scope_flags(s).is_arrow())
        else {
            continue;
        };
        let shorthand = matches!(
            semantic.nodes().parent_kind(node.id()),
            AstKind::ObjectProperty(prop) if prop.shorthand
        );
        arg_refs_by_fn
            .entry(fn_scope)
            .or_default()
            .push((id.span, shorthand));
    }
    if arg_refs_by_fn.is_empty() {
        return Ok(source.to_string());
    }

    let p = syntax::prefix(source, "args");

    // Track functions with rest parameters that do not use `arguments`, so direct calls to them
    // remain nonescaping for `scope.rs`'s rest-arity analysis.
    let mut rest_fn_symbols = HashSet::<SymbolId>::new();
    for node in semantic.nodes().iter() {
        match node.kind() {
            AstKind::Function(f)
                if f.params.rest.is_some()
                    && f.scope_id
                        .get()
                        .is_none_or(|s| !arg_refs_by_fn.contains_key(&s)) =>
            {
                if let Some(sym) = f.id.as_ref().and_then(|id| id.symbol_id.get()) {
                    rest_fn_symbols.insert(sym);
                }
            }
            AstKind::VariableDeclarator(d) => {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(sym) = id.symbol_id.get()
                    && let Some(init) = &d.init
                {
                    let has_rest = match init {
                        Expression::FunctionExpression(f) => {
                            f.params.rest.is_some()
                                && f.scope_id
                                    .get()
                                    .is_none_or(|s| !arg_refs_by_fn.contains_key(&s))
                        }
                        Expression::ArrowFunctionExpression(f) => f.params.rest.is_some(),
                        _ => false,
                    };
                    if has_rest {
                        rest_fn_symbols.insert(sym);
                    }
                }
            }
            _ => {}
        }
    }

    // Map every non-arrow function scope using `arguments` to its local binding name & identity.
    let mut fn_info = HashMap::<ScopeId, FnArgInfo>::new();
    let mut block_captures = HashMap::<u32, String>::new();
    let mut program_captures = String::new();
    for node in semantic.nodes().iter() {
        let AstKind::Function(f) = node.kind() else {
            continue;
        };
        let Some(scope) = f.scope_id.get() else {
            continue;
        };
        if !arg_refs_by_fn.contains_key(&scope) || f.body.is_none() {
            continue;
        }
        let arg_var = format!("{p}v_{}", f.span.start);
        let (self_ident, add_name) = resolve_self_ident(
            f,
            semantic,
            node.id(),
            &p,
            &mut block_captures,
            &mut program_captures,
        );
        fn_info.insert(
            scope,
            FnArgInfo {
                arg_var,
                self_ident,
                add_name,
            },
        );
    }

    let mut edits = Vec::<(Span, String)>::new();
    for (&scope, refs) in &arg_refs_by_fn {
        if let Some(info) = fn_info.get(&scope) {
            for &(span, shorthand) in refs {
                let replacement = if shorthand {
                    format!("arguments:{}", info.arg_var)
                } else {
                    info.arg_var.clone()
                };
                edits.push((span, replacement));
            }
        }
    }

    // Bottom-up pass: children are visited before parents in reverse pre-order.
    for node in semantic
        .nodes()
        .iter()
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
    {
        match node.kind() {
            AstKind::Function(f) => {
                let Some(scope) = f.scope_id.get() else {
                    continue;
                };
                let Some(info) = fn_info.get(&scope) else {
                    continue;
                };
                let Some(body) = &f.body else { continue };
                let params_use_args = arg_refs_by_fn[&scope]
                    .iter()
                    .any(|(s, _)| s.start >= f.params.span.start && s.end <= f.params.span.end);
                if let Some(name) = &info.add_name {
                    edits.push((
                        Span::new(f.span.start, f.span.start + 8),
                        format!("function {name}"),
                    ));
                }
                let extra_captures = block_captures.remove(&body.span.start).unwrap_or_default();
                if params_use_args {
                    let mut incoming = Vec::new();
                    let mut bindings = String::new();
                    for (i, param) in f.params.items.iter().enumerate() {
                        let name = format!("{p}p_{}_{i}", f.span.start);
                        let value = if let Some(default) = &param.initializer {
                            format!(
                                "{name}===void 0?({}):{name}",
                                syntax::edit(source, default.span(), &edits)
                            )
                        } else {
                            name.clone()
                        };
                        let pat = syntax::edit(source, param.pattern.span(), &edits);
                        bindings.push_str(&format!("let {pat}=({value});"));
                        incoming.push(name);
                    }
                    if let Some(rest) = &f.params.rest {
                        incoming.push(format!(
                            "...{}",
                            syntax::edit(source, rest.rest.argument.span(), &edits)
                        ));
                    }
                    let fallback = if f.params.rest.is_none() {
                        format!(
                            "[{}]",
                            (0..f.params.items.len())
                                .map(|i| format!("{p}p_{}_{i}", f.span.start))
                                .collect::<Vec<_>>()
                                .join(",")
                        )
                    } else {
                        "[]".into()
                    };
                    edits.push((f.params.span, format!("({})", incoming.join(","))));
                    edits.push((
                        Span::new(body.span.start, body.span.start + 1),
                        format!(
                            "{{let {}={p}take({},{fallback});{bindings}{extra_captures}",
                            info.arg_var, info.self_ident
                        ),
                    ));
                } else {
                    let simple_params = f.params.rest.is_none()
                        && f.params
                            .items
                            .iter()
                            .all(|param| matches!(param.pattern, BindingPattern::BindingIdentifier(_)));
                    let fallback = if simple_params {
                        let names = f
                            .params
                            .items
                            .iter()
                            .map(|param| {
                                let BindingPattern::BindingIdentifier(id) = &param.pattern else {
                                    unreachable!()
                                };
                                id.name.as_str()
                            })
                            .collect::<Vec<_>>()
                            .join(",");
                        format!("[{names}]")
                    } else {
                        "[]".into()
                    };
                    edits.push((
                        Span::new(body.span.start, body.span.start + 1),
                        format!(
                            "{{let {}={p}take({},{fallback});{extra_captures}",
                            info.arg_var, info.self_ident
                        ),
                    ));
                }
            }
            AstKind::CallExpression(c) => {
                if let Expression::Identifier(id) = c.callee.without_parentheses()
                    && id
                        .reference_id
                        .get()
                        .and_then(|r| scoping.get_reference(r).symbol_id())
                        .is_some_and(|s| rest_fn_symbols.contains(&s))
                {
                    continue;
                }
                let args_text = c
                    .arguments
                    .iter()
                    .map(|a| syntax::edit(source, a.span(), &edits))
                    .collect::<Vec<_>>()
                    .join(",");
                let replacement = match c.callee.without_parentheses() {
                    Expression::StaticMemberExpression(m) => {
                        let obj = syntax::edit(source, m.object.span(), &edits);
                        let prop = m.property.name.as_str();
                        let o = format!("{p}o_{}", c.span.start);
                        let f = format!("{p}f_{}", c.span.start);
                        format!(
                            "{p}m(({obj}),({o})=>{{const {f}={o}.{prop};return {p}call({f},{o},[{args_text}]);}})"
                        )
                    }
                    Expression::ComputedMemberExpression(m) => {
                        let obj = syntax::edit(source, m.object.span(), &edits);
                        let key = syntax::edit(source, m.expression.span(), &edits);
                        let o = format!("{p}o_{}", c.span.start);
                        let f = format!("{p}f_{}", c.span.start);
                        format!(
                            "{p}m(({obj}),({o})=>{{const {f}={o}[{key}];return {p}call({f},{o},[{args_text}]);}})"
                        )
                    }
                    _ => {
                        let callee = syntax::edit(source, c.callee.span(), &edits);
                        format!("{p}call(({callee}),void 0,[{args_text}])")
                    }
                };
                edits.push((c.span, replacement));
            }
            AstKind::NewExpression(n) => {
                let callee = syntax::edit(source, n.callee.span(), &edits);
                let f = format!("{p}f_{}", n.span.start);
                let pc = format!("{p}pc_{}", n.span.start);
                let pa = format!("{p}pa_{}", n.span.start);
                let replacement = if n
                    .arguments
                    .iter()
                    .any(|a| matches!(a, Argument::SpreadElement(_)))
                {
                    let args_text = n
                        .arguments
                        .iter()
                        .map(|a| syntax::edit(source, a.span(), &edits))
                        .collect::<Vec<_>>()
                        .join(",");
                    let a = format!("{p}l_{}", n.span.start);
                    format!(
                        "{p}run(()=>{{const {f}=({callee}),{a}=[{args_text}],{pc}={p}c,{pa}={p}a;{p}c={f};{p}a={a};try{{return new {f}(...{a});}}finally{{{p}c={pc};{p}a={pa};}}}})"
                    )
                } else {
                    let mut decls = format!("const {f}=({callee})");
                    let mut names = Vec::with_capacity(n.arguments.len());
                    for (i, arg) in n.arguments.iter().enumerate() {
                        let v = format!("{p}a_{}_{i}", n.span.start);
                        decls.push_str(&format!(
                            ",{v}=({})",
                            syntax::edit(source, arg.span(), &edits)
                        ));
                        names.push(v);
                    }
                    let joined = names.join(",");
                    format!(
                        "{p}run(()=>{{{decls},{pc}={p}c,{pa}={p}a;{p}c={f};{p}a=[{joined}];try{{return new {f}({joined});}}finally{{{p}c={pc};{p}a={pa};}}}})"
                    )
                };
                edits.push((n.span, replacement));
            }
            _ => {}
        }
    }

    for (brace_pos, capture_code) in block_captures {
        edits.push((
            Span::new(brace_pos, brace_pos + 1),
            format!("{{{capture_code}"),
        ));
    }

    let mut output = syntax::replace(source, &edits);
    if !program_captures.is_empty() {
        output = format!("{program_captures}\n{output}");
    }
    output.push_str(&helpers(&p));
    Ok(output)
}

struct FnArgInfo {
    arg_var: String,
    self_ident: String,
    add_name: Option<String>,
}

fn resolve_self_ident(
    f: &Function<'_>,
    semantic: &Semantic<'_>,
    node_id: oxc_semantic::NodeId,
    p: &str,
    block_captures: &mut HashMap<u32, String>,
    program_captures: &mut String,
) -> (String, Option<String>) {
    let scoping = semantic.scoping();
    let fn_scope = f.scope_id.get().unwrap();
    if f.r#type == FunctionType::FunctionExpression {
        if let Some(id) = &f.id {
            let shadowed = scoping
                .get_bindings(fn_scope)
                .contains_key(id.name.as_str());
            if !shadowed {
                return (id.name.to_string(), None);
            }
        }
        let name = format!("{p}fn_{}", f.span.start);
        return (name.clone(), f.id.is_none().then_some(name));
    }
    let name = f.id.as_ref().unwrap().name.as_str();
    let sym = f.id.as_ref().unwrap().symbol_id.get();
    let written = sym.is_some_and(|s| {
        scoping
            .get_resolved_references(s)
            .any(|r| r.is_write())
    });
    let shadowed = scoping.get_bindings(fn_scope).contains_key(name);
    if !written && !shadowed {
        return (name.to_string(), None);
    }
    let capture = format!("{p}fn_{}", f.span.start);
    let stmt = format!("const {capture}={name};");
    match semantic.nodes().parent_kind(node_id) {
        AstKind::BlockStatement(b) => {
            block_captures.entry(b.span.start).or_default().push_str(&stmt);
        }
        AstKind::FunctionBody(b) => {
            block_captures.entry(b.span.start).or_default().push_str(&stmt);
        }
        _ => program_captures.push_str(&stmt),
    }
    (capture, None)
}

fn helpers(p: &str) -> String {
    format!(
        r#"
var {p}c,{p}a;
function {p}m(o,f){{return f(o);}}
function {p}run(f){{return f();}}
function {p}copy(list){{
    const out=[];
    if(list!==null&&list!==void 0){{
        for(let i=0;i<list.length;i++)out.push(list[i]);
    }}
    return out;
}}
function {p}call(fn,self,args){{
    const pc={p}c,pa={p}a;
    {p}c=fn;{p}a=args;
    try{{
        if(fn===Function.prototype.call){{
            {p}c=self;
            const rest=[];
            for(let i=1;i<args.length;i++)rest.push(args[i]);
            {p}a=rest;
        }}else if(fn===Function.prototype.apply){{
            {p}c=self;{p}a={p}copy(args[1]);
        }}else if(fn===Reflect.apply){{
            {p}c=args[0];{p}a={p}copy(args[2]);
        }}
        return Reflect.apply(fn,self,args);
    }}finally{{{p}c=pc;{p}a=pa;}}
}}
function {p}take(fn,fallback){{
    if({p}c===fn){{const r={p}a;{p}c=void 0;{p}a=void 0;return r;}}
    return fallback;
}}
"#
    )
}
