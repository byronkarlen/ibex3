//! Class lexical environments, field initialization, and superclass receivers.
//!
//! @ref LLP 0003#3-compiler-lowering-for-full-es2024--typescript-ibex-compile — classes use ordinary functions and property descriptors

use oxc_allocator::Allocator;
use oxc_ast::{AstKind, ast::*};
use oxc_parser::Parser;
use oxc_semantic::{Semantic, SemanticBuilder};
use oxc_span::{GetSpan, SourceType, Span};

use crate::{CompileError, Result, aggregate::static_key, syntax};

pub(crate) fn lower(source: &str, ty: SourceType) -> Result<String> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, ty).parse();
    if !parsed.diagnostics.is_empty() {
        return Err(CompileError::new(format!("{:?}", parsed.diagnostics)));
    }
    let built = SemanticBuilder::new()
        .with_build_nodes(true)
        .with_check_syntax_error(true)
        .build(&parsed.program);
    if !built.diagnostics.is_empty() {
        return Err(CompileError::new(format!("{:?}", built.diagnostics)));
    }
    let classes = built
        .semantic
        .nodes()
        .iter()
        .filter_map(|n| match n.kind() {
            AstKind::Class(c) => Some(c),
            _ => None,
        })
        .collect::<Vec<_>>();
    let mut edits = Vec::new();
    for &class in classes.iter().rev() {
        // Keep the compact Phase 1 path for classes consisting only of ordinary
        // methods. Fields, accessors and inheritance need lexical source lowering.
        if class.heritage.is_none()
            && class.body.body.iter().all(|e| match e {
                ClassElement::MethodDefinition(m) => {
                    matches!(
                        m.kind,
                        MethodDefinitionKind::Method | MethodDefinitionKind::Constructor
                    ) && !matches!(m.key, PropertyKey::PrivateIdentifier(_))
                        && !m.value.r#async
                        && !m.value.generator
                }
                ClassElement::TSIndexSignature(_) => true,
                _ => false,
            })
        {
            continue;
        }
        let replacement = emit(source, class, &classes, &built.semantic, &edits)?;
        let default_export=built.semantic.nodes().iter().find_map(|node| match node.kind(){
            AstKind::ExportDefaultDeclaration(e) if matches!(&e.declaration,ExportDefaultDeclarationKind::ClassDeclaration(c) if c.span==class.span)=>Some(e.span),
            _=>None,
        });
        if let (Some(span), Some(name)) = (default_export, &class.id) {
            edits.push((span, format!("{replacement}export default {};", name.name)));
        } else {
            edits.push((class.span, replacement));
        }
    }
    Ok(syntax::replace(source, &edits))
}

fn private_key(class: &Class<'_>, name: &str) -> String {
    syntax::quote(&format!("\0#priv_{}_{}", class.span.start, name))
}

fn emit(
    source: &str,
    class: &Class<'_>,
    classes: &[&Class<'_>],
    semantic: &Semantic<'_>,
    nested: &[(Span, String)],
) -> Result<String> {
    if !class.decorators.is_empty() {
        return Err(CompileError::new("class decorators are unsupported"));
    }
    let p = format!("{}{}_", syntax::prefix(source, "class"), class.span.start);
    let name = class
        .id
        .as_ref()
        .map(|id| id.name.to_string())
        .unwrap_or_else(|| format!("{p}Ctor"));
    let base = class
        .heritage
        .as_ref()
        .map(|h| syntax::text(source, h.expression.span()))
        .unwrap_or("void 0");
    let mut keys = String::new();
    let mut methods = String::new();
    let mut fields = String::new();
    let mut statics = String::new();
    let mut constructor = None;
    for (index, element) in class.body.body.iter().enumerate() {
        let (key, is_static) = match element {
            ClassElement::MethodDefinition(m) if m.kind == MethodDefinitionKind::Constructor => {
                constructor = Some(m.as_ref());
                continue;
            }
            ClassElement::MethodDefinition(m) => (&m.key, m.r#static),
            ClassElement::PropertyDefinition(f) if !f.declare => (&f.key, f.r#static),
            ClassElement::StaticBlock(b) => {
                let block_span = Span::new(b.span.start + 6, b.span.end);
                let body = rewrite(
                    source, block_span, class, classes, semantic, &p, true, false, nested,
                )?;
                statics.push_str(&format!("(function(){body}).call({name});"));
                continue;
            }
            _ => continue,
        };
        let key = if let PropertyKey::PrivateIdentifier(id) = key {
            private_key(class, id.name.as_str())
        } else if let Some(key) = static_key(key) {
            syntax::quote(&key)
        } else {
            let key_text = syntax::text(source, key.span());
            let k = format!("{p}key_{index}");
            // ToPropertyKey runs once, at class definition time.
            keys.push_str(&format!(
                "const {k}=Reflect.ownKeys({{[{key_text}]:0}})[0];"
            ));
            k
        };
        let target = if is_static {
            name.clone()
        } else {
            format!("{name}.prototype")
        };
        match element {
            ClassElement::MethodDefinition(m) => {
                let Some(body) = &m.value.body else { continue };
                let params = syntax::text(source, m.value.params.span);
                let body = rewrite(
                    source, body.span, class, classes, semantic, &p, is_static, false, nested,
                )?;
                let kind = match m.kind {
                    MethodDefinitionKind::Get => "get",
                    MethodDefinitionKind::Set => "set",
                    _ => "value",
                };
                let writable = if kind == "value" {
                    ",writable:true"
                } else {
                    ""
                };
                let async_prefix = if m.value.r#async { "async " } else { "" };
                let generator = if m.value.generator { "*" } else { "" };
                methods.push_str(&format!("Object.defineProperty({target},{key},{{{kind}:{async_prefix}function{generator}{params}{body},enumerable:false,configurable:true{writable}}});"));
            }
            ClassElement::PropertyDefinition(f) => {
                let value = f
                    .value
                    .as_ref()
                    .map(|v| {
                        rewrite(
                            source,
                            v.span(),
                            class,
                            classes,
                            semantic,
                            &p,
                            is_static,
                            false,
                            nested,
                        )
                    })
                    .transpose()?
                    .unwrap_or_else(|| "void 0".into());
                let enumerable = !matches!(f.key, PropertyKey::PrivateIdentifier(_));
                let initializer = format!(
                    "Object.defineProperty(this,{key},{{value:({value}),writable:true,enumerable:{enumerable},configurable:true}});"
                );
                if is_static {
                    statics.push_str(&format!("(function(){{{initializer}}}).call({name});"));
                } else {
                    fields.push_str(&initializer);
                }
            }
            _ => unreachable!(),
        }
    }
    let initializer = format!("function {p}init(){{{fields}}}");
    let ctor = if let Some(m) = constructor {
        let body = m.value.body.as_ref().unwrap();
        let mut body = rewrite(
            source, body.span, class, classes, semantic, &p, false, true, nested,
        )?;
        let params = syntax::text(source, m.value.params.span);
        if class.heritage.is_some() {
            body.insert_str(1, &format!(r#"
                let {p}self;
                function {p}getThis(){{if({p}self===void 0)throw new ReferenceError("super() has not initialized this");return {p}self;}}
                function {p}bind(value,fallback){{
                    if({p}self!==void 0)throw new ReferenceError("super() initialized this twice");
                    {p}self=value!==null&&(typeof value==="object"||typeof value==="function")?value:fallback;
                    {p}init.call({p}self);return {p}self;
                }}
                function {p}return(value){{
                    if(value===void 0)return {p}getThis();
                    if(value!==null&&(typeof value==="object"||typeof value==="function"))return value;
                    throw new TypeError("Derived constructor returned a primitive");
                }}
            "#));
            let end = body.len() - 1;
            body.insert_str(end, &format!("return {p}getThis();"));
        } else {
            body.insert_str(1, &format!("{p}init.call(this);"));
        }
        format!("function {name}{params}{body}")
    } else if class.heritage.is_some() {
        // The implicit forwarding constructor is specialized to the module's
        // statically visible argument bound, using the existing register ABI.
        let arity = semantic
            .nodes()
            .iter()
            .filter_map(|n| match n.kind() {
                AstKind::NewExpression(n) => Some(n.arguments.len()),
                AstKind::Function(f) => Some(f.params.items.len()),
                _ => None,
            })
            .max()
            .unwrap_or(0);
        let args = (0..arity)
            .map(|i| format!("{p}arg{i}"))
            .collect::<Vec<_>>()
            .join(",");
        let tail = if args.is_empty() {
            String::new()
        } else {
            format!(",{args}")
        };
        format!(
            "function {name}({args}){{let {p}self={p}base.call(this{tail});if({p}self===null||(typeof {p}self!==\"object\"&&typeof {p}self!==\"function\")){p}self=this;{p}init.call({p}self);return {p}self;}}"
        )
    } else {
        format!("function {name}(){{{p}init.call(this);}}")
    };
    let inheritance = if class.heritage.is_some() {
        format!(
            "Object.setPrototypeOf({name}.prototype,{p}base===null?null:{p}base.prototype);Object.setPrototypeOf({name},{p}base);"
        )
    } else {
        String::new()
    };
    let value = format!(
        "(function({p}base){{{keys}{initializer}{ctor}{inheritance}{methods}{statics}return {name};}})({base})"
    );
    if class.r#type == ClassType::ClassDeclaration && class.id.is_some() {
        Ok(format!("let {name}={value};"))
    } else {
        Ok(value)
    }
}

#[allow(clippy::too_many_arguments)]
fn rewrite(
    source: &str,
    span: Span,
    class: &Class<'_>,
    classes: &[&Class<'_>],
    semantic: &Semantic<'_>,
    p: &str,
    is_static: bool,
    constructor: bool,
    nested: &[(Span, String)],
) -> Result<String> {
    let mut edits = nested.to_vec();
    let receiver = if constructor && class.heritage.is_some() {
        format!("{p}getThis()")
    } else {
        "this".into()
    };
    let super_target = if is_static {
        format!("{p}base")
    } else {
        format!("{p}base.prototype")
    };
    let ctor_scope = class.body.body.iter().find_map(|m| match m {
        ClassElement::MethodDefinition(m) if m.kind == MethodDefinitionKind::Constructor => {
            m.value.scope_id.get()
        }
        _ => None,
    });
    for node in semantic
        .nodes()
        .iter()
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
    {
        let s = node.kind().span();
        if s.start < span.start || s.end > span.end {
            continue;
        }
        let own_constructor = constructor
            && semantic
                .scoping()
                .scope_ancestors(node.scope_id())
                .find(|&s| {
                    semantic.scoping().scope_flags(s).is_function()
                        && !semantic.scoping().scope_flags(s).is_arrow()
                })
                == ctor_scope;
        match node.kind() {
            AstKind::PrivateFieldExpression(e) => {
                let owner = classes.iter().filter(|c| c.span.start <= e.span.start && c.span.end >= e.span.end && c.body.body.iter().any(|m| {
                    let key = match m { ClassElement::PropertyDefinition(f) => &f.key, ClassElement::MethodDefinition(m) => &m.key, _ => return false };
                    matches!(key, PropertyKey::PrivateIdentifier(id) if id.name == e.field.name)
                })).min_by_key(|c| c.span.end-c.span.start).ok_or_else(|| CompileError::new("unresolved private class member"))?;
                let obj = syntax::edit(source, e.object.span(), &edits);
                edits.push((
                    e.span,
                    format!("({obj})[{}]", private_key(owner, e.field.name.as_str())),
                ));
            }
            AstKind::ThisExpression(e) if constructor && class.heritage.is_some() => {
                // Ordinary nested functions have their own this. Arrows inherit it.
                if own_constructor {
                    edits.push((e.span, receiver.clone()));
                }
            }
            AstKind::CallExpression(e) => {
                if matches!(e.callee, Expression::Super(_)) {
                    let args = e
                        .arguments
                        .iter()
                        .map(|a| syntax::edit(source, a.span(), &edits))
                        .collect::<Vec<_>>()
                        .join(",");
                    let tail = if args.is_empty() {
                        String::new()
                    } else {
                        format!(",{args}")
                    };
                    edits.push((e.span, format!("{p}bind({p}base.call(this{tail}),this)")));
                } else if let Some(key) = super_key(source, &e.callee, &edits) {
                    let args = e
                        .arguments
                        .iter()
                        .map(|a| syntax::edit(source, a.span(), &edits))
                        .collect::<Vec<_>>()
                        .join(",");
                    let tail = if args.is_empty() {
                        String::new()
                    } else {
                        format!(",{args}")
                    };
                    edits.push((
                        e.span,
                        format!(
                            "Reflect.get({super_target},{key},{receiver}).call({receiver}{tail})"
                        ),
                    ));
                }
            }
            AstKind::StaticMemberExpression(e) if matches!(e.object, Expression::Super(_)) => {
                edits.push((
                    e.span,
                    format!(
                        "Reflect.get({super_target},{},{receiver})",
                        syntax::quote(e.property.name.as_str())
                    ),
                ));
            }
            AstKind::ComputedMemberExpression(e) if matches!(e.object, Expression::Super(_)) => {
                edits.push((
                    e.span,
                    format!(
                        "Reflect.get({super_target},{},{receiver})",
                        syntax::edit(source, e.expression.span(), &edits)
                    ),
                ));
            }
            AstKind::ReturnStatement(r)
                if constructor
                    && class.heritage.is_some()
                    && semantic
                        .scoping()
                        .scope_ancestors(node.scope_id())
                        .find(|&s| semantic.scoping().scope_flags(s).is_function())
                        == ctor_scope =>
            {
                let value = r
                    .argument
                    .as_ref()
                    .map(|e| syntax::edit(source, e.span(), &edits))
                    .unwrap_or_else(|| "void 0".into());
                edits.push((r.span, format!("return {p}return({value});")))
            }
            _ => {}
        }
    }
    Ok(syntax::edit(source, span, &edits))
}

fn super_key(source: &str, e: &Expression<'_>, edits: &[(Span, String)]) -> Option<String> {
    match e {
        Expression::StaticMemberExpression(e) if matches!(e.object, Expression::Super(_)) => {
            Some(syntax::quote(e.property.name.as_str()))
        }
        Expression::ComputedMemberExpression(e) if matches!(e.object, Expression::Super(_)) => {
            Some(syntax::edit(source, e.expression.span(), edits))
        }
        _ => None,
    }
}
