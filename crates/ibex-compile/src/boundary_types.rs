//! Syntactic TypeScript type lowering, interface merging, export discovery, and
//! lexical generic/local type shadow analysis for `--check-boundaries` (`LLP 0018.004 §2.2`).
//!
//! @ref LLP 0018.004#22-focused-opt-in---check-boundaries-cratesibex-compilesrcboundary_checkrs — TS boundary type environment & shadow tracking

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use oxc_ast::ast::*;

use crate::boundary_check::{
    BoundaryCastScope, BoundaryField, BoundaryReport, BoundaryType, ExportedFunctionSignature,
    UncheckedBoundaryDiagnostic,
};
use crate::debug_info::LineIndex;
use crate::ir::Label;
use crate::scope::Unit;
use crate::ts::unwrap_parens_and_ts;

const MAX_TYPE_RESOLUTION_DEPTH: usize = 16;
const MAX_INLINE_CHECK_DEPTH: usize = 4;
const MAX_INLINE_OBJECT_FIELDS: usize = 32;

/// Internal runtime-checked type representation (mirrors [`BoundaryType`] plus
/// TS-faithful `{}` [`CheckType::NonNullish`] without breaking external exhaustive matches).
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum CheckType {
    String,
    Number,
    Boolean,
    Null,
    Undefined,
    NonNullish,
    BigInt,
    Symbol,
    LiteralString(String),
    LiteralNumber(f64),
    LiteralBool(bool),
    Array(Box<CheckType>),
    Tuple(Vec<CheckType>),
    Object(Vec<CheckField>),
    Union(Vec<CheckType>),
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct CheckField {
    pub name: String,
    pub ty: CheckType,
    pub optional: bool,
}

impl CheckType {
    pub(crate) fn to_boundary_type(&self) -> Option<BoundaryType> {
        Some(match self {
            Self::String => BoundaryType::String,
            Self::Number => BoundaryType::Number,
            Self::Boolean => BoundaryType::Boolean,
            Self::Null => BoundaryType::Null,
            Self::Undefined => BoundaryType::Undefined,
            Self::NonNullish => return None,
            Self::BigInt => BoundaryType::BigInt,
            Self::Symbol => BoundaryType::Symbol,
            Self::LiteralString(s) => BoundaryType::LiteralString(s.clone()),
            Self::LiteralNumber(n) => BoundaryType::LiteralNumber(*n),
            Self::LiteralBool(b) => BoundaryType::LiteralBool(*b),
            Self::Array(inner) => BoundaryType::Array(Box::new(inner.to_boundary_type()?)),
            Self::Tuple(elems) => BoundaryType::Tuple(
                elems
                    .iter()
                    .map(Self::to_boundary_type)
                    .collect::<Option<Vec<_>>>()?,
            ),
            Self::Object(fields) => BoundaryType::Object(
                fields
                    .iter()
                    .map(|f| {
                        Some(BoundaryField {
                            name: f.name.clone(),
                            ty: f.ty.to_boundary_type()?,
                            optional: f.optional,
                        })
                    })
                    .collect::<Option<Vec<_>>>()?,
            ),
            Self::Union(arms) => BoundaryType::Union(
                arms.iter()
                    .map(Self::to_boundary_type)
                    .collect::<Option<Vec<_>>>()?,
            ),
        })
    }
}

pub(crate) enum LoweredType {
    Ignore, // `any`, `unknown`, `void`, `const`
    Concrete(CheckType),
    Unchecked { type_name: String, reason: String },
}

/// Shared function return epilogue for exported units with a concrete return boundary check.
pub(crate) struct ReturnEpilogue {
    pub label: Label,
    pub reg: u8,
    pub ty: CheckType,
    pub span_start: u32,
}

#[derive(Copy, Clone)]
enum ExportableFn<'a> {
    Function(&'a Function<'a>),
    Arrow(&'a ArrowFunctionExpression<'a>),
}

impl<'a> ExportableFn<'a> {
    fn span_start(self) -> u32 {
        match self {
            Self::Function(f) => f.span.start,
            Self::Arrow(af) => af.span.start,
        }
    }

    fn is_async(self) -> bool {
        match self {
            Self::Function(f) => f.r#async,
            Self::Arrow(af) => af.r#async,
        }
    }

    fn is_generator(self) -> bool {
        match self {
            Self::Function(f) => f.generator,
            Self::Arrow(_) => false,
        }
    }

    fn params(self) -> &'a FormalParameters<'a> {
        match self {
            Self::Function(f) => &f.params,
            Self::Arrow(af) => &af.params,
        }
    }

    fn return_type(self) -> Option<&'a TSTypeAnnotation<'a>> {
        match self {
            Self::Function(f) => f.return_type.as_deref(),
            Self::Arrow(af) => af.return_type.as_deref(),
        }
    }
}

struct MergedMembers {
    fields: Vec<CheckField>,
    ignored: HashSet<String>,
    has_declared: bool,
}

/// Per-module syntactic type environment & report accumulator (allocated only when
/// `CompileOptions::check_boundaries == true`).
pub(crate) struct BoundaryCtx<'s, 'a> {
    pub filename: String,
    pub scope: BoundaryCastScope,
    line_index: &'s LineIndex<'s>,
    aliases: HashMap<String, &'a TSType<'a>>,
    generic_aliases: HashSet<String>,
    interfaces: HashMap<String, Vec<&'a TSInterfaceDeclaration<'a>>>,
    generic_interfaces: HashSet<String>,
    exported_fn_spans: HashSet<u32>,
    fn_sig_shadows: HashMap<u32, Vec<String>>,
    pub report: RefCell<BoundaryReport>,
}

impl<'s, 'a> BoundaryCtx<'s, 'a> {
    pub fn from_program(
        program: &'a Program<'a>,
        filename: &str,
        line_index: &'s LineIndex<'s>,
        scope: BoundaryCastScope,
    ) -> Self {
        let mut aliases = HashMap::new();
        let mut generic_aliases = HashSet::new();
        let mut interfaces: HashMap<String, Vec<&'a TSInterfaceDeclaration<'a>>> = HashMap::new();
        let mut generic_interfaces = HashSet::new();
        let mut local_fns: HashMap<String, ExportableFn<'a>> = HashMap::new();
        let mut exported_fn_spans = HashSet::new();
        let mut exported_entries: Vec<(String, ExportableFn<'a>)> = Vec::new();

        // Pass 1: collect top-level types, interfaces (merging duplicates), local functions,
        // and inline exports (`export function`, `export const f = () => ...`, `export default ...`).
        for stmt in &program.body {
            match stmt {
                Statement::TSTypeAliasDeclaration(decl) => {
                    record_alias(decl, &mut aliases, &mut generic_aliases);
                }
                Statement::TSInterfaceDeclaration(decl) => {
                    record_interface(decl, &mut interfaces, &mut generic_interfaces);
                }
                Statement::FunctionDeclaration(f) => {
                    if f.body.is_some()
                        && let Some(id) = &f.id
                    {
                        local_fns.insert(id.name.as_str().to_owned(), ExportableFn::Function(f));
                    }
                }
                Statement::VariableDeclaration(v) if !v.declare => {
                    for d in &v.declarations {
                        if let BindingPattern::BindingIdentifier(id) = &d.id
                            && let Some(efn) = d.init.as_ref().and_then(extract_exportable_expr)
                        {
                            local_fns.insert(id.name.as_str().to_owned(), efn);
                        }
                    }
                }
                Statement::ExportDeclaration(exp) => match &exp.declaration {
                    Declaration::TSTypeAliasDeclaration(d) => {
                        record_alias(d, &mut aliases, &mut generic_aliases);
                    }
                    Declaration::TSInterfaceDeclaration(d) => {
                        record_interface(d, &mut interfaces, &mut generic_interfaces);
                    }
                    Declaration::FunctionDeclaration(f) if f.body.is_some() => {
                        let efn = ExportableFn::Function(f);
                        exported_fn_spans.insert(f.span.start);
                        if let Some(id) = &f.id {
                            let name = id.name.as_str().to_owned();
                            local_fns.insert(name.clone(), efn);
                            exported_entries.push((name, efn));
                        }
                    }
                    Declaration::VariableDeclaration(v) if !v.declare => {
                        for d in &v.declarations {
                            if let Some(efn) = d.init.as_ref().and_then(extract_exportable_expr) {
                                exported_fn_spans.insert(efn.span_start());
                                if let BindingPattern::BindingIdentifier(id) = &d.id {
                                    let name = id.name.as_str().to_owned();
                                    local_fns.insert(name.clone(), efn);
                                    exported_entries.push((name, efn));
                                }
                            }
                        }
                    }
                    _ => {}
                },
                Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                    ExportDefaultDeclarationKind::TSInterfaceDeclaration(d) => {
                        record_interface(d, &mut interfaces, &mut generic_interfaces);
                    }
                    ExportDefaultDeclarationKind::FunctionDeclaration(f) if f.body.is_some() => {
                        let efn = ExportableFn::Function(f);
                        exported_fn_spans.insert(f.span.start);
                        let name = f.id.as_ref().map_or("default", |i| i.name.as_str());
                        if let Some(id) = &f.id {
                            local_fns.insert(id.name.as_str().to_owned(), efn);
                        }
                        exported_entries.push((name.to_owned(), efn));
                    }
                    other => {
                        if let Some(expr) = other.as_expression()
                            && let Some(efn) = extract_exportable_expr(expr)
                        {
                            exported_fn_spans.insert(efn.span_start());
                            exported_entries.push(("default".to_owned(), efn));
                        }
                    }
                },
                _ => {}
            }
        }

        // Pass 2: resolve separated `export { f }`, `export { f as g }`, and `export default f`.
        for stmt in &program.body {
            match stmt {
                Statement::ExportNamedDeclaration(exp) if !exp.export_kind.is_type() => {
                    for s in &exp.specifiers {
                        if s.export_kind.is_type() {
                            continue;
                        }
                        let local = module_export_name(&s.local);
                        if let Some(&efn) = local_fns.get(&local) {
                            exported_fn_spans.insert(efn.span_start());
                            exported_entries.push((module_export_name(&s.exported), efn));
                        }
                    }
                }
                Statement::ExportDefaultDeclaration(exp) => {
                    if let Some(expr) = exp.declaration.as_expression()
                        && let Expression::Identifier(id) = unwrap_parens_and_ts(expr)
                        && let Some(&efn) = local_fns.get(id.name.as_str())
                    {
                        exported_fn_spans.insert(efn.span_start());
                        exported_entries.push(("default".to_owned(), efn));
                    }
                }
                _ => {}
            }
        }

        // Collect per-function/arrow/class inherited generic + enclosing local type shadows.
        let mut fn_sig_shadows = HashMap::new();
        let mut shadow_stack = Vec::new();
        collect_shadows_stmts(&program.body, false, &mut shadow_stack, &mut fn_sig_shadows);

        let ctx = Self {
            filename: filename.to_owned(),
            scope,
            line_index,
            aliases,
            generic_aliases,
            interfaces,
            generic_interfaces,
            exported_fn_spans,
            fn_sig_shadows,
            report: RefCell::new(BoundaryReport::default()),
        };

        let mut sigs = Vec::with_capacity(exported_entries.len());
        for (name, efn) in exported_entries {
            let shadowed = ctx.shadows_for_span(efn.span_start());
            sigs.push(ctx.extract_fn_signature(
                &name,
                efn.is_async(),
                efn.is_generator(),
                efn.params(),
                efn.return_type(),
                shadowed,
            ));
        }
        ctx.report.borrow_mut().exported_signatures = sigs;
        ctx
    }

    fn extract_fn_signature(
        &self,
        name: &str,
        is_async: bool,
        is_generator: bool,
        params: &FormalParameters<'a>,
        ret: Option<&TSTypeAnnotation<'a>>,
        shadowed: &[String],
    ) -> ExportedFunctionSignature {
        let mut out_params = Vec::new();
        for (idx, p) in params.items.iter().enumerate() {
            let pname = match &p.pattern {
                BindingPattern::BindingIdentifier(id) => id.name.as_str().to_owned(),
                _ => format!("arg{idx}"),
            };
            let pty = p.type_annotation.as_deref().and_then(|ta| {
                let mut visiting = HashSet::new();
                match self.lower_ts_type(&ta.type_annotation, 0, &mut visiting, shadowed) {
                    LoweredType::Concrete(ct) => ct.to_boundary_type().map(|bt| {
                        if p.optional {
                            BoundaryType::Union(vec![bt, BoundaryType::Undefined])
                        } else {
                            bt
                        }
                    }),
                    _ => None,
                }
            });
            out_params.push((pname, pty));
        }
        let return_type = if is_async || is_generator {
            None
        } else {
            ret.and_then(|ta| {
                let mut visiting = HashSet::new();
                match self.lower_ts_type(&ta.type_annotation, 0, &mut visiting, shadowed) {
                    LoweredType::Concrete(ct) => ct.to_boundary_type(),
                    _ => None,
                }
            })
        };
        ExportedFunctionSignature {
            name: name.to_owned(),
            is_async,
            params: out_params,
            return_type,
        }
    }

    pub fn into_report(self) -> BoundaryReport {
        self.report.into_inner()
    }

    pub fn shadows_for_span(&self, span_start: u32) -> &[String] {
        self.fn_sig_shadows
            .get(&span_start)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    pub fn is_exported_unit(&self, unit: Unit<'a>) -> bool {
        match unit {
            Unit::Function(f) => {
                !f.r#async && !f.generator && self.exported_fn_spans.contains(&f.span.start)
            }
            Unit::Arrow(f) => !f.r#async && self.exported_fn_spans.contains(&f.span.start),
            _ => false,
        }
    }

    pub(crate) fn format_site(&self, span_start: u32) -> (u32, u32, String) {
        let (line, col) = self.line_index.line_col(span_start);
        (line, col, format!("{}:{line}:{col}", self.filename))
    }

    pub(crate) fn record_unchecked(
        &self,
        span_start: u32,
        kind: &str,
        type_name: String,
        reason: String,
    ) {
        let (line, col, _) = self.format_site(span_start);
        self.report
            .borrow_mut()
            .unchecked
            .push(UncheckedBoundaryDiagnostic {
                file: self.filename.clone(),
                line,
                col,
                kind: kind.to_owned(),
                type_name,
                reason,
            });
    }

    pub(crate) fn lower_ts_type(
        &self,
        ty: &TSType<'_>,
        depth: usize,
        visiting: &mut HashSet<String>,
        shadowed: &[String],
    ) -> LoweredType {
        if depth > MAX_TYPE_RESOLUTION_DEPTH {
            return LoweredType::Unchecked {
                type_name: "<nested>".into(),
                reason: "type resolution depth limit exceeded".into(),
            };
        }
        match ty {
            TSType::TSAnyKeyword(_) | TSType::TSUnknownKeyword(_) | TSType::TSVoidKeyword(_) => {
                LoweredType::Ignore
            }
            TSType::TSStringKeyword(_) => LoweredType::Concrete(CheckType::String),
            TSType::TSNumberKeyword(_) => LoweredType::Concrete(CheckType::Number),
            TSType::TSBooleanKeyword(_) => LoweredType::Concrete(CheckType::Boolean),
            TSType::TSNullKeyword(_) => LoweredType::Concrete(CheckType::Null),
            TSType::TSUndefinedKeyword(_) => LoweredType::Concrete(CheckType::Undefined),
            TSType::TSBigIntKeyword(_) => LoweredType::Concrete(CheckType::BigInt),
            TSType::TSSymbolKeyword(_) => LoweredType::Concrete(CheckType::Symbol),
            TSType::TSParenthesizedType(p) => {
                self.lower_ts_type(&p.type_annotation, depth + 1, visiting, shadowed)
            }
            TSType::TSLiteralType(lit) => match &lit.literal {
                TSLiteral::StringLiteral(s) => match s.value.as_str() {
                    Some(text) => LoweredType::Concrete(CheckType::LiteralString(text.to_owned())),
                    None => LoweredType::Unchecked {
                        type_name: "<utf16-literal>".into(),
                        reason: "string literal containing lone UTF-16 surrogate is unchecked"
                            .into(),
                    },
                },
                TSLiteral::NumericLiteral(n) => {
                    LoweredType::Concrete(CheckType::LiteralNumber(n.value))
                }
                TSLiteral::BooleanLiteral(b) => {
                    LoweredType::Concrete(CheckType::LiteralBool(b.value))
                }
                TSLiteral::UnaryExpression(u) if u.operator.as_str() == "-" => {
                    if let Expression::NumericLiteral(n) = &u.argument {
                        LoweredType::Concrete(CheckType::LiteralNumber(-n.value))
                    } else {
                        LoweredType::Unchecked {
                            type_name: "<literal>".into(),
                            reason: "unsupported unary literal type".into(),
                        }
                    }
                }
                _ => LoweredType::Unchecked {
                    type_name: "<literal>".into(),
                    reason: "unsupported literal type".into(),
                },
            },
            TSType::TSArrayType(arr) => {
                match self.lower_ts_type(&arr.element_type, depth + 1, visiting, shadowed) {
                    LoweredType::Concrete(inner) => {
                        LoweredType::Concrete(CheckType::Array(Box::new(inner)))
                    }
                    LoweredType::Ignore => LoweredType::Unchecked {
                        type_name: "any[]".into(),
                        reason: "element type is any/unknown".into(),
                    },
                    u @ LoweredType::Unchecked { .. } => u,
                }
            }
            TSType::TSTupleType(tup) => {
                let mut elems = Vec::with_capacity(tup.element_types.len());
                for el in &tup.element_types {
                    let Some(inner_ty) = el.as_ts_type() else {
                        return LoweredType::Unchecked {
                            type_name: "<tuple>".into(),
                            reason: "named/optional/rest tuple elements are unchecked".into(),
                        };
                    };
                    match self.lower_ts_type(inner_ty, depth + 1, visiting, shadowed) {
                        LoweredType::Concrete(ct) => elems.push(ct),
                        LoweredType::Ignore => {
                            return LoweredType::Unchecked {
                                type_name: "<tuple>".into(),
                                reason: "tuple contains any/unknown element".into(),
                            };
                        }
                        u @ LoweredType::Unchecked { .. } => return u,
                    }
                }
                LoweredType::Concrete(CheckType::Tuple(elems))
            }
            TSType::TSUnionType(u) => {
                let mut arms = Vec::with_capacity(u.types.len());
                for arm in &u.types {
                    match self.lower_ts_type(arm, depth + 1, visiting, shadowed) {
                        LoweredType::Concrete(ct) => arms.push(ct),
                        LoweredType::Ignore => return LoweredType::Ignore,
                        un @ LoweredType::Unchecked { .. } => return un,
                    }
                }
                LoweredType::Concrete(CheckType::Union(arms))
            }
            TSType::TSTypeLiteral(lit) => {
                if lit.members.is_empty() {
                    return LoweredType::Concrete(CheckType::NonNullish);
                }
                match self.lower_members(&lit.members, depth + 1, visiting, shadowed) {
                    Ok(m) => LoweredType::Concrete(CheckType::Object(m.fields)),
                    Err((type_name, reason)) => LoweredType::Unchecked { type_name, reason },
                }
            }
            TSType::TSTypeOperatorType(op) => {
                if op.operator == TSTypeOperatorOperator::Readonly {
                    self.lower_ts_type(&op.type_annotation, depth + 1, visiting, shadowed)
                } else {
                    LoweredType::Unchecked {
                        type_name: "<type-operator>".into(),
                        reason: "keyof/unique type operators require type checker".into(),
                    }
                }
            }
            TSType::TSTypeReference(tr) => {
                let name = match &tr.type_name {
                    TSTypeName::IdentifierReference(id) => id.name.as_str(),
                    _ => {
                        return LoweredType::Unchecked {
                            type_name: "<qualified-type>".into(),
                            reason: "qualified/namespace type references are unchecked".into(),
                        };
                    }
                };
                if name == "const" {
                    return LoweredType::Ignore;
                }
                if shadowed.iter().any(|s| s == name) {
                    return LoweredType::Unchecked {
                        type_name: name.to_owned(),
                        reason: "generic type parameter or local type shadows outer scope".into(),
                    };
                }
                if (name == "Array" || name == "ReadonlyArray")
                    && let Some(args) = &tr.type_arguments
                    && args.params.len() == 1
                {
                    return match self.lower_ts_type(&args.params[0], depth + 1, visiting, shadowed)
                    {
                        LoweredType::Concrete(inner) => {
                            LoweredType::Concrete(CheckType::Array(Box::new(inner)))
                        }
                        LoweredType::Ignore => LoweredType::Unchecked {
                            type_name: format!("{name}<any>"),
                            reason: "array element type is any/unknown".into(),
                        },
                        u @ LoweredType::Unchecked { .. } => u,
                    };
                }
                if name == "Readonly"
                    && let Some(args) = &tr.type_arguments
                    && args.params.len() == 1
                {
                    return self.lower_ts_type(&args.params[0], depth + 1, visiting, shadowed);
                }
                if tr.type_arguments.is_some()
                    || self.generic_aliases.contains(name)
                    || self.generic_interfaces.contains(name)
                {
                    return LoweredType::Unchecked {
                        type_name: name.to_owned(),
                        reason: "generic types are unchecked without a full type checker".into(),
                    };
                }
                if !visiting.insert(name.to_owned()) {
                    return LoweredType::Unchecked {
                        type_name: name.to_owned(),
                        reason: "recursive type alias/interface is unchecked".into(),
                    };
                }
                // Top-level aliases/interfaces are resolved in module scope (`shadowed = &[]`).
                let res = if let Some(alias_ty) = self.aliases.get(name) {
                    self.lower_ts_type(alias_ty, depth + 1, visiting, &[])
                } else if let Some(ifaces) = self.interfaces.get(name) {
                    match self.lower_interface_group(ifaces, depth + 1, visiting) {
                        Ok(m) if !m.has_declared => LoweredType::Concrete(CheckType::NonNullish),
                        Ok(m) => LoweredType::Concrete(CheckType::Object(m.fields)),
                        Err((type_name, reason)) => LoweredType::Unchecked { type_name, reason },
                    }
                } else {
                    LoweredType::Unchecked {
                        type_name: name.to_owned(),
                        reason: "imported, built-in, or external type not declared in-file".into(),
                    }
                };
                visiting.remove(name);
                res
            }
            TSType::TSMappedType(_) => LoweredType::Unchecked {
                type_name: "<mapped>".into(),
                reason: "mapped types require full type checker".into(),
            },
            TSType::TSConditionalType(_) => LoweredType::Unchecked {
                type_name: "<conditional>".into(),
                reason: "conditional types require full type checker".into(),
            },
            TSType::TSIndexedAccessType(_) => LoweredType::Unchecked {
                type_name: "<indexed-access>".into(),
                reason: "indexed access types require full type checker".into(),
            },
            TSType::TSFunctionType(_) | TSType::TSConstructorType(_) => LoweredType::Unchecked {
                type_name: "<function>".into(),
                reason: "function signatures are unchecked at runtime".into(),
            },
            TSType::TSIntersectionType(_) => LoweredType::Unchecked {
                type_name: "<intersection>".into(),
                reason: "intersection types are unchecked".into(),
            },
            _ => LoweredType::Unchecked {
                type_name: "<complex>".into(),
                reason: "unsupported TypeScript type construct".into(),
            },
        }
    }

    fn lower_interface_group(
        &self,
        decls: &[&TSInterfaceDeclaration<'_>],
        depth: usize,
        visiting: &mut HashSet<String>,
    ) -> std::result::Result<MergedMembers, (String, String)> {
        if depth > MAX_TYPE_RESOLUTION_DEPTH {
            return Err((
                "<nested>".into(),
                "type resolution depth limit exceeded".into(),
            ));
        }
        let mut fields: Vec<CheckField> = Vec::new();
        let mut ignored: HashSet<String> = HashSet::new();
        let mut has_declared = false;

        for iface in decls {
            for heritage in &iface.extends {
                let TSTypeName::IdentifierReference(id) = &heritage.type_name else {
                    return Err((
                        iface.id.name.as_str().to_owned(),
                        "complex interface extends clause is unchecked".into(),
                    ));
                };
                let base_name = id.name.as_str();
                if heritage.type_arguments.is_some() || self.generic_interfaces.contains(base_name)
                {
                    return Err((
                        base_name.to_owned(),
                        "generic base interface is unchecked".into(),
                    ));
                }
                let Some(base_decls) = self.interfaces.get(base_name) else {
                    return Err((
                        base_name.to_owned(),
                        "extended base interface not declared in-file".into(),
                    ));
                };
                if !visiting.insert(base_name.to_owned()) {
                    return Err((
                        base_name.to_owned(),
                        "cyclic interface inheritance is unchecked".into(),
                    ));
                }
                let base_res = self.lower_interface_group(base_decls, depth + 1, visiting);
                visiting.remove(base_name);
                let base = base_res?;
                has_declared |= base.has_declared;
                for ign in base.ignored {
                    fields.retain(|e| e.name != ign);
                    ignored.insert(ign);
                }
                for f in base.fields {
                    ignored.remove(&f.name);
                    upsert_field(&mut fields, f);
                }
            }
            let own = self.lower_members(&iface.body.body, depth + 1, visiting, &[])?;
            has_declared |= own.has_declared;
            for ign in own.ignored {
                fields.retain(|e| e.name != ign);
                ignored.insert(ign);
            }
            for f in own.fields {
                ignored.remove(&f.name);
                upsert_field(&mut fields, f);
            }
        }
        if fields.len() > MAX_INLINE_OBJECT_FIELDS {
            return Err((
                "<object>".into(),
                "object shape exceeds inline boundary check field cap".into(),
            ));
        }
        Ok(MergedMembers {
            fields,
            ignored,
            has_declared,
        })
    }

    fn lower_members(
        &self,
        members: &[TSSignature<'_>],
        depth: usize,
        visiting: &mut HashSet<String>,
        shadowed: &[String],
    ) -> std::result::Result<MergedMembers, (String, String)> {
        if members.len() > MAX_INLINE_OBJECT_FIELDS {
            return Err((
                "<object>".into(),
                "object shape exceeds inline boundary check field cap".into(),
            ));
        }
        let mut fields = Vec::with_capacity(members.len());
        let mut ignored = HashSet::new();
        let has_declared = !members.is_empty();
        for sig in members {
            let TSSignature::TSPropertySignature(prop) = sig else {
                return Err((
                    "<object>".into(),
                    "index/call/method signatures in object types are unchecked".into(),
                ));
            };
            if prop.computed {
                return Err((
                    "<object>".into(),
                    "computed property keys in object types are unchecked".into(),
                ));
            }
            let name = match &prop.key {
                PropertyKey::StaticIdentifier(id) => id.name.as_str().to_owned(),
                PropertyKey::StringLiteral(s) => match s.value.as_str() {
                    Some(text) => text.to_owned(),
                    None => {
                        return Err((
                            "<utf16-key>".into(),
                            "non-UTF8 property key in object type".into(),
                        ));
                    }
                },
                _ => {
                    return Err((
                        "<object>".into(),
                        "non-string property key in object type".into(),
                    ));
                }
            };
            let Some(ann) = &prop.type_annotation else {
                return Err((name, "property lacks type annotation".into()));
            };
            match self.lower_ts_type(&ann.type_annotation, depth + 1, visiting, shadowed) {
                LoweredType::Concrete(ty) => {
                    ignored.remove(&name);
                    upsert_field(
                        &mut fields,
                        CheckField {
                            name,
                            ty,
                            optional: prop.optional,
                        },
                    );
                }
                LoweredType::Ignore => {
                    fields.retain(|e| e.name != name);
                    ignored.insert(name);
                }
                LoweredType::Unchecked { type_name, reason } => {
                    return Err((type_name, reason));
                }
            }
        }
        Ok(MergedMembers {
            fields,
            ignored,
            has_declared,
        })
    }
}

fn upsert_field(fields: &mut Vec<CheckField>, field: CheckField) {
    if let Some(existing) = fields.iter_mut().find(|e| e.name == field.name) {
        *existing = field;
    } else {
        fields.push(field);
    }
}

fn record_alias<'a>(
    decl: &'a TSTypeAliasDeclaration<'a>,
    aliases: &mut HashMap<String, &'a TSType<'a>>,
    generic_aliases: &mut HashSet<String>,
) {
    let name = decl.id.name.as_str().to_owned();
    if decl.type_parameters.is_some() {
        generic_aliases.insert(name);
    } else {
        aliases.insert(name, &decl.type_annotation);
    }
}

fn record_interface<'a>(
    decl: &'a TSInterfaceDeclaration<'a>,
    interfaces: &mut HashMap<String, Vec<&'a TSInterfaceDeclaration<'a>>>,
    generic_interfaces: &mut HashSet<String>,
) {
    let name = decl.id.name.as_str().to_owned();
    if decl.type_parameters.is_some() {
        generic_interfaces.insert(name);
    } else {
        interfaces.entry(name).or_default().push(decl);
    }
}

fn extract_exportable_expr<'a>(expr: &'a Expression<'a>) -> Option<ExportableFn<'a>> {
    match unwrap_parens_and_ts(expr) {
        Expression::ArrowFunctionExpression(af) => Some(ExportableFn::Arrow(af)),
        Expression::FunctionExpression(fe) => Some(ExportableFn::Function(fe)),
        _ => None,
    }
}

fn module_export_name(name: &ModuleExportName<'_>) -> String {
    match name {
        ModuleExportName::IdentifierName(i) => i.name.to_string(),
        ModuleExportName::IdentifierReference(i) => i.name.to_string(),
        ModuleExportName::StringLiteral(s) => s.value.display().to_string(),
    }
}

pub(crate) fn collect_local_type_names(stmts: &[Statement<'_>], out: &mut Vec<String>) {
    for stmt in stmts {
        match stmt {
            Statement::TSTypeAliasDeclaration(d) => out.push(d.id.name.as_str().to_owned()),
            Statement::TSInterfaceDeclaration(d) => out.push(d.id.name.as_str().to_owned()),
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::TSTypeAliasDeclaration(d) => out.push(d.id.name.as_str().to_owned()),
                Declaration::TSInterfaceDeclaration(d) => out.push(d.id.name.as_str().to_owned()),
                _ => {}
            },
            _ => {}
        }
    }
}

fn push_type_params(tp: Option<&TSTypeParameterDeclaration<'_>>, stack: &mut Vec<String>) {
    if let Some(params) = tp {
        for p in &params.params {
            stack.push(p.name.name.as_str().to_owned());
        }
    }
}

fn collect_shadows_stmts(
    stmts: &[Statement<'_>],
    record_local_decls: bool,
    stack: &mut Vec<String>,
    out: &mut HashMap<u32, Vec<String>>,
) {
    let saved = stack.len();
    if record_local_decls {
        collect_local_type_names(stmts, stack);
    }
    for stmt in stmts {
        collect_shadows_stmt(stmt, stack, out);
    }
    stack.truncate(saved);
}

fn collect_shadows_stmt(
    stmt: &Statement<'_>,
    stack: &mut Vec<String>,
    out: &mut HashMap<u32, Vec<String>>,
) {
    match stmt {
        Statement::BlockStatement(b) => collect_shadows_stmts(&b.body, true, stack, out),
        Statement::FunctionDeclaration(f) => collect_shadows_fn(f, stack, out),
        Statement::ClassDeclaration(c) => collect_shadows_class(c, stack, out),
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                collect_shadows_pattern(&d.id, stack, out);
                if let Some(init) = &d.init {
                    collect_shadows_expr(init, stack, out);
                }
            }
        }
        Statement::ExpressionStatement(e) => collect_shadows_expr(&e.expression, stack, out),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                collect_shadows_expr(arg, stack, out);
            }
        }
        Statement::ThrowStatement(t) => collect_shadows_expr(&t.argument, stack, out),
        Statement::IfStatement(i) => {
            collect_shadows_expr(&i.test, stack, out);
            collect_shadows_stmt(&i.consequent, stack, out);
            if let Some(alt) = &i.alternate {
                collect_shadows_stmt(alt, stack, out);
            }
        }
        Statement::WhileStatement(w) => {
            collect_shadows_expr(&w.test, stack, out);
            collect_shadows_stmt(&w.body, stack, out);
        }
        Statement::DoWhileStatement(w) => {
            collect_shadows_stmt(&w.body, stack, out);
            collect_shadows_expr(&w.test, stack, out);
        }
        Statement::ForStatement(f) => {
            if let Some(init) = &f.init {
                match init {
                    ForStatementInit::VariableDeclaration(v) => {
                        for d in &v.declarations {
                            collect_shadows_pattern(&d.id, stack, out);
                            if let Some(e) = &d.init {
                                collect_shadows_expr(e, stack, out);
                            }
                        }
                    }
                    other => {
                        if let Some(e) = other.as_expression() {
                            collect_shadows_expr(e, stack, out);
                        }
                    }
                }
            }
            if let Some(t) = &f.test {
                collect_shadows_expr(t, stack, out);
            }
            if let Some(u) = &f.update {
                collect_shadows_expr(u, stack, out);
            }
            collect_shadows_stmt(&f.body, stack, out);
        }
        Statement::ForInStatement(f) => {
            collect_shadows_expr(&f.right, stack, out);
            collect_shadows_stmt(&f.body, stack, out);
        }
        Statement::ForOfStatement(f) => {
            collect_shadows_expr(&f.right, stack, out);
            collect_shadows_stmt(&f.body, stack, out);
        }
        Statement::SwitchStatement(s) => {
            collect_shadows_expr(&s.discriminant, stack, out);
            for c in &s.cases {
                if let Some(t) = &c.test {
                    collect_shadows_expr(t, stack, out);
                }
                collect_shadows_stmts(&c.consequent, true, stack, out);
            }
        }
        Statement::TryStatement(t) => {
            collect_shadows_stmts(&t.block.body, true, stack, out);
            if let Some(h) = &t.handler {
                collect_shadows_stmts(&h.body.body, true, stack, out);
            }
            if let Some(f) = &t.finalizer {
                collect_shadows_stmts(&f.body, true, stack, out);
            }
        }
        Statement::LabeledStatement(l) => collect_shadows_stmt(&l.body, stack, out),
        Statement::ExportDeclaration(e) => match &e.declaration {
            Declaration::FunctionDeclaration(f) => collect_shadows_fn(f, stack, out),
            Declaration::ClassDeclaration(c) => collect_shadows_class(c, stack, out),
            Declaration::VariableDeclaration(v) => {
                for d in &v.declarations {
                    collect_shadows_pattern(&d.id, stack, out);
                    if let Some(init) = &d.init {
                        collect_shadows_expr(init, stack, out);
                    }
                }
            }
            Declaration::TSNamespaceDeclaration(m) => collect_shadows_ns(m, stack, out),
            _ => {}
        },
        Statement::ExportDefaultDeclaration(e) => match &e.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                collect_shadows_fn(f, stack, out);
            }
            ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                collect_shadows_class(c, stack, out);
            }
            other => {
                if let Some(expr) = other.as_expression() {
                    collect_shadows_expr(expr, stack, out);
                }
            }
        },
        Statement::TSNamespaceDeclaration(m) => collect_shadows_ns(m, stack, out),
        _ => {}
    }
}

fn collect_shadows_ns(
    ns: &TSNamespaceDeclaration<'_>,
    stack: &mut Vec<String>,
    out: &mut HashMap<u32, Vec<String>>,
) {
    match &ns.body {
        TSNamespaceDeclarationBody::TSNamespaceDeclaration(inner) => {
            collect_shadows_ns(inner, stack, out);
        }
        TSNamespaceDeclarationBody::TSModuleBlock(block) => {
            collect_shadows_stmts(&block.body, true, stack, out);
        }
    }
}

fn collect_shadows_fn(
    f: &Function<'_>,
    stack: &mut Vec<String>,
    out: &mut HashMap<u32, Vec<String>>,
) {
    let saved = stack.len();
    push_type_params(f.type_parameters.as_deref(), stack);
    if !stack.is_empty() {
        out.insert(f.span.start, stack.clone());
    }
    collect_shadows_params(&f.params, stack, out);
    if let Some(body) = &f.body {
        collect_shadows_stmts(&body.statements, true, stack, out);
    }
    stack.truncate(saved);
}

fn collect_shadows_arrow(
    af: &ArrowFunctionExpression<'_>,
    stack: &mut Vec<String>,
    out: &mut HashMap<u32, Vec<String>>,
) {
    let saved = stack.len();
    push_type_params(af.type_parameters.as_deref(), stack);
    if !stack.is_empty() {
        out.insert(af.span.start, stack.clone());
    }
    collect_shadows_params(&af.params, stack, out);
    match &af.body {
        ArrowFunctionBody::FunctionBody(body) => {
            collect_shadows_stmts(&body.statements, true, stack, out);
        }
        expr => collect_shadows_expr(expr.to_expression(), stack, out),
    }
    stack.truncate(saved);
}

fn collect_shadows_class(
    c: &Class<'_>,
    stack: &mut Vec<String>,
    out: &mut HashMap<u32, Vec<String>>,
) {
    if let Some(h) = &c.heritage {
        collect_shadows_expr(&h.expression, stack, out);
    }
    let saved = stack.len();
    push_type_params(c.type_parameters.as_deref(), stack);
    if !stack.is_empty() {
        out.insert(c.span.start, stack.clone());
    }
    for el in &c.body.body {
        match el {
            ClassElement::MethodDefinition(m) => {
                if let Some(e) = m.key.as_expression() {
                    collect_shadows_expr(e, stack, out);
                }
                collect_shadows_fn(&m.value, stack, out);
            }
            ClassElement::PropertyDefinition(p) => {
                if let Some(e) = p.key.as_expression() {
                    collect_shadows_expr(e, stack, out);
                }
                if let Some(v) = &p.value {
                    collect_shadows_expr(v, stack, out);
                }
            }
            ClassElement::AccessorProperty(p) => {
                if let Some(e) = p.key.as_expression() {
                    collect_shadows_expr(e, stack, out);
                }
                if let Some(v) = &p.value {
                    collect_shadows_expr(v, stack, out);
                }
            }
            ClassElement::StaticBlock(b) => collect_shadows_stmts(&b.body, true, stack, out),
            ClassElement::TSIndexSignature(_) => {}
        }
    }
    stack.truncate(saved);
}

fn collect_shadows_params(
    params: &FormalParameters<'_>,
    stack: &mut Vec<String>,
    out: &mut HashMap<u32, Vec<String>>,
) {
    for p in &params.items {
        collect_shadows_pattern(&p.pattern, stack, out);
        if let Some(init) = &p.initializer {
            collect_shadows_expr(init, stack, out);
        }
    }
    if let Some(rest) = &params.rest {
        collect_shadows_pattern(&rest.rest.argument, stack, out);
    }
}

fn collect_shadows_pattern(
    pat: &BindingPattern<'_>,
    stack: &mut Vec<String>,
    out: &mut HashMap<u32, Vec<String>>,
) {
    match pat {
        BindingPattern::BindingIdentifier(_) => {}
        BindingPattern::AssignmentPattern(p) => {
            collect_shadows_pattern(&p.left, stack, out);
            collect_shadows_expr(&p.right, stack, out);
        }
        BindingPattern::ArrayPattern(p) => {
            for el in p.elements.iter().flatten() {
                collect_shadows_pattern(el, stack, out);
            }
            if let Some(r) = &p.rest {
                collect_shadows_pattern(&r.argument, stack, out);
            }
        }
        BindingPattern::ObjectPattern(p) => {
            for prop in &p.properties {
                if let Some(e) = prop.key.as_expression() {
                    collect_shadows_expr(e, stack, out);
                }
                collect_shadows_pattern(&prop.value, stack, out);
            }
            if let Some(r) = &p.rest {
                collect_shadows_pattern(&r.argument, stack, out);
            }
        }
    }
}

fn collect_shadows_expr(
    expr: &Expression<'_>,
    stack: &mut Vec<String>,
    out: &mut HashMap<u32, Vec<String>>,
) {
    match expr {
        Expression::FunctionExpression(f) => collect_shadows_fn(f, stack, out),
        Expression::ArrowFunctionExpression(af) => collect_shadows_arrow(af, stack, out),
        Expression::ClassExpression(c) => collect_shadows_class(c, stack, out),
        Expression::ParenthesizedExpression(e) => collect_shadows_expr(&e.expression, stack, out),
        Expression::TSAsExpression(e) => collect_shadows_expr(&e.expression, stack, out),
        Expression::TSSatisfiesExpression(e) => collect_shadows_expr(&e.expression, stack, out),
        Expression::TSTypeAssertion(e) => collect_shadows_expr(&e.expression, stack, out),
        Expression::TSNonNullExpression(e) => collect_shadows_expr(&e.expression, stack, out),
        Expression::TSInstantiationExpression(e) => collect_shadows_expr(&e.expression, stack, out),
        Expression::UnaryExpression(e) => collect_shadows_expr(&e.argument, stack, out),
        Expression::BinaryExpression(e) => {
            collect_shadows_expr(&e.left, stack, out);
            collect_shadows_expr(&e.right, stack, out);
        }
        Expression::LogicalExpression(e) => {
            collect_shadows_expr(&e.left, stack, out);
            collect_shadows_expr(&e.right, stack, out);
        }
        Expression::ConditionalExpression(e) => {
            collect_shadows_expr(&e.test, stack, out);
            collect_shadows_expr(&e.consequent, stack, out);
            collect_shadows_expr(&e.alternate, stack, out);
        }
        Expression::SequenceExpression(e) => {
            for item in &e.expressions {
                collect_shadows_expr(item, stack, out);
            }
        }
        Expression::AssignmentExpression(e) => collect_shadows_expr(&e.right, stack, out),
        Expression::AwaitExpression(e) => collect_shadows_expr(&e.argument, stack, out),
        Expression::YieldExpression(e) => {
            if let Some(arg) = &e.argument {
                collect_shadows_expr(arg, stack, out);
            }
        }
        Expression::StaticMemberExpression(e) => collect_shadows_expr(&e.object, stack, out),
        Expression::ComputedMemberExpression(e) => {
            collect_shadows_expr(&e.object, stack, out);
            collect_shadows_expr(&e.expression, stack, out);
        }
        Expression::PrivateFieldExpression(e) => collect_shadows_expr(&e.object, stack, out),
        Expression::CallExpression(e) => {
            collect_shadows_expr(&e.callee, stack, out);
            for a in &e.arguments {
                match a {
                    Argument::SpreadElement(s) => collect_shadows_expr(&s.argument, stack, out),
                    other => collect_shadows_expr(other.to_expression(), stack, out),
                }
            }
        }
        Expression::NewExpression(e) => {
            collect_shadows_expr(&e.callee, stack, out);
            for a in &e.arguments {
                match a {
                    Argument::SpreadElement(s) => collect_shadows_expr(&s.argument, stack, out),
                    other => collect_shadows_expr(other.to_expression(), stack, out),
                }
            }
        }
        Expression::ChainExpression(e) => match &e.expression {
            ChainElement::CallExpression(c) => {
                collect_shadows_expr(&c.callee, stack, out);
                for a in &c.arguments {
                    match a {
                        Argument::SpreadElement(s) => collect_shadows_expr(&s.argument, stack, out),
                        other => collect_shadows_expr(other.to_expression(), stack, out),
                    }
                }
            }
            ChainElement::StaticMemberExpression(m) => collect_shadows_expr(&m.object, stack, out),
            ChainElement::ComputedMemberExpression(m) => {
                collect_shadows_expr(&m.object, stack, out);
                collect_shadows_expr(&m.expression, stack, out);
            }
            ChainElement::PrivateFieldExpression(m) => collect_shadows_expr(&m.object, stack, out),
            ChainElement::TSNonNullExpression(n) => collect_shadows_expr(&n.expression, stack, out),
        },
        Expression::ObjectExpression(o) => {
            for prop in &o.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(p) => {
                        if let Some(k) = p.key.as_expression() {
                            collect_shadows_expr(k, stack, out);
                        }
                        collect_shadows_expr(&p.value, stack, out);
                    }
                    ObjectPropertyKind::SpreadProperty(s) => {
                        collect_shadows_expr(&s.argument, stack, out);
                    }
                }
            }
        }
        Expression::ArrayExpression(a) => {
            for el in &a.elements {
                match el {
                    ArrayExpressionElement::SpreadElement(s) => {
                        collect_shadows_expr(&s.argument, stack, out);
                    }
                    ArrayExpressionElement::Elision(_) => {}
                    other => collect_shadows_expr(other.to_expression(), stack, out),
                }
            }
        }
        Expression::TemplateLiteral(t) => {
            for e in &t.expressions {
                collect_shadows_expr(e, stack, out);
            }
        }
        Expression::TaggedTemplateExpression(t) => {
            collect_shadows_expr(&t.tag, stack, out);
            for e in &t.quasi.expressions {
                collect_shadows_expr(e, stack, out);
            }
        }
        Expression::ImportExpression(i) => collect_shadows_expr(&i.source, stack, out),
        Expression::JSXElement(el) => collect_shadows_jsx_el(el, stack, out),
        Expression::JSXFragment(fr) => collect_shadows_jsx_children(&fr.children, stack, out),
        _ => {}
    }
}

fn collect_shadows_jsx_el(
    el: &JSXElement<'_>,
    stack: &mut Vec<String>,
    out: &mut HashMap<u32, Vec<String>>,
) {
    for attr in &el.opening_element.attributes {
        match attr {
            JSXAttributeItem::Attribute(a) => match &a.value {
                Some(JSXAttributeValue::ExpressionContainer(c)) => {
                    if let Some(e) = c.expression.as_expression() {
                        collect_shadows_expr(e, stack, out);
                    }
                }
                Some(JSXAttributeValue::Element(inner)) => collect_shadows_jsx_el(inner, stack, out),
                Some(JSXAttributeValue::Fragment(f)) => {
                    collect_shadows_jsx_children(&f.children, stack, out);
                }
                _ => {}
            },
            JSXAttributeItem::SpreadAttribute(s) => collect_shadows_expr(&s.argument, stack, out),
        }
    }
    collect_shadows_jsx_children(&el.children, stack, out);
}

fn collect_shadows_jsx_children(
    children: &[JSXChild<'_>],
    stack: &mut Vec<String>,
    out: &mut HashMap<u32, Vec<String>>,
) {
    for ch in children {
        match ch {
            JSXChild::ExpressionContainer(c) => {
                if let Some(e) = c.expression.as_expression() {
                    collect_shadows_expr(e, stack, out);
                }
            }
            JSXChild::Element(e) => collect_shadows_jsx_el(e, stack, out),
            JSXChild::Fragment(f) => collect_shadows_jsx_children(&f.children, stack, out),
            JSXChild::Spread(s) => collect_shadows_expr(&s.expression, stack, out),
            JSXChild::Text(_) => {}
        }
    }
}

pub(crate) fn is_empty_literal_idiom(expr: &Expression<'_>) -> bool {
    match unwrap_parens_and_ts(expr) {
        Expression::ObjectExpression(o) => o.properties.is_empty(),
        Expression::ArrayExpression(a) => a.elements.is_empty(),
        _ => false,
    }
}

pub(crate) fn is_trust_boundary_expr(expr: &Expression<'_>) -> bool {
    matches!(
        unwrap_parens_and_ts(expr),
        Expression::CallExpression(_)
            | Expression::AwaitExpression(_)
            | Expression::ChainExpression(_)
    )
}

/// Returns `true` if `expr` has any outer `TSNonNullExpression`, `TSAsExpression`, or
/// `TSTypeAssertion` wrapper (traversing through parentheses and non-checked TS wrappers).
pub(crate) fn has_checked_ts_wrapper(mut expr: &Expression<'_>) -> bool {
    loop {
        match expr {
            Expression::TSNonNullExpression(_)
            | Expression::TSAsExpression(_)
            | Expression::TSTypeAssertion(_) => return true,
            Expression::ParenthesizedExpression(e) => expr = &e.expression,
            Expression::TSSatisfiesExpression(e) => expr = &e.expression,
            Expression::TSInstantiationExpression(e) => expr = &e.expression,
            _ => return false,
        }
    }
}

pub(crate) fn exceeds_inline_depth(ty: &CheckType, depth: usize) -> bool {
    if depth > MAX_INLINE_CHECK_DEPTH {
        return true;
    }
    match ty {
        CheckType::Array(inner) => exceeds_inline_depth(inner, depth + 1),
        CheckType::Tuple(elems) | CheckType::Union(elems) => {
            elems.iter().any(|e| exceeds_inline_depth(e, depth + 1))
        }
        CheckType::Object(fields) => fields
            .iter()
            .any(|f| exceeds_inline_depth(&f.ty, depth + 1)),
        _ => false,
    }
}

pub(crate) fn describe_type(ty: &CheckType) -> String {
    match ty {
        CheckType::String => "string".into(),
        CheckType::Number => "number".into(),
        CheckType::Boolean => "boolean".into(),
        CheckType::Null => "null".into(),
        CheckType::Undefined => "undefined".into(),
        CheckType::NonNullish => "{}".into(),
        CheckType::BigInt => "bigint".into(),
        CheckType::Symbol => "symbol".into(),
        CheckType::LiteralString(s) => format!("{s:?}"),
        CheckType::LiteralNumber(n) => format!("{n}"),
        CheckType::LiteralBool(b) => format!("{b}"),
        CheckType::Array(inner) => format!("{}[]", describe_type(inner)),
        CheckType::Tuple(elems) => {
            let parts: Vec<String> = elems.iter().map(describe_type).collect();
            format!("[{}]", parts.join(", "))
        }
        CheckType::Object(_) => "object".into(),
        CheckType::Union(arms) => {
            let parts: Vec<String> = arms.iter().map(describe_type).collect();
            parts.join(" | ")
        }
    }
}
