//! Static file linking with isolated module scopes and live getter-backed bindings.
//!
//! @ref LLP 0003#3-compiler-lowering-for-full-es2024--typescript-ibex-compile — static modules and standalone exports

use std::{
    collections::{HashMap, HashSet},
    path::{Path, PathBuf},
};

use oxc_allocator::Allocator;
use oxc_ast::{AstKind, ast::*};
use oxc_parser::Parser;
use oxc_semantic::{SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, SourceType, Span};

use crate::{CompileError, CompileOptions, Result, compile_source, syntax};

/// Compile an entry file and its relative static imports. Package resolution,
/// dynamic import, and cyclic module evaluation require a host module loader.
pub fn compile_file(path: &Path, options: &CompileOptions) -> Result<Vec<u8>> {
    let mut graph = Graph::default();
    let entry = graph.load(path, options.is_typescript)?;
    let source = if graph.files.len() == 1 && graph.files[entry].dependencies.is_empty() {
        graph.files[entry].source.clone()
    } else {
        graph.link()?
    };
    compile_source(
        &source,
        &CompileOptions {
            is_typescript: false,
            filename: path.to_string_lossy().into_owned(),
        },
    )
}

#[derive(Default)]
struct Graph {
    files: Vec<File>,
    ids: HashMap<PathBuf, usize>,
    visiting: HashSet<PathBuf>,
}
struct File {
    path: PathBuf,
    source: String,
    dependencies: HashMap<String, usize>,
}

fn io_error(path: &Path, error: impl std::fmt::Display) -> CompileError {
    CompileError::new(format!("{}: {error}", path.display()))
}

impl Graph {
    fn load(&mut self, path: &Path, typescript: bool) -> Result<usize> {
        let path = path.canonicalize().map_err(|e| io_error(path, e))?;
        if self.visiting.contains(&path) {
            return Err(io_error(
                &path,
                "cyclic static imports require a host module loader",
            ));
        }
        if let Some(&id) = self.ids.get(&path) {
            return Ok(id);
        }
        self.visiting.insert(path.clone());
        let source = std::fs::read_to_string(&path).map_err(|e| io_error(&path, e))?;
        let ty = SourceType::from_path(&path)
            .unwrap_or_default()
            .with_module(true);
        let ty = if typescript {
            ty.with_typescript(true)
        } else {
            ty
        };
        let source = syntax::normalize(&source, ty, &path.to_string_lossy())
            .map_err(|e| io_error(&path, e))?;
        let allocator = Allocator::default();
        let parsed = Parser::new(&allocator, &source, SourceType::mjs()).parse();
        if !parsed.diagnostics.is_empty() {
            return Err(io_error(&path, format!("{:?}", parsed.diagnostics)));
        }
        let mut dependencies = HashMap::new();
        for statement in &parsed.program.body {
            let specifier = match statement {
                Statement::ImportDeclaration(d) => Some(&d.source),
                Statement::ExportFromDeclaration(d) => Some(&d.source),
                Statement::ExportAllDeclaration(d) => Some(&d.source),
                _ => None,
            };
            if let Some(specifier) = specifier {
                let specifier = specifier.value.display().to_string();
                if !specifier.starts_with('.') {
                    return Err(io_error(
                        &path,
                        format!("package import {specifier:?} requires a host module resolver"),
                    ));
                }
                let base = path.parent().unwrap().join(&specifier);
                let resolved = resolve(&base)
                    .ok_or_else(|| io_error(&path, format!("cannot resolve {specifier:?}")))?;
                let id = self.load(&resolved, false)?;
                dependencies.insert(specifier, id);
            }
        }
        let id = self.files.len();
        self.ids.insert(path.clone(), id);
        self.visiting.remove(&path);
        self.files.push(File {
            path,
            source,
            dependencies,
        });
        Ok(id)
    }

    fn link(&self) -> Result<String> {
        let meta = self
            .files
            .iter()
            .enumerate()
            .map(|(id, file)| analyze_module(file, id))
            .collect::<Result<Vec<_>>>()?;
        validate_graph(&self.files, &meta)?;
        let all = self
            .files
            .iter()
            .map(|f| f.source.as_str())
            .collect::<String>();
        let p = syntax::prefix(&all, "module");
        let mut output = String::new();
        for id in 0..self.files.len() {
            output.push_str(&format!("const {p}{id}={{}};\n"));
        }
        for (id, file) in self.files.iter().enumerate() {
            let star_bindings = resolved_star_exports(&meta, id);
            output.push_str(&link_file(file, id, &p, &star_bindings)?);
        }
        Ok(output)
    }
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
    star_exports: Vec<usize>,
    imports_to_check: Vec<(usize, String)>,
    indirects_to_check: Vec<(usize, String)>,
}

fn analyze_module(file: &File, id: usize) -> Result<ModuleMeta> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, &file.source, SourceType::mjs()).parse();
    if !parsed.diagnostics.is_empty() {
        return Err(io_error(&file.path, format!("{:?}", parsed.diagnostics)));
    }
    let built = SemanticBuilder::new()
        .with_build_nodes(true)
        .with_check_syntax_error(true)
        .build(&parsed.program);
    if !built.diagnostics.is_empty() {
        return Err(io_error(&file.path, format!("{:?}", built.diagnostics)));
    }
    let semantic = built.semantic;
    let mut meta = ModuleMeta::default();
    let mut local_imports = HashMap::<SymbolId, ExportEntry>::new();
    let mut root_symbols = HashMap::<String, SymbolId>::new();
    for symbol in semantic.scoping().symbol_ids() {
        if semantic.scoping().symbol_scope_id(symbol) == semantic.scoping().root_scope_id() {
            root_symbols.insert(
                semantic.scoping().symbol_name(symbol).to_string(),
                symbol,
            );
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
    for statement in &parsed.program.body {
        if let Statement::ImportDeclaration(d) = statement {
            let dep = file.dependencies[&d.source.value.display().to_string()];
            for specifier in d.specifiers.iter().flatten() {
                match specifier {
                    ImportDeclarationSpecifier::ImportSpecifier(s) => {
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
    for statement in &parsed.program.body {
        match statement {
            Statement::ExportDeclaration(d) => {
                let span = d.declaration.span();
                for symbol in semantic.scoping().symbol_ids() {
                    let s = semantic.scoping().symbol_span(symbol);
                    if semantic.scoping().symbol_scope_id(symbol)
                        == semantic.scoping().root_scope_id()
                        && s.start >= span.start
                        && s.end <= span.end
                    {
                        let name = semantic.scoping().symbol_name(symbol).to_string();
                        insert_export(&mut meta, name.clone(), ExportEntry::Local(id, name))?;
                    }
                }
            }
            Statement::ExportNamedDeclaration(d) => {
                for s in &d.specifiers {
                    let local = export_name(&s.local);
                    let exported = export_name(&s.exported);
                    let Some(&symbol) = root_symbols.get(&local) else {
                        return Err(io_error(
                            &file.path,
                            format!("SyntaxError: export {local:?} is not defined"),
                        ));
                    };
                    let entry = local_imports
                        .get(&symbol)
                        .cloned()
                        .unwrap_or(ExportEntry::Local(id, local));
                    insert_export(&mut meta, exported, entry)?;
                }
            }
            Statement::ExportDefaultDeclaration(_) => {
                insert_export(
                    &mut meta,
                    "default".into(),
                    ExportEntry::Local(id, "default".into()),
                )?;
            }
            Statement::ExportFromDeclaration(d) => {
                let dep = file.dependencies[&d.source.value.display().to_string()];
                for s in &d.specifiers {
                    let local = export_name(&s.local);
                    let exported = export_name(&s.exported);
                    meta.indirects_to_check.push((dep, local.clone()));
                    insert_export(&mut meta, exported, ExportEntry::Indirect(dep, local))?;
                }
            }
            Statement::ExportAllDeclaration(d) => {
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
            && let Some(&dep) = modules[id]
                .star_exports
                .iter()
                .find(|&&dep| matches!(resolve_export(modules, dep, &name), Resolution::Resolved(_)))
        {
            out.push((name, dep));
        }
    }
    out
}

fn validate_graph(files: &[File], modules: &[ModuleMeta]) -> Result<()> {
    for (id, meta) in modules.iter().enumerate() {
        for (dep, imported) in meta
            .imports_to_check
            .iter()
            .chain(meta.indirects_to_check.iter())
        {
            match resolve_export(modules, *dep, imported) {
                Resolution::Resolved(_) => {}
                Resolution::NotFound => {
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

fn resolve(path: &Path) -> Option<PathBuf> {
    if path.is_file() {
        return Some(path.into());
    }
    for extension in ["js", "mjs", "ts", "tsx"] {
        let candidate = path.with_extension(extension);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    for name in ["index.js", "index.mjs", "index.ts"] {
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

fn link_file(
    file: &File,
    id: usize,
    p: &str,
    star_bindings: &[(String, usize)],
) -> Result<String> {
    let source = &file.source;
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, SourceType::mjs()).parse();
    let built = SemanticBuilder::new()
        .with_build_nodes(true)
        .with_check_syntax_error(true)
        .build(&parsed.program);
    if !built.diagnostics.is_empty() {
        return Err(io_error(&file.path, format!("{:?}", built.diagnostics)));
    }
    let semantic = built.semantic;
    let mut imports = HashMap::<SymbolId, String>::new();
    let mut edits = Vec::new();
    let mut exports = Vec::<(String, String)>::new();
    let statements = parsed
        .program
        .body
        .iter()
        .filter(|s| matches!(s, Statement::ImportDeclaration(_)))
        .chain(
            parsed
                .program
                .body
                .iter()
                .filter(|s| !matches!(s, Statement::ImportDeclaration(_))),
        );
    for statement in statements {
        match statement {
            Statement::ImportDeclaration(d) => {
                let dep = file.dependencies[&d.source.value.display().to_string()];
                for specifier in d.specifiers.iter().flatten() {
                    let (binding, value) = match specifier {
                        ImportDeclarationSpecifier::ImportSpecifier(s) => (
                            &s.local,
                            format!("{p}{dep}[{}]", syntax::quote(&export_name(&s.imported))),
                        ),
                        ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                            (&s.local, format!("{p}{dep}.default"))
                        }
                        ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                            (&s.local, format!("{p}{dep}"))
                        }
                    };
                    imports.insert(binding.symbol_id.get().unwrap(), value);
                }
                edits.push((d.span, String::new()));
            }
            Statement::ExportDeclaration(d) => {
                let span = d.declaration.span();
                edits.push((Span::new(d.span.start, span.start), String::new()));
                for symbol in semantic.scoping().symbol_ids() {
                    let s = semantic.scoping().symbol_span(symbol);
                    if semantic.scoping().symbol_scope_id(symbol)
                        == semantic.scoping().root_scope_id()
                        && s.start >= span.start
                        && s.end <= span.end
                    {
                        let name = semantic.scoping().symbol_name(symbol).to_string();
                        exports.push((name.clone(), name));
                    }
                }
            }
            Statement::ExportNamedDeclaration(d) => {
                for s in &d.specifiers {
                    let local = export_name(&s.local);
                    let value = semantic
                        .scoping()
                        .symbol_ids()
                        .find(|&s| {
                            semantic.scoping().symbol_scope_id(s)
                                == semantic.scoping().root_scope_id()
                                && semantic.scoping().symbol_name(s) == local
                        })
                        .and_then(|s| imports.get(&s))
                        .cloned()
                        .unwrap_or(local);
                    exports.push((export_name(&s.exported), value));
                }
                edits.push((d.span, String::new()));
            }
            Statement::ExportDefaultDeclaration(d) => {
                let declaration = d.declaration.span();
                let name = match &d.declaration {
                    ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                        f.id.as_ref().map(|i| i.name.to_string())
                    }
                    ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                        c.id.as_ref().map(|i| i.name.to_string())
                    }
                    _ => None,
                };
                if let Some(name) = name {
                    edits.push((Span::new(d.span.start, declaration.start), String::new()));
                    exports.push(("default".into(), name));
                } else {
                    let name = format!("{p}default_{id}");
                    edits.push((
                        Span::new(d.span.start, declaration.start),
                        format!("const {name}="),
                    ));
                    edits.push((Span::new(declaration.end, declaration.end), ";".into()));
                    exports.push(("default".into(), name));
                }
            }
            Statement::ExportFromDeclaration(d) => {
                let dep = file.dependencies[&d.source.value.display().to_string()];
                for s in &d.specifiers {
                    exports.push((
                        export_name(&s.exported),
                        format!("{p}{dep}[{}]", syntax::quote(&export_name(&s.local))),
                    ));
                }
                edits.push((d.span, String::new()));
            }
            Statement::ExportAllDeclaration(d) => {
                let dep = file.dependencies[&d.source.value.display().to_string()];
                if let Some(name) = &d.exported {
                    exports.push((export_name(name), format!("{p}{dep}")));
                }
                edits.push((d.span, String::new()));
            }
            _ => {}
        }
    }
    for node in semantic.nodes().iter() {
        let AstKind::IdentifierReference(reference) = node.kind() else {
            continue;
        };
        let Some(value) = reference
            .reference_id
            .get()
            .and_then(|r| semantic.scoping().get_reference(r).symbol_id())
            .and_then(|s| imports.get(&s))
        else {
            continue;
        };
        let parent = semantic.nodes().parent_kind(node.id());
        let value = match parent {
            AstKind::ObjectProperty(o) if o.shorthand => format!("{}:{value}", reference.name),
            AstKind::CallExpression(c) if c.callee.span() == reference.span => {
                format!("(0,{value})")
            }
            _ => value.clone(),
        };
        edits.push((reference.span, value));
    }
    let stars = star_bindings
        .iter()
        .map(|(key, dep)| {
            let quoted = syntax::quote(key);
            format!(
                "Object.defineProperty({p}{id},{quoted},{{enumerable:true,get:function(){{return {p}{dep}[{quoted}];}}}});"
            )
        })
        .collect::<String>();
    let descriptors=exports.into_iter().map(|(key,value)|format!("Object.defineProperty({p}{id},{},{{enumerable:true,get:function(){{return {value};}}}});",syntax::quote(&key))).collect::<String>();
    Ok(format!(
        "(function(){{{descriptors}{stars}\n{}\n}})();\n",
        syntax::replace(source, &edits)
    ))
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
}
