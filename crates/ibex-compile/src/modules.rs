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
            output.push_str(&link_file(file, id, &p)?);
        }
        Ok(output)
    }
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

fn link_file(file: &File, id: usize, p: &str) -> Result<String> {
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
    let mut stars = String::new();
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
                } else {
                    stars.push_str(&format!("Object.keys({p}{dep}).forEach(function(key){{if(key!==\"default\"&&!Object.hasOwn({p}{id},key))Object.defineProperty({p}{id},key,{{enumerable:true,get:function(){{return {p}{dep}[key];}}}});}});"));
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
