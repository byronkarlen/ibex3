//! Export resolution, static ESM graph validation, `"sideEffects": false` whole-module
//! pruning, and per-node `ModulePlan` construction for [`crate::resolver`].
//!
//! @ref LLP 0006.004#5-scaling-past-the-65k-ibc-index-ceiling--whole-module-pruning — whole-module dead-code elimination

use std::collections::{HashMap, HashSet, VecDeque};

use oxc_ast::ast::*;
use oxc_semantic::{Semantic, SymbolId};
use oxc_span::GetSpan;

use crate::{
    CompileError, Result,
    modules_bundle::filename_to_url,
    resolver::{ModuleFormat, Node},
    scope::{CjsDepKind, ImportTarget, ModuleExport, ModulePlan},
};

#[derive(Clone, Debug, Eq, PartialEq)]
enum ExpEntry {
    Local(usize, String),
    Namespace(usize),
    Indirect(usize, String),
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum ResBinding {
    Local(usize, String),
    Namespace(usize),
    Dynamic(usize),
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum ResOutcome {
    Resolved(ResBinding),
    Ambiguous,
    NotFound,
}

#[derive(Default)]
pub(crate) struct ModMeta {
    exports: HashMap<String, ExpEntry>,
    type_exports: HashMap<String, ExpEntry>,
    star_exports: Vec<usize>,
    imports_to_check: Vec<(usize, String)>,
    indirects_to_check: Vec<(usize, String)>,
    bare_imports: Vec<usize>,
    namespace_imports: Vec<usize>,
}

impl ModMeta {
    pub(crate) fn remap(&mut self, map: &HashMap<usize, usize>) {
        self.exports.retain(|_, e| match e {
            ExpEntry::Local(m, _) | ExpEntry::Namespace(m) | ExpEntry::Indirect(m, _) => {
                map.contains_key(m)
            }
        });
        for e in self.exports.values_mut() {
            match e {
                ExpEntry::Local(m, _) | ExpEntry::Namespace(m) | ExpEntry::Indirect(m, _) => {
                    *m = map[m];
                }
            }
        }
        self.star_exports.retain(|d| map.contains_key(d));
        for d in &mut self.star_exports {
            *d = map[d];
        }
    }
}

fn export_name(name: &ModuleExportName<'_>) -> String {
    match name {
        ModuleExportName::IdentifierName(i) => i.name.to_string(),
        ModuleExportName::IdentifierReference(i) => i.name.to_string(),
        ModuleExportName::StringLiteral(s) => s.value.display().to_string(),
    }
}

fn is_value_decl(decl: &Declaration<'_>) -> bool {
    match decl {
        Declaration::VariableDeclaration(d) => !d.declare,
        Declaration::FunctionDeclaration(f) => f.body.is_some(),
        Declaration::ClassDeclaration(c) => !c.declare,
        Declaration::TSEnumDeclaration(e) => !e.declare,
        Declaration::TSNamespaceDeclaration(m) => !m.declare,
        _ => false,
    }
}

fn decl_root_symbols(decl: &Declaration<'_>, semantic: &Semantic<'_>) -> Vec<(String, SymbolId)> {
    if !is_value_decl(decl) {
        return Vec::new();
    }
    let span = decl.span();
    let root = semantic.scoping().root_scope_id();
    let mut out = Vec::new();
    for symbol in semantic.scoping().symbol_ids() {
        let s = semantic.scoping().symbol_span(symbol);
        if semantic.scoping().symbol_scope_id(symbol) == root
            && s.start >= span.start
            && s.end <= span.end
        {
            out.push((semantic.scoping().symbol_name(symbol).to_string(), symbol));
        }
    }
    out
}

pub(crate) fn analyze_node_meta(node: &Node<'_>, id: usize) -> Result<ModMeta> {
    let mut meta = ModMeta::default();
    if matches!(
        node.format,
        ModuleFormat::Json | ModuleFormat::Text | ModuleFormat::Bytes
    ) {
        meta.exports
            .insert("default".into(), ExpEntry::Local(id, "default".into()));
        return Ok(meta);
    }
    if node.format != ModuleFormat::Esm {
        return Ok(meta);
    }
    let program = node.program.unwrap();
    let semantic = node.semantic.as_ref().unwrap();
    let mut local_imports = HashMap::<SymbolId, ExpEntry>::new();
    let mut root_symbols = HashMap::<String, SymbolId>::new();
    for symbol in semantic.scoping().symbol_ids() {
        if semantic.scoping().symbol_scope_id(symbol) == semantic.scoping().root_scope_id() {
            root_symbols.insert(semantic.scoping().symbol_name(symbol).to_string(), symbol);
        }
    }
    for stmt in &program.body {
        if let Statement::ImportDeclaration(d) = stmt {
            if d.import_kind.is_type() {
                continue;
            }
            let dep = node.dependencies[&d.source.value.display().to_string()];
            if d.specifiers.as_ref().is_none_or(|s| s.is_empty()) {
                meta.bare_imports.push(dep);
                continue;
            }
            for spec in d.specifiers.iter().flatten() {
                match spec {
                    ImportDeclarationSpecifier::ImportSpecifier(s) => {
                        if s.import_kind.is_type() {
                            continue;
                        }
                        let imported = export_name(&s.imported);
                        meta.imports_to_check.push((dep, imported.clone()));
                        local_imports.insert(
                            s.local.symbol_id.get().unwrap(),
                            ExpEntry::Indirect(dep, imported),
                        );
                    }
                    ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                        meta.imports_to_check.push((dep, "default".into()));
                        local_imports.insert(
                            s.local.symbol_id.get().unwrap(),
                            ExpEntry::Indirect(dep, "default".into()),
                        );
                    }
                    ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                        meta.namespace_imports.push(dep);
                        local_imports
                            .insert(s.local.symbol_id.get().unwrap(), ExpEntry::Namespace(dep));
                    }
                }
            }
        }
    }
    for stmt in &program.body {
        match stmt {
            Statement::ExportDeclaration(d) => {
                let syms = decl_root_symbols(&d.declaration, semantic);
                if syms.is_empty() {
                    if let Declaration::TSTypeAliasDeclaration(t) = &d.declaration {
                        meta.type_exports.insert(
                            t.id.name.to_string(),
                            ExpEntry::Local(id, t.id.name.to_string()),
                        );
                    } else if let Declaration::TSInterfaceDeclaration(i) = &d.declaration {
                        meta.type_exports.insert(
                            i.id.name.to_string(),
                            ExpEntry::Local(id, i.id.name.to_string()),
                        );
                    }
                } else {
                    for (name, _) in syms {
                        if meta
                            .exports
                            .insert(name.clone(), ExpEntry::Local(id, name.clone()))
                            .is_some()
                        {
                            return Err(CompileError::new(format!(
                                "{}: SyntaxError: duplicate export {name:?}",
                                node.id
                            )));
                        }
                    }
                }
            }
            Statement::ExportNamedDeclaration(d) => {
                for s in &d.specifiers {
                    let local = export_name(&s.local);
                    let exported = export_name(&s.exported);
                    if d.export_kind.is_type() || s.export_kind.is_type() {
                        meta.type_exports
                            .insert(exported, ExpEntry::Local(id, local));
                        continue;
                    }
                    let Some(&sym) = root_symbols.get(&local) else {
                        return Err(CompileError::new(format!(
                            "{}: SyntaxError: export {local:?} is not defined",
                            node.id
                        )));
                    };
                    if semantic.scoping().symbol_flags(sym).is_type()
                        && !semantic.scoping().symbol_flags(sym).is_value()
                    {
                        meta.type_exports
                            .insert(exported, ExpEntry::Local(id, local));
                        continue;
                    }
                    let entry = local_imports
                        .get(&sym)
                        .cloned()
                        .unwrap_or(ExpEntry::Local(id, local));
                    if meta.exports.insert(exported.clone(), entry).is_some() {
                        return Err(CompileError::new(format!(
                            "{}: SyntaxError: duplicate export {exported:?}",
                            node.id
                        )));
                    }
                }
            }
            Statement::ExportDefaultDeclaration(d) => {
                if matches!(
                    d.declaration,
                    ExportDefaultDeclarationKind::TSInterfaceDeclaration(_)
                ) {
                    meta.type_exports
                        .insert("default".into(), ExpEntry::Local(id, "default".into()));
                    continue;
                }
                if meta
                    .exports
                    .insert("default".into(), ExpEntry::Local(id, "default".into()))
                    .is_some()
                {
                    return Err(CompileError::new(format!(
                        "{}: SyntaxError: duplicate default export",
                        node.id
                    )));
                }
            }
            Statement::ExportFromDeclaration(d) => {
                if d.export_kind.is_type() {
                    continue;
                }
                let dep = node.dependencies[&d.source.value.display().to_string()];
                for s in &d.specifiers {
                    let local = export_name(&s.local);
                    let exported = export_name(&s.exported);
                    if s.export_kind.is_type() {
                        meta.type_exports
                            .insert(exported, ExpEntry::Indirect(dep, local));
                        continue;
                    }
                    meta.indirects_to_check.push((dep, local.clone()));
                    if meta
                        .exports
                        .insert(exported.clone(), ExpEntry::Indirect(dep, local))
                        .is_some()
                    {
                        return Err(CompileError::new(format!(
                            "{}: SyntaxError: duplicate export {exported:?}",
                            node.id
                        )));
                    }
                }
            }
            Statement::ExportAllDeclaration(d) => {
                if d.export_kind.is_type() {
                    continue;
                }
                let dep = node.dependencies[&d.source.value.display().to_string()];
                if let Some(name) = &d.exported {
                    meta.exports
                        .insert(export_name(name), ExpEntry::Namespace(dep));
                } else {
                    meta.star_exports.push(dep);
                }
            }
            _ => {}
        }
    }
    Ok(meta)
}

fn resolve_export(meta: &[ModMeta], formats: &[ModuleFormat], id: usize, name: &str) -> ResOutcome {
    let mut seen = HashSet::new();
    resolve_export_seen(meta, formats, id, name, &mut seen)
}

fn resolve_export_seen(
    meta: &[ModMeta],
    formats: &[ModuleFormat],
    id: usize,
    name: &str,
    seen: &mut HashSet<(usize, String)>,
) -> ResOutcome {
    if !seen.insert((id, name.to_string())) {
        return ResOutcome::NotFound;
    }
    if matches!(formats[id], ModuleFormat::Cjs | ModuleFormat::VirtualCap) {
        return ResOutcome::Resolved(ResBinding::Dynamic(id));
    }
    if let Some(entry) = meta[id].exports.get(name) {
        return match entry {
            ExpEntry::Local(m, local) => ResOutcome::Resolved(ResBinding::Local(*m, local.clone())),
            ExpEntry::Namespace(m) => ResOutcome::Resolved(ResBinding::Namespace(*m)),
            ExpEntry::Indirect(dep, remote) => {
                resolve_export_seen(meta, formats, *dep, remote, seen)
            }
        };
    }
    if name == "default" {
        return ResOutcome::NotFound;
    }
    let mut star: Option<ResBinding> = None;
    for &dep in &meta[id].star_exports {
        match resolve_export_seen(meta, formats, dep, name, seen) {
            ResOutcome::NotFound => {}
            ResOutcome::Ambiguous => return ResOutcome::Ambiguous,
            ResOutcome::Resolved(b) => {
                if let Some(existing) = &star {
                    if *existing != b {
                        return ResOutcome::Ambiguous;
                    }
                } else {
                    star = Some(b);
                }
            }
        }
    }
    star.map_or(ResOutcome::NotFound, ResOutcome::Resolved)
}

fn resolve_type_export(meta: &[ModMeta], formats: &[ModuleFormat], id: usize, name: &str) -> bool {
    let mut seen = HashSet::new();
    resolve_type_export_seen(meta, formats, id, name, &mut seen)
}

fn resolve_type_export_seen(
    meta: &[ModMeta],
    formats: &[ModuleFormat],
    id: usize,
    name: &str,
    seen: &mut HashSet<(usize, String)>,
) -> bool {
    if !seen.insert((id, name.to_string())) {
        return false;
    }
    if let Some(entry) = meta[id].type_exports.get(name) {
        return match entry {
            ExpEntry::Local(_, _) | ExpEntry::Namespace(_) => true,
            ExpEntry::Indirect(dep, remote) => {
                matches!(
                    resolve_export(meta, formats, *dep, remote),
                    ResOutcome::Resolved(_)
                ) || resolve_type_export_seen(meta, formats, *dep, remote, seen)
            }
        };
    }
    if let Some(ExpEntry::Indirect(dep, remote)) = meta[id].exports.get(name)
        && resolve_type_export_seen(meta, formats, *dep, remote, seen)
    {
        return true;
    }
    if name == "default" {
        return false;
    }
    meta[id]
        .star_exports
        .iter()
        .any(|&dep| resolve_type_export_seen(meta, formats, dep, name, seen))
}

pub(crate) fn validate_esm_graph(nodes: &[Node<'_>], meta: &[ModMeta]) -> Result<()> {
    let formats: Vec<ModuleFormat> = nodes.iter().map(|n| n.format).collect();
    for (id, m) in meta.iter().enumerate() {
        for (dep, imported) in m.imports_to_check.iter().chain(m.indirects_to_check.iter()) {
            match resolve_export(meta, &formats, *dep, imported) {
                ResOutcome::Resolved(_) => {}
                ResOutcome::NotFound => {
                    if resolve_type_export(meta, &formats, *dep, imported) {
                        continue;
                    }
                    return Err(CompileError::new(format!(
                        "{}: SyntaxError: module {:?} does not provide an export named {imported:?}",
                        nodes[id].id, nodes[*dep].id
                    )));
                }
                ResOutcome::Ambiguous => {
                    return Err(CompileError::new(format!(
                        "{}: SyntaxError: module {:?} has ambiguous star export {imported:?}",
                        nodes[id].id, nodes[*dep].id
                    )));
                }
            }
        }
    }
    Ok(())
}

/// Whole-module dead-code elimination (`LLP 0006.004`):
/// Reachable modules + modules with `side_effects: true` are preserved; unused re-exported
/// modules marked `side_effects: false` are pruned cleanly.
pub(crate) fn compute_live_modules(
    nodes: &[Node<'_>],
    meta: &[ModMeta],
    entry_idx: usize,
    return_entry_ns: bool,
) -> (HashSet<usize>, HashMap<usize, HashSet<String>>) {
    let formats: Vec<ModuleFormat> = nodes.iter().map(|n| n.format).collect();
    let mut live_mods = HashSet::<usize>::new();
    let mut live_all_exports = HashSet::<usize>::new();
    let mut live_named_exports = HashMap::<usize, HashSet<String>>::new();
    let mut mod_queue = VecDeque::<usize>::new();
    let mut exp_queue = VecDeque::<(usize, String)>::new();

    let mark_mod = |id: usize, live_mods: &mut HashSet<usize>, q: &mut VecDeque<usize>| {
        if live_mods.insert(id) {
            q.push_back(id);
        }
    };
    let mark_all = |id: usize,
                    live_mods: &mut HashSet<usize>,
                    live_all: &mut HashSet<usize>,
                    mq: &mut VecDeque<usize>,
                    eq: &mut VecDeque<(usize, String)>| {
        mark_mod(id, live_mods, mq);
        if live_all.insert(id) {
            for k in meta[id].exports.keys() {
                eq.push_back((id, k.clone()));
            }
            for &dep in &meta[id].star_exports {
                for k in exported_names(meta, dep) {
                    if k != "default" {
                        eq.push_back((id, k));
                    }
                }
            }
        }
    };

    if return_entry_ns {
        mark_all(
            entry_idx,
            &mut live_mods,
            &mut live_all_exports,
            &mut mod_queue,
            &mut exp_queue,
        );
    } else {
        mark_mod(entry_idx, &mut live_mods, &mut mod_queue);
    }

    loop {
        let mut progressed = false;
        while let Some(id) = mod_queue.pop_front() {
            progressed = true;
            let node = &nodes[id];
            if let Some(rt) = node.jsx_runtime_mod {
                mark_all(
                    rt,
                    &mut live_mods,
                    &mut live_all_exports,
                    &mut mod_queue,
                    &mut exp_queue,
                );
            }
            for &(cap_id, _) in node.injected_globals.values() {
                mark_mod(cap_id, &mut live_mods, &mut mod_queue);
            }
            for &dep in node.cjs_requires.values() {
                mark_all(
                    dep,
                    &mut live_mods,
                    &mut live_all_exports,
                    &mut mod_queue,
                    &mut exp_queue,
                );
            }
            for &dep in node.dynamic_imports.values() {
                mark_all(
                    dep,
                    &mut live_mods,
                    &mut live_all_exports,
                    &mut mod_queue,
                    &mut exp_queue,
                );
            }
            for &dep in &meta[id].bare_imports {
                if nodes[dep].side_effects {
                    mark_mod(dep, &mut live_mods, &mut mod_queue);
                }
            }
            for &dep in &meta[id].namespace_imports {
                mark_all(
                    dep,
                    &mut live_mods,
                    &mut live_all_exports,
                    &mut mod_queue,
                    &mut exp_queue,
                );
            }
            for (dep, imported) in &meta[id].imports_to_check {
                if nodes[*dep].side_effects {
                    mark_mod(*dep, &mut live_mods, &mut mod_queue);
                }
                exp_queue.push_back((*dep, imported.clone()));
            }
            for &dep in &node.static_dep_order {
                if nodes[dep].side_effects {
                    mark_mod(dep, &mut live_mods, &mut mod_queue);
                }
            }
            if live_all_exports.contains(&id) {
                for &dep in &meta[id].star_exports {
                    mark_all(
                        dep,
                        &mut live_mods,
                        &mut live_all_exports,
                        &mut mod_queue,
                        &mut exp_queue,
                    );
                }
            }
        }

        while let Some((id, name)) = exp_queue.pop_front() {
            if !live_named_exports
                .entry(id)
                .or_default()
                .insert(name.clone())
            {
                continue;
            }
            progressed = true;
            mark_mod(id, &mut live_mods, &mut mod_queue);
            if let Some(entry) = meta[id].exports.get(&name) {
                match entry {
                    ExpEntry::Local(_, _) => {}
                    ExpEntry::Namespace(dep) => {
                        mark_all(
                            *dep,
                            &mut live_mods,
                            &mut live_all_exports,
                            &mut mod_queue,
                            &mut exp_queue,
                        );
                    }
                    ExpEntry::Indirect(dep, remote) => {
                        exp_queue.push_back((*dep, remote.clone()));
                    }
                }
            } else if name != "default" {
                for &dep in &meta[id].star_exports {
                    if matches!(
                        resolve_export(meta, &formats, dep, &name),
                        ResOutcome::Resolved(_)
                    ) {
                        exp_queue.push_back((dep, name.clone()));
                    }
                }
            }
        }
        if !progressed {
            break;
        }
    }

    (live_mods, live_named_exports)
}

fn exported_names(meta: &[ModMeta], id: usize) -> Vec<String> {
    let mut names = HashSet::new();
    for k in meta[id].exports.keys() {
        names.insert(k.clone());
    }
    for &dep in &meta[id].star_exports {
        for k in exported_names(meta, dep) {
            if k != "default" {
                names.insert(k);
            }
        }
    }
    let mut list: Vec<String> = names.into_iter().collect();
    list.sort();
    list
}

pub(crate) fn resolved_star_exports(
    meta: &[ModMeta],
    id: usize,
    formats: &[ModuleFormat],
) -> Vec<(String, usize)> {
    let mut out = Vec::new();
    for name in exported_names(meta, id) {
        if meta[id].exports.contains_key(&name) {
            continue;
        }
        if let ResOutcome::Resolved(_) = resolve_export(meta, formats, id, &name)
            && let Some(&dep) = meta[id].star_exports.iter().find(|&&dep| {
                matches!(
                    resolve_export(meta, formats, dep, &name),
                    ResOutcome::Resolved(_)
                )
            })
        {
            out.push((name, dep));
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn build_node_plan(
    node: &Node<'_>,
    id: usize,
    num_modules: usize,
    meta: &[ModMeta],
    formats: &[ModuleFormat],
    star_bindings: &[(String, usize)],
    is_async_table: &[bool],
    shared_args_state: bool,
    _live_exports: &HashMap<usize, HashSet<String>>,
) -> Result<ModulePlan> {
    if node.format == ModuleFormat::Cjs {
        let mut cjs_reqs = HashMap::new();
        for (&span, &dep) in &node.cjs_requires {
            let kind = match formats[dep] {
                ModuleFormat::Cjs => CjsDepKind::Cjs,
                ModuleFormat::Json | ModuleFormat::Text | ModuleFormat::Bytes => {
                    CjsDepKind::AssetDefault
                }
                ModuleFormat::Esm | ModuleFormat::VirtualCap => CjsDepKind::EsmNamespace,
            };
            cjs_reqs.insert(span, (dep, kind));
        }
        let static_deps = node
            .static_dep_order
            .iter()
            .map(|&dep| (dep, is_async_table[dep]))
            .collect();
        return Ok(ModulePlan {
            mod_id: id,
            num_modules,
            module_url: filename_to_url(&node.id),
            imports: HashMap::new(),
            exports: Vec::new(),
            static_deps,
            dynamic_imports: HashMap::new(),
            is_async: false,
            shared_args_state,
            is_cjs: true,
            cjs_requires: cjs_reqs,
            jsx_runtime_mod: node.jsx_runtime_mod,
            injected_globals: node.injected_globals.clone(),
        });
    }

    let program = node.program.unwrap();
    let semantic = node.semantic.as_ref().unwrap();
    let root = semantic.scoping().root_scope_id();
    let mut root_symbols = HashMap::<String, SymbolId>::new();
    for sym in semantic.scoping().symbol_ids() {
        if semantic.scoping().symbol_scope_id(sym) == root {
            root_symbols.insert(semantic.scoping().symbol_name(sym).to_string(), sym);
        }
    }

    let mut imports = HashMap::<SymbolId, ImportTarget>::new();
    let mut elided_type_imports = HashSet::<SymbolId>::new();
    let mut exports = Vec::<ModuleExport>::new();

    for stmt in &program.body {
        let Statement::ImportDeclaration(d) = stmt else {
            continue;
        };
        if d.import_kind.is_type() {
            continue;
        }
        let Some(&dep) = node.dependencies.get(&d.source.value.display().to_string()) else {
            continue;
        };
        for spec in d.specifiers.iter().flatten() {
            match spec {
                ImportDeclarationSpecifier::ImportSpecifier(s) => {
                    if s.import_kind.is_type() {
                        continue;
                    }
                    let remote_name = export_name(&s.imported);
                    let local_sym = s.local.symbol_id.get().unwrap();
                    if formats[dep] == ModuleFormat::Cjs {
                        imports.insert(
                            local_sym,
                            ImportTarget::CjsNamed {
                                dep_mod: dep,
                                prop_name: remote_name,
                            },
                        );
                        continue;
                    }
                    if formats[dep] == ModuleFormat::VirtualCap {
                        imports.insert(
                            local_sym,
                            ImportTarget::Named {
                                dep_mod: dep,
                                remote_name,
                            },
                        );
                        continue;
                    }
                    if !matches!(
                        resolve_export(meta, formats, dep, &remote_name),
                        ResOutcome::Resolved(_)
                    ) {
                        elided_type_imports.insert(local_sym);
                        continue;
                    }
                    imports.insert(
                        local_sym,
                        ImportTarget::Named {
                            dep_mod: dep,
                            remote_name,
                        },
                    );
                }
                ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                    let local_sym = s.local.symbol_id.get().unwrap();
                    match formats[dep] {
                        ModuleFormat::Cjs => {
                            imports.insert(local_sym, ImportTarget::CjsDefault { dep_mod: dep });
                        }
                        ModuleFormat::VirtualCap => {
                            imports.insert(
                                local_sym,
                                ImportTarget::VirtualCapDefault { dep_mod: dep },
                            );
                        }
                        _ => {
                            if !matches!(
                                resolve_export(meta, formats, dep, "default"),
                                ResOutcome::Resolved(_)
                            ) {
                                elided_type_imports.insert(local_sym);
                                continue;
                            }
                            imports.insert(
                                local_sym,
                                ImportTarget::Named {
                                    dep_mod: dep,
                                    remote_name: "default".into(),
                                },
                            );
                        }
                    }
                }
                ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                    imports.insert(
                        s.local.symbol_id.get().unwrap(),
                        ImportTarget::Namespace { dep_mod: dep },
                    );
                }
            }
        }
    }

    for stmt in &program.body {
        match stmt {
            Statement::ExportDeclaration(d) => {
                for (name, sym) in decl_root_symbols(&d.declaration, semantic) {
                    exports.push(ModuleExport::Local {
                        exported_name: name,
                        symbol: sym,
                    });
                }
            }
            Statement::ExportNamedDeclaration(d) => {
                if d.export_kind.is_type() {
                    continue;
                }
                for s in &d.specifiers {
                    if s.export_kind.is_type() {
                        continue;
                    }
                    let local = export_name(&s.local);
                    let exported_name = export_name(&s.exported);
                    let sym = root_symbols[&local];
                    if elided_type_imports.contains(&sym)
                        || (semantic.scoping().symbol_flags(sym).is_type()
                            && !semantic.scoping().symbol_flags(sym).is_value())
                    {
                        continue;
                    }
                    if let Some(target) = imports.get(&sym) {
                        match target {
                            ImportTarget::Named {
                                dep_mod,
                                remote_name,
                            } => exports.push(ModuleExport::Indirect {
                                exported_name,
                                dep_mod: *dep_mod,
                                remote_name: remote_name.clone(),
                            }),
                            ImportTarget::Namespace { dep_mod } => {
                                exports.push(ModuleExport::Namespace {
                                    exported_name,
                                    dep_mod: *dep_mod,
                                })
                            }
                            ImportTarget::CjsDefault { dep_mod } => {
                                exports.push(ModuleExport::CjsDefault {
                                    exported_name,
                                    dep_mod: *dep_mod,
                                })
                            }
                            ImportTarget::CjsNamed { dep_mod, prop_name } => {
                                exports.push(ModuleExport::CjsNamed {
                                    exported_name,
                                    dep_mod: *dep_mod,
                                    prop_name: prop_name.clone(),
                                })
                            }
                            ImportTarget::VirtualCapDefault { dep_mod } => {
                                exports.push(ModuleExport::Namespace {
                                    exported_name,
                                    dep_mod: *dep_mod,
                                })
                            }
                        }
                    } else {
                        exports.push(ModuleExport::Local {
                            exported_name,
                            symbol: sym,
                        });
                    }
                }
            }
            Statement::ExportDefaultDeclaration(d) => {
                if matches!(
                    d.declaration,
                    ExportDefaultDeclarationKind::TSInterfaceDeclaration(_)
                ) {
                    continue;
                }
                let local_sym = match &d.declaration {
                    ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                        f.id.as_ref().and_then(|i| i.symbol_id.get())
                    }
                    ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                        c.id.as_ref().and_then(|i| i.symbol_id.get())
                    }
                    _ => None,
                };
                if let Some(symbol) = local_sym {
                    exports.push(ModuleExport::Local {
                        exported_name: "default".into(),
                        symbol,
                    });
                } else {
                    exports.push(ModuleExport::DefaultExpr);
                }
            }
            Statement::ExportFromDeclaration(d) => {
                if d.export_kind.is_type() {
                    continue;
                }
                let Some(&dep_mod) = node.dependencies.get(&d.source.value.display().to_string())
                else {
                    continue;
                };
                for s in &d.specifiers {
                    if s.export_kind.is_type() {
                        continue;
                    }
                    let remote_name = export_name(&s.local);
                    if formats[dep_mod] == ModuleFormat::Cjs {
                        if remote_name == "default" {
                            exports.push(ModuleExport::CjsDefault {
                                exported_name: export_name(&s.exported),
                                dep_mod,
                            });
                        } else {
                            exports.push(ModuleExport::CjsNamed {
                                exported_name: export_name(&s.exported),
                                dep_mod,
                                prop_name: remote_name,
                            });
                        }
                        continue;
                    }
                    if !matches!(
                        resolve_export(meta, formats, dep_mod, &remote_name),
                        ResOutcome::Resolved(_)
                    ) {
                        continue;
                    }
                    exports.push(ModuleExport::Indirect {
                        exported_name: export_name(&s.exported),
                        dep_mod,
                        remote_name,
                    });
                }
            }
            Statement::ExportAllDeclaration(d) => {
                if d.export_kind.is_type() {
                    continue;
                }
                let Some(&dep_mod) = node.dependencies.get(&d.source.value.display().to_string())
                else {
                    continue;
                };
                if let Some(name) = &d.exported {
                    exports.push(ModuleExport::Namespace {
                        exported_name: export_name(name),
                        dep_mod,
                    });
                }
            }
            _ => {}
        }
    }

    for (key, dep_mod) in star_bindings {
        exports.push(ModuleExport::Indirect {
            exported_name: key.clone(),
            dep_mod: *dep_mod,
            remote_name: key.clone(),
        });
    }

    let static_deps = node
        .static_dep_order
        .iter()
        .map(|&dep| (dep, is_async_table[dep]))
        .collect();

    Ok(ModulePlan {
        mod_id: id,
        num_modules,
        module_url: filename_to_url(&node.id),
        imports,
        exports,
        static_deps,
        dynamic_imports: node.dynamic_imports.clone(),
        is_async: is_async_table[id],
        shared_args_state,
        is_cjs: false,
        cjs_requires: HashMap::new(),
        jsx_runtime_mod: node.jsx_runtime_mod,
        injected_globals: node.injected_globals.clone(),
    })
}
