//! In-memory virtual ESM module workspace implementing [`ibex_compile::ModuleResolver`]
//! with zero disk I/O, strict workspace confinement, deterministic extension resolution,
//! Merkle digesting, and Oxc export signature summaries (`LLP 0016.001`).
//!
//! Explicitly NOT a guest VFS (`rules/NOT-DOING.md`): guest code cannot write files, probe the
//! host filesystem, or resolve bare / `node:*` specifiers.
//!
//! @ref LLP 0016.001#24-in-memory-virtual-module-workspace-cratesibex-agentsrcworkspacers-cratesibex-compilesrcresolverrs — AgentWorkspace over ModuleResolver

use crate::replay::sha256_hex;
use ibex_compile::{
    ImportKind, ModuleFormat, ModuleResolver, ResolveError, ResolveRequest, ResolvedModule,
    extract_module_dts,
};
use oxc_allocator::Allocator;
use oxc_ast::ast::{Declaration, Statement};
use oxc_parser::Parser;
use oxc_span::SourceType;
use std::collections::BTreeMap;
use std::sync::Arc;

pub const DEFAULT_MAX_WORKSPACE_MODULES: usize = 128;
pub const DEFAULT_MAX_WORKSPACE_BYTES: usize = 4 * 1024 * 1024;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkspaceModule {
    pub path: String,
    pub source: Arc<str>,
    pub sha256: String,
}

/// Bounded in-memory virtual module workspace for multi-file TypeScript/JavaScript turns.
#[derive(Clone, Debug)]
pub struct AgentWorkspace {
    modules: BTreeMap<String, WorkspaceModule>,
    total_bytes: usize,
    max_modules: usize,
    max_total_bytes: usize,
}

impl Default for AgentWorkspace {
    fn default() -> Self {
        Self::new(DEFAULT_MAX_WORKSPACE_MODULES, DEFAULT_MAX_WORKSPACE_BYTES)
    }
}

impl AgentWorkspace {
    pub fn new(max_modules: usize, max_total_bytes: usize) -> Self {
        Self {
            modules: BTreeMap::new(),
            total_bytes: 0,
            max_modules: max_modules.max(1),
            max_total_bytes: max_total_bytes.max(1024),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.modules.is_empty()
    }

    pub fn len(&self) -> usize {
        self.modules.len()
    }

    pub fn total_bytes(&self) -> usize {
        self.total_bytes
    }

    /// Normalize a workspace module path to canonical `./a/b.ts` form, rejecting empty paths,
    /// absolute host paths, NUL bytes, Windows separators, and `..` traversal outside workspace root.
    pub fn normalize_path(raw: &str) -> Result<String, String> {
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed.contains('\0') || trimmed.contains('\\') {
            return Err(format!("invalid workspace module path '{raw}'"));
        }
        if trimmed.starts_with('/') {
            return Err(format!(
                "workspace path '{raw}' must be relative (e.g. './util.ts'), not absolute"
            ));
        }
        let mut parts: Vec<&str> = Vec::new();
        for seg in trimmed.split('/') {
            match seg {
                "" | "." => continue,
                ".." => {
                    if parts.pop().is_none() {
                        return Err(format!(
                            "workspace path '{raw}' escapes workspace root via '..'"
                        ));
                    }
                }
                s => parts.push(s),
            }
        }
        if parts.is_empty() {
            return Err(format!("workspace path '{raw}' resolves to empty path"));
        }
        Ok(format!("./{}", parts.join("/")))
    }

    /// Insert or replace an in-memory module at `path`.
    pub fn put_module(
        &mut self,
        path: &str,
        source: impl Into<String>,
    ) -> Result<String, String> {
        let norm = Self::normalize_path(path)?;
        let src_string = source.into();
        let old_len = self.modules.get(&norm).map(|m| m.source.len()).unwrap_or(0);
        let is_new = !self.modules.contains_key(&norm);
        if is_new && self.modules.len() >= self.max_modules {
            return Err(format!(
                "workspace module limit exceeded (max {})",
                self.max_modules
            ));
        }
        let next_total = self
            .total_bytes
            .saturating_sub(old_len)
            .saturating_add(src_string.len());
        if next_total > self.max_total_bytes {
            return Err(format!(
                "workspace byte limit exceeded ({next_total} > {} bytes)",
                self.max_total_bytes
            ));
        }
        let digest = sha256_hex(src_string.as_bytes());
        self.total_bytes = next_total;
        self.modules.insert(
            norm.clone(),
            WorkspaceModule {
                path: norm.clone(),
                source: Arc::from(src_string.into_boxed_str()),
                sha256: digest,
            },
        );
        Ok(norm)
    }

    /// Remove a module from the workspace.
    pub fn remove_module(&mut self, path: &str) -> Result<bool, String> {
        let norm = Self::normalize_path(path)?;
        if let Some(prev) = self.modules.remove(&norm) {
            self.total_bytes = self.total_bytes.saturating_sub(prev.source.len());
            Ok(true)
        } else {
            Ok(false)
        }
    }

    pub fn get(&self, path: &str) -> Option<&WorkspaceModule> {
        let norm = Self::normalize_path(path).ok()?;
        self.modules.get(&norm)
    }

    pub fn paths(&self) -> Vec<String> {
        self.modules.keys().cloned().collect()
    }

    pub fn modules(&self) -> impl Iterator<Item = &WorkspaceModule> {
        self.modules.values()
    }

    /// Deterministic Merkle digest over all module paths and contents.
    pub fn merkle_digest(&self) -> String {
        if self.modules.is_empty() {
            return "empty".to_owned();
        }
        let mut buf = String::new();
        for (p, m) in &self.modules {
            buf.push_str(p);
            buf.push('=');
            buf.push_str(&m.sha256);
            buf.push('\n');
        }
        sha256_hex(buf.as_bytes())
    }

    /// Resolve a relative specifier `spec` imported from `importer_id` strictly within this workspace.
    pub fn resolve_specifier(
        &self,
        spec: &str,
        importer_id: Option<&str>,
    ) -> Result<&WorkspaceModule, String> {
        let available = self.format_available_hint();
        if !spec.starts_with("./") && !spec.starts_with("../") {
            return Err(format!(
                "bare or host specifier '{spec}' is disallowed in ibex3 workspace (available modules: {available})"
            ));
        }
        let base_dir = importer_id
            .and_then(|imp| Self::normalize_path(imp).ok())
            .and_then(|norm| norm.rsplit_once('/').map(|(d, _)| d.to_owned()))
            .unwrap_or_else(|| ".".to_owned());
        let joined = format!("{base_dir}/{spec}");
        let norm = Self::normalize_path(&joined).map_err(|e| format!("{e} (available: {available})"))?;

        if let Some(m) = self.modules.get(&norm) {
            return Ok(m);
        }
        // Map `.js` import specifier to `.ts` file (standard TypeScript NodeNext/ESM convention).
        if let Some(stem) = norm.strip_suffix(".js") {
            let ts_cand = format!("{stem}.ts");
            if let Some(m) = self.modules.get(&ts_cand) {
                return Ok(m);
            }
        }
        // Extensionless candidate probing: error loudly on ambiguity instead of arbitrary order.
        let candidates = [
            format!("{norm}.ts"),
            format!("{norm}.js"),
            format!("{norm}/index.ts"),
            format!("{norm}/index.js"),
        ];
        let mut hits: Vec<&WorkspaceModule> = Vec::new();
        for cand in &candidates {
            if let Some(m) = self.modules.get(cand) {
                hits.push(m);
            }
        }
        match hits.len() {
            1 => Ok(hits[0]),
            0 => Err(format!(
                "workspace module '{spec}' (resolved '{norm}') not found; available modules: {available}"
            )),
            _ => {
                let names: Vec<&str> = hits.iter().map(|m| m.path.as_str()).collect();
                Err(format!(
                    "ambiguous extensionless import '{spec}' matches multiple modules: [{}]; specify explicit extension",
                    names.join(", ")
                ))
            }
        }
    }

    fn format_available_hint(&self) -> String {
        if self.modules.is_empty() {
            return "[]".to_owned();
        }
        let listed: Vec<&str> = self.modules.keys().take(16).map(String::as_str).collect();
        if self.modules.len() > 16 {
            format!("[{}, ... (+{} more)]", listed.join(", "), self.modules.len() - 16)
        } else {
            format!("[{}]", listed.join(", "))
        }
    }

    /// Emit rich per-module export signatures extracted via Oxc span-slicing (valid comment
    /// reference block avoiding invalid TS2436 ambient `declare module "./path.ts"` syntax).
    ///
    /// @ref LLP 0017.003#21-shared-zero-crate-oxc-span-slicing-export-summarizer-ibex-compilesrcdtsrs-ibex3c-workspacers — workspace rich signature emission
    pub fn emit_export_summaries(&self, max_bytes: usize) -> String {
        if self.modules.is_empty() {
            return String::new();
        }
        let mut out = String::from(
            "// Workspace modules (import via static ESM `import ... from \"./path.ts\"`):\n",
        );
        for (path, m) in &self.modules {
            let block = match extract_module_dts(&m.source, path, None) {
                Ok(ex) if !ex.dts.trim().is_empty() => {
                    let mut b = format!("//   {path}:\n");
                    for line in ex.dts.split(['\n', '\r', '\u{2028}', '\u{2029}']) {
                        if !line.trim().is_empty() {
                            b.push_str("//     ");
                            b.push_str(line);
                            b.push('\n');
                        }
                    }
                    b
                }
                _ => {
                    let exports = extract_module_exports(
                        &m.source,
                        path.ends_with(".ts") || path.ends_with(".tsx"),
                    );
                    if exports.is_empty() {
                        format!("//   {path} (no static exports)\n")
                    } else {
                        format!("//   {path}: exports [{}]\n", exports.join(", "))
                    }
                }
            };
            if out.len().saturating_add(block.len()) > max_bytes {
                out.push_str("//   ... (workspace summary truncated)\n");
                break;
            }
            out.push_str(&block);
        }
        out
    }

    /// Return exported `async` function names for a relative workspace specifier (used by
    /// `LLP 0017.002` pre-flight missing-`await` check).
    pub fn async_exports_for(&self, spec: &str, importer_id: Option<&str>) -> Vec<String> {
        let Ok(m) = self.resolve_specifier(spec, importer_id) else {
            return Vec::new();
        };
        extract_module_dts(&m.source, &m.path, None)
            .map(|ex| ex.async_export_names)
            .unwrap_or_default()
    }

    /// Snapshot module contents as `(path, source)` map (for `ReplayBundle`).
    pub fn to_source_map(&self) -> BTreeMap<String, String> {
        self.modules
            .iter()
            .map(|(k, v)| (k.clone(), v.source.to_string()))
            .collect()
    }
}

/// Extract exported binding names from a workspace module via Oxc's parser (zero execution).
pub fn extract_module_exports(source: &str, is_typescript: bool) -> Vec<String> {
    if ibex_compile::limits::check_source_limits(
        source,
        "<workspace>",
        &ibex_compile::CompileLimits::default(),
    )
    .is_err()
    {
        return Vec::new();
    }
    let allocator = Allocator::default();
    let st = if is_typescript {
        SourceType::ts().with_module(true)
    } else {
        SourceType::mjs()
    };
    let parsed = Parser::new(&allocator, source, st).parse();
    let mut names = Vec::new();
    for stmt in &parsed.program.body {
        match stmt {
            Statement::ExportDeclaration(d) => match &d.declaration {
                Declaration::VariableDeclaration(v) => {
                    for dec in &v.declarations {
                        collect_pat_names(&dec.id, &mut names);
                    }
                }
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        names.push(format!("{}()", id.name));
                    }
                }
                Declaration::ClassDeclaration(c) => {
                    if let Some(id) = &c.id {
                        names.push(format!("class {}", id.name));
                    }
                }
                _ => {}
            },
            Statement::ExportNamedDeclaration(d) => {
                for spec in &d.specifiers {
                    if !spec.export_kind.is_type() {
                        names.push(spec.exported.name().to_string());
                    }
                }
            }
            Statement::ExportDefaultDeclaration(_) => {
                names.push("default".to_owned());
            }
            _ => {}
        }
    }
    names
}

fn collect_pat_names(pat: &oxc_ast::ast::BindingPattern<'_>, out: &mut Vec<String>) {
    use oxc_ast::ast::BindingPattern;
    match pat {
        BindingPattern::BindingIdentifier(id) => out.push(id.name.to_string()),
        BindingPattern::ObjectPattern(o) => {
            for prop in &o.properties {
                collect_pat_names(&prop.value, out);
            }
            if let Some(rest) = &o.rest {
                collect_pat_names(&rest.argument, out);
            }
        }
        BindingPattern::ArrayPattern(a) => {
            for elem in a.elements.iter().flatten() {
                collect_pat_names(elem, out);
            }
            if let Some(rest) = &a.rest {
                collect_pat_names(&rest.argument, out);
            }
        }
        BindingPattern::AssignmentPattern(a) => collect_pat_names(&a.left, out),
    }
}

/// Virtual entry + [`AgentWorkspace`] resolver passed to [`ibex_compile::compile_with_resolver`].
pub struct WorkspaceResolver<'a> {
    pub entry_id: String,
    pub entry_source: String,
    pub entry_is_ts: bool,
    pub workspace: &'a AgentWorkspace,
    /// Tracks every workspace module actually resolved during compilation (for manifest/replay).
    pub resolved_modules: Vec<String>,
}

impl<'a> WorkspaceResolver<'a> {
    pub fn new(
        entry_id: impl Into<String>,
        entry_source: String,
        entry_is_ts: bool,
        workspace: &'a AgentWorkspace,
    ) -> Self {
        Self {
            entry_id: entry_id.into(),
            entry_source,
            entry_is_ts,
            workspace,
            resolved_modules: Vec::new(),
        }
    }
}

impl ModuleResolver for WorkspaceResolver<'_> {
    fn resolve(&mut self, req: ResolveRequest<'_>) -> Result<ResolvedModule, ResolveError> {
        if req.importer_id.is_none() && req.specifier == self.entry_id {
            let id = if self.entry_is_ts && !self.entry_id.ends_with(".ts") {
                format!("{}.ts", self.entry_id)
            } else {
                self.entry_id.clone()
            };
            return Ok(ResolvedModule {
                id,
                package_id: "<agent-entry>".to_owned(),
                format: ModuleFormat::Esm,
                source: self.entry_source.clone(),
                side_effects: true,
                inject_globals: Vec::new(),
            });
        }
        if matches!(req.import_kind, ImportKind::DynamicImport) {
            return Err(ResolveError::new(format!(
                "dynamic import('{}') is disabled in ibex3 workspace; use static top-level `import`",
                req.specifier
            )));
        }
        if matches!(req.import_kind, ImportKind::CjsRequire) {
            return Err(ResolveError::new(format!(
                "require('{}') is disabled in ibex3 workspace; use static ESM `import`",
                req.specifier
            )));
        }
        let m = self
            .workspace
            .resolve_specifier(req.specifier, req.importer_id)
            .map_err(ResolveError::new)?;
        if !self.resolved_modules.contains(&m.path) {
            self.resolved_modules.push(m.path.clone());
        }
        Ok(ResolvedModule {
            id: m.path.clone(),
            package_id: "<agent-workspace>".to_owned(),
            format: ModuleFormat::Esm,
            source: m.source.to_string(),
            side_effects: true,
            inject_globals: Vec::new(),
        })
    }
}
