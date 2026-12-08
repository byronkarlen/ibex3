//! Zero-`bun` multi-file TypeScript/ESM/CJS/JSON + `node_modules` native compiler backed by
//! `oxc_resolver` and `ibex-compile`'s Oxc-based [`ModuleResolver`] (`LLP 0019`, `LLP 0019.001`).
//!
//! Resolves relative (`./`, `../`), absolute (`/`), `package.json` `exports`/`imports`,
//! `node_modules` packages (ESM + CJS), and Tier 1 `node:*` built-ins completely in-process
//! with zero external `bun` or `node` subprocesses.

use crate::SUPPORTED_NODE_BUILTINS;
use crate::bundler::{ALL_NODE_BARE, NODE_NAMED_EXPORTS, StubProfile};
use ibex_compile::{
    CompileDiagnostic, CompileOptions, ImportKind, ModuleFormat, ModuleResolver, ResolveError,
    ResolveRequest, ResolvedModule, compile_source, compile_with_resolver,
};
use oxc_resolver::{ModuleType, ResolveOptions, Resolver};
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

/// Output of [`compile_entry_native`].
pub struct NativeCompileOutcome {
    pub ibc_bytes: Vec<u8>,
    pub used_node: Vec<String>,
    pub required_profile: StubProfile,
    pub total_source_bytes: usize,
    pub module_count: usize,
}

/// Reason why native compilation declined to handle an entry (allowing `Auto` to fall back to `bun`).
pub enum NativeCompileResult {
    Compiled(NativeCompileOutcome),
    NeedsBun(String),
}

fn build_resolvers() -> (Resolver, Resolver) {
    let extensions: Vec<String> = vec![
        ".ts".into(),
        ".tsx".into(),
        ".mts".into(),
        ".js".into(),
        ".mjs".into(),
        ".cjs".into(),
        ".jsx".into(),
        ".json".into(),
    ];
    let extension_alias: Vec<(String, Vec<String>)> = vec![
        (".js".into(), vec![".ts".into(), ".tsx".into(), ".js".into()]),
        (".jsx".into(), vec![".tsx".into(), ".jsx".into()]),
        (".mjs".into(), vec![".mts".into(), ".mjs".into()]),
        (".cjs".into(), vec![".cts".into(), ".cjs".into()]),
    ];

    let esm = Resolver::new(ResolveOptions {
        condition_names: vec![
            "node".into(),
            "import".into(),
            "module".into(),
            "default".into(),
        ],
        main_fields: vec!["module".into(), "main".into()],
        extensions: extensions.clone(),
        extension_alias: extension_alias.clone(),
        symlinks: true,
        module_type: true,
        ..ResolveOptions::default()
    });

    let cjs = Resolver::new(ResolveOptions {
        condition_names: vec!["node".into(), "require".into(), "default".into()],
        main_fields: vec!["main".into(), "module".into()],
        extensions,
        extension_alias,
        symlinks: true,
        module_type: true,
        ..ResolveOptions::default()
    });

    (esm, cjs)
}

/// Structured compilation/resolution error carrying compiler diagnostics when available.
#[derive(Debug)]
pub struct NativeCompileError {
    pub message: String,
    pub diagnostics: Vec<CompileDiagnostic>,
}

impl From<String> for NativeCompileError {
    fn from(message: String) -> Self {
        Self {
            message,
            diagnostics: Vec::new(),
        }
    }
}

struct StandaloneResolver {
    entry_canon: PathBuf,
    inline_entry: Option<(String, String)>,
    esm_resolver: Resolver,
    cjs_resolver: Resolver,
    used_node: BTreeSet<String>,
    unsupported_node: Vec<String>,
    unresolved_reason: Option<String>,
    needs_net: bool,
    needs_crypto: bool,
    needs_sqlite: bool,
    total_source_bytes: usize,
    local_modules: usize,
}

impl StandaloneResolver {
    fn new(entry_canon: PathBuf) -> Self {
        let (esm_resolver, cjs_resolver) = build_resolvers();
        Self {
            entry_canon,
            inline_entry: None,
            esm_resolver,
            cjs_resolver,
            used_node: BTreeSet::new(),
            unsupported_node: Vec::new(),
            unresolved_reason: None,
            needs_net: false,
            needs_crypto: false,
            needs_sqlite: false,
            total_source_bytes: 0,
            local_modules: 0,
        }
    }

    fn required_profile(&self) -> StubProfile {
        if self.needs_sqlite {
            StubProfile::Sqlite
        } else if self.needs_net {
            StubProfile::Net
        } else if self.needs_crypto {
            StubProfile::Crypto
        } else {
            StubProfile::Cli
        }
    }

    fn scan_source_features(&mut self, src: &str) {
        if !self.needs_net
            && (src.contains("fetch(")
                || src.contains("globalThis.fetch")
                || src.contains("new WebSocket")
                || src.contains("globalThis.WebSocket"))
        {
            self.needs_net = true;
        }
        if !self.needs_crypto
            && (src.contains("crypto.subtle") || src.contains("globalThis.crypto"))
        {
            self.needs_crypto = true;
        }
    }
}

fn build_node_bridge_module(norm: &str) -> String {
    if norm == "node:module" {
        return [
            r#"export function createRequire(u) { return globalThis.__ibex_node_modules["node:module"].createRequire(u); }"#,
            r#"export const builtinModules = globalThis.__ibex_node_modules["node:module"].builtinModules;"#,
            r#"export default globalThis.__ibex_node_modules["node:module"];"#,
        ]
        .join("\n");
    }
    let names = NODE_NAMED_EXPORTS
        .iter()
        .find(|(k, _)| *k == norm)
        .map(|(_, v)| *v)
        .unwrap_or(&[]);
    let mut lines = Vec::with_capacity(names.len() + 2);
    lines.push(format!("const __m = globalThis.__ibex_node_modules[{norm:?}];"));
    lines.push("export default __m.default !== undefined ? __m.default : __m;".to_string());
    for n in names {
        lines.push(format!("export const {n} = __m[{n:?}];"));
    }
    lines.join("\n")
}

fn preprocess_source(raw: &str, path: &Path, is_entry: bool) -> String {
    // Strip leading shebang while preserving line count for stack traces
    let mut src = if raw.starts_with("#!") {
        match raw.find('\n') {
            Some(nl) => format!("\n{}", &raw[nl + 1..]),
            None => String::new(),
        }
    } else {
        raw.to_string()
    };

    if src.contains("import.meta.main") {
        let repl = if is_entry {
            "(!globalThis.__ibex_snapshotting)"
        } else {
            "false"
        };
        src = src.replace("import.meta.main", repl);
    }
    if src.contains("import.meta.url") {
        let repl = if is_entry {
            "globalThis.__ibex_main_url".to_string()
        } else {
            let base = path
                .file_name()
                .map(|s| s.to_string_lossy().into_owned())
                .unwrap_or_else(|| "mod.js".to_string());
            format!("{:?}", format!("file:///$ibex/mod/{base}"))
        };
        src = src.replace("import.meta.url", &repl);
    }
    src
}

fn looks_like_esm(src: &str) -> bool {
    for line in src.lines() {
        let t = line.trim_start();
        if t.starts_with("import ")
            || t.starts_with("import{")
            || t.starts_with("import\"")
            || t.starts_with("import'")
            || t.starts_with("export ")
            || t.starts_with("export{")
            || t.starts_with("export*")
        {
            return true;
        }
    }
    false
}

fn classify_module_format(
    path: &Path,
    module_type: Option<ModuleType>,
    import_kind: ImportKind,
    raw: &str,
) -> ModuleFormat {
    let ext = path
        .extension()
        .and_then(|e| e.to_str())
        .map(|s| s.to_ascii_lowercase());
    match ext.as_deref() {
        Some("json") => return ModuleFormat::Json,
        Some("mjs" | "mts" | "ts" | "tsx") => return ModuleFormat::Esm,
        Some("cjs" | "cts") => return ModuleFormat::Cjs,
        _ => {}
    }

    match module_type {
        Some(ModuleType::Module) => return ModuleFormat::Esm,
        Some(ModuleType::CommonJs) => {
            if !looks_like_esm(raw) {
                return ModuleFormat::Cjs;
            }
            return ModuleFormat::Esm;
        }
        Some(ModuleType::Json) => return ModuleFormat::Json,
        _ => {}
    }

    if import_kind == ImportKind::CjsRequire {
        return ModuleFormat::Cjs;
    }
    if looks_like_esm(raw) {
        return ModuleFormat::Esm;
    }
    if raw.contains("module.exports") || raw.contains("exports.") {
        return ModuleFormat::Cjs;
    }
    ModuleFormat::Esm
}

impl ModuleResolver for StandaloneResolver {
    fn resolve(&mut self, req: ResolveRequest<'_>) -> Result<ResolvedModule, ResolveError> {
        let spec = req.specifier;

        // 1. Entry module
        if req.importer_id.is_none() {
            if let Some((id, src)) = self
                .inline_entry
                .as_ref()
                .map(|(id, raw)| (id.clone(), preprocess_source(raw, &self.entry_canon, true)))
            {
                self.total_source_bytes += src.len();
                self.local_modules += 1;
                self.scan_source_features(&src);
                return Ok(ResolvedModule {
                    id,
                    source: src,
                    format: ModuleFormat::Esm,
                    package_id: "app".into(),
                    side_effects: true,
                    inject_globals: Vec::new(),
                });
            }
            let raw = fs::read_to_string(&self.entry_canon)
                .map_err(|e| ResolveError::new(format!("cannot read entry: {e}")))?;
            let fmt = classify_module_format(&self.entry_canon, None, ImportKind::Esm, &raw);
            let src = preprocess_source(&raw, &self.entry_canon, true);
            self.total_source_bytes += src.len();
            self.local_modules += 1;
            self.scan_source_features(&src);
            return Ok(ResolvedModule {
                id: self.entry_canon.to_string_lossy().into_owned(),
                source: src,
                format: fmt,
                package_id: "app".into(),
                side_effects: true,
                inject_globals: Vec::new(),
            });
        }

        // 2. Node built-in (`node:*` or bare Node built-in name)
        let node_norm = if spec.starts_with("node:") {
            Some(spec.to_string())
        } else if ALL_NODE_BARE.contains(&spec) {
            Some(format!("node:{spec}"))
        } else {
            None
        };
        if let Some(norm) = node_norm {
            if !SUPPORTED_NODE_BUILTINS.contains(&norm.as_str()) {
                let imp = req.importer_id.unwrap_or("entry");
                self.unsupported_node
                    .push(format!("{norm} (imported by {imp})"));
                return Err(ResolveError::new(format!("unsupported Node built-in {norm}")));
            }
            if norm == "node:crypto" {
                self.needs_crypto = true;
            }
            if norm == "node:sqlite" {
                self.needs_sqlite = true;
            }
            self.used_node.insert(norm.clone());
            return Ok(ResolvedModule {
                id: format!("__ibex_node/{norm}.mjs"),
                source: build_node_bridge_module(&norm),
                format: ModuleFormat::Esm,
                package_id: "node".into(),
                side_effects: false,
                inject_globals: Vec::new(),
            });
        }

        // 3. Local (`./`, `../`, `/`) AND `node_modules` / `package.json` `exports`/`#imports`
        //    resolved natively via `oxc_resolver`.
        let importer_dir = req
            .importer_id
            .and_then(|imp| Path::new(imp).parent())
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| self.entry_canon.parent().unwrap_or_else(|| Path::new(".")));

        let resolver = if req.import_kind == ImportKind::CjsRequire {
            &self.cjs_resolver
        } else {
            &self.esm_resolver
        };

        let resolution = match resolver.resolve(importer_dir, spec) {
            Ok(r) => r,
            Err(e) => {
                // Retry with opposite resolver (e.g. CJS-only package imported from ESM)
                let fallback = if req.import_kind == ImportKind::CjsRequire {
                    &self.esm_resolver
                } else {
                    &self.cjs_resolver
                };
                match fallback.resolve(importer_dir, spec) {
                    Ok(r) => r,
                    Err(_) => {
                        self.unresolved_reason = Some(format!("cannot resolve {spec:?}: {e}"));
                        return Err(ResolveError::new(format!("cannot resolve {spec:?}: {e}")));
                    }
                }
            }
        };

        let resolved_path = fs::canonicalize(resolution.path())
            .unwrap_or_else(|_| resolution.path().to_path_buf());
        let raw = fs::read_to_string(&resolved_path).map_err(|e| {
            ResolveError::new(format!("cannot read {}: {e}", resolved_path.display()))
        })?;
        let format =
            classify_module_format(&resolved_path, resolution.module_type(), req.import_kind, &raw);
        let package_id = resolution
            .package_json()
            .and_then(|pj| pj.name().map(ToOwned::to_owned))
            .unwrap_or_else(|| "app".to_string());
        let side_effects = resolution
            .package_json()
            .and_then(|pj| pj.side_effects())
            .is_none_or(|se| !matches!(se, oxc_resolver::SideEffects::Bool(false)));

        let src = if format == ModuleFormat::Json {
            raw
        } else {
            let is_entry = resolved_path == self.entry_canon;
            let s = preprocess_source(&raw, &resolved_path, is_entry);
            self.scan_source_features(&s);
            s
        };
        self.total_source_bytes += src.len();
        self.local_modules += 1;

        Ok(ResolvedModule {
            id: resolved_path.to_string_lossy().into_owned(),
            source: src,
            format,
            package_id,
            side_effects,
            inject_globals: Vec::new(),
        })
    }
}

/// Compile an entry TS/JS file and its full transitive dependency graph (local modules +
/// `node_modules` ESM/CJS/JSON via `oxc_resolver`) natively to `.ibc` bytecode with zero `bun`.
/// Returns `NeedsBun` only if `ibex-compile` hits an edge case (e.g. cyclic static ESM imports or
/// dynamic CJS patterns) so `--bundler auto` can fall back cleanly.
pub fn compile_entry_native(
    entry: &Path,
    return_module_namespace: bool,
) -> Result<NativeCompileResult, String> {
    compile_entry_native_detailed(entry, return_module_namespace).map_err(|e| e.message)
}

/// Same as [`compile_entry_native`], preserving structured [`CompileDiagnostic`] spans on error.
pub fn compile_entry_native_detailed(
    entry: &Path,
    return_module_namespace: bool,
) -> Result<NativeCompileResult, NativeCompileError> {
    let entry_canon = fs::canonicalize(entry)
        .map_err(|e| NativeCompileError::from(format!("cannot resolve entry {}: {e}", entry.display())))?;
    let entry_id = entry_canon.to_string_lossy().into_owned();
    let mut resolver = StandaloneResolver::new(entry_canon);
    let opts = CompileOptions {
        filename: entry_id.clone(),
        return_module_namespace,
        ..CompileOptions::default()
    };

    match compile_with_resolver(&entry_id, &mut resolver, &opts) {
        Ok(ibc_bytes) => {
            if !resolver.unsupported_node.is_empty() {
                return Err(NativeCompileError::from(format_unsupported(
                    &resolver.unsupported_node,
                )));
            }
            let required_profile = resolver.required_profile();
            Ok(NativeCompileResult::Compiled(NativeCompileOutcome {
                ibc_bytes,
                used_node: resolver.used_node.into_iter().collect(),
                required_profile,
                total_source_bytes: resolver.total_source_bytes,
                module_count: resolver.local_modules,
            }))
        }
        Err(e) => {
            if !resolver.unsupported_node.is_empty() {
                return Err(NativeCompileError::from(format_unsupported(
                    &resolver.unsupported_node,
                )));
            }
            let msg = e.to_string();
            if msg.contains("cyclic static imports")
                || msg.contains("cyclic top-level await")
                || msg.contains("does not provide an export named")
            {
                return Ok(NativeCompileResult::NeedsBun(msg));
            }
            if let Some(reason) = resolver.unresolved_reason {
                return Ok(NativeCompileResult::NeedsBun(reason));
            }
            Err(NativeCompileError {
                message: format!("ibex: compile error: {msg}"),
                diagnostics: e.diagnostics,
            })
        }
    }
}

/// Compile inline TypeScript/JS source (for `ibex run -`, `-e <code>`, and `-p <expr>`).
///
/// When `is_script == false`, resolves `node:*` built-ins and relative imports against the current
/// working directory with zero temporary files.
pub fn compile_inline_source(
    source: &str,
    virtual_name: &str,
    is_script: bool,
) -> Result<NativeCompileOutcome, NativeCompileError> {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let anchor = cwd.join(virtual_name);
    if is_script {
        let mut resolver = StandaloneResolver::new(anchor);
        resolver.scan_source_features(source);
        let opts = CompileOptions {
            is_typescript: true,
            is_script: true,
            filename: virtual_name.to_owned(),
            ..CompileOptions::default()
        };
        let ibc_bytes = compile_source(source, &opts).map_err(|e| NativeCompileError {
            message: format!("ibex: compile error: {}", e.message),
            diagnostics: e.diagnostics,
        })?;
        return Ok(NativeCompileOutcome {
            ibc_bytes,
            used_node: Vec::new(),
            required_profile: resolver.required_profile(),
            total_source_bytes: source.len(),
            module_count: 1,
        });
    }

    let mut resolver = StandaloneResolver::new(anchor);
    resolver.inline_entry = Some((virtual_name.to_owned(), source.to_owned()));
    let opts = CompileOptions {
        is_typescript: true,
        is_script: false,
        filename: virtual_name.to_owned(),
        ..CompileOptions::default()
    };
    match compile_with_resolver(virtual_name, &mut resolver, &opts) {
        Ok(ibc_bytes) => {
            if !resolver.unsupported_node.is_empty() {
                return Err(NativeCompileError::from(format_unsupported(
                    &resolver.unsupported_node,
                )));
            }
            let required_profile = resolver.required_profile();
            Ok(NativeCompileOutcome {
                ibc_bytes,
                used_node: resolver.used_node.into_iter().collect(),
                required_profile,
                total_source_bytes: resolver.total_source_bytes,
                module_count: resolver.local_modules,
            })
        }
        Err(e) => {
            if !resolver.unsupported_node.is_empty() {
                return Err(NativeCompileError::from(format_unsupported(
                    &resolver.unsupported_node,
                )));
            }
            Err(NativeCompileError {
                message: format!("ibex: compile error: {}", e.message),
                diagnostics: e.diagnostics,
            })
        }
    }
}

fn format_unsupported(list: &[String]) -> String {
    let mut msg = String::from(
        "ibex: unsupported Node built-in(s) imported (fail-closed per LLP 0019):\n",
    );
    for u in list {
        msg.push_str(&format!("  - {u}\n"));
    }
    msg
}
