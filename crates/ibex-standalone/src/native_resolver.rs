//! Zero-`bun` multi-file TypeScript/ESM/JSON native compiler backed by `ibex-compile`'s
//! Oxc-based [`ModuleResolver`] (`LLP 0016`, `LLP 0016.001`).
//!
//! Resolves relative (`./`, `../`), absolute (`/`), and Tier 1 `node:*` imports natively in Rust
//! with zero subprocesses. Bare npm package specifiers signal a clean fallback to `Bun.build`
//! when `--bundler auto` is selected.

use crate::SUPPORTED_NODE_BUILTINS;
use crate::bundler::{ALL_NODE_BARE, NODE_NAMED_EXPORTS, StubProfile};
use ibex_compile::{
    CompileOptions, ImportKind, ModuleFormat, ModuleResolver, ResolveError, ResolveRequest,
    ResolvedModule, compile_with_resolver,
};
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

struct StandaloneResolver {
    entry_canon: PathBuf,
    used_node: BTreeSet<String>,
    unsupported_node: Vec<String>,
    external_pkg: Option<String>,
    needs_net: bool,
    needs_crypto: bool,
    needs_sqlite: bool,
    total_source_bytes: usize,
    local_modules: usize,
}

impl StandaloneResolver {
    fn new(entry_canon: PathBuf) -> Self {
        Self {
            entry_canon,
            used_node: BTreeSet::new(),
            unsupported_node: Vec::new(),
            external_pkg: None,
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

fn resolve_local_path(spec: &str, importer: Option<&str>) -> Option<PathBuf> {
    let base = if Path::new(spec).is_absolute() {
        PathBuf::from(spec)
    } else if spec.starts_with("./") || spec.starts_with("../") {
        let imp = importer?;
        let dir = Path::new(imp).parent()?;
        dir.join(spec)
    } else {
        return None;
    };

    if base.is_file() {
        return fs::canonicalize(&base).ok().or(Some(base));
    }

    // Standard TS/JS extension probing
    const EXTS: &[&str] = &["ts", "tsx", "mts", "js", "mjs", "jsx", "json"];
    let base_str = base.to_string_lossy();
    for ext in EXTS {
        let cand = PathBuf::from(format!("{base_str}.{ext}"));
        if cand.is_file() {
            return fs::canonicalize(&cand).ok().or(Some(cand));
        }
    }

    // TypeScript NodeNext convention: `import "./foo.js"` resolving to `./foo.ts` / `./foo.tsx`
    if let Some(stem) = base_str.strip_suffix(".js") {
        for ext in ["ts", "tsx"] {
            let cand = PathBuf::from(format!("{stem}.{ext}"));
            if cand.is_file() {
                return fs::canonicalize(&cand).ok().or(Some(cand));
            }
        }
    } else if let Some(stem) = base_str.strip_suffix(".mjs") {
        let cand = PathBuf::from(format!("{stem}.mts"));
        if cand.is_file() {
            return fs::canonicalize(&cand).ok().or(Some(cand));
        }
    }

    // Directory index probing
    if base.is_dir() {
        for idx in [
            "index.ts",
            "index.tsx",
            "index.mts",
            "index.js",
            "index.mjs",
            "index.jsx",
        ] {
            let cand = base.join(idx);
            if cand.is_file() {
                return fs::canonicalize(&cand).ok().or(Some(cand));
            }
        }
    }

    None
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

fn preprocess_local_source(raw: &str, path: &Path, is_entry: bool) -> String {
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

impl ModuleResolver for StandaloneResolver {
    fn resolve(&mut self, req: ResolveRequest<'_>) -> Result<ResolvedModule, ResolveError> {
        let spec = req.specifier;

        // 1. Entry module
        if req.importer_id.is_none() {
            let raw = fs::read_to_string(&self.entry_canon)
                .map_err(|e| ResolveError::new(format!("cannot read entry: {e}")))?;
            let src = preprocess_local_source(&raw, &self.entry_canon, true);
            self.total_source_bytes += src.len();
            self.local_modules += 1;
            self.scan_source_features(&src);
            return Ok(ResolvedModule {
                id: self.entry_canon.to_string_lossy().into_owned(),
                source: src,
                format: ModuleFormat::Esm,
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
                self.unsupported_node.push(format!("{norm} (imported by {imp})"));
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

        // 3. Relative or absolute local module
        if spec.starts_with("./") || spec.starts_with("../") || spec.starts_with('/') {
            let Some(resolved_path) = resolve_local_path(spec, req.importer_id) else {
                return Err(ResolveError::new(format!(
                    "cannot resolve local import {spec:?}"
                )));
            };
            let raw = fs::read_to_string(&resolved_path).map_err(|e| {
                ResolveError::new(format!("cannot read {}: {e}", resolved_path.display()))
            })?;
            let is_json = resolved_path
                .extension()
                .is_some_and(|e| e.eq_ignore_ascii_case("json"));
            let is_cjs = req.import_kind == ImportKind::CjsRequire
                || resolved_path
                    .extension()
                    .is_some_and(|e| e.eq_ignore_ascii_case("cjs"))
                || (resolved_path
                    .extension()
                    .is_some_and(|e| e.eq_ignore_ascii_case("js"))
                    && raw.contains("module.exports")
                    && !raw.contains("\nexport ")
                    && !raw.starts_with("export "));
            let (src, format) = if is_json {
                (raw, ModuleFormat::Json)
            } else {
                let is_entry = resolved_path == self.entry_canon;
                let s = preprocess_local_source(&raw, &resolved_path, is_entry);
                self.scan_source_features(&s);
                (
                    s,
                    if is_cjs {
                        ModuleFormat::Cjs
                    } else {
                        ModuleFormat::Esm
                    },
                )
            };
            self.total_source_bytes += src.len();
            self.local_modules += 1;
            return Ok(ResolvedModule {
                id: resolved_path.to_string_lossy().into_owned(),
                source: src,
                format,
                package_id: "app".into(),
                side_effects: true,
                inject_globals: Vec::new(),
            });
        }

        // 4. Bare package specifier (`node_modules`) -> trigger fallback to `Bun.build`
        self.external_pkg = Some(spec.to_string());
        Err(ResolveError::new(format!(
            "bare package specifier {spec:?} requires node_modules resolution"
        )))
    }
}

/// Compile an entry TS/JS file and all of its local relative imports natively to `.ibc` bytecode
/// with zero `bun` subprocesses. Returns `NeedsBun` if the module graph imports a bare npm package
/// or hits a static ESM cycle that `Bun.build` can hoist.
pub fn compile_entry_native(
    entry: &Path,
    return_module_namespace: bool,
) -> Result<NativeCompileResult, String> {
    let entry_canon = fs::canonicalize(entry)
        .map_err(|e| format!("cannot resolve entry {}: {e}", entry.display()))?;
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
                return Err(format_unsupported(&resolver.unsupported_node));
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
                return Err(format_unsupported(&resolver.unsupported_node));
            }
            if let Some(pkg) = resolver.external_pkg {
                return Ok(NativeCompileResult::NeedsBun(format!(
                    "imports bare package {pkg:?}"
                )));
            }
            let msg = e.to_string();
            if msg.contains("cyclic static imports") {
                return Ok(NativeCompileResult::NeedsBun(
                    "uses cyclic static ESM imports".to_string(),
                ));
            }
            Err(format!("ibex-build: compile error: {msg}"))
        }
    }
}

fn format_unsupported(list: &[String]) -> String {
    let mut msg = String::from(
        "ibex-build: unsupported Node built-in(s) imported (fail-closed per LLP 0016):\n",
    );
    for u in list {
        msg.push_str(&format!("  - {u}\n"));
    }
    msg
}
