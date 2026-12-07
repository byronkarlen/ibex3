//! Reusable TypeScript/JS bundler & profile auto-detector for `ibex` and embedders
//! such as `exact tui build` (`LLP 0019`, `LLP 0019.001`).

use crate::SUPPORTED_NODE_BUILTINS;
use crate::native_resolver::{
    NativeCompileError, NativeCompileResult, compile_entry_native_detailed,
};
use ibex_compile::{CompileDiagnostic, CompileOptions, compile_source};
use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::path::Path;
use std::process::{self, Command};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

static BUNDLER_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Result of compiling an entry (and its transitive module graph) directly to `.ibc` bytecode.
pub struct CompiledEntry {
    pub ibc_bytes: Vec<u8>,
    pub used_node: Vec<String>,
    pub required_profile: StubProfile,
    pub bundler_used: &'static str,
    pub total_source_bytes: usize,
    pub module_count: usize,
    pub bundle_ms: f64,
    pub compile_ms: f64,
}

/// Structured error returned by [`compile_entry_detailed`], preserving compiler diagnostics.
#[derive(Debug)]
pub struct BundleError {
    pub message: String,
    pub diagnostics: Vec<CompileDiagnostic>,
}

impl From<String> for BundleError {
    fn from(message: String) -> Self {
        Self {
            message,
            diagnostics: Vec::new(),
        }
    }
}

impl From<NativeCompileError> for BundleError {
    fn from(e: NativeCompileError) -> Self {
        Self {
            message: e.message,
            diagnostics: e.diagnostics,
        }
    }
}

/// Compile an entry module directly to `.ibc` bytecode using `mode`:
/// - `Auto`: uses the zero-`bun` Oxc multi-file native resolver first, falling back to `Bun.build`
///   only for bare `node_modules` packages or cyclic ESM imports.
/// - `Native`: forces zero-`bun` native multi-file compilation (no `bun` subprocess ever).
/// - `Bun`: forces `Bun.build` followed by `ibex_compile::compile_source`.
pub fn compile_entry(
    entry: &Path,
    minify: bool,
    mode: BundlerMode,
    return_module_namespace: bool,
) -> Result<CompiledEntry, String> {
    compile_entry_detailed(entry, minify, mode, return_module_namespace).map_err(|e| e.message)
}

/// Same as [`compile_entry`], preserving structured [`CompileDiagnostic`] spans on error.
pub fn compile_entry_detailed(
    entry: &Path,
    minify: bool,
    mode: BundlerMode,
    return_module_namespace: bool,
) -> Result<CompiledEntry, BundleError> {
    if mode != BundlerMode::Bun {
        let t0 = Instant::now();
        match compile_entry_native_detailed(entry, return_module_namespace)? {
            NativeCompileResult::Compiled(out) => {
                let elapsed = t0.elapsed().as_secs_f64() * 1000.0;
                return Ok(CompiledEntry {
                    ibc_bytes: out.ibc_bytes,
                    used_node: out.used_node,
                    required_profile: out.required_profile,
                    bundler_used: "native",
                    total_source_bytes: out.total_source_bytes,
                    module_count: out.module_count,
                    bundle_ms: 0.0,
                    compile_ms: elapsed,
                });
            }
            NativeCompileResult::NeedsBun(reason) => {
                if mode == BundlerMode::Native {
                    return Err(BundleError::from(format!(
                        "native bundler cannot handle {} ({reason}); use `--bundler auto` or `--bundler bun`",
                        entry.display()
                    )));
                }
            }
        }
    }

    let t_bundle = Instant::now();
    let (bundle_src, used_node) = bundle_with_bun(entry, minify)?;
    let bundle_ms = t_bundle.elapsed().as_secs_f64() * 1000.0;
    let required_profile = detect_required_profile(&bundle_src, &used_node);

    let t_compile = Instant::now();
    let compile_opts = CompileOptions {
        filename: entry.to_string_lossy().into_owned(),
        return_module_namespace,
        ..CompileOptions::default()
    };
    let ibc_bytes = compile_source(&bundle_src, &compile_opts).map_err(|e| BundleError {
        message: format!("ibex: compile error: {e}"),
        diagnostics: e.diagnostics,
    })?;
    let compile_ms = t_compile.elapsed().as_secs_f64() * 1000.0;

    Ok(CompiledEntry {
        ibc_bytes,
        used_node,
        required_profile,
        bundler_used: "bun",
        total_source_bytes: bundle_src.len(),
        module_count: 1,
        bundle_ms,
        compile_ms,
    })
}

/// Bundler selection mode for `ibex-build` and `exact-tui-build`.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum BundlerMode {
    /// Use fast zero-dependency native Rust bundling when the entry only imports supported
    /// `node:*` built-ins (no `node_modules` / relative graph); automatically fall back to `bun`.
    Auto,
    /// Force native zero-`bun` bundling (fails if npm / relative imports are present).
    Native,
    /// Always use `Bun.build`.
    Bun,
}

impl BundlerMode {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "auto" => Ok(Self::Auto),
            "native" => Ok(Self::Native),
            "bun" => Ok(Self::Bun),
            other => Err(format!(
                "invalid --bundler {other:?}: expected auto, native, or bun"
            )),
        }
    }
}

/// Detect executable container format of a prebuilt stub (`Mach-O`, `ELF`, `PE`, or `unknown`).
pub fn detect_stub_format(stub_path: &Path) -> &'static str {
    let Ok(bytes) = fs::read(stub_path) else {
        return "unknown";
    };
    if bytes.len() >= 4 {
        if &bytes[0..4] == b"\x7fELF" {
            return "ELF";
        }
        if matches!(
            &bytes[0..4],
            [0xcf, 0xfa, 0xed, 0xfe]
                | [0xfe, 0xed, 0xfa, 0xcf]
                | [0xca, 0xfe, 0xba, 0xbe]
                | [0xbe, 0xba, 0xfe, 0xca]
        ) {
            return "Mach-O";
        }
        if &bytes[0..2] == b"MZ" {
            return "PE";
        }
    }
    "unknown"
}

/// Target prebuilt runtime profile for standalone single-file packaging.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum StubProfile {
    Auto,
    Cli,
    Crypto,
    Net,
    Sqlite,
}

impl StubProfile {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "auto" => Ok(Self::Auto),
            "cli" => Ok(Self::Cli),
            "crypto" => Ok(Self::Crypto),
            "net" => Ok(Self::Net),
            "sqlite" => Ok(Self::Sqlite),
            other => Err(format!(
                "invalid --profile {other:?}: expected auto, cli, crypto, net, or sqlite"
            )),
        }
    }

    pub fn stub_filename(self) -> &'static str {
        match self {
            Self::Cli | Self::Auto => "ibex-stub-cli",
            Self::Crypto => "ibex-stub-crypto",
            Self::Net => "ibex-stub-net",
            Self::Sqlite => "ibex-stub-sqlite",
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Cli => "cli",
            Self::Crypto => "crypto",
            Self::Net => "net",
            Self::Sqlite => "sqlite",
        }
    }
}

/// Detect the minimum prebuilt profile required by `bundle_src` and `used_node`.
pub fn detect_required_profile(bundle_src: &str, used_node: &[String]) -> StubProfile {
    if used_node.iter().any(|m| m == "node:sqlite") {
        return StubProfile::Sqlite;
    }
    let needs_net = bundle_src.contains("fetch(")
        || bundle_src.contains("globalThis.fetch")
        || bundle_src.contains("new WebSocket")
        || bundle_src.contains("globalThis.WebSocket");
    if needs_net {
        return StubProfile::Net;
    }
    let needs_crypto = used_node.iter().any(|m| m == "node:crypto")
        || bundle_src.contains("crypto.subtle")
        || bundle_src.contains("globalThis.crypto");
    if needs_crypto {
        return StubProfile::Crypto;
    }
    StubProfile::Cli
}

/// Bundle an entrypoint using `mode` (`Auto` tries zero-`bun` native single-file bundling first,
/// falling back to `Bun.build` when npm packages or multi-file relative imports are present).
pub fn bundle_entry(
    entry: &Path,
    minify: bool,
    mode: BundlerMode,
) -> Result<(String, Vec<String>, &'static str), String> {
    if mode != BundlerMode::Bun {
        match try_bundle_native_single_file(entry) {
            Ok(Some((src, imports))) => return Ok((src, imports, "native")),
            Ok(None) => {
                if mode == BundlerMode::Native {
                    return Err(format!(
                        "native bundler only supports single-file entries with `node:*` imports ({} imports local/npm modules; use `--bundler auto` or `--bundler bun`)",
                        entry.display()
                    ));
                }
            }
            Err(e) => return Err(e),
        }
    }
    let (src, imports) = bundle_with_bun(entry, minify)?;
    Ok((src, imports, "bun"))
}

pub(crate) const ALL_NODE_BARE: &[&str] = &[
    "assert",
    "assert/strict",
    "async_hooks",
    "buffer",
    "child_process",
    "cluster",
    "console",
    "constants",
    "crypto",
    "dgram",
    "diagnostics_channel",
    "dns",
    "domain",
    "events",
    "fs",
    "fs/promises",
    "http",
    "http2",
    "https",
    "inspector",
    "module",
    "net",
    "os",
    "path",
    "path/posix",
    "path/win32",
    "perf_hooks",
    "process",
    "punycode",
    "querystring",
    "readline",
    "readline/promises",
    "repl",
    "sqlite",
    "stream",
    "stream/promises",
    "stream/web",
    "string_decoder",
    "sys",
    "timers",
    "timers/promises",
    "tls",
    "trace_events",
    "tty",
    "url",
    "util",
    "v8",
    "vm",
    "wasi",
    "worker_threads",
    "zlib",
];

pub(crate) const NODE_NAMED_EXPORTS: &[(&str, &[&str])] = &[
    ("node:assert", &["ok","strictEqual","notStrictEqual","deepStrictEqual","notDeepStrictEqual","throws","fail","strict"]),
    ("node:assert/strict", &["ok","strictEqual","notStrictEqual","deepStrictEqual","notDeepStrictEqual","throws","fail"]),
    ("node:buffer", &["Buffer"]),
    ("node:child_process", &["spawnSync","execFileSync","spawn"]),
    ("node:console", &["log","info","warn","error","debug","dir","trace","assert","time","timeEnd","timeLog","count","countReset","table"]),
    ("node:crypto", &["randomBytes","randomUUID","randomInt","timingSafeEqual","createHash","createHmac","pbkdf2Sync","pbkdf2","hkdfSync","webcrypto","getHashes"]),
    ("node:events", &["EventEmitter","once"]),
    ("node:fs", &["constants","readFileSync","writeFileSync","appendFileSync","existsSync","statSync","lstatSync","readdirSync","mkdirSync","mkdtempSync","rmSync","unlinkSync","realpathSync","renameSync","copyFileSync","accessSync","chmodSync","symlinkSync","readlinkSync","openSync","readSync","writeSync","closeSync","fstatSync","createReadStream","createWriteStream","promises"]),
    ("node:fs/promises", &["readFile","writeFile","appendFile","stat","lstat","readdir","mkdir","mkdtemp","rm","unlink","realpath","rename","copyFile","access","chmod","symlink","readlink"]),
    ("node:module", &["createRequire","builtinModules"]),
    ("node:os", &["EOL","platform","arch","homedir","tmpdir","hostname","type","cpus"]),
    ("node:path", &["sep","delimiter","normalize","join","resolve","isAbsolute","dirname","basename","extname","relative","parse","format","posix"]),
    ("node:path/posix", &["sep","delimiter","normalize","join","resolve","isAbsolute","dirname","basename","extname","relative","parse","format","posix"]),
    ("node:perf_hooks", &["performance","Performance"]),
    ("node:process", &["argv","argv0","execPath","execArgv","env","pid","platform","arch","version","versions","title","exitCode","stdin","stdout","stderr","cwd","chdir","uptime","memoryUsage","exit","nextTick","emitWarning","hrtime","on","once","off","emit"]),
    ("node:querystring", &["parse","stringify","escape","unescape","decode","encode"]),
    ("node:readline", &["Interface","createInterface","emitKeypressEvents"]),
    ("node:readline/promises", &["Interface","createInterface","emitKeypressEvents"]),
    ("node:sqlite", &["DatabaseSync","StatementSync"]),
    ("node:stream", &["Stream","Readable","Writable","Duplex","Transform","PassThrough"]),
    ("node:stream/promises", &["pipeline"]),
    ("node:stream/web", &["ReadableStream","WritableStream","TransformStream","ByteLengthQueuingStrategy","CountQueuingStrategy"]),
    ("node:string_decoder", &["StringDecoder"]),
    ("node:timers", &["setTimeout","clearTimeout","setInterval","clearInterval","setImmediate","clearImmediate","promises"]),
    ("node:timers/promises", &["setTimeout","setImmediate"]),
    ("node:tty", &["isatty"]),
    ("node:url", &["URL","URLSearchParams","fileURLToPath","pathToFileURL"]),
    ("node:util", &["format","inspect","promisify","deprecate","stripVTControlCharacters","styleText","parseArgs","isDeepStrictEqual","inherits","TextEncoder","TextDecoder","types"]),
    ("node:zlib", &["gzipSync","gunzipSync","deflateSync","inflateSync","deflateRawSync","inflateRawSync","gzip","gunzip","deflate","inflate","deflateRaw","inflateRaw","createGzip","createGunzip","createDeflate","createInflate","createDeflateRaw","createInflateRaw"]),
];

/// Fast zero-`bun` single-file rewriter for entries whose static `import` statements only
/// reference supported Tier 1 `node:*` built-ins (no relative imports, no `node_modules`).
/// Returns `Ok(None)` if the file uses relative/npm imports or multi-line/complex import syntax
/// so `bundle_entry` falls back cleanly to `Bun.build`.
fn try_bundle_native_single_file(entry: &Path) -> Result<Option<(String, Vec<String>)>, String> {
    let raw = fs::read_to_string(entry)
        .map_err(|e| format!("cannot read entry {}: {e}", entry.display()))?;
    // Strip leading shebang (`#!/usr/bin/env ...`)
    let body = if raw.starts_with("#!") {
        raw.find('\n').map_or("", |nl| &raw[nl + 1..])
    } else {
        raw.as_str()
    };

    // Quick bail-out for dynamic require() / re-exports from other files / multi-line imports
    if body.contains("require(") || body.contains("export * from") || body.contains("export {") && body.contains(" from ") {
        return Ok(None);
    }

    let mut out = String::with_capacity(body.len() + 256);
    let mut used = BTreeSet::new();
    let mut unsupported = Vec::new();
    let mut idx = 0usize;

    for line in body.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("import ") || trimmed.starts_with("import{") {
            // Skip TypeScript `import type ...`
            if trimmed.starts_with("import type ") || trimmed.starts_with("import type{") {
                out.push('\n');
                continue;
            }
            // Multi-line import -> let Bun handle it cleanly
            let Some(from_pos) = trimmed.rfind(" from ") else {
                return Ok(None);
            };
            let clause = trimmed["import".len()..from_pos].trim();
            let spec_raw = trimmed[from_pos + 6..].trim().trim_end_matches(';').trim();
            let spec = if (spec_raw.starts_with('"') && spec_raw.ends_with('"'))
                || (spec_raw.starts_with('\'') && spec_raw.ends_with('\''))
            {
                &spec_raw[1..spec_raw.len() - 1]
            } else {
                return Ok(None);
            };

            let norm = if spec.starts_with("node:") {
                spec.to_string()
            } else if ALL_NODE_BARE.contains(&spec) {
                format!("node:{spec}")
            } else {
                // Relative or npm package import -> hand off to Bun.build
                return Ok(None);
            };

            if !SUPPORTED_NODE_BUILTINS.contains(&norm.as_str()) {
                unsupported.push(format!("{norm} (imported by {})", entry.display()));
                continue;
            }
            used.insert(norm.clone());
            let mod_var = format!("__ibex_m{idx}");
            idx += 1;
            out.push_str(&format!(
                "const {mod_var} = globalThis.__ibex_node_modules[{norm:?}];\n"
            ));

            if let Some(rest) = clause.strip_prefix('*') {
                let Some(alias) = rest.trim().strip_prefix("as ") else {
                    return Ok(None);
                };
                out.push_str(&format!("const {} = {mod_var};\n", alias.trim()));
            } else if clause.starts_with('{') && clause.ends_with('}') {
                let inner = &clause[1..clause.len() - 1];
                let mut bindings = Vec::new();
                for part in inner.split(',') {
                    let p = part.trim();
                    if p.is_empty() {
                        continue;
                    }
                    let p = p.strip_prefix("type ").unwrap_or(p).trim();
                    if let Some((orig, alias)) = p.split_once(" as ") {
                        bindings.push(format!("{}: {}", orig.trim(), alias.trim()));
                    } else {
                        bindings.push(p.to_string());
                    }
                }
                out.push_str(&format!("const {{ {} }} = {mod_var};\n", bindings.join(", ")));
            } else if !clause.contains(',') && !clause.contains('{') {
                out.push_str(&format!(
                    "const {clause} = {mod_var}.default !== undefined ? {mod_var}.default : {mod_var};\n"
                ));
            } else {
                // Combined default + named import -> let Bun handle it cleanly
                return Ok(None);
            }
            continue;
        }

        // Rewrite `import.meta.main` and `import.meta.url` for entry execution
        let rewritten = line
            .replace("import.meta.main", "(!globalThis.__ibex_snapshotting)")
            .replace("import.meta.url", "globalThis.__ibex_main_url");
        out.push_str(&rewritten);
        out.push('\n');
    }

    if !unsupported.is_empty() {
        let mut msg = String::from(
            "ibex-build: unsupported Node built-in(s) imported (fail-closed per LLP 0019):\n",
        );
        for u in unsupported {
            msg.push_str(&format!("  - {u}\n"));
        }
        return Err(msg);
    }

    Ok(Some((out, used.into_iter().collect())))
}

/// Bundle an entrypoint TypeScript/JS module via `Bun.build`, bridging all supported Tier 1
/// `node:*` imports to `globalThis.__ibex_node_modules` and failing closed on unsupported built-ins.
pub fn bundle_with_bun(entry: &Path, minify: bool) -> Result<(String, Vec<String>), String> {
    let abs_entry = fs::canonicalize(entry)
        .map_err(|e| format!("cannot resolve entry {}: {e}", entry.display()))?;
    let tmp_dir = {
        let base = env::temp_dir();
        let mut created = None;
        for _ in 0..32 {
            let seq = BUNDLER_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let ns = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0);
            let cand = base.join(format!("ibex-build-{}-{ns:x}-{seq}", process::id()));
            let mut db = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                db.mode(0o700);
            }
            match db.create(&cand) {
                Ok(()) => {
                    created = Some(cand);
                    break;
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(format!("failed to create temp dir: {e}")),
            }
        }
        created.ok_or_else(|| "failed to allocate unique temp dir".to_string())?
    };

    let bundle_out = tmp_dir.join("bundle.mjs");
    let imports_out = tmp_dir.join("imports.json");
    let driver = tmp_dir.join("driver.mjs");

    let supported_json = format!(
        "[{}]",
        SUPPORTED_NODE_BUILTINS
            .iter()
            .map(|s| format!("{s:?}"))
            .collect::<Vec<_>>()
            .join(",")
    );

    let driver_src = format!(
        r#"import {{ readFileSync, writeFileSync }} from "node:fs";
import {{ basename }} from "node:path";
const ENTRY_ABS = {entry_path:?};
const SUPPORTED = new Set({supported_json});
const BARE_MAP = new Map();
for (const s of SUPPORTED) BARE_MAP.set(s.slice(5), s);

const ALL_NODE_BUILTINS = new Set([
  "assert","assert/strict","async_hooks","buffer","child_process","cluster","console","constants",
  "crypto","dgram","diagnostics_channel","dns","domain","events","fs","fs/promises","http","http2",
  "https","inspector","module","net","os","path","path/posix","path/win32","perf_hooks","process",
  "punycode","querystring","readline","readline/promises","repl","sqlite","stream","stream/promises",
  "stream/web","string_decoder","sys","timers","timers/promises","tls","trace_events","tty","url",
  "util","v8","vm","wasi","worker_threads","zlib"
]);

const NAMED_EXPORTS = {{
  "node:assert": ["ok","strictEqual","notStrictEqual","deepStrictEqual","notDeepStrictEqual","throws","fail","strict"],
  "node:assert/strict": ["ok","strictEqual","notStrictEqual","deepStrictEqual","notDeepStrictEqual","throws","fail"],
  "node:buffer": ["Buffer"],
  "node:child_process": ["spawnSync","execFileSync","spawn"],
  "node:console": ["log","info","warn","error","debug","dir","trace","assert","time","timeEnd","timeLog","count","countReset","table"],
  "node:crypto": ["randomBytes","randomUUID","randomInt","timingSafeEqual","createHash","createHmac","pbkdf2Sync","pbkdf2","hkdfSync","webcrypto","getHashes"],
  "node:events": ["EventEmitter","once"],
  "node:fs": ["constants","readFileSync","writeFileSync","appendFileSync","existsSync","statSync","lstatSync","readdirSync","mkdirSync","mkdtempSync","rmSync","unlinkSync","realpathSync","renameSync","copyFileSync","accessSync","chmodSync","symlinkSync","readlinkSync","openSync","readSync","writeSync","closeSync","fstatSync","createReadStream","createWriteStream","promises"],
  "node:fs/promises": ["readFile","writeFile","appendFile","stat","lstat","readdir","mkdir","mkdtemp","rm","unlink","realpath","rename","copyFile","access","chmod","symlink","readlink"],
  "node:module": ["createRequire","builtinModules"],
  "node:os": ["EOL","platform","arch","homedir","tmpdir","hostname","type","cpus"],
  "node:path": ["sep","delimiter","normalize","join","resolve","isAbsolute","dirname","basename","extname","relative","parse","format","posix"],
  "node:path/posix": ["sep","delimiter","normalize","join","resolve","isAbsolute","dirname","basename","extname","relative","parse","format","posix"],
  "node:perf_hooks": ["performance","Performance"],
  "node:process": ["argv","argv0","execPath","execArgv","env","pid","platform","arch","version","versions","title","exitCode","stdin","stdout","stderr","cwd","chdir","uptime","memoryUsage","exit","nextTick","emitWarning","hrtime","on","once","off","emit"],
  "node:querystring": ["parse","stringify","escape","unescape","decode","encode"],
  "node:readline": ["Interface","createInterface","emitKeypressEvents"],
  "node:readline/promises": ["Interface","createInterface","emitKeypressEvents"],
  "node:sqlite": ["DatabaseSync","StatementSync"],
  "node:stream": ["Stream","Readable","Writable","Duplex","Transform","PassThrough"],
  "node:stream/promises": ["pipeline"],
  "node:stream/web": ["ReadableStream","WritableStream","TransformStream","ByteLengthQueuingStrategy","CountQueuingStrategy"],
  "node:string_decoder": ["StringDecoder"],
  "node:timers": ["setTimeout","clearTimeout","setInterval","clearInterval","setImmediate","clearImmediate","promises"],
  "node:timers/promises": ["setTimeout","setImmediate"],
  "node:tty": ["isatty"],
  "node:url": ["URL","URLSearchParams","fileURLToPath","pathToFileURL"],
  "node:util": ["format","inspect","promisify","deprecate","stripVTControlCharacters","styleText","parseArgs","isDeepStrictEqual","inherits","TextEncoder","TextDecoder","types"],
  "node:zlib": ["gzipSync","gunzipSync","deflateSync","inflateSync","deflateRawSync","inflateRawSync","gzip","gunzip","deflate","inflate","deflateRaw","inflateRaw","createGzip","createGunzip","createDeflate","createInflate","createDeflateRaw","createInflateRaw"],
}};

const usedNode = new Set();
const unsupported = [];

const res = await Bun.build({{
  entrypoints: [{entry_path:?}],
  target: "node",
  format: "esm",
  minify: {minify},
  define: {{
    "import.meta.url": "globalThis.__ibex_main_url",
  }},
  plugins: [
    {{
      name: "ibex-node-bridge",
      setup(build) {{
        build.onLoad({{ filter: /\.(m?[jt]s|cjs|tsx|jsx)$/, namespace: "file" }}, (args) => {{
          let src = readFileSync(args.path, "utf8");
          let changed = false;
          if (src.charCodeAt(0) === 35 && src.charCodeAt(1) === 33) {{
            const nl = src.indexOf("\n");
            src = nl === -1 ? "" : src.slice(nl);
            changed = true;
          }}
          if (args.path !== ENTRY_ABS && src.includes("import.meta.url")) {{
            const modUrl = JSON.stringify("file:///$ibex/mod/" + basename(args.path));
            src = src.replace(/(?<![\w$])import\.meta\.url(?![\w$])/g, modUrl);
            changed = true;
          }}
          if (!changed) return;
          const p = args.path;
          const loader = p.endsWith(".tsx") ? "tsx" : p.endsWith(".ts") ? "ts" : p.endsWith(".jsx") ? "jsx" : "js";
          return {{ contents: src, loader }};
        }});

        build.onResolve({{ filter: /.*/ }}, (args) => {{
          let norm = null;
          if (args.path.startsWith("node:")) norm = args.path;
          else if (BARE_MAP.has(args.path)) norm = BARE_MAP.get(args.path);
          else if (ALL_NODE_BUILTINS.has(args.path)) norm = "node:" + args.path;
          if (!norm) return;

          if (!SUPPORTED.has(norm)) {{
            unsupported.push(`${{norm}} (imported by ${{args.importer || "entry"}})`);
            return {{ path: norm, external: true }};
          }}
          usedNode.add(norm);
          return {{ path: norm, namespace: "ibex-node" }};
        }});

        build.onLoad({{ filter: /.*/, namespace: "ibex-node" }}, (args) => {{
          const key = args.path;
          if (key === "node:module") {{
            return {{
              contents: [
                `export function createRequire(u) {{ return globalThis.__ibex_node_modules["node:module"].createRequire(u); }}`,
                `export const builtinModules = globalThis.__ibex_node_modules["node:module"].builtinModules;`,
                `export default globalThis.__ibex_node_modules["node:module"];`,
              ].join("\n"),
              loader: "js",
            }};
          }}
          const names = NAMED_EXPORTS[key] || [];
          const lines = [
            `const __m = globalThis.__ibex_node_modules[${{JSON.stringify(key)}}];`,
            `export default __m.default !== undefined ? __m.default : __m;`,
          ];
          for (const n of names) {{
            lines.push(`export const ${{n}} = __m[${{JSON.stringify(n)}}];`);
          }}
          return {{ contents: lines.join("\n"), loader: "js" }};
        }});
      }},
    }},
  ],
}});

if (unsupported.length > 0) {{
  console.error("ibex-build: unsupported Node built-in(s) imported (fail-closed per LLP 0019):");
  for (const u of unsupported) console.error("  - " + u);
  process.exit(3);
}}
if (!res.success) {{
  for (const l of res.logs) console.error(l.message || String(l));
  process.exit(1);
}}
const code = await res.outputs[0].text();
writeFileSync({bundle_out:?}, code);
writeFileSync({imports_out:?}, JSON.stringify([...usedNode].sort()));
"#,
        entry_path = abs_entry.to_string_lossy(),
        minify = if minify { "true" } else { "false" },
        bundle_out = bundle_out.to_string_lossy(),
        imports_out = imports_out.to_string_lossy(),
    );

    fs::write(&driver, driver_src).map_err(|e| format!("failed to write bundler driver: {e}"))?;

    let out = Command::new("bun")
        .arg("run")
        .arg(&driver)
        .output()
        .map_err(|e| format!("failed to invoke `bun` bundler: {e}"))?;

    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let _ = fs::remove_dir_all(&tmp_dir);
        return Err(format!(
            "bundle failed:\n{}{}",
            stderr.trim(),
            if stdout.trim().is_empty() {
                String::new()
            } else {
                format!("\n{}", stdout.trim())
            }
        ));
    }

    let code = fs::read_to_string(&bundle_out)
        .map_err(|e| format!("failed to read bundled output: {e}"))?;
    let imports_raw = fs::read_to_string(&imports_out).unwrap_or_else(|_| "[]".to_string());
    let _ = fs::remove_dir_all(&tmp_dir);

    let imports: Vec<String> = imports_raw
        .trim()
        .trim_start_matches('[')
        .trim_end_matches(']')
        .split(',')
        .filter_map(|s| {
            let t = s.trim().trim_matches('"');
            if t.is_empty() { None } else { Some(t.to_string()) }
        })
        .collect();

    Ok((code, imports))
}
