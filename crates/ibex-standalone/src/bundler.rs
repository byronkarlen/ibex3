//! Reusable TypeScript/JS bundler & profile auto-detector for `ibex-build` and embedders
//! such as `exact tui build` (`LLP 0016`, `LLP 0016.001`).

use crate::SUPPORTED_NODE_BUILTINS;
use std::env;
use std::fs;
use std::path::Path;
use std::process::{self, Command};
use std::time::Instant;

/// Target prebuilt runtime profile for standalone single-file packaging.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum StubProfile {
    Auto,
    Cli,
    Crypto,
    Net,
}

impl StubProfile {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "auto" => Ok(Self::Auto),
            "cli" => Ok(Self::Cli),
            "crypto" => Ok(Self::Crypto),
            "net" => Ok(Self::Net),
            other => Err(format!(
                "invalid --profile {other:?}: expected auto, cli, crypto, or net"
            )),
        }
    }

    pub fn stub_filename(self) -> &'static str {
        match self {
            Self::Cli | Self::Auto => "ibex-stub-cli",
            Self::Crypto => "ibex-stub-crypto",
            Self::Net => "ibex-stub-net",
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Cli => "cli",
            Self::Crypto => "crypto",
            Self::Net => "net",
        }
    }
}

/// Detect the minimum prebuilt profile required by `bundle_src` and `used_node`.
pub fn detect_required_profile(bundle_src: &str, used_node: &[String]) -> StubProfile {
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

/// Bundle an entrypoint TypeScript/JS module via `Bun.build`, bridging all supported Tier 1
/// `node:*` imports to `globalThis.__ibex_node_modules` and failing closed on unsupported built-ins.
pub fn bundle_with_bun(entry: &Path, minify: bool) -> Result<(String, Vec<String>), String> {
    let abs_entry = fs::canonicalize(entry)
        .map_err(|e| format!("cannot resolve entry {}: {e}", entry.display()))?;
    let tmp_dir = env::temp_dir().join(format!(
        "ibex-build-{}-{}",
        process::id(),
        Instant::now().elapsed().as_nanos()
    ));
    fs::create_dir_all(&tmp_dir).map_err(|e| format!("failed to create temp dir: {e}"))?;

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
  "punycode","querystring","readline","readline/promises","repl","stream","stream/promises",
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
  console.error("ibex-build: unsupported Node built-in(s) imported (fail-closed per LLP 0016):");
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
