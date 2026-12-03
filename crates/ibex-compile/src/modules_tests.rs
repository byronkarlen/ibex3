//! Node-differential tests for LLP 0005.005 Pillar 1:
//! static-bundle lazy `import("./chunk")`, acyclic top-level `await`, cyclic TLA rejection,
//! non-literal `import(expr)` capability-safe rejection, and `import.meta.url`.

use std::{
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use ibex_bc::Opcode;

use crate::{CompileOptions, compile_file, compile_source};

static NEXT_DIR_ID: AtomicU64 = AtomicU64::new(1);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let n = NEXT_DIR_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "ibex-p5-mod-{tag}-{}-{n}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn write(&self, rel: &str, content: &str) -> PathBuf {
        let p = self.0.join(rel);
        if let Some(parent) = p.parent() {
            std::fs::create_dir_all(parent).unwrap();
        }
        std::fs::write(&p, content).unwrap();
        p
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn run_node_esm(entry: &Path) -> String {
    let out = Command::new("node").arg(entry).output().unwrap();
    assert!(
        out.status.success(),
        "node failed on {}: {}",
        entry.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

fn run_ibc_in_oracle(bytes: &[u8]) -> String {
    let hex = bytes.iter().map(|b| format!("{b:02x}")).collect::<String>();
    let widths = (0..=255)
        .map(|b| Opcode::from_u8(b).map_or(0, |o| o.byte_len()).to_string())
        .collect::<Vec<_>>()
        .join(",");
    let script = format!(
        "{}\nPromise.resolve(executeIbc(Buffer.from(\"{hex}\",'hex'),[{widths}])).then(v=>process.stdout.write(String(v)));",
        include_str!("node_oracle.js"),
    );
    let mut child = Command::new("node")
        .arg("--input-type=commonjs")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    use std::io::Write;
    child
        .stdin
        .take()
        .unwrap()
        .write_all(script.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "oracle failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn lazy_import_caches_namespace_preserves_shared_singleton_and_defers_eval() {
    let dir = TempDir::new("lazy");
    dir.write(
        "shared.mjs",
        r#"
export let count = 10;
export let evals = (globalThis.__sharedEvals = (globalThis.__sharedEvals || 0) + 1);
export function bump(n) { count += n; return count; }
"#,
    );
    dir.write(
        "chunk_dep.mjs",
        r#"
globalThis.__log.push("chunk_dep");
export const tag = "dep";
"#,
    );
    dir.write(
        "chunk.mjs",
        r#"
import { count, bump } from "./shared.mjs";
import { tag } from "./chunk_dep.mjs";
globalThis.__log.push("chunk");
export const initial = count;
export function incChunk() { return bump(5); }
export default tag + ":" + count;
"#,
    );
    dir.write(
        "bad_chunk.mjs",
        r#"
globalThis.__log.push("bad_chunk");
throw new RangeError("chunk boom");
"#,
    );
    let main = dir.write(
        "main.mjs",
        r#"
globalThis.__log = [];
import { count, bump } from "./shared.mjs";
globalThis.__log.push("main_before:" + count);
bump(2);
const beforeLazy = globalThis.__log.join(",");
const ns1 = await import("./chunk.mjs");
const ns2 = await import("./chunk.mjs");
const sameNs = Object.is(ns1, ns2);
const afterInc = ns1.incChunk();
let badErr = "";
try {
    await import("./bad_chunk.mjs");
} catch (e) {
    badErr = e.name + ":" + e.message;
}
const out = [
    beforeLazy,
    sameNs,
    ns1.default,
    ns1.initial,
    afterInc,
    count,
    globalThis.__sharedEvals,
    globalThis.__log.join(","),
    badErr,
].join("|");
globalThis.__result = out;
if (typeof process !== "undefined" && process.argv && process.argv[1]) process.stdout.write(out);
globalThis.benchMain = () => globalThis.__result;
"#,
    );

    let node_out = run_node_esm(&main);
    let bytes = compile_file(&main, &CompileOptions::default()).unwrap();
    let ibc_out = run_ibc_in_oracle(&bytes);
    assert_eq!(ibc_out, node_out);
    assert!(ibc_out.contains("main_before:10|true|dep:12|12|17|17|1|main_before:10,chunk_dep,chunk,bad_chunk|RangeError:chunk boom"));
}

#[test]
fn non_literal_dynamic_import_rejects_with_capability_safe_type_error() {
    let dir = TempDir::new("dyn-reject");
    let main = dir.write(
        "main.mjs",
        r#"
let sideEffect = 0;
function getSpec() { sideEffect += 1; return "./never.mjs"; }
let msg = "";
let isTypeErr = false;
try {
    await import(getSpec());
} catch (e) {
    isTypeErr = e instanceof TypeError;
    msg = e.message;
}
globalThis.benchMain = () => sideEffect + "|" + isTypeErr + "|" + msg;
"#,
    );
    let bytes = compile_file(&main, &CompileOptions::default()).unwrap();
    let out = run_ibc_in_oracle(&bytes);
    assert_eq!(
        out,
        "1|true|dynamic runtime module loading is disabled in capability-safe mode"
    );

    // Also works in single-file compile_source!
    let src = r#"
async function benchMain() {
    let spec = "./nope.mjs";
    try {
        await import(spec);
        return "unexpected";
    } catch (e) {
        return (e instanceof TypeError) + ":" + e.message;
    }
}
"#;
    let bytes2 = compile_source(src, &CompileOptions::default()).unwrap();
    let out2 = run_ibc_in_oracle(&bytes2);
    assert_eq!(
        out2,
        "true:dynamic runtime module loading is disabled in capability-safe mode"
    );
}

#[test]
fn acyclic_tla_multi_file_matches_node_order() {
    let dir = TempDir::new("tla");
    dir.write(
        "a.mjs",
        r#"
globalThis.__order = globalThis.__order || [];
globalThis.__order.push("a1");
export const aVal = await Promise.resolve(20);
globalThis.__order.push("a2");
"#,
    );
    dir.write(
        "b.mjs",
        r#"
globalThis.__order = globalThis.__order || [];
globalThis.__order.push("b1");
export const bVal = await Promise.resolve(22);
globalThis.__order.push("b2");
"#,
    );
    dir.write(
        "sync_dep.mjs",
        r#"
globalThis.__order = globalThis.__order || [];
globalThis.__order.push("sync");
export const sVal = 1;
"#,
    );
    let main = dir.write(
        "main.mjs",
        r#"
import { aVal } from "./a.mjs";
import { sVal } from "./sync_dep.mjs";
import { bVal } from "./b.mjs";
globalThis.__order.push("main");
const out = (aVal + bVal + sVal) + "|" + globalThis.__order.join(",");
globalThis.__res = out;
if (typeof process !== "undefined" && process.argv && process.argv[1]) process.stdout.write(out);
globalThis.benchMain = () => globalThis.__res;
"#,
    );

    let node_out = run_node_esm(&main);
    let bytes = compile_file(&main, &CompileOptions::default()).unwrap();
    let ibc_out = run_ibc_in_oracle(&bytes);
    assert_eq!(ibc_out, node_out);
    assert_eq!(ibc_out, "43|a1,sync,b1,a2,b2,main");
}

#[test]
fn cyclic_tla_rejected_at_compile_time() {
    let dir = TempDir::new("tla-cycle");
    dir.write(
        "a.mjs",
        r#"
import { b } from "./b.mjs";
export const a = (await Promise.resolve(1)) + b;
"#,
    );
    dir.write(
        "b.mjs",
        r#"
import { a } from "./a.mjs";
export const b = 2 + a;
"#,
    );
    let main = dir.write("main.mjs", "import { a } from './a.mjs'; console.log(a);\n");
    let err = compile_file(&main, &CompileOptions::default()).unwrap_err();
    assert!(
        err.message.contains("cyclic top-level await"),
        "expected cyclic TLA diagnostic, got: {}",
        err.message
    );
}

#[test]
fn import_meta_url_identity_and_null_proto_match_node() {
    let dir = TempDir::new("meta");
    dir.write(
        "child.mjs",
        r#"
export function childMetaUrl() { return import.meta.url; }
export const childMetaSame = import.meta === import.meta;
export const childNullProto = Object.getPrototypeOf(import.meta) === null;
"#,
    );
    let main = dir.write(
        "main.mjs",
        r#"
import { childMetaUrl, childMetaSame, childNullProto } from "./child.mjs";
function getMainMeta() { return import.meta; }
const out = [
    import.meta === getMainMeta(),
    Object.getPrototypeOf(import.meta) === null,
    import.meta.url,
    childMetaUrl(),
    childMetaSame,
    childNullProto,
].join("|");
globalThis.__metaOut = out;
if (typeof process !== "undefined" && process.argv && process.argv[1]) process.stdout.write(out);
globalThis.benchMain = () => globalThis.__metaOut;
"#,
    );
    let node_out = run_node_esm(&main);
    let bytes = compile_file(&main, &CompileOptions::default()).unwrap();
    let ibc_out = run_ibc_in_oracle(&bytes);
    assert_eq!(ibc_out, node_out);
}

#[test]
fn repro_a_transitive_sync_throw_caches_rejection_for_direct_import() {
    let dir = TempDir::new("repro-a");
    dir.write(
        "bad.mjs",
        r#"
export const partial = 1;
throw new Error("transitive-boom");
"#,
    );
    dir.write(
        "a.mjs",
        r#"
import { partial } from "./bad.mjs";
export const x = partial + 1;
"#,
    );
    let main = dir.write(
        "main.mjs",
        r#"
let err1 = "none", err2 = "none";
try { await import("./a.mjs"); } catch (e) { err1 = e.message; }
try { await import("./bad.mjs"); } catch (e) { err2 = e.message; }
const out = err1 + "|" + err2;
globalThis.__resA = out;
if (typeof process !== "undefined" && process.argv && process.argv[1]) process.stdout.write(out);
globalThis.benchMain = () => globalThis.__resA;
"#,
    );
    let node_out = run_node_esm(&main);
    let bytes = compile_file(&main, &CompileOptions::default()).unwrap();
    let ibc_out = run_ibc_in_oracle(&bytes);
    assert_eq!(ibc_out, node_out);
    assert_eq!(ibc_out, "transitive-boom|transitive-boom");
}

#[test]
fn repro_b_reentrant_dynamic_import_of_evaluating_async_module_awaits_completion() {
    let dir = TempDir::new("repro-b");
    dir.write(
        "b.mjs",
        r#"
export const p = import("./a.mjs").then((ns) => ns.x);
"#,
    );
    dir.write(
        "a.mjs",
        r#"
import { p } from "./b.mjs";
await Promise.resolve();
export const x = 77;
export const fromB = p;
"#,
    );
    let main = dir.write(
        "main.mjs",
        r#"
import { fromB, x } from "./a.mjs";
const v = await fromB;
const out = x + "|" + v;
globalThis.__resB = out;
if (typeof process !== "undefined" && process.argv && process.argv[1]) process.stdout.write(out);
globalThis.benchMain = () => globalThis.__resB;
"#,
    );
    let node_out = run_node_esm(&main);
    let bytes = compile_file(&main, &CompileOptions::default()).unwrap();
    let ibc_out = run_ibc_in_oracle(&bytes);
    assert_eq!(ibc_out, node_out);
    assert_eq!(ibc_out, "77|77");
}

#[test]
fn import_meta_url_percent_encodes_utf8_filename_like_node() {
    let dir = TempDir::new("utf8-url");
    let main = dir.write(
        "café mod.mjs",
        r#"
const out = import.meta.url;
globalThis.__u = out;
if (typeof process !== "undefined" && process.argv && process.argv[1]) process.stdout.write(out);
globalThis.benchMain = () => globalThis.__u;
"#,
    );
    let node_out = run_node_esm(&main);
    let bytes = compile_file(&main, &CompileOptions::default()).unwrap();
    let ibc_out = run_ibc_in_oracle(&bytes);
    assert_eq!(ibc_out, node_out);
    assert!(ibc_out.ends_with("caf%C3%A9%20mod.mjs"));
}
