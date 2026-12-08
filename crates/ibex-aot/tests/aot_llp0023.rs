//! Adversarial integration tests for LLP 0023 ported optimizations:
//! - Zero-FFI `inline_truthy` across all NaN-boxed value tags (including BigInt `0n`/`1n`)
//! - `InstanceOfCache` (C interpreter + AOT): multi-hop chains, primitive LHS ordering,
//!   dynamic `.prototype` swap, `Symbol.hasInstance`, Proxy chains, and `BoundCallback`
//! - Bounded ASCII DFA RegExp & 1-pass Latin-1 `Symbol.split`, fuel exhaustion & stepped fuel
//! - AOT `CallBuiltin` parity (`402`, `407`, `503`, `572`, `250`, `574`)
//! - Offline PGO shape-cardinality & monomorphic-callee feedback (`--aot-feedback`), runtime
//!   divergence soundness, hash-mismatch fallback, 128 KiB selective text budget, and
//!   `<anonymous>` `.cpuprofile` selector matching.
//!
//! All AOT tests run with UBSan (`-fsanitize=undefined -fsanitize-trap=undefined`) and under
//! `IBEX_GC_STRESS=1` as well as default and `--no-lockdown` modes.

use ibex_aot::{
    CompileAotOptions, EmitOptions, compile_aot_binary_with_emit,
    compile_selective_aot_binary_with_emit, emit_c_module_with_options, fnv1a64,
    parse_pgo_feedback, parse_selection_manifest, plan_selective_aot,
};
use ibex_compile::{CompileOptions, compile_source};
use ibex_vm::{HostConsole, RunOutcome, Vm, VmConfig, VmError};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex, OnceLock};

fn ensure_aot_rt_lib() -> PathBuf {
    static RT_LIB: OnceLock<PathBuf> = OnceLock::new();
    RT_LIB
        .get_or_init(|| {
            if let Ok(p) = std::env::var("IBEX_AOT_RT_LIB") {
                let pb = PathBuf::from(p);
                if pb.is_file() {
                    return pb;
                }
            }
            let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
            let root = manifest_dir.parent().unwrap().parent().unwrap();
            let status = Command::new("cargo")
                .args(["build", "-p", "ibex-aot-rt"])
                .current_dir(root)
                .status()
                .expect("failed to build ibex-aot-rt");
            assert!(status.success(), "cargo build -p ibex-aot-rt failed");
            let dbg = root.join("target/debug/libibex_aot_rt.a");
            assert!(dbg.is_file(), "missing {}", dbg.display());
            dbg
        })
        .clone()
}

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let id = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "ibex-aot-llp0023-{}-{tag}-{id}",
            std::process::id()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn compile_js(src: &str) -> Vec<u8> {
    compile_source(src, &CompileOptions::default()).expect("JS compilation failed")
}

fn run_interpreted_cfg(ibc: &[u8], lockdown: bool, gc_stress: bool) -> (String, u64) {
    let logs = Arc::new(Mutex::new(Vec::<String>::new()));
    let logs_c = logs.clone();
    let mut cfg = VmConfig {
        lockdown,
        ..VmConfig::default()
    };
    cfg.host_env.console = Some(HostConsole::new(move |_lvl, msg| {
        logs_c.lock().unwrap().push(msg.to_owned());
    }));
    let mut vm = Vm::new(cfg).unwrap();
    if gc_stress {
        vm.heap.gc_stress = true;
        vm.state.gc_stress = 1;
    }
    vm.run_module(ibc.to_vec()).expect("interpreter run failed");
    let out = logs.lock().unwrap().join("\n");
    (out, vm.fuel_spent())
}

fn run_aot_bin(bin: &Path, gc_stress: bool, no_lockdown: bool) -> String {
    let mut cmd = Command::new(bin);
    if no_lockdown {
        cmd.arg("--no-lockdown");
    }
    if gc_stress {
        cmd.env("IBEX_GC_STRESS", "1");
    }
    let out = cmd.output().expect("failed to execute AOT binary");
    assert!(
        out.status.success(),
        "AOT binary {} failed ({}):\nstdout:\n{}\nstderr:\n{}",
        bin.display(),
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim_end().to_owned()
}

#[test]
fn zero_ffi_truthy_and_instanceof_cache_adversarial() {
    let src = r#"
"use strict";
const out = [];

// 1. Zero-FFI inline_truthy across every NaN-boxed tag (including BigInt 0n / 1n / -1n).
const vals = [
  0, -0, NaN, 1, -1, 0.5, Infinity,
  "", "0", "x",
  null, undefined, false, true,
  Symbol("s"), {}, [], () => {},
  0n, 1n, -1n, 9007199254740993n,
];
let bits = "";
for (let i = 0; i < vals.length; i++) {
  bits += vals[i] ? "1" : "0";
}
out.push("truthy=" + bits);

// 2. InstanceOfCache: plain ctor, deep 9-hop chain (> 8 cache limit), primitive LHS before getter.
function Base() {}
class C1 extends Base {}
class C2 extends C1 {}
class C3 extends C2 {}
class C4 extends C3 {}
class C5 extends C4 {}
class C6 extends C5 {}
class C7 extends C6 {}
class C8 extends C7 {}
class C9 extends C8 {}

const inst1 = new C1();
const inst9 = new C9();
let hits = 0;
for (let i = 0; i < 40; i++) {
  if (inst1 instanceof Base) hits++;
  if (inst9 instanceof Base) hits++;
  if (inst9 instanceof C9) hits++;
  if (!({} instanceof Base)) hits++;
}
out.push("chain=" + hits);

// Primitive LHS MUST return false BEFORE touching rhs.prototype getter!
// Use an arrow function (which has no non-configurable .prototype property) so defineProperty succeeds.
let getterCalls = 0;
const PrimGuard = () => {};
Object.defineProperty(PrimGuard, "prototype", {
  get() { getterCalls++; return {}; },
  configurable: true,
});
let primBad = 0;
for (let i = 0; i < 10; i++) {
  if (null instanceof PrimGuard) primBad++;
  if (undefined instanceof PrimGuard) primBad++;
  if (42 instanceof PrimGuard) primBad++;
  if ("abc" instanceof PrimGuard) primBad++;
  if (true instanceof PrimGuard) primBad++;
  if (1n instanceof PrimGuard) primBad++;
}
out.push("prim=" + primBad + ":" + getterCalls);

// Dynamic .prototype swap after cache warmup must immediately reflect new prototype.
function Dyn() {}
const d1 = new Dyn();
let dynRes = "";
for (let i = 0; i < 8; i++) dynRes += (d1 instanceof Dyn) ? "1" : "0";
Dyn.prototype = {};
for (let i = 0; i < 4; i++) dynRes += (d1 instanceof Dyn) ? "1" : "0";
const d2 = new Dyn();
dynRes += (d2 instanceof Dyn) ? "1" : "0";
out.push("dyn=" + dynRes);

// Symbol.hasInstance override must invalidate cache and run custom hook.
function Custom() {}
const cu = new Custom();
let customBefore = 0;
for (let i = 0; i < 8; i++) if (cu instanceof Custom) customBefore++;
let customHookCalls = 0;
Object.defineProperty(Custom, Symbol.hasInstance, {
  value(x) { customHookCalls++; return x === 99; },
});
const customAfter = (cu instanceof Custom ? 1 : 0) + (99 instanceof Custom ? 2 : 0);
out.push("sym=" + customBefore + ":" + customAfter + ":" + customHookCalls);

// Proxy in prototype chain must invoke getPrototypeOf trap (cache bailout).
let proxyTraps = 0;
const pProto = new Proxy({}, {
  getPrototypeOf() { proxyTraps++; return Base.prototype; },
});
const pObj = Object.create(pProto);
const pRes = (pObj instanceof Base) + ":" + (pObj instanceof C1);
out.push("proxy=" + pRes + ":" + (proxyTraps > 0));

// Bound function (BoundCallback native fn) must follow target.prototype.
const BoundBase = Base.bind(null);
let boundHits = 0;
for (let i = 0; i < 8; i++) if (inst1 instanceof BoundBase) boundHits++;
out.push("bound=" + boundHits);

console.log(out.join("|"));
"#;

    let ibc = compile_js(src);
    let (interp_out, _) = run_interpreted_cfg(&ibc, true, false);
    let (interp_nolock, _) = run_interpreted_cfg(&ibc, false, false);
    let (interp_gc, _) = run_interpreted_cfg(&ibc, true, true);
    assert_eq!(interp_out, interp_nolock);
    assert_eq!(interp_out, interp_gc);
    assert!(interp_out.contains("truthy=0001111011000111110111"), "got: {interp_out}");
    assert!(interp_out.contains("chain=160"), "got: {interp_out}");
    assert!(interp_out.contains("prim=0:0"), "got: {interp_out}");
    assert!(interp_out.contains("dyn=1111111100001"), "got: {interp_out}");
    assert!(interp_out.contains("sym=8:2:2"), "got: {interp_out}");
    assert!(interp_out.contains("proxy=true:false:true"), "got: {interp_out}");
    assert!(interp_out.contains("bound=8"), "got: {interp_out}");

    let td = TempDir::new("truthy_instof");
    let bin = td.path().join("bin_ubsan");
    compile_aot_binary_with_emit(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(ensure_aot_rt_lib()),
            ubsan: true,
            ..Default::default()
        },
        &EmitOptions::default(),
    )
    .expect("AOT UBSan compile failed");
    assert_eq!(run_aot_bin(&bin, false, false), interp_out);
    assert_eq!(run_aot_bin(&bin, true, false), interp_out);
    assert_eq!(run_aot_bin(&bin, false, true), interp_out);
}

#[test]
fn ascii_dfa_regexp_and_fast_split_adversarial() {
    let src = r#"
"use strict";
const out = [];

// 1. Real-world DFA patterns: identifiers, CRLF, whitespace, URLs, CSV delimiters, alternations.
const reIdent = /[a-zA-Z0-9_$]+/g;
const reLine = /\r\n?|\n/g;
const reWs = /\s+/;
const reUrl = /^https?:\/\/[^/\s]+/;
const reAlt = /(?:foo|bar)+\d*/g;
const reZero = /a*/g;

const sample = "foo123 + bar_45 + foobar99\r\nline2\rline3\n  alpha   beta\tgamma  ";
out.push("ident=" + sample.match(reIdent).join(","));
out.push("lines=" + sample.split(reLine).length);
out.push("ws=" + "  alpha   beta\tgamma  ".trim().split(reWs).join("|"));
out.push("wsLim=" + "a  b   c    d".split(reWs, 2).join("|"));
out.push("url=" + reUrl.test("https://example.com/a") + ":" + reUrl.test("ftp://x"));
out.push("alt=" + sample.match(reAlt).join(","));
out.push("zero=" + "aba".split(reZero).join(","));

// 2. Non-ASCII haystack falls back cleanly to NFA with exact results.
const uni = "café  naïve\tüber";
out.push("uni=" + uni.split(/\s+/).join("|"));

// 3. Symbol.split override on a RegExp instance bypasses fast path cleanly.
const customRe = /\s+/;
let customSplitCalls = 0;
Object.defineProperty(customRe, Symbol.split, {
  value(s, lim) {
    customSplitCalls++;
    return [s.toUpperCase(), String(lim)];
  },
  configurable: true,
});
out.push("custom=" + "a b".split(customRe, 5).join(":") + ":" + customSplitCalls);

// 4. Global lastIndex preservation across repeated exec() calls + loop for stepped fuel.
const reG = /\d+/g;
const nums = [];
let m;
while ((m = reG.exec("x10y200z3000")) !== null) {
  nums.push(m[0] + "@" + m.index + "/" + reG.lastIndex);
}
let loopCnt = 0;
for (let k = 0; k < 200; k++) {
  if (reUrl.test("https://example.com/p" + k)) loopCnt += "a  b  c".split(reWs).length;
}
out.push("exec=" + nums.join(",") + ":" + loopCnt);

console.log(out.join("|"));
"#;

    let ibc = compile_js(src);
    let (interp_out, _) = run_interpreted_cfg(&ibc, true, false);
    assert!(interp_out.contains("lines=4"), "got: {interp_out}");
    assert!(interp_out.contains("ws=alpha|beta|gamma"), "got: {interp_out}");
    assert!(interp_out.contains("wsLim=a|b"), "got: {interp_out}");
    assert!(interp_out.contains("url=true:false"), "got: {interp_out}");
    assert!(interp_out.contains("alt=foo123,bar,foobar99"), "got: {interp_out}");
    assert!(interp_out.contains("zero=,b,"), "got: {interp_out}");
    assert!(interp_out.contains("uni=café|naïve|über"), "got: {interp_out}");
    assert!(interp_out.contains("custom=A B:5:1"), "got: {interp_out}");
    assert!(interp_out.contains("exec=10@1/3,200@4/7,3000@8/12:600"), "got: {interp_out}");

    // Bounded fuel exhaustion on a large DFA match / split must fail deterministically.
    let fuel_src = r#"
const big = "abc123 ".repeat(500);
big.split(/\s+/).length + (big.match(/[a-z0-9]+/g) || []).length;
"#;
    let fuel_ibc = compile_js(fuel_src);
    let mut vm_small = Vm::new(VmConfig {
        fuel_budget: 20,
        ..VmConfig::default()
    })
    .unwrap();
    assert!(matches!(
        vm_small.run_module(fuel_ibc),
        Err(VmError::BudgetExceeded)
    ));

    // Resumable stepped fuel with strict upper bound on pause count!
    // Use slice >= atomic RegExp step cost so each match/split completes within a slice while
    // still pausing & resuming multiple times across the script.
    let step_logs = Arc::new(Mutex::new(Vec::<String>::new()));
    let step_logs_c = step_logs.clone();
    let mut step_cfg = VmConfig {
        fuel_budget: 256,
        ..VmConfig::default()
    };
    step_cfg.host_env.console = Some(HostConsole::new(move |_lvl, msg| {
        step_logs_c.lock().unwrap().push(msg.to_owned());
    }));
    let mut vm_step = Vm::new(step_cfg).unwrap();
    let mut pauses = 0usize;
    const MAX_PAUSES: usize = 50_000;
    let mut res = vm_step.run_module_stepped(ibc.clone());
    while matches!(res, Ok(RunOutcome::OutOfFuel)) {
        pauses += 1;
        assert!(pauses <= MAX_PAUSES, "step-fuel exceeded MAX_PAUSES={MAX_PAUSES}");
        res = vm_step.resume_with_fuel(256);
    }
    assert!(pauses > 0, "expected at least one stepped-fuel pause");
    assert!(matches!(res, Ok(RunOutcome::Completed(_))), "stepped fuel failed: {res:?}");
    assert_eq!(step_logs.lock().unwrap().join("\n"), interp_out);

    // AOT + UBSan + GC stress parity.
    let td = TempDir::new("dfa_regexp");
    let bin = td.path().join("bin_ubsan");
    compile_aot_binary_with_emit(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(ensure_aot_rt_lib()),
            ubsan: true,
            ..Default::default()
        },
        &EmitOptions::default(),
    )
    .expect("AOT UBSan compile failed");
    assert_eq!(run_aot_bin(&bin, false, false), interp_out);
    assert_eq!(run_aot_bin(&bin, true, false), interp_out);
}

#[test]
fn aot_call_builtin_parity_and_pgo_feedback_soundness() {
    let src = r#"
"use strict";

// Exercises AOT CallBuiltin parity:
// - 402 PrivateBrandGet (#field / #method)
// - 407 ObjectRest ({ a, ...rest })
// - 503 SetGeneratorProto (function* gen)
// - 572 AwaitPromiseThen (async/await pending promise)
// - 250 Reflect.get
// - 574 Object spread ({ ...x, y: 1 })
class Box {
  #val;
  constructor(v) { this.#val = v; }
  #double() { return this.#val * 2; }
  read() { return this.#val + this.#double(); }
}

function* range(n) {
  for (let i = 0; i < n; i++) yield i * 3;
}

function leafAdd(a, b) {
  return a + b;
}

function readMono(o) { return o.x; }
function readDi(o) { return o.x; }
function readProto(o) { return o.p; }
function readAbsent(o) { return o.missing; }
function readOverflow(o) { return o.k14; }
function addProp(o, v) { o.added = v; return o.added; }
function coldBranch(o, flag) {
  if (flag) return o.rare + o.rare2;
  return o.x;
}

function makeOverflowObj(v) {
  const o = {};
  for (let i = 0; i < 16; i++) o["k" + i] = v + i;
  return o;
}

async function runCase(divergent) {
  const out = [];
  // Private brand + rest + spread + Reflect.get + generator + pending await
  const bx = new Box(divergent ? 9 : 4);
  const base = { a: 1, b: 2, c: 3, d: 4 };
  const { a, ...rest } = base;
  const spread = { ...rest, z: a + bx.read() };
  let gSum = 0;
  for (const v of range(5)) gSum += v;
  const pending = new Promise((resolve) => queueMicrotask(() => resolve(gSum + Reflect.get(spread, "z"))));
  const awaited = await pending;
  out.push("bi=" + awaited + ":" + Object.keys(rest).join(","));

  // PGO IC specialization + divergent runtime deopt test
  const protoBase = { p: 77 };
  const pInst = Object.create(protoBase);
  const ov = makeOverflowObj(10);
  let sum = 0;
  let fn = leafAdd;
  if (!divergent) {
    for (let i = 0; i < 20; i++) {
      sum += readMono({ x: i });
      sum += readDi(i % 2 === 0 ? { x: i } : { y: 1, x: i });
      sum += readProto(pInst);
      sum += readAbsent({ a: 1 }) === undefined ? 1 : 0;
      sum += readOverflow(ov);
      sum += addProp({}, i);
      sum += coldBranch({ x: i }, false);
      sum += fn(i, 1);
    }
  } else {
    // Production diverges from training on EVERY specialized site!
    protoBase.p = 88;
    const getterObj = {};
    Object.defineProperty(getterObj, "x", { get() { return 55; } });
    const otherFn = (x, y) => x * y + 3;
    for (let i = 0; i < 10; i++) {
      sum += readMono(i % 2 === 0 ? { z: 1, x: i } : getterObj);
      sum += readDi({ a: 1, b: 2, c: 3, x: i });
      sum += readProto({ p: 99 });
      sum += readAbsent({ missing: 7 });
      sum += readOverflow({ k14: 123 });
      sum += addProp({ added: 0 }, i);
      sum += coldBranch({ rare: i, rare2: 2 }, true);
      sum += (i % 2 === 0 ? fn : otherFn)(i, 2);
    }
  }
  out.push("sum=" + sum);
  return out.join("|");
}

const r0 = await runCase(false);
const r1 = await runCase(true);
console.log(r0 + "||" + r1);
"#;

    let ibc = compile_js(src);
    let mod_hash = fnv1a64(&ibc);

    // 1. Train in interpreter and export PGO IC feedback via Vm::write_pgo_ic_feedback.
    let logs = Arc::new(Mutex::new(Vec::<String>::new()));
    let logs_c = logs.clone();
    let mut cfg = VmConfig::default();
    cfg.host_env.console = Some(HostConsole::new(move |_lvl, msg| {
        logs_c.lock().unwrap().push(msg.to_owned());
    }));
    let mut vm = Vm::new(cfg).unwrap();
    vm.run_module(ibc.clone()).expect("training run failed");
    let interp_out = logs.lock().unwrap().join("\n");
    assert!(interp_out.contains("bi=43:b,c,d"), "got: {interp_out}");

    let mut pgo_bytes = Vec::new();
    vm.write_pgo_ic_feedback(&mut pgo_bytes)
        .expect("write_pgo_ic_feedback failed");
    let pgo_text = String::from_utf8(pgo_bytes).unwrap();
    assert!(pgo_text.contains(&format!("# hash={mod_hash:016x}")), "pgo:\n{pgo_text}");
    assert!(pgo_text.contains("\nic "), "expected IC records in:\n{pgo_text}");

    let fb = Arc::new(parse_pgo_feedback(&pgo_text).expect("parse_pgo_feedback failed"));
    assert!(fb.matches_hash(mod_hash));
    assert!(!fb.verified_fns.is_empty());
    assert!(!fb.ic_kinds.is_empty());

    // 2. Verify emitted C contains the CallBuiltin fast paths we ported.
    let c_src = emit_c_module_with_options(
        &ibc,
        &EmitOptions {
            pgo_feedback: Some(fb.clone()),
            ..Default::default()
        },
    )
    .expect("emit_c_module_with_options failed");
    assert!(c_src.contains("ibex_try_private_brand_get"));
    assert!(c_src.contains("ibex_try_object_rest_fast"));
    assert!(c_src.contains("ibex_try_set_generator_proto_fast"));
    assert!(c_src.contains("ibex_try_await_promise_pending_fast"));
    assert!(c_src.contains("ibex_try_call_builtin_extra"));

    // 3. Compile selective AOT (128 KiB cap) + UBSan WITH PGO feedback and verify parity under GC stress!
    let td = TempDir::new("pgo_feedback");
    let bin = td.path().join("bin_pgo_ubsan");
    let base_emit = EmitOptions {
        pgo_feedback: Some(fb),
        ..Default::default()
    };
    let report = compile_selective_aot_binary_with_emit(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(ensure_aot_rt_lib()),
            ubsan: true,
            ..Default::default()
        },
        &base_emit,
        None,
        Some(128),
    )
    .expect("selective PGO AOT UBSan build failed");
    let selected_count = report.compile_mask.iter().filter(|&&b| b).count();
    assert!(selected_count > 0);
    assert_eq!(run_aot_bin(&bin, false, false), interp_out);
    assert_eq!(run_aot_bin(&bin, true, false), interp_out);

    // 4. Verify hash-mismatching feedback is safely ignored (no panic, identical C output to None).
    let wrong_fb = Arc::new(
        parse_pgo_feedback("# ibex-pgo-feedback v1\n# hash=deadbeefcafebabe\nfn 0\nic 0 0 1\n")
            .unwrap(),
    );
    assert!(!wrong_fb.matches_hash(mod_hash));
    let c_none = emit_c_module_with_options(&ibc, &EmitOptions::default()).unwrap();
    let c_wrong = emit_c_module_with_options(
        &ibc,
        &EmitOptions {
            pgo_feedback: Some(wrong_fb),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(c_none, c_wrong);
}

#[test]
fn select_anonymous_raw_name_matches_cpuprofile() {
    let src = r#"
const arr = [
  function(n) {
    let s = 0;
    for (let i = 0; i < n; i++) s += i;
    return s;
  },
];
arr[0](100);
"#;
    let ibc = compile_js(src);
    let view = ibex_bc::verify_module_header(&ibc).unwrap();
    // Locate the anonymous function's line number (1-based in .ibc debug table, 0-based in .cpuprofile).
    let mut anon_line0 = None;
    for fid in 0..view.header.num_functions {
        if fid == view.header.entry_func {
            continue;
        }
        if let Some((line, _)) = view.lookup_line(fid, 0)
            && line > 0
        {
            anon_line0 = Some(line as i64 - 1);
            break;
        }
    }
    let line0 = anon_line0.expect("expected anonymous function debug line");
    let cpuprofile = format!(
        r#"{{"nodes":[
            {{"id":1,"callFrame":{{"functionName":"(root)","scriptId":"0","url":"","lineNumber":-1,"columnNumber":-1}},"hitCount":0,"children":[2]}},
            {{"id":2,"callFrame":{{"functionName":"<anonymous>","scriptId":"1","url":"","lineNumber":{line0},"columnNumber":0}},"hitCount":10}}
        ],"startTime":0,"endTime":5000,"samples":[2],"timeDeltas":[0]}}"#
    );
    let manifest = parse_selection_manifest(&cpuprofile).expect("parse cpuprofile failed");
    let report = plan_selective_aot(
        &ibc,
        Some(&manifest),
        Some(128),
        &CompileAotOptions::default(),
        &EmitOptions::default(),
    )
    .expect("plan_selective_aot failed");
    let selected_count = report.compile_mask.iter().filter(|&&b| b).count();
    assert!(
        selected_count >= 1,
        "expected <anonymous> function at line0={line0} to be selected"
    );
}

#[test]
fn plan_selective_aot_precaps_large_cpuprofile_and_respects_budget() {
    let mut src = String::from("\"use strict\";\nlet acc = 0;\n");
    for i in 0..80 {
        src.push_str(&format!(
            "function f{i}(x) {{ let s = x; for (let k = 0; k < 4; k++) s += (k * {i}) ^ 7; return s; }}\n"
        ));
    }
    for i in 0..80 {
        src.push_str(&format!("acc += f{i}({i});\n"));
    }
    let ibc = compile_js(&src);
    let view = ibex_bc::verify_module_header(&ibc).unwrap();
    let mut nodes = vec![
        r#"{"id":1,"callFrame":{"functionName":"(root)","scriptId":"0","url":"","lineNumber":-1,"columnNumber":-1},"hitCount":0,"children":[2]}"#.to_owned(),
    ];
    let mut samples = Vec::new();
    let mut deltas = Vec::new();
    let mut next_id = 2u32;
    for fid in 0..view.header.num_functions {
        if fid == view.header.entry_func {
            continue;
        }
        let meta = view.function_meta(fid).unwrap();
        let name = view.string_to_rust(meta.name_str).unwrap_or_default();
        if !name.starts_with('f') {
            continue;
        }
        let idx: u64 = name[1..].parse().unwrap_or(0);
        let line0 = view
            .lookup_line(fid, 0)
            .map_or(-1i64, |(l, _)| l as i64 - 1);
        // Make f0..f4 dramatically hotter than f5..f79.
        let weight = if idx < 5 { 10_000 - idx * 100 } else { 10 };
        nodes.push(format!(
            r#"{{"id":{next_id},"callFrame":{{"functionName":"{name}","scriptId":"1","url":"","lineNumber":{line0},"columnNumber":0}},"hitCount":1}}"#
        ));
        samples.push(next_id.to_string());
        deltas.push(if deltas.is_empty() {
            "0".to_owned()
        } else {
            weight.to_string()
        });
        next_id += 1;
    }
    let cpuprofile = format!(
        r#"{{"nodes":[{}],"startTime":0,"endTime":100000,"samples":[{}],"timeDeltas":[{}]}}"#,
        nodes.join(","),
        samples.join(","),
        deltas.join(",")
    );
    let manifest = parse_selection_manifest(&cpuprofile).unwrap();
    let cap_kb = 48u64;
    let report = plan_selective_aot(
        &ibc,
        Some(&manifest),
        Some(cap_kb),
        &CompileAotOptions::default(),
        &EmitOptions::default(),
    )
    .expect("plan_selective_aot on 80-fn cpuprofile failed");
    assert!(
        report.total_text_bytes <= cap_kb * 1024,
        "exceeded budget: {} > {}",
        report.total_text_bytes,
        cap_kb * 1024
    );
    // Hottest function f0 must be selected.
    assert!(
        report.entries.iter().any(|e| e.name == "f0" && e.compiled),
        "expected hottest function f0 to be compiled"
    );
}
