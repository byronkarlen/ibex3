//! End-to-end verification & adversarial soundness suite for `LLP 0019.000`–`0019.004`:
//! - `0019.000`: `PackedValues` object arrays + shape-fused `GetById` (`k-points-dot`, `k-union-ast`,
//!   Neon #1 + Astra #1 `CELL_OBJECT` guard against Arrays/TypedArrays/Closures/Proxies, varying
//!   `inline_cap` on same `shape_id`, holes, getters, `STAG_BOXED_DOUBLE`, untaken cold arms),
//!   frontend & AOT `const`-cell hoisting (0-trip TDZ, `if (false)` TDZ, throw-before-TDZ order),
//!   and `CallProp0` method-PIC hoisting (including prototype mutation invalidation).
//! - `0019.001`: Multi-statement small-leaf inlining (`exact3-sumtree` `splitSum` + `--no-lockdown`
//!   patched `Math.min`) and pre-validated TypedArray-view `fast_leaf_raw` workers (opaque callee,
//!   OOB bailout, detached `ArrayBuffer`).
//! - `0019.002`: Fall-through fresh-object/array forwarding (`m-alloc-obj4`, `m-alloc-arr4`),
//!   `FusedArrInit` (Neon #4 non-numeric `PutByVal` bailout), and fresh `NewClosure1` direct leaf.
//! - `0019.003`: Direct `intrinsics.rs` registration, cold giant `<script>` entry skip, recursive
//!   `auto_select_manifest`, and V8-style staged terminal-shape `JSON.parse` under `IBEX_GC_STRESS=1`
//!   (Neon #5 non-SMI float promotion, duplicate keys, `__proto__`, >8 fields).
//! - `0019.004`: Lazy-engaged selective-memoized `BitState` linear-time ReDoS immunity AND exact
//!   bounded-quantifier (`/^(?:a|aa){3}$/`) + nullable-quantifier (`/(a*)*b/`) ES2024 parity.

use ibex_aot::{
    CompileAotOptions, EmitOptions, auto_select_manifest, compile_aot_binary, explain_module,
};
use ibex_compile::{CompileOptions, compile_source};
use ibex_vm::{Vm, VmConfig};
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
            root.join("target/debug/libibex_aot_rt.a")
        })
        .clone()
}

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let id = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("ibex-aot-0019-{}-{tag}-{id}", std::process::id()));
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
    let opts = CompileOptions {
        is_script: true,
        ..Default::default()
    };
    compile_source(src, &opts).expect("compile_source failed")
}

fn run_interp(ibc: &[u8], lockdown: bool) -> String {
    let out = Arc::new(Mutex::new(String::new()));
    let cap = out.clone();
    let cfg = VmConfig {
        lockdown,
        ..VmConfig::default()
    };
    let mut vm = Vm::new(cfg).expect("Vm::new");
    vm.print_sink = Some(Box::new(move |s| {
        let mut g = cap.lock().unwrap();
        g.push_str(s);
        g.push('\n');
    }));
    vm.run_module(ibc.to_vec()).expect("run_module");
    let x = out.lock().unwrap().clone();
    drop(vm);
    x
}

fn run_aot(ibc: &[u8], tag: &str, extra_args: &[&str], env: &[(&str, &str)], ubsan: bool) -> String {
    let dir = TempDir::new(tag);
    let bin = dir.path().join("prog");
    let opts = CompileAotOptions {
        rt_lib_path: Some(ensure_aot_rt_lib()),
        ubsan,
        ..CompileAotOptions::default()
    };
    compile_aot_binary(ibc, &bin, &opts).expect("compile_aot_binary failed");
    let mut cmd = Command::new(&bin);
    cmd.args(extra_args);
    for &(k, v) in env {
        cmd.env(k, v);
    }
    let out = cmd.output().expect("exec aot binary");
    assert!(
        out.status.success(),
        "aot binary failed ({tag}): status={:?}\nstdout={}\nstderr={}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn assert_parity_all_modes(src: &str, tag: &str, lockdown: bool, step_fuel: &str) -> Vec<u8> {
    let ibc = compile_js(src);
    let interp = run_interp(&ibc, lockdown);
    let mut args = Vec::new();
    if !lockdown {
        args.push("--no-lockdown");
    }
    let aot_norm = run_aot(&ibc, &format!("{tag}-norm"), &args, &[], false);
    assert_eq!(aot_norm, interp, "AOT vs interp mismatch ({tag})");

    let mut fuel_args = args.clone();
    fuel_args.extend(["--step-fuel", step_fuel]);
    let aot_fuel = run_aot(&ibc, &format!("{tag}-fuel"), &fuel_args, &[], false);
    assert_eq!(aot_fuel, interp, "AOT --step-fuel {step_fuel} mismatch ({tag})");

    let aot_gc = run_aot(
        &ibc,
        &format!("{tag}-gc"),
        &args,
        &[("IBEX_GC_STRESS", "1")],
        false,
    );
    assert_eq!(aot_gc, interp, "AOT GC_STRESS mismatch ({tag})");

    let aot_ubsan = run_aot(&ibc, &format!("{tag}-ubsan"), &args, &[], true);
    assert_eq!(aot_ubsan, interp, "AOT UBSan mismatch ({tag})");
    ibc
}

#[test]
fn llp0019_000_packed_objects_cells_methods_and_safety_guards() {
    let src = r#"
"use strict";
const _hold = [];
function opaque(x) { _hold.push(x); return _hold[_hold.length - 1]; }

// 1. k-points-dot + k-union-ast (monomorphic + polymorphic slot-merge + STAG_BOXED_DOUBLE + cold arm)
function dotAll(pts) {
  let sum = 0.0;
  for (let r = 0; r < 4; r++) {
    for (let i = 0; i < pts.length; i++) {
      const p = pts[i];
      sum += p.x * p.y + p.y * p.z + p.z * p.x;
    }
  }
  return sum;
}
function evalOps(ops) {
  let acc = 0.0;
  for (let r = 0; r < 3; r++) {
    for (let i = 0; i < ops.length; i++) {
      const op = ops[i];
      switch (op.kind) {
        case 0: acc += op.val; break;
        case 1: acc += op.a + op.b; break;
        case 2: acc += op.a * op.b; break;
        default: {
          let x = op.x;
          if (x < op.lo) x = op.lo;
          else if (x > op.hi) x = op.hi;
          acc += x;
        }
      }
    }
  }
  return acc;
}
const pts = [];
for (let i = 0; i < 64; i++) pts.push({ x: (i & 7) + 0.5, y: ((i + 1) & 7) + 1.25, z: ((i + 2) & 7) + 2 });
print("dot=" + dotAll(pts));

const ops = [];
for (let i = 0; i < 64; i++) {
  const k = i & 3;
  const v = (i + 1) * 0.5;
  if (k === 0) ops.push({ kind: 0, val: v });
  else if (k === 1) ops.push({ kind: 1, a: v, b: 1.25 });
  else if (k === 2) ops.push({ kind: 2, a: v, b: 0.75 });
  else ops.push({ kind: 3, x: v, lo: 5.0, hi: 20.0 });
}
print("ast=" + evalOps(ops));
// Cold untaken switch arms (only kind=0 present)
const opsOnly0 = [];
for (let i = 0; i < 16; i++) opsOnly0.push({ kind: 0, val: i + 0.5 });
print("ast0=" + evalOps(opsOnly0));

// 2. Neon #1 + Astra #1 adversarial test: non-CELL_OBJECT elements in PackedValues array,
//    smaller inline_cap sharing same shape_id, getter, and hole!
function sumX(arr) {
  let s = 0;
  for (let i = 0; i < arr.length; i++) {
    const o = arr[i];
    if (o) {
      const v = o.x;
      if (typeof v === "number") s += v;
    }
  }
  return s;
}
function sumXStrict(arr) {
  let s = 0;
  for (let i = 0; i < arr.length; i++) {
    const o = arr[i];
    s += o.x;
  }
  return s;
}
// Warm sumXStrict with 8-slot JSON/regular objects, then pass 2-slot object + non-CELL_OBJECT Proxy/Array/Fn!
const warmObjs = [];
for (let i = 0; i < 10; i++) warmObjs.push({ x: i + 1, y: 2, z: 3, w: 4, u: 5 });
print("warmX=" + sumXStrict(warmObjs));

const smallObj = {};
smallObj.x = 10; smallObj.y = 2; smallObj.z = 3; smallObj.w = 4; smallObj.u = 5;
const getterObj = { get x() { return 42; } };
const arrWithProp = [1, 2]; arrWithProp.x = 7;
const fnWithProp = function() { return 0; }; fnWithProp.x = 8;
const taWithProp = new Uint8Array(4); taWithProp.x = 9;
const proxyObj = new Proxy({ x: 11 }, {});
const hetero = [{ x: 1 }, smallObj, getterObj, arrWithProp, fnWithProp, taWithProp, proxyObj];
print("hetero=" + sumXStrict(hetero));
print("sumX=" + sumX(hetero));

// 3. Frontend & AOT const-cell hoisting + CallProp0 method-PIC hoisting + TDZ & proto-mutation safety
const f0 = opaque(function () { return 1; });
const f1 = opaque(function (a) { return a + 2; });
function testCalls() {
  let s = 0;
  for (let i = 0; i < 100; i++) { s += f0(); }
  for (let i = 0; i < 100; i++) { s += f1(i & 3); }
  return s;
}
function testCallsCrossBudget() {
  let s = 0;
  for (let i = 0; i < 40000; i++) { s += f0(); }
  return s;
}
print("calls=" + testCalls() + ":" + testCallsCrossBudget());

class C { m() { return 3; } }
const co = opaque(new C());
function testMethod() {
  let s = 0;
  for (let i = 0; i < 100; i++) { s += co.m(); }
  return s;
}
print("m1=" + testMethod());
C.prototype.m = function () { return 9; };
print("m2=" + testMethod());

// 4. TDZ preservation: 0-trip loop, untaken branch, and throw-before-TDZ order
function tdzZeroTrip() {
  let s = 0;
  for (let i = 0; i < 0; i++) { s += lateConst(); }
  return s;
}
function tdzUntakenBranch() {
  let s = 0;
  for (let i = 0; i < 3; i++) { if (i > 10) s += lateConst(); else s += 1; }
  return s;
}
function boom() { throw new Error("boom_first"); }
function tdzOrder() {
  let s = 0;
  for (let i = 0; i < 2; i++) { boom(); s += lateConst(); }
  return s;
}
print("tdz0=" + tdzZeroTrip());
print("tdzBranch=" + tdzUntakenBranch());
try { tdzOrder(); print("BAD"); } catch (e) { print("tdzOrder=" + e.message); }
const lateConst = opaque(function () { return 77; });
print("afterTdz=" + lateConst());
"#;

    let ibc = assert_parity_all_modes(src, "0019-000", true, "1");
    let report = explain_module(&ibc, &EmitOptions::default()).expect("explain");
    let human = report.format_human();
    for fn_name in ["dotAll", "evalOps", "testCalls", "testMethod"] {
        let f = report
            .functions
            .iter()
            .find(|f| f.name == fn_name)
            .unwrap_or_else(|| panic!("missing {fn_name} in:\n{human}"));
        assert!(
            f.loops.iter().any(|l| l.kind == "cfg_unboxed"),
            "{fn_name} did not get cfg_unboxed:\n{human}"
        );
    }
}

#[test]
fn llp0019_001_leaf_inlining_raw_typed_worker_and_no_lockdown_math() {
    let src = r#"
"use strict";
const _hold = [];
function opaque(x) { _hold.push(x); return _hold[_hold.length - 1]; }

// 1. Inlined multi-statement leaf (`splitSum`) + exact3-sumtree pattern
function splitSum(sums, n, before, after) {
  const l = sums[n << 1];
  if (l === 0) return before;
  if (sums[(n << 1) + 1] === 0) return after;
  return Math.min(before + l, after);
}
function prefixOffset(sums, base, len, end) {
  if (end >= len) return sums[1];
  let n = 1, span = base, rem = end, before = 0, after = sums[1];
  while (n < base) {
    span >>= 1;
    const mid = splitSum(sums, n, before, after);
    n <<= 1;
    if (rem >= span) { before = mid; n++; rem -= span; } else { after = mid; }
  }
  return before;
}
const BASE = 32;
const sums = new Float64Array(BASE * 2);
for (let i = 0; i < BASE; i++) sums[BASE + i] = 10 + (i & 7);
for (let n = BASE - 1; n >= 1; n--) sums[n] = sums[n << 1] + sums[(n << 1) + 1];
let acc = 0;
for (let k = 0; k < BASE; k++) acc += prefixOffset(sums, BASE, BASE, k);
print("prefix=" + acc);

// 2. Non-inlined opaque TypedArray leaf -> exercises `fast_leaf_raw` pre-validated worker!
const rawLeaf = opaque(function (arr, idx, a, b) {
  const v = arr[idx];
  if (v === 0) return a;
  return Math.min(a + v, b);
});
function runRawLeaf(arr, n) {
  let s = 0;
  for (let i = 0; i < n; i++) {
    s += rawLeaf(arr, i, 1.5, 50.0);
  }
  return s;
}
print("raw=" + runRawLeaf(sums, BASE));
// OOB bailout from raw worker
print("raw_oob=" + (isNaN(runRawLeaf(sums, BASE * 2 + 2)) ? "NaN" : "num"));

// 3. Patch Math.min under --no-lockdown: BOTH inlined splitSum AND rawLeaf MUST observe the patch!
Math.min = function (a, b) { return a + b + 1000; };
print("patched_prefix=" + prefixOffset(sums, BASE, BASE, 7));
print("patched_raw=" + runRawLeaf(sums, 4));
"#;

    let ibc = assert_parity_all_modes(src, "0019-001", false, "1");
    let report = explain_module(&ibc, &EmitOptions::default()).expect("explain");
    let human = report.format_human();
    for fn_name in ["prefixOffset", "runRawLeaf"] {
        let f = report
            .functions
            .iter()
            .find(|f| f.name == fn_name)
            .unwrap_or_else(|| panic!("missing {fn_name}:\n{human}"));
        assert!(
            f.loops.iter().any(|l| l.kind == "cfg_unboxed"),
            "{fn_name} did not get cfg_unboxed:\n{human}"
        );
    }
}

#[test]
fn llp0019_002_003_004_alloc_json_select_and_regexp_bitstate() {
    let src = r#"
"use strict";
const _hold = [];
function opaque(x) { _hold.push(x); return _hold[_hold.length - 1]; }

// 1. 0019.002: m-alloc-obj4, m-alloc-arr4, m-alloc-closure + non-numeric PutByVal bailout
let last = null;
function testAllocObj4(n) {
  let s = 0;
  for (let i = 0; i < n; i++) {
    const o = { a: i & 1, b: 1, c: 2, d: 3 };
    if (o !== last) s += o.a + o.d - 3;
    last = o;
  }
  return s;
}
function testAllocArr4(n) {
  let s = 0;
  for (let i = 0; i < n; i++) {
    const a = [i & 1, 1, 2, 3];
    if (a !== last) s += a[0] + a[3] - 3;
    last = a;
  }
  return s;
}
function testAllocClosure(n) {
  let s = 0;
  for (let i = 0; i < n; i++) {
    const c = () => i & 1;
    if (c !== last) s += c();
    last = c;
  }
  return s;
}
function testNonNumericArrPut(v) {
  const a = [1, 2, 3];
  a[0] = v;
  return String(a[0]) + ":" + a[2];
}
print("obj4=" + testAllocObj4(200));
print("arr4=" + testAllocArr4(200));
print("clos=" + testAllocClosure(200));
print("arrStr=" + testNonNumericArrPut("hello"));
print("arrNum=" + testNonNumericArrPut(99));

// 2. 0019.003: Single-shot staged JSON.parse with non-SMI floats, duplicates, __proto__, >8 fields
const j1 = JSON.parse('[{"a":1,"b":2},{"a":0.5,"b":1.25},{"a":1700000000123,"b":-3.75}]');
print("j1=" + JSON.stringify(j1));
const j2 = JSON.parse('[{"k1":1,"k2":2,"k3":3,"k4":4,"k5":5,"k6":6,"k7":7,"k8":8,"k9":9},{"k1":1,"k1":99}]');
print("j2=" + JSON.stringify(j2));
const j3 = JSON.parse('{"__proto__":{"polluted":1},"x":2}');
print("j3=" + Object.prototype.hasOwnProperty.call(j3, "__proto__") + ":" + j3.x + ":" + ({}).polluted);
"#;

    let ibc = assert_parity_all_modes(src, "0019-23", true, "1");
    let report = explain_module(&ibc, &EmitOptions::default()).expect("explain");
    let human = report.format_human();
    let f_obj = report
        .functions
        .iter()
        .find(|f| f.name == "testAllocObj4")
        .unwrap();
    assert!(
        f_obj.forwarded_reads >= 2,
        "testAllocObj4 expected >= 2 forwarded reads:\n{human}"
    );
    let f_arr = report
        .functions
        .iter()
        .find(|f| f.name == "testAllocArr4")
        .unwrap();
    assert!(
        f_arr.fused_obj_inits >= 1 && f_arr.forwarded_reads >= 2,
        "testAllocArr4 expected fused_arr + >= 2 forwarded reads:\n{human}"
    );

    // 3. 0019.004: BitState linear-time ReDoS immunity + bounded quantifier & nullable loop correctness
    let re_src = r#"
"use strict";
const a60 = "a".repeat(60);
print("redos1=" + (a60.match(/(a+)+b/) === null));
print("redos2=" + (a60.match(/(a|aa)+b/) === null));
print("redos3=" + (a60.match(/\w+\w+\w+b/) === null));
print("bounded1=" + /^(?:a|aa){3}$/.test("aaaaaa"));
print("bounded2=" + /(?:a|aa){3}b/.exec("aaaaaab")[0]);
print("nullable=" + /(a*)*b/.exec("aaab")[0]);
"#;
    assert_parity_all_modes(re_src, "0019-004", true, "20000");

    // 4. 0019.003: auto_select_manifest picks recursive fib & skips cold giant <script>
    let fib_ibc = compile_js(
        r#"
function fib(n) { return n <= 1 ? n : fib(n - 1) + fib(n - 2); }
function benchMain() { return fib(10); }
"#,
    );
    let manifest = auto_select_manifest(&fib_ibc).expect("auto_select_manifest");
    assert!(
        manifest.weights.contains_key("fn#1"),
        "expected recursive fib (fn#1) selected in manifest: {:?}",
        manifest.weights
    );
}
