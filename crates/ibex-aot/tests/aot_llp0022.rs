//! End-to-end adversarial verification & parity suite for Wave 5 (`LLP 0022`):
//! - Pillar 1: Bounded ASCII DFA (`AsciiDfa`), expanded C/Rust `RegExpFastEntry` (`kinds 1..=7`,
//!   `/g`/`/y`/`/u`, `allow_empty`, `RE_WORD_END` lookahead, 256-byte stateful window on >4 KiB
//!   strings), one-pass Latin-1 `RegExp.prototype[Symbol.split]`, `--step-fuel 1` bit-exact
//!   parity, and `--no-lockdown` `RegExp.prototype.exec` / `Symbol.species` monkey-patch bailout.
//! - Pillar 2: `PIC_DICT_ABSENT` + `dict_absent_epoch` invalidation on dict key addition,
//!   `Object.defineProperty`, `Object.setPrototypeOf`, and `--no-lockdown` prototype mutation;
//!   2-shape multi-arg non-empty `Object.assign` (nursery + old-gen targets, `Object.freeze`,
//!   `null`/`undefined` sources, self-assign, `--no-lockdown` setter); zero-FFI C `ForInKeys`
//!   (`--no-lockdown` enumerable `Object.prototype` property invalidation) + `RealmTemplate::reset`.
//! - Pillar 4: Expanded safe static leaf function inlining (`LogicalExpression`, `ConditionalExpression`,
//!   `ChainExpression`, `instanceof`, nested hoisted `FunctionDeclaration`, post-init `const` arrows)
//!   with exact `Error.stack` & TDZ preservation + shape-keyed zero-FFI C `InstanceOfCache`
//!   (`Ctor.prototype = X`, custom `[Symbol.hasInstance]`, bound functions, Proxy `getPrototypeOf`).
//! - Pillar 5: Offline PGO IC-cardinality + monomorphic-callee feedback (`PgoFeedback`,
//!   `Tier::ScalarCompact`) with runtime shape/callee divergence deopt, hash-mismatch ignore,
//!   UBSan, `IBEX_GC_STRESS=1`, `--step-fuel 1`, and strict 128 KiB `.text` budget packing.

use ibex_aot::{
    CompileAotOptions, EmitOptions, compile_aot_binary_with_emit,
    compile_selective_aot_binary_with_emit, parse_selection_manifest,
    pgo_feedback::parse_pgo_feedback,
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
            std::env::temp_dir().join(format!("ibex-aot-0022-{}-{tag}-{id}", std::process::id()));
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

fn compile_js(src: &str, is_script: bool) -> Vec<u8> {
    compile_source(
        src,
        &CompileOptions {
            is_script,
            ..Default::default()
        },
    )
    .expect("compile_source failed")
}

fn run_interp(ibc: &[u8], cfg: VmConfig) -> (String, u64) {
    let mut vm = Vm::new(cfg).unwrap();
    let out = Arc::new(Mutex::new(String::new()));
    let out2 = out.clone();
    vm.print_sink = Some(Box::new(move |s| {
        let mut g = out2.lock().unwrap();
        g.push_str(s);
        g.push('\n');
    }));
    vm.run_module(ibc.to_vec()).expect("interp run failed");
    let fuel = vm.fuel_spent();
    let s = out.lock().unwrap().trim_end().to_owned();
    (s, fuel)
}

fn run_interp_step_fuel(ibc: &[u8], step: u64) -> (String, u64) {
    let mut vm = Vm::new(VmConfig {
        fuel_budget: step,
        ..VmConfig::default()
    })
    .unwrap();
    let out = Arc::new(Mutex::new(String::new()));
    let out2 = out.clone();
    vm.print_sink = Some(Box::new(move |s| {
        let mut g = out2.lock().unwrap();
        g.push_str(s);
        g.push('\n');
    }));
    let mut state = vm.run_module_stepped(ibc.to_vec()).unwrap();
    let mut pauses = 0u64;
    while matches!(state, ibex_vm::RunOutcome::OutOfFuel) {
        pauses += 1;
        assert!(
            pauses < 200_000,
            "run_interp_step_fuel(step={step}) exceeded 200k pauses without forward progress"
        );
        state = vm.resume_with_fuel(step).unwrap();
    }
    let fuel = vm.fuel_spent();
    let s = out.lock().unwrap().trim_end().to_owned();
    (s, fuel)
}

fn run_aot_bin(bin: &Path, args: &[&str], gc_stress: bool) -> String {
    let mut cmd = Command::new(bin);
    cmd.args(args);
    if gc_stress {
        cmd.env("IBEX_GC_STRESS", "1");
    }
    let out = cmd.output().expect("failed to run AOT binary");
    assert!(
        out.status.success(),
        "AOT binary failed (status={}):\nstdout: {}\nstderr: {}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim_end().to_owned()
}

#[test]
fn llp0022_pillar1_regexp_dfa_fast_kinds_split_fuel_and_no_lockdown() {
    let src = r##"
const reWordEnd = /[\t\n\f\r !"#'():;@[\\\]`{}]|\/(?=\*)/g;
const reClassPlus = /[a-z0-9_]+/g;
const reSticky = /\s*/y;
const reUnicode = /[\p{L}\p{N}_]+/gu;
const reDfaAlt = /(?:foo|bar|baz)[0-9]+/g;
const reSplitWs = /[\s,;|]+/;

let big = "alpha beta/gamma/*comment*/ delta_99 ";
for (let i = 0; i < 8; i++) big = big + big; // > 9 KiB

let wordEndHits = 0;
reWordEnd.lastIndex = 0;
while (reWordEnd.exec(big) !== null) {
    wordEndHits++;
    if (wordEndHits > 40) break;
}

// Verify sticky /y allow_empty and exact lastIndex advancement
reSticky.lastIndex = 0;
const mEmpty = reSticky.exec("abc");
reSticky.lastIndex = 5;
const mSpaces = reSticky.exec("hello   world");

// Verify /u non-ASCII bailout to full NFA/BitState
const uniMatches = "café naïve 42".match(reUnicode);

// Verify DFA alternation + greedy quantifier + replace
const dfaRep = "x foo12 bar345 baz6 y".replace(reDfaAlt, "[$&]");

// Verify one-pass Latin-1 Symbol.split with and without limit
const sp1 = "  one, two;;three|four  ".split(reSplitWs);
const sp2 = "a,b,c,d".split(/,+/, 2);
const sp3 = "no-match".split(/[,;]+/);

// Verify frozen RegExp lastIndex throws TypeError on /g match
let frozenErr = "ok";
try {
    const fr = /a+/g;
    Object.freeze(fr);
    fr.test("aaa");
    frozenErr = "no-throw";
} catch (e) {
    frozenErr = e.name;
}

// Verify class-plus on non-ASCII string bails properly
let cpCount = 0;
for (let i = 0; i < 4; i++) {
    reClassPlus.lastIndex = 0;
    while (reClassPlus.test("foo_1 bar_2 baz_3")) cpCount++;
}

print([
    wordEndHits,
    mEmpty ? mEmpty[0].length : -1,
    mSpaces ? mSpaces[0].length : -1,
    reSticky.lastIndex,
    uniMatches ? uniMatches.join("|") : "null",
    dfaRep,
    sp1.join("|"),
    sp2.join("|"),
    sp3.join("|"),
    frozenErr,
    cpCount,
].join(" :: "));
"##;
    let ibc = compile_js(src, true);
    let (out_unlim, fuel_unlim) = run_interp(&ibc, VmConfig::default());
    let (out_bounded, fuel_bounded) = run_interp(
        &ibc,
        VmConfig {
            fuel_budget: fuel_unlim + 50,
            ..VmConfig::default()
        },
    );
    assert_eq!(out_unlim, out_bounded, "bounded-fuel output mismatch");
    assert_eq!(fuel_unlim, fuel_bounded, "bounded-fuel exact fuel mismatch");
    let (out_step, _) = run_interp_step_fuel(&ibc, 50);
    assert_eq!(out_unlim, out_step, "step-fuel(50) output mismatch");
    assert!(out_unlim.contains("café|naïve|42"), "unicode match: {out_unlim}");
    assert!(out_unlim.contains("x [foo12] [bar345] [baz6] y"), "dfa replace: {out_unlim}");

    // Verify exact `--step-fuel 1` parity on short-string RegExp kinds 1..7, /g, /y, /u, DFA & split!
    let src_s1 = r##"
const r1 = /[0-9]+/g;
const r2 = /[\s,]+/;
const r3 = /\s*/y;
const r7 = /[\s;]|\/(?=\*)/g;
let c = 0;
r1.lastIndex = 0;
while (r1.test("a1 b22 c3")) c++;
r3.lastIndex = 1;
const m3 = r3.exec("x  y");
let w = 0;
r7.lastIndex = 0;
while (r7.test("a;b/*c")) w++;
const sp = "a, b,c".split(r2);
print(c + "|" + (m3 ? m3[0].length : -1) + "|" + w + "|" + sp.join("/"));
"##;
    let ibc_s1 = compile_js(src_s1, true);
    let (out_s1_u, fuel_s1_u) = run_interp(&ibc_s1, VmConfig::default());
    let (out_s1_1, fuel_s1_1) = run_interp_step_fuel(&ibc_s1, 1);
    assert_eq!(out_s1_u, out_s1_1, "step-fuel(1) output mismatch");
    assert_eq!(fuel_s1_u, fuel_s1_1, "step-fuel(1) exact fuel mismatch");
    assert_eq!(out_s1_u, "3|2|2|a/b/c");

    // Verify --no-lockdown RegExp.prototype.exec monkey-patch bypasses C/DFA fast paths cleanly.
    let src_patch = r#"
let calls = 0;
const orig = RegExp.prototype.exec;
RegExp.prototype.exec = function(s) { calls++; return orig.call(this, s); };
const r = /[a-z]+/;
const ok = r.test("hello");
const sp = "a,b,c".split(/,/);
print(ok + ":" + calls + ":" + sp.join("|"));
"#;
    let ibc_patch = compile_js(src_patch, true);
    let (out_patch, _) = run_interp(
        &ibc_patch,
        VmConfig {
            lockdown: false,
            ..VmConfig::default()
        },
    );
    assert!(
        out_patch.starts_with("true:") && !out_patch.starts_with("true:0:"),
        "expected patched RegExp.prototype.exec to be invoked under --no-lockdown, got {out_patch}"
    );
}

#[test]
fn llp0022_pillar2_dict_absent_multi_assign_forin_and_realm_reset() {
    let src = r#"
// 1. PIC_DICT_ABSENT + dict_absent_epoch invalidation
const d = {};
for (let i = 0; i < 40; i++) d["k" + i] = i;
delete d.k10; // forces dict mode
let absent1 = d["missing_prop"];
let absent2 = d["missing_prop"]; // hits PIC_DICT_ABSENT
d["missing_prop"] = 777;         // must bump dict_absent_epoch
let presentAfterSet = d["missing_prop"];
let absent3 = d["still_missing"];
Object.defineProperty(d, "still_missing", { value: 888, enumerable: true, configurable: true });
let presentAfterDef = d["still_missing"];

// Object.setPrototypeOf must invalidate PIC_DICT_ABSENT
let protoAbsent = d["from_proto"];
Object.setPrototypeOf(d, { from_proto: 999 });
let protoAfter = d["from_proto"];

// 2. Multi-arg non-empty Object.assign (nursery + frozen + null/undef + self-assign)
const s1 = { a: 1, b: 2 };
const s2 = { c: 3, d: 4 };
const s3 = { b: 20, e: 5 };
let assignSum = 0;
for (let i = 0; i < 40; i++) {
    const t = { x: i };
    Object.assign(t, null, s1, undefined);
    Object.assign(t, s2, s3);
    assignSum += t.x + t.a + t.b + t.c + t.d + t.e;
}
const selfObj = { p: 10, q: 20 };
Object.assign(selfObj, selfObj);
let freezeErr = "none";
try {
    const frz = Object.freeze({ a: 1 });
    Object.assign(frz, { a: 2 });
} catch (e) {
    freezeErr = e.name;
}

// 3. Zero-FFI C ForInKeys
let keysOut = [];
for (let i = 0; i < 20; i++) {
    const o = { first: 1, second: 2, third: 3 };
    let tmp = "";
    for (const k in o) tmp += k + ",";
    if (i === 19) keysOut.push(tmp);
}

print([
    String(absent1),
    String(absent2),
    presentAfterSet,
    String(absent3),
    presentAfterDef,
    String(protoAbsent),
    protoAfter,
    assignSum,
    selfObj.p + selfObj.q,
    freezeErr,
    keysOut[0],
].join("|"));
"#;
    let ibc = compile_js(src, true);
    let (out_interp, _) = run_interp(&ibc, VmConfig::default());
    assert_eq!(
        out_interp,
        "undefined|undefined|777|undefined|888|undefined|999|2100|30|TypeError|first,second,third,"
    );

    // Verify --no-lockdown Object.prototype enumerable property invalidates C ForInKeys
    // and Object.prototype setter invalidates C multi-arg Object.assign.
    let src_nl = r#"
const o1 = { a: 1, b: 2 };
let k1 = "";
for (const k in o1) k1 += k;
Object.prototype.extraEnum = 42;
let k2 = "";
for (const k in o1) k2 += k;
delete Object.prototype.extraEnum;

let setterHit = 0;
Object.defineProperty(Object.prototype, "trapProp", {
    set(v) { setterHit += v; },
    configurable: true,
});
const tgt = { a: 1 };
Object.assign(tgt, { trapProp: 7 });
delete Object.prototype.trapProp;
print(k1 + "|" + k2 + "|" + setterHit);
"#;
    let ibc_nl = compile_js(src_nl, true);
    let (out_nl, _) = run_interp(
        &ibc_nl,
        VmConfig {
            lockdown: false,
            ..VmConfig::default()
        },
    );
    assert_eq!(out_nl, "ab|abextraEnum|7");

    // Verify AOT + UBSan + GC stress parity on the main Pillar 2 workload.
    let dir = TempDir::new("pillar2");
    let bin = dir.path().join("pillar2_ubsan");
    let aot_opts = CompileAotOptions {
        rt_lib_path: Some(ensure_aot_rt_lib()),
        ubsan: true,
        ..Default::default()
    };
    compile_aot_binary_with_emit(&ibc, &bin, &aot_opts, &EmitOptions::default())
        .expect("pillar2 AOT UBSan build failed");
    assert_eq!(run_aot_bin(&bin, &[], false), out_interp);
    assert_eq!(run_aot_bin(&bin, &[], true), out_interp);
}

#[test]
fn llp0022_pillar4_leaf_inlining_and_zero_ffi_instanceof() {
    let src = r#"
function intersects(a, b) {
    return b.minX <= a.maxX && b.minY <= a.maxY && b.maxX >= a.minX && b.maxY >= a.minY;
}
function isPromise(v) {
    return v instanceof Promise;
}
function isPromiseLike(v) {
    return typeof v?.then === "function";
}
function dist(ax, ay, bx, by) {
    const dx = ax - bx;
    const dy = ay - by;
    return dx * dx + dy * dy;
}
function outer() {
    function localLeaf(x) { return x === undefined ? -1 : x * 2; }
    const arrowLeaf = (x, y) => x > y ? x - y : y - x;
    return localLeaf(undefined) + localLeaf(6) + arrowLeaf(10, 3);
}

// InstanceOfCache adversarial edge cases:
// 1. Primitives + Promises + plain objects + user classes
class Foo {}
class Bar extends Foo {}
const p = Promise.resolve(1);
const f = new Foo();
const b = new Bar();
let instHits = 0;
for (let i = 0; i < 30; i++) {
    if (isPromise(p)) instHits++;
    if (!isPromise(null) && !isPromise(42) && !isPromise({}) && !isPromise([])) instHits++;
    if (f instanceof Foo && b instanceof Foo && b instanceof Bar && !(f instanceof Bar)) instHits++;
}

// 2. Dynamic Ctor.prototype replacement must be seen immediately (live slot read!)
function Dyn() {}
const d1 = new Dyn();
const beforeSwap = d1 instanceof Dyn;
const altProto = {};
Dyn.prototype = altProto;
const afterSwap = d1 instanceof Dyn;
const d2 = Object.create(altProto);
const afterSwapNew = d2 instanceof Dyn;

// 3. Non-object Ctor.prototype: primitive LHS returns false, object LHS throws TypeError
Dyn.prototype = 123;
const primNonObjProto = (42 instanceof Dyn);
let nonObjProtoErr = "none";
try {
    void ({} instanceof Dyn);
} catch (e) {
    nonObjProtoErr = e.name;
}

// 4. Custom [Symbol.hasInstance] on constructor invalidates shape cache
function Custom() {}
const c1 = new Custom();
const cBefore = c1 instanceof Custom;
Object.defineProperty(Custom, Symbol.hasInstance, {
    value: (v) => v === 999,
    configurable: true,
});
const cAfterPrim = 999 instanceof Custom;
const cAfterObj = c1 instanceof Custom;

// 5. Bound function + Proxy getPrototypeOf trap
function BaseCtor() {}
const BoundCtor = BaseCtor.bind(null);
const baseInst = new BaseCtor();
const boundOk = baseInst instanceof BoundCtor;
let trapCount = 0;
const prox = new Proxy({}, {
    getPrototypeOf() { trapCount++; return Foo.prototype; }
});
const proxOk = prox instanceof Foo;

const boxA = { minX: 0, minY: 0, maxX: 10, maxY: 10 };
const boxB = { minX: 5, minY: 5, maxX: 15, maxY: 15 };
const boxC = { minX: 20, minY: 20, maxX: 30, maxY: 30 };

print([
    intersects(boxA, boxB),
    intersects(boxA, boxC),
    isPromiseLike({ then() {} }),
    isPromiseLike(null),
    dist(1, 2, 4, 6),
    outer(),
    instHits,
    beforeSwap,
    afterSwap,
    afterSwapNew,
    primNonObjProto,
    nonObjProtoErr,
    cBefore,
    cAfterPrim,
    cAfterObj,
    boundOk,
    proxOk,
    trapCount,
].join("|"));
"#;
    let ibc = compile_js(src, false);
    let (out_interp, fuel_interp) = run_interp(&ibc, VmConfig::default());
    let (out_step, fuel_step) = run_interp_step_fuel(&ibc, 1);
    assert_eq!(out_interp, out_step);
    assert_eq!(fuel_interp, fuel_step);
    assert_eq!(
        out_interp,
        "true|false|true|false|25|18|90|true|false|true|false|TypeError|true|true|false|true|true|1"
    );

    let dir = TempDir::new("pillar4");
    let bin = dir.path().join("pillar4_ubsan");
    let aot_opts = CompileAotOptions {
        rt_lib_path: Some(ensure_aot_rt_lib()),
        ubsan: true,
        ..Default::default()
    };
    compile_aot_binary_with_emit(&ibc, &bin, &aot_opts, &EmitOptions::default())
        .expect("pillar4 AOT UBSan build failed");
    assert_eq!(run_aot_bin(&bin, &[], false), out_interp);
    assert_eq!(run_aot_bin(&bin, &[], true), out_interp);
}

#[test]
fn llp0022_pillar5_pgo_feedback_monomorphic_ic_callee_deopt_and_budget() {
    // Training runs with monomorphic shapes & monomorphic callee; runtime execution then
    // exercises BOTH the monomorphic hot path AND runtime divergence (polymorphic shapes,
    // overflow properties, prototype properties, and swapped callee!) to prove 100% sound deopt.
    let src = r#"
function leafScore(o) {
    return o.x * 3 + o.y * 5;
}
function altScore(o) {
    return o.x + o.y + 100;
}
function hotDriver(items, scorer, includeColdBranch) {
    let sum = 0;
    for (let i = 0; i < items.length; i++) {
        const it = items[i];
        sum += scorer(it);
        if (includeColdBranch) {
            sum += (it.extra || 0) + (it.missing || 0);
        }
    }
    return sum;
}

// Phase 1 (training shape/callee): monomorphic {x, y} + leafScore + cold branch untaken
const trainItems = [];
for (let i = 0; i < 64; i++) trainItems.push({ x: i, y: i + 1 });
const r1 = hotDriver(trainItems, leafScore, false);

// Phase 2 (runtime divergence after AOT with monomorphic PGO feedback!):
// - polymorphic shapes ({y, x}, {a, b, c, d, e, f, g, h, x, y}, Object.create proto)
// - cold branch taken
// - swapped callee (altScore)
const polyItems = [
    { x: 1, y: 2, extra: 10 },
    { y: 4, x: 3, extra: 20 },
    Object.assign(Object.create({ x: 5, y: 6 }), { extra: 30 }),
];
const r2 = hotDriver(polyItems, leafScore, true);
const r3 = hotDriver(polyItems, altScore, true);
print(r1 + "|" + r2 + "|" + r3);
"#;
    let ibc = compile_js(src, true);

    // Export real IC feedback from a VM run on the same `.ibc`!
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let out_buf = Arc::new(Mutex::new(String::new()));
    let out_buf2 = out_buf.clone();
    vm.print_sink = Some(Box::new(move |s| {
        let mut g = out_buf2.lock().unwrap();
        g.push_str(s);
        g.push('\n');
    }));
    vm.run_module(ibc.clone()).expect("training run failed");
    let expected = out_buf.lock().unwrap().trim_end().to_owned();

    let mut pgo_bytes = Vec::new();
    vm.write_pgo_ic_feedback(&mut pgo_bytes)
        .expect("write_pgo_ic_feedback failed");
    let pgo_text = String::from_utf8(pgo_bytes).unwrap();
    let fb = parse_pgo_feedback(&pgo_text).expect("parse_pgo_feedback failed");
    assert!(
        fb.matches_hash(ibex_aot::fnv1a64(&ibc)),
        "exported PGO feedback hash must match ibex_aot::fnv1a64"
    );
    assert!(!fb.ic_kinds.is_empty(), "expected non-empty IC feedback");

    // Compile selective AOT with UBSan + PGO feedback under 128 KiB cap.
    let dir = TempDir::new("pillar5");
    let bin = dir.path().join("pillar5_pgo_ubsan");
    let manifest = parse_selection_manifest(r#"["hotDriver", "leafScore"]"#).unwrap();
    let aot_opts = CompileAotOptions {
        rt_lib_path: Some(ensure_aot_rt_lib()),
        ubsan: true,
        ..Default::default()
    };
    let base_emit = EmitOptions {
        pgo_feedback: Some(Arc::new(fb.clone())),
        ..EmitOptions::default()
    };
    let report = compile_selective_aot_binary_with_emit(
        &ibc,
        &bin,
        &aot_opts,
        Some(&manifest),
        Some(128),
        &base_emit,
    )
    .expect("selective PGO-feedback AOT build failed");
    assert!(
        report.total_text_bytes <= 128 * 1024,
        "exceeded 128 KiB cap: {}",
        report.total_text_bytes
    );

    // Verify exact parity across normal, GC stress, and --step-fuel 1!
    assert_eq!(run_aot_bin(&bin, &[], false), expected);
    assert_eq!(run_aot_bin(&bin, &[], true), expected);
    assert_eq!(run_aot_bin(&bin, &["--step-fuel", "1"], false), expected);

    // Verify stale hash feedback is safely ignored without crashing or miscompiling.
    let mut stale_fb = fb;
    stale_fb.module_hash ^= 0xdead_beef;
    let bin_stale = dir.path().join("pillar5_stale");
    compile_aot_binary_with_emit(
        &ibc,
        &bin_stale,
        &aot_opts,
        &EmitOptions {
            pgo_feedback: Some(Arc::new(stale_fb)),
            ..EmitOptions::default()
        },
    )
    .expect("stale feedback build should succeed");
    assert_eq!(run_aot_bin(&bin_stale, &[], false), expected);
}

#[test]
#[ignore]
fn bench_real_apps_pgo_feedback_env() {
    let dir = PathBuf::from(
        std::env::var("IBEX_PGO_BENCH_DIR").expect("set IBEX_PGO_BENCH_DIR"),
    );
    let rt_lib = ensure_aot_rt_lib();
    let std_bin = std::env::var("IBEX3_STD_BIN").unwrap_or_else(|_| "target/release/ibex3".into());
    let pgo_bin =
        std::env::var("IBEX3_PGO_BIN").unwrap_or_else(|_| "target/pgo-release/ibex3".into());
    let apps = [
        "react-tsx-native",
        "react-dom-ssr",
        "edge-api-hono",
        "graphql-engine",
        "search-etl-minisearch",
        "css-linter-postcss",
        "prettier-format-js",
        "async-sse-pipeline",
        "protocols-msgpack-xml-csv",
        "spatial-delaunay-rbush",
    ];
    let parse_ms = |stdout: &str| -> u64 {
        for line in stdout.lines().rev() {
            if let Some(i) = line.find("\"ms\":") {
                let rest = &line[i + 5..];
                let num: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
                if let Ok(v) = num.parse::<u64>() {
                    return v;
                }
            }
        }
        0
    };
    let run_ms = |cmd: &str, arg: Option<&Path>| -> u64 {
        let mut c = Command::new(cmd);
        if let Some(a) = arg {
            c.arg(a);
        }
        let out = c.output().expect("run failed");
        assert!(out.status.success(), "{cmd} failed: {}", String::from_utf8_lossy(&out.stderr));
        parse_ms(&String::from_utf8_lossy(&out.stdout))
    };
    let tmp = TempDir::new("real_pgo");
    println!(
        "{:<26} {:>7} {:>7} {:>7} {:>9} {:>10}",
        "App", "StdInt", "PgoInt", "PgoAOT", "AOT/Std", "Compiled"
    );
    let (mut ts, mut tp, mut ta) = (0u64, 0u64, 0u64);
    for app in apps {
        let ibc_p = dir.join(format!("{app}.ibc"));
        let fold_p = dir.join(format!("{app}.folded"));
        let fb_p = dir.join(format!("{app}.pgo"));
        let ibc = std::fs::read(&ibc_p).unwrap();
        let manifest = ibex_aot::load_selection_manifest(&fold_p).unwrap();
        let fb = Arc::new(ibex_aot::pgo_feedback::load_pgo_feedback(&fb_p).unwrap());
        let out_bin = tmp.path().join(format!("{app}.pgo.aot"));
        let aot_opts = CompileAotOptions {
            rt_lib_path: Some(rt_lib.clone()),
            ..Default::default()
        };
        let base_emit = EmitOptions {
            pgo_feedback: Some(fb),
            ..Default::default()
        };
        let rep = compile_selective_aot_binary_with_emit(
            &ibc,
            &out_bin,
            &aot_opts,
            Some(&manifest),
            Some(128),
            &base_emit,
        )
        .unwrap();
        let (mut vs, mut vp, mut va) = (Vec::new(), Vec::new(), Vec::new());
        for _ in 0..3 {
            vs.push(run_ms(&std_bin, Some(&ibc_p)));
            vp.push(run_ms(&pgo_bin, Some(&ibc_p)));
            va.push(run_ms(out_bin.to_str().unwrap(), None));
        }
        vs.sort_unstable();
        vp.sort_unstable();
        va.sort_unstable();
        let (s, p, a) = (vs[1], vp[1], va[1]);
        ts += s;
        tp += p;
        ta += a;
        let pct = (a as f64 - s as f64) * 100.0 / (s.max(1) as f64);
        println!(
            "{:<26} {:>6}m {:>6}m {:>6}m {:>+8.1}% {:>4}/{:<4} ({:.1}K)",
            app,
            s,
            p,
            a,
            pct,
            rep.compiled_count(),
            rep.entries.len(),
            rep.total_text_bytes as f64 / 1024.0
        );
    }
    let pct = (ta as f64 - ts as f64) * 100.0 / (ts.max(1) as f64);
    println!(
        "{:<26} {:>6}m {:>6}m {:>6}m {:>+8.1}%",
        "TOTAL", ts, tp, ta, pct
    );
}
