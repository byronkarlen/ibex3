//! End-to-end verification & adversarial soundness suite for `LLP 0020.000`–`0020.004`:
//! - `0020.000`: 2-way `mega_get`/`mega_put`, exact-FNV1a content-hashed `by_val` + `Map`/`Set`
//!   hash parity, `has_nursery_proto_pic` minor-GC survival, `--no-lockdown` prototype setter
//!   invalidation on `PIC_ADD_INLINE`/`PIC_ADD_OVERFLOW`/`Array.prototype[i]`, varying `inline_cap`
//!   overflow guards, spec-exact `Closure.length`, and `SYNTH_SHAPE_NUMBER` (data vs getter).
//! - `0020.001`: Two-tier compact AOT (`Tier::Full` vs `Tier::Compact`), skip-oversized density
//!   packing (`continue;`, never `break;`) under strict `--aot-text-budget-kb`, and `.folded` fuel
//!   profile parsing.
//! - `0020.002`: `DefineOwnById` (`PROP_NON_ENUM` -> `PROP_DEFAULT`, prototype setter immunity,
//!   non-extensible/frozen throw), static constructor inline-cap sizing (`8/12/16/24`), `ForInKeys`
//!   via `ShapeEnumCache` + `Object.prototype` enumerable fallback, `LoadArgCount`, and untagged
//!   numeric-index `arguments` (React `createElement` surplus-arg pattern + optional-chaining guard).
//! - `0020.003`: Zero-FFI C `StringExternalCell` tail-append fork immutability, `INT32_MIN`/`-0.0`/
//!   `NaN`/`Infinity` `str + int32` formatting, UTF-16 widening, and post-`IBS0`-snapshot append
//!   immutability.
//! - `0020.004`: Leaf-builtin `async`/`await` ES2024 microtask tick ordering, `--no-lockdown`
//!   `Promise` subclass / monkey-patch / throwing `.constructor` getter / custom thenable,
//!   head-indexed `AsyncGenerator` pipelined FIFO queue, and hole-safe / species-safe packed
//!   `Array.prototype.map`.

use ibex_aot::{
    CompileAotOptions, EmitOptions, auto_select_manifest, compile_aot_binary,
    compile_aot_binary_with_emit, parse_selection_manifest, plan_selective_aot,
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
            std::env::temp_dir().join(format!("ibex-aot-0020-{}-{tag}-{id}", std::process::id()));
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
    compile_source(
        src,
        &CompileOptions {
            is_script: true,
            ..Default::default()
        },
    )
    .expect("compile_source failed")
}

fn run_interp(ibc: &[u8], lockdown: bool) -> String {
    let out = Arc::new(Mutex::new(String::new()));
    let cap = out.clone();
    let mut vm = Vm::new(VmConfig {
        lockdown,
        ..VmConfig::default()
    })
    .expect("Vm::new");
    vm.print_sink = Some(Box::new(move |s| {
        let mut g = cap.lock().unwrap();
        g.push_str(s);
        g.push('\n');
    }));
    vm.run_module(ibc.to_vec()).expect("run_module");
    let res = out.lock().unwrap().clone();
    drop(vm);
    res
}

fn run_aot_bin(bin: &Path, args: &[&str], gc_stress: bool) -> String {
    let mut cmd = Command::new(bin);
    cmd.args(args);
    if gc_stress {
        cmd.env("IBEX_GC_STRESS", "1");
    }
    let out = cmd.output().expect("failed to execute AOT binary");
    assert!(
        out.status.success(),
        "AOT binary {:?} (args={args:?}, gc_stress={gc_stress}) failed ({:?}):\nstdout:\n{}\nstderr:\n{}",
        bin,
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn verify_full_parity(tag: &str, src: &str, lockdown: bool, ubsan: bool, step_fuel_1: bool) {
    let dir = TempDir::new(tag);
    let rt = ensure_aot_rt_lib();
    let ibc = compile_js(src);
    let interp_out = run_interp(&ibc, lockdown);
    let bin = dir.path().join(tag);
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan,
            ..Default::default()
        },
    )
    .expect("compile_aot_binary failed");
    let extra: Vec<&str> = if lockdown { vec![] } else { vec!["--no-lockdown"] };
    let aot_out = run_aot_bin(&bin, &extra, false);
    assert_eq!(aot_out, interp_out, "{tag}: AOT vs interpreter mismatch");
    let gc_out = run_aot_bin(&bin, &extra, true);
    assert_eq!(gc_out, interp_out, "{tag}: AOT+GC_STRESS mismatch");
    if step_fuel_1 {
        let mut step_args = extra;
        step_args.push("--step-fuel");
        step_args.push("1");
        let step_out = run_aot_bin(&bin, &step_args, false);
        assert_eq!(step_out, interp_out, "{tag}: AOT+--step-fuel 1 mismatch");
    }
}

#[test]
fn llp0020_000_unified_caches_gc_survival_proto_setters_and_fn_length() {
    let src = r#"
// 1. Content-hashed ByVal + Map/Set hash parity (FNV-1a preserved on StringCell.hash).
function testByValAndMap() {
    const obj = { alpha_key: 11, beta_key: 22, gamma_key: 33 };
    const m = new Map();
    const s = new Set();
    let sum = 0;
    for (let i = 0; i < 40; i++) {
        const k1 = ("alpha_" + "key").slice(0);
        const k2 = ("beta_" + "key").slice(0);
        sum += obj[k1] + obj[k2];
        obj[k1] = obj[k1] + 1;
        m.set(k1, i);
        s.add(k2);
    }
    return [sum, obj.alpha_key, m.get("alpha_key"), s.has("beta_key")].join(",");
}

// 2. Nursery & promoted prototype PICs + varying inline_cap PIC_ADD_OVERFLOW.
function testProtoAndOverflow() {
    const proto = { shared: 100 };
    const mk = (seed) => {
        const o = Object.create(proto);
        o.a = seed; o.b = seed + 1; o.c = seed + 2; o.d = seed + 3;
        o.e = seed + 4; o.f = seed + 5; o.g = seed + 6; o.h = seed + 7;
        o.i = seed + 8; // spills into overflow on default inline_cap=4/8
        return o;
    };
    const arr = [];
    for (let i = 0; i < 30; i++) arr.push(mk(i));
    let total = 0;
    for (let i = 0; i < arr.length; i++) {
        total += arr[i].shared + arr[i].i;
    }
    // Varying inline_cap on identical shape transition:
    const small = {};
    const big = { p0:0, p1:1, p2:2, p3:3, p4:4, p5:5, p6:6, p7:7, p8:8, p9:9 };
    const setExtra = (x, v) => { x.extraProp = v; return x.extraProp; };
    return [total, setExtra(small, 7), setExtra(big, 9), big.extraProp].join(",");
}

// 3. Spec-exact Closure.length (normal, defaults, rest, deleted, overwritten).
function f0() {}
function f2(a, b) { return a + b; }
function fDef(a, b = 1, c) { return a + b + c; }
function fRest(a, ...rest) { return a + rest.length; }
function fDel(a, b, c) { return a + b + c; }
delete fDel.length;
function fMod(a, b) { return a + b; }
Object.defineProperty(fMod, "length", { value: 99 });
function getLen(x) { return x.length; }
const fnLens = [f0, f2, fDef, fRest, fDel, fMod].map(getLen).join(",");

// 4. Number.prototype.toFixed via SYNTH_SHAPE_NUMBER + custom getter on Number.prototype (--no-lockdown).
let numGetHits = 0;
Object.defineProperty(Number.prototype, "doubled", {
    get() { numGetHits++; return Number(this) * 2; },
    configurable: true,
});
function testNumProto() {
    let s = "";
    for (let i = 0; i < 6; i++) {
        const n = i + 0.25;
        s += n.toFixed(1) + ":" + n.doubled + ";";
    }
    return s + numGetHits;
}

// 5. Prototype setter invalidating PIC_ADD_INLINE, PIC_ADD_OVERFLOW, and Array.prototype[i].
function testProtoSetterInvalidation() {
    const base = {};
    const addX = (o, v) => { o.x = v; };
    const o1 = Object.create(base); addX(o1, 1);
    const o2 = Object.create(base); addX(o2, 2);
    let setterCalls = 0;
    Object.defineProperty(base, "x", {
        set(v) { setterCalls += v; },
        configurable: true,
    });
    const o3 = Object.create(base); addX(o3, 10);
    const o4 = Object.create(base); o4["x"] = 20;

    // Clean-array OOB undefined + idx == len append, then Array.prototype[2] setter invalidation.
    const arr = [10, 20];
    const oobBefore = arr[2];
    arr[2] = 30;
    let arrSetter = 0;
    Object.defineProperty(Array.prototype, "2", {
        get() { return 777; },
        set(v) { arrSetter += v; },
        configurable: true,
    });
    const arr2 = [1, 2];
    const oobAfter = arr2[2];
    arr2[2] = 55;
    delete Array.prototype["2"];
    return [o1.x, o2.x, setterCalls, "x" in o3, oobBefore, arr.length, oobAfter, arrSetter, arr2.length].join(",");
}

print(testByValAndMap());
print(testProtoAndOverflow());
print(fnLens);
print(testNumProto());
print(testProtoSetterInvalidation());
"#;
    verify_full_parity("0020_000", src, false, true, true);
}

#[test]
fn llp0020_002_class_fields_ctor_slack_forin_and_arguments() {
    let src = r#"
// 1. DefineOwnById: ignores prototype setter, flips PROP_NON_ENUM -> PROP_DEFAULT, throws on frozen.
let protoSetterCalls = 0;
class FieldBase {
    constructor(mode) {
        if (mode === "nonenum") {
            Object.defineProperty(this, "x", { value: 1, writable: true, enumerable: false, configurable: true });
        } else if (mode === "frozen") {
            Object.freeze(this);
        }
    }
}
Object.defineProperty(FieldBase.prototype, "x", {
    set(v) { protoSetterCalls += v; },
    configurable: true,
});
class FieldSub extends FieldBase {
    x = 42;
    y = 7;
    constructor(mode) { super(mode); }
}
const fNormal = new FieldSub("normal");
const fFlip = new FieldSub("nonenum");
let frozenThrew = false;
try { new FieldSub("frozen"); } catch (e) { frozenThrew = e instanceof TypeError; }
const dFlip = Object.getOwnPropertyDescriptor(fFlip, "x");

// 2. Constructor inline-cap sizing (>8, >12, >16 fields).
class Big18 {
    constructor(v) {
        this.f0 = v; this.f1 = v+1; this.f2 = v+2; this.f3 = v+3;
        this.f4 = v+4; this.f5 = v+5; this.f6 = v+6; this.f7 = v+7;
        this.f8 = v+8; this.f9 = v+9; this.f10 = v+10; this.f11 = v+11;
        this.f12 = v+12; this.f13 = v+13; this.f14 = v+14; this.f15 = v+15;
        this.f16 = v+16; this.f17 = v+17;
    }
}
let bigSum = 0;
for (let i = 0; i < 25; i++) {
    const b = new Big18(i);
    bigSum += b.f0 + b.f9 + b.f17;
}

// 3. ForInKeys on plain object (ShapeEnumCache) vs enumerable Object.prototype prop.
function collectForIn(o) {
    const out = [];
    for (const k in o) out.push(k);
    return out.join("|");
}
const fiClean = collectForIn({ a: 1, b: 2, c: 3 });
Object.prototype.extraEnumProp = 99;
const fiDirty = collectForIn({ a: 1, b: 2 });
delete Object.prototype.extraEnumProp;

// 4. arguments: LoadArgCount (.length only), untagged numeric index w/ surplus args, non-numeric & optional fallback.
function argLenOnly(a, b) { return arguments.length + a + b; }
function reactCreateEl(type, cfg) {
    const n = arguments.length - 2;
    const kids = [];
    for (let i = 0; i < n; i++) kids.push(arguments[i + 2]);
    return type + ":" + cfg + ":" + kids.join("+");
}
function argOpt(a) { return String(arguments?.length) + ":" + arguments[0]; }
function argDynamicKey(k) { return String(arguments[k]); }

print([fNormal.x, fNormal.y, protoSetterCalls, dFlip.value, dFlip.enumerable, frozenThrew].join(","));
print(bigSum);
print(fiClean + " // " + fiDirty);
print([
    argLenOnly(10, 20, 30, 40),
    reactCreateEl("div", "ok", "c0", "c1", "c2", "c3"),
    argOpt(77, 88),
    argDynamicKey("length", 1, 2),
].join(" | "));
"#;
    verify_full_parity("0020_002", src, false, true, true);
}

#[test]
fn llp0020_003_c_string_append_fork_int32_utf16_and_ibs0_snapshot() {
    let src = r#"
// 1. Forked StringExternalCell prefix immutability across repeated tail-appends.
function testForkAppend() {
    let base = "prefix_";
    for (let i = 0; i < 40; i++) base += "abcdefgh";
    const forkA = base + "_AAA_" + 123;
    const forkB = base + "_BBB_" + 456;
    const forkA2 = forkA + "_MORE";
    return [base.length, base.slice(-8), forkA.slice(-10), forkB.slice(-10), forkA2.slice(-10)].join("|");
}

// 2. UBSan-safe str + int32 formatting edge cases.
function testStrIntEdges() {
    const vals = [0, -0, 1, -1, 42, -42, 2147483647, -2147483648, 2147483648, -2147483649, 1.5, NaN, Infinity, -Infinity];
    let acc = "v:";
    for (let i = 0; i < vals.length; i++) {
        acc = acc + vals[i] + ",";
    }
    return acc;
}

// 3. UTF-16 widening across external string boundaries (1-byte + 2-byte and 2-byte + 1-byte).
function testUtf16Append() {
    let s1 = "";
    for (let i = 0; i < 30; i++) s1 += "0123456789";
    const widened = s1 + "\u03bb\u2603" + 99;
    let s2 = "\u03b1";
    for (let i = 0; i < 30; i++) s2 += "abcdefghij";
    const s2Fork = s2 + "_Z" + (-7);
    return [widened.length, widened.slice(-5), s2.length, s2Fork.slice(-5)].join("|");
}

print(testForkAppend());
print(testStrIntEdges());
print(testUtf16Append());
"#;
    verify_full_parity("0020_003", src, true, true, true);

    // 4. IBS0 snapshot round-trip: append to snapshotted external string must never mutate snapshot prefix!
    let snap_setup = compile_js(
        r#"
let s = "snap_";
for (let i = 0; i < 40; i++) s += "0123456789";
globalThis.__snapStr = s;
"#,
    );
    let mut vm1 = Vm::new(VmConfig::default()).expect("Vm::new");
    vm1.run_module(snap_setup).expect("setup run");
    let snap_bytes = vm1.save_snapshot().expect("save_snapshot");
    drop(vm1);

    let snap_use = compile_js(
        r#"
const a = globalThis.__snapStr + "_ONE_" + 1;
const b = globalThis.__snapStr + "_TWO_" + (-2147483648);
print([globalThis.__snapStr.length, globalThis.__snapStr.slice(-10), a.slice(-10), b.slice(-16)].join("|"));
"#,
    );
    let out = Arc::new(Mutex::new(String::new()));
    let cap = out.clone();
    let mut vm2 = Vm::from_snapshot(&snap_bytes, 64 * 1024 * 1024).expect("from_snapshot");
    vm2.print_sink = Some(Box::new(move |s| {
        let mut g = cap.lock().unwrap();
        g.push_str(s);
        g.push('\n');
    }));
    vm2.run_module(snap_use).expect("post-snapshot run");
    let res = out.lock().unwrap().clone();
    assert_eq!(res.trim(), "405|0123456789|6789_ONE_1|_TWO_-2147483648");
}

#[test]
fn llp0020_004_async_await_es2024_ticks_async_gen_queue_and_array_map() {
    let src = r#"
const log = [];

// 1. ES2024 await microtask tick ordering + sync-completing async + rejection catch.
async function syncAdd(a, b) { return a + b; }
async function tickOrder() {
    const p = Promise.resolve().then(() => log.push("then1")).then(() => log.push("then2"));
    const v = await 1;
    log.push("after_await:" + v);
    await p;
}
async function catchThrow() {
    try {
        await Promise.reject("boom");
    } catch (e) {
        return "caught:" + e;
    }
}

// 2. Adversarial Promise hooks under --no-lockdown: subclass, throwing .constructor getter, custom thenable.
class SubPromise extends Promise {}
async function testAdversarialAwait() {
    const sub = SubPromise.resolve(12);
    const rSub = await sub;
    const poisoned = Promise.resolve(99);
    Object.defineProperty(poisoned, "constructor", {
        get() { throw new Error("ctor_boom"); },
    });
    let ctorErr = "none";
    try { await poisoned; } catch (e) { ctorErr = e.message; }
    const thenable = { then(res) { res(77); } };
    const rThen = await thenable;
    return [rSub, ctorErr, rThen].join(",");
}

// 3. Head-indexed AsyncGenerator FIFO queue with 20 concurrent pipelined .next() calls.
async function* genStream(n) {
    for (let i = 0; i < n; i++) {
        const x = await (i * 2);
        yield x + 1;
    }
    return "done";
}
async function testAsyncGenQueue() {
    const g = genStream(18);
    const pending = [];
    for (let i = 0; i < 20; i++) pending.push(g.next());
    const results = await Promise.all(pending);
    return results.map((r) => (r.done ? "D:" + r.value : String(r.value))).join(",");
}

// 4. Packed/holey/mutating/species Array.prototype.map.
function testArrayMap() {
    const d = [1, 2, 3, 4].map((x, i) => x * 10 + i);
    const sparse = [10, , 30];
    const mappedSparse = sparse.map((x) => x + 1);
    const holePreserved = !(1 in mappedSparse) && mappedSparse.length === 3 && mappedSparse[0] === 11 && mappedSparse[2] === 31;
    // Callback transitions doubles -> strings mid-map + mutates original:
    const mixed = [1, 2, 3].map((x, i, a) => { if (i === 1) a.push(99); return i === 1 ? "mid" : x * 2; });
    class MyArr extends Array {
        static get [Symbol.species]() { return Array; }
    }
    const sub = new MyArr(5, 6);
    const subMapped = sub.map((x) => x + 1);
    return [d.join(":"), holePreserved, mixed.join(":"), subMapped instanceof Array, !(subMapped instanceof MyArr), subMapped.join(":")].join("|");
}

(async () => {
    const s = await syncAdd(19, 23);
    await tickOrder();
    const ct = await catchThrow();
    const adv = await testAdversarialAwait();
    const ag = await testAsyncGenQueue();
    print("sync=" + s + " ticks=" + log.join(",") + " catch=" + ct);
    print("adv=" + adv);
    print("ag=" + ag);
    print("map=" + testArrayMap());
})();
"#;
    verify_full_parity("0020_004", src, false, true, true);
}

#[test]
fn llp0020_001_compact_two_tier_density_packing_and_folded_profile() {
    // 1. Verify .folded fuel profile parsing via parse_selection_manifest.
    let folded = "\
(root);<script> (app.js:1:1);hotLoop (app.js:12:5) 350
(root);<script> (app.js:1:1);hotLoop (app.js:12:5);[native] ArrayPush 50
(root);helper (app.js:40:1) 120
";
    let parsed = parse_selection_manifest(folded).expect("parse .folded profile");
    assert!(
        !parsed.profile_weights.is_empty(),
        "expected profile_weights from .folded input"
    );
    let total_w: u64 = parsed.profile_weights.values().sum();
    assert_eq!(total_w, 520, "expected summed .folded weights (350+50+120)");

    // 2. Verify skip-oversized density packing (`continue;`, never `break;`) packs compact hot
    //    loops even when a huge un-fittable function sits in the same module under a tight cap!
    let mut big_body = String::from("function giantInit(a) { let s = 0; for (let i = 0; i < 2; i++) {\n");
    for k in 0..95 {
        big_body.push_str(&format!(
            "  a.p{k} = (a.p{k} || 0) + i + {k}; s += a.p{k};\n"
        ));
    }
    big_body.push_str("} return s; }\n");
    let src = format!(
        r#"{big_body}
function hotCompactA(n) {{
    let acc = 0;
    for (let i = 0; i < n; i++) acc += (i * 3) ^ (i >> 1);
    return acc;
}}
function hotCompactB(arr) {{
    let s = 0;
    for (let i = 0; i < arr.length; i++) s += arr[i];
    return s;
}}
print(giantInit({{}}) + "|" + hotCompactA(500) + "|" + hotCompactB([1, 2, 3, 4, 5]));
"#
    );
    let ibc = compile_js(&src);
    let manifest = auto_select_manifest(&ibc).expect("auto_select_manifest");
    let dir = TempDir::new("0020_001_pack");
    let rt = ensure_aot_rt_lib();
    let compile_opts = CompileAotOptions {
        rt_lib_path: Some(rt),
        ..Default::default()
    };
    let report = plan_selective_aot(&ibc, Some(&manifest), Some(48), &compile_opts, &EmitOptions::default())
        .expect("plan_selective_aot under 48 KiB budget");
    assert!(
        report.total_text_bytes <= 48 * 1024,
        "exceeded 48 KiB budget: {} bytes",
        report.total_text_bytes
    );
    assert!(
        report.compiled_count() >= 2,
        "expected skip-oversized packing to compile >= 2 compact loops, got {}:\n{:?}",
        report.compiled_count(),
        report
    );
    let bin = dir.path().join("packed");
    let emit_opts = EmitOptions {
        compile_mask: Some(report.compile_mask.clone()),
        ..Default::default()
    };
    compile_aot_binary_with_emit(&ibc, &bin, &compile_opts, &emit_opts).expect("compile packed");
    let interp_out = run_interp(&ibc, true);
    let aot_out = run_aot_bin(&bin, &[], false);
    assert_eq!(aot_out, interp_out);
}
