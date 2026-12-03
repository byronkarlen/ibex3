//! Comprehensive end-to-end integration tests for LLP 0005.005 (P5):
//! - Pillar 1: static-bundle lazy `import()` (lazy verification, cached identity, shared singleton),
//!   acyclic top-level `await`, non-literal `import(expr)` rejection, and `import.meta`.
//! - Pillar 2: deterministic `HostEnv`, complete `Date.prototype`, zero-cost ES-262 locale
//!   fallbacks, compact Unicode RegExp `\p{...}` (`< 20 KiB`), and opt-in pure-Rust `Intl`.
//! - Pillar 3: deterministic `WeakRef` (`IBEX_GC_STRESS`, snapshots, `clear_weak_refs()`) and
//!   always-on separate minor/major GC pause telemetry (`Vm::heap_stats()`).

use std::{
    path::PathBuf,
    sync::{
        Arc,
        atomic::{AtomicI64, AtomicU64, Ordering},
    },
};

use ibex_compile::{CompileOptions, compile_file, compile_source};
use ibex_vm::{HostClock, HostEnv, Vm, VmConfig, restore_snapshot, save_snapshot};

static NEXT_TMP: AtomicU64 = AtomicU64::new(1);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let n = NEXT_TMP.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "ibex-vm-p5-{tag}-{}-{n}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn write(&self, rel: &str, src: &str) -> PathBuf {
        let p = self.0.join(rel);
        std::fs::write(&p, src).unwrap();
        p
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn eval_global_str(vm: &mut Vm, src: &str, global_name: &str) -> String {
    let ibc = compile_source(src, &CompileOptions::default()).unwrap();
    vm.run_module(ibc).unwrap();
    let v = vm.get_global(global_name);
    vm.format_value(v)
}

#[test]
fn pillar1_lazy_import_defers_verification_and_preserves_singleton_in_vm() {
    let dir = TempDir::new("lazy-vm");
    dir.write(
        "shared.mjs",
        r#"
export let counter = 100;
export function add(n) { counter += n; return counter; }
"#,
    );
    dir.write(
        "chunk.mjs",
        r#"
import { counter, add } from "./shared.mjs";
export function chunkWork() { return add(7); }
export const snapshot = counter;
"#,
    );
    let main = dir.write(
        "main.mjs",
        r#"
import { counter, add } from "./shared.mjs";
add(5);
globalThis.beforeVal = counter;
globalThis.loadChunk = async function () {
    const ns1 = await import("./chunk.mjs");
    const ns2 = await import("./chunk.mjs");
    const same = Object.is(ns1, ns2);
    const after = ns1.chunkWork();
    globalThis.afterSummary = [same, ns1.snapshot, after, counter, import.meta.url.endsWith("main.mjs")].join("|");
};
"#,
    );

    let ibc = compile_file(&main, &CompileOptions::default()).unwrap();
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.run_module(ibc).unwrap();

    let before_v = vm.get_global("beforeVal");
    assert_eq!(vm.format_value(before_v), "105");
    // Before `loadChunk()` runs, lazy `chunk.mjs` functions MUST remain unverified!
    let unverified_before = vm.modules[0].verified.iter().filter(|&&v| !v).count();
    assert!(
        unverified_before >= 2,
        "expected lazy chunk functions to stay unverified before import(), got {unverified_before}"
    );

    // Now invoke loadChunk() and drain microtasks!
    let _p = vm.call_global("loadChunk", &[]).unwrap();
    vm.drain_microtasks_stepped_with_fuel(u64::MAX).unwrap();

    let unverified_after = vm.modules[0].verified.iter().filter(|&&v| !v).count();
    assert!(
        unverified_after < unverified_before,
        "expected lazy chunk functions to verify on first import() call"
    );
    let after_v = vm.get_global("afterSummary");
    assert_eq!(vm.format_value(after_v), "true|105|112|112|true");
}

#[test]
fn pillar1_acyclic_tla_drains_and_surfaces_rejection_in_vm() {
    let dir = TempDir::new("tla-vm");
    dir.write(
        "dep.mjs",
        "export const base = await Promise.resolve(30);\n",
    );
    let main = dir.write(
        "main.mjs",
        r#"
import { base } from "./dep.mjs";
const extra = await Promise.resolve(12);
globalThis.tlaResult = base + extra;
"#,
    );
    let ibc = compile_file(&main, &CompileOptions::default()).unwrap();
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let res = vm.run_module(ibc).unwrap();
    assert!(vm.promise_rejection(res).is_none());
    let tla_v = vm.get_global("tlaResult");
    assert_eq!(vm.format_value(tla_v), "42");

    // Rejected TLA module surfaces via `vm.promise_rejection(res)`
    let bad = dir.write(
        "bad.mjs",
        "await Promise.reject(new RangeError('tla-fail'));\n",
    );
    let bad_ibc = compile_file(&bad, &CompileOptions::default()).unwrap();
    let mut vm2 = Vm::new(VmConfig::default()).unwrap();
    let bad_res = vm2.run_module(bad_ibc).unwrap();
    let rej = vm2.promise_rejection(bad_res).expect("expected rejected Promise");
    assert!(vm2.format_value(rej).contains("tla-fail"));
}

#[test]
fn pillar2_deterministic_host_env_and_complete_date_prototype() {
    // 2025-01-15T16:09:35.123Z = 1736957375123 ms
    let fixed_ms = 1_736_957_375_123i64;
    let cfg_utc = VmConfig {
        host_env: HostEnv {
            clock: HostClock::Fixed(fixed_ms),
            default_locale: "en-US".to_string(),
            tz_offset_minutes: 0,
            ..HostEnv::default()
        },
        ..VmConfig::default()
    };
    let mut vm_utc = Vm::new(cfg_utc).unwrap();

    let date_script = r#"
const now = Date.now();
const d = new Date();
const partsUtc = [
    now,
    d.getTime(),
    d.getUTCFullYear(), d.getUTCMonth(), d.getUTCDate(), d.getUTCDay(),
    d.getUTCHours(), d.getUTCMinutes(), d.getUTCSeconds(), d.getUTCMilliseconds(),
    d.getTimezoneOffset(),
    d.toISOString(),
    d.toUTCString(),
    d.toJSON(),
];
const m = new Date(Date.UTC(2024, 1, 28, 23, 59, 58, 500));
m.setUTCMilliseconds(1500);
m.setUTCSeconds(60);
m.setUTCMinutes(60);
m.setUTCHours(24);
m.setUTCDate(m.getUTCDate() + 1);
const leapRoll = m.toISOString();
m.setUTCMonth(13, 5);
m.setUTCFullYear(2030);
const setYearOut = m.toISOString();
const parsed = Date.parse("2025-01-15T16:09:35.123Z");
const parsedUtcStr = Date.parse("Wed, 15 Jan 2025 16:09:35 GMT");
const fallbackLoc = [
    "a".localeCompare("b"),
    "b".localeCompare("b"),
    "c".localeCompare("b"),
    [1, null, 2].toLocaleString(),
    (42).toLocaleString(),
];
globalThis.out = [
    partsUtc.join(","),
    leapRoll,
    setYearOut,
    parsed,
    parsedUtcStr,
    fallbackLoc.join(","),
].join("|");
"#;
    let out_utc = eval_global_str(&mut vm_utc, date_script, "out");
    assert_eq!(
        out_utc,
        "1736957375123,1736957375123,2025,0,15,3,16,9,35,123,0,2025-01-15T16:09:35.123Z,Wed, 15 Jan 2025 16:09:35 GMT,2025-01-15T16:09:35.123Z|2024-03-02T00:00:00.500Z|2030-02-05T00:00:00.500Z|1736957375123|1736957375000|-1,0,1,1,,2,42"
    );
    // Cross-check UTC rollover/parsing against Node.js with TZ=UTC!
    let node_check = std::process::Command::new("node")
        .env("TZ", "UTC")
        .args(["-e", "const m = new Date(Date.UTC(2024, 1, 28, 23, 59, 58, 500)); m.setUTCMilliseconds(1500); m.setUTCSeconds(60); m.setUTCMinutes(60); m.setUTCHours(24); m.setUTCDate(m.getUTCDate() + 1); const a = m.toISOString(); m.setUTCMonth(13, 5); m.setUTCFullYear(2030); process.stdout.write(a + '|' + m.toISOString());"])
        .output()
        .unwrap();
    assert!(node_check.status.success());
    assert_eq!(
        String::from_utf8(node_check.stdout).unwrap(),
        "2024-03-02T00:00:00.500Z|2030-02-05T00:00:00.500Z"
    );

    // Deterministic non-UTC time zone (+09:00 / JST = +540 min) and callback clock
    let tick = Arc::new(AtomicI64::new(fixed_ms));
    let tick_clone = Arc::clone(&tick);
    let cfg_jst = VmConfig {
        host_env: HostEnv {
            clock: HostClock::Callback(Arc::new(move || tick_clone.fetch_add(1000, Ordering::SeqCst))),
            default_locale: "ja-JP".to_string(),
            tz_offset_minutes: 540,
            ..HostEnv::default()
        },
        ..VmConfig::default()
    };
    let mut vm_jst = Vm::new(cfg_jst).unwrap();
    let local_script = r#"
const t0 = Date.now();
const d = new Date(); // 1000ms later = 2025-01-15T16:09:36.123Z -> JST 2025-01-16 01:09:36.123
const before = [d.getFullYear(), d.getMonth(), d.getDate(), d.getDay(), d.getHours(), d.getMinutes(), d.getSeconds(), d.getMilliseconds(), d.getTimezoneOffset()].join(",");
d.setHours(10, 20, 30, 400);
d.setDate(17);
d.setMonth(5);
d.setFullYear(2026);
const after = [d.getFullYear(), d.getMonth(), d.getDate(), d.getHours(), d.getMinutes(), d.getSeconds(), d.getMilliseconds(), d.toISOString()].join(",");
globalThis.jstOut = t0 + "|" + before + "|" + after;
"#;
    let out_jst = eval_global_str(&mut vm_jst, local_script, "jstOut");
    assert_eq!(
        out_jst,
        "1736957375123|2025,0,16,4,1,9,36,123,-540|2026,5,17,10,20,30,400,2026-06-17T01:20:30.400Z"
    );
}

#[test]
fn pillar2_regexp_unicode_property_escapes_and_budget() {
    // Verify table size strictly < 20 KiB per LLP 0005.005!
    const {
        assert!(ibex_vm::regexp_unicode::UNICODE_TABLE_BYTES < 20 * 1024);
    }

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let script = r#"
const checks = [
    /^\p{L}+$/u.test("HelloΓειάПривет"),
    /^\p{Lu}+$/u.test("ABCΔЖ"),
    /^\p{Ll}+$/u.test("abcδж"),
    /^\p{Uppercase_Letter}+$/iu.test("AbC"),
    /^\p{Nd}+$/u.test("0123٠١٢"),
    /^\p{Decimal_Number}+$/u.test("987"),
    /^\p{P}+$/u.test(".,!?;:—"),
    /^\p{S}+$/u.test("$€😀"),
    /^\p{Z}+$/u.test(" \u00A0\u2003"),
    /^\p{ASCII}+$/u.test("abc123!"),
    !/^\p{ASCII}+$/u.test("café"),
    /^\p{ASCII_Hex_Digit}+$/u.test("09afAF"),
    /^\p{White_Space}+$/u.test(" \t\n\u00A0"),
    /^\p{ID_Start}\p{ID_Continue}*$/u.test("αβ_123"),
    /^\p{Script=Latin}+$/u.test("Cafe"),
    /^\p{sc=Greek}+$/u.test("Ωμέγα"),
    /^\p{Script=Cyrillic}+$/u.test("Привет"),
    /^\p{Script=Arabic}+$/u.test("مرحبا"),
    /^\p{Script=Hebrew}+$/u.test("שלום"),
    /^\p{Script=Han}+$/u.test("漢字"),
    /^\p{Script=Hiragana}+$/u.test("ひらがな"),
    /^\p{Script=Katakana}+$/u.test("カタカナ"),
    /^\p{Script=Hangul}+$/u.test("한글"),
    /^\p{Script=Devanagari}+$/u.test("नमस्ते"),
    /^\P{Nd}+$/u.test("abc!"),
    !/^\P{Nd}+$/u.test("a1"),
    /^[\p{Nd}\p{Script=Greek}]+$/u.test("12αβ34"),
    /^\p{Extended_Pictographic}+$/u.test("😀🔥🚀🎉"),
    !/\p{Extended_Pictographic}/u.test("hello123"),
    Number.isSafeInteger(42),
    Number.isSafeInteger(Number.MAX_SAFE_INTEGER),
    !Number.isSafeInteger(Number.MAX_SAFE_INTEGER + 1),
    !Number.isSafeInteger(1.5),
    !Number.isSafeInteger("42"),
    Array.from(Uint8Array.from([10, 20, 30])).join(",") === "10,20,30",
    Array.from(Uint8Array.from([1, 2, 3], x => x * 10)).join(",") === "10,20,30",
    Array.from(Int32Array.of(-1, 0, 7)).join(",") === "-1,0,7",
];
let noURejected = false;
try { new RegExp("\\p{L}"); } catch (e) { noURejected = e instanceof SyntaxError; }
let badPropRejected = false;
try { new RegExp("\\p{NoSuchProperty}", "u"); } catch (e) { badPropRejected = e instanceof SyntaxError; }
let badSyntaxRejected = false;
try { new RegExp("\\p{L", "u"); } catch (e) { badSyntaxRejected = e instanceof SyntaxError; }
globalThis.reOut = checks.every(Boolean) + "|" + noURejected + "|" + badPropRejected + "|" + badSyntaxRejected;
"#;
    assert_eq!(eval_global_str(&mut vm, script, "reOut"), "true|true|true|true");
}

#[cfg(feature = "intl")]
#[test]
fn pillar2_opt_in_intl_goldens_and_cross_realm_bit_identity() {
    let make_vm = || {
        let cfg = VmConfig {
            host_env: HostEnv {
                clock: HostClock::Fixed(1_736_957_375_000),
                default_locale: "en-US".to_string(),
                tz_offset_minutes: 0,
                ..HostEnv::default()
            },
            ..VmConfig::default()
        };
        Vm::new(cfg).unwrap()
    };
    let script = r#"
const canon = Intl.getCanonicalLocales(["EN-us", "zh-hans-cn", "en-US"]).join(",");
const nfDec = new Intl.NumberFormat("en-US");
const nfDe = new Intl.NumberFormat("de-DE", { minimumFractionDigits: 2, maximumFractionDigits: 2 });
const nfCur = new Intl.NumberFormat("en-US", { style: "currency", currency: "USD" });
const nfPct = new Intl.NumberFormat("en-US", { style: "percent", minimumFractionDigits: 1 });
const nfNoGrp = new Intl.NumberFormat("en-US", { useGrouping: false });
const dtfUtc = new Intl.DateTimeFormat("en-US", { dateStyle: "medium", timeStyle: "medium" });
const dtfShift = new Intl.DateTimeFormat("en-US", { dateStyle: "short", timeStyle: "short", timeZone: "+09:00" });
const dtfParts = new Intl.DateTimeFormat("en-US", { year: "numeric", month: "long", day: "numeric" });
const d = new Date(1736957375000);
const roNf = nfCur.resolvedOptions();
const roDtf = dtfShift.resolvedOptions();
globalThis.intlOut = [
    canon,
    nfDec.format(1234567.89),
    nfDe.format(1234.5),
    nfCur.format(19.9),
    nfPct.format(0.256),
    nfNoGrp.format(12345),
    roNf.locale + ":" + roNf.style + ":" + roNf.currency + ":" + roNf.useGrouping + ":" + roNf.minimumFractionDigits,
    dtfUtc.format(d),
    dtfShift.format(d),
    dtfParts.format(d),
    roDtf.locale + ":" + roDtf.timeZone + ":" + roDtf.dateStyle + ":" + roDtf.timeStyle,
    (12345.6).toLocaleString("en-US"),
].join("|");
"#;
    let mut vm1 = make_vm();
    let mut vm2 = make_vm();
    let out1 = eval_global_str(&mut vm1, script, "intlOut");
    let out2 = eval_global_str(&mut vm2, script, "intlOut");
    assert_eq!(out1, out2, "Intl output must be 100% bit-identical across realms");
    assert!(out1.starts_with("en-US,zh-Hans-CN|1,234,567.89|1.234,50|$19.90|25.6%|12345|en-US:currency:USD:true:2|"));
    assert!(out1.contains("Jan 15, 2025"));
    assert!(out1.contains("1/16/25"));
    assert!(out1.contains("January 15, 2025"));
    assert!(out1.contains("en-US:+09:00:short:short|12,345.6"));
}

#[test]
fn pillar3_weakref_determinism_gc_stress_snapshot_and_telemetry() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.heap.gc_stress = true;

    let setup_src = r#"
let badNum = false, badStr = false, badRegSym = false;
try { new WeakRef(42); } catch (e) { badNum = e instanceof TypeError; }
try { new WeakRef("abc"); } catch (e) { badStr = e instanceof TypeError; }
try { new WeakRef(Symbol.for("global-sym")); } catch (e) { badRegSym = e instanceof TypeError; }
const localSym = Symbol("local");
const wrSym = new WeakRef(localSym);

globalThis.keepAlive = { id: 99, tag: "rooted" };
globalThis.wrLive = new WeakRef(globalThis.keepAlive);
globalThis.wrEphemeral = new WeakRef({ id: 77, tag: "unrooted" });

// Allocate garbage under gc_stress to force repeated minor & major GCs!
let acc = 0;
for (let i = 0; i < 400; i++) {
    const tmp = { i, arr: [i, i + 1, i + 2] };
    acc += tmp.arr[1];
}
globalThis.preCheck = [
    badNum,
    badStr,
    badRegSym,
    wrSym.deref() === localSym,
    globalThis.wrLive.deref().id,
    globalThis.wrEphemeral.deref().id,
    acc > 0,
].join("|");
"#;
    let pre = eval_global_str(&mut vm, setup_src, "preCheck");
    assert_eq!(pre, "true|true|true|true|99|77|true");

    // Verify always-on GC telemetry recorded collections & sane pause stats!
    let stats = vm.heap_stats();
    assert!(stats.minor_gc_count > 0, "expected minor GCs under gc_stress");
    assert!(stats.minor_gc_max_us <= stats.minor_gc_total_us);
    assert!(stats.major_gc_max_us <= stats.major_gc_total_us);
    assert_eq!(
        stats.minor_gc_buckets.iter().sum::<u64>(),
        stats.minor_gc_count
    );
    assert_eq!(
        stats.major_gc_buckets.iter().sum::<u64>(),
        stats.major_gc_count
    );

    // Snapshot round-trip MUST preserve WeakRef targets deterministically!
    let snap = save_snapshot(&mut vm).unwrap();
    let mut vm2 = restore_snapshot(&snap, VmConfig::default()).unwrap();
    let check_src = r#"
globalThis.snapCheck = [
    globalThis.wrLive.deref() ? globalThis.wrLive.deref().id : -1,
    globalThis.wrEphemeral.deref() ? globalThis.wrEphemeral.deref().id : -1,
].join("|");
"#;
    assert_eq!(eval_global_str(&mut vm2, check_src, "snapCheck"), "99|77");

    // Now trigger explicit between-turn WeakRef clearing checkpoint!
    let cleared = vm2.clear_weak_refs().unwrap();
    assert_eq!(cleared, 1, "expected exactly the 1 unreachable WeakRef target to clear");

    let post_src = r#"
globalThis.postCheck = [
    globalThis.wrLive.deref() === globalThis.keepAlive,
    globalThis.wrLive.deref().id,
    globalThis.wrEphemeral.deref() === undefined,
].join("|");
"#;
    assert_eq!(eval_global_str(&mut vm2, post_src, "postCheck"), "true|99|true");

    // Second clear_weak_refs() clears 0 more!
    assert_eq!(vm2.clear_weak_refs().unwrap(), 0);
    let stats2 = vm2.heap_stats();
    assert!(stats2.major_gc_count >= 2);
    assert!(stats2.major_gc_max_us <= stats2.major_gc_total_us);
    assert_eq!(
        stats2.major_gc_buckets.iter().sum::<u64>(),
        stats2.major_gc_count
    );
}

#[test]
fn date_parse_utf8_overflow_and_calendar_validation_regressions() {
    let cfg = VmConfig {
        host_env: HostEnv {
            clock: HostClock::Fixed(1_736_957_375_000),
            default_locale: "en-US".to_string(),
            tz_offset_minutes: 0,
            ..HostEnv::default()
        },
        ..VmConfig::default()
    };
    let mut vm = Vm::new(cfg).unwrap();
    let script = r#"
const checks = [
    Number.isNaN(Date.parse("éé 1 2 3")),
    Number.isNaN(Date.parse("ééé 1 2 2020")),
    Number.isNaN(Date.parse("1 Jan 400000000 00:00:00")),
    Number.isNaN(Date.parse("2019-02-29")),
    Number.isNaN(Date.parse("2019-02-31")),
    Number.isNaN(Date.parse("2019-04-31")),
    Number.isNaN(Date.parse("2025-13-01")),
    new Date(Date.parse("2016-02-29")).toISOString() === "2016-02-29T00:00:00.000Z",
    new Date(Date.parse("Jan 1 2000")).toISOString() === "2000-01-01T00:00:00.000Z",
    new Date(Date.parse("Dec 25, 1995")).toISOString() === "1995-12-25T00:00:00.000Z",
    __ibex_now_ms() === 1736957375000,
];
globalThis.dateRegOut = checks.every(Boolean) + ":" + checks.join(",");
"#;
    let out = eval_global_str(&mut vm, script, "dateRegOut");
    assert!(out.starts_with("true:"), "got: {out}");
}

#[test]
fn regexp_iu_complement_and_titlecase_matches_node() {
    let script = r#"
const res = [
    /\P{Lu}/iu.test("A"),
    /^\P{Lu}+$/iu.test("abc"),
    /[^\p{Lu}]/iu.test("A"),
    /[^\P{Lu}]/iu.test("A"),
    /[^\P{Lu}]/iu.test("a"),
    /\p{Ll}/iu.test("\u01C5"),
    /\p{Lu}/iu.test("\u01C5"),
    /\p{Lt}/iu.test("\u01C4"),
    /\p{Lt}/iu.test("\u01C6"),
    /\p{Lu}/iu.test("\u017F"),
].join(",");
"#;
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let ibex_out = eval_global_str(&mut vm, &format!("{script}\nglobalThis.out = res;"), "out");
    let node = std::process::Command::new("node")
        .args(["-e", &format!("{script}\nprocess.stdout.write(res);")])
        .output()
        .unwrap();
    assert!(node.status.success());
    let node_out = String::from_utf8(node.stdout).unwrap();
    assert_eq!(ibex_out, node_out, "ibex /iu must match Node/V8 exactly");
    assert_eq!(ibex_out, "true,true,false,false,false,true,true,true,true,true");
}

#[test]
fn pillar3_clear_weak_refs_rejects_pending_microtasks() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let src = r#"
globalThis.done = false;
globalThis.wr = new WeakRef({ k: 1 });
globalThis.attach = function (p) {
    p.then((v) => { globalThis.done = v; });
};
"#;
    let ibc = compile_source(src, &CompileOptions::default()).unwrap();
    vm.run_module(ibc).unwrap();
    let (p_val, hp) = vm.create_host_promise(1).unwrap();
    vm.call_global("attach", &[p_val]).unwrap();
    // Resolving a host promise queues its `.then(...)` reaction into `roots.microtasks` without draining!
    vm.resolve_host_promise(&hp, ibex_value::Value::TRUE).unwrap();
    assert!(
        vm.clear_weak_refs().is_err(),
        "clear_weak_refs must refuse while microtasks are pending"
    );
    vm.drain_microtasks_stepped_with_fuel(u64::MAX).unwrap();
    let done_v = vm.get_global("done");
    assert_eq!(vm.format_value(done_v), "true");
    assert_eq!(vm.clear_weak_refs().unwrap(), 1);
}

#[cfg(feature = "intl")]
#[test]
fn intl_ecma402_regressions_bounded_cache_and_snapshot_restore() {
    let make_cfg = || VmConfig {
        host_env: HostEnv {
            clock: HostClock::Fixed(1_736_957_375_000),
            default_locale: "en-US".to_string(),
            tz_offset_minutes: 0,
            ..HostEnv::default()
        },
        ..VmConfig::default()
    };
    let mut vm = Vm::new(make_cfg()).unwrap();
    let script = r#"
let utf8TzErr = "";
try { new Intl.DateTimeFormat("en", { timeZone: "+1é1" }); } catch (e) { utf8TzErr = e.name; }
let mixErr = "";
try { new Intl.DateTimeFormat("en", { dateStyle: "short", year: "numeric" }); } catch (e) { mixErr = e.name; }

const nfRound = new Intl.NumberFormat("en", { maximumFractionDigits: 0 });
const nfUsd = new Intl.NumberFormat("en-US", { style: "currency", currency: "USD" });
const nfUsd0 = new Intl.NumberFormat("en-US", { style: "currency", currency: "USD", maximumFractionDigits: 0 });
const dtfDef = new Intl.DateTimeFormat("en-US");
const dtf2d = new Intl.DateTimeFormat("en-US", { year: "2-digit", month: "numeric", day: "numeric" });
const dtfY2 = new Intl.DateTimeFormat("en-US", { year: "2-digit" });
const dtfFull = new Intl.DateTimeFormat("en-US", { dateStyle: "full" });
const dtfLong = new Intl.DateTimeFormat("en-US", { dateStyle: "long" });
const d = new Date(1736957375000);

// Bound `.format` passes `[1.5, 2.5].map(nf.format)` and detached `const f = dtf.format; f(d)`
const boundNf = [1.5, 2.5].map(nfRound.format).join(",");
const detDtf = dtfDef.format;
const boundDtf = detDtf(d);

// Stress cache eviction with 150 distinct formatters (cache must stay bounded <= 64)
for (let i = 0; i < 150; i++) {
    const frac = i % 20;
    const loc = (i % 2 === 0) ? "en-US" : "de-DE";
    new Intl.NumberFormat(loc, { minimumFractionDigits: frac, maximumFractionDigits: frac });
    new Intl.DateTimeFormat(loc, { timeZone: "+" + String(i % 24).padStart(2, "0") + ":00" });
}

globalThis.savedNf = nfUsd;
globalThis.savedDtf = dtfFull;
globalThis.intlRegOut = [
    utf8TzErr,
    mixErr,
    (2.5).toLocaleString("en", { maximumFractionDigits: 0 }),
    (1.225).toLocaleString("en", { maximumFractionDigits: 2 }),
    nfUsd.format(0.125),
    nfUsd0.format(12.6),
    dtfDef.format(d),
    dtf2d.format(d),
    dtfY2.format(d),
    dtfFull.format(d),
    dtfLong.format(d),
    boundNf,
    boundDtf,
    nfRound.format === nfRound.format,
].join("|");
"#;
    let out = eval_global_str(&mut vm, script, "intlRegOut");
    assert_eq!(
        out,
        "RangeError|TypeError|3|1.23|$0.13|$13|1/15/2025|1/15/25|25|Wednesday, January 15, 2025|January 15, 2025|2,3|1/15/2025|true"
    );
    let (nf_len, dtf_len) = vm.intl_cache_len();
    assert!(nf_len <= 64 && dtf_len <= 64, "Intl cache must stay bounded: ({nf_len}, {dtf_len})");

    // Snapshot restore into a fresh VM (empty IntlState) must rebuild formatters cleanly!
    let snap = save_snapshot(&mut vm).unwrap();
    let mut vm2 = restore_snapshot(&snap, make_cfg()).unwrap();
    assert_eq!(vm2.intl_cache_len(), (0, 0));
    let post = eval_global_str(
        &mut vm2,
        r#"
const d = new Date(1736957375000);
const f = globalThis.savedNf.format;
globalThis.postSnap = f(0.125) + "|" + globalThis.savedDtf.format(d) + "|" + globalThis.savedNf.resolvedOptions().currency;
"#,
        "postSnap",
    );
    assert_eq!(post, "$0.13|Wednesday, January 15, 2025|USD");
}
