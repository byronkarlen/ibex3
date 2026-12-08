//! LLP 0020.018 (v0.14.0) verification:
//! - Verifier fixes (`LinFactStore::intersect` max-RHS join, `ExprKind::StrSlice` `no-trap` discharge,
//!   dynamic `subarray`/`strSlice` exact linear equality),
//! - `writeU32Dec` & `writeJsonStr` (RFC 8259 + WHATWG U+FFFD replacement) atomic 7-arm writers,
//! - Curried tagged templates `fmt(out, pos)` & `jsonFmt(out, pos)` with compile-time JSON skeleton
//!   validation (`IBX1143`) and Farkas `no-trap` discharge,
//! - Compile-time closed-set byte dispatch `matchBytes` & `matchBytesRange` (`IBX1141`),
//! - Pure certified `@ibex/std/pool`, `@ibex/std/map` (zero-GC HalfSipHash-1-3 + backward-shift delete),
//!   `@ibex/std/json` (`jsonEscapedByteLen`, `writeJsonString`), and `@ibex/std/algo` (`filterIndices*`, `dedupSortedI32`),
//! - End-to-end 7-arm bit-exact application kernel pipeline under `rollback-deterministic`.

use std::path::PathBuf;
use std::process::Command;

use crate::fuzz_diff::run_seven_arms_assert_identical;
use crate::{
    JsEmitOptions, check_and_certify, check_and_certify_path, check_source, emit_js,
};

fn tmp_v014_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("ibx_v014_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).expect("mkdir");
    d
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

#[test]
fn v014_std_modules_certify_and_slot_alloc_sroa_summary() {
    // 1. Every new/extended embedded `@ibex/std/*` module certifies with zero residual checks.
    for (name, src) in [
        ("pool.ibx.ts", crate::std_embed::STD_POOL),
        ("map.ibx.ts", crate::std_embed::STD_MAP),
        ("json.ibx.ts", crate::std_embed::STD_JSON),
    ] {
        let checked = check_and_certify(name, src, true).unwrap_or_else(|e| {
            panic!("Embedded stdlib `{name}` failed certification:\n{}", crate::format_diagnostics_human(&e));
        });
        // Verify zero BigInt usage in emitted JS for `@ibex/std/map` & `@ibex/std/pool` (Opus #3).
        if name == "map.ibx.ts" || name == "pool.ibx.ts" {
            let js = emit_js(&checked.module, &JsEmitOptions::default());
            assert!(
                !js.contains("BigInt(") && !js.contains("BigUint64Array"),
                "Zero-GC stdlib `{name}` must not emit BigInt in JS:\n{js}"
            );
        }
    }

    // 2. Flattened `SlotAllocResult` propagates `-1 <= r.index < gens.length` to callers via
    //    `FnSummary` so parallel SoA writes certify `bounds-eliminated` + `no-trap` (Neon #3).
    let dir = tmp_v014_dir("slot_sroa");
    let entry = dir.join("slot_caller.ibx.ts");
    std::fs::write(
        &entry,
        r#"
import { certify, requires, type InOut, type i32 } from "@ibex/prelude";
import { slotAlloc, type SlotAllocResult } from "@ibex/std/pool";

export function allocAndWriteSoa(
    gens: InOut<Int32Array>,
    freeStack: InOut<Int32Array>,
    values: InOut<Int32Array>,
    nextFresh: i32,
    freeTop: i32,
    liveCount: i32,
    v: i32,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(gens.length === freeStack.length && gens.length === values.length);
    const r: SlotAllocResult = slotAlloc(gens, freeStack, nextFresh, freeTop, liveCount);
    if (r.ok && r.index >= 0) {
        values[r.index] = v;
        return r.index;
    }
    return -1;
}
"#,
    )
    .unwrap();
    check_and_certify_path(&entry, true).unwrap_or_else(|e| {
        panic!("Flattened SlotAllocResult caller must prove bounds-eliminated + no-trap:\n{}", crate::format_diagnostics_human(&e));
    });

    // 3. Seeded W1 mutations on `@ibex/std/pool` and `@ibex/std/map` must fail certification.
    let mut_pool = crate::std_embed::STD_POOL.replace(
        "if (idx < 0 || idx >= gens.length) {",
        "if (idx < -1) {",
    );
    assert!(
        check_and_certify("mut_pool.ibx.ts", &mut_pool, true).is_err(),
        "dropping slotAlloc freeStack index bounds guard must fail certification"
    );
    let mut_map = crate::std_embed::STD_MAP.replace(
        "requires(keys.length === vals.length && keys.length === states.length && keys.length > 0);",
        "requires(keys.length > 0);",
    );
    assert!(
        check_and_certify("mut_map.ibx.ts", &mut_map, true).is_err(),
        "weakening bsMapI32 length equality requires must fail certification"
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v014_match_bytes_and_range_7arm_and_negatives() {
    let src = r#"
import {
    certify, i32, bytes, matchBytes, matchBytesRange, requires,
    type In, type StrSlice,
} from "@ibex/prelude";

const HTTP_METHODS = ["GET", "POST", "PUT", "PATCH", "DELETE", ""] as const;
const FIELDS = ["slug", "channel", "platform", "runtimeVersion", "café"] as const;

export function parseMethod(m: StrSlice): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    const id: i32 = matchBytes(m, HTTP_METHODS);
    switch (id) {
        case 0: return 10;
        case 1: return 20;
        case 2: return 30;
        case 3: return 40;
        case 4: return 50;
        case 5: return 60;
        default: return -1;
    }
}

export function lookupFieldWeight(buf: In<Uint8Array>, start: i32, end: i32, weights: In<Int32Array>): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(weights.length === 5);
    const id: i32 = matchBytesRange(buf, start, end, FIELDS);
    // DBM knows `-1 <= id <= 4` via `FnSummary::ret_bounds`!
    if (id >= 0) {
        return weights[id];
    }
    return -1;
}

export function inlineMatch(s: StrSlice): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    return matchBytes(s, ["alpha", "alps", "beta", "ab"] as const);
}

function benchMain(): i32 {
    const w = new Int32Array(5);
    w[0] = 7; w[1] = 11; w[2] = 13; w[3] = 17; w[4] = 19;
    let acc: i32 = 0;
    acc = (acc + parseMethod(bytes("GET"))) | 0;
    acc = (acc + parseMethod(bytes("POST"))) | 0;
    acc = (acc + parseMethod(bytes("PATCH"))) | 0;
    acc = (acc + parseMethod(bytes("DELETE"))) | 0;
    acc = (acc + parseMethod(bytes(""))) | 0;
    acc = (acc + parseMethod(bytes("HEAD"))) | 0;
    const raw = bytes("xxruntimeVersionyycafézz");
    const rawBuf = new Uint8Array(raw.length);
    for (let i: i32 = 0; i < raw.length; i++) {
        rawBuf[i] = raw[i];
    }
    acc = (acc + lookupFieldWeight(rawBuf, 2, 16, w)) | 0;
    acc = (acc + lookupFieldWeight(rawBuf, 18, 23, w)) | 0;
    acc = (acc + lookupFieldWeight(rawBuf, -1, 4, w)) | 0;
    acc = (acc + lookupFieldWeight(rawBuf, 10, 5, w)) | 0;
    acc = (acc + inlineMatch(bytes("alps")) * 100) | 0;
    acc = (acc + inlineMatch(bytes("none"))) | 0;
    return acc;
}
"#;

    let arm6_runner = r#"
import { bytes } from "@ibex/prelude";
import { parseMethod, lookupFieldWeight, inlineMatch } from "./kernel.ibx.ts";
const w = new Int32Array([7, 11, 13, 17, 19]);
let acc = 0;
acc = (acc + parseMethod(bytes("GET"))) | 0;
acc = (acc + parseMethod(bytes("POST"))) | 0;
acc = (acc + parseMethod(bytes("PATCH"))) | 0;
acc = (acc + parseMethod(bytes("DELETE"))) | 0;
acc = (acc + parseMethod(bytes(""))) | 0;
acc = (acc + parseMethod(bytes("HEAD"))) | 0;
const raw = bytes("xxruntimeVersionyycafézz");
acc = (acc + lookupFieldWeight(raw, 2, 16, w)) | 0;
acc = (acc + lookupFieldWeight(raw, 18, 23, w)) | 0;
acc = (acc + lookupFieldWeight(raw, -1, 4, w)) | 0;
acc = (acc + lookupFieldWeight(raw, 10, 5, w)) | 0;
acc = (acc + inlineMatch(bytes("alps")) * 100) | 0;
acc = (acc + inlineMatch(bytes("none"))) | 0;
console.log("OK " + acc);
"#;

    let wasm_runner = r#"
import fs from "node:fs";
import { instantiate } from "./kernel.wasm.mjs";
const mod = new WebAssembly.Module(fs.readFileSync(new URL("./kernel.wasm", import.meta.url)));
if (WebAssembly.Module.imports(mod).length !== 0) throw new Error("expected 0 wasm imports");
const inst = await instantiate(mod);
const te = new TextEncoder();
const w = new Int32Array([7, 11, 13, 17, 19]);
let acc = 0;
acc = (acc + inst.parseMethod(te.encode("GET"))) | 0;
acc = (acc + inst.parseMethod(te.encode("POST"))) | 0;
acc = (acc + inst.parseMethod(te.encode("PATCH"))) | 0;
acc = (acc + inst.parseMethod(te.encode("DELETE"))) | 0;
acc = (acc + inst.parseMethod(te.encode(""))) | 0;
acc = (acc + inst.parseMethod(te.encode("HEAD"))) | 0;
const raw = te.encode("xxruntimeVersionyycafézz");
acc = (acc + inst.lookupFieldWeight(raw, 2, 16, w)) | 0;
acc = (acc + inst.lookupFieldWeight(raw, 18, 23, w)) | 0;
acc = (acc + inst.lookupFieldWeight(raw, -1, 4, w)) | 0;
acc = (acc + inst.lookupFieldWeight(raw, 10, 5, w)) | 0;
acc = (acc + inst.inlineMatch(te.encode("alps")) * 100) | 0;
acc = (acc + inst.inlineMatch(te.encode("none"))) | 0;
console.log("OK " + acc);
"#;

    let out = run_seven_arms_assert_identical("v014_match_bytes_7arm", src, arm6_runner, wasm_runner);
    // Expected: 10+20+40+50+60-1 + 17+19-1-1 + 100 - 1 = 312
    assert_eq!(out, "OK 312");

    // Negative tests: duplicate keys and non-literal keys must be rejected with IBX1141.
    let dup_src = r#"
import { matchBytes, type StrSlice, type i32 } from "@ibex/prelude";
export function f(s: StrSlice): i32 {
    return matchBytes(s, ["GET", "POST", "GET"] as const);
}
"#;
    let d = check_source("dup.ibx.ts", dup_src).expect_err("duplicate keys must fail");
    assert!(
        d.iter().any(|x| x.code == "IBX1141"),
        "duplicate keys must emit IBX1141, got: {d:?}"
    );

    let non_lit = r#"
import { matchBytes, type StrSlice, type i32 } from "@ibex/prelude";
export function f(s: StrSlice, x: i32): i32 {
    return matchBytes(s, x);
}
"#;
    let d2 = check_source("nonlit.ibx.ts", non_lit).expect_err("non-literal keys must fail");
    assert!(
        d2.iter().any(|x| x.code == "IBX1141"),
        "non-literal keys must emit IBX1141, got: {d2:?}"
    );
}

#[test]
fn v014_fmt_json_fmt_farkas_7arm_and_injection_rejection() {
    // 1. Flagship §3.2 example certifies `no-trap` at exact `86 + 6 * decision.length`
    //    and REFUSES `no-trap` at `85 + 6 * decision.length`!
    let ok_src = r#"
import {
    certify, jsonFmt, requires,
    type Out, type StrSlice, type i32, type f64,
} from "@ibex/prelude";

export function formatDecisionJson(
    out: Out<Uint8Array>,
    decision: StrSlice,
    bucket: i32,
    score: f64,
    allowed: boolean,
): i32 {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    requires(out.length >= 86 + 6 * decision.length);
    let pos: i32 = 0;
    pos = jsonFmt(out, pos)`{"decision":${decision},"bucket":${bucket},"score":${score},"allowed":${allowed}}`;
    return pos;
}
"#;
    check_and_certify("fmt_exact_86.ibx.ts", ok_src, true).unwrap_or_else(|e| {
        panic!("formatDecisionJson with 86 + 6*len must certify no-trap:\n{}", crate::format_diagnostics_human(&e));
    });

    let under_src = ok_src.replace("86 + 6 * decision.length", "85 + 6 * decision.length");
    assert!(
        check_and_certify("fmt_under_85.ibx.ts", &under_src, true).is_err(),
        "formatDecisionJson with 85 + 6*len must REFUSE no-trap!"
    );

    // 2. Negative compile-time injection & skeleton checks (`IBX1143`, `IBX1142`, `IBX1040`).
    for (tag, bad_src, expect_code) in [
        (
            "quoted_hole_injection",
            r#"import { jsonFmt, type Out, type StrSlice, type i32 } from "@ibex/prelude";
export function f(out: Out<Uint8Array>, p: StrSlice): i32 { return jsonFmt(out, 0)`["${p}"]`; }"#,
            "IBX1143",
        ),
        (
            "object_key_hole",
            r#"import { jsonFmt, type Out, type StrSlice, type i32 } from "@ibex/prelude";
export function f(out: Out<Uint8Array>, k: StrSlice): i32 { return jsonFmt(out, 0)`{${k}:1}`; }"#,
            "IBX1143",
        ),
        (
            "trailing_comma",
            r#"import { jsonFmt, type Out, type i32 } from "@ibex/prelude";
export function f(out: Out<Uint8Array>, x: i32): i32 { return jsonFmt(out, 0)`{"a":${x},}`; }"#,
            "IBX1143",
        ),
        (
            "nested_subexpr",
            r#"import { fmt, type Out, type i32 } from "@ibex/prelude";
export function f(out: Out<Uint8Array>): i32 { return (1 + fmt(out, 0)`hi`) | 0; }"#,
            "IBX1142",
        ),
        (
            "readonly_dst",
            r#"import { fmt, type In, type i32 } from "@ibex/prelude";
export function f(out: In<Uint8Array>): i32 { return fmt(out, 0)`hi`; }"#,
            "IBX1040",
        ),
    ] {
        let diags = check_source(&format!("{tag}.ibx.ts"), bad_src).expect_err("bad template must fail");
        assert!(
            diags.iter().any(|d| d.code == expect_code),
            "Case `{tag}` expected {expect_code}, got: {:?}",
            diags.iter().map(|d| (&d.code, &d.message)).collect::<Vec<_>>()
        );
    }

    // 3. Full 7-arm bit-exact test of `fmt`, `jsonFmt`, `writeU32Dec`, `writeJsonStr`,
    //    escaping, valid/invalid UTF-8 U+FFFD replacement, non-finite f64, u32 > 2^31, eval order.
    let src = r#"
import {
    certify, i32, u32, i53, f64, bytes, fmt, jsonFmt, writeU32Dec, writeJsonStr, requires,
    type In, type Out, type StrSlice,
} from "@ibex/prelude";

export function formatAll(
    out: Out<Uint8Array>,
    raw: In<Uint8Array>,
    tag: StrSlice,
    u: u32,
    big: i53,
    nanVal: f64,
    negZero: f64,
): i32 {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    requires(out.length >= 256 + 6 * raw.length + 6 * tag.length);
    let pos: i32 = 0;
    pos = jsonFmt(out, pos)`{"tag":${tag},"raw":${raw},"u":${u},"big":${big},"nan":${nanVal},"z":${negZero},"ok":${true},"no":${false}}`;
    // Also exercise `fmt` with pos self-capture (`off=${pos}`) and `writeU32Dec`:
    pos = fmt(out, pos)`|off=${pos}|u=`;
    pos = writeU32Dec(out, pos, u);
    pos = fmt(out, pos)`|end`;
    return pos;
}

export function hashOut(buf: In<Uint8Array>, n: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(0 <= n && n <= buf.length);
    let h: u32 = u32(2166136261);
    for (let i: i32 = 0; i < n; i++) {
        h = (h ^ u32(buf[i])) >>> 0;
        h = Math.imul(h | 0, 16777619) >>> 0;
    }
    return h | 0;
}

function benchMain(): i32 {
    // Raw bytes containing quotes, backslash, control chars (0x00, 0x08, 0x0a, 0x1f),
    // valid UTF-8 ("é", "🚀"), and invalid UTF-8 (0x80, overlong 0xc0 0xaf, truncated 0xe2 0x82, surrogate 0xed 0xa0 0x80).
    const raw = new Uint8Array(22);
    raw[0] = 0x22; raw[1] = 0x5c; raw[2] = 0x00; raw[3] = 0x08; raw[4] = 0x0a; raw[5] = 0x1f;
    raw[6] = 0xc3; raw[7] = 0xa9; // é
    raw[8] = 0xf0; raw[9] = 0x9f; raw[10] = 0x9a; raw[11] = 0x80; // 🚀
    raw[12] = 0x80; // bare continuation -> U+FFFD
    raw[13] = 0xc0; raw[14] = 0xaf; // overlong -> 2x U+FFFD
    raw[15] = 0xe2; raw[16] = 0x82; // truncated 3-byte (valid 2-byte prefix) -> 1x U+FFFD
    raw[17] = 0x41; // 'A'
    raw[18] = 0xed; raw[19] = 0xa0; raw[20] = 0x80; // surrogate -> 3x U+FFFD
    raw[21] = 0x21; // '!'
    const out = new Uint8Array(512);
    const n: i32 = formatAll(out, raw, bytes("a\"b\tc"), u32(2147483648), i53(9007199254740991), 0.0 / 0.0, -0.0);
    return (n * 31 + hashOut(out, n)) | 0;
}
"#;

    let arm6_runner = r#"
import { bytes, u32, i53, writeU32Dec, writeJsonStr } from "@ibex/prelude";
import { formatAll, hashOut } from "./kernel.ibx.ts";
const raw = new Uint8Array([
  0x22, 0x5c, 0x00, 0x08, 0x0a, 0x1f,
  0xc3, 0xa9,
  0xf0, 0x9f, 0x9a, 0x80,
  0x80,
  0xc0, 0xaf,
  0xe2, 0x82,
  0x41,
  0xed, 0xa0, 0x80,
  0x21,
]);
const out = new Uint8Array(512);
const n = formatAll(out, raw, bytes("a\"b\tc"), u32(2147483648), i53(9007199254740991), NaN, -0.0);
// Verify the JSON prefix is valid RFC 8259 JSON and parses back cleanly!
const fullText = new TextDecoder("utf-8", { fatal: true }).decode(out.subarray(0, n));
const [jsonPart, rest] = fullText.split("|off=");
const parsed = JSON.parse(jsonPart);
if (parsed.tag !== "a\"b\tc" || parsed.u !== 2147483648 || parsed.big !== 9007199254740991 || parsed.nan !== null || parsed.z !== 0 || parsed.ok !== true || parsed.no !== false) {
  throw new Error("JSON parse mismatch: " + jsonPart);
}
if (!rest.endsWith("|u=2147483648|end")) throw new Error("fmt tail mismatch: " + rest);
// Verify trap-atomicity for writeU32Dec & writeJsonStr on short buffers:
const short9 = new Uint8Array(9).fill(0xaa);
let trapped1 = false;
try { writeU32Dec(short9, 0, 2147483648); } catch { trapped1 = true; }
if (!trapped1 || !short9.every(x => x === 0xaa)) throw new Error("writeU32Dec not trap-atomic");
const short5 = new Uint8Array(5).fill(0xbb);
let trapped2 = false;
try { writeJsonStr(short5, 0, bytes("abcd")); } catch { trapped2 = true; }
if (!trapped2 || !short5.every(x => x === 0xbb)) throw new Error("writeJsonStr not trap-atomic");
console.log("OK " + ((Math.imul(n, 31) + hashOut(out, n)) | 0));
"#;

    let wasm_runner = r#"
import fs from "node:fs";
import { instantiate } from "./kernel.wasm.mjs";
const mod = new WebAssembly.Module(fs.readFileSync(new URL("./kernel.wasm", import.meta.url)));
if (WebAssembly.Module.imports(mod).length !== 0) throw new Error("expected 0 wasm imports");
const inst = await instantiate(mod);
const raw = new Uint8Array([
  0x22, 0x5c, 0x00, 0x08, 0x0a, 0x1f,
  0xc3, 0xa9,
  0xf0, 0x9f, 0x9a, 0x80,
  0x80,
  0xc0, 0xaf,
  0xe2, 0x82,
  0x41,
  0xed, 0xa0, 0x80,
  0x21,
]);
const out = new Uint8Array(512);
const n = inst.formatAll(out, raw, new TextEncoder().encode("a\"b\tc"), 2147483648, 9007199254740991, NaN, -0.0);
const h = inst.hashOut(out, n);
console.log("OK " + ((Math.imul(n, 31) + h) | 0));
"#;

    let res = run_seven_arms_assert_identical("v014_fmt_json_7arm", src, arm6_runner, wasm_runner);
    assert!(res.starts_with("OK "), "unexpected 7-arm fmt output: {res}");
}

#[test]
fn v014_end_to_end_app_pipeline_pool_map_churn_and_rollback_7arm() {
    let dir = tmp_v014_dir("app_pipeline");
    let build_out = dir.join("node_modules/@ibex/std");
    let pre_dir = dir.join("node_modules/@ibex/prelude");
    std::fs::create_dir_all(&pre_dir).unwrap();
    std::fs::write(
        pre_dir.join("package.json"),
        r#"{"name":"@ibex/prelude","type":"module","exports":"./index.mjs"}"#,
    )
    .unwrap();
    std::fs::write(pre_dir.join("index.mjs"), crate::IBEX_TS_PRELUDE_JS).unwrap();

    // Build publishable @ibex/std (including new `pool` and `map`!) for Stock Node Arm 6.
    let build = Command::new("node")
        .arg(repo_root().join("scripts/build-std.mjs"))
        .arg("--out")
        .arg(&build_out)
        .output()
        .expect("run build-std.mjs");
    assert!(
        build.status.success(),
        "build-std.mjs failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    assert!(build_out.join("pool.mjs").is_file());
    assert!(build_out.join("map.mjs").is_file());

    // End-to-end application kernel exercising:
    //  - `matchBytesRange` + `jsonNextToken` + `strSlice` (now `no-trap` + exact dynamic length!)
    //  - `@ibex/std/pool` (`BytePool` + `SlotPool` ABA rejection + flat SROA indexing)
    //  - `@ibex/std/map` (HalfSipHash-1-3 + backward-shift delete under 1,000-op churn)
    //  - `@ibex/std/json` (`writeJsonString` matching `jsonFmt` byte-for-byte!)
    //  - `@ibex/std/algo` (`filterIndicesI32`, `dedupSortedI32`)
    //  - Dynamic `strSlice` -> `jsonFmt` under `certify("rollback-deterministic")`!
    let kernel_src = r#"
import {
    certify, i32, u32, bytes, strSlice, matchBytes, matchBytesRange, jsonFmt, requires,
    type In, type InOut, type Out, type StrSlice,
} from "@ibex/prelude";
import {
    poolPushSlice, poolSpansEq, slotPoolInit, slotAlloc, slotFree, slotIsLive,
    type PoolAlloc, type SlotAllocResult, type SlotFreeResult,
} from "@ibex/std/pool";
import {
    bsMapI32Insert, bsMapI32Find, bsMapI32Delete,
    poolMapInsert, poolMapFindSlice, poolMapDeleteSlice,
} from "@ibex/std/map";
import {
    JsonTokenKind, jsonNextToken, jsonEscapedByteLen, writeJsonString,
    type JsonToken, type JsonWriteResult,
} from "@ibex/std/json";
import { filterIndicesI32, dedupSortedI32 } from "@ibex/std/algo";

const ROUTES = ["health", "manifest", "rollout", "metrics"] as const;

export function runAppStep(
    reqJson: In<Uint8Array>,
    out: Out<Uint8Array>,
    pool: InOut<Uint8Array>,
    kOffs: InOut<Int32Array>,
    kLens: InOut<Int32Array>,
    kHashes: InOut<Uint32Array>,
    kVals: InOut<Int32Array>,
    kStates: InOut<Uint8Array>,
    gens: InOut<Int32Array>,
    freeStack: InOut<Int32Array>,
    rowScores: InOut<Int32Array>,
    k0: u32,
    k1: u32,
): i32 {
    certify("rollback-deterministic");
    requires(
        kOffs.length === 16 &&
            kLens.length === 16 &&
            kHashes.length === 16 &&
            kVals.length === 16 &&
            kStates.length === 16 &&
            gens.length === 8 &&
            freeStack.length === 8 &&
            rowScores.length === 8 &&
            pool.length >= 128 &&
            out.length >= 320,
    );

    // 1. Parse route string token from reqJson (`{"route":"rollout"}`) via jsonNextToken + matchBytesRange.
    let routeId: i32 = -1;
    let p: i32 = 0;
    const t0: JsonToken = jsonNextToken(reqJson, p, reqJson.length);
    if (t0.kind === JsonTokenKind.LBrace && t0.next >= 0 && t0.next <= reqJson.length) {
        const t1: JsonToken = jsonNextToken(reqJson, t0.next, reqJson.length);
        if (t1.kind === JsonTokenKind.String && t1.next >= 0 && t1.next <= reqJson.length) {
            const t2: JsonToken = jsonNextToken(reqJson, t1.next, reqJson.length);
            if (t2.kind === JsonTokenKind.Colon && t2.next >= 0 && t2.next <= reqJson.length) {
                const t3: JsonToken = jsonNextToken(reqJson, t2.next, reqJson.length);
                if (
                    t3.kind === JsonTokenKind.String &&
                    matchBytesRange(reqJson, t1.start, t1.end, ["route", "action"] as const) === 0
                ) {
                    routeId = matchBytesRange(reqJson, t3.start, t3.end, ROUTES);
                }
            }
        }
    }

    // 2. Push keys into per-phase byte pool & index in backward-shift poolMap.
    for (let i: i32 = 0; i < 16; i++) {
        kStates[i] = 0;
    }
    let cur: i32 = 0;
    const a1: PoolAlloc = poolPushSlice(pool, cur, bytes("alpha"));
    if (!a1.ok) return -1;
    cur = a1.next;
    const a2: PoolAlloc = poolPushSlice(pool, cur, bytes("beta\"1"));
    if (!a2.ok) return -1;
    cur = a2.next;
    const a3: PoolAlloc = poolPushSlice(pool, cur, bytes("alpha"));
    if (!a3.ok) return -1;
    cur = a3.next;
    const sameAlpha: boolean = poolSpansEq(
        pool,
        { off: a1.off, len: a1.len },
        { off: a3.off, len: a3.len },
    );

    const s1: i32 = poolMapInsert(kOffs, kLens, kHashes, kVals, kStates, pool, a1.off, a1.len, 101, k0, k1);
    const s2: i32 = poolMapInsert(kOffs, kLens, kHashes, kVals, kStates, pool, a2.off, a2.len, 202, k0, k1);
    const deleted: boolean = poolMapDeleteSlice(kOffs, kLens, kHashes, kVals, kStates, pool, bytes("alpha"), k0, k1);
    const foundBeta: i32 = poolMapFindSlice(kOffs, kLens, kHashes, kStates, pool, bytes("beta\"1"), k0, k1);
    const betaVal: i32 = foundBeta >= 0 && foundBeta < kVals.length ? kVals[foundBeta] : -1;

    // 3. Generational SlotPool alloc/free/ABA test + direct SoA write under bounds-eliminated!
    slotPoolInit(gens);
    let nf: i32 = 0;
    let ft: i32 = 0;
    let lc: i32 = 0;
    const sa: SlotAllocResult = slotAlloc(gens, freeStack, nf, ft, lc);
    if (!sa.ok || sa.index < 0) return -2;
    nf = sa.nextFresh; ft = sa.freeTop; lc = sa.liveCount;
    rowScores[sa.index] = 777;
    const sf: SlotFreeResult = slotFree(gens, freeStack, nf, ft, lc, sa.index, sa.gen);
    if (!sf.ok) return -3;
    nf = sf.nextFresh; ft = sf.freeTop; lc = sf.liveCount;
    const sb: SlotAllocResult = slotAlloc(gens, freeStack, nf, ft, lc);
    if (!sb.ok || sb.index < 0) return -4;
    rowScores[sb.index] = 888;
    // Stale handle `(sa.index, sa.gen)` MUST be rejected even though `sb.index === sa.index`!
    const staleAlive: boolean = slotIsLive(gens, sa.index, sa.gen);
    const freshAlive: boolean = slotIsLive(gens, sb.index, sb.gen);

    // 4. Dynamic `strSlice` on pool span -> `jsonFmt` under `rollback-deterministic` (no-trap)!
    let outPos: i32 = 0;
    const a2End: i32 = (a2.off + a2.len) | 0;
    if (a2.off >= 0 && a2.len >= 0 && a2End >= a2.off && a2End <= pool.length) {
        const spanSlice: StrSlice = strSlice(pool, a2.off, a2End);
        if (spanSlice.length <= 24) {
            outPos = jsonFmt(out, outPos)`{"route":${routeId},"val":${betaVal},"key":${spanSlice},"same":${sameAlpha},"del":${deleted},"stale":${staleAlive},"fresh":${freshAlive},"score":${rowScores[sb.index]},"s1":${s1 >= 0},"s2":${s2 >= 0}}`;
        }
    }
    return outPos;
}

export function churnAndAlgoKernel(k0: u32, k1: u32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    // Stack-promoted fixed arrays for 1,000 insert/delete cycles on a 32-slot backward-shift map!
    const keys = new Int32Array(32);
    const vals = new Int32Array(32);
    const states = new Uint8Array(32);
    for (let i: i32 = 0; i < 16; i++) {
        bsMapI32Insert(keys, vals, states, i, i * 10, k0, k1);
    }
    for (let step: i32 = 0; step < 500; step++) {
        const oldKey: i32 = step;
        const newKey: i32 = step + 16;
        bsMapI32Delete(keys, vals, states, oldKey, k0, k1);
        bsMapI32Insert(keys, vals, states, newKey, newKey * 10, k0, k1);
    }
    let sum: i32 = 0;
    for (let k: i32 = 500; k < 516; k++) {
        const sl: i32 = bsMapI32Find(keys, states, k, k0, k1);
        if (sl >= 0 && sl < 32) {
            sum = (sum + vals[sl]) | 0;
        }
    }
    // Verify deleted key is gone:
    if (bsMapI32Find(keys, states, 42, k0, k1) !== -1) {
        return -999;
    }
    // Exercise `filterIndicesI32`, `dedupSortedI32`, and `writeJsonString`:
    const xs = new Int32Array(6);
    xs[0] = 2; xs[1] = 2; xs[2] = 5; xs[3] = 5; xs[4] = 9; xs[5] = 12;
    const idxOut = new Int32Array(6);
    const kept: i32 = filterIndicesI32(xs, idxOut, (v: i32): boolean => v >= 5);
    const uniq: i32 = dedupSortedI32(xs, 6);
    const src = new Uint8Array(3);
    src[0] = 0x22; src[1] = 0x61; src[2] = 0x0a;
    const dst = new Uint8Array(16);
    const need: i32 = jsonEscapedByteLen(src, 0, 3);
    const wr: JsonWriteResult = writeJsonString(dst, 0, src, 0, 3);
    return (sum + kept * 100 + uniq * 10 + (wr.ok && wr.next === need ? need : -1)) | 0;
}

function benchMain(): i32 {
    const req = bytes("{\"route\":\"rollout\"}");
    const reqBuf = new Uint8Array(19);
    for (let i: i32 = 0; i < 19; i++) reqBuf[i] = req[i];
    const out = new Uint8Array(320);
    const pool = new Uint8Array(128);
    const kOffs = new Int32Array(16);
    const kLens = new Int32Array(16);
    const kHashes = new Uint32Array(16);
    const kVals = new Int32Array(16);
    const kStates = new Uint8Array(16);
    const gens = new Int32Array(8);
    const freeStack = new Int32Array(8);
    const rowScores = new Int32Array(8);
    const n: i32 = runAppStep(
        reqBuf, out, pool, kOffs, kLens, kHashes, kVals, kStates,
        gens, freeStack, rowScores, u32(0x12345678), u32(0x9abcdef0),
    );
    let h: u32 = u32(2166136261);
    for (let i: i32 = 0; i < n; i++) {
        h = (h ^ u32(out[i])) >>> 0;
        h = Math.imul(h | 0, 16777619) >>> 0;
    }
    const c: i32 = churnAndAlgoKernel(u32(0x12345678), u32(0x9abcdef0));
    return ((h | 0) ^ (c + n)) | 0;
}
"#;

    let entry = dir.join("app_kernel.ibx.ts");
    std::fs::write(&entry, kernel_src).unwrap();

    // Verify full linking + certification (`rollback-deterministic` + `bounds-eliminated` + `no-trap`).
    let checked = crate::check_and_certify_path_with_report(&entry, true).unwrap_or_else(|(e, rep)| {
        if let Some(rep) = rep {
            for ob in &rep.obligations {
                if ob.status != crate::ObligationStatus::Proved {
                    eprintln!("RESIDUAL app: {ob:?}");
                }
            }
        }
        panic!("End-to-end v0.14 application kernel failed certification:\n{}", crate::format_diagnostics_human(&e));
    });
    // Also verify zero BigInt in emitted JS!
    let emitted_js = emit_js(&checked.module, &JsEmitOptions::default());
    assert!(
        !emitted_js.contains("BigInt("),
        "Zero-GC v0.14 application kernel must not emit BigInt in JS!"
    );

    // Run Stock Node directly against raw `app_kernel.ibx.ts` (Arm 6) AND compare against C11 `-O3` (Arm 1)!
    let arm6_script = r#"
import { u32 } from "@ibex/prelude";
import { runAppStep, churnAndAlgoKernel } from "./app_kernel.ibx.ts";
const req = new TextEncoder().encode('{"route":"rollout"}');
const out = new Uint8Array(320);
const pool = new Uint8Array(128);
const kOffs = new Int32Array(16), kLens = new Int32Array(16), kHashes = new Uint32Array(16);
const kVals = new Int32Array(16), kStates = new Uint8Array(16);
const gens = new Int32Array(8), freeStack = new Int32Array(8), rowScores = new Int32Array(8);
const n = runAppStep(req, out, pool, kOffs, kLens, kHashes, kVals, kStates, gens, freeStack, rowScores, u32(0x12345678), u32(0x9abcdef0));
const text = new TextDecoder().decode(out.subarray(0, n));
const parsed = JSON.parse(text);
if (parsed.route !== 2 || parsed.val !== 202 || parsed.key !== 'beta"1' || !parsed.same || !parsed.del || parsed.stale !== false || parsed.fresh !== true || parsed.score !== 888) {
  throw new Error("App step JSON mismatch: " + text);
}
let h = 2166136261 >>> 0;
for (let i = 0; i < n; i++) {
  h = (h ^ out[i]) >>> 0;
  h = Math.imul(h | 0, 16777619) >>> 0;
}
const c = churnAndAlgoKernel(u32(0x12345678), u32(0x9abcdef0));
console.log("OK " + (((h | 0) ^ ((c + n) | 0)) | 0));
"#;
    std::fs::write(dir.join("run_arm6.mjs"), arm6_script).unwrap();
    let arm6 = Command::new("node")
        .current_dir(&dir)
        .arg("run_arm6.mjs")
        .output()
        .expect("run Stock Node arm 6");
    assert!(
        arm6.status.success(),
        "Arm 6 Stock Node failed:\n{}",
        String::from_utf8_lossy(&arm6.stderr)
    );
    let arm6_out = String::from_utf8_lossy(&arm6.stdout).trim().to_owned();

    // Compile linked module to native C11 -O3 binary (Arm 1) and run `benchMain`!
    let c_opts = crate::CEmitOptions { emit_main: true, ..crate::CEmitOptions::default() };
    let c_src = crate::emit_c(&checked.module, &c_opts);
    let bin = dir.join("app_native");
    crate::compile_c_to_binary(&c_src, &bin, &c_opts).expect("compile native C11");
    let arm1 = Command::new(&bin).output().expect("run native C11");
    assert!(
        arm1.status.success(),
        "Arm 1 C11 failed:\n{}",
        String::from_utf8_lossy(&arm1.stderr)
    );
    let arm1_out = String::from_utf8_lossy(&arm1.stdout).trim().to_owned();
    assert_eq!(arm1_out, arm6_out, "Arm 1 (C11 -O3) vs Arm 6 (Stock Node) mismatch!");

    // Arm 2: ASan + UBSan strict C11 verification!
    let asan_opts = crate::CEmitOptions { emit_main: true, ubsan: true, ..crate::CEmitOptions::default() };
    let asan_bin = dir.join("app_asan");
    crate::compile_c_to_binary(&c_src, &asan_bin, &asan_opts).expect("compile ASan+UBSan C11");
    let arm2 = Command::new(&asan_bin).output().expect("run ASan+UBSan");
    assert!(
        arm2.status.success(),
        "Arm 2 ASan+UBSan failed:\n{}",
        String::from_utf8_lossy(&arm2.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&arm2.stdout).trim(),
        arm6_out,
        "Arm 2 (ASan+UBSan) vs Arm 6 mismatch!"
    );

    // Verify freestanding 0-import Wasm C11 source generation (even if wasm-ld is absent):
    let wasm_pruned = crate::prepare_wasm_module(&checked.module, &crate::WasmEmitOptions::default())
        .expect("prepare wasm module");
    let trans = crate::scan_wasm_transcendentals(&wasm_pruned);
    assert!(!trans.any(), "v0.14 app kernel must require 0 wasm imports");
    let wasm_c = crate::emit_wasm_c(&wasm_pruned, &crate::WasmEmitOptions::default());
    assert!(!wasm_c.contains("<stdio.h>") && !wasm_c.contains("<stdlib.h>"), "freestanding wasm C11 must be zero-libc");

    // Also run Compiled JS (Arm 3) & freestanding 0-import .wasm (Arm 7)!
    std::fs::write(
        dir.join("run_arm3.mjs"),
        format!("{emitted_js}\nconsole.log('OK ' + benchMain());\n"),
    )
    .unwrap();
    let arm3 = Command::new("node")
        .current_dir(&dir)
        .arg("run_arm3.mjs")
        .output()
        .expect("run Arm 3 compiled JS");
    assert!(
        arm3.status.success(),
        "Arm 3 Compiled JS failed:\n{}",
        String::from_utf8_lossy(&arm3.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&arm3.stdout).trim(),
        arm6_out,
        "Arm 3 (Compiled JS) vs Arm 6 mismatch!"
    );

    if crate::WasmToolchain::probe().is_some() {
        let _wasm_out = crate::compile_wasm_module(
            &checked.module,
            &dir.join("app.wasm"),
            &crate::WasmEmitOptions::default(),
        )
        .expect("compile freestanding .wasm");
        let wasm_script = r#"
import fs from "node:fs";
import { instantiate } from "./app.wasm.mjs";
const mod = new WebAssembly.Module(fs.readFileSync(new URL("./app.wasm", import.meta.url)));
if (WebAssembly.Module.imports(mod).length !== 0) throw new Error("expected 0 wasm imports");
const inst = await instantiate(mod);
const req = new TextEncoder().encode('{"route":"rollout"}');
const out = new Uint8Array(320);
const pool = new Uint8Array(128);
const kOffs = new Int32Array(16), kLens = new Int32Array(16), kHashes = new Uint32Array(16);
const kVals = new Int32Array(16), kStates = new Uint8Array(16);
const gens = new Int32Array(8), freeStack = new Int32Array(8), rowScores = new Int32Array(8);
const n = inst.runAppStep(req, out, pool, kOffs, kLens, kHashes, kVals, kStates, gens, freeStack, rowScores, 0x12345678, 0x9abcdef0);
let h = 2166136261 >>> 0;
for (let i = 0; i < n; i++) {
  h = (h ^ out[i]) >>> 0;
  h = Math.imul(h | 0, 16777619) >>> 0;
}
const c = inst.churnAndAlgoKernel(0x12345678, 0x9abcdef0);
console.log("OK " + (((h | 0) ^ ((c + n) | 0)) | 0));
"#;
        std::fs::write(dir.join("run_wasm.mjs"), wasm_script).unwrap();
        let arm7 = Command::new("node")
            .current_dir(&dir)
            .arg("run_wasm.mjs")
            .output()
            .expect("run Arm 7 wasm");
        assert!(
            arm7.status.success(),
            "Arm 7 Wasm failed:\n{}",
            String::from_utf8_lossy(&arm7.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&arm7.stdout).trim(),
            arm6_out,
            "Arm 7 (0-import Wasm) vs Arm 6 mismatch!"
        );
    }

    let _ = std::fs::remove_dir_all(&dir);
}
