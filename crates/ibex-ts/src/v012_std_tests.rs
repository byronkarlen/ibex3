//! LLP 0020.010 verification: `@ibex/std/*` full-export instantiation certification ratchet,
//! pay-only-for-what-you-call dead-function pruning, W1 seeded mutations, `scripts/build-std.mjs`
//! temp-dir packaging smoke test, and 7-arm differential parity across all 6 stdlib modules.

use std::path::{Path, PathBuf};
use std::process::Command;

use ibex_vm::{Vm, VmConfig};

use crate::dead_prune::{PruneRoots, prune_dead_items};
use crate::{
    CEmitOptions, JsEmitOptions, WasmEmitOptions, WasmToolchain, check_and_certify,
    check_and_certify_path, compile_c_to_binary, compile_to_ibc, compile_wasm_module, emit_c,
    emit_js, format_diagnostics_human,
};

fn tmp_std_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("ibx_v012_std_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).expect("mkdir");
    d
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

#[test]
fn v012_std_full_instantiation_certification_ratchet() {
    let dir = tmp_std_dir("cert_ratchet");
    let entry = dir.join("cert_all_std.ibx.ts");
    // Imports and instantiates EVERY exported function across all 6 `@ibex/std/*` modules!
    let src = r#"
import { i32, u32, f64, requires, type In, type Out, type InOut } from "@ibex/prelude";
import {
    some, none, ok, err, isSome, isOk, unwrapOr, unwrapResultOr, mapOption,
    type Option, type Result, type Pair,
} from "@ibex/std/result";
import {
    binarySearchI32, lowerBoundI32, upperBoundI32,
    foldI32Wrap, foldF64, countWhereI32, findFirstI32,
    mapIntoI32, filterIntoI32, insertionSortI32,
} from "@ibex/std/algo";
import {
    bitsetTestWord, bitsetSetWord, bitsetClearWord,
    bitsetTestBit, bitsetSetBit, bitsetClearBit,
    popcnt32, bitsetPopcountWrap,
} from "@ibex/std/bitset";
import {
    utf8NextCodePoint, isValidUtf8, parseU32Dec, parseI32Dec, trimAsciiRange,
    type Utf8DecodeResult, type ParseI32Result, type ParseU32Result, type ByteRange,
} from "@ibex/std/text";
import {
    fnv1a32, murmur3Mix32, flatMapI32Find, flatMapI32Insert,
} from "@ibex/std/hash";
import {
    JsonTokenKind, jsonSkipWs, jsonScanString, jsonScanNumber, jsonScanKeyword, jsonNextToken,
    type JsonToken,
} from "@ibex/std/json";

export function verifyResult(x: i32): i32 {
    const o1: Option<i32> = some<i32>(x);
    const o2: Option<i32> = none<i32>();
    const o3: Option<i32> = mapOption<i32, i32>(o1, (v: i32): i32 => (v + 1) | 0);
    const r1: Result<i32, i32> = ok<i32, i32>(x);
    const r2: Result<i32, i32> = err<i32, i32>(9);
    const pr: Pair<i32, i32> = { first: unwrapOr<i32>(o3, 0), second: unwrapResultOr<i32, i32>(r1, 0) };
    const b: i32 = (isSome<i32>(o2) ? 1 : 0) + (isOk<i32, i32>(r2) ? 2 : 0);
    return (pr.first + pr.second + b) | 0;
}

export function verifyAlgo(
    xs: InOut<Int32Array>,
    dst: Out<Int32Array>,
    fs: In<Float64Array>,
    target: i32,
): i32 {
    requires(xs.length <= dst.length);
    insertionSortI32(xs);
    const a: i32 = binarySearchI32(xs, target);
    const b: i32 = lowerBoundI32(xs, target);
    const c: i32 = upperBoundI32(xs, target);
    const s: i32 = foldI32Wrap(xs, 0, (acc: i32, v: i32): i32 => (acc + v) | 0);
    const sf: f64 = foldF64(fs, 0.0, (acc: f64, v: f64): f64 => acc + v);
    const cnt: i32 = countWhereI32(xs, (v: i32): boolean => v > 0);
    const fi: i32 = findFirstI32(xs, (v: i32): boolean => v === target);
    mapIntoI32(xs, dst, (v: i32): i32 => (v * 2) | 0);
    const flt: i32 = filterIntoI32(xs, dst, (v: i32): boolean => (v & 1) === 0);
    return (a + b + c + s + i32(sf) + cnt + fi + flt) | 0;
}

export function verifyBitset(words: InOut<Uint32Array>): u32 {
    requires(words.length >= 2);
    bitsetSetWord(words, 0, 3);
    const t1: boolean = bitsetTestWord(words, 0, 3);
    bitsetClearWord(words, 0, 3);
    const s1: boolean = bitsetSetBit(words, 35);
    const t2: boolean = bitsetTestBit(words, 35);
    const c1: boolean = bitsetClearBit(words, 35);
    const p: u32 = (popcnt32(u32(0xf0f0f0f0)) + bitsetPopcountWrap(words)) >>> 0;
    return (p + u32((t1 ? 1 : 0) + (s1 ? 2 : 0) + (t2 ? 4 : 0) + (c1 ? 8 : 0))) >>> 0;
}

export function verifyText(buf: In<Uint8Array>): i32 {
    const valid: boolean = isValidUtf8(buf);
    const u: Utf8DecodeResult = utf8NextCodePoint(buf, 0, buf.length);
    const pu: ParseU32Result = parseU32Dec(buf, 0, buf.length);
    const pi: ParseI32Result = parseI32Dec(buf, 0, buf.length);
    const tr: ByteRange = trimAsciiRange(buf, 0, buf.length);
    return ((valid ? 1 : 0) + (u.cp | 0) + (pu.value | 0) + pi.value + tr.start + tr.end) | 0;
}

export function verifyHash(
    buf: In<Uint8Array>,
    keys: InOut<Int32Array>,
    vals: InOut<Int32Array>,
    states: InOut<Uint8Array>,
): i32 {
    requires(keys.length === vals.length && keys.length === states.length && keys.length > 0);
    const h1: u32 = fnv1a32(buf, 0, buf.length);
    const h2: u32 = murmur3Mix32(h1);
    const idx1: i32 = flatMapI32Insert(keys, vals, states, 42, 100);
    const idx2: i32 = flatMapI32Find(keys, states, 42);
    return (((h2 | 0) + idx1 + idx2) | 0);
}

export function verifyJson(buf: In<Uint8Array>): i32 {
    const p: i32 = jsonSkipWs(buf, 0, buf.length);
    const t1: JsonToken = jsonScanString(buf, 0, buf.length);
    const t2: JsonToken = jsonScanNumber(buf, 0, buf.length);
    const t3: JsonToken = jsonScanKeyword(buf, 0, buf.length);
    const t4: JsonToken = jsonNextToken(buf, 0, buf.length);
    return (p + t1.kind + t2.kind + t3.kind + t4.kind + JsonTokenKind.Number) | 0;
}
"#;
    std::fs::write(&entry, src).unwrap();
    let checked = check_and_certify_path(&entry, true).unwrap_or_else(|d| {
        panic!(
            "@ibex/std full instantiation certification ratchet failed:\n{}",
            format_diagnostics_human(&d)
        )
    });
    assert!(checked.report.certified_ok, "expected certified_ok=true");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v012_std_dead_pruning_and_build_std_script() {
    let dir = tmp_std_dir("prune_build");
    let entry = dir.join("only_bsearch.ibx.ts");
    std::fs::write(
        &entry,
        r#"
import { binarySearchI32 } from "@ibex/std/algo";
import { type In, type i32 } from "@ibex/prelude";

export function findVal(xs: In<Int32Array>, t: i32): i32 {
    return binarySearchI32(xs, t);
}

function benchMain(): i32 {
    return 0;
}
"#,
    )
    .unwrap();

    let checked = check_and_certify_path(&entry, true).expect("check only_bsearch");
    // Runner mode retains benchMain, prunes unused siblings from @ibex/std/algo!
    assert!(checked.module.functions.iter().any(|f| f.name == "benchMain"));
    for dead in [
        "insertionSortI32",
        "foldF64",
        "filterIntoI32",
        "lowerBoundI32",
        "upperBoundI32",
    ] {
        assert!(
            !checked.module.functions.iter().any(|f| f.name.ends_with(dead)),
            "unused std sibling `{dead}` must be pruned before codegen"
        );
    }

    // Library/Wasm ExportsOnly pruning ALSO removes benchMain and emits zero unused C symbols!
    let mut lib_mod = checked.module.clone();
    prune_dead_items(&mut lib_mod, PruneRoots::ExportsOnly);
    let c_lib = emit_c(
        &lib_mod,
        &CEmitOptions {
            emit_main: false,
            ..Default::default()
        },
    );
    assert!(!c_lib.contains("benchMain"));
    assert!(!c_lib.contains("insertionSortI32"));
    assert!(c_lib.contains("binarySearchI32"));

    // Verify `scripts/build-std.mjs` produces working generic-preserving `.mjs` + `.d.ts` into temp dir!
    let build_out = dir.join("node_modules").join("@ibex").join("std");
    let pre_dir = dir.join("node_modules").join("@ibex").join("prelude");
    std::fs::create_dir_all(&pre_dir).unwrap();
    std::fs::write(dir.join("package.json"), r#"{"type":"module"}"#).unwrap();
    std::fs::write(
        pre_dir.join("package.json"),
        r#"{"name":"@ibex/prelude","type":"module","exports":"./index.mjs"}"#,
    )
    .unwrap();
    std::fs::write(pre_dir.join("index.mjs"), crate::IBEX_TS_PRELUDE_JS).unwrap();

    let script = repo_root().join("scripts").join("build-std.mjs");
    let build = Command::new("node")
        .arg(&script)
        .arg("--out")
        .arg(&build_out)
        .output()
        .expect("run build-std.mjs");
    assert!(
        build.status.success(),
        "build-std.mjs failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    assert!(build_out.join("result.mjs").is_file());
    assert!(build_out.join("result.d.ts").is_file());

    let smoke_js = r#"
import { some, none, unwrapOr, mapOption } from "@ibex/std/result";
import { binarySearchI32 } from "@ibex/std/algo";
import { popcnt32 } from "@ibex/std/bitset";
import { parseI32Dec } from "@ibex/std/text";
import { fnv1a32 } from "@ibex/std/hash";
import { jsonNextToken, JsonTokenKind } from "@ibex/std/json";

const m = mapOption(some(20), (x) => x + 1);
if (unwrapOr(m, 0) !== 21 || unwrapOr(none(), 9) !== 9) throw new Error("result mismatch");
if (binarySearchI32(new Int32Array([1, 3, 5, 7]), 5) !== 2) throw new Error("bsearch mismatch");
if (popcnt32(0xffffffff) !== 32) throw new Error("popcnt mismatch");
const p = parseI32Dec(new TextEncoder().encode("-2147483648"), 0, 11);
if (!p.ok || p.value !== -2147483648) throw new Error("parseI32Dec mismatch");
if (fnv1a32(new TextEncoder().encode("abc"), 0, 3) !== 0x1a47e90b) throw new Error("fnv1a32 mismatch");
const tk = jsonNextToken(new TextEncoder().encode("  true"), 0, 6);
if (tk.kind !== JsonTokenKind.True) throw new Error("json mismatch");
console.log("BUILD_STD_OK");
"#;
    std::fs::write(dir.join("smoke.mjs"), smoke_js).unwrap();
    let run = Command::new("node")
        .current_dir(&dir)
        .arg("smoke.mjs")
        .output()
        .expect("run smoke.mjs");
    assert!(
        run.status.success(),
        "built @ibex/std smoke failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "BUILD_STD_OK");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v012_std_w1_seeded_mutations() {
    // Seeded mutation 1: weaken `bitsetTestWord`'s `requires` -> must fail bounds-eliminated!
    let mut_bitset = crate::std_embed::STD_BITSET.replace(
        "requires(0 <= wordIdx && wordIdx < words.length && 0 <= bitInWord && bitInWord < 32);",
        "requires(0 <= wordIdx && 0 <= bitInWord && bitInWord < 32);",
    );
    assert!(
        check_and_certify("mut_bitset.ibx.ts", &mut_bitset, true).is_err(),
        "weakening bitsetTestWord requires must fail certification"
    );

    // Seeded mutation 2: remove `flatMapI32Find`'s length-equality `requires` -> must fail!
    let mut_hash = crate::std_embed::STD_HASH.replace(
        "requires(keys.length === states.length && keys.length > 0);",
        "requires(keys.length > 0);",
    );
    assert!(
        check_and_certify("mut_hash.ibx.ts", &mut_hash, true).is_err(),
        "removing flatMapI32Find length equality requires must fail certification"
    );

    // Seeded mutation 3: drop `jsonScanString`'s `end - p < 2` guard -> must fail!
    let mut_json = crate::std_embed::STD_JSON.replace(
        "if (end - p < 2) {\n                return { kind: JsonTokenKind.Error, start: pos, end: end, next: pos };\n            }",
        "",
    );
    assert!(
        check_and_certify("mut_json.ibx.ts", &mut_json, true).is_err(),
        "dropping jsonScanString escape bounds guard must fail certification"
    );
}

#[test]
fn v012_std_seven_arm_differential_parity() {
    let dir = tmp_std_dir("7arm");
    let entry = dir.join("std_showcase.ibx.ts");
    let src = r#"
import { i32, u32, f64, parseF64, requires, type In, type InOut, type Out, type ParseF64Result } from "@ibex/prelude";
import { some, none, ok, err, unwrapOr, unwrapResultOr, mapOption, type Option, type Result } from "@ibex/std/result";
import { binarySearchI32 as bsearch, lowerBoundI32, upperBoundI32, insertionSortI32, foldI32Wrap, filterIntoI32 } from "@ibex/std/algo";
import { bitsetSetBit, bitsetClearBit, bitsetTestBit, bitsetPopcountWrap } from "@ibex/std/bitset";
import { isValidUtf8, utf8NextCodePoint, parseI32Dec, parseU32Dec, trimAsciiRange, type Utf8DecodeResult, type ParseI32Result, type ParseU32Result, type ByteRange } from "@ibex/std/text";
import { fnv1a32, flatMapI32Insert, flatMapI32Find } from "@ibex/std/hash";
import { JsonTokenKind, jsonNextToken, type JsonToken } from "@ibex/std/json";

export function runStdKernel(
    arr: InOut<Int32Array>,
    outEvens: Out<Int32Array>,
    bits: InOut<Uint32Array>,
    utf8Bytes: In<Uint8Array>,
    numBytes: In<Uint8Array>,
    jsonBytes: In<Uint8Array>,
    mapKeys: InOut<Int32Array>,
    mapVals: InOut<Int32Array>,
    mapStates: InOut<Uint8Array>,
): i32 {
    requires(
        arr.length <= outEvens.length &&
        mapKeys.length === mapVals.length &&
        mapKeys.length === mapStates.length &&
        mapKeys.length > 0
    );

    // 1. result
    const o: Option<i32> = mapOption<i32, i32>(some<i32>(19), (v: i32): i32 => (v + 3) | 0);
    const r1: i32 = (unwrapOr<i32>(o, -1) + unwrapOr<i32>(none<i32>(), 5)) | 0;
    const resOk: Result<i32, i32> = ok<i32, i32>(11);
    const resErr: Result<i32, i32> = err<i32, i32>(7);
    const r2: i32 = (unwrapResultOr<i32, i32>(resOk, 0) + unwrapResultOr<i32, i32>(resErr, 13)) | 0;

    // 2. algo (including aliased `bsearch`)
    insertionSortI32(arr);
    const idx: i32 = bsearch(arr, 12);
    const lb: i32 = lowerBoundI32(arr, 12);
    const ub: i32 = upperBoundI32(arr, 12);
    const sum: i32 = foldI32Wrap(arr, 0, (a: i32, b: i32): i32 => (a + b) | 0);
    const evens: i32 = filterIntoI32(arr, outEvens, (x: i32): boolean => (x & 1) === 0);

    // 3. bitset
    bitsetSetBit(bits, 0);
    bitsetSetBit(bits, 31);
    bitsetSetBit(bits, 37);
    bitsetClearBit(bits, 31);
    const bHit: i32 = (bitsetTestBit(bits, 37) ? 1 : 0) + (bitsetTestBit(bits, 31) ? 2 : 0) + (bitsetTestBit(bits, -5) ? 4 : 0);
    const pop: i32 = bitsetPopcountWrap(bits) | 0;

    // 4. text
    const okUtf8: i32 = isValidUtf8(utf8Bytes) ? 1 : 0;
    const cp0: Utf8DecodeResult = utf8NextCodePoint(utf8Bytes, 0, utf8Bytes.length);
    const cp1: Utf8DecodeResult = utf8NextCodePoint(utf8Bytes, cp0.next, utf8Bytes.length);
    const tr: ByteRange = trimAsciiRange(numBytes, 0, numBytes.length);
    const pi: ParseI32Result = parseI32Dec(numBytes, tr.start, tr.end);
    const pu: ParseU32Result = parseU32Dec(numBytes, tr.start + 1, tr.end);

    // 5. hash
    const h: u32 = fnv1a32(jsonBytes, 0, jsonBytes.length);
    flatMapI32Insert(mapKeys, mapVals, mapStates, 101, 500);
    flatMapI32Insert(mapKeys, mapVals, mapStates, 202, 700);
    flatMapI32Insert(mapKeys, mapVals, mapStates, 101, 555);
    const s101: i32 = flatMapI32Find(mapKeys, mapStates, 101);
    const s999: i32 = flatMapI32Find(mapKeys, mapStates, 999);
    const v101: i32 = (s101 >= 0 && s101 < mapVals.length) ? mapVals[s101] : -1;

    // 6. json + parseF64
    let jpos: i32 = 0;
    let jsum: i32 = 0;
    let jtoks: i32 = 0;
    while (jpos < jsonBytes.length) {
        const tk: JsonToken = jsonNextToken(jsonBytes, jpos, jsonBytes.length);
        if (tk.kind === JsonTokenKind.Eof || tk.kind === JsonTokenKind.Error || tk.next <= jpos) {
            break;
        }
        jtoks = (jtoks + tk.kind) | 0;
        if (tk.kind === JsonTokenKind.Number) {
            const pf: ParseF64Result = parseF64(jsonBytes, tk.start, tk.end);
            if (pf.ok) {
                jsum = (jsum + i32(pf.value * 100.0)) | 0;
            }
        }
        jpos = tk.next;
    }

    return (r1 + r2 + idx + lb + ub + sum + evens + bHit + pop + okUtf8 + (cp0.cp | 0) + (cp1.cp | 0) + pi.value + (pu.value | 0) + (h | 0) + v101 + s999 + jtoks + jsum) | 0;
}

function benchMain(): i32 {
    const arr = new Int32Array(7);
    arr[0] = 40; arr[1] = 12; arr[2] = -5; arr[3] = 12; arr[4] = 9; arr[5] = 0; arr[6] = 24;
    const outEvens = new Int32Array(7);
    const bits = new Uint32Array(2);
    // UTF-8: "A" (0x41) + "€" (0xE2 0x82 0xAC) + "😀" (0xF0 0x9F 0x98 0x80)
    const utf8Bytes = new Uint8Array(8);
    utf8Bytes[0] = 0x41;
    utf8Bytes[1] = 0xe2; utf8Bytes[2] = 0x82; utf8Bytes[3] = 0xac;
    utf8Bytes[4] = 0xf0; utf8Bytes[5] = 0x9f; utf8Bytes[6] = 0x98; utf8Bytes[7] = 0x80;
    // "  -4294967  "
    const numBytes = new Uint8Array(12);
    numBytes[0] = 32; numBytes[1] = 9;
    numBytes[2] = 45; numBytes[3] = 52; numBytes[4] = 50; numBytes[5] = 57; numBytes[6] = 52; numBytes[7] = 57; numBytes[8] = 54; numBytes[9] = 55;
    numBytes[10] = 10; numBytes[11] = 32;
    // JSON: `{"a":1.5,"b":-2.25,"c":true,"d":null}`
    const jsonBytes = new Uint8Array(37);
    jsonBytes[0] = 123; jsonBytes[1] = 34; jsonBytes[2] = 97; jsonBytes[3] = 34; jsonBytes[4] = 58;
    jsonBytes[5] = 49; jsonBytes[6] = 46; jsonBytes[7] = 53; jsonBytes[8] = 44;
    jsonBytes[9] = 34; jsonBytes[10] = 98; jsonBytes[11] = 34; jsonBytes[12] = 58;
    jsonBytes[13] = 45; jsonBytes[14] = 50; jsonBytes[15] = 46; jsonBytes[16] = 50; jsonBytes[17] = 53; jsonBytes[18] = 44;
    jsonBytes[19] = 34; jsonBytes[20] = 99; jsonBytes[21] = 34; jsonBytes[22] = 58;
    jsonBytes[23] = 116; jsonBytes[24] = 114; jsonBytes[25] = 117; jsonBytes[26] = 101; jsonBytes[27] = 44;
    jsonBytes[28] = 34; jsonBytes[29] = 100; jsonBytes[30] = 34; jsonBytes[31] = 58;
    jsonBytes[32] = 110; jsonBytes[33] = 117; jsonBytes[34] = 108; jsonBytes[35] = 108; jsonBytes[36] = 125;
    const mapKeys = new Int32Array(8);
    const mapVals = new Int32Array(8);
    const mapStates = new Uint8Array(8);
    return runStdKernel(arr, outEvens, bits, utf8Bytes, numBytes, jsonBytes, mapKeys, mapVals, mapStates);
}
"#;
    std::fs::write(&entry, src).unwrap();

    let checked = check_and_certify_path(&entry, false).unwrap_or_else(|d| {
        panic!("std 7-arm check failed:\n{}", format_diagnostics_human(&d))
    });

    // Arm 1: C11 -O3
    let ship_opts = CEmitOptions {
        emit_main: true,
        ..Default::default()
    };
    let c_src = emit_c(&checked.module, &ship_opts);
    let bin_ship = dir.join("std_ship");
    compile_c_to_binary(&c_src, &bin_ship, &ship_opts).expect("compile ship");
    let s_ship = String::from_utf8_lossy(&Command::new(&bin_ship).output().unwrap().stdout)
        .trim()
        .to_owned();
    assert!(s_ship.starts_with("OK "), "unexpected C11 output: {s_ship}");

    // Arm 2: C11 ASan + UBSan
    let ubsan_opts = CEmitOptions {
        emit_main: true,
        ubsan: true,
        ..Default::default()
    };
    let bin_san = dir.join("std_san");
    compile_c_to_binary(&c_src, &bin_san, &ubsan_opts).expect("compile ubsan");
    let out_san = Command::new(&bin_san).output().unwrap();
    assert!(out_san.status.success(), "UBSan failed: {}", String::from_utf8_lossy(&out_san.stderr));
    assert_eq!(s_ship, String::from_utf8_lossy(&out_san.stdout).trim());

    // Arm 3: Compiled JS on Node
    let js_path = dir.join("std.mjs");
    std::fs::write(
        &js_path,
        emit_js(&checked.module, &JsEmitOptions { esm_exports: false, emit_runner: true, ..Default::default() }),
    )
    .unwrap();
    let s_js = String::from_utf8_lossy(&Command::new("node").arg(&js_path).output().unwrap().stdout)
        .trim()
        .to_owned();
    assert_eq!(s_ship, s_js, "Arm 3 JS diverged");

    // Arm 4: `.ibc` on `ibex-vm`
    let ibc = compile_to_ibc(&checked.module, false).expect("compile ibc");
    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    vm.run_module(ibc).expect("run ibc");
    let entry_fn = vm.get_global("benchMain");
    let val = vm.call_value(entry_fn, ibex_value::Value::UNDEFINED, &[]).expect("call benchMain");
    assert_eq!(s_ship, format!("OK {}", vm.format_value(val)), "Arm 4 ibex-vm diverged");

    // Arm 5: Force-checked JS
    let js_chk = dir.join("std_chk.mjs");
    std::fs::write(
        &js_chk,
        emit_js(
            &checked.module,
            &JsEmitOptions { esm_exports: false, emit_runner: true, force_checked_bounds: true, ..Default::default() },
        ),
    )
    .unwrap();
    let s_chk = String::from_utf8_lossy(&Command::new("node").arg(&js_chk).output().unwrap().stdout)
        .trim()
        .to_owned();
    assert_eq!(s_ship, s_chk, "Arm 5 force-checked JS diverged");

    // Arm 6: Stock Node executing raw `.ibx.ts` directly with built `@ibex/std` + `@ibex/prelude`!
    let arm6_dir = dir.join("arm6");
    let pre_dir = arm6_dir.join("node_modules").join("@ibex").join("prelude");
    let std_dir = arm6_dir.join("node_modules").join("@ibex").join("std");
    std::fs::create_dir_all(&pre_dir).unwrap();
    std::fs::write(arm6_dir.join("package.json"), r#"{"type":"module"}"#).unwrap();
    std::fs::write(
        pre_dir.join("package.json"),
        r#"{"name":"@ibex/prelude","type":"module","exports":"./index.mjs"}"#,
    )
    .unwrap();
    std::fs::write(pre_dir.join("index.mjs"), crate::IBEX_TS_PRELUDE_JS).unwrap();
    let build_status = Command::new("node")
        .arg(repo_root().join("scripts").join("build-std.mjs"))
        .arg("--out")
        .arg(&std_dir)
        .status()
        .expect("build-std");
    assert!(build_status.success());
    std::fs::write(arm6_dir.join("std_showcase.ibx.ts"), src).unwrap();
    let driver_body = r#"
const arr = new Int32Array([40, 12, -5, 12, 9, 0, 24]);
const outEvens = new Int32Array(7);
const bits = new Uint32Array(2);
const utf8Bytes = new Uint8Array([0x41, 0xe2, 0x82, 0xac, 0xf0, 0x9f, 0x98, 0x80]);
const numBytes = new TextEncoder().encode(" \t-4294967\n ");
const jsonBytes = new TextEncoder().encode('{"a":1.5,"b":-2.25,"c":true,"d":null}');
const mapKeys = new Int32Array(8);
const mapVals = new Int32Array(8);
const mapStates = new Uint8Array(8);
console.log("OK " + runStdKernel(arr, outEvens, bits, utf8Bytes, numBytes, jsonBytes, mapKeys, mapVals, mapStates));
"#;
    std::fs::write(
        arm6_dir.join("run6.mjs"),
        format!("import {{ runStdKernel }} from './std_showcase.ibx.ts';\n{driver_body}"),
    )
    .unwrap();
    let out6 = Command::new("node")
        .current_dir(&arm6_dir)
        .arg("run6.mjs")
        .output()
        .expect("run arm6");
    assert!(
        out6.status.success(),
        "Arm 6 stock Node failed:\n{}",
        String::from_utf8_lossy(&out6.stderr)
    );
    assert_eq!(s_ship, String::from_utf8_lossy(&out6.stdout).trim(), "Arm 6 diverged");

    // Arm 7: Freestanding zero-import `.wasm` in Node!
    if WasmToolchain::probe().is_some() {
        let wasm_path = dir.join("std_showcase.wasm");
        compile_wasm_module(&checked.module, &wasm_path, &WasmEmitOptions::default())
            .expect("compile std wasm");
        std::fs::write(
            dir.join("run7.mjs"),
            format!(
                "import fs from 'node:fs';\nimport {{ instantiate }} from './std_showcase.wasm.mjs';\nconst mod = new WebAssembly.Module(fs.readFileSync(new URL('./std_showcase.wasm', import.meta.url)));\nif (WebAssembly.Module.imports(mod).length !== 0) throw new Error('expected 0 imports');\nconst inst = await instantiate(mod);\nconst runStdKernel = inst.runStdKernel;\n{driver_body}"
            ),
        )
        .unwrap();
        let out7 = Command::new("node")
            .current_dir(&dir)
            .arg("run7.mjs")
            .output()
            .expect("run arm7");
        assert!(
            out7.status.success(),
            "Arm 7 wasm failed:\n{}",
            String::from_utf8_lossy(&out7.stderr)
        );
        assert_eq!(s_ship, String::from_utf8_lossy(&out7.stdout).trim(), "Arm 7 diverged");
    }

    let _ = std::fs::remove_dir_all(&dir);
}
