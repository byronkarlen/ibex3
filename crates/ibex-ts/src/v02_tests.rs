//! Comprehensive v0.2 parity & soundness tests:
//!   1. Multi-file `.ibx.ts` relative linking + cycle/package rejection + diagnostic remapping
//!   2. UTF-8 `StrSlice` + `IBSL` v1 `SlabFieldKind::Str` + UTF-16 safety trap across C11/UBSan/Node/.ibc
//!   3. Binary LE codecs (`read*LE` / `write*LE`) + `Int8`/`Int16`/`Uint16` TypedArrays + `const` switch + `*Table`
//!   4. Compile-time monomorphized non-capturing callbacks + capture rejection (`IBX1019`)
//!
//! @ref LLP 0020.001#23-invariant-defined-expressiveness-fence — v0.2 verification suite

use std::process::Command;

use ibex_seam::{
    DEFAULT_DECODE_BUDGET_BYTES, SlabFieldKind, StringOffsetMode, TypedSlabBuilder,
    TypedSlabSchema, alloc_uint8_array_from_bytes,
};
use ibex_value::Value;
use ibex_vm::{Vm, VmConfig};

use crate::{
    CEmitOptions, JsEmitOptions, check_and_certify, check_and_certify_path, compile_c_to_binary,
    compile_to_ibc, emit_c, emit_js,
};

fn run_4arm_parity(name: &str, src: &str, expected: &str) {
    let checked = check_and_certify(name, src, false)
        .unwrap_or_else(|d| panic!("{name} check failed:\n{}", crate::format_diagnostics_human(&d)));

    let c_src = emit_c(&checked.module, &CEmitOptions::default());
    let tmp = std::env::temp_dir();
    let pid = std::process::id();
    let bin_o3 = tmp.join(format!("ibx_v02_{name}_o3_{pid}"));
    let bin_san = tmp.join(format!("ibx_v02_{name}_san_{pid}"));
    let js_path = tmp.join(format!("ibx_v02_{name}_{pid}.mjs"));

    compile_c_to_binary(&c_src, &bin_o3, &CEmitOptions::default()).expect("compile -O3");
    compile_c_to_binary(
        &c_src,
        &bin_san,
        &CEmitOptions {
            ubsan: true,
            ..Default::default()
        },
    )
    .expect("compile ASan+UBSan");

    let js_src = emit_js(
        &checked.module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: true,
            ..Default::default()
        },
    );
    std::fs::write(&js_path, &js_src).expect("write js");

    let o3_out = Command::new(&bin_o3).output().expect("run -O3");
    assert!(
        o3_out.status.success(),
        "{name} -O3 failed: {}",
        String::from_utf8_lossy(&o3_out.stderr)
    );
    let san_out = Command::new(&bin_san).output().expect("run ASan+UBSan");
    assert!(
        san_out.status.success(),
        "{name} ASan+UBSan failed: {}",
        String::from_utf8_lossy(&san_out.stderr)
    );
    let node_out = Command::new("node").arg(&js_path).output().expect("run node");
    assert!(
        node_out.status.success(),
        "{name} node failed: {}",
        String::from_utf8_lossy(&node_out.stderr)
    );

    let o3_s = String::from_utf8_lossy(&o3_out.stdout).trim().to_owned();
    let san_s = String::from_utf8_lossy(&san_out.stdout).trim().to_owned();
    let node_s = String::from_utf8_lossy(&node_out.stdout).trim().to_owned();
    assert_eq!(o3_s, expected, "{name} -O3 mismatch");
    assert_eq!(san_s, expected, "{name} ASan+UBSan mismatch");
    assert_eq!(node_s, expected, "{name} Node mismatch");

    // 4th arm: `ibex-vm` `.ibc`!
    let ibc = compile_to_ibc(&checked.module, false).expect("compile_to_ibc");
    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    vm.run_module(ibc).expect("run ibc module");
    let entry = vm.get_global("benchMain");
    let val = vm
        .call_value(entry, Value::UNDEFINED, &[])
        .expect("call benchMain in ibex-vm");
    let expected_num: f64 = expected
        .strip_prefix("OK ")
        .unwrap_or(expected)
        .parse()
        .expect("numeric expected");
    assert_eq!(
        val.as_f64(),
        Some(expected_num),
        "{name} ibex-vm .ibc mismatch"
    );

    let _ = std::fs::remove_file(&bin_o3);
    let _ = std::fs::remove_file(&bin_san);
    let _ = std::fs::remove_file(&js_path);
}

#[test]
fn v02_multi_file_relative_imports_and_diagnostics() {
    let dir = std::env::temp_dir().join(format!("ibx_multifile_{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);

    let util_path = dir.join("util.ibx.ts");
    let entry_path = dir.join("entry.ibx.ts");
    std::fs::write(
        &util_path,
        r#"
export const SCALE: i32 = 3;
export type Pair = Value<{ readonly a: i32; readonly b: i32 }>;
export function mixPair(x: i32, y: i32): i32 {
    const p: Pair = { a: x, b: y };
    return (p.a * SCALE + p.b) | 0;
}
"#,
    )
    .unwrap();
    std::fs::write(
        &entry_path,
        r#"
import { mixPair, SCALE } from "./util.ibx.ts";
export function compute(n: i32): i32 {
    return (mixPair(n, 7) + SCALE) | 0;
}
"#,
    )
    .unwrap();

    let checked = check_and_certify_path(&entry_path, false).expect("multi-file check");
    // Only entry's `compute` is exported (`mixPair` was demoted to private helper!).
    let exported: Vec<&str> = checked
        .module
        .functions
        .iter()
        .filter(|f| f.exported)
        .map(|f| f.name.as_str())
        .collect();
    assert_eq!(exported, vec!["compute"]);

    // Verify cycle detection (IBX1016).
    let cyc_a = dir.join("cyc_a.ibx.ts");
    let cyc_b = dir.join("cyc_b.ibx.ts");
    std::fs::write(&cyc_a, "import { b } from \"./cyc_b.ibx.ts\";\nexport function a(): i32 { return b(); }\n").unwrap();
    std::fs::write(&cyc_b, "import { a } from \"./cyc_a.ibx.ts\";\nexport function b(): i32 { return a(); }\n").unwrap();
    let cyc_err = check_and_certify_path(&cyc_a, false).unwrap_err();
    assert!(cyc_err.iter().any(|d| d.code == "IBX1016"), "expected IBX1016, got {cyc_err:?}");

    // Verify non-relative package import rejection (IBX1015).
    let bad_pkg = dir.join("bad_pkg.ibx.ts");
    std::fs::write(&bad_pkg, "import { foo } from \"lodash\";\nexport function f(): i32 { return 0; }\n").unwrap();
    let pkg_err = check_and_certify_path(&bad_pkg, false).unwrap_err();
    assert!(pkg_err.iter().any(|d| d.code == "IBX1015"), "expected IBX1015, got {pkg_err:?}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v02_binary_codecs_small_typed_arrays_const_switch_and_tables_4arm() {
    let src = r#"
const OP_ADD: i32 = 1;
const OP_MUL: i32 = 2;
const OP_F64: i32 = 3;
const WEIGHTS: Float64Array = f64Table([1.5, 2.5, 3.0, 4.0]);
const TAG: StrSlice = bytes("IBX2");

export function runCodec(buf: Uint8Array, i16s: Int16Array, u16s: Uint16Array, i8s: Int8Array): f64 {
    writeU32LE(buf, 0, u32(0x32584249));
    writeU16LE(buf, 4, 515);
    writeI16LE(buf, 6, -1234);
    writeI32LE(buf, 8, -98765);
    writeF32LE(buf, 12, 3.25);
    writeF64LE(buf, 16, 42.125);

    let acc: f64 = 0.0;
    if (strEq(strSlice(buf, 0, 4), TAG)) {
        acc += f64(readU16LE(buf, 4)) + f64(readI16LE(buf, 6)) + f64(readI32LE(buf, 8));
        acc += readF32LE(buf, 12) + readF64LE(buf, 16);
    }

    for (let i: i32 = 0; i < 4; i++) {
        i8s[i] = ((i * 50) - 80) | 0;
        i16s[i] = ((i * 1000) - 1500) | 0;
        u16s[i] = i * 10000;
    }
    let op: i32 = OP_ADD;
    for (let i: i32 = 0; i < 4; i++) {
        switch (op) {
            case OP_ADD:
                acc += f64(i8s[i]) + WEIGHTS[i];
                op = OP_MUL;
                break;
            case OP_MUL:
                acc += f64(i16s[i]) * WEIGHTS[i];
                op = OP_F64;
                break;
            case OP_F64:
                acc += f64(u16s[i]) * 0.01;
                op = OP_ADD;
                break;
            default:
                break;
        }
    }
    return Math.floor(acc);
}

function benchMain(): f64 {
    const buf = new Uint8Array(64);
    const i16s = new Int16Array(4);
    const u16s = new Uint16Array(4);
    const i8s = new Int8Array(4);
    return runCodec(buf, i16s, u16s, i8s);
}
"#;
    // Compute exact expected:
    // Header: 515 + (-1234) + (-98765) + 3.25 + 42.125 = -99438.625
    // i=0 (OP_ADD): i8=-80, W=1.5 -> -78.5
    // i=1 (OP_MUL): i16=-500, W=2.5 -> -1250.0
    // i=2 (OP_F64): u16=20000 * 0.01 -> +200.0
    // i=3 (OP_ADD): i8=70, W=4.0 -> +74.0
    // Sum = -99438.625 - 78.5 - 1250 + 200 + 74 = -100493.125 -> floor = -100494
    run_4arm_parity("codec_tables_switch", src, "OK -100494");
}

#[test]
fn v02_monomorphized_callbacks_and_capture_rejection_4arm() {
    let src = r#"
function sortIndices(
    idx: Uint32Array,
    scores: Float64Array,
    n: i32,
    cmp: (scores: Float64Array, a: u32, b: u32) => i32,
): void {
    for (let i: i32 = 1; i < n; i++) {
        const key: u32 = idx[i];
        let j: i32 = (i - 1) | 0;
        while (j >= 0 && cmp(scores, idx[j], key) > 0) {
            idx[(j + 1) | 0] = idx[j];
            j = (j - 1) | 0;
        }
        idx[(j + 1) | 0] = key;
    }
}

function cmpDesc(scores: Float64Array, a: u32, b: u32): i32 {
    const sa: f64 = scores[a];
    const sb: f64 = scores[b];
    return sa > sb ? -1 : (sa < sb ? 1 : 0);
}

export function sortAndChecksum(idx: Uint32Array, scores: Float64Array): f64 {
    const n: i32 = i32(idx.length);
    // Test 1: named top-level function callback
    sortIndices(idx, scores, n, cmpDesc);
    const firstDesc: f64 = f64(idx[0]) * 100.0 + f64(idx[1]);
    // Test 2: inline non-capturing arrow callback (ascending)
    sortIndices(idx, scores, n, (s: Float64Array, a: u32, b: u32): i32 =>
        s[a] < s[b] ? -1 : (s[a] > s[b] ? 1 : 0)
    );
    const firstAsc: f64 = f64(idx[0]) * 10.0 + f64(idx[1]);
    return firstDesc + firstAsc;
}

function benchMain(): f64 {
    const idx = new Uint32Array(5);
    const scores = new Float64Array(5);
    scores[0] = 3.0; scores[1] = 9.0; scores[2] = 1.0; scores[3] = 7.0; scores[4] = 4.0;
    for (let i: i32 = 0; i < 5; i++) idx[i] = u32(i);
    return sortAndChecksum(idx, scores);
}
"#;
    // Desc order: [1(9), 3(7), 4(4), 0(3), 2(1)] -> firstDesc = 1*100 + 3 = 103
    // Asc order:  [2(1), 0(3), 4(4), 3(7), 1(9)] -> firstAsc = 2*10 + 0 = 20
    // Total = 123
    run_4arm_parity("monomorph_sort", src, "OK 123");

    // v0.11 (`LLP 0020.009 M1.3`): read-only downward capture succeeds, while mutating capture is rejected with IBX1019!
    let ro_capture = r#"
function apply(x: i32, f: (v: i32) => i32): i32 { return f(x); }
export function test(bias: i32): i32 {
    return apply(10, (v: i32): i32 => (v + bias) | 0);
}
"#;
    assert!(
        check_and_certify("ro_capture.ibx.ts", ro_capture, false).is_ok(),
        "v0.11 read-only capture should compile cleanly"
    );
    let bad_capture = r#"
function apply(x: i32, f: (v: i32) => i32): i32 { return f(x); }
export function test(bias: i32): i32 {
    let acc: i32 = bias;
    return apply(10, (v: i32): i32 => { acc = (acc + v) | 0; return acc; });
}
"#;
    let err = check_and_certify("bad_capture.ibx.ts", bad_capture, false).unwrap_err();
    assert!(
        err.iter().any(|d| d.code == "IBX1019"),
        "expected IBX1019 mutating-capture error, got {err:?}"
    );
}

#[test]
fn v02_ibsl_v1_string_slab_utf8_and_utf16_rejection_parity() {
    // Build a real IBSL v1 TypedSlab with `SlabFieldKind::Str` + `F64` + `U32` via `ibex-seam`!
    let schema = TypedSlabSchema::new(
        0xD0C5_0002,
        vec![
            ("title".into(), SlabFieldKind::Str, false),
            ("score".into(), SlabFieldKind::F64, false),
            ("cat".into(), SlabFieldKind::U32, false),
        ],
    )
    .unwrap();
    let mut b = TypedSlabBuilder::new(
        &schema,
        1,
        4,
        StringOffsetMode::Utf8Bytes,
        DEFAULT_DECODE_BUDGET_BYTES,
    );
    let titles = [
        "Fast Rust Compiler",
        "Ibex TypeScript Engine",
        "TypeScript Native Kernel",
        "Browser JavaScript Runtime",
    ];
    let scores = [5.0, 12.5, 9.25, 4.0];
    for i in 0..4 {
        b.begin_row(i as u64, 1, 0).unwrap();
        b.set_str(0, titles[i]).unwrap();
        b.set_f64(1, scores[i]).unwrap();
        b.set_u32(2, i as u32).unwrap();
        b.finish_row().unwrap();
    }
    let slab = b.finish().unwrap();

    // Also build a UTF-16 offset non-ASCII slab that MUST trap on `openSlab` (LLP 0020.001 §2.3)!
    let mut b16 = TypedSlabBuilder::new(
        &schema,
        2,
        1,
        StringOffsetMode::Utf16CodeUnits,
        DEFAULT_DECODE_BUDGET_BYTES,
    );
    b16.begin_row(0, 1, 0).unwrap();
    b16.set_str(0, "café 🚀").unwrap();
    b16.set_f64(1, 1.0).unwrap();
    b16.set_u32(2, 0).unwrap();
    b16.finish_row().unwrap();
    let utf16_slab = b16.finish().unwrap();

    let src = r#"
type DocRow = Value<{ readonly title: StrSlice; readonly score: f64; readonly cat: u32 }>;

export function searchDocs(raw: Uint8Array, query: StrSlice): f64 {
    const slab: SlabView<DocRow> = openSlab<DocRow>(raw);
    const prefix: StrSlice = bytes("Ibex");
    let total: f64 = 0.0;
    for (let i = 0; i < slab.length; i++) {
        if (strContainsAsciiFold(slab.at(i).title, query)) {
            total += slab.at(i).score;
            if (strStartsWith(slab.at(i).title, prefix)) {
                total += 100.0;
            }
            const h: u32 = strHash32(slab.at(i).title);
            total += f64(h & u32(15));
        }
    }
    return total;
}
"#;
    let checked = check_and_certify("str_slab.ibx.ts", src, false).expect("check str_slab");

    // 1. Run via `ibex-vm` `.ibc`!
    let ibc = compile_to_ibc(&checked.module, false).expect("compile_to_ibc");
    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    vm.run_module(ibc).expect("run str_slab ibc");
    let (raw_js, _) = alloc_uint8_array_from_bytes(&mut vm, slab.as_bytes()).unwrap();
    let (q_js, _) = alloc_uint8_array_from_bytes(&mut vm, b"typescript").unwrap();
    let f_search = vm.get_global("searchDocs");
    let ibc_ans = vm
        .call_value(f_search, Value::UNDEFINED, &[raw_js, q_js])
        .expect("call searchDocs in ibex-vm")
        .as_f64()
        .unwrap();

    // Verify UTF-16 non-ASCII slab TRAPS in `.ibc`!
    let (raw16_js, _) = alloc_uint8_array_from_bytes(&mut vm, utf16_slab.as_bytes()).unwrap();
    assert!(
        vm.call_value(f_search, Value::UNDEFINED, &[raw16_js, q_js])
            .is_err(),
        "UTF-16 non-ASCII slab MUST trap in JS/.ibc!"
    );

    // 2. Run C11 `-O3` + ASan/UBSan binary embedding the exact slab bytes!
    let mut c_src = emit_c(
        &checked.module,
        &CEmitOptions {
            emit_main: false,
            ..Default::default()
        },
    );
    let bytes_lit: String = slab
        .as_bytes()
        .iter()
        .map(|b| b.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let bytes16_lit: String = utf16_slab
        .as_bytes()
        .iter()
        .map(|b| b.to_string())
        .collect::<Vec<_>>()
        .join(",");
    c_src.push_str(&format!(
        r#"
#include <stdio.h>
int main(int argc, char **argv) {{
    static uint8_t SLAB_BYTES[] = {{ {bytes_lit} }};
    static uint8_t SLAB16_BYTES[] = {{ {bytes16_lit} }};
    static const uint8_t QUERY[] = "typescript";
    double out = 0.0;
    const char *msg = NULL;
    if (argc > 1) {{
        uint32_t st = ibx_searchDocs(SLAB16_BYTES, (uint32_t)sizeof(SLAB16_BYTES), QUERY, 10u, &out, &msg);
        if (st != IBX_OK) {{ fprintf(stderr, "trap (%u): %s\n", st, msg ? msg : "trap"); return 1; }}
        printf("%.17g\n", out);
        return 0;
    }}
    uint32_t st = ibx_searchDocs(SLAB_BYTES, (uint32_t)sizeof(SLAB_BYTES), QUERY, 10u, &out, &msg);
    if (st != IBX_OK) {{ fprintf(stderr, "trap (%u): %s\n", st, msg ? msg : "trap"); return 1; }}
    printf("%.17g\n", out);
    return 0;
}}
"#
    ));
    let tmp = std::env::temp_dir();
    let pid = std::process::id();
    let bin = tmp.join(format!("ibx_str_slab_san_{pid}"));
    compile_c_to_binary(
        &c_src,
        &bin,
        &CEmitOptions {
            emit_main: false,
            ubsan: true,
            ..Default::default()
        },
    )
    .expect("compile str_slab ASan+UBSan");

    let out_ok = Command::new(&bin).output().expect("run str_slab");
    assert!(out_ok.status.success());
    let c_ans: f64 = String::from_utf8_lossy(&out_ok.stdout)
        .trim()
        .parse()
        .unwrap();
    assert_eq!(c_ans.to_bits(), ibc_ans.to_bits(), "C11 != .ibc on IBSL string slab!");
    assert!(c_ans > 120.0, "expected both matching rows + Ibex prefix bonus, got {c_ans}");

    // Verify UTF-16 non-ASCII slab TRAPS in C11 too!
    let out_bad = Command::new(&bin).arg("bad").output().expect("run bad utf16 slab");
    assert!(
        !out_bad.status.success(),
        "UTF-16 non-ASCII slab MUST trap in C11!"
    );
    let _ = std::fs::remove_file(&bin);
}

#[test]
fn v02_bundle_compiles_and_runs_real_rust_ffi_and_web_esm() {
    let src = r#"
export function scoreItems(weights: Float64Array, out: Float64Array, tag: StrSlice): f64 {
    const bonus: f64 = strContainsAsciiFold(tag, bytes("rust")) ? 10.0 : 1.0;
    let sum: f64 = 0.0;
    for (let i = 0; i < weights.length; i++) {
        const v: f64 = weights[i] * bonus + f64(i);
        out[i] = v;
        sum += v;
    }
    return sum;
}
"#;
    let checked = check_and_certify("score_items.ibx.ts", src, false).expect("check score_items");
    let dir = std::env::temp_dir().join(format!("ibx_bundle_test_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);

    let manifest = crate::emit_bundle(&checked, "score_items", &dir, &CEmitOptions::default())
        .expect("emit_bundle");
    assert!(manifest.c_path.is_file());
    assert!(manifest.h_path.is_file());
    assert!(manifest.static_lib_path.is_file());
    assert!(manifest.rs_path.is_file());
    assert!(manifest.seam_rs_path.is_file());
    assert!(manifest.mjs_path.is_file());
    assert!(manifest.seam_mjs_path.is_file());
    assert!(manifest.dts_path.is_file());
    assert!(manifest.ibc_path.is_file());
    assert!(manifest.cert_json_path.is_file());

    // 1. Actually compile & execute a real Rust binary linking `libscore_items.a` via generated `score_items.rs`!
    // Notice: ZERO `unsafe` in the Rust caller — and Rust's borrow checker enforces `&[f64]` vs `&mut [f64]`!
    let rs_main = dir.join("main.rs");
    let rs_bin = dir.join("rs_caller");
    std::fs::write(
        &rs_main,
        r#"
mod score_items;
fn main() {
    let weights = [1.5f64, 2.0, 3.5, 4.0];
    let mut out = [0.0f64; 4];
    let sum = score_items::score_items(&weights, &mut out, "Fast RUST").expect("score_items");
    println!("{}:{}:{}", sum, out[0], out[3]);
}
"#,
    )
    .unwrap();
    let rustc = Command::new("rustc")
        .arg("--edition=2024")
        .arg("-O")
        .arg("-L")
        .arg(format!("native={}", dir.display()))
        .arg(&rs_main)
        .arg("-o")
        .arg(&rs_bin)
        .output()
        .expect("invoke rustc");
    assert!(
        rustc.status.success(),
        "rustc failed on generated score_items.rs:\n{}",
        String::from_utf8_lossy(&rustc.stderr)
    );
    let rs_run = Command::new(&rs_bin).output().expect("run rs_caller");
    assert!(rs_run.status.success());
    let rs_out = String::from_utf8_lossy(&rs_run.stdout).trim().to_owned();

    // 2. Run the generated web ESM (`score_items.mjs` AND `score_items.seam.mjs`) in Node!
    let node_driver = dir.join("verify.mjs");
    std::fs::write(
        &node_driver,
        r#"
import { scoreItems } from "./score_items.mjs";
import { scoreItems as scoreItemsSeam } from "./score_items.seam.mjs";
const w = new Float64Array([1.5, 2.0, 3.5, 4.0]);
const o1 = new Float64Array(4);
const o2 = new Float64Array(4);
const tag = new TextEncoder().encode("Fast RUST");
const s1 = scoreItems(w, o1, tag);
const s2 = scoreItemsSeam(w, o2, tag);
if (s1 !== s2 || o1[0] !== o2[0] || o1[3] !== o2[3]) throw new Error("seam.mjs mismatch");
console.log(`${s1}:${o1[0]}:${o1[3]}`);
"#,
    )
    .unwrap();
    let node_run = Command::new("node")
        .arg(&node_driver)
        .output()
        .expect("run node verify");
    assert!(
        node_run.status.success(),
        "node verify failed:\n{}",
        String::from_utf8_lossy(&node_run.stderr)
    );
    let js_out = String::from_utf8_lossy(&node_run.stdout).trim().to_owned();
    assert_eq!(rs_out, js_out, "Generated Rust FFI != Web ESM!");
    // Expected: weights*10 + i = [15, 21, 37, 43], sum = 116
    assert_eq!(rs_out, "116:15:43");

    // 3. Verify generated `score_items_seam.rs` conforms to LLP 0020.004 SEAM ABI v2!
    let seam_rs_text = std::fs::read_to_string(&manifest.seam_rs_path).unwrap();
    assert!(seam_rs_text.contains("pub fn dispatch("));
    assert!(seam_rs_text.contains("pub const LEAF_STEM: &str = \"score_items\";"));
    assert!(seam_rs_text.contains("ibx_budget_refill"));
    assert!(seam_rs_text.contains("MODULE_CONTENT_HASH"));
    assert!(seam_rs_text.contains("SEAM_ABI_VERSION: u32 = 2u32"));
    assert!(seam_rs_text.contains("SOURCE_SHA256"));
    assert!(!seam_rs_text.contains("vm.call_value"));

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v02_autofix_rewrites_ts_idioms_into_certified_t0_kernel() {
    let mut src = r#"
export function migrateMe(xs: number[], tag: string, n: i32): i32 {
    const half: i32 = n / 2;
    const bonus: i32 = strContainsAsciiFold(tag, "ok") ? 1 : 0;
    const len: i32 = (xs.length as i32)!;
    return (half + bonus + len) | 0;
}
"#
    .to_owned();
    let mut applied_total = 0usize;
    for _ in 0..4 {
        match check_and_certify("migrate.ibx.ts", &src, false) {
            Ok(_) => break,
            Err(diags) => {
                // Verify `--diagnostics-json` includes structured `edits`!
                let json = crate::format_diagnostics_json(&diags);
                assert!(json.contains("\"edits\":"), "expected structured edits in JSON:\n{json}");
                let (next, applied) = crate::apply_diagnostic_fixes(&src, &diags);
                assert!(applied > 0, "expected machine-applicable edits for:\n{src}");
                src = next;
                applied_total += applied;
            }
        }
    }
    assert!(applied_total >= 5, "expected >= 5 fixes applied, got {applied_total}");
    let checked = check_and_certify("migrate.ibx.ts", &src, true)
        .unwrap_or_else(|d| panic!("fixed source failed certify:\n{src}\n{d:?}"));
    assert_eq!(checked.report.functions[0].tier, "T0");
}

#[test]
fn v02_stencil_and_downward_loops_certify_t0_with_vectorize_and_4arm_parity() {
    let src = r#"
// @ibx:require(no-alloc, bounds-eliminated, disjoint-buffers)
export function blurAndReverse(inp: Float64Array, out: Float64Array): f64 {
    const n: i32 = i32(inp.length);
    const lim: i32 = (n - 2) | 0;
    // 3-tap stencil: `inp[i] + inp[i + 1] + inp[i + 2]` certified bounds-eliminated T0!
    for (let i: i32 = 0; i < lim; i++) {
        out[i] = inp[i] * 0.25 + inp[i + 1] * 0.5 + inp[i + 2] * 0.25;
    }
    // Downward counted loop: `for (let i = lim - 1; i >= 0; i--)` certified bounds-eliminated T0!
    let acc: f64 = 0.0;
    for (let i: i32 = (lim - 1) | 0; i >= 0; i--) {
        acc = acc * 0.5 + out[i];
    }
    return Math.floor(acc * 1000.0);
}

function benchMain(): f64 {
    const a = new Float64Array(16);
    const b = new Float64Array(16);
    for (let i: i32 = 0; i < 16; i++) a[i] = f64(i * 3 + 1);
    const r1: f64 = blurAndReverse(a, b);
    // Also verify 0-trip downward loop on tiny 2-element buffer does NOT trap!
    const tinyA = new Float64Array(2);
    const tinyB = new Float64Array(2);
    const r0: f64 = blurAndReverse(tinyA, tinyB);
    return r1 + r0;
}
"#;
    let checked = check_and_certify("stencil_rev.ibx.ts", src, false).expect("check stencil_rev");
    assert_eq!(checked.report.functions[0].tier, "T0");
    assert!(checked.report.functions[0].bounds_eliminated);
    let c_src = emit_c(&checked.module, &CEmitOptions::default());
    assert!(
        c_src.contains("#pragma clang loop vectorize(enable)"),
        "expected vectorize pragma in certified T0 C11 output!"
    );
    // Exact check: out[i] = (3i+1)*0.25 + (3i+4)*0.5 + (3i+7)*0.25 = 3i + 4 for i=0..13
    // Downward Horner sum: acc = sum_{k=0..13} (3k+4) * 2^{-k}
    let mut expected_acc = 0.0f64;
    for i in (0..14).rev() {
        expected_acc = expected_acc * 0.5 + (3 * i + 4) as f64;
    }
    let exp = format!("OK {}", (expected_acc * 1000.0).floor() as i64);
    run_4arm_parity("stencil_rev", src, &exp);
}
