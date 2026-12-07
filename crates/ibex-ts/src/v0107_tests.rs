//! W1 regression & parity tests for v0.10.7 soundness, exact `f64` shortest-round-trip `print`
//! across all 2,098 powers of two, refuted-witness CTI extraction, `const`-global/equality/`f64`
//! falsifier seeding, strict `tsc` `clamp` typing, full multi-file remapping, and CLI JSON hygiene.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::{
    CEmitOptions, ContractMode, FalsifyOptions, IBEX_TS_PRELUDE_DTS, JsEmitOptions,
    ModuleTheoremLock, ObligationStatus, RepairClass, analyze_spec_strength, check_and_certify,
    check_and_certify_path_with_report, check_and_certify_with_report, check_theorem_lock, emit_c,
    emit_js, falsify_module,
};

static TMP_SEQ_0107: AtomicU64 = AtomicU64::new(0);

fn temp_dir(tag: &str) -> PathBuf {
    let id = TMP_SEQ_0107.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("ibex_ts_v0107_{}_{}_{}", tag, std::process::id(), id));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create v0107 temp dir");
    dir
}

fn find_tsc_bin() -> Option<PathBuf> {
    for cand in ["/opt/homebrew/bin/tsc", "/usr/local/bin/tsc"] {
        let p = PathBuf::from(cand);
        if p.exists() {
            return Some(p);
        }
    }
    Command::new("which")
        .arg("tsc")
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| PathBuf::from(String::from_utf8_lossy(&o.stdout).trim()))
}

fn run_c_asan(dir: &Path, name: &str, c_src: &str) -> String {
    let c_path = dir.join(format!("{name}.c"));
    let bin_path = dir.join(name);
    std::fs::write(&c_path, c_src).expect("write c");
    let cc = Command::new("clang")
        .args([
            "-std=c11",
            "-O1",
            "-ffp-contract=off",
            "-fno-fast-math",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wdouble-promotion",
            "-fsanitize=address,undefined",
            "-fno-sanitize-recover=all",
        ])
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path)
        .arg("-lm")
        .output()
        .expect("run clang");
    assert!(
        cc.status.success(),
        "clang ASan/UBSan failed for {name}:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let run = Command::new(&bin_path)
        .env("ASAN_OPTIONS", "detect_leaks=0:halt_on_error=1")
        .output()
        .expect("run c bin");
    assert!(
        run.status.success(),
        "C11 ASan binary `{name}` failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    String::from_utf8_lossy(&run.stdout).into_owned()
}

/// W1 closure for every Seat 2 VA-havoc soundness escape and Seat 5 switch-label validator fix.
#[test]
fn v0107_w1_soundness_and_switch_validation() {
    // 1. Farkas `eval_lin_form` must NOT forge a linear fact through `Mul` with VA havoc!
    let farkas_mul_havoc = r#"
type Pt = Value<{ readonly x: i32 }>;
function wipe(a: ValueArray<Pt>): i32 { a.clear(); return 0; }
function badFarkasMul(a: ValueArray<Pt>, k: i32): i32 {
  certify("no-trap");
  requires(k >= 0 && k <= 10);
  if (a.length > 0) {
    const z: i32 = (((a.length + k) | 0) * (((wipe(a) & 0) + 1) | 0)) | 0;
    return a.get(0).x + z;
  }
  return 0;
}
"#;
    let err_fm = check_and_certify("farkas_mul.ibx.ts", farkas_mul_havoc, false)
        .expect_err("Farkas Mul with VA havoc MUST NOT certify no-trap");
    assert!(err_fm.iter().any(|d| d.code == "IBX2013"), "{err_fm:?}");

    // 2. `StructLit` field order havoc: `s = { a: va.length, b: wipe(va) }` MUST invalidate `va.length`
    //    AND refuse stale `LinVal` aliasing `s.a == va.length`!
    let struct_lit_havoc = r#"
type Pt = Value<{ readonly x: i32 }>;
type Pair = Value<{ readonly a: i32; readonly b: i32 }>;
function wipe(va: ValueArray<Pt>): i32 { va.clear(); return 0; }
function badStructLit(va: ValueArray<Pt>): i32 {
  certify("no-trap");
  if (va.length > 0) {
    const p: Pair = { a: va.length, b: wipe(va) };
    return (va.get(0).x + p.a) | 0;
  }
  return 0;
}
"#;
    let err_sl = check_and_certify("struct_lit_havoc.ibx.ts", struct_lit_havoc, false)
        .expect_err("StructLit field havoc MUST NOT leave va.length > 0 live");
    assert!(err_sl.iter().any(|d| d.code == "IBX2013"), "{err_sl:?}");

    // Also test stale `StructLit` field read after second field mutates `va`:
    let struct_field_stale = r#"
type Pt = Value<{ readonly x: i32 }>;
type Pair = Value<{ readonly a: i32; readonly b: i32 }>;
function wipe(va: ValueArray<Pt>): i32 { va.clear(); return 0; }
function badStructFieldOrder(va: ValueArray<Pt>): i32 {
  certify("no-trap");
  if (va.length > 0) {
    const p: Pair = { a: wipe(va), b: va.length };
    return idiv(10, p.b + (p.a & 0));
  }
  return 0;
}
"#;
    let err_sfo = check_and_certify("struct_field_order.ibx.ts", struct_field_stale, false)
        .expect_err("StructLit first-field havoc MUST invalidate va.length in second field");
    assert!(err_sfo.iter().any(|d| d.code == "IBX2013"), "{err_sfo:?}");

    // 3. `UnionLit` field havoc + `Ternary` arm union havoc!
    let union_lit_havoc = r#"
type Pt = Value<{ readonly x: i32 }>;
type Res =
  | Value<{ readonly kind: "ok"; readonly a: i32; readonly b: i32 }>
  | Value<{ readonly kind: "err"; readonly code: i32 }>;
function wipe(va: ValueArray<Pt>): i32 { va.clear(); return 0; }
function badUnionLit(va: ValueArray<Pt>, flag: boolean): i32 {
  certify("no-trap");
  if (va.length > 0) {
    const r: Res = flag
      ? { kind: "ok", a: wipe(va), b: va.length }
      : { kind: "err", code: 1 };
    switch (r.kind) {
      case "ok": return idiv(10, r.b);
      case "err": return r.code;
    }
  }
  return 0;
}
"#;
    let err_ul = check_and_certify("union_lit_havoc.ibx.ts", union_lit_havoc, false)
        .expect_err("UnionLit inside Ternary with VA havoc MUST NOT prove r.b > 0");
    assert!(err_ul.iter().any(|d| d.code == "IBX2013"), "{err_ul:?}");

    // 4. `Shr` / `UShr` left-to-right havoc & `eval_expr_tnum_dbm` havoc!
    let shift_havoc = r#"
type Pt = Value<{ readonly x: i32 }>;
function wipe(a: ValueArray<Pt>): i32 { a.clear(); return 0; }
function badShiftHavoc(a: ValueArray<Pt>): i32 {
  certify("no-trap");
  if (a.length > 0) {
    const q: i32 = (wipe(a) & 0) === 0 ? ((wipe(a) & 0) >> 1) : 1;
    const z: i32 = ((wipe(a) & 0) + 1) >> (a.length & 0);
    return (a.get(0).x + q + z) | 0;
  }
  return 0;
}
"#;
    let err_sh = check_and_certify("shift_havoc.ibx.ts", shift_havoc, false)
        .expect_err("Shr/UShr with VA havoc MUST NOT leave a.length > 0 live");
    assert!(err_sh.iter().any(|d| d.code == "IBX2013"), "{err_sh:?}");

    let shift_right_havoc = r#"
type Pt = Value<{ readonly x: i32 }>;
function wipe(a: ValueArray<Pt>): i32 { a.clear(); return 0; }
function badShiftRight(a: ValueArray<Pt>): i32 {
  certify("no-trap");
  if (a.length > 0) {
    const y: i32 = (((wipe(a) & 0) + 1) | 0) > 0 ? (a.length >> 0) : 1;
    return idiv(10, y);
  }
  return 0;
}
"#;
    let err_shr = check_and_certify("shift_right.ibx.ts", shift_right_havoc, false)
        .expect_err("Ternary cond havoc into Shr arm MUST NOT prove y > 0");
    assert!(err_shr.iter().any(|d| d.code == "IBX2013"), "{err_shr:?}");

    // 5. `clamp(...)` left-to-right havoc & `apply_clamp_assign` stale `lo_lin`!
    let clamp_havoc = r#"
type Pt = Value<{ readonly x: i32 }>;
function wipe(a: ValueArray<Pt>): i32 { a.clear(); return 0; }
function badClampHavoc(a: ValueArray<Pt>, x: i32): i32 {
  certify("no-trap");
  if (a.length > 0 && a.length <= 10) {
    const y: i32 = clamp(wipe(a), a.length, 10);
    return idiv(10, (y + (x & 0)) | 0);
  }
  return 0;
}
"#;
    let err_cl = check_and_certify("clamp_havoc.ibx.ts", clamp_havoc, false)
        .expect_err("clamp(wipe(a), a.length, 10) MUST NOT prove y >= 1");
    assert!(err_cl.iter().any(|d| d.code == "IBX2013"), "{err_cl:?}");

    let clamp_assign_stale = r#"
type Pt = Value<{ readonly x: i32 }>;
function wipe(a: ValueArray<Pt>): i32 { a.clear(); return 0; }
function badClampStale(a: ValueArray<Pt>, x: i32): i32 {
  certify("no-trap");
  if (a.length > 0 && a.length <= 10) {
    const y: i32 = clamp(x, a.length, ((wipe(a) & 0) + 10) | 0);
    return (a.get(0).x + y) | 0;
  }
  return 0;
}
"#;
    let err_cs = check_and_certify("clamp_stale.ibx.ts", clamp_assign_stale, false)
        .expect_err("clamp(..., wipe(a)) MUST havoc state and NOT keep a.length > 0");
    assert!(err_cs.iter().any(|d| d.code == "IBX2013"), "{err_cs:?}");

    // 6. Seat 5: Switch-label validation (negative case on u32, duplicate int case, duplicate union tag)!
    let neg_u32_case = r#"
export function badU32Switch(u: u32): i32 {
  switch (u) {
    case -1: return 1;
    default: return 0;
  }
}
"#;
    let err_u32c = check_and_certify("neg_u32_case.ibx.ts", neg_u32_case, false)
        .expect_err("negative case label on u32 switch MUST fail");
    assert!(err_u32c.iter().any(|d| d.code == "IBX1005"), "{err_u32c:?}");

    let dup_int_case = r#"
export function badDupInt(x: i32): i32 {
  switch (x) {
    case 1: return 10;
    case 1: return 20;
    default: return 0;
  }
}
"#;
    let err_di = check_and_certify("dup_int_case.ibx.ts", dup_int_case, false)
        .expect_err("duplicate integer switch case MUST fail");
    assert!(err_di.iter().any(|d| d.code == "IBX1005"), "{err_di:?}");

    let dup_union_case = r#"
type U = Value<{ readonly kind: "a"; readonly x: i32 }> | Value<{ readonly kind: "b"; readonly y: i32 }>;
export function badDupUnion(u: U): i32 {
  switch (u.kind) {
    case "a": return u.x;
    case "a": return 2;
    case "b": return u.y;
  }
}
"#;
    let err_du = check_and_certify("dup_union_case.ibx.ts", dup_union_case, false)
        .expect_err("duplicate union switch tag MUST fail");
    assert!(err_du.iter().any(|d| d.code == "IBX1005"), "{err_du:?}");
}

/// W1 closure for Seat 3: exact ECMA-262 shortest-round-trip `f64` `print` parity between C11
/// (`IBX_PRINT_F64_H`) and Node/V8 across ALL 2,098 IEEE-754 powers of two (`2^-1074 .. 2^1023`),
/// their ±1 ULP neighbors, negative powers, and boundary specials — ZERO divergences allowed!
#[test]
fn v0107_w1_f64_print_all_2098_powers_of_two_parity() {
    let dir = temp_dir("f64_pow2");
    let src = r#"
export function printAll(xs: Float64Array): void {
  const n: i32 = xs.length;
  for (let i: i32 = 0; i < n; i++) {
    print(xs[i]);
  }
}
"#;
    let cm = check_and_certify("print_all.ibx.ts", src, false).expect("certify printAll");

    // Check `--runner` JS guards against browser `window.print`.
    let main_cm = check_and_certify("m.ibx.ts", "function main(): i32 { return 7; }\n", false).unwrap();
    let main_runner_js = emit_js(
        &main_cm.module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: true,
            contracts: ContractMode::Erase,
            force_checked_bounds: false,
        },
    );
    assert!(
        main_runner_js.contains("typeof globalThis.window === \"undefined\""),
        "runner JS must guard against browser window.print:\n{main_runner_js}"
    );

    // Build test vector: ALL 2,098 IEEE-754 powers of two (subnormal 2^-1074 .. 2^1023),
    // key ±1 ULP neighbors, negative values, and decimal edge cases.
    let mut vals: Vec<f64> = Vec::with_capacity(4300);
    // Subnormal powers of two: bit 0 .. bit 51 (2^-1074 .. 2^-1023)
    for bit in 0u64..52u64 {
        let v = f64::from_bits(1u64 << bit);
        vals.push(v);
        vals.push(-v);
    }
    // Normal powers of two: biased exponent 1 .. 2046 (2^-1022 .. 2^1023)
    for exp in 1u64..=2046u64 {
        let bits = exp << 52;
        let v = f64::from_bits(bits);
        vals.push(v);
        if exp % 17 == 0 {
            vals.push(-v);
            vals.push(f64::from_bits(bits - 1));
            vals.push(f64::from_bits(bits + 1));
        }
    }
    // Classic shortest-round-trip boundary & special values
    vals.extend_from_slice(&[
        0.0,
        -0.0,
        f64::NAN,
        f64::INFINITY,
        f64::NEG_INFINITY,
        0.1,
        0.2,
        0.3,
        0.1 + 0.2,
        1e-6,
        1e-7,
        f64::from_bits(1e-6_f64.to_bits() - 1),
        1e20,
        1e21,
        f64::from_bits(1e21_f64.to_bits() - 1),
        1.0000001,
        1e-308,
        f64::MIN_POSITIVE,
        f64::MAX,
        -f64::MAX,
    ]);

    // Emit C11 and compile with ASan/UBSan `-Wall -Wextra -Werror`.
    let c_src = emit_c(
        &cm.module,
        &CEmitOptions {
            emit_main: false,
            contracts: ContractMode::Erase,
            ..Default::default()
        },
    );
    let mut c_bits = String::new();
    for (i, v) in vals.iter().enumerate() {
        if i > 0 {
            c_bits.push(',');
        }
        if i % 8 == 0 {
            c_bits.push('\n');
        }
        c_bits.push_str(&format!("0x{:016x}ULL", v.to_bits()));
    }
    let drv = format!(
        r#"#include <stdint.h>
#include <stdlib.h>
#include <string.h>
{c_src}
int main(void) {{
  static const uint64_t bits[{n}] = {{{c_bits}}};
  double *arr = (double *)malloc(sizeof(double) * {n}u);
  if (!arr) return 2;
  for (uint32_t i = 0; i < {n}u; i++) {{
    memcpy(&arr[i], &bits[i], sizeof(double));
  }}
  const char *trap = NULL;
  uint32_t st = ibx_printAll(arr, {n}u, &trap);
  free(arr);
  return st == IBX_OK ? 0 : 1;
}}
"#,
        n = vals.len()
    );
    let c_out = run_c_asan(&dir, "f64_pow2_c11", &drv);

    // Emit plain JS and run with Node over the exact same bit patterns via BigUint64Array -> Float64Array!
    let js_src = emit_js(
        &cm.module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: false,
            contracts: ContractMode::Erase,
            force_checked_bounds: false,
        },
    );
    let mut js_bits = String::new();
    for (i, v) in vals.iter().enumerate() {
        if i > 0 {
            js_bits.push(',');
        }
        js_bits.push_str(&format!("0x{:016x}n", v.to_bits()));
    }
    let js_path = dir.join("f64_pow2_node.mjs");
    std::fs::write(
        &js_path,
        format!(
            "{js_src}\nconst u64 = BigUint64Array.from([{js_bits}]);\nconst f64 = new Float64Array(u64.buffer);\nprintAll(f64);\n"
        ),
    )
    .unwrap();
    let node_run = Command::new("node").arg(&js_path).output().expect("run node");
    assert!(
        node_run.status.success(),
        "node printAll failed: {}",
        String::from_utf8_lossy(&node_run.stderr)
    );
    let js_out = String::from_utf8_lossy(&node_run.stdout).into_owned();

    let c_lines: Vec<&str> = c_out.lines().collect();
    let js_lines: Vec<&str> = js_out.lines().collect();
    assert_eq!(c_lines.len(), vals.len(), "C11 output line count mismatch");
    assert_eq!(js_lines.len(), vals.len(), "Node output line count mismatch");
    let mut diffs = Vec::new();
    for (idx, ((cl, jl), v)) in c_lines.iter().zip(js_lines.iter()).zip(vals.iter()).enumerate() {
        if cl != jl {
            diffs.push(format!("idx={idx} bits=0x{:016x}: C11={cl:?} vs Node={jl:?}", v.to_bits()));
            if diffs.len() >= 10 {
                break;
            }
        }
    }
    assert!(
        diffs.is_empty(),
        "C11 vs Node f64 print divergence across 2,098 powers of two:\n{}",
        diffs.join("\n")
    );
}

/// W1 closure for Seat 1, Seat 4, and Seat 5 DX items:
/// - Refuted `ensures` `--explain` extracts a concrete `reachable_counterexample` vertex
/// - Failing `--certify-json` exposes `"obligations"` with `"status":"refuted"`
/// - `falsify_module` resolves `const` globals, `===` body literals, and `f64` seeds
/// - Strict `tsc` rejects `const bad: i32 = clamp(0, u32, u32)`
/// - Full multi-file remapping of `FnCertEntry.file`, `f.loops`, `obligations`, `loop_witnesses`,
///   `falsify` diagnostics, and `--spec-lock` diagnostics
/// - CLI conflict rejection (`--ibx-prelude`+JSON, `--fix`+`--fix-dry-run`, `--no-main`+native `-o`,
///   `-o -`+non-JS/human-report) and zero stderr on JSON-mode post-check failures
#[test]
fn v0107_w1_refuted_witness_falsifier_tsc_multifile_and_cli() {
    let dir = temp_dir("dx_cli");

    // 1. Refuted `ensures` MUST emit IBX3005, ObligationStatus::Refuted, AND concrete vertex!
    let refuted_src = r#"
export function alwaysWrong(x: i32): i32 {
  requires(x >= 0 && x <= 10);
  ensures((r) => r < 0);
  return (x + 1) | 0;
}
"#;
    let (diags, maybe_rep) = check_and_certify_with_report("refuted.ibx.ts", refuted_src, false)
        .expect_err("refuted ensures must fail");
    assert!(diags.iter().any(|d| d.code == "IBX3005"), "{diags:?}");
    let rep = maybe_rep.expect("CertReport preserved on IBX3005");
    assert!(
        rep.obligations.iter().any(|o| o.kind == "ensures" && o.status == ObligationStatus::Refuted),
        "expected Refuted obligation: {:?}",
        rep.obligations
    );
    let pkt = rep
        .repair_packets
        .iter()
        .find(|p| p.kind == "ensures")
        .expect("refuted ensures must produce a RepairPacket");
    assert_eq!(
        pkt.classification,
        RepairClass::ReachableCounterexample,
        "refuted ensures must NOT report no_counterexample_found: {pkt:?}"
    );
    assert!(
        !pkt.vertex.is_empty() && pkt.vertex.iter().any(|(k, _)| k == "result"),
        "refuted ensures must include concrete vertex: {pkt:?}"
    );

    // 2. Falsifier: `const` global bound, `if (x === 777)` body literal, and `f64` seed!
    let falsify_src = r#"
const LIM: i32 = 1000;
export function bugConstLim(x: i32): i32 {
  requires(x >= 0 && x < LIM);
  ensures((r) => r >= 0);
  if (x === 999) return -1;
  return x;
}
export function bugMagicEq(x: i32): i32 {
  requires(x >= 0 && x <= 2000);
  ensures((r) => r >= 0);
  if (x === 777) return -1;
  return x;
}
export function bugF64Bound(x: f64): f64 {
  requires(x >= 0.0 && x <= 12.5);
  ensures((r) => r >= 0.0);
  if (x === 12.5) return -1.0;
  return x;
}
"#;
    let cm_f = check_and_certify("falsify_seeds.ibx.ts", falsify_src, false).unwrap();
    let frep = falsify_module(&cm_f, &FalsifyOptions::default()).unwrap();
    assert!(!frep.ok, "falsifier must find all 3 bugs");
    for name in ["bugConstLim", "bugMagicEq", "bugF64Bound"] {
        assert!(
            frep.findings.iter().any(|f| f.fn_name == name && f.kind == crate::FindingKind::ConfirmedBug),
            "falsifier missed `{name}`: {:?}",
            frep.findings
        );
    }

    // 3. Strict `tsc`: `clamp(0, u32, u32)` MUST NOT assign to `i32`!
    if let Some(tsc) = find_tsc_bin() {
        let dts_p = dir.join("ibex-ts.d.ts");
        std::fs::write(&dts_p, IBEX_TS_PRELUDE_DTS).unwrap();
        let bad_clamp_ret = dir.join("bad_clamp_ret.ts");
        std::fs::write(
            &bad_clamp_ret,
            "export function bad(lo: u32, hi: u32): i32 { const r: i32 = clamp(0, lo, hi); return r; }\n",
        )
        .unwrap();
        let out_bad = Command::new(&tsc)
            .args(["--noEmit", "--strict", "--target", "ES2022", "--lib", "ES2022"])
            .arg(&dts_p)
            .arg(&bad_clamp_ret)
            .output()
            .unwrap();
        assert!(!out_bad.status.success(), "tsc MUST reject `const r: i32 = clamp(0, u32, u32)`!");

        let ok_clamp_ret = dir.join("ok_clamp_ret.ts");
        std::fs::write(
            &ok_clamp_ret,
            "export function ok1(lo: u32, hi: u32): u32 { const r: u32 = clamp(0, lo, hi); return r; }\n\
             export function ok2(lo: i32, hi: i32): i32 { const r: i32 = clamp(0, lo, hi); return r; }\n",
        )
        .unwrap();
        let out_ok = Command::new(&tsc)
            .args(["--noEmit", "--strict", "--target", "ES2022", "--lib", "ES2022"])
            .arg(&dts_p)
            .arg(&ok_clamp_ret)
            .output()
            .unwrap();
        assert!(
            out_ok.status.success(),
            "tsc must accept valid clamp assignments:\n{}",
            String::from_utf8_lossy(&out_ok.stdout)
        );
    }

    // 4. Full multi-file remapping (`FnCertEntry.file`, `f.loops`, `obligations`, `falsify`, `spec_guard`)!
    let helper_p = dir.join("helper.ibx.ts");
    let entry_p = dir.join("entry.ibx.ts");
    let helper_v2_p = dir.join("helper_v2.ibx.ts");
    let entry_v2_p = dir.join("entry_v2.ibx.ts");
    std::fs::write(
        &helper_p,
        "// line 1\n// line 2\nexport function sumBuf(a: Int32Array): i32 {\n  requires(a.length > 0);\n  let s: i32 = a[0];\n  for (let i: i32 = 1; i < a.length; i++) {\n    s = (s + a[i]) | 0;\n  }\n  return s;\n}\n",
    )
    .unwrap();
    std::fs::write(
        &entry_p,
        "import { sumBuf } from \"./helper.ibx.ts\";\nexport function run(a: Int32Array): i32 {\n  requires(a.length > 0);\n  return sumBuf(a);\n}\n",
    )
    .unwrap();
    let cm_mf = check_and_certify_path_with_report(&entry_p, false).expect("multi-file certify");
    let hf = cm_mf
        .report
        .functions
        .iter()
        .find(|f| f.name == "sumBuf")
        .expect("sumBuf entry");
    assert!(hf.file.ends_with("helper.ibx.ts"), "FnCertEntry.file must remap to helper.ibx.ts: {}", hf.file);
    assert_eq!(hf.line, 3, "sumBuf line must be 3 in helper.ibx.ts");
    assert_eq!(hf.loops.first().map(|l| l.line), Some(6), "loop line must remap to line 6 in helper.ibx.ts");
    let hob = cm_mf
        .report
        .obligations
        .iter()
        .find(|o| o.fn_name == "sumBuf")
        .expect("sumBuf obligation");
    assert!(hob.file.ends_with("helper.ibx.ts"), "ObligationRecord.file must remap: {}", hob.file);
    assert!(hob.line <= 10, "ObligationRecord.line must be local to helper.ibx.ts: {}", hob.line);

    // Spec-lock violation on imported helper must cite helper_v2.ibx.ts, NOT entry_v2.ibx.ts!
    std::fs::write(
        &helper_v2_p,
        "// line 1\n// line 2\nexport function sumBuf(a: Int32Array): i32 {\n  requires(a.length > 4);\n  let s: i32 = a[0];\n  for (let i: i32 = 1; i < a.length; i++) {\n    s = (s + a[i]) | 0;\n  }\n  return s;\n}\n",
    )
    .unwrap();
    std::fs::write(
        &entry_v2_p,
        "import { sumBuf } from \"./helper_v2.ibx.ts\";\nexport function run(a: Int32Array): i32 {\n  requires(a.length > 4);\n  return sumBuf(a);\n}\n",
    )
    .unwrap();
    let cm_mf2 = check_and_certify_path_with_report(&entry_v2_p, false).expect("multi-file v2");
    let lrep = check_theorem_lock(
        &ModuleTheoremLock::from_checked(&cm_mf),
        &ModuleTheoremLock::from_checked(&cm_mf2),
    );
    assert!(!lrep.ok);
    let helper_diag = lrep
        .diagnostics
        .iter()
        .find(|d| d.message.contains("sumBuf"))
        .expect("sumBuf lock violation");
    assert!(
        helper_diag.file.ends_with("helper_v2.ibx.ts"),
        "spec-lock diagnostic must cite helper_v2.ibx.ts, got {}",
        helper_diag.file
    );

    // 5. Live `ibex3c` CLI tests: failing `--certify-json` obligations, conflict checks, and zero stderr!
    if let Some(ibex3c) = std::env::current_exe()
        .ok()
        .and_then(|p| p.parent()?.parent().map(|d| d.join("ibex3c")))
        .filter(|p| p.exists())
    {
        let ref_p = dir.join("refuted_cli.ibx.ts");
        let ok_p = dir.join("ok_cli.ibx.ts");
        std::fs::write(&ref_p, refuted_src).unwrap();
        std::fs::write(&ok_p, "export function id(x: i32): i32 { return x; }\n").unwrap();

        // Failing `--certify-json --explain` on IBX3005 includes `"status":"refuted"`, concrete vertex, and ZERO stderr!
        let out_ref = Command::new(&ibex3c)
            .args(["--ibx", "--certify-json", "--explain"])
            .arg(&ref_p)
            .output()
            .unwrap();
        assert_eq!(out_ref.status.code(), Some(1));
        assert!(
            out_ref.stderr.is_empty(),
            "failing --certify-json --explain must emit 0 bytes to stderr: {}",
            String::from_utf8_lossy(&out_ref.stderr)
        );
        let s_ref = String::from_utf8_lossy(&out_ref.stdout);
        assert!(
            s_ref.contains("\"ok\":false")
                && s_ref.contains("IBX3005")
                && s_ref.contains("\"status\":\"refuted\"")
                && s_ref.contains("\"status\":\"reachable_counterexample\""),
            "unexpected failing --certify-json --explain output:\n{s_ref}"
        );

        // `--certify-json --ibx-prelude` -> exit 2, JSON error, ZERO stderr!
        let out_prel = Command::new(&ibex3c)
            .args(["--ibx", "--certify-json", "--ibx-prelude"])
            .output()
            .unwrap();
        assert_eq!(out_prel.status.code(), Some(2));
        assert!(out_prel.stderr.is_empty());
        assert!(String::from_utf8_lossy(&out_prel.stdout).contains("\"ok\":false"));

        // `--fix --fix-dry-run --diagnostics-json` -> exit 2, JSON error, ZERO stderr!
        let out_fix = Command::new(&ibex3c)
            .args(["--ibx", "--fix", "--fix-dry-run", "--diagnostics-json"])
            .arg(&ok_p)
            .output()
            .unwrap();
        assert_eq!(out_fix.status.code(), Some(2));
        assert!(out_fix.stderr.is_empty());
        assert!(String::from_utf8_lossy(&out_fix.stdout).contains("\"ok\":false"));

        // `--no-main -o /tmp/... --diagnostics-json` (native target) -> exit 2, JSON error, ZERO stderr!
        let out_nm = Command::new(&ibex3c)
            .args(["--ibx", "--no-main", "--diagnostics-json", "-o"])
            .arg(dir.join("out_bin"))
            .arg(&ok_p)
            .output()
            .unwrap();
        assert_eq!(out_nm.status.code(), Some(2));
        assert!(out_nm.stderr.is_empty());
        assert!(String::from_utf8_lossy(&out_nm.stdout).contains("\"ok\":false"));

        // `-o - --target js --certify` -> exit 2 (blocks interleaved stdout)!
        let out_mix = Command::new(&ibex3c)
            .args(["--ibx", "--target", "js", "-o", "-", "--certify"])
            .arg(&ok_p)
            .output()
            .unwrap();
        assert_eq!(out_mix.status.code(), Some(2));

        // Post-check write failure under `--diagnostics-json` -> exit 2, valid JSON, ZERO stderr!
        let out_bad_write = Command::new(&ibex3c)
            .args(["--ibx", "--diagnostics-json", "--emit-c"])
            .arg(dir.join("no_such_subdir").join("out.c"))
            .arg(&ok_p)
            .output()
            .unwrap();
        assert_eq!(out_bad_write.status.code(), Some(2));
        assert!(
            out_bad_write.stderr.is_empty(),
            "post-check error in JSON mode must NOT leak stderr: {}",
            String::from_utf8_lossy(&out_bad_write.stderr)
        );
        let s_bw = String::from_utf8_lossy(&out_bad_write.stdout);
        assert!(s_bw.contains("\"ok\":false") && s_bw.contains("\"error\":"), "{s_bw}");
    }
}

/// W1 closure for every v0.10.8 soundness, locale-parity, witness, unified-ID, and CLI finding.
#[test]
fn v0108_w1_exhaustive_soundness_locale_and_unified_ids() {
    let dir = temp_dir("v0108_w1");

    // 1. Seat 2 #1 (CRITICAL): `SwitchUnion` empty `default:` MUST join default state into DBM!
    let sw_union_empty_def = r#"
type U =
  | Value<{ readonly kind: "a"; readonly x: i32 }>
  | Value<{ readonly kind: "b"; readonly y: i32 }>;
function forgeOOB(u: U, buf: Int32Array): i32 {
  certify("no-trap");
  certify("bounds-eliminated");
  if (buf.length < 1) return 0;
  let idx: i32 = buf.length;
  switch (u.kind) {
    case "a": idx = 0; break;
    default:
  }
  return buf[idx];
}
export function oobEntry(buf: Int32Array, flag: i32): i32 {
  certify("no-trap");
  certify("bounds-eliminated");
  const u: U = flag === 0 ? { kind: "a", x: 1 } : { kind: "b", y: 2 };
  return forgeOOB(u, buf);
}
"#;
    let err_su = check_and_certify("sw_empty_def.ibx.ts", sw_union_empty_def, false)
        .expect_err("SwitchUnion empty default MUST NOT prove buf[buf.length] in bounds");
    assert!(
        err_su.iter().any(|d| matches!(d.code, "IBX2002" | "IBX2013")),
        "{err_su:?}"
    );

    // 2. Seat 2 #2 (CRITICAL): `Param`-vs-`MutGlobal` aliasing MUST trigger IBX2010 AND param VA havoc!
    let param_global_alias = r#"
type Pt = Value<{ readonly x: i32 }>;
let G: ValueArray<Pt> = new ValueArray<Pt>(4);
function badAliasOOB(p1: ValueArray<Pt>, p2: ValueArray<Pt>, buf: Int32Array): i32 {
  certify("no-trap");
  certify("bounds-eliminated");
  if (buf.length < 1) return 0;
  if (p2.length === 1) {
    p1.clear();
    return buf[(p2.length - 1) | 0];
  }
  return 0;
}
function middle(p: ValueArray<Pt>, buf: Int32Array): i32 { return badAliasOOB(p, G, buf); }
"#;
    let err_pg = check_and_certify("param_glob_alias.ibx.ts", param_global_alias, false)
        .expect_err("Param vs MutGlobal aliasing MUST fail IBX2010 and IBX2013");
    assert!(err_pg.iter().any(|d| d.code == "IBX2010"), "expected IBX2010: {err_pg:?}");
    assert!(err_pg.iter().any(|d| d.code == "IBX2013"), "expected IBX2013: {err_pg:?}");

    // 3. Seat 2 #3 & Seat 5 #1 (CRITICAL): `Stmt::Print` + condition writers + expr write-then-trap!
    let print_no_trap = r#"
export function trapInPrint(x: i32): i32 {
  certify("no-trap");
  print(idiv(100, x));
  return 0;
}
"#;
    let err_pnt = check_and_certify("print_nt.ibx.ts", print_no_trap, false)
        .expect_err("print(idiv(100, x)) MUST fail certify(no-trap)");
    assert!(err_pnt.iter().any(|d| d.code == "IBX2013"), "{err_pnt:?}");

    let print_atomic = r#"
export function atomicTrapInPrint(out: Out<Int32Array>, x: i32): i32 {
  certify("trap-atomic");
  requires(out.length >= 1);
  out[0] = 42;
  print(idiv(100, x));
  return 0;
}
"#;
    let err_pa = check_and_certify("print_atom.ibx.ts", print_atomic, false)
        .expect_err("out[0]=42; print(idiv(100,x)) MUST fail trap-atomic");
    assert!(err_pa.iter().any(|d| d.code == "IBX2011"), "{err_pa:?}");

    let cond_writer_atomic = r#"
function writeOut(out: Out<Int32Array>): i32 {
  requires(out.length >= 1);
  out[0] = 99;
  return 0;
}
export function atomicBypassCond(out: Out<Int32Array>, x: i32): i32 {
  certify("trap-atomic");
  requires(out.length >= 1);
  if (writeOut(out) === 0) { return idiv(100, x); }
  return 0;
}
export function atomicBypassExpr(out: Out<Int32Array>, x: i32): i32 {
  certify("trap-atomic");
  requires(out.length >= 1);
  return (writeOut(out) + idiv(100, x)) | 0;
}
"#;
    let err_cwa = check_and_certify("cond_writer.ibx.ts", cond_writer_atomic, false)
        .expect_err("writeOut in if-cond or single expr before trap MUST fail trap-atomic");
    assert!(
        err_cwa.iter().filter(|d| d.code == "IBX2011").count() >= 2,
        "expected IBX2011 on both functions: {err_cwa:?}"
    );

    // 4. Seat 5 #2 (HIGH): Unproved internal `call-requires` fails `no-trap` AND NEVER causes C11 UBSan in Boundary!
    let unproved_call_req = r#"
function t3(d: i32): i32 {
  requires(d > 0);
  return idiv(10, d);
}
export function t4(d: i32): i32 {
  certify("no-trap");
  return t3(d);
}
"#;
    let err_ucr = check_and_certify("unproved_call_req.ibx.ts", unproved_call_req, false)
        .expect_err("unproved internal call-requires MUST fail certify(no-trap)");
    assert!(err_ucr.iter().any(|d| d.code == "IBX2013"), "{err_ucr:?}");

    // Without `no-trap`, calling `t4(0)` under `ContractMode::Boundary` MUST cleanly return IBX_TRAP_ARITH (zero UBSan)!
    let boundary_call_req = r#"
function t3(d: i32): i32 {
  requires(d > 0);
  return idiv(10, d);
}
export function t4(d: i32): i32 {
  return t3(d);
}
"#;
    let cm_bcr = check_and_certify("bcr.ibx.ts", boundary_call_req, false).unwrap();
    let c_bcr = emit_c(
        &cm_bcr.module,
        &CEmitOptions {
            emit_main: false,
            contracts: ContractMode::Boundary,
            ..Default::default()
        },
    );
    let drv_bcr = format!(
        r#"{c_bcr}
int main(void) {{
  int32_t out = 0;
  const char *trap = NULL;
  uint32_t st = ibx_t4(0, &out, &trap);
  if (st != IBX_TRAP_ARITH) return 1;
  uint32_t st2 = ibx_t4(2, &out, &trap);
  if (st2 != IBX_OK || out != 5) return 2;
  return 0;
}}
"#
    );
    let _ = run_c_asan(&dir, "boundary_no_ubsan", &drv_bcr);

    // Unproved `assert` under `no-trap` MUST fail IBX2013!
    let assert_nt = r#"
export function badAssertNt(d: i32): i32 {
  certify("no-trap");
  assert(d > 0);
  return d;
}
"#;
    let err_ant = check_and_certify("assert_nt.ibx.ts", assert_nt, false)
        .expect_err("unproved assert under no-trap MUST fail");
    assert!(err_ant.iter().any(|d| d.code == "IBX2013"), "{err_ant:?}");

    // 5. Seat 3 #1 & #3: Locale-independent `ibx_print_f64` under `de_DE.UTF-8` AND `-Wdouble-promotion -Werror`!
    let print_loc_src = r#"
export function showVals(xs: Float64Array): void {
  const n: i32 = xs.length;
  for (let i: i32 = 0; i < n; i++) {
    print(Math.min(xs[i], xs[i]));
  }
}
"#;
    let cm_loc = check_and_certify("print_loc.ibx.ts", print_loc_src, false).unwrap();
    let c_loc = emit_c(
        &cm_loc.module,
        &CEmitOptions {
            emit_main: false,
            contracts: ContractMode::Erase,
            ..Default::default()
        },
    );
    // Include 2^-1017 (7.120236347223045e-307) plus tricky powers of two under de_DE.UTF-8!
    let loc_vals: [f64; 8] = [
        f64::from_bits(6u64 << 52), // 2^-1017
        f64::from_bits(1u64),       // 5e-324
        0.1 + 0.2,
        1e-6,
        1e-7,
        1e20,
        1e21,
        1.15,
    ];
    let bits_list: String = loc_vals
        .iter()
        .map(|v| format!("0x{:016x}ULL", v.to_bits()))
        .collect::<Vec<_>>()
        .join(", ");
    let drv_loc = format!(
        r#"#include <locale.h>
#include <stdint.h>
#include <string.h>
{c_loc}
int main(void) {{
  if (!setlocale(LC_NUMERIC, "de_DE.UTF-8")) {{
    setlocale(LC_NUMERIC, "fr_FR.UTF-8");
  }}
  uint64_t raw[8] = {{ {bits_list} }};
  double xs[8];
  memcpy(xs, raw, sizeof(xs));
  const char *trap = NULL;
  return ibx_showVals(xs, 8u, &trap) == IBX_OK ? 0 : 1;
}}
"#
    );
    let c_loc_out = run_c_asan(&dir, "print_de_locale", &drv_loc);
    let js_loc_bits: String = loc_vals
        .iter()
        .map(|v| format!("0x{:016x}n", v.to_bits()))
        .collect::<Vec<_>>()
        .join(", ");
    let node_loc = Command::new("node")
        .args([
            "-e",
            &format!(
                "const f = new Float64Array(BigUint64Array.from([{js_loc_bits}]).buffer); for (const v of f) console.log(String(v));"
            ),
        ])
        .output()
        .unwrap();
    assert!(node_loc.status.success());
    assert_eq!(
        c_loc_out,
        String::from_utf8_lossy(&node_loc.stdout),
        "C11 f64 print under de_DE.UTF-8 MUST match Node bit-for-bit!"
    );

    // 6. Seat 1 #1, #2 & Seat 2 #4 & Seat 4 #2, #3:
    //    - Partially-refuted multi-exit `ensures` extracts concrete vertex AND shares exact obligation ID!
    //    - Refuted `assert` extracts concrete vertex, shares exact obligation ID, and omits `strengthen_requires`!
    let partial_ref_src = r#"
export function partialBad(x: i32): i32 {
  requires(x >= 0 && x <= 10);
  ensures((r) => r >= 0);
  if (x === 0) return -1;
  return x;
}
export function badAssert(x: i32): i32 {
  requires(x >= 0 && x <= 10);
  assert(x < 0);
  return x;
}
"#;
    let cm_pr = check_and_certify("partial_ref.ibx.ts", partial_ref_src, false).unwrap();
    let ob_ens = cm_pr
        .report
        .obligations
        .iter()
        .find(|o| o.fn_name == "partialBad" && o.kind == "ensures")
        .expect("partialBad ensures ob");
    let pkt_ens = cm_pr
        .report
        .repair_packets
        .iter()
        .find(|p| p.fn_name == "partialBad" && p.kind == "ensures")
        .expect("partialBad ensures packet");
    assert_eq!(
        ob_ens.id, pkt_ens.obligation_id,
        "obligations[].id and repairPackets[].id MUST match!"
    );
    assert_eq!(pkt_ens.classification, RepairClass::ReachableCounterexample, "{pkt_ens:?}");
    assert!(
        pkt_ens.vertex.iter().any(|(k, v)| k == "result" && *v == -1),
        "partially refuted ensures must carry result=-1 vertex: {pkt_ens:?}"
    );

    let ob_ass = cm_pr
        .report
        .obligations
        .iter()
        .find(|o| o.fn_name == "badAssert" && o.kind == "assert")
        .expect("badAssert ob");
    let pkt_ass = cm_pr
        .report
        .repair_packets
        .iter()
        .find(|p| p.fn_name == "badAssert" && p.kind == "assert")
        .expect("badAssert packet");
    assert_eq!(ob_ass.status, ObligationStatus::Refuted);
    assert_eq!(ob_ass.id, pkt_ass.obligation_id, "assert IDs must match!");
    assert_eq!(pkt_ass.classification, RepairClass::ReachableCounterexample, "{pkt_ass:?}");
    assert!(
        !pkt_ass.vertex.is_empty(),
        "refuted assert must extract concrete vertex: {pkt_ass:?}"
    );
    assert!(
        !pkt_ass
            .suggested_patches
            .iter()
            .any(|sp| sp.edit_class == "strengthen_requires"),
        "refuted assert must NEVER suggest vacuous strengthen_requires: {pkt_ass:?}"
    );

    // 7. Duplicate union tag message cites `"a"`, NOT `0`; bidirectional `clamp(0, u32, u32)` infers `u32`!
    let dup_u = r#"
type U = Value<{ readonly kind: "a"; readonly x: i32 }> | Value<{ readonly kind: "b"; readonly y: i32 }>;
export function f(u: U): i32 { switch (u.kind) { case "a": return u.x; case "a": return 2; case "b": return u.y; } }
"#;
    let err_du = check_and_certify("dup_u.ibx.ts", dup_u, false).unwrap_err();
    assert!(
        err_du.iter().any(|d| d.code == "IBX1005" && d.message.contains("\"a\"")),
        "duplicate union tag message must show \"a\": {err_du:?}"
    );

    let clamp_infer = r#"
export function inferU32Clamp(lo: u32, hi: u32): u32 {
  const r = clamp(0, lo, hi);
  return r;
}
"#;
    check_and_certify("clamp_infer.ibx.ts", clamp_infer, false)
        .expect("const r = clamp(0, lo_u32, hi_u32) must infer u32 cleanly");

    // 8. Falsifier: negated const global, ternary equality, and relational window `x > 900 && x < 902`!
    let falsify_ext = r#"
const LIM: i32 = 1000;
export function bugNegConst(x: i32): i32 {
  requires(x >= -LIM && x <= -500);
  ensures((r) => r >= 0);
  if (x === -LIM) return -1;
  return 1;
}
export function bugTernaryEq(x: i32): i32 {
  requires(x >= 0 && x <= 2000);
  ensures((r) => r >= 0);
  const bad: i32 = x === 777 ? -1 : 1;
  return bad;
}
export function bugRelWindow(x: i32): i32 {
  requires(x >= 0 && x <= 2000);
  ensures((r) => r >= 0);
  if (x > 900 && x < 902) return -1;
  return 1;
}
"#;
    let cm_fe = check_and_certify("falsify_ext.ibx.ts", falsify_ext, false).unwrap();
    let frep_fe = falsify_module(&cm_fe, &FalsifyOptions::default()).unwrap();
    for name in ["bugNegConst", "bugTernaryEq", "bugRelWindow"] {
        assert!(
            frep_fe.findings.iter().any(|f| f.fn_name == name && f.kind == crate::FindingKind::ConfirmedBug),
            "falsifier missed `{name}`: {:?}",
            frep_fe.findings
        );
    }

    // 9. Multi-file `LoopWitness.file` and `--spec-strength` `MutantSurvivor.file`/`line` remapping!
    let mf_h = dir.join("mf_helper.ibx.ts");
    let mf_e = dir.join("mf_entry.ibx.ts");
    std::fs::write(
        &mf_h,
        "// pad1\n// pad2\nexport function weakFn(x: i32): i32 {\n  requires(x >= 0 && x <= 10);\n  ensures((r) => r >= 0);\n  let s: i32 = 0;\n  for (let i: i32 = 0; i < x; i++) {\n    if (i < 5) { s = (s + 1) | 0; }\n  }\n  return s;\n}\n",
    )
    .unwrap();
    std::fs::write(
        &mf_e,
        "import { weakFn } from \"./mf_helper.ibx.ts\";\nexport function entry(x: i32): i32 {\n  requires(x >= 0 && x <= 10);\n  return weakFn(x);\n}\n",
    )
    .unwrap();
    let cm_mf = check_and_certify_path_with_report(&mf_e, false).unwrap();
    let lw = cm_mf
        .report
        .loop_witnesses
        .iter()
        .find(|w| w.fn_name == "weakFn")
        .expect("weakFn loop witness");
    assert!(lw.file.ends_with("mf_helper.ibx.ts"), "LoopWitness.file must remap: {}", lw.file);
    assert_eq!(lw.line, 7, "LoopWitness.line must be 7 in mf_helper.ibx.ts");
    let srep = analyze_spec_strength(&cm_mf).unwrap();
    let surv = srep
        .mutant_survivors
        .iter()
        .find(|m| m.fn_name == "weakFn")
        .expect("expected weakFn mutant survivor");
    assert!(surv.file.ends_with("mf_helper.ibx.ts"), "MutantSurvivor.file must remap: {}", surv.file);
    assert!(surv.line <= 10, "MutantSurvivor.line must be local to mf_helper.ibx.ts: {}", surv.line);

    // 10. Live `ibex3c` CLI checks: `--emit-c -`, `--fix-dry-run --emit-c`, and `--verify --explain` 0 stderr!
    if let Some(ibex3c) = std::env::current_exe()
        .ok()
        .and_then(|p| p.parent()?.parent().map(|d| d.join("ibex3c")))
        .filter(|p| p.exists())
    {
        let ok_p = dir.join("ok_v0108.ibx.ts");
        std::fs::write(&ok_p, "export function ok(x: i32): i32 { return x; }\n").unwrap();

        let out_ec = Command::new(&ibex3c)
            .args(["--ibx", "--diagnostics-json", "--emit-c", "-"])
            .arg(&ok_p)
            .output()
            .unwrap();
        assert_eq!(out_ec.status.code(), Some(2));
        assert!(out_ec.stderr.is_empty());
        assert!(String::from_utf8_lossy(&out_ec.stdout).contains("\"ok\":false"));

        let out_fdr = Command::new(&ibex3c)
            .args(["--ibx", "--diagnostics-json", "--fix-dry-run", "--emit-c"])
            .arg(dir.join("nope.c"))
            .arg(&ok_p)
            .output()
            .unwrap();
        assert_eq!(out_fdr.status.code(), Some(2));
        assert!(out_fdr.stderr.is_empty());

        let out_ve = Command::new(&ibex3c)
            .args(["--ibx", "--verify", "--explain"])
            .arg(&ok_p)
            .output()
            .unwrap();
        assert_eq!(out_ve.status.code(), Some(0));
        assert!(
            out_ve.stderr.is_empty(),
            "--verify --explain must emit 0 bytes to stderr: {}",
            String::from_utf8_lossy(&out_ve.stderr)
        );
        let s_ve = String::from_utf8_lossy(&out_ve.stdout);
        assert!(s_ve.contains("\"ok\":true") && s_ve.contains("\"functions\":[") && s_ve.contains("\"repairPackets\":["), "{s_ve}");
    }
}

/// W1 closure for every v0.10.9 finding: 3-state SubviewState, exhaustive Stmt::Fail scanning,
/// ForCounted restrict safety, compositional trap-atomic & recursion IBX_TRAP_STACK, multi-byte
/// locale f64 print, user-code `-Wdouble-promotion`, ECMA-262 Math.pow, InvariantTooStrong,
/// opaque-branch witness honesty, no-requires obligation downgrade, clamp lo/hi inference, and CLI.
#[test]
fn v0109_w1_alias_fail_restrict_atomic_locale_and_cli() {
    let dir = temp_dir("v0109_w1");

    // 1. Seat 2 #1 (CRITICAL): 3-state SubviewState rejects identical-pointer `subarray` join!
    let subview_join_ub = r#"
function badMut(x: InOut<Int32Array>, y: InOut<Int32Array>): i32 {
  certify("disjoint-buffers", "bounds-eliminated");
  requires(x.length >= 4 && y.length >= 4);
  for (let i: i32 = 0; i < 4; i++) { x[i] = (y[i] + 1) | 0; }
  return x[0];
}
export function entry(a: InOut<Int32Array>, flag: boolean): i32 {
  if (a.length < 8) return 0;
  const p = flag ? a : a.subarray(4, 8);
  const s1 = a.subarray(4, 8);
  const s2 = p.subarray(0, 4);
  return badMut(s1, s2);
}
"#;
    let err_sv = check_and_certify("subview_join.ibx.ts", subview_join_ub, false)
        .expect_err("subarray on ternary-joined view MUST trigger IBX2010");
    assert!(err_sv.iter().any(|d| d.code == "IBX2010"), "{err_sv:?}");

    // Seat 1 N3: reading a readonly `const` global table while writing an `Out` param MUST PASS!
    let const_lut_ok = r#"
const T = new Int32Array(4);
function rd(a: In<Int32Array>, out: Out<Int32Array>): i32 {
  if (a.length > 0 && out.length > 0) { out[0] = a[0]; return a[0]; }
  return 0;
}
export function top(out: Out<Int32Array>): i32 { return rd(T, out); }
"#;
    check_and_certify("const_lut.ibx.ts", const_lut_ok, false)
        .expect("readonly const global LUT + Out param must NOT falsely trigger IBX2010");

    // 2. Seat 2 #2 (CRITICAL): `Stmt::Fail` scanned across all 7 certifier/alias passes!
    let fail_rodata = r#"
const T = i32Table([1, 2, 3, 4]);
function clobber(a: InOut<Int32Array>, b: InOut<Int32Array>): i32 {
  if (a.length > 0 && b.length > 0) { a[0] = 99; return b[0]; }
  return 0;
}
export function rodataWriteViaFail(): i32 { fail(clobber(T, T), "err"); }
"#;
    let err_fr = check_and_certify("fail_rodata.ibx.ts", fail_rodata, false)
        .expect_err("rodata mutation via fail(...) MUST fail");
    assert!(err_fr.iter().any(|d| matches!(d.code, "IBX1040" | "IBX2010")), "{err_fr:?}");

    let fail_out_read = "export function f(out: Out<Int32Array>): i32 { if (out.length > 0) { fail(out[0], \"e\"); } return 0; }\n";
    let err_fo = check_and_certify("fail_out.ibx.ts", fail_out_read, false).unwrap_err();
    assert!(err_fo.iter().any(|d| d.code == "IBX1044"), "{err_fo:?}");

    let fail_t0_forge = r#"
let M: i32 = 1;
export function badT0(a: Int32Array, idx: i32, x: f64): i32 {
  certify("bounds-eliminated", "pure", "bit-exact");
  fail((i32(Math.sin(x)) + M + a[idx]) | 0, "err");
}
"#;
    let err_ft = check_and_certify("fail_t0.ibx.ts", fail_t0_forge, false).unwrap_err();
    assert!(err_ft.iter().any(|d| d.code == "IBX2002") && err_ft.iter().any(|d| d.code == "IBX2006") && err_ft.iter().any(|d| d.code == "IBX2008"), "{err_ft:?}");

    // 3. Seat 2 #3 (HIGH): `ForCounted` with BinaryRead or pure helper call on `dst` suppresses `restrict` on `dst`!
    let restrict_mixed = r#"
function peek0(a: In<Int32Array>): i32 { return a.length > 0 ? a[0] : 0; }
export function mixedLoop(dst: InOut<Int32Array>, src: In<Int32Array>): i32 {
  requires(dst.length >= 4 && src.length >= 4);
  let s: i32 = 0;
  for (let i: i32 = 0; i < 4; i++) {
    dst[i] = src[i];
    s = (s + peek0(dst)) | 0;
  }
  return s;
}
"#;
    let cm_rm = check_and_certify("restrict_mixed.ibx.ts", restrict_mixed, false).unwrap();
    let c_rm = emit_c(&cm_rm.module, &CEmitOptions { emit_main: false, ..Default::default() });
    assert!(
        !c_rm.contains("int32_t * restrict ibx_t_p_"),
        "dst passed to peek0(dst) inside loop must NOT get restrict:\n{c_rm}"
    );

    // 4. Seat 2 #4 & Seat 5 #1, #2, #3: compositional trap-atomic, subview, VA, unproved loop/assert, recursion!
    let atomic_cases = [
        ("helper_wt", r#"
function both(out: Out<Int32Array>, x: i32): i32 { requires(out.length >= 1); out[0] = 1; return idiv(10, x); }
export function k(out: Out<Int32Array>, x: i32): i32 { certify("trap-atomic"); requires(out.length >= 1); return both(out, x); }
"#),
        ("deep_wt", r#"
function both(out: Out<Int32Array>, x: i32): i32 { requires(out.length >= 1); out[0] = 1; return idiv(10, x); }
function mid(out: Out<Int32Array>, x: i32): i32 { requires(out.length >= 1); return both(out, x); }
export function k(out: Out<Int32Array>, x: i32): i32 { certify("trap-atomic"); requires(out.length >= 1); return mid(out, x); }
"#),
        ("subview_wt", r#"
export function k(out: Out<Int32Array>, x: i32): i32 {
  certify("trap-atomic"); requires(out.length >= 2);
  const s: Out<Int32Array> = out.subarray(0, 1);
  s[0] = 5;
  return idiv(10, x);
}
"#),
        ("hoisted_guard_wt", r#"
export function k(out: Out<Int32Array>, a: In<Int32Array>, n: i32): i32 {
  certify("trap-atomic"); requires(out.length >= 1);
  out[0] = 42;
  let s: i32 = 0;
  for (let i: i32 = 0; i < n; i++) { s = (s + a[i]) | 0; }
  return s;
}
"#),
        ("va_clear_wt", r#"
type Pt = Value<{ readonly x: i32 }>;
function k(arr: ValueArray<Pt>, x: i32): i32 {
  certify("trap-atomic");
  arr.clear();
  return idiv(10, x);
}
"#),
        ("assert_after_wt", r#"
export function k(out: Out<Int32Array>, x: i32): i32 {
  certify("trap-atomic"); requires(out.length >= 1);
  out[0] = 42;
  assert(x > 0);
  return 0;
}
"#),
    ];
    for (tag, src) in atomic_cases {
        let errs = check_and_certify(&format!("{tag}.ibx.ts"), src, false)
            .expect_err(&format!("trap-atomic case `{tag}` MUST fail"));
        assert!(errs.iter().any(|d| d.code == "IBX2011"), "`{tag}` expected IBX2011: {errs:?}");
    }

    let rec_notrap = r#"
function r(n: i32): i32 { if (n <= 0) return 0; return r((n - 1) | 0); }
export function k(n: i32): i32 { certify("no-trap"); requires(n >= 0 && n <= 1000); return r(n); }
"#;
    let err_rec = check_and_certify("rec_nt.ibx.ts", rec_notrap, false)
        .expect_err("recursive function MUST fail certify(no-trap) due to IBX_TRAP_STACK");
    assert!(err_rec.iter().any(|d| d.code == "IBX2013"), "{err_rec:?}");

    // 5. Seat 3 #1, #2 & Seat 5 #4: `-Wdouble-promotion` with NaN/Infinity/f64Table, ECMA-262 Math.pow,
    //    and multi-byte decimal-point locale (`fa_IR.UTF-8` / `ar_SA.UTF-8`) `f64` print!
    let math_nan_src = r#"
export function runMath(v: f64): void {
  const n: f64 = NaN;
  const inf: f64 = Infinity;
  const ninf: f64 = -Infinity;
  print(Math.pow(1.0, n));
  print(Math.pow(-1.0, inf));
  print(Math.pow(1.0, ninf));
  print(n);
  print(v);
}
"#;
    let cm_mn = check_and_certify("math_nan.ibx.ts", math_nan_src, false).unwrap();
    let c_mn = emit_c(&cm_mn.module, &CEmitOptions { emit_main: false, ..Default::default() });
    let drv_mn = format!(
        r#"#include <locale.h>
#include <stdint.h>
#include <string.h>
{c_mn}
int main(void) {{
  if (!setlocale(LC_NUMERIC, "fa_IR.UTF-8")) {{
    if (!setlocale(LC_NUMERIC, "ar_SA.UTF-8")) {{
      setlocale(LC_NUMERIC, "de_DE.UTF-8");
    }}
  }}
  uint64_t b = 6ULL << 52;
  double v = 0.0;
  memcpy(&v, &b, sizeof(double));
  const char *trap = NULL;
  return ibx_runMath(v, &trap) == IBX_OK ? 0 : 1;
}}
"#
    );
    let c_mn_out = run_c_asan(&dir, "math_nan_mblocale", &drv_mn);
    assert_eq!(c_mn_out, "NaN\nNaN\nNaN\nNaN\n7.120236347223045e-307\n");

    // 6. Seat 1 N1, Seat 2 #5, Seat 4 #2/#4/#5, Seat 5 #6:
    let opaque_ens = r#"
export function opaqueGuard(x: i32): i32 {
  requires(x >= 0 && x <= 100);
  ensures((r) => r >= 0);
  if ((x & 7) === 3) return -1;
  return x;
}
"#;
    let cm_oe = check_and_certify("opaque_ens.ibx.ts", opaque_ens, false).unwrap();
    let pkt_oe = cm_oe.report.repair_packets.iter().find(|p| p.kind == "ensures").unwrap();
    assert_eq!(
        pkt_oe.classification,
        RepairClass::AbstractCounterexample,
        "opaque bitwise guard must NOT falsely claim ReachableCounterexample: {pkt_oe:?}"
    );

    let inv_strong = r#"
export function badInv(n: i32): i32 {
  requires(n >= 1 && n <= 10);
  let i: i32 = 0;
  while (i < n) {
    invariant(i < 0);
    decreases(n - i);
    i = (i + 1) | 0;
  }
  return i;
}
"#;
    let cm_is = check_and_certify("inv_strong.ibx.ts", inv_strong, false).unwrap();
    let pkt_is = cm_is.report.repair_packets.iter().find(|p| p.kind == "invariant").unwrap();
    assert_eq!(pkt_is.classification, RepairClass::InvariantTooStrong, "{pkt_is:?}");

    let ranged_req = "export function f(x: i32): Ranged<1, 10> { requires(x >= 1 && x <= 10); return x; }\n";
    let (_, rep_rr) = check_and_certify_with_report("ranged_req.ibx.ts", ranged_req, false).unwrap_err();
    let rep_rr = rep_rr.unwrap();
    assert!(
        !rep_rr.obligations.iter().any(|o| o.kind == "ranged" && o.status == ObligationStatus::Proved),
        "failed no-requires ranged obligation MUST NOT remain Proved: {:?}",
        rep_rr.obligations
    );

    // Bidirectional `clamp` inference (`hi` peek + parenthesized literal) & negative-literal diagnostic!
    let clamp_hi = r#"
export function c1(hi: u32): u32 { const r = clamp(0, 1, hi); return r; }
export function c2(lo: u32, hi: u32): u32 { const r = clamp((0), lo, hi); return r; }
"#;
    check_and_certify("clamp_hi.ibx.ts", clamp_hi, false).unwrap();
    let err_cn = check_and_certify(
        "clamp_neg.ibx.ts",
        "export function c(lo: u32, hi: u32): u32 { return clamp(-1, lo, hi); }\n",
        false,
    )
    .unwrap_err();
    assert!(
        err_cn.iter().any(|d| d.message.contains("negative literal")),
        "clamp(-1, u32, u32) must blame negative literal: {err_cn:?}"
    );

    // Non-exhaustive union switch cites `"b"`, void `ensures(() => ...)` omits `(r) =>`!
    let err_nex = check_and_certify(
        "nex.ibx.ts",
        "type U = Value<{ readonly kind: \"a\"; readonly x: i32 }> | Value<{ readonly kind: \"b\"; readonly y: i32 }>;\nexport function f(u: U): i32 { switch (u.kind) { case \"a\": return u.x; } }\n",
        false,
    )
    .unwrap_err();
    assert!(err_nex.iter().any(|d| d.code == "IBX1011" && d.message.contains("\"b\"")), "{err_nex:?}");

    let err_ve = check_and_certify(
        "void_ens.ibx.ts",
        "export function v(out: Out<Int32Array>): void { ensures(() => out.length >= 0); }\n",
        false,
    )
    .unwrap_err();
    assert!(err_ve.iter().any(|d| d.code == "IBX1042" && !d.message.contains("(r) =>")), "{err_ve:?}");

    // Falsifier catches `assert(x !== 777)` and `out[0] = x === 777 ? -1 : 1`!
    let f_stmt = r#"
export function bugAssert777(x: i32): i32 {
  requires(x >= 0 && x <= 2000);
  assert(x !== 777);
  return x;
}
export function bugIdx777(out: InOut<Int32Array>, x: i32): void {
  requires(out.length >= 1 && x >= 0 && x <= 2000);
  ensures(out[0] >= 0);
  out[0] = x === 777 ? -1 : 1;
}
"#;
    let cm_fs = check_and_certify("f_stmt.ibx.ts", f_stmt, false).unwrap();
    let frep_fs = falsify_module(&cm_fs, &FalsifyOptions::default()).unwrap();
    for name in ["bugAssert777", "bugIdx777"] {
        assert!(
            frep_fs.findings.iter().any(|f| f.fn_name == name && f.kind == crate::FindingKind::ConfirmedBug),
            "falsifier missed `{name}`: {:?}",
            frep_fs.findings
        );
    }

    // 7. Live `ibex3c` CLI: failing `--verify --explain` 0 stderr + diagnostics + obligations, self-overwrite, output collision!
    if let Some(ibex3c) = std::env::current_exe()
        .ok()
        .and_then(|p| p.parent()?.parent().map(|d| d.join("ibex3c")))
        .filter(|p| p.exists())
    {
        let bad_p = dir.join("bad_v0109.ibx.ts");
        let ok_p = dir.join("ok_v0109.ibx.ts");
        std::fs::write(
            &bad_p,
            "export function inc(x: i32): i32 { requires(x >= 0 && x <= 10); ensures((r) => r < 0); return (x + 1) | 0; }\n",
        )
        .unwrap();
        std::fs::write(&ok_p, "export function ok(x: i32): i32 { return x; }\n").unwrap();

        let out_fve = Command::new(&ibex3c)
            .args(["--ibx", "--verify", "--explain"])
            .arg(&bad_p)
            .output()
            .unwrap();
        assert_eq!(out_fve.status.code(), Some(1));
        assert!(
            out_fve.stderr.is_empty(),
            "failing --verify --explain must emit 0 bytes on stderr: {}",
            String::from_utf8_lossy(&out_fve.stderr)
        );
        let s_fve = String::from_utf8_lossy(&out_fve.stdout);
        assert!(
            s_fve.contains("\"diagnostics\":[") && s_fve.contains("\"obligations\":[") && s_fve.contains("\"repairPackets\":["),
            "failing --verify --explain must include diagnostics + obligations + repairPackets:\n{s_fve}"
        );

        let out_ovw = Command::new(&ibex3c)
            .args(["--ibx", "--diagnostics-json", "--emit-c"])
            .arg(&ok_p)
            .arg(&ok_p)
            .output()
            .unwrap();
        assert_eq!(out_ovw.status.code(), Some(2));
        assert!(out_ovw.stderr.is_empty());

        let coll = dir.join("same.out");
        let out_col = Command::new(&ibex3c)
            .args(["--ibx", "--diagnostics-json", "--emit-c"])
            .arg(&coll)
            .arg("--emit-h")
            .arg(&coll)
            .arg(&ok_p)
            .output()
            .unwrap();
        assert_eq!(out_col.status.code(), Some(2));
        assert!(out_col.stderr.is_empty());

        let out_fdv = Command::new(&ibex3c)
            .args(["--ibx", "--diagnostics-json", "--fix-dry-run", "--verify"])
            .arg(&ok_p)
            .output()
            .unwrap();
        assert_eq!(out_fdv.status.code(), Some(2));
        assert!(out_fdv.stderr.is_empty());
    }
}
