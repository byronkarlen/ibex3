#![allow(dead_code, unused_imports)]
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
        !c_rm.lines().any(|l| l.contains("restrict") && l.contains("l_0.ptr")),
        "dst (l_0) passed to peek0(dst) inside loop must NOT get restrict:\n{c_rm}"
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
