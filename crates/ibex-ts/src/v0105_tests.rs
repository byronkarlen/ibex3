//! W1 regression & randomized differential soundness tests for Ibex TS v0.10.5.
//!
//! Closes every concrete finding from the 5-seat v0.10.4 panel:
//! - Seat 2: `switch`/`break` `LinFactStore` bleed, `u32 | i32(0)` wrap-stripping & inverted
//!   interval clamp, `refine_cond` short-circuit bottom-collapse, param-vs-global `ValueArray`
//!   alias hoisting/Farkas misses, `certify("finite")` 0-trip `ForCounted` & unchecked callee
//!   `requires`, `gd.is_const` lock hashing, and `"ibex-ts trap: bounds"` self-audit matching.
//! - Seat 3: `IbxI128` contract `Call` arg narrowing under `--contracts=check` and `Stmt::Contract`
//!   allocation scanning for honest `noAlloc` / `exportSafe`.
//! - Seat 5: `export`-dropped lock enforcement, full tier ordering, `theorem_hash` safety net,
//!   and randomized differential soundness fuzzing.
//! - Seats 1 & 4: falsifier `print` isolation, trivially-false `ensures` refutation (`IBX3004`),
//!   unified top-level CLI JSON `diagnostics`, honest `--fix-dry-run` JSON, `-o -` JSON rejection,
//!   certify-aware repair synthesis (`no-trap`), `@ibex/prelude` JS `print` + `Bytes` parity,
//!   and strict `tsc` alignment of `IBEX_TS_PRELUDE_DTS`.

use std::path::PathBuf;
use std::process::Command;

use crate::{
    CEmitOptions, ContractMode, FalsifyOptions, IBEX_TS_PRELUDE_DTS, IBEX_TS_PRELUDE_JS,
    JsEmitOptions, ModuleTheoremLock, SelfAuditOptions, analyze_spec_strength, check_and_certify,
    check_and_certify_with_report, check_theorem_lock, emit_c, emit_js, falsify_module,
    format_diagnostics_human, self_audit_module,
};

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("ibx_v0105_{}_{}", tag, std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir temp");
    dir
}

fn run_c_asan(dir: &std::path::Path, stem: &str, c_src: &str) -> String {
    let c_path = dir.join(format!("{stem}.c"));
    let bin_path = dir.join(stem);
    std::fs::write(&c_path, c_src).expect("write c");
    let st = Command::new("clang")
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-fsanitize=address,undefined",
            "-fno-omit-frame-pointer",
            "-O1",
        ])
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path)
        .arg("-lm")
        .output()
        .expect("spawn clang");
    assert!(
        st.status.success(),
        "clang ASan/UBSan -Werror failed for {stem}:\n{}",
        String::from_utf8_lossy(&st.stderr)
    );
    let out = Command::new(&bin_path)
        .env("ASAN_OPTIONS", "detect_leaks=0:halt_on_error=1")
        .output()
        .expect("run c bin");
    assert!(
        out.status.success(),
        "ASan/UBSan binary `{stem}` failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_owned()
}

fn find_tsc_bin() -> Option<PathBuf> {
    if let Some(p) = std::env::var_os("TSC_BIN").map(PathBuf::from)
        && p.exists()
    {
        return Some(p);
    }
    let candidates = [
        PathBuf::from("node_modules/.bin/tsc"),
        PathBuf::from("../node_modules/.bin/tsc"),
    ];
    candidates.into_iter().find(|p| p.exists())
}

#[test]
fn v0105_w1_verifier_soundness_and_finite_closure() {
    // 1. Seat 2: `switch`/`break` MUST NOT inherit negated post-break Farkas facts!
    let switch_bleed = r#"
export function badSwitch(buf: Int32Array, k: i32, a: i32, b: i32): i32 {
  certify("no-trap");
  requires(a >= 0 && b >= 0 && a <= 1000 && b <= 1000);
  switch (k) {
    case 0:
      if (((a + b) | 0) >= buf.length) break;
      return 0;
    default:
      return 0;
  }
  return buf[(a + b) | 0];
}
"#;
    let err_sw = check_and_certify("switch_bleed.ibx.ts", switch_bleed, false)
        .expect_err("switch break MUST NOT inherit negated Farkas fact");
    assert!(
        err_sw.iter().any(|d| d.code == "IBX2013"),
        "expected IBX2013 on switch/break bleed: {}",
        format_diagnostics_human(&err_sw)
    );

    // 2. Seat 2: `u32 | i32(0)` wrap-stripping in `verify_farkas.rs` AND `verify_t1_eval.rs`!
    let u32_mul_wrap = r#"
export function bad2d(buf: Int32Array, rows: u32, cols: u32, r: u32, c: u32): i32 {
  certify("no-trap");
  requires(rows <= u32(65536) && cols <= u32(32768));
  requires(r < rows && c < cols);
  if (buf.length < ((rows * cols) | i32(0))) return 0;
  return buf[(r * cols + c) | i32(0)];
}
"#;
    let err_mul = check_and_certify("u32_mul_wrap.ibx.ts", u32_mul_wrap, false)
        .expect_err("u32*u32 | i32(0) wrapping past INT32_MAX MUST NOT prove 2D index");
    assert!(err_mul.iter().any(|d| d.code == "IBX2013"), "{err_mul:?}");

    let u32_add_wrap = r#"
export function badDiv(a: u32, b: u32): i32 {
  certify("no-trap");
  requires(a >= u32(2147483647) && a <= u32(2147483648));
  requires(b <= u32(1));
  const x: i32 = (a + b) | i32(0);
  return idiv(x, -1);
}
"#;
    let err_div = check_and_certify("u32_add_wrap.ibx.ts", u32_add_wrap, false)
        .expect_err("(u32 + u32) | i32(0) wrapping to INT32_MIN MUST NOT prove idiv(x, -1)");
    assert!(err_div.iter().any(|d| d.code == "IBX2013"), "{err_div:?}");

    let u32_ranged_forge = r#"
export function badRanged(a: u32, b: u32): Ranged<i32, 0, 2147483647> {
  requires(a >= u32(2147483647) && a <= u32(2147483648));
  requires(b <= u32(1));
  const x: i32 = (a + b) | i32(0);
  return x;
}
"#;
    let err_rng = check_and_certify("u32_rng.ibx.ts", u32_ranged_forge, false)
        .expect_err("(u32 + u32) | i32(0) MUST NOT forge Ranged<i32, 0, INT32_MAX>");
    assert!(err_rng.iter().any(|d| d.code == "IBX2014"), "{err_rng:?}");

    // 3. Seat 2: `refine_cond` short-circuit havoc MUST NOT collapse to bottom()!
    let bottom_collapse = r#"
type Pt = Value<{ readonly x: i32 }>;
function wipe(a: ValueArray<Pt>): i32 {
  a.clear();
  return 0;
}
function badShortCircuit(a: ValueArray<Pt>): i32 {
  certify("no-trap");
  if (a.length > 0 && wipe(a) === 0 && a.length === 0) {
    return idiv(100, a.length);
  }
  return 1;
}
"#;
    let err_bc = check_and_certify("bottom_collapse.ibx.ts", bottom_collapse, false)
        .expect_err("a.length > 0 && wipe(a) === 0 && a.length === 0 MUST NOT collapse to bottom");
    assert!(err_bc.iter().any(|d| d.code == "IBX2013"), "{err_bc:?}");

    let bottom_total = r#"
type Pt = Value<{ readonly x: i32 }>;
function wipe(a: ValueArray<Pt>): i32 {
  a.clear();
  return 0;
}
function badTotal(a: ValueArray<Pt>): i32 {
  certify("total");
  while (a.length > 0 && wipe(a) === 0 && a.length === 0) {
    decreases(a.length);
    a.push({ x: 1 });
  }
  return 0;
}
"#;
    let err_tot = check_and_certify("bottom_total.ibx.ts", bottom_total, false)
        .expect_err("infinite while with short-circuit havoc MUST NOT certify total");
    assert!(err_tot.iter().any(|d| d.code == "IBX2007"), "{err_tot:?}");

    // 4. Seat 2: param-vs-global ValueArray aliasing (`p.clear()` / `p.pop()` against `G`)!
    let param_hoist = r#"
type Pt = Value<{ readonly x: i32 }>;
let G: ValueArray<Pt> = new ValueArray<Pt>(4);
function aliasLoop(p: ValueArray<Pt>): i32 {
  certify("no-trap");
  let s: i32 = 0;
  for (let i: i32 = 0; i < G.length; i++) {
    p.clear();
    s = (s + G.get(i).x) | 0;
  }
  return s;
}
"#;
    let err_ph = check_and_certify("param_hoist.ibx.ts", param_hoist, false)
        .expect_err("p.clear() inside loop over G MUST block hoisting and fail no-trap");
    assert!(err_ph.iter().any(|d| d.code == "IBX2013"), "{err_ph:?}");

    let param_pop_farkas = r#"
type Pt = Value<{ readonly x: i32 }>;
let G: ValueArray<Pt> = new ValueArray<Pt>(4);
function aliasPop(p: ValueArray<Pt>, k: i32, m: i32): i32 {
  certify("no-trap");
  requires(k >= 0 && m >= 0 && k <= 100 && m <= 100);
  if (((k + m) | 0) < G.length && p.length > 0) {
    if (p.pop().x >= -2147483648) {
      return G.get((k + m) | 0).x;
    }
  }
  return 0;
}
"#;
    let err_pp = check_and_certify("param_pop_farkas.ibx.ts", param_pop_farkas, false)
        .expect_err("p.pop() inside if-cond MUST kill Farkas facts on G.length");
    assert!(err_pp.iter().any(|d| d.code == "IBX2013"), "{err_pp:?}");

    // 5. Seat 2: `certify("finite")` 0-trip `ForCounted` & transitive callee unchecked `requires`!
    let finite_zero_trip = r#"
export function badZeroTrip(n: i32, x: f64): f64 {
  certify("finite");
  requires(n >= 0 && n <= 10);
  let acc: f64 = x;
  for (let i: i32 = 0; i < n; i++) {
    acc = 1.0;
  }
  return acc + 1.0;
}
"#;
    let err_zt = check_and_certify("finite_zt.ibx.ts", finite_zero_trip, false)
        .expect_err("0-trip ForCounted MUST NOT pretend NaN local became finite");
    assert!(err_zt.iter().any(|d| d.code == "IBX2012"), "{err_zt:?}");

    let finite_callee_req = r#"
function inv(x: f64): f64 {
  requires(x >= 1.0 && x <= 10.0);
  return 1.0 / x;
}
export function badCalleeReq(): f64 {
  certify("finite");
  return inv(0.0);
}
"#;
    let err_cr = check_and_certify("finite_cr.ibx.ts", finite_callee_req, false)
        .expect_err("transitive callee unchecked requires MUST NOT be trusted under certify(finite)");
    assert!(err_cr.iter().any(|d| d.code == "IBX2012"), "{err_cr:?}");
}

#[test]
fn v0105_w1_c11_contract_i128_noalloc_lock_audit_and_prelude() {
    let dir = temp_dir("c11_lock_cli");

    // 1. Seat 3: `requires(sq(k + 1) > 0)` and `requires(mk(k + 1).length > 0)` compile under
    //    `clang -std=c11 -Wall -Wextra -Werror` in ALL 3 modes (Erase, Boundary, Check) with LIVE == 0!
    let contract_call_src = r#"
type Pt = Value<{ readonly x: i32 }>;
function sq(n: i32): i32 {
  return Math.imul(n, n);
}
function mk(n: i32): ValueArray<Pt> {
  const a: ValueArray<Pt> = new ValueArray<Pt>(2);
  a.push({ x: n });
  return a;
}
function useReqCall(k: i32): i32 {
  requires(k >= 0 && k <= 100 && sq(k + 1) > 0 && mk(k + 1).length > 0);
  return k;
}
"#;
    let cm_cc = check_and_certify("req_call_i128.ibx.ts", contract_call_src, false).unwrap();
    for mode in [ContractMode::Erase, ContractMode::Boundary, ContractMode::Check] {
        let c_src = emit_c(
            &cm_cc.module,
            &CEmitOptions {
                emit_main: false,
                contracts: mode,
                ..Default::default()
            },
        );
        let drv = format!(
            r#"#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
static int64_t g_allocs = 0, g_frees = 0;
static void *cnt_malloc(size_t n) {{ void *p = malloc(n); if (p) g_allocs++; return p; }}
static void *cnt_realloc(void *p, size_t n) {{ void *q = realloc(p, n); if (!p && q) g_allocs++; return q; }}
static void cnt_free(void *p) {{ if (p) {{ g_frees++; free(p); }} }}
#define malloc(n) cnt_malloc(n)
#define realloc(p, n) cnt_realloc(p, n)
#define free(p) cnt_free(p)
{c_src}
#undef malloc
#undef realloc
#undef free
int main(void) {{
  const char *trap = NULL;
  int32_t out = 0;
  uint32_t r = ibx_impl_2_useReqCall(5, NULL, &out, &trap);
  printf("%u|%d|%lld\n", r == IBX_OK, out, (long long)(g_allocs - g_frees));
  return 0;
}}
"#
        );
        assert_eq!(
            run_c_asan(&dir, &format!("req_call_{mode:?}"), &drv),
            "1|5|0",
            "mode {mode:?}: contract call with i128 arithmetic arg must pass ASan with LIVE=0"
        );
    }

    // 2. Seat 3: `export function` whose `requires(...)` allocates MUST fail IBX2001 (`noAlloc=false`)!
    let exp_alloc_req = r#"
type Pt = Value<{ readonly x: i32 }>;
function mk(n: i32): ValueArray<Pt> {
  const a: ValueArray<Pt> = new ValueArray<Pt>(2);
  a.push({ x: n });
  return a;
}
export function badExport(k: i32): i32 {
  requires(mk(k).length > 0);
  return k;
}
"#;
    let err_ea = check_and_certify("exp_alloc_req.ibx.ts", exp_alloc_req, false)
        .expect_err("export function with allocating requires() MUST fail IBX2001");
    assert!(err_ea.iter().any(|d| d.code == "IBX2001"), "{err_ea:?}");

    // 3. Seat 1 & Seat 4: single `#include <stdio.h>`, C11/JS/prelude `print(bytes("hi"), 42, true)` parity,
    //    and falsifier + self-audit survive `print(...)` inside verified functions!
    let print_src = r#"
export function sayHi(x: i32): i32 {
  requires(x >= 0 && x <= 10);
  ensures((r) => r === x);
  print(bytes("hi"), x, true);
  return x;
}
function main(): i32 {
  return sayHi(7);
}
"#;
    let cm_pr = check_and_certify("print_parity.ibx.ts", print_src, false).unwrap();
    let c_main = emit_c(
        &cm_pr.module,
        &CEmitOptions {
            emit_main: true,
            ..Default::default()
        },
    );
    assert_eq!(
        c_main.matches("#include <stdio.h>").count(),
        1,
        "standalone C with print() should include <stdio.h> exactly once"
    );
    let c_out = run_c_asan(&dir, "print_parity_c", &c_main);
    assert!(c_out.contains("hi 7 true"), "C11 print Bytes parity: {c_out}");

    let js_pr = emit_js(
        &cm_pr.module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: true,
            contracts: ContractMode::Check,
            force_checked_bounds: false,
        },
    );
    let js_path = dir.join("print_parity.mjs");
    std::fs::write(&js_path, &js_pr).unwrap();
    let js_run = Command::new("node").arg(&js_path).output().unwrap();
    assert!(js_run.status.success(), "node print stderr: {}", String::from_utf8_lossy(&js_run.stderr));
    let js_out = String::from_utf8_lossy(&js_run.stdout);
    assert!(js_out.contains("hi 7 true"), "JS print Bytes parity: {js_out}");

    // `@ibex/prelude` JS exports `print(...)` with identical `Bytes` formatting!
    let prel_path = dir.join("prelude.mjs");
    let prel_drv = dir.join("prelude_drv.mjs");
    std::fs::write(&prel_path, IBEX_TS_PRELUDE_JS).unwrap();
    std::fs::write(
        &prel_drv,
        "import { print, bytes } from './prelude.mjs'; print(bytes('hi'), 7, true);\n",
    )
    .unwrap();
    let prel_run = Command::new("node").arg(&prel_drv).output().unwrap();
    assert!(
        prel_run.status.success(),
        "prelude print failed: {}",
        String::from_utf8_lossy(&prel_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&prel_run.stdout).trim(), "hi 7 true");

    // Falsifier & self-audit MUST succeed cleanly on functions calling `print(...)`!
    let frep = falsify_module(&cm_pr, &FalsifyOptions::default()).expect("falsify with print");
    assert!(frep.ok, "falsify with print must pass: {:?}", frep.findings);
    let arep = self_audit_module(&cm_pr, &SelfAuditOptions::default()).expect("self-audit with print");
    assert!(arep.ok, "self-audit with print must pass: {:?}", arep.violations);

    // 4. Seat 1 & Seat 4: trivially-false `ensures` refuted statically with `IBX3005` + `ObligationStatus::Refuted`!
    let false_ens = r#"
export function badEns(x: i32): i32 {
  ensures((r) => r > x);
  return x;
}
"#;
    let (err_ens, rep_ens) = check_and_certify_with_report("false_ens.ibx.ts", false_ens, false)
        .expect_err("trivially false ensures must be refuted with IBX3005");
    assert!(err_ens.iter().any(|d| d.code == "IBX3005"), "{err_ens:?}");
    let rep_ens = rep_ens.expect("report preserved on IBX3005");
    assert!(
        rep_ens.obligations.iter().any(|o| o.kind == "ensures" && o.status == crate::ObligationStatus::Refuted),
        "refuted ensures must record ObligationStatus::Refuted: {:?}",
        rep_ens.obligations
    );
    assert!(
        rep_ens.repair_packets.iter().all(|p| !p.suggested_patches.iter().any(|s| s.edit_class == "strengthen_requires")),
        "refuted ensures must not suggest vacuity-inducing strengthen_requires: {:?}",
        rep_ens.repair_packets
    );

    // 5. Seat 5 & Seat 2 & Seat 4: `--spec-lock` catches dropped `export`, `const G` -> `let G`,
    //    full tier regression (`T1 -> T2`), exact non-1:1 IBX4001 line, and exact mutant line!
    let lock_base_src = "\n\nconst K: i32 = 10;\nexport function g(x: i32): i32 {\n  requires(x >= 0 && x <= K);\n  ensures((r) => r >= 0);\n  return x;\n}\n";
    let lock_no_exp = "\n\nconst K: i32 = 10;\nfunction g(x: i32): i32 {\n  requires(x >= 0 && x <= K);\n  ensures((r) => r >= 0);\n  return x;\n}\n";
    let lock_mut_g = "\n\nlet K: i32 = 10;\nexport function g(x: i32): i32 {\n  requires(x >= 0 && x <= K);\n  ensures((r) => r >= 0);\n  return x;\n}\n";
    let cm_b = check_and_certify("lb.ibx.ts", lock_base_src, false).unwrap();
    let cm_ne = check_and_certify("lne.ibx.ts", lock_no_exp, false).unwrap();
    let lb = ModuleTheoremLock::from_checked(&cm_b);
    let lne = ModuleTheoremLock::from_checked(&cm_ne);
    let rep_ne = check_theorem_lock(&lb, &lne);
    assert!(!rep_ne.ok, "dropping `export` MUST fail --spec-lock");
    assert!(rep_ne.violations.iter().any(|v| v.kind == "export-removed"));
    assert_eq!(rep_ne.diagnostics[0].line, 4, "IBX4001 must report exact function line, not 1:1");

    // Synthetic `T1 -> T2` regression check!
    let mut lb_t1 = lb.clone();
    lb_t1.functions[0].tier = "T1".to_owned();
    let mut lc_t2 = lb.clone();
    lc_t2.functions[0].tier = "T2".to_owned();
    let rep_t2 = check_theorem_lock(&lb_t1, &lc_t2);
    assert!(!rep_t2.ok && rep_t2.violations.iter().any(|v| v.kind == "tier-regression"));

    // Changing `const K` -> `let K` changes the lock hash (if allowed by checker, or rejected by IBX1008)!
    if let Ok(cm_mg) = check_and_certify("lmg.ibx.ts", lock_mut_g, false) {
        let lmg = ModuleTheoremLock::from_checked(&cm_mg);
        assert!(!check_theorem_lock(&lb, &lmg).ok, "const->let global MUST fail --spec-lock");
    }

    // Exact line in `--spec-strength` mutant survivor!
    let weak_mut_src = "\n\n\n\nexport function weak(x: i32): i32 {\n  requires(x >= 0 && x <= 10);\n  ensures((r) => r >= 0);\n  if (x < 5) return 1;\n  return 2;\n}\n";
    let cm_wm = check_and_certify("weak_mut.ibx.ts", weak_mut_src, false).unwrap();
    let srep = analyze_spec_strength(&cm_wm).unwrap();
    assert!(
        srep.mutant_survivors.iter().any(|m| m.line == 8),
        "mutant line must be exact line 8, got: {:?}",
        srep.mutant_survivors
    );

    // 6. Seat 4: `certify("no-trap")` function returning `Int32Array` suppresses trapping `fail(...)` `add_guard`,
    //    while a non-`no-trap` buffer helper still emits `fail(1, "precondition failed");`!
    let notrap_buf = r#"
function sliceBuf(buf: Int32Array, n: i32): Int32Array {
  certify("no-trap");
  return buf.subarray(0, n);
}
function sliceBufTrapOk(buf: Int32Array, n: i32): Int32Array {
  return buf.subarray(0, n);
}
"#;
    let (_d, maybe_rep) = check_and_certify_with_report("notrap_buf.ibx.ts", notrap_buf, false)
        .expect_err("must fail no-trap");
    let rep = maybe_rep.expect("report preserved");
    let pkt_nt = rep.repair_packets.iter().find(|p| p.fn_name == "sliceBuf").expect("sliceBuf packet");
    assert!(
        !pkt_nt.suggested_patches.iter().any(|p| p.edit_class == "add_guard" && p.patch.contains("fail(")),
        "no-trap function MUST NOT suggest trapping fail(...) add_guard: {:?}",
        pkt_nt.suggested_patches
    );
    assert!(
        pkt_nt.suggested_patches.iter().any(|p| p.edit_class == "strengthen_requires"),
        "no-trap buffer function should still suggest strengthen_requires: {:?}",
        pkt_nt.suggested_patches
    );
    let pkt_ok = rep.repair_packets.iter().find(|p| p.fn_name == "sliceBufTrapOk").expect("sliceBufTrapOk packet");
    assert!(
        pkt_ok.suggested_patches.iter().any(|p| p.edit_class == "add_guard" && p.patch.contains("fail(1,")),
        "non-no-trap buffer helper should emit fail(...) guard: {:?}",
        pkt_ok.suggested_patches
    );

    // 7. Seat 4: real `tsc --noEmit --strict` checks updated `IBEX_TS_PRELUDE_DTS`!
    if let Some(tsc) = find_tsc_bin() {
        let dts_p = dir.join("ibex-ts.d.ts");
        std::fs::write(&dts_p, IBEX_TS_PRELUDE_DTS).unwrap();
        let ok_ts = dir.join("ok_prelude.ts");
        std::fs::write(
            &ok_ts,
            r#"
export function good(flag: boolean, x: i32, b: Bytes, u: Uint8Array): i32 {
  const a: i32 = i32(flag);
  const c: u32 = u32(flag);
  const d: i53 = i53(flag);
  const e: f64 = f64(flag);
  const bb: Bytes = asBytes(b);
  const bu: Bytes = asBytes(u);
  const cl: i32 = clamp(x, 0, 10);
  print(bb, bu, a, c, d, e, flag);
  return cl;
}
"#,
        )
        .unwrap();
        let out_ok = Command::new(&tsc)
            .args(["--noEmit", "--strict", "--target", "ES2022", "--lib", "ES2022"])
            .arg(&dts_p)
            .arg(&ok_ts)
            .output()
            .unwrap();
        assert!(
            out_ok.status.success(),
            "tsc rejected valid prelude usages:\n{}",
            String::from_utf8_lossy(&out_ok.stdout)
        );

        let bad_clamp = dir.join("bad_clamp.ts");
        std::fs::write(
            &bad_clamp,
            "export function mix(x: i32, lo: u32, hi: i32): i32 { return clamp(x, lo, hi); }\n",
        )
        .unwrap();
        let out_bad = Command::new(&tsc)
            .args(["--noEmit", "--strict", "--target", "ES2022", "--lib", "ES2022"])
            .arg(&dts_p)
            .arg(&bad_clamp)
            .output()
            .unwrap();
        assert!(
            !out_bad.status.success(),
            "tsc MUST reject mixed-width clamp(i32, u32, i32)!"
        );
    }

    // 8. Seats 1, 4, 5: live `ibex3c` CLI JSON checks (unified top-level `diagnostics`, honest `--fix-dry-run`, `-o -`)!
    if let Some(ibex3c) = std::env::current_exe()
        .ok()
        .and_then(|p| p.parent()?.parent().map(|d| d.join("ibex3c")))
        .filter(|p| p.exists())
    {
        let base_f = dir.join("cli_base.ibx.ts");
        let drop_f = dir.join("cli_drop.ibx.ts");
        let bad_fix_f = dir.join("cli_unfixable.ibx.ts");
        let bug_f = dir.join("cli_bug.ibx.ts");
        std::fs::write(&base_f, lock_base_src).unwrap();
        std::fs::write(&drop_f, lock_no_exp).unwrap();
        std::fs::write(&bad_fix_f, "export function f(x: i32): i32 { return x + \"no\"; }\n").unwrap();
        std::fs::write(
            &bug_f,
            "export function f(x: i32): i32 { requires(x >= 0); ensures(result() > 0); return x; }\n",
        )
        .unwrap();

        // Failing `--spec-lock --diagnostics-json` folds IBX4001 into top-level `diagnostics`!
        let out_sl = Command::new(&ibex3c)
            .args(["--ibx", "--diagnostics-json", "--spec-lock"])
            .arg(&base_f)
            .arg(&drop_f)
            .output()
            .unwrap();
        assert_eq!(out_sl.status.code(), Some(1));
        let s_sl = String::from_utf8_lossy(&out_sl.stdout);
        assert!(s_sl.contains("\"ok\":false"), "{s_sl}");
        // Top-level `"diagnostics"` (at end) must contain IBX4001!
        let diag_idx = s_sl.rfind("\"diagnostics\":[").expect("top diagnostics");
        assert!(s_sl[diag_idx..].contains("IBX4001"), "top diagnostics must fold IBX4001: {s_sl}");

        // Failing `--verify --diagnostics-json` folds IBX3001 into top-level `diagnostics`!
        let out_vf = Command::new(&ibex3c)
            .args(["--ibx", "--verify", "--diagnostics-json"])
            .arg(&bug_f)
            .output()
            .unwrap();
        assert_eq!(out_vf.status.code(), Some(1));
        let s_vf = String::from_utf8_lossy(&out_vf.stdout);
        let diag_idx2 = s_vf.rfind("\"diagnostics\":[").expect("top diagnostics");
        assert!(s_vf[diag_idx2..].contains("IBX3001"), "top diagnostics must fold IBX3001: {s_vf}");

        // Unfixable `--fix-dry-run --diagnostics-json` MUST return `"ok":false` and exit 1!
        let out_dry = Command::new(&ibex3c)
            .args(["--ibx", "--fix-dry-run", "--diagnostics-json"])
            .arg(&bad_fix_f)
            .output()
            .unwrap();
        assert_eq!(out_dry.status.code(), Some(1), "unfixable --fix-dry-run must exit 1");
        let s_dry = String::from_utf8_lossy(&out_dry.stdout);
        assert!(s_dry.contains("\"ok\":false") && !s_dry.contains("\"diagnostics\":[]"), "{s_dry}");

        // `--fix-dry-run -` MUST exit 2 with JSON error!
        let out_stdin = Command::new(&ibex3c)
            .args(["--ibx", "--fix-dry-run", "--diagnostics-json", "-"])
            .output()
            .unwrap();
        assert_eq!(out_stdin.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&out_stdin.stdout).contains("\"ok\":false"));

        // `--target js -o - --certify-json` MUST exit 2 with JSON error (never raw JS)!
        let out_dash = Command::new(&ibex3c)
            .args(["--ibx", "--target", "js", "-o", "-", "--certify-json"])
            .arg(&base_f)
            .output()
            .unwrap();
        assert_eq!(out_dash.status.code(), Some(2));
        let s_dash = String::from_utf8_lossy(&out_dash.stdout);
        assert!(s_dash.contains("\"ok\":false") && s_dash.contains("\"error\":"), "{s_dash}");
    }
}

/// Grammar-driven differential soundness fuzzer over nested `switch` (fallthrough + mixed `break`),
/// `u32`/`i32` casts + `| i32(0)`, `Ternary`/short-circuit VA havoc, param-vs-global VA aliasing,
/// `certify("finite")`, and `certify("total")` — verified against BOTH checked Node AND C11 ASan/UBSan!
#[test]
fn v0105_differential_soundness_fuzzer() {
    let dir = temp_dir("sound_fuzz");
    let mut seed: u64 = 0x1BE5_0106_CAFE_BABEu64;
    let mut next_u64 = || -> u64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    let mut programs: Vec<(usize, String, String)> = Vec::new();
    for idx in 0..72usize {
        let family = idx % 6;
        let r = next_u64();
        let src = match family {
            0 => {
                // Nested switch with empty-case fallthrough, mixed break, and linear sum index
                let fallthrough = (r & 1) == 0;
                let arm0 = if fallthrough {
                    "case 0:"
                } else {
                    "case 0: if (((a + b) | 0) >= buf.length) return 0; break;"
                };
                let arm1_op = match (r >> 1) % 3 {
                    0 => "if (k === 0) return 0; return idiv(100, k);",
                    1 => "return idiv(100, k);",
                    _ => "if (((a + b) | 0) < buf.length) return buf[(a + b) | 0]; break;",
                };
                let post_op = if ((r >> 3) & 1) == 0 {
                    "return buf[(a + b) | 0];"
                } else {
                    "return 0;"
                };
                format!(
                    r#"
export function f{idx}(buf: Int32Array, k: i32, a: i32, b: i32): i32 {{
  certify("no-trap");
  requires(a >= 0 && b >= 0 && a <= 64 && b <= 64);
  switch (k) {{
    {arm0}
    case 1:
      {arm1_op}
    default:
      return 2;
  }}
  {post_op}
}}
"#
                )
            }
            1 => {
                // u32 arithmetic / casts / `| i32(0)` into idiv or Ranged
                let hi_a: u32 = match r % 3 {
                    0 => 1000,
                    1 => 2147483647,
                    _ => 2147483648,
                };
                let lo_a: u32 = if hi_a > 1000 { 2147483646 } else { 0 };
                let hi_b: u32 = ((r >> 2) % 4) as u32 + 1;
                let expr = if ((r >> 4) & 1) == 0 {
                    "(a + b) | i32(0)"
                } else {
                    "((a + b) | i32(0)) | i32(0)"
                };
                let divisor = if ((r >> 5) & 1) == 0 { -1 } else { 3 };
                format!(
                    r#"
export function f{idx}(a: u32, b: u32): i32 {{
  certify("no-trap");
  requires(a >= u32({lo_a}) && a <= u32({hi_a}) && b <= u32({hi_b}));
  const x: i32 = {expr};
  return idiv(x, {divisor});
}}
"#
                )
            }
            2 => {
                // Ternary + short-circuit && with VA mutation in cond and/or arm
                let op = if (r & 1) == 0 { "a.clear();" } else { "if (a.length > 0) a.pop();" };
                let arm_expr = match (r >> 1) % 3 {
                    0 => "((mutA(a) & 0) + a.length) | 0",
                    1 => "((mutA(a) & 0) + a.length + 1) | 0",
                    _ => "a.length",
                };
                let cond_expr = if ((r >> 3) & 1) == 0 {
                    "a.length > 0 && mutA(a) === 0 && a.length === 0"
                } else {
                    "a.length > 0"
                };
                format!(
                    r#"
type Pt = Value<{{ readonly x: i32 }}>;
function mutA(a: ValueArray<Pt>): i32 {{ {op} return 0; }}
function f{idx}(a: ValueArray<Pt>): i32 {{
  certify("no-trap");
  const y: i32 = ({cond_expr}) ? ({arm_expr}) : 1;
  return idiv(10, y);
}}
"#
                )
            }
            3 => {
                // Param-vs-global VA aliasing in nested loop / switch
                let mut_kind = match r % 4 {
                    0 => "p.clear();",
                    1 => "if (p.length > 0) p.pop();",
                    2 => "G.clear();",
                    _ => "p.push({ x: 1 });",
                };
                let guard = if ((r >> 2) & 1) == 0 {
                    "if (i < G.length) { s = (s + G.get(i).x) | 0; }"
                } else {
                    "s = (s + G.get(i).x) | 0;"
                };
                format!(
                    r#"
type Pt = Value<{{ readonly x: i32 }}>;
let G: ValueArray<Pt> = new ValueArray<Pt>(4);
function f{idx}(p: ValueArray<Pt>): i32 {{
  certify("no-trap");
  let s: i32 = 0;
  for (let i: i32 = 0; i < G.length; i++) {{
    {mut_kind}
    {guard}
  }}
  return s;
}}
"#
                )
            }
            4 => {
                // certify("finite") with switch + early break + division / sqrt
                let early_val = if (r & 1) == 0 { "x" } else { "2.0" };
                let use_sqrt = ((r >> 1) & 1) == 0;
                let tail = if use_sqrt { "return Math.sqrt(y);" } else { "return 1.0 / y;" };
                format!(
                    r#"
export function f{idx}(k: i32, x: f64): f64 {{
  certify("finite");
  requires(x >= -1.0 && x <= 1.0);
  let y: f64 = 3.0;
  switch (k) {{
    case 0:
      if (x <= 1.0) {{ y = {early_val}; break; }}
      y = 4.0;
      break;
    default:
      y = 5.0;
      break;
  }}
  {tail}
}}
"#
                )
            }
            _ => {
                // certify("total") with cond VA side effect vs pure decreasing counter
                let cond_mut = (r & 1) == 0;
                if cond_mut {
                    format!(
                        r#"
type Pt = Value<{{ readonly x: i32 }}>;
function grow(a: ValueArray<Pt>): i32 {{ a.push({{ x: 1 }}); return 0; }}
function f{idx}(a: ValueArray<Pt>): i32 {{
  certify("total");
  while (grow(a) === 0 && a.length > 0) {{
    decreases(a.length);
    a.clear();
  }}
  return 0;
}}
"#
                    )
                } else {
                    format!(
                        r#"
export function f{idx}(n: i32): i32 {{
  certify("total");
  requires(n >= 0 && n <= 16);
  let i: i32 = n;
  while (i > 0) {{
    decreases(i);
    i = (i - 1) | 0;
  }}
  return i;
}}
"#
                    )
                }
            }
        };
        programs.push((family, format!("f{idx}"), src));
    }

    let mut certified_count = 0usize;
    let mut rejected_count = 0usize;
    let mut c_asan_checked = 0usize;
    let mut node_checks = String::new();
    for (family, fname, src) in &programs {
        match check_and_certify(&format!("{fname}.ibx.ts"), src, false) {
            Ok(cm) => {
                certified_count += 1;
                let js = emit_js(
                    &cm.module,
                    &JsEmitOptions {
                        esm_exports: false,
                        emit_runner: false,
                        contracts: ContractMode::Check,
                        force_checked_bounds: true,
                    },
                );
                let call = match family {
                    0 => format!("run(() => mod.{fname}(new Int32Array([1,2,3]), 0, 5, 5)); run(() => mod.{fname}(new Int32Array([1,2,3]), 1, 1, 1));"),
                    1 => format!("run(() => mod.{fname}(0, 1)); run(() => mod.{fname}(1000, 1)); run(() => mod.{fname}(2147483646, 1)); run(() => mod.{fname}(2147483647, 1));"),
                    2 => format!("run(() => {{ const va = [{{x:1}}]; mod.{fname}(va); }});"),
                    3 => format!("run(() => {{ mod.G.push({{x:1}}); mod.G.push({{x:2}}); mod.{fname}(mod.G); }});"),
                    4 => format!("run(() => {{ const r1 = mod.{fname}(0, 0.0); const r2 = mod.{fname}(0, -1.0); if (!Number.isFinite(r1) || !Number.isFinite(r2)) throw new Error('NON_FINITE'); }});"),
                    _ => format!("run(() => mod.{fname}(8));"),
                };
                let wrapper = format!(
                    "(() => {{\n{js}\nreturn {{ {fname}, G: typeof G !== 'undefined' ? G : undefined }};\n}})()"
                );
                node_checks.push_str(&format!("{{ const mod = {wrapper}; {call} }}\n"));

                // Also compile AND execute a representative certified export per family under C11 ASan/UBSan `-Werror`!
                if c_asan_checked < 8 && matches!(family, 0 | 1 | 4 | 5) && cm.module.functions.iter().any(|f| f.exported) {
                    let c_src = emit_c(
                        &cm.module,
                        &CEmitOptions {
                            emit_main: false,
                            contracts: ContractMode::Check,
                            ..Default::default()
                        },
                    );
                    let c_body = match family {
                        0 => format!(
                            "int32_t b[3]={{1,2,3}}, out=0; const char *t=NULL; \
                             uint32_t s1=ibx_{fname}(b,3u,0,5,5,&out,&t); \
                             uint32_t s2=ibx_{fname}(b,3u,1,1,1,&out,&t); \
                             if (s1!=IBX_OK || s2!=IBX_OK) return 1;"
                        ),
                        1 => format!(
                            "int32_t out=0; const char *t=NULL; uint32_t vals[4]={{0u,1000u,2147483646u,2147483647u}}; \
                             int ok_cnt=0; \
                             for (int k=0;k<4;k++) {{ t=NULL; uint32_t s=ibx_{fname}(vals[k],1u,&out,&t); \
                               if (s==IBX_OK) ok_cnt++; \
                               else if (!(s==IBX_TRAP_CONTRACT && t && strstr(t,\"requires\"))) return 2; }} \
                             if (ok_cnt==0) return 3;"
                        ),
                        4 => format!(
                            "double r1=0.0, r2=0.0; const char *t=NULL; \
                             if (ibx_{fname}(0,0.0,&r1,&t)!=IBX_OK || !isfinite(r1)) return 1; \
                             if (ibx_{fname}(0,-1.0,&r2,&t)!=IBX_OK || !isfinite(r2)) return 2;"
                        ),
                        _ => format!(
                            "int32_t out=-1; const char *t=NULL; \
                             if (ibx_{fname}(8,&out,&t)!=IBX_OK || out!=0) return 1;"
                        ),
                    };
                    let drv = format!("#include <string.h>\n{c_src}\nint main(void) {{ {c_body} return 0; }}\n");
                    let _ = run_c_asan(&dir, &format!("fuzz_c_{fname}"), &drv);
                    c_asan_checked += 1;
                }
            }
            Err(_) => {
                rejected_count += 1;
            }
        }
    }

    assert!(
        certified_count >= 12 && rejected_count >= 20 && c_asan_checked >= 4,
        "grammar fuzzer must exercise certified ({certified_count}), rejected ({rejected_count}), and C11 ASan ({c_asan_checked})"
    );
    let fuzz_js = dir.join("sound_fuzz_run.mjs");
    let helper = "function run(fn) { try { fn(); } catch (e) { if (!String(e && e.message).includes(':requires]')) throw e; } }\n";
    std::fs::write(&fuzz_js, format!("{helper}{node_checks}console.log('FUZZ_OK');\n")).unwrap();
    let out = Command::new("node").arg(&fuzz_js).output().unwrap();
    assert!(
        out.status.success() && String::from_utf8_lossy(&out.stdout).trim() == "FUZZ_OK",
        "CERTIFIED program trapped or produced non-finite value at runtime!\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn v0106_w1_soundness_parity_and_cli_closure() {
    let dir = temp_dir("v0106_w1");

    // 1. Seat 2: `SwitchInt` empty-`case` fallthrough escape MUST NOT certify `no-trap` or forge `Ranged`!
    let sw_fall = r#"
export function badFall(k: i32): i32 {
  certify("no-trap");
  switch (k) {
    case 0:
    case 1:
      return idiv(100, k);
    default:
      return 0;
  }
}
"#;
    let err_sf = check_and_certify("sw_fall.ibx.ts", sw_fall, false)
        .expect_err("case 0: case 1: idiv(100, k) MUST NOT certify no-trap");
    assert!(err_sf.iter().any(|d| d.code == "IBX2013"), "{err_sf:?}");

    // 2. Seat 2: `Ternary` arm VA havoc MUST NOT prove `y >= 1` or forge `Ranged<1, INT32_MAX>`!
    let tern_arm = r#"
type Pt = Value<{ readonly x: i32 }>;
function wipe(a: ValueArray<Pt>): i32 {
  a.clear();
  return 0;
}
function badTernArm(a: ValueArray<Pt>): i32 {
  certify("no-trap");
  const y: i32 = a.length > 0 ? (((wipe(a) & 0) + a.length) | 0) : 1;
  return idiv(100, y);
}
"#;
    let err_ta = check_and_certify("tern_arm.ibx.ts", tern_arm, false)
        .expect_err("ternary arm calling wipe(a) MUST NOT prove y >= 1");
    assert!(err_ta.iter().any(|d| d.code == "IBX2013"), "{err_ta:?}");

    // 3. Seat 2: `certify("finite")` MUST join `Stmt::Break` values inside `switch` arms!
    let fin_break = r#"
export function badFinBreak(k: i32, x: f64): f64 {
  certify("finite");
  requires(x >= -1.0 && x <= 1.0);
  let y: f64 = 2.0;
  switch (k) {
    case 0:
      if (x <= 1.0) { y = x; break; }
      y = 2.0;
      break;
    default:
      break;
  }
  return 1.0 / y;
}
"#;
    let err_fb = check_and_certify("fin_break.ibx.ts", fin_break, false)
        .expect_err("early break with y=x in switch MUST fail certify(finite)");
    assert!(err_fb.iter().any(|d| d.code == "IBX2012"), "{err_fb:?}");

    // 4. Seat 2: `certify("total")` MUST simulate `while`-cond VA havoc on backedge!
    let tot_cond = r#"
type Pt = Value<{ readonly x: i32 }>;
function grow(a: ValueArray<Pt>): i32 {
  a.push({ x: 1 });
  return 0;
}
function badTotalCond(a: ValueArray<Pt>): i32 {
  certify("total");
  while (grow(a) === 0 && a.length > 0) {
    decreases(a.length);
    a.clear();
  }
  return 0;
}
"#;
    let err_tc = check_and_certify("tot_cond.ibx.ts", tot_cond, false)
        .expect_err("while(grow(a)===0 && a.length>0) MUST fail certify(total)");
    assert!(err_tc.iter().any(|d| d.code == "IBX2007"), "{err_tc:?}");

    // 5. Seat 3: exhaustive `certify_scan.rs` catches allocating `old(...)` and `forall(...)` on exports!
    for (name, src) in [
        (
            "old_alloc.ibx.ts",
            r#"
type Pt = Value<{ readonly x: i32 }>;
function mk(n: i32): ValueArray<Pt> { const a: ValueArray<Pt> = new ValueArray<Pt>(2); a.push({ x: n }); return a; }
export function f(k: i32): i32 {
  ensures((r) => r === old(mk(k).length) + k - 1);
  return k;
}
"#,
        ),
        (
            "forall_alloc.ibx.ts",
            r#"
type Pt = Value<{ readonly x: i32 }>;
function mk(n: i32): ValueArray<Pt> { const a: ValueArray<Pt> = new ValueArray<Pt>(2); a.push({ x: n }); return a; }
export function f(k: i32): i32 {
  requires(k >= 0 && k <= 4 && forall(0, k, (i) => mk(i).length > 0));
  return k;
}
"#,
        ),
    ] {
        let errs = check_and_certify(name, src, false)
            .expect_err("allocating old()/forall() inside exported contract MUST fail IBX2001");
        assert!(errs.iter().any(|d| d.code == "IBX2001"), "{name}: {errs:?}");
    }

    // 6. Seat 3: C11 `-Wall -Wextra -Werror` passes across ALL 3 contract modes with contract-only params
    //    AND unused loop indices, AND `f64` `print(...)` matches JS `console.log` byte-for-byte!
    let werror_and_f64_src = r#"
export function unusedParamAndLoop(a: i32, b: i32): i32 {
  requires(a > 0);
  let acc: i32 = b;
  for (let i: i32 = 0; i < 3; i++) {
    acc = (acc + 1) | 0;
  }
  return acc;
}
function main(): i32 {
  print(1.0 / 3.0, 0.1 + 0.2, 1.0e21, 1.0e20, 5.0e-7, 1.0e-6, -0.0, 0.0, 1.0 / 0.0, -1.0 / 0.0, 0.0 / 0.0);
  return unusedParamAndLoop(5, 10);
}
"#;
    let cm_wf = check_and_certify("wf_f64.ibx.ts", werror_and_f64_src, false).unwrap();
    for mode in [ContractMode::Erase, ContractMode::Boundary, ContractMode::Check] {
        let c_src = emit_c(
            &cm_wf.module,
            &CEmitOptions {
                emit_main: true,
                contracts: mode,
                ..Default::default()
            },
        );
        let c_out = run_c_asan(&dir, &format!("wf_f64_{mode:?}"), &c_src);
        let first_line_c = c_out.lines().next().unwrap_or("");
        assert_eq!(
            first_line_c,
            "0.3333333333333333 0.30000000000000004 1e+21 100000000000000000000 5e-7 0.000001 -0 0 Infinity -Infinity NaN",
            "mode {mode:?}: C11 f64 print must match JS ECMA-262 byte-for-byte"
        );
    }
    let js_wf = emit_js(
        &cm_wf.module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: true,
            contracts: ContractMode::Check,
            force_checked_bounds: false,
        },
    );
    let js_wf_path = dir.join("wf_f64.mjs");
    std::fs::write(&js_wf_path, &js_wf).unwrap();
    let js_wf_run = Command::new("node").arg(&js_wf_path).output().unwrap();
    assert!(js_wf_run.status.success());
    let first_line_js = String::from_utf8_lossy(&js_wf_run.stdout).lines().next().unwrap_or("").to_owned();
    assert_eq!(
        first_line_js,
        "0.3333333333333333 0.30000000000000004 1e+21 100000000000000000000 5e-7 0.000001 -0 0 Infinity -Infinity NaN"
    );

    // 7. Seat 4: `@ibex/prelude` JS boolean coercion in Node + `tsc` rejects `clamp(0, u32, f64)`!
    let prel_p = dir.join("prelude_v0106.mjs");
    let prel_t = dir.join("prelude_bool_test.mjs");
    std::fs::write(&prel_p, IBEX_TS_PRELUDE_JS).unwrap();
    std::fs::write(
        &prel_t,
        "import { i32, u32, i53, f64 } from './prelude_v0106.mjs'; console.log([i32(true), i32(false), u32(true), i53(true), f64(true)].join(','));\n",
    )
    .unwrap();
    let out_pb = Command::new("node").arg(&prel_t).output().unwrap();
    assert!(out_pb.status.success(), "prelude bool cast failed: {}", String::from_utf8_lossy(&out_pb.stderr));
    assert_eq!(String::from_utf8_lossy(&out_pb.stdout).trim(), "1,0,1,1,1");

    if let Some(tsc) = find_tsc_bin() {
        let dts_p = dir.join("ibex-ts.d.ts");
        std::fs::write(&dts_p, IBEX_TS_PRELUDE_DTS).unwrap();
        let bad_lit_clamp = dir.join("bad_lit_clamp.ts");
        std::fs::write(
            &bad_lit_clamp,
            "export function bad(lo: u32, hi: f64): number { return clamp(0, lo, hi); }\n",
        )
        .unwrap();
        let out_blc = Command::new(&tsc)
            .args(["--noEmit", "--strict", "--target", "ES2022", "--lib", "ES2022"])
            .arg(&dts_p)
            .arg(&bad_lit_clamp)
            .output()
            .unwrap();
        assert!(!out_blc.status.success(), "tsc MUST reject clamp(0, u32, f64)!");
    }

    // 8. Seat 1: `requires`-aware falsifier catches `x === 999` under `requires(x < 1000)`!
    let req_bound_bug = r#"
export function bug999(x: i32): i32 {
  requires(x >= 0 && x < 1000);
  ensures((r) => r >= 0);
  if (x === 999) return -1;
  return x;
}
"#;
    let cm_999 = check_and_certify("bug999.ibx.ts", req_bound_bug, false).unwrap();
    let frep_999 = falsify_module(&cm_999, &FalsifyOptions::default()).unwrap();
    assert!(!frep_999.ok, "requires-aware falsifier must catch x === 999 under requires(x < 1000)");
    assert!(frep_999.diagnostics.iter().any(|d| d.code == "IBX3001"));

    // 9. Seat 4 & Seat 5: CLI pre-emit `-o -` check, duplicate `--spec-lock`, deleted export baseline location,
    //    and structured baseline parse diagnostics!
    if let Some(ibex3c) = std::env::current_exe()
        .ok()
        .and_then(|p| p.parent()?.parent().map(|d| d.join("ibex3c")))
        .filter(|p| p.exists())
    {
        let ok_f = dir.join("ok.ibx.ts");
        let empty_f = dir.join("empty.ibx.ts");
        let bad_base = dir.join("bad_base.ibx.ts");
        let side_c = dir.join("should_not_exist.c");
        std::fs::write(&ok_f, "\nexport function f(x: i32): i32 { return x; }\n").unwrap();
        std::fs::write(&empty_f, "// empty\n").unwrap();
        std::fs::write(&bad_base, "export function broken( { return;\n").unwrap();

        // Pre-emit `-o -` check MUST fail BEFORE creating `--emit-c` file!
        let out_pre = Command::new(&ibex3c)
            .args(["--ibx", "--certify-json", "--emit-c"])
            .arg(&side_c)
            .args(["-o", "-"])
            .arg(&ok_f)
            .output()
            .unwrap();
        assert_eq!(out_pre.status.code(), Some(2));
        assert!(!side_c.exists(), "-o - under JSON mode must fail BEFORE --emit-c writes");

        // Duplicate `--spec-lock` MUST fail exit 2!
        let out_dup_sl = Command::new(&ibex3c)
            .args(["--ibx", "--diagnostics-json", "--spec-lock"])
            .arg(&ok_f)
            .arg("--spec-lock")
            .arg(&ok_f)
            .arg(&ok_f)
            .output()
            .unwrap();
        assert_eq!(out_dup_sl.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&out_dup_sl.stderr).is_empty(), "JSON mode early error must not leak stderr");

        // Deleted export reports `baseline.file` (ok.ibx.ts:2), NOT empty.ibx.ts:2!
        let out_del = Command::new(&ibex3c)
            .args(["--ibx", "--diagnostics-json", "--spec-lock"])
            .arg(&ok_f)
            .arg(&empty_f)
            .output()
            .unwrap();
        assert_eq!(out_del.status.code(), Some(1));
        let s_del = String::from_utf8_lossy(&out_del.stdout);
        assert!(s_del.contains("ok.ibx.ts"), "deleted export must cite baseline file: {s_del}");

        // Broken baseline puts structured parse diagnostic into top-level `diagnostics`!
        let out_bb = Command::new(&ibex3c)
            .args(["--ibx", "--diagnostics-json", "--spec-lock"])
            .arg(&bad_base)
            .arg(&ok_f)
            .output()
            .unwrap();
        assert_eq!(out_bb.status.code(), Some(2));
        let s_bb = String::from_utf8_lossy(&out_bb.stdout);
        assert!(s_bb.contains("IBX0001") && !s_bb.contains("\"diagnostics\":[]"), "baseline parse diag must be structured: {s_bb}");
    }
}
