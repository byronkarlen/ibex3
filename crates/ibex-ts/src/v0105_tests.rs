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
    let out = Command::new(&bin_path).output().expect("run c bin");
    assert!(
        out.status.success(),
        "ASan/UBSan binary `{stem}` failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_owned()
}

fn find_tsc_bin() -> Option<PathBuf> {
    let candidates = [
        PathBuf::from("/Users/ccheever/projects/exact-release/node_modules/.bin/tsc"),
        PathBuf::from("node_modules/.bin/tsc"),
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

    // 4. Seat 1: trivially-false `ensures` refuted statically with `IBX3004`!
    let false_ens = r#"
export function badEns(x: i32): i32 {
  ensures((r) => r > x);
  return x;
}
"#;
    let err_ens = check_and_certify("false_ens.ibx.ts", false_ens, false)
        .expect_err("trivially false ensures must be refuted with IBX3004");
    assert!(err_ens.iter().any(|d| d.code == "IBX3004"), "{err_ens:?}");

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

/// Deterministic randomized differential soundness fuzzer over `switch`/`break`, `u32`/`i32` casts,
/// short-circuit `&&` havoc, and global/param/loop `ValueArray` mutations (Seats 2 & 5 v1.0 goal).
#[test]
fn v0105_differential_soundness_fuzzer() {
    let dir = temp_dir("sound_fuzz");
    let mut seed: u64 = 0x1BE5_0105_CAFE_BABEu64;
    let mut next_u64 = || -> u64 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };

    let mut programs: Vec<(String, String)> = Vec::new();
    for idx in 0..36usize {
        let mode = idx % 4;
        let r = next_u64();
        let src = match mode {
            0 => {
                // Switch + conditional break + linear sum index
                let use_guard = (r & 1) == 0;
                let guard_str = if use_guard {
                    "if (((a + b) | 0) >= buf.length) return 0;"
                } else {
                    "if (((a + b) | 0) >= buf.length) break;"
                };
                format!(
                    r#"
export function f{idx}(buf: Int32Array, k: i32, a: i32, b: i32): i32 {{
  certify("no-trap");
  requires(a >= 0 && b >= 0 && a <= 64 && b <= 64);
  switch (k) {{
    case 0:
      {guard_str}
      return 1;
    default:
      return 2;
  }}
  return buf[(a + b) | 0];
}}
"#
                )
            }
            1 => {
                // u32 arithmetic | i32(0) into idiv / Ranged
                let hi_a: u32 = if (r & 1) == 0 { 1000 } else { 2147483648 };
                let lo_a: u32 = if hi_a > 1000 { 2147483647 } else { 0 };
                let hi_b: u32 = (r % 5) as u32 + 1;
                format!(
                    r#"
export function f{idx}(a: u32, b: u32): i32 {{
  certify("no-trap");
  requires(a >= u32({lo_a}) && a <= u32({hi_a}) && b <= u32({hi_b}));
  const x: i32 = (a + b) | i32(0);
  return idiv(x, -1);
}}
"#
                )
            }
            2 => {
                // Short-circuit && with VA mutation
                let op = if (r & 1) == 0 { "a.clear();" } else { "if (a.length > 0) a.pop();" };
                let safe_div = if ((r >> 1) & 1) == 0 { "a.length + 1" } else { "a.length" };
                format!(
                    r#"
type Pt = Value<{{ readonly x: i32 }}>;
function mutA(a: ValueArray<Pt>): i32 {{ {op} return 0; }}
function f{idx}(a: ValueArray<Pt>): i32 {{
  certify("no-trap");
  if (a.length > 0 && mutA(a) === 0 && a.length === 0) {{
    return idiv(10, ({safe_div}) | 0);
  }}
  return 0;
}}
"#
                )
            }
            _ => {
                // Param-vs-global VA aliasing in loop / branch
                let mut_kind = match r % 3 {
                    0 => "p.clear();",
                    1 => "if (p.length > 0) p.pop();",
                    _ => "G.clear();",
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
    if (i < G.length) {{
      s = (s + G.get(i).x) | 0;
    }}
  }}
  return s;
}}
"#
                )
            }
        };
        programs.push((format!("f{idx}"), src));
    }

    let mut certified_count = 0usize;
    let mut rejected_count = 0usize;
    let mut node_checks = String::new();
    for (fname, src) in &programs {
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
                let mode = fname[1..].parse::<usize>().unwrap() % 4;
                let call = match mode {
                    0 => format!("mod.{fname}(new Int32Array([1,2,3]), 0, 5, 5); mod.{fname}(new Int32Array([1,2,3]), 0, 1, 1);"),
                    1 => format!("mod.{fname}(0, 1); mod.{fname}(1000, 1);"),
                    2 => format!("const va = [{{x:1}}]; mod.{fname}(va);"),
                    _ => format!("mod.G.push({{x:1}}); mod.G.push({{x:2}}); mod.{fname}(mod.G);"),
                };
                let wrapper = format!(
                    "(() => {{\n{js}\nreturn {{ {fname}, G: typeof G !== 'undefined' ? G : undefined }};\n}})()"
                );
                node_checks.push_str(&format!("{{ const mod = {wrapper}; {call} }}\n"));
            }
            Err(_) => {
                rejected_count += 1;
            }
        }
    }

    assert!(certified_count > 0 && rejected_count > 0, "fuzzer must exercise both certified ({certified_count}) and rejected ({rejected_count}) shapes");
    let fuzz_js = dir.join("sound_fuzz_run.mjs");
    std::fs::write(&fuzz_js, format!("{node_checks}console.log('FUZZ_OK');\n")).unwrap();
    let out = Command::new("node").arg(&fuzz_js).output().unwrap();
    assert!(
        out.status.success() && String::from_utf8_lossy(&out.stdout).trim() == "FUZZ_OK",
        "CERTIFIED no-trap program trapped at runtime (SOUNDNESS BUG)!\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}
