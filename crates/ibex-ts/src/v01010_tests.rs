//! W1 regression suite for Ibex TS v0.10.10.
//!
//! Covers every remaining Critical/High/Medium soundness, parity, witness-honesty,
//! and ergonomic finding from the v0.10.9 5-seat panel.

use std::process::Command;

use crate::repair_packet::RepairClass;
use crate::{
    CEmitOptions, ContractMode, JsEmitOptions, check_and_certify, check_and_certify_with_report,
    compile_c_to_binary, emit_c, emit_js,
};

fn unique_tmp(tag: &str) -> std::path::PathBuf {
    static COUNTER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    std::env::temp_dir().join(format!("ibx_v01010_{tag}_{}_{n}", std::process::id()))
}

#[test]
fn v01010_restrict_global_alias_looplet_and_trap_atomic_closure() {
    // 1. Seat 2 #1 & Seat 5 #1 (CRITICAL): Per-buffer `restrict_bufs` + alias-branch gating under
    //    `ContractMode::Boundary` (`allow_unchecked() == true`!).
    let mixed_loop = r#"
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
    let cm_ml = check_and_certify("mixed_loop.ibx.ts", mixed_loop, false).unwrap();
    let c_ml = emit_c(
        &cm_ml.module,
        &CEmitOptions {
            emit_main: false,
            contracts: ContractMode::Boundary,
            ..Default::default()
        },
    );
    // `dst` is `l_0` (passed to `peek0(dst)` -> NOT restrict); `src` is `l_1` (hoisted-only -> restrict ok!).
    assert!(
        !c_ml.contains("restrict ibx_t_p_0 = l_0.ptr;")
            && !c_ml.contains("restrict ibx_t_p_1 = l_0.ptr;"),
        "dst (`l_0`) passed to `peek0(dst)` MUST NOT get C11 `restrict` under Boundary:\n{c_ml}"
    );
    assert!(
        c_ml.contains("= l_0.ptr;") && c_ml.contains("* restrict ibx_t_p_"),
        "expected non-restrict l_0 and restrict l_1 under Boundary:\n{c_ml}"
    );

    // Non-exported helper with empty `restrict_bufs` and non-empty `alias_guard_pairs`:
    // MUST emit ZERO `restrict` even when `bounds_eliminated && allow_unchecked()`.
    let unguarded_alias_restrict = r#"
function peek0(a: In<Int32Array>): i32 { return a.length > 0 ? a[0] : 0; }
function helper(dst: InOut<Int32Array>, src: In<Int32Array>): i32 {
  let s: i32 = 0;
  for (let i: i32 = 0; i < 4; i++) {
    dst[i] = src[i];
    s = (s + peek0(dst) + peek0(src)) | 0;
  }
  return s;
}
export function top(a: InOut<Int32Array>, b: In<Int32Array>): i32 {
  requires(a.length >= 4 && b.length >= 4);
  return helper(a, b);
}
"#;
    let cm_uar = check_and_certify("unguarded_restrict.ibx.ts", unguarded_alias_restrict, false).unwrap();
    let c_uar = emit_c(
        &cm_uar.module,
        &CEmitOptions {
            emit_main: false,
            contracts: ContractMode::Boundary,
            ..Default::default()
        },
    );
    assert!(
        !c_uar.contains("restrict"),
        "loop with empty restrict_bufs MUST emit zero C11 `restrict`:\n{c_uar}"
    );

    // Nested `ForCounted` re-hoisting outer `dst` MUST suppress `restrict` on outer `dst`!
    let nested_rehoist = r#"
export function nestedRehoist(dst: InOut<Int32Array>): void {
  requires(dst.length >= 4);
  for (let i: i32 = 0; i < 4; i++) {
    dst[i] = i;
    for (let j: i32 = 0; j < 4; j++) {
      dst[j] = (dst[j] + 1) | 0;
    }
  }
}
"#;
    let cm_nr = check_and_certify("nested_rehoist.ibx.ts", nested_rehoist, false).unwrap();
    let c_nr = emit_c(
        &cm_nr.module,
        &CEmitOptions {
            emit_main: false,
            contracts: ContractMode::Boundary,
            ..Default::default()
        },
    );
    // Outer loop hoists `ibx_t_p_0 = l_0.ptr;` before inner loop `ibx_t_p_1 = l_0.ptr;`.
    assert!(
        !c_nr.contains("restrict ibx_t_p_0 = l_0.ptr;"),
        "outer loop MUST NOT put `restrict` on buffer re-hoisted by inner loop:\n{c_nr}"
    );

    // 2. Seat 2 #2 (CRITICAL): Global-to-global readonly & alias propagation!
    let glob_ro_alias = r#"
const T = i32Table([1, 2, 3, 4]);
let G = T;
export function bad(): void { G[0] = 99; }
"#;
    let err_gro = check_and_certify("glob_ro.ibx.ts", glob_ro_alias, false)
        .expect_err("mutating `let G = constTable` MUST fail IBX1040");
    assert!(err_gro.iter().any(|d| d.code == "IBX1040"), "{err_gro:?}");

    let glob_ro_sub = r#"
const T = i32Table([1, 2, 3, 4]);
let G = T.subarray(0, 2);
export function bad(): void { G[0] = 99; }
"#;
    let err_grs = check_and_certify("glob_ro_sub.ibx.ts", glob_ro_sub, false)
        .expect_err("mutating `let G = constTable.subarray(...)` MUST fail IBX1040");
    assert!(err_grs.iter().any(|d| d.code == "IBX1040"), "{err_grs:?}");

    let glob_mut_alias_call = r#"
let G = new Int32Array(8);
let G2 = G;
function bad(a: Out<Int32Array>, b: In<Int32Array>): void {
  requires(a.length >= 1 && b.length >= 1);
  a[0] = (b[0] + 1) | 0;
}
export function top(): void { bad(G, G2); }
"#;
    let err_gmac = check_and_certify("glob_mut_call.ibx.ts", glob_mut_alias_call, false)
        .expect_err("passing aliased mutable globals (G, G2) MUST fail IBX2010");
    assert!(err_gmac.iter().any(|d| d.code == "IBX2010"), "{err_gmac:?}");

    let glob_mut_alias_write = r#"
let G = new Int32Array(8);
let G2 = G;
export function top(): void { G[0] = 1; G2[0] = 2; }
"#;
    let err_gmaw = check_and_certify("glob_mut_write.ibx.ts", glob_mut_alias_write, false)
        .expect_err("writing both G and G2 = G MUST fail IBX2010");
    assert!(err_gmaw.iter().any(|d| d.code == "IBX2010"), "{err_gmaw:?}");

    // 3. Seat 2 #3 (HIGH): Loop-local `const b = a;` MUST NOT be hoisted before its declaration!
    let loop_let_buf = r#"
export function sumLoopLet(a: In<Int32Array>): i32 {
  requires(a.length >= 4);
  let s: i32 = 0;
  for (let i: i32 = 0; i < 4; i++) {
    const b = a;
    s = (s + b[i]) | 0;
  }
  return s;
}
function benchMain(): i32 {
  const a = new Int32Array(4);
  a[0] = 1; a[1] = 2; a[2] = 3; a[3] = 4;
  return sumLoopLet(a);
}
"#;
    let cm_ll = check_and_certify("loop_let.ibx.ts", loop_let_buf, false).unwrap();
    let c_ll = emit_c(&cm_ll.module, &CEmitOptions { ubsan: true, ..Default::default() });
    let bin_ll = unique_tmp("loop_let_bin");
    compile_c_to_binary(&c_ll, &bin_ll, &CEmitOptions { ubsan: true, ..Default::default() })
        .expect("loop-local `const b = a` MUST compile cleanly under clang -Werror");
    let nat_ll = Command::new(&bin_ll).output().expect("run loop_let_bin");
    let _ = std::fs::remove_file(&bin_ll);
    assert!(nat_ll.status.success(), "native loop_let failed: {:?}", nat_ll);
    assert_eq!(String::from_utf8_lossy(&nat_ll.stdout).trim(), "OK 10");

    let js_ll = emit_js(
        &cm_ll.module,
        &JsEmitOptions { esm_exports: false, emit_runner: true, ..Default::default() },
    );
    let js_ll_path = unique_tmp("loop_let.mjs");
    std::fs::write(&js_ll_path, &js_ll).unwrap();
    let node_ll = Command::new("node").arg(&js_ll_path).output().expect("run node loop_let");
    let _ = std::fs::remove_file(&js_ll_path);
    assert!(node_ll.status.success(), "node loop_let failed: {:?}", node_ll);
    assert_eq!(String::from_utf8_lossy(&node_ll.stdout).trim(), "OK 10");

    // 4. Seat 1 R2 (MEDIUM): Exported fn writing private mutable global + distinct `Out` param
    //    MUST NOT falsely fail IBX2010 when never called with `G`, while calling `bad(G)` STILL fails!
    let ok_glob_param = r#"
let G = new Int32Array(4);
export function ok(out: Out<Int32Array>): void {
  requires(out.length >= 1);
  G[0] = 5;
  out[0] = 1;
}
"#;
    check_and_certify("ok_glob_param.ibx.ts", ok_glob_param, false)
        .expect("exported fn writing private global G and Out param MUST pass");

    let bad_glob_param = r#"
let G = new Int32Array(4);
export function bad(out: Out<Int32Array>): void {
  requires(out.length >= 1);
  G[0] = 5;
  out[0] = 1;
}
export function caller(): void { bad(G); }
"#;
    let err_bgp = check_and_certify("bad_glob_param.ibx.ts", bad_glob_param, false)
        .expect_err("calling exported fn with G when it writes G and out MUST fail IBX2010");
    assert!(err_bgp.iter().any(|d| d.code == "IBX2010"), "{err_bgp:?}");

    // 5. Seat 2 #4 & Seat 5 #2, #3 (HIGH): All 4 remaining `no-trap` / `trap-atomic` escapes!
    let export_alias_notrap = r#"
export function f(a: Out<Int32Array>, b: In<Int32Array>): void {
  certify("no-trap");
  requires(a.length >= 1 && b.length >= 1);
  a[0] = b[0];
}
export function g(out: InOut<Int32Array>): void {
  certify("no-trap");
  requires(out.length >= 1);
  f(out, out);
}
"#;
    let err_ean = check_and_certify("export_alias_notrap.ibx.ts", export_alias_notrap, false)
        .expect_err("calling exported f(out, out) under no-trap MUST fail IBX2013");
    assert!(err_ean.iter().any(|d| d.code == "IBX2013"), "{err_ean:?}");

    let export_alias_ok = r#"
export function f(a: Out<Int32Array>, b: In<Int32Array>): void {
  certify("no-trap");
  requires(a.length >= 1 && b.length >= 1);
  a[0] = b[0];
}
export function g(out: Out<Int32Array>, src: In<Int32Array>): void {
  certify("no-trap");
  requires(out.length >= 1 && src.length >= 1);
  f(out, src);
}
"#;
    check_and_certify("export_alias_ok.ibx.ts", export_alias_ok, false)
        .expect("calling exported f(out, src) with disjoint params MUST pass no-trap");

    let atomic_escapes = [
        (
            "export_alias_after_write",
            r#"
export function f(a: Out<Int32Array>, b: In<Int32Array>): void {
  requires(a.length >= 1 && b.length >= 1);
  a[0] = b[0];
}
export function g(out: InOut<Int32Array>): void {
  certify("trap-atomic");
  requires(out.length >= 1);
  out[0] = 42;
  f(out, out);
}
"#,
        ),
        (
            "unproved_call_requires_after_write",
            r#"
function helper(x: i32): i32 {
  requires(x > 0);
  return idiv(100, x);
}
export function k3(out: Out<Int32Array>, x: i32): i32 {
  certify("trap-atomic");
  requires(out.length >= 1);
  out[0] = 42;
  return helper(x);
}
"#,
        ),
        (
            "transitive_global_write_then_trap",
            r#"
let G = new Int32Array(4);
function writeG(): void { G[0] = 1; }
export function k4(x: i32): i32 {
  certify("trap-atomic");
  writeG();
  return idiv(10, x);
}
"#,
        ),
        (
            "fail_arg_non_atomic",
            r#"
function both(out: Out<Int32Array>, x: i32): i32 {
  requires(out.length >= 1);
  out[0] = 42;
  return idiv(10, x);
}
export function k5(out: Out<Int32Array>, x: i32): i32 {
  certify("trap-atomic");
  requires(out.length >= 1);
  fail(both(out, x), "boom");
}
"#,
        ),
        (
            "unproved_ensures_after_write",
            r#"
export function k6(out: Out<Int32Array>, x: i32): i32 {
  certify("trap-atomic");
  requires(out.length >= 1);
  ensures(result > 0);
  out[0] = 42;
  return x;
}
"#,
        ),
        (
            "unproved_decreases_after_write",
            r#"
export function k7(out: Out<Int32Array>, n: i32): i32 {
  certify("trap-atomic");
  requires(out.length >= 1 && n >= 0);
  out[0] = 42;
  let i: i32 = 0;
  while (i < n) {
    decreases(i);
    i = (i + 1) | 0;
  }
  return i;
}
"#,
        ),
    ];
    for (tag, src) in atomic_escapes {
        let err = check_and_certify(&format!("{tag}.ibx.ts"), src, false)
            .expect_err(&format!("trap-atomic case `{tag}` MUST fail IBX2011"));
        assert!(
            err.iter().any(|d| d.code == "IBX2011"),
            "case `{tag}` expected IBX2011, got: {err:?}"
        );
    }

    let unproved_ensures_notrap = r#"
export function badEns(x: i32): i32 {
  certify("no-trap");
  ensures(result > 0);
  return x;
}
"#;
    let err_uen = check_and_certify("unproved_ens_notrap.ibx.ts", unproved_ensures_notrap, false)
        .expect_err("unproved ensures under no-trap MUST fail IBX2013");
    assert!(err_uen.iter().any(|d| d.code == "IBX2013"), "{err_uen:?}");
}

#[test]
fn v01010_js_nonfinite_table_opaque_whitelist_and_clamp_neg_bounds() {
    // 6. Seat 3 #1 (MEDIUM): `f64Table([1e400, -1e400])` MUST emit `Infinity`/`-Infinity` in JS (never `inf`)!
    let inf_tbl = r#"
const T = f64Table([1e400, -1e400, 1.5]);
export function readInf(i: i32): f64 {
  requires(i >= 0 && i < 3);
  return T[i];
}
function benchMain(): i32 {
  const a = readInf(0);
  const b = readInf(1);
  return (a > 1e300 && b < -1e300) ? 1 : 0;
}
"#;
    let cm_inf = check_and_certify("inf_tbl.ibx.ts", inf_tbl, false).unwrap();
    let js_inf = emit_js(
        &cm_inf.module,
        &JsEmitOptions { esm_exports: false, emit_runner: true, ..Default::default() },
    );
    assert!(
        js_inf.contains("Infinity") && js_inf.contains("-Infinity") && !js_inf.contains("[inf"),
        "JS const table must format non-finite floats as Infinity/-Infinity:\n{js_inf}"
    );
    let js_path = unique_tmp("inf_tbl.mjs");
    std::fs::write(&js_path, &js_inf).unwrap();
    let node_out = Command::new("node").arg(&js_path).output().expect("run node inf_tbl");
    let _ = std::fs::remove_file(&js_path);
    assert!(
        node_out.status.success(),
        "node inf_tbl failed: {}",
        String::from_utf8_lossy(&node_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&node_out.stdout).trim(), "OK 1");

    // 7. Seat 1 R1 & Seat 4 #2 (MEDIUM): Strict DBM-exact whitelist downgrades opaque
    //    `Math.imul` / `Call` / `assert` packets to `AbstractCounterexample`, AND `invariant`
    //    packets NEVER suggest `add_guard`!
    let opaque_assert = r#"
export function sqAssert(x: i32): i32 {
  requires(x >= -100 && x <= 100);
  const sq: i32 = Math.imul(x, x);
  assert(sq >= 0);
  return sq;
}
"#;
    let cm_oa = check_and_certify_with_report("opaque_assert.ibx.ts", opaque_assert, false).unwrap();
    let pkt_oa = cm_oa
        .report
        .repair_packets
        .iter()
        .find(|p| p.kind == "assert")
        .expect("expected assert repair packet");
    assert_eq!(
        pkt_oa.classification,
        RepairClass::AbstractCounterexample,
        "Math.imul assignment must downgrade unproved assert to AbstractCounterexample: {pkt_oa:?}"
    );

    let inv_no_guard = r#"
export function badInv(n: i32): i32 {
  requires(n >= 0 && n <= 10);
  let i: i32 = 0;
  let k: i32 = 0;
  while (i < n) {
    invariant(k >= 1);
    decreases(n - i);
    i = (i + 1) | 0;
  }
  return k;
}
"#;
    let cm_ing = check_and_certify_with_report("inv_no_guard.ibx.ts", inv_no_guard, false).unwrap();
    let pkt_ing = cm_ing
        .report
        .repair_packets
        .iter()
        .find(|p| p.kind == "invariant")
        .expect("expected invariant packet");
    assert!(
        pkt_ing.suggested_patches.iter().all(|p| p.edit_class != "add_guard"),
        "invariant packet must NEVER suggest `add_guard`: {:?}",
        pkt_ing.suggested_patches
    );

    // 8. Negative literals in `clamp` `lo`/`hi` for `u32` produce clean `IBX1003` blaming negative literal!
    let clamp_neg_bounds = r#"
export function f(x: u32): u32 { return clamp(x, -1, u32(10)); }
export function g(x: u32): u32 { return clamp(x, u32(0), -5); }
"#;
    let err_cn = check_and_certify("clamp_neg_bounds.ibx.ts", clamp_neg_bounds, false)
        .expect_err("negative literal bounds in u32 clamp must fail IBX1003");
    assert!(
        err_cn.iter().filter(|d| d.code == "IBX1003" && d.message.contains("negative literal")).count() == 2,
        "expected 2 negative-literal IBX1003 errors: {err_cn:?}"
    );
}

#[test]
fn v01011_return_readonly_lineage_opacity_casts_and_c11_werror() {
    // 1. Seat 1 N-A (CRITICAL): Returning a const table (directly, via subarray, multi-hop, or
    //    param passthrough) and passing it to a mutating callee MUST fail `IBX1040`!
    let ret_ro_cases = [
        (
            "direct_ret_const_table",
            r#"
const T = i32Table([1, 2, 3, 4]);
function get(): Int32Array { return T; }
function wr(o: InOut<Int32Array>): void { requires(o.length >= 1); o[0] = 99; }
export function bad(): i32 { wr(get()); return T[0]; }
"#,
        ),
        (
            "subarray_ret_const_table",
            r#"
const T = i32Table([1, 2, 3, 4]);
function get(): Int32Array { return T.subarray(0, 2); }
function wr(o: InOut<Int32Array>): void { requires(o.length >= 1); o[0] = 99; }
export function bad(): i32 { const h = get(); wr(h); return T[0]; }
"#,
        ),
        (
            "two_hop_ret_const_table",
            r#"
const T = i32Table([1, 2, 3, 4]);
function g1(): Int32Array { return T; }
function g2(): Int32Array { return g1(); }
function wr(o: InOut<Int32Array>): void { requires(o.length >= 1); o[0] = 99; }
export function bad(): i32 { wr(g2()); return T[0]; }
"#,
        ),
        (
            "param_passthrough_ro",
            r#"
const T = i32Table([1, 2, 3, 4]);
function id(a: In<Int32Array>): Int32Array { return a; }
function wr(o: InOut<Int32Array>): void { requires(o.length >= 1); o[0] = 99; }
export function bad(): i32 { wr(id(T)); return T[0]; }
"#,
        ),
    ];
    for (tag, src) in ret_ro_cases {
        let err = check_and_certify(&format!("{tag}.ibx.ts"), src, false)
            .expect_err(&format!("readonly return case `{tag}` MUST fail IBX1040"));
        assert!(
            err.iter().any(|d| d.code == "IBX1040"),
            "case `{tag}` expected IBX1040, got: {err:?}"
        );
    }

    // Returned mutable global aliases itself at call sites -> IBX2010!
    let ret_mglob_alias = r#"
let G = new Int32Array(4);
function getG(): Int32Array { return G; }
function bad2(a: Out<Int32Array>, b: In<Int32Array>): void {
  requires(a.length >= 1 && b.length >= 1);
  a[0] = b[0];
}
export function top(): void { bad2(getG(), G); }
"#;
    let err_rma = check_and_certify("ret_mglob_alias.ibx.ts", ret_mglob_alias, false)
        .expect_err("passing (getG(), G) MUST fail IBX2010");
    assert!(err_rma.iter().any(|d| d.code == "IBX2010"), "{err_rma:?}");

    // Positive control: freshly allocated buffer returned by helper IS writable!
    let ret_fresh_ok = r#"
function makeFresh(): Int32Array { return new Int32Array(4); }
function wr(o: InOut<Int32Array>): void { requires(o.length >= 1); o[0] = 99; }
function benchMain(): i32 {
  const b = makeFresh();
  wr(b);
  return b[0];
}
"#;
    check_and_certify("ret_fresh_ok.ibx.ts", ret_fresh_ok, false)
        .expect("freshly allocated buffer returned by helper must remain writable");

    // 2. Seat 1 R1 (MEDIUM): `SwitchInt` non-DBM scrutinee, `f64 | 0`, and `u32` wrapping casts
    //    MUST downgrade non-refuted packets to `AbstractCounterexample`!
    let opacity_cases = [
        (
            "switch_bitand_scrutinee",
            r#"
export function sw(x: i32): i32 {
  requires(x >= 0 && x <= 10);
  ensures((r) => r >= 0);
  switch (x & 7) {
    case 3: return -1;
    default: return 0;
  }
}
"#,
        ),
        (
            "f64_to_i32_bitor",
            r#"
export function fcast(x: i32): i32 {
  requires(x >= 0 && x <= 1000);
  ensures((r) => r < 2000);
  const z: f64 = f64(x) * 3.0;
  const w: i32 = z | 0;
  return w;
}
"#,
        ),
        (
            "u32_wrap_cast",
            r#"
export function uwrap(x: i32): i32 {
  requires(x >= -10 && x <= 10);
  ensures((r) => r >= 0);
  const z: u32 = x >>> 0;
  if (z > u32(100)) return -1;
  return 1;
}
"#,
        ),
    ];
    for (tag, src) in opacity_cases {
        let cm = check_and_certify_with_report(&format!("{tag}.ibx.ts"), src, false).unwrap();
        let pkt = cm
            .report
            .repair_packets
            .iter()
            .find(|p| p.kind == "ensures")
            .unwrap_or_else(|| panic!("expected ensures packet for {tag}"));
        assert_eq!(
            pkt.classification,
            RepairClass::AbstractCounterexample,
            "case `{tag}` must NOT claim ReachableCounterexample: {pkt:?}"
        );
    }

    // 3. Seat 3 #2 (LOW-MED): Default `ContractMode::Erase` C11 (with hoisted loops & default main)
    //    MUST compile cleanly under `clang -std=c11 -Wall -Wextra -Werror -Wdouble-promotion`!
    let werror_src = r#"
export function copyN(dst: Out<Int32Array>, src: In<Int32Array>): void {
  requires(dst.length >= 4 && src.length >= 4);
  for (let i: i32 = 0; i < 4; i++) {
    dst[i] = src[i];
  }
}
"#;
    let cm_we = check_and_certify("werror_erase.ibx.ts", werror_src, false).unwrap();
    let c_we = emit_c(&cm_we.module, &CEmitOptions::default());
    let c_path = unique_tmp("werror_erase").with_extension("c");
    let bin_path = unique_tmp("werror_erase").with_extension("bin");
    std::fs::write(&c_path, &c_we).unwrap();
    let cc = Command::new("clang")
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-Wdouble-promotion", "-O2"])
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path)
        .arg("-lm")
        .output()
        .expect("run clang -Wall -Wextra -Werror");
    let _ = std::fs::remove_file(&c_path);
    let _ = std::fs::remove_file(&bin_path);
    assert!(
        cc.status.success(),
        "default erase-mode C11 MUST pass clang -Wall -Wextra -Werror -Wdouble-promotion:\n{}\n{c_we}",
        String::from_utf8_lossy(&cc.stderr)
    );
}
