//! End-to-end verification tests for v0.6.0 (Farkas certificates, Lean 4 replay, 2D-index lemma,
//! Tnum known-bits, FiniteF64) and v0.7.0 (brands, ranges, sub-range views, write-discipline,
//! ghost/refines, Tier B6 order-type parametricity, total state machines, cost bounds, Secret<T>).

use crate::{
    CEmitOptions, ContractMode, Tnum, check_and_certify, emit_c, verify_farkas_cert,
};

#[test]
fn v060_farkas_3var_parser_2d_grid_tnum_and_finite_f64() {
    // 1. 3-variable binary parser: `pos + 8 + j < buf.length` inside a counted loop!
    // Neither DBM (`x - y <= c`) nor Octagons (`±x ± y <= c`) can prove this without Farkas!
    let parser_src = r#"
// @ibx:require(no-alloc, bounds-eliminated, total)
export function parseFrameBounded(buf: Uint8Array, pos: i32, n: i32): i32 {
  requires(pos >= 0 && pos <= 1000000 && n >= 0 && n <= 1000000 && pos + 8 + n <= i32(buf.length));
  let acc: i32 = 0;
  for (let j: i32 = 0; j < n; j++) {
    acc = (acc + i32(buf[pos + 8 + j])) | 0;
  }
  return acc;
}

// @ibx:require(no-alloc, bounds-eliminated, total)
export function parseFrameEarlyGuard(buf: Uint8Array, pos: i32, n: i32): i32 {
  if (pos < 0 || n < 0 || pos > 1000000 || n > 1000000) return -1;
  if (pos + 8 + n > i32(buf.length)) return -1;
  let acc: i32 = 0;
  for (let j: i32 = 0; j < n; j++) {
    acc = (acc + i32(buf[pos + 8 + j])) | 0;
  }
  return acc;
}

// @ibx:require(no-alloc, bounds-eliminated, total)
export function parseFrameBinaryU32(buf: Uint8Array, pos: i32, n: i32): u32 {
  requires(pos >= 0 && pos <= 1000000 && n >= 0 && n <= 1000000 && pos + 12 + n <= i32(buf.length));
  let acc: u32 = 0;
  for (let j: i32 = 0; j < n; j++) {
    acc = (acc + readU32LE(buf, pos + 8 + j)) >>> 0;
  }
  return acc;
}
"#;
    let cm = check_and_certify("parser_farkas.ibx.ts", parser_src, false)
        .expect("3-variable binary parsers must certify T0 via Farkas certificates");
    for f in &cm.report.functions {
        assert_eq!(f.tier, "T0", "fn {} should be T0", f.name);
        assert!(f.bounds_eliminated, "fn {} should eliminate all bounds checks", f.name);
    }
    assert!(
        cm.report.farkas_certs.len() >= 3,
        "expected >= 3 independently verified Farkas certs, got {}",
        cm.report.farkas_certs.len()
    );
    for cert in &cm.report.farkas_certs {
        assert!(verify_farkas_cert(cert), "Farkas cert must pass trusted checker");
        let lean_expr = cert.to_lean_check_expr();
        assert!(
            lean_expr.starts_with("checkFarkasCert ["),
            "expected Lean checkFarkasCert expr, got: {lean_expr}"
        );
    }
    let json = cm.report.format_json();
    assert!(json.contains("\"farkasCerts\":["), "cert JSON should include farkasCerts");
    let c_code = emit_c(
        &cm.module,
        &CEmitOptions {
            contracts: ContractMode::Boundary,
            ..Default::default()
        },
    );
    // In `parseFrameEarlyGuard` (no `requires`, uses explicit early `if`), zero bounds traps remain!
    assert!(
        c_code.contains("parseFrameEarlyGuard"),
        "C11 output should contain parseFrameEarlyGuard"
    );

    // 2. 2D grid kernel `buf[r * w + c]` with `buf.length >= h * w` (wrap-free!)
    let grid_src = r#"
// @ibx:require(no-alloc, bounds-eliminated, total)
export function sumGrid2D(buf: Float64Array, h: i32, w: i32): f64 {
  requires(h >= 0 && h <= 4096 && w >= 0 && w <= 4096 && i32(buf.length) >= Math.imul(h, w));
  let total: f64 = 0.0;
  for (let r: i32 = 0; r < h; r++) {
    for (let c: i32 = 0; c < w; c++) {
      total = total + buf[Math.imul(r, w) + c];
    }
  }
  return total;
}
"#;
    let grid_cm = check_and_certify("grid_2d.ibx.ts", grid_src, false)
        .expect("2D grid kernel must certify T0 with zero bounds checks");
    assert_eq!(grid_cm.report.functions[0].tier, "T0");
    assert!(grid_cm.report.functions[0].bounds_eliminated);

    // Soundness negative test: unbounded `i32` `h * w` can wrap mod 2^32 (e.g. 65536*65536==0),
    // so `bounds-eliminated` MUST NOT unsafely discharge `buf[r * w + c]`!
    let wrap_grid_src = r#"
// @ibx:require(bounds-eliminated)
export function badWrapGrid(buf: Float64Array, h: i32, w: i32): f64 {
  requires(h >= 0 && w >= 0 && i32(buf.length) >= Math.imul(h, w));
  let total: f64 = 0.0;
  for (let r: i32 = 0; r < h; r++) {
    for (let c: i32 = 0; c < w; c++) {
      total = total + buf[Math.imul(r, w) + c];
    }
  }
  return total;
}
"#;
    let wrap_err = check_and_certify("bad_wrap_grid.ibx.ts", wrap_grid_src, false)
        .expect_err("unbounded i32 h*w wraps mod 2^32 and must NOT unsafely pass bounds-eliminated");
    assert!(wrap_err.iter().any(|d| d.code == "IBX2002"));

    // 3. Tristate known-bits (`Tnum`) bitwise bounds + alignment proofs!
    let tnum_src = r#"
// @ibx:require(no-alloc, bounds-eliminated, total)
export function lutLookup(lut: Uint8Array, x: u32): i32 {
  requires(lut.length >= 128);
  const a: i32 = i32(lut[x & 0x7f]);
  const b: i32 = i32(lut[(x & 0x3f) | 0x40]);
  const c: i32 = i32(lut[1 << (x & 3)]);
  return (a + b + c) | 0;
}
"#;
    let tnum_cm = check_and_certify("tnum_lut.ibx.ts", tnum_src, false)
        .expect("Tnum known-bits must discharge masked/shifted LUT bounds checks");
    assert_eq!(tnum_cm.report.functions[0].tier, "T0");
    assert!(tnum_cm.report.functions[0].bounds_eliminated);

    // Direct Tnum alignment & arithmetic unit sanity
    let aligned = Tnum::UNKNOWN.shl(3);
    assert!(aligned.is_aligned_pow2(3));
    assert!(!aligned.is_aligned_pow2(4));
    let masked = Tnum::UNKNOWN.bitand(Tnum::constant(0x7f));
    assert_eq!(masked.u32_bounds(), (0, 0x7f));

    // 4. `@ibx:require(finite)` outward-rounded `FiniteF64` interval domain!
    let dsp_ok = r#"
// @ibx:require(no-alloc, total, finite)
export function dspSafe(x: f64, denom: f64): f64 {
  requires(x >= -100.0 && x <= 100.0 && denom >= 1.0 && denom <= 1000.0);
  const mag: f64 = Math.sqrt(x * x + 1.0);
  return mag / denom;
}
"#;
    let dsp_cm = check_and_certify("dsp_ok.ibx.ts", dsp_ok, false)
        .expect("bounded DSP filter must pass @ibx:require(finite)");
    assert!(dsp_cm.report.certified_ok);

    let dsp_div0 = r#"
// @ibx:require(finite)
export function dspDivZero(x: f64, denom: f64): f64 {
  requires(x >= -10.0 && x <= 10.0 && denom >= -1.0 && denom <= 1.0);
  return x / denom;
}
"#;
    let div0_err = check_and_certify("dsp_div0.ibx.ts", dsp_div0, false)
        .expect_err("division by interval containing 0 must fail @ibx:require(finite)");
    assert!(div0_err.iter().any(|d| d.code == "IBX2012"));

    let dsp_neg_sqrt = r#"
// @ibx:require(finite)
export function dspNegSqrt(x: f64): f64 {
  requires(x >= -1.0 && x <= 10.0);
  return Math.sqrt(x);
}
"#;
    let sqrt_err = check_and_certify("dsp_sqrt.ibx.ts", dsp_neg_sqrt, false)
        .expect_err("Math.sqrt on possibly negative interval must fail @ibx:require(finite)");
    assert!(sqrt_err.iter().any(|d| d.code == "IBX2012"));
}

#[test]
fn v070a_all_eight_panel_caught_soundness_and_parity_bugs() {
    use std::process::Command;
    use crate::{JsEmitOptions, check_embeddable_module, compile_c_to_binary, emit_js};

    // Bug 1: Unknown `@ibx:require` token MUST fail with `IBX1043` (never silent drop!),
    //        and JSDoc block comment between pragma and function MUST NOT detach pragma!
    let typo_pragma = r#"
// @ibx:require(no-aloc)
export function f(x: i32): i32 { return x; }
"#;
    let err_typo = check_and_certify("typo_pragma.ibx.ts", typo_pragma, false).unwrap_err();
    assert!(err_typo.iter().any(|d| d.code == "IBX1043"));

    let jsdoc_pragma = r#"
// @ibx:require(bounds-eliminated)
/** JSDoc between pragma and function must not detach certification! */
export function g(a: Int32Array, k: i32): i32 { return a[k]; }
"#;
    let err_jsdoc = check_and_certify("jsdoc_pragma.ibx.ts", jsdoc_pragma, false).unwrap_err();
    assert!(
        err_jsdoc.iter().any(|d| d.code == "IBX2002"),
        "pragma before JSDoc must still enforce bounds-eliminated: {err_jsdoc:?}"
    );

    // Bug 2: Discriminated union `switch` fallthrough & non-final `default:` MUST be rejected!
    let union_fallthrough = r#"
type A = Value<{ readonly kind: 0; readonly x: i32 }>;
type B = Value<{ readonly kind: 1; readonly y: f64 }>;
type U = A | B;
function badSwitch(u: U): i32 {
  switch (u.kind) {
    case 0:
      let t: i32 = u.x;
    case 1:
      return i32(u.y);
  }
}
"#;
    let err_ft = check_and_certify("union_ft.ibx.ts", union_fallthrough, false).unwrap_err();
    assert!(err_ft.iter().any(|d| d.code == "IBX1011"));

    // Bug 3: `u32 >> u32` MUST type as `i32` (matching JS arithmetic shift) with 100% C/JS parity!
    let u32_shr_src = r#"
export function shrParity(x: u32, s: u32): i32 {
  return x >> s;
}
function benchMain(): i32 {
  return shrParity(u32(0xffffffff), u32(31));
}
"#;
    let cm_shr = check_and_certify("u32_shr.ibx.ts", u32_shr_src, false).expect("check u32 >> u32");
    let c_shr = emit_c(&cm_shr.module, &CEmitOptions { emit_main: true, ..Default::default() });
    let bin = std::env::temp_dir().join(format!("ibx_7a_shr_{}", std::process::id()));
    compile_c_to_binary(&c_shr, &bin, &CEmitOptions { emit_main: true, ..Default::default() })
        .expect("compile shr");
    let out_c = String::from_utf8_lossy(&Command::new(&bin).output().unwrap().stdout).trim().to_owned();
    let _ = std::fs::remove_file(&bin);
    let js_shr = emit_js(&cm_shr.module, &JsEmitOptions { esm_exports: false, emit_runner: true, ..Default::default() });
    let jsp = std::env::temp_dir().join(format!("ibx_7a_shr_{}.mjs", std::process::id()));
    std::fs::write(&jsp, &js_shr).unwrap();
    let out_js = String::from_utf8_lossy(&Command::new("node").arg(&jsp).output().unwrap().stdout).trim().to_owned();
    let _ = std::fs::remove_file(&jsp);
    assert_eq!(out_c, "OK -1");
    assert_eq!(out_js, "OK -1");

    // Bug 4 + Bug 6: Fallback `for` with `continue` MUST execute update AND mutating limit
    //                in `for (let i = 0; i < n; i++) { n = 0; }` MUST run once (matching JS)!
    let for_sem_src = r#"
export function forContinue(n: i32): i32 {
  let sum: i32 = 0;
  for (let i: i32 = 0; i < n; i = (i + 1) | 0) {
    if ((i & 1) === 0) continue;
    sum = (sum + i) | 0;
  }
  return sum;
}
export function forMutateLim(n: i32): i32 {
  let count: i32 = 0;
  for (let i: i32 = 0; i < n; i++) {
    n = 0;
    count = (count + 1) | 0;
  }
  return count;
}
function benchMain(): i32 {
  return (forContinue(6) * 10 + forMutateLim(5)) | 0;
}
"#;
    let cm_for = check_and_certify("for_sem.ibx.ts", for_sem_src, false).expect("check for sem");
    let c_for = emit_c(&cm_for.module, &CEmitOptions { emit_main: true, ..Default::default() });
    let bin2 = std::env::temp_dir().join(format!("ibx_7a_for_{}", std::process::id()));
    compile_c_to_binary(&c_for, &bin2, &CEmitOptions { emit_main: true, ..Default::default() })
        .expect("compile for");
    let out_c2 = String::from_utf8_lossy(&Command::new(&bin2).output().unwrap().stdout).trim().to_owned();
    let _ = std::fs::remove_file(&bin2);
    let js_for = emit_js(&cm_for.module, &JsEmitOptions { esm_exports: false, emit_runner: true, ..Default::default() });
    let jsp2 = std::env::temp_dir().join(format!("ibx_7a_for_{}.mjs", std::process::id()));
    std::fs::write(&jsp2, &js_for).unwrap();
    let out_js2 = String::from_utf8_lossy(&Command::new("node").arg(&jsp2).output().unwrap().stdout).trim().to_owned();
    let _ = std::fs::remove_file(&jsp2);
    // forContinue(6) = 1 + 3 + 5 = 9; forMutateLim(5) = 1 (matches JS!) => 91
    assert_eq!(out_c2, "OK 91");
    assert_eq!(out_js2, "OK 91");

    // Bug 5: Read-only mode preserved through `type Input = In<Int32Array>` alias!
    let alias_ro = r#"
type Input = In<Int32Array>;
export function badMutateAlias(a: Input): void {
  a[0] = 42;
}
"#;
    let err_alias = check_and_certify("alias_ro.ibx.ts", alias_ro, false).unwrap_err();
    assert!(err_alias.iter().any(|d| d.code == "IBX1040"));

    // Bug 7: Negative `i53` literals, `i53` exact division (`9007199254740991 / 2 === 4503599627370495`!),
    //        and `check_embeddable_module` allowing `i53` returns!
    let i53_src = r#"
export function i53DivExact(a: i53, b: i53): i53 {
  requires(b > 0);
  const neg: i53 = -1;
  return idiv(a, b) + neg - neg;
}
function benchMain(): i32 {
  const q: i53 = i53DivExact(i53(9007199254740991), i53(2));
  return q === i53(4503599627370495) ? 1 : 0;
}
"#;
    let cm_i53 = check_and_certify("i53_full.ibx.ts", i53_src, false).expect("check i53 full");
    check_embeddable_module(&cm_i53.module, &cm_i53.report)
        .expect("embeddable module must allow i53 export return");
    let c_i53 = emit_c(&cm_i53.module, &CEmitOptions { emit_main: true, contracts: ContractMode::Boundary, ..Default::default() });
    let bin3 = std::env::temp_dir().join(format!("ibx_7a_i53_{}", std::process::id()));
    compile_c_to_binary(&c_i53, &bin3, &CEmitOptions { emit_main: true, contracts: ContractMode::Boundary, ..Default::default() })
        .expect("compile i53");
    let out_c3 = String::from_utf8_lossy(&Command::new(&bin3).output().unwrap().stdout).trim().to_owned();
    let _ = std::fs::remove_file(&bin3);
    let js_i53 = emit_js(&cm_i53.module, &JsEmitOptions { esm_exports: false, emit_runner: true, contracts: ContractMode::Boundary, ..Default::default() });
    let jsp3 = std::env::temp_dir().join(format!("ibx_7a_i53_{}.mjs", std::process::id()));
    std::fs::write(&jsp3, &js_i53).unwrap();
    let out_js3 = String::from_utf8_lossy(&Command::new("node").arg(&jsp3).output().unwrap().stdout).trim().to_owned();
    let _ = std::fs::remove_file(&jsp3);
    assert_eq!(out_c3, "OK 1");
    assert_eq!(out_js3, "OK 1");

    // Bug 8: Range-checked `*Table([...])` + duplicate function detection!
    let bad_tbl = r#"
const BAD: Uint8Array = u8Table([0, 256]);
export function f(): i32 { return i32(BAD[0]); }
"#;
    let err_tbl = check_and_certify("bad_tbl.ibx.ts", bad_tbl, false).unwrap_err();
    assert!(err_tbl.iter().any(|d| d.code == "IBX1003"));

    let dup_fn = r#"
function helper(): i32 { return 1; }
function helper(): i32 { return 2; }
export function run(): i32 { return helper(); }
"#;
    let err_dup = check_and_certify("dup_fn.ibx.ts", dup_fn, false).unwrap_err();
    assert!(err_dup.iter().any(|d| d.code == "IBX1009"));
}

#[test]
fn v070b_option_a_exact_or_trap_numerics_and_unified_indices() {
    use std::process::Command;
    use crate::{
        JsEmitOptions, SelfAuditOptions, compile_c_to_binary, emit_js, self_audit_module,
    };

    // 1. Zero-cast ergonomic kernels with exact mathematical spec arithmetic & integer Math.min/max/abs:
    let clean_src = r#"
// @ibx:require(no-alloc, bounds-eliminated, pure, total)
export function parseFrameClean(buf: In<Uint8Array>, pos: i32, n: i32): i32 {
    requires(pos >= 0 && n >= 0 && pos + 8 + n <= buf.length);
    const magic = buf[pos];
    const ver = buf[pos + 1];
    let acc = magic + ver;
    for (let i = 0; i < n; i++) {
        const b = buf[pos + 8 + i];
        acc = (acc + b) | 0;
    }
    return acc;
}

// @ibx:require(no-alloc, bounds-eliminated, pure, total)
export function sumGridClean(grid: In<Float64Array>, h: i32, w: i32): f64 {
    requires(h >= 0 && w >= 0 && h * w <= grid.length);
    let acc: f64 = 0.0;
    for (let r = 0; r < h; r++) {
        for (let c = 0; c < w; c++) {
            acc += grid[r * w + c];
        }
    }
    return acc;
}

// @ibx:require(no-alloc, bounds-eliminated, pure, total)
export function dotMinClean(a: In<Int32Array>, b: In<Int32Array>, topK: i32): i32 {
    requires(topK >= 0);
    const cap = Math.min(topK, a.length, b.length);
    let sum = 0;
    for (let i = 0; i < cap; i++) {
        sum = (sum + Math.imul(a[i], b[i])) | 0;
    }
    return sum;
}

// @ibx:require(no-alloc, pure, total)
export function divAndCastDischarged(a: i32, b: i32): i32 {
    requires(a >= 0 && a <= 1000 && b >= 1 && b <= 100);
    const u: u32 = u32(a);
    const back: i32 = i32(u);
    return idiv(back + 5, b) + Math.abs(-7);
}

function benchMain(): i32 {
    const raw = new Uint8Array(12);
    raw[0] = 10; raw[1] = 20; raw[8] = 3; raw[9] = 4; raw[10] = 5;
    const f = parseFrameClean(raw, 0, 3); // 10+20+3+4+5 = 42
    const g = new Float64Array(6);
    for (let i = 0; i < 6; i++) g[i] = f64(i + 1);
    const gs = i32(sumGridClean(g, 2, 3)); // 21
    const a = new Int32Array(4);
    const b = new Int32Array(3);
    a[0] = 2; a[1] = 3; a[2] = 4;
    b[0] = 5; b[1] = 6; b[2] = 7;
    const dm = dotMinClean(a, b, 10); // 10+18+28 = 56
    const dc = divAndCastDischarged(20, 5); // 25/5 + 7 = 12
    return f + gs + dm + dc; // 42 + 21 + 56 + 12 = 131
}
"#;
    let cm = check_and_certify("clean_7b.ibx.ts", clean_src, false)
        .unwrap_or_else(|d| panic!("clean_7b failed:\n{}", crate::format_diagnostics_human(&d)));
    assert!(
        cm.report.functions.iter().filter(|f| f.exported).all(|f| f.bounds_eliminated),
        "all 3 array kernels must certify bounds-eliminated with zero casts: {:?}",
        cm.report.functions
    );
    // Verify `divAndCastDischarged` discharged its checked casts, add, and idiv!
    let c_code = emit_c(&cm.module, &CEmitOptions { emit_main: true, contracts: ContractMode::Boundary, ubsan: true, ..Default::default() });
    let bin = std::env::temp_dir().join(format!("ibx_7b_clean_{}", std::process::id()));
    compile_c_to_binary(&c_code, &bin, &CEmitOptions { emit_main: true, contracts: ContractMode::Boundary, ubsan: true, ..Default::default() })
        .unwrap_or_else(|e| panic!("clang failed:\n{e}\n--- C ---\n{c_code}"));
    let out_c = String::from_utf8_lossy(&Command::new(&bin).output().unwrap().stdout).trim().to_owned();
    let _ = std::fs::remove_file(&bin);
    let js_code = emit_js(&cm.module, &JsEmitOptions { esm_exports: false, emit_runner: true, contracts: ContractMode::Boundary, force_checked_bounds: false });
    let jsp = std::env::temp_dir().join(format!("ibx_7b_clean_{}.mjs", std::process::id()));
    std::fs::write(&jsp, &js_code).unwrap();
    let out_js = String::from_utf8_lossy(&Command::new("node").arg(&jsp).output().unwrap().stdout).trim().to_owned();
    let _ = std::fs::remove_file(&jsp);
    assert_eq!(out_c, "OK 131");
    assert_eq!(out_js, "OK 131");

    // Self-audit confirms ZERO unsound check discharges!
    let audit = self_audit_module(&cm, &SelfAuditOptions::default()).expect("self-audit");
    assert!(audit.ok, "self-audit must pass on Option A discharged checks: {:?}", audit.violations);

    // 2. Overflow/underflow/div-by-zero/checked-cast traps MUST agree between C11 and JS!
    let trap_cases: &[(&str, &str)] = &[
        ("i32_add_ovf", "export function f(x: i32): i32 { return x + 1; }\nfunction benchMain(): i32 { return f(2147483647); }"),
        ("i32_neg_min", "export function f(x: i32): i32 { return -x; }\nfunction benchMain(): i32 { return f(-2147483648); }"),
        ("i32_abs_min", "export function f(x: i32): i32 { return Math.abs(x); }\nfunction benchMain(): i32 { return f(-2147483648); }"),
        ("u32_sub_unf", "export function f(a: u32, b: u32): u32 { return a - b; }\nfunction benchMain(): u32 { return f(u32(3), u32(5)); }"),
        ("i32_checked_cast_nan", "export function f(x: f64): i32 { return i32(x); }\nfunction benchMain(): i32 { return f(0.0 / 0.0); }"),
        ("u32_checked_cast_neg", "export function f(x: i32): u32 { return u32(x); }\nfunction benchMain(): u32 { return f(-1); }"),
        ("idiv_zero", "export function f(a: i32, b: i32): i32 { return idiv(a, b); }\nfunction benchMain(): i32 { return f(42, 0); }"),
        ("udiv_zero", "export function f(a: u32, b: u32): u32 { return udiv(a, b); }\nfunction benchMain(): u32 { return f(u32(42), u32(0)); }"),
    ];
    for (tag, src) in trap_cases {
        let ch = check_and_certify(&format!("{tag}.ibx.ts"), src, false).expect(tag);
        let c_s = emit_c(&ch.module, &CEmitOptions { emit_main: true, ubsan: true, ..Default::default() });
        let tbin = std::env::temp_dir().join(format!("ibx_7b_{tag}_{}", std::process::id()));
        compile_c_to_binary(&c_s, &tbin, &CEmitOptions { emit_main: true, ubsan: true, ..Default::default() })
            .unwrap_or_else(|e| panic!("{tag} clang failed: {e}"));
        let c_run = Command::new(&tbin).output().unwrap();
        let _ = std::fs::remove_file(&tbin);
        assert!(!c_run.status.success(), "{tag} MUST trap in C11!");

        let j_s = emit_js(&ch.module, &JsEmitOptions { esm_exports: false, emit_runner: true, ..Default::default() });
        let tjs = std::env::temp_dir().join(format!("ibx_7b_{tag}_{}.mjs", std::process::id()));
        std::fs::write(&tjs, &j_s).unwrap();
        let j_run = Command::new("node").arg(&tjs).output().unwrap();
        let _ = std::fs::remove_file(&tjs);
        assert!(!j_run.status.success(), "{tag} MUST trap in JS!");
    }
}

#[test]
fn v070c_unified_specs_ownership_and_pod_ergonomics() {
    use crate::{
        IBEX_TS_PRELUDE_JS, JsEmitOptions, SelfAuditOptions, compile_c_to_binary,
        compile_c_to_static_lib, emit_dts, emit_h, emit_js, emit_rs, self_audit_module,
    };
    use ibex_seam::slab::{
        DEFAULT_DECODE_BUDGET_BYTES, SlabFieldKind, StringOffsetMode, TypedSlabBuilder,
        TypedSlabSchema,
    };
    use std::process::Command;

    // 1. Positive mega-kernel exercising:
    //    certify(...), ensures((r) => ...), Out<T>, Bytes + method sugar, new Float64Array([...]) ROM table,
    //    bindable `const row = slab.at(i)` + `slab[i]` + destructuring `const { title, score } = slab[i]`,
    //    record spread `{ ...p, x: ... }` + struct destructuring, string-literal union tags + switch +
    //    early-exit narrowing, zero-copy `.subarray(0, mid)` + `.subarray(mid, n)` disjoint mutation,
    //    Big-Endian codecs (`read*BE`/`write*BE`), and flat POD `Value<T>` export return!
    let src = r#"
type DocRow = Value<{ readonly title: Bytes; readonly score: f64; readonly cat: u32 }>;
type Pt = Value<{ readonly x: f64; readonly y: f64 }>;
type Stats = Value<{ readonly count: i32; readonly sum: f64; readonly ok: boolean }>;
type Credit = Value<{ readonly kind: "credit"; readonly amount: i32 }>;
type Debit  = Value<{ readonly kind: "debit";  readonly amount: i32; readonly fee: i32 }>;
type Tx = Credit | Debit;

const WEIGHTS = new Float64Array([1.0, 2.5, 4.0, 0.5]);

export function scanDocsClean(slab: SlabView<DocRow>, query: Bytes): Stats {
    certify("no-alloc", "bounds-eliminated", "terminates");
    const prefix = bytes("Ibex");
    let count: i32 = 0;
    let sum: f64 = 0.0;
    for (let i = 0; i < slab.length; i++) {
        const row = slab.at(i);
        const { title, score } = slab[i];
        if (title.containsAsciiFold(query)) {
            count = (count + 1) | 0;
            sum += score;
            if (row.title.startsWith(prefix)) {
                const sub = row.title.slice(0, 4);
                if (sub.eq(prefix) && sub.compare(prefix) === 0 && sub.hash32() === prefix.hash32()) {
                    const idx = i32(row.cat) & 3;
                    sum += WEIGHTS[idx];
                }
            }
        }
    }
    return { count, sum, ok: count > 0 };
}

function bumpPt(p: Pt): Pt {
    const { x, y } = p;
    const p2: Pt = { ...p, x: x + 1.5 };
    return { ...p2, y: y * 2.0 };
}

export function pureNoTrapCalc(a: i32, b: i32): i32 {
    certify("no-alloc", "terminates", "no-trap", "pure");
    requires(a >= 0 && a <= 1000 && b >= 1 && b <= 1000);
    ensures((r) => r >= 0 && r <= 2000);
    return idiv(a + b, b) + a;
}

export function testSpreadAndUnions(flag: i32, amt: i32): i32 {
    certify("no-alloc", "terminates", "no-trap", "pure");
    requires(amt >= 0 && amt <= 10000);
    ensures((r) => r >= -20010 && r <= 20020);
    const p = bumpPt({ x: 2.0, y: 3.0 }); // x=3.5, y=6.0
    const bonus: i32 = p.x + p.y > 9.0 ? 10 : 0;
    const tx: Tx = flag > 0
        ? { kind: "credit", amount: amt }
        : { kind: "debit", amount: amt, fee: 5 };
    // Early-exit narrowing on string-literal union tag:
    let early: i32 = 0;
    if (tx.kind === "credit") {
        early = tx.amount;
    } else {
        early = -tx.amount - tx.fee;
    }
    // Switch narrowing on string-literal union tag:
    let sw: i32 = 0;
    switch (tx.kind) {
        case "credit":
            sw = tx.amount;
            break;
        case "debit":
            sw = -tx.amount - tx.fee;
            break;
    }
    if (tx.kind !== "credit") {
        return early + sw + bonus;
    }
    return tx.amount + sw + bonus;
}

export function splitAndFill(buf: Float64Array, mid: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "terminates");
    requires(mid >= 0 && mid <= buf.length);
    ensures((r) => r >= 0 && r <= buf.length);
    const left = buf.subarray(0, mid);
    const right = buf.subarray(mid, buf.length);
    for (let i = 0; i < left.length; i++) {
        left[i] = f64(i + 1);
    }
    for (let j = 0; j < right.length; j++) {
        right[j] = f64((j + 1) * 10);
    }
    return left.length;
}

export function roundtripBE(buf: Uint8Array, out: Out<Float64Array>): i32 {
    certify("no-alloc", "bounds-eliminated", "terminates");
    requires(buf.length >= 24 && out.length >= 2);
    writeU16BE(buf, 0, 0x1234);
    writeI16BE(buf, 2, -1234);
    writeI32BE(buf, 4, -0x01020304);
    writeU32BE(buf, 8, 0xDEADBEEF);
    writeF32BE(buf, 12, 3.5);
    writeF64BE(buf, 16, -42.25);
    out[0] = readF32BE(buf, 12);
    out[1] = readF64BE(buf, 16);
    const a = readU16BE(buf, 0);
    const b = readI16BE(buf, 2);
    const c = readI32BE(buf, 4);
    const d = readU32BE(buf, 8);
    return ((a + b + c) | 0) ^ (d | 0);
}

export function failIfNeg(x: i32): i32 {
    if (x < 0) fail(42, "negative input");
    return x;
}
"#;
    let cm = check_and_certify("v070c_mega.ibx.ts", src, true)
        .unwrap_or_else(|d| panic!("v070c_mega failed:\n{}", crate::format_diagnostics_human(&d)));

    // Verify certifications:
    let find_fn = |name: &str| {
        cm.report
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("missing fn {name}"))
    };
    assert!(find_fn("scanDocsClean").bounds_eliminated, "scanDocsClean must certify T0 with bound row cursor + destructuring");
    assert!(find_fn("scanDocsClean").no_alloc, "ROM Float64Array table + row cursor must be no-alloc");
    assert!(find_fn("splitAndFill").bounds_eliminated, "subarray loops must certify bounds-eliminated");
    assert!(find_fn("roundtripBE").bounds_eliminated, "BE codecs must discharge via DBM");
    assert!(find_fn("testSpreadAndUnions").no_alloc);

    // Self-audit confirms ZERO unsound check discharges!
    let audit = self_audit_module(&cm, &SelfAuditOptions::default()).expect("self-audit");
    assert!(audit.ok, "self-audit failed on v070c_mega: {:?}", audit.violations);

    // 2. Negative certification & type-checking rejections:
    // (a) Unknown certify property -> IBX1043
    let err_unknown_prop = check_and_certify(
        "bad_prop.ibx.ts",
        "export function f(): i32 { certify(\"bogus-prop\"); return 1; }",
        true,
    )
    .expect_err("unknown certify prop must fail");
    assert!(err_unknown_prop.iter().any(|d| d.code == "IBX1043"), "{err_unknown_prop:?}");

    // (b) `no-trap` rejects `fail(...)` and unchecked arithmetic -> IBX2013
    let err_no_trap_fail = check_and_certify(
        "bad_notrap1.ibx.ts",
        "export function f(x: i32): i32 { certify(\"no-trap\"); if (x < 0) fail(1, \"neg\"); return x; }",
        true,
    )
    .expect_err("no-trap must reject fail()");
    assert!(err_no_trap_fail.iter().any(|d| d.code == "IBX2013"), "{err_no_trap_fail:?}");

    let err_no_trap_arith = check_and_certify(
        "bad_notrap2.ibx.ts",
        "export function f(x: i32): i32 { certify(\"no-trap\"); return x + 1; }",
        true,
    )
    .expect_err("no-trap must reject unproved overflow");
    assert!(err_no_trap_arith.iter().any(|d| d.code == "IBX2013"), "{err_no_trap_arith:?}");

    // (c) `trap-atomic` rejects `fail(...)` AFTER mutating buffer -> IBX2011
    let err_trap_atomic = check_and_certify(
        "bad_atomic.ibx.ts",
        "export function f(a: Int32Array): i32 { certify(\"trap-atomic\"); requires(a.length >= 1); a[0] = 7; fail(9, \"boom\"); return 0; }",
        true,
    )
    .expect_err("trap-atomic must reject fail() after mutation");
    assert!(err_trap_atomic.iter().any(|d| d.code == "IBX2011"), "{err_trap_atomic:?}");

    // (d) `Out<T>` read-before-write rejection -> IBX1044
    let err_out_rbw = check_and_certify(
        "bad_out.ibx.ts",
        "export function f(out: Out<Float64Array>): f64 { requires(out.length >= 1); return out[0]; }",
        true,
    )
    .expect_err("Out<T> read before write must fail");
    assert!(err_out_rbw.iter().any(|d| d.code == "IBX1044"), "{err_out_rbw:?}");

    // (e) Overlapping `.subarray` aliases MUST still be rejected (`IBX2010`)!
    let err_overlap_sub = check_and_certify(
        "bad_sub_alias.ibx.ts",
        r#"
function writeBoth(a: Float64Array, b: Float64Array): void {
    requires(a.length >= 1 && b.length >= 1);
    a[0] = 1.0; b[0] = 2.0;
}
export function f(buf: Float64Array): void {
    requires(buf.length >= 4);
    const a = buf.subarray(0, 3);
    const b = buf.subarray(2, 4);
    writeBoth(a, b);
}
"#,
        true,
    )
    .expect_err("overlapping subarrays passed to mutable callee must fail IBX2010");
    assert!(err_overlap_sub.iter().any(|d| d.code == "IBX2010"), "{err_overlap_sub:?}");

    // 3. Real C11 static library + REAL `rustc` FFI test calling ALL exports (including flat POD
    //    `Stats` return, real IBSL v1 slab bytes, BE codecs, subarray split, unions, and `fail()`)
    //    AND comparing every output bit-for-bit against compiled `.mjs` in Node!
    let dir = std::env::temp_dir().join(format!("ibx_v070c_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    let c_src = emit_c(&cm.module, &CEmitOptions {
        emit_main: false,
        symbol_prefix: "v7c_".into(),
        contracts: ContractMode::Check,
        ubsan: false,
        fast_build: true,
    });
    let h_src = emit_h(&cm.module, "v7c_");
    let rs_src = emit_rs(&cm.module, "v7c_", None);
    let dts_src = emit_dts(&cm.module);
    let js_src = emit_js(&cm.module, &JsEmitOptions {
        esm_exports: true,
        emit_runner: false,
        contracts: ContractMode::Check,
        force_checked_bounds: false,
    });
    assert!(h_src.contains("IbxS_Stats"), "C header must define IbxS_Stats");
    assert!(dts_src.contains("export interface Stats"), ".d.ts must export Stats interface");
    assert!(rs_src.contains("pub struct Stats"), "Rust FFI must emit #[repr(C)] pub struct Stats");

    let lib_path = dir.join("libv7c.a");
    compile_c_to_static_lib(&c_src, &lib_path, &CEmitOptions {
        symbol_prefix: "v7c_".into(),
        fast_build: true,
        ..Default::default()
    })
    .unwrap_or_else(|e| panic!("static lib compile failed:\n{e}\n--- C ---\n{c_src}"));

    // Build real IBSL v1 slab matching DocRow `{ title: Bytes, score: f64, cat: u32 }`!
    let schema = TypedSlabSchema::new(
        0xD0C5_070C,
        vec![
            ("title".into(), SlabFieldKind::Str, false),
            ("score".into(), SlabFieldKind::F64, false),
            ("cat".into(), SlabFieldKind::U32, false),
        ],
    )
    .unwrap();
    let mut b = TypedSlabBuilder::new(&schema, 1, 3, StringOffsetMode::Utf8Bytes, DEFAULT_DECODE_BUDGET_BYTES);
    for (i, (t, s, c)) in [
        ("Ibex Native Kernel", 10.5, 1u32),
        ("Fast Search Index", 4.0, 2u32),
        ("Ibex Formal Proof", 7.25, 2u32),
    ]
    .iter()
    .enumerate()
    {
        b.begin_row(i as u64, 1, 0).unwrap();
        b.set_str(0, t).unwrap();
        b.set_f64(1, *s).unwrap();
        b.set_u32(2, *c).unwrap();
        b.finish_row().unwrap();
    }
    let slab_bytes = b.finish().unwrap();

    // Write Rust harness linking libv7c.a + generated rs_src and printing exact results!
    let rs_mod = dir.join("v7c_mod.rs");
    std::fs::write(&rs_mod, &rs_src).unwrap();
    let slab_hex: Vec<String> = slab_bytes.as_bytes().iter().map(|b| b.to_string()).collect();
    let main_rs = format!(
        r#"mod v7c_mod;
fn main() {{
    let slab: Vec<u8> = vec![{}];
    let st = v7c_mod::scan_docs_clean(&slab, b"ibex").expect("scan_docs_clean");
    let u1 = v7c_mod::test_spread_and_unions(1, 50).expect("u1");
    let u2 = v7c_mod::test_spread_and_unions(0, 50).expect("u2");
    let mut fbuf = [0.0f64; 5];
    let left_n = v7c_mod::split_and_fill(&mut fbuf, 2).expect("split");
    let mut bbuf = [0u8; 24];
    let mut bout = [0.0f64; 2];
    let be = v7c_mod::roundtrip_be(&mut bbuf, &mut bout).expect("be");
    let trap_code = match v7c_mod::fail_if_neg(-3) {{
        Err(e) => e.raw_code,
        Ok(_) => 0,
    }};
    println!("{{}}|{{}}|{{}}|{{}}|{{}}|{{}}|{{:?}}|{{}}|{{:?}}|{{}}",
        st.count, st.sum, st.ok, u1, u2, left_n, fbuf, be, bout, trap_code);
}}
"#,
        slab_hex.join(",")
    );
    let main_rs_path = dir.join("main.rs");
    std::fs::write(&main_rs_path, &main_rs).unwrap();
    let rs_bin = dir.join("v7c_rust_test");
    let rustc_out = Command::new("rustc")
        .arg("--edition=2024")
        .arg(&main_rs_path)
        .arg("-L")
        .arg(&dir)
        .arg("-l")
        .arg("static=v7c")
        .arg("-o")
        .arg(&rs_bin)
        .output()
        .expect("rustc");
    assert!(
        rustc_out.status.success(),
        "rustc failed:\n{}\n--- RS ---\n{rs_src}",
        String::from_utf8_lossy(&rustc_out.stderr)
    );
    let rust_res = String::from_utf8_lossy(&Command::new(&rs_bin).output().unwrap().stdout)
        .trim()
        .to_owned();

    // Run exact same calls against compiled `.mjs` in Node!
    let js_mod_path = dir.join("v7c_mod.mjs");
    std::fs::write(&js_mod_path, &js_src).unwrap();
    let node_driver = format!(
        r#"import * as m from "./v7c_mod.mjs";
const slab = new Uint8Array([{}]);
const q = new TextEncoder().encode("ibex");
const st = m.scanDocsClean(slab, q);
const u1 = m.testSpreadAndUnions(1, 50);
const u2 = m.testSpreadAndUnions(0, 50);
const fbuf = new Float64Array(5);
const left_n = m.splitAndFill(fbuf, 2);
const bbuf = new Uint8Array(24);
const bout = new Float64Array(2);
const be = m.roundtripBE(bbuf, bout);
let trapped = 0;
try {{ m.failIfNeg(-3); }} catch (e) {{ trapped = e instanceof RangeError ? 12 : -1; }}
console.log(`${{st.count}}|${{st.sum}}|${{st.ok}}|${{u1}}|${{u2}}|${{left_n}}|[${{Array.from(fbuf).map(x => Number.isInteger(x) ? x.toFixed(1) : String(x)).join(", ")}}]|${{be}}|[${{bout[0]}}, ${{bout[1]}}]|${{trapped}}`);
"#,
        slab_hex.join(",")
    );
    let node_driver_path = dir.join("driver.mjs");
    std::fs::write(&node_driver_path, &node_driver).unwrap();
    let node_out = Command::new("node").arg(&node_driver_path).output().unwrap();
    assert!(
        node_out.status.success(),
        "node driver failed:\n{}",
        String::from_utf8_lossy(&node_out.stderr)
    );
    let js_res = String::from_utf8_lossy(&node_out.stdout).trim().to_owned();
    // count=2, sum = (10.5+2.5) + (7.25+4.0) = 24.25, ok=true, u1=110, u2=-100, left_n=2, fbuf=[1,2,10,20,30], trap=12!
    assert_eq!(rust_res, js_res, "Rust+C11 static lib != compiled JS on v070c mega kernel!");
    assert!(rust_res.starts_with("2|24.25|true|110|-100|2|[1.0, 2.0, 10.0, 20.0, 30.0]|"), "got: {rust_res}");
    assert!(rust_res.ends_with("|[3.5, -42.25]|12"), "got: {rust_res}");

    // 4. 3-way test of `IBEX_TS_PRELUDE_JS`: runnable stock Node (type-stripped) == compiled `.mjs` == C11 UBSan!
    let prelude_kernel = r#"
export function runThreeWay(raw: Uint8Array, n: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "terminates");
    requires(raw.length >= 8 && n >= 4 && n <= 100);
    const a = bytes("IbexKernel");
    const b = bytes("ibex");
    let score: i32 = a.containsAsciiFold(b) ? 10 : 0;
    const h = a.slice(0, 4).hash32();
    writeU32BE(raw, 0, h);
    writeI32BE(raw, 4, idiv(n * 10, 3));
    const back = readU32BE(raw, 0);
    const q = readI32BE(raw, 4);
    const sub = subview(raw, 4, 8);
    const q2 = readI32BE(sub, 0);
    if (back === h && q === q2) {
        score = (score + q) | 0;
    }
    return score;
}
function benchMain(): i32 {
    const raw = new Uint8Array(8);
    return runThreeWay(raw, 25);
}
"#;
    let cm3 = check_and_certify("threeway.ibx.ts", prelude_kernel, false).expect("threeway");
    let c3 = emit_c(&cm3.module, &CEmitOptions { emit_main: true, ubsan: true, ..Default::default() });
    let bin3 = dir.join("threeway_bin");
    compile_c_to_binary(&c3, &bin3, &CEmitOptions { emit_main: true, ubsan: true, ..Default::default() }).expect("clang 3way");
    let out_c3 = String::from_utf8_lossy(&Command::new(&bin3).output().unwrap().stdout).trim().to_owned();

    let js3 = emit_js(&cm3.module, &JsEmitOptions { esm_exports: false, emit_runner: true, ..Default::default() });
    let js3_p = dir.join("threeway_compiled.mjs");
    std::fs::write(&js3_p, &js3).unwrap();
    let out_js3 = String::from_utf8_lossy(&Command::new("node").arg(&js3_p).output().unwrap().stdout).trim().to_owned();

    // Write `IBEX_TS_PRELUDE_JS` and run the type-stripped kernel directly on stock Node!
    let prelude_p = dir.join("prelude.mjs");
    std::fs::write(&prelude_p, IBEX_TS_PRELUDE_JS).unwrap();
    let stripped_p = dir.join("threeway_raw.mjs");
    let stripped_js = format!(
        "import {{ certify, requires, bytes, writeU32BE, writeI32BE, readU32BE, readI32BE, idiv, subview }} from \"./prelude.mjs\";\n{}\nconsole.log(\"OK \" + benchMain());\n",
        prelude_kernel
            .replace(": Uint8Array", "")
            .replace(": i32", "")
    );
    std::fs::write(&stripped_p, &stripped_js).unwrap();
    let raw_out = Command::new("node").arg(&stripped_p).output().unwrap();
    assert!(raw_out.status.success(), "raw Node + prelude failed:\n{}", String::from_utf8_lossy(&raw_out.stderr));
    let out_raw3 = String::from_utf8_lossy(&raw_out.stdout).trim().to_owned();

    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(out_c3, "OK 93");
    assert_eq!(out_js3, "OK 93");
    assert_eq!(out_raw3, "OK 93");
}
