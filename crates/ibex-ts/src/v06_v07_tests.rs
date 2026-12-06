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
