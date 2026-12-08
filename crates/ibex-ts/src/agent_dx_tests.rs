//! Regression tests for agent-DX compiler diagnostics, per-site certification spans & callee chains,
//! `--explain` packet coverage, `--fix` auto-edits, built-in `--guide`, and verifier papercut fixes.

use crate::{
    apply_diagnostic_fixes, check_and_certify, check_and_certify_with_report,
    format_diagnostics_human, format_ibex_guide, format_repair_packets_json, std_catalog,
};

#[test]
fn per_site_ibx2002_and_ibx2013_spans_categories_and_explain_packets() {
    // 1. Direct `int-overflow` + `bounds` + `math-abs-i32` + `div-zero` pinpointing exact lines (NOT fn line 1!).
    let src = r#"
export function badOps(xs: In<Int32Array>, n: i32, d: i32): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  const a: i32 = xs[n];
  const b: i32 = a + n;
  const c: i32 = Math.abs(b);
  return idiv(c, d);
}
"#;
    let (diags, maybe_rep) = check_and_certify_with_report("bad_ops.ibx.ts", src, false)
        .expect_err("must fail certification");
    let human = format_diagnostics_human(&diags);

    // IBX2002 must pinpoint line 4 (`xs[n]`), not line 2 (`export function`)!
    let d2002 = diags.iter().find(|d| d.code == "IBX2002").expect("IBX2002");
    assert_eq!(d2002.line, 4, "IBX2002 should pinpoint xs[n] at line 4:\n{human}");
    assert!(d2002.message.contains("xs[n]"), "{human}");

    // IBX2013 must pinpoint individual trap categories with concrete fixes!
    let d2013s: Vec<_> = diags.iter().filter(|d| d.code == "IBX2013").collect();
    assert!(d2013s.iter().any(|d| d.line == 4 && d.message.contains("[bounds]")), "{human}");
    assert!(
        d2013s.iter().any(|d| d.line == 5 && d.message.contains("[int-overflow]") && d.fix_hint.contains("| 0")),
        "{human}"
    );
    assert!(
        d2013s.iter().any(|d| d.line == 6 && d.message.contains("[math-abs-i32]")),
        "{human}"
    );
    assert!(
        d2013s.iter().any(|d| d.line == 7 && d.message.contains("[div-zero]")),
        "{human}"
    );

    // `--explain` repairPackets must include even non-DBM traps like `math-abs-i32`!
    let rep = maybe_rep.expect("CertReport preserved on failure");
    let pkt_json = format_repair_packets_json(&rep.repair_packets);
    assert!(
        pkt_json.contains("\"kind\":\"math-abs-i32\""),
        "explain JSON must include math-abs-i32 trap packet:\n{pkt_json}"
    );

    // 2. Transitive callee chain: `entry` -> `mid` -> `leaf` (trap at leaf line 3).
    let chain_src = r#"
function leaf(a: i32, b: i32): i32 {
  return idiv(a, b);
}
function mid(a: i32, b: i32): i32 {
  return leaf(a, b);
}
export function entry(a: i32, b: i32): i32 {
  certify("no-alloc", "no-trap", "terminates", "bit-exact");
  return mid(a, b);
}
"#;
    let (cdiags, crep) = check_and_certify_with_report("chain.ibx.ts", chain_src, false)
        .expect_err("transitive trap must fail IBX2013");
    let chuman = format_diagnostics_human(&cdiags);
    let c2013 = cdiags.iter().find(|d| d.code == "IBX2013").expect("IBX2013");
    assert_eq!(c2013.line, 10, "should point at call site line 10:\n{chuman}");
    assert!(
        c2013.message.contains("`entry` -> `mid` -> `leaf`") && c2013.message.contains("div-zero"),
        "must report full callee chain and leaf cause:\n{chuman}"
    );
    let cpkt = format_repair_packets_json(&crep.unwrap().repair_packets);
    assert!(cpkt.contains("`entry` -> `mid` -> `leaf`"), "{cpkt}");

    // 3. Per-site IBX2001 stack-promotion refusal reason, IBX2006 transcendental, IBX2022 print.
    let eff_src = r#"
export function badEffects(x: f64): f64 {
  certify("no-alloc", "bit-exact", "no-io");
  const big = new Float64Array(2000);
  console.log(x);
  return Math.sin(x) + big[0];
}
"#;
    let ediags = check_and_certify("eff.ibx.ts", eff_src, false).expect_err("must fail effects");
    let ehuman = format_diagnostics_human(&ediags);
    assert!(
        ediags.iter().any(|d| d.code == "IBX2001" && d.line == 4 && d.why.contains("8,192")),
        "{ehuman}"
    );
    assert!(
        ediags.iter().any(|d| d.code == "IBX2022" && d.line == 5),
        "{ehuman}"
    );
    assert!(
        ediags.iter().any(|d| d.code == "IBX2006" && d.line == 6 && d.message.contains("Math.sin")),
        "{ehuman}"
    );
}

#[test]
fn call_signatures_stdlib_hints_autofixes_and_no_comptime_cascade() {
    // 1. IBX1010 and IBX1003 print full parameter names, modes, and signature.
    let call_src = r#"
function helper(src: In<Uint8Array>, start: i32, out: Out<Uint8Array>): i32 {
  return start;
}
export function caller(a: In<Uint8Array>, b: Out<Uint8Array>): i32 {
  const x: i32 = helper(a);
  const y: i32 = helper(a, 1.5, b);
  return (x + y) | 0;
}
"#;
    let diags = check_and_certify("call.ibx.ts", call_src, false).expect_err("must fail");
    let human = format_diagnostics_human(&diags);
    assert!(
        diags.iter().any(|d| d.code == "IBX1010"
            && d.why.contains("helper(src: In<Uint8Array>, start: i32, out: Out<Uint8Array>): i32")),
        "IBX1010 must print full signature:\n{human}"
    );
    assert!(
        diags.iter().any(|d| d.code == "IBX1003" && d.message.contains("`start: i32`")),
        "IBX1003 must name parameter:\n{human}"
    );

    // 2. Unknown stdlib function / wrong prelude import points straight to `@ibex/std/*`.
    let std_hint_src = r#"
import { sha256, In, type Out, type i32 } from "@ibex/prelude";
export function f(a: In<Uint8Array>, b: Out<Uint8Array>): i32 {
  return hexEncode(a, 0, a.length, b, 0);
}
"#;
    let sdiags = check_and_certify("hint.ibx.ts", std_hint_src, false).expect_err("must fail");
    let shuman = format_diagnostics_human(&sdiags);
    assert!(
        sdiags.iter().any(|d| d.code == "IBX1015" && d.fix_hint.contains("@ibex/std/crypto")),
        "IBX1015 must suggest @ibex/std/crypto for sha256:\n{shuman}"
    );
    assert!(
        sdiags.iter().any(|d| d.code == "IBX1009" && d.fix_hint.contains("@ibex/std/crypto")),
        "IBX1009 must suggest @ibex/std/crypto for hexEncode:\n{shuman}"
    );

    // 3. `--fix` auto-edits for pure-type prelude import (`IBX1015`), `var` -> `let`, and `==` -> `===`.
    let fix_src = r#"import { In, type i32 } from "@ibex/prelude";
export function g(xs: In<Int32Array>, n: i32): i32 {
  var c: i32 = 0;
  if (n == 0) return c;
  return 1;
}
"#;
    let fdiags = check_and_certify("fix.ibx.ts", fix_src, false).expect_err("must fail before fix");
    let (fixed, count) = apply_diagnostic_fixes(fix_src, &fdiags);
    assert!(count >= 3, "expected >=3 auto-fixes, got {count}:\n{fixed}");
    assert!(fixed.contains("import { type In, type i32 }"), "{fixed}");
    assert!(fixed.contains("let c: i32 = 0;"), "{fixed}");
    assert!(fixed.contains("if (n === 0)"), "{fixed}");
    check_and_certify("fix.ibx.ts", &fixed, false).expect("auto-fixed source must certify cleanly");

    // 4. Frontend arity error inside comptime builder must NOT emit cascading bogus IBX1150!
    let cascade_src = r#"
function fill(out: Out<Int32Array>): void {
  out[0] = 1;
}
const T = comptimeI32Table(4, (out: Out<Int32Array>) => {
  fill(out, 999);
});
export function get0(): i32 {
  return T[0];
}
"#;
    let cdiags = check_and_certify("cascade.ibx.ts", cascade_src, false).expect_err("must fail arity");
    assert!(cdiags.iter().any(|d| d.code == "IBX1010"), "{cdiags:?}");
    assert!(
        !cdiags.iter().any(|d| d.code == "IBX1150"),
        "comptime_eval must skip on frontend errors to avoid cascading IBX1150: {cdiags:?}"
    );
}

#[test]
fn built_in_guide_covers_all_std_modules_and_valid_json() {
    let cat = std_catalog();
    assert_eq!(cat.len(), 10, "expected all 10 embedded @ibex/std/* modules");
    for m in &cat {
        assert!(!m.items.is_empty(), "module {} must have exported items", m.module);
        let single = format_ibex_guide(Some(m.short_name), false).expect("single mod guide");
        assert!(single.contains(m.module), "{single}");
    }
    let overview = format_ibex_guide(None, false).expect("overview");
    assert!(overview.contains("@ibex/std/crypto") && overview.contains("Math.imul"));
    assert!(overview.lines().count() <= 100, "overview should stay compact (<100 lines)");

    let prelude = format_ibex_guide(Some("prelude"), false).expect("prelude topic");
    assert!(prelude.contains("readU16BE") && prelude.contains("openStructView"));
    assert!(prelude.lines().count() <= 50, "prelude summary should stay compact");

    // Ensure multi-line `Value<{ ... }>` types in std/json are extracted completely!
    let json_mod = format_ibex_guide(Some("std/json"), false).expect("std/json");
    assert!(
        json_mod.contains("readonly next: i32") && json_mod.contains("JsonTokenKind"),
        "std/json guide must include full JsonToken fields and JsonTokenKind:\n{json_mod}"
    );

    let json_out = format_ibex_guide(Some("std/dfa"), true).expect("json guide");
    assert!(json_out.starts_with("{\"ok\":true") && json_out.contains("dfaMatch") && json_out.contains("forall") && json_out.contains("\"ensures\""));

    assert!(format_ibex_guide(Some("nonexistent_topic"), false).is_err());
}

#[test]
fn verifier_papercuts_midpoint_literal_clamp_and_const_capacity_var() {
    // 1. Textbook binary search `lo + ((hi - lo) >> 1)` certifies `no-trap` + `bounds-eliminated`!
    let bsearch = r#"
export function lowerBound(xs: In<Int32Array>, n: i32, target: i32): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires(n >= 0 && n <= xs.length);
  let lo: i32 = 0;
  let hi: i32 = n;
  while (lo < hi) {
    invariant(0 <= lo && lo <= hi && hi <= n);
    decreases(hi - lo);
    const mid: i32 = lo + ((hi - lo) >> 1);
    if (xs[mid] < target) {
      lo = mid + 1;
    } else {
      hi = mid;
    }
  }
  return lo;
}
"#;
    let cm = check_and_certify("bsearch.ibx.ts", bsearch, true)
        .unwrap_or_else(|e| panic!("bsearch must certify:\n{}", format_diagnostics_human(&e)));
    assert_eq!(
        cm.report.obligations.iter().filter(|o| o.status != crate::ObligationStatus::Proved).count(),
        0,
        "all obligations must be proved"
    );

    // 2. Literal `clamp(x, -1.0, 1.0)` under a function with `requires(...)` proves `clamp-bounds` with 0 residual!
    let audio = r#"
export function gainClip(input: In<Float32Array>, output: Out<Float32Array>, n: i32, g: f64): void {
  certify("realtime-audio");
  requires(n >= 0 && n <= input.length && n <= output.length);
  for (let i: i32 = 0; i < n; i++) {
    output[i] = clamp(input[i] * g, -1.0, 1.0);
  }
}
"#;
    let cm2 = check_and_certify("audio.ibx.ts", audio, true)
        .unwrap_or_else(|e| panic!("audio clamp must certify:\n{}", format_diagnostics_human(&e)));
    assert_eq!(
        cm2.report.obligations.iter().filter(|o| o.status != crate::ObligationStatus::Proved).count(),
        0,
        "literal clamp(-1.0, 1.0) must leave 0 residual obligations: {:?}",
        cm2.report.obligations
    );

    // 3. Intermediate linear capacity variable `const worst = 30 + 6 * s.length` works with `jsonFmt`!
    let fmt_var = r#"
export function echoStr(s: StrSlice, out: Out<Uint8Array>): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  if (s.length > 1000000) return -1;
  const worst: i32 = 30 + 6 * s.length;
  if (out.length < worst) return -1;
  return jsonFmt(out, 0)`{"found":true,"name":${s}}`;
}
"#;
    check_and_certify("fmt_var.ibx.ts", fmt_var, true)
        .unwrap_or_else(|e| panic!("intermediate linear capacity var must certify:\n{}", format_diagnostics_human(&e)));
}
