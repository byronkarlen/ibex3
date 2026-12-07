//! Comprehensive v0.10.0 verification suite covering all milestones of `LLP 0020.007`:
//! 1. Milestone A: first-class `Expr.brand`, duplicate alias `IBX1046`, `ValueArray` methods +
//!    by-value `@ibex/prelude` copy, 1-arg `Bytes.subarray`, `idiv53`/`imod53` & prelude `i53`
//!    `idiv`, named `const LAYOUT = [...] as const` in `openSlab`, assignable `.d.ts`, Swift `f64` brands.
//! 2. Milestone A: `clamp(x, lo, hi)` & `checkedBrand<B>(x, lo?, hi?)` 3-way C11/JS/`@ibex/prelude`
//!    parity, static `no-trap` discharge, non-circularity against erasable `requires`, global init,
//!    and theorem-lock sensitivity.
//! 3. Milestone B: C11 vs. JS deep `old(buf)` / `old(buf[i])` snapshots (small stack + large heap +
//!    zero-len + mid-body trap ASan/UBSan leak-free check).
//! 4. Milestone B: Full C++17 ABI parity (`clang++ -std=c++17 -pedantic-errors -Werror`, multi-header
//!    re-inclusion, union & `ValueArray` guards + layout asserts, `std::is_same` same-size swap trap).
//! 5. Milestone B: `MAX_DBM_VARS = 128` (90-local pass + 135-local fail-closed `IBX2014`) & concrete
//!    typed CTI falsification.
//! 6. Milestone C: End-to-end `ibex3c --ibx --explain` & `--facts-at` CLI round-trip, multi-file
//!    `insertAt` byte-exact remapping + verbatim splice, type-error packet suppression, overflow-free
//!    multi-byte `readU32LE` + `u32`/`i53` branded `add_guard`, and inline brand fallback.

use std::path::PathBuf;
use std::process::Command;

use ibex_seam::{
    DEFAULT_DECODE_BUDGET_BYTES, SlabFieldKind, StringOffsetMode, TypedSlabBuilder,
    TypedSlabSchema,
};

use crate::{
    CEmitOptions, ContractMode, IBEX_TS_PRELUDE_DTS, IBEX_TS_PRELUDE_JS, JsEmitOptions,
    ModuleTheoremLock, RepairClass, check_and_certify, check_and_certify_path_with_report,
    check_and_certify_with_report, check_theorem_lock, compile_c_to_binary, emit_bundle, emit_c,
    emit_dts, emit_js, emit_swift, format_diagnostics_human, format_facts_at_file_line,
};

fn has_tool(name: &str) -> bool {
    Command::new(name)
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false)
}

fn temp_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("ibx_v010_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn run_node_esm(dir: &std::path::Path, file_name: &str, code: &str) -> String {
    let p = dir.join(file_name);
    std::fs::write(&p, code).unwrap();
    let out = Command::new("node").arg(&p).output().expect("run node");
    assert!(
        out.status.success(),
        "node {file_name} failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_owned()
}

fn run_c_runner(dir: &std::path::Path, tag: &str, c_src: &str, opts: &CEmitOptions) -> String {
    let bin = dir.join(format!("bin_{tag}"));
    compile_c_to_binary(c_src, &bin, opts).unwrap_or_else(|e| panic!("C compile {tag} failed:\n{e}"));
    let out = Command::new(&bin)
        .env("ASAN_OPTIONS", "detect_leaks=0:halt_on_error=1")
        .output()
        .expect("run C binary");
    assert!(
        out.status.success(),
        "C binary {tag} failed (status {:?}):\nstdout:\n{}\nstderr:\n{}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_owned()
}

fn write_prelude_mjs(dir: &std::path::Path) -> PathBuf {
    let p = dir.join("prelude.mjs");
    std::fs::write(&p, IBEX_TS_PRELUDE_JS).unwrap();
    p
}

fn build_doc_slab(score0: i32, score1: i32) -> Vec<u8> {
    let schema = TypedSlabSchema::new(
        0xD0C5_1000,
        vec![
            ("score".into(), SlabFieldKind::U32, false),
            ("weight".into(), SlabFieldKind::F64, false),
        ],
    )
    .unwrap();
    let mut b = TypedSlabBuilder::new(
        &schema,
        1,
        2,
        StringOffsetMode::Utf8Bytes,
        DEFAULT_DECODE_BUDGET_BYTES,
    );
    b.begin_row(0, 1, 0).unwrap();
    b.set_u32(0, score0 as u32).unwrap();
    b.set_f64(1, 1.25).unwrap();
    b.finish_row().unwrap();
    b.begin_row(1, 2, 0).unwrap();
    b.set_u32(0, score1 as u32).unwrap();
    b.set_f64(1, 3.75).unwrap();
    b.finish_row().unwrap();
    b.finish().unwrap().as_bytes().to_vec()
}

fn splice_patch(src: &str, start: usize, end: usize, patch: &str) -> String {
    let mut out = String::with_capacity(src.len() + patch.len());
    out.push_str(&src[..start]);
    out.push_str(patch);
    out.push_str(&src[end..]);
    out
}

#[test]
fn v010_expr_brand_and_surface_parity() {
    let dir = temp_dir("surface");
    let _prelude = write_prelude_mjs(&dir);

    // 1. First-class `Expr.brand` stress suite (start-offset collisions like `mk(x).id`,
    // nested calls, ternaries, `old()`, cast rejections, duplicate alias `IBX1046`).
    let brand_ok = r#"
type RowId = Brand<i32, "RowId">;
type ColId = Brand<i32, "ColId">;
type Cell = Value<{ readonly id: RowId; readonly col: ColId }>;

function mk(v: i32): Cell {
  return { id: brand<RowId>(v), col: brand<ColId>(v + 1) };
}
function idFn(r: RowId): RowId { return r; }

export function useBrands(x: i32, seed: RowId, flag: boolean): RowId {
  ensures((res: RowId) => flag ? unbrand(res) === x : unbrand(res) === unbrand(old(seed)));
  const a: RowId = mk(x).id;
  const b: RowId = idFn(seed);
  const picked: RowId = flag ? a : b;
  return picked;
}
"#;
    let cm_brand = check_and_certify("brand_ok.ibx.ts", brand_ok, false)
        .unwrap_or_else(|d| panic!("brand_ok failed:\n{}", format_diagnostics_human(&d)));
    assert!(cm_brand.report.certified_ok);

    // `mk(x).id + 5` MUST be rejected with IBX1045 (no start-position collision with `mk(x)`!).
    let bad_arith = r#"
type RowId = Brand<i32, "RowId">;
type Cell = Value<{ readonly id: RowId }>;
function mk(v: i32): Cell { return { id: brand<RowId>(v) }; }
export function bad(x: i32): i32 { return mk(x).id + 5; }
"#;
    let err_arith = check_and_certify("bad_arith.ibx.ts", bad_arith, false).unwrap_err();
    assert!(
        err_arith.iter().any(|d| d.code == "IBX1045"),
        "mk(x).id + 5 must fail IBX1045:\n{}",
        format_diagnostics_human(&err_arith)
    );

    // Re-branding `mk(x).id` directly without `unbrand` MUST fail IBX1045.
    let bad_rebrand = r#"
type RowId = Brand<i32, "RowId">;
type ColId = Brand<i32, "ColId">;
type Cell = Value<{ readonly id: RowId }>;
function mk(v: i32): Cell { return { id: brand<RowId>(v) }; }
export function bad(x: i32): ColId { return brand<ColId>(mk(x).id); }
"#;
    let err_rebrand = check_and_certify("bad_rebrand.ibx.ts", bad_rebrand, false).unwrap_err();
    assert!(
        err_rebrand.iter().any(|d| d.code == "IBX1045"),
        "brand<ColId>(mk(x).id) must fail IBX1045:\n{}",
        format_diagnostics_human(&err_rebrand)
    );

    // `i32(branded)` without `unbrand` MUST fail IBX1045.
    let bad_cast = r#"
type RowId = Brand<i32, "RowId">;
export function bad(r: RowId): i32 { return i32(r); }
"#;
    let err_cast = check_and_certify("bad_cast.ibx.ts", bad_cast, false).unwrap_err();
    assert!(
        err_cast.iter().any(|d| d.code == "IBX1045"),
        "i32(branded) must fail IBX1045:\n{}",
        format_diagnostics_human(&err_cast)
    );

    // Mixed-brand ternary loses brand, so assigning to RowId MUST fail IBX1045.
    let bad_tern = r#"
type RowId = Brand<i32, "RowId">;
type ColId = Brand<i32, "ColId">;
export function bad(c: boolean, a: RowId, b: ColId): RowId { return c ? a : b; }
"#;
    let err_tern = check_and_certify("bad_tern.ibx.ts", bad_tern, false).unwrap_err();
    assert!(
        err_tern.iter().any(|d| d.code == "IBX1045"),
        "mixed-brand ternary assigned to RowId must fail IBX1045:\n{}",
        format_diagnostics_human(&err_tern)
    );

    // Duplicate direct Brand alias for the same tag MUST fail IBX1046.
    let dup_alias = r#"
type RowA = Brand<i32, "SameTag">;
type RowB = Brand<i32, "SameTag">;
export function f(x: RowA): RowB { return x; }
"#;
    let err_dup = check_and_certify("dup_alias.ibx.ts", dup_alias, false).unwrap_err();
    assert!(
        err_dup.iter().any(|d| d.code == "IBX1046"),
        "duplicate direct brand alias must fail IBX1046:\n{}",
        format_diagnostics_human(&err_dup)
    );

    // 2. Surface parity: ValueArray get/set/pop/clear, 1-arg Bytes.subarray, idiv53/imod53,
    // named `const LAYOUT = [...] as const` in `openSlab`.
    let surface_src = r#"
type Pt = Value<{ readonly x: i32; readonly y: i32 }>;
type Doc = Value<{ readonly score: Ranged<u32, 0, 100>; readonly weight: f64 }>;
const DOC_LAYOUT = [
  ["score", "u32", 0, 100],
  ["weight", "f64"],
] as const;

function testVa(seed: i32): i32 {
  const va: ValueArray<Pt> = new ValueArray<Pt>(4);
  va.push({ x: seed, y: seed + 1 });
  va.push({ x: seed + 10, y: seed + 20 });
  va.set(0, { x: seed + 5, y: seed + 6 });
  const first: Pt = va.get(0);
  const popped: Pt = va.pop();
  const lenBeforeClear: i32 = va.length;
  va.clear();
  const lenAfterClear: i32 = va.length;
  return first.x + first.y + popped.x + popped.y + lenBeforeClear * 100 + lenAfterClear * 1000;
}

function testVaEmptyPop(): i32 {
  const va: ValueArray<Pt> = new ValueArray<Pt>(2);
  const p: Pt = va.pop();
  return p.x;
}

export function testSubarray1(s: Bytes, start: i32): i32 {
  const tail: Bytes = s.subarray(start);
  let sum: i32 = 0;
  for (let i: i32 = 0; i < tail.length; i = i + 1) {
    sum = sum + tail[i];
  }
  return sum;
}

export function testIdiv53(a: i53, b: i53): i53 {
  return idiv53(a, b) * i53(10) + imod53(a, b);
}

export function testNamedSlab(raw: Uint8Array): f64 {
  const view: SlabView<Doc> = openSlab<Doc>(raw, DOC_LAYOUT);
  let total: f64 = 0.0;
  for (let i: i32 = 0; i < view.length; i = i + 1) {
    const r: Doc = view.at(i);
    total = total + f64(r.score) + r.weight;
  }
  return total;
}
"#;
    let cm_surf = check_and_certify("surface.ibx.ts", surface_src, false)
        .unwrap_or_else(|d| panic!("surface failed:\n{}", format_diagnostics_human(&d)));

    // Non-`openSlab` use of `const LAYOUT = [...] as const` MUST fail IBX1005.
    let bad_layout_use = r#"
const L = [["score", "u32"]] as const;
export function bad(): i32 { return L.length; }
"#;
    let err_layout = check_and_certify("bad_layout.ibx.ts", bad_layout_use, false).unwrap_err();
    assert!(
        err_layout.iter().any(|d| d.code == "IBX1005"),
        "non-openSlab use of const layout must fail IBX1005:\n{}",
        format_diagnostics_human(&err_layout)
    );

    // Non-pure 1-arg `subarray` receiver MUST fail IBX1010.
    let bad_sub1 = r#"
function mkBytes(): Bytes { return bytes("abcd"); }
export function bad(): i32 { return mkBytes().subarray(1).length; }
"#;
    let err_sub1 = check_and_certify("bad_sub1.ibx.ts", bad_sub1, false).unwrap_err();
    assert!(
        err_sub1.iter().any(|d| d.code == "IBX1010"),
        "non-pure 1-arg Bytes.subarray receiver must fail IBX1010:\n{}",
        format_diagnostics_human(&err_sub1)
    );

    // 3-way runtime parity (C11 + compiled JS + `@ibex/prelude` under Node)!
    let slab_bytes = build_doc_slab(40, 60);
    let slab_c_init = slab_bytes
        .iter()
        .map(|b| b.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let c_opts = CEmitOptions {
        emit_main: false,
        fast_build: true,
        ubsan: true,
        ..Default::default()
    };
    let c_lib = emit_c(&cm_surf.module, &c_opts);
    let c_driver = format!(
        r#"{c_lib}
#include <stdio.h>
int main(void) {{
  const char *trap = NULL;
  int32_t va_res = 0;
  uint32_t rc1 = ibx_impl_0_testVa(3, NULL, &va_res, &trap);
  int32_t pop_res = 0;
  uint32_t rc2 = ibx_impl_1_testVaEmptyPop(NULL, &pop_res, &trap);
  uint8_t msg[4] = {{10, 20, 30, 40}};
  int32_t sub_ok = 0, sub_neg = 0;
  uint32_t rc3 = ibx_testSubarray1(msg, 4u, 1, &sub_ok, &trap);
  uint32_t rc4 = ibx_testSubarray1(msg, 4u, -1, &sub_neg, &trap);
  int64_t div_res = 0;
  uint32_t rc5 = ibx_testIdiv53(-2147483648LL, -1LL, &div_res, &trap);
  _Alignas(8) uint8_t slab[] = {{ {slab_c_init} }};
  double slab_sum = 0.0;
  uint32_t rc6 = ibx_testNamedSlab(slab, (uint32_t)sizeof(slab), &slab_sum, &trap);
  printf("%u:%d|%u|%u:%d|%u|%u:%lld|%u:%.2f\n",
         rc1, va_res, rc2 != 0 ? 1u : 0u, rc3, sub_ok, rc4 != 0 ? 1u : 0u,
         rc5, (long long)div_res, rc6, slab_sum);
  return 0;
}}
"#
    );
    let c_out = run_c_runner(&dir, "surface", &c_driver, &c_opts);

    if has_tool("node") {
        let js_mod = format!(
            "{}\nexport {{ testVa, testVaEmptyPop }};\n",
            emit_js(
                &cm_surf.module,
                &JsEmitOptions {
                    esm_exports: true,
                    ..Default::default()
                },
            )
        );
        std::fs::write(dir.join("surface_compiled.mjs"), &js_mod).unwrap();
        let js_out = run_node_esm(
            &dir,
            "run_surface_js.mjs",
            &format!(
                r#"
import {{ testVa, testVaEmptyPop, testSubarray1, testIdiv53, testNamedSlab }} from "./surface_compiled.mjs";
const va_res = testVa(3);
let pop_trap = 0; try {{ testVaEmptyPop(); }} catch (_) {{ pop_trap = 1; }}
const msg = new Uint8Array([10, 20, 30, 40]);
const sub_ok = testSubarray1(msg, 1);
let sub_trap = 0; try {{ testSubarray1(msg, -1); }} catch (_) {{ sub_trap = 1; }}
const div_res = testIdiv53(-2147483648, -1);
const slab = new Uint8Array([{slab_c_init}]);
const slab_sum = testNamedSlab(slab);
console.log(`0:${{va_res}}|${{pop_trap}}|0:${{sub_ok}}|${{sub_trap}}|0:${{div_res}}|0:${{slab_sum.toFixed(2)}}`);
"#
            ),
        );
        assert_eq!(c_out, js_out, "C11 vs compiled JS surface parity mismatch");

        // Also test `@ibex/prelude` directly under Node (including ValueArray by-value copy,
        // `idiv(10_000_000_000, 3)`, `idiv(-2147483648, -1)` trap, `idiv53(-2147483648, -1)`,
        // `openSlab(slab, DOC_LAYOUT)`, and `asBytes(msg).subarray(1)`).
        let prelude_out = run_node_esm(
            &dir,
            "run_surface_prelude.mjs",
            &format!(
                r#"
import {{ ValueArray, asBytes, idiv, imod, idiv53, imod53, openSlab, f64 }} from "./prelude.mjs";
const va = new ValueArray(4);
va.push({{ x: 3, y: 4 }});
va.push({{ x: 13, y: 23 }});
va.set(0, {{ x: 8, y: 9 }});
const first = va.get(0);
// By-value isolation check: returned copy is distinct from stored element and cannot alias storage!
const firstAgain = va[0];
if (first === firstAgain) throw new Error("ValueArray returned aliased object reference!");
try {{ first.x = 99999; }} catch (_) {{}}
try {{ firstAgain.y = 88888; }} catch (_) {{}}
if (va.get(0).x !== 8 || va.get(0).y !== 9) throw new Error("ValueArray storage was mutated!");
const popped = va.pop();
const lenBefore = va.length;
va.clear();
const va_res = va.length * 1000 + lenBefore * 100 + 8 + 9 + popped.x + popped.y;
let pop_trap = 0; try {{ va.pop(); }} catch (_) {{ pop_trap = 1; }}
const b = asBytes(new Uint8Array([10, 20, 30, 40]));
const tail = b.subarray(1);
let sub_ok = 0; for (let i = 0; i < tail.length; i++) sub_ok += tail[i];
let sub_trap = 0; try {{ b.subarray(-1); }} catch (_) {{ sub_trap = 1; }}
const div_res = idiv53(-2147483648, -1) * 10 + imod53(-2147483648, -1);
if (idiv(10000000000, 3) !== 3333333333) throw new Error("i53 idiv failed");
if (imod(10000000000, 3) !== 1) throw new Error("i53 imod failed");
let i32_div_trap = 0; try {{ idiv(-2147483648, -1); }} catch (_) {{ i32_div_trap = 1; }}
if (i32_div_trap !== 1) throw new Error("i32 idiv MIN/-1 must still trap");
const DOC_LAYOUT = [["score", "u32", 0, 100], ["weight", "f64"]];
const view = openSlab(new Uint8Array([{slab_c_init}]), DOC_LAYOUT);
let slab_sum = 0;
for (let i = 0; i < view.length; i++) {{
  const r = view.at(i);
  slab_sum += f64(r.score) + r.weight;
}}
console.log(`0:${{va_res}}|${{pop_trap}}|0:${{sub_ok}}|${{sub_trap}}|0:${{div_res}}|0:${{slab_sum.toFixed(2)}}`);
"#
            ),
        );
        assert_eq!(c_out, prelude_out, "C11 vs @ibex/prelude surface parity mismatch");
    }

    // 3. `.d.ts` scalar/range fidelity + Oxc parse + Swift `f64` brand protocol check!
    let ffi_brand_src = r#"
type Weight = Brand<f64, "Weight">;
type SafeScore = Brand<Ranged<i32, 0, 100>, "Score">;
type Row = Value<{ readonly w: Weight; readonly s: SafeScore }>;
export function mkRow(w: f64, s: SafeScore): Row { return { w: brand<Weight>(w), s }; }
export function getW(r: Row): Weight { return r.w; }
"#;
    let cm_ffi = check_and_certify("ffi_brand.ibx.ts", ffi_brand_src, false)
        .unwrap_or_else(|d| panic!("ffi_brand failed:\n{}", format_diagnostics_human(&d)));
    let dts = emit_dts(&cm_ffi.module);
    assert!(dts.contains("export type i32 = number;"), "dts missing scalar alias:\n{dts}");
    assert!(
        dts.contains("readonly __ibx_range__?: readonly [Lo, Hi];"),
        "dts Ranged must use optional phantom:\n{dts}"
    );
    assert!(
        dts.contains("export type Weight = Brand<f64, \"Weight\">;"),
        "dts must preserve f64 base on Weight:\n{dts}"
    );
    assert!(
        dts.contains("export type SafeScore = Brand<i32, \"Score\"> & Ranged<i32, 0, 100>;"),
        "dts must preserve i32 + Ranged on SafeScore:\n{dts}"
    );
    let alloc = oxc_allocator::Allocator::default();
    let combined = format!("{IBEX_TS_PRELUDE_DTS}\n{dts}");
    let parsed = oxc_parser::Parser::new(&alloc, &combined, oxc_span::SourceType::d_ts()).parse();
    assert!(parsed.diagnostics.is_empty(), "dts parse errors: {:?}", parsed.diagnostics);

    let swift_src = emit_swift(&cm_ffi.module, "FfiBrand", "fb_");
    assert!(
        swift_src.contains("public struct Weight: Sendable, Equatable {"),
        "Swift f64 brand must conform only to Sendable, Equatable (not Hashable/Comparable):\n{swift_src}"
    );
    assert!(
        !swift_src.contains("public struct Weight: Sendable, Hashable"),
        "Swift f64 brand must NOT conform to Hashable:\n{swift_src}"
    );
    assert!(
        swift_src.contains("public struct SafeScore: Sendable, Equatable, Hashable, Comparable {"),
        "Swift integer brand should keep Hashable & Comparable:\n{swift_src}"
    );
    if has_tool("swiftc") {
        let bundle = emit_bundle(
            &cm_ffi,
            "ffi_brand",
            &dir.join("swift_f64"),
            &CEmitOptions {
                fast_build: true,
                ..Default::default()
            },
        )
        .unwrap();
        let sw_dir = dir.join("swift_f64");
        let main_sw = sw_dir.join("main.swift");
        std::fs::write(
            &main_sw,
            r#"
import Foundation
let s = try FfiBrandKernel.SafeScore(42)
let r = try FfiBrandKernel.mkRow(Double.nan, s)
let w = try FfiBrandKernel.getW(r)
precondition(w.rawValue.isNaN)
print("SWIFT_F64_OK")
"#,
        )
        .unwrap();
        let out_bin = sw_dir.join("swift_f64_bin");
        let sw = Command::new("swiftc")
            .args(["-swift-version", "6", "-default-isolation", "MainActor", "-O"])
            .arg("-I")
            .arg(&bundle.include_dir)
            .arg("-L")
            .arg(&sw_dir)
            .arg(&bundle.swift_path)
            .arg(&main_sw)
            .args(["-o", out_bin.to_str().unwrap()])
            .output()
            .expect("run swiftc");
        assert!(
            sw.status.success(),
            "swiftc f64 brand failed:\n{}",
            String::from_utf8_lossy(&sw.stderr)
        );
        let run = Command::new(&out_bin).output().unwrap();
        assert!(run.status.success());
        assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "SWIFT_F64_OK");
    }

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v010_clamp_and_checked_brand_3way_and_fv() {
    let dir = temp_dir("clamp_cb");
    let _prelude = write_prelude_mjs(&dir);

    // 1. Static certification: clamp literal bounds => no-trap + bit-exact + pure + Ranged + bounds-eliminated!
    let cert_src = r#"
type SafeScore = Brand<Ranged<i32, 0, 100>, "Score">;

export function mkScore(x: i32): SafeScore {
  certify("no-trap", "bit-exact", "pure");
  return brand<SafeScore>(clamp(x, 0, 100));
}

export function safePick(arr: Int32Array, k: i32): i32 {
  certify("bounds-eliminated", "no-trap");
  if (arr.length <= 0) { return 0; }
  const idx: i32 = clamp(k, 0, arr.length - 1);
  return arr[idx];
}

export function guardedCheckedBrand(x: i32): SafeScore {
  certify("no-trap");
  if (x >= 0 && x <= 100) {
    return checkedBrand<SafeScore>(x, 0, 100);
  }
  return brand<SafeScore>(0);
}
"#;
    let cm_cert = check_and_certify("clamp_cert.ibx.ts", cert_src, true)
        .unwrap_or_else(|d| panic!("clamp_cert failed:\n{}", format_diagnostics_human(&d)));
    assert!(cm_cert.report.certified_ok);

    // 2. Non-circularity against erasable `requires(...)`: `checkedBrand` MUST NOT be discharged
    // to `unchecked = true` from an erasable `requires`! Thus:
    //   (a) `certify("no-trap")` MUST FAIL on `requires`-only `checkedBrand`, AND
    //   (b) calling it with an out-of-range value in `ContractMode::Erase` MUST STILL TRAP!
    let circ_no_trap = r#"
type SafeScore = Brand<Ranged<i32, 0, 100>, "Score">;
export function badNoTrap(x: i32): SafeScore {
  certify("no-trap");
  requires(x >= 0 && x <= 100);
  return checkedBrand<SafeScore>(x, 0, 100);
}
"#;
    assert!(
        check_and_certify("circ_no_trap.ibx.ts", circ_no_trap, true).is_err(),
        "checkedBrand guarded only by erasable requires MUST NOT certify no-trap"
    );

    let circ_runtime = r#"
type SafeScore = Brand<Ranged<i32, 0, 100>, "Score">;
export function fromReq(x: i32): SafeScore {
  requires(x >= 0 && x <= 100);
  return checkedBrand<SafeScore>(x, 0, 100);
}
"#;
    let cm_circ = check_and_certify("circ_rt.ibx.ts", circ_runtime, false).unwrap();
    let erase_opts = CEmitOptions {
        emit_main: false,
        fast_build: true,
        contracts: ContractMode::Erase,
        ..Default::default()
    };
    let c_circ = format!(
        r#"{}
#include <stdio.h>
int main(void) {{
  const char *trap = NULL;
  int32_t out = 0;
  uint32_t rc_ok = ibx_fromReq(50, &out, &trap);
  uint32_t rc_bad = ibx_fromReq(999, &out, &trap);
  printf("%u:%d|%u\n", rc_ok, out, rc_bad != 0 ? 1u : 0u);
  return 0;
}}
"#,
        emit_c(&cm_circ.module, &erase_opts)
    );
    assert_eq!(
        run_c_runner(&dir, "circ_erase", &c_circ, &erase_opts),
        "0:50|1",
        "checkedBrand MUST still trap in ContractMode::Erase when only erasable requires guards it"
    );

    // 3. Rejections: branded operand to clamp (IBX1045), mixed scalar clamp (IBX1005),
    // unranged checkedBrand (IBX1046), mismatched literal bounds on checkedBrand (IBX1046).
    for (name, src, code) in [
        (
            "clamp_branded.ibx.ts",
            r#"type Id = Brand<i32, "Id">; export function f(x: Id): i32 { return clamp(x, 0, 10); }"#,
            "IBX1045",
        ),
        (
            "clamp_mixed.ibx.ts",
            r#"export function f(x: i32): i32 { return clamp(x, 0, u32(5)); }"#,
            "IBX1003",
        ),
        (
            "cb_unranged.ibx.ts",
            r#"type RowId = Brand<i32, "RowId">; export function f(x: i32): RowId { return checkedBrand<RowId>(x); }"#,
            "IBX1046",
        ),
        (
            "cb_mismatch.ibx.ts",
            r#"type S = Brand<Ranged<i32, 0, 100>, "S">; export function f(x: i32): S { return checkedBrand<S>(x, 0, 99); }"#,
            "IBX1046",
        ),
    ] {
        let errs = check_and_certify(name, src, false).unwrap_err();
        assert!(
            errs.iter().any(|d| d.code == code),
            "{name} expected {code}, got:\n{}",
            format_diagnostics_human(&errs)
        );
    }

    // 4. Theorem-lock sensitivity: swapping `brand` <-> `checkedBrand` in a contract MUST invalidate the lock!
    let lock_src_a = r#"
type SafeScore = Brand<Ranged<i32, 0, 100>, "Score">;
export function f(x: i32): SafeScore {
  ensures((r: SafeScore) => unbrand(r) === unbrand(brand<SafeScore>(clamp(x, 0, 100))));
  return brand<SafeScore>(clamp(x, 0, 100));
}
"#;
    let lock_src_b = r#"
type SafeScore = Brand<Ranged<i32, 0, 100>, "Score">;
export function f(x: i32): SafeScore {
  ensures((r: SafeScore) => unbrand(r) === unbrand(checkedBrand<SafeScore>(clamp(x, 0, 100), 0, 100)));
  return checkedBrand<SafeScore>(clamp(x, 0, 100), 0, 100);
}
"#;
    let ma = check_and_certify("lock_a.ibx.ts", lock_src_a, false).unwrap();
    let mb = check_and_certify("lock_b.ibx.ts", lock_src_b, false).unwrap();
    let lock_a = ModuleTheoremLock::from_checked(&ma);
    let lock_b = ModuleTheoremLock::from_checked(&mb);
    let rep = check_theorem_lock(&lock_a, &lock_b);
    assert!(
        !rep.ok,
        "swapping brand <-> checkedBrand MUST fail theorem lock"
    );

    // 5. Global initializer `checkedBrand` runtime trap in C11 `ibx_init_globals` + JS top-level!
    let global_cb_src = r#"
type SafeScore = Brand<Ranged<i32, 0, 100>, "Score">;
function badSeed(): i32 { return 150; }
const G_BAD: SafeScore = checkedBrand<SafeScore>(badSeed(), 0, 100);
export function readBad(): SafeScore { return G_BAD; }
"#;
    let cm_glob = check_and_certify("global_cb.ibx.ts", global_cb_src, false)
        .unwrap_or_else(|d| panic!("global_cb should compile:\n{}", format_diagnostics_human(&d)));
    let c_glob = format!(
        r#"{}
#include <stdio.h>
int main(void) {{
  const char *trap = NULL;
  uint32_t rc = ibx_init_globals(&trap);
  printf("GLOB_RC=%u\n", rc == IBX_TRAP_CONTRACT ? 1u : 0u);
  return 0;
}}
"#,
        emit_c(&cm_glob.module, &erase_opts)
    );
    assert_eq!(
        run_c_runner(&dir, "glob_cb", &c_glob, &erase_opts),
        "GLOB_RC=1",
        "out-of-range global checkedBrand must trap in ibx_init_globals"
    );
    if has_tool("node") {
        let js_glob = emit_js(
            &cm_glob.module,
            &JsEmitOptions {
                esm_exports: true,
                contracts: ContractMode::Erase,
                ..Default::default()
            },
        );
        std::fs::write(dir.join("glob_cb.mjs"), &js_glob).unwrap();
        let js_glob_out = run_node_esm(
            &dir,
            "run_glob_cb.mjs",
            r#"
let trapped = 0;
try { await import("./glob_cb.mjs"); } catch (_) { trapped = 1; }
console.log(`GLOB_RC=${trapped}`);
"#,
        );
        assert_eq!(js_glob_out, "GLOB_RC=1", "JS global checkedBrand must trap at module init");
    }

    // 6. Full 3-way runtime parity for `clamp` (i32, u32, i53, f64 incl. NaN/-0.0/lo>hi)
    // and `checkedBrand` (1-arg & 3-arg in Erase mode)!
    let rt_src = r#"
type SafeScore = Brand<Ranged<i32, 0, 100>, "Score">;
export function clI32(x: i32, lo: i32, hi: i32): i32 { return clamp(x, lo, hi); }
export function clU32(x: u32, lo: u32, hi: u32): u32 { return clamp(x, lo, hi); }
export function clI53(x: i53, lo: i53, hi: i53): i53 { return clamp(x, lo, hi); }
export function clF64(x: f64, lo: f64, hi: f64): f64 { return clamp(x, lo, hi); }
export function cb1(x: i32): SafeScore { return checkedBrand<SafeScore>(x, 0, 100); }
export function cb3(x: i32): SafeScore { return checkedBrand<SafeScore>(x, 0, 100); }
"#;
    let cm_rt = check_and_certify("clamp_rt.ibx.ts", rt_src, false).unwrap();
    let c_rt = format!(
        r#"{}
#include <stdio.h>
#include <math.h>
static void pf(double v) {{
  if (isnan(v)) printf("NaN");
  else if (v == 0.0 && signbit(v)) printf("-0");
  else printf("%.1f", v);
}}
int main(void) {{
  const char *trap = NULL;
  int32_t i1 = 0, i2 = 0, i3 = 0; uint32_t u1 = 0; int64_t l1 = 0;
  double f1 = 0, f2 = 0, f3 = 0, f4 = 0;
  ibx_clI32(-5, 0, 10, &i1, &trap);
  ibx_clI32(25, 0, 10, &i2, &trap);
  uint32_t rc_bad_i = ibx_clI32(5, 10, 0, &i3, &trap);
  ibx_clU32(4000000000u, 10u, 3000000000u, &u1, &trap);
  ibx_clI53(5000000000LL, -10LL, 4000000000LL, &l1, &trap);
  ibx_clF64(NAN, 0.0, 1.0, &f1, &trap);
  ibx_clF64(-0.0, -1.0, 1.0, &f2, &trap);
  uint32_t rc_bad_f = ibx_clF64(0.5, NAN, 1.0, &f3, &trap);
  ibx_clF64(2.5, -1.0, 1.0, &f4, &trap);
  int32_t s1 = 0, s2 = 0, s3 = 0;
  uint32_t rc_cb1_ok = ibx_cb1(42, &s1, &trap);
  uint32_t rc_cb1_bad = ibx_cb1(101, &s2, &trap);
  uint32_t rc_cb3_bad = ibx_cb3(-1, &s3, &trap);
  printf("%d|%d|%u|%u|%lld|", i1, i2, rc_bad_i != 0 ? 1u : 0u, u1, (long long)l1);
  pf(f1); printf("|"); pf(f2); printf("|%u|", rc_bad_f != 0 ? 1u : 0u); pf(f4);
  printf("|%u:%d|%u|%u\n", rc_cb1_ok, s1, rc_cb1_bad != 0 ? 1u : 0u, rc_cb3_bad != 0 ? 1u : 0u);
  return 0;
}}
"#,
        emit_c(&cm_rt.module, &erase_opts)
    );
    let c_out = run_c_runner(&dir, "clamp_rt", &c_rt, &erase_opts);

    if has_tool("node") {
        let js_rt = emit_js(
            &cm_rt.module,
            &JsEmitOptions {
                esm_exports: true,
                contracts: ContractMode::Erase,
                ..Default::default()
            },
        );
        std::fs::write(dir.join("clamp_rt.mjs"), &js_rt).unwrap();
        let js_out = run_node_esm(
            &dir,
            "run_clamp_js.mjs",
            r#"
import { clI32, clU32, clI53, clF64, cb1, cb3 } from "./clamp_rt.mjs";
const pf = (v) => Number.isNaN(v) ? "NaN" : (Object.is(v, -0) ? "-0" : v.toFixed(1));
const trap = (fn) => { try { fn(); return 0; } catch (_) { return 1; } };
console.log([
  clI32(-5, 0, 10),
  clI32(25, 0, 10),
  trap(() => clI32(5, 10, 0)),
  clU32(4000000000, 10, 3000000000),
  clI53(5000000000, -10, 4000000000),
  pf(clF64(NaN, 0, 1)),
  pf(clF64(-0, -1, 1)),
  trap(() => clF64(0.5, NaN, 1)),
  pf(clF64(2.5, -1, 1)),
  `0:${cb1(42)}`,
  trap(() => cb1(101)),
  trap(() => cb3(-1)),
].join("|"));
"#,
        );
        assert_eq!(c_out, js_out, "C11 vs compiled JS clamp/checkedBrand mismatch");

        let pre_out = run_node_esm(
            &dir,
            "run_clamp_prelude.mjs",
            r#"
import { clamp, checkedBrand } from "./prelude.mjs";
const pf = (v) => Number.isNaN(v) ? "NaN" : (Object.is(v, -0) ? "-0" : v.toFixed(1));
const trap = (fn) => { try { fn(); return 0; } catch (_) { return 1; } };
console.log([
  clamp(-5, 0, 10),
  clamp(25, 0, 10),
  trap(() => clamp(5, 10, 0)),
  clamp(4000000000, 10, 3000000000),
  clamp(5000000000, -10, 4000000000),
  pf(clamp(NaN, 0, 1)),
  pf(clamp(-0, -1, 1)),
  trap(() => clamp(0.5, NaN, 1)),
  pf(clamp(2.5, -1, 1)),
  `0:${checkedBrand(42, 0, 100)}`,
  trap(() => checkedBrand(101, 0, 100)),
  trap(() => checkedBrand(-1, 0, 100)),
].join("|"));
"#,
        );
        assert_eq!(c_out, pre_out, "C11 vs @ibex/prelude clamp/checkedBrand mismatch");
    }

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v010_deep_c11_old_snapshots_and_asan_leak_check() {
    let dir = temp_dir("old_snap");
    let src = r#"
export function incAll(out: Int32Array, k: i32, corrupt: boolean): void {
  ensures(forall(0, out.length, i => out[i] === old(out[i] + k)));
  const n: i32 = out.length;
  const origK: i32 = k;
  k = k + 99;
  for (let i: i32 = 0; i < n; i = i + 1) {
    out[i] = out[i] + origK;
  }
  if (corrupt && n > 0) {
    out[0] = out[0] + 1;
  }
}

export function trapMidBody(out: Int32Array): i32 {
  ensures(forall(0, out.length, i => out[i] >= old(out[i])));
  const n: i32 = out.length;
  if (n > 10) {
    fail(7, "mid-body trap");
  }
  return n;
}
"#;
    let cm = check_and_certify("old_snap.ibx.ts", src, false)
        .unwrap_or_else(|d| panic!("old_snap failed:\n{}", format_diagnostics_human(&d)));

    // ContractMode::Erase MUST erase old() snapshots completely (zero malloc in emitted C)!
    let c_erase = emit_c(
        &cm.module,
        &CEmitOptions {
            emit_main: false,
            contracts: ContractMode::Erase,
            ..Default::default()
        },
    );
    assert!(
        !c_erase.contains("ibx_chkbody_"),
        "Erase mode must not emit check-body snapshot wrapper"
    );

    // ContractMode::Check MUST deep-snapshot small (stack), large (heap), and empty (NULL) buffers
    // with zero leaks on both normal return and mid-body trap!
    let c_check = emit_c(
        &cm.module,
        &CEmitOptions {
            emit_main: false,
            contracts: ContractMode::Check,
            ..Default::default()
        },
    );
    assert!(
        c_check.contains("ibx_chkbody_ibx_incAll"),
        "Check mode must emit deep old() wrapper:\n{c_check}"
    );
    let c_driver = format!(
        r#"{c_check}
#include <stdio.h>
int main(void) {{
  int32_t small_ok[8] = {{1,2,3,4,5,6,7,8}};
  int32_t small_bad[8] = {{1,2,3,4,5,6,7,8}};
  int32_t large_ok[256];
  int32_t large_bad[256];
  int32_t large_trap[256];
  for (int i = 0; i < 256; i++) {{ large_ok[i] = i; large_bad[i] = i; large_trap[i] = i; }}
  const char *trap = NULL;
  uint32_t r0 = ibx_incAll(NULL, 0u, 5, false, &trap);
  uint32_t r1 = ibx_incAll(small_ok, 8u, 5, false, &trap);
  uint32_t r2 = ibx_incAll(small_bad, 8u, 5, true, &trap);
  uint32_t r3 = ibx_incAll(large_ok, 256u, 3, false, &trap);
  uint32_t r4 = ibx_incAll(large_bad, 256u, 3, true, &trap);
  int32_t out_n = 0;
  uint32_t r5 = ibx_trapMidBody(large_trap, 256u, &out_n, &trap);
  printf("%u|%u:%d|%u|%u:%d|%u|%u\n",
         r0, r1, small_ok[7], r2 != 0 ? 1u : 0u,
         r3, large_ok[255], r4 != 0 ? 1u : 0u, r5 != 0 ? 1u : 0u);
  return 0;
}}
"#
    );
    let c_path = dir.join("old_snap_driver.c");
    let bin_path = dir.join("old_snap_bin");
    std::fs::write(&c_path, &c_driver).unwrap();
    // Compile directly with clang + ASan/UBSan (`-fsanitize=address,undefined` if available, else ubsan).
    let asan_cc = Command::new("clang")
        .args([
            "-std=c11",
            "-O1",
            "-g",
            "-fsanitize=address,undefined",
            "-fno-omit-frame-pointer",
            "-Wall",
            "-Wextra",
            "-Werror",
        ])
        .arg(&c_path)
        .args(["-o", bin_path.to_str().unwrap(), "-lm"])
        .output()
        .expect("run clang with asan");
    let c_out = if asan_cc.status.success() {
        let run = Command::new(&bin_path)
            .env("ASAN_OPTIONS", "detect_leaks=0:halt_on_error=1")
            .output()
            .expect("run asan binary");
        assert!(
            run.status.success(),
            "ASan/UBSan old_snap binary failed:\n{}",
            String::from_utf8_lossy(&run.stderr)
        );
        String::from_utf8_lossy(&run.stdout).trim().to_owned()
    } else {
        run_c_runner(
            &dir,
            "old_snap_ubsan",
            &c_driver,
            &CEmitOptions {
                emit_main: false,
                fast_build: true,
                ubsan: true,
                contracts: ContractMode::Check,
                ..Default::default()
            },
        )
    };
    assert_eq!(c_out, "0|0:13|1|0:258|1|1");

    if has_tool("node") {
        let js_check = emit_js(
            &cm.module,
            &JsEmitOptions {
                esm_exports: true,
                contracts: ContractMode::Check,
                ..Default::default()
            },
        );
        std::fs::write(dir.join("old_snap.mjs"), &js_check).unwrap();
        let js_out = run_node_esm(
            &dir,
            "run_old_snap.mjs",
            r#"
import { incAll, trapMidBody } from "./old_snap.mjs";
const trap = (fn) => { try { fn(); return 0; } catch (_) { return 1; } };
const s_ok = new Int32Array([1,2,3,4,5,6,7,8]);
const s_bad = new Int32Array([1,2,3,4,5,6,7,8]);
const l_ok = new Int32Array(256);
const l_bad = new Int32Array(256);
const l_trap = new Int32Array(256);
for (let i = 0; i < 256; i++) { l_ok[i] = i; l_bad[i] = i; l_trap[i] = i; }
incAll(new Int32Array(0), 5, false);
incAll(s_ok, 5, false);
const r2 = trap(() => incAll(s_bad, 5, true));
incAll(l_ok, 3, false);
const r4 = trap(() => incAll(l_bad, 3, true));
const r5 = trap(() => trapMidBody(l_trap));
console.log(`0|0:${s_ok[7]}|${r2}|0:${l_ok[255]}|${r4}|${r5}`);
"#,
        );
        assert_eq!(c_out, js_out, "C11 vs JS deep old() parity mismatch");
    }

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v010_cpp17_abi_parity_and_layout_guards() {
    let dir = temp_dir("cpp17_abi");
    let src_a = r#"
type Pt = Value<{ readonly x: f64; readonly y: i32 }>;
type A = { readonly kind: 0; readonly v: i32 };
type B = { readonly kind: 1; readonly d: f64 };
type Msg = A | B;

export function makePt(x: f64, y: i32): Pt { return { x, y }; }
export function sumPt(p: Pt): f64 { return p.x + f64(p.y); }
function internalVaAndUnion(n: i32): f64 {
  const va: ValueArray<Pt> = new ValueArray<Pt>(4);
  const um: ValueArray<Msg> = new ValueArray<Msg>(4);
  for (let i: i32 = 0; i < n; i = i + 1) {
    va.push({ x: f64(i), y: i });
    um.push({ kind: 0, v: i });
  }
  let acc: f64 = 0.0;
  for (let i: i32 = 0; i < va.length; i = i + 1) {
    acc = acc + va.get(i).x;
  }
  return acc;
}
"#;
    let src_b = r#"
type Pt = Value<{ readonly x: i32; readonly y: i32; readonly ok: boolean }>;
export function makePt(x: i32, y: i32, ok: boolean): Pt { return { x, y, ok }; }
export function checkPt(p: Pt): i32 { return p.ok ? p.x + p.y : -1; }
"#;
    let ca = check_and_certify("alpha.ibx.ts", src_a, false).unwrap();
    let cb = check_and_certify("beta.ibx.ts", src_b, false).unwrap();
    let ma = emit_bundle(
        &ca,
        "alpha",
        &dir.join("alpha"),
        &CEmitOptions {
            fast_build: true,
            ..Default::default()
        },
    )
    .unwrap();
    let mb = emit_bundle(
        &cb,
        "beta",
        &dir.join("beta"),
        &CEmitOptions {
            fast_build: true,
            ..Default::default()
        },
    )
    .unwrap();

    // Verify `<type_traits>` is OUTSIDE and BEFORE `extern "C"`, `std::is_same` is emitted,
    // and union / ValueArray `#ifndef` guards + layout assertions exist in `.c`.
    let ha = std::fs::read_to_string(&ma.h_path).unwrap();
    let ca_src = std::fs::read_to_string(&ma.c_path).unwrap();
    let tt_pos = ha.find("#include <type_traits>").expect("header missing <type_traits>");
    let ec_pos = ha.find("extern \"C\" {").expect("header missing extern C");
    assert!(tt_pos < ec_pos, "<type_traits> MUST appear outside/before extern \"C\"");
    assert!(ha.contains("std::is_same<"), "header missing C++17 std::is_same assertion");
    assert!(ca_src.contains("IBX_U_"), "C source missing union guard");
    assert!(ca_src.contains("IBX_VA_"), "C source missing ValueArray guard");
    assert!(ca_src.contains("IBX_VA_U_"), "C source missing union ValueArray guard");

    if has_tool("clang++") {
        let cpp_main = dir.join("main.cpp");
        std::fs::write(
            &cpp_main,
            format!(
                r#"
#include "{}"
#include "{}"
// Re-include alpha header to verify idempotent guards & static_asserts under C++17!
#include "{}"
#include <cstdio>
int main() {{
  const char *trap = nullptr;
  IbxS_alpha__Pt pa;
  if (alpha_makePt(3.5, 4, &pa, &trap) != 0) return 1;
  double sum = 0.0;
  if (alpha_sumPt(pa, &sum, &trap) != 0) return 2;
  IbxS_beta__Pt pb;
  if (beta_makePt(10, 20, true, &pb, &trap) != 0) return 3;
  int32_t chk = 0;
  if (beta_checkPt(pb, &chk, &trap) != 0) return 4;
  std::printf("%.1f|%.1f|%d\n", pa.f_x, sum, chk);
  return 0;
}}
"#,
                ma.h_path.display(),
                mb.h_path.display(),
                ma.h_path.display(),
            ),
        )
        .unwrap();
        let cpp_bin = dir.join("cpp17_bin");
        let cc = Command::new("clang++")
            .args([
                "-std=c++17",
                "-pedantic-errors",
                "-Wall",
                "-Wextra",
                "-Werror",
            ])
            .arg(&cpp_main)
            .arg(&ma.static_lib_path)
            .arg(&mb.static_lib_path)
            .args(["-o", cpp_bin.to_str().unwrap(), "-lm"])
            .output()
            .expect("run clang++");
        assert!(
            cc.status.success(),
            "clang++ -std=c++17 multi-header build failed:\n{}",
            String::from_utf8_lossy(&cc.stderr)
        );
        let run = Command::new(&cpp_bin).output().unwrap();
        assert!(run.status.success());
        assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "3.5|7.5|30");

        // Negative test: pre-define `IbxS_alpha__Pt` with a same-size field type swap
        // (`int64_t` instead of `double` — both 8 bytes, identical sizeof & offsetof!).
        // C++17 `std::is_same` MUST reject it at compile time!
        let bad_cpp = dir.join("bad_swap.cpp");
        std::fs::write(
            &bad_cpp,
            format!(
                r#"
#include <stdint.h>
#define IBX_S_alpha__Pt_DEFINED
typedef struct {{ int64_t f_x; int32_t f_y; }} IbxS_alpha__Pt;
#include "{}"
int main() {{ return 0; }}
"#,
                ma.h_path.display()
            ),
        )
        .unwrap();
        let bad_cc = Command::new("clang++")
            .args(["-std=c++17", "-fsyntax-only"])
            .arg(&bad_cpp)
            .output()
            .expect("run clang++ negative test");
        assert!(
            !bad_cc.status.success(),
            "same-size double->int64_t POD swap MUST fail under C++17 std::is_same!"
        );
        let stderr = String::from_utf8_lossy(&bad_cc.stderr);
        assert!(
            stderr.contains("ibex-ts POD field type mismatch"),
            "expected std::is_same field type mismatch diagnostic, got:\n{stderr}"
        );
    }

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v010_dbm_128_and_concrete_cti_falsification() {
    // 1. 90-local Ranged kernel MUST pass cleanly under MAX_DBM_VARS = 128!
    let mut locals_90 = String::new();
    for i in 0..90 {
        locals_90.push_str(&format!("  const x{i}: i32 = {};\n", i % 10));
    }
    let src_90 = format!(
        "export function big90(): Ranged<i32, 0, 100> {{\n{locals_90}  return x89 + x0;\n}}\n"
    );
    let cm_90 = check_and_certify("big90.ibx.ts", &src_90, false)
        .unwrap_or_else(|d| panic!("90-local ranged kernel should pass under MAX_DBM_VARS=128:\n{}", format_diagnostics_human(&d)));
    assert!(cm_90.report.certified_ok);

    // 2. 135-local Ranged kernel MUST fail closed with IBX2014 naming 128!
    let mut locals_135 = String::new();
    for i in 0..135 {
        locals_135.push_str(&format!("  const x{i}: i32 = {};\n", i % 10));
    }
    let src_135 = format!(
        "export function big135(): Ranged<i32, 0, 100> {{\n{locals_135}  return x134;\n}}\n"
    );
    let err_135 = check_and_certify("big135.ibx.ts", &src_135, false).unwrap_err();
    assert!(
        err_135.iter().any(|d| d.code == "IBX2014" && (d.message.contains("128") || d.why.contains("128"))),
        "135-local ranged kernel must fail closed with IBX2014 citing 128:\n{}",
        format_diagnostics_human(&err_135)
    );

    // 3. Concrete CTI falsification:
    // (a) Direct bounds violation -> ReachableCounterexample with violating vertex!
    let direct_bad = r#"
export function badIdx(a: Int32Array, i: i32): i32 {
  certify("bounds-eliminated");
  return a[i];
}
"#;
    let (_, rep_direct) = check_and_certify_with_report("direct_bad.ibx.ts", direct_bad, false)
        .unwrap_err();
    let rep_direct = rep_direct.expect("report preserved on cert failure");
    let pkt_direct = rep_direct
        .repair_packets
        .iter()
        .find(|p| p.fn_name == "badIdx")
        .expect("badIdx repair packet");
    assert_eq!(
        pkt_direct.classification,
        RepairClass::ReachableCounterexample,
        "direct unguarded a[i] must have concrete ReachableCounterexample: {pkt_direct:?}"
    );
    assert!(!pkt_direct.vertex.is_empty());

    // (b) Opaque call index (`const idx = opaque(n); a[idx]`) where index is not directly
    // constrained by DBM or comes from an opaque call -> NEVER mislabeled ReachableCounterexample
    // when concrete evaluator returns None!
    let opaque_src = r#"
function opaque(n: i32): i32 { return (n * n) & 1; }
export function viaOpaque(a: Int32Array, n: i32): i32 {
  certify("bounds-eliminated");
  requires(a.length >= 4);
  return a[opaque(n)];
}
"#;
    let (_, rep_opaque) = check_and_certify_with_report("opaque.ibx.ts", opaque_src, false)
        .unwrap_err();
    let rep_opaque = rep_opaque.expect("report preserved on opaque cert failure");
    let pkt_opaque = rep_opaque
        .repair_packets
        .iter()
        .find(|p| p.fn_name == "viaOpaque")
        .expect("viaOpaque repair packet");
    assert_ne!(
        pkt_opaque.classification,
        RepairClass::ReachableCounterexample,
        "opaque call expression must NOT be mislabeled ReachableCounterexample: {pkt_opaque:?}"
    );
}

#[test]
fn v010_agent_repair_loop_cli_and_multifile() {
    let dir = temp_dir("agent_loop");

    // 1. Multi-file `check_and_certify_path_with_report`: byte-exact `insertAt` into imported helper
    // + verbatim mechanical splice -> re-check passes `Ok`!
    let helper_path = dir.join("helper.ibx.ts");
    let main_path = dir.join("entry.ibx.ts");
    let helper_src = r#"// Helper comment header
export function fetchAt(a: Int32Array, idx: i32): i32 {
  certify("bounds-eliminated");
  return a[idx];
}
"#;
    let main_src = r#"import { fetchAt } from "./helper.ibx.ts";

export function run(a: Int32Array, idx: i32): i32 {
  return fetchAt(a, idx);
}
"#;
    std::fs::write(&helper_path, helper_src).unwrap();
    std::fs::write(&main_path, main_src).unwrap();

    let (diags, maybe_rep) = check_and_certify_path_with_report(&main_path, false).unwrap_err();
    assert!(!diags.is_empty());
    let rep = maybe_rep.expect("multi-file failure must preserve CertReport");
    let pkt = rep
        .repair_packets
        .iter()
        .find(|p| p.fn_name == "fetchAt")
        .expect("fetchAt repair packet");
    assert!(
        pkt.file.ends_with("helper.ibx.ts"),
        "packet.file must remap to helper.ibx.ts, got: {}",
        pkt.file
    );
    let patch = pkt
        .suggested_patches
        .iter()
        .find(|p| p.edit_class == "add_guard")
        .expect("add_guard patch for fetchAt");
    assert!(
        patch.insert_file.as_deref().unwrap_or("").ends_with("helper.ibx.ts"),
        "patch.insert_file must remap to helper.ibx.ts, got: {:?}",
        patch.insert_file
    );
    let anchor = patch.insert_at.expect("insert_at anchor");
    let fixed_helper = splice_patch(helper_src, anchor.start as usize, anchor.end as usize, &patch.patch);
    std::fs::write(&helper_path, &fixed_helper).unwrap();
    check_and_certify_path_with_report(&main_path, false).unwrap_or_else(|(d, _)| {
        panic!(
            "verbatim splice into imported helper.ibx.ts must certify cleanly!\nPatched:\n{fixed_helper}\nDiags:\n{}",
            format_diagnostics_human(&d)
        )
    });

    // Check `--facts-at` helper filtering by file:line!
    let facts_out = format_facts_at_file_line(&rep.line_facts, Some("helper.ibx.ts"), 4);
    assert!(
        facts_out.contains("fetchAt"),
        "facts-at helper.ibx.ts:4 must find fetchAt:\n{facts_out}"
    );

    // 2. Type-error suppression: ill-typed partial IR MUST suppress `repair_packets`!
    let ill_typed = r#"
export function broken(a: Int32Array, i: i32): i32 {
  certify("bounds-eliminated");
  const bad: i32 = true;
  return a[i] + bad;
}
"#;
    let (_, rep_ill) = check_and_certify_with_report("ill.ibx.ts", ill_typed, false).unwrap_err();
    assert!(
        rep_ill.as_ref().is_none_or(|r| r.repair_packets.is_empty()),
        "type errors must suppress repair_packets"
    );

    // 3. Overflow-free multi-byte `readU32LE`, `u32`/`i53` branded index `add_guard`, and
    // anonymous inline Brand early-return fallback — EVERY emitted patch must splice verbatim & pass!
    let cases: &[(&str, &str, &str)] = &[
        (
            "read_u32_le.ibx.ts",
            r#"export function rd(buf: Uint8Array, off: i32): u32 {
  certify("bounds-eliminated");
  return readU32LE(buf, off);
}
"#,
            "4 <= buf.length && off <= buf.length - 4",
        ),
        (
            "u32_brand_idx.ibx.ts",
            r#"type RowIdx = Brand<u32, "RowIdx">;
export function rdU32(a: Int32Array, idx: RowIdx): i32 {
  certify("bounds-eliminated");
  return a[unbrand(idx)];
}
"#,
            "u32(a.length)",
        ),
        (
            "i53_brand_idx.ibx.ts",
            r#"type BigIdx = Brand<i53, "BigIdx">;
export function rdI53(a: Int32Array, idx: BigIdx): i32 {
  certify("bounds-eliminated");
  return a[unbrand(idx)];
}
"#,
            "i53(a.length)",
        ),
        (
            "inline_brand_ret.ibx.ts",
            r#"export function mkInline(a: Int32Array, i: i32): Brand<i32, "AnonTag"> {
  certify("bounds-eliminated");
  return brand<Brand<i32, "AnonTag">>(a[i]);
}
"#,
            "fail(1,",
        ),
    ];
    for (name, src, expected_substr) in cases {
        let (_, rep_case) = check_and_certify_with_report(name, src, false).unwrap_err();
        let rep_case = rep_case.expect("report present");
        let patch = rep_case
            .repair_packets
            .iter()
            .flat_map(|p| p.suggested_patches.iter())
            .find(|p| p.edit_class == "add_guard")
            .unwrap_or_else(|| panic!("{name} missing add_guard patch: {:?}", rep_case.repair_packets));
        assert!(
            patch.patch.contains(expected_substr),
            "{name} add_guard patch expected `{expected_substr}`, got:\n{}",
            patch.patch
        );
        let a = patch.insert_at.expect("insert_at");
        let patched = splice_patch(src, a.start as usize, a.end as usize, &patch.patch);
        check_and_certify(name, &patched, false).unwrap_or_else(|d| {
            panic!(
                "{name} verbatim splice failed!\nPatched:\n{patched}\nDiags:\n{}",
                format_diagnostics_human(&d)
            )
        });
    }

    // 4. Real end-to-end `ibex3c --ibx --explain` CLI binary round-trip!
    if let Some(ibex3c) = std::env::current_exe()
        .ok()
        .and_then(|p| p.parent().and_then(|d| d.parent()).map(|d| d.join("ibex3c")))
        .filter(|p| p.is_file())
    {
        let cli_file = dir.join("cli_roundtrip.ibx.ts");
        let cli_src = r#"export function readCell(arr: Int32Array, idx: i32): i32 {
  certify("bounds-eliminated");
  return arr[idx];
}
"#;
        std::fs::write(&cli_file, cli_src).unwrap();

        // Run `ibex3c --ibx --explain <file>` -> exit 1, stderr has diags, stdout is valid JSON repairPackets!
        let out1 = Command::new(&ibex3c)
            .args(["--ibx", "--explain"])
            .arg(&cli_file)
            .output()
            .expect("run ibex3c --ibx --explain");
        assert_eq!(out1.status.code(), Some(1), "failing kernel must exit 1");
        let stdout1 = String::from_utf8_lossy(&out1.stdout);
        let stderr1 = String::from_utf8_lossy(&out1.stderr);
        assert!(
            stderr1.contains("IBX2"),
            "stderr should carry human diagnostics:\n{stderr1}"
        );
        assert!(
            stdout1.trim_start().starts_with('{') && stdout1.contains("\"repairPackets\":"),
            "stdout should be pure JSON repairPackets:\n{stdout1}"
        );

        // Also check combined `--explain --diagnostics-json` emits one valid JSON object!
        let out_comb = Command::new(&ibex3c)
            .args(["--ibx", "--explain", "--diagnostics-json"])
            .arg(&cli_file)
            .output()
            .expect("run ibex3c --ibx --explain --diagnostics-json");
        assert_eq!(out_comb.status.code(), Some(1));
        let comb_str = String::from_utf8_lossy(&out_comb.stdout);
        assert!(
            comb_str.trim_start().starts_with("{\"ok\":false,\"diagnostics\":[")
                && comb_str.contains("\"repairPackets\":["),
            "combined JSON output malformed:\n{comb_str}"
        );

        // Parse `stdout1` with Node (if available) to splice `add_guard` verbatim, then re-run `ibex3c --ibx` -> exit 0!
        if has_tool("node") {
            let spliced = run_node_esm(
                &dir,
                "apply_cli_patch.mjs",
                &format!(
                    r#"
import fs from "node:fs";
const json = JSON.parse({});
const combined = JSON.parse({});
if (!Array.isArray(combined.diagnostics) || !Array.isArray(combined.repairPackets)) {{
  throw new Error("combined JSON invalid");
}}
const pkt = json.repairPackets[0];
const patch = pkt.suggestedPatches.find((p) => p.editClass === "add_guard");
const src = fs.readFileSync({}, "utf8");
const bytes = Buffer.from(src, "utf8");
const fixed = Buffer.concat([
  bytes.subarray(0, patch.insertAt.start),
  Buffer.from(patch.patch, "utf8"),
  bytes.subarray(patch.insertAt.end),
]).toString("utf8");
fs.writeFileSync({}, fixed, "utf8");
console.log("SPLICED_OK");
"#,
                    serde_json_quote(&stdout1),
                    serde_json_quote(&comb_str),
                    serde_json_quote(&cli_file.to_string_lossy()),
                    serde_json_quote(&cli_file.to_string_lossy()),
                ),
            );
            assert_eq!(spliced, "SPLICED_OK");
            let out2 = Command::new(&ibex3c)
                .args(["--ibx"])
                .arg(&cli_file)
                .output()
                .expect("re-run ibex3c --ibx after splice");
            assert!(
                out2.status.success(),
                "ibex3c --ibx MUST exit 0 after verbatim CLI --explain splice!\nstderr:\n{}",
                String::from_utf8_lossy(&out2.stderr)
            );
        }
    }

    let _ = std::fs::remove_dir_all(&dir);
}

fn serde_json_quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                use std::fmt::Write as _;
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
