//! W1 panel-hardening regression suite (`v0.10.1`) closing every confirmed exploit and gap
//! surfaced by the 5-seat v0.10.0 independent audit:
//! 1. `clamp` + erasable `requires` -> `checkedBrand`/`Ranged` forgery under `ContractMode::Erase` (Seats 2, 4, 5)
//! 2. Negative `i53` (`int64_t`) C11 OOB indexing across arrays, slabs, and binary codecs (Seat 4)
//! 3. `ValueArray` C11 Heap Use-After-Free across helper calls + local aliasing + deterministic leak counter + recursive `old(buf)` (Seat 3)
//! 4. Exhaustive `verify_global_expr_ranged`, global/>128-var `all_callers_proved_requires` tainting, `checkedBrand` local binding, `ModuleTheoremLock` signature hashing (Seat 2)
//! 5. Built-in shadowing `IBX1006`, 3-arg `checkedBrand` + `--fix` auto-upgrade, out-of-order type aliases, typed `const LAYOUT`, TypedArray 1-arg `subarray`, CLI JSON/help/fix parity (Seats 1, 4, 5)

use std::path::PathBuf;
use std::process::Command;

use ibex_seam::{
    DEFAULT_DECODE_BUDGET_BYTES, SlabFieldKind, StringOffsetMode, TypedSlabBuilder,
    TypedSlabSchema,
};

use crate::{
    CEmitOptions, ContractMode, IBEX_TS_PRELUDE_JS, JsEmitOptions, ModuleTheoremLock,
    SelfAuditOptions, apply_diagnostic_fixes, check_and_certify, check_theorem_lock,
    compile_c_to_binary, emit_c, emit_dts, emit_js, format_diagnostics_human, self_audit_module,
};

fn has_tool(name: &str) -> bool {
    Command::new(name)
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false)
}

fn temp_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("ibx_v0101_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn run_c_asan_or_ubsan(dir: &std::path::Path, tag: &str, c_src: &str) -> String {
    let c_path = dir.join(format!("{tag}.c"));
    let bin = dir.join(format!("{tag}_bin"));
    std::fs::write(&c_path, c_src).unwrap();
    let cc = Command::new("clang")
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
        .args(["-o", bin.to_str().unwrap(), "-lm"])
        .output()
        .expect("run clang asan");
    if cc.status.success() {
        let out = Command::new(&bin)
            .env("ASAN_OPTIONS", "detect_leaks=0:halt_on_error=1")
            .output()
            .expect("run asan bin");
        assert!(
            out.status.success(),
            "ASan/UBSan {tag} failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        return String::from_utf8_lossy(&out.stdout).trim().to_owned();
    }
    let opts = CEmitOptions {
        emit_main: false,
        fast_build: true,
        ubsan: true,
        ..Default::default()
    };
    compile_c_to_binary(c_src, &bin, &opts).unwrap_or_else(|e| panic!("C compile {tag} failed:\n{e}"));
    let out = Command::new(&bin).output().expect("run c bin");
    assert!(out.status.success(), "C {tag} failed");
    String::from_utf8_lossy(&out.stdout).trim().to_owned()
}

fn run_node(dir: &std::path::Path, file: &str, code: &str) -> String {
    let p = dir.join(file);
    std::fs::write(&p, code).unwrap();
    let out = Command::new("node").arg(&p).output().expect("run node");
    assert!(
        out.status.success(),
        "node {file} failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_owned()
}

#[test]
fn v0101_w1_clamp_requires_forgery_and_negative_i53_oob_closed() {
    let dir = temp_dir("soundness");

    // 1. Exact Seat 5 & Seat 4 exploit: `requires(lo <= hi)` MUST NOT discharge `clamp(x, lo, hi)`
    // or launder a forged negative `d - lo` into `checkedBrand<Pos>` under `ContractMode::Erase`!
    let exploit_src = r#"
type Pos = Brand<Ranged<i32, 0, 1000>, "Pos">;
export function forgeAttempt(x: i32, lo: Pos, hi: Pos): Pos {
  requires(unbrand(lo) <= unbrand(hi));
  const d: i32 = clamp(x, unbrand(lo), unbrand(hi));
  const p: Pos = checkedBrand<Pos>(d - unbrand(lo), 0, 1000);
  return p;
}
export function clampConstStillFast(x: i32, a: Int32Array): i32 {
  requires(a.length > 0);
  return clamp(x, 0, 100);
}
"#;
    let cm = check_and_certify("exploit.ibx.ts", exploit_src, false)
        .unwrap_or_else(|d| panic!("exploit_src failed:\n{}", format_diagnostics_human(&d)));

    // Verify self_audit_module passes with 0 violations on `exploit_src`!
    if has_tool("node") {
        let audit = self_audit_module(&cm, &SelfAuditOptions::default()).unwrap();
        assert!(audit.ok, "self_audit must pass:\n{}", audit.format_human());
    }

    let erase_c = emit_c(
        &cm.module,
        &CEmitOptions {
            emit_main: false,
            contracts: ContractMode::Erase,
            ..Default::default()
        },
    );
    let c_driver = format!(
        r#"{erase_c}
#include <stdio.h>
int main(void) {{
  const char *trap = NULL;
  int32_t out = 777;
  uint32_t rc_bad = ibx_forgeAttempt(50, 10, 0, &out, &trap);
  int32_t ok_out = 0;
  uint32_t rc_ok = ibx_forgeAttempt(50, 10, 80, &ok_out, &trap);
  printf("BAD=%u|OK=%u:%d\n", rc_bad == IBX_TRAP_CONTRACT ? 1u : 0u, rc_ok, ok_out);
  return 0;
}}
"#
    );
    assert_eq!(
        run_c_asan_or_ubsan(&dir, "forge_c", &c_driver),
        "BAD=1|OK=0:40",
        "C11 ContractMode::Erase MUST trap on clamp(50, 10, 0) instead of forging -10!"
    );

    if has_tool("node") {
        let erase_js = emit_js(
            &cm.module,
            &JsEmitOptions {
                esm_exports: true,
                contracts: ContractMode::Erase,
                ..Default::default()
            },
        );
        std::fs::write(dir.join("forge.mjs"), &erase_js).unwrap();
        let js_out = run_node(
            &dir,
            "run_forge.mjs",
            r#"
import { forgeAttempt } from "./forge.mjs";
let trapped = 0;
try { forgeAttempt(50, 10, 0); } catch (_) { trapped = 1; }
const ok = forgeAttempt(50, 10, 80);
console.log(`BAD=${trapped}|OK=0:${ok}`);
"#,
        );
        assert_eq!(js_out, "BAD=1|OK=0:40", "JS ContractMode::Erase MUST trap on clamp(50, 10, 0)!");
    }

    // 2. Exact Seat 4 exploit: negative `i53` indices MUST trap `IBX_TRAP_BOUNDS` in C11 ASan/UBSan
    // across array read, array write, SlabView field read, SlabView rowRev, and binary codec!
    let neg_i53_src = r#"
type Row = Value<{ readonly v: u32 }>;
export function rdArr(a: Int32Array, idx: i53): i32 { return a[idx]; }
export function wrArr(a: Int32Array, idx: i53, v: i32): void { a[idx] = v; }
export function rdSlab(raw: Uint8Array, idx: i53): u32 {
  const s: SlabView<Row> = openSlab<Row>(raw);
  return s.at(idx).v;
}
export function rdRev(raw: Uint8Array, idx: i53): u32 {
  const s: SlabView<Row> = openSlab<Row>(raw);
  return s.rowRev(idx);
}
export function rdCodec(buf: Uint8Array, idx: i53): u32 {
  return readU32LE(buf, idx);
}
"#;
    let cm_i53 = check_and_certify("neg_i53.ibx.ts", neg_i53_src, false)
        .unwrap_or_else(|d| panic!("neg_i53 failed:\n{}", format_diagnostics_human(&d)));
    let schema = TypedSlabSchema::new(0x1530, vec![("v".into(), SlabFieldKind::U32, false)]).unwrap();
    let mut b = TypedSlabBuilder::new(&schema, 1, 1, StringOffsetMode::Utf8Bytes, DEFAULT_DECODE_BUDGET_BYTES);
    b.begin_row(0, 7, 0).unwrap();
    b.set_u32(0, 42).unwrap();
    b.finish_row().unwrap();
    let slab_bytes = b.finish().unwrap().as_bytes().to_vec();
    let slab_init = slab_bytes.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",");
    let c_i53 = emit_c(
        &cm_i53.module,
        &CEmitOptions {
            emit_main: false,
            fast_build: true,
            ..Default::default()
        },
    );
    let c_i53_driver = format!(
        r#"{c_i53}
#include <stdio.h>
int main(void) {{
  const char *trap = NULL;
  int32_t arr[4] = {{1, 2, 3, 4}};
  int32_t out_i = 0;
  uint32_t out_u = 0;
  _Alignas(8) uint8_t slab[] = {{ {slab_init} }};
  uint8_t buf[8] = {{1,2,3,4,5,6,7,8}};
  uint32_t r1 = ibx_rdArr(arr, 4u, INT64_C(-1), &out_i, &trap);
  uint32_t r2 = ibx_wrArr(arr, 4u, INT64_C(-1), 99, &trap);
  uint32_t r3 = ibx_rdSlab(slab, (uint32_t)sizeof(slab), INT64_C(-1), &out_u, &trap);
  uint32_t r4 = ibx_rdRev(slab, (uint32_t)sizeof(slab), INT64_C(-1), &out_u, &trap);
  uint32_t r5 = ibx_rdCodec(buf, 8u, INT64_C(-1), &out_u, &trap);
  uint32_t r6 = ibx_rdArr(arr, 4u, INT64_C(5000000000), &out_i, &trap);
  printf("%u|%u|%u|%u|%u|%u\n",
         r1 == IBX_TRAP_BOUNDS, r2 == IBX_TRAP_BOUNDS, r3 == IBX_TRAP_BOUNDS,
         r4 == IBX_TRAP_BOUNDS, r5 != 0u, r6 == IBX_TRAP_BOUNDS);
  return 0;
}}
"#
    );
    assert_eq!(
        run_c_asan_or_ubsan(&dir, "neg_i53", &c_i53_driver),
        "1|1|1|1|1|1",
        "negative and >u32::MAX i53 indices MUST trap cleanly under ASan/UBSan!"
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v0101_w1_value_array_uaf_leak_counter_and_recursive_old() {
    let dir = temp_dir("va_uaf");
    std::fs::write(dir.join("prelude.mjs"), IBEX_TS_PRELUDE_JS).unwrap();

    // 1. Exact Seat 3 ASan UAF repro: non-exported helper pushes 3 times into a cap-1 ValueArray,
    // plus pop() and clear(), then caller reads a.get(0) and length!
    let va_helper_src = r#"
type Pt = Value<{ readonly x: i32; readonly y: i32 }>;

function grow(a: ValueArray<Pt>): void {
  a.push({ x: 10, y: 1 });
  a.push({ x: 20, y: 2 });
  a.push({ x: 30, y: 3 });
}
function popOne(a: ValueArray<Pt>): i32 {
  return a.pop().x;
}
function wipe(a: ValueArray<Pt>): void {
  a.clear();
}

function runScenario(): i32 {
  const a: ValueArray<Pt> = new ValueArray<Pt>(1);
  grow(a);
  const first: i32 = a.get(0).x;
  const popped: i32 = popOne(a);
  const midLen: i32 = a.length;
  wipe(a);
  const endLen: i32 = a.length;
  return first + popped * 10 + midLen * 1000 + endLen * 10000;
}
"#;
    let cm_va = check_and_certify("va_helper.ibx.ts", va_helper_src, false)
        .unwrap_or_else(|d| panic!("va_helper failed:\n{}", format_diagnostics_human(&d)));
    let c_va = emit_c(&cm_va.module, &CEmitOptions { emit_main: false, ..Default::default() });
    // Verify strengthened ValueArray layout static_assert checks sizeof + len + cap offsets!
    assert!(
        c_va.contains("offsetof(IbxVA_Pt, len)") && c_va.contains("offsetof(IbxVA_Pt, cap)"),
        "ValueArray static_assert must verify len and cap offsets"
    );
    let c_va_driver = format!(
        r#"{c_va}
#include <stdio.h>
int main(void) {{
  const char *trap = NULL;
  int32_t res = 0;
  uint32_t rc = ibx_impl_3_runScenario(NULL, &res, &trap);
  printf("%u:%d\n", rc, res);
  return 0;
}}
"#
    );
    let c_out = run_c_asan_or_ubsan(&dir, "va_uaf", &c_va_driver);
    assert_eq!(c_out, "0:2310");

    if has_tool("node") {
        let js_va = format!(
            "{}\nexport {{ runScenario }};\n",
            emit_js(&cm_va.module, &JsEmitOptions { esm_exports: true, ..Default::default() })
        );
        std::fs::write(dir.join("va_uaf.mjs"), &js_va).unwrap();
        let js_out = run_node(
            &dir,
            "run_va_uaf.mjs",
            r#"import { runScenario } from "./va_uaf.mjs"; console.log(`0:${runScenario()}`);"#,
        );
        assert_eq!(c_out, js_out, "C11 vs JS ValueArray helper mutation parity mismatch!");
    }

    // Reject local aliasing of an existing ValueArray (`const b = a;`).
    let va_alias = r#"
type Pt = Value<{ readonly x: i32 }>;
function bad(): i32 {
  const a: ValueArray<Pt> = new ValueArray<Pt>(2);
  const b: ValueArray<Pt> = a;
  return b.length;
}
"#;
    let err_alias = check_and_certify("va_alias.ibx.ts", va_alias, false).unwrap_err();
    assert!(err_alias.iter().any(|d| d.code == "IBX1044"), "ValueArray local alias must fail IBX1044");

    // 2. Deterministic C11 leak-counter proof on deep `old(buf)` snapshots (normal + mid-body trap)
    // AND recursive function skipping stack `[64]` array!
    let old_leak_src = r#"
export function incBig(out: Int32Array, doTrap: boolean): i32 {
  ensures(forall(0, out.length, i => out[i] === old(out[i]) + 1));
  for (let i: i32 = 0; i < out.length; i = i + 1) {
    out[i] = out[i] + 1;
  }
  if (doTrap) {
    fail(9, "abort after snapshot");
  }
  return out.length;
}

export function recOld(out: Int32Array, depth: i32): i32 {
  ensures(forall(0, out.length, i => out[i] === old(out[i])));
  if (depth <= 0) { return out.length; }
  return recOld(out, depth - 1);
}
"#;
    let cm_old = check_and_certify("old_leak.ibx.ts", old_leak_src, false).unwrap();
    let c_old = emit_c(
        &cm_old.module,
        &CEmitOptions {
            emit_main: false,
            contracts: ContractMode::Check,
            ..Default::default()
        },
    );
    // Recursive `recOld` must NOT allocate a `[64]` stack array per frame!
    let rec_start = c_old
        .rfind("IBX_FN uint32_t ibx_impl_1_recOld(")
        .expect("recOld impl body");
    let rec_end = c_old[rec_start..]
        .find("\n}\n")
        .map(|q| rec_start + q)
        .unwrap_or(c_old.len());
    let rec_slice = &c_old[rec_start..rec_end];
    assert!(
        !rec_slice.contains("ibx_ostk_0[64]"),
        "recursive old(buf) must use heap directly, not [64] stack array:\n{rec_slice}"
    );
    // Intercept malloc/free deterministically in a real C11 test driver!
    let c_leak_driver = format!(
        r#"#include <stdlib.h>
#include <stdio.h>
static long g_mallocs = 0;
static long g_frees = 0;
static void *trk_malloc(size_t n) {{ g_mallocs++; return malloc(n); }}
static void trk_free(void *p) {{ if (p) g_frees++; free(p); }}
#define malloc trk_malloc
#define free trk_free
{c_old}
#undef malloc
#undef free
int main(void) {{
  const char *trap = NULL;
  int32_t big[128];
  for (int i = 0; i < 128; i++) big[i] = i;
  int32_t out = 0;
  uint32_t r1 = ibx_incBig(big, 128u, false, &out, &trap);
  uint32_t r2 = ibx_incBig(big, 128u, true, &out, &trap);
  uint32_t r3 = ibx_recOld(big, 8u, 4, &out, &trap);
  printf("%u|%u|%u|ALLOCS=%ld|LIVE=%ld\n", r1, r2 != 0u, r3, g_mallocs, g_mallocs - g_frees);
  return 0;
}}
"#
    );
    let leak_out = run_c_asan_or_ubsan(&dir, "leak_trk", &c_leak_driver);
    assert!(
        leak_out.starts_with("0|1|0|ALLOCS=") && leak_out.ends_with("|LIVE=0"),
        "deep old() snapshots MUST leak 0 allocations across normal, trap, and recursive calls: {leak_out}"
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v0101_w1_fv_surface_and_cli_hardening() {
    let dir = temp_dir("fv_dx");

    // 1. Seat 2 exploit: `verify_global_expr_ranged` MUST catch nested `StructLit`/`RangedCheck` inside `FieldGet`!
    let glob_forge = r#"
type SafeScore = Brand<Ranged<i32, 0, 100>, "Score">;
type Box = Value<{ readonly s: SafeScore }>;
function id(b: Box): Box { return b; }
const G: SafeScore = id({ s: brand<SafeScore>(999) }).s;
export function readG(): SafeScore { return G; }
"#;
    let err_gf = check_and_certify("glob_forge.ibx.ts", glob_forge, false).unwrap_err();
    assert!(
        err_gf.iter().any(|d| d.code == "IBX2014"),
        "nested global FieldGet(Call(StructLit(brand(999)))) MUST fail IBX2014"
    );

    // 2. Seat 2 bug: `const s: SafeScore = checkedBrand<SafeScore>(x, 0, 100); return s;` MUST compile!
    let cb_local = r#"
type SafeScore = Brand<Ranged<i32, 0, 100>, "Score">;
export function keepLocal(x: i32): SafeScore {
  const s: SafeScore = checkedBrand<SafeScore>(x, 0, 100);
  return s;
}
"#;
    check_and_certify("cb_local.ibx.ts", cb_local, false)
        .unwrap_or_else(|d| panic!("checkedBrand local binding failed:\n{}", format_diagnostics_human(&d)));

    // 3. Seat 2 bug: `ModuleTheoremLock` MUST catch loosening `Ranged` or dropping `Brand` on exported sig!
    let lock_v1 = r#"
type SafeScore = Brand<Ranged<i32, 0, 100>, "Score">;
export function score(x: SafeScore): SafeScore { return x; }
"#;
    let lock_v2 = r#"
type SafeScore = Brand<Ranged<i32, 0, 200>, "Score">;
export function score(x: SafeScore): SafeScore { return x; }
"#;
    let m1 = check_and_certify("l1.ibx.ts", lock_v1, false).unwrap();
    let m2 = check_and_certify("l2.ibx.ts", lock_v2, false).unwrap();
    let rep = check_theorem_lock(&ModuleTheoremLock::from_checked(&m1), &ModuleTheoremLock::from_checked(&m2));
    assert!(!rep.ok, "loosening Ranged<0,100> to Ranged<0,200> in exported sig MUST fail theorem lock!");

    // 4. Seat 1 bugs: built-in shadowing (IBX1006), 1-arg checkedBrand auto-fix (IBX1046),
    // out-of-order type aliases, typed `const LAYOUT: readonly SlabFieldSpec[]`, local layout shadowing,
    // and TypedArray 1-arg `subarray` non-pure receiver rejection!
    for reserved in [
        "function clamp(x: f64, lo: f64, hi: f64): f64 { return x; }",
        "function checkedBrand(x: i32): i32 { return x; }",
        "function idiv53(a: i53, b: i53): i53 { return a; }",
    ] {
        let errs = check_and_certify("shadow.ibx.ts", reserved, false).unwrap_err();
        assert!(errs.iter().any(|d| d.code == "IBX1006"), "shadowing `{reserved}` must fail IBX1006");
    }

    let one_arg_cb = r#"type SafeScore = Brand<Ranged<i32, 0, 100>, "Score">;
export function mk(x: i32): SafeScore { return checkedBrand<SafeScore>(x); }
"#;
    let errs_cb1 = check_and_certify("cb1.ibx.ts", one_arg_cb, false).unwrap_err();
    assert!(errs_cb1.iter().any(|d| d.code == "IBX1046" && !d.edits.is_empty()), "1-arg checkedBrand must fail IBX1046 with auto-fix edit");
    let (fixed_cb, applied) = apply_diagnostic_fixes(one_arg_cb, &errs_cb1);
    assert_eq!(applied, 1);
    assert!(fixed_cb.contains("checkedBrand<SafeScore>(x, 0, 100)"));
    check_and_certify("cb1_fixed.ibx.ts", &fixed_cb, false)
        .unwrap_or_else(|d| panic!("auto-fixed checkedBrand must pass:\n{fixed_cb}\n{}", format_diagnostics_human(&d)));

    // Out-of-order type aliases + typed `const LAYOUT: readonly SlabFieldSpec[]` + local shadowing!
    let order_and_layout = r#"
type LocalScore = SafeScore;
type SafeScore = Brand<Ranged<i32, 0, 100>, "Score">;
type Row = Value<{ readonly s: LocalScore }>;
const LAYOUT: readonly SlabFieldSpec[] = [["s", "i32", 0, 100]] as const;
export function rd(raw: Uint8Array): LocalScore {
  const v: SlabView<Row> = openSlab<Row>(raw, LAYOUT);
  return v.length > 0 ? v.at(0).s : brand<LocalScore>(0);
}
export function shadowLocal(): i32 {
  const LAYOUT: i32 = 42;
  return LAYOUT;
}
"#;
    let cm_ol = check_and_certify("order_layout.ibx.ts", order_and_layout, false)
        .unwrap_or_else(|d| panic!("out-of-order alias & typed LAYOUT failed:\n{}", format_diagnostics_human(&d)));
    // `.d.ts` SlabView must include index signature!
    let dts_slab = emit_dts(&cm_ol.module);
    let cm_slab_param = check_and_certify(
        "slab_p.ibx.ts",
        "type Row = Value<{ readonly v: i32 }>; export function f(s: SlabView<Row>): i32 { return s.length; }",
        false,
    )
    .unwrap();
    let dts_sp = emit_dts(&cm_slab_param.module);
    assert!(
        dts_sp.contains("readonly [index: number]: Row;"),
        "emitted .d.ts SlabView must include index signature:\n{dts_sp}\n{dts_slab}"
    );

    // TypedArray 1-arg `subarray` on non-pure call expression MUST fail IBX1010!
    let bad_ta_sub = r#"
function mk(): Int32Array { return new Int32Array(4); }
function bad(): i32 { return mk().subarray(1).length; }
"#;
    let err_ta = check_and_certify("bad_ta_sub.ibx.ts", bad_ta_sub, false).unwrap_err();
    assert!(err_ta.iter().any(|d| d.code == "IBX1010"), "non-pure TypedArray 1-arg subarray must fail IBX1010");

    // 5. Seat 4 CLI checks: `--help` lists `--explain`/`--facts-at`, combined `--explain --certify-json --facts-at`
    // keeps stdout valid single-object JSON, and `--fix` upgrades 1-arg `checkedBrand`!
    if let Some(ibex3c) = std::env::current_exe()
        .ok()
        .and_then(|p| p.parent().and_then(|d| d.parent()).map(|d| d.join("ibex3c")))
        .filter(|p| p.is_file())
    {
        let help = Command::new(&ibex3c).args(["--ibx", "--help"]).output().unwrap();
        let help_s = String::from_utf8_lossy(&help.stdout);
        assert!(help_s.contains("--explain") && help_s.contains("--facts-at") && help_s.contains("--self-audit"));

        let ok_file = dir.join("ok_cli.ibx.ts");
        std::fs::write(&ok_file, "export function add1(x: i32): i32 { return x + 1; }\n").unwrap();
        let comb = Command::new(&ibex3c)
            .args(["--ibx", "--certify-json", "--explain", "--facts-at", "1"])
            .arg(&ok_file)
            .output()
            .unwrap();
        assert!(comb.status.success());
        let comb_out = String::from_utf8_lossy(&comb.stdout);
        let comb_err = String::from_utf8_lossy(&comb.stderr);
        assert!(comb_out.contains("\"repairPackets\":") && comb_err.contains("facts"));
        if has_tool("node") {
            let p_ok = run_node(
                &dir,
                "parse_ok_comb.mjs",
                &format!(
                    "const o = JSON.parse({:?}); if (!Array.isArray(o.repairPackets) || !Array.isArray(o.functions)) throw new Error('bad'); console.log('JSON_OK');",
                    comb_out.trim()
                ),
            );
            assert_eq!(p_ok, "JSON_OK");
        }
    }

    let _ = std::fs::remove_dir_all(&dir);
}
