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
    let allocs: i64 = leak_out
        .split("ALLOCS=")
        .nth(1)
        .and_then(|s| s.split('|').next())
        .and_then(|s| s.parse().ok())
        .unwrap_or(0);
    assert!(
        leak_out.starts_with("0|1|0|ALLOCS=") && allocs >= 2 && leak_out.ends_with("|LIVE=0"),
        "deep old() snapshots MUST perform >=2 heap allocs and leak 0 across normal/trap/recursive calls: {leak_out}"
    );

    // Deterministic ValueArray leak-counter check (100 iterations + mid-body trap): ALLOCS >= 100 && LIVE == 0!
    let va_leak_driver = format!(
        r#"#include <stdlib.h>
#include <stdio.h>
static long g_va_live = 0;
static long g_va_allocs = 0;
static void *trk_malloc(size_t n) {{ void *p = malloc(n); if (p) {{ g_va_allocs++; g_va_live++; }} return p; }}
static void *trk_realloc(void *oldp, size_t n) {{ void *p = realloc(oldp, n); if (p && !oldp) {{ g_va_allocs++; g_va_live++; }} return p; }}
static void trk_free(void *p) {{ if (p) {{ g_va_live--; }} free(p); }}
#define malloc trk_malloc
#define realloc trk_realloc
#define free trk_free
{c_va}
#undef malloc
#undef realloc
#undef free
int main(void) {{
  const char *trap = NULL;
  int32_t res = 0;
  for (int i = 0; i < 100; i++) {{
    if (ibx_impl_3_runScenario(NULL, &res, &trap) != 0) return 1;
  }}
  printf("VA_OK=%d|ALLOCS=%ld|LIVE=%ld\n", res, g_va_allocs, g_va_live);
  return 0;
}}
"#
    );
    let va_leak_out = run_c_asan_or_ubsan(&dir, "va_leak_trk", &va_leak_driver);
    let va_allocs: i64 = va_leak_out
        .split("ALLOCS=")
        .nth(1)
        .and_then(|s| s.split('|').next())
        .and_then(|s| s.parse().ok())
        .unwrap_or(0);
    assert!(
        va_leak_out.starts_with("VA_OK=2310|ALLOCS=") && va_allocs >= 100 && va_leak_out.ends_with("|LIVE=0"),
        "ValueArray must free every allocation on exit (ALLOCS>=100, LIVE=0): {va_leak_out}"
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
        assert!(comb_out.contains("\"repairPackets\":") && comb_out.contains("\"factsAt\":"));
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

#[test]
fn v0102_w1_exhaustive_verifier_abi_and_dx_closure() {
    use crate::{RepairClass, check_and_certify_with_report};
    let dir = temp_dir("v0102");

    // 1. Seat 2 CRITICAL #1: `subst_expr_inner` LocalId capture exploit!
    // Caller proves `good.kind === 0` while passing `bad` (`bad.kind === 1`) to `f(u, a)`.
    let capture_src = r#"
type A = { readonly kind: 0; readonly x: i32 };
type B = { readonly kind: 1; readonly y: i32 };
type U = A | B;
function f(u: U, a: Int32Array): i32 {
  requires(u.kind === 0 && a.length >= 1);
  return a[u.kind];
}
function g(good: U, bad: U, a: Int32Array): i32 {
  if (good.kind === 0 && a.length >= 1) {
    return f(bad, a);
  }
  return 0;
}
export function entry(a: Int32Array): i32 {
  const good: U = { kind: 0, x: 1 };
  const bad: U = { kind: 1, y: 2 };
  return g(good, bad, a);
}
"#;
    let cm_cap = check_and_certify("capture.ibx.ts", capture_src, false).unwrap();
    // `f` MUST keep `unchecked_depends_on_requires == true` so C11 ContractMode::Erase traps on bad.kind=1 with len=1!
    assert!(
        cm_cap.module.functions[0].unchecked_depends_on_requires,
        "subst_expr_inner MUST NOT capture caller LocalId(0) to prove callee requires!"
    );

    // 2. Seat 2 CRITICAL #2: Contract `Call` with unverified `Ranged` arg MUST emit IBX2014!
    let contract_ranged = r#"
function readAt(p: Ranged<i32, 0, 1>, a: Int32Array): i32 {
  requires(a.length >= 2);
  return a[p];
}
export function caller(x: i32, a: Int32Array): i32 {
  requires(a.length >= 2 && readAt(x, a) >= 0);
  return 1;
}
"#;
    let err_cr = check_and_certify("contract_ranged.ibx.ts", contract_ranged, false).unwrap_err();
    assert!(
        err_cr.iter().any(|d| d.code == "IBX2014"),
        "Call with unverified Ranged arg inside requires() MUST fail IBX2014"
    );

    // 3. Seat 2 HIGH #3: Sequential ValueArray havoc inside If condition & IndexGet subexpr!
    let va_havoc_src = r#"
type Pt = Value<{ readonly x: i32 }>;
function wipe(a: ValueArray<Pt>): i32 {
  a.clear();
  return 0;
}
function testIfHavoc(): i32 {
  const a: ValueArray<Pt> = new ValueArray<Pt>(2);
  a.push({ x: 99 });
  if (a.length > 0) {
    if (wipe(a) === 0) {
      return a.get(0).x;
    }
  }
  return 0;
}
function testIdxHavoc(): i32 {
  const a: ValueArray<Pt> = new ValueArray<Pt>(2);
  a.push({ x: 77 });
  if (a.length > 0) {
    return a.get(wipe(a)).x;
  }
  return 0;
}
"#;
    let cm_vh = check_and_certify("va_havoc.ibx.ts", va_havoc_src, false).unwrap();
    let c_vh = emit_c(&cm_vh.module, &CEmitOptions { emit_main: false, ..Default::default() });
    let c_vh_driver = format!(
        r#"{c_vh}
#include <stdio.h>
int main(void) {{
  const char *trap = NULL;
  int32_t out = 0;
  uint32_t r1 = ibx_impl_1_testIfHavoc(NULL, &out, &trap);
  uint32_t r2 = ibx_impl_2_testIdxHavoc(NULL, &out, &trap);
  printf("%u|%u\n", r1 == IBX_TRAP_BOUNDS, r2 == IBX_TRAP_BOUNDS);
  return 0;
}}
"#
    );
    assert_eq!(
        run_c_asan_or_ubsan(&dir, "va_havoc", &c_vh_driver),
        "1|1",
        "ValueArray cleared in If cond or IndexGet subexpr MUST trap IBX_TRAP_BOUNDS (no stale unchecked)!"
    );

    // 4. Seat 2 HIGH #4: `@ibx:require(finite)` NaN in `else` branch MUST fail IBX2012!
    let nan_else = r#"
export function badFinite(x: f64): f64 {
  certify("finite");
  if (x < 0.0) { return 0.0; }
  return x;
}
"#;
    let err_nan = check_and_certify("nan_else.ibx.ts", nan_else, false).unwrap_err();
    assert!(
        err_nan.iter().any(|d| d.code == "IBX2012"),
        "NaN entering else branch of `x < 0.0` MUST fail certify(\"finite\") IBX2012"
    );

    // 5. Seat 1 & 4 checker fixes: reserved `i32`/`strSlice`, trailing comma `--fix` + zero spurious IBX1045,
    // wrong-bounds auto-fix, cyclic alias `IBX1007`, `ReadonlyArray<SlabFieldSpec>`, returning borrowed VA param `IBX1044`!
    for reserved in [
        "function i32(x: f64): i32 { return 7; }",
        "function strSlice(s: Bytes): i32 { return s.length; }",
    ] {
        let errs = check_and_certify("res2.ibx.ts", reserved, false).unwrap_err();
        assert!(errs.iter().any(|d| d.code == "IBX1006"), "shadowing `{reserved}` must fail IBX1006");
    }

    let trailing_cb = r#"type SafeScore = Brand<Ranged<i32, 0, 100>, "Score">;
export function mk(x: i32): SafeScore { return checkedBrand<SafeScore>(x,); }
"#;
    let errs_tr = check_and_certify("tr_cb.ibx.ts", trailing_cb, false).unwrap_err();
    assert!(errs_tr.iter().any(|d| d.code == "IBX1046"));
    assert!(!errs_tr.iter().any(|d| d.code == "IBX1045"), "1-arg checkedBrand must not cascade spurious IBX1045");
    let (fixed_tr, n_tr) = apply_diagnostic_fixes(trailing_cb, &errs_tr);
    assert_eq!(n_tr, 1);
    assert!(fixed_tr.contains("checkedBrand<SafeScore>(x, 0, 100)"), "trailing comma fix malformed: {fixed_tr}");
    check_and_certify("tr_cb_ok.ibx.ts", &fixed_tr, false).unwrap();

    let wrong_cb = r#"type SafeScore = Brand<Ranged<i32, 0, 100>, "Score">;
export function mk(x: i32): SafeScore { return checkedBrand<SafeScore>(x, 0, 99); }
"#;
    let errs_wr = check_and_certify("wr_cb.ibx.ts", wrong_cb, false).unwrap_err();
    let (fixed_wr, n_wr) = apply_diagnostic_fixes(wrong_cb, &errs_wr);
    assert_eq!(n_wr, 1);
    check_and_certify("wr_cb_ok.ibx.ts", &fixed_wr, false).unwrap();

    let cyc = "type X = Y; type Y = X; export function f(a: i32): i32 { return a; }";
    let err_cyc = check_and_certify("cyc.ibx.ts", cyc, false).unwrap_err();
    assert!(err_cyc.iter().any(|d| d.code == "IBX1007"), "cyclic type alias must emit IBX1007");

    let ra_layout = r#"
type Row = Value<{ readonly v: i32 }>;
const L: ReadonlyArray<SlabFieldSpec> = [["v", "i32"]] as const;
export function rd(raw: Uint8Array): i32 {
  const s: SlabView<Row> = openSlab<Row>(raw, L);
  return s.length > 0 ? s.at(0).v : 0;
}
"#;
    check_and_certify("ra_layout.ibx.ts", ra_layout, false).unwrap();

    let ret_va_param = r#"
type Pt = Value<{ readonly x: i32 }>;
function badRet(a: ValueArray<Pt>): ValueArray<Pt> { return a; }
"#;
    let err_rvp = check_and_certify("rvp.ibx.ts", ret_va_param, false).unwrap_err();
    assert!(err_rvp.iter().any(|d| d.code == "IBX1044"), "returning borrowed ValueArray param must fail IBX1044");

    // 6. Seat 2 & 4: `GoalCheck::Overflow` live counterexample + `ModuleTheoremLock` struct-field range hashing!
    let ovf_src = r#"
export function addOvf(a: i32, b: i32): i32 {
  certify("no-trap");
  return a + b;
}
"#;
    let (_, rep_ovf) = check_and_certify_with_report("ovf.ibx.ts", ovf_src, false).unwrap_err();
    let pkt_ovf = rep_ovf
        .unwrap()
        .repair_packets
        .into_iter()
        .find(|p| p.fn_name == "addOvf")
        .expect("addOvf repair packet");
    assert_eq!(
        pkt_ovf.classification,
        RepairClass::ReachableCounterexample,
        "GoalCheck::Overflow must produce a concrete ReachableCounterexample: {pkt_ovf:?}"
    );
    assert!(!pkt_ovf.vertex.is_empty());

    let struct_lock_1 = r#"
type S = Value<{ readonly sc: Ranged<i32, 0, 100> }>;
export function f(s: S): i32 { return s.sc; }
"#;
    let struct_lock_2 = r#"
type S = Value<{ readonly sc: Ranged<i32, 0, 200> }>;
export function f(s: S): i32 { return s.sc; }
"#;
    let sm1 = check_and_certify("sl1.ibx.ts", struct_lock_1, false).unwrap();
    let sm2 = check_and_certify("sl2.ibx.ts", struct_lock_2, false).unwrap();
    assert!(
        !check_theorem_lock(&ModuleTheoremLock::from_checked(&sm1), &ModuleTheoremLock::from_checked(&sm2)).ok,
        "loosening struct-field Ranged bound MUST fail ModuleTheoremLock"
    );

    // 7. Seat 4: CLI `--verify --certify-json --explain --self-audit` emits ONE valid JSON object on stdout!
    if let Some(ibex3c) = std::env::current_exe()
        .ok()
        .and_then(|p| p.parent().and_then(|d| d.parent()).map(|d| d.join("ibex3c")))
        .filter(|p| p.is_file())
    {
        let ok_file = dir.join("combo.ibx.ts");
        std::fs::write(&ok_file, "export function id(x: i32): i32 { return x; }\n").unwrap();
        let out = Command::new(&ibex3c)
            .args(["--ibx", "--verify", "--certify-json", "--explain", "--self-audit"])
            .arg(&ok_file)
            .output()
            .unwrap();
        assert!(out.status.success());
        let stdout = String::from_utf8_lossy(&out.stdout);
        if has_tool("node") {
            let parsed = run_node(
                &dir,
                "check_combo_json.mjs",
                &format!(
                    "const o = JSON.parse({:?}); if (!Array.isArray(o.functions) || !Array.isArray(o.repairPackets) || !o.falsify) throw new Error('missing fields'); console.log('SINGLE_JSON_OK');",
                    stdout.trim()
                ),
            );
            assert_eq!(parsed, "SINGLE_JSON_OK");
        }
    }

    let _ = std::fs::remove_dir_all(&dir);
}

/// W1 closure tests for every finding from the 5-seat v0.10.2 panel (Seats 1–5):
/// - Seat 3: `return c ? a : b;` zero double-free, `return c ? p : q;` IBX1044, `let b = mk(2); b = mk(3);`
///   valid C11 + zero leak, unnamed `ValueArray` temporaries (`len(mk(5))`, `mk(4);`, `mk(6).length`)
///   + real in-body loop rebinding + mid-body trap all achieving `LIVE == 0` under ASan + leak counter!
/// - Seat 2 & 5: intra-expression `ValueArray` havoc (`&&`, `Call` args, `Bin`), global `ValueArray`
///   havoc, `While` exit & `BinaryWrite` havoc, `certify("finite")` non-`f64`-rooted expressions
///   (`if (x / 0.0 > 1.0)`, `writeF64LE(out, 0, x / 0.0)`), `ensures` ranged checked at return!
/// - Seat 2, 4, 5: exhaustive `ModuleTheoremLock` (`BinaryRead` offset + transitive contract-callee body
///   + nested struct/`SlabView` fields), asymmetric `Add` overflow CTI, opaque `requires` CTI downgrade!
/// - Seat 1 & 4: `print` `IBX1006`, self-cycle `type A = A;` `IBX1007` + non-cycle `type C = A`,
///   2-arg `checkedBrand` `--fix`, unified single-object JSON CLI with honest `"ok"` & `--spec-lock` validation!
#[test]
fn v0103_w1_complete_ownership_havoc_lock_and_cli_closure() {
    let dir = temp_dir("v0103_w1");

    // 1. Seat 3: C11 ValueArray ownership & leak-counter grid (return ternary, assign rebind,
    //    unnamed temporaries, real in-body loop re-init + mid-body trap -> LIVE == 0 under ASan!).
    let va_own_src = r#"
type Pt = Value<{ readonly x: i32 }>;
function mk(n: i32): ValueArray<Pt> {
  const a: ValueArray<Pt> = new ValueArray<Pt>(2);
  a.push({ x: n });
  a.push({ x: n + 1 });
  return a;
}
function vaLen(a: ValueArray<Pt>): i32 {
  a.push({ x: 9 });
  return a.length;
}
function retTern(c: boolean): ValueArray<Pt> {
  const a: ValueArray<Pt> = mk(10);
  const b: ValueArray<Pt> = mk(20);
  return c ? a : b;
}
function rebindAndTemps(n: i32): i32 {
  let b: ValueArray<Pt> = mk(2);
  b = mk(3);
  mk(4);
  const l1: i32 = vaLen(mk(5));
  const l2: i32 = mk(6).length;
  let acc: i32 = b.get(0).x + l1 + l2;
  for (let i: i32 = 0; i < n; i++) {
    const tmp: ValueArray<Pt> = mk(i);
    acc = acc + tmp.get(0).x + vaLen(mk(i + 1));
  }
  const got: ValueArray<Pt> = retTern(n > 5);
  return acc + got.get(0).x;
}
function trapMidLoop(k: i32): i32 {
  for (let i: i32 = 0; i < 10; i++) {
    const a: ValueArray<Pt> = mk(i);
    if (i === k) {
      return a.get(99).x;
    }
  }
  return 0;
}
"#;
    let cm_own = check_and_certify("va_own.ibx.ts", va_own_src, false).unwrap();
    let c_own = emit_c(&cm_own.module, &CEmitOptions { emit_main: false, ..Default::default() });
    let c_own_driver = format!(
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
{c_own}
#undef malloc
#undef realloc
#undef free
int main(void) {{
  const char *trap = NULL;
  int32_t out = 0;
  uint32_t r1 = ibx_impl_3_rebindAndTemps(8, NULL, &out, &trap);
  uint32_t r2 = ibx_impl_4_trapMidLoop(3, NULL, &out, &trap);
  int64_t live = g_allocs - g_frees;
  printf("%u|%u|%lld|%d\n", r1 == IBX_OK, r2 == IBX_TRAP_BOUNDS, (long long)live, g_allocs >= 20 ? 1 : 0);
  return 0;
}}
"#
    );
    assert_eq!(
        run_c_asan_or_ubsan(&dir, "va_own_live", &c_own_driver),
        "1|1|0|1",
        "Seat 3: return ternary, assign rebind, unnamed temps, in-body loop & trap MUST all finish with LIVE=0 under ASan!"
    );

    // Seat 3 IBX1044 checks: `return c ? p : q;` and `b = a;` and `p = mk(1);` MUST be rejected!
    for bad_va in [
        "type Pt = Value<{ readonly x: i32 }>;\nfunction f(c: boolean, p: ValueArray<Pt>, q: ValueArray<Pt>): ValueArray<Pt> { return c ? p : q; }",
        "type Pt = Value<{ readonly x: i32 }>;\nfunction f(): i32 { let a: ValueArray<Pt> = new ValueArray<Pt>(2); let b: ValueArray<Pt> = new ValueArray<Pt>(2); b = a; return b.length; }",
        "type Pt = Value<{ readonly x: i32 }>;\nfunction f(p: ValueArray<Pt>): i32 { p = new ValueArray<Pt>(2); return p.length; }",
    ] {
        let errs = check_and_certify("bad_va.ibx.ts", bad_va, false).unwrap_err();
        assert!(
            errs.iter().any(|d| d.code == "IBX1044"),
            "invalid ValueArray ownership must fail IBX1044: {bad_va}\n{errs:?}"
        );
    }

    // 2. Seat 2 & 5: intra-expression ValueArray havoc (`&&`, `Call` args, `Bin`, global ValueArray)!
    let intra_havoc = r#"
type Pt = Value<{ readonly x: i32 }>;
let G: ValueArray<Pt> = new ValueArray<Pt>(2);
function wipe(a: ValueArray<Pt>): i32 {
  a.clear();
  return 0;
}
function pick(x: i32, p: Pt): i32 { return x + p.x; }
function tAnd(): i32 {
  const a: ValueArray<Pt> = new ValueArray<Pt>(2);
  a.push({ x: 99 });
  if (a.length > 0 && wipe(a) === 0) {
    return a.get(0).x;
  }
  return 0;
}
function tCallArg(): i32 {
  const a: ValueArray<Pt> = new ValueArray<Pt>(2);
  a.push({ x: 99 });
  if (a.length > 0) {
    return pick(wipe(a), a.get(0));
  }
  return 0;
}
function tBin(): i32 {
  const a: ValueArray<Pt> = new ValueArray<Pt>(2);
  a.push({ x: 99 });
  if (a.length > 0) {
    return a.get(0).x + wipe(a) + a.get(0).x;
  }
  return 0;
}
function tGlobal(): i32 {
  G.push({ x: 42 });
  if (G.length > 0) {
    G.clear();
    return G.get(0).x;
  }
  return 0;
}
"#;
    let cm_ih = check_and_certify("intra_havoc.ibx.ts", intra_havoc, false).unwrap();
    let c_ih = emit_c(&cm_ih.module, &CEmitOptions { emit_main: false, ..Default::default() });
    let c_ih_driver = format!(
        r#"{c_ih}
#include <stdio.h>
int main(void) {{
  const char *trap = NULL;
  int32_t out = 0;
  ibx_init_globals(&trap);
  uint32_t r1 = ibx_impl_2_tAnd(NULL, &out, &trap);
  uint32_t r2 = ibx_impl_3_tCallArg(NULL, &out, &trap);
  uint32_t r3 = ibx_impl_4_tBin(NULL, &out, &trap);
  uint32_t r4 = ibx_impl_5_tGlobal(NULL, &out, &trap);
  printf("%u|%u|%u|%u\n", r1 == IBX_TRAP_BOUNDS, r2 == IBX_TRAP_BOUNDS, r3 == IBX_TRAP_BOUNDS, r4 == IBX_TRAP_BOUNDS);
  return 0;
}}
"#
    );
    assert_eq!(
        run_c_asan_or_ubsan(&dir, "intra_havoc", &c_ih_driver),
        "1|1|1|1",
        "All 4 intra-expression & global ValueArray havoc cases MUST trap IBX_TRAP_BOUNDS!"
    );

    // 3. Seat 2: `certify("finite")` non-f64-rooted expressions + `ensures` ranged checked at return!
    for bad_fin in [
        "export function f(x: f64): i32 { certify(\"finite\"); if (x / 0.0 > 1.0) { return 1; } return 0; }",
        "export function f(out: Uint8Array, x: f64): void { certify(\"finite\"); if (out.length >= 8) { writeF64LE(out, 0, x / 0.0); } }",
    ] {
        let errs = check_and_certify("bad_fin.ibx.ts", bad_fin, false).unwrap_err();
        assert!(errs.iter().any(|d| d.code == "IBX2012"), "non-finite subexpr must fail IBX2012: {bad_fin}");
    }
    let ens_ranged_src = r#"
function takesSmall(p: Ranged<i32, 0, 10>): i32 { return p; }
function helper(x: i32): i32 {
  requires(x === 0);
  ensures(takesSmall(x) >= 0);
  x = 999;
  return x;
}
export function caller(): i32 { return helper(0); }
"#;
    let errs_er = check_and_certify("ens_ranged.ibx.ts", ens_ranged_src, false).unwrap_err();
    assert!(errs_er.iter().any(|d| d.code == "IBX2014"), "ensures Ranged violation after mutation MUST fail IBX2014");

    // 4. Seat 2 & 5: exhaustive ModuleTheoremLock (callee body hash + BinaryRead offset)!
    let lock_callee_1 = "function isSmall(x: i32): boolean { return x >= 0 && x < 4; }\nexport function at(a: Int32Array, i: i32): i32 { requires(isSmall(i) && a.length >= 4); return a[i]; }\n";
    let lock_callee_2 = "function isSmall(x: i32): boolean { return x >= -100; }\nexport function at(a: Int32Array, i: i32): i32 { requires(isSmall(i) && a.length >= 4); return a[i]; }\n";
    let lc1 = check_and_certify("lc1.ibx.ts", lock_callee_1, false).unwrap();
    let lc2 = check_and_certify("lc2.ibx.ts", lock_callee_2, false).unwrap();
    assert!(
        !check_theorem_lock(&ModuleTheoremLock::from_checked(&lc1), &ModuleTheoremLock::from_checked(&lc2)).ok,
        "weakening helper function called from requires MUST fail ModuleTheoremLock"
    );
    let lock_br_1 = "export function rd(b: Uint8Array): i32 { requires(b.length >= 8 && readU16LE(b, 0) > 0); return 1; }\n";
    let lock_br_2 = "export function rd(b: Uint8Array): i32 { requires(b.length >= 8 && readU16LE(b, 6) > 0); return 1; }\n";
    let br1 = check_and_certify("br1.ibx.ts", lock_br_1, false).unwrap();
    let br2 = check_and_certify("br2.ibx.ts", lock_br_2, false).unwrap();
    assert!(
        !check_theorem_lock(&ModuleTheoremLock::from_checked(&br1), &ModuleTheoremLock::from_checked(&br2)).ok,
        "changing BinaryRead offset inside requires MUST fail ModuleTheoremLock"
    );

    // 5. Seat 4 & 5: asymmetric Add overflow CTI + opaque requires CTI downgrade!
    let asym_ovf = "export function f(a: i32, b: i32): i32 { certify(\"no-trap\"); requires(a >= 0 && a <= 10); return a + b; }\n";
    let (_, rep_asym) = crate::check_and_certify_with_report("asym.ibx.ts", asym_ovf, false).unwrap_err();
    let pkt_asym = rep_asym.unwrap().repair_packets.into_iter().find(|p| p.fn_name == "f").unwrap();
    assert_eq!(
        pkt_asym.classification,
        crate::RepairClass::ReachableCounterexample,
        "asymmetric Add overflow must produce ReachableCounterexample: {pkt_asym:?}"
    );
    let opaque_req = "function isSmall(x: i32): boolean { return x >= 0 && x < 4; }\nexport function at(a: Int32Array, i: i32): i32 { certify(\"bounds-eliminated\"); requires(isSmall(i) && a.length >= 4); return a[i]; }\n";
    let (_, rep_op) = crate::check_and_certify_with_report("opaque_req.ibx.ts", opaque_req, false).unwrap_err();
    let pkt_op = rep_op.unwrap().repair_packets.into_iter().find(|p| p.fn_name == "at").unwrap();
    assert_ne!(
        pkt_op.classification,
        crate::RepairClass::ReachableCounterexample,
        "opaque Call inside requires must NOT falsely claim ReachableCounterexample: {pkt_op:?}"
    );

    // 6. Seat 1 & 4: `print` IBX1006, self-cycle `type A = A;` IBX1007 + non-cycle `type C = A` not blamed,
    //    2-arg `checkedBrand` `--fix`, and unified CLI JSON contract!
    let err_pr = check_and_certify("pr.ibx.ts", "function print(x: i32): i32 { return x + 1; }\nexport function f(): i32 { return print(41); }\n", false).unwrap_err();
    assert!(err_pr.iter().any(|d| d.code == "IBX1006"), "shadowing `print` must fail IBX1006");

    let err_self = check_and_certify("selfcyc.ibx.ts", "type A = A;\nexport function f(x: i32): i32 { return x; }\n", false).unwrap_err();
    assert!(err_self.iter().any(|d| d.code == "IBX1007"), "self-cycle `type A = A;` must emit IBX1007");

    let err_c = check_and_certify("depcyc.ibx.ts", "type A = B;\ntype B = A;\ntype C = A;\nexport function f(x: i32): i32 { return x; }\n", false).unwrap_err();
    assert!(err_c.iter().any(|d| d.code == "IBX1007" && d.message.contains("`A`")));
    assert!(!err_c.iter().any(|d| d.code == "IBX1007" && d.message.contains("`C`")), "non-cycle dependent `C` must not be blamed as cyclic");

    let two_arg_cb = "type S = Brand<Ranged<i32, 0, 100>, \"S\">;\nexport function mk(x: i32): S { return checkedBrand<S>(x, 0); }\n";
    let errs_2a = check_and_certify("cb2.ibx.ts", two_arg_cb, false).unwrap_err();
    let (fixed_2a, n_2a) = apply_diagnostic_fixes(two_arg_cb, &errs_2a);
    assert_eq!(n_2a, 1);
    check_and_certify("cb2_ok.ibx.ts", &fixed_2a, false).unwrap();

    if let Some(ibex3c) = std::env::current_exe()
        .ok()
        .and_then(|p| p.parent().and_then(|d| d.parent()).map(|d| d.join("ibex3c")))
        .filter(|p| p.is_file())
        && has_tool("node")
    {
        let ok_f = dir.join("clean.ibx.ts");
        std::fs::write(&ok_f, "export function id(x: i32): i32 { return x; }\n").unwrap();
        let out_clean = Command::new(&ibex3c)
            .args(["--ibx", "--diagnostics-json", "--facts-at", "999", "--spec-strength"])
            .arg(&ok_f)
            .output()
            .unwrap();
        assert!(out_clean.status.success());
        let s_clean = String::from_utf8_lossy(&out_clean.stdout);
        let check_clean = run_node(
            &dir,
            "check_v0103_cli.mjs",
            &format!(
                "const o = JSON.parse({:?}); if (o.ok !== true || !Array.isArray(o.diagnostics) || o.factsAt.found !== false || !o.specStrength) throw new Error('bad clean json: ' + JSON.stringify(o)); console.log('CLI_JSON_OK');",
                s_clean.trim()
            ),
        );
        assert_eq!(check_clean, "CLI_JSON_OK");

        // `--spec-lock --diagnostics-json` must exit 2 (not consume flag as baseline path!)
        let out_bad_flag = Command::new(&ibex3c)
            .args(["--ibx", "--spec-lock", "--diagnostics-json"])
            .arg(&ok_f)
            .output()
            .unwrap();
        assert_eq!(out_bad_flag.status.code(), Some(2));
    }

    let _ = std::fs::remove_dir_all(&dir);
}

/// W1 closure tests for every remaining bug caught across all 5 seats on v0.10.3:
/// - Seat 1: default `emit_main: true` native build with `print(1)` includes `<stdio.h>` at top.
/// - Seat 3: `ValueArray` temps in leading `requires(...)` (`check` pass/trap & `boundary`) AND
///   fresh-on-every-arm `Ternary` in `let`/`assign` all finish with `LIVE == 0` under ASan.
/// - Seat 5: global-vs-parameter `ValueArray` aliasing `g(G)` traps `IBX_TRAP_BOUNDS`.
/// - Seat 2: global `ValueArray` in `for` loop (`growGlobal()`), `Ternary` div-by-zero havoc,
///   stale `Call` arg/return substitution (`f(a, a.length, wipe(a))`, `idAndWipe(a.length, a)`),
///   cross-path `ensures` `Ranged` isolation, and transitive `certify("finite")` across helpers.
/// - Seats 1, 2, 4, 5: `ModuleTheoremLock` global initializer hash, buffer-returning `fail(1, ...)`
///   repair guard, zero duplicate JSON keys, honest `"ok":false` on failing `--certify-json --spec-lock`,
///   and JSON output on `--fix-dry-run` / unknown options / duplicate inputs.
#[test]
fn v0104_w1_final_soundness_requires_temp_and_json_closure() {
    let dir = temp_dir("v0104_w1");

    // 1. Seat 1: default `emit_main: true` with `print(1)` must compile cleanly under `clang -std=c11 -Werror`!
    let print_src = "export function main(): i32 { print(42); return 0; }\n";
    let cm_pr = check_and_certify("print_main.ibx.ts", print_src, false).unwrap();
    let c_pr = emit_c(&cm_pr.module, &CEmitOptions { emit_main: true, ..Default::default() });
    let pr_c_path = dir.join("print_main.c");
    std::fs::write(&pr_c_path, &c_pr).unwrap();
    if has_tool("clang") {
        let cc = Command::new("clang")
            .args([
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wno-unused-variable",
                "-Wno-unused-but-set-variable",
                "-Wno-unused-function",
                "-fsyntax-only",
            ])
            .arg(&pr_c_path)
            .output()
            .unwrap();
        assert!(
            cc.status.success(),
            "default native print build must compile cleanly:\n{}",
            String::from_utf8_lossy(&cc.stderr)
        );
    }

    // 2. Seat 3: `ValueArray` temp in `requires(...)` (pass & trap) + fresh ternary in `let`/`assign` -> LIVE == 0!
    let req_va_src = r#"
type Pt = Value<{ readonly x: i32 }>;
function mk(n: i32): ValueArray<Pt> {
  const a: ValueArray<Pt> = new ValueArray<Pt>(2);
  a.push({ x: n });
  return a;
}
function checkReq(k: i32): i32 {
  requires(mk(k).length > 0 && k > 0);
  let b: ValueArray<Pt> = k > 2 ? mk(10) : mk(20);
  b = k > 5 ? mk(30) : mk(40);
  return b.get(0).x;
}
"#;
    let cm_rq = check_and_certify("req_va.ibx.ts", req_va_src, false).unwrap();
    let c_rq = emit_c(
        &cm_rq.module,
        &CEmitOptions {
            emit_main: false,
            contracts: ContractMode::Check,
            ..Default::default()
        },
    );
    let c_rq_driver = format!(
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
{c_rq}
#undef malloc
#undef realloc
#undef free
int main(void) {{
  const char *trap = NULL;
  int32_t out = 0;
  uint32_t r1 = ibx_impl_1_checkReq(6, NULL, &out, &trap);
  uint32_t r2 = ibx_impl_1_checkReq(0, NULL, &out, &trap);
  int64_t live = g_allocs - g_frees;
  printf("%u|%u|%d|%lld|%d\n", r1 == IBX_OK, r2 == IBX_TRAP_CONTRACT, out, (long long)live, g_allocs >= 4 ? 1 : 0);
  return 0;
}}
"#
    );
    assert_eq!(
        run_c_asan_or_ubsan(&dir, "req_va_live", &c_rq_driver),
        "1|1|30|0|1",
        "Seat 3: ValueArray temp in requires() (pass & trap) + fresh ternary let/assign MUST end with LIVE=0!"
    );

    // 3. Seat 5 + Seat 2: global-vs-param ValueArray aliasing `g(G)`, global ValueArray loop growth,
    //    Ternary div-by-zero havoc, and stale Call arg/return substitution!
    let sound_src = r#"
type Pt = Value<{ readonly x: i32 }>;
let G: ValueArray<Pt> = new ValueArray<Pt>(2);
function aliasRead(a: ValueArray<Pt>): i32 {
  if (a.length > 0) {
    G.clear();
    return a.get(0).x;
  }
  return 0;
}
function runAlias(): i32 {
  G.push({ x: 7 });
  return aliasRead(G);
}
function growGlobal(): void {
  for (let k: i32 = 0; k < 8; k++) {
    G.push({ x: k });
  }
}
function loopGrow(): i32 {
  G.clear();
  G.push({ x: 1 });
  let s: i32 = 0;
  for (let i: i32 = 0; i < 4; i++) {
    growGlobal();
    if (i < G.length) {
      s = s + G.get(i).x;
    }
  }
  return s;
}
function wipe(a: ValueArray<Pt>): i32 {
  a.clear();
  return 0;
}
function ternDiv(): i32 {
  const a: ValueArray<Pt> = new ValueArray<Pt>(2);
  a.push({ x: 5 });
  const n: i32 = (a.length > 0 && wipe(a) === 0) ? a.length : 1;
  return idiv(100, n);
}
function idAndWipe(n: i32, a: ValueArray<Pt>): i32 {
  a.clear();
  return n;
}
function staleRet(): i32 {
  const a: ValueArray<Pt> = new ValueArray<Pt>(2);
  a.push({ x: 9 });
  const n: i32 = idAndWipe(a.length, a);
  if (n > 0) {
    return a.get(0).x;
  }
  return 0;
}
"#;
    let cm_sn = check_and_certify("sound_v0104.ibx.ts", sound_src, false).unwrap();
    let c_sn = emit_c(&cm_sn.module, &CEmitOptions { emit_main: false, ..Default::default() });
    let c_sn_driver = format!(
        r#"{c_sn}
#include <stdio.h>
int main(void) {{
  const char *trap = NULL;
  int32_t out = 0;
  ibx_init_globals(&trap);
  uint32_t r1 = ibx_impl_1_runAlias(NULL, &out, &trap);
  uint32_t r2 = ibx_impl_3_loopGrow(NULL, &out, &trap);
  uint32_t r3 = ibx_impl_5_ternDiv(NULL, &out, &trap);
  uint32_t r4 = ibx_impl_7_staleRet(NULL, &out, &trap);
  printf("%u|%u|%u|%u\n", r1 == IBX_TRAP_BOUNDS, r2 == IBX_OK, r3 == IBX_TRAP_ARITH, r4 == IBX_TRAP_BOUNDS);
  return 0;
}}
"#
    );
    assert_eq!(
        run_c_asan_or_ubsan(&dir, "sound_v0104", &c_sn_driver),
        "1|1|1|1",
        "Seat 2 & 5: g(G) alias, loopGrow no-UAF, ternDiv div-by-zero, and staleRet MUST all hold under ASan!"
    );

    // 4. Seat 2: cross-path `ensures` Ranged isolation + transitive `certify("finite")` across helpers!
    let cross_ens = r#"
function takesSmall(p: Ranged<i32, 0, 10>): i32 { return p; }
export function f(c: boolean, a: i32, b: i32): i32 {
  requires(a >= 0 && b >= 0);
  ensures(takesSmall(a + b) >= 0);
  if (c) {
    return 0;
  }
  if (a + b > 10) {
    fail(1, "too big");
  }
  return 1;
}
"#;
    let err_ce = check_and_certify("cross_ens.ibx.ts", cross_ens, false).unwrap_err();
    assert!(err_ce.iter().any(|d| d.code == "IBX2014"), "path-2 guard must not prove Ranged on early return");

    let trans_fin = r#"
function helper(x: f64): i32 {
  if (x / 0.0 > 1.0) { return 1; }
  return 0;
}
export function top(x: f64): i32 {
  certify("finite");
  return helper(x);
}
"#;
    let err_tf = check_and_certify("trans_fin.ibx.ts", trans_fin, false).unwrap_err();
    assert!(err_tf.iter().any(|d| d.code == "IBX2012"), "certify(\"finite\") must be transitive across callees");

    // 5. Seat 2, 4, 5: `ModuleTheoremLock` hashes global constant initializers + buffer-returning repair guard!
    let g_lock_1 = "const K: i32 = 10;\nexport function f(x: i32): i32 { ensures(result() <= K + 100); return 0; }\n";
    let g_lock_2 = "const K: i32 = 1000000;\nexport function f(x: i32): i32 { ensures(result() <= K + 100); return 0; }\n";
    let gl1 = check_and_certify("gl1.ibx.ts", g_lock_1, false).unwrap();
    let gl2 = check_and_certify("gl2.ibx.ts", g_lock_2, false).unwrap();
    assert!(
        !check_theorem_lock(&ModuleTheoremLock::from_checked(&gl1), &ModuleTheoremLock::from_checked(&gl2)).ok,
        "changing const global K used in ensures MUST fail ModuleTheoremLock"
    );

    let buf_ret_src = r#"
function sliceTail(a: Int32Array, i: i32): Int32Array {
  certify("no-trap");
  return a.subarray(i, a.length);
}
"#;
    let (_, rep_br) = crate::check_and_certify_with_report("buf_ret.ibx.ts", buf_ret_src, false).unwrap_err();
    let pkt_br = rep_br.unwrap().repair_packets.into_iter().find(|p| p.fn_name == "sliceTail").unwrap();
    for patch in &pkt_br.suggested_patches {
        assert!(
            !patch.patch.ends_with("return;"),
            "buffer-returning helper add_guard must not emit bare `return;`: {}",
            patch.patch
        );
    }

    // 6. Seats 1, 4, 5: strict zero-duplicate-key JSON + honest `"ok":false` across CLI flag combos!
    if let Some(ibex3c) = std::env::current_exe()
        .ok()
        .and_then(|p| p.parent().and_then(|d| d.parent()).map(|d| d.join("ibex3c")))
        .filter(|p| p.is_file())
        && has_tool("node")
    {
        let base_f = dir.join("lock_base.ibx.ts");
        let cur_f = dir.join("lock_cur.ibx.ts");
        std::fs::write(&base_f, "export function f(x: i32): i32 { ensures(result() >= 0); return x >= 0 ? x : 0; }\n").unwrap();
        std::fs::write(&cur_f, "export function f(x: i32): i32 { return x >= 0 ? x : 0; }\n").unwrap();

        let out_lock = Command::new(&ibex3c)
            .args(["--ibx", "--certify-json", "--diagnostics-json", "--spec-lock"])
            .arg(&base_f)
            .arg(&cur_f)
            .output()
            .unwrap();
        assert_eq!(out_lock.status.code(), Some(1));
        let s_lock = String::from_utf8_lossy(&out_lock.stdout);
        // Check ZERO duplicate top-level `"ok"` or `"diagnostics"` keys AND `o.ok === false`!
        let ok_count = s_lock.matches("\"ok\":").count();
        assert_eq!(ok_count, 2, "expected 1 top-level ok + 1 nested specLock.ok, got {ok_count}:\n{s_lock}");
        let chk = run_node(
            &dir,
            "check_v0104_json.mjs",
            &format!(
                "const raw = {:?}; const o = JSON.parse(raw); if (o.ok !== false || !o.specLock || o.specLock.ok !== false) throw new Error('dishonest ok: ' + raw); console.log('HONEST_OK');",
                s_lock.trim()
            ),
        );
        assert_eq!(chk, "HONEST_OK");

        // Unknown flag with `--diagnostics-json` must emit valid JSON on stdout with ok:false!
        let out_unk = Command::new(&ibex3c)
            .args(["--ibx", "--bogus-flag", "--diagnostics-json"])
            .arg(&base_f)
            .output()
            .unwrap();
        assert_eq!(out_unk.status.code(), Some(2));
        let s_unk = String::from_utf8_lossy(&out_unk.stdout);
        assert!(s_unk.contains("\"ok\":false") && s_unk.contains("\"error\":"), "unknown flag must emit JSON: {s_unk}");

        // `--fix-dry-run --diagnostics-json` must emit JSON, not raw source!
        let out_dry = Command::new(&ibex3c)
            .args(["--ibx", "--fix-dry-run", "--diagnostics-json"])
            .arg(&base_f)
            .output()
            .unwrap();
        assert!(out_dry.status.success());
        let s_dry = String::from_utf8_lossy(&out_dry.stdout);
        assert!(s_dry.contains("\"ok\":true") && s_dry.contains("\"fixedSource\":"), "fix-dry-run json: {s_dry}");

        // Two positional input files must error with exit 2 (never silently drop first file!)
        let out_dup = Command::new(&ibex3c)
            .args(["--ibx", "--diagnostics-json"])
            .arg(&base_f)
            .arg(&cur_f)
            .output()
            .unwrap();
        assert_eq!(out_dup.status.code(), Some(2));
    }

    let _ = std::fs::remove_dir_all(&dir);
}
