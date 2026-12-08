//! Adversarial red-team regression, seeded differential fuzzing, and live `ibex-vm`
//! GC/OOM/snapshot stress tests for `v0.16`–`v0.18` (`LLP 0020.020`–`0020.023`).

use std::path::PathBuf;
use std::process::Command;

use crate::{
    CEmitOptions, ContractMode, JsEmitOptions, WasmEmitOptions, analyze_spec_strength,
    check_and_certify, check_theorem_lock, compile_wasm_module, emit_bundle, emit_c, emit_dts,
    emit_h_named, emit_js, emit_leaf_pack, emit_rs, emit_seam_js_with_meta,
    format_diagnostics_human, format_ibex_guide, ibex_ts_prelude,
};

fn tmp_dir(tag: &str) -> PathBuf {
    let p = std::env::temp_dir().join(format!("ibx_v018_rt_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&p);
    std::fs::create_dir_all(&p).expect("mkdir tmp");
    p
}

/// Parse a `.d.ts` file with `oxc_parser` (`SourceType::d_ts()`) and verify zero parse errors.
fn assert_valid_dts_syntax(label: &str, dts: &str) {
    let alloc = oxc_allocator::Allocator::default();
    let parsed = oxc_parser::Parser::new(&alloc, dts, oxc_span::SourceType::d_ts()).parse();
    assert!(
        parsed.diagnostics.is_empty(),
        "{label} `.d.ts` failed Oxc TS parse:\n{:?}\n--- source ---\n{dts}",
        parsed.diagnostics
    );
}

#[test]
fn redteam_unlock1_soundness_aliasing_wasm_proxy_and_codegen_closure() {
    // 1. Bug 1A: `ValueArray::pop()` inside `fixedArrayOf` inside loop must NOT leave stale
    //    `LinFactStore::equalities` that discharge OOB `va[idx]` as `unchecked = true`!
    let va_loop_src = r#"
type Row = Value<{ readonly x: i32 }>;
function staleEqAfterLoop(): i32 {
  const va = new ValueArray<Row>(4);
  va.push({ x: 10 });
  va.push({ x: 20 });
  const idx: i32 = i32(va.length - 1);
  for (let i: i32 = 0; i < 2; i++) {
    const tmp = fixedArrayOf<i32, 1>(va.pop().x);
    if (tmp[0] < 0) return -1;
  }
  return va[idx].x;
}
"#;
    let cm_va1 = check_and_certify("rt_va1.ibx.ts", va_loop_src, false).expect("va1 compiles");
    assert!(
        !cm_va1.report.functions[0].bounds_eliminated,
        "stale equality after FixedArrayLit VA pop must NOT eliminate bounds check!"
    );

    // 2. Bug 1B: `fixedArrayInit` popping a `ValueArray` must havoc DBM & facts!
    let va_init_src = r#"
type Row = Value<{ readonly x: i32 }>;
function fixedInitDropHavoc(): i32 {
  const va = new ValueArray<Row>(4);
  va.push({ x: 10 });
  va.push({ x: 20 });
  const a = fixedArrayInit<i32, 2>(2, (i) => va.pop().x);
  return (a[0] + va[0].x) | 0;
}
"#;
    let cm_va2 = check_and_certify("rt_va2.ibx.ts", va_init_src, false).expect("va2 compiles");
    assert!(
        !cm_va2.report.functions[0].bounds_eliminated,
        "FixedArrayInit VA pop must havoc DBM and keep va[0] bounds check!"
    );

    // 3. Bug 2: `.subarray()` cannot widen `In<T>` -> `InOut<T>` or `Out<T>` -> `In<T>`,
    //    and local `InWrap` over a mutable buffer cannot be written through!
    let ro_sub_bypass = r#"
type InB = ViewBundle<{ readonly ro: In<Int32Array> }>;
type MutWrap = ViewBundle<{ readonly buf: InOut<Int32Array> }>;
export function mutateReadonlyIn(b: InB): i32 {
  const w: MutWrap = { buf: b.ro.subarray(0, b.ro.length) };
  const a = openI32Arena(w.buf);
  const s = arenaAlloc(a, 1);
  s[0] = 999;
  return s[0];
}
"#;
    let err = check_and_certify("rt_ro_sub.ibx.ts", ro_sub_bypass, false)
        .expect_err("ro.subarray -> InOut ViewBundle must be rejected");
    assert!(
        err.iter().any(|d| d.code == "IBX1161" || d.code == "IBX1040"),
        "expected IBX1161/IBX1040:\n{}",
        format_diagnostics_human(&err)
    );

    let local_in_write = r#"
type InWrap = ViewBundle<{ readonly buf: In<Int32Array> }>;
export function writeThroughLocalIn(m: InOut<Int32Array>): i32 {
  const roView: InWrap = { buf: m };
  roView.buf[0] = 42;
  return roView.buf[0];
}
"#;
    let err2 = check_and_certify("rt_local_in.ibx.ts", local_in_write, false)
        .expect_err("writing through local In ViewBundle field must be rejected");
    assert!(
        err2.iter().any(|d| d.code == "IBX1031" || d.code == "IBX1040"),
        "expected IBX1031/IBX1040:\n{}",
        format_diagnostics_human(&err2)
    );
}

#[test]
fn redteam_unlock1_structural_arena_shadow_codegen_wasm_and_spec_strength() {
    // 1. Bug 3 structural rejections (`IBX1160`): empty, non-readonly, duplicate, cyclic, >32 fields.
    let mut over32 = String::from("type Big = ViewBundle<{");
    for i in 0..33 {
        over32.push_str(&format!(" readonly f{i}: In<Int32Array>;"));
    }
    over32.push_str(" }>; export function f(b: Big): i32 { return b.f0[0]; }");

    for (tag, bad_src) in [
        (
            "empty",
            "type Empty = ViewBundle<{}>; export function f(e: Empty, x: i32): i32 { return x; }",
        ),
        (
            "non_readonly",
            "type NR = ViewBundle<{ a: In<Int32Array> }>; export function f(b: NR): i32 { return b.a[0]; }",
        ),
        (
            "dup_field",
            "type D = ViewBundle<{ readonly a: In<Int32Array>; readonly a: In<Int32Array> }>; export function f(b: D): i32 { return b.a[0]; }",
        ),
        (
            "cycle",
            "type A = ViewBundle<{ readonly b: B }>; type B = ViewBundle<{ readonly a: A }>; export function f(x: i32): i32 { return x; }",
        ),
        ("over32", over32.as_str()),
    ] {
        let err = check_and_certify(&format!("rt_{tag}.ibx.ts"), bad_src, false)
            .expect_err(&format!("{tag} must be rejected"));
        assert!(
            err.iter().any(|d| d.code == "IBX1160"),
            "{tag} must emit IBX1160:\n{}",
            format_diagnostics_human(&err)
        );
    }

    // 2. Bug 5: All 4 `IBX1162` arena exclusivity bypasses rejected!
    let arena_bypasses = [
        (
            "branch_preuse",
            r#"
export function f(scratch: InOut<Int32Array>, flag: i32): i32 {
  const pre = scratch.subarray(0, 4);
  if (flag === 0) {
    const a = openI32Arena(scratch);
    const s = arenaAlloc(a, 4);
    s[0] = 77;
    return pre[0];
  }
  return 0;
}
"#,
        ),
        (
            "struct_view_preuse",
            r#"
type Row = Value<{ readonly x: i32 }>;
const LAYOUT = [["x", "i32"]] as const;
export function f(scratch: InOut<Uint8Array>): i32 {
  const view = openStructView<Row>(scratch, LAYOUT);
  const a = openU8Arena(scratch);
  const s = arenaAlloc(a, 4);
  s[0] = 42;
  return view[0].x;
}
"#,
        ),
        (
            "local_alias",
            r#"
export function f(scratch: InOut<Int32Array>): i32 {
  const alias = scratch;
  const a = openI32Arena(alias);
  const s = arenaAlloc(a, 4);
  s[0] = 11;
  return scratch[0];
}
"#,
        ),
        (
            "arrow_capture",
            r#"
function apply(cb: (i: i32) => i32): i32 { return cb(0); }
export function f(scratch: InOut<Int32Array>): i32 {
  const a = openI32Arena(scratch);
  const s = arenaAlloc(a, 4);
  s[0] = 9;
  return apply((i: i32) => scratch[i]);
}
"#,
        ),
    ];
    for (tag, src) in arena_bypasses {
        let err = check_and_certify(&format!("rt_{tag}.ibx.ts"), src, false)
            .expect_err(&format!("{tag} must fail IBX1162"));
        assert!(
            err.iter().any(|d| d.code == "IBX1162"),
            "{tag} must emit IBX1162:\n{}",
            format_diagnostics_human(&err)
        );
    }

    // 3. Bug 6: Lexical shadowing of `BumpArena` & `ViewBundle` rejected cleanly!
    let shadow_arena = r#"
export function f(scratch: InOut<Int32Array>): i32 {
  const a = openI32Arena(scratch);
  {
    const a: i32 = 10;
    const s = arenaAlloc(a, 4);
    s[0] = 7;
    return s[0];
  }
}
"#;
    assert!(
        check_and_certify("rt_shadow_a.ibx.ts", shadow_arena, false).is_err(),
        "shadowed arena must be rejected"
    );

    let shadow_bundle = r#"
type B = ViewBundle<{ readonly x: In<Int32Array> }>;
function readB(b: B): i32 { return b.x[0]; }
export function f(b: B, other: In<Int32Array>): i32 {
  {
    const b = other;
    return readB(b);
  }
}
"#;
    assert!(
        check_and_certify("rt_shadow_b.ibx.ts", shadow_bundle, false).is_err(),
        "shadowed bundle must be rejected"
    );

    // 4. Bug 4 (`switch` + nested `if` arena) + Bug 7 (C11/Rust keywords + `_len`/snake collisions)
    //    + Bug 8 (Wasm Proxy length spoofing) + Bug 9 (generic fn taking ViewBundle) + Medium 10 (`--spec-strength`)!
    let mega_src = r#"
type BadFields = ViewBundle<{
  readonly a: In<Int32Array>;
  readonly a_len: In<Int32Array>;
  readonly double: In<Int32Array>;
  readonly type: In<Int32Array>;
  readonly fooBar: InOut<Int32Array>;
  readonly foo_bar: InOut<Int32Array>;
}>;

type Pair = ViewBundle<{
  readonly lhs: In<Int32Array>;
  readonly rhs: InOut<Int32Array>;
}>;

function pickFirst<T>(p: Pair, x: T): T {
  if (p.lhs.length > 0 && p.lhs[0] > 0) return x;
  return x;
}

export function testBadFieldsAndGen(
  register: BadFields,
  p: Pair,
  out_result: i32,
  p_0: i32,
): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires(
    register.a.length >= 1
      && register.a_len.length >= 1
      && register.double.length >= 1
      && register.type.length >= 1
      && register.fooBar.length >= 1
      && register.foo_bar.length >= 1
      && p.lhs.length >= 1
      && p.rhs.length >= 1
  );
  ensures((r) => r >= 0);
  register.fooBar[0] = (register.a[0] + register.a_len[0]) | 0;
  register.foo_bar[0] = (register.double[0] + register.type[0]) | 0;
  p.rhs[0] = pickFirst<i32>(p, (out_result + p_0) | 0);
  const v: i32 = (register.fooBar[0] + register.foo_bar[0] + p.rhs[0]) | 0;
  return v < 0 ? 0 : v;
}

export function switchAndNestedIfArena(scratch: InOut<Int32Array>, mode: i32, inner: i32): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires(scratch.length >= 8);
  const a = openI32Arena(scratch);
  switch (mode) {
    case 0: {
      const s0 = arenaAlloc(a, 4);
      s0[0] = 10;
      if (inner !== 0) {
        const s0b = arenaAlloc(a, 4);
        s0b[0] = 5;
        return (s0[0] + s0b[0]) | 0;
      }
      return s0[0];
    }
    case 1: {
      const s1 = arenaAlloc(a, 4);
      s1[0] = 20;
      return s1[0];
    }
    default:
      return 30;
  }
}
"#;
    let cm = check_and_certify("rt_mega.ibx.ts", mega_src, true)
        .unwrap_or_else(|e| panic!("mega_src failed:\n{}", format_diagnostics_human(&e)));
    assert_valid_dts_syntax("rt_mega", &emit_dts(&cm.module));

    // Real C11 `-std=c11 -Wall -Wextra -Werror` compile (tests Bug 4 + Bug 7 including IBX_NULLABLE!)
    let dir = tmp_dir("u1");
    let c_src = emit_c(
        &cm.module,
        &CEmitOptions {
            emit_main: false,
            symbol_prefix: "rt_".to_owned(),
            ..Default::default()
        },
    );
    let h_src = emit_h_named(&cm.module, "rt_mega", "rt_");
    std::fs::write(dir.join("rt_mega.c"), &c_src).unwrap();
    std::fs::write(dir.join("rt_mega.h"), &h_src).unwrap();
    let c_driver = r#"
#include "rt_mega.h"
#include <stdio.h>
int main(void) {
    int32_t a[2]={1,0}, al[2]={2,0}, d[2]={3,0}, t[2]={4,0}, fb1[2]={0}, fb2[2]={0}, l[2]={5,0}, r[2]={0};
    IbxS_rt__BadFields bf = { a, 2, al, 2, d, 2, t, 2, fb1, 2, fb2, 2 };
    IbxS_rt__Pair pr = { l, 2, r, 2 };
    int32_t out0 = 0;
    const char *m0 = NULL;
    if (rt_testBadFieldsAndGen_bundle(&bf, &pr, 7, 8, &out0, &m0) != 0 || out0 != 25) return 4;
    int32_t scratch[8] = {9,9,9,9,9,9,9,9};
    int32_t res = 0;
    const char *msg = NULL;
    uint32_t rc = rt_switchAndNestedIfArena(scratch, 8, 0, 1, &res, &msg);
    if (rc != 0 || res != 15) return 1;
    rc = rt_switchAndNestedIfArena(scratch, 8, 1, 0, &res, &msg);
    if (rc != 0 || res != 20) return 2;
    /* Null ViewBundle pointer must trap cleanly via runtime NULL check! */
    rc = rt_testBadFieldsAndGen_bundle(NULL, NULL, 1, 2, &res, &msg);
    if (rc == 0) return 3;
    printf("RT_C11_OK\n");
    return 0;
}
"#;
    std::fs::write(dir.join("driver.c"), c_driver).unwrap();
    let cc = Command::new("clang")
        .args([
            "-std=c11",
            "-pedantic-errors",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-fsanitize=undefined,address",
            "-fno-sanitize-recover=all",
        ])
        .arg(dir.join("rt_mega.c"))
        .arg(dir.join("driver.c"))
        .arg("-o")
        .arg(dir.join("rt_c11"))
        .arg("-lm")
        .output()
        .expect("clang rt_mega");
    assert!(
        cc.status.success(),
        "C11 compile failed:\n{}\n--- h ---\n{h_src}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let crun = Command::new(dir.join("rt_c11")).output().expect("run rt_c11");
    assert!(
        crun.status.success() && String::from_utf8_lossy(&crun.stdout).contains("RT_C11_OK"),
        "C11 run failed: {:?} {}",
        crun.status,
        String::from_utf8_lossy(&crun.stderr)
    );

    // Real Rust `--edition=2024` compile (tests Bug 7 Rust keyword escaping `r#type`/`r#default` + snake collisions!)
    let rs_src = emit_rs(&cm.module, "rt_", None);
    let rs_path = dir.join("rt_mega.rs");
    std::fs::write(&rs_path, &rs_src).unwrap();
    let rc_rs = Command::new("rustc")
        .args(["--edition=2024", "--crate-type=lib", "--emit=metadata", "-o"])
        .arg(dir.join("rt_mega.rmeta"))
        .arg(&rs_path)
        .output()
        .expect("rustc rt_mega");
    assert!(
        rc_rs.status.success(),
        "Rust compile failed:\n{}\n--- rs ---\n{rs_src}",
        String::from_utf8_lossy(&rc_rs.stderr)
    );

    // Wasm `.wasm.mjs` & `.wasm.d.ts` + intrinsic %TypedArray%.prototype Proxy-length spoofing test (Bug 8)!
    let wasm_dts = crate::emit_wasm_dts(&cm.module);
    let wasm_js = crate::emit_wasm_mjs(&cm.module, "rt_", Default::default());
    assert_valid_dts_syntax("rt_mega.wasm", &wasm_dts);
    assert!(
        wasm_js.contains("__ibxTaView(") && wasm_js.contains("__ibxTaBufGet.call("),
        "Wasm JS wrapper must use intrinsic %TypedArray% getters:\n{wasm_js}"
    );
    // Test `__ibxTaView` directly in Node against Proxy `length` spoofing & subclass spoofing!
    let proxy_check_js = format!(
        r#"
{wasm_js}
const evilProxy = new Proxy(new Int32Array(1), {{
  get(t, k) {{ return k === "length" ? 100000 : Reflect.get(t, k, t); }}
}});
let proxyThrew = false;
try {{ __ibxTaView(evilProxy, Int32Array, "arg0"); }} catch (e) {{ proxyThrew = e instanceof TypeError; }}
if (!proxyThrew) throw new Error("Proxy TypedArray must throw TypeError in __ibxTaView!");
class EvilSub extends Int32Array {{ get length() {{ return 100000; }} }}
const sub = new EvilSub(2);
const bv = __ibxTaView(sub, Int32Array, "arg0");
if (bv.byteLength !== 8 || ((bv.byteLength / 4) >>> 0) !== 2) throw new Error("Subclass length spoof not neutralized!");
console.log("RT_WASM_PROXY_OK");
"#
    );
    let proxy_check_stripped = proxy_check_js.replace("export async function", "async function").replace("export function", "function");
    std::fs::write(dir.join("test_wasm_proxy.mjs"), proxy_check_stripped).unwrap();
    let prun = Command::new("node")
        .arg(dir.join("test_wasm_proxy.mjs"))
        .output()
        .expect("node wasm proxy");
    assert!(
        prun.status.success() && String::from_utf8_lossy(&prun.stdout).contains("RT_WASM_PROXY_OK"),
        "Wasm proxy guard test failed:\n{}\n{}",
        String::from_utf8_lossy(&prun.stdout),
        String::from_utf8_lossy(&prun.stderr)
    );
    if let Ok(_wasm) = compile_wasm_module(
        &cm.module,
        &dir.join("rt_mega.wasm"),
        &WasmEmitOptions::default(),
    ) {
        let wasm_test_js = r#"
import { instantiate } from "./rt_mega.wasm.mjs";
import { readFileSync } from "node:fs";
const inst = await instantiate(readFileSync(new URL("./rt_mega.wasm", import.meta.url)));
const scratch = new Int32Array(8).fill(99);
if (inst.switchAndNestedIfArena(scratch, 0, 1) !== 15) throw new Error("wasm switch 0,1");
if (inst.switchAndNestedIfArena(scratch, 1, 0) !== 20) throw new Error("wasm switch 1,0");
const evil = new Proxy(new Int32Array(1), {
  get(t, k) { return k === "length" ? 100000 : Reflect.get(t, k, t); }
});
let threw = false;
try { inst.switchAndNestedIfArena(evil, 0, 0); } catch (e) { threw = e instanceof TypeError; }
if (!threw) throw new Error("Wasm Proxy length spoofing was NOT rejected with TypeError!");
console.log("RT_WASM_OK");
"#;
        std::fs::write(dir.join("test_wasm.mjs"), wasm_test_js).unwrap();
        let nrun = Command::new("node")
            .arg(dir.join("test_wasm.mjs"))
            .output()
            .expect("node wasm");
        assert!(
            nrun.status.success() && String::from_utf8_lossy(&nrun.stdout).contains("RT_WASM_OK"),
            "Wasm live proxy test failed:\n{}\n{}",
            String::from_utf8_lossy(&nrun.stdout),
            String::from_utf8_lossy(&nrun.stderr)
        );
    }

    // Medium 10: `--spec-strength` works on exported `ViewBundle` functions!
    let ss = analyze_spec_strength(&cm).expect("spec_strength");
    assert!(
        ss.perturbations_tested > 0,
        "spec_strength must test ViewBundle export: {ss:?}"
    );
}

#[test]
fn redteam_unlock2_gen_sm_soundness_control_flow_forged_frames_and_wasm_parity() {
    // 1. CRITICAL-1: `while (true) { decreases(1); yield 1; }` MUST fail `terminates` (`IBX2014`)!
    let fake_term = r#"
export function* fakeTerm(): Generator<i32, i32, i32> {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates");
  while (true) {
    decreases(1);
    yield 1;
  }
}
"#;
    let err = check_and_certify("rt_fake_term.ibx.ts", fake_term, true)
        .expect_err("fake decreases(1) in yielding while(true) must fail terminates");
    assert!(
        err.iter().any(|d| d.code == "IBX2014"),
        "expected IBX2014:\n{}",
        format_diagnostics_human(&err)
    );

    // 2. CRITICAL-2: `--spec-lock` rejects weakening `terminates` -> `step-bounded` (`IBX4001`)!
    let base_term = r#"
export function* wf(): Generator<i32, i32, i32> {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates");
  for (let i: i32 = 0; i < 3; i++) {
    yield i;
  }
  return 0;
}
"#;
    let weak_step = r#"
export function* wf(): Generator<i32, i32, i32> {
  certify("no-alloc", "bounds-eliminated", "no-trap", "step-bounded");
  while (true) {
    yield 1;
  }
}
"#;
    let cm_base = check_and_certify("base.ibx.ts", base_term, true).expect("base term");
    let cm_weak = check_and_certify("weak.ibx.ts", weak_step, true).expect("weak step");
    let lock_base = crate::ModuleTheoremLock::from_checked(&cm_base);
    let lock_weak = crate::ModuleTheoremLock::from_checked(&cm_weak);
    let lock_rep = check_theorem_lock(&lock_base, &lock_weak);
    assert!(
        lock_rep.diagnostics.iter().any(|d| d.code == "IBX4001"),
        "weakening terminates -> step-bounded must fail IBX4001: {lock_rep:?}"
    );

    // 3. HIGH-5 + HIGH-9 negative fences: yield type mismatch, const reassign, non-i32 for IV,
    //    conflicting sibling local types, qualified Generator type (no OOB compiler panic!).
    for (tag, src) in [
        (
            "const_yield_assign",
            "export function* g(): Generator<i32, i32, i32> { const x: i32 = 1; x = yield 1; return x; }",
        ),
        (
            "bad_yield_decl_ty",
            "export function* g(): Generator<i32, i32, f64> { const x: i32 = yield 1; return x; }",
        ),
        (
            "non_i32_for_iv",
            "export function* g(): Generator<i32, i32, i32> { for (let i: u32 = u32(0); i < u32(4); i++) { yield i32(i); } return 0; }",
        ),
        (
            "sibling_type_conflict",
            "export function* g(f: boolean): Generator<i32, i32, i32> { if (f) { const x: f64 = 1.5; yield 1; return i32(x); } else { const x: i32 = 2; yield 2; return x; } }",
        ),
        (
            "nested_shadow_in_yielding_gen",
            "export function* g(c: boolean): Generator<i32, i32, i32> { const x: i32 = 10; if (c) { const x: i32 = 20; yield x; } return x; }",
        ),
        (
            "qual_gen_no_panic",
            "export function* bad(): ns.Generator<i32, i32, i32> { yield 1; return 0; } export function ok(): i32 { return 1; }",
        ),
    ] {
        assert!(
            check_and_certify(&format!("rt_{tag}.ibx.ts"), src, false).is_err(),
            "{tag} must be cleanly rejected without panicking"
        );
    }

    // 4. CRITICAL-3 (nested `while` `break` inside yielding `for` keeps outer `LoopIvGuard`)
    //    + CRITICAL-4 (scope isolation + branch-local `i53` + zeroed frame bytes)
    //    + HIGH-6 (post-yield `continue`, yield-free `for` with `return`, exhaustive `if/else`)
    //    + HIGH-7 (mutable scalar param + `requires`)
    //    + HIGH-8 (post-yield `.subarray()` allowed!)
    //    + HIGH-9 (`input`/`frame` param names + `.d.ts` structs + Wasm `function*` parity)!
    let good_gen_src = r#"
type Ev = Value<{ readonly kind: i32; readonly val: i32 }>;
type Rep = Value<{ readonly ok: boolean; readonly delta: i32 }>;

export function* nestedBreakAndContinue(
  input: InOut<Int32Array>,
  frame: i32,
): Generator<Ev, i32, Rep> {
  certify("no-alloc", "bounds-eliminated", "no-trap", "step-bounded", "bit-exact");
  requires(input.length >= 4);
  for (let i: i32 = 0; i < 4; i++) {
    const r0: Rep = yield { kind: 1, val: (i + frame) | 0 };
    if (!r0.ok) continue;
    while (true) {
      const r1: Rep = yield { kind: 2, val: i };
      if (r1.ok) break;
    }
    const r2: Rep = yield { kind: 3, val: i };
    input[i] = r2.delta;
  }
  return (input[0] + input[1] + input[2] + input[3]) | 0;
}

export function* scopeAndPostYieldSub(
  buf: In<Int32Array>,
  flag: boolean,
  n: i32,
): Generator<i32, i32, i32> {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires(n >= 0 && buf.length >= 4);
  // Yield-free loop with early `return`!
  for (let k: i32 = 0; k < 4; k++) {
    if (buf[k] === 999) return k;
  }
  const x: i32 = 10;
  let acc: i32 = 0;
  if (flag) {
    const innerX: i32 = 20;
    const y: i53 = i53(100);
    const r: i32 = yield innerX;
    acc = (acc + r + i32Wrap(y)) | 0;
  }
  const r2: i32 = yield (x + acc) | 0;
  // Post-yield `.subarray()` used only in this step MUST be allowed (no false IBX1170)!
  const tail = buf.subarray(0, 4);
  const s0: i32 = tail[0];
  // Mutate scalar param `n`!
  n = (n + 1) | 0;
  if (r2 > 0) {
    return (x + acc + r2 + s0 + n) | 0;
  } else {
    return (x + acc + s0 + n) | 0;
  }
}
"#;
    let cm = check_and_certify("rt_gen.ibx.ts", good_gen_src, true)
        .unwrap_or_else(|e| panic!("good_gen_src failed:\n{}", format_diagnostics_human(&e)));

    // Run Stock Node, Compiled JS, Wasm (if toolchain present + always verify `.wasm.mjs`/`.wasm.d.ts`), AND C11 UBSan!
    let dir = tmp_dir("u2");
    let dts = emit_dts(&cm.module);
    assert_valid_dts_syntax("rt_gen.d.ts", &dts);
    assert!(
        dts.contains("export interface Ev") && dts.contains("export interface Rep"),
        ".d.ts must export Ev and Rep:\n{dts}"
    );
    let wasm_dts = crate::emit_wasm_dts(&cm.module);
    let wasm_js = crate::emit_wasm_mjs(&cm.module, "rg_", Default::default());
    assert_valid_dts_syntax("rt_gen.wasm.d.ts", &wasm_dts);
    assert!(
        wasm_dts.contains("export interface Ev")
            && wasm_dts.contains("nestedBreakAndContinue(")
            && wasm_dts.contains("scopeAndPostYieldSub(")
            && wasm_js.contains("function* nestedBreakAndContinue(")
            && wasm_js.contains("function* scopeAndPostYieldSub("),
        ".wasm.d.ts/.wasm.mjs must declare Ev and generator wrappers:\n{wasm_dts}"
    );
    let has_wasm_bin = compile_wasm_module(
        &cm.module,
        &dir.join("rt_gen.wasm"),
        &WasmEmitOptions::default(),
    )
    .is_ok();

    let js_src = emit_js(
        &cm.module,
        &JsEmitOptions {
            esm_exports: true,
            emit_runner: false,
            contracts: ContractMode::Erase,
            force_checked_bounds: false,
        },
    );
    std::fs::write(dir.join("rt_gen.mjs"), &js_src).unwrap();
    std::fs::write(dir.join("prelude.mjs"), crate::prelude_js::IBEX_TS_PRELUDE_JS).unwrap();
    let stock_src = format!(
        "import {{ certify, requires, i32, i32Wrap, i53 }} from \"./prelude.mjs\";\n{good_gen_src}"
    );
    std::fs::write(dir.join("stock.mts"), &stock_src).unwrap();

    let node_driver = format!(
        r#"
import * as stock from "./stock.mts";
import * as comp from "./rt_gen.mjs";
import {{ readFileSync }} from "node:fs";

const wasm = {has_wasm_bin}
  ? await (await import("./rt_gen.wasm.mjs")).instantiate(readFileSync(new URL("./rt_gen.wasm", import.meta.url)))
  : null;

function runScope(mod, flag) {{
  const buf = new Int32Array([7, 2, 3, 4]);
  const g = mod.scopeAndPostYieldSub(buf, flag, 5);
  const yields = [];
  let r = g.next();
  while (!r.done) {{ yields.push(r.value); r = g.next(3); }}
  return {{ yields, ret: r.value }};
}}

for (const flag of [false, true]) {{
  const s = runScope(stock, flag);
  const c = runScope(comp, flag);
  if (JSON.stringify(s) !== JSON.stringify(c)) {{
    throw new Error(`scope parity mismatch flag=${{flag}}: stock=${{JSON.stringify(s)}} comp=${{JSON.stringify(c)}}`);
  }}
  if (wasm) {{
    const w = runScope(wasm, flag);
    if (JSON.stringify(s) !== JSON.stringify(w)) throw new Error("wasm scope mismatch");
  }}
  if (flag && s.ret !== 129) throw new Error("expected 129, got " + s.ret);
  if (!flag && s.ret !== 26) throw new Error("expected 26, got " + s.ret);
}}

function runNested(mod) {{
  const arr = new Int32Array(4);
  const g = mod.nestedBreakAndContinue(arr, 10);
  const out = [];
  let r = g.next();
  out.push(r.value.kind, r.value.val);
  r = g.next({{ ok: false, delta: 0 }});
  for (let i = 1; i < 4; i++) {{
    out.push(r.value.kind, r.value.val);
    r = g.next({{ ok: true, delta: 0 }});
    out.push(r.value.kind, r.value.val);
    r = g.next({{ ok: false, delta: 0 }});
    out.push(r.value.kind, r.value.val);
    r = g.next({{ ok: true, delta: 0 }});
    out.push(r.value.kind, r.value.val);
    r = g.next({{ ok: true, delta: i * 10 }});
  }}
  if (!r.done) throw new Error("expected done");
  return {{ out, ret: r.value, arr: Array.from(arr) }};
}}
const ns = runNested(stock), nc = runNested(comp);
if (JSON.stringify(ns) !== JSON.stringify(nc)) {{
  throw new Error(`nested parity mismatch:\nstock=${{JSON.stringify(ns)}}\ncomp=${{JSON.stringify(nc)}}`);
}}
if (wasm) {{
  const nw = runNested(wasm);
  if (JSON.stringify(ns) !== JSON.stringify(nw)) throw new Error("wasm nested mismatch");
}}
console.log("RT_GEN_JS_WASM_OK");
"#
    );
    std::fs::write(dir.join("driver.mjs"), node_driver).unwrap();
    let nrun = Command::new("node")
        .arg(dir.join("driver.mjs"))
        .output()
        .expect("node rt_gen");
    assert!(
        nrun.status.success() && String::from_utf8_lossy(&nrun.stdout).contains("RT_GEN_JS_WASM_OK"),
        "Node/Wasm gen parity failed:\n{}\n{}",
        String::from_utf8_lossy(&nrun.stdout),
        String::from_utf8_lossy(&nrun.stderr)
    );

    // C11 UBSan/ASan test: dirty 0xCC frame for branch-local `i53` AND forged state-3 `i = INT32_MAX`!
    let c_src = emit_c(
        &cm.module,
        &CEmitOptions {
            emit_main: false,
            symbol_prefix: "rg_".to_owned(),
            ..Default::default()
        },
    );
    let h_src = emit_h_named(&cm.module, "rt_gen", "rg_");
    std::fs::write(dir.join("rt_gen.c"), &c_src).unwrap();
    std::fs::write(dir.join("rt_gen.h"), &h_src).unwrap();
    let c_driver = r#"
#include "rt_gen.h"
#include <stdio.h>
#include <string.h>
#include <stdint.h>
int main(void) {
    /* 1. Dirty 0xCC frame with flag=false must NOT fail i53 guard or leak 0xCC bytes! */
    uint8_t f1[RT_GEN_SCOPEANDPOSTYIELDSUB_FRAME_BYTES];
    memset(f1, 0xCC, sizeof(f1));
    int32_t buf[4] = {7, 2, 3, 4};
    IbxS_rg__scopeAndPostYieldSub_Step st1;
    const char *msg = NULL;
    uint32_t rc = rg_scopeAndPostYieldSub_start(f1, sizeof(f1), buf, 4, 0, 5, &st1, &msg);
    if (rc != 0 || st1.f_status != 0 || st1.f_y_val != 10) return 1;
    rc = rg_scopeAndPostYieldSub_next(f1, sizeof(f1), 3, buf, 4, &st1, &msg);
    if (rc != 0 || st1.f_status != 1 || st1.f_r_val != 26) return 2;

    /* 2. Forged frame at state 3 (after nested while-break inside yielding for) with i = INT32_MAX
          MUST return status = -1 with ZERO trap (proves outer LoopIvGuard was NOT popped)! */
    uint8_t f2[RT_GEN_NESTEDBREAKANDCONTINUE_FRAME_BYTES];
    int32_t inp[4] = {0, 0, 0, 0};
    IbxS_rg__nestedBreakAndContinue_Step st2;
    rc = rg_nestedBreakAndContinue_start(f2, sizeof(f2), inp, 4, 10, &st2, &msg);
    if (rc != 0 || st2.f_status != 0) return 3;
    IbxS_rg__Rep ok_rep = { 1, 0 };
    rc = rg_nestedBreakAndContinue_next(f2, sizeof(f2), ok_rep, inp, 4, &st2, &msg);
    if (rc != 0 || st2.f_status != 0 || st2.f_y_kind != 2) return 4;
    rc = rg_nestedBreakAndContinue_next(f2, sizeof(f2), ok_rep, inp, 4, &st2, &msg);
    if (rc != 0 || st2.f_status != 0 || st2.f_y_kind != 3) return 5;
    /* Forge EVERY i32 slot after pc to INT32_MAX (0x7fffffff) -> must reject non-trapping status=-1! */
    for (size_t off = 12; off + 4 <= sizeof(f2); off += 4) {
        f2[off] = 0xff; f2[off + 1] = 0xff; f2[off + 2] = 0xff; f2[off + 3] = 0x7f;
    }
    rc = rg_nestedBreakAndContinue_next(f2, sizeof(f2), ok_rep, inp, 4, &st2, &msg);
    if (rc != 0 || st2.f_status != -1) {
        fprintf(stderr, "forged state-3 failed: rc=%u status=%d\n", rc, st2.f_status);
        return 6;
    }
    printf("RT_GEN_C11_OK\n");
    return 0;
}
"#;
    std::fs::write(dir.join("driver.c"), c_driver).unwrap();
    let cc = Command::new("clang")
        .args([
            "-std=c11",
            "-pedantic-errors",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-fsanitize=undefined,address",
            "-fno-sanitize-recover=all",
        ])
        .arg(dir.join("rt_gen.c"))
        .arg(dir.join("driver.c"))
        .arg("-o")
        .arg(dir.join("rt_gen_c11"))
        .arg("-lm")
        .output()
        .expect("clang rt_gen");
    assert!(
        cc.status.success(),
        "C11 gen compile failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let crun = Command::new(dir.join("rt_gen_c11")).output().expect("run rt_gen_c11");
    assert!(
        crun.status.success() && String::from_utf8_lossy(&crun.stdout).contains("RT_GEN_C11_OK"),
        "C11 gen run failed:\n{}\n{}",
        String::from_utf8_lossy(&crun.stdout),
        String::from_utf8_lossy(&crun.stderr)
    );
}

#[test]
fn redteam_unlock3_seam_v3_gc_pressure_snapshot_whatwg_utf8_and_seeded_fuzz() {
    // Live `ibex-vm` stress test covering:
    //  1. SEAM v3 GC pressure during flat POD return materialization with i64/u64 BigInts,
    //  2. `install_leaf` post-lockdown sealing, non-constructor check, idempotence, frozen globalThis refusal,
    //  3. `vm.save_snapshot()` (`IBS0`) with SEAM v3 leaf installed (`register_named_external_native`),
    //  4. Strict WHATWG UTF-8 decoding in bare `ibex-vm` (overlongs, surrogates, bad continuations, >U+10FFFF, non-Uint8Array),
    //  5. Seeded 64-trial differential fuzz across native SEAM v3 vs `.ibc` fallback!
    let src = r#"
type PodIn = Value<{
  readonly tag: i32;
  readonly bigA: i64;
  readonly bigB: u64;
}>;
type PodOut = Value<{
  readonly ok: boolean;
  readonly sum32: i32;
  readonly sum64: i64;
  readonly xor64: u64;
  readonly ratio: f64;
}>;

export function mixPod(p: PodIn): PodOut {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  return {
    ok: (p.tag & 1) !== 0,
    sum32: ((p.tag + 17) | 0),
    sum64: i64AddWrap(p.bigA, 123456789n),
    xor64: u64AddWrap(p.bigB, u64(987654321n)),
    ratio: f64(p.tag) * 0.25,
  };
}

export function echoRaw(src: StrSlice, out: Out<Uint8Array>): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  maxOut(out, src.length);
  for (let i: i32 = 0; i < src.length; i++) {
    out[i] = src[i];
  }
  return src.length;
}
"#;
    let cm = check_and_certify("rt_seam_v3.ibx.ts", src, true)
        .unwrap_or_else(|e| panic!("rt_seam_v3 failed:\n{}", format_diagnostics_human(&e)));
    let dir = tmp_dir("u3");
    let manifest = emit_bundle(&cm, "rt_seam_v3", &dir, &CEmitOptions::default())
        .expect("emit_bundle rt_seam_v3");
    let seam_script = emit_seam_js_with_meta(&cm.module, "rt_seam_v3", manifest.content_hash, false);
    let script_path = dir.join("rt_seam_v3.script.js");
    std::fs::write(&script_path, &seam_script).unwrap();

    let exe_path = std::env::current_exe().expect("current_exe");
    let deps_dir = exe_path.parent().expect("deps dir");
    let vm_rlib = crate::seam_bridge_test::find_latest_vm_rlib(deps_dir);
    let find_rlib = |crate_name: &str| -> PathBuf {
        if crate_name == "ibex_vm" {
            vm_rlib.clone()
        } else {
            crate::seam_bridge_test::find_matching_ibex_rlib(deps_dir, crate_name, &vm_rlib)
        }
    };

    let host_rs = format!(
        r##"
#[path = {:?}]
mod leaf;

use ibex_compile::{{CompileOptions, compile_source}};
use ibex_value::Value;
use ibex_vm::{{Vm, VmConfig}};

fn run_js(vm: &mut Vm, code: &str) -> Value {{
    let ibc = compile_source(code, &CompileOptions {{ is_typescript: false, filename: "rt.js".into(), ..Default::default() }}).expect("compile");
    vm.run_module(ibc).expect("run")
}}

fn main() {{
    let seam_js = std::fs::read_to_string({:?}).expect("read");

    // 1. Install leaf AFTER lockdown_intrinsics() (tests post-lockdown sealing + non-constructor + idempotence + IBS0 snapshot!)
    let mut cfg = VmConfig::default();
    cfg.callback_gc_threshold = 4;
    let mut vm = Vm::new(cfg).expect("vm");
    vm.lockdown_intrinsics();
    leaf::install_leaf(&mut vm).expect("install_leaf post-lockdown");
    leaf::install_leaf(&mut vm).expect("idempotent re-install must succeed");

    // IBS0 snapshot save + restore MUST succeed with named external native dispatcher (`register_named_external_native`)!
    let snap = vm.save_snapshot().expect("IBS0 save_snapshot with SEAM v3 leaf must succeed");
    assert!(!snap.is_empty(), "snapshot empty");
    let _vm_restored = Vm::from_snapshot_with_config_and_natives(
        &snap,
        VmConfig::default(),
        vec![(leaf::LEAF_DISPATCH_NAME, leaf::dispatch)],
    )
    .expect("IBS0 restore with SEAM v3 leaf");

    // Frozen globalThis MUST reject fresh install cleanly!
    let mut vm_frozen = Vm::new(VmConfig::default()).expect("vm_frozen");
    vm_frozen.lockdown_intrinsics_with_options(true);
    assert!(leaf::install_leaf(&mut vm_frozen).is_err(), "install on frozen globalThis must fail");

    // Fallback VM for 64-trial differential comparison!
    let mut vm_fb = Vm::new(VmConfig::default()).expect("vm_fb");
    vm_fb.lockdown_intrinsics();

    let test_js = r#"
function runSecurityAndGcChecks(isNative) {{
    if (isNative) {{
        const ns = globalThis["__ibx_leaf$rt_seam_v3"];
        if (!Object.isFrozen(ns) || !Object.isFrozen(ns.fns) || !Object.isFrozen(ns.fns.mixPod)) {{
            throw new Error("leaf namespace/fns not frozen after post-lockdown install!");
        }}
        let ctorThrew = false;
        try {{ new ns.fns.mixPod(Symbol("d"), {{ tag: 1, bigA: 1n, bigB: 1n }}); }} catch (e) {{ ctorThrew = e instanceof TypeError; }}
        if (!ctorThrew) throw new Error("leaf method must NOT be constructible!");
        // Direct native check: no silent decline!
        const d = Symbol("chk");
        const direct = ns.fns.mixPod(d, {{ tag: 3, bigA: -5n, bigB: 10n }});
        if (direct === d || direct.sum32 !== 20) throw new Error("mixPod silently declined!");
    }}

    // Strict WHATWG UTF-8 checks in bare ibex-vm (no TextDecoder):
    // 1. Valid 1/2/3/4-byte UTF-8 ("Aé€😀")
    const valid = echoRaw_utf8(new Uint8Array([0x41, 0xC3, 0xA9, 0xE2, 0x82, 0xAC, 0xF0, 0x9F, 0x98, 0x80]));
    if (valid !== "A\u00e9\u20ac\ud83d\ude00") throw new Error("valid utf8 mismatch: " + valid.length);
    // 2. Overlong '/' [0xC0, 0xAF] -> "\uFFFD\uFFFD" (NEVER "/")
    if (echoRaw_utf8(new Uint8Array([0xC0, 0xAF])) !== "\ufffd\ufffd") throw new Error("overlong 2B accepted!");
    if (echoRaw_utf8(new Uint8Array([0xE0, 0x80, 0xAF])) !== "\ufffd\ufffd\ufffd") throw new Error("overlong 3B accepted!");
    // 3. Surrogate [0xED, 0xA0, 0x80] -> 3x U+FFFD
    if (echoRaw_utf8(new Uint8Array([0xED, 0xA0, 0x80])) !== "\ufffd\ufffd\ufffd") throw new Error("surrogate accepted!");
    // 4. Bad continuation [0xC2, 0x41] -> "\uFFFDA" (must not swallow 'A'!)
    if (echoRaw_utf8(new Uint8Array([0xC2, 0x41])) !== "\ufffdA") throw new Error("bad continuation swallowed ASCII!");
    // 5. > U+10FFFF [0xF4, 0x90, 0x80, 0x80] -> 4x U+FFFD
    if (echoRaw_utf8(new Uint8Array([0xF4, 0x90, 0x80, 0x80])) !== "\ufffd\ufffd\ufffd\ufffd") throw new Error(">U+10FFFF accepted!");
    // 6. Truncated 3B [0xE2, 0x82] -> single maximal-subpart U+FFFD
    if (echoRaw_utf8(new Uint8Array([0xE2, 0x82])) !== "\ufffd") throw new Error("truncated 3B mismatch!");
    // 7. Non-Uint8Array string arg to echoRaw_utf8 must throw TypeError!
    let badArgThrew = false;
    try {{ echoRaw_utf8("hello"); }} catch (e) {{ badArgThrew = e instanceof TypeError; }}
    if (!badArgThrew) throw new Error("echoRaw_utf8 accepted JS string instead of throwing TypeError!");

    // 64-trial seeded differential fuzz + 400-iteration GC pressure on POD/BigInt returns!
    let seed = 0x12345678;
    let hash = 0;
    for (let i = 0; i < 400; i++) {{
        seed = (Math.imul(seed, 1664525) + 1013904223) | 0;
        const a = BigInt(seed) * 1000003n;
        const b = BigInt(seed >>> 0) * 1000033n;
        const out = mixPod({{ tag: seed, bigA: a, bigB: b }});
        hash = (Math.imul(hash, 31) + out.sum32 + Number(out.sum64 & 0xffffn) + Number(out.xor64 & 0xffffn) + (out.ok ? 1 : 0)) | 0;
    }}
    return hash;
}}
"#;
    let combined = format!("{{seam_js}}\n{{test_js}}");
    run_js(&mut vm, &combined);
    run_js(&mut vm_fb, &combined);

    // Force explicit minor + major GC right before & between runs (re-fetching from globalThis across GC!).
    vm.collect_minor();
    let fn_nat = vm.get_global("runSecurityAndGcChecks");
    let r_nat = vm.call_value(fn_nat, Value::UNDEFINED, &[Value::from_bool(true)]).expect("nat run");
    vm.collect_major();
    let fn_nat2 = vm.get_global("runSecurityAndGcChecks");
    let r_nat2 = vm.call_value(fn_nat2, Value::UNDEFINED, &[Value::from_bool(true)]).expect("nat run 2");
    let fn_fb = vm_fb.get_global("runSecurityAndGcChecks");
    let r_fb = vm_fb.call_value(fn_fb, Value::UNDEFINED, &[Value::from_bool(false)]).expect("fb run");
    assert_eq!(r_nat.as_f64(), r_fb.as_f64(), "native != fallback seeded fuzz hash!");
    assert_eq!(r_nat2.as_f64(), r_fb.as_f64(), "post-GC native != fallback hash!");

    // 2. OOM fail-closed check (CRITICAL-11): exhaust VM heap budget -> dispatch must fail closed (Err),
    //    never silently read atom 0 ("length")!
    let mut cfg_oom = VmConfig::default();
    cfg_oom.max_heap_bytes = 1024 * 1024;
    let mut vm_oom = Vm::new(cfg_oom).expect("vm_oom");
    leaf::install_leaf(&mut vm_oom).expect("install oom");
    vm_oom.lockdown_intrinsics();
    run_js(&mut vm_oom, &seam_js);
    vm_oom.state.status = ibex_vm::abi::DISPATCH_OOM;
    let oom_res = leaf::dispatch(&mut vm_oom, Value::UNDEFINED, &[Value::UNDEFINED], 0);
    assert!(oom_res.is_err() && vm_oom.memory_exhausted(), "DISPATCH_OOM must fail closed!");

    println!("RT_SEAM_V3_ALL_OK");
}}
"##,
        manifest.seam_rs_path, script_path
    );
    let host_rs_path = dir.join("host_rt.rs");
    std::fs::write(&host_rs_path, &host_rs).unwrap();
    let host_bin = dir.join("host_rt_bin");
    let rc = Command::new("rustc")
        .args(["--edition=2024", "-O"])
        .arg(&host_rs_path)
        .arg("-L")
        .arg(format!("dependency={}", deps_dir.display()))
        .arg("-L")
        .arg(format!("native={}", dir.display()))
        .args(["-l", "static=rt_seam_v3"])
        .arg("--extern")
        .arg(format!("ibex_vm={}", find_rlib("ibex_vm").display()))
        .arg("--extern")
        .arg(format!("ibex_heap={}", find_rlib("ibex_heap").display()))
        .arg("--extern")
        .arg(format!("ibex_value={}", find_rlib("ibex_value").display()))
        .arg("--extern")
        .arg(format!("ibex_seam={}", find_rlib("ibex_seam").display()))
        .arg("--extern")
        .arg(format!("ibex_compile={}", find_rlib("ibex_compile").display()))
        .arg("-o")
        .arg(&host_bin)
        .output()
        .expect("rustc host_rt");
    assert!(
        rc.status.success(),
        "SEAM v3 redteam host compile failed:\n{}",
        String::from_utf8_lossy(&rc.stderr)
    );
    let run = Command::new(&host_bin).output().expect("run host_rt");
    assert!(
        run.status.success() && String::from_utf8_lossy(&run.stdout).contains("RT_SEAM_V3_ALL_OK"),
        "SEAM v3 redteam host run failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );

    // Also validate `ibex_ts_prelude()` `.d.ts` parses with 0 errors in Oxc TS mode!
    assert_valid_dts_syntax("@ibex/prelude", ibex_ts_prelude());
}

#[test]
fn redteam_multi_leaf_pack_and_mobile_frame_bytes() {
    // End-to-end test for Step 3:
    //  1. Multi-module `emit_leaf_pack` over a directory containing a `ViewBundle`+`BumpArena`+POD
    //     module and a hyphen-named `function*` generator module,
    //  2. Swift `<fn>FrameBytes` + Kotlin `<FN>_FRAME_BYTES` constants emitted in bundle,
    //  3. `index.d.ts` + per-leaf `.d.ts` parse cleanly via Oxc `SourceType::d_ts()`,
    //  4. Duplicate sanitized stem detection rejects collisions cleanly,
    //  5. Live `rustc` host linking ONLY `-l static=ibx_leaves` + `leaves_seam.rs` executes BOTH
    //     leaves via `install_all_leaves(&mut vm)` AND survives `IBS0` snapshot save + restore
    //     via `all_external_natives()`!
    //  6. `ibex_ts_guide()` regression check (`BumpArena<T>` typo fixed, `--emit-leaves` present).
    let guide = format_ibex_guide(None, false).expect("format_ibex_guide");
    assert!(!guide.contains("BumpArena<T>"), "stale BumpArena<T> typo in guide!");
    assert!(guide.contains("--emit-leaves"), "--emit-leaves missing from guide!");

    let dir = tmp_dir("leaf_pack");
    let src_dir = dir.join("leaves_src");
    let out_dir = dir.join("leaves_out");
    std::fs::create_dir_all(&src_dir).unwrap();

    let alpha_src = r#"
type ScoreBundle = ViewBundle<{
  readonly vals: In<Int32Array>;
  readonly out: Out<Int32Array>;
}>;
type Summary = Value<{
  readonly total: i32;
  readonly count: i32;
}>;

export function scoreWindow(b: ScoreBundle, scratch: Out<Int32Array>): Summary {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires(b.vals.length === b.out.length && scratch.length >= b.vals.length);
  const arena = openI32Arena(scratch);
  const tmp = arenaAlloc(arena, b.vals.length);
  let sum: i32 = 0;
  for (let i: i32 = 0; i < b.vals.length; i++) {
    const v: i32 = ((b.vals[i] * 2) | 0);
    tmp[i] = v;
    b.out[i] = tmp[i];
    sum = ((sum + v) | 0);
  }
  return { total: sum, count: b.vals.length };
}
"#;
    let beta_src = r#"
type TickY = Value<{ readonly step: i32; readonly acc: i32 }>;
type TickR = Value<{ readonly finalAcc: i32 }>;

export function* stepper(n: i32): Generator<TickY, TickR, i32> {
  certify("no-alloc", "bounds-eliminated", "no-trap", "step-bounded", "bit-exact");
  requires(n >= 0 && n <= 32);
  let acc: i32 = 10;
  for (let i: i32 = 0; i < n; i++) {
    const delta: i32 = yield { step: i, acc };
    acc = ((acc + delta) | 0);
  }
  return { finalAcc: acc };
}
"#;
    std::fs::write(src_dir.join("alpha_bundle.ibx.ts"), alpha_src).unwrap();
    std::fs::write(src_dir.join("beta-gen.ibx.ts"), beta_src).unwrap();

    let pack = emit_leaf_pack(&[src_dir.as_path()], &out_dir, &CEmitOptions::default(), true)
        .expect("emit_leaf_pack failed");
    assert_eq!(pack.entries.len(), 2);
    assert!(pack.combined_static_lib.exists(), "libibx_leaves.a missing");
    assert!(pack.leaves_seam_rs.exists(), "leaves_seam.rs missing");
    assert!(pack.index_dts.exists(), "index.d.ts missing");
    assert!(pack.manifest_json.exists(), "leaves.manifest.json missing");

    let index_dts = std::fs::read_to_string(&pack.index_dts).unwrap();
    assert_valid_dts_syntax("index.d.ts", &index_dts);
    assert!(index_dts.contains("export * as alpha_bundle from \"./alpha_bundle\";"));
    assert!(index_dts.contains("export * as beta_gen from \"./beta_gen\";"));

    let manifest_json = std::fs::read_to_string(&pack.manifest_json).unwrap();
    assert!(manifest_json.contains("\"combined_static_lib\": \"libibx_leaves.a\""));
    assert!(manifest_json.contains("\"stem\": \"alpha_bundle\""));
    assert!(manifest_json.contains("\"stem\": \"beta_gen\""));

    // Verify per-leaf `.d.ts` + Swift/Kotlin generator `FRAME_BYTES` constants!
    let beta_entry = pack.entries.iter().find(|e| e.stem == "beta_gen").expect("beta_gen entry");
    let beta_dts = std::fs::read_to_string(&beta_entry.manifest.dts_path).unwrap();
    assert_valid_dts_syntax("beta_gen.d.ts", &beta_dts);
    let beta_swift = std::fs::read_to_string(&beta_entry.manifest.swift_path).unwrap();
    assert!(
        beta_swift.contains("public static let stepperFrameBytes: Int = "),
        "missing Swift stepperFrameBytes constant:\n{beta_swift}"
    );
    let beta_kt = std::fs::read_to_string(&beta_entry.manifest.kt_path).unwrap();
    assert!(
        beta_kt.contains("const val STEPPER_FRAME_BYTES: Int = "),
        "missing Kotlin STEPPER_FRAME_BYTES constant:\n{beta_kt}"
    );

    // Verify duplicate sanitized stem detection fails cleanly (`beta-gen` vs `beta_gen`).
    let dup_dir = dir.join("dup_src");
    std::fs::create_dir_all(&dup_dir).unwrap();
    std::fs::write(dup_dir.join("beta-gen.ibx.ts"), beta_src).unwrap();
    std::fs::write(dup_dir.join("beta_gen.ibx.ts"), beta_src).unwrap();
    let dup_err = emit_leaf_pack(&[dup_dir.as_path()], &dir.join("dup_out"), &CEmitOptions::default(), true)
        .expect_err("duplicate sanitized stem must be rejected");
    assert!(dup_err.contains("duplicate sanitized leaf stem"), "unexpected dup err: {dup_err}");

    // Emit script-mode SEAM bridges for both leaves so the live host can run both inside `ibex-vm`.
    let alpha_entry = pack.entries.iter().find(|e| e.stem == "alpha_bundle").expect("alpha entry");
    let alpha_cm = check_and_certify("alpha_bundle.ibx.ts", alpha_src, true).unwrap();
    let beta_cm = check_and_certify("beta-gen.ibx.ts", beta_src, true).unwrap();
    let alpha_js = emit_seam_js_with_meta(&alpha_cm.module, "alpha_bundle", alpha_entry.content_hash, false);
    let beta_js = emit_seam_js_with_meta(&beta_cm.module, "beta_gen", beta_entry.content_hash, false);
    let alpha_js_path = dir.join("alpha.script.js");
    let beta_js_path = dir.join("beta.script.js");
    std::fs::write(&alpha_js_path, &alpha_js).unwrap();
    std::fs::write(&beta_js_path, &beta_js).unwrap();

    // Compile and run a live `ibex-vm` host linking ONLY `-l static=ibx_leaves` via `leaves_seam.rs`!
    let exe_path = std::env::current_exe().expect("current_exe");
    let deps_dir = exe_path.parent().expect("deps dir");
    let vm_rlib = crate::seam_bridge_test::find_latest_vm_rlib(deps_dir);
    let find_rlib = |crate_name: &str| -> PathBuf {
        if crate_name == "ibex_vm" {
            vm_rlib.clone()
        } else {
            crate::seam_bridge_test::find_matching_ibex_rlib(deps_dir, crate_name, &vm_rlib)
        }
    };

    let host_rs = format!(
        r##"
#[path = {:?}]
mod leaves;

use ibex_compile::{{CompileOptions, compile_source}};
use ibex_value::Value;
use ibex_vm::{{Vm, VmConfig}};

fn run_js(vm: &mut Vm, code: &str) -> Value {{
    let ibc = compile_source(code, &CompileOptions {{ is_typescript: false, filename: "pack.js".into(), ..Default::default() }}).expect("compile");
    vm.run_module(ibc).expect("run")
}}

fn main() {{
    let alpha_js = std::fs::read_to_string({:?}).expect("read alpha");
    let beta_js = std::fs::read_to_string({:?}).expect("read beta");
    let check_js = r#"
function verifyPack() {{
    const nsA = globalThis["__ibx_leaf$alpha_bundle"];
    const nsB = globalThis["__ibx_leaf$beta_gen"];
    if (!nsA || !nsB) throw new Error("missing leaf namespaces!");
    if (!Object.isFrozen(nsA) || !Object.isFrozen(nsB)) throw new Error("leaf ns not frozen!");

    // Exercise alpha_bundle (ViewBundle + BumpArena + flat POD return) via native SEAM v3!
    const vals = new Int32Array([3, 5, 7, 11]);
    const out = new Int32Array(4);
    const scratch = new Int32Array(4);
    const d = Symbol("chk");
    const direct = nsA.fns.scoreWindow(d, vals, out, scratch);
    if (direct === d || direct.total !== 52) throw new Error("alpha_bundle silently declined to fallback!");
    const sum = scoreWindow({{ vals, out }}, scratch);
    if (sum.total !== 52 || sum.count !== 4 || out[3] !== 22) {{
        throw new Error("alpha_bundle wrong result: " + sum.total + "," + sum.count + "," + out[3]);
    }}

    // Exercise beta_gen (function* state machine) via native SEAM v3!
    const g = stepper(3);
    let r = g.next(0);
    if (r.done || r.value.step !== 0 || r.value.acc !== 10) throw new Error("step 0 bad");
    r = g.next(5);
    if (r.done || r.value.step !== 1 || r.value.acc !== 15) throw new Error("step 1 bad");
    r = g.next(7);
    if (r.done || r.value.step !== 2 || r.value.acc !== 22) throw new Error("step 2 bad");
    r = g.next(8);
    if (!r.done || r.value.finalAcc !== 30) throw new Error("final bad: " + r.value.finalAcc);
    return sum.total + r.value.finalAcc;
}}
"#;

    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    vm.lockdown_intrinsics();
    leaves::install_all_leaves(&mut vm).expect("install_all_leaves");
    let mut combined = String::new();
    combined.push_str("const {{ scoreWindow }} = (() => {{\n");
    combined.push_str(&alpha_js);
    combined.push_str("\nreturn {{ scoreWindow }};\n}})();\nconst {{ stepper }} = (() => {{\n");
    combined.push_str(&beta_js);
    combined.push_str("\nreturn {{ stepper }};\n}})();\n");
    combined.push_str(check_js);
    run_js(&mut vm, &combined);
    let f = vm.get_global("verifyPack");
    let v1 = vm.call_value(f, Value::UNDEFINED, &[]).expect("verifyPack pre-snapshot");
    assert_eq!(v1.as_f64(), Some(82.0));

    // Save IBS0 snapshot and restore using `leaves::all_external_natives()`!
    let snap = vm.save_snapshot().expect("save_snapshot pack");
    let mut vm2 = Vm::from_snapshot_with_config_and_natives(
        &snap,
        VmConfig::default(),
        leaves::all_external_natives(),
    )
    .expect("restore_snapshot pack");
    let f2 = vm2.get_global("verifyPack");
    let v2 = vm2.call_value(f2, Value::UNDEFINED, &[]).expect("verifyPack post-snapshot");
    assert_eq!(v2.as_f64(), Some(82.0));
    println!("LEAF_PACK_HOST_OK");
}}
"##,
        pack.leaves_seam_rs, alpha_js_path, beta_js_path
    );
    let host_rs_path = dir.join("host_pack.rs");
    std::fs::write(&host_rs_path, &host_rs).unwrap();
    let host_bin = dir.join("host_pack_bin");
    let rc = Command::new("rustc")
        .args(["--edition=2024", "-O"])
        .arg(&host_rs_path)
        .arg("-L")
        .arg(format!("dependency={}", deps_dir.display()))
        .arg("-L")
        .arg(format!("native={}", out_dir.display()))
        .args(["-l", "static=ibx_leaves"])
        .arg("--extern")
        .arg(format!("ibex_vm={}", find_rlib("ibex_vm").display()))
        .arg("--extern")
        .arg(format!("ibex_heap={}", find_rlib("ibex_heap").display()))
        .arg("--extern")
        .arg(format!("ibex_value={}", find_rlib("ibex_value").display()))
        .arg("--extern")
        .arg(format!("ibex_seam={}", find_rlib("ibex_seam").display()))
        .arg("--extern")
        .arg(format!("ibex_compile={}", find_rlib("ibex_compile").display()))
        .arg("-o")
        .arg(&host_bin)
        .output()
        .expect("rustc host_pack");
    assert!(
        rc.status.success(),
        "leaf pack host compile failed:\n{}",
        String::from_utf8_lossy(&rc.stderr)
    );
    let run = Command::new(&host_bin).output().expect("run host_pack");
    assert!(
        run.status.success() && String::from_utf8_lossy(&run.stdout).contains("LEAF_PACK_HOST_OK"),
        "leaf pack host run failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
}
