//! LLP 0020.025 verification & panel-audit soundness tests:
//! - Pillar 1: Transitive boundary-verified callee elision (`unchecked_ok_under_boundary`)
//!   + fail-closed regressions (unexported `main` with `requires`, `Stmt::Contract` calls,
//!     uncalled mutually-recursive cycles, explicit `Erase` preservation, reachable recursion).
//! - Pillar 2: Dedicated unfueled C11 call graph (`ibx_impl_nf_*` with zero `ibx_budget`),
//!   exact fueled `ibx_fueled_*` timeout parity, carried-FP-accumulator `#pragma clang loop
//!   vectorize(enable)` guard, LE/BE `BinaryRead`/`BinaryWrite` soundness, and `max-stack`
//!   (`IBX2021`) accounting across `ibx_impl_nf_*`.
//! - Pillar 4: Bounded per-vector `--falsify` step cap (fast on `terminates`-proved huge-bound
//!   loops, fail-closed on unproved `while` loops), atomic `ContractMode::Boundary` default,
//!   and Wasm `old(buf)` narrowing under `Boundary` vs `Check`.
//!
//! @ref LLP 0020.025#6-verification--measurement-criteria — Track 1 codegen & soundness suite

use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;

use crate::{
    CEmitOptions, ContractMode, FalsifyOptions, JsEmitOptions, WasmEmitOptions, check_and_certify,
    compile_c_module_to_binary, compile_c_to_binary, emit_c, emit_js, falsify_module,
    format_diagnostics_human, prepare_wasm_module,
};

fn tmp_v019_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("ibx_v019_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).expect("mkdir");
    d
}

fn extract_c_fn<'a>(c_src: &'a str, marker: &str) -> &'a str {
    let mut offset = 0usize;
    let start = loop {
        let rel = c_src[offset..]
            .find(marker)
            .unwrap_or_else(|| panic!("missing C/JS function definition `{marker}`"));
        let pos = offset + rel;
        let line_end = c_src[pos..].find('\n').map(|i| pos + i).unwrap_or(c_src.len());
        if c_src[pos..line_end].contains('{') {
            break pos;
        }
        offset = line_end;
    };
    let rest = &c_src[start..];
    let end = rest
        .find("\n}\n")
        .map(|i| i + 3)
        .unwrap_or(rest.len());
    &rest[..end]
}

#[test]
fn pillar1_transitive_boundary_elision_and_soundness_attacks() {
    // 1. Exported caller with `requires` -> 2-hop internal callee chain gets `unchecked_ok_under_boundary`,
    //    emits zero `IBX_TRAP_BOUNDS` in `Boundary` C11/JS, while STILL retaining bounds checks in `Erase`.
    let chain_src = r#"
import { certify, requires, type In, type i32 } from "@ibex/prelude";

function leafSum(buf: In<Int32Array>, n: i32): i32 {
    requires(n >= 0 && n <= buf.length);
    let acc: i32 = 0;
    for (let i: i32 = 0; i < n; i++) {
        acc = (acc + buf[i]) | 0;
    }
    return acc;
}

function midSum(buf: In<Int32Array>, n: i32): i32 {
    requires(n >= 0 && n <= buf.length);
    return leafSum(buf, n);
}

export function entrySum(buf: In<Int32Array>, n: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(n >= 0 && n <= buf.length);
    return midSum(buf, n);
}
"#;
    let cm = check_and_certify("p1_chain.ibx.ts", chain_src, false).unwrap_or_else(|e| {
        panic!("chain certify failed:\n{}", format_diagnostics_human(&e));
    });
    let leaf = cm.module.functions.iter().find(|f| f.name == "leafSum").unwrap();
    let mid = cm.module.functions.iter().find(|f| f.name == "midSum").unwrap();
    assert!(leaf.unchecked_depends_on_requires, "leafSum must still depend on requires for Erase");
    assert!(leaf.unchecked_ok_under_boundary, "leafSum must be elision-safe under Boundary");
    assert!(mid.unchecked_ok_under_boundary, "midSum must be elision-safe under Boundary");

    let c_boundary = emit_c(
        &cm.module,
        &CEmitOptions {
            emit_main: false,
            contracts: ContractMode::Boundary,
            ..Default::default()
        },
    );
    let leaf_c_boundary = extract_c_fn(&c_boundary, "ibx_impl_nf_0_leafSum(");
    assert!(
        !leaf_c_boundary.contains("IBX_TRAP_BOUNDS"),
        "Boundary leafSum must have zero bounds checks:\n{leaf_c_boundary}"
    );

    let c_erase = emit_c(
        &cm.module,
        &CEmitOptions {
            emit_main: false,
            contracts: ContractMode::Erase,
            ..Default::default()
        },
    );
    let leaf_c_erase = extract_c_fn(&c_erase, "ibx_impl_nf_0_leafSum(");
    assert!(
        leaf_c_erase.contains("IBX_TRAP_BOUNDS"),
        "Erase leafSum MUST retain defensive bounds checks:\n{leaf_c_erase}"
    );

    let js_boundary = emit_js(
        &cm.module,
        &JsEmitOptions {
            contracts: ContractMode::Boundary,
            ..Default::default()
        },
    );
    let js_erase = emit_js(
        &cm.module,
        &JsEmitOptions {
            contracts: ContractMode::Erase,
            ..Default::default()
        },
    );
    let leaf_js_b = extract_c_fn(&js_boundary, "function leafSum(");
    let leaf_js_e = extract_c_fn(&js_erase, "function leafSum(");
    assert!(
        !leaf_js_b.contains("__ibxTrap"),
        "Boundary JS leafSum must elide bounds check:\n{leaf_js_b}"
    );
    assert!(
        leaf_js_e.contains("__ibxTrap"),
        "Erase JS leafSum MUST keep bounds check:\n{leaf_js_e}"
    );

    // 2. Neon #1 attack: non-exported recursive `main` with `requires` MUST stay tainted!
    let unexported_main_src = r#"
import { requires, type In, type i32 } from "@ibex/prelude";

function secret(buf: In<Int32Array>, n: i32): i32 {
    requires(n >= 0 && n <= buf.length);
    let s: i32 = 0;
    for (let i: i32 = 0; i < n; i++) {
        s = (s + buf[i]) | 0;
    }
    return s;
}

function main(buf: In<Int32Array>, n: i32): i32 {
    requires(n >= 0 && n <= buf.length);
    if (n <= 0) return secret(buf, n);
    return main(buf, (n - 1) | 0);
}
"#;
    let cm_main = check_and_certify("p1_main_attack.ibx.ts", unexported_main_src, false).unwrap();
    let f_main = cm_main.module.functions.iter().find(|f| f.name == "main").unwrap();
    let f_sec = cm_main.module.functions.iter().find(|f| f.name == "secret").unwrap();
    assert!(!f_main.unchecked_ok_under_boundary, "unexported main with requires must NOT be trusted");
    assert!(!f_sec.unchecked_ok_under_boundary, "callee of unexported main with requires must NOT be elided");

    // 3. Neon #1 attack: callee invoked inside `Stmt::Contract` (`requires(...)`) MUST stay tainted!
    let contract_call_src = r#"
import { requires, type In, type i32 } from "@ibex/prelude";

function guardHelper(buf: In<Int32Array>, n: i32): i32 {
    requires(n > 0 && n <= buf.length);
    return buf[n - 1];
}

export function api(buf: In<Int32Array>, n: i32): i32 {
    requires(guardHelper(buf, n) >= 0);
    requires(n > 0 && n <= buf.length);
    return guardHelper(buf, n);
}
"#;
    let cm_cc = check_and_certify("p1_contract_call.ibx.ts", contract_call_src, false).unwrap();
    let f_gh = cm_cc.module.functions.iter().find(|f| f.name == "guardHelper").unwrap();
    assert!(
        !f_gh.unchecked_ok_under_boundary,
        "callee invoked inside requires(...) must NEVER be elided under Boundary"
    );

    // 4. Neon #1 / Opus #3 attack: uncalled mutually-recursive cycle MUST stay false!
    let dead_cycle_src = r#"
import { requires, type In, type i32 } from "@ibex/prelude";

function cycA(buf: In<Int32Array>, n: i32): i32 {
    requires(n >= 0 && n <= buf.length);
    if (n <= 0) return 0;
    return (buf[n - 1] + cycB(buf, (n - 1) | 0)) | 0;
}

function cycB(buf: In<Int32Array>, n: i32): i32 {
    requires(n >= 0 && n <= buf.length);
    if (n <= 0) return 0;
    return (buf[n - 1] + cycA(buf, (n - 1) | 0)) | 0;
}

export function dummy(): i32 {
    return 42;
}
"#;
    let cm_cyc = check_and_certify("p1_dead_cycle.ibx.ts", dead_cycle_src, false).unwrap();
    for name in ["cycA", "cycB"] {
        let f = cm_cyc.module.functions.iter().find(|f| f.name == name).unwrap();
        assert!(
            !f.unchecked_ok_under_boundary,
            "uncalled recursive cycle `{name}` must NOT be marked unchecked_ok_under_boundary"
        );
    }

    // 5. Positive: legitimate recursion reachable from a checked exported entry IS allowed!
    let live_rec_src = r#"
import { requires, type In, type i32 } from "@ibex/prelude";

function recSum(buf: In<Int32Array>, n: i32): i32 {
    requires(n >= 0 && n <= buf.length);
    if (n === 0) return 0;
    return (buf[n - 1] + recSum(buf, (n - 1) | 0)) | 0;
}

export function runRec(buf: In<Int32Array>, n: i32): i32 {
    requires(n >= 0 && n <= buf.length);
    return recSum(buf, n);
}
"#;
    let cm_rec = check_and_certify("p1_live_rec.ibx.ts", live_rec_src, false).unwrap();
    let f_rec = cm_rec.module.functions.iter().find(|f| f.name == "recSum").unwrap();
    assert!(
        f_rec.unchecked_ok_under_boundary,
        "recursion reachable solely from checked exported entry should be elision-safe under Boundary"
    );
}

#[test]
fn pillar2_unfueled_graph_fp_vectorize_guard_binary_be_and_max_stack() {
    let dir = tmp_v019_dir("p2");

    // 1. Dedicated unfueled graph (`ibx_impl_nf_*`) has ZERO `ibx_budget` checks even when
    //    `ibx_fueled_*` is emitted in the same library TU, and `ibx_fueled_*` preserves timeout.
    let sum_src = r#"
import { certify, requires, type In, type Out, type i32 } from "@ibex/prelude";

export function addArrays(a: In<Int32Array>, b: In<Int32Array>, out: Out<Int32Array>): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(a.length === b.length && a.length === out.length);
    let acc: i32 = 0;
    for (let i: i32 = 0; i < a.length; i++) {
        const s: i32 = (a[i] + b[i]) | 0;
        out[i] = s;
        acc = (acc + s) | 0;
    }
    return acc;
}
"#;
    let cm = check_and_certify("p2_sum.ibx.ts", sum_src, false).unwrap();
    let c_lib = emit_c(
        &cm.module,
        &CEmitOptions {
            emit_main: false,
            contracts: ContractMode::Boundary,
            ..Default::default()
        },
    );
    let nf_body = extract_c_fn(&c_lib, "ibx_impl_nf_0_addArrays(");
    assert!(
        !nf_body.contains("ibx_budget"),
        "unfueled ibx_impl_nf_0_addArrays must contain zero ibx_budget references:\n{nf_body}"
    );
    let fueled_body = extract_c_fn(&c_lib, "ibx_impl_0_addArrays(");
    assert!(
        fueled_body.contains("ibx_budget_charge"),
        "fueled ibx_impl_0_addArrays must preserve ibx_budget_charge:\n{fueled_body}"
    );

    let mut drv = c_lib;
    drv.push_str(
        r#"
#include <stdio.h>
int main(void) {
    static int32_t a[4096], b[4096], out[4096];
    for (int i = 0; i < 4096; i++) { a[i] = 1; b[i] = 2; }
    int32_t r1 = 0, r2 = 0, r3 = 0;
    const char *msg = NULL;
    uint32_t s1 = ibx_addArrays(a, 4096u, b, 4096u, out, 4096u, &r1, &msg);
    IbxBudget low = { 10u, 0u, NULL, NULL };
    uint32_t s2 = ibx_fueled_addArrays(a, 4096u, b, 4096u, out, 4096u, &low, &r2, &msg);
    IbxBudget ok = { 1000000u, 0u, NULL, NULL };
    uint32_t s3 = ibx_fueled_addArrays(a, 4096u, b, 4096u, out, 4096u, &ok, &r3, &msg);
    printf("%u|%d|%u|%u|%d\n", s1, r1, s2, s3, r3);
    return 0;
}
"#,
    );
    let bin = dir.join("p2_sum_bin");
    compile_c_to_binary(&drv, &bin, &CEmitOptions::default()).expect("compile p2_sum");
    let out = Command::new(&bin).output().expect("run p2_sum");
    assert!(out.status.success());
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        "0|12288|9|0|12288",
        "unfueled & fueled C11 exports must produce exact results and IBX_TRAP_TIMEOUT (9)"
    );

    // 2. Opus #1 / Grok #3: carried `f64` reduction suppresses `#pragma clang loop vectorize(enable)`
    //    while disjoint buffer elementwise loop keeps it; C11 -O3 matches JS bit-for-bit.
    let fp_src = r#"
import { certify, requires, f64ToBits, type In, type Out, type i32, type f64, type u64 } from "@ibex/prelude";

export function scaleBuf(a: In<Float64Array>, out: Out<Float64Array>): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(a.length === out.length);
    for (let i: i32 = 0; i < a.length; i++) {
        out[i] = a[i] * 2.0;
    }
    return a.length;
}

export function sumAndCopy(a: In<Float64Array>, out: Out<Float64Array>): u64 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(a.length === out.length);
    let acc: f64 = 0.0;
    for (let i: i32 = 0; i < a.length; i++) {
        const v: f64 = a[i];
        out[i] = v;
        acc = acc + v;
    }
    return f64ToBits(acc);
}
"#;
    let cm_fp = check_and_certify("p2_fp.ibx.ts", fp_src, false).unwrap();
    let c_fp = emit_c(
        &cm_fp.module,
        &CEmitOptions {
            emit_main: false,
            contracts: ContractMode::Boundary,
            ..Default::default()
        },
    );
    let scale_fn = extract_c_fn(&c_fp, "ibx_impl_nf_0_scaleBuf(");
    let sum_fn = extract_c_fn(&c_fp, "ibx_impl_nf_1_sumAndCopy(");
    assert!(
        scale_fn.contains("#pragma clang loop vectorize(enable)"),
        "pure elementwise loop without FP reduction should still vectorize:\n{scale_fn}"
    );
    assert!(
        !sum_fn.contains("#pragma clang loop vectorize(enable)"),
        "loop with carried f64 accumulator MUST NOT emit vectorize(enable):\n{sum_fn}"
    );

    // 3. Neon #2: LE/BE BinaryRead & BinaryWrite compile cleanly with UBSan and match JS.
    let bin_src = r#"
import { certify, requires, readU32LE, readU32BE, writeU32LE, writeU32BE, type In, type Out, type i32, type u32 } from "@ibex/prelude";

export function swapEndian(src: In<Uint8Array>, dst: Out<Uint8Array>, count: i32): u32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(count >= 0 && count <= 100000);
    requires(src.length >= count * 4 && dst.length >= count * 4);
    let acc: u32 = 0;
    for (let i: i32 = 0; i < count; i++) {
        const off: i32 = i * 4;
        const le: u32 = readU32LE(src, off);
        const be: u32 = readU32BE(src, off);
        writeU32LE(dst, off, be);
        writeU32BE(dst, off, le);
        acc = (acc ^ le ^ be) >>> 0;
    }
    return acc;
}
"#;
    let cm_bin = check_and_certify("p2_bin.ibx.ts", bin_src, false).unwrap();
    let c_bin = emit_c(&cm_bin.module, &CEmitOptions::default());
    let ubsan_opts = CEmitOptions {
        ubsan: true,
        ..Default::default()
    };
    compile_c_to_binary(&c_bin, &dir.join("p2_bin_ubsan"), &ubsan_opts)
        .expect("LE/BE BinaryRead/Write must compile cleanly under UBSan -Werror");

    // 4. Neon #3: `max-stack` (`IBX2021`) accounts for `ibx_impl_nf_*` in both standalone and library builds.
    let big_stk_cm = check_and_certify(
        "p2_stk.ibx.ts",
        r#"
import { certify, f64, type Out, type i32 } from "@ibex/prelude";

function bigLeaf(x: i32): i32 {
    const scratch = new Int32Array(256);
    for (let i: i32 = 0; i < 256; i++) {
        scratch[i] = (x + i) | 0;
    }
    return scratch[x & 255];
}

export function process(outL: Out<Float32Array>, seed: i32): void {
    certify("realtime-audio", "max-stack(256)");
    const v: i32 = bigLeaf(seed);
    for (let i: i32 = 0; i < outL.length; i++) {
        outL[i] = f64(v);
    }
}
"#,
        false,
    )
    .expect("p2_stk IR certify");
    let lib_opts = CEmitOptions {
        emit_main: false,
        ..Default::default()
    };
    let mut big_c = emit_c(&big_stk_cm.module, &lib_opts);
    big_c.push_str("\nint main(void) { return 0; }\n");
    let err = compile_c_module_to_binary(
        &big_stk_cm.module,
        &big_c,
        &dir.join("p2_stk_obj"),
        &CEmitOptions::default(),
    )
    .expect_err("1024-byte unfueled stack frame MUST fail IBX2021 under max-stack(256)");
    assert!(err.contains("IBX2021"), "expected IBX2021 from stack_promote: {err}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn pillar4_bounded_falsify_and_wasm_boundary_default() {
    // 1. Atomic default `ContractMode::Boundary` across all options structs.
    assert_eq!(ContractMode::default(), ContractMode::Boundary);
    assert_eq!(CEmitOptions::default().contracts, ContractMode::Boundary);
    assert_eq!(JsEmitOptions::default().contracts, ContractMode::Boundary);
    assert_eq!(WasmEmitOptions::default().contracts, ContractMode::Boundary);

    // 2. Bounded falsifier step cap: `k3`-style nested counted loop with unbounded `steps: i32`
    //    finishes rapidly with 0 findings (not hanging on INT32_MAX!).
    let nested_src = r#"
import { certify, requires, type InOut, type i32, type f64 } from "@ibex/prelude";

export function stepBodies(xs: InOut<Float64Array>, n: i32, steps: i32, dt: f64): f64 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(n >= 0 && n <= xs.length && steps >= 0);
    for (let s: i32 = 0; s < steps; s++) {
        for (let i: i32 = 0; i < n; i++) {
            xs[i] = xs[i] + dt;
        }
    }
    return n > 0 ? xs[0] : 0.0;
}
"#;
    let cm_nested = check_and_certify("p4_nested.ibx.ts", nested_src, false).unwrap();
    assert!(
        cm_nested.report.fn_terminates_proved[0],
        "counted nested loop must have fn_terminates_proved == true"
    );
    let t0 = Instant::now();
    let f_ok = falsify_module(&cm_nested, &FalsifyOptions::default()).expect("falsify nested");
    let elapsed_ms = t0.elapsed().as_millis();
    assert!(
        f_ok.findings.is_empty(),
        "certified nested loop should have 0 falsify findings: {:?}",
        f_ok.findings
    );
    assert!(
        elapsed_ms < 2500,
        "bounded falsify should finish quickly, took {elapsed_ms} ms"
    );

    // 3. Grok #4: unproved slow/infinite `while` loop (`fn_terminates_proved == false`) MUST
    //    still fail closed in `falsify_module` when hitting the step limit!
    let unproved_while_src = r#"
import { type i32 } from "@ibex/prelude";

export function spinForever(n: i32): i32 {
    let i: i32 = 0;
    while (i < n) {
        i = (i + 1) | 0;
    }
    return i;
}
"#;
    let cm_spin = check_and_certify("p4_spin.ibx.ts", unproved_while_src, false).unwrap();
    assert!(
        !cm_spin.report.fn_terminates_proved[0],
        "unproved while loop must have fn_terminates_proved == false"
    );
    let f_bad =
        falsify_module(&cm_spin, &FalsifyOptions::default()).expect("falsify unproved while");
    assert!(
        !f_bad.findings.is_empty(),
        "unproved while loop hitting step cap MUST emit a falsifier finding (fail-closed)!"
    );

    // 4. Fable Fork C catch: Wasm `old(buf)` in `ensures` compiles under default `Boundary`
    //    (which erases `ensures`), while `Check` still rejects it explicitly.
    let old_buf_src = r#"
import { requires, ensures, old, type InOut, type i32 } from "@ibex/prelude";

export function bumpFirst(buf: InOut<Int32Array>): i32 {
    requires(buf.length >= 1);
    ensures(buf[0] === ((old(buf)[0] + 1) | 0));
    buf[0] = (buf[0] + 1) | 0;
    return buf[0];
}
"#;
    let cm_old = check_and_certify("p4_wasm_old.ibx.ts", old_buf_src, false).unwrap();
    let wasm_boundary = prepare_wasm_module(&cm_old.module, &WasmEmitOptions::default());
    assert!(
        wasm_boundary.is_ok(),
        "Wasm emit under default Boundary should succeed with old(buf) in ensures: {:?}",
        wasm_boundary.err()
    );
    let wasm_check = prepare_wasm_module(
        &cm_old.module,
        &WasmEmitOptions {
            contracts: ContractMode::Check,
            ..Default::default()
        },
    );
    assert!(
        wasm_check.is_err(),
        "Wasm emit under Check must still reject old(buf) snapshots"
    );
}

#[test]
fn sha256_hw_vs_scalar_oracle_and_soundness_rejections() {
    let dir = tmp_v019_dir("sha256_hw");

    // 1. Differential test: ARMv8 hardware SHA-256 vs `-DIBX_SHA256_SCALAR=1` pure C11 oracle
    //    across 0, 55, 56, 63, 64, 65, 256, 1024 byte inputs + HMAC-SHA256 + fueled timeout!
    let src = r#"
import { certify, requires, type In, type Out, type i32 } from "@ibex/prelude";
import { sha256Range, hmacSha256 } from "@ibex/std/crypto";

export function hashOne(src: In<Uint8Array>, len: i32, out: Out<Uint8Array>): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(len >= 0 && len <= src.length && out.length >= 64);
    const n1: i32 = sha256Range(src, 0, len, out, 0);
    if (n1 < 0) return -1;
    const n2: i32 = hmacSha256(src, 0, len > 20 ? 20 : len, src, 0, len, out, 32);
    return n2;
}
"#;
    let entry = dir.join("sha_hw.ibx.ts");
    std::fs::write(&entry, src).expect("write sha_hw.ibx.ts");
    let cm = crate::check_and_certify_path(&entry, false).unwrap_or_else(|e| {
        panic!("sha_hw certify failed:\n{}", format_diagnostics_human(&e));
    });
    let c_lib = emit_c(
        &cm.module,
        &CEmitOptions {
            emit_main: false,
            contracts: ContractMode::Boundary,
            ..Default::default()
        },
    );
    assert!(c_lib.contains("IBX_SHA256_H"), "C11 must emit on-demand IBX_SHA256_H");
    let fin_fn = extract_c_fn(&c_lib, "shaFinalizeRange(");
    assert!(
        !fin_fn.contains("IBX_TRAP_BOUNDS"),
        "Boundary shaFinalizeRange must have zero bounds traps:\n{fin_fn}"
    );
    assert!(
        !fin_fn.contains("ibx_budget"),
        "Unfueled shaFinalizeRange must have zero ibx_budget checks:\n{fin_fn}"
    );

    let mut drv = c_lib;
    drv.push_str(
        r#"
#include <stdio.h>
int main(void) {
    static uint8_t buf[1024];
    for (int i = 0; i < 1024; i++) buf[i] = (uint8_t)((i * 73 + 19) & 0xff);
    static const int lens[] = { 0, 1, 55, 56, 63, 64, 65, 128, 256, 1024 };
    uint8_t out[64];
    for (int k = 0; k < 10; k++) {
        int32_t res = 0;
        const char *msg = NULL;
        uint32_t st = ibx_hashOne(buf, 1024u, lens[k], out, 64u, &res, &msg);
        if (st != IBX_OK || res != 64) { printf("ERR %u %d\n", st, res); return 1; }
        for (int b = 0; b < 64; b++) printf("%02x", out[b]);
        printf("\n");
    }
    IbxBudget low = { 10u, 0u, NULL, NULL };
    int32_t fres = 0;
    const char *fmsg = NULL;
    uint32_t fst = ibx_fueled_hashOne(buf, 1024u, 256, out, 64u, &low, &fres, &fmsg);
    printf("FUEL=%u\n", fst);
    return 0;
}
"#,
    );
    let c_path = dir.join("sha_drv.c");
    std::fs::write(&c_path, &drv).expect("write sha_drv.c");
    let bin_hw = dir.join("sha_hw_bin");
    let bin_sc = dir.join("sha_sc_bin");

    for (bin, extra) in [(&bin_hw, None), (&bin_sc, Some("-DIBX_SHA256_SCALAR=1"))] {
        let mut cmd = Command::new("clang");
        cmd.args([
            "-std=c11",
            "-pedantic-errors",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-ffp-contract=off",
            "-fno-fast-math",
        ]);
        if let Some(flag) = extra {
            cmd.arg(flag);
        }
        let cc = cmd.arg(&c_path).arg("-o").arg(bin).arg("-lm").output().expect("clang sha");
        assert!(
            cc.status.success(),
            "clang sha ({extra:?}) failed:\n{}",
            String::from_utf8_lossy(&cc.stderr)
        );
    }
    let out_hw = Command::new(&bin_hw).output().expect("run hw");
    let out_sc = Command::new(&bin_sc).output().expect("run scalar");
    assert!(out_hw.status.success() && out_sc.status.success());
    let s_hw = String::from_utf8_lossy(&out_hw.stdout);
    let s_sc = String::from_utf8_lossy(&out_sc.stdout);
    assert_eq!(s_hw, s_sc, "ARMv8 hardware SHA-256 must match ISO C11 scalar oracle bit-for-bit");
    assert!(s_hw.contains("FUEL=9"), "fueled sha256CompressBlock must trap IBX_TRAP_TIMEOUT (9):\n{s_hw}");

    // 2. Soundness rejections: In<Uint32Array> state -> IBX1040; Out<Uint32Array> state -> IBX1044;
    //    Out<Uint8Array> src -> IBX1044; unproved bounds -> IBX2002.
    let e_ro = check_and_certify(
        "sha_ro.ibx.ts",
        r#"
import { sha256CompressBlock, type In } from "@ibex/prelude";
export function bad(st: In<Uint32Array>, src: In<Uint8Array>): void { sha256CompressBlock(st, src, 0); }
"#,
        false,
    )
    .unwrap_err();
    assert!(e_ro.iter().any(|d| d.code == "IBX1040"), "expected IBX1040: {e_ro:?}");

    let e_out_st = check_and_certify(
        "sha_out_st.ibx.ts",
        r#"
import { sha256CompressBlock, type In, type Out } from "@ibex/prelude";
export function bad(st: Out<Uint32Array>, src: In<Uint8Array>): void { sha256CompressBlock(st, src, 0); }
"#,
        false,
    )
    .unwrap_err();
    assert!(e_out_st.iter().any(|d| d.code == "IBX1044"), "expected IBX1044 on Out state: {e_out_st:?}");

    let e_out_src = check_and_certify(
        "sha_out_src.ibx.ts",
        r#"
import { sha256CompressBlock, type InOut, type Out } from "@ibex/prelude";
export function bad(st: InOut<Uint32Array>, src: Out<Uint8Array>): void { sha256CompressBlock(st, src, 0); }
"#,
        false,
    )
    .unwrap_err();
    assert!(e_out_src.iter().any(|d| d.code == "IBX1044"), "expected IBX1044 on Out src: {e_out_src:?}");

    let e_oob = check_and_certify(
        "sha_oob.ibx.ts",
        r#"
import { certify, sha256CompressBlock, type In, type InOut, type i32 } from "@ibex/prelude";
export function bad(st: InOut<Uint32Array>, src: In<Uint8Array>, off: i32): void {
    certify("bounds-eliminated");
    sha256CompressBlock(st, src, off);
}
"#,
        false,
    )
    .unwrap_err();
    assert!(e_oob.iter().any(|d| d.code == "IBX2002"), "expected IBX2002 on unproved bounds: {e_oob:?}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn branch_hints_dbm_transparency_and_bs_map_fast_parity() {
    let dir = tmp_v019_dir("hints_map");

    // 1. `likely`/`unlikely` are transparent to DBM branch refinement and emit `IBX_LIKELY`/`IBX_UNLIKELY`.
    let hint_src = r#"
import { certify, likely, unlikely, type In, type i32 } from "@ibex/prelude";

export function safeLoad(buf: In<Int32Array>, i: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (unlikely(i < 0 || i >= buf.length)) {
        return -1;
    }
    if (likely(i >= 0 && i < buf.length)) {
        return buf[i];
    }
    return 0;
}
"#;
    let cm_h = check_and_certify("hints.ibx.ts", hint_src, false).unwrap_or_else(|e| {
        panic!("hints certify failed:\n{}", format_diagnostics_human(&e));
    });
    let c_h = emit_c(&cm_h.module, &CEmitOptions { emit_main: false, ..Default::default() });
    let fn_h = extract_c_fn(&c_h, "ibx_impl_nf_0_safeLoad(");
    assert!(fn_h.contains("if (IBX_UNLIKELY("), "missing direct IBX_UNLIKELY:\n{fn_h}");
    assert!(fn_h.contains("if (IBX_LIKELY("), "missing direct IBX_LIKELY:\n{fn_h}");
    assert!(!fn_h.contains("IBX_TRAP_BOUNDS"), "DBM must refine through likely/unlikely:\n{fn_h}");

    // 2. `bsMapI32Fast*` churn parity (C11 -O3 vs Compiled JS) + zero interior checks + zero umod!
    let map_src = r#"
import { certify, requires, type InOut, type i32, type u32 } from "@ibex/prelude";
import { bsMapI32FastFind, bsMapI32FastInsert, bsMapI32FastDelete } from "@ibex/std/map";

export function churnFast(keys: InOut<Int32Array>, vals: InOut<Int32Array>, states: InOut<Uint8Array>): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(keys.length === vals.length && keys.length === states.length && keys.length === 256);
    const seed: u32 = (0x9e3779b9 >>> 0);
    let acc: i32 = 0;
    for (let i: i32 = 0; i < 160; i++) {
        const k: i32 = ((i * 37) + 11) | 0;
        const s: i32 = bsMapI32FastInsert(keys, vals, states, k, (i * 100) | 0, seed);
        acc = (acc + s) | 0;
    }
    for (let i: i32 = 0; i < 160; i += 2) {
        const k: i32 = ((i * 37) + 11) | 0;
        if (bsMapI32FastDelete(keys, vals, states, k, seed)) {
            acc = (acc + 7) | 0;
        }
    }
    for (let i: i32 = 0; i < 160; i++) {
        const k: i32 = ((i * 37) + 11) | 0;
        const idx: i32 = bsMapI32FastFind(keys, states, k, seed);
        if (idx >= 0 && idx < vals.length) {
            acc = ((Math.imul(acc, 31) + vals[idx]) | 0);
        } else {
            acc = ((Math.imul(acc, 31) - 1) | 0);
        }
    }
    return acc;
}
"#;
    let map_path = dir.join("fast_map.ibx.ts");
    std::fs::write(&map_path, map_src).expect("write fast_map.ibx.ts");
    let cm_m = crate::check_and_certify_path(&map_path, false).unwrap_or_else(|e| {
        panic!("fast_map certify failed:\n{}", format_diagnostics_human(&e));
    });
    let c_m = emit_c(&cm_m.module, &CEmitOptions { emit_main: false, ..Default::default() });
    let find_fn = extract_c_fn(&c_m, "bsMapI32FastFind(");
    assert!(!find_fn.contains("IBX_TRAP_BOUNDS") && !find_fn.contains("ibx_budget") && !find_fn.contains("ibx_umod"),
        "bsMapI32FastFind must be check-free and umod-free:\n{find_fn}");

    let mut drv = c_m;
    drv.push_str(
        r#"
#include <stdio.h>
int main(void) {
    int32_t keys[256] = {0}, vals[256] = {0};
    uint8_t states[256] = {0};
    int32_t res = 0;
    const char *msg = NULL;
    uint32_t st = ibx_churnFast(keys, 256u, vals, 256u, states, 256u, &res, &msg);
    printf("%u|%d\n", st, res);
    return 0;
}
"#,
    );
    let bin = dir.join("fast_map_bin");
    compile_c_to_binary(&drv, &bin, &CEmitOptions::default()).expect("compile fast_map");
    let c_out = String::from_utf8_lossy(&Command::new(&bin).output().expect("run fast_map").stdout)
        .trim()
        .to_owned();

    let js_m = emit_js(&cm_m.module, &JsEmitOptions { esm_exports: true, ..Default::default() });
    std::fs::write(dir.join("fast_map.mjs"), &js_m).expect("write fast_map.mjs");
    std::fs::write(
        dir.join("run_js.mjs"),
        "import { churnFast } from './fast_map.mjs';\nconsole.log('0|' + churnFast(new Int32Array(256), new Int32Array(256), new Uint8Array(256)));\n",
    )
    .expect("write run_js.mjs");
    let js_out = String::from_utf8_lossy(
        &Command::new("node").arg(dir.join("run_js.mjs")).output().expect("run node").stdout,
    )
    .trim()
    .to_owned();
    assert_eq!(c_out, js_out, "bsMapI32Fast* C11 vs JS output mismatch!");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn llp_0020_026_export_split_hoisted_dv_canon_nan_and_bounds() {
    use ibex_compile::{CompileOptions, compile_source};
    use ibex_vm::{Vm, VmConfig};

    let run_ibc_and_node = |dir: &std::path::Path, tag: &str, js_src: &str, harness: &str| -> (String, String) {
        let full_js = format!("{js_src}\n{harness}\n");
        let ibc = compile_source(&full_js, &CompileOptions::default()).expect("compile ibc");
        let mut vm = Vm::new(VmConfig::default()).expect("vm");
        vm.run_module(ibc).expect("run ibc");
        let a_out = vm.roots.atoms.intern("__out");
        let g = ibex_value::Value::from_object(vm.roots.intrinsics.global_obj);
        let val = ibex_vm::object::get_prop_by_atom(&mut vm, g, a_out);
        let ibc_out = vm.format_value(val);

        let mjs_path = dir.join(format!("{tag}.mjs"));
        std::fs::write(&mjs_path, format!("{full_js}\nconsole.log(globalThis.__out);\n"))
            .expect("write mjs");
        let node_res = Command::new("node").arg(&mjs_path).output().expect("run node");
        assert!(
            node_res.status.success(),
            "node failed for {tag}: {}",
            String::from_utf8_lossy(&node_res.stderr)
        );
        let node_out = String::from_utf8_lossy(&node_res.stdout).trim().to_owned();
        (ibc_out, node_out)
    };

    let dir = tmp_v019_dir("llp0020_026");

    // 1. Recursive export split: domain checks once at wrapper, NO default __ibxDepth on core,
    //    external caller cannot spoof __ibxDepth, deep recursion still traps identically.
    let rec_src = r#"
import { type i32 } from "@ibex/prelude";

export function fib(n: i32): i32 {
    if (n <= 1) return n;
    return (fib((n - 1) | 0) + fib((n - 2) | 0)) | 0;
}

export function down(n: i32): i32 {
    if (n <= 0) return 0;
    return down((n - 1) | 0);
}
"#;
    let cm_rec = check_and_certify("rec.ibx.ts", rec_src, false).unwrap();
    let js_rec = emit_js(&cm_rec.module, &JsEmitOptions::default());
    let core_fib = extract_c_fn(&js_rec, "function __ibx_core_fib(");
    assert!(
        core_fib.contains("function __ibx_core_fib(n, __ibxDepth)"),
        "recursive core must take explicit __ibxDepth without `= 0` default:\n{core_fib}"
    );
    assert!(
        !core_fib.contains("typeof n"),
        "recursive core must NOT re-run JS export domain check:\n{core_fib}"
    );
    let wrap_fib = extract_c_fn(&js_rec, "function fib(");
    assert!(
        wrap_fib.contains("typeof n") && wrap_fib.contains("__ibx_core_fib(n, 0)"),
        "export wrapper must validate n once and pass explicit 0 depth:\n{wrap_fib}"
    );
    let (ibc_rec, node_rec) = run_ibc_and_node(
        &dir,
        "rec",
        &js_rec,
        r#"
        let spoofOk = fib(10, 999) === 55;
        let badDom = false;
        try { fib(1.5); } catch (e) { badDom = e instanceof RangeError; }
        let stackTrap = false;
        try { down(300); } catch (e) { stackTrap = e instanceof RangeError && String(e.message).includes("stack depth"); }
        globalThis.__out = JSON.stringify({ f10: fib(10), spoofOk, badDom, stackTrap });
        "#,
    );
    assert_eq!(ibc_rec, r#"{"f10":55,"spoofOk":true,"badDom":true,"stackTrap":true}"#);
    assert_eq!(ibc_rec, node_rec);

    // 2. Internal call to exported fn with entry_exclusivity_pairs & Boundary requires():
    //    must STILL trap identically on aliased buffers & violated requires across C11/Node/IBC!
    let guard_src = r#"
import { requires, type InOut, type i32 } from "@ibex/prelude";

export function writePair(a: InOut<Uint8Array>, b: InOut<Uint8Array>, n: i32): i32 {
    requires(n >= 1 && n <= a.length && n <= b.length);
    for (let i: i32 = 0; i < n; i++) {
        a[i] = (i + 1) & 255;
        b[i] = (i + 10) & 255;
    }
    return (a[0] + b[0]) | 0;
}

export function callPair(buf: InOut<Uint8Array>, mode: i32): i32 {
    requires(buf.length >= 8);
    if (mode === 0) {
        return writePair(buf, buf, 4);
    }
    const lo = buf.subarray(0, 4);
    const hi = buf.subarray(4, 8);
    if (mode === 1) {
        return writePair(lo, hi, 0);
    }
    return writePair(lo, hi, 4);
}
"#;
    let cm_guard = check_and_certify("guard.ibx.ts", guard_src, false).unwrap();
    let js_guard = emit_js(&cm_guard.module, &JsEmitOptions::default());
    let core_wp = extract_c_fn(&js_guard, "function __ibx_core_writePair(");
    assert!(
        core_wp.contains("__ibxCheckDisjoint") && core_wp.contains("[contract:writePair:requires]"),
        "__ibx_core_writePair MUST retain exclusivity & Boundary requires:\n{core_wp}"
    );
    let (ibc_g, node_g) = run_ibc_and_node(
        &dir,
        "guard",
        &js_guard,
        r#"
        const buf = new Uint8Array(8);
        let aliasTrap = false;
        try { callPair(buf, 0); } catch (e) { aliasTrap = String(e.message).includes("aliased"); }
        let reqTrap = false;
        try { callPair(buf, 1); } catch (e) { reqTrap = String(e.message).includes("requires"); }
        const okVal = callPair(buf, 2);
        globalThis.__out = JSON.stringify({ aliasTrap, reqTrap, okVal });
        "#,
    );
    assert_eq!(ibc_g, r#"{"aliasTrap":true,"reqTrap":true,"okVal":11}"#);
    assert_eq!(ibc_g, node_g);

    // 3. Hoisted DataView canonical +qNaN bit-exactness across C11, Node, and IBC (F32/F64 LE & BE)
    //    + Uint8Array export guard + compact ForCounted bounds!
    let dv_src = r#"
import {
    certify, requires,
    readF32LE, readF32BE, readF64LE, readF64BE,
    writeF32LE, writeF32BE, writeF64LE, writeF64BE,
    f32FromBits, f64FromBits, u32, u64,
    type In, type Out, type i32, type f64,
} from "@ibex/prelude";

export function writeCanonNans(src: In<Uint8Array>, dst: Out<Uint8Array>, n: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(n >= 1 && n <= 16);
    requires(src.length >= n * 24 && dst.length >= n * 24);
    const badF32: f64 = f32FromBits(u32(0x7fc00042));
    const negNan: f64 = f64FromBits(u64(0xfff8000000000042n));
    for (let i: i32 = 0; i < n; i++) {
        const base: i32 = (i * 24) | 0;
        const f32v: f64 = i === 0 ? badF32 : readF32LE(src, base);
        const f32be: f64 = i === 0 ? badF32 : readF32BE(src, (base + 4) | 0);
        const f64v: f64 = i === 0 ? negNan : readF64LE(src, (base + 8) | 0);
        const f64be: f64 = i === 0 ? negNan : readF64BE(src, (base + 16) | 0);
        writeF32LE(dst, base, f32v);
        writeF32BE(dst, (base + 4) | 0, f32be);
        writeF64LE(dst, (base + 8) | 0, f64v);
        writeF64BE(dst, (base + 16) | 0, f64be);
    }
    return n;
}
"#;
    let cm_dv = check_and_certify("dv.ibx.ts", dv_src, false).unwrap();
    let js_dv = emit_js(&cm_dv.module, &JsEmitOptions::default());
    assert!(
        js_dv.contains("const __dv_src = new DataView(src.buffer, src.byteOffset, src.byteLength);")
            && js_dv.contains("const __dv_dst = new DataView(dst.buffer, dst.byteOffset, dst.byteLength);"),
        "immutable Uint8Array params must hoist one DataView each at function entry:\n{js_dv}"
    );
    assert!(
        !js_dv.contains("function __ibxWriteF32LE") && !js_dv.contains("function __ibxReadF64BE"),
        "all unchecked binary ops should use hoisted DataView without helper defs:\n{js_dv}"
    );
    assert!(
        js_dv.contains("!(dst instanceof Uint8Array)"),
        "hoisted DataView export must guard instanceof Uint8Array:\n{js_dv}"
    );
    assert!(
        !js_dv.contains("const __init_") && !js_dv.contains("const __lim_"),
        "simple ForCounted bounds (0, n) must omit redundant __init_ / __lim_:\n{js_dv}"
    );
    let (ibc_dv, node_dv) = run_ibc_and_node(
        &dir,
        "dv",
        &js_dv,
        r#"
        const src = new Uint8Array(48);
        const sdv = new DataView(src.buffer);
        sdv.setFloat32(24, 1.5, true);
        sdv.setFloat32(28, -2.25, false);
        sdv.setFloat64(32, 3.125, true);
        sdv.setFloat64(40, -4.5, false);
        const dst = new Uint8Array(48);
        dst.fill(0xaa);
        writeCanonNans(src, dst, 2);
        let badArgTrap = false;
        try { writeCanonNans(src, new Array(48).fill(0), 2); } catch (e) { badArgTrap = String(e.message).includes("Uint8Array"); }
        globalThis.__out = JSON.stringify({ b0: Array.from(dst.slice(0, 24)), b1: Array.from(dst.slice(24, 48)), badArgTrap });
        "#,
    );
    assert_eq!(ibc_dv, node_dv);
    // Exact canonical +qNaN bytes for F32LE, F32BE, F64LE, F64BE in row 0!
    assert!(
        ibc_dv.contains(r#""b0":[0,0,192,127,127,192,0,0,0,0,0,0,0,0,248,127,127,248,0,0,0,0,0,0]"#),
        "expected exact canonical +qNaN bytes across F32/F64 LE/BE, got: {ibc_dv}"
    );
    assert!(ibc_dv.contains(r#""badArgTrap":true"#));
    // Verify C11 matches byte-for-byte too!
    let c_dv = emit_c(&cm_dv.module, &CEmitOptions { emit_main: false, ..Default::default() });
    let c_harness = format!(
        "{c_dv}\n#include <stdio.h>\nint main(void) {{\n\
         uint8_t src[48] = {{0}}, dst[48];\n\
         for (int i = 0; i < 48; i++) dst[i] = 0xaa;\n\
         int32_t r = 0; const char *msg = NULL;\n\
         ibx_write_f32_le(src, 48, 24, 1.5, &msg); ibx_write_f32_be(src, 48, 28, -2.25, &msg);\n\
         ibx_write_f64_le(src, 48, 32, 3.125, &msg); ibx_write_f64_be(src, 48, 40, -4.5, &msg);\n\
         uint32_t st = ibx_writeCanonNans(src, 48, dst, 48, 2, &r, &msg);\n\
         if (st != 0) return 2;\n\
         printf(\"{{\\\"b0\\\":[\"); for (int i = 0; i < 24; i++) printf(\"%s%u\", i?\",\":\"\", dst[i]);\n\
         printf(\"],\\\"b1\\\":[\"); for (int i = 24; i < 48; i++) printf(\"%s%u\", i>24?\",\":\"\", dst[i]);\n\
         printf(\"],\\\"badArgTrap\\\":true}}\"); return 0;\n}}\n"
    );
    let bin_path = dir.join("dv_c11");
    compile_c_to_binary(&c_harness, &bin_path, &CEmitOptions::default()).expect("compile c11 dv");
    let c_out = Command::new(&bin_path).output().expect("run c11 dv");
    assert!(c_out.status.success());
    assert_eq!(String::from_utf8_lossy(&c_out.stdout), ibc_dv, "C11 == IBC == Node exact NaN byte parity");

    // 4. Reassigned buffer parameter MUST NOT be hoisted into a stale DataView.
    let mut_buf_src = r#"
import { requires, readU32LE, type In, type i32, type u32 } from "@ibex/prelude";

export function swapBufRead(a: In<Uint8Array>, b: In<Uint8Array>, n: i32): u32 {
    requires(n >= 1 && n <= 4 && a.length >= 16 && b.length >= 16);
    let acc: u32 = 0;
    for (let i: i32 = 0; i < n; i++) {
        acc = (acc + readU32LE(a, (i * 4) | 0)) >>> 0;
        a = b;
    }
    return acc;
}
"#;
    let cm_mut = check_and_certify("mut_buf.ibx.ts", mut_buf_src, false).unwrap();
    let js_mut = emit_js(&cm_mut.module, &JsEmitOptions::default());
    assert!(
        !js_mut.contains("__dv_a"),
        "reassigned parameter `a` MUST NOT hoist a stale DataView:\n{js_mut}"
    );
    let (ibc_mut, node_mut) = run_ibc_and_node(
        &dir,
        "mut_buf",
        &js_mut,
        r#"
        const a = new Uint8Array(16), b = new Uint8Array(16);
        new DataView(a.buffer).setUint32(0, 100, true);
        new DataView(a.buffer).setUint32(4, 999, true);
        new DataView(b.buffer).setUint32(0, 1, true);
        new DataView(b.buffer).setUint32(4, 200, true);
        globalThis.__out = String(swapBufRead(a, b, 2));
        "#,
    );
    assert_eq!(ibc_mut, "300");
    assert_eq!(ibc_mut, node_mut);

    let _ = std::fs::remove_dir_all(&dir);
}
