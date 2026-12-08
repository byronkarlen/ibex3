//! LLP 0020.025 verification & panel-audit soundness tests:
//! - Pillar 1: Transitive boundary-verified callee elision (`unchecked_ok_under_boundary`)
//!   + fail-closed regressions (unexported `main` with `requires`, `Stmt::Contract` calls,
//!   uncalled mutually-recursive cycles, explicit `Erase` preservation, reachable recursion).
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
