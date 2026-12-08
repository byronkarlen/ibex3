//! Comprehensive W1 verification & soundness suite for `LLP 0020.017`:
//! entry-checked `forall` element-range facts on immutable `In` integer buffers.

use std::process::Command;

use crate::fuzz_diff::run_six_arms_assert_identical;
use crate::{
    CEmitOptions, ContractMode, JsEmitOptions, check_and_certify, compile_c_to_binary, emit_c,
    emit_js,
};

fn expect_err_code(tag: &str, src: &str, code: &str) {
    let err = check_and_certify(tag, src, false)
        .err()
        .unwrap_or_else(|| {
            panic!("{tag}: expected compile error `{code}`, but compilation succeeded")
        });
    assert!(
        err.iter().any(|d| d.code == code),
        "{tag}: expected error `{code}`, got:\n{}",
        crate::format_diagnostics_human(&err)
    );
}

fn compile_and_run_c_with_mode(tag: &str, src: &str, contracts: ContractMode) -> (i32, String, String) {
    let checked = check_and_certify(tag, src, false).unwrap_or_else(|e| {
        panic!("{tag} failed:\n{}", crate::format_diagnostics_human(&e))
    });
    let opts = CEmitOptions {
        emit_main: true,
        contracts,
        ..Default::default()
    };
    let c_src = emit_c(&checked.module, &opts);
    let tmp = std::env::temp_dir().join(format!(
        "ibx_forall_{}_{}_{}",
        tag.replace('.', "_"),
        std::process::id(),
        contracts as u8
    ));
    compile_c_to_binary(&c_src, &tmp, &opts).expect("compile C11");
    let out = Command::new(&tmp).output().expect("run C11");
    let _ = std::fs::remove_file(&tmp);
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn v012_forall_gather_scatter_csr_six_arm_parity() {
    let src = r#"
import {
    type i32, type f64, type In, type Out,
    f64, certify, requires, forall,
} from "@ibex/prelude";

export function gatherDirect(idx: In<Int32Array>, arr: In<Float64Array>): f64 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "pure", "terminates", "bit-exact");
    requires(forall(0, idx.length, (k) => 0 <= idx[k] && idx[k] < arr.length));
    let acc: f64 = 0.0;
    for (let i: i32 = 0; i < idx.length; i++) {
        acc = acc + arr[idx[i]];
    }
    return acc;
}

export function gatherLocal(
    idx: In<Int32Array>,
    arr: In<Float64Array>,
    out: Out<Float64Array>,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(out.length >= idx.length);
    requires(forall(0, idx.length, (k) => 0 <= idx[k] && idx[k] < arr.length));
    for (let i: i32 = 0; i < idx.length; i++) {
        const j: i32 = idx[i];
        out[i] = arr[j];
    }
    return idx.length;
}

export function scatterVals(
    idx: In<Int32Array>,
    vals: In<Float64Array>,
    out: Out<Float64Array>,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(vals.length >= idx.length);
    requires(forall(0, idx.length, (k) => 0 <= idx[k] && idx[k] < out.length));
    for (let i: i32 = 0; i < idx.length; i++) {
        out[idx[i]] = vals[i];
    }
    return idx.length;
}

export function csrSpMV(
    rowPtr: In<Int32Array>,
    colIdx: In<Int32Array>,
    values: In<Float64Array>,
    x: In<Float64Array>,
    y: Out<Float64Array>,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(rowPtr.length >= 1);
    requires(y.length >= rowPtr.length - 1);
    requires(values.length >= colIdx.length);
    requires(forall(0, rowPtr.length, (k) => 0 <= rowPtr[k] && rowPtr[k] <= colIdx.length));
    requires(forall(0, colIdx.length, (k) => 0 <= colIdx[k] && colIdx[k] < x.length));
    const nRows: i32 = (rowPtr.length - 1) | 0;
    for (let r: i32 = 0; r < nRows; r++) {
        const rowStart: i32 = rowPtr[r];
        const rowEnd: i32 = rowPtr[(r + 1) | 0];
        let sum: f64 = 0.0;
        for (let p: i32 = rowStart; p < rowEnd; p++) {
            sum = sum + values[p] * x[colIdx[p]];
        }
        y[r] = sum;
    }
    return nRows;
}

function benchMain(): i32 {
    const arr = new Float64Array(4);
    arr[0] = 10.0; arr[1] = 20.0; arr[2] = 30.0; arr[3] = 40.0;
    const idx = new Int32Array(5);
    idx[0] = 3; idx[1] = 0; idx[2] = 2; idx[3] = 1; idx[4] = 3;
    const g1 = gatherDirect(idx, arr);
    const outG = new Float64Array(5);
    gatherLocal(idx, arr, outG);

    const sIdx = new Int32Array(3);
    sIdx[0] = 2; sIdx[1] = 0; sIdx[2] = 3;
    const sVals = new Float64Array(3);
    sVals[0] = 5.0; sVals[1] = 7.0; sVals[2] = 11.0;
    const sOut = new Float64Array(4);
    scatterVals(sIdx, sVals, sOut);

    // 3x4 sparse matrix:
    // row 0: (0, 2.0), (2, 3.0)
    // row 1: (1, 4.0)
    // row 2: (0, 1.0), (3, 5.0)
    const rowPtr = new Int32Array(4);
    rowPtr[0] = 0; rowPtr[1] = 2; rowPtr[2] = 3; rowPtr[3] = 5;
    const colIdx = new Int32Array(5);
    colIdx[0] = 0; colIdx[1] = 2; colIdx[2] = 1; colIdx[3] = 0; colIdx[4] = 3;
    const values = new Float64Array(5);
    values[0] = 2.0; values[1] = 3.0; values[2] = 4.0; values[3] = 1.0; values[4] = 5.0;
    const x = new Float64Array(4);
    x[0] = 1.0; x[1] = 2.0; x[2] = 3.0; x[3] = 4.0;
    const y = new Float64Array(3);
    csrSpMV(rowPtr, colIdx, values, x, y);

    const total: f64 = g1 + outG[0] + outG[4] + sOut[0] + sOut[2] + sOut[3]
        + y[0] + y[1] + y[2];
    return Math.trunc(total) | 0;
}
"#;
    let checked = check_and_certify("forall_positive.ibx.ts", src, false).unwrap_or_else(|e| {
        panic!("forall positive failed:\n{}", crate::format_diagnostics_human(&e))
    });

    let extract_impl_body = |c_src: &str, name: &str| -> String {
        let needle = format!("_{name}(");
        for (idx, _) in c_src.match_indices(&needle) {
            let line_start = c_src[..idx].rfind('\n').map_or(0, |p| p + 1);
            let line_end = c_src[idx..].find('\n').map_or(c_src.len(), |p| idx + p);
            let hdr = &c_src[line_start..line_end];
            if hdr.contains("ibx_impl_") && hdr.trim_end().ends_with('{') {
                let tail = &c_src[line_start..];
                let end = tail.find("\n}\n").expect("closing brace");
                return tail[..end].to_owned();
            }
        }
        panic!("missing `ibx_impl_*_{name}` definition in C output");
    };

    // Under `--contracts check` and `--contracts boundary`, exported kernels eliminate bounds checks
    // (unchecked_depends_on_requires == true, and contracts are live at entry!).
    for mode in [ContractMode::Check, ContractMode::Boundary] {
        let c = emit_c(
            &checked.module,
            &CEmitOptions {
                emit_main: false,
                contracts: mode,
                ..Default::default()
            },
        );
        for fn_name in ["gatherDirect", "gatherLocal", "scatterVals", "csrSpMV"] {
            let body = extract_impl_body(&c, fn_name);
            let after_req = match body.rfind("requires failed") {
                Some(p) => &body[p..],
                None => body.as_str(),
            };
            assert!(
                !after_req.contains("IBX_TRAP_BOUNDS"),
                "expected zero bounds traps after entry requires in `{fn_name}` under {mode:?}, got:\n{after_req}"
            );
        }
    }

    // Under `--contracts erase`, fail-closed soundness MUST retain bounds checks!
    let c_erase = emit_c(
        &checked.module,
        &CEmitOptions {
            emit_main: false,
            contracts: ContractMode::Erase,
            ..Default::default()
        },
    );
    let erase_body = extract_impl_body(&c_erase, "gatherDirect");
    assert!(
        erase_body.contains("IBX_TRAP_BOUNDS"),
        "ContractMode::Erase MUST retain runtime bounds checks when unchecked_depends_on_requires is true!\n{erase_body}"
    );

    // 6-arm parity (C11, JS-Node, Stock-Node, ibex-vm, Rust, Swift/Kotlin semantics)
    let runner = r#"import { gatherDirect, gatherLocal, scatterVals, csrSpMV } from './kernel.ibx.ts';
const arr = new Float64Array([10, 20, 30, 40]);
const idx = new Int32Array([3, 0, 2, 1, 3]);
const g1 = gatherDirect(idx, arr);
const outG = new Float64Array(5);
gatherLocal(idx, arr, outG);
const sOut = new Float64Array(4);
scatterVals(new Int32Array([2, 0, 3]), new Float64Array([5, 7, 11]), sOut);
const y = new Float64Array(3);
csrSpMV(new Int32Array([0, 2, 3, 5]), new Int32Array([0, 2, 1, 0, 3]), new Float64Array([2, 3, 4, 1, 5]), new Float64Array([1, 2, 3, 4]), y);
const total = g1 + outG[0] + outG[4] + sOut[0] + sOut[2] + sOut[3] + y[0] + y[1] + y[2];
console.log('OK ' + (Math.trunc(total) | 0));
"#;
    let out = run_six_arms_assert_identical("v012_forall_positive", src, runner);
    // g1 = 40+10+30+20+40 = 140; outG[0]+outG[4] = 80; sOut[0]+sOut[2]+sOut[3] = 23;
    // y[0] = 2*1+3*3 = 11, y[1] = 4*2 = 8, y[2] = 1*1+5*4 = 21 -> y sum = 40
    // total = 140 + 80 + 23 + 40 = 283
    assert_eq!(out.trim(), "OK 283", "unexpected output: {out}");
}

#[test]
fn v012_forall_runtime_traps_erase_vs_check() {
    let src = r#"
import {
    type i32, type f64, type In,
    certify, requires, forall,
} from "@ibex/prelude";

export function gatherSum(idx: In<Int32Array>, arr: In<Float64Array>): f64 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "pure", "terminates", "bit-exact");
    requires(forall(0, idx.length, (k) => 0 <= idx[k] && idx[k] < arr.length));
    let acc: f64 = 0.0;
    for (let i: i32 = 0; i < idx.length; i++) {
        acc = acc + arr[idx[i]];
    }
    return acc;
}

function benchMain(): i32 {
    const arr = new Float64Array(4);
    arr[0] = 1.0; arr[1] = 2.0; arr[2] = 3.0; arr[3] = 4.0;
    const bad = new Int32Array(2);
    bad[0] = 1;
    bad[1] = 99;
    return Math.trunc(gatherSum(bad, arr)) | 0;
}
"#;
    // 1. ContractMode::Erase -> traps IBX_TRAP_BOUNDS (code 1, NOT UB and NOT silently out-of-bounds!).
    let (code_e, _, err_e) = compile_and_run_c_with_mode("forall_trap_erase", src, ContractMode::Erase);
    assert_ne!(code_e, 0, "Erase OOB must trap, exited 0");
    assert!(
        err_e.contains("ibex-ts trap (1):") && err_e.contains("index out of bounds"),
        "expected IBX_TRAP_BOUNDS (1) under Erase, got stderr: {err_e}"
    );

    // Emitted JS under ContractMode::Erase also traps bounds error, never returns NaN!
    let checked = check_and_certify("forall_trap_js.ibx.ts", src, false).expect("check");
    let js_erase = emit_js(
        &checked.module,
        &JsEmitOptions {
            emit_runner: true,
            contracts: ContractMode::Erase,
            ..Default::default()
        },
    );
    let node_out = Command::new("node")
        .args(["-e", &js_erase])
        .output()
        .expect("run node");
    assert!(!node_out.status.success(), "emitted JS under Erase must throw on OOB");
    let node_err = String::from_utf8_lossy(&node_out.stderr);
    assert!(
        node_err.contains("index out of bounds"),
        "expected bounds trap in emitted JS under Erase, got: {node_err}"
    );

    // 2. ContractMode::Check & ContractMode::Boundary -> traps IBX_TRAP_CONTRACT (10) at entry!
    for mode in [ContractMode::Check, ContractMode::Boundary] {
        let (code_c, _, err_c) = compile_and_run_c_with_mode("forall_trap_checked", src, mode);
        assert_ne!(code_c, 0, "{mode:?} OOB must trap at entry, exited 0");
        assert!(
            err_c.contains("ibex-ts trap (10):"),
            "expected IBX_TRAP_CONTRACT (10) under {mode:?}, got stderr: {err_c}"
        );
    }
}

#[test]
fn v012_forall_w1_soundness_rejections() {
    // W1.1: Mutable global aliasing attack — writing to a global buffer inside `f` MUST disable
    // `ElemRangeFact` because caller could pass global `G` as `idx`!
    expect_err_code(
        "w1_global_alias_attack.ibx.ts",
        r#"
import { type i32, type f64, type In, certify, requires, forall } from "@ibex/prelude";
const G = new Int32Array(4);
export function attack(idx: In<Int32Array>, arr: In<Float64Array>): f64 {
    certify("bounds-eliminated");
    requires(idx.length >= 1);
    requires(forall(0, idx.length, (k) => 0 <= idx[k] && idx[k] < arr.length));
    G[0] = 999999;
    return arr[idx[0]];
}
"#,
        "IBX2002",
    );

    // W1.2: Parameter reassignment attack — reassigning `idx = otherBuf` invalidates entry `forall`!
    expect_err_code(
        "w1_param_reassign_attack.ibx.ts",
        r#"
import { type i32, type f64, type In, certify, requires, forall } from "@ibex/prelude";
export function attack(
    idx: In<Int32Array>,
    other: In<Int32Array>,
    arr: In<Float64Array>,
): f64 {
    certify("bounds-eliminated");
    requires(idx.length >= 1 && other.length >= 1);
    requires(forall(0, idx.length, (k) => 0 <= idx[k] && idx[k] < arr.length));
    idx = other;
    return arr[idx[0]];
}
"#,
        "IBX2002",
    );

    // W1.3: Mutating `idx` (`InOut<Int32Array>`) invalidates entry `forall`!
    expect_err_code(
        "w1_mutate_idx.ibx.ts",
        r#"
import { type i32, type f64, type In, type InOut, certify, requires, forall } from "@ibex/prelude";
export function attack(idx: InOut<Int32Array>, arr: In<Float64Array>): f64 {
    certify("bounds-eliminated");
    requires(idx.length >= 1);
    requires(forall(0, idx.length, (k) => 0 <= idx[k] && idx[k] < arr.length));
    idx[0] = 999999;
    return arr[idx[0]];
}
"#,
        "IBX2002",
    );

    // W1.4: Weakened bound (`<= arr.length` instead of `< arr.length`) MUST NOT discharge bounds!
    expect_err_code(
        "w1_weakened_bound.ibx.ts",
        r#"
import { type i32, type f64, type In, certify, requires, forall } from "@ibex/prelude";
export function weak(idx: In<Int32Array>, arr: In<Float64Array>): f64 {
    certify("bounds-eliminated");
    requires(idx.length >= 1);
    requires(forall(0, idx.length, (k) => 0 <= idx[k] && idx[k] <= arr.length));
    return arr[idx[0]];
}
"#,
        "IBX2002",
    );

    // W1.5: Partial `forall` coverage (`idx.length - 1`) MUST NOT harvest `ElemRangeFact`!
    expect_err_code(
        "w1_partial_coverage.ibx.ts",
        r#"
import { type i32, type f64, type In, certify, requires, forall } from "@ibex/prelude";
export function partial(idx: In<Int32Array>, arr: In<Float64Array>): f64 {
    certify("bounds-eliminated");
    requires(idx.length >= 1);
    requires(forall(0, idx.length - 1, (k) => 0 <= idx[k] && idx[k] < arr.length));
    return arr[idx[0]];
}
"#,
        "IBX2002",
    );

    // W1.6: `Ranged` laundering under `Erase` MUST fail `verify_ranged_without_requires`!
    expect_err_code(
        "w1_ranged_laundering.ibx.ts",
        r#"
import { type i32, type In, type Ranged, requires, forall } from "@ibex/prelude";
export function launder(idx: In<Int32Array>): Ranged<0, 10> {
    requires(idx.length >= 1);
    requires(forall(0, idx.length, (k) => 0 <= idx[k] && idx[k] <= 10));
    const v: Ranged<0, 10> = idx[0];
    return v;
}
"#,
        "IBX2014",
    );

    // W1.7: Reading `Out<Int32Array>` inside `forall` MUST fail with `IBX1044`!
    expect_err_code(
        "w1_out_in_forall.ibx.ts",
        r#"
import { type i32, type f64, type In, type Out, requires, forall } from "@ibex/prelude";
export function badOut(idx: Out<Int32Array>, arr: In<Float64Array>): i32 {
    requires(forall(0, idx.length, (k) => 0 <= idx[k] && idx[k] < arr.length));
    return arr.length;
}
"#,
        "IBX1044",
    );
}
