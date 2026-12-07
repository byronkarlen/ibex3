//! Comprehensive W1 verification & soundness suite for `LLP 0020.014`:
//! immutable inline `FixedArray<T, N>` and stack-promoted constant-size `new TypedArray(N)`.

use crate::fuzz_diff::run_six_arms_assert_identical;
use crate::{CEmitOptions, check_and_certify, emit_c};

fn expect_err_code(tag: &str, src: &str, code: &str) {
    let err = check_and_certify(tag, src, false)
        .err()
        .unwrap_or_else(|| panic!("{tag}: expected compile error `{code}`, but compilation succeeded"));
    assert!(
        err.iter().any(|d| d.code == code),
        "{tag}: expected error `{code}`, got:\n{}",
        crate::format_diagnostics_human(&err)
    );
}

#[test]
fn v012_fixed_array_mat4_and_constructors_six_arm_parity() {
    let src = r#"
import {
    type i32, type f64, type In, type Out, type Value, type FixedArray,
    f64, fixedArray, fixedArrayOf, fixedArrayInit,
    certify, requires,
} from "@ibex/prelude";

type Mat4 = Value<{ readonly data: FixedArray<f64, 16> }>;

function loadMat4(buf: In<Float64Array>): Mat4 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "pure", "terminates", "bit-exact");
    requires(buf.length >= 16);
    return {
        data: fixedArrayInit<f64, 16>(16, (i) => buf[i]),
    };
}

function mat4Mul(a: Mat4, b: Mat4): Mat4 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "pure", "terminates", "bit-exact");
    return {
        data: fixedArrayInit<f64, 16>(16, (idx) => {
            return a.data[idx] * b.data[idx] + a.data[0] + b.data[15];
        }),
    };
}

function mat4Sum(m: Mat4): f64 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "pure", "terminates", "bit-exact");
    let acc: f64 = 0.0;
    for (let i: i32 = 0; i < m.data.length; i++) {
        acc = acc + m.data[i];
    }
    return acc;
}

export function runMat4(aBuf: In<Float64Array>, bBuf: In<Float64Array>, out: Out<Float64Array>): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(aBuf.length >= 16 && bBuf.length >= 16 && out.length >= 16);
    const a: Mat4 = loadMat4(aBuf);
    const b: Mat4 = loadMat4(bBuf);
    const c: Mat4 = mat4Mul(a, b);
    for (let i: i32 = 0; i < 16; i++) {
        out[i] = c.data[i];
    }
    const rep: FixedArray<i32, 4> = fixedArray<i32, 4>(4, 7);
    const lit: FixedArray<i32, 4> = fixedArrayOf(1, 2, 3, 4);
    let extra: i32 = 0;
    for (let j: i32 = 0; j < 4; j++) {
        extra = (((extra + rep[j]) | 0) + lit[j]) | 0;
    }
    return ((Math.trunc(mat4Sum(c)) | 0) + extra) | 0;
}

function benchMain(): i32 {
    const a = new Float64Array(16);
    const b = new Float64Array(16);
    const o = new Float64Array(16);
    for (let i: i32 = 0; i < 16; i++) {
        a[i] = f64(i + 1);
        b[i] = f64(16 - i);
    }
    return runMat4(a, b, o);
}
"#;
    let runner = r#"import { runMat4 } from './kernel.ibx.ts';
const a = new Float64Array(16), b = new Float64Array(16), o = new Float64Array(16);
for (let i = 0; i < 16; i++) { a[i] = i + 1; b[i] = 16 - i; }
console.log('OK ' + runMat4(a, b, o));
"#;
    let ans = run_six_arms_assert_identical("v012_fixed_mat4", src, runner);
    assert!(ans.starts_with("OK "), "unexpected output: {ans}");
}

#[test]
fn v012_stack_promoted_histogram_subarray_pure_and_trap_atomic() {
    let src = r#"
import {
    type i32, type u32, type In, type Out,
    certify, requires, fail,
} from "@ibex/prelude";

function fillRange(sub: Int32Array, base: i32): void {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    for (let i: i32 = 0; i < sub.length; i++) {
        sub[i] = (base + i) | 0;
    }
}

export function byteHistogram(data: In<Uint8Array>, out: Out<Uint32Array>): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "disjoint-buffers", "trap-atomic", "terminates", "bit-exact");
    requires(out.length >= 256);
    const counts = new Uint32Array(256);
    for (let i: i32 = 0; i < data.length; i++) {
        const b: i32 = data[i];
        counts[b] = (counts[b] + 1) >>> 0;
    }
    let nonZero: i32 = 0;
    for (let k: i32 = 0; k < 256; k++) {
        const c: u32 = counts[k];
        out[k] = c;
        if (c > 0) {
            nonZero = (nonZero + 1) | 0;
        }
    }
    return nonZero;
}

export function scratchSubarrayPure(x: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "pure", "trap-atomic", "terminates", "bit-exact");
    const scratch = new Int32Array(64);
    const sub = scratch.subarray(0, 16);
    fillRange(sub, x);
    return (scratch[0] + scratch[15]) | 0;
}

export function scratchBeforeFailAtomic(x: i32, out: Out<Int32Array>): i32 {
    certify("no-alloc", "trap-atomic");
    requires(out.length >= 1);
    const scratch = new Int32Array(16);
    fillRange(scratch, x);
    if (x < 0) {
        fail(1, "negative");
    }
    out[0] = scratch[0];
    return scratch[0];
}

function benchMain(): i32 {
    const data = new Uint8Array(10);
    data[0] = 65; data[1] = 66; data[2] = 65; data[3] = 255; data[4] = 0;
    const hist = new Uint32Array(256);
    const nz: i32 = byteHistogram(data, hist);
    const sp: i32 = scratchSubarrayPure(10);
    const o = new Int32Array(1);
    const at: i32 = scratchBeforeFailAtomic(7, o);
    return ((nz * 1000) + (sp * 10) + at + o[0]) | 0;
}
"#;
    let checked = check_and_certify("v012_stack_scratch.ibx.ts", src, false)
        .unwrap_or_else(|e| panic!("compile error:\n{}", crate::format_diagnostics_human(&e)));

    // Verify emitted C11 uses stack storage (`_ibx_stk_l_`) and ZERO heap allocation (`ibx_new_u32_arr` / `malloc`)
    // when compiling library mode without `benchMain`!
    let lib_src = src.split("function benchMain()").next().unwrap();
    let lib_checked = check_and_certify("v012_stack_lib.ibx.ts", lib_src, false).expect("lib compile");
    let c_lib = emit_c(
        &lib_checked.module,
        &CEmitOptions {
            emit_main: false,
            ..Default::default()
        },
    );
    assert!(c_lib.contains("_ibx_stk_l_"), "expected stack-promoted backing array in C11");
    assert!(!c_lib.contains("ibx_new_u32_arr"), "stack-promoted array must NOT call ibx_new_u32_arr!");
    assert!(!c_lib.contains("calloc("), "zero-alloc library must NOT include calloc!");

    let _ = checked;
    let runner = r#"import { byteHistogram, scratchSubarrayPure, scratchBeforeFailAtomic } from './kernel.ibx.ts';
const data = new Uint8Array(10);
data[0] = 65; data[1] = 66; data[2] = 65; data[3] = 255; data[4] = 0;
const hist = new Uint32Array(256);
const nz = byteHistogram(data, hist);
const sp = scratchSubarrayPure(10);
const o = new Int32Array(1);
const at = scratchBeforeFailAtomic(7, o);
console.log('OK ' + (((nz * 1000) + (sp * 10) + at + o[0]) | 0));
"#;
    let ans = run_six_arms_assert_identical("v012_stack_scratch", src, runner);
    assert!(ans.starts_with("OK "), "unexpected output: {ans}");
}

#[test]
fn v012_fixed_and_stack_promote_w1_seeded_mutations() {
    // 1. FixedArray mutation -> IBX1082
    expect_err_code(
        "fa_mutate.ibx.ts",
        r#"
export function bad(): i32 {
    const a: FixedArray<i32, 4> = fixedArray<i32, 4>(4, 0);
    a[0] = 1;
    return a[0];
}
"#,
        "IBX1082",
    );

    // 2. FixedArray reference equality -> IBX1083
    expect_err_code(
        "fa_eq.ibx.ts",
        r#"
export function bad(): boolean {
    const a: FixedArray<i32, 4> = fixedArray<i32, 4>(4, 0);
    const b: FixedArray<i32, 4> = fixedArray<i32, 4>(4, 0);
    return a === b;
}
"#,
        "IBX1083",
    );

    // 3. FixedArray length mismatch -> IBX1081
    expect_err_code(
        "fa_len_mismatch.ibx.ts",
        r#"
export function bad(): i32 {
    const a: FixedArray<i32, 4> = fixedArray<i32, 4>(5, 0);
    return a[0];
}
"#,
        "IBX1081",
    );

    // 4. FixedArray across export boundary -> IBX1084
    expect_err_code(
        "fa_export_param.ibx.ts",
        r#"
type Mat4 = Value<{ readonly data: FixedArray<f64, 16> }>;
export function bad(m: Mat4): f64 {
    return m.data[0];
}
"#,
        "IBX1084",
    );

    // 5. Interprocedural escape: returning `identityBuf(scratch)` refuses promotion -> IBX2001!
    expect_err_code(
        "scratch_escape_uar.ibx.ts",
        r#"
function identityBuf(b: Uint32Array): Uint32Array {
    return b;
}
function leakScratch(): Uint32Array {
    const scratch = new Uint32Array(16);
    return identityBuf(scratch);
}
export function bad(): i32 {
    const s = leakScratch();
    return i32Wrap(s[0]);
}
"#,
        "IBX2001",
    );

    // 6. Helper writing a mutable global while passed scratch -> caller is NOT pure (`IBX2008`)!
    expect_err_code(
        "scratch_impure_global.ibx.ts",
        r#"
let gBuf = new Int32Array(4);
function fillAndDirtyGlobal(s: Int32Array): void {
    s[0] = 1;
    gBuf[0] = 1;
}
export function bad(): i32 {
    certify("pure");
    const scratch = new Int32Array(16);
    fillAndDirtyGlobal(scratch);
    return scratch[0];
}
"#,
        "IBX2008",
    );

    // 7. `new Uint32Array(256)` inside a loop -> not outermost -> promotion refused (`IBX2001`)!
    expect_err_code(
        "scratch_in_loop.ibx.ts",
        r#"
export function bad(n: i32): i32 {
    let s: i32 = 0;
    for (let i: i32 = 0; i < n; i++) {
        const tmp = new Uint32Array(16);
        s = (s + i32Wrap(tmp[0])) | 0;
    }
    return s;
}
"#,
        "IBX2001",
    );

    // 8. Exceeding 8,192 bytes (`new Float64Array(1025)`) -> promotion refused (`IBX2001`)!
    expect_err_code(
        "scratch_too_large.ibx.ts",
        r#"
export function bad(): f64 {
    const tmp = new Float64Array(1025);
    return tmp[0];
}
"#,
        "IBX2001",
    );

    // 9. Stack scratch in recursive function -> promotion refused (`IBX2001`)!
    expect_err_code(
        "scratch_recursive.ibx.ts",
        r#"
export function bad(n: i32): i32 {
    const tmp = new Int32Array(16);
    if (n <= 0) {
        return tmp[0];
    }
    return (tmp[0] + bad((n - 1) | 0)) | 0;
}
"#,
        "IBX2001",
    );

    // 10. 5-frame call chain exceeding 64 KB cumulative stack (5 * 16 KB = 80 KB > 64 KB) -> refused (`IBX2001`)!
    expect_err_code(
        "scratch_dag_cap.ibx.ts",
        r#"
function f5(): f64 { const a = new Float64Array(1024); const b = new Float64Array(1024); return a[0] + b[0]; }
function f4(): f64 { const a = new Float64Array(1024); const b = new Float64Array(1024); return a[0] + b[0] + f5(); }
function f3(): f64 { const a = new Float64Array(1024); const b = new Float64Array(1024); return a[0] + b[0] + f4(); }
function f2(): f64 { const a = new Float64Array(1024); const b = new Float64Array(1024); return a[0] + b[0] + f3(); }
export function f1(): f64 { const a = new Float64Array(1024); const b = new Float64Array(1024); return a[0] + b[0] + f2(); }
"#,
        "IBX2001",
    );

    // 11. Recursive function with FixedArray > 256 bytes -> IBX1080!
    expect_err_code(
        "fa_recursive_cap.ibx.ts",
        r#"
function rec(n: i32): f64 {
    const a: FixedArray<f64, 64> = fixedArray<f64, 64>(64, 1.0);
    if (n <= 0) { return a[0]; }
    return a[0] + rec((n - 1) | 0);
}
export function bad(n: i32): f64 { return rec(n); }
"#,
        "IBX1080",
    );

    // 12. Passing overlapping scratch + scratch.subarray(0, 16) to same mutating helper -> IBX2010!
    expect_err_code(
        "scratch_overlap_alias.ibx.ts",
        r#"
function twoMut(a: Int32Array, b: Int32Array): void {
    a[0] = 1;
    b[0] = 2;
}
export function bad(): i32 {
    const s = new Int32Array(32);
    const sub = s.subarray(0, 16);
    twoMut(s, sub);
    return s[0];
}
"#,
        "IBX2010",
    );
}
