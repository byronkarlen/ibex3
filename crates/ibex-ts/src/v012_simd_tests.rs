//! Comprehensive cross-ISA & W1 verification suite for `LLP 0020.013`:
//! portable fixed-width SIMD (`f32x4`, `i32x4`, `u8x16`) + strided refill fuel loops.

use std::process::Command;

use crate::fuzz_diff::run_six_arms_assert_identical;
use crate::{CEmitOptions, ContractMode, check_and_certify, compile_c_to_binary, emit_c};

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

#[test]
fn v012_simd_cross_isa_raw_bytes_and_six_arms() {
    let src = r#"
import {
    type i32, type u32, type f64, type In, type Out, type f32x4, type i32x4, type u8x16,
    f32ToBits, f32FromBits, f64ToBits, f64FromBits,
    f32x4Splat, f32x4Make, f32x4Load, f32x4Store, f32x4Lane,
    f32x4Add, f32x4Sub, f32x4Mul, f32x4Div, f32x4Neg, f32x4Abs, f32x4Sqrt,
    f32x4Min, f32x4Max, f32x4Sum,
    i32x4Splat, i32x4Make, i32x4Load, i32x4Store, i32x4Lane,
    i32x4AddWrap, i32x4SubWrap, i32x4MulWrap, i32x4NegWrap,
    i32x4And, i32x4Or, i32x4Xor, i32x4Min, i32x4Max, i32x4Eq, i32x4Lt, i32x4Select,
    u8x16Splat, u8x16Load, u8x16Store, u8x16Lane,
    u8x16AddWrap, u8x16SubWrap, u8x16And, u8x16Or, u8x16Xor,
    u8x16Eq, u8x16Lt, u8x16Select, u8x16Bitmask,
    certify, requires,
} from "@ibex/prelude";

export function runSimdSuite(
    fOut: Out<Float32Array>,
    iOut: Out<Int32Array>,
    uOut: Out<Uint8Array>,
): u32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(fOut.length >= 24 && iOut.length >= 16 && uOut.length >= 32);

    // 1. f32x4: -0.0 / +0.0, +/-Inf, payload NaN, subnormal, finite pairs!
    const nanPayload: f64 = f32FromBits(0x7fc12345 >>> 0);
    const negZero: f64 = f32FromBits(0x80000000 >>> 0);
    const posInf: f64 = f32FromBits(0x7f800000 >>> 0);
    const subMin: f64 = f32FromBits(0x00000001 >>> 0);

    const a: f32x4 = f32x4Make(negZero, posInf, nanPayload, subMin);
    const b: f32x4 = f32x4Make(0.0, -1.0, 2.5, 4.0);
    f32x4Store(fOut, 0, f32x4Min(a, b));
    f32x4Store(fOut, 4, f32x4Max(a, b));
    f32x4Store(fOut, 8, f32x4Min(b, a));
    f32x4Store(fOut, 12, f32x4Max(b, a));

    const c: f32x4 = f32x4Make(1.5, -2.25, 9.0, 0.25);
    const d: f32x4 = f32x4Splat(2.0);
    const arith: f32x4 = f32x4Sub(f32x4Mul(f32x4Add(c, d), f32x4Abs(f32x4Neg(c))), f32x4Div(f32x4Sqrt(f32x4Make(4.0, 9.0, 16.0, 25.0)), d));
    f32x4Store(fOut, 16, arith);
    const nanSum: f64 = f32x4Sum(a);
    const okSum: f64 = f32x4Sum(arith);
    f32x4Store(fOut, 20, f32x4Make(f32x4Lane(arith, 0), f32x4Lane(arith, 3), okSum, nanSum));

    // 2. i32x4: wrap overflow including products > 2^53 (0x7fffffff * 0x7fffffff) & INT32_MIN neg!
    const ia: i32x4 = i32x4Make(2147483647, -2147483648, 1000000007, -123456789);
    const ib: i32x4 = i32x4Make(2147483647, 1, 1000000009, 987654321);
    const mulw: i32x4 = i32x4MulWrap(ia, ib);
    const addw: i32x4 = i32x4AddWrap(ia, ib);
    const subw: i32x4 = i32x4SubWrap(ia, ib);
    const negw: i32x4 = i32x4NegWrap(ia);
    const cmpLt: i32x4 = i32x4Lt(ia, ib);
    const cmpEq: i32x4 = i32x4Eq(ia, i32x4Splat(2147483647));
    const sel: i32x4 = i32x4Select(i32x4Or(cmpLt, cmpEq), i32x4Min(mulw, addw), i32x4Max(subw, negw));
    const mix: i32x4 = i32x4Xor(i32x4And(sel, mulw), negw);
    i32x4Store(iOut, 0, mulw);
    i32x4Store(iOut, 4, addw);
    i32x4Store(iOut, 8, negw);
    i32x4Store(iOut, 12, mix);

    // 3. u8x16: bitmask across 0x80, 0x81, 0x7F, 0x00, 0xFF, low/high 8-lane boundary!
    const tmp = new Uint8Array(16);
    tmp[0] = 0x80; tmp[1] = 0x7f; tmp[2] = 0x81; tmp[3] = 0x00;
    tmp[4] = 0xff; tmp[5] = 0x01; tmp[6] = 0x7e; tmp[7] = 0xfe;
    tmp[8] = 0x80; tmp[9] = 0x00; tmp[10] = 0x7f; tmp[11] = 0x80;
    tmp[12] = 0xff; tmp[13] = 0x7f; tmp[14] = 0x00; tmp[15] = 0x81;
    const ua: u8x16 = u8x16Load(tmp, 0);
    const ub: u8x16 = u8x16Splat(0x80);
    const uEq: u8x16 = u8x16Eq(ua, ub);
    const uLt: u8x16 = u8x16Lt(ua, ub);
    const uSel: u8x16 = u8x16Select(uLt, u8x16AddWrap(ua, ub), u8x16SubWrap(ua, ub));
    const uBit: u8x16 = u8x16Xor(u8x16Or(uSel, uEq), u8x16And(ua, ub));
    u8x16Store(uOut, 0, uSel);
    u8x16Store(uOut, 16, uBit);

    const mRaw: u32 = u8x16Bitmask(ua);
    const mEq: u32 = u8x16Bitmask(uEq);
    const mLt: u32 = u8x16Bitmask(uLt);
    const lsum: u32 = (((i32x4Lane(mulw, 0) + u8x16Lane(uBit, 15)) | 0) >>> 0);
    // Exact check of -0.0 vs +0.0 and canonical NaN bits on f64ToBits(nanSum)
    const nanOk: u32 = (f64ToBits(nanSum) === f64ToBits(f64FromBits(0x7ff8000000000000n))) ? 1 : 0;
    return (((mRaw ^ (mEq << 1)) ^ (mLt << 2)) ^ lsum ^ nanOk) >>> 0;
}

export function hashRawBytes(
    fBuf: In<Float32Array>,
    iBuf: In<Int32Array>,
    uBuf: In<Uint8Array>,
): u32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "pure", "terminates", "bit-exact");
    let h: u32 = 2166136261 >>> 0;
    for (let i: i32 = 0; i < fBuf.length; i++) {
        h = Math.imul((h ^ f32ToBits(fBuf[i])) >>> 0, 16777619) >>> 0;
    }
    for (let i: i32 = 0; i < iBuf.length; i++) {
        h = Math.imul((h ^ (iBuf[i] >>> 0)) >>> 0, 16777619) >>> 0;
    }
    for (let i: i32 = 0; i < uBuf.length; i++) {
        h = Math.imul((h ^ (uBuf[i] >>> 0)) >>> 0, 16777619) >>> 0;
    }
    return h;
}

function benchMain(): i32 {
    const fOut = new Float32Array(24);
    const iOut = new Int32Array(16);
    const uOut = new Uint8Array(32);
    const m: u32 = runSimdSuite(fOut, iOut, uOut);
    // Verify exact raw bit patterns on tricky lanes!
    // min(-0.0, +0.0) MUST be -0.0 (0x80000000); max(-0.0, +0.0) MUST be +0.0 (0x00000000)!
    if (f32ToBits(fOut[0]) !== (0x80000000 >>> 0)) return 101;
    if (f32ToBits(fOut[4]) !== (0x00000000 >>> 0)) return 102;
    if (f32ToBits(fOut[8]) !== (0x80000000 >>> 0)) return 103;
    if (f32ToBits(fOut[12]) !== (0x00000000 >>> 0)) return 104;
    // NaN lanes MUST be canonicalized to 0x7fc00000!
    if (f32ToBits(fOut[2]) !== (0x7fc00000 >>> 0)) return 105;
    if (f32ToBits(fOut[6]) !== (0x7fc00000 >>> 0)) return 106;
    if (f32ToBits(fOut[10]) !== (0x7fc00000 >>> 0)) return 107;
    if (f32ToBits(fOut[14]) !== (0x7fc00000 >>> 0)) return 108;
    // 0x7fffffff * 0x7fffffff mod 2^32 === 1!
    if (iOut[0] !== 1) return 109;
    // -(-2147483648) wraps to -2147483648!
    if (iOut[9] !== -2147483648) return 110;
    const h: u32 = hashRawBytes(fOut, iOut, uOut);
    return ((h ^ m) | 0);
}
"#;

    // 1. Run full 6-arm parity (hardware SIMD `-O3`, ASan+UBSan, JS-Node, `ibex-vm`, Stock Node, Rust)!
    let runner = r#"import { runSimdSuite, hashRawBytes } from './kernel.ibx.ts';
const fOut = new Float32Array(24), iOut = new Int32Array(16), uOut = new Uint8Array(32);
const m = runSimdSuite(fOut, iOut, uOut);
const h = hashRawBytes(fOut, iOut, uOut);
console.log('OK ' + ((h ^ m) | 0));
"#;
    let hw_out = run_six_arms_assert_identical("v012_simd_cross_isa", src, runner);
    assert!(hw_out.starts_with("OK "), "unexpected hw output: {hw_out}");

    // 2. Compile the EXACT SAME C11 with `-DIBX_SIMD_SCALAR=1` (forced portable scalar oracle!)
    //    and assert bit-for-bit identical output hash!
    let checked = check_and_certify("simd_scalar_oracle.ibx.ts", src, false).expect("check");
    let opts = CEmitOptions {
        emit_main: true,
        contracts: ContractMode::Erase,
        ..Default::default()
    };
    let c_src = emit_c(&checked.module, &opts);
    let tmp_c = std::env::temp_dir().join(format!("ibx_simd_scalar_{}.c", std::process::id()));
    let tmp_bin = std::env::temp_dir().join(format!("ibx_simd_scalar_{}", std::process::id()));
    std::fs::write(&tmp_c, &c_src).expect("write c");
    let cc = Command::new("clang")
        .args([
            "-std=c11",
            "-pedantic-errors",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-O3",
            "-ffp-contract=off",
            "-fno-fast-math",
            "-DIBX_SIMD_SCALAR=1",
        ])
        .arg(&tmp_c)
        .arg("-lm")
        .arg("-o")
        .arg(&tmp_bin)
        .output()
        .expect("clang scalar oracle");
    let _ = std::fs::remove_file(&tmp_c);
    assert!(
        cc.status.success(),
        "clang -DIBX_SIMD_SCALAR=1 failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let out = Command::new(&tmp_bin).output().expect("run scalar oracle");
    let _ = std::fs::remove_file(&tmp_bin);
    assert!(out.status.success(), "scalar oracle binary failed");
    let scalar_out = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    assert_eq!(
        scalar_out, hw_out,
        "Hardware SIMD vs -DIBX_SIMD_SCALAR=1 mismatch! hw={hw_out} scalar={scalar_out}"
    );
}

#[test]
fn v012_simd_certified_kernels_and_refill_stride() {
    let src = r#"
import {
    type i32, type u32, type f64, type In, type Out, type f32x4, type u8x16,
    f32x4Splat, f32x4Load, f32x4Store, f32x4Add, f32x4Mul, f32x4Sum,
    u8x16Splat, u8x16Load, u8x16Eq, u8x16Bitmask,
    certify, requires,
} from "@ibex/prelude";

export function dotF32(a: In<Float32Array>, b: In<Float32Array>): f64 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "pure", "terminates", "bit-exact");
    requires(a.length === b.length);
    const n: i32 = a.length;
    let accV: f32x4 = f32x4Splat(0.0);
    let tail: i32 = 0;
    for (let i: i32 = 0; i <= n - 4; i += 4) {
        accV = f32x4Add(accV, f32x4Mul(f32x4Load(a, i), f32x4Load(b, i)));
        tail = (i + 4) | 0;
    }
    let total: f64 = f32x4Sum(accV);
    for (let i: i32 = tail; i < n; i++) {
        total = total + Math.fround(a[i] * b[i]);
    }
    return total;
}

export function saxpyF32(
    alpha: f64,
    x: In<Float32Array>,
    y: In<Float32Array>,
    out: Out<Float32Array>,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "disjoint-buffers", "trap-atomic", "terminates", "bit-exact");
    requires(x.length === y.length && out.length === x.length);
    const n: i32 = x.length;
    const va: f32x4 = f32x4Splat(alpha);
    let tail: i32 = 0;
    for (let i: i32 = 0; i <= n - 4; i += 4) {
        const vx: f32x4 = f32x4Load(x, i);
        const vy: f32x4 = f32x4Load(y, i);
        f32x4Store(out, i, f32x4Add(f32x4Mul(va, vx), vy));
        tail = (i + 4) | 0;
    }
    for (let i: i32 = tail; i < n; i++) {
        out[i] = Math.fround(Math.fround(Math.fround(alpha) * x[i]) + y[i]);
    }
    return n;
}

export function revStride4(src: In<Float32Array>, out: Out<Float32Array>): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "disjoint-buffers", "trap-atomic", "terminates", "bit-exact");
    requires(src.length === out.length && src.length >= 4);
    const n: i32 = src.length;
    let count: i32 = 0;
    for (let i: i32 = n - 4; i >= 0; i -= 4) {
        f32x4Store(out, i, f32x4Add(f32x4Load(src, i), f32x4Splat(1.0)));
        count = (count + 1) | 0;
    }
    return count;
}

export function findByteU8x16(hay: In<Uint8Array>, needle: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "pure", "terminates", "bit-exact");
    const n: i32 = hay.length;
    const vn: u8x16 = u8x16Splat(needle);
    let tail: i32 = 0;
    for (let i: i32 = 0; i <= n - 16; i += 16) {
        const m: u32 = u8x16Bitmask(u8x16Eq(u8x16Load(hay, i), vn));
        if (m !== 0) {
            for (let k: i32 = 0; k < 16; k++) {
                if (((m >>> k) & 1) !== 0) {
                    return (i + k) | 0;
                }
            }
        }
        tail = (i + 16) | 0;
    }
    for (let i: i32 = tail; i < n; i++) {
        if (hay[i] === (needle & 255)) return i;
    }
    return -1;
}
"#;
    let checked = check_and_certify("simd_kernels.ibx.ts", src, false).unwrap_or_else(|e| {
        panic!("certified SIMD kernels failed:\n{}", crate::format_diagnostics_human(&e))
    });
    let opts = CEmitOptions {
        emit_main: false,
        contracts: ContractMode::Boundary,
        ..Default::default()
    };
    let c_lib = emit_c(&checked.module, &opts);

    // Compile a C11 test driver that exercises `saxpyF32` (+4 stride) AND `revStride4` (-4 stride)
    // AND `findByteU8x16` (+16 stride) with an ACTIVE `ibx_budget->refill` callback!
    let driver = format!(
        r#"{c_lib}
#include <stdio.h>
#include <stdlib.h>

static int g_refills = 0;
static uint8_t test_refill(void *ctx, uint64_t *fuel, uint64_t need) {{
    (void)ctx;
    g_refills++;
    *fuel += (need > 32u ? need : 32u);
    return 1u;
}}

int main(void) {{
    const uint32_t N = 100004u; /* > 65536 chunk size so refill loop executes multiple chunks! */
    float *x = (float *)calloc(N, sizeof(float));
    float *y = (float *)calloc(N, sizeof(float));
    float *out = (float *)calloc(N, sizeof(float));
    float *rev = (float *)calloc(N, sizeof(float));
    for (uint32_t i = 0; i < N; i++) {{ x[i] = (float)(i & 15u); y[i] = 2.0f; }}
    IbxBudget b = {{ 1u, 0u, test_refill, NULL }};
    const char *msg = NULL;
    int32_t r1 = 0, r2 = 0;
    uint32_t st1 = ibx_fueled_saxpyF32(3.0, x, N, y, N, out, N, &b, &r1, &msg);
    if (st1 != IBX_OK || r1 != (int32_t)N) {{ fprintf(stderr, "saxpy fail %u %s\n", st1, msg ? msg : ""); return 1; }}
    for (uint32_t i = 0; i < N; i++) {{
        float want = 3.0f * x[i] + 2.0f;
        if (out[i] != want) {{ fprintf(stderr, "saxpy mismatch at %u: %f != %f\n", i, out[i], want); return 2; }}
    }}
    uint32_t st2 = ibx_fueled_revStride4(x, N, rev, N, &b, &r2, &msg);
    if (st2 != IBX_OK || r2 != (int32_t)(N / 4u)) {{ fprintf(stderr, "rev fail %u %d\n", st2, r2); return 3; }}
    for (uint32_t i = 0; i < N; i++) {{
        if (rev[i] != x[i] + 1.0f) {{ fprintf(stderr, "rev mismatch at %u: %f != %f\n", i, rev[i], x[i] + 1.0f); return 4; }}
    }}
    uint8_t hay[50];
    for (uint32_t i = 0; i < 50u; i++) hay[i] = (uint8_t)('a');
    hay[37] = (uint8_t)('Z');
    int32_t idx = -99;
    uint32_t st3 = ibx_fueled_findByteU8x16(hay, 50u, (int32_t)'Z', &b, &idx, &msg);
    if (st3 != IBX_OK || idx != 37) {{ fprintf(stderr, "find fail %u %d\n", st3, idx); return 5; }}
    if (g_refills < 2) {{ fprintf(stderr, "expected >=2 refills, got %d\n", g_refills); return 6; }}
    free(x); free(y); free(out); free(rev);
    printf("REFILL_OK %d\n", g_refills);
    return 0;
}}
"#
    );
    let tmp_bin = std::env::temp_dir().join(format!("ibx_simd_refill_{}", std::process::id()));
    compile_c_to_binary(&driver, &tmp_bin, &CEmitOptions { ubsan: true, ..Default::default() })
        .expect("compile refill driver with ASan+UBSan");
    let run = Command::new(&tmp_bin).output().expect("run refill driver");
    let _ = std::fs::remove_file(&tmp_bin);
    assert!(
        run.status.success(),
        "SIMD refill stride driver failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert!(String::from_utf8_lossy(&run.stdout).contains("REFILL_OK"));
}

#[test]
fn v012_simd_w1_fences_and_mutations() {
    // W1.1: `i <= n - 3` instead of `i <= n - 4` -> fails `bounds-eliminated` (`IBX2002`)!
    expect_err_code(
        "w1_simd_oob_stride.ibx.ts",
        r#"
import { type i32, type In, f32x4Load, f32x4Sum, certify } from "@ibex/prelude";
export function bad(a: In<Float32Array>): number {
    certify("bounds-eliminated");
    let s = 0.0;
    for (let i: i32 = 0; i <= a.length - 3; i += 4) {
        s = s + f32x4Sum(f32x4Load(a, i));
    }
    return s;
}
"#,
        "IBX2002",
    );

    // W1.2: `f32x4Store` followed by a trapping operation -> fails `trap-atomic` (`IBX2011`)!
    expect_err_code(
        "w1_simd_trap_atomic.ibx.ts",
        r#"
import { type i32, type Out, f32x4Splat, f32x4Store, fail, certify, requires } from "@ibex/prelude";
export function bad(out: Out<Float32Array>, flag: i32): void {
    certify("trap-atomic");
    requires(out.length >= 4);
    f32x4Store(out, 0, f32x4Splat(1.0));
    if (flag === 1) fail(1);
}
"#,
        "IBX2011",
    );

    // W1.3: `f32x4` inside `certify("finite")` -> rejected with `IBX2019`!
    expect_err_code(
        "w1_simd_finite_fence.ibx.ts",
        r#"
import { type f64, f32x4Splat, f32x4Sum, certify, requires } from "@ibex/prelude";
export function bad(x: f64): f64 {
    certify("finite");
    requires(x >= -10.0 && x <= 10.0);
    return f32x4Sum(f32x4Splat(x));
}
"#,
        "IBX2019",
    );

    // W1.4: `f32x4` in exported function param/return -> rejected with `IBX1085`!
    expect_err_code(
        "w1_simd_export_param.ibx.ts",
        r#"
import { type f32x4, f32x4Sum } from "@ibex/prelude";
export function bad(v: f32x4): number { return f32x4Sum(v); }
"#,
        "IBX1085",
    );
    expect_err_code(
        "w1_simd_export_ret.ibx.ts",
        r#"
import { type f32x4, f32x4Splat } from "@ibex/prelude";
export function bad(x: number): f32x4 { return f32x4Splat(x); }
"#,
        "IBX1085",
    );

    // W1.5: `f32x4Load` from `Out<Float32Array>` -> `IBX1044`; `f32x4Store` into `In<Float32Array>` -> `IBX1040`!
    expect_err_code(
        "w1_simd_load_out.ibx.ts",
        r#"
import { type Out, f32x4Load, f32x4Sum } from "@ibex/prelude";
export function bad(out: Out<Float32Array>): number { return f32x4Sum(f32x4Load(out, 0)); }
"#,
        "IBX1044",
    );
    expect_err_code(
        "w1_simd_store_in.ibx.ts",
        r#"
import { type In, f32x4Splat, f32x4Store } from "@ibex/prelude";
export function bad(inp: In<Float32Array>): void { f32x4Store(inp, 0, f32x4Splat(1.0)); }
"#,
        "IBX1040",
    );

    // W1.6: `===` on SIMD vector -> `IBX1008`; non-constant lane -> `IBX1008`!
    expect_err_code(
        "w1_simd_eq_op.ibx.ts",
        r#"
import { f32x4Splat } from "@ibex/prelude";
export function bad(): boolean { return f32x4Splat(1.0) === f32x4Splat(1.0); }
"#,
        "IBX1008",
    );
    expect_err_code(
        "w1_simd_dyn_lane.ibx.ts",
        r#"
import { type i32, f32x4Splat, f32x4Lane } from "@ibex/prelude";
export function bad(k: i32): number { return f32x4Lane(f32x4Splat(1.0), k); }
"#,
        "IBX1008",
    );

    // W1.7: Runtime OOB `f32x4Load` traps IBX_TRAP_BOUNDS (code 1)!
    let oob_src = r#"
import { type i32, f32x4Load, f32x4Sum } from "@ibex/prelude";
function benchMain(): i32 {
    const a = new Float32Array(5);
    return Math.trunc(f32x4Sum(f32x4Load(a, 2))) | 0;
}
"#;
    let checked = check_and_certify("w1_simd_oob_rt.ibx.ts", oob_src, false).expect("check");
    let opts = CEmitOptions { emit_main: true, ..Default::default() };
    let c_src = emit_c(&checked.module, &opts);
    let tmp = std::env::temp_dir().join(format!("ibx_simd_oob_{}", std::process::id()));
    compile_c_to_binary(&c_src, &tmp, &opts).expect("compile OOB");
    let out = Command::new(&tmp).output().expect("run OOB");
    let _ = std::fs::remove_file(&tmp);
    assert!(!out.status.success(), "OOB f32x4Load must trap");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("ibex-ts trap (1):") && stderr.contains("simd load out of bounds"),
        "expected IBX_TRAP_BOUNDS (1) for OOB f32x4Load, got: {stderr}"
    );
}
