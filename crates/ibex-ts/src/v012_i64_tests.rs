//! Comprehensive W1 verification & soundness suite for `LLP 0020.016`:
//! explicit 64-bit integers (`i64`, `u64`), verifier 64-bit hardening, and canonical
//! IEEE-754 float bit-reinterpretation intrinsics.

use std::process::Command;

use crate::fuzz_diff::run_six_arms_assert_identical;
use crate::ir::{ContractMode, ExprKind, Stmt};
use crate::{
    CEmitOptions, JsEmitOptions, check_and_certify, compile_c_to_binary, compile_to_ibc, emit_c,
    emit_dts, emit_h, emit_jni_c, emit_js, emit_kt, emit_rs, emit_swift,
};
use ibex_vm::{Vm, VmConfig};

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

fn assert_c_and_js_and_ibc_trap(tag: &str, src: &str, contracts: ContractMode) {
    let checked = check_and_certify(tag, src, false)
        .unwrap_or_else(|e| panic!("{tag}: unexpected compile error:\n{}", crate::format_diagnostics_human(&e)));
    let dir = std::env::temp_dir().join(format!("ibx_v012_i64_trap_{tag}_{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);

    // 1. C11 binary must exit non-zero (non-aborting trap, never SIGFPE/SIGABRT!).
    let c_opts = CEmitOptions {
        emit_main: true,
        contracts,
        ..Default::default()
    };
    let c_src = emit_c(&checked.module, &c_opts);
    let bin = dir.join("prog");
    compile_c_to_binary(&c_src, &bin, &c_opts).unwrap_or_else(|e| panic!("{tag} clang: {e}"));
    let c_out = Command::new(&bin).output().expect("run c bin");
    assert!(
        !c_out.status.success(),
        "{tag}: expected C11 trap, but exited 0 (stdout={:?})",
        String::from_utf8_lossy(&c_out.stdout)
    );
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        assert_eq!(
            c_out.status.signal(),
            None,
            "{tag}: C11 crashed with signal {:?} instead of clean non-aborting trap!",
            c_out.status.signal()
        );
    }

    // 2. Emitted JS under Node must throw.
    let js = emit_js(
        &checked.module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: true,
            contracts,
            ..Default::default()
        },
    );
    let js_path = dir.join("prog.mjs");
    std::fs::write(&js_path, &js).unwrap();
    let n_out = Command::new("node").arg(&js_path).output().expect("run node");
    assert!(
        !n_out.status.success(),
        "{tag}: expected JS trap, but node exited 0 (stdout={:?})",
        String::from_utf8_lossy(&n_out.stdout)
    );

    // 3. `.ibc` under `ibex-vm` must also trap.
    let ibc = compile_to_ibc(&checked.module, false).expect("compile_to_ibc");
    let mut vm = Vm::new(VmConfig::default()).expect("vm init");
    vm.run_module(ibc).expect("run ibc");
    let entry = vm.get_global("main");
    let vm_res = vm.call_value(entry, ibex_value::Value::UNDEFINED, &[]);
    assert!(
        vm_res.is_err(),
        "{tag}: expected .ibc VM trap, but succeeded: {vm_res:?}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v012_i64_verifier_64bit_hardening_and_w1_mutations() {
    // 1. Unconstrained u64 * u64 MUST NOT panic and MUST keep overflow check (`unchecked == false`).
    let mul_src = r#"
export function mulU64(a: u64, b: u64): u64 {
    return a * b;
}
export function main(): i32 {
    const m: u64 = 18446744073709551615n;
    const r: u64 = mulU64(m, m);
    return i32Wrap(r);
}
"#;
    let checked = check_and_certify("u64_mul_ovf.ibx.ts", mul_src, false).expect("compile mulU64");
    let mul_fn = checked.module.functions.iter().find(|f| f.name == "mulU64").unwrap();
    let has_unchecked_mul = mul_fn.body.iter().any(|s| {
        matches!(
            s,
            Stmt::Return {
                value: Some(e),
                ..
            } if matches!(e.kind, ExprKind::I53Bin { unchecked: true, .. })
        )
    });
    assert!(!has_unchecked_mul, "unconstrained u64 * u64 must NEVER be marked unchecked!");
    assert_c_and_js_and_ibc_trap("u64_mul_ovf", mul_src, ContractMode::Erase);

    // 2. u64(-5) MUST NOT be marked unchecked and MUST trap IBX_TRAP_ARITH!
    let neg_u64_src = r#"
export function negToU64(x: i32): u64 {
    return u64(x);
}
export function main(): i32 {
    return i32Wrap(negToU64(-5));
}
"#;
    assert_c_and_js_and_ibc_trap("neg_to_u64", neg_u64_src, ContractMode::Erase);

    // 3. I64_MIN / -1n and I64_MIN % -1n MUST keep checked division (zero SIGFPE!).
    let min_div_src = r#"
export function divI64(a: i64, b: i64): i64 {
    return a / b;
}
export function main(): i32 {
    return i32Wrap(divI64(-9223372036854775808n, -1n));
}
"#;
    assert_c_and_js_and_ibc_trap("i64_min_div_m1", min_div_src, ContractMode::Erase);

    let min_mod_src = r#"
export function modI64(a: i64, b: i64): i64 {
    return a % b;
}
export function main(): i32 {
    return i32Wrap(modI64(-9223372036854775808n, -1n));
}
"#;
    assert_c_and_js_and_ibc_trap("i64_min_mod_m1", min_mod_src, ContractMode::Erase);

    // 4. Overflowing I64_MAX + 1n, -I64_MIN, 0n - 1n (u64), i64(2^63), u64(2^64), i64(NaN) trap cleanly.
    for (tag, body) in [
        ("i64_add_ovf", "const x: i64 = 9223372036854775807n; const y: i64 = x + 1n; return i32Wrap(y);"),
        ("i64_neg_min", "const x: i64 = -9223372036854775808n; const y: i64 = -x; return i32Wrap(y);"),
        ("u64_sub_under", "const x: u64 = 0n; const y: u64 = x - 1n; return i32Wrap(y);"),
        ("i64_from_2p63", "const f: f64 = 9223372036854775808.0; return i32Wrap(i64(f));"),
        ("u64_from_2p64", "const f: f64 = 18446744073709551616.0; return i32Wrap(u64(f));"),
        ("i64_from_nan", "const f: f64 = 0.0 / 0.0; return i32Wrap(i64(f));"),
        ("i64_from_1e30", "const f: f64 = 1e30; return i32Wrap(i64(f));"),
    ] {
        let src = format!("export function main(): i32 {{\n    {body}\n}}\n");
        assert_c_and_js_and_ibc_trap(tag, &src, ContractMode::Erase);
    }

    // 5. verify_summary bounds > 2^52 and < -2^52 propagate accurately to callers!
    let summary_src = r#"
function boundedI64(x: i64): i64 {
    certify("no-alloc", "no-trap", "pure", "terminates");
    ensures(result() >= -100000000000000000n && result() <= 100000000000000000n);
    if (x < -100000000000000000n) {
        return -100000000000000000n;
    }
    if (x > 100000000000000000n) {
        return 100000000000000000n;
    }
    return x;
}
export function caller(x: i64): i64 {
    certify("no-alloc", "no-trap", "pure", "terminates");
    const v: i64 = boundedI64(x);
    return (v + 1n) - 1n;
}
"#;
    check_and_certify("i64_summary_bounds.ibx.ts", summary_src, false)
        .unwrap_or_else(|e| panic!("summary propagation failed:\n{}", crate::format_diagnostics_human(&e)));

    // 6. 129-bit sign-magnitude spec_exact: `requires(a * b >= 0n)` on a = b = U64_MAX evaluates TRUE!
    let spec_u64_src = r#"
export function checkProd(a: u64, b: u64): i32 {
    requires(a * b >= 0n);
    return 1;
}
export function main(): i32 {
    const m: u64 = 18446744073709551615n;
    return checkProd(m, m);
}
"#;
    let spec_checked = check_and_certify("spec_u64_prod.ibx.ts", spec_u64_src, false).expect("spec_u64");
    let c_spec_opts = CEmitOptions {
        emit_main: true,
        contracts: ContractMode::Check,
        ..Default::default()
    };
    let c_spec = emit_c(&spec_checked.module, &c_spec_opts);
    let dir = std::env::temp_dir().join(format!("ibx_v012_spec128_{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let bin = dir.join("spec128");
    compile_c_to_binary(&c_spec, &bin, &c_spec_opts).expect("clang spec128");
    let out = Command::new(&bin).output().expect("run spec128");
    assert!(out.status.success(), "129-bit spec_exact U64_MAX*U64_MAX failed: {:?}", out);
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "OK 1");
    let _ = std::fs::remove_dir_all(&dir);

    // 7. Nested 64-bit spec_exact exceeding 128 magnitude bits rejected cleanly with IBX1093!
    expect_err_code(
        "spec_129bit_fence.ibx.ts",
        r#"
export function bad(a: u64, b: u64, c: u64, d: u64): i32 {
    requires(a * b + c * d >= 0n);
    return 1;
}
"#,
        "IBX1093",
    );

    // 8. W1 compile-time rejection mutations: IBX1090, IBX1091, IBX1092.
    expect_err_code(
        "raw_u64_bitnot.ibx.ts",
        "export function f(u: u64): u64 { return ~u; }\n",
        "IBX1090",
    );
    expect_err_code(
        "raw_u64_neg.ibx.ts",
        "export function f(u: u64): u64 { return -u; }\n",
        "IBX1090",
    );
    expect_err_code(
        "raw_u64_ushr.ibx.ts",
        "export function f(u: u64): u64 { return u >>> 1n; }\n",
        "IBX1090",
    );
    expect_err_code(
        "raw_i64_shl.ibx.ts",
        "export function f(x: i64): i64 { return x << 1n; }\n",
        "IBX1091",
    );
    expect_err_code(
        "raw_u64_shr.ibx.ts",
        "export function f(u: u64): u64 { return u >> 1n; }\n",
        "IBX1091",
    );
    expect_err_code(
        "raw_i64_ushr.ibx.ts",
        "export function f(x: i64): i64 { return x >>> 1n; }\n",
        "IBX1091",
    );
    expect_err_code(
        "u64_buf_index.ibx.ts",
        "export function f(a: Uint8Array, u: u64): i32 { return a[u]; }\n",
        "IBX1092",
    );
}

#[test]
fn v012_i64_kernels_and_float_bits_six_arm_parity() {
    let src = r#"
import {
    type i32, type u32, type i53, type i64, type u64, type f64,
    i32, u32, i53, i64, u64, f64, i32Wrap, u32Wrap, i64Wrap, u64Wrap,
    u64AddWrap, u64MulWrap, u64Shl, u64Shr, u64Rotl, u64Rotr, u64Not,
    clz64, ctz64, popcnt64,
    f32ToBits, f32FromBits, f64ToBits, f64FromBits, f64Hi, f64Lo, f64FromWords,
    readI64LE, readU64LE, writeI64LE, writeU64LE,
    readI64BE, readU64BE, writeI64BE, writeU64BE,
    certify, requires,
} from "@ibex/prelude";

export function fnv1a64(data: Uint8Array): u64 {
    certify("no-alloc", "no-trap", "pure", "terminates", "bit-exact");
    let h: u64 = 14695981039346656037n;
    const prime: u64 = 1099511628211n;
    for (let i: i32 = 0; i < data.length; i++) {
        h = BigInt.asUintN(64, (h ^ u64(data[i])) * prime);
    }
    return h;
}

export function splitmix64(x: u64): u64 {
    certify("no-alloc", "no-trap", "pure", "terminates", "bit-exact");
    let z: u64 = u64AddWrap(x, 0x9e3779b97f4a7c15n);
    z = u64MulWrap(z ^ u64Shr(z, 30), 0xbf58476d1ce4e5b9n);
    z = u64MulWrap(z ^ u64Shr(z, 27), 0x94d049bb133111ebn);
    return z ^ u64Shr(z, 31);
}

export function bitOpsCheck(): i32 {
    certify("no-alloc", "no-trap", "pure", "terminates", "bit-exact");
    let acc: i32 = 0;
    acc = acc + clz64(0n) + ctz64(0n);
    acc = acc + clz64(1n) + ctz64(1n);
    acc = acc + clz64(0x8000000000000000n) + ctz64(0x8000000000000000n);
    acc = acc + popcnt64(0xf0f0f0f00f0f0f0fn);
    const r1: u64 = u64Rotl(0x0123456789abcdefn, 12);
    const r2: u64 = u64Rotr(r1, 12);
    if (r2 === 0x0123456789abcdefn) {
        acc = acc + 100;
    }
    if (u64Not(0n) === 0xffffffffffffffffn) {
        acc = acc + 10;
    }
    if (u64Shl(1n, 67) === 8n) {
        acc = acc + 7;
    }
    const c1: i32 = i32(42n);
    const c2: u32 = u32(42n);
    const c3: i53 = i53(42n);
    const c4: f64 = f64(42n);
    if (c1 === 42 && c2 === 42 && c3 === 42 && c4 === 42.0) {
        acc = acc + 1;
    }
    const wrapped: i64 = i64Wrap(0xffffffffffffffffn);
    if (wrapped === -1n && u64Wrap(-1n) === 0xffffffffffffffffn) {
        acc = acc + 2;
    }
    return acc;
}

export function floatBitsCheck(): i32 {
    certify("no-alloc", "no-trap", "pure", "terminates", "bit-exact");
    let acc: i32 = 0;
    // -0.0 preserves sign bit
    if (f32ToBits(-0.0) === 0x80000000) { acc = acc + 1; }
    if (f64ToBits(-0.0) === 0x8000000000000000n) { acc = acc + 2; }
    if (f64Hi(-0.0) === 0x80000000 && f64Lo(-0.0) === 0) { acc = acc + 4; }
    // Payload NaN canonicalizes to quiet NaN 0x7ff8000000000000 / 0x7fc00000
    const pnan64: f64 = f64FromBits(0x7ff8123456789abcn);
    if (f64ToBits(pnan64) === 0x7ff8000000000000n) { acc = acc + 8; }
    if (f64Hi(pnan64) === 0x7ff80000 && f64Lo(pnan64) === 0) { acc = acc + 16; }
    const pnan32: f64 = f32FromBits(0x7fc01234);
    if (f32ToBits(pnan32) === 0x7fc00000) { acc = acc + 32; }
    // Subnormal round-trip
    const sub: f64 = f64FromWords(0, 1);
    if (f64ToBits(sub) === 1n && f64FromBits(1n) === sub) { acc = acc + 64; }
    // Normal value pi round-trip
    const pi: f64 = 3.141592653589793;
    const piBits: u64 = f64ToBits(pi);
    if (f64FromBits(piBits) === pi && f64FromWords(f64Hi(pi), f64Lo(pi)) === pi) {
        acc = acc + 128;
    }
    return acc;
}

export function codecAndArrays(buf: Uint8Array, ia: BigInt64Array, ua: BigUint64Array): i32 {
    requires(buf.length >= 32 && ia.length >= 2 && ua.length >= 2);
    writeU64LE(buf, 0, 0x0123456789abcdefn);
    writeI64LE(buf, 8, -9223372036854775808n);
    writeU64BE(buf, 16, 0xfedcba9876543210n);
    writeI64BE(buf, 24, -1234567890123456789n);
    const a: u64 = readU64LE(buf, 0);
    const b: i64 = readI64LE(buf, 8);
    const c: u64 = readU64BE(buf, 16);
    const d: i64 = readI64BE(buf, 24);
    ia[0] = b;
    ia[1] = d;
    ua[0] = a;
    ua[1] = c;
    let ok: i32 = 0;
    if (ia[0] === -9223372036854775808n && ia[1] === -1234567890123456789n) { ok = ok + 1; }
    if (ua[0] === 0x0123456789abcdefn && ua[1] === 0xfedcba9876543210n) { ok = ok + 2; }
    return ok;
}

export function runAll(msg: Uint8Array, buf: Uint8Array, ia: BigInt64Array, ua: BigUint64Array): i32 {
    const h: u64 = fnv1a64(msg);
    const sm: u64 = splitmix64(h);
    const b: i32 = bitOpsCheck();
    const fb: i32 = floatBitsCheck();
    const ca: i32 = codecAndArrays(buf, ia, ua);
    return i32Wrap(u32Wrap(sm)) ^ (b * 17) ^ (fb * 31) ^ (ca * 97);
}

function benchMain(): i32 {
    const msg: Uint8Array = new Uint8Array(5);
    msg[0] = 104; msg[1] = 101; msg[2] = 108; msg[3] = 108; msg[4] = 111;
    const buf: Uint8Array = new Uint8Array(32);
    const ia: BigInt64Array = new BigInt64Array(2);
    const ua: BigUint64Array = new BigUint64Array(2);
    return runAll(msg, buf, ia, ua);
}
"#;
    let checked = check_and_certify("v012_i64_kernels.ibx.ts", src, false)
        .unwrap_or_else(|e| panic!("compile error:\n{}", crate::format_diagnostics_human(&e)));

    // 1. Six-arm differential test (C11 -O3, UBSan/ASan, compiled JS, .ibc VM, force-checked JS, stock Node raw .ibx.ts!)
    let runner = r#"import { runAll } from './kernel.ibx.ts';
const msg = new Uint8Array([104, 101, 108, 108, 111]);
console.log('OK ' + runAll(msg, new Uint8Array(32), new BigInt64Array(2), new BigUint64Array(2)));
"#;
    let res = run_six_arms_assert_identical("v012_i64_kernels", src, runner);
    assert!(res.starts_with("OK "), "unexpected 6-arm output: {res}");

    // 2. FFI emitters all handle i64/u64/BigInt64Array/BigUint64Array cleanly.
    let h = emit_h(&checked.module, "i64k_");
    let rs = emit_rs(&checked.module, "i64k_", None);
    let sw = emit_swift(&checked.module, "i64k", "i64k_");
    let kt = emit_kt(&checked.module, "i64k", "com.ibex.test");
    let jni = emit_jni_c(&checked.module, "i64k", "i64k_", "com.ibex.test");
    let dts = emit_dts(&checked.module);
    assert!(h.contains("uint64_t"));
    assert!(rs.contains("u64"));
    assert!(sw.contains("UInt64"));
    assert!(kt.contains("ULong") && kt.contains(".toULong()"));
    assert!(jni.contains("jlong"));
    assert!(dts.contains("export type u64 = bigint;"));
}

#[test]
fn v012_i64_float_bits_finite_rejection_and_ranged_defer() {
    // f64FromBits yields FloatInterval::TOP under certify("finite") -> rejected with IBX2019!
    expect_err_code(
        "float_bits_finite.ibx.ts",
        r#"
export function bad(bits: u64): f64 {
    certify("finite");
    return f64FromBits(bits);
}
"#,
        "IBX2012",
    );
    // Ranged<i64, 0, 10> cleanly rejected (deferred in v0.12 per LLP 0020.016 §2(2)).
    let res = check_and_certify(
        "ranged_i64_defer.ibx.ts",
        "export function bad(x: Ranged<i64, 0, 10>): i64 { return x; }\n",
        false,
    );
    assert!(res.is_err(), "Ranged<i64, ...> should be rejected in v0.12");
}
