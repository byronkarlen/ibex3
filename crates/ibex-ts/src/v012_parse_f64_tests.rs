//! Comprehensive W1 verification & torture suite for `LLP 0020.011`:
//! zero-libc shortest-round-trip `parseF64` (Eisel-Lemire + 768-digit exact decimal fallback).

use std::process::Command;

use crate::fuzz_diff::run_six_arms_assert_identical;
use crate::{
    CEmitOptions, ContractMode, check_and_certify, compile_c_to_binary, emit_c,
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

#[test]
fn v012_parse_f64_torture_vectors_and_sticky_six_arm_parity() {
    // Compute exact decimal representation of 5^1075 (752 digits) = 2^-1075 * 10^1075.
    let mut digs = vec![1u8];
    for _ in 0..1075 {
        let mut carry = 0u32;
        for d in &mut digs {
            let v = (*d as u32) * 5 + carry;
            *d = (v % 10) as u8;
            carry = v / 10;
        }
        while carry > 0 {
            digs.push((carry % 10) as u8);
            carry /= 10;
        }
    }
    let pow5_1075: String = digs.iter().rev().map(|&d| (b'0' + d) as char).collect();
    assert_eq!(pow5_1075.len(), 752);
    // Exact subnormal midpoint 2^-1075 = 0.<pow5_1075>e-323 -> rounds to even 0.0 (bits 0).
    let sub_mid_zero = format!("0.{pow5_1075}e-323");
    // 2^-1075 + sticky '1' at digit 769 (past 768) -> rounds UP to 2^-1074 (bits 1).
    let sub_mid_sticky = format!("0.{pow5_1075}00000000000000001e-323");

    let src = format!(
        r#"
import {{
    type i32, type u64, type f64, type In, type BytesView, type ParseF64Result,
    u64, bytes, parseF64, f64ToBits, certify, requires, decreases,
}} from "@ibex/prelude";

export function checkOne(s: BytesView): u64 {{
    certify("no-alloc", "bounds-eliminated", "no-trap", "pure", "terminates", "bit-exact");
    const r: ParseF64Result = parseF64(s, 0, s.length);
    if (!r.ok) return 0xdeadbeef00000000n | u64(r.next);
    return f64ToBits(r.value);
}}

export function checkNext(s: BytesView): i32 {{
    certify("no-alloc", "bounds-eliminated", "no-trap", "pure", "terminates", "bit-exact");
    const r: ParseF64Result = parseF64(s, 0, s.length);
    return r.ok ? r.next : ((0 - ((r.next + 1) | 0)) | 0);
}}

export function sumCsv(buf: In<Uint8Array>, start: i32, end: i32): f64 {{
    certify("no-alloc", "bounds-eliminated", "no-trap", "pure", "terminates", "bit-exact");
    requires(0 <= start && start <= end && end <= buf.length);
    let pos: i32 = start;
    let acc: f64 = 0.0;
    while (pos < end) {{
        decreases(end - pos);
        const r: ParseF64Result = parseF64(buf, pos, end);
        if (!r.ok || r.next <= pos) break;
        acc = acc + r.value;
        pos = r.next;
        if (pos < end && buf[pos] === 44) {{
            pos = (pos + 1) | 0;
        }}
    }}
    return acc;
}}

function benchMain(): i32 {{
    // Halfway ties & boundaries
    const b1: u64 = checkOne(bytes("9007199254740993"));
    const b2: u64 = checkOne(bytes("9007199254740995"));
    const b3: u64 = checkOne(bytes("4503599627370497.5"));
    const b4: u64 = checkOne(bytes("1.00000000000000011102230246251565404236316680908203125"));
    const b5: u64 = checkOne(bytes("1.000000000000000111022302462515654042363166809082031251"));
    const b6: u64 = checkOne(bytes("{sub_mid_zero}"));
    const b7: u64 = checkOne(bytes("{sub_mid_sticky}"));
    const b8: u64 = checkOne(bytes("1234567890123456789e-340"));
    const b9: u64 = checkOne(bytes("0e99999999999999"));
    const b10: u64 = checkOne(bytes("-0e99999999999999"));
    const b11: u64 = checkOne(bytes("-1e-400"));
    const b12: u64 = checkOne(bytes("1.7976931348623157e308"));
    const b13: u64 = checkOne(bytes("1.7976931348623159e308"));
    const b14: u64 = checkOne(bytes("-1e400"));

    // Backtracking & grammar edge cases
    const n1: i32 = checkNext(bytes("1e"));
    const n2: i32 = checkNext(bytes("1.5e+"));
    const n3: i32 = checkNext(bytes("2E-x"));
    const n4: i32 = checkNext(bytes(".5"));
    const n5: i32 = checkNext(bytes("1."));
    const n6: i32 = checkNext(bytes("+"));
    const n7: i32 = checkNext(bytes("."));
    const n8: i32 = checkNext(bytes(".e5"));
    const n9: i32 = checkNext(bytes(" 1.0"));
    const n10: i32 = checkNext(bytes("NaN"));
    const n11: i32 = checkNext(bytes("Infinity"));

    if (b1 !== 0x4340000000000000n) return 1;
    if (b2 !== 0x4340000000000002n) return 2;
    if (b3 !== 0x4330000000000002n) return 3;
    if (b4 !== 0x3ff0000000000000n) return 4;
    if (b5 !== 0x3ff0000000000001n) return 5;
    if (b6 !== 0x0000000000000000n) return 6;
    if (b7 !== 0x0000000000000001n) return 7;
    if (b8 !== 0x0000000000000019n) return 8;
    if (b9 !== 0x0000000000000000n) return 9;
    if (b10 !== 0x8000000000000000n) return 10;
    if (b11 !== 0x8000000000000000n) return 11;
    if (b12 !== 0x7fefffffffffffffn) return 12;
    if (b13 !== 0x7ff0000000000000n) return 13;
    if (b14 !== 0xfff0000000000000n) return 14;
    if (n1 !== 1 || n2 !== 3 || n3 !== 1 || n4 !== 2 || n5 !== 2) return 15;
    if (n6 !== -1 || n7 !== -1 || n8 !== -1 || n9 !== -1 || n10 !== -1 || n11 !== -1) return 16;

    // 1M-digit exponent cancellation in BOTH directions
    const big1 = new Uint8Array(1000012);
    big1[0] = 48; big1[1] = 46; // "0."
    for (let i: i32 = 2; i < 1000003; i++) big1[i] = 48;
    big1[1000003] = 49; // "1"
    big1[1000004] = 101; // "e"
    big1[1000005] = 49; big1[1000006] = 48; big1[1000007] = 48;
    big1[1000008] = 48; big1[1000009] = 48; big1[1000010] = 48; big1[1000011] = 50; // "1000002"
    const rc1 = parseF64(big1, 0, big1.length);
    if (!rc1.ok || f64ToBits(rc1.value) !== 0x3ff0000000000000n) return 17;

    const big2 = new Uint8Array(1000011);
    big2[0] = 49; // "1"
    for (let i: i32 = 1; i < 1000002; i++) big2[i] = 48;
    big2[1000002] = 101; big2[1000003] = 45; // "e-"
    big2[1000004] = 49; big2[1000005] = 48; big2[1000006] = 48;
    big2[1000007] = 48; big2[1000008] = 48; big2[1000009] = 48; big2[1000010] = 49; // "1000001"
    const rc2 = parseF64(big2, 0, big2.length);
    if (!rc2.ok || f64ToBits(rc2.value) !== 0x3ff0000000000000n) return 18;

    const csv = new Uint8Array(15);
    // "1.5,-2.25,10.75"
    const s = bytes("1.5,-2.25,10.75");
    for (let i: i32 = 0; i < 15; i++) csv[i] = s[i];
    const sum = sumCsv(csv, 0, 15);
    if (f64ToBits(sum) !== 0x4024000000000000n) return 19; // 10.0

    return 42;
}}
"#
    );

    // Check zero-libc embedded C11 hygiene on a pure no-alloc exported module using `parseF64`!
    let pure_embed_src = r#"
import { type f64, type BytesView, parseF64, certify } from "@ibex/prelude";
export function parseOnly(s: BytesView): f64 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "pure", "terminates", "bit-exact");
    return parseF64(s, 0, s.length).value;
}
"#;
    let checked = check_and_certify("parse_f64_embed.ibx.ts", pure_embed_src, false).unwrap_or_else(|e| {
        panic!("parseF64 embed failed:\n{}", crate::format_diagnostics_human(&e))
    });
    let c_embed = emit_c(
        &checked.module,
        &CEmitOptions {
            emit_main: false,
            contracts: ContractMode::Erase,
            ..Default::default()
        },
    );
    assert!(!c_embed.contains("<stdio.h>"), "embed parseF64 C11 must not include <stdio.h>");
    assert!(!c_embed.contains("<stdlib.h>"), "embed parseF64 C11 must not include <stdlib.h>");
    assert!(!c_embed.contains("<locale.h>"), "embed parseF64 C11 must not include <locale.h>");
    assert!(!c_embed.contains("strtod"), "embed parseF64 C11 must not call strtod");

    let runner = format!(
        r#"import {{ checkOne, checkNext, sumCsv }} from './kernel.ibx.ts';
const enc = (s) => new TextEncoder().encode(s);
const tests = [
  ["9007199254740993", 0x4340000000000000n],
  ["9007199254740995", 0x4340000000000002n],
  ["4503599627370497.5", 0x4330000000000002n],
  ["1.00000000000000011102230246251565404236316680908203125", 0x3ff0000000000000n],
  ["1.000000000000000111022302462515654042363166809082031251", 0x3ff0000000000001n],
  ["{sub_mid_zero}", 0x0000000000000000n],
  ["{sub_mid_sticky}", 0x0000000000000001n],
  ["1234567890123456789e-340", 0x0000000000000019n],
  ["0e99999999999999", 0x0000000000000000n],
  ["-0e99999999999999", 0x8000000000000000n],
  ["-1e-400", 0x8000000000000000n],
  ["1.7976931348623157e308", 0x7fefffffffffffffn],
  ["1.7976931348623159e308", 0x7ff0000000000000n],
  ["-1e400", 0xfff0000000000000n],
  ["0." + "0".repeat(1000001) + "1e1000002", 0x3ff0000000000000n],
  ["1" + "0".repeat(1000001) + "e-1000001", 0x3ff0000000000000n],
];
for (const [s, want] of tests) {{
  const got = checkOne(enc(s));
  if (got !== want) throw new Error(s + ": got " + got.toString(16) + " want " + want.toString(16));
}}
const csv = enc("1.5,-2.25,10.75");
if (sumCsv(csv, 0, csv.length) !== 10.0) throw new Error("csv");
if (checkNext(enc("1.5e+")) !== 3 || checkNext(enc(".e5")) !== -1) throw new Error("next");
console.log("OK 42");
"#
    );
    let out = run_six_arms_assert_identical("v012_parse_f64_torture", &src, &runner);
    assert_eq!(out.trim(), "OK 42", "unexpected output: {out}");
}

#[test]
fn v012_parse_f64_10000_roundtrip_write_f64_dec() {
    let src = r#"
import {
    type i32, type u64, type f64,
    u64MulWrap, u64AddWrap, u64Shr,
    f64FromBits, f64ToBits, writeF64Dec, parseF64,
} from "@ibex/prelude";

function benchMain(): i32 {
    const buf = new Uint8Array(32);
    let state: u64 = 0x9e3779b97f4a7c15n;
    for (let i: i32 = 0; i < 10000; i++) {
        // SplitMix64 step -> full 64-bit IEEE-754 bit pattern space (normals, subnormals, extremes).
        state = u64AddWrap(state, 0x9e3779b97f4a7c15n);
        let z: u64 = state;
        z = u64MulWrap(z ^ u64Shr(z, 30), 0xbf58476d1ce4e5b9n);
        z = u64MulWrap(z ^ u64Shr(z, 27), 0x94d049bb133111ebn);
        z = z ^ u64Shr(z, 31);
        const exp: u64 = u64Shr(z, 52) & 0x7ffn;
        if (exp === 0x7ffn) {
            // Skip NaN/Inf; test finite normals & subnormals.
            z = z & 0x800fffffffffffffn;
        }
        // Normalize -0.0 to +0.0 since ECMA-262 writeF64Dec(-0.0) emits "0".
        if (z === 0x8000000000000000n) {
            z = 0n;
        }
        const orig: f64 = f64FromBits(z);
        const n: i32 = writeF64Dec(buf, 0, orig);
        const r = parseF64(buf, 0, n);
        if (!r.ok || r.next !== n || f64ToBits(r.value) !== z) {
            return (i + 1) | 0;
        }
    }
    return 0;
}
"#;
    let checked = check_and_certify("parse_f64_rt10k.ibx.ts", src, false).unwrap_or_else(|e| {
        panic!("10k roundtrip check failed:\n{}", crate::format_diagnostics_human(&e))
    });
    let opts = CEmitOptions {
        emit_main: true,
        contracts: ContractMode::Erase,
        ..Default::default()
    };
    let c_src = emit_c(&checked.module, &opts);
    let tmp = std::env::temp_dir().join(format!("ibx_pf64_rt10k_{}", std::process::id()));
    compile_c_to_binary(&c_src, &tmp, &opts).expect("compile 10k roundtrip C11");
    let out = Command::new(&tmp).output().expect("run 10k roundtrip");
    let _ = std::fs::remove_file(&tmp);
    assert!(
        out.status.success(),
        "10,000-sample writeF64Dec -> parseF64 roundtrip failed (exit {:?}):\nstdout: {}\nstderr: {}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

#[test]
fn v012_parse_f64_w1_soundness_and_traps() {
    // W1.1: Out<Uint8Array> rejected with IBX1044!
    expect_err_code(
        "w1_parse_f64_out_buf.ibx.ts",
        r#"
import { type Out, parseF64 } from "@ibex/prelude";
export function bad(out: Out<Uint8Array>): number {
    return parseF64(out, 0, out.length).value;
}
"#,
        "IBX1044",
    );

    // W1.2: Removing `r.next <= pos` guard breaks `decreases(end - pos)` -> fails `terminates` (`IBX2007`)!
    expect_err_code(
        "w1_parse_f64_missing_progress.ibx.ts",
        r#"
import { type i32, type f64, type In, parseF64, certify, requires, decreases } from "@ibex/prelude";
export function badLoop(buf: In<Uint8Array>, start: i32, end: i32): f64 {
    certify("terminates");
    requires(0 <= start && start <= end && end <= buf.length);
    let pos: i32 = start;
    let acc: f64 = 0.0;
    while (pos < end) {
        decreases(end - pos);
        const r = parseF64(buf, pos, end);
        if (!r.ok) break;
        acc = acc + r.value;
        pos = r.next;
    }
    return acc;
}
"#,
        "IBX2007",
    );

    // W1.3: Out-of-bounds `start`/`end` traps IBX_TRAP_BOUNDS (code 1)!
    let oob_src = r#"
import { type i32, bytes, parseF64 } from "@ibex/prelude";
function benchMain(): i32 {
    const b = bytes("1.25");
    return parseF64(b, 0, 10).next;
}
"#;
    let checked = check_and_certify("w1_parse_f64_oob.ibx.ts", oob_src, false).expect("check");
    let opts = CEmitOptions {
        emit_main: true,
        contracts: ContractMode::Erase,
        ..Default::default()
    };
    let c_src = emit_c(&checked.module, &opts);
    let tmp = std::env::temp_dir().join(format!("ibx_pf64_oob_{}", std::process::id()));
    compile_c_to_binary(&c_src, &tmp, &opts).expect("compile OOB C11");
    let out = Command::new(&tmp).output().expect("run OOB");
    let _ = std::fs::remove_file(&tmp);
    assert!(!out.status.success(), "OOB parseF64 must trap");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("ibex-ts trap (1):") && stderr.contains("parseF64 slice out of bounds"),
        "expected IBX_TRAP_BOUNDS (1) for OOB parseF64, got stderr: {stderr}"
    );
}
