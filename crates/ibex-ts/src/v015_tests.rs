//! LLP 0020.019 (v0.15.0) verification:
//! - Pillar 1A: Sealed `ConstTable` concrete `[min, max]` element-range facts (including under
//!   `--contracts erase`), global-initializer mutation rejection (`IBX1040`), `export const`
//!   rejection (`IBX1154`), and concrete call-site `requires(forall(...))` discharge for reusable
//!   `@ibex/std/dfa` runners,
//! - Pillar 1B: Compact base64 binary `ConstTable` JS / `.ibc` lowering (zero intermediate boxed Array),
//! - Pillar 1C: Fenced `bit-exact` post-monomorphization `comptime*Table` + `assertTableRange`
//!   (`IBX1150`/`IBX1151`/`IBX1152`) + 100% builder dead-code pruning under `PruneRoots::EntryAll`,
//! - Pillar 2: Generic `T` in immutable `FixedArray<T, N>` + `fixedArrayWith` across all 7 arms,
//! - Pillar 3: Executable `maxOut(out, expr)` (`IBX1153`), 7-arm parity, `--spec-lock`, and exported
//!   C11 `.h` / Rust `.rs` / TS `.d.ts` / JS / Wasm `.mjs` sizing helpers,
//! - Pillar 4: Pure certified zero-allocation `@ibex/std/crypto` (16-word rolling SHA-256, HMAC-SHA256,
//!   `ctBytesEqRange`, hex, Base64/Base64url — NIST FIPS 180-4 / RFC 4231 / RFC 4648 vectors) and
//!   `@ibex/std/dfa`,
//! - Pillar 5: Table-driven ROM `matchBytes` (`> 128` up to `4,096` keys), `// @origin` diagnostic
//!   provenance, and an oracle-validated untrusted spec-to-`.ibx.ts` reference generator proof
//!   (including a seeded semantic-but-memory-safe mutation demonstrating the safety-vs-semantic TCB).

use std::path::PathBuf;
use std::process::Command;

use crate::fuzz_diff::run_seven_arms_assert_identical;
use crate::ir::ContractMode;
use crate::{
    CEmitOptions, JsEmitOptions, check_and_certify, check_and_certify_path,
    check_theorem_lock, compile_c_to_binary, compile_to_ibc, emit_c, emit_dts, emit_h, emit_js,
    emit_rs, emit_wasm_c, emit_wasm_dts, emit_wasm_mjs, format_diagnostics_human,
    format_diagnostics_json, prepare_wasm_module, scan_wasm_transcendentals, ModuleTheoremLock,
    WasmEmitOptions,
};
use ibex_vm::{Vm, VmConfig};

fn tmp_v015_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("ibx_v015_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).expect("mkdir");
    d
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

/// Run Arms 1–6 (+ freestanding Wasm C11 / Arm 7 when wasm32 toolchain is available) on a multi-file
/// `.ibx.ts` entry path importing `@ibex/std/*` and assert bit-identical stdout across every arm!
fn run_linked_all_arms_assert_identical(
    tag: &str,
    entry_path: &std::path::Path,
    raw_src: &str,
    wasm_runner_js: Option<&str>,
) -> String {
    let checked = check_and_certify_path(entry_path, false).unwrap_or_else(|e| {
        panic!("{tag} check_and_certify_path failed:\n{}", format_diagnostics_human(&e));
    });
    let dir = tmp_v015_dir(&format!("arms_{tag}"));

    // Arm 1: Shipping C11 (`-O3`)
    let c_opts = CEmitOptions {
        emit_main: true,
        ..Default::default()
    };
    let c_src = emit_c(&checked.module, &c_opts);
    let bin_ship = dir.join("ship");
    compile_c_to_binary(&c_src, &bin_ship, &c_opts).expect("compile shipping C11");
    let out_ship = Command::new(&bin_ship).output().expect("run ship");
    assert!(
        out_ship.status.success(),
        "{tag} Arm 1 C11 failed:\n{}",
        String::from_utf8_lossy(&out_ship.stderr)
    );
    let s_ship = String::from_utf8_lossy(&out_ship.stdout).trim().to_owned();

    // Arm 2: ASan + UBSan C11
    let ubsan_opts = CEmitOptions {
        emit_main: true,
        ubsan: true,
        ..Default::default()
    };
    let bin_ubsan = dir.join("ubsan");
    compile_c_to_binary(&c_src, &bin_ubsan, &ubsan_opts).expect("compile ubsan C11");
    let out_ubsan = Command::new(&bin_ubsan).output().expect("run ubsan");
    assert!(
        out_ubsan.status.success(),
        "{tag} Arm 2 UBSan/ASan failed:\n{}",
        String::from_utf8_lossy(&out_ubsan.stderr)
    );
    assert_eq!(
        s_ship,
        String::from_utf8_lossy(&out_ubsan.stdout).trim(),
        "{tag}: Arm 1 vs Arm 2 mismatch!"
    );

    // Arm 3: Compiled JS on Node
    let js_src = emit_js(
        &checked.module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: true,
            ..Default::default()
        },
    );
    let js_path = dir.join("arm3.mjs");
    std::fs::write(&js_path, &js_src).unwrap();
    let out_js = Command::new("node").arg(&js_path).output().expect("run arm3");
    assert!(
        out_js.status.success(),
        "{tag} Arm 3 JS failed:\n{}",
        String::from_utf8_lossy(&out_js.stderr)
    );
    assert_eq!(
        s_ship,
        String::from_utf8_lossy(&out_js.stdout).trim(),
        "{tag}: Arm 1 vs Arm 3 mismatch!"
    );

    // Arm 4: `.ibc` bytecode on `ibex-vm`
    let ibc = compile_to_ibc(&checked.module, false)
        .unwrap_or_else(|e| panic!("{tag} compile_to_ibc failed: {e}"));
    let mut vm = Vm::new(VmConfig::default()).expect("vm init");
    vm.run_module(ibc).expect("run ibc");
    let entry = vm.get_global("benchMain");
    let val = vm
        .call_value(entry, ibex_value::Value::UNDEFINED, &[])
        .unwrap_or_else(|e| panic!("{tag} Arm 4 ibc runtime err: {}", vm.format_value(e)));
    let s_ibc = format!("OK {}", vm.format_value(val));
    assert_eq!(s_ship, s_ibc, "{tag}: Arm 1 vs Arm 4 (.ibc) mismatch!");

    // Arm 5: Force-checked JS oracle
    let js_chk = emit_js(
        &checked.module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: true,
            force_checked_bounds: true,
            ..Default::default()
        },
    );
    let js_chk_path = dir.join("arm5.mjs");
    std::fs::write(&js_chk_path, &js_chk).unwrap();
    let out_chk = Command::new("node").arg(&js_chk_path).output().expect("run arm5");
    assert!(
        out_chk.status.success(),
        "{tag} Arm 5 force-checked JS failed:\n{}",
        String::from_utf8_lossy(&out_chk.stderr)
    );
    assert_eq!(
        s_ship,
        String::from_utf8_lossy(&out_chk.stdout).trim(),
        "{tag}: Arm 1 vs Arm 5 mismatch!"
    );

    // Arm 6: Stock Node executing the exact raw `.ibx.ts` source via native type-stripping!
    assert!(
        Command::new("node")
            .arg(repo_root().join("scripts/build-std.mjs"))
            .arg("--out")
            .arg(dir.join("node_modules/@ibex/std"))
            .status()
            .expect("build-std")
            .success()
    );
    let pre_dir = dir.join("node_modules/@ibex/prelude");
    std::fs::create_dir_all(&pre_dir).unwrap();
    std::fs::write(pre_dir.join("index.mjs"), crate::IBEX_TS_PRELUDE_JS).unwrap();
    std::fs::write(
        pre_dir.join("package.json"),
        r#"{"name":"@ibex/prelude","type":"module","exports":{".":"./index.mjs"}}"#,
    )
    .unwrap();
    let exported_raw = if raw_src.contains("export function benchMain") {
        raw_src.to_owned()
    } else {
        raw_src.replace("function benchMain(): i32 {", "export function benchMain(): i32 {")
    };
    std::fs::write(dir.join("entry.mts"), exported_raw).unwrap();
    std::fs::write(
        dir.join("run_arm6.mjs"),
        "import { benchMain } from './entry.mts'; console.log('OK ' + benchMain());\n",
    )
    .unwrap();
    let out_raw = Command::new("node")
        .arg("--experimental-strip-types")
        .arg(dir.join("run_arm6.mjs"))
        .output()
        .expect("run arm6");
    assert!(
        out_raw.status.success(),
        "{tag} Arm 6 Stock Node failed:\n{}",
        String::from_utf8_lossy(&out_raw.stderr)
    );
    assert_eq!(
        s_ship,
        String::from_utf8_lossy(&out_raw.stdout).trim(),
        "{tag}: Arm 1 vs Arm 6 (Stock Node) mismatch!"
    );

    // Arm 7: Freestanding Wasm C11 verification + live `.wasm` run when wasm32 toolchain is present
    let prepared = prepare_wasm_module(&checked.module, &WasmEmitOptions::default())
        .expect("prepare wasm");
    let _wasm_c = emit_wasm_c(&prepared, &WasmEmitOptions::default());
    if let Some(wjs) = wasm_runner_js
        && crate::WasmToolchain::probe().is_some()
    {
        crate::compile_wasm_module(
            &checked.module,
            &dir.join("kernel.wasm"),
            &WasmEmitOptions::default(),
        )
        .expect("compile wasm");
        std::fs::write(dir.join("run_wasm.mjs"), wjs).unwrap();
        let out_w = Command::new("node")
            .current_dir(&dir)
            .arg("run_wasm.mjs")
            .output()
            .expect("run arm7");
        assert!(
            out_w.status.success(),
            "{tag} Arm 7 Wasm failed:\n{}",
            String::from_utf8_lossy(&out_w.stderr)
        );
        assert_eq!(
            s_ship,
            String::from_utf8_lossy(&out_w.stdout).trim(),
            "{tag}: Arm 1 vs Arm 7 (.wasm) mismatch!"
        );
    }

    let _ = std::fs::remove_dir_all(&dir);
    s_ship
}

#[test]
fn v015_std_crypto_and_dfa_certify_and_nist_rfc_7arm_parity() {
    // 1. Both new embedded stdlib modules certify cleanly with ZERO heap/TypedArray/BigInt allocations in JS!
    for (name, src) in [
        ("dfa.ibx.ts", crate::std_embed::STD_DFA),
        ("crypto.ibx.ts", crate::std_embed::STD_CRYPTO),
    ] {
        let checked = check_and_certify(name, src, true).unwrap_or_else(|e| {
            panic!("Embedded stdlib `{name}` failed certification:\n{}", format_diagnostics_human(&e));
        });
        let js = emit_js(
            &checked.module,
            &JsEmitOptions {
                contracts: ContractMode::Erase,
                ..Default::default()
            },
        );
        assert!(
            !js.contains("BigInt(") && !js.contains("BigUint64Array"),
            "Zero-GC stdlib `{name}` must not emit BigInt in JS:\n{js}"
        );
        if name == "crypto.ibx.ts" {
            // Astra #4: SHA-256 / HMAC-SHA256 must NOT allocate `new Uint32Array(64)` scratch in JS!
            assert!(
                !js.contains("new Uint32Array(64)"),
                "`@ibex/std/crypto` must use rolling 16-word scalar SHA-256 with zero JS scratch array:\n{js}"
            );
            // Pillar 1B: Large `HEX_DEC`/`B64_*_DEC`/`SHA256_K` tables MUST use compact base64 encoding!
            assert!(
                js.contains("__ibxB64U32(") && js.contains("__ibxB64I32("),
                "Large ConstTables (> 64B) must use compact base64 encoding in JS:\n{js}"
            );
        }
    }

    // 2. Verify official NIST FIPS 180-4 SHA-256, RFC 4231 HMAC-SHA256, RFC 4648 Hex & Base64/Base64url
    //    vectors bit-for-bit across all 7 arms (including Stock Node raw `.ibx.ts` & `.ibc`!).
    let dir = tmp_v015_dir("crypto_vectors");
    let entry = dir.join("crypto_bench.ibx.ts");
    let src = r#"
import { certify, bytes, type InOut, type i32, type u32 } from "@ibex/prelude";
import {
    sha256,
    hmacSha256,
    ctBytesEqRange,
    hexEncode,
    hexDecode,
    base64Encode,
    base64UrlEncode,
    base64Decode,
    base64UrlDecode,
} from "@ibex/std/crypto";

function copySlice(dst: InOut<Uint8Array>, s: StrSlice): void {
    const n: i32 = s.length < dst.length ? s.length : dst.length;
    for (let i: i32 = 0; i < n; i++) {
        dst[i] = s[i];
    }
}

export function runCryptoVectors(
    digest: InOut<Uint8Array>,
    hexOut: InOut<Uint8Array>,
    decBuf: InOut<Uint8Array>,
    b64Out: InOut<Uint8Array>,
    scratchA: InOut<Uint8Array>,
    scratchB: InOut<Uint8Array>,
): i32 {
    if (
        digest.length < 32
        || hexOut.length < 64
        || decBuf.length < 64
        || b64Out.length < 64
        || scratchA.length < 131
        || scratchB.length < 64
    ) {
        return 0;
    }
    let ok: i32 = 1;

    // NIST FIPS 180-4 vector 1: SHA-256("") = e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
    if (sha256(scratchA.subarray(0, 0), digest, 0) !== 32) ok = 0;
    if (hexEncode(digest, 0, 32, hexOut, 0) !== 64) ok = 0;
    copySlice(scratchB, bytes("e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"));
    if (!ctBytesEqRange(hexOut, 0, scratchB, 0, 64)) ok = 0;

    // NIST FIPS 180-4 vector 2: SHA-256("abc") = ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
    copySlice(scratchA, bytes("abc"));
    if (sha256(scratchA.subarray(0, 3), digest, 0) !== 32) ok = 0;
    if (hexEncode(digest, 0, 32, hexOut, 0) !== 64) ok = 0;
    copySlice(scratchB, bytes("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"));
    if (!ctBytesEqRange(hexOut, 0, scratchB, 0, 64)) ok = 0;

    // NIST FIPS 180-4 vector 3 (two-block 56-byte boundary):
    // SHA-256("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")
    // = 248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1
    copySlice(scratchA, bytes("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"));
    if (sha256(scratchA.subarray(0, 56), digest, 0) !== 32) ok = 0;
    if (hexEncode(digest, 0, 32, hexOut, 0) !== 64) ok = 0;
    copySlice(scratchB, bytes("248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"));
    if (!ctBytesEqRange(hexOut, 0, scratchB, 0, 64)) ok = 0;

    // RFC 4231 Test Case 2: HMAC-SHA256(key="Jefe", data="what do ya want for nothing?")
    // = 5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843
    copySlice(scratchA, bytes("Jefe"));
    copySlice(scratchB, bytes("what do ya want for nothing?"));
    if (hmacSha256(scratchA, 0, 4, scratchB, 0, 28, digest, 0) !== 32) ok = 0;
    if (hexEncode(digest, 0, 32, hexOut, 0) !== 64) ok = 0;
    copySlice(scratchB, bytes("5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"));
    if (!ctBytesEqRange(hexOut, 0, scratchB, 0, 64)) ok = 0;

    // RFC 4231 Test Case 6 (long key > 64 bytes: 131 x 0xaa):
    // = 60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54
    for (let i: i32 = 0; i < 131; i++) scratchA[i] = 0xaa;
    copySlice(scratchB, bytes("Test Using Larger Than Block-Size Key - Hash Key First"));
    if (hmacSha256(scratchA, 0, 131, scratchB, 0, 54, digest, 0) !== 32) ok = 0;
    if (hexEncode(digest, 0, 32, hexOut, 0) !== 64) ok = 0;
    copySlice(scratchB, bytes("60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"));
    if (!ctBytesEqRange(hexOut, 0, scratchB, 0, 64)) ok = 0;

    // Hex round-trip + Base64 / Base64url RFC 4648 vectors
    if (hexDecode(hexOut, 0, 64, decBuf, 0) !== 32) ok = 0;
    if (!ctBytesEqRange(decBuf, 0, digest, 0, 32)) ok = 0;

    copySlice(scratchA, bytes("abcdb"));
    const b64Len: i32 = base64Encode(scratchA, 0, 5, b64Out, 0); // "abcdb" -> "YWJjZGI=" (8 bytes)
    if (b64Len !== 8) ok = 0;
    const b64DecLen: i32 = base64Decode(b64Out, 0, b64Len, decBuf, 0);
    if (b64DecLen !== 5) ok = 0;
    if (!ctBytesEqRange(decBuf, 0, scratchA, 0, 5)) ok = 0;

    // Base64url round-trip over raw 32-byte digest (exercises `-` and `_` chars, unpadded = 43 bytes)
    const uLen: i32 = base64UrlEncode(digest, 0, 32, b64Out, 0);
    if (uLen !== 43) ok = 0;
    const uDecLen: i32 = base64UrlDecode(b64Out, 0, uLen, decBuf, 0);
    if (uDecLen !== 32) ok = 0;
    if (!ctBytesEqRange(decBuf, 0, digest, 0, 32)) ok = 0;

    return ok;
}

function benchMain(): i32 {
    const digest = new Uint8Array(32);
    const hexOut = new Uint8Array(64);
    const decBuf = new Uint8Array(64);
    const b64Out = new Uint8Array(64);
    const scratchA = new Uint8Array(131);
    const scratchB = new Uint8Array(64);
    return runCryptoVectors(digest, hexOut, decBuf, b64Out, scratchA, scratchB);
}
"#;
    let crypto_src = src.replace("type InOut, type i32", "type InOut, type StrSlice, type i32");
    std::fs::write(&entry, &crypto_src).unwrap();
    let wasm_crypto = r#"
import fs from "node:fs";
import { instantiate } from "./kernel.wasm.mjs";
const mod = new WebAssembly.Module(fs.readFileSync(new URL("./kernel.wasm", import.meta.url)));
const inst = await instantiate(mod);
console.log("OK " + inst.runCryptoVectors(new Uint8Array(32), new Uint8Array(64), new Uint8Array(64), new Uint8Array(64), new Uint8Array(131), new Uint8Array(64)));
"#;
    let res = run_linked_all_arms_assert_identical(
        "v015_crypto_vectors",
        &entry,
        &crypto_src,
        Some(wasm_crypto),
    );
    assert_eq!(res.trim(), "OK 1", "All NIST/RFC crypto vectors must pass identically across all arms");
}

#[test]
fn v015_sealed_const_table_comptime_dfa_zero_check_erase_and_negatives() {
    // 1. Inline `comptimeI32Table` + `assertTableRange` + reusable `@ibex/std/dfa` runner:
    //    - Builder code is 100% pruned from emitted C11, Wasm, and Compiled JS!
    //    - Call-site concrete `forall` discharge clears `unchecked_depends_on_requires = false`
    //      on `dfaMatch`, eliminating 100% of runtime bounds checks even under `--contracts erase`!
    //    - 7-arm bit-exact parity including Stock Node executing `comptimeI32Table` live!
    let dir = tmp_v015_dir("comptime_dfa");
    let entry = dir.join("slug_dfa.ibx.ts");
    let src = r#"
import {
    assertTableRange,
    bytes,
    certify,
    comptimeI32Table,
    comptimeU8Table,
    type Out,
    type StrSlice,
    type i32,
} from "@ibex/prelude";
import { dfaInitDead, dfaMatch, dfaSetByte, dfaSetRange } from "@ibex/std/dfa";

// State 0: start -> [a-z0-9] -> state 1 (accept)
// State 1: [a-z0-9] -> state 1 (accept), '-' -> state 2 (non-accept)
// State 2: [a-z0-9] -> state 1 (accept)  (forbids leading/trailing/double '-')
function fillSlugDfa(out: Out<Int32Array>): void {
    dfaInitDead(out);
    dfaSetRange(out, 0, 97, 122, 1);
    dfaSetRange(out, 0, 48, 57, 1);
    dfaSetRange(out, 1, 97, 122, 1);
    dfaSetRange(out, 1, 48, 57, 1);
    dfaSetByte(out, 1, 45, 2);
    dfaSetRange(out, 2, 97, 122, 1);
    dfaSetRange(out, 2, 48, 57, 1);
}

const SLUG_TRANS = assertTableRange(comptimeI32Table(3 * 256, fillSlugDfa), -1, 2);
const SLUG_ACCEPT = assertTableRange(
    comptimeU8Table(3, (out: Out<Uint8Array>) => {
        out[0] = 0;
        out[1] = 1;
        out[2] = 0;
    }),
    0,
    1,
);

export function isValidSlug(s: StrSlice): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    return dfaMatch(SLUG_TRANS, SLUG_ACCEPT, 3, s);
}

// Direct global ConstTable indexing also gets concrete `[min, max]` range facts unconditionally!
export function directDfaStep(state: i32, b: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (state < 0 || state >= 3 || b < 0 || b >= 256) return 0;
    const next: i32 = SLUG_TRANS[state * 256 + b];
    if (next < 0) return 0;
    return SLUG_ACCEPT[next];
}

export function benchMain(): i32 {
    const a: i32 = isValidSlug(bytes("expo-ibex-3"));
    const b: i32 = isValidSlug(bytes("-bad"));
    const c: i32 = isValidSlug(bytes("bad-"));
    const d: i32 = isValidSlug(bytes("bad--slug"));
    const e: i32 = isValidSlug(bytes("BadUpper"));
    const f: i32 = directDfaStep(0, 97); // 'a' -> state 1 -> accept 1
    return a * 100000 + b * 10000 + c * 1000 + d * 100 + e * 10 + f;
}
"#;
    std::fs::write(&entry, src).unwrap();
    let checked = check_and_certify_path(&entry, true).unwrap_or_else(|e| {
        panic!("comptime DFA kernel failed certification:\n{}", format_diagnostics_human(&e));
    });

    // Verify 100% of comptime-only builder code was pruned (Neon #2)!
    assert!(
        !checked.module.functions.iter().any(|f| f.name.contains("fillSlugDfa") || f.name.contains("dfaInitDead")),
        "comptime-only builder functions MUST be dead-pruned even under EntryAll!"
    );

    // Verify Fable #4: imported `dfaMatch` cleared `unchecked_depends_on_requires = false`!
    let dfa_fn = checked
        .module
        .functions
        .iter()
        .find(|f| f.name.ends_with("dfaMatch"))
        .expect("dfaMatch present");
    assert!(
        !dfa_fn.unchecked_depends_on_requires,
        "dfaMatch called solely with sealed ConstTable MUST clear unchecked_depends_on_requires!"
    );

    // Verify C11 under `--contracts erase` has ZERO bounds traps in `dfaMatch` & `directDfaStep`!
    let c_erase = emit_c(
        &checked.module,
        &CEmitOptions {
            contracts: ContractMode::Erase,
            ..Default::default()
        },
    );
    assert!(
        !c_erase.contains("fillSlugDfa") && !c_erase.contains("dfaInitDead"),
        "C11 output must contain zero comptime builder code"
    );
    let c_erase_user = c_erase
        .split("#endif /* IBX_KERNEL_H */")
        .nth(1)
        .expect("IBX_KERNEL_H marker");
    assert!(
        !c_erase_user.contains("IBX_TRAP_BOUNDS"),
        "Zero-check sealed ConstTable DFA must emit ZERO bounds traps even under --contracts erase:\n{c_erase_user}"
    );

    // Verify freestanding 0-import Wasm C11 compiles cleanly too!
    let prepared = prepare_wasm_module(&checked.module, &WasmEmitOptions::default())
        .expect("wasm prepare");
    let trans = scan_wasm_transcendentals(&prepared);
    assert!(!trans.any(), "pure DFA kernel needs 0 Wasm imports");
    let wasm_c = emit_wasm_c(&prepared, &WasmEmitOptions::default());
    assert!(!wasm_c.contains("fillSlugDfa"));

    // Verify all-arm bit-exact parity (`a=1, b=0, c=0, d=0, e=0, f=1 => 100001`), including Stock Node
    // running live `comptimeI32Table` + `.ibc` decoding base64 ConstTable ROM!
    let wasm_dfa = r#"
import fs from "node:fs";
import { instantiate } from "./kernel.wasm.mjs";
const mod = new WebAssembly.Module(fs.readFileSync(new URL("./kernel.wasm", import.meta.url)));
const inst = await instantiate(mod);
console.log("OK " + inst.benchMain());
"#;
    let out = run_linked_all_arms_assert_identical(
        "v015_comptime_dfa",
        &entry,
        src,
        Some(wasm_dfa),
    );
    assert_eq!(out.trim(), "OK 100001");

    // 2. Negative & W1 Soundness Tests!
    // (a) `export const` on ConstTable rejected with IBX1154 (Grok #1).
    let err_exp = check_and_certify(
        "exp_tbl.ibx.ts",
        r#"
import { i32Table, type i32 } from "@ibex/prelude";
export const LEAKED = i32Table([0, 1, 2]);
export function f(): i32 { return LEAKED[0]; }
"#,
        false,
    )
    .expect_err("export const ConstTable must fail IBX1154");
    assert!(err_exp.iter().any(|d| d.code == "IBX1154"), "{err_exp:?}");

    // (b) Global initializer mutating ConstTable rejected with IBX1040 (Astra #1).
    let err_init_mut = check_and_certify(
        "init_mut.ibx.ts",
        r#"
import { i32Table, type InOut, type i32 } from "@ibex/prelude";
function evil(a: InOut<Int32Array>): i32 { a[0] = 9999; return 0; }
const TBL = i32Table([0, 1, 2]);
const TRIGGER: i32 = evil(TBL);
export function f(): i32 { return TBL[0] + TRIGGER; }
"#,
        false,
    )
    .expect_err("global initializer mutating ConstTable must fail IBX1040");
    assert!(err_init_mut.iter().any(|d| d.code == "IBX1040"), "{err_init_mut:?}");

    // (c) Non-bit-exact Math.sin inside comptimeF64Table rejected with IBX1152 (5/5 panel catch!).
    let err_sin = check_and_certify(
        "bad_sin.ibx.ts",
        r#"
import { comptimeF64Table, f64, type Out, type i32 } from "@ibex/prelude";
function fillSin(out: Out<Float64Array>): void {
    for (let i: i32 = 0; i < out.length; i++) out[i] = Math.sin(f64(i));
}
const SIN = comptimeF64Table(16, fillSin);
export function f(i: i32): f64 { return i >= 0 && i < 16 ? SIN[i] : 0.0; }
"#,
        false,
    )
    .expect_err("Math.sin in comptime builder must fail IBX1152");
    assert!(err_sin.iter().any(|d| d.code == "IBX1152"), "{err_sin:?}");

    // (d) `assertTableRange` violation fails cleanly at compile time with IBX1151!
    let err_range = check_and_certify(
        "bad_range.ibx.ts",
        r#"
import { assertTableRange, comptimeI32Table, type Out, type i32 } from "@ibex/prelude";
const BAD = assertTableRange(
    comptimeI32Table(4, (out: Out<Int32Array>) => { out[0] = 0; out[1] = 1; out[2] = 99; out[3] = 0; }),
    0,
    3,
);
export function f(): i32 { return BAD[0]; }
"#,
        false,
    )
    .expect_err("out-of-range table element must fail IBX1151");
    assert!(err_range.iter().any(|d| d.code == "IBX1151"), "{err_range:?}");

    // (e) Infinite loop inside comptime builder hits deterministic fuel cap IBX1150!
    let err_fuel = check_and_certify(
        "bad_fuel.ibx.ts",
        r#"
import { comptimeI32Table, type Out, type i32 } from "@ibex/prelude";
const INF = comptimeI32Table(4, (out: Out<Int32Array>) => {
    let i: i32 = 0;
    while (i >= 0) { out[0] = i; }
});
export function f(): i32 { return INF[0]; }
"#,
        false,
    )
    .expect_err("infinite loop in comptime must fail IBX1150");
    assert!(err_fuel.iter().any(|d| d.code == "IBX1150"), "{err_fuel:?}");

    // (f) W1 mutation: out-of-range table value MUST fail `bounds-eliminated` on direct indexing!
    let err_w1 = check_and_certify(
        "w1_oob.ibx.ts",
        r#"
import { certify, i32Table, u8Table, type i32 } from "@ibex/prelude";
const BAD_TRANS = i32Table([0, 1, 5, 0]);
const ACCEPT = u8Table([0, 1, 0]);
export function step(i: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap");
    if (i < 0 || i >= 4) return 0;
    const nxt: i32 = BAD_TRANS[i];
    return ACCEPT[nxt];
}
"#,
        true,
    );
    assert!(err_w1.is_err(), "Table with entry 5 indexing 3-element ACCEPT must refuse bounds-eliminated/no-trap!");
}

#[test]
fn v015_generic_fixed_array_with_and_max_out_ffi_helpers() {
    // 1. Generic `FixedArray<T, N>` in generic POD aliases & generic functions + `fixedArrayWith`
    //    (7-arm parity + `no-trap` discharge when index proved in `0..N`!).
    let gen_src = r#"
import {
    certify,
    fixedArray,
    fixedArrayWith,
    type FixedArray,
    type Value,
    type i32,
} from "@ibex/prelude";

type Bucket<T> = Value<{
    readonly count: i32;
    readonly items: FixedArray<T, 4>;
}>;

function setSlot<T>(arr: FixedArray<T, 4>, idx: i32, val: T): FixedArray<T, 4> {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (idx < 0 || idx >= 4) {
        return arr;
    }
    return fixedArrayWith(arr, idx, val);
}

function pushBucket<T>(b: Bucket<T>, val: T): Bucket<T> {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (b.count < 0 || b.count >= 4) {
        return b;
    }
    return {
        count: (b.count + 1) | 0,
        items: setSlot(b.items, b.count, val),
    };
}

export function benchMain(): i32 {
    let b: Bucket<i32> = { count: 0, items: fixedArray<i32, 4>(4, 0) };
    b = pushBucket(b, 10);
    b = pushBucket(b, 20);
    b = pushBucket(b, 30);
    return b.count * 1000 + b.items[0] + b.items[1] + b.items[2];
}
"#;
    let checked_gen = check_and_certify("gen_fixed.ibx.ts", gen_src, true).unwrap_or_else(|e| {
        panic!("Generic FixedArray + fixedArrayWith failed:\n{}", format_diagnostics_human(&e));
    });
    assert!(checked_gen.report.certified_ok);
    let arm6_gen = r#"
import { benchMain } from "./kernel.ibx.ts";
console.log("OK " + benchMain());
"#;
    let wasm_gen = r#"
import fs from "node:fs";
import { instantiate } from "./kernel.wasm.mjs";
const mod = new WebAssembly.Module(fs.readFileSync(new URL("./kernel.wasm", import.meta.url)));
const inst = await instantiate(mod);
console.log("OK " + inst.benchMain());
"#;
    let out = run_seven_arms_assert_identical(
        "v015_gen_fixed",
        gen_src,
        arm6_gen,
        wasm_gen,
    );
    assert_eq!(out.trim(), "OK 3060");

    // Negative: instantiating `Bucket<StrSlice>` must reject with IBX1006 (buffer view forbidden in FixedArray).
    let err_view = check_and_certify(
        "bad_fixed_view.ibx.ts",
        r#"
import { bytes, fixedArray, type FixedArray, type StrSlice, type i32 } from "@ibex/prelude";
function mk<T>(v: T): FixedArray<T, 2> { return fixedArray<T, 2>(2, v); }
export function f(): i32 { const a = mk<StrSlice>(bytes("hi")); return a.length; }
"#,
        false,
    )
    .expect_err("FixedArray<StrSlice, 2> must fail IBX1006");
    assert!(err_view.iter().any(|d| d.code == "IBX1006"), "{err_view:?}");

    // 2. Executable `maxOut(out, expr)` — single source of truth for Farkas `no-trap`, `--spec-lock`,
    //    7-arm parity, and exported C11 / Rust / TS / JS / Wasm sizing helpers!
    let max_out_src = r#"
import {
    bytes,
    certify,
    jsonFmt,
    maxOut,
    requires,
    type Out,
    type StrSlice,
    type i32,
} from "@ibex/prelude";

export function formatEventJson(
    out: Out<Uint8Array>,
    channel: StrSlice,
    off: i32,
    code: i32,
): i32 {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    requires(off >= 0);
    maxOut(out, off + 6 * channel.length + 48);
    let pos: i32 = off;
    pos = jsonFmt(out, pos)`{"ch":${channel},"code":${code}}`;
    return pos;
}

function benchMain(): i32 {
    const out = new Uint8Array(128);
    return formatEventJson(out, bytes("prod"), 4, 200);
}
"#;
    let checked_mo = check_and_certify("max_out.ibx.ts", max_out_src, true).unwrap_or_else(|e| {
        panic!("maxOut kernel failed:\n{}", format_diagnostics_human(&e));
    });
    assert!(
        checked_mo.module.functions[0].unchecked_depends_on_requires,
        "maxOut MUST set unchecked_depends_on_requires so --contracts erase remains fail-closed!"
    );

    // Check all 5 exported FFI sizing helpers!
    let h = emit_h(&checked_mo.module, "ev_");
    assert!(
        h.contains("static inline uint64_t ev_formatEventJson_max_out(")
            && h.contains("UINT64_C(48)")
            && h.contains("UINT64_C(6) * (uint64_t)channel_len"),
        "C11 header missing max_out helper:\n{h}"
    );
    let rs = emit_rs(&checked_mo.module, "ev_", None);
    assert!(
        rs.contains("pub const fn format_event_json_max_out(")
            && rs.contains("-> u64")
            && rs.contains("48u64"),
        "Rust wrapper missing max_out helper:\n{rs}"
    );
    let dts = emit_dts(&checked_mo.module);
    assert!(
        dts.contains("export declare function formatEventJson_max_out("),
        "TS .d.ts missing max_out helper:\n{dts}"
    );
    let js_esm = emit_js(
        &checked_mo.module,
        &JsEmitOptions {
            esm_exports: true,
            ..Default::default()
        },
    );
    assert!(
        js_esm.contains("export function formatEventJson_max_out("),
        "Compiled JS missing max_out helper:\n{js_esm}"
    );
    let wasm_mjs = emit_wasm_mjs(
        &checked_mo.module,
        "ev_",
        scan_wasm_transcendentals(&checked_mo.module),
    );
    let wasm_dts = emit_wasm_dts(&checked_mo.module);
    assert!(wasm_mjs.contains("function formatEventJson_max_out("));
    assert!(wasm_dts.contains("formatEventJson_max_out("));

    // Verify `--spec-lock` catches changing `maxOut`!
    let lock = ModuleTheoremLock::from_checked(&checked_mo);
    let weakened = max_out_src.replace(
        "maxOut(out, off + 6 * channel.length + 48);",
        "maxOut(out, off + 6 * channel.length + 96);",
    );
    let checked_weak = check_and_certify("max_out.ibx.ts", &weakened, true).unwrap();
    let weak_lock = ModuleTheoremLock::from_checked(&checked_weak);
    let lock_rep = check_theorem_lock(&lock, &weak_lock);
    assert!(
        !lock_rep.ok,
        "Strengthening precondition / changing maxOut bound MUST trigger --spec-lock violation!"
    );

    // Verify 7-arm execution parity (`4 + len('{"ch":"prod","code":200}') = 4 + 24 = 28`).
    let arm6_mo = r#"
import { bytes } from "@ibex/prelude";
import { formatEventJson } from "./kernel.ibx.ts";
console.log("OK " + formatEventJson(new Uint8Array(128), bytes("prod"), 4, 200));
"#;
    let wasm_mo = r#"
import fs from "node:fs";
import { instantiate } from "./kernel.wasm.mjs";
const mod = new WebAssembly.Module(fs.readFileSync(new URL("./kernel.wasm", import.meta.url)));
const inst = await instantiate(mod);
const ch = new TextEncoder().encode("prod");
const cap = inst.formatEventJson_max_out(ch.length, 4);
if (cap !== 4 + 6 * 4 + 48) throw new Error("unexpected max_out: " + cap);
console.log("OK " + inst.formatEventJson(new Uint8Array(cap), ch, 4, 200));
"#;
    let mo_out = run_seven_arms_assert_identical(
        "v015_max_out",
        max_out_src,
        arm6_mo,
        wasm_mo,
    );
    assert_eq!(mo_out.trim(), "OK 28");

    // Negative: non-affine `maxOut` bound rejected with IBX1153!
    let err_non_affine = check_and_certify(
        "bad_max_out.ibx.ts",
        r#"
import { maxOut, type Out, type i32 } from "@ibex/prelude";
export function f(out: Out<Uint8Array>, n: i32): i32 {
    maxOut(out, n * n + 10);
    return 0;
}
"#,
        false,
    )
    .expect_err("nonlinear maxOut must fail IBX1153");
    assert!(err_non_affine.iter().any(|d| d.code == "IBX1153"), "{err_non_affine:?}");
}

#[test]
fn v015_large_rom_match_bytes_origin_provenance_and_oracle_spec_generator() {
    // 1. Untrusted build-time Route + Regex + JSON Schema Spec -> `.ibx.ts` Generator!
    //    Includes 200 static routes (triggering table-driven ROM `matchBytesRange` > 128 keys!),
    //    inline `comptimeI32Table` slug DFA via `@ibex/std/dfa`, `maxOut`, `jsonFmt`, and `// @origin`!
    struct RouteSpec {
        path: String,
        role: i32, // 0 = public, 1 = member, 2 = admin
    }
    let mut specs: Vec<RouteSpec> = Vec::with_capacity(200);
    for i in 0..200 {
        specs.push(RouteSpec {
            path: format!("/v1/resource-{i:03}"),
            role: i % 3,
        });
    }

    // Independent spec oracle (functional ground truth).
    let oracle_eval = |route: &str, slug: &str, user_role: i32| -> i32 {
        let valid_slug = !slug.is_empty()
            && !slug.starts_with('-')
            && !slug.ends_with('-')
            && !slug.contains("--")
            && slug
                .bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-');
        if !valid_slug {
            return -2;
        }
        let Some(pos) = specs.iter().position(|r| r.path == route) else {
            return -1;
        };
        if user_role >= specs[pos].role {
            pos as i32
        } else {
            -3
        }
    };

    // Untrusted generator emitting ordinary `.ibx.ts` with `// @origin` provenance.
    let generate_ibx = |inject_safety_bug: bool, inject_semantic_bug: bool| -> String {
        let route_lits: Vec<String> = specs.iter().map(|r| format!("\"{}\"", r.path)).collect();
        let role_lits: Vec<String> = specs.iter().map(|r| r.role.to_string()).collect();
        let auth_check = if inject_semantic_bug {
            // Seeded semantic-but-memory-safe bug: always allows access!
            "if (true) { return rid; }"
        } else {
            "if (userRole >= ROUTE_ROLES[rid]) { return rid; }"
        };
        let fmt_line = if inject_safety_bug {
            // Seeded safety bug: JSON injection hole inside quotes under an `@origin` tag!
            "// @origin api.schema.json#/responses/decision\n    pos = jsonFmt(out, pos)`{\"route\":\"${route}\",\"id\":${rid}}`;"
        } else {
            "// @origin api.schema.json#/responses/decision\n    pos = jsonFmt(out, pos)`{\"route\":${route},\"id\":${rid}}`;"
        };
        format!(
            r#"
import {{
    assertTableRange,
    bytes,
    certify,
    comptimeI32Table,
    comptimeU8Table,
    i32Table,
    jsonFmt,
    matchBytes,
    maxOut,
    type Out,
    type StrSlice,
    type i32,
}} from "@ibex/prelude";
import {{ dfaInitDead, dfaMatch, dfaSetByte, dfaSetRange }} from "@ibex/std/dfa";

const ROUTES = [{routes}] as const;
const ROUTE_ROLES = assertTableRange(i32Table([{roles}]), 0, 2);

function fillSlugDfa(out: Out<Int32Array>): void {{
    dfaInitDead(out);
    dfaSetRange(out, 0, 97, 122, 1);
    dfaSetRange(out, 0, 48, 57, 1);
    dfaSetRange(out, 1, 97, 122, 1);
    dfaSetRange(out, 1, 48, 57, 1);
    dfaSetByte(out, 1, 45, 2);
    dfaSetRange(out, 2, 97, 122, 1);
    dfaSetRange(out, 2, 48, 57, 1);
}}

const SLUG_TRANS = assertTableRange(comptimeI32Table(3 * 256, fillSlugDfa), -1, 2);
const SLUG_ACCEPT = assertTableRange(
    comptimeU8Table(3, (out: Out<Uint8Array>) => {{ out[0] = 0; out[1] = 1; out[2] = 0; }}),
    0,
    1,
);

// @origin api.schema.json#/routes/authorize
export function authorizeRoute(route: StrSlice, slug: StrSlice, userRole: i32): i32 {{
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (dfaMatch(SLUG_TRANS, SLUG_ACCEPT, 3, slug) === 0) return -2;
    const rid: i32 = matchBytes(route, ROUTES);
    if (rid < 0) return -1;
    {auth_check}
    return -3;
}}

export function formatDecision(out: Out<Uint8Array>, route: StrSlice, rid: i32): i32 {{
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    maxOut(out, 6 * route.length + 32);
    let pos: i32 = 0;
    {fmt_line}
    return pos;
}}

function benchMain(): i32 {{
    const r0: i32 = authorizeRoute(bytes("/v1/resource-000"), bytes("good-1"), 0);
    const r1: i32 = authorizeRoute(bytes("/v1/resource-199"), bytes("good-1"), 1);
    const r2: i32 = authorizeRoute(bytes("/v1/resource-002"), bytes("good-1"), 1); // needs role 2 -> -3
    const r3: i32 = authorizeRoute(bytes("/v1/resource-000"), bytes("bad--slug"), 2); // invalid slug -> -2
    const r4: i32 = authorizeRoute(bytes("/v1/missing"), bytes("good-1"), 2); // missing -> -1
    const out = new Uint8Array(256);
    const n: i32 = formatDecision(out, bytes("/v1/resource-199"), r1);
    return (r0 + 10) * 100000 + (r1 + 10) * 1000 + (r2 + 10) * 100 + (r3 + 10) * 10 + (r4 + 10) + n;
}}
"#,
            routes = route_lits.join(", "),
            roles = role_lits.join(", "),
            auth_check = auth_check,
            fmt_line = fmt_line,
        )
    };

    // (a) Healthy generated kernel certifies cleanly, compiles to tiny `.ibc`, and matches oracle on all 7 arms!
    let dir = tmp_v015_dir("spec_gen");
    let gen_path = dir.join("generated_api.ibx.ts");
    let healthy_src = generate_ibx(false, false);
    std::fs::write(&gen_path, &healthy_src).unwrap();
    let checked = check_and_certify_path(&gen_path, true).unwrap_or_else(|e| {
        panic!("Generated 200-route kernel failed certification:\n{}", format_diagnostics_human(&e));
    });

    // Verify ROM table-driven matchBytes keeps `.ibc` small and uses compact base64 ROM!
    let js = emit_js(&checked.module, &JsEmitOptions::default());
    assert!(
        js.len() < 40_000,
        "200-key ROM matchBytes JS must stay tiny (O(1) code + base64 ROM), got {} bytes",
        js.len()
    );
    let ibc = compile_to_ibc(&checked.module, true).expect("compile_to_ibc");
    assert!(!ibc.is_empty());

    // Verify independent oracle agrees with all 7 arms!
    let exp_r0 = oracle_eval("/v1/resource-000", "good-1", 0);
    let exp_r1 = oracle_eval("/v1/resource-199", "good-1", 1);
    let exp_r2 = oracle_eval("/v1/resource-002", "good-1", 1);
    let exp_r3 = oracle_eval("/v1/resource-000", "bad--slug", 2);
    let exp_r4 = oracle_eval("/v1/missing", "good-1", 2);
    let exp_n = format!("{{\"route\":\"/v1/resource-199\",\"id\":{exp_r1}}}").len() as i32;
    let expected = (exp_r0 + 10) * 100000
        + (exp_r1 + 10) * 1000
        + (exp_r2 + 10) * 100
        + (exp_r3 + 10) * 10
        + (exp_r4 + 10)
        + exp_n;

    let wasm_spec = r#"
import fs from "node:fs";
import { instantiate } from "./kernel.wasm.mjs";
const mod = new WebAssembly.Module(fs.readFileSync(new URL("./kernel.wasm", import.meta.url)));
const inst = await instantiate(mod);
const te = new TextEncoder();
const r0 = inst.authorizeRoute(te.encode("/v1/resource-000"), te.encode("good-1"), 0);
const r1 = inst.authorizeRoute(te.encode("/v1/resource-199"), te.encode("good-1"), 1);
const r2 = inst.authorizeRoute(te.encode("/v1/resource-002"), te.encode("good-1"), 1);
const r3 = inst.authorizeRoute(te.encode("/v1/resource-000"), te.encode("bad--slug"), 2);
const r4 = inst.authorizeRoute(te.encode("/v1/missing"), te.encode("good-1"), 2);
const routeBytes = te.encode("/v1/resource-199");
const cap = inst.formatDecision_max_out(routeBytes.length);
const n = inst.formatDecision(new Uint8Array(cap), routeBytes, r1);
console.log("OK " + ((r0 + 10) * 100000 + (r1 + 10) * 1000 + (r2 + 10) * 100 + (r3 + 10) * 10 + (r4 + 10) + n));
"#;
    let res = run_linked_all_arms_assert_identical(
        "v015_spec_gen_200",
        &gen_path,
        &healthy_src,
        Some(wasm_spec),
    );
    assert_eq!(res.trim(), format!("OK {expected}"));

    // (b) Seeded safety bug (`jsonFmt` hole inside quotes) is rejected by certifier AND attributed
    //     to exact `// @origin api.schema.json#/responses/decision` in human + JSON diagnostics!
    let buggy_safety_path = dir.join("generated_safety_bug.ibx.ts");
    std::fs::write(&buggy_safety_path, generate_ibx(true, false)).unwrap();
    let diags = check_and_certify_path(&buggy_safety_path, true)
        .expect_err("JSON injection hole in generated kernel must fail IBX1143");
    assert!(diags.iter().any(|d| d.code == "IBX1143"));
    let d1143 = diags.iter().find(|d| d.code == "IBX1143").unwrap();
    assert_eq!(
        d1143.origin.as_deref(),
        Some("api.schema.json#/responses/decision"),
        "Diagnostic must carry `// @origin` provenance: {d1143:?}"
    );
    let human = format_diagnostics_human(&diags);
    let json = format_diagnostics_json(&diags);
    assert!(human.contains("origin: api.schema.json#/responses/decision"));
    assert!(json.contains("\"origin\":\"api.schema.json#/responses/decision\""));

    // (c) Seeded semantic-but-memory-safe bug (RBAC always allows): certifies cleanly (proving safety
    //     TCB != semantic TCB per LLP 0020.019 §1.1), and IS caught by independent spec oracle!
    let buggy_sem_path = dir.join("generated_semantic_bug.ibx.ts");
    let sem_src = generate_ibx(false, true);
    std::fs::write(&buggy_sem_path, &sem_src).unwrap();
    let _checked_sem = check_and_certify_path(&buggy_sem_path, true)
        .expect("memory-safe semantic bug certifies cleanly (safety-only TCB)");
    let sem_res = run_linked_all_arms_assert_identical(
        "v015_sem_bug",
        &buggy_sem_path,
        &sem_src,
        Some(wasm_spec),
    );
    assert_ne!(
        sem_res.trim(),
        format!("OK {expected}"),
        "Independent spec oracle MUST catch semantic-but-memory-safe RBAC mutation!"
    );
}
