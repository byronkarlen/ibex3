//! LLP 0020.015 companion tests: fuel-safe quantifiers, hardened `bit-exact` FP pinning +
//! NaN-canonical float stores + `no-io` + `@ibex/std/hash` state/scalar hashers across arms,
//! and `realtime-audio` (`recursion-free`, post-codegen `-fstack-usage` `max-stack`, and
//! synchronous zero-alloc stateful `AudioWorkletProcessor`).

use std::path::{Path, PathBuf};
use std::process::Command;

use crate::{
    CEmitOptions, ContractMode, JsEmitOptions, WasmEmitOptions, WasmToolchain, check_and_certify,
    check_and_certify_path, compile_c_module_to_binary, compile_c_to_binary, compile_wasm_module,
    emit_audio_worklet_js, emit_c, emit_js, format_diagnostics_human,
};

fn tmp_v013_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("ibx_v013_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).expect("mkdir");
    d
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

#[test]
fn v013_quantifier_fuel_timeout_in_c11_and_wasm() {
    let dir = tmp_v013_dir("qfuel");
    let src = r#"
import { i32, requires, forall, type In } from "@ibex/prelude";

export function sumNonNeg(xs: In<Int32Array>): i32 {
    requires(forall(0, xs.length, (i) => xs[i] >= 0));
    let s: i32 = 0;
    for (let i: i32 = 0; i < xs.length; i++) {
        s = (s + xs[i]) | 0;
    }
    return s;
}
"#;
    let cm = check_and_certify("qfuel.ibx.ts", src, false).expect("check qfuel");

    // 1. Native C11 fueled call under ContractMode::Boundary: tiny fuel must trap IBX_TRAP_TIMEOUT (9u)!
    let c_lib = emit_c(
        &cm.module,
        &CEmitOptions {
            emit_main: false,
            contracts: ContractMode::Boundary,
            ..Default::default()
        },
    );
    let mut c_drv = c_lib;
    c_drv.push_str(
        r#"
#include <stdio.h>
int main(void) {
    static int32_t arr[10000];
    for (int i = 0; i < 10000; i++) arr[i] = 1;
    IbxBudget b_low = { 5u, 0u, NULL, NULL };
    int32_t res = 0;
    const char *msg = NULL;
    uint32_t st1 = ibx_fueled_sumNonNeg(arr, 10000u, &b_low, &res, &msg);
    IbxBudget b_ok = { 1000000u, 0u, NULL, NULL };
    uint32_t st2 = ibx_fueled_sumNonNeg(arr, 10000u, &b_ok, &res, &msg);
    printf("%u|%u|%d\n", st1, st2, res);
    return 0;
}
"#,
    );
    let bin = dir.join("qfuel_bin");
    compile_c_to_binary(&c_drv, &bin, &CEmitOptions::default()).expect("compile qfuel c11");
    let out = Command::new(&bin).output().expect("run qfuel c11");
    assert!(out.status.success());
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "9|0|10000");

    // 2. Freestanding `.wasm` fueled call under ContractMode::Boundary: tiny fuel throws Error (not RangeError)!
    if WasmToolchain::probe().is_some() {
        let wasm_path = dir.join("qfuel.wasm");
        compile_wasm_module(
            &cm.module,
            &wasm_path,
            &WasmEmitOptions {
                contracts: ContractMode::Boundary,
                ..Default::default()
            },
        )
        .expect("compile qfuel wasm");
        let js = r#"
import { instantiate } from './qfuel.wasm.mjs';
const m = await instantiate(new URL('./qfuel.wasm', import.meta.url));
const arr = new Int32Array(10000).fill(1);
let timedOut = false;
try {
  m.sumNonNegFueled(arr, 5);
} catch (e) {
  timedOut = (e instanceof Error) && !(e instanceof RangeError);
}
if (!timedOut) throw new Error('expected timeout on quantifier fuel=5');
const ok = m.sumNonNegFueled(arr, 1000000);
if (ok !== 10000) throw new Error('unexpected sum: ' + ok);
console.log('WASM_QFUEL_OK');
"#;
        std::fs::write(dir.join("run.mjs"), js).unwrap();
        let wout = Command::new("node")
            .current_dir(&dir)
            .arg("run.mjs")
            .output()
            .expect("run qfuel wasm");
        assert!(
            wout.status.success(),
            "wasm qfuel failed: {}",
            String::from_utf8_lossy(&wout.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&wout.stdout).trim(), "WASM_QFUEL_OK");
    }

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v013_rollback_profile_fpcr_pinning_and_state_hash_7arm() {
    let dir = tmp_v013_dir("rollback");

    // 1. W1 rejections under `rollback-deterministic`:
    //    - transcendental `Math.sin` -> IBX2006
    let e_sin = check_and_certify(
        "bad_sin.ibx.ts",
        r#"
export function badSin(x: f64): f64 {
    certify("rollback-deterministic");
    return Math.sin(x);
}
"#,
        false,
    )
    .unwrap_err();
    assert!(e_sin.iter().any(|d| d.code == "IBX2006"), "expected IBX2006: {e_sin:?}");

    //    - mutable top-level global -> IBX2009
    let e_glob = check_and_certify(
        "bad_glob.ibx.ts",
        r#"
let tick: i32 = 0;
export function badGlob(x: i32): i32 {
    certify("rollback-deterministic");
    tick = (tick + x) | 0;
    return tick;
}
"#,
        false,
    )
    .unwrap_err();
    assert!(e_glob.iter().any(|d| d.code == "IBX2009"), "expected IBX2009: {e_glob:?}");

    //    - ambient I/O (`console.log`) -> IBX2022 (`no-io`)
    let e_io = check_and_certify(
        "bad_io.ibx.ts",
        r#"
export function badIo(x: i32): i32 {
    certify("rollback-deterministic");
    console.log(x);
    return x;
}
"#,
        false,
    )
    .unwrap_err();
    assert!(e_io.iter().any(|d| d.code == "IBX2022"), "expected IBX2022: {e_io:?}");

    // 2. Valid stateful `rollback-deterministic` kernel: mutates InOut state, computes subnormal
    //    addition, writes canonical NaN into Float64Array/Float32Array, and hashes via `@ibex/std/hash`!
    let entry = dir.join("sim.ibx.ts");
    let src = r#"
import { certify, f32FromBits, i32, u32, u64, type InOut, type Out } from "@ibex/prelude";
import {
    hashMixBool,
    hashMixF32,
    hashMixF64,
    hashMixI32,
    hashMixU32,
    hashMixU64,
    stateHashF32,
    stateHashF64,
    stateHashI32,
    stateHashU32,
    stateHashU8,
} from "@ibex/std/hash";

export function stepSubnormal(state: InOut<Float64Array>): u64 {
    certify("rollback-deterministic");
    for (let i: i32 = 0; i < state.length; i++) {
        state[i] = state[i] + 5e-324;
    }
    return stateHashF64(state, 0n);
}

export function storeCanonNans(out64: Out<Float64Array>, out32: Out<Float32Array>, z: f64): void {
    certify("rollback-deterministic");
    if (out64.length >= 1) {
        out64[0] = z / z;
    }
    if (out32.length >= 1) {
        out32[0] = z / z;
    }
}

export function mixFields(a: f64, b: f64, c: i32, d: u32, flag: boolean, u: u64): u64 {
    certify("rollback-deterministic");
    let h: u64 = 0xcbf29ce484222325n;
    h = hashMixF64(h, a);
    h = hashMixF32(h, b);
    h = hashMixI32(h, c);
    h = hashMixU32(h, d);
    h = hashMixBool(h, flag);
    h = hashMixU64(h, u);
    return h;
}

export function hashAll(
    f64s: InOut<Float64Array>,
    f32s: InOut<Float32Array>,
    i32s: InOut<Int32Array>,
    u32s: InOut<Uint32Array>,
    u8s: InOut<Uint8Array>,
): u64 {
    certify("rollback-deterministic");
    let h: u64 = stateHashF64(f64s, 1n);
    h = stateHashF32(f32s, h);
    h = stateHashI32(i32s, h);
    h = stateHashU32(u32s, h);
    h = stateHashU8(u8s, h);
    return h;
}

export function checkNanHashCanonical(a: InOut<Float32Array>, b: InOut<Float32Array>): boolean {
    certify("rollback-deterministic");
    if (a.length >= 1 && b.length >= 1) {
        a[0] = f32FromBits(u32(0x7fc00001));
        b[0] = f32FromBits(u32(0x7ff01234));
    }
    return stateHashF32(a, 0n) === stateHashF32(b, 0n);
}
"#;
    std::fs::write(&entry, src).unwrap();
    let cm = check_and_certify_path(&entry, true).unwrap_or_else(|d| {
        panic!("rollback kernel failed certify:\n{}", format_diagnostics_human(&d))
    });

    // 3. Hardware FP-pinning + canonical-NaN store W1 test on C11 (-O3):
    //    dirty host FPCR/MXCSR with FTZ=1 BEFORE call, assert subnormal computes bit pattern 2,
    //    caller's FTZ bit is restored, and `storeCanonNans(0.0)` writes exact 0x7ff8... / 0x7fc0...!
    let c_lib = emit_c(
        &cm.module,
        &CEmitOptions {
            emit_main: false,
            ..Default::default()
        },
    );
    let mut c_drv = c_lib;
    c_drv.push_str(
        r#"
#include <stdio.h>
int main(void) {
#if defined(__aarch64__)
    uint64_t orig_fpcr = 0u;
    __asm__ __volatile__("mrs %0, fpcr" : "=r"(orig_fpcr) : : "memory");
    uint64_t ftz_fpcr = orig_fpcr | (UINT64_C(1) << 24u);
    __asm__ __volatile__("msr fpcr, %0" : : "r"(ftz_fpcr) : "memory");
#elif defined(__x86_64__)
    uint32_t orig_mxcsr = 0u;
    __asm__ __volatile__("stmxcsr %0" : "=m"(orig_mxcsr) : : "memory");
    uint32_t ftz_mxcsr = orig_mxcsr | (1u << 15u);
    __asm__ __volatile__("ldmxcsr %0" : : "m"(ftz_mxcsr) : "memory");
#endif
    double st[1] = { 5e-324 };
    uint64_t hash = 0u;
    const char *msg = NULL;
    uint32_t code = ibx_stepSubnormal(st, 1u, &hash, &msg);
    uint64_t res_bits = 0u;
    memcpy(&res_bits, &st[0], 8u);
    int restored = 1;
#if defined(__aarch64__)
    uint64_t after_fpcr = 0u;
    __asm__ __volatile__("mrs %0, fpcr" : "=r"(after_fpcr) : : "memory");
    restored = (after_fpcr == ftz_fpcr) ? 1 : 0;
    __asm__ __volatile__("msr fpcr, %0" : : "r"(orig_fpcr) : "memory");
#elif defined(__x86_64__)
    uint32_t after_mxcsr = 0u;
    __asm__ __volatile__("stmxcsr %0" : "=m"(after_mxcsr) : : "memory");
    restored = (after_mxcsr == ftz_mxcsr) ? 1 : 0;
    __asm__ __volatile__("ldmxcsr %0" : : "m"(orig_mxcsr) : "memory");
#endif
    double n64[1] = { 0.0 };
    float n32[1] = { 0.0f };
    ibx_storeCanonNans(n64, 1u, n32, 1u, 0.0, &msg);
    uint64_t nb64 = 0u;
    uint32_t nb32 = 0u;
    memcpy(&nb64, &n64[0], 8u);
    memcpy(&nb32, &n32[0], 4u);

    uint64_t mix = 0u;
    ibx_mixFields(0.0 / 0.0, 1.5, -7, 42u, 1u, UINT64_C(0x123456789abcdef0), &mix, &msg);
    float fa[1] = { 0.0f }, fb[1] = { 0.0f };
    uint8_t nan_eq = 0u;
    ibx_checkNanHashCanonical(fa, 1u, fb, 1u, &nan_eq, &msg);
    printf("%u|%llu|%d|%u|%llu|%llx|%x|%llu\n",
        code, (unsigned long long)res_bits, restored, (unsigned)nan_eq,
        (unsigned long long)hash, (unsigned long long)nb64, (unsigned)nb32,
        (unsigned long long)mix);
    return 0;
}
"#,
    );
    let bin = dir.join("rollback_bin");
    compile_c_to_binary(&c_drv, &bin, &CEmitOptions::default()).expect("compile rollback c11");
    let out = Command::new(&bin).output().expect("run rollback c11");
    assert!(out.status.success());
    let c_line = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    let parts: Vec<&str> = c_line.split('|').collect();
    assert_eq!(parts[0], "0", "status must be IBX_OK: {c_line}");
    assert_eq!(parts[1], "2", "5e-324 + 5e-324 must equal bit pattern 2: {c_line}");
    assert_eq!(parts[2], "1", "host FPCR/MXCSR FTZ bit must be restored on exit: {c_line}");
    assert_eq!(parts[3], "1", "differently-payloaded NaNs must hash identically: {c_line}");
    let c_hash = parts[4];
    assert_eq!(parts[5], "7ff8000000000000", "bit-exact f64 NaN store must canonicalize: {c_line}");
    assert_eq!(parts[6], "7fc00000", "bit-exact f32 NaN store must canonicalize: {c_line}");
    let c_mix = parts[7];

    // 4. Verify compiled JS arm canonical NaN stores + hashes match bit-for-bit!
    let js_src = emit_js(
        &cm.module,
        &JsEmitOptions {
            esm_exports: true,
            ..Default::default()
        },
    );
    std::fs::write(dir.join("sim_compiled.mjs"), &js_src).unwrap();
    std::fs::write(
        dir.join("run_js.mjs"),
        r#"
import { stepSubnormal, storeCanonNans, mixFields, checkNanHashCanonical } from './sim_compiled.mjs';
const st = new Float64Array([5e-324]);
const h = stepSubnormal(st);
const n64 = new Float64Array(1), n32 = new Float32Array(1);
storeCanonNans(n64, n32, 0.0);
const nb64 = new DataView(n64.buffer).getBigUint64(0, true).toString(16);
const nb32 = new DataView(n32.buffer).getUint32(0, true).toString(16);
const mix = mixFields(0.0 / 0.0, 1.5, -7, 42, true, 0x123456789abcdef0n);
const eq = checkNanHashCanonical(new Float32Array(1), new Float32Array(1));
console.log([h.toString(), eq ? '1' : '0', nb64, nb32, mix.toString()].join('|'));
"#,
    )
    .unwrap();
    let jout = Command::new("node")
        .current_dir(&dir)
        .arg("run_js.mjs")
        .output()
        .expect("run rollback compiled js");
    assert!(jout.status.success(), "{}", String::from_utf8_lossy(&jout.stderr));
    let expected_sig = format!("{c_hash}|1|7ff8000000000000|7fc00000|{c_mix}");
    assert_eq!(
        String::from_utf8_lossy(&jout.stdout).trim(),
        expected_sig,
        "Compiled JS must match C11 bit-for-bit on NaN stores and hashes"
    );

    // 5. Verify freestanding `.wasm` matches C11 bit-for-bit!
    if WasmToolchain::probe().is_some() {
        let wasm_path = dir.join("sim.wasm");
        compile_wasm_module(&cm.module, &wasm_path, &WasmEmitOptions::default())
            .expect("compile rollback wasm");
        let wjs = r#"
import { instantiate } from './sim.wasm.mjs';
const m = await instantiate(new URL('./sim.wasm', import.meta.url));
const st = new Float64Array([5e-324]);
const h = m.stepSubnormal(st);
const n64 = new Float64Array(1), n32 = new Float32Array(1);
m.storeCanonNans(n64, n32, 0.0);
const nb64 = new DataView(n64.buffer).getBigUint64(0, true).toString(16);
const nb32 = new DataView(n32.buffer).getUint32(0, true).toString(16);
const mix = m.mixFields(0.0 / 0.0, 1.5, -7, 42, true, 0x123456789abcdef0n);
const eq = m.checkNanHashCanonical(new Float32Array(1), new Float32Array(1));
console.log([h.toString(), eq ? '1' : '0', nb64, nb32, mix.toString()].join('|'));
"#;
        std::fs::write(dir.join("run_w.mjs"), wjs).unwrap();
        let wout = Command::new("node")
            .current_dir(&dir)
            .arg("run_w.mjs")
            .output()
            .expect("run rollback wasm");
        assert!(wout.status.success(), "{}", String::from_utf8_lossy(&wout.stderr));
        assert_eq!(
            String::from_utf8_lossy(&wout.stdout).trim(),
            expected_sig,
            "Wasm canonical-NaN stores & hashes must match C11 bit-for-bit"
        );
    }

    // 6. Stock Node parity via built `@ibex/std`
    let pre_dir = dir.join("node_modules").join("@ibex").join("prelude");
    let std_dir = dir.join("node_modules").join("@ibex").join("std");
    std::fs::create_dir_all(&pre_dir).unwrap();
    std::fs::write(dir.join("package.json"), r#"{"type":"module"}"#).unwrap();
    std::fs::write(
        pre_dir.join("package.json"),
        r#"{"name":"@ibex/prelude","type":"module","exports":"./index.mjs"}"#,
    )
    .unwrap();
    std::fs::write(pre_dir.join("index.mjs"), crate::IBEX_TS_PRELUDE_JS).unwrap();
    assert!(
        Command::new("node")
            .arg(repo_root().join("scripts").join("build-std.mjs"))
            .arg("--out")
            .arg(&std_dir)
            .status()
            .unwrap()
            .success()
    );
    std::fs::write(
        dir.join("run_node.mjs"),
        "import { stepSubnormal, mixFields, checkNanHashCanonical } from './sim.ibx.ts';\nconst st = new Float64Array([5e-324]);\nconst h = stepSubnormal(st);\nconst mix = mixFields(0.0 / 0.0, 1.5, -7, 42, true, 0x123456789abcdef0n);\nconst eq = checkNanHashCanonical(new Float32Array(1), new Float32Array(1));\nconsole.log([h.toString(), eq ? '1' : '0', mix.toString()].join('|'));\n",
    )
    .unwrap();
    let nout = Command::new("node")
        .current_dir(&dir)
        .arg("run_node.mjs")
        .output()
        .expect("run rollback stock node");
    assert!(nout.status.success(), "{}", String::from_utf8_lossy(&nout.stderr));
    assert_eq!(
        String::from_utf8_lossy(&nout.stdout).trim(),
        format!("{c_hash}|1|{c_mix}"),
        "Stock Node canonical-NaN stateHash & hashMix must match C11 bit-for-bit"
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v013_realtime_audio_profile_and_zero_alloc_worklet() {
    let dir = tmp_v013_dir("audio");

    // 1. W1: recursive function rejected with IBX2020 (`recursion-free`).
    let e_rec = check_and_certify(
        "rec_audio.ibx.ts",
        r#"
function fact(n: i32): i32 {
    if (n <= 1) return 1;
    return Math.imul(n, fact((n - 1) | 0));
}
export function process(outL: Out<Float32Array>, n: i32): void {
    certify("realtime-audio");
    if (outL.length > 0) outL[0] = f64(fact(n));
}
"#,
        false,
    )
    .unwrap_err();
    assert!(e_rec.iter().any(|d| d.code == "IBX2020"), "expected IBX2020: {e_rec:?}");

    // 2. W1: ambient I/O (`console.log`) rejected with IBX2022 (`no-io`).
    let e_io = check_and_certify(
        "io_audio.ibx.ts",
        r#"
export function process(outL: Out<Float32Array>): void {
    certify("realtime-audio");
    console.log(outL.length);
}
"#,
        false,
    )
    .unwrap_err();
    assert!(e_io.iter().any(|d| d.code == "IBX2022"), "expected IBX2022: {e_io:?}");

    // 3. W1: REAL post-codegen `-fstack-usage` verification (`IBX2021`) on BOTH C11 & `.wasm`!
    let big_stk_cm = check_and_certify(
        "big_stk.ibx.ts",
        r#"
function leaf(x: i32): i32 {
    const scratch = new Int32Array(256);
    for (let i: i32 = 0; i < 256; i++) {
        scratch[i] = (x + i) | 0;
    }
    return scratch[x & 255];
}
export function process(outL: Out<Float32Array>, seed: i32): void {
    certify("realtime-audio", "max-stack(256)");
    const v: i32 = leaf(seed);
    for (let i: i32 = 0; i < outL.length; i++) {
        outL[i] = f64(v);
    }
}
"#,
        false,
    )
    .expect("big_stk passes IR certify; real frame size is checked post-codegen via -fstack-usage");
    let big_c = emit_c(&big_stk_cm.module, &CEmitOptions::default());
    let c_err = compile_c_module_to_binary(
        &big_stk_cm.module,
        &big_c,
        &dir.join("big_stk_bin"),
        &CEmitOptions::default(),
    )
    .expect_err("compiled C11 1024-byte stack buffer must fail IBX2021 under max-stack(256)");
    assert!(c_err.contains("IBX2021"), "expected IBX2021 from C11 -fstack-usage: {c_err}");
    if WasmToolchain::probe().is_some() {
        let w_err = compile_wasm_module(
            &big_stk_cm.module,
            &dir.join("big_stk.wasm"),
            &WasmEmitOptions::default(),
        )
        .expect_err("compiled wasm32 1024-byte stack buffer must fail IBX2021 under max-stack(256)");
        assert!(w_err.contains("IBX2021"), "expected IBX2021 from wasm32 -fstack-usage: {w_err}");
    }

    // 4. Certified stateful stereo lowpass DSP kernel WITH `initState(state, sampleRate)` hook ->
    //    freestanding .wasm + synchronous zero-alloc AudioWorklet (including oversized 256-frame chunking)!
    let dsp_src = r#"
import { certify, requires, type In, type Out, type InOut, type i32, type f64 } from "@ibex/prelude";

export function initState(state: Out<Float32Array>, sampleRate: f64): void {
    certify("realtime-audio");
    requires(state.length >= 3);
    state[0] = 0.0;
    state[1] = 0.0;
    state[2] = sampleRate > 0.0 ? 0.5 : 0.25;
}

export function processStereo(
    inL: In<Float32Array>,
    inR: In<Float32Array>,
    outL: Out<Float32Array>,
    outR: Out<Float32Array>,
    state: InOut<Float32Array>,
    frames: i32,
    gain: f64,
): void {
    certify("realtime-audio");
    requires(
        frames >= 0 &&
        frames <= inL.length &&
        frames <= inR.length &&
        frames <= outL.length &&
        frames <= outR.length &&
        state.length >= 3
    );
    let prevL: f64 = state[0];
    let prevR: f64 = state[1];
    const alpha: f64 = state[2];
    for (let i: i32 = 0; i < frames; i++) {
        const curL: f64 = prevL * alpha + inL[i] * gain * (1.0 - alpha);
        const curR: f64 = prevR * alpha + inR[i] * gain * (1.0 - alpha);
        outL[i] = curL;
        outR[i] = curR;
        prevL = curL;
        prevR = curR;
    }
    state[0] = prevL;
    state[1] = prevR;
}
"#;
    let cm = check_and_certify("dsp.ibx.ts", dsp_src, true).unwrap_or_else(|d| {
        panic!("DSP kernel failed realtime-audio certify:\n{}", format_diagnostics_human(&d))
    });
    assert!(cm.report.certified_ok);

    if WasmToolchain::probe().is_some() {
        let wasm_path = dir.join("dsp.wasm");
        compile_wasm_module(&cm.module, &wasm_path, &WasmEmitOptions::default())
            .expect("compile dsp wasm with -fstack-usage verification");
        let worklet_js = emit_audio_worklet_js(
            &cm.module,
            "./dsp.wasm.mjs",
            "ibex-stereo-dsp",
            Some("processStereo"),
            "",
        )
        .expect("emit worklet js");
        std::fs::write(dir.join("dsp.worklet.mjs"), &worklet_js).unwrap();

        // Execute synchronous WebAssembly.Module construction (zero await!), 100 standard 128-frame
        // quanta, AND an oversized 256-frame block (testing chunking) with STRICTLY 0 allocView calls!
        let harness = r#"
import fs from 'node:fs';
import { IbexDspWorkletProcessor } from './dsp.worklet.mjs';

const bytes = fs.readFileSync(new URL('./dsp.wasm', import.meta.url));
const wasmModule = new WebAssembly.Module(bytes);
const proc = new IbexDspWorkletProcessor({
  processorOptions: { wasmModule, stateLengths: { state: 3 }, maxQuantum: 128, sampleRate: 48000 },
});
if (!proc._ready) throw new Error('expected synchronous constructor readiness on frame 0');

let allocsDuringProcess = 0;
const origAlloc = proc._mod.allocView;
proc._mod.allocView = (...a) => { allocsDuringProcess++; return origAlloc(...a); };

let refL = 0, refR = 0;
const alpha = Math.fround(0.5);
const gain = Math.fround(0.75);

function runBlock(n, seedBase) {
  const inL = new Float32Array(n);
  const inR = new Float32Array(n);
  const outL = new Float32Array(n);
  const outR = new Float32Array(n);
  for (let i = 0; i < n; i++) {
    inL[i] = Math.fround(((seedBase + i) % 31) * 0.05 - 0.5);
    inR[i] = Math.fround(((seedBase + i) % 17) * 0.07 - 0.4);
  }
  const keepAlive = proc.process([[inL, inR]], [[outL, outR]], { gain: new Float32Array([0.75]) });
  if (!keepAlive) throw new Error('worklet returned false');
  for (let off = 0; off < n; off += 128) {
    const chunk = Math.min(128, n - off);
    for (let i = 0; i < chunk; i++) {
      const cL = refL * alpha + inL[off + i] * gain * (1.0 - alpha);
      const cR = refR * alpha + inR[off + i] * gain * (1.0 - alpha);
      if (outL[off + i] !== Math.fround(cL) || outR[off + i] !== Math.fround(cR)) {
        throw new Error(`mismatch at seed=${seedBase} idx=${off + i}`);
      }
      refL = cL;
      refR = cR;
    }
    refL = Math.fround(refL);
    refR = Math.fround(refR);
  }
}

for (let q = 0; q < 100; q++) runBlock(128, q * 128);
runBlock(256, 99999);

if (allocsDuringProcess !== 0) {
  throw new Error('Expected 0 allocView calls during process(), got ' + allocsDuringProcess);
}
console.log('WORKLET_SYNC_STATEFUL_CHUNKED_OK');
"#;
        std::fs::write(dir.join("test_worklet.mjs"), harness).unwrap();
        let out = Command::new("node")
            .current_dir(&dir)
            .arg("test_worklet.mjs")
            .output()
            .expect("run worklet test");
        assert!(
            out.status.success(),
            "worklet test failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&out.stdout).trim(),
            "WORKLET_SYNC_STATEFUL_CHUNKED_OK"
        );
    }

    let _ = std::fs::remove_dir_all(&dir);
}
