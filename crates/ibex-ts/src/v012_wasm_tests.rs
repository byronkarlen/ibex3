//! LLP 0020.012 verification: zero-runtime freestanding WebAssembly (`.wasm`) backend,
//! 0-import `bit-exact` / `fmod` / `parseF64` / `writeF64Dec` / `i64` / SIMD128 kernels,
//! on-demand transcendental imports, single-field POD struct pointer normalization,
//! post-trap & fueled writeback parity, `Out` tail preservation, `maxMemoryPages` enforcement,
//! instance poisoning on escaping `WebAssembly.RuntimeError`, `IBX3101` fences, and 7-arm parity.

use std::path::PathBuf;
use std::process::Command;

use crate::fuzz_diff::run_seven_arms_assert_identical;
use crate::{
    ContractMode, WasmEmitOptions, WasmToolchain, check_and_certify, compile_wasm_module,
    prepare_wasm_module,
};

fn tmp_wasm_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("ibx_v012_wasm_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).expect("mkdir");
    d
}

#[test]
fn v012_wasm_zero_imports_fmod_i64_parse_f64_simd_and_single_field_pod_7arm() {
    let src = r#"
import {
    i32, u32, i64, u64, f64, requires,
    parseF64, writeF64Dec,
    f32x4Load, f32x4Store, f32x4Splat, f32x4Add, f32x4Mul, f32x4Lane,
    u8x16Load, u8x16Splat, u8x16Eq, u8x16Bitmask,
    i64MulWrap, u64MulWrap,
    type In, type Out, type InOut, type Value, type ParseF64Result, type f32x4, type u8x16,
} from "@ibex/prelude";

export type WrapF64 = Value<{ readonly x: f64 }>;
export type PairOut = Value<{ readonly a: f64; readonly b: i32 }>;

export function fmodKernel(a: f64, b: f64): f64 {
    return a % b;
}

export function singleFieldPod(w: WrapF64, k: i32): PairOut {
    return { a: w.x * 2.5 + f64(k), b: (k * 3 + 1) | 0 };
}

export function mul64AndParse(buf: In<Uint8Array>, out: Out<Uint8Array>, x: i64, y: u64): i64 {
    const r: ParseF64Result = parseF64(buf, 0, buf.length);
    const n: i32 = writeF64Dec(out, 0, r.value);
    const p1: i64 = i64MulWrap(x, i64(n + r.next));
    const p2: u64 = u64MulWrap(y, u64(7n));
    return i64(p1) + i64(p2 & 0xffffn);
}

export function simdDot(a: In<Float32Array>, b: In<Float32Array>, tag: In<Uint8Array>): f64 {
    requires(a.length === b.length && a.length >= 4 && tag.length >= 16);
    let acc: f32x4 = f32x4Splat(0.0);
    for (let i: i32 = 0; i <= a.length - 4; i += 4) {
        acc = f32x4Add(acc, f32x4Mul(f32x4Load(a, i), f32x4Load(b, i)));
    }
    const mask: u32 = u8x16Bitmask(u8x16Eq(u8x16Load(tag, 0), u8x16Splat(65)));
    return f32x4Lane(acc, 0) + f32x4Lane(acc, 1) + f32x4Lane(acc, 2) + f32x4Lane(acc, 3) + f64(mask);
}

function benchMain(): i32 {
    const r1: f64 = fmodKernel(-7.5, 2.0);
    const r2: f64 = fmodKernel(1e308, 5e-324);
    const p: PairOut = singleFieldPod({ x: 4.5 }, 11);
    const txt = new Uint8Array(6);
    txt[0] = 51; txt[1] = 46; txt[2] = 49; txt[3] = 52; txt[4] = 49; txt[5] = 53;
    const dst = new Uint8Array(32);
    const m64: i64 = mul64AndParse(txt, dst, 1000000000003n, 42n);
    const a = new Float32Array(8);
    const b = new Float32Array(8);
    for (let i: i32 = 0; i < 8; i++) { a[i] = f64(i + 1); b[i] = 2.0; }
    const tag = new Uint8Array(16);
    tag[0] = 65; tag[5] = 65; tag[15] = 65;
    const sd: f64 = simdDot(a, b, tag);
    return (i32(r1 * 10.0) + i32(r2) + i32(p.a * 10.0) + p.b + i32(m64 & 0xffffn) + i32(sd)) | 0;
}
"#;

    let arm6_runner = r#"
import { fmodKernel, singleFieldPod, mul64AndParse, simdDot } from './kernel.ibx.ts';
const r1 = fmodKernel(-7.5, 2.0);
const r2 = fmodKernel(1e308, 5e-324);
const p = singleFieldPod({ x: 4.5 }, 11);
const txt = new Uint8Array([51, 46, 49, 52, 49, 53]);
const dst = new Uint8Array(32);
const m64 = mul64AndParse(txt, dst, 1000000000003n, 42n);
const a = new Float32Array([1, 2, 3, 4, 5, 6, 7, 8]);
const b = new Float32Array([2, 2, 2, 2, 2, 2, 2, 2]);
const tag = new Uint8Array(16);
tag[0] = 65; tag[5] = 65; tag[15] = 65;
const sd = simdDot(a, b, tag);
console.log('OK ' + (((Math.trunc(r1 * 10.0) | 0) + (Math.trunc(r2) | 0) + (Math.trunc(p.a * 10.0) | 0) + p.b + Number(m64 & 0xffffn) + (Math.trunc(sd) | 0)) | 0));
"#;

    let wasm_runner = r#"
import fs from 'node:fs';
import { instantiate } from './kernel.wasm.mjs';
const bytes = fs.readFileSync(new URL('./kernel.wasm', import.meta.url));
const mod = new WebAssembly.Module(bytes);
const imps = WebAssembly.Module.imports(mod);
if (imps.length !== 0) {
  throw new Error('Expected 0 imports for non-transcendental wasm module, got: ' + JSON.stringify(imps));
}
const inst = await instantiate(mod);
const r1 = inst.fmodKernel(-7.5, 2.0);
const r2 = inst.fmodKernel(1e308, 5e-324);
// Verify exact fmod special cases against JS %:
for (const [x, y] of [[-0.0, 2.0], [5.5, 2.0], [-5.5, -2.0], [1e-320, 3e-322], [1.5, Infinity], [Infinity, 1.0], [1.0, 0.0]]) {
  const got = inst.fmodKernel(x, y);
  const exp = x % y;
  const same = Number.isNaN(exp) ? Number.isNaN(got) : Object.is(got, exp);
  if (!same) throw new Error(`fmod(${x}, ${y}) mismatch: got ${got}, exp ${exp}`);
}
const p = inst.singleFieldPod({ x: 4.5 }, 11);
const txt = new Uint8Array([51, 46, 49, 52, 49, 53]);
const dst = new Uint8Array(32);
const m64 = inst.mul64AndParse(txt, dst, 1000000000003n, 42n);
const a = new Float32Array([1, 2, 3, 4, 5, 6, 7, 8]);
const b = new Float32Array([2, 2, 2, 2, 2, 2, 2, 2]);
const tag = new Uint8Array(16);
tag[0] = 65; tag[5] = 65; tag[15] = 65;
const sd = inst.simdDot(a, b, tag);
console.log('OK ' + (((Math.trunc(r1 * 10.0) | 0) + (Math.trunc(r2) | 0) + (Math.trunc(p.a * 10.0) | 0) + p.b + Number(m64 & 0xffffn) + (Math.trunc(sd) | 0)) | 0));
"#;

    let res = run_seven_arms_assert_identical("wasm_core_7arm", src, arm6_runner, wasm_runner);
    assert!(res.starts_with("OK "), "unexpected result: {res}");
}

#[test]
fn v012_wasm_w1_transcendentals_writeback_fuel_max_pages_and_poisoning() {
    if WasmToolchain::probe().is_none() {
        eprintln!("[skip] wasm32 toolchain not found");
        return;
    }
    let dir = tmp_wasm_dir("w1");

    // 1. On-demand transcendental import: ONLY `env.ibx_sin` imported!
    let sin_src = r#"
export function mySin(x: f64): f64 {
    return Math.sin(x);
}
"#;
    let cm_sin = check_and_certify("sin.ibx.ts", sin_src, false).expect("check sin");
    let sin_wasm = dir.join("sin.wasm");
    let sin_out = compile_wasm_module(&cm_sin.module, &sin_wasm, &WasmEmitOptions::default())
        .expect("compile sin wasm");
    assert!(sin_out.transcendentals.sin && !sin_out.transcendentals.cos && !sin_out.transcendentals.pow);

    // 2. Post-trap writeback, fueled `IBX_TRAP_TIMEOUT` -> `Error` + writeback,
    //    `Out` tail preservation, aliasing `RangeError`, Layer 1 `allocView`,
    //    `maxMemoryPages` enforcement, and escaping `WebAssembly.RuntimeError` poisoning!
    let edge_src = r#"
import { i32, type In, type Out, type InOut } from "@ibex/prelude";

export function writeThenOob(dst: InOut<Int32Array>, badIdx: i32): i32 {
    dst[0] = 777;
    return dst[badIdx];
}

export function fueledLoop(dst: InOut<Int32Array>, iters: i32): i32 {
    requires(dst.length >= 2 && iters >= 0);
    dst[0] = 4242;
    let acc: i32 = 0;
    for (let i: i32 = 0; i < iters; i++) {
        acc = (acc + 1) | 0;
    }
    dst[1] = acc;
    return acc;
}

export function writeHeadOnly(src: In<Int32Array>, dst: Out<Int32Array>, n: i32): void {
    requires(n >= 0 && n <= src.length && n <= dst.length);
    for (let i: i32 = 0; i < n; i++) {
        dst[i] = (src[i] + 10) | 0;
    }
}

export function touchBuf(buf: InOut<Uint8Array>): i32 {
    if (buf.length > 0) buf[0] = 99;
    return buf.length;
}

// Non-exported benchMain with `print` MUST be pruned by ExportsOnly before IBX3101 check!
function benchMain(): i32 {
    print(123);
    return 0;
}
"#;
    let cm_edge = check_and_certify("edge.ibx.ts", edge_src, false).expect("check edge");
    let edge_wasm = dir.join("edge.wasm");
    compile_wasm_module(&cm_edge.module, &edge_wasm, &WasmEmitOptions::default())
        .expect("compile edge wasm");

    let test_js = r#"
import fs from 'node:fs';
import { instantiate as instSin } from './sin.wasm.mjs';
import { instantiate as instEdge } from './edge.wasm.mjs';

// 1. Transcendental import audit (strictly 1 import: env.ibx_sin)
const sinBytes = fs.readFileSync(new URL('./sin.wasm', import.meta.url));
const sinMod = new WebAssembly.Module(sinBytes);
const sinImps = WebAssembly.Module.imports(sinMod);
if (sinImps.length !== 1 || sinImps[0].module !== 'env' || sinImps[0].name !== 'ibx_sin') {
  throw new Error('Unexpected sin imports: ' + JSON.stringify(sinImps));
}
const s = await instSin(sinMod);
if (!Object.is(s.mySin(1.25), Math.sin(1.25))) {
  throw new Error('sin mismatch');
}

// 2. Edge module checks (0 imports)
const edgeBytes = fs.readFileSync(new URL('./edge.wasm', import.meta.url));
const edgeMod = new WebAssembly.Module(edgeBytes);
if (WebAssembly.Module.imports(edgeMod).length !== 0) {
  throw new Error('Expected 0 imports for edge module');
}

// 2a. maxMemoryPages < initialPages MUST reject immediately with RangeError!
let rejectedLowMax = false;
try {
  await instEdge(edgeMod, { maxMemoryPages: 2 });
} catch (e) {
  rejectedLowMax = e instanceof RangeError;
}
if (!rejectedLowMax) throw new Error('Expected RangeError for maxMemoryPages: 2');

const m = await instEdge(edgeMod, { maxMemoryPages: 20 });

// 2b. Non-trap-atomic partial write BEFORE OOB trap MUST write back to caller buffer!
const partialBuf = new Int32Array([1, 2, 3]);
let oobRangeErr = false;
try {
  m.writeThenOob(partialBuf, 99);
} catch (e) {
  oobRangeErr = e instanceof RangeError;
}
if (!oobRangeErr) throw new Error('Expected RangeError on OOB');
if (partialBuf[0] !== 777) throw new Error('Partial write before trap not written back: ' + partialBuf[0]);

// 2c. Fueled IBX_TRAP_TIMEOUT -> Error (NOT RangeError!) AND writes back partial mutation!
const fuelBuf = new Int32Array([0, 0]);
let timeoutErr = false;
try {
  m.fueledLoopFueled(fuelBuf, 100000, 10);
} catch (e) {
  timeoutErr = (e instanceof Error) && !(e instanceof RangeError);
}
if (!timeoutErr) throw new Error('Expected Error (not RangeError) on IBX_TRAP_TIMEOUT');
if (fuelBuf[0] !== 4242) throw new Error('Fueled timeout failed to write back dst[0]=4242: ' + fuelBuf[0]);
if (m.fueledLoopFueled(fuelBuf, 50, 10000) !== 50 || fuelBuf[1] !== 50) {
  throw new Error('Fueled success mismatch');
}

// 2d. Out buffer untouched tail MUST preserve caller sentinel bytes!
const srcArr = new Int32Array([1, 2, 3, 4]);
const outArr = new Int32Array([9, 9, 9999, -8888]);
m.writeHeadOnly(srcArr, outArr, 2);
if (outArr[0] !== 11 || outArr[1] !== 12 || outArr[2] !== 9999 || outArr[3] !== -8888) {
  throw new Error('Out tail corrupted: ' + Array.from(outArr).join(','));
}

// 2e. Pre-marshal aliasing check throws RangeError before touching buffer!
const shared = new Int32Array([5, 6, 7, 8]);
let aliasErr = false;
try {
  m.writeHeadOnly(shared.subarray(0, 3), shared.subarray(1, 4), 2);
} catch (e) {
  aliasErr = e instanceof RangeError;
}
if (!aliasErr) throw new Error('Expected RangeError on overlapping views');
if (shared[1] !== 6 || shared[2] !== 7) throw new Error('Aliased call mutated buffer!');

// 2f. Layer 1 zero-copy persistent view API + maxMemoryPages enforcement!
const pmark = m.persistMark();
const vh = m.allocView(Uint8Array, 64);
vh.view[0] = 1;
m.freeViews(pmark);

const smallBuf = new Uint8Array(32768);
if (m.touchBuf(smallBuf) !== 32768 || smallBuf[0] !== 99) throw new Error('smallBuf failed');
let oomErr = false;
try {
  // Exceeds maxMemoryPages=20 (only ~4 growth pages = 256 KB available above 1 MB stack).
  m.touchBuf(new Uint8Array(512 * 1024));
} catch (e) {
  oomErr = e instanceof RangeError;
}
if (!oomErr) throw new Error('Expected RangeError when exceeding maxMemoryPages');

// 2g. Escaping WebAssembly.RuntimeError unconditionally poisons the instance!
let gotRuntimeErr = false;
try {
  // Pass out-of-bounds linear-memory pointer to raw export -> triggers real Wasm RuntimeError!
  m.raw.ibx_touchBuf(0x10000000, 16, 0x10000020, 0x10000040);
} catch (e) {
  gotRuntimeErr = e instanceof WebAssembly.RuntimeError;
}
if (!gotRuntimeErr) throw new Error('Expected escaping WebAssembly.RuntimeError');
let gotPoisoned = false;
try {
  m.touchBuf(new Uint8Array(4));
} catch (e) {
  gotPoisoned = e instanceof Error && e.message.includes('poisoned');
}
if (!gotPoisoned) throw new Error('Expected poisoned instance error after RuntimeError');

console.log('ALL_WASM_W1_OK');
"#;
    std::fs::write(dir.join("test_w1.mjs"), test_js).unwrap();
    let out = Command::new("node")
        .current_dir(&dir)
        .arg("test_w1.mjs")
        .output()
        .expect("run wasm w1 node");
    assert!(
        out.status.success(),
        "wasm W1 script failed:\nstderr: {}\nstdout: {}",
        String::from_utf8_lossy(&out.stderr),
        String::from_utf8_lossy(&out.stdout)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "ALL_WASM_W1_OK");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v012_wasm_w1_ibx3101_freestanding_fences() {
    // 1. Allocating global rejected with IBX3101.
    let g_src = r#"
const SCRATCH = new Int32Array(8);
export function readG(i: i32): i32 {
    requires(i >= 0 && i < SCRATCH.length);
    return SCRATCH[i];
}
"#;
    let cm_g = check_and_certify("g.ibx.ts", g_src, false).expect("check g");
    let e_g = prepare_wasm_module(&cm_g.module, &WasmEmitOptions::default()).unwrap_err();
    assert!(e_g.iter().any(|d| d.code == "IBX3101"), "expected IBX3101: {e_g:?}");

    // 2. Reachable `print(...)` inside export rejected with IBX3101.
    let p_src = r#"
export function logIt(x: i32): i32 {
    print(x);
    return x;
}
"#;
    let cm_p = check_and_certify("p.ibx.ts", p_src, false).expect("check p");
    let e_p = prepare_wasm_module(&cm_p.module, &WasmEmitOptions::default()).unwrap_err();
    assert!(e_p.iter().any(|d| d.code == "IBX3101"), "expected IBX3101: {e_p:?}");

    // 3. Allocating `old(buf)` rejected with IBX3101 under ContractMode::Check, allowed under Erase.
    let o_src = r#"
export function inc0(a: InOut<Int32Array>): void {
    requires(a.length > 0);
    ensures(a[0] === ((old(a)[0] + 1) | 0));
    a[0] = (a[0] + 1) | 0;
}
"#;
    let cm_o = check_and_certify("o.ibx.ts", o_src, false).expect("check o");
    let e_o = prepare_wasm_module(
        &cm_o.module,
        &WasmEmitOptions {
            contracts: ContractMode::Check,
            ..Default::default()
        },
    )
    .unwrap_err();
    assert!(e_o.iter().any(|d| d.code == "IBX3101"), "expected IBX3101: {e_o:?}");
    assert!(
        prepare_wasm_module(
            &cm_o.module,
            &WasmEmitOptions {
                contracts: ContractMode::Erase,
                ..Default::default()
            }
        )
        .is_ok(),
        "Erase mode must allow old(buf) since contracts are erased"
    );
}
