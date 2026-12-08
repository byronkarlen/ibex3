//! LLP 0020.015 §2 tests: Mutable zero-copy `StructView<Row>` (`openStructView` C-ABI layout
//! and `openPackedStructView` 1-byte packed layout) across all 7 execution arms (C11 -O3,
//! ASan+UBSan unaligned, compiled JS, `ibex-vm` `.ibc`, force-checked JS, Stock Node raw `.ibx.ts`,
//! freestanding zero-import `.wasm`) plus full W1 compile-time & runtime soundness rejections.

use std::path::PathBuf;
use std::process::Command;

use crate::{
    CEmitOptions, JsEmitOptions, WasmEmitOptions, WasmToolchain, check_and_certify,
    compile_c_to_binary, compile_wasm_module, emit_c, emit_js, format_diagnostics_human,
};

fn tmp_sv_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("ibx_v013_sv_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).expect("mkdir");
    d
}

fn run_ibc_and_extract_bytes(js_body: &str) -> String {
    let opts = ibex_compile::CompileOptions {
        is_typescript: false,
        filename: "sv_7arm.js".to_owned(),
        ..Default::default()
    };
    let bc = ibex_compile::compile_source(js_body, &opts).expect("compile js to ibc");
    let mut vm = ibex_vm::Vm::new(ibex_vm::VmConfig::default()).expect("vm init");
    vm.run_module(bc).expect("run ibc module");
    let entry = vm.get_global("runIbc");
    let v = vm
        .call_value(entry, ibex_value::Value::UNDEFINED, &[])
        .unwrap_or_else(|e| panic!("ibc runtime err: {}", vm.format_value(e)));
    vm.format_value(v)
}

#[test]
fn v013_struct_view_c_abi_and_packed_7arm_parity_and_ubsan() {
    let dir = tmp_sv_dir("7arm");

    // 1. Mixed C-ABI layout (32B stride with padding bytes at offsets 20..23) + Packed 15B layout!
    let src = r#"
import {
    certify,
    f64,
    i32,
    i64AddWrap,
    imod,
    openPackedStructView,
    openStructView,
    requires,
    u32,
    u64AddWrap,
    type In,
    type InOut,
    type Out,
    type StructView,
    type i64,
    type u64,
} from "@ibex/prelude";

interface Particle {
    readonly x: f64;
    readonly y: f64;
    readonly vx: f64;
    readonly vy: f64;
    readonly flags: u32;
    readonly active: boolean;
    readonly delta: i32;
    readonly id: i64;
}

const PARTICLE_LAYOUT = [
    ["x", "f32"],
    ["y", "f32"],
    ["vx", "f32"],
    ["vy", "f32"],
    ["flags", "u16"],
    ["active", "bool"],
    ["delta", "i8"],
    ["id", "i64"],
] as const;

interface Packet {
    readonly magic: u32;
    readonly flags: u32;
    readonly seq: u32;
    readonly payload: u64;
}

const PACKET_LAYOUT = [
    ["magic", "u16"],
    ["flags", "u8"],
    ["seq", "u32"],
    ["payload", "u64"],
] as const;

export function stepParticles(buf: InOut<Uint8Array>, dt: f64): i32 {
    certify("rollback-deterministic", "bounds-eliminated", "recursion-free");
    requires(imod(buf.length, 32) === 0);
    const view: StructView<Particle> = openStructView<Particle>(buf, PARTICLE_LAYOUT);
    for (let i: i32 = 0; i < view.length; i++) {
        if (view[i].active) {
            view[i].x += view[i].vx * dt;
            view[i].y = view[i].y + view[i].vy * dt;
            view[i].flags = u32((i32(view[i].flags) + 1) & 0xffff);
            view[i].delta++;
            view[i].id = i64AddWrap(view[i].id, 10n);
        } else {
            const prev: Particle = view.get(i);
            const reset: Particle = {
                x: prev.x * 0.5,
                y: 0.0 / 0.0,
                vx: prev.vx,
                vy: prev.vy,
                flags: u32(0x1234),
                active: true,
                delta: -5,
                id: i64AddWrap(prev.id, -1n),
            };
            view.set(i, reset);
        }
    }
    return (view.length + view.stride + view.byteLength) | 0;
}

export function initParticles(out: Out<Uint8Array>): void {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires((out.length & 31) === 0);
    const view = openStructView<Particle>(out, PARTICLE_LAYOUT);
    for (let i: i32 = 0; i < view.length; i++) {
        const row: Particle = {
            x: f64(i) * 1.5,
            y: f64(i) * -2.25,
            vx: 0.25,
            vy: -0.5,
            flags: u32(i + 100),
            active: (i & 1) === 0,
            delta: i32(-10 + i),
            id: 1000n,
        };
        view.set(i, row);
    }
}

export function sumActiveFlags(buf: In<Uint8Array>): u32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "pure");
    requires(imod(buf.length, 32) === 0);
    const view = openStructView<Particle>(buf, PARTICLE_LAYOUT);
    let acc: u32 = u32(0);
    for (let i: i32 = 0; i < view.length; i++) {
        if (view[i].active) {
            acc = (acc + view[i].flags) >>> 0;
        }
    }
    return acc;
}

export function stepPackets(buf: InOut<Uint8Array>): i32 {
    certify("rollback-deterministic", "bounds-eliminated", "recursion-free");
    requires(imod(buf.length, 15) === 0);
    const pkts = openPackedStructView<Packet>(buf, PACKET_LAYOUT);
    for (let i: i32 = 0; i < pkts.length; i++) {
        const p: Packet = pkts.get(i);
        pkts.set(i, {
            magic: p.magic,
            flags: u32((i32(p.flags) ^ 0x55) & 0xff),
            seq: (p.seq + u32(1)) >>> 0,
            payload: u64AddWrap(p.payload, 0x0102030405060708n),
        });
    }
    return pkts.stride;
}
"#;
    let cm = check_and_certify("sv_7arm.ibx.ts", src, true).unwrap_or_else(|d| {
        panic!("StructView 7-arm kernel failed certify:\n{}", format_diagnostics_human(&d))
    });
    assert!(cm.report.certified_ok, "expected full certification: {:?}", cm.report);

    // Build shared C11 driver that tests BOTH C-ABI (unaligned `+1` offset, pre-filled 0xAA garbage
    // to prove `view.set` zeroes padding bytes 20..23!) AND packed 15B wire structs (unaligned `+1`!)
    let c_lib = emit_c(&cm.module, &CEmitOptions { emit_main: false, ..Default::default() });
    let mut c_drv = c_lib;
    c_drv.push_str(
        r#"
#include <stdio.h>
int main(void) {
    uint8_t raw_p[97];
    memset(raw_p, 0xAA, sizeof(raw_p));
    uint8_t *p = raw_p + 1; /* intentionally unaligned (+1) */
    const char *msg = NULL;
    uint32_t st = ibx_initParticles(p, 96u, &msg);
    if (st != IBX_OK) { printf("ERR_INIT %u\n", st); return 1; }
    /* Re-dirty padding bytes of row 1 (inactive -> hits view.set) to verify padding zeroing! */
    p[32 + 20] = 0xDE; p[32 + 21] = 0xAD; p[32 + 22] = 0xBE; p[32 + 23] = 0xEF;
    int32_t meta = 0;
    st = ibx_stepParticles(p, 96u, 2.0, &meta, &msg);
    if (st != IBX_OK) { printf("ERR_STEP %u\n", st); return 1; }
    uint32_t fsum = 0u;
    st = ibx_sumActiveFlags(p, 96u, &fsum, &msg);
    if (st != IBX_OK) { printf("ERR_SUM %u\n", st); return 1; }

    uint8_t raw_k[31];
    for (int i = 0; i < 31; i++) raw_k[i] = (uint8_t)((i * 37 + 11) & 0xff);
    uint8_t *k = raw_k + 1; /* intentionally unaligned (+1) */
    int32_t kstride = 0;
    st = ibx_stepPackets(k, 30u, &kstride, &msg);
    if (st != IBX_OK) { printf("ERR_PKT %u\n", st); return 1; }

    printf("%d|%u|%d|", meta, fsum, kstride);
    for (int i = 0; i < 96; i++) printf("%02x", p[i]);
    printf("|");
    for (int i = 0; i < 30; i++) printf("%02x", k[i]);
    printf("\n");
    return 0;
}
"#,
    );

    // Arm 1: Native C11 -O3 (unaligned!)
    let bin_o3 = dir.join("sv_o3");
    compile_c_to_binary(&c_drv, &bin_o3, &CEmitOptions::default()).expect("compile C11 -O3");
    let out_o3 = Command::new(&bin_o3).output().expect("run C11 -O3");
    assert!(out_o3.status.success());
    let golden = String::from_utf8_lossy(&out_o3.stdout).trim().to_owned();
    assert!(golden.starts_with("131|"), "unexpected meta/sum/stride: {golden}");
    // Verify padding bytes 20..23 of row 1 (offset 52..56 -> hex chars 104..112 of p_hex) are strictly 00000000!
    let parts: Vec<&str> = golden.split('|').collect();
    assert_eq!(&parts[3][104..112], "00000000", "view.set MUST zero padding bytes 20..23: {}", parts[3]);

    // Arm 2: Native C11 ASan + UBSan (unaligned `+1` — proves zero TBAA / alignment UB!)
    let bin_ubsan = dir.join("sv_ubsan");
    compile_c_to_binary(
        &c_drv,
        &bin_ubsan,
        &CEmitOptions {
            ubsan: true,
            ..Default::default()
        },
    )
    .expect("compile C11 UBSan");
    let out_ubsan = Command::new(&bin_ubsan).output().expect("run C11 UBSan");
    assert!(
        out_ubsan.status.success(),
        "ASan+UBSan failed:\n{}",
        String::from_utf8_lossy(&out_ubsan.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out_ubsan.stdout).trim(), golden, "Arm 2 UBSan mismatch");

    let js_driver_body = r#"
function runSuite(initParticles, stepParticles, sumActiveFlags, stepPackets) {
  const rawP = new Uint8Array(97);
  rawP.fill(0xAA);
  const p = rawP.subarray(1);
  initParticles(p);
  p[32 + 20] = 0xDE; p[32 + 21] = 0xAD; p[32 + 22] = 0xBE; p[32 + 23] = 0xEF;
  const meta = stepParticles(p, 2.0);
  const fsum = sumActiveFlags(p);
  const rawK = new Uint8Array(31);
  for (let i = 0; i < 31; i++) rawK[i] = (i * 37 + 11) & 0xff;
  const k = rawK.subarray(1);
  const kstride = stepPackets(k);
  const hex = (u) => { let s = ''; for (let i = 0; i < u.length; i++) s += u[i].toString(16).padStart(2, '0'); return s; };
  return `${meta}|${fsum}|${kstride}|${hex(p)}|${hex(k)}`;
}
"#;

    // Arm 3: Compiled JS (Node)
    let js_opt = emit_js(&cm.module, &JsEmitOptions { esm_exports: true, ..Default::default() });
    std::fs::write(dir.join("sv_opt.mjs"), &js_opt).unwrap();
    std::fs::write(
        dir.join("run_opt.mjs"),
        format!("import {{ initParticles, stepParticles, sumActiveFlags, stepPackets }} from './sv_opt.mjs';\n{js_driver_body}\nconsole.log(runSuite(initParticles, stepParticles, sumActiveFlags, stepPackets));\n"),
    )
    .unwrap();
    let out_js = Command::new("node").current_dir(&dir).arg("run_opt.mjs").output().unwrap();
    assert!(out_js.status.success(), "{}", String::from_utf8_lossy(&out_js.stderr));
    assert_eq!(String::from_utf8_lossy(&out_js.stdout).trim(), golden, "Arm 3 Compiled JS mismatch");

    // Arm 4: `ibex-vm` `.ibc` bytecode!
    let js_ibc = emit_js(&cm.module, &JsEmitOptions { esm_exports: false, ..Default::default() });
    let ibc_src = format!(
        "{js_ibc}\n{js_driver_body}\nfunction runIbc() {{ return runSuite(initParticles, stepParticles, sumActiveFlags, stepPackets); }}\n"
    );
    let ibc_out = run_ibc_and_extract_bytes(&ibc_src);
    assert_eq!(ibc_out, golden, "Arm 4 ibex-vm .ibc mismatch");

    // Arm 5: Force-checked JS (`force_checked_bounds: true`)
    let js_chk = emit_js(
        &cm.module,
        &JsEmitOptions {
            esm_exports: true,
            force_checked_bounds: true,
            ..Default::default()
        },
    );
    std::fs::write(dir.join("sv_chk.mjs"), &js_chk).unwrap();
    std::fs::write(
        dir.join("run_chk.mjs"),
        format!("import {{ initParticles, stepParticles, sumActiveFlags, stepPackets }} from './sv_chk.mjs';\n{js_driver_body}\nconsole.log(runSuite(initParticles, stepParticles, sumActiveFlags, stepPackets));\n"),
    )
    .unwrap();
    let out_chk = Command::new("node").current_dir(&dir).arg("run_chk.mjs").output().unwrap();
    assert!(out_chk.status.success(), "{}", String::from_utf8_lossy(&out_chk.stderr));
    assert_eq!(String::from_utf8_lossy(&out_chk.stdout).trim(), golden, "Arm 5 Force-checked JS mismatch");

    // Arm 6: Stock Node executing the raw `.ibx.ts` source via `@ibex/prelude`!
    let pre_dir = dir.join("node_modules").join("@ibex").join("prelude");
    std::fs::create_dir_all(&pre_dir).unwrap();
    std::fs::write(dir.join("package.json"), r#"{"type":"module"}"#).unwrap();
    std::fs::write(
        pre_dir.join("package.json"),
        r#"{"name":"@ibex/prelude","type":"module","exports":"./index.mjs"}"#,
    )
    .unwrap();
    std::fs::write(pre_dir.join("index.mjs"), crate::IBEX_TS_PRELUDE_JS).unwrap();
    std::fs::write(dir.join("sv_7arm.ibx.ts"), src).unwrap();
    std::fs::write(
        dir.join("run_node.mjs"),
        format!("import {{ initParticles, stepParticles, sumActiveFlags, stepPackets }} from './sv_7arm.ibx.ts';\n{js_driver_body}\nconsole.log(runSuite(initParticles, stepParticles, sumActiveFlags, stepPackets));\n"),
    )
    .unwrap();
    let out_node = Command::new("node").current_dir(&dir).arg("run_node.mjs").output().unwrap();
    assert!(out_node.status.success(), "Stock Node failed:\n{}", String::from_utf8_lossy(&out_node.stderr));
    assert_eq!(String::from_utf8_lossy(&out_node.stdout).trim(), golden, "Arm 6 Stock Node mismatch");

    // Arm 7: Freestanding zero-import `.wasm`!
    if WasmToolchain::probe().is_some() {
        let wasm_path = dir.join("sv_7arm.wasm");
        let wres = compile_wasm_module(&cm.module, &wasm_path, &WasmEmitOptions::default())
            .expect("compile StructView wasm");
        assert!(!wres.transcendentals.any(), "StructView rollback kernel must have zero imports");
        std::fs::write(
            dir.join("run_wasm.mjs"),
            format!("import {{ instantiate }} from './sv_7arm.wasm.mjs';\nconst m = await instantiate(new URL('./sv_7arm.wasm', import.meta.url));\n{js_driver_body}\nconsole.log(runSuite(m.initParticles, m.stepParticles, m.sumActiveFlags, m.stepPackets));\n"),
        )
        .unwrap();
        let out_wasm = Command::new("node").current_dir(&dir).arg("run_wasm.mjs").output().unwrap();
        assert!(out_wasm.status.success(), "Wasm failed:\n{}", String::from_utf8_lossy(&out_wasm.stderr));
        assert_eq!(String::from_utf8_lossy(&out_wasm.stdout).trim(), golden, "Arm 7 Freestanding Wasm mismatch");
    }

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v013_struct_view_w1_soundness_rejections_and_traps() {
    let dir = tmp_sv_dir("w1");

    let assert_code = |tag: &str, src: &str, code: &str| {
        let errs = check_and_certify(tag, src, false)
            .expect_err(&format!("{tag}: expected error {code}"));
        assert!(
            errs.iter().any(|d| d.code == code),
            "{tag}: expected {code}, got:\n{}",
            format_diagnostics_human(&errs)
        );
    };

    // 1. Brand forgery rejected (`IBX1086`)!
    assert_code(
        "brand_row.ibx.ts",
        r#"
type Meters = Brand<f64, "Meters">;
interface Bad { readonly d: Meters; }
const L = [["d", "f64"]] as const;
export function f(buf: In<Uint8Array>): f64 {
    const v = openStructView<Bad>(buf, L);
    return v.length > 0 ? unbrand(v[0].d) : 0.0;
}
"#,
        "IBX1086",
    );

    // 2. Ranged field rejected (`IBX1086`)!
    assert_code(
        "ranged_row.ibx.ts",
        r#"
interface Bad { readonly x: Ranged<0, 100>; }
const L = [["x", "i32"]] as const;
export function f(buf: In<Uint8Array>): i32 {
    const v = openStructView<Bad>(buf, L);
    return v.length > 0 ? v[0].x : 0;
}
"#,
        "IBX1086",
    );

    // 3. `i53` field rejected (`IBX1086`)!
    assert_code(
        "i53_row.ibx.ts",
        r#"
interface Bad { readonly ts: i53; }
const L = [["ts", "i64"]] as const;
export function f(buf: In<Uint8Array>): i32 {
    const v = openStructView<Bad>(buf, L);
    return v.length;
}
"#,
        "IBX1086",
    );

    // 4. Layout kind mismatch rejected (`IBX1086`)!
    assert_code(
        "kind_mismatch.ibx.ts",
        r#"
interface Pt { readonly x: f64; readonly y: i32; }
const L = [["x", "f32"], ["y", "u32"]] as const;
export function f(buf: In<Uint8Array>): i32 {
    const v = openStructView<Pt>(buf, L);
    return v.length;
}
"#,
        "IBX1086",
    );

    // 5. Bare escaping `const p = view[i]` rejected (`IBX1087`)!
    assert_code(
        "bare_row.ibx.ts",
        r#"
interface Pt { readonly x: f64; }
const L = [["x", "f64"]] as const;
export function f(buf: InOut<Uint8Array>): f64 {
    const v = openStructView<Pt>(buf, L);
    const p = v[0];
    return p.x;
}
"#,
        "IBX1087",
    );

    // 6. `StructView<Row>` as parameter type rejected (`IBX1087`)!
    assert_code(
        "param_sv.ibx.ts",
        r#"
interface Pt { readonly x: f64; }
export function f(v: StructView<Pt>): i32 { return v.length; }
"#,
        "IBX1087",
    );

    // 7. Mutating `In<Uint8Array>`-backed view rejected (`IBX1031`)!
    assert_code(
        "mut_in.ibx.ts",
        r#"
interface Pt { readonly x: f64; }
const L = [["x", "f64"]] as const;
export function f(buf: In<Uint8Array>): void {
    const v = openStructView<Pt>(buf, L);
    if (v.length > 0) v[0].x = 1.0;
}
"#,
        "IBX1031",
    );

    // 8. Reading `Out<Uint8Array>`-backed view rejected (`IBX1044`)!
    assert_code(
        "read_out.ibx.ts",
        r#"
interface Pt { readonly x: f64; }
const L = [["x", "f64"]] as const;
export function f(buf: Out<Uint8Array>): f64 {
    const v = openStructView<Pt>(buf, L);
    return v.length > 0 ? v[0].x : 0.0;
}
"#,
        "IBX1044",
    );

    // 9. Omitting divisibility precondition under `certify("no-trap")` rejected (`IBX2013`)!
    assert_code(
        "unproved_stride.ibx.ts",
        r#"
interface Pt { readonly x: f64; readonly y: f64; }
const L = [["x", "f64"], ["y", "f64"]] as const;
export function f(buf: In<Uint8Array>): f64 {
    certify("no-trap");
    const v = openStructView<Pt>(buf, L);
    let s: f64 = 0.0;
    for (let i: i32 = 0; i < v.length; i++) s += v[i].x;
    return s;
}
"#,
        "IBX2013",
    );

    // 10. Runtime W1 traps across C11, Compiled JS, Stock Node, and `.wasm`:
    //     - non-divisible byteLength -> IBX_TRAP_SLAB (3) / RangeError
    //     - i32-wrapping attack index `0x10000001` (`268435457 * 16 == 16 mod 2^32`) -> MUST TRAP!
    //     - aliased overlapping `Uint8Array` buffers -> IBX_TRAP_ALIAS (2) / RangeError!
    let trap_src = r#"
import { openStructView, type In, type InOut, type f64, type i32 } from "@ibex/prelude";

interface Vec2 { readonly x: f64; readonly y: f64; }
const VEC2_LAYOUT = [["x", "f64"], ["y", "f64"]] as const;

export function readAt(buf: In<Uint8Array>, idx: i32): f64 {
    const v = openStructView<Vec2>(buf, VEC2_LAYOUT);
    return v[idx].x;
}

export function copyScaled(src: In<Uint8Array>, dst: InOut<Uint8Array>, k: f64): void {
    const vs = openStructView<Vec2>(src, VEC2_LAYOUT);
    const vd = openStructView<Vec2>(dst, VEC2_LAYOUT);
    const n: i32 = vs.length < vd.length ? vs.length : vd.length;
    for (let i: i32 = 0; i < n; i++) {
        vd[i].x = vs[i].x * k;
        vd[i].y = vs[i].y * k;
    }
}
"#;
    let cm = check_and_certify("sv_traps.ibx.ts", trap_src, false).expect("check trap kernel");

    // C11 runtime trap verification
    let mut c_drv = emit_c(&cm.module, &CEmitOptions { emit_main: false, ..Default::default() });
    c_drv.push_str(
        r#"
#include <stdio.h>
int main(void) {
    uint8_t b17[17] = {0};
    uint8_t b32[32] = {0};
    double res = 0.0;
    const char *msg = NULL;
    uint32_t st_stride = ibx_readAt(b17, 17u, 0, &res, &msg);
    uint32_t st_wrap = ibx_readAt(b32, 32u, 268435457, &res, &msg);
    uint32_t st_neg = ibx_readAt(b32, 32u, -1, &res, &msg);
    uint32_t st_alias = ibx_copyScaled(b32, 32u, b32, 32u, 2.0, &msg);
    printf("%u|%u|%u|%u\n", st_stride, st_wrap, st_neg, st_alias);
    return 0;
}
"#,
    );
    let bin = dir.join("sv_traps_bin");
    compile_c_to_binary(&c_drv, &bin, &CEmitOptions::default()).expect("compile trap c11");
    let out = Command::new(&bin).output().expect("run trap c11");
    assert!(out.status.success());
    // IBX_TRAP_SLAB=3, IBX_TRAP_CODEC=5, IBX_TRAP_CODEC=5, IBX_TRAP_ALIAS=2!
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "3|5|5|2");

    // Compiled JS + Stock Node + Wasm runtime trap verification (all MUST throw RangeError!)
    let js_src = emit_js(&cm.module, &JsEmitOptions { esm_exports: true, ..Default::default() });
    std::fs::write(dir.join("traps_js.mjs"), &js_src).unwrap();
    let pre_dir = dir.join("node_modules").join("@ibex").join("prelude");
    std::fs::create_dir_all(&pre_dir).unwrap();
    std::fs::write(dir.join("package.json"), r#"{"type":"module"}"#).unwrap();
    std::fs::write(
        pre_dir.join("package.json"),
        r#"{"name":"@ibex/prelude","type":"module","exports":"./index.mjs"}"#,
    )
    .unwrap();
    std::fs::write(pre_dir.join("index.mjs"), crate::IBEX_TS_PRELUDE_JS).unwrap();
    std::fs::write(dir.join("sv_traps.ibx.ts"), trap_src).unwrap();

    let has_wasm = WasmToolchain::probe().is_some();
    if has_wasm {
        compile_wasm_module(&cm.module, &dir.join("traps.wasm"), &WasmEmitOptions::default())
            .expect("compile trap wasm");
    }

    let check_js = format!(
        r#"
import * as jsMod from './traps_js.mjs';
import * as nodeMod from './sv_traps.ibx.ts';
{}
function assertRangeErr(label, fn) {{
  let ok = false;
  try {{ fn(); }} catch (e) {{ ok = e instanceof RangeError; }}
  if (!ok) throw new Error('Expected RangeError for ' + label);
}}
for (const [name, m, checkAlias] of [
  ['js', jsMod, true],
  ['node', nodeMod, false],
  {}
]) {{
  assertRangeErr(name + ':stride', () => m.readAt(new Uint8Array(17), 0));
  assertRangeErr(name + ':wrap-idx', () => m.readAt(new Uint8Array(32), 268435457));
  assertRangeErr(name + ':neg-idx', () => m.readAt(new Uint8Array(32), -1));
  if (checkAlias) {{
    const shared = new Uint8Array(32);
    assertRangeErr(name + ':alias', () => m.copyScaled(shared, shared, 2.0));
  }}
}}
console.log('ALL_SV_TRAPS_OK');
"#,
        if has_wasm {
            "import { instantiate } from './traps.wasm.mjs';\nconst wasmMod = await instantiate(new URL('./traps.wasm', import.meta.url));"
        } else {
            ""
        },
        if has_wasm { "['wasm', wasmMod, true]," } else { "" }
    );
    std::fs::write(dir.join("check_traps.mjs"), check_js).unwrap();
    let jout = Command::new("node").current_dir(&dir).arg("check_traps.mjs").output().unwrap();
    assert!(jout.status.success(), "JS/Node/Wasm traps failed:\n{}", String::from_utf8_lossy(&jout.stderr));
    assert_eq!(String::from_utf8_lossy(&jout.stdout).trim(), "ALL_SV_TRAPS_OK");

    let _ = std::fs::remove_dir_all(&dir);
}
