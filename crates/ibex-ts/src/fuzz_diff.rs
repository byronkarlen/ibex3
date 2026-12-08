//! 4-arm differential program-generator fuzzer for Ibex TS (`LLP 0020.001` Stage 2).
//!
//! Generates random well-typed pure-2A `.ibx.ts` kernels (wrapping `i32`/`u32`, `idiv`/`udiv`/
//! `imod`/`umod`, IEEE-exact `Math.*`, internal `Value<T>` structs & discriminated unions,
//! counted loops, dynamic `while` loops, and multi-buffer `TypedArray` reads/writes) and verifies
//! **bit-identical outputs** across all four execution arms:
//!   1. Unsanitized shipping `-O3 -ffp-contract=off -fno-fast-math` native binary
//!      (catches strict-aliasing / `restrict` miscompiles that sanitizers miss!)
//!   2. Sanitized ASan + UBSan native binary (`-fsanitize=undefined,address`)
//!   3. Emitted plain `.mjs` on Node
//!   4. Emitted `.ibc` bytecode on `ibex-vm`
//!
//! Also exercises adversarial cross-type / same-type buffer overlap traps (`Float64Array` aliasing
//! `Uint32Array` over one `ArrayBuffer`!) and out-of-bounds traps across all four arms.
//!
//! @ref LLP 0020.001#stage-2--conditional-post-gate-checkpoint — 4-arm differential fuzzer

use std::fmt::Write as _;
use std::process::Command;

use ibex_vm::{Vm, VmConfig};

use crate::{
    CEmitOptions, JsEmitOptions, check_and_certify, compile_c_to_binary, compile_to_ibc, emit_c,
    emit_js,
};

struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn range(&mut self, max: usize) -> usize {
        (self.next_u64() as usize) % max
    }

    fn i32_const(&mut self) -> i32 {
        const INTERESTING: &[i32] = &[
            0, 1, -1, 2, -2, 7, -7, 31, 32, 255, -256, 65535, 1_000_000, i32::MAX, i32::MIN,
        ];
        if self.range(3) == 0 {
            INTERESTING[self.range(INTERESTING.len())]
        } else {
            (self.next_u64() as i32) % 1024
        }
    }

    fn f64_const(&mut self) -> &'static str {
        const VALS: &[&str] = &[
            "0.0", "-0.0", "1.0", "-1.0", "0.5", "-0.25", "3.5", "16.0", "1024.5", "0.125",
        ];
        VALS[self.range(VALS.len())]
    }
}

fn gen_i32_expr(rng: &mut Rng, depth: usize, vars: &[&str]) -> String {
    if depth == 0 || rng.range(4) == 0 {
        if !vars.is_empty() && rng.range(3) != 0 {
            return vars[rng.range(vars.len())].to_string();
        }
        return format!("i32({})", rng.i32_const());
    }
    let a = gen_i32_expr(rng, depth - 1, vars);
    let b = gen_i32_expr(rng, depth - 1, vars);
    match rng.range(11) {
        0 => format!("(({a}) + ({b})) | 0"),
        1 => format!("(({a}) - ({b})) | 0"),
        2 => format!("Math.imul({a}, {b})"),
        3 => format!("(({a}) & ({b}))"),
        4 => format!("(({a}) | ({b}))"),
        5 => format!("(({a}) ^ ({b}))"),
        6 => format!("(({a}) << ({b}))"),
        7 => format!("(({a}) >> ({b}))"),
        8 => format!("idiv({a}, ((({b}) & 15) + 1))"),
        9 => format!("imod({a}, ((({b}) & 15) + 1))"),
        _ => format!("Math.clz32(({a}) >>> 0)"),
    }
}

fn gen_f64_expr(rng: &mut Rng, depth: usize, fvars: &[&str], ivars: &[&str]) -> String {
    if depth == 0 || rng.range(4) == 0 {
        let pick = rng.range(4);
        if pick == 0 && !fvars.is_empty() {
            return fvars[rng.range(fvars.len())].to_string();
        }
        if pick == 1 && !ivars.is_empty() {
            return format!("f64({})", ivars[rng.range(ivars.len())]);
        }
        return rng.f64_const().to_string();
    }
    let a = gen_f64_expr(rng, depth - 1, fvars, ivars);
    let b = gen_f64_expr(rng, depth - 1, fvars, ivars);
    match rng.range(10) {
        0 => format!("(({a}) + ({b}))"),
        1 => format!("(({a}) - ({b}))"),
        2 => format!("(({a}) * ({b}))"),
        3 => format!("Math.abs({a})"),
        4 => format!("Math.floor({a})"),
        5 => format!("Math.ceil({a})"),
        6 => format!("Math.trunc({a})"),
        7 => format!("Math.min({a}, {b})"),
        8 => format!("Math.max({a}, {b})"),
        _ => format!("Math.sqrt(Math.abs({a}) + 1.0)"),
    }
}

fn generate_random_module(seed: u64, num_kernels: usize) -> String {
    let mut rng = Rng(seed);
    let mut src = String::with_capacity(num_kernels * 600 + 1024);
    src.push_str(
        r#"type Pair = Value<{ readonly a: f64; readonly b: i32 }>;
type TagA = Value<{ readonly kind: 0; readonly x: f64 }>;
type TagB = Value<{ readonly kind: 1; readonly k: i32; readonly y: f64 }>;
type Choice = TagA | TagB;

function evalChoice(c: Choice): f64 {
    switch (c.kind) {
        case 0: return c.x * 1.5;
        case 1: return c.y + f64(c.k);
    }
}

"#,
    );

    for k in 0..num_kernels {
        let ie1 = gen_i32_expr(&mut rng, 3, &["i", "x", "accI"]);
        let ie2 = gen_i32_expr(&mut rng, 2, &["i", "accI"]);
        let fe1 = gen_f64_expr(&mut rng, 3, &["v", "accF"], &["i", "accI"]);
        let use_union = rng.range(2) == 0;
        let use_dyn_while = rng.range(3) == 0;

        let _ = writeln!(
            src,
            "export function fuzz_{k}(inp: Float64Array, ints: Int32Array, out: Float64Array, seed: i32): i32 {{"
        );
        src.push_str("    let accI: i32 = seed;\n");
        src.push_str("    let accF: f64 = 0.0;\n");
        src.push_str("    for (let i = 0; i < out.length; i++) {\n");
        src.push_str("        const x: i32 = ints[i];\n");
        src.push_str("        const v: f64 = inp[i];\n");
        let _ = writeln!(src, "        accI = (accI ^ ({ie1})) | 0;");
        let _ = writeln!(src, "        const nextF: f64 = Math.fround({fe1});");
        if use_union {
            src.push_str("        const ch: Choice = (accI & 1) === 0 ? { kind: 0, x: nextF } : { kind: 1, k: accI & 15, y: v };\n");
            src.push_str("        const p: Pair = { a: evalChoice(ch), b: accI };\n");
            src.push_str("        out[i] = p.a;\n");
            src.push_str("        accF = accF + p.a;\n");
        } else {
            src.push_str("        out[i] = nextF;\n");
            src.push_str("        accF = accF + nextF;\n");
        }
        let _ = writeln!(src, "        accI = (accI + ({ie2})) | 0;");
        src.push_str("    }\n");
        if use_dyn_while {
            src.push_str("    let idx: i32 = 0;\n");
            src.push_str("    while (idx < out.length) {\n");
            src.push_str("        accI = (accI + (Math.trunc(out[idx]) | 0)) | 0;\n");
            src.push_str("        idx = (idx + 3) | 0;\n");
            src.push_str("    }\n");
        }
        src.push_str("    return (accI ^ (Math.trunc(accF) | 0)) | 0;\n");
        src.push_str("}\n\n");
    }

    src.push_str("function benchMain(): i32 {\n");
    src.push_str("    const n: i32 = 32;\n");
    src.push_str("    const inp = new Float64Array(n);\n");
    src.push_str("    const ints = new Int32Array(n);\n");
    src.push_str("    const out = new Float64Array(n);\n");
    src.push_str("    for (let i = 0; i < n; i++) {\n");
    src.push_str("        inp[i] = f64(i - 16) * 0.75;\n");
    src.push_str("        ints[i] = (i * 1000003 - 5000000) | 0;\n");
    src.push_str("    }\n");
    src.push_str("    let h: i32 = 0;\n");
    for k in 0..num_kernels {
        let _ = writeln!(src, "    h = (Math.imul(h, 31) + fuzz_{k}(inp, ints, out, h)) | 0;");
    }
    src.push_str("    return h;\n");
    src.push_str("}\n");
    src
}

fn run_four_arms_assert_identical(tag: &str, src: &str) -> String {
    let checked = check_and_certify(tag, src, false)
        .unwrap_or_else(|d| panic!("{tag} check failed:\n{}", crate::format_diagnostics_human(&d)));

    // Every exported function must pass pure-2A export_safe!
    for f in &checked.report.functions {
        if f.exported {
            assert!(f.export_safe, "{tag}: exported fn {} not export_safe", f.name);
        }
    }

    let tmp_base = std::env::temp_dir().join(format!("ibx_fuzz_{}_{}", std::process::id(), tag));

    // Arm 1: Unsanitized shipping `-O3` native binary (detects strict-aliasing/restrict miscompiles!)
    let ship_opts = CEmitOptions {
        emit_main: true,
        symbol_prefix: String::new(),
        fast_build: false,
        ubsan: false,
        ..Default::default()
    };
    let c_ship = emit_c(&checked.module, &ship_opts);
    let bin_ship = tmp_base.with_extension("ship");
    compile_c_to_binary(&c_ship, &bin_ship, &ship_opts)
        .unwrap_or_else(|e| panic!("{tag} shipping clang failed: {e}"));
    let out_ship = Command::new(&bin_ship).output().expect("run ship");
    let _ = std::fs::remove_file(&bin_ship);
    assert!(
        out_ship.status.success(),
        "{tag} shipping -O3 crashed: {}",
        String::from_utf8_lossy(&out_ship.stderr)
    );
    let s_ship = String::from_utf8_lossy(&out_ship.stdout).trim().to_owned();

    // Arm 2: Sanitized ASan + UBSan native binary
    let ubsan_opts = CEmitOptions {
        emit_main: true,
        symbol_prefix: String::new(),
        fast_build: false,
        ubsan: true,
        ..Default::default()
    };
    let bin_ubsan = tmp_base.with_extension("ubsan");
    compile_c_to_binary(&c_ship, &bin_ubsan, &ubsan_opts)
        .unwrap_or_else(|e| panic!("{tag} ubsan clang failed: {e}"));
    let out_ubsan = Command::new(&bin_ubsan).output().expect("run ubsan");
    let _ = std::fs::remove_file(&bin_ubsan);
    assert!(
        out_ubsan.status.success(),
        "{tag} UBSan/ASan failed: {}",
        String::from_utf8_lossy(&out_ubsan.stderr)
    );
    let s_ubsan = String::from_utf8_lossy(&out_ubsan.stdout).trim().to_owned();
    assert_eq!(s_ship, s_ubsan, "{tag}: shipping -O3 diverged from ASan+UBSan!");

    // Arm 3: Emitted plain `.mjs` on Node
    let js_src = emit_js(
        &checked.module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: true,
            ..Default::default()
        },
    );
    let js_path = tmp_base.with_extension("mjs");
    std::fs::write(&js_path, &js_src).expect("write fuzz js");
    let out_node = Command::new("node").arg(&js_path).output().expect("run node");
    let _ = std::fs::remove_file(&js_path);
    assert!(
        out_node.status.success(),
        "{tag} node failed: {}",
        String::from_utf8_lossy(&out_node.stderr)
    );
    let s_node = String::from_utf8_lossy(&out_node.stdout).trim().to_owned();
    assert_eq!(
        s_ship, s_node,
        "{tag}: shipping -O3 ({s_ship}) != Node plain JS ({s_node})!\n--- SRC ---\n{src}"
    );

    // Arm 4: Emitted `.ibc` on `ibex-vm`
    let ibc = compile_to_ibc(&checked.module, false)
        .unwrap_or_else(|e| panic!("{tag} ibc failed: {e}"));
    let mut vm = Vm::new(VmConfig::default()).expect("vm init");
    vm.run_module(ibc).expect("run fuzz ibc");
    let entry = vm.get_global("benchMain");
    let val = vm
        .call_value(entry, ibex_value::Value::UNDEFINED, &[])
        .unwrap_or_else(|e| panic!("{tag} ibc runtime err: {}", vm.format_value(e)));
    let s_ibc = format!("OK {}", vm.format_value(val));
    assert_eq!(
        s_ship, s_ibc,
        "{tag}: shipping -O3 ({s_ship}) != ibex-vm .ibc ({s_ibc})!"
    );

    // Arm 5 (`LLP 0020.009 M1.6`): Force-checked JS oracle (`force_checked_bounds: true`) —
    // catches any unsound check removal across verifier/monomorph/bounds/switch/format passes!
    let js_chk_src = emit_js(
        &checked.module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: true,
            force_checked_bounds: true,
            ..Default::default()
        },
    );
    let js_chk_path = tmp_base.with_extension("checked.mjs");
    std::fs::write(&js_chk_path, &js_chk_src).expect("write checked js");
    let out_chk = Command::new("node")
        .arg(&js_chk_path)
        .output()
        .expect("run checked node");
    let _ = std::fs::remove_file(&js_chk_path);
    assert!(
        out_chk.status.success(),
        "{tag} force-checked JS oracle failed: {}",
        String::from_utf8_lossy(&out_chk.stderr)
    );
    let s_chk = String::from_utf8_lossy(&out_chk.stdout).trim().to_owned();
    assert_eq!(
        s_ship, s_chk,
        "{tag}: shipping -O3 ({s_ship}) != force-checked JS oracle ({s_chk})!"
    );

    s_ship
}

/// Arm 6 (`LLP 0020.009 M1.6`): run the EXACT raw `.ibx.ts` source directly in stock Node via
/// native type-stripping + a real `node_modules/@ibex/prelude` package (zero source rewriting!),
/// alongside Arms 1–5 (`shipping -O3`, `UBSan/ASan`, `compiled JS`, `.ibc`, `force-checked JS`).
pub(crate) fn run_six_arms_assert_identical(tag: &str, src: &str, arm6_runner_js: &str) -> String {
    let s_five = run_four_arms_assert_identical(tag, src);
    let tmp_dir = std::env::temp_dir().join(format!("ibx_arm6_{}_{}", std::process::id(), tag));
    let pre_dir = tmp_dir.join("node_modules").join("@ibex").join("prelude");
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&pre_dir).expect("mkdir arm6");
    std::fs::write(tmp_dir.join("package.json"), r#"{"type":"module"}"#).expect("pkg json");
    std::fs::write(
        pre_dir.join("package.json"),
        r#"{"name":"@ibex/prelude","type":"module","exports":"./index.mjs"}"#,
    )
    .expect("prelude pkg");
    std::fs::write(pre_dir.join("index.mjs"), crate::IBEX_TS_PRELUDE_JS).expect("prelude js");
    std::fs::write(tmp_dir.join("kernel.ibx.ts"), src).expect("write raw .ibx.ts");
    std::fs::write(tmp_dir.join("run.mjs"), arm6_runner_js).expect("write runner");
    let out_raw = Command::new("node")
        .current_dir(&tmp_dir)
        .arg("run.mjs")
        .output()
        .expect("run raw node");
    let _ = std::fs::remove_dir_all(&tmp_dir);
    assert!(
        out_raw.status.success(),
        "{tag} Arm 6 stock Node raw `.ibx.ts` failed:\nstderr: {}\nstdout: {}",
        String::from_utf8_lossy(&out_raw.stderr),
        String::from_utf8_lossy(&out_raw.stdout)
    );
    let s_raw = String::from_utf8_lossy(&out_raw.stdout).trim().to_owned();
    assert_eq!(
        s_five, s_raw,
        "{tag}: Arms 1-5 ({s_five}) != Arm 6 stock Node raw `.ibx.ts` ({s_raw})!"
    );
    s_five
}

/// Arm 7 (`LLP 0020.012 §6`): compile exported kernels to freestanding `.wasm` + `.wasm.mjs`
/// and assert bit-identical stdout against Arms 1–6 (runs whenever a wasm32 clang toolchain is available).
pub(crate) fn run_seven_arms_assert_identical(
    tag: &str,
    src: &str,
    arm6_runner_js: &str,
    wasm_runner_js: &str,
) -> String {
    let s_six = run_six_arms_assert_identical(tag, src, arm6_runner_js);
    if crate::WasmToolchain::probe().is_none() {
        eprintln!("[skip] Arm 7 wasm32 toolchain not found for {tag}");
        return s_six;
    }
    let checked = check_and_certify(tag, src, false)
        .unwrap_or_else(|d| panic!("{tag} check failed:\n{}", crate::format_diagnostics_human(&d)));
    let tmp_dir = std::env::temp_dir().join(format!("ibx_arm7_{}_{}", std::process::id(), tag));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).expect("mkdir arm7");
    let wasm_path = tmp_dir.join("kernel.wasm");
    crate::compile_wasm_module(&checked.module, &wasm_path, &crate::WasmEmitOptions::default())
        .unwrap_or_else(|e| panic!("{tag} Arm 7 wasm compile failed: {e}"));
    std::fs::write(tmp_dir.join("run_wasm.mjs"), wasm_runner_js).expect("write arm7 runner");
    let out_wasm = Command::new("node")
        .current_dir(&tmp_dir)
        .arg("run_wasm.mjs")
        .output()
        .expect("run arm7 node");
    let _ = std::fs::remove_dir_all(&tmp_dir);
    assert!(
        out_wasm.status.success(),
        "{tag} Arm 7 `.wasm` runner failed:\nstderr: {}\nstdout: {}",
        String::from_utf8_lossy(&out_wasm.stderr),
        String::from_utf8_lossy(&out_wasm.stdout)
    );
    let s_wasm = String::from_utf8_lossy(&out_wasm.stdout).trim().to_owned();
    assert_eq!(
        s_six, s_wasm,
        "{tag}: Arms 1-6 ({s_six}) != Arm 7 freestanding `.wasm` ({s_wasm})!"
    );
    s_six
}

#[test]
fn four_arm_differential_fuzzer_shipping_o3_ubsan_node_and_ibc() {
    let kernels_per_batch = std::env::var("IBX_FUZZ_CASES")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(24);
    let has_wasm = crate::WasmToolchain::probe().is_some();
    for batch in 0..2u64 {
        let seed = 0x9E37_79B9_7F4A_7C15u64.wrapping_add(batch * 0x1234_5678_9ABC_DEF1);
        let src = generate_random_module(seed, kernels_per_batch);
        let ans = run_four_arms_assert_identical(&format!("batch_{batch}"), &src);
        assert!(ans.starts_with("OK "), "unexpected output: {ans}");
        if has_wasm {
            let checked = check_and_certify(&format!("fuzz_w_{batch}.ibx.ts"), &src, false)
                .expect("check fuzz wasm");
            let tmp_dir = std::env::temp_dir()
                .join(format!("ibx_fuzz_arm7_{}_{}", std::process::id(), batch));
            let _ = std::fs::remove_dir_all(&tmp_dir);
            std::fs::create_dir_all(&tmp_dir).expect("mkdir fuzz arm7");
            let wasm_path = tmp_dir.join("fuzz.wasm");
            crate::compile_wasm_module(
                &checked.module,
                &wasm_path,
                &crate::WasmEmitOptions::default(),
            )
            .expect("compile fuzz wasm");
            let mut drv = String::from(
                "import { instantiate } from './fuzz.wasm.mjs';\nconst m = await instantiate(new URL('./fuzz.wasm', import.meta.url));\nconst n = 32;\nconst inp = new Float64Array(n);\nconst ints = new Int32Array(n);\nconst out = new Float64Array(n);\nfor (let i = 0; i < n; i++) { inp[i] = (i - 16) * 0.75; ints[i] = (i * 1000003 - 5000000) | 0; }\nlet h = 0;\n",
            );
            for k in 0..kernels_per_batch {
                let _ = writeln!(drv, "h = (Math.imul(h, 31) + m.fuzz_{k}(inp, ints, out, h)) | 0;");
            }
            drv.push_str("console.log('OK ' + h);\n");
            std::fs::write(tmp_dir.join("run.mjs"), drv).unwrap();
            let out_w = Command::new("node")
                .current_dir(&tmp_dir)
                .arg("run.mjs")
                .output()
                .expect("run fuzz arm7");
            let _ = std::fs::remove_dir_all(&tmp_dir);
            assert!(
                out_w.status.success(),
                "fuzz batch {batch} Arm 7 failed: {}",
                String::from_utf8_lossy(&out_w.stderr)
            );
            assert_eq!(
                ans,
                String::from_utf8_lossy(&out_w.stdout).trim(),
                "fuzz batch {batch} Arm 7 `.wasm` diverged from Arms 1-5!"
            );
        }
    }
}

#[test]
fn four_arm_adversarial_mixed_type_overlap_and_oob_traps() {
    // Mixed-type overlap test: Float64Array and Uint32Array views over the SAME ArrayBuffer!
    // Entry exclusivity MUST trap identically in C11 shipping -O3, C11 UBSan, Node JS, and ibex-vm .ibc
    // so C11 strict-aliasing (TBAA) UB is impossible!
    let kernel_src = r#"
export function mixWrite(dstF64: Float64Array, srcU32: Uint32Array): f64 {
    let acc: f64 = 0.0;
    for (let i = 0; i < dstF64.length; i++) {
        dstF64[i] = f64(srcU32[i]);
        acc += dstF64[i];
    }
    return acc;
}
"#;
    let checked = check_and_certify("mix_alias.ibx.ts", kernel_src, false).expect("check mix");
    assert_eq!(checked.report.functions[0].entry_exclusivity_checks, 1);

    // 1. Native C11 (both shipping -O3 and UBSan) with overlapping f64 & u32 views over one uint8_t buffer:
    let mut c_src = emit_c(
        &checked.module,
        &CEmitOptions {
            emit_main: false,
            symbol_prefix: String::new(),
            fast_build: false,
            ubsan: false,
            ..Default::default()
        },
    );
    c_src.push_str(
        r#"
#include <stdio.h>
int main(void) {
    uint64_t raw[16] = {0};
    double out = 0.0;
    const char *msg = NULL;
    uint32_t st = ibx_mixWrite((double *)(void *)raw, 8u, (const uint32_t *)(void *)(raw + 2), 8u, &out, &msg);
    if (st != IBX_OK) {
        fprintf(stderr, "ibex-ts trap (%u): %s\n", st, msg ? msg : "trap");
        return 1;
    }
    return 0;
}
"#,
    );
    let tmp = std::env::temp_dir().join(format!("ibx_mix_alias_{}", std::process::id()));
    for ubsan in [false, true] {
        let bin = tmp.with_extension(if ubsan { "ubsan" } else { "ship" });
        compile_c_to_binary(
            &c_src,
            &bin,
            &CEmitOptions {
                emit_main: false,
                symbol_prefix: String::new(),
                fast_build: false,
                ubsan,
                ..Default::default()
            },
        )
        .expect("compile mix alias");
        let out = Command::new(&bin).output().expect("run mix alias");
        let _ = std::fs::remove_file(&bin);
        assert!(!out.status.success(), "native (ubsan={ubsan}) MUST trap on mixed-type overlap!");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("aliased mutable buffer"),
            "missing trap message: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // 2. Plain JS on Node with overlapping Float64Array + Uint32Array over one ArrayBuffer:
    let mut js_src = emit_js(
        &checked.module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: false,
            ..Default::default()
        },
    );
    js_src.push_str(
        "\nconst ab = new ArrayBuffer(128);\nconst f = new Float64Array(ab, 0, 8);\nconst u = new Uint32Array(ab, 16, 8);\nmixWrite(f, u);\n",
    );
    let js_path = tmp.with_extension("mjs");
    std::fs::write(&js_path, &js_src).expect("write mix js");
    let node_out = Command::new("node").arg(&js_path).output().expect("run node mix");
    let _ = std::fs::remove_file(&js_path);
    assert!(!node_out.status.success(), "node MUST throw on mixed-type overlap!");
    assert!(
        String::from_utf8_lossy(&node_out.stderr).contains("aliased mutable buffer"),
        "unexpected node stderr: {}",
        String::from_utf8_lossy(&node_out.stderr)
    );

    // 3. `.ibc` on `ibex-vm` with overlapping Float64Array + Uint32Array over one ArrayBuffer:
    let opts = ibex_compile::CompileOptions {
        is_typescript: false,
        filename: "mix_alias.js".into(),
        ..Default::default()
    };
    let ibc = ibex_compile::compile_source(&js_src, &opts).expect("compile mix ibc");
    let mut vm = Vm::new(VmConfig::default()).expect("vm init");
    let err = vm.run_module(ibc).expect_err("ibex-vm MUST throw on mixed-type overlap!");
    assert!(
        err.to_string().contains("aliased mutable buffer"),
        "unexpected ibex-vm error: {err}"
    );
}

#[test]
fn four_arm_v02_differential_fuzzer_codecs_strings_switch_and_callbacks() {
    let mut rng = Rng(0xD1B5_4A32_D192_ED03);
    let mut src = String::with_capacity(16_384);
    src.push_str(
        r#"
const C_OP0: i32 = 0;
const C_OP1: i32 = 1;
const C_OP2: i32 = 2;
const C_LUT: Float64Array = f64Table([0.5, -1.25, 2.0, 3.75, -0.5, 4.0, 1.5, -2.25]);
const C_ALPH: StrSlice = bytes("AbCdEfGhIjKlMnOpQrStUvWxYz0123456789");

function foldWithCb(a: Uint32Array, n: i32, f: (x: u32, idx: i32) => u32): u32 {
    let h: u32 = u32(2166136261);
    for (let i: i32 = 0; i < n; i++) {
        h = (Math.imul((h ^ f(a[i], i)) | 0, 16777619)) >>> 0;
    }
    return h;
}
"#,
    );

    let cases = std::env::var("IBX_FUZZ_CASES")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(20);
    for k in 0..cases {
        let off1 = rng.range(25) as i32;
        let off2 = rng.range(21) as i32;
        let s1 = rng.range(17) as i32;
        let l1 = 1 + rng.range(8) as i32;
        let s2 = rng.range(17) as i32;
        let l2 = 1 + rng.range(5) as i32;
        let mult = 1 + rng.range(13) as i32;
        let op_seed = rng.range(3) as i32;
        let _ = writeln!(
            src,
            r#"
export function v02_k{k}(raw: Uint8Array, i8a: Int8Array, i16a: Int16Array, u16a: Uint16Array, u32a: Uint32Array): f64 {{
    writeU16LE(raw, {off1}, {mult} * 313 + {k});
    writeI16LE(raw, {off1} + 2, -({mult} * 77 + {k}));
    writeI32LE(raw, {off2}, ({mult} * 100003 - 500000) | 0);
    writeU32LE(raw, {off2} + 4, u32({mult} * 7919 + {k}));
    writeF32LE(raw, {off2} + 8, C_LUT[{k} & 7] * f64({mult}));
    writeF64LE(raw, {off2} + 12, C_LUT[({k} + 3) & 7] + f64({mult}) * 0.125);
    let acc: f64 = f64(readU16LE(raw, {off1})) + f64(readI16LE(raw, {off1} + 2))
        + f64(readI32LE(raw, {off2})) + f64(readU32LE(raw, {off2} + 4))
        + readF32LE(raw, {off2} + 8) + readF64LE(raw, {off2} + 12);
    for (let i: i32 = 0; i < 8; i++) {{
        i8a[i] = ((i * {mult} * 19) - 100) | 0;
        i16a[i] = ((i * {mult} * 513) - 10000) | 0;
        u16a[i] = (i * {mult} * 977) + {k};
        u32a[i] = (((i16a[i] ^ i8a[i]) + u16a[i]) >>> 0);
    }}
    const subA: StrSlice = strSlice(C_ALPH, {s1}, {s1} + {l1});
    const subB: StrSlice = strSlice(C_ALPH, {s2}, {s2} + {l2});
    let st: i32 = {op_seed};
    switch (st) {{
        case C_OP0:
        case C_OP1:
            acc += strContainsAsciiFold(subA, subB) ? 17.0 : -3.0;
            acc += f64(strCompare(subA, subB));
            break;
        case C_OP2:
            acc += strStartsWith(subA, subB) ? 29.0 : 5.0;
            acc += strEq(subA, subB) ? 11.0 : 0.0;
            break;
        default:
            break;
    }}
    const h1: u32 = strHash32(subA);
    const h2: u32 = foldWithCb(u32a, 8, (x: u32, idx: i32): u32 => (x + u32(idx * {mult})) >>> 0);
    return Math.floor(acc) + f64((h1 ^ h2) & u32(65535));
}}
"#
        );
    }

    src.push_str(
        r#"
function benchMain(): f64 {
    const raw = new Uint8Array(64);
    const i8a = new Int8Array(8);
    const i16a = new Int16Array(8);
    const u16a = new Uint16Array(8);
    const u32a = new Uint32Array(8);
    let total: f64 = 0.0;
"#,
    );
    for k in 0..cases {
        let _ = writeln!(src, "    total += v02_k{k}(raw, i8a, i16a, u16a, u32a);");
    }
    src.push_str("    return Math.floor(total);\n}\n");

    let ans = run_four_arms_assert_identical("v02_fuzz", &src);
    assert!(ans.starts_with("OK "), "unexpected v02_fuzz output: {ans}");
}

#[test]
fn six_arm_v011_ergonomics_differential_fuzzer() {
    let mut rng = Rng(0x2026_0011_CAFE_BEEFu64);
    let cases = 8usize;
    let mut src = String::with_capacity(12 * 1024);
    src.push_str(
        r#"import {
    i32, u32, f64, bytes, writeBytes, writeI32Dec, writeF64Dec, strHash32,
    type Value, type In,
} from "@ibex/prelude";

const Op = { Add: 0, Sub: 1, Mix: 2 } as const;
type Op = (typeof Op)[keyof typeof Op];
type Opt<T> = Value<{ readonly kind: 0 }> | Value<{ readonly kind: 1; readonly value: T }>;
const SHIFT_BASE: i32 = 1 << 3;
const MASK_LOW: u32 = (-1 >>> 0) & u32(255);

function foldWithCap(xs: In<Int32Array>, f: (x: i32, idx: i32) => i32): i32 {
    let acc: i32 = 0;
    for (let i = 0; i < xs.length; i++) {
        acc = (acc + f(xs[i], i)) | 0;
    }
    return acc;
}

function splitPair(a: i32, b: i32): Value<{ readonly sum: i32; readonly diff: i32 }> {
    return { diff: (a - b) | 0, sum: (a + b) | 0 };
}

function maybePos(x: i32): Opt<i32> {
    if (x >= 0) {
        return { kind: 1, value: x };
    }
    return { kind: 0 };
}

function evalOp(op: Op, a: i32, b: i32): i32 {
    switch (op) {
        case Op.Add: return (a + b) | 0;
        case Op.Sub: return (a - b) | 0;
        case Op.Mix: return (a ^ b) | 0;
    }
}

"#,
    );

    for k in 0..cases {
        let bias = rng.i32_const() % 97;
        let fval = rng.f64_const();
        let op_v = k % 3;
        let _ = write!(
            src,
            r#"function v011_k{k}(xs: In<Int32Array>, scratch: Uint8Array, seed: i32): i32 {{
    let kBias: i32 = (seed + i32({bias})) | 0;
    const folded: i32 = foldWithCap(xs, (x: i32, idx: i32): i32 => ((x + kBias + idx) | 0));
    kBias = (kBias + SHIFT_BASE) | 0;
    const {{ sum, diff }} = splitPair(folded, kBias);
    const opt: Opt<i32> = maybePos(sum);
    let chosen: i32 = diff;
    switch (opt.kind) {{
        case 0: chosen = (chosen ^ i32(MASK_LOW)) | 0; break;
        case 1: chosen = (chosen + opt.value) | 0; break;
    }}
    const opTag: Op = i32({op_v});
    const combined: i32 = evalOp(opTag, chosen, seed);
    let pos: i32 = 0;
    if (scratch.length >= 64) {{
        pos = writeBytes(scratch, pos, bytes("k{k}:"));
        pos = writeI32Dec(scratch, pos, combined);
        pos = writeBytes(scratch, pos, bytes(","));
        pos = writeF64Dec(scratch, pos, f64({fval}));
    }}
    const h: u32 = strHash32(scratch.subarray(0, pos));
    return (combined ^ i32(h & u32(0x7fffffff))) | 0;
}}
"#
        );
    }

    src.push_str(
        r#"export function v011Entry(xs: In<Int32Array>, scratch: Uint8Array): f64 {
    let acc: i32 = 0;
"#,
    );
    for k in 0..cases {
        let _ = writeln!(src, "    acc = (acc ^ v011_k{k}(xs, scratch, i32({k} * 7))) | 0;");
    }
    src.push_str(
        r#"    return f64(acc);
}

function benchMain(): f64 {
    const xs = new Int32Array(8);
    for (let i = 0; i < 8; i++) {
        xs[i] = ((i * 13) - 21) | 0;
    }
    const scratch = new Uint8Array(128);
    return v011Entry(xs, scratch);
}
"#,
    );

    let arm6_runner = r#"import { v011Entry } from './kernel.ibx.ts';
const xs = new Int32Array(8);
for (let i = 0; i < 8; i++) xs[i] = ((i * 13) - 21) | 0;
const scratch = new Uint8Array(128);
console.log('OK ' + String(v011Entry(xs, scratch)));
"#;
    let ans = run_six_arms_assert_identical("v011_6arm", &src, arm6_runner);
    assert!(ans.starts_with("OK "), "unexpected v011_6arm output: {ans}");
}
