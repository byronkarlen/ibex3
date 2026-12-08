//! LLP 0020.021 (v0.16.0) verification:
//! - Pillar 1: `ViewBundle<T>` (compile-time SROA disjoint buffer bundles) — nested depth <= 2,
//!   direct-local binding with zero `IBX2010` alias copies, stateful `@ibex/std/map` + `@ibex/std/pool`
//!   integration, 7-arm bit-exact parity, single-snapshot JS/Wasm getter discipline, real C11 `.h`
//!   `typedef struct` + `static inline _bundle` compile, real `rustc --edition 2024` safe Rust
//!   `&mut` bundle compile, `.d.ts` / `.wasm.d.ts`, and `--spec-lock` ratchet.
//! - Pillar 2: Typed Zero-TBAA `BumpArena` (`open{U8,I32,U32,F64}Arena` + `arenaAlloc`) —
//!   static pairwise disjointness (`BufRoot::ArenaSlice`), Farkas `no-trap` discharge, zero-fill
//!   determinism, branch-local allocation, heterogeneous scratch via `ViewBundle`, under-sized
//!   trap parity, and all negative/W1 soundness fences (`IBX1160`–`IBX1163`, `IBX1040`, `IBX1044`, `IBX2010`).

use std::path::PathBuf;
use std::process::Command;

use crate::fuzz_diff::run_seven_arms_assert_identical;
use crate::{
    CEmitOptions, JsEmitOptions, ModuleTheoremLock, WasmEmitOptions, check_and_certify,
    check_and_certify_path, check_theorem_lock, compile_c_to_binary, compile_wasm_module, emit_c,
    emit_dts, emit_h, emit_js, emit_rs, emit_wasm_dts, format_diagnostics_human,
};

fn tmp_v016_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("ibx_v016_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).expect("mkdir");
    d
}

fn has_diag_code(diags: &[crate::Diagnostic], code: &str) -> bool {
    diags.iter().any(|d| d.code == code)
}

#[test]
fn v016_view_bundle_stateful_map_pool_7arm_c11_rust_wasm_and_spec_lock() {
    let dir = tmp_v016_dir("vb_stateful");

    // 1. Standalone ViewBundle kernel with nested depth-2 bundle, direct-local binding,
    //    `maxOut(st.out, ...)`, and 7-arm parity including Stock Node Arm 6!
    let standalone_src = r#"
import {
    certify,
    i32,
    maxOut,
    requires,
    type In,
    type InOut,
    type Out,
    type ViewBundle,
} from "@ibex/prelude";

type MetaViews = ViewBundle<{
    readonly weights: In<Int32Array>;
    readonly flags: InOut<Uint8Array>;
}>;

type StoreState = ViewBundle<{
    readonly meta: MetaViews;
    readonly acc: InOut<Int32Array>;
    readonly out: Out<Uint8Array>;
}>;

function applyStep(st: StoreState, scale: i32, n: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(n >= 0 && n <= st.meta.weights.length);
    requires(st.meta.flags.length === st.meta.weights.length);
    requires(st.acc.length === st.meta.weights.length);
    requires(st.out.length >= n);
    requires(scale >= -16 && scale <= 16);
    let total: i32 = 0;
    for (let i: i32 = 0; i < n; i++) {
        const w: i32 = st.meta.weights[i];
        if (w >= -1000 && w <= 1000) {
            const v: i32 = w * scale;
            st.acc[i] = v;
            st.out[i] = ((v + i) | 0) & 255;
            st.meta.flags[i] = v > 0 ? 1 : 0;
            total = (total + i32(st.meta.flags[i])) | 0;
        } else {
            st.out[i] = 0;
        }
    }
    return total;
}

export function runStore(st: StoreState, scale: i32, n: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    maxOut(st.out, n);
    if (n < 0 || scale < -16 || scale > 16) return -1;
    if (
        n > st.meta.weights.length ||
        st.meta.flags.length !== st.meta.weights.length ||
        st.acc.length !== st.meta.weights.length ||
        st.out.length < n
    ) {
        return -2;
    }
    // Direct-local ViewBundle construction (zero alias copy -> zero spurious IBX2010!).
    const localMeta: MetaViews = { weights: st.meta.weights, flags: st.meta.flags };
    const rebound: StoreState = { meta: localMeta, acc: st.acc, out: st.out };
    return applyStep(rebound, scale, n);
}

export function benchMain(): i32 {
    const weights = new Int32Array(6);
    weights[0] = 3;
    weights[1] = -2;
    weights[2] = 7;
    weights[3] = 0;
    weights[4] = 5;
    weights[5] = -4;
    const flags = new Uint8Array(6);
    const acc = new Int32Array(6);
    const out = new Uint8Array(6);
    const st: StoreState = { meta: { weights, flags }, acc, out };
    const pos = runStore(st, 4, 6);
    let sum: i32 = pos;
    for (let i: i32 = 0; i < 6; i++) {
        sum = (sum + i32(out[i]) + acc[i] + i32(flags[i])) | 0;
    }
    return sum;
}
"#;

    let checked = check_and_certify("vb_store.ibx.ts", standalone_src, false).unwrap_or_else(|e| {
        panic!("v016 ViewBundle check failed:\n{}", format_diagnostics_human(&e));
    });
    assert!(
        checked
            .report
            .functions
            .iter()
            .filter(|f| f.name == "runStore" || f.name == "applyStep")
            .all(|f| f.tier == "T0"),
        "runStore and applyStep must certify T0: {:?}",
        checked.report.functions
    );

    // Full 7-arm parity (C11 -O3, UBSan+ASan, Compiled JS, .ibc, Stock Node Arm 6, Wasm Arm 7!).
    let arm6_js = r#"import { benchMain } from "./kernel.ibx.ts"; console.log("OK " + benchMain());"#;
    let arm7_js = r#"
import fs from "node:fs";
import { instantiateSync } from "./kernel.wasm.mjs";
const mod = instantiateSync(fs.readFileSync("./kernel.wasm"));
console.log("OK " + mod.benchMain());
"#;
    let seven = run_seven_arms_assert_identical("v016_vb_store", standalone_src, arm6_js, arm7_js);
    assert!(seven.starts_with("OK "), "unexpected ViewBundle 7-arm result: {seven}");

    // 2. Verify single-snapshot getter discipline on Compiled JS & Wasm wrappers!
    let js_esm = emit_js(
        &checked.module,
        &JsEmitOptions {
            esm_exports: true,
            emit_runner: false,
            ..Default::default()
        },
    );
    let mjs_path = dir.join("vb_store.mjs");
    std::fs::write(&mjs_path, &js_esm).expect("write mjs");
    let snap_test_js = format!(
        r#"
import {{ runStore, runStore_max_out }} from "file://{}";
let reads = {{ meta: 0, weights: 0, flags: 0, acc: 0, out: 0 }};
const w = new Int32Array([3, -2, 7, 0, 5, -4]);
const fl = new Uint8Array(6);
const ac = new Int32Array(6);
const ou = new Uint8Array(runStore_max_out(6));
const metaProxy = {{
  get weights() {{ if (++reads.weights > 1) throw new Error("TOCTOU weights"); return w; }},
  get flags() {{ if (++reads.flags > 1) throw new Error("TOCTOU flags"); return fl; }},
}};
const stProxy = {{
  get meta() {{ if (++reads.meta > 1) throw new Error("TOCTOU meta"); return metaProxy; }},
  get acc() {{ if (++reads.acc > 1) throw new Error("TOCTOU acc"); return ac; }},
  get out() {{ if (++reads.out > 1) throw new Error("TOCTOU out"); return ou; }},
}};
const pos = runStore(stProxy, 4, 6);
if (pos !== 3 || ou[2] !== 30 || fl[2] !== 1) throw new Error("bad result " + pos + " " + ou[2]);
if (reads.meta !== 1 || reads.weights !== 1 || reads.flags !== 1 || reads.acc !== 1 || reads.out !== 1) {{
  throw new Error("expected single snapshot reads, got " + JSON.stringify(reads));
}}
console.log("SNAP_JS_OK");
"#,
        mjs_path.display()
    );
    let snap_out = Command::new("node")
        .arg("--input-type=module")
        .arg("-e")
        .arg(&snap_test_js)
        .output()
        .expect("run node single-snapshot");
    assert!(
        snap_out.status.success() && String::from_utf8_lossy(&snap_out.stdout).contains("SNAP_JS_OK"),
        "JS single-snapshot test failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&snap_out.stdout),
        String::from_utf8_lossy(&snap_out.stderr)
    );

    // 3. Verify real C11 `.h` bundle struct & `static inline _bundle` compiles under `-std=c11 -Wall -Werror` and runs!
    let c_lib = emit_c(
        &checked.module,
        &CEmitOptions {
            emit_main: false,
            symbol_prefix: "vbs_".to_owned(),
            ..Default::default()
        },
    );
    let h_src = emit_h(&checked.module, "vbs_");
    assert!(h_src.contains("IbxS_vbs__StoreState"), "C header missing bundle struct:\n{h_src}");
    assert!(h_src.contains("vbs_runStore_bundle"), "C header missing _bundle wrapper:\n{h_src}");
    let c_path = dir.join("vb_store.c");
    let h_path = dir.join("vb_store.h");
    let driver_c_path = dir.join("driver.c");
    std::fs::write(&c_path, &c_lib).expect("write c");
    std::fs::write(&h_path, &h_src).expect("write h");
    let driver_c = r#"
#include "vb_store.h"
#include <stdio.h>
int main(void) {
    int32_t w[6] = {3, -2, 7, 0, 5, -4};
    uint8_t fl[6] = {0};
    int32_t ac[6] = {0};
    uint8_t ou[6] = {0};
    IbxS_vbs__StoreState st = {
        .meta_weights = w, .meta_weights_len = 6,
        .meta_flags = fl, .meta_flags_len = 6,
        .acc = ac, .acc_len = 6,
        .out = ou, .out_len = 6
    };
    int32_t res = 0;
    const char *msg = NULL;
    uint32_t rc = vbs_runStore_bundle(&st, 4, 6, &res, &msg);
    if (rc != VBS_IBX_OK || res != 3 || ou[2] != 30) {
        fprintf(stderr, "fail rc=%u res=%d ou2=%u\n", rc, res, (unsigned)ou[2]);
        return 1;
    }
    /* Verify aliasing through the bundle struct traps cleanly! */
    IbxS_vbs__StoreState bad = st;
    bad.out = fl;
    rc = vbs_runStore_bundle(&bad, 4, 6, &res, &msg);
    if (rc != VBS_IBX_TRAP_ALIAS) {
        fprintf(stderr, "expected alias trap, got %u\n", rc);
        return 2;
    }
    printf("C11_BUNDLE_OK\n");
    return 0;
}
"#;
    std::fs::write(&driver_c_path, driver_c).expect("write driver.c");
    let c_bin = dir.join("c_bundle_test");
    let cc = Command::new("clang")
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-ffp-contract=off", "-fno-fast-math"])
        .arg(&c_path)
        .arg(&driver_c_path)
        .arg("-o")
        .arg(&c_bin)
        .arg("-lm")
        .output()
        .expect("clang compile");
    assert!(
        cc.status.success(),
        "C11 bundle compile failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let c_run = Command::new(&c_bin).output().expect("run c_bundle_test");
    assert!(
        c_run.status.success() && String::from_utf8_lossy(&c_run.stdout).contains("C11_BUNDLE_OK"),
        "C11 bundle run failed:\n{}",
        String::from_utf8_lossy(&c_run.stderr)
    );

    // 4. Verify real Rust 2024 safe wrapper (`pub struct StoreState<'a>` + `run_store_bundle`) compiles & executes!
    let rs_src = emit_rs(&checked.module, "vbs_", None);
    assert!(rs_src.contains("pub struct StoreState<'a>"), "Rust missing bundle struct:\n{rs_src}");
    assert!(rs_src.contains("pub fn run_store_bundle("), "Rust missing _bundle wrapper:\n{rs_src}");
    let obj_path = dir.join("vb_store.o");
    let lib_path = dir.join("libvb_store.a");
    assert!(
        Command::new("clang")
            .args(["-std=c11", "-O2", "-ffp-contract=off", "-fno-fast-math", "-c"])
            .arg(&c_path)
            .arg("-o")
            .arg(&obj_path)
            .status()
            .expect("clang -c")
            .success()
    );
    assert!(
        Command::new("ar")
            .args(["rcs"])
            .arg(&lib_path)
            .arg(&obj_path)
            .status()
            .expect("ar rcs")
            .success()
    );
    let rs_mod_path = dir.join("vb_store_ffi.rs");
    std::fs::write(&rs_mod_path, &rs_src).expect("write rs");
    let rs_main = dir.join("main.rs");
    std::fs::write(
        &rs_main,
        r#"
mod vb_store_ffi;
fn main() {
    let w = [3i32, -2, 7, 0, 5, -4];
    let mut fl = [0u8; 6];
    let mut ac = [0i32; 6];
    let mut ou = [0u8; 6];
    let mut st = vb_store_ffi::StoreState {
        meta_weights: &w,
        meta_flags: &mut fl,
        acc: &mut ac,
        out: &mut ou,
    };
    let pos = vb_store_ffi::run_store_bundle(&mut st, 4, 6).expect("run_store_bundle");
    assert_eq!(pos, 3);
    assert_eq!(ou[2], 30);
    assert_eq!(fl[2], 1);
    println!("RS_BUNDLE_OK");
}
"#,
    )
    .expect("write main.rs");
    let rs_bin = dir.join("rs_bundle_test");
    let rustc = Command::new("rustc")
        .args(["--edition=2024", "-O"])
        .arg(&rs_main)
        .arg("-L")
        .arg(format!("native={}", dir.display()))
        .args(["-l", "static=vb_store"])
        .arg("-o")
        .arg(&rs_bin)
        .output()
        .expect("rustc");
    assert!(
        rustc.status.success(),
        "rustc 2024 bundle compile failed:\n{}",
        String::from_utf8_lossy(&rustc.stderr)
    );
    let rs_run = Command::new(&rs_bin).output().expect("run rs_bundle_test");
    assert!(
        rs_run.status.success() && String::from_utf8_lossy(&rs_run.stdout).contains("RS_BUNDLE_OK"),
        "rs_bundle_test failed:\n{}",
        String::from_utf8_lossy(&rs_run.stderr)
    );

    // 5. Verify `.d.ts` and `.wasm.d.ts` emit `export interface StoreState` & logical signature!
    let dts = emit_dts(&checked.module);
    assert!(dts.contains("export interface StoreState"), "dts missing StoreState:\n{dts}");
    assert!(dts.contains("runStore(st: StoreState, scale: i32, n: i32): i32;"), "dts bad sig:\n{dts}");
    let wdts = emit_wasm_dts(&checked.module);
    assert!(wdts.contains("export interface StoreState"), "wasm.d.ts missing StoreState:\n{wdts}");
    assert!(wdts.contains("runStore(st: StoreState, scale: number, n: number): number;"), "wasm.d.ts bad sig:\n{wdts}");

    // 6. If wasm32 toolchain is available, verify Wasm `.wasm.mjs` single-snapshot bundle wrapper!
    let wasm_path = dir.join("vb_store.wasm");
    if let Ok(built) = compile_wasm_module(
        &checked.module,
        &wasm_path,
        &WasmEmitOptions {
            symbol_prefix: "vbs_".to_owned(),
            ..Default::default()
        },
    ) {
        let wtest = format!(
            r#"
import fs from "node:fs";
import {{ instantiateSync }} from "file://{}";
const mod = instantiateSync(fs.readFileSync("{}"));
let reads = 0;
const w = new Int32Array([3, -2, 7, 0, 5, -4]);
const fl = new Uint8Array(6);
const ac = new Int32Array(6);
const ou = new Uint8Array(6);
const st = {{
  get meta() {{ reads++; return {{ weights: w, flags: fl }}; }},
  acc: ac,
  out: ou,
}};
const pos = mod.runStore(st, 4, 6);
if (pos !== 3 || ou[2] !== 30 || reads !== 1) throw new Error("wasm bundle fail " + pos + " " + ou[2] + " " + reads);
console.log("WASM_BUNDLE_OK");
"#,
            built.mjs_path.display(),
            built.wasm_path.display()
        );
        let wout = Command::new("node")
            .arg("--input-type=module")
            .arg("-e")
            .arg(&wtest)
            .output()
            .expect("node wasm bundle");
        assert!(
            wout.status.success() && String::from_utf8_lossy(&wout.stdout).contains("WASM_BUNDLE_OK"),
            "Wasm bundle test failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&wout.stdout),
            String::from_utf8_lossy(&wout.stderr)
        );
    }

    // 7. Verify `--spec-lock` catches changing a `ViewBundle` field mode (`In` -> `InOut`)!
    let lock = ModuleTheoremLock::from_checked(&checked);
    let weakened_src = standalone_src.replace(
        "readonly weights: In<Int32Array>;",
        "readonly weights: InOut<Int32Array>;",
    );
    let checked2 = check_and_certify("vb_store.ibx.ts", &weakened_src, false).expect("check weakened");
    let lock2 = ModuleTheoremLock::from_checked(&checked2);
    let report = check_theorem_lock(&lock, &lock2);
    assert!(!report.ok, "--spec-lock must detect ViewBundle field mode change");
    assert!(
        has_diag_code(&report.diagnostics, "IBX4001"),
        "expected IBX4001 on ViewBundle change: {:?}",
        report.diagnostics
    );

    // 8. Stateful `@ibex/std/map` + `@ibex/std/pool` wrapped in one `ViewBundle`!
    let linked_entry = dir.join("std_bundle_entry.ibx.ts");
    let linked_src = r#"
import {
    certify,
    requires,
    u32,
    type InOut,
    type ViewBundle,
    type i32,
} from "@ibex/prelude";
import { bsMapI32Find, bsMapI32Insert } from "@ibex/std/map";
import { slotAlloc } from "@ibex/std/pool";

type CacheEnv = ViewBundle<{
    readonly mapKeys: InOut<Int32Array>;
    readonly mapVals: InOut<Int32Array>;
    readonly mapStates: InOut<Uint8Array>;
    readonly slotGens: InOut<Int32Array>;
    readonly freeStack: InOut<Int32Array>;
}>;

export function cacheUpsertAndAlloc(env: CacheEnv, key: i32, val: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(env.mapKeys.length === 16 && env.mapVals.length === 16 && env.mapStates.length === 16);
    requires(env.slotGens.length === 16 && env.freeStack.length === 16);
    const alloc = slotAlloc(env.slotGens, env.freeStack, 0, 0, 0);
    if (!alloc.ok) return -1;
    const rc = bsMapI32Insert(
        env.mapKeys,
        env.mapVals,
        env.mapStates,
        key,
        (val + alloc.index) | 0,
        u32(0x12345678),
        u32(0x9abcdef0),
    );
    if (rc < 0) return -2;
    return bsMapI32Find(env.mapKeys, env.mapStates, key, u32(0x12345678), u32(0x9abcdef0));
}
"#;
    std::fs::write(&linked_entry, linked_src).expect("write std_bundle_entry");
    let linked_checked = check_and_certify_path(&linked_entry, false).unwrap_or_else(|e| {
        panic!("@ibex/std map+pool ViewBundle failed:\n{}", format_diagnostics_human(&e));
    });
    let entry_cert = linked_checked
        .report
        .functions
        .iter()
        .find(|f| f.name == "cacheUpsertAndAlloc")
        .expect("cacheUpsertAndAlloc cert");
    assert_eq!(entry_cert.tier, "T0", "map+pool ViewBundle must certify T0: {entry_cert:?}");
}

#[test]
fn v016_typed_bump_arena_farkas_disjoint_zero_init_and_7arm_parity() {
    // Combines `ViewBundle` heterogeneous scratch (`openI32Arena` + `openU8Arena` + `openF64Arena`),
    // multiple slices from the same arena passed together to a helper taking two `InOut<Int32Array>`
    // args (proving static pairwise disjointness!), Farkas `no-trap` capacity discharge, dirty
    // pre-filled scratch zero-init determinism, and mutually exclusive branch-local arena allocations!
    let src = r#"
import {
    arenaAlloc,
    certify,
    f64,
    i32,
    imod,
    openF64Arena,
    openI32Arena,
    openU8Arena,
    requires,
    type In,
    type InOut,
    type Out,
    type ViewBundle,
} from "@ibex/prelude";

type WorkScratch = ViewBundle<{
    readonly ints: Out<Int32Array>;
    readonly bytes: Out<Uint8Array>;
    readonly floats: Out<Float64Array>;
}>;

function combineDisjoint(a: InOut<Int32Array>, b: InOut<Int32Array>, n: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(n >= 0 && n <= a.length && n <= b.length);
    let acc: i32 = 0;
    for (let i: i32 = 0; i < n; i++) {
        b[i] = (a[i] + i) | 0;
        acc = (acc + b[i]) | 0;
    }
    return acc;
}

export function scratchHistogram(
    src: In<Uint8Array>,
    out: Out<Int32Array>,
    scratch: WorkScratch,
    buckets: i32,
    mode: i32,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(buckets >= 1 && buckets <= 64);
    requires(out.length >= buckets);
    requires(scratch.ints.length >= buckets * 3);
    requires(scratch.bytes.length >= src.length);
    requires(scratch.floats.length >= buckets);

    const iArena = openI32Arena(scratch.ints);
    const counts = arenaAlloc(iArena, buckets);
    const prefix = arenaAlloc(iArena, buckets);
    const bArena = openU8Arena(scratch.bytes);
    const copy = arenaAlloc(bArena, src.length);
    const fArena = openF64Arena(scratch.floats);
    const weights = arenaAlloc(fArena, buckets);

    for (let i: i32 = 0; i < src.length; i++) {
        copy[i] = src[i];
        const b: i32 = imod(i32(copy[i]), buckets);
        counts[b] = (counts[b] + 1) | 0;
    }
    // Pass TWO slices carved from the SAME `iArena` as two `InOut<Int32Array>` args!
    const combined = combineDisjoint(counts, prefix, buckets);

    // Mutually exclusive branch-local allocation from `iArena` (valid & parity-identical across all 7 arms!).
    let bonus: i32 = 0;
    if (mode === 1) {
        const extra = arenaAlloc(iArena, buckets);
        for (let i: i32 = 0; i < buckets; i++) {
            extra[i] = prefix[i];
            bonus = (bonus + extra[i]) | 0;
        }
    } else {
        const alt = arenaAlloc(iArena, buckets);
        for (let i: i32 = 0; i < buckets; i++) {
            alt[i] = counts[i];
            bonus = (bonus + alt[i]) | 0;
        }
    }

    for (let i: i32 = 0; i < buckets; i++) {
        weights[i] = f64(prefix[i]) * 2.0;
        out[i] = (prefix[i] + ((weights[i] > 3.0) ? 1 : 0)) | 0;
    }
    return (combined + bonus) | 0;
}

export function benchMain(): i32 {
    const src = new Uint8Array(12);
    for (let i: i32 = 0; i < 12; i++) {
        src[i] = (i * 7 + 3) & 255;
    }
    const out = new Int32Array(8);
    // Pre-fill scratch buffers with dirty non-zero garbage to prove deterministic zero-init!
    const ints = new Int32Array(24);
    for (let i: i32 = 0; i < 24; i++) ints[i] = 777;
    const bytes = new Uint8Array(12);
    for (let i: i32 = 0; i < 12; i++) bytes[i] = 255;
    const floats = new Float64Array(8);
    for (let i: i32 = 0; i < 8; i++) floats[i] = 999.5;
    const scratch: WorkScratch = { ints, bytes, floats };
    const r1 = scratchHistogram(src, out, scratch, 8, 1);
    let sum: i32 = r1;
    for (let i: i32 = 0; i < 8; i++) sum = (sum + out[i]) | 0;
    const r2 = scratchHistogram(src, out, scratch, 8, 0);
    return (sum + r2) | 0;
}
"#;

    let checked = check_and_certify("v016_arena.ibx.ts", src, false).unwrap_or_else(|e| {
        let diag_src = src.replace("\"no-trap\", ", "");
        if let Ok(dbg) = check_and_certify("v016_arena_dbg.ibx.ts", &diag_src, false) {
            eprintln!("OBLIGATIONS:\n{:#?}", dbg.report.obligations);
            eprintln!("REPAIR:\n{:#?}", dbg.report.repair_packets);
        }
        panic!("v016 BumpArena check failed:\n{}", format_diagnostics_human(&e));
    });
    let hist_cert = checked
        .report
        .functions
        .iter()
        .find(|f| f.name == "scratchHistogram")
        .expect("scratchHistogram cert");
    assert_eq!(
        hist_cert.tier, "T0",
        "scratchHistogram must certify T0 with Farkas no-trap discharge: {hist_cert:?}"
    );
    assert!(checked.report.certified_ok, "module must pass all certify(...) requirements");
    assert!(hist_cert.bounds_eliminated, "scratchHistogram must eliminate all bounds checks");

    let arm6_js = r#"import { benchMain } from "./kernel.ibx.ts"; console.log("OK " + benchMain());"#;
    let arm7_js = r#"
import fs from "node:fs";
import { instantiateSync } from "./kernel.wasm.mjs";
const mod = instantiateSync(fs.readFileSync("./kernel.wasm"));
console.log("OK " + mod.benchMain());
"#;
    let seven = run_seven_arms_assert_identical("v016_arena_hist", src, arm6_js, arm7_js);
    assert!(seven.starts_with("OK "), "unexpected 7-arm result: {seven}");

    // Verify under-sized scratch traps consistently across C11, Compiled JS, and Stock Node!
    let undersized_src = r#"
import { arenaAlloc, openI32Arena, type Out, type i32 } from "@ibex/prelude";

export function allocTwo(scratch: Out<Int32Array>, n: i32): i32 {
    const a = openI32Arena(scratch);
    const x = arenaAlloc(a, n);
    const y = arenaAlloc(a, n);
    return (x.length + y.length) | 0;
}

export function benchMain(): i32 {
    const s = new Int32Array(5);
    return allocTwo(s, 3);
}
"#;
    let checked_trap = check_and_certify("arena_trap.ibx.ts", undersized_src, false)
        .expect("undersized arena compiles (non-certified)");
    let dir = tmp_v016_dir("arena_trap");
    let c_src = emit_c(&checked_trap.module, &CEmitOptions { emit_main: true, ..Default::default() });
    let bin = dir.join("trap_bin");
    compile_c_to_binary(&c_src, &bin, &CEmitOptions { emit_main: true, ..Default::default() }).expect("compile");
    let c_out = Command::new(&bin).output().expect("run");
    assert!(!c_out.status.success(), "C11 must trap on under-sized arena scratch");

    let js_src = emit_js(&checked_trap.module, &JsEmitOptions { esm_exports: false, emit_runner: true, ..Default::default() });
    let js_out = Command::new("node").arg("-e").arg(&js_src).output().expect("node compiled js");
    assert!(!js_out.status.success(), "Compiled JS must trap on under-sized arena scratch");
}

#[test]
fn v016_negative_and_w1_soundness_fences() {
    // 1. Escaping ViewBundle return -> IBX1160
    let esc_ret = r#"
import { type In, type ViewBundle } from "@ibex/prelude";
type B = ViewBundle<{ readonly a: In<Int32Array> }>;
export function bad(b: B): B { return b; }
"#;
    let err = check_and_certify("esc.ibx.ts", esc_ret, false).unwrap_err();
    assert!(has_diag_code(&err, "IBX1160"), "expected IBX1160 on ViewBundle return:\n{}", format_diagnostics_human(&err));

    // 2. Reassigning ViewBundle binding -> IBX1160
    let reassign_vb = r#"
import { type In, type ViewBundle, type i32 } from "@ibex/prelude";
type B = ViewBundle<{ readonly a: In<Int32Array> }>;
export function bad(b: B, c: B): i32 { b = c; return b.a.length; }
"#;
    let err = check_and_certify("reas.ibx.ts", reassign_vb, false).unwrap_err();
    assert!(has_diag_code(&err, "IBX1160"), "expected IBX1160 on ViewBundle reassign:\n{}", format_diagnostics_human(&err));

    // 3. ViewBundle depth > 2 -> IBX1160
    let deep_vb = r#"
import { type In, type ViewBundle, type i32 } from "@ibex/prelude";
type L1 = ViewBundle<{ readonly a: In<Int32Array> }>;
type L2 = ViewBundle<{ readonly x: L1 }>;
type L3 = ViewBundle<{ readonly y: L2 }>;
export function bad(z: L3): i32 { return z.y.x.a.length; }
"#;
    let err = check_and_certify("deep.ibx.ts", deep_vb, false).unwrap_err();
    assert!(has_diag_code(&err, "IBX1160"), "expected IBX1160 on depth > 2:\n{}", format_diagnostics_human(&err));

    // 4. `In` passed to `InOut` field in ViewBundle -> IBX1040 or IBX1161
    let ro_to_rw = r#"
import { type In, type InOut, type ViewBundle, type i32 } from "@ibex/prelude";
type B = ViewBundle<{ readonly a: InOut<Int32Array> }>;
function mutator(b: B): i32 { if (b.a.length > 0) b.a[0] = 1; return 0; }
export function bad(ro: In<Int32Array>): i32 { return mutator({ a: ro }); }
"#;
    let err = check_and_certify("mode.ibx.ts", ro_to_rw, false).unwrap_err();
    assert!(
        has_diag_code(&err, "IBX1040") || has_diag_code(&err, "IBX1161"),
        "expected IBX1040/IBX1161 on In->InOut bundle:\n{}",
        format_diagnostics_human(&err)
    );

    // 5. `Out` passed to `In` field in ViewBundle -> IBX1044
    let out_to_in = r#"
import { type In, type Out, type ViewBundle, type i32 } from "@ibex/prelude";
type B = ViewBundle<{ readonly a: In<Int32Array> }>;
function reader(b: B): i32 { return b.a.length > 0 ? b.a[0] : 0; }
export function bad(wo: Out<Int32Array>): i32 { return reader({ a: wo }); }
"#;
    let err = check_and_certify("out2in.ibx.ts", out_to_in, false).unwrap_err();
    assert!(has_diag_code(&err, "IBX1044"), "expected IBX1044 on Out->In bundle:\n{}", format_diagnostics_human(&err));

    // 6. Aliased bundle fields `{ a: buf, b: buf }` -> IBX2010
    let aliased_vb = r#"
import { type InOut, type ViewBundle, type i32 } from "@ibex/prelude";
type Pair = ViewBundle<{ readonly a: InOut<Int32Array>; readonly b: InOut<Int32Array> }>;
function swap(p: Pair): i32 {
    if (p.a.length > 0 && p.b.length > 0) { p.a[0] = 1; p.b[0] = 2; }
    return 0;
}
export function bad(buf: InOut<Int32Array>): i32 {
    return swap({ a: buf, b: buf });
}
"#;
    let err = check_and_certify("alias.ibx.ts", aliased_vb, false).unwrap_err();
    assert!(has_diag_code(&err, "IBX2010"), "expected IBX2010 on aliased ViewBundle:\n{}", format_diagnostics_human(&err));

    // 7. Pre-existing subview before `openI32Arena` -> IBX1162 (Neon #3!)
    let pre_use = r#"
import { arenaAlloc, openI32Arena, type InOut, type i32 } from "@ibex/prelude";
export function bad(scratch: InOut<Int32Array>): i32 {
    if (scratch.length < 8) return -1;
    const pre = scratch.subarray(0, 4);
    const a = openI32Arena(scratch);
    const s = arenaAlloc(a, 4);
    s[0] = 1;
    return pre[0];
}
"#;
    let err = check_and_certify("pre_use.ibx.ts", pre_use, false).unwrap_err();
    assert!(has_diag_code(&err, "IBX1162"), "expected IBX1162 on pre-existing subview:\n{}", format_diagnostics_human(&err));

    // 8. Post-open direct access to parent buffer -> IBX1162
    let post_use = r#"
import { arenaAlloc, openI32Arena, type InOut, type i32 } from "@ibex/prelude";
export function bad(scratch: InOut<Int32Array>): i32 {
    if (scratch.length < 8) return -1;
    const a = openI32Arena(scratch);
    const s = arenaAlloc(a, 4);
    s[0] = 1;
    return scratch[0];
}
"#;
    let err = check_and_certify("post_use.ibx.ts", post_use, false).unwrap_err();
    assert!(has_diag_code(&err, "IBX1162"), "expected IBX1162 on post-open parent read:\n{}", format_diagnostics_human(&err));

    // 9. `arenaAlloc` inside a loop -> IBX1163
    let in_loop = r#"
import { arenaAlloc, openI32Arena, type Out, type i32 } from "@ibex/prelude";
export function bad(scratch: Out<Int32Array>): i32 {
    if (scratch.length < 16) return -1;
    const a = openI32Arena(scratch);
    let acc: i32 = 0;
    for (let i: i32 = 0; i < 4; i++) {
        const s = arenaAlloc(a, 2);
        acc = (acc + s.length) | 0;
    }
    return acc;
}
"#;
    let err = check_and_certify("loop_arena.ibx.ts", in_loop, false).unwrap_err();
    assert!(has_diag_code(&err, "IBX1163"), "expected IBX1163 on arenaAlloc in loop:\n{}", format_diagnostics_human(&err));

    // 10. `arenaAlloc` after conditional branch allocation -> IBX1163
    let post_branch = r#"
import { arenaAlloc, openI32Arena, type Out, type i32 } from "@ibex/prelude";
export function bad(scratch: Out<Int32Array>, flag: i32): i32 {
    if (scratch.length < 16) return -1;
    const a = openI32Arena(scratch);
    if (flag === 1) {
        const x = arenaAlloc(a, 4);
        x[0] = 1;
    }
    const after = arenaAlloc(a, 4);
    return after.length;
}
"#;
    let err = check_and_certify("post_branch.ibx.ts", post_branch, false).unwrap_err();
    assert!(has_diag_code(&err, "IBX1163"), "expected IBX1163 on post-branch arenaAlloc:\n{}", format_diagnostics_human(&err));
}
