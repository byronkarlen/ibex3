//! LLP 0020.022 (v0.17.0) verification: Zero-Alloc Compiled State Machines (`function*` / Sans-I/O):
//! 1. Flagship `authorizeUpload(env: CacheEnv, userId: i32, bytesNeeded: i32)` combining `ViewBundle`,
//!    counted `for`-with-`yield`, cross-yield `attempt++` & `env.counts[attempt]`, early returns,
//!    and T0 `no-alloc` + `bounds-eliminated` + `no-trap` + `terminates` + `bit-exact`.
//! 2. Cross-target parity across Stock Node Arm 6 (raw `function*`), Compiled JS (`.mjs` wrapper &
//!    `_start`/`_next`), C11 `-O3` + UBSan/ASan (`-Wall -Wextra -Werror`, including unaligned frame+1!),
//!    safe Rust 2024, `.d.ts`, AND live SEAM ABI v3 inside `ibex-vm` via `install_leaf(&mut vm)`!
//! 3. Mid-workflow checkpoint/fork determinism, sticky completed `R` replay, and forged/corrupted/
//!    truncated/out-of-range-IV frame fuzzing returning `status === -1` with ZERO traps!
//! 4. Long-running `while (true) { yield ...; }` protocol loop certifying `step-bounded` (and
//!    rejected with `IBX2014` under `terminates`).
//! 5. All negative soundness fences: `IBX1170`, `IBX1171`, `IBX1172`, `IBX1173`, `IBX1174`.

use std::path::PathBuf;
use std::process::Command;

use crate::{
    CEmitOptions, IBEX_TS_PRELUDE_JS, JsEmitOptions, check_and_certify, emit_bundle, emit_c,
    emit_dts, emit_h, emit_js, emit_rs, emit_seam_js_with_meta, format_diagnostics_human,
};

fn tmp_v017_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("ibx_v017_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).expect("mkdir");
    d
}

fn has_diag_code(diags: &[crate::Diagnostic], code: &str) -> bool {
    diags.iter().any(|d| d.code == code)
}

const AUTHORIZE_UPLOAD_SRC: &str = r#"
import {
    certify,
    requires,
    type Generator,
    type InOut,
    type Value,
    type ViewBundle,
    type i32,
} from "@ibex/prelude";

type CacheEnv = ViewBundle<{
    readonly counts: InOut<Int32Array>;
}>;

type IoEffect = Value<{
    readonly op: i32;
    readonly arg0: i32;
}>;

type IoReply = Value<{
    readonly tag: i32;
    readonly ok: boolean;
    readonly val: i32;
}>;

export function* authorizeUpload(
    env: CacheEnv,
    userId: i32,
    bytesNeeded: i32,
): Generator<IoEffect, i32, IoReply> {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(env.counts.length >= 4);
    if (userId <= 0 || bytesNeeded < 0) {
        return -1;
    }
    const u: IoReply = yield { op: 1, arg0: userId };
    if (u.tag !== 1 || !u.ok) {
        return -2;
    }
    const orgId: i32 = u.val;
    for (let attempt: i32 = 0; attempt < 3; attempt++) {
        env.counts[attempt] = (env.counts[attempt] + 1) | 0;
        const q: IoReply = yield { op: 2, arg0: orgId };
        if (q.tag === 2 && q.ok && q.val >= bytesNeeded) {
            return (q.val - bytesNeeded) | 0;
        }
    }
    return -3;
}
"#;

#[test]
fn v017_flagship_authorize_upload_t0_all_targets_checkpoint_forged_and_seam_v3() {
    let dir = tmp_v017_dir("auth_upload");
    let checked =
        check_and_certify("auth_upload.ibx.ts", AUTHORIZE_UPLOAD_SRC, false).unwrap_or_else(|e| {
            panic!(
                "v017 authorizeUpload check failed:\n{}",
                format_diagnostics_human(&e)
            );
        });

    assert!(
        checked.report.certified_ok,
        "authorizeUpload must pass all certify(...) facets: {:?}",
        checked.report.diagnostics
    );
    assert_eq!(checked.module.gen_sms.len(), 1);
    let gm = &checked.module.gen_sms[0];
    assert_eq!(gm.name, "authorizeUpload");
    assert!(gm.frame_bytes >= 16 && gm.frame_bytes <= 4096);
    for f in &checked.report.functions {
        assert_eq!(
            f.tier, "T0",
            "every lowered generator function `{}` must certify T0: {f:?}",
            f.name
        );
        assert!(f.bounds_eliminated, "`{}` must eliminate all bounds checks", f.name);
    }

    // 1. Stock Node Arm 6 (RAW `.ibx.ts`!) vs Compiled JS `.mjs` (`function*` wrapper + `_start`/`_next`)!
    let pre_dir = dir.join("node_modules").join("@ibex").join("prelude");
    std::fs::create_dir_all(&pre_dir).expect("mkdir prelude");
    std::fs::write(dir.join("package.json"), r#"{"type":"module"}"#).expect("pkg json");
    std::fs::write(
        pre_dir.join("package.json"),
        r#"{"name":"@ibex/prelude","type":"module","exports":"./index.mjs"}"#,
    )
    .expect("prelude pkg");
    std::fs::write(pre_dir.join("index.mjs"), IBEX_TS_PRELUDE_JS).expect("write prelude");
    std::fs::write(dir.join("raw.ibx.ts"), AUTHORIZE_UPLOAD_SRC).expect("write raw.ibx.ts");

    let js_esm = emit_js(
        &checked.module,
        &JsEmitOptions {
            esm_exports: true,
            emit_runner: false,
            ..Default::default()
        },
    );
    std::fs::write(dir.join("compiled.mjs"), &js_esm).expect("write compiled.mjs");

    let node_parity_js = r#"
import { authorizeUpload as rawGen } from "./raw.ibx.ts";
import {
    authorizeUpload as compGen,
    authorizeUpload_FRAME_BYTES,
    authorizeUpload_start,
    authorizeUpload_next,
} from "./compiled.mjs";

function drive(genFn, userId, bytesNeeded, replies) {
    const counts = new Int32Array(4);
    const g = genFn({ counts }, userId, bytesNeeded);
    const log = [];
    let r = g.next();
    let idx = 0;
    while (!r.done) {
        log.push([r.value.op, r.value.arg0]);
        r = g.next(replies[idx++]);
    }
    return JSON.stringify({ log, ret: r.value, counts: Array.from(counts) });
}

const scenarios = [
    [-5, 100, []],
    [42, 100, [{ tag: 1, ok: false, val: 0 }]],
    [42, 500, [{ tag: 1, ok: true, val: 99 }, { tag: 2, ok: false, val: 0 }, { tag: 2, ok: true, val: 1200 }]],
    [7, 900, [{ tag: 1, ok: true, val: 55 }, { tag: 2, ok: true, val: 100 }, { tag: 2, ok: true, val: 200 }, { tag: 2, ok: true, val: 300 }]],
];
for (const [uid, bytes, reps] of scenarios) {
    const a = drive(rawGen, uid, bytes, reps);
    const b = drive(compGen, uid, bytes, reps);
    if (a !== b) throw new Error("PARITY MISMATCH:\nraw=" + a + "\ncomp=" + b);
}

// Checkpoint & fork mid-workflow + sticky done + forged frame zero-trap checks in JS!
const countsA = new Int32Array(4);
const frameA = new Uint8Array(authorizeUpload_FRAME_BYTES);
let st = authorizeUpload_start(frameA, { counts: countsA }, 42, 500);
if (st.status !== 0 || st.y_op !== 1 || st.y_arg0 !== 42) throw new Error("bad start");
// Clone raw bytes after yield 1!
const frameB = frameA.slice();
const countsB = new Int32Array(4);
// Fork A: user ok (org 99), quota ok on attempt 1 (val 1000 -> rem 500)!
st = authorizeUpload_next(frameA, { tag: 1, ok: true, val: 99 }, { counts: countsA });
if (st.status !== 0 || st.y_op !== 2 || st.y_arg0 !== 99 || countsA[0] !== 1) throw new Error("bad fork A step 1");
st = authorizeUpload_next(frameA, { tag: 2, ok: true, val: 1000 }, { counts: countsA });
if (st.status !== 1 || st.r_val !== 500) throw new Error("bad fork A done");
// Sticky done: calling next on completed frame repeats stored return 500!
const sticky = authorizeUpload_next(frameA, { tag: 0, ok: false, val: 0 }, { counts: countsA });
if (sticky.status !== 1 || sticky.r_val !== 500) throw new Error("bad sticky done");
// Fork B: user rejected -> returns -2!
st = authorizeUpload_next(frameB, { tag: 1, ok: false, val: 0 }, { counts: countsB });
if (st.status !== 1 || st.r_val !== -2 || countsB[0] !== 0) throw new Error("bad fork B");

// Forged/corrupted frames must return status === -1 with ZERO exceptions!
const env = { counts: new Int32Array(4) };
const dummy = { tag: 2, ok: true, val: 999 };
if (authorizeUpload_next(new Uint8Array(4), dummy, env).status !== -1) throw new Error("truncated frame");
const badHash = frameA.slice(); badHash[0] ^= 0xff;
if (authorizeUpload_next(badHash, dummy, env).status !== -1) throw new Error("corrupt hash");
const badPc = frameA.slice(); new DataView(badPc.buffer).setInt32(4, 99, true);
if (authorizeUpload_next(badPc, dummy, env).status !== -1) throw new Error("forged pc=99");
console.log("NODE_GEN_OK");
"#;
    std::fs::write(dir.join("run_node.mjs"), node_parity_js).expect("write run_node.mjs");
    let nout = Command::new("node")
        .current_dir(&dir)
        .arg("run_node.mjs")
        .output()
        .expect("run node");
    assert!(
        nout.status.success() && String::from_utf8_lossy(&nout.stdout).contains("NODE_GEN_OK"),
        "Stock Node vs Compiled JS generator test failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&nout.stdout),
        String::from_utf8_lossy(&nout.stderr)
    );

    // 2. Real C11 `-std=c11 -O2 -Wall -Wextra -Werror` + UBSan/ASan with UNALIGNED frame+1 AND forged attempt=INT_MAX!
    let c_lib = emit_c(
        &checked.module,
        &CEmitOptions {
            emit_main: false,
            symbol_prefix: "au_".to_owned(),
            ..Default::default()
        },
    );
    let h_src = emit_h(&checked.module, "au_");
    assert!(
        h_src.contains("AU_AUTHORIZEUPLOAD_FRAME_BYTES"),
        "C header missing FRAME_BYTES macro:\n{h_src}"
    );
    std::fs::write(dir.join("auth.c"), &c_lib).expect("write auth.c");
    std::fs::write(dir.join("auth.h"), &h_src).expect("write auth.h");
    let c_driver = r#"
#include "auth.h"
#include <stdio.h>
#include <string.h>

int main(void) {
    /* Intentionally use UNALIGNED frame+1 to prove zero alignment traps & zero TBAA UB! */
    uint8_t raw_buf[AU_AUTHORIZEUPLOAD_FRAME_BYTES + 8];
    memset(raw_buf, 0xCC, sizeof(raw_buf));
    uint8_t *frame = raw_buf + 1;
    int32_t counts[4] = {0, 0, 0, 0};
    IbxS_au__CacheEnv env = { .counts = counts, .counts_len = 4 };
    IbxS_au__authorizeUpload_Step st;
    const char *msg = NULL;

    uint32_t rc = au_authorizeUpload_start_bundle(frame, AU_AUTHORIZEUPLOAD_FRAME_BYTES, &env, 42, 500, &st, &msg);
    if (rc != AU_IBX_OK || st.f_status != 0 || st.f_y_op != 1 || st.f_y_arg0 != 42) {
        fprintf(stderr, "c start fail rc=%u status=%d\n", rc, st.f_status);
        return 1;
    }
    IbxS_au__IoReply rep1 = { .f_tag = 1, .f_ok = 1, .f_val = 99 };
    rc = au_authorizeUpload_next_bundle(frame, AU_AUTHORIZEUPLOAD_FRAME_BYTES, rep1, &env, &st, &msg);
    if (rc != AU_IBX_OK || st.f_status != 0 || st.f_y_op != 2 || st.f_y_arg0 != 99 || counts[0] != 1) {
        fprintf(stderr, "c step1 fail rc=%u status=%d c0=%d\n", rc, st.f_status, counts[0]);
        return 2;
    }

    /* Checkpoint right at state 2 (inside the counted `for` loop!) and forge `attempt = INT32_MAX`! */
    uint8_t forged[AU_AUTHORIZEUPLOAD_FRAME_BYTES];
    memcpy(forged, frame, AU_AUTHORIZEUPLOAD_FRAME_BYTES);
    /* Overwrite EVERY 4-byte slot after header+r (bytes 12..FRAME_BYTES) with INT32_MAX so `attempt` is forged! */
    int32_t imax = 2147483647;
    for (uint32_t off = 12; off + 4 <= AU_AUTHORIZEUPLOAD_FRAME_BYTES; off += 4) {
        memcpy(forged + off, &imax, 4);
    }
    IbxS_au__IoReply rep_fail = { .f_tag = 2, .f_ok = 0, .f_val = 0 };
    rc = au_authorizeUpload_next_bundle(forged, AU_AUTHORIZEUPLOAD_FRAME_BYTES, rep_fail, &env, &st, &msg);
    if (rc != AU_IBX_OK || st.f_status != -1) {
        fprintf(stderr, "forged attempt=INT_MAX MUST return status=-1 without trapping! rc=%u status=%d\n", rc, st.f_status);
        return 3;
    }

    /* Resume authentic frame: fail attempt 0, succeed attempt 1 with val=1200 -> ret=700! */
    rc = au_authorizeUpload_next_bundle(frame, AU_AUTHORIZEUPLOAD_FRAME_BYTES, rep_fail, &env, &st, &msg);
    if (rc != AU_IBX_OK || st.f_status != 0 || st.f_y_op != 2 || counts[1] != 1) {
        fprintf(stderr, "c retry fail rc=%u status=%d c1=%d\n", rc, st.f_status, counts[1]);
        return 4;
    }
    IbxS_au__IoReply rep_ok = { .f_tag = 2, .f_ok = 1, .f_val = 1200 };
    rc = au_authorizeUpload_next_bundle(frame, AU_AUTHORIZEUPLOAD_FRAME_BYTES, rep_ok, &env, &st, &msg);
    if (rc != AU_IBX_OK || st.f_status != 1 || st.f_r_val != 700) {
        fprintf(stderr, "c done fail rc=%u status=%d ret=%d\n", rc, st.f_status, st.f_r_val);
        return 5;
    }
    /* Sticky completion returns 700 again! */
    rc = au_authorizeUpload_next_bundle(frame, AU_AUTHORIZEUPLOAD_FRAME_BYTES, rep_fail, &env, &st, &msg);
    if (rc != AU_IBX_OK || st.f_status != 1 || st.f_r_val != 700) {
        fprintf(stderr, "c sticky fail rc=%u status=%d ret=%d\n", rc, st.f_status, st.f_r_val);
        return 6;
    }
    printf("C11_GEN_UBSAN_OK\n");
    return 0;
}
"#;
    std::fs::write(dir.join("driver.c"), c_driver).expect("write driver.c");
    let c_bin = dir.join("c_gen_ubsan");
    let cc = Command::new("clang")
        .args([
            "-std=c11",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-ffp-contract=off",
            "-fno-fast-math",
            "-fsanitize=undefined,address",
            "-fno-sanitize-recover=all",
            "-g",
        ])
        .arg(dir.join("auth.c"))
        .arg(dir.join("driver.c"))
        .arg("-o")
        .arg(&c_bin)
        .arg("-lm")
        .output()
        .expect("clang ubsan gen");
    assert!(
        cc.status.success(),
        "C11 UBSan generator compile failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let crun = Command::new(&c_bin).output().expect("run c_gen_ubsan");
    assert!(
        crun.status.success() && String::from_utf8_lossy(&crun.stdout).contains("C11_GEN_UBSAN_OK"),
        "C11 UBSan generator run failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&crun.stdout),
        String::from_utf8_lossy(&crun.stderr)
    );

    // 3. Verify safe Rust `.rs` + `.d.ts` declarations!
    let rs_src = emit_rs(&checked.module, "au_", None);
    assert!(rs_src.contains("pub const AUTHORIZEUPLOAD_FRAME_BYTES: usize ="), "rs missing FRAME_BYTES:\n{rs_src}");
    assert!(rs_src.contains("pub fn authorize_upload_start_bundle("), "rs missing start_bundle:\n{rs_src}");
    assert!(rs_src.contains("pub fn authorize_upload_next_bundle("), "rs missing next_bundle:\n{rs_src}");
    let dts = emit_dts(&checked.module);
    assert!(dts.contains("export declare const authorizeUpload_FRAME_BYTES: number;"), "dts missing FRAME_BYTES:\n{dts}");
    assert!(dts.contains("export declare function authorizeUpload(env: CacheEnv, userId: i32, bytesNeeded: i32): Generator<IoEffect, i32, IoReply>;"), "dts missing Generator decl:\n{dts}");

    // 4. Live SEAM ABI v3 inside `ibex-vm` via one-line `install_leaf(&mut vm)`!
    let bundle_dir = dir.join("bundle");
    let manifest = emit_bundle(&checked, "auth_sm", &bundle_dir, &CEmitOptions::default())
        .expect("emit_bundle auth_sm");
    let seam_obj = bundle_dir.join("auth_sm.o");
    let seam_lib = bundle_dir.join("libauth_sm.a");
    assert!(
        Command::new("clang")
            .args(["-std=c11", "-O3", "-ffp-contract=off", "-fno-fast-math", "-c"])
            .arg(&manifest.c_path)
            .arg("-o")
            .arg(&seam_obj)
            .status()
            .expect("clang -c")
            .success()
    );
    assert!(
        Command::new("ar")
            .args(["rcs"])
            .arg(&seam_lib)
            .arg(&seam_obj)
            .status()
            .expect("ar")
            .success()
    );
    let seam_script = emit_seam_js_with_meta(&checked.module, "auth_sm", manifest.content_hash, false);
    let seam_script_path = bundle_dir.join("auth_sm.script.js");
    std::fs::write(&seam_script_path, &seam_script).expect("write seam script");

    let exe_path = std::env::current_exe().expect("current_exe");
    let deps_dir = exe_path.parent().expect("deps dir");
    let list_rlibs = |crate_name: &str| -> Vec<(std::time::SystemTime, PathBuf)> {
        let prefix = format!("lib{crate_name}-");
        let mut items = Vec::new();
        for entry in std::fs::read_dir(deps_dir).expect("read deps").flatten() {
            let s = entry.file_name().to_string_lossy().into_owned();
            if s.starts_with(&prefix) && s.ends_with(".rlib") {
                let mtime = entry
                    .metadata()
                    .and_then(|m| m.modified())
                    .unwrap_or(std::time::UNIX_EPOCH);
                items.push((mtime, entry.path()));
            }
        }
        items.sort_by_key(|a| std::cmp::Reverse(a.0));
        items
    };
    let (vm_mtime, _) = list_rlibs("ibex_vm")
        .into_iter()
        .next()
        .unwrap_or_else(|| panic!("missing rlib ibex_vm"));
    let find_rlib = |crate_name: &str| -> PathBuf {
        list_rlibs(crate_name)
            .into_iter()
            .min_by_key(|(t, _)| {
                t.duration_since(vm_mtime)
                    .or_else(|_| vm_mtime.duration_since(*t))
                    .unwrap_or_default()
            })
            .unwrap_or_else(|| panic!("missing rlib {crate_name}"))
            .1
    };

    let host_rs = format!(
        r##"
#[path = {:?}]
mod leaf;
use ibex_compile::{{CompileOptions, compile_source}};
use ibex_value::Value;
use ibex_vm::{{Vm, VmConfig}};

fn main() {{
    let seam_js = std::fs::read_to_string({:?}).expect("read");
    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    leaf::install_leaf(&mut vm).expect("install_leaf");
    vm.lockdown_intrinsics();
    let driver = r#"
function testNativeGen() {{
    // 1. Verify direct native SEAM v3 calls hit native (zero silent decline!)
    const ns = globalThis["__ibx_leaf$auth_sm"];
    const d = Symbol("chk");
    const f = new Uint8Array(authorizeUpload_FRAME_BYTES);
    const c = new Int32Array(4);
    const s0 = ns.fns.authorizeUpload_start(d, f, c, 42, 500);
    if (s0 === d || s0.status !== 0 || s0.y_op !== 1 || s0.y_arg0 !== 42) throw new Error("start declined!");
    const s1 = ns.fns.authorizeUpload_next(d, f, {{ tag: 1, ok: true, val: 99 }}, c);
    if (s1 === d || s1.status !== 0 || s1.y_op !== 2 || s1.y_arg0 !== 99 || c[0] !== 1) throw new Error("next1 declined!");
    const s2 = ns.fns.authorizeUpload_next(d, f, {{ tag: 2, ok: true, val: 1200 }}, c);
    if (s2 === d || s2.status !== 1 || s2.r_val !== 700) throw new Error("next2 declined!");

    // 2. Drive the generated JS `function* authorizeUpload(...)` wrapper natively!
    const c2 = new Int32Array(4);
    const g = authorizeUpload({{ counts: c2 }}, 42, 500);
    let r = g.next();
    if (r.done || r.value.op !== 1 || r.value.arg0 !== 42) throw new Error("gen y1");
    r = g.next({{ tag: 1, ok: true, val: 99 }});
    if (r.done || r.value.op !== 2 || r.value.arg0 !== 99) throw new Error("gen y2");
    r = g.next({{ tag: 2, ok: false, val: 0 }});
    if (r.done || r.value.op !== 2 || r.value.arg0 !== 99) throw new Error("gen y3");
    r = g.next({{ tag: 2, ok: true, val: 1200 }});
    if (!r.done || r.value !== 700 || c2[0] !== 1 || c2[1] !== 1) throw new Error("gen done");
    return r.value;
}}
"#;
    let combined = format!("{{seam_js}}\n{{driver}}");
    let ibc = compile_source(&combined, &CompileOptions {{ is_typescript: false, filename: "t.js".into(), ..Default::default() }}).expect("compile");
    vm.run_module(ibc).expect("run_module");
    let f = vm.get_global("testNativeGen");
    let out = vm.call_value(f, Value::UNDEFINED, &[]).expect("call");
    assert_eq!(out.as_f64(), Some(700.0));
    println!("SEAM_V3_GEN_OK");
}}
"##,
        manifest.seam_rs_path, seam_script_path
    );
    let host_rs_path = bundle_dir.join("host_gen.rs");
    std::fs::write(&host_rs_path, &host_rs).expect("write host_gen.rs");
    let host_bin = bundle_dir.join("host_gen");
    let rustc = Command::new("rustc")
        .args(["--edition=2024", "-O"])
        .arg(&host_rs_path)
        .arg("-L")
        .arg(format!("dependency={}", deps_dir.display()))
        .arg("-L")
        .arg(format!("native={}", bundle_dir.display()))
        .args(["-l", "static=auth_sm"])
        .arg("--extern")
        .arg(format!("ibex_vm={}", find_rlib("ibex_vm").display()))
        .arg("--extern")
        .arg(format!("ibex_heap={}", find_rlib("ibex_heap").display()))
        .arg("--extern")
        .arg(format!("ibex_value={}", find_rlib("ibex_value").display()))
        .arg("--extern")
        .arg(format!("ibex_seam={}", find_rlib("ibex_seam").display()))
        .arg("--extern")
        .arg(format!("ibex_compile={}", find_rlib("ibex_compile").display()))
        .arg("-o")
        .arg(&host_bin)
        .output()
        .expect("rustc host_gen");
    assert!(
        rustc.status.success(),
        "SEAM v3 generator host compile failed:\n{}",
        String::from_utf8_lossy(&rustc.stderr)
    );
    let hrun = Command::new(&host_bin).output().expect("run host_gen");
    assert!(
        hrun.status.success() && String::from_utf8_lossy(&hrun.stdout).contains("SEAM_V3_GEN_OK"),
        "SEAM v3 generator host run failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&hrun.stdout),
        String::from_utf8_lossy(&hrun.stderr)
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v017_step_bounded_unbounded_protocol_loop_and_terminates_refusal() {
    let step_bounded_src = r#"
import { certify, type Generator, type i32 } from "@ibex/prelude";

export function* counterServer(init: i32): Generator<i32, i32, i32> {
    certify("no-alloc", "bounds-eliminated", "no-trap", "step-bounded", "bit-exact");
    let acc: i32 = init;
    while (true) {
        const delta: i32 = yield acc;
        if (delta === 0) {
            return acc;
        }
        acc = (acc + delta) | 0;
    }
}
"#;
    let checked = check_and_certify("proto.ibx.ts", step_bounded_src, false).unwrap_or_else(|e| {
        panic!("step-bounded protocol loop failed:\n{}", format_diagnostics_human(&e));
    });
    assert!(checked.report.certified_ok);
    assert!(checked.report.functions.iter().all(|f| f.tier == "T0"));

    // Verify the exact same `while (true) { yield ...; }` is REJECTED with IBX2014 under `terminates`!
    let terminates_src = step_bounded_src.replace("\"step-bounded\"", "\"terminates\"");
    let err = check_and_certify("proto_term.ibx.ts", &terminates_src, false).unwrap_err();
    assert!(
        has_diag_code(&err, "IBX2014"),
        "expected IBX2014 for unbounded yielding while under terminates:\n{}",
        format_diagnostics_human(&err)
    );

    // Run the step-bounded protocol loop in Node via Compiled JS to verify infinite stepping & clean exit!
    let js = emit_js(
        &checked.module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: false,
            ..Default::default()
        },
    );
    let runner = format!(
        r#"{js}
const g = counterServer(10);
let s = g.next();
if (s.value !== 10) throw new Error("s0");
s = g.next(5);
if (s.value !== 15) throw new Error("s1");
s = g.next(7);
if (s.value !== 22) throw new Error("s2");
s = g.next(0);
if (!s.done || s.value !== 22) throw new Error("done");
console.log("STEP_BOUNDED_OK");
"#
    );
    let out = Command::new("node").arg("-e").arg(&runner).output().expect("node");
    assert!(
        out.status.success() && String::from_utf8_lossy(&out.stdout).contains("STEP_BOUNDED_OK"),
        "step-bounded runner failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn v017_negative_fences_ibx1170_to_ibx1174() {
    // 1. IBX1170: derived subview live across yield
    let subview_across = r#"
import { type Generator, type In, type i32 } from "@ibex/prelude";
export function* bad(buf: In<Int32Array>): Generator<i32, i32, i32> {
    const sub = buf.subarray(0, buf.length);
    const k: i32 = yield 1;
    return k < sub.length ? sub[k] : 0;
}
"#;
    let err = check_and_certify("sub_across.ibx.ts", subview_across, false).unwrap_err();
    assert!(has_diag_code(&err, "IBX1170"), "expected IBX1170:\n{}", format_diagnostics_human(&err));

    // 2. IBX1171: nested sub-expression yield
    let nested_yield = r#"
import { type Generator, type i32 } from "@ibex/prelude";
export function* bad(): Generator<i32, i32, i32> {
    return (1 + (yield 2)) | 0;
}
"#;
    let err = check_and_certify("nested_y.ibx.ts", nested_yield, false).unwrap_err();
    assert!(has_diag_code(&err, "IBX1171"), "expected IBX1171:\n{}", format_diagnostics_human(&err));

    // 3. IBX1172: oversized frame > 4096 bytes (600 f64 locals = 4800 bytes!)
    let mut big_src = String::from(
        "import { type Generator, type f64, type i32 } from \"@ibex/prelude\";\nexport function* huge(): Generator<i32, f64, i32> {\n",
    );
    for i in 0..550 {
        big_src.push_str(&format!("  const v{i}: f64 = {i}.0;\n"));
    }
    big_src.push_str("  const k: i32 = yield 1;\n  return v0 + v549 + (k > 0 ? 1.0 : 0.0);\n}\n");
    let err = check_and_certify("huge_frame.ibx.ts", &big_src, false).unwrap_err();
    assert!(has_diag_code(&err, "IBX1172"), "expected IBX1172:\n{}", format_diagnostics_human(&err));

    // 4. IBX1173: delegating `yield*`
    let delegate_y = r#"
import { type Generator, type i32 } from "@ibex/prelude";
function* sub(): Generator<i32, i32, i32> { yield 1; return 2; }
export function* bad(): Generator<i32, i32, i32> {
    yield* sub();
    return 0;
}
"#;
    let err = check_and_certify("delegate.ibx.ts", delegate_y, false).unwrap_err();
    assert!(has_diag_code(&err, "IBX1173"), "expected IBX1173:\n{}", format_diagnostics_human(&err));

    // 5. IBX1174: yield-bypassing `continue` inside yielding loop
    let bypass_cont = r#"
import { type Generator, type i32 } from "@ibex/prelude";
export function* bad(flag: i32): Generator<i32, i32, i32> {
    for (let i: i32 = 0; i < 4; i++) {
        if (i === flag) continue;
        yield i;
    }
    return 0;
}
"#;
    let err = check_and_certify("bypass.ibx.ts", bypass_cont, false).unwrap_err();
    assert!(has_diag_code(&err, "IBX1174"), "expected IBX1174:\n{}", format_diagnostics_human(&err));

    // 6. IBX1174: yield-free else path falling back to loop header
    let bypass_else = r#"
import { type Generator, type i32 } from "@ibex/prelude";
export function* bad(flag: i32): Generator<i32, i32, i32> {
    for (let i: i32 = 0; i < 4; i++) {
        if (i === flag) {
            yield i;
        }
    }
    return 0;
}
"#;
    let err = check_and_certify("bypass_else.ibx.ts", bypass_else, false).unwrap_err();
    assert!(has_diag_code(&err, "IBX1174"), "expected IBX1174:\n{}", format_diagnostics_human(&err));
}
