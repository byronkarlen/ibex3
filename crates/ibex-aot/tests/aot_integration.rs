//! End-to-end AOT native compilation tests: tight loops, mixed AOT/interpreted calls,
//! `try/catch/finally`, native recursion guard (`aot_depth`), exact deterministic `fuel_spent`
//! & resumable `OutOfFuel` OSR pause/resume parity, `IBEX_GC_STRESS=1`, and Clang UBSan.
//!
//! @ref LLP 0004#settled-decisions-post-blind-panel — AOT verification gates

use ibex_aot::{
    CompileAotOptions, EmitOptions, IBEX_AOT_ABI_VERSION, compile_aot_binary,
    compile_aot_binary_with_emit, fnv1a64,
};
use ibex_compile::{CompileOptions, compile_source};
use ibex_vm::{Vm, VmConfig};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex, OnceLock};

fn ensure_aot_rt_lib() -> PathBuf {
    static RT_LIB: OnceLock<PathBuf> = OnceLock::new();
    RT_LIB
        .get_or_init(|| {
            if let Ok(p) = std::env::var("IBEX_AOT_RT_LIB") {
                let pb = PathBuf::from(p);
                if pb.is_file() {
                    return pb;
                }
            }
            let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
            let root = manifest_dir.parent().unwrap().parent().unwrap();
            let status = Command::new("cargo")
                .args(["build", "-p", "ibex-aot-rt"])
                .current_dir(root)
                .status()
                .expect("failed to build ibex-aot-rt");
            assert!(status.success(), "cargo build -p ibex-aot-rt failed");
            let dbg = root.join("target/debug/libibex_aot_rt.a");
            assert!(dbg.is_file(), "missing {}", dbg.display());
            dbg
        })
        .clone()
}

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let id = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("ibex-aot-test-{}-{tag}-{id}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn compile_js(src: &str) -> Vec<u8> {
    compile_source(src, &CompileOptions::default()).expect("JS compilation failed")
}

fn run_interpreted(ibc: &[u8]) -> (String, u64) {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let buf = Arc::new(Mutex::new(String::new()));
    let buf2 = buf.clone();
    vm.print_sink = Some(Box::new(move |s| {
        let mut g = buf2.lock().unwrap();
        g.push_str(s);
        g.push('\n');
    }));
    vm.run_module(ibc.to_vec()).expect("interpreter run failed");
    let out = buf.lock().unwrap().trim().to_owned();
    (out, vm.fuel_spent())
}

fn parse_fuel_from_stderr(stderr: &str) -> (u64, Option<u64>) {
    let mut fuel = None;
    let mut pauses = None;
    for line in stderr.lines() {
        if let Some(rest) = line.strip_prefix("fuel_spent=") {
            fuel = rest.trim().parse::<u64>().ok();
        } else if let Some(rest) = line.strip_prefix("pauses=") {
            pauses = rest.trim().parse::<u64>().ok();
        }
    }
    (fuel.expect("missing fuel_spent= in stderr"), pauses)
}

#[test]
fn aot_tight_loops_and_fuel_parity() {
    let rt = ensure_aot_rt_lib();
    let dir = TempDir::new("loops");

    let cases = [
        (
            "numeric-loop",
            r#"
            function sumLoop(n) {
                let s = 0;
                for (let i = 0; i < n; i++) s += (i & 3);
                return s;
            }
            console.log(sumLoop(10000));
            "#,
        ),
        (
            "uint8-sum",
            r#"
            function sumU8() {
                const buf = new Uint8Array(65536);
                buf.fill(3);
                buf[12345] = 7;
                let s = 0;
                for (let i = 0; i < buf.length; i++) s += buf[i];
                return s;
            }
            console.log(sumU8());
            "#,
        ),
        (
            "j1-4shape",
            r#"
            function makeList(n) {
                const arr = new Array(n);
                for (let i = 0; i < n; i++) {
                    const m = i % 4;
                    if (m === 0) arr[i] = { x: (i & 31) + 1, y: ((i + 1) & 31) + 1, z: ((i + 2) & 31) + 1 };
                    else if (m === 1) arr[i] = { a: 1, x: (i & 31) + 1, y: ((i + 1) & 31) + 1, z: ((i + 2) & 31) + 1 };
                    else if (m === 2) arr[i] = { a: 1, b: 2, x: (i & 31) + 1, y: ((i + 1) & 31) + 1, z: ((i + 2) & 31) + 1 };
                    else arr[i] = { a: 1, b: 2, c: 3, x: (i & 31) + 1, y: ((i + 1) & 31) + 1, z: ((i + 2) & 31) + 1 };
                }
                return arr;
            }
            const items = makeList(256);
            function dot(o) { return o.x * o.y + o.y * o.z + o.z * o.x; }
            let sum = 0;
            for (let i = 0; i < items.length; i++) sum += dot(items[i]);
            console.log(sum);
            "#,
        ),
    ];

    for (name, src) in cases {
        let ibc = compile_js(src);
        let (interp_out, interp_fuel) = run_interpreted(&ibc);
        let bin = dir.path().join(name);
        compile_aot_binary(
            &ibc,
            &bin,
            &CompileAotOptions {
                rt_lib_path: Some(rt.clone()),
                ..Default::default()
            },
        )
        .unwrap();
        let out = Command::new(&bin).arg("--print-fuel").output().unwrap();
        assert!(out.status.success(), "{name} failed: {:?}", String::from_utf8_lossy(&out.stderr));
        let stdout = String::from_utf8_lossy(&out.stdout).trim().to_owned();
        let (aot_fuel, _) = parse_fuel_from_stderr(&String::from_utf8_lossy(&out.stderr));
        assert_eq!(stdout, interp_out, "{name} stdout mismatch");
        assert_eq!(aot_fuel, interp_fuel, "{name} fuel_spent mismatch");
    }
}

#[test]
fn aot_stepped_osr_pause_resume_exact_fuel() {
    let rt = ensure_aot_rt_lib();
    let dir = TempDir::new("osr");

    let src = r#"
        function leaf(x) { return x + 1; }
        function work(n) {
            let s = 0;
            for (let i = 0; i < n; i++) s += (i & 1);
            const buf = new Uint8Array(2048);
            buf.fill(2);
            for (let i = 0; i < buf.length; i++) s += buf[i];
            for (let i = 0; i < 200; i++) s += leaf(i);
            return s;
        }
        console.log(work(5000));
    "#;
    let ibc = compile_js(src);
    let (interp_out, interp_fuel) = run_interpreted(&ibc);
    let view = ibex_bc::verify_module_header(&ibc).unwrap();
    let nf = view.header.num_functions as usize;

    // Test both full AOT and mixed AOT/interpreted under resumable OSR fuel stepping!
    let masks: Vec<Option<Vec<bool>>> = vec![
        None,
        Some((0..nf).map(|i| i % 2 == 0).collect()),
        Some((0..nf).map(|i| i % 2 == 1).collect()),
    ];

    for (mi, mask) in masks.into_iter().enumerate() {
        let bin = dir.path().join(format!("osr_{mi}"));
        compile_aot_binary_with_emit(
            &ibc,
            &bin,
            &CompileAotOptions {
                rt_lib_path: Some(rt.clone()),
                ..Default::default()
            },
            &EmitOptions {
                compile_mask: mask,
                ..Default::default()
            },
        )
        .unwrap();

        let out = Command::new(&bin)
            .args(["--step-fuel", "300", "--print-fuel"])
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "mask {mi} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout).trim().to_owned();
        let (aot_fuel, pauses) = parse_fuel_from_stderr(&String::from_utf8_lossy(&out.stderr));
        assert_eq!(stdout, interp_out, "mask {mi} stdout mismatch");
        assert_eq!(aot_fuel, interp_fuel, "mask {mi} fuel_spent mismatch");
        assert!(pauses.unwrap_or(0) >= 5, "expected multiple OSR pauses, got {pauses:?}");
    }
}

#[test]
fn aot_closures_try_catch_finally_mixed_mode() {
    let rt = ensure_aot_rt_lib();
    let dir = TempDir::new("mixed_exc");

    let src = r#"
        const log = [];
        function level3(x) {
            if (x > 0) throw new Error("boom-" + x);
            return "ok3";
        }
        function level2(x) {
            try {
                return level3(x);
            } catch (e) {
                log.push("l2-caught:" + e.message);
                if (x === 2) throw new Error("rethrow-2");
                return "recovered";
            } finally {
                log.push("l2-fin:" + x);
            }
        }
        function level1(x) {
            try {
                return level2(x);
            } catch (e) {
                log.push("l1-caught:" + e.message);
                return "l1-recovered";
            }
        }
        const r0 = level1(0);
        const r1 = level1(1);
        const r2 = level1(2);
        console.log(r0, r1, r2, log.join("|"));
    "#;
    let ibc = compile_js(src);
    let (interp_out, _) = run_interpreted(&ibc);
    let view = ibex_bc::verify_module_header(&ibc).unwrap();
    let nf = view.header.num_functions as usize;

    for (mi, mask) in [
        None,
        Some((0..nf).map(|i| i % 2 == 0).collect::<Vec<_>>()),
        Some((0..nf).map(|i| i % 2 == 1).collect::<Vec<_>>()),
    ]
    .into_iter()
    .enumerate()
    {
        let bin = dir.path().join(format!("exc_{mi}"));
        compile_aot_binary_with_emit(
            &ibc,
            &bin,
            &CompileAotOptions {
                rt_lib_path: Some(rt.clone()),
                ..Default::default()
            },
            &EmitOptions {
                compile_mask: mask,
                ..Default::default()
            },
        )
        .unwrap();
        let out = Command::new(&bin)
            .env("IBEX_GC_STRESS", "1")
            .output()
            .unwrap();
        assert!(out.status.success(), "mask {mi} failed: {}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), interp_out);
    }
}

#[test]
fn aot_deep_recursion_guard_and_gc_stress() {
    let rt = ensure_aot_rt_lib();
    let dir = TempDir::new("recursion");

    let src = r#"
        function rec(n) { return rec(n + 1) + 1; }
        const live = { tag: "survived-gc", arr: [1, 2, 3] };
        let caught = "";
        try {
            rec(0);
        } catch (e) {
            caught = e.name + ":" + e.message;
        }
        console.log(caught, live.tag, live.arr[2]);
    "#;
    let ibc = compile_js(src);
    let bin = dir.path().join("rec_bin");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt.clone()),
            ..Default::default()
        },
    )
    .unwrap();

    let out = Command::new(&bin)
        .env("IBEX_GC_STRESS", "1")
        .output()
        .unwrap();
    assert!(out.status.success(), "rec_bin failed: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    assert_eq!(stdout, "RangeError:Maximum call stack size exceeded survived-gc 3");
}

#[test]
fn aot_ubsan_and_gc_stress_edge_cases() {
    let rt = ensure_aot_rt_lib();
    let dir = TempDir::new("ubsan");

    let src = r#"
        const o = { a: 1.5, b: 1e20, c: -1e20, d: 0 / 0, e: -0, f: Infinity };
        o.g = 3000000001;
        const arr = [1.5, 2.5, 3.5];
        const u8 = new Uint8Array(16);
        u8[0] = 300;
        u8[1] = -5;
        u8[2] = 1e20;
        u8[3] = 0 / 0;
        let bigIdx = arr[1e20];
        let negIdx = arr[-1];
        let nanIdx = arr[0 / 0];
        arr[1e20] = 99;
        const fns = [];
        for (let i = 0; i < 8; i++) {
            const x = i + 0.25;
            fns.push(() => x + o.a);
        }
        let sum = 0;
        for (let i = 0; i < fns.length; i++) sum += fns[i]();
        console.log(
            o.a, o.b, Object.is(o.e, -0), Number.isNaN(o.d),
            o.g & 1, (0 / 0) & -1,
            u8[0], u8[1], u8[2], u8[3],
            bigIdx === undefined, negIdx === undefined, nanIdx === undefined,
            sum
        );
    "#;
    let ibc = compile_js(src);
    let (interp_out, _) = run_interpreted(&ibc);
    let bin = dir.path().join("ubsan_bin");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan: true,
            ..Default::default()
        },
    )
    .unwrap();

    let out = Command::new(&bin)
        .env("IBEX_GC_STRESS", "1")
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "ubsan_bin failed (status {:?}): {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), interp_out);
}

#[test]
fn aot_register_verification_rejects_mismatches() {
    let ibc = compile_js("1 + 2;");
    let hash = fnv1a64(&ibc);
    let view = ibex_bc::verify_module_header(&ibc).unwrap();
    let nf = view.header.num_functions as usize;

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.load_module(ibc).unwrap();

    // Wrong ABI version rejected.
    assert!(
        vm.register_aot_functions(hash, IBEX_AOT_ABI_VERSION + 1, &vec![None; nf])
            .is_err()
    );
    // Wrong content hash rejected.
    assert!(
        vm.register_aot_functions(hash ^ 1, IBEX_AOT_ABI_VERSION, &vec![None; nf])
            .is_err()
    );
    // Wrong function count rejected.
    assert!(
        vm.register_aot_functions(hash, IBEX_AOT_ABI_VERSION, &vec![None; nf + 1])
            .is_err()
    );
    // Valid metadata accepted.
    assert!(
        vm.register_aot_functions(hash, IBEX_AOT_ABI_VERSION, &vec![None; nf])
            .is_ok()
    );
}

#[test]
fn aot_concurrent_builds_same_bytecode_do_not_delete_each_others_temp_source() {
    let rt = ensure_aot_rt_lib();
    let dir = TempDir::new("concurrent");
    let ibc = compile_js("function f(x) { return x * 3 + 1; } console.log(f(13));");

    // Wrapper `cc` script for thread 1: signals it started, waits for thread 2 to finish,
    // then invokes real `clang` on its own temporary `.c` input.
    let started_flag = dir.path().join("t1_started");
    let release_flag = dir.path().join("t1_release");
    let wrapper = dir.path().join("slow_cc.sh");
    let script = format!(
        "#!/bin/sh\nset -e\ntouch \"{}\"\nwhile [ ! -f \"{}\" ]; do sleep 0.02; done\nexec clang \"$@\"\n",
        started_flag.display(),
        release_flag.display()
    );
    std::fs::write(&wrapper, script).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&wrapper, std::fs::Permissions::from_mode(0o755)).unwrap();
    }

    let bin1 = dir.path().join("out_one");
    let bin2 = dir.path().join("out_two");
    let ibc1 = ibc.clone();
    let rt1 = rt.clone();
    let bin1_c = bin1.clone();
    let wrapper_c = wrapper.to_string_lossy().into_owned();
    let handle = std::thread::spawn(move || {
        compile_aot_binary(
            &ibc1,
            &bin1_c,
            &CompileAotOptions {
                rt_lib_path: Some(rt1),
                cc: Some(wrapper_c),
                ..Default::default()
            },
        )
    });

    // Wait until build 1 has created its temp file and entered the compiler wrapper.
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
    while !started_flag.exists() {
        assert!(
            std::time::Instant::now() < deadline,
            "timed out waiting for thread 1 cc wrapper to start"
        );
        std::thread::sleep(std::time::Duration::from_millis(10));
    }

    // Run build 2 with the exact same bytecode to completion while build 1 is paused.
    compile_aot_binary(
        &ibc,
        &bin2,
        &CompileAotOptions {
            rt_lib_path: Some(rt.clone()),
            ..Default::default()
        },
    )
    .expect("second concurrent build must succeed");

    // Release build 1 — its private temp file must still exist!
    std::fs::write(&release_flag, b"go").unwrap();
    handle
        .join()
        .unwrap()
        .expect("first concurrent build must still find its temp C input");

    for bin in [&bin1, &bin2] {
        let out = Command::new(bin).output().unwrap();
        assert!(out.status.success());
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "40");
    }

    // Also verify failing compiler invocation cleans up its temp file.
    let bad_bin = dir.path().join("out_bad");
    let err = compile_aot_binary(
        &ibc,
        &bad_bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            cc: Some("/nonexistent/ibex-missing-cc".to_owned()),
            ..Default::default()
        },
    );
    assert!(err.is_err());
    let prefix = format!("ibex_aot_{}_{:016x}_", std::process::id(), fnv1a64(&ibc));
    let leaked: Vec<_> = std::fs::read_dir(std::env::temp_dir())
        .unwrap()
        .filter_map(|e| e.ok())
        .filter(|e| e.file_name().to_string_lossy().starts_with(&prefix))
        .collect();
    assert!(leaked.is_empty(), "leaked temp C files: {leaked:?}");
}

#[test]
fn aot_step_fuel_zero_rejected_and_step_fuel_one_completes() {
    let rt = ensure_aot_rt_lib();
    let dir = TempDir::new("step_fuel_zero");
    let ibc = compile_js(
        "function seven(n) { let s = 0; for (let i = 0; i < n; i++) s += 1; return s; } console.log(seven(7));",
    );
    let bin = dir.path().join("seven_bin");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ..Default::default()
        },
    )
    .unwrap();

    // `--step-fuel 0` must fail immediately instead of looping forever.
    let zero_out = Command::new(&bin)
        .args(["--step-fuel", "0"])
        .output()
        .unwrap();
    assert!(
        !zero_out.status.success(),
        "--step-fuel 0 must exit non-zero"
    );
    let zero_err = String::from_utf8_lossy(&zero_out.stderr);
    assert!(
        zero_err.contains("--step-fuel"),
        "expected diagnostic on stderr, got: {zero_err}"
    );

    // `--step-fuel 1` must print 7, report at least 1 pause, and exit 0.
    let one_out = Command::new(&bin)
        .args(["--step-fuel", "1", "--print-fuel"])
        .output()
        .unwrap();
    assert!(
        one_out.status.success(),
        "--step-fuel 1 failed: {}",
        String::from_utf8_lossy(&one_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&one_out.stdout).trim(), "7");
    let (_, pauses) = parse_fuel_from_stderr(&String::from_utf8_lossy(&one_out.stderr));
    assert!(pauses.unwrap_or(0) >= 1, "expected at least one pause, got {pauses:?}");
}
