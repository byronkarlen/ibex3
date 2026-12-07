//! Integration tests for LLP 0021.000 (unboxed recursive numeric twins with Option 1B
//! cold-path `CallFrame` materialization, counted-loop `Call0..3`/`CallProp0` leaf inlining,
//! and `--aot-report`/`--aot-report-json`) and LLP 0021.003 (`optimize_size`).
//!
//! @ref LLP 0021.000#3-acceptance-criteria--verification-gates — numeric twins & call-leaf loop tests
//! @ref LLP 0021.003#3-acceptance-criteria--verification-gates — optimize_size binary test

use ibex_aot::{CompileAotOptions, analyze_module_report, compile_aot_binary, find_aot_rt_lib};
use ibex_compile::{CompileOptions, compile_source};
use ibex_vm::{Vm, VmConfig};
use std::path::PathBuf;
use std::process::Command;
use std::sync::{Arc, Mutex};

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let p = std::env::temp_dir().join(format!(
            "ibex_aot_dc_{tag}_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir_all(&p).unwrap();
        Self(p)
    }
    fn path(&self) -> &std::path::Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn ensure_aot_rt_lib() -> PathBuf {
    if let Some(p) = find_aot_rt_lib() {
        return p;
    }
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let status = Command::new("cargo")
        .args(["build", "--release", "-p", "ibex-aot-rt"])
        .current_dir(&root)
        .status()
        .expect("cargo build ibex-aot-rt");
    assert!(status.success(), "building libibex_aot_rt.a failed");
    root.join("target/release/libibex_aot_rt.a")
}

fn compile_ts(src: &str) -> Vec<u8> {
    compile_source(
        src,
        &CompileOptions {
            is_typescript: true,
            ..Default::default()
        },
    )
    .expect("compile_source failed")
}

fn run_interpreted(ibc: &[u8]) -> (String, u64) {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let logs: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(Vec::new()));
    let logs_cb = Arc::clone(&logs);
    vm.print_sink = Some(Box::new(move |line| {
        logs_cb.lock().unwrap().push(line.to_owned());
    }));
    vm.run_module(ibc.to_vec()).expect("interpreted run failed");
    let out = logs.lock().unwrap().join("\n");
    (out, vm.fuel_spent())
}

fn parse_fuel(stderr: &str) -> (u64, Option<u64>) {
    let mut fuel = None;
    let mut pauses = None;
    for tok in stderr.split_whitespace() {
        if let Some(v) = tok.strip_prefix("fuel_spent=") {
            fuel = v.parse::<u64>().ok();
        } else if let Some(v) = tok.strip_prefix("pauses=") {
            pauses = v.parse::<u64>().ok();
        }
    }
    (fuel.expect("missing fuel_spent in stderr"), pauses)
}

#[test]
fn numeric_twin_global_and_nested_osr_step_fuel_and_adversarial_parity() {
    let rt = ensure_aot_rt_lib();
    let dir = TempDir::new("twin");

    // Part 1: exact output + exact fuel_spent parity (including --step-fuel 1 & 17, GC stress, UBSan)
    let src = r#"
        function fib(n: number): number {
            return n < 2 ? n : fib(n - 1) + fib(n - 2);
        }
        function runNested(): number {
            function nfib(n: number): number {
                return n < 2 ? n : nfib(n - 1) + nfib(n - 2);
            }
            return nfib(14);
        }
        function rebindFib(n: number): number {
            return n < 2 ? n : rebindFib(n - 1) + rebindFib(n - 2);
        }
        const a = fib(14);
        const b = runNested();
        const c = (fib as any)("6");
        const orig = rebindFib;
        const r1 = orig(6);
        (rebindFib as any) = (_x: number) => 999;
        const r2 = orig(6);
        console.log([a, b, c, r1, r2].join(","));
    "#;

    let ibc = compile_ts(src);
    let report = analyze_module_report(&ibc).unwrap();
    let twin_names: Vec<&str> = report
        .functions
        .iter()
        .filter(|f| f.is_numeric_twin)
        .map(|f| f.name.as_str())
        .collect();
    assert!(
        twin_names.contains(&"fib") && twin_names.contains(&"nfib"),
        "expected fib & nfib to be numeric twins, got: {twin_names:?}"
    );
    let json = report.to_json();
    assert!(json.contains("\"isNumericTwin\":true"), "report json: {json}");

    let (interp_out, interp_fuel) = run_interpreted(&ibc);
    assert_eq!(interp_out, "377,377,8,8,1998");

    let bin = dir.path().join("twin_bin");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt.clone()),
            ..Default::default()
        },
    )
    .unwrap();

    // 1. Normal run: exact output + exact fuel_spent parity.
    let out = Command::new(&bin).arg("--print-fuel").output().unwrap();
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    let (aot_fuel, _) = parse_fuel(&String::from_utf8_lossy(&out.stderr));
    assert_eq!(stdout, interp_out);
    assert_eq!(aot_fuel, interp_fuel, "normal fuel_spent mismatch");

    // 2. Option 1B mid-recursion OSR pause/resume parity with `--step-fuel 17` and `--step-fuel 1`!
    for step in ["17", "1"] {
        let out = Command::new(&bin)
            .args(["--step-fuel", step, "--print-fuel"])
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "step={step} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout).trim().to_owned();
        let (step_fuel, pauses) = parse_fuel(&String::from_utf8_lossy(&out.stderr));
        assert_eq!(stdout, interp_out, "step={step} stdout mismatch");
        assert_eq!(step_fuel, interp_fuel, "step={step} fuel_spent mismatch");
        assert!(pauses.unwrap_or(0) >= 50, "step={step} expected >=50 pauses, got {pauses:?}");
    }

    // 3. GC stress + UBSan parity on the numeric twin binary.
    let gc_out = Command::new(&bin)
        .env("IBEX_GC_STRESS", "1")
        .arg("--print-fuel")
        .output()
        .unwrap();
    assert!(gc_out.status.success());
    assert_eq!(String::from_utf8_lossy(&gc_out.stdout).trim(), interp_out);

    let ubsan_bin = dir.path().join("twin_ubsan");
    compile_aot_binary(
        &ibc,
        &ubsan_bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt.clone()),
            ubsan: true,
            ..Default::default()
        },
    )
    .unwrap();
    let ubsan_out = Command::new(&ubsan_bin)
        .args(["--step-fuel", "23", "--print-fuel"])
        .output()
        .unwrap();
    assert!(
        ubsan_out.status.success(),
        "ubsan failed: {}",
        String::from_utf8_lossy(&ubsan_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&ubsan_out.stdout).trim(), interp_out);

    // Part 2: deep stack overflow inside numeric twin throws catchable RangeError (LLP 0004 aot_depth=256).
    let ov_src = r#"
        function overflow(n: number): number {
            return n <= 0 ? 0 : 1 + overflow(n - 1);
        }
        let ovErr = "none";
        try { overflow(10000); } catch (e: any) { ovErr = e && e.name ? String(e.name) : String(e); }
        console.log(ovErr);
    "#;
    let ov_ibc = compile_ts(ov_src);
    let ov_bin = dir.path().join("twin_overflow");
    compile_aot_binary(
        &ov_ibc,
        &ov_bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ..Default::default()
        },
    )
    .unwrap();
    let ov_out = Command::new(&ov_bin).output().unwrap();
    assert!(ov_out.status.success());
    assert_eq!(String::from_utf8_lossy(&ov_out.stdout).trim(), "RangeError");
}

#[test]
fn call_leaf_loop_direct_method_arity_and_step_fuel_parity() {
    let rt = ensure_aot_rt_lib();
    let dir = TempDir::new("call_leaf");

    // Covers:
    // - Call0 / Call1 / Call3 via opaque closure cell (`m-call*`)
    // - CallProp0 method call on class instance (`m-call-method`)
    // - Method shadowing (`o.m = () => 7`) invalidating PIC cleanly
    // - Arity mismatch (2-param leaf called with 1 arg must NOT take numeric shortcut)
    let src = r#"
        const _h: any[] = [];
        function opaque(x: any) { _h.push(x); return _h[_h.length - 1]; }
        const f0 = opaque(function () { return 3; });
        const f1 = opaque(function (a: number) { return a * 2 + 1; });
        const f3 = opaque(function (a: number, b: number, c: number) { return a + b + c; });
        const fArity = opaque(function (a: number, b: number) { return b === undefined ? 5 : a + b; });
        class C { m() { return 4; } }
        const o = opaque(new C());

        function runCalls(n: number) {
            let s = 0;
            for (let i = 0; i < n; i++) s += f0();
            for (let i = 0; i < n; i++) s += f1(i & 3);
            for (let i = 0; i < n; i++) s += f3(1, 2, i & 1);
            for (let i = 0; i < n; i++) s += o.m();
            for (let i = 0; i < 10; i++) s += fArity(i);
            return s;
        }
        const first = runCalls(200);
        o.m = function () { return 7; };
        const second = runCalls(20);
        console.log(first + "," + second);
    "#;

    let ibc = compile_ts(src);
    let report = analyze_module_report(&ibc).unwrap();
    let has_call_leaf = report
        .functions
        .iter()
        .any(|f| f.counted_loops.iter().any(|l| l.kind == "call_leaf"));
    assert!(has_call_leaf, "expected CallLeafLoop in report:\n{}", report.format_text());

    let (interp_out, interp_fuel) = run_interpreted(&ibc);

    let bin = dir.path().join("call_leaf_bin");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt.clone()),
            optimize_size: true,
            ..Default::default()
        },
    )
    .unwrap();

    for step in ["0", "300", "1"] {
        let mut cmd = Command::new(&bin);
        if step != "0" {
            cmd.args(["--step-fuel", step]);
        }
        cmd.arg("--print-fuel");
        let out = cmd.output().unwrap();
        assert!(
            out.status.success(),
            "step={step} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout).trim().to_owned();
        let (aot_fuel, _) = parse_fuel(&String::from_utf8_lossy(&out.stderr));
        assert_eq!(stdout, interp_out, "step={step} stdout mismatch");
        assert_eq!(aot_fuel, interp_fuel, "step={step} fuel_spent mismatch");
    }

    // Also run under IBEX_GC_STRESS=1.
    let gc = Command::new(&bin)
        .env("IBEX_GC_STRESS", "1")
        .output()
        .unwrap();
    assert!(gc.status.success());
    assert_eq!(String::from_utf8_lossy(&gc.stdout).trim(), interp_out);
}

#[test]
fn int64_loops_entry_proven_twins_and_global_call_leaf_parity() {
    // @ref LLP 0021.004#4-verification--acceptance-gates-same-host-apple-silicon — adversarial parity
    let rt = ensure_aot_rt_lib();
    let dir = TempDir::new("llp0017_004");
    let src = r#"
        function runAstra(x: number): number {
            let s = 0;
            for (let i = 0; i < 64; i++) s += (x + x + 1) & 1;
            return s;
        }
        function runNegZero(a: number): string {
            let last = 0;
            for (let i = 0; i < 16; i++) last = (i & 0) * a;
            return Object.is(last, -0) ? "neg0" : "pos0";
        }
        function fib(n: number): number {
            return n < 2 ? n : fib(n - 1) + fib(n - 2);
        }
        function tak(x: number, y: number, z: number): number {
            return y < x ? tak(tak(x - 1, y, z), tak(y - 1, z, x), tak(z - 1, x, y)) : z;
        }
        function h(x: number): number { return (x & 7) + 1; }
        function g(x: number): number { return h(x) + h(x + 1); }
        function f(x: number): number { return g(x) + (x & 1); }
        function dot(a: { x: number; y: number; z: number }, b: { x: number; y: number; z: number }): number {
            return a.x * b.x + a.y * b.y + a.z * b.z;
        }
        function g1(x: number): number { return (x & 3) + 1; }
        function g2(x: number): number { return (x & 3) + 10; }
        (globalThis as any).dynFn = g1;
        let sm = 0;
        for (let i = 0; i < 200; i++) sm += f(i);
        let sv = 0;
        for (let i = 0; i < 200; i++) {
            const a = { x: i & 7, y: 1, z: 2 };
            const b = { x: 1, y: 2, z: 3 };
            sv += dot(a, b);
        }
        let sg = 0;
        for (let i = 0; i < 100; i++) sg += (globalThis as any).dynFn(i);
        (globalThis as any).dynFn = g2;
        for (let i = 0; i < 100; i++) sg += (globalThis as any).dynFn(i);
        console.log(
            runAstra(4503599627370496),
            runNegZero(-1),
            fib(14),
            fib(1.5),
            tak(12, 8, 4),
            tak(3.5, 2.5, 1.5),
            sm,
            sv,
            sg
        );
    "#;
    let ibc = compile_ts(src);
    let (interp_out, interp_fuel) = run_interpreted(&ibc);
    assert_eq!(interp_out, "0 neg0 377 1.5 5 2.5 1900 2300 1400");

    let bin = dir.path().join("llp0017_004_bin");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ..Default::default()
        },
    )
    .unwrap();
    for step in ["0", "1", "7", "23"] {
        let mut cmd = Command::new(&bin);
        if step != "0" {
            cmd.args(["--step-fuel", step]);
        }
        cmd.arg("--print-fuel");
        let out = cmd.output().unwrap();
        assert!(out.status.success(), "step={step}: {}", String::from_utf8_lossy(&out.stderr));
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), interp_out);
        let (aot_fuel, _) = parse_fuel(&String::from_utf8_lossy(&out.stderr));
        assert_eq!(aot_fuel, interp_fuel, "step={step} fuel mismatch");
    }
}
