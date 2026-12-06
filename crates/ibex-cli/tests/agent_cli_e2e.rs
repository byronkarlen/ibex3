//! End-to-end CLI tests for hardened `ibex3` (`LLP 0014.000` & `LLP 0014.001 §2.4`):
//! - Unknown flag rejection (exit 2)
//! - Semantic exit codes (`0`, `1`, `2`, `3`, `4`, `5`)
//! - Full stack traces printed by default on uncaught exceptions
//! - Unhandled Promise rejection detection & exit 1
//! - `--json` envelope isolating guest `console.*` / `print` logs from stdout
//! - `--describe --json` live realm introspection
//! - `--now-ms`, `--seed`, `--tz` deterministic execution flags
//! - stdin `-` piping

use ibex_compile::{CompileOptions, compile_source};
use std::io::Write;
use std::process::{Command, Stdio};

fn compile(src: &str, name: &str) -> Vec<u8> {
    compile_source(
        src,
        &CompileOptions {
            filename: name.to_owned(),
            ..CompileOptions::default()
        },
    )
    .expect("compile")
}

fn run_ibex3_stdin(args: &[&str], ibc: &[u8]) -> std::process::Output {
    let bin = env!("CARGO_BIN_EXE_ibex3");
    let mut child = Command::new(bin)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn ibex3");
    child.stdin.take().unwrap().write_all(ibc).unwrap();
    child.wait_with_output().unwrap()
}

#[test]
fn cli_rejects_unknown_flags_with_exit_2() {
    let bin = env!("CARGO_BIN_EXE_ibex3");
    let out = Command::new(bin)
        .args(["--not-a-real-flag", "foo.ibc"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("unknown option"),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn cli_describe_json_succeeds_without_input_file() {
    let bin = env!("CARGO_BIN_EXE_ibex3");
    let out = Command::new(bin)
        .args(["--describe", "--json"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("\"ok\":true"), "stdout: {stdout}");
    assert!(stdout.contains("\"exitCode\":0"), "stdout: {stdout}");
    assert!(stdout.contains("\"realm\":{"), "stdout: {stdout}");
    assert!(stdout.contains("\"console\""), "stdout: {stdout}");
}

#[test]
fn cli_semantic_exit_codes_and_full_stack_traces() {
    // 1. Uncaught throw -> exit 1 with full file:line:col stack trace on stderr
    let ibc_throw = compile(
        "function boom() { throw new TypeError('bad arg'); }\nboom();",
        "boom.js",
    );
    let out = run_ibex3_stdin(&["-"], &ibc_throw);
    assert_eq!(out.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("TypeError: bad arg"), "stderr: {stderr}");
    assert!(stderr.contains("at boom (boom.js:1:"), "stderr: {stderr}");

    // 2. Fuel exhaustion -> exit 3
    let ibc_loop = compile("function spin() { while (true) {} } spin();", "loop.js");
    let out_fuel = run_ibex3_stdin(&["--fuel", "500", "--json", "-"], &ibc_loop);
    assert_eq!(out_fuel.status.code(), Some(3));
    let j_fuel = String::from_utf8_lossy(&out_fuel.stdout);
    assert!(j_fuel.contains("\"exitCode\":3"), "json: {j_fuel}");
    assert!(j_fuel.contains("\"reason\":\"out_of_fuel\""), "json: {j_fuel}");
    assert!(j_fuel.contains("\"fn\":\"spin\""), "json: {j_fuel}");

    // 3. Wall-clock timeout -> exit 4
    let out_to = run_ibex3_stdin(&["--timeout-ms", "10", "--json", "-"], &ibc_loop);
    assert_eq!(out_to.status.code(), Some(4));
    let j_to = String::from_utf8_lossy(&out_to.stdout);
    assert!(j_to.contains("\"exitCode\":4"), "json: {j_to}");
    assert!(j_to.contains("\"reason\":\"deadline_exceeded\""), "json: {j_to}");

    // 4. OOM -> exit 5
    let ibc_oom = compile(
        "const a = []; while (true) a.push(new Uint8Array(65536));",
        "oom.js",
    );
    let out_oom = run_ibex3_stdin(&["--max-heap-mb", "2", "--json", "-"], &ibc_oom);
    assert_eq!(out_oom.status.code(), Some(5));
    let j_oom = String::from_utf8_lossy(&out_oom.stdout);
    assert!(j_oom.contains("\"exitCode\":5"), "json: {j_oom}");
    assert!(j_oom.contains("\"reason\":\"out_of_memory\""), "json: {j_oom}");

    // 5. Unhandled promise rejection -> exit 1
    let ibc_rej = compile("Promise.reject(new Error('dropped'));", "rej.js");
    let out_rej = run_ibex3_stdin(&["--json", "-"], &ibc_rej);
    assert_eq!(out_rej.status.code(), Some(1));
    let j_rej = String::from_utf8_lossy(&out_rej.stdout);
    assert!(j_rej.contains("\"unhandledRejections\":[{"), "json: {j_rej}");
    assert!(j_rej.contains("Error: dropped"), "json: {j_rej}");
}

#[test]
fn cli_json_isolates_guest_logs_and_deterministic_flags() {
    let ibc = compile(
        r#"
        console.log({ now: Date.now(), tz: new Date(Date.now()).getTimezoneOffset(), r: Math.random() });
        print("raw-line");
        "#,
        "det.js",
    );
    let args = [
        "--json",
        "--now-ms",
        "1700000000000",
        "--seed",
        "12345",
        "--tz",
        "-480",
        "-",
    ];
    let out1 = run_ibex3_stdin(&args, &ibc);
    let out2 = run_ibex3_stdin(&args, &ibc);
    assert_eq!(out1.status.code(), Some(0));
    assert_eq!(out2.status.code(), Some(0));
    let s1 = String::from_utf8_lossy(&out1.stdout);
    let s2 = String::from_utf8_lossy(&out2.stdout);
    // Both runs emit identical logs (Date.now, tz offset 480, deterministic Math.random)!
    assert!(s1.contains("now: 1700000000000"), "s1: {s1}");
    assert!(s1.contains("tz: 480"), "s1: {s1}");
    assert!(s1.contains("raw-line"), "s1: {s1}");
    // Extract the `"logs":[...]` slice and confirm bit-for-bit equality across runs!
    let logs1 = s1.split("\"logs\":").nth(1).unwrap().split(",\"logsTruncated\"").next().unwrap();
    let logs2 = s2.split("\"logs\":").nth(1).unwrap().split(",\"logsTruncated\"").next().unwrap();
    assert_eq!(logs1, logs2);
}
