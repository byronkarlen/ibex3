//! Regression tests for CLI fuel parsing, PGO training cache identity,
//! benchmark selection validation, and filesystem issue checker untracked paths.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn unique_temp_dir(prefix: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("{prefix}-{}-{nanos}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// Issue #4 (`20261202-cli-fuel-parse-error`):
/// Invalid explicit `--fuel` must fail before module loading or snapshot restoration.
#[test]
fn cli_rejects_invalid_fuel_before_loading_module_or_snapshot() {
    let bin = env!("CARGO_BIN_EXE_ibex3");

    for args in [
        &["--fuel", "abc", "/nonexistent/module.ibc"][..],
        &["--fuel", "-10", "/nonexistent/module.ibc"][..],
        &["--fuel", "99999999999999999999999999", "--load-snapshot", "/nonexistent/snap.ibs"][..],
        &["--fuel=bogus", "/nonexistent/module.ibc"][..],
        &["/nonexistent/module.ibc", "--fuel"][..],
    ] {
        let out = Command::new(bin).args(args).output().unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(
            out.status.code(),
            Some(2),
            "expected exit code 2 for args {args:?}, stderr={stderr}"
        );
        assert!(
            stderr.contains("--fuel"),
            "expected --fuel diagnostic for args {args:?}, stderr={stderr}"
        );
        assert!(
            !stderr.contains("failed to read"),
            "must fail before trying to read module/snapshot for args {args:?}, stderr={stderr}"
        );
    }
}

/// Issue #5 (`20261202-pgo-training-cache-identity`):
/// Warm PGO training cache must refresh bytecode when wrapped source, compile flags, or compiler
/// binary change, while preserving cache hits between passes with identical inputs.
#[test]
fn pgo_training_cache_refreshes_on_source_option_or_compiler_change() {
    let root = repo_root();
    let dir = unique_temp_dir("ibex3-pgo-cache-test");
    let pgo_train_url = format!("file://{}", root.join("bench/pgo-train.mjs").display());

    // Write a tiny mock compiler and mock VM runner so this test is self-contained and fast.
    let mock_compiler = dir.join("mock-ibex3c.mjs");
    let mock_vm = dir.join("mock-ibex3.mjs");
    let compiler_v1 = r#"#!/usr/bin/env node
import { readFileSync, writeFileSync } from 'node:fs';
const args = process.argv.slice(2);
const srcPath = args[0];
const outIdx = args.indexOf('-o');
const outPath = args[outIdx + 1];
const flags = args.slice(outIdx + 2).join(',');
const src = readFileSync(srcPath, 'utf8');
writeFileSync(outPath, JSON.stringify({ compiler: 'v1', flags, src }));
"#;
    let vm_script = r#"#!/usr/bin/env node
import { readFileSync } from 'node:fs';
const { src } = JSON.parse(readFileSync(process.argv[2], 'utf8'));
const fn = new Function('print', src);
fn((line) => console.log(line));
"#;
    fs::write(&mock_compiler, compiler_v1).unwrap();
    fs::write(&mock_vm, vm_script).unwrap();

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&mock_compiler, fs::Permissions::from_mode(0o755)).unwrap();
        fs::set_permissions(&mock_vm, fs::Permissions::from_mode(0o755)).unwrap();
    }

    let driver = format!(
        r#"
import assert from 'node:assert/strict';
import {{ createHash }} from 'node:crypto';
import {{ readFileSync, writeFileSync }} from 'node:fs';
import {{ join }} from 'node:path';
import {{ runTraining }} from {pgo_train_url:?};

const dir = {dir:?};
const bin = {mock_vm:?};
const compiler = {mock_compiler:?};
const warmCache = join(dir, 'warm-cache');
const freshCache = join(dir, 'fresh-cache');

const sha = (p) => createHash('sha256').update(readFileSync(p)).digest('hex');

const w1 = [{{ id: 'w-mut', kind: 'boot', src: 'function benchMain() {{ return 1; }}', expected: '1' }}];
const r1 = runTraining({{ bin, compiler, cacheDir: warmCache, workloads: w1, quiet: true }});
assert.equal(r1.compiled, 1);
assert.equal(r1.cacheHits, 0);
const hashV1 = sha(join(warmCache, 'w-mut.ibc'));

// Identical inputs (e.g. second PGO pass) MUST reuse the cached bytecode.
const r2 = runTraining({{ bin, compiler, cacheDir: warmCache, workloads: w1, quiet: true }});
assert.equal(r2.compiled, 0);
assert.equal(r2.cacheHits, 1);
assert.equal(sha(join(warmCache, 'w-mut.ibc')), hashV1);

// Changing source while keeping ID and expected answer MUST recompile and match a fresh cache.
const w2 = [{{
  id: 'w-mut',
  kind: 'boot',
  src: 'function benchMain() {{ let s = 0; for (let i = 0; i < 1; i++) s += 1; return s; }}',
  expected: '1',
}}];
const r3 = runTraining({{ bin, compiler, cacheDir: warmCache, workloads: w2, quiet: true }});
assert.equal(r3.compiled, 1);
assert.equal(r3.cacheHits, 0);
const hashV2Warm = sha(join(warmCache, 'w-mut.ibc'));
assert.notEqual(hashV2Warm, hashV1);

runTraining({{ bin, compiler, cacheDir: freshCache, workloads: w2, quiet: true }});
const hashV2Fresh = sha(join(freshCache, 'w-mut.ibc'));
assert.equal(hashV2Warm, hashV2Fresh);

// Changing compilation options (ts: true) MUST invalidate cache.
const w3 = [{{ ...w2[0], ts: true }}];
const r4 = runTraining({{ bin, compiler, cacheDir: warmCache, workloads: w3, quiet: true }});
assert.equal(r4.compiled, 1);
assert.equal(r4.cacheHits, 0);
const hashTs = sha(join(warmCache, 'w-mut.ibc'));
assert.notEqual(hashTs, hashV2Warm);

// Changing the compiler binary MUST invalidate cache.
const curCompiler = readFileSync(compiler, 'utf8');
writeFileSync(compiler, curCompiler.replace("compiler: 'v1'", "compiler: 'v2'"));
const r5 = runTraining({{ bin, compiler, cacheDir: warmCache, workloads: w3, quiet: true }});
assert.equal(r5.compiled, 1);
assert.equal(r5.cacheHits, 0);
assert.notEqual(sha(join(warmCache, 'w-mut.ibc')), hashTs);
"#,
        pgo_train_url = pgo_train_url,
        dir = dir.to_string_lossy(),
        mock_vm = mock_vm.to_string_lossy(),
        mock_compiler = mock_compiler.to_string_lossy(),
    );

    let out = Command::new("node")
        .args(["--input-type=module", "-e", &driver])
        .output()
        .unwrap();
    let _ = fs::remove_dir_all(&dir);
    assert!(
        out.status.success(),
        "pgo-train cache test failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

/// Issue #6 (`20261202-benchmark-empty-selection`):
/// Benchmark harness must fail non-zero and not write `--out` when explicitly requested engines
/// are unavailable or when `--filter` matches zero workloads.
#[test]
fn benchmark_runner_rejects_missing_engines_and_empty_workload_filter() {
    let root = repo_root();
    let dir = unique_temp_dir("ibex3-bench-select-test");
    let out_file = dir.join("empty-bench.json");

    let out = Command::new("node")
        .current_dir(&root)
        .args([
            "bench/run.mjs",
            "--engines",
            "node,unavailable",
            "--filter",
            "no-such-workload",
            "--out",
            out_file.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "expected non-zero exit, stderr={stderr}");
    assert!(
        stderr.contains("unavailable"),
        "expected missing engine diagnostic, stderr={stderr}"
    );
    assert!(
        stderr.contains("no-such-workload"),
        "expected empty workload filter diagnostic, stderr={stderr}"
    );
    assert!(
        !out_file.exists(),
        "must not write output JSON on invalid selection"
    );

    // Also test empty workload filter alone with an available engine (`node`).
    let out2 = Command::new("node")
        .current_dir(&root)
        .args([
            "bench/run.mjs",
            "--engines",
            "node",
            "--filter",
            "no-such-workload",
            "--out",
            out_file.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!out2.status.success());
    assert!(String::from_utf8_lossy(&out2.stderr).contains("no-such-workload"));
    assert!(!out_file.exists());

    let _ = fs::remove_dir_all(&dir);
}

/// Issue #7 (`20261202-issue-check-untracked-path`):
/// Scoped `issue.mjs check <path>` must validate untracked files (such as newly created issues
/// before staging) and report an error for nonexistent explicit paths.
#[test]
fn issue_checker_validates_untracked_and_missing_explicit_paths() {
    let root = repo_root();
    let issue_script = root.join("scripts/issue.mjs");
    let repo = unique_temp_dir("ibex3-issue-check-test");

    let git_init = Command::new("git")
        .current_dir(&repo)
        .args(["init", "-q"])
        .status()
        .unwrap();
    assert!(git_init.success());

    // 1. Untracked broken issue file passed explicitly must be scanned and rejected!
    fs::create_dir_all(repo.join("issues")).unwrap();
    let broken_rel = "issues/20261202-worker.md";
    fs::write(
        repo.join(broken_rel),
        "# Broken worker\n\n**Status:** Broken\n\nBody.\n",
    )
    .unwrap();

    let broken_out = Command::new("node")
        .current_dir(&repo)
        .args([issue_script.to_str().unwrap(), "check", broken_rel, "--fix"])
        .output()
        .unwrap();
    let broken_stdout = String::from_utf8_lossy(&broken_out.stdout);
    let broken_stderr = String::from_utf8_lossy(&broken_out.stderr);
    assert!(
        !broken_out.status.success(),
        "untracked broken issue must fail check!\nstdout={broken_stdout}\nstderr={broken_stderr}"
    );
    assert!(
        broken_stdout.contains("1 issue scanned"),
        "expected 1 issue scanned, stdout={broken_stdout}"
    );
    assert!(
        broken_stderr.contains("Broken"),
        "expected status diagnostic in stderr={broken_stderr}"
    );

    // 2. Normal `issue new` followed by scoped `check` before staging must scan and pass.
    let new_out = Command::new("node")
        .current_dir(&repo)
        .args([
            issue_script.to_str().unwrap(),
            "new",
            "Sample untracked issue",
            "--systems",
            "Tooling",
            "--author",
            "Test Suite",
            "--date",
            "2026-12-02",
            "--slug",
            "sample-untracked",
            "--quiet",
        ])
        .output()
        .unwrap();
    assert!(
        new_out.status.success(),
        "issue new failed: {}",
        String::from_utf8_lossy(&new_out.stderr)
    );

    let new_path = "issues/20261202-sample-untracked.md";
    let check_new = Command::new("node")
        .current_dir(&repo)
        .args([issue_script.to_str().unwrap(), "check", new_path, "--fix"])
        .output()
        .unwrap();
    let check_new_stdout = String::from_utf8_lossy(&check_new.stdout);
    assert!(
        check_new.status.success(),
        "scoped check on new untracked issue failed: {}",
        String::from_utf8_lossy(&check_new.stderr)
    );
    assert!(
        check_new_stdout.contains("1 issue scanned"),
        "expected 1 issue scanned, stdout={check_new_stdout}"
    );

    // 3. Explicit nonexistent path must fail with a clear error (never silently pass).
    let missing_out = Command::new("node")
        .current_dir(&repo)
        .args([
            issue_script.to_str().unwrap(),
            "check",
            "issues/20261202-does-not-exist.md",
        ])
        .output()
        .unwrap();
    let missing_stderr = String::from_utf8_lossy(&missing_out.stderr);
    assert!(
        !missing_out.status.success(),
        "missing explicit path must fail check"
    );
    assert!(
        missing_stderr.contains("does not exist"),
        "expected missing file diagnostic, stderr={missing_stderr}"
    );

    let _ = fs::remove_dir_all(&repo);
}
