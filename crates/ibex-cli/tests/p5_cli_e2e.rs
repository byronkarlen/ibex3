//! End-to-end CLI tests for LLP 0005.005: `--stats` GC pause telemetry, TLA execution/rejection,
//! and opt-in `--features intl`.

use std::{
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use ibex_compile::{CompileOptions, compile_file};
#[cfg(feature = "intl")]
use ibex_compile::compile_source;

static NEXT_ID: AtomicU64 = AtomicU64::new(1);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let n = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "ibex-cli-p5-{tag}-{}-{n}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn write(&self, rel: &str, bytes: &[u8]) -> PathBuf {
        let p = self.0.join(rel);
        std::fs::write(&p, bytes).unwrap();
        p
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn cli_stats_prints_separate_minor_and_major_gc_telemetry_and_runs_tla() {
    let dir = TempDir::new("stats-tla");
    dir.write("dep.mjs", b"export const v = await Promise.resolve(21);\n");
    let main = dir.write(
        "main.mjs",
        b"import { v } from './dep.mjs';\nlet a = []; for (let i = 0; i < 5000; i++) a.push({ i });\nconsole.log(v * 2, a.length);\n",
    );
    let ibc = compile_file(&main, &CompileOptions::default()).unwrap();
    let ibc_path = dir.write("bundle.ibc", &ibc);

    let out = Command::new(env!("CARGO_BIN_EXE_ibex3"))
        .arg("--stats")
        .arg(&ibc_path)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "ibex3 failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout).unwrap();
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert_eq!(stdout.trim(), "42 5000");
    assert!(stderr.contains("minor_gcs="), "stderr: {stderr}");
    assert!(stderr.contains("minor_gc_total_us="), "stderr: {stderr}");
    assert!(stderr.contains("minor_gc_max_us="), "stderr: {stderr}");
    assert!(stderr.contains("minor_gc_buckets="), "stderr: {stderr}");
    assert!(stderr.contains("major_gcs="), "stderr: {stderr}");
    assert!(stderr.contains("major_gc_total_us="), "stderr: {stderr}");
    assert!(stderr.contains("major_gc_max_us="), "stderr: {stderr}");
    assert!(stderr.contains("major_gc_buckets="), "stderr: {stderr}");

    // Uncaught TLA rejection exits non-zero
    let bad = dir.write("bad.mjs", b"await Promise.reject(new Error('cli-tla-err'));\n");
    let bad_ibc = compile_file(&bad, &CompileOptions::default()).unwrap();
    let bad_path = dir.write("bad.ibc", &bad_ibc);
    let bad_out = Command::new(env!("CARGO_BIN_EXE_ibex3"))
        .arg(&bad_path)
        .output()
        .unwrap();
    assert!(!bad_out.status.success());
    assert!(String::from_utf8_lossy(&bad_out.stderr).contains("cli-tla-err"));
}

#[cfg(feature = "intl")]
#[test]
fn cli_intl_feature_exposes_intl_end_to_end() {
    let dir = TempDir::new("intl-cli");
    let src = r#"
const c = Intl.getCanonicalLocales(["en-us", "DE-de"]).join(",");
const n = new Intl.NumberFormat("en-US", { style: "currency", currency: "USD" }).format(1234.5);
const d = new Intl.DateTimeFormat("en-US", { dateStyle: "short", timeZone: "UTC" }).format(new Date(1736957375000));
console.log(c + "|" + n + "|" + d);
"#;
    let ibc = compile_source(src, &CompileOptions::default()).unwrap();
    let ibc_path = dir.write("intl.ibc", &ibc);
    let out = Command::new(env!("CARGO_BIN_EXE_ibex3"))
        .arg(&ibc_path)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "ibex3 --features intl failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8(out.stdout).unwrap().trim(),
        "en-US,de-DE|$1,234.50|1/15/25"
    );
}
