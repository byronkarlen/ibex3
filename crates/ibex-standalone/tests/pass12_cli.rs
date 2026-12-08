#![cfg(feature = "builder")]
//! Pass 12 `ibex` CLI & AOT linker regression tests (Bugs C8, C10, C12, C13, C14).

use std::path::PathBuf;
use std::process::Command;

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let p = std::env::temp_dir().join(format!(
            "ibex_p12_cli_{tag}_{}_{}",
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

fn ibex_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_ibex"))
}

#[test]
fn c8_c12_c13_c14_cli_error_codes_and_guards() {
    let td = TempDir::new("guards");

    // C8: `ibex -p` under IBEX_GC_STRESS=1 roots result across __ibex_print_result lookup.
    let out = Command::new(ibex_bin())
        .args(["-p", "({ a: [1, 2, 3].map(x => x * 2) }).a.join(',')"])
        .env("IBEX_GC_STRESS", "1")
        .output()
        .expect("run ibex -p");
    assert!(
        out.status.success(),
        "ibex -p failed under GC stress: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        String::from_utf8_lossy(&out.stdout).contains("2,4,6"),
        "unexpected stdout: {}",
        String::from_utf8_lossy(&out.stdout)
    );

    // C14: missing file exits with code 2 (EXIT_USAGE_OR_IO), not compile error 7.
    let missing = td.path().join("does_not_exist.ts");
    let out_missing = Command::new(ibex_bin())
        .arg(&missing)
        .output()
        .expect("run missing");
    assert_eq!(out_missing.status.code(), Some(2));

    // C14: corrupt IBC file exits with code 2 (EXIT_USAGE_OR_IO).
    let bad_ibc = td.path().join("corrupt.ibc");
    let mut bad_bytes = ibex_bc::format::IBC_MAGIC.to_vec();
    bad_bytes.extend_from_slice(b"\x02\x00\x00\x00truncated");
    std::fs::write(&bad_ibc, &bad_bytes).unwrap();
    let out_bad_ibc = Command::new(ibex_bin())
        .arg(&bad_ibc)
        .output()
        .expect("run corrupt ibc");
    assert_eq!(out_bad_ibc.status.code(), Some(2));

    // C12: `ibex build` rejects default output colliding with an existing directory.
    let sub = td.path().join("app");
    std::fs::create_dir_all(&sub).unwrap();
    let entry = td.path().join("app.ts");
    std::fs::write(&entry, "console.log('hi');\n").unwrap();
    let out_dir = Command::new(ibex_bin())
        .args(["build", "app.ts"])
        .current_dir(td.path())
        .output()
        .expect("run ibex build dir collision");
    assert_eq!(out_dir.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&out_dir.stderr).contains("existing directory"),
        "stderr: {}",
        String::from_utf8_lossy(&out_dir.stderr)
    );

    // C13: `ibex build --aot --target <other>` fails fast with exit code 2.
    let foreign_target = if cfg!(target_os = "macos") {
        "linux-x64"
    } else {
        "macos-arm64"
    };
    let out_cross = Command::new(ibex_bin())
        .args([
            "build",
            "--aot",
            "--target",
            foreign_target,
            "-o",
            "outbin",
            "app.ts",
        ])
        .current_dir(td.path())
        .output()
        .expect("run ibex build --aot --target");
    assert_eq!(out_cross.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&out_cross.stderr).contains("does not support cross-target"),
        "stderr: {}",
        String::from_utf8_lossy(&out_cross.stderr)
    );

    // C10: link_c_with_runtime rejects directory output path cleanly.
    let err = ibex_aot::link_c_with_runtime(
        "int main(void){return 0;}\n",
        1234,
        &sub,
        &entry,
        &ibex_aot::CompileAotOptions::default(),
    )
    .expect_err("directory output path must fail");
    assert!(err.contains("directory"), "unexpected err: {err}");
}
