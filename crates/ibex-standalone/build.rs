//! Build-time AOT `.ibc` compilation for `ibex-standalone`'s modular Tier 1 CLI shims (`LLP 0019`).
//!
//! Compiles modular JS shims into `$OUT_DIR/*.ibc` at `cargo build` time so `ibex-stub` links
//! zero Oxc / `ibex-compile` code and pays 0 bytes for disabled feature shims.

use ibex_compile::{CompileOptions, compile_source};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};

fn compile_shim(out_dir: &Path, src_rel: &str, out_name: &str) {
    println!("cargo:rerun-if-changed={src_rel}");
    let src = fs::read_to_string(src_rel)
        .unwrap_or_else(|e| panic!("failed to read {src_rel}: {e}"));
    let opts = CompileOptions {
        filename: src_rel.to_owned(),
        return_module_namespace: true,
        ..CompileOptions::default()
    };
    let ibc = compile_source(&src, &opts)
        .unwrap_or_else(|e| panic!("failed to AOT-compile {src_rel}: {e}"));
    fs::write(out_dir.join(out_name), ibc)
        .unwrap_or_else(|e| panic!("failed to write {out_name}: {e}"));
}

fn main() {
    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR not set"));
    println!("cargo:rerun-if-changed=build.rs");

    compile_shim(&out_dir, "js/cli_core.js", "cli_core.ibc");
    compile_shim(&out_dir, "js/cli_fs_path.js", "cli_fs_path.ibc");
    compile_shim(&out_dir, "js/cli_utils.js", "cli_utils.ibc");

    if env::var_os("CARGO_FEATURE_ZLIB").is_some() || env::var_os("CARGO_FEATURE_CRYPTO").is_some() {
        compile_shim(&out_dir, "js/cli_extras.js", "cli_extras.ibc");
    }
    if env::var_os("CARGO_FEATURE_SQLITE").is_some() {
        compile_shim(&out_dir, "js/cli_sqlite.js", "cli_sqlite.ibc");
    }
}
