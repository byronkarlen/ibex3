//! Build-time AOT `.ibc` compilation for `ibex-web-core` WebIDL JS tiers (`LLP 0010`).
//!
//! Compiles only the tiers enabled by Cargo features into `OUT_DIR` at `cargo build` time so
//! runtime binaries link zero Oxc / `ibex-compile` code and pay 0 bytes for disabled tiers.

use ibex_compile::{CompileOptions, compile_source};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};

fn compile_tier(out_dir: &Path, src_rel: &str, out_name: &str) {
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

    compile_tier(&out_dir, "js/web_core_classes.js", "web_core_classes.ibc");

    if env::var_os("CARGO_FEATURE_WEB_FETCH").is_some() {
        compile_tier(&out_dir, "js/web_fetch_data.js", "web_fetch_data.ibc");
        compile_tier(&out_dir, "js/web_streams.js", "web_streams.ibc");
        compile_tier(&out_dir, "js/web_fetch_http.js", "web_fetch_http.ibc");
    }

    if env::var_os("CARGO_FEATURE_WEBSOCKET").is_some() {
        compile_tier(&out_dir, "js/websocket.js", "websocket.ibc");
    }

    if env::var_os("CARGO_FEATURE_COMPRESSION").is_some() {
        compile_tier(&out_dir, "js/web_compression.js", "web_compression.ibc");
    }

    if env::var_os("CARGO_FEATURE_SUBTLE_CRYPTO").is_some() {
        compile_tier(&out_dir, "js/web_crypto.js", "web_crypto.ibc");
    }
}
