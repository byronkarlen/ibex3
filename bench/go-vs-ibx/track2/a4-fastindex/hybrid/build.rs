use ibex_aot::{EmitOptions, emit_c_module_with_options};
use ibex_compile::{CompileOptions, compile_source};
use std::path::PathBuf;
use std::process::Command;

fn main() {
    let out_dir = PathBuf::from(std::env::var("OUT_DIR").unwrap());
    let ibex3c = "/Users/ccheever/projects/ibex3/target/release/ibex3c";

    // 1. Compile certified `.ibx.ts` kernel -> C11 + safe Rust FFI bindings
    println!("cargo:rerun-if-changed=kernel.ibx.ts");
    let kc = out_dir.join("kernel.c");
    let krs = out_dir.join("kernel_ffi.rs");
    let st = Command::new(ibex3c)
        .args([
            "--ibx",
            "--no-main",
            "--verify",
            "--contracts=boundary",
            "--emit-c",
        ])
        .arg(&kc)
        .arg("--emit-rs")
        .arg(&krs)
        .arg("kernel.ibx.ts")
        .status()
        .expect("run ibex3c");
    assert!(st.success(), "ibex3c failed on kernel.ibx.ts");
    // Strip crate-level inner `#![allow(...)]` so `include!` works inside `mod kernel_ffi { ... }`.
    let krs_src = std::fs::read_to_string(&krs)
        .unwrap()
        .replace("#![allow(dead_code, clippy::all)]", "");
    std::fs::write(&krs, krs_src).unwrap();
    cc::Build::new()
        .file(&kc)
        .opt_level(3)
        .flag("-std=gnu11")
        .flag("-ffp-contract=off")
        .flag("-fno-math-errno")
        .flag("-w")
        .compile("ibx_kernel");

    // 2. Compile `.ts` app logic -> `.ibc` (interpreter) + `-O3` AOT C11
    println!("cargo:rerun-if-changed=app.ts");
    let ts_src = std::fs::read_to_string("app.ts").unwrap();
    let ibc = compile_source(
        &ts_src,
        &CompileOptions {
            is_typescript: true,
            is_script: true,
            ..CompileOptions::default()
        },
    )
    .expect("compile app.ts");
    std::fs::write(out_dir.join("app.ibc"), &ibc).unwrap();
    let aot_c = emit_c_module_with_options(
        &ibc,
        &EmitOptions {
            emit_main: false,
            embed_abi_header: true,
            symbol_prefix: "app_aot".to_owned(),
            compile_mask: None,
            ..EmitOptions::default()
        },
    )
    .expect("emit AOT C");
    let aot_c_path = out_dir.join("app_aot.c");
    std::fs::write(&aot_c_path, &aot_c).unwrap();
    cc::Build::new()
        .file(&aot_c_path)
        .opt_level(3)
        .flag("-std=gnu11")
        .flag("-ffp-contract=off")
        .flag("-fno-math-errno")
        .flag("-w")
        .compile("app_aot");
}
