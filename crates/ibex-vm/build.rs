use std::env;
use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=src/dispatch.c");
    println!("cargo:rerun-if-changed=src/dispatch_abi.h");
    println!("cargo:rerun-if-env-changed=IBEX_PGO_GEN");
    println!("cargo:rerun-if-env-changed=IBEX_PGO_USE");

    let mut build = cc::Build::new();
    build.file("src/dispatch.c");
    build.flag_if_supported("-O3");
    build.flag_if_supported("-ffp-contract=off");
    build.flag_if_supported("-Wall");
    build.flag_if_supported("-Wextra");
    build.flag_if_supported("-Wno-unused-parameter");
    build.flag_if_supported("-Wno-initializer-overrides");
    build.flag_if_supported("-fomit-frame-pointer");

    // Prefer clang so we get `[[clang::musttail]]` guaranteed tail-call threaded dispatch!
    // @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — Clang musttail dispatch with portable switch fallback
    let target_arch = env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default();
    let target_triple = env::var("TARGET").unwrap_or_default();
    let target_cc_var = format!("CC_{}", target_triple.replace('-', "_"));
    let explicit_cc = env::var(&target_cc_var).or_else(|_| env::var("CC")).ok();
    let has_clang = explicit_cc
        .as_deref()
        .map(|c| c.contains("clang"))
        .unwrap_or_else(|| {
            Command::new("clang")
                .arg("--version")
                .output()
                .map(|o| o.status.success())
                .unwrap_or(false)
        });

    if has_clang && explicit_cc.is_none() {
        build.compiler("clang");
    }
    if target_arch == "x86_64" || target_arch == "aarch64" {
        // Computed goto keeps vm/ip/regs/cage/ics/budget in registers with ZERO per-op prologue/epilogue!
        build.define("IBEX_USE_CGOTO", "1");
    }

    // Optional Clang frontend PGO for dispatch.c (kept separate from Rust's LLVM PGO so
    // mismatched system Clang vs rustc-bundled LLVM versions never collide).
    let pgo_gen = env::var("IBEX_PGO_GEN").ok().filter(|s| !s.is_empty());
    let pgo_use = env::var("IBEX_PGO_USE").ok().filter(|s| !s.is_empty());

    if pgo_gen.is_some() && pgo_use.is_some() {
        panic!("IBEX_PGO_GEN and IBEX_PGO_USE cannot both be set");
    }
    if let Some(gen_path) = pgo_gen {
        if gen_path.ends_with(".profraw") {
            build.flag(format!("-fprofile-instr-generate={gen_path}"));
        } else {
            build.flag(format!("-fprofile-instr-generate={gen_path}/c-%p-%m.profraw"));
        }
    } else if let Some(use_path) = pgo_use {
        println!("cargo:rerun-if-changed={use_path}");
        build.flag(format!("-fprofile-instr-use={use_path}"));
        build.flag_if_supported("-Wno-profile-instr-unprofiled");
        build.flag_if_supported("-Wno-profile-instr-out-of-date");
    }

    build.compile("ibex_dispatch");
}
