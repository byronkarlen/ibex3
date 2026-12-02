use std::env;
use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=src/dispatch.c");
    println!("cargo:rerun-if-changed=src/dispatch_abi.h");

    let mut build = cc::Build::new();
    build.file("src/dispatch.c");
    build.flag_if_supported("-O3");
    build.flag_if_supported("-Wall");
    build.flag_if_supported("-Wextra");
    build.flag_if_supported("-Wno-unused-parameter");
    build.flag_if_supported("-Wno-initializer-overrides");
    build.flag_if_supported("-fomit-frame-pointer");

    // Prefer clang so we get `[[clang::musttail]]` guaranteed tail-call threaded dispatch!
    // @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — Clang musttail dispatch with portable switch fallback
    let target_arch = env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default();
    let has_clang = env::var("CC")
        .map(|c| c.contains("clang"))
        .unwrap_or_else(|_| {
            Command::new("clang")
                .arg("--version")
                .output()
                .map(|o| o.status.success())
                .unwrap_or(false)
        });

    if has_clang && env::var("CC").is_err() {
        build.compiler("clang");
    }
    if target_arch == "x86_64" || target_arch == "aarch64" {
        // Computed goto keeps vm/ip/regs/cage/ics/budget in registers with ZERO per-op prologue/epilogue!
        build.define("IBEX_USE_CGOTO", "1");
    }

    build.compile("ibex_dispatch");
}
