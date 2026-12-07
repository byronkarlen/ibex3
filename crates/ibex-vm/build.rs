use ibex_bc::spec::OPCODE_SPECS;
use std::env;
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn generate_isa_header() -> String {
    let mut out = String::with_capacity(16 * 1024);
    let _ = writeln!(
        out,
        "/* @generated from ibex_bc::spec::OPCODE_SPECS by crates/ibex-vm/build.rs. Do not edit. */"
    );
    let _ = writeln!(out, "#ifndef IBEX_ISA_GEN_H");
    let _ = writeln!(out, "#define IBEX_ISA_GEN_H\n");
    let _ = writeln!(out, "#include <stdint.h>\n");

    let mut lengths = [0u8; 256];
    for spec in OPCODE_SPECS {
        lengths[spec.byte as usize] = spec.byte_len;
        let _ = writeln!(out, "#define OP_{} 0x{:02X}u", spec.c_const, spec.byte);
        let _ = writeln!(out, "#define OP_LEN_{} {}u", spec.c_const, spec.byte_len);
        for opnd in spec.operands {
            let field = opnd.name.to_ascii_uppercase();
            let _ = writeln!(
                out,
                "#define OP_OFF_{}_{} {}u",
                spec.c_const, field, opnd.byte_offset
            );
        }
    }

    let _ = writeln!(out, "\n#if defined(__clang__) || defined(__GNUC__)");
    let _ = writeln!(out, "#  define IBEX_ISA_UNUSED __attribute__((unused))");
    let _ = writeln!(out, "#else");
    let _ = writeln!(out, "#  define IBEX_ISA_UNUSED");
    let _ = writeln!(out, "#endif\n");

    let _ = writeln!(out, "static const uint8_t OP_LENGTHS[256] IBEX_ISA_UNUSED = {{");
    for row in 0..16 {
        let _ = write!(out, "   ");
        for col in 0..16 {
            let len = lengths[row * 16 + col];
            let _ = write!(out, " {len},");
        }
        let _ = writeln!(out);
    }
    let _ = writeln!(out, "}};\n");

    let _ = writeln!(out, "#define IBEX_DISPATCH_TABLE_INIT {{ \\");
    let _ = writeln!(out, "    [0 ... 255] = &&L_bad, \\");
    for spec in OPCODE_SPECS {
        let _ = writeln!(out, "    [OP_{}] = &&{}, \\", spec.c_const, spec.c_label);
    }
    let _ = writeln!(out, "}}\n");
    let _ = writeln!(out, "#endif /* IBEX_ISA_GEN_H */");
    out
}

fn main() {
    println!("cargo:rerun-if-changed=src/dispatch.c");
    println!("cargo:rerun-if-changed=src/dispatch_native.c");
    println!("cargo:rerun-if-changed=src/dispatch_coll.c");
    println!("cargo:rerun-if-changed=src/dispatch_fast_extra.c");
    println!("cargo:rerun-if-changed=src/dispatch_fast_w16.c");
    println!("cargo:rerun-if-changed=src/dispatch_fast_w18.c");
    println!("cargo:rerun-if-changed=src/dispatch_fast_w21.c");
    println!("cargo:rerun-if-changed=src/dispatch_arith.inc.c");
    println!("cargo:rerun-if-changed=src/dispatch_obj.inc.c");
    println!("cargo:rerun-if-changed=src/dispatch_call.inc.c");
    println!("cargo:rerun-if-changed=src/dispatch_shared.inc.c");
    println!("cargo:rerun-if-changed=src/dispatch_abi.h");
    println!("cargo:rerun-if-changed=src/dispatch_fast_inline.h");
    println!("cargo:rerun-if-changed=src/dispatch_shared_mem.h");
    println!("cargo:rerun-if-changed=../ibex-bc/src/spec.rs");
    println!("cargo:rerun-if-changed=../ibex-bc/src/opcode.rs");
    println!("cargo:rerun-if-env-changed=IBEX_PGO_GEN");
    println!("cargo:rerun-if-env-changed=IBEX_PGO_USE");

    // @ref LLP 0005.002#step-2--build-time-c-header-generation-cratesibex-vmbuildrs---out_diribex_isa_genh — OUT_DIR ISA header
    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR must be set by Cargo"));
    let gen_header_path = out_dir.join("ibex_isa_gen.h");
    let gen_header = generate_isa_header();
    let needs_write = fs::read_to_string(&gen_header_path)
        .map(|existing| existing != gen_header)
        .unwrap_or(true);
    if needs_write {
        fs::write(&gen_header_path, gen_header).expect("write OUT_DIR/ibex_isa_gen.h");
    }

    let opt_level = env::var("OPT_LEVEL").unwrap_or_default();
    let is_size_profile = matches!(opt_level.as_str(), "s" | "z");

    // Prefer clang so we get fast computed-goto register allocation on dispatch.c.
    // @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — single C dispatch kernel with portable switch fallback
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

    let pgo_gen = env::var("IBEX_PGO_GEN").ok().filter(|s| !s.is_empty());
    let pgo_use = env::var("IBEX_PGO_USE").ok().filter(|s| !s.is_empty());

    if pgo_gen.is_some() && pgo_use.is_some() {
        panic!("IBEX_PGO_GEN and IBEX_PGO_USE cannot both be set");
    }
    if let Some(ref use_path) = pgo_use {
        println!("cargo:rerun-if-changed={use_path}");
    }

    let configure_common = |build: &mut cc::Build, opt_flag: &str| {
        build.include(&out_dir);
        build.flag_if_supported(opt_flag);
        build.flag_if_supported("-ffp-contract=off");
        build.flag_if_supported("-fno-unwind-tables");
        build.flag_if_supported("-fno-asynchronous-unwind-tables");
        build.flag_if_supported("-ffunction-sections");
        build.flag_if_supported("-fdata-sections");
        build.flag_if_supported("-Wall");
        build.flag_if_supported("-Wextra");
        build.flag_if_supported("-Wno-unused-parameter");
        build.flag_if_supported("-Wno-initializer-overrides");
        build.flag_if_supported("-fomit-frame-pointer");
        if has_clang && explicit_cc.is_none() {
            build.compiler("clang");
        }
        if target_arch == "x86_64" || target_arch == "aarch64" {
            build.define("IBEX_USE_CGOTO", "1");
        }
        if env::var_os("CARGO_FEATURE_SHARED_MEMORY").is_some() {
            // @ref LLP 0012#42-untyped-raw-sharedbacking--audited-isa-level-primitive-layer — opt-in SAB C fast path
            build.define("IBEX_SHARED_MEMORY", "1");
        }
        if let Some(ref gen_path) = pgo_gen {
            if gen_path.ends_with(".profraw") {
                build.flag(format!("-fprofile-instr-generate={gen_path}"));
            } else {
                build.flag(format!("-fprofile-instr-generate={gen_path}/c-%p-%m.profraw"));
            }
        } else if let Some(ref use_path) = pgo_use {
            build.flag(format!("-fprofile-instr-use={use_path}"));
            build.flag_if_supported("-Wno-profile-instr-unprofiled");
            build.flag_if_supported("-Wno-profile-instr-out-of-date");
        }
    };

    if is_size_profile {
        let mut core_build = cc::Build::new();
        core_build.file("src/dispatch.c");
        configure_common(&mut core_build, "-O3");
        core_build.compile("ibex_dispatch");

        let mut helpers_build = cc::Build::new();
        helpers_build.file("src/dispatch_native.c");
        helpers_build.file("src/dispatch_coll.c");
        helpers_build.file("src/dispatch_fast_extra.c");
        helpers_build.file("src/dispatch_fast_w16.c");
        helpers_build.file("src/dispatch_fast_w18.c");
        helpers_build.file("src/dispatch_fast_w21.c");
        configure_common(&mut helpers_build, "-Os");
        helpers_build.compile("ibex_dispatch_helpers");
    } else {
        let mut build = cc::Build::new();
        build.file("src/dispatch.c");
        build.file("src/dispatch_native.c");
        build.file("src/dispatch_coll.c");
        build.file("src/dispatch_fast_extra.c");
        build.file("src/dispatch_fast_w16.c");
        build.file("src/dispatch_fast_w18.c");
        build.file("src/dispatch_fast_w21.c");
        configure_common(&mut build, "-O3");
        build.compile("ibex_dispatch");
    }
}
