use ibex_aot::{EmitOptions, emit_c_module_with_options};
use ibex_compile::{CompileOptions, compile_source};
use std::path::PathBuf;

fn compile_ts_aot(name: &str, ts_file: &str, prefix: &str, out_dir: &PathBuf) {
    println!("cargo:rerun-if-changed={ts_file}");
    let src = std::fs::read_to_string(ts_file).unwrap();
    let ibc = compile_source(
        &src,
        &CompileOptions {
            is_typescript: true,
            is_script: true,
            ..CompileOptions::default()
        },
    )
    .unwrap_or_else(|e| panic!("failed to compile {ts_file}: {e:?}"));
    let c_src = emit_c_module_with_options(
        &ibc,
        &EmitOptions {
            emit_main: false,
            embed_abi_header: true,
            symbol_prefix: prefix.to_owned(),
            compile_mask: None,
        },
    )
    .unwrap_or_else(|e| panic!("failed to emit AOT C for {ts_file}: {e}"));
    let c_path = out_dir.join(format!("{name}.c"));
    std::fs::write(&c_path, &c_src).unwrap();
    std::fs::write(out_dir.join(format!("{name}.ibc")), &ibc).unwrap();
    cc::Build::new()
        .file(&c_path)
        .opt_level(3)
        .flag("-std=gnu11")
        .flag("-ffp-contract=off")
        .flag("-fno-math-errno")
        .flag("-w")
        .compile(name);
}

fn main() {
    let out_dir = PathBuf::from(std::env::var("OUT_DIR").unwrap());
    compile_ts_aot("w1_proxy_aot", "src/w1_proxy.ts", "w1_proxy_aot", &out_dir);
    compile_ts_aot("w2_game_aot", "src/w2_game.ts", "w2_game_aot", &out_dir);
    compile_ts_aot("w3_etl_aot", "src/w3_etl.ts", "w3_etl_aot", &out_dir);
    compile_ts_aot("w4_async_aot", "src/w4_async.ts", "w4_async_aot", &out_dir);
    compile_ts_aot("w5_web_json_aot", "src/w5_web_json.ts", "w5_web_json_aot", &out_dir);
}
