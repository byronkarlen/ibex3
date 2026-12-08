#[allow(dead_code, unused_imports, clippy::all)]
mod kernel_ffi {
    include!(concat!(env!("OUT_DIR"), "/kernel_ffi.rs"));
}

use ibex_seam::serde_bridge::{from_js, to_js};
use ibex_value::Value;
use ibex_vm::abi::{IBEX_AOT_ABI_VERSION, IbexAotFn};
use ibex_vm::{Vm, VmConfig};
use serde::Serialize;
use std::fs::File;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::time::Instant;

unsafe extern "C" {
    static app_aot_fns: Option<IbexAotFn>;
    static app_aot_num_fns: usize;
    static app_aot_ibc_hash: u64;
}

const APP_IBC: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/app.ibc"));

#[derive(Serialize)]
struct RankInput {
    paths: Vec<String>,
    tf_flat: Vec<i32>,
    num_terms: i32,
}

fn init_vm(use_aot: bool, fuel: u64) -> Vm {
    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 128 * 1024 * 1024,
        fuel_budget: fuel,
        ..VmConfig::default()
    })
    .expect("create vm");
    vm.load_module(APP_IBC.to_vec()).expect("load app.ibc");
    if use_aot {
        unsafe {
            let slice = core::slice::from_raw_parts(
                core::ptr::addr_of!(app_aot_fns),
                app_aot_num_fns,
            );
            vm.register_aot_functions(app_aot_ibc_hash, IBEX_AOT_ABI_VERSION, slice)
                .expect("register AOT functions");
        }
    }
    vm.run_loaded_module_stepped().expect("init app module");
    vm
}

#[inline]
fn has_allowed_ext(name: &str) -> bool {
    name.ends_with(".ts")
        || name.ends_with(".rs")
        || name.ends_with(".go")
        || name.ends_with(".md")
}

fn collect_files(
    dir: &Path,
    rel_prefix: &str,
    out: &mut Vec<(String, PathBuf)>,
) -> std::io::Result<()> {
    for entry in std::fs::read_dir(dir)? {
        let entry = entry?;
        let ft = entry.file_type()?;
        let name_os = entry.file_name();
        let Some(name) = name_os.to_str() else {
            continue;
        };
        let rel = if rel_prefix.is_empty() {
            name.to_owned()
        } else {
            format!("{rel_prefix}/{name}")
        };
        let path = entry.path();
        if ft.is_dir() {
            collect_files(&path, &rel, out)?;
        } else if ft.is_file() && has_allowed_ext(name) {
            out.push((rel, path));
        }
    }
    Ok(())
}

fn parse_args() -> Result<(bool, PathBuf, String), String> {
    let mut use_aot = true;
    let mut positional: Vec<String> = Vec::new();
    let mut args = std::env::args().skip(1);

    while let Some(arg) = args.next() {
        if arg == "--mode" {
            let mode = args
                .next()
                .ok_or_else(|| "missing value for --mode".to_owned())?;
            use_aot = match mode.as_str() {
                "aot" => true,
                "interp" => false,
                other => return Err(format!("invalid --mode: {other}")),
            };
        } else if let Some(mode) = arg.strip_prefix("--mode=") {
            use_aot = match mode {
                "aot" => true,
                "interp" => false,
                other => return Err(format!("invalid --mode: {other}")),
            };
        } else {
            positional.push(arg);
        }
    }

    if positional.len() != 2 {
        return Err(
            "Usage: a4-fastindex-hybrid [--mode interp|aot] <corpus-dir> <term1,term2,...>"
                .to_owned(),
        );
    }

    Ok((
        use_aot,
        PathBuf::from(&positional[0]),
        positional[1].clone(),
    ))
}

fn main() {
    let (use_aot, corpus_dir, query_str) = match parse_args() {
        Ok(v) => v,
        Err(msg) => {
            eprintln!("{msg}");
            std::process::exit(2);
        }
    };

    let t0 = Instant::now();

    // 1. Initialize VM (interp or AOT) and parse query terms via app.ts
    let mut vm = init_vm(use_aot, 200_000_000);
    let parse_fn = vm.get_global("parseQuery");
    let js_query = to_js(&mut vm, &query_str).expect("to_js query");
    let js_hashes = vm
        .call_value(parse_fn, Value::UNDEFINED, &[js_query])
        .expect("call parseQuery");
    let query_hashes_f64: Vec<f64> = from_js(&vm, js_hashes).expect("from_js query hashes");
    let query_hashes: Vec<u32> = query_hashes_f64.into_iter().map(|v| v as u32).collect();
    let num_terms = query_hashes.len();

    // 2. Recursively walk corpus-dir and sort lexicographically by relative POSIX path
    let mut files: Vec<(String, PathBuf)> = Vec::new();
    collect_files(&corpus_dir, "", &mut files).expect("walk corpus directory");
    files.sort_by(|a, b| a.0.cmp(&b.0));
    let files_indexed = files.len();

    // 3. Index each file zero-copy via certified kernel_ffi
    let mut set_keys: Vec<u32> = vec![0u32; 65536];
    let mut stats: [i32; 3] = [0, 0, 0]; // [docTokens, uniqueCount, hasZero]
    let mut doc_tf: Vec<i32> = vec![0i32; num_terms];
    let mut file_buf: Vec<u8> = Vec::with_capacity(64 * 1024);

    let mut matched_paths: Vec<String> = Vec::new();
    let mut matched_tf_flat: Vec<i32> = Vec::new();
    let mut total_tokens: u64 = 0;

    for (rel_path, full_path) in files {
        file_buf.clear();
        File::open(&full_path)
            .and_then(|mut f| f.read_to_end(&mut file_buf))
            .expect("read file");

        let len = i32::try_from(file_buf.len()).expect("file exceeds 2GB");
        stats[0] = 0;
        doc_tf.fill(0);

        let mut pos: i32 = 0;
        loop {
            let next_pos = kernel_ffi::index_file_chunk(
                &file_buf,
                pos,
                &query_hashes,
                &mut doc_tf,
                &mut set_keys,
                &mut stats,
            )
            .expect("kernel index_file_chunk trap");

            if next_pos >= len {
                break;
            }

            let new_cap = set_keys.len() * 2;
            let mut new_keys = vec![0u32; new_cap];
            kernel_ffi::rehash_u32_set(&set_keys, &mut new_keys)
                .expect("kernel rehash_u32_set trap");
            set_keys = new_keys;
            pos = next_pos;
        }

        total_tokens += stats[0] as u64;
        if doc_tf.iter().any(|&c| c > 0) {
            matched_paths.push(rel_path);
            matched_tf_flat.extend_from_slice(&doc_tf);
        }
    }

    let unique_hashes = stats[1] as u32;

    // 4. Score, rank, and compute topHash via app.ts
    vm.set_fuel_budget(200_000_000);
    let rank_fn = vm.get_global("rankDocuments");
    let rank_input = RankInput {
        paths: matched_paths,
        tf_flat: matched_tf_flat,
        num_terms: num_terms as i32,
    };
    let js_input = to_js(&mut vm, &rank_input).expect("to_js rank input");
    let js_top_hash = vm
        .call_value(rank_fn, Value::UNDEFINED, &[js_input])
        .expect("call rankDocuments");
    let top_hash_hex8: String = from_js(&vm, js_top_hash).expect("from_js topHashHex8");

    let exec_ms = t0.elapsed().as_secs_f64() * 1000.0;
    println!(
        "OK {} {} {} {} {:.2}",
        files_indexed, total_tokens, unique_hashes, top_hash_hex8, exec_ms
    );
}
