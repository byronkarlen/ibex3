#[allow(dead_code, unused_imports, clippy::all)]
mod kernel_ffi {
    include!(concat!(env!("OUT_DIR"), "/kernel_ffi.rs"));
}

use ibex_seam::serde_bridge::{from_js, to_js};
use ibex_value::Value;
use ibex_vm::abi::{IBEX_AOT_ABI_VERSION, IbexAotFn};
use ibex_vm::{Vm, VmConfig};
use serde::{Deserialize, Serialize};
use std::time::Instant;

unsafe extern "C" {
    static app_aot_fns: Option<IbexAotFn>;
    static app_aot_num_fns: usize;
    static app_aot_ibc_hash: u64;
}

const APP_IBC: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/app.ibc"));

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct AggStats {
    total_lines: i32,
    err_lines: i32,
    buckets: [i32; 4],
    counts: [i32; 9],
    err_counts: [i32; 9],
    slow_counts: [i32; 9],
    total_ms: [f64; 9],
    max_ms: [i32; 9],
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct ReportOutput {
    alert_score_sum: i64,
    json: String,
}

fn init_vm(use_aot: bool, fuel: u64) -> Vm {
    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 32 * 1024 * 1024,
        fuel_budget: fuel,
        ..VmConfig::default()
    })
    .expect("create vm");
    vm.load_module(APP_IBC.to_vec()).expect("load app.ibc");
    if use_aot {
        unsafe {
            let slice =
                core::slice::from_raw_parts(core::ptr::addr_of!(app_aot_fns), app_aot_num_fns);
            vm.register_aot_functions(app_aot_ibc_hash, IBEX_AOT_ABI_VERSION, slice)
                .expect("register aot functions");
        }
    }
    vm.run_loaded_module_stepped().expect("init app module");
    vm
}

fn main() {
    let mut use_aot = true;
    let mut positional: Vec<String> = Vec::new();
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        if arg == "--mode" {
            let m = args.next().unwrap_or_else(|| {
                eprintln!("missing value for --mode");
                std::process::exit(2);
            });
            match m.as_str() {
                "interp" => use_aot = false,
                "aot" => use_aot = true,
                other => {
                    eprintln!("unknown --mode: {other} (expected interp or aot)");
                    std::process::exit(2);
                }
            }
        } else if let Some(m) = arg.strip_prefix("--mode=") {
            match m {
                "interp" => use_aot = false,
                "aot" => use_aot = true,
                other => {
                    eprintln!("unknown --mode: {other} (expected interp or aot)");
                    std::process::exit(2);
                }
            }
        } else {
            positional.push(arg);
        }
    }
    if positional.len() != 2 {
        eprintln!("usage: a1-logpipe-hybrid [--mode interp|aot] <input.ndjson> <out.json>");
        std::process::exit(2);
    }
    let input_path = &positional[0];
    let out_path = &positional[1];

    let mut vm = init_vm(use_aot, 10_000_000);
    let build_fn = vm.get_global("buildReport");

    let t0 = Instant::now();

    let input_bytes = std::fs::read(input_path).unwrap_or_else(|e| {
        eprintln!("failed to read {input_path}: {e}");
        std::process::exit(1);
    });

    let mut totals = [0i32; 2];
    let mut buckets = [0i32; 4];
    let mut counts = [0i32; 9];
    let mut err_counts = [0i32; 9];
    let mut slow_counts = [0i32; 9];
    let mut max_ms = [0i32; 9];
    let mut total_ms = [0.0f64; 9];

    kernel_ffi::ingest_logs(
        &input_bytes,
        &mut totals,
        &mut buckets,
        &mut counts,
        &mut err_counts,
        &mut slow_counts,
        &mut max_ms,
        &mut total_ms,
    )
    .expect("ingest_logs trapped");

    let stats = AggStats {
        total_lines: totals[0],
        err_lines: totals[1],
        buckets,
        counts,
        err_counts,
        slow_counts,
        total_ms,
        max_ms,
    };

    let js_stats = to_js(&mut vm, &stats).expect("to_js stats");
    vm.set_fuel_budget(10_000_000);
    let js_report = vm
        .call_value(build_fn, Value::UNDEFINED, &[js_stats])
        .expect("call buildReport");
    let report: ReportOutput = from_js(&vm, js_report).expect("from_js report");

    let out_bytes = report.json.as_bytes();
    std::fs::write(out_path, out_bytes).unwrap_or_else(|e| {
        eprintln!("failed to write {out_path}: {e}");
        std::process::exit(1);
    });
    let out_hash = kernel_ffi::hash_bytes(out_bytes).expect("hash_bytes trapped");

    let exec_ms = t0.elapsed().as_secs_f64() * 1000.0;
    println!(
        "OK {} {} {} {:08x} {:.2}",
        totals[0], totals[1], report.alert_score_sum, out_hash, exec_ms
    );
}
