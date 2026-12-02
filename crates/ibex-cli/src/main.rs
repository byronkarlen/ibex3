//! `ibex3` — minimal, high-speed AOT bytecode runtime binary (zero parser/compiler linked).
//!
//! @ref LLP 0001#3-core-vm-architecture — minimal runtime binary

use ibex_vm::{Vm, VmConfig};
use std::env;
use std::fs;
use std::process;

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let mut path: Option<String> = None;
    let mut print_result = false;
    let mut no_lockdown = false;
    let mut print_stats = false;

    for a in &args {
        match a.as_str() {
            "--print-result" => print_result = true,
            "--no-lockdown" => no_lockdown = true,
            "--stats" => print_stats = true,
            "-h" | "--help" => {
                eprintln!("Usage: ibex3 [--print-result] [--no-lockdown] <file.ibc>");
                process::exit(0);
            }
            _ => {
                if path.is_none() {
                    path = Some(a.clone());
                }
            }
        }
    }

    let Some(file_path) = path else {
        eprintln!("Usage: ibex3 <file.ibc>");
        process::exit(2);
    };

    let bytes = match fs::read(&file_path) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("ibex3: failed to read {file_path}: {e}");
            process::exit(1);
        }
    };

    let mut cfg = VmConfig::default();
    if no_lockdown {
        cfg.lockdown = false;
    }

    let mut vm = match Vm::new(cfg) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("ibex3: failed to initialize VM: {e}");
            process::exit(1);
        }
    };

    match vm.run_module(bytes) {
        Ok(val) => {
            if print_result {
                println!("{}", vm.format_value(val));
            }
            if print_stats {
                eprintln!(
                    "stats: minor_gcs={} major_gcs={} slow_get={} slow_put={} slow_new_obj={} slow_call={} slow_budget={}",
                    vm.heap.minor_gcs,
                    vm.heap.major_gcs,
                    vm.slow_get_by_id_cnt,
                    vm.slow_put_by_id_cnt,
                    vm.slow_new_obj_cnt,
                    vm.slow_call_cnt,
                    vm.slow_budget_cnt
                );
            }
        }
        Err(e) => {
            eprintln!("ibex3: {e}");
            process::exit(1);
        }
    }
}
