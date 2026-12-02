//! `ibex3` — minimal, high-speed AOT bytecode runtime binary (zero parser/compiler linked).
//!
//! @ref LLP 0001#3-core-vm-architecture — minimal runtime binary
//! @ref LLP 0003#5-relocatable-offset32-snapshots-cratesibex-vmsrcsnapshotrs — CLI snapshot save/restore

use ibex_vm::{Vm, VmConfig, restore_snapshot, save_snapshot};
use std::env;
use std::fs;
use std::process;
use std::time::Instant;

fn usage() -> &'static str {
    "Usage: ibex3 [--print-result] [--print-boot-ms] [--print-fuel] [--stats] [--no-lockdown] [--allow-eval] [--fuel <n>] [--load-snapshot <file.ibs>] [--save-snapshot <file.ibs>] [--call <globalFn>] [<file.ibc>]"
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let mut path: Option<String> = None;
    let mut load_snap: Option<String> = None;
    let mut save_snap: Option<String> = None;
    let mut call_entry: Option<String> = None;
    let mut print_result = false;
    let mut print_boot_ms = false;
    let mut print_fuel = false;
    let mut fuel_budget: Option<u64> = None;
    let mut no_lockdown = false;
    let mut allow_eval = false;
    let mut print_stats = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--print-result" => print_result = true,
            "--print-boot-ms" => print_boot_ms = true,
            "--print-fuel" => print_fuel = true,
            "--no-lockdown" => no_lockdown = true,
            "--allow-eval" => allow_eval = true,
            "--stats" => print_stats = true,
            "--fuel" if i + 1 < args.len() => {
                i += 1;
                fuel_budget = args[i].parse::<u64>().ok();
            }
            "--load-snapshot" | "--snapshot" if i + 1 < args.len() => {
                i += 1;
                load_snap = Some(args[i].clone());
            }
            "--save-snapshot" if i + 1 < args.len() => {
                i += 1;
                save_snap = Some(args[i].clone());
            }
            "--call" if i + 1 < args.len() => {
                i += 1;
                call_entry = Some(args[i].clone());
            }
            "-h" | "--help" => {
                eprintln!("{}", usage());
                process::exit(0);
            }
            other => {
                if path.is_none() {
                    path = Some(other.to_string());
                }
            }
        }
        i += 1;
    }

    if path.is_none() && load_snap.is_none() {
        eprintln!("{}", usage());
        process::exit(2);
    }

    let mut cfg = VmConfig::default();
    if no_lockdown {
        cfg.lockdown = false;
    }
    if allow_eval {
        cfg.allow_eval = true;
    }
    if let Some(f) = fuel_budget {
        cfg.fuel_budget = f;
    }

    let boot_t0 = Instant::now();
    let mut vm = if let Some(ref snap_path) = load_snap {
        let snap_bytes = match fs::read(snap_path) {
            Ok(b) => b,
            Err(e) => {
                eprintln!("ibex3: failed to read snapshot {snap_path}: {e}");
                process::exit(1);
            }
        };
        let restored = if !no_lockdown && !allow_eval && fuel_budget.is_none() {
            Vm::from_snapshot(&snap_bytes, cfg.max_heap_bytes)
        } else {
            restore_snapshot(&snap_bytes, cfg)
        };
        match restored {
            Ok(v) => v,
            Err(e) => {
                eprintln!("ibex3: failed to restore snapshot: {e}");
                process::exit(1);
            }
        }
    } else {
        match Vm::new(cfg) {
            Ok(v) => v,
            Err(e) => {
                eprintln!("ibex3: failed to initialize VM: {e}");
                process::exit(1);
            }
        }
    };
    #[cfg(feature = "eval")]
    {
        vm.eval_compiler = Some(Box::new(|vm, src| {
            let ibc = ibex_compile::compile_source(src, &ibex_compile::CompileOptions::default())
                .map_err(|e| vm.make_syntax_error(&e.to_string()))?;
            vm.run_module(ibc)
                .map_err(|e| vm.make_type_error(&e.to_string()))
        }));
    }

    let mut last_val = ibex_value::Value::UNDEFINED;
    if let Some(ref file_path) = path {
        let bytes = match fs::read(file_path) {
            Ok(b) => b,
            Err(e) => {
                eprintln!("ibex3: failed to read {file_path}: {e}");
                process::exit(1);
            }
        };
        match vm.run_module(bytes) {
            Ok(v) => last_val = v,
            Err(e) => {
                eprintln!("ibex3: {e}");
                process::exit(1);
            }
        }
    }
    let boot_ms = boot_t0.elapsed().as_secs_f64() * 1000.0;

    if let Some(ref fn_name) = call_entry {
        match vm.call_global(fn_name, &[]) {
            Ok(v) => last_val = v,
            Err(e) => {
                eprintln!("ibex3: {e}");
                process::exit(1);
            }
        }
    }

    if print_result {
        println!("{}", vm.format_value(last_val));
    }
    if print_boot_ms {
        eprintln!("boot_ms={boot_ms:.3}");
    }
    if print_fuel {
        eprintln!("fuel_spent={}", vm.fuel_spent());
    }
    if let Some(ref out_snap) = save_snap {
        match save_snapshot(&mut vm).and_then(|b| {
            fs::write(out_snap, b).map_err(|e| ibex_vm::VmError::Internal(e.to_string()))
        }) {
            Ok(()) => {}
            Err(e) => {
                eprintln!("ibex3: failed to save snapshot {out_snap}: {e}");
                process::exit(1);
            }
        }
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
