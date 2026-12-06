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
    #[cfg(feature = "inspect")]
    {
        "Usage: ibex3 [--print-result] [--print-boot-ms] [--print-fuel] [--stats] [--no-lockdown] [--allow-eval] [--fuel <n>] [--load-snapshot <file.ibs>] [--save-snapshot <file.ibs>] [--call <globalFn>] [--cpu-profile <out.cpuprofile>] [--fuel-profile <out.folded>] [--heap-snapshot <out.heapsnapshot>] [<file.ibc>]"
    }
    #[cfg(not(feature = "inspect"))]
    {
        "Usage: ibex3 [--print-result] [--print-boot-ms] [--print-fuel] [--stats] [--no-lockdown] [--allow-eval] [--fuel <n>] [--load-snapshot <file.ibs>] [--save-snapshot <file.ibs>] [--call <globalFn>] [<file.ibc>]"
    }
}

#[derive(Debug, Default, PartialEq, Eq)]
struct CliOptions {
    path: Option<String>,
    load_snap: Option<String>,
    save_snap: Option<String>,
    call_entry: Option<String>,
    print_result: bool,
    print_boot_ms: bool,
    print_fuel: bool,
    fuel_budget: Option<u64>,
    max_heap_mb: Option<usize>,
    no_lockdown: bool,
    allow_eval: bool,
    print_stats: bool,
    stats_detail: bool,
    #[cfg(feature = "inspect")]
    cpu_profile: Option<String>,
    #[cfg(feature = "inspect")]
    fuel_profile: Option<String>,
    #[cfg(feature = "inspect")]
    heap_snapshot: Option<String>,
}

#[derive(Debug, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)]
enum CliAction {
    Help,
    Run(CliOptions),
}

fn parse_fuel_value(raw: &str) -> Result<u64, String> {
    raw.parse::<u64>()
        .map_err(|e| format!("invalid --fuel value {raw:?}: {e}"))
}

fn parse_max_heap_mb(raw: &str) -> Result<usize, String> {
    let mb = raw
        .parse::<usize>()
        .map_err(|e| format!("invalid --max-heap-mb value {raw:?}: {e}"))?;
    if !(1..=2047).contains(&mb) {
        return Err(format!(
            "invalid --max-heap-mb value {mb}: must be in 1..=2047 (32-bit cage limit)"
        ));
    }
    Ok(mb)
}

fn parse_cli_args(args: &[String]) -> Result<CliAction, String> {
    let mut opts = CliOptions::default();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--print-result" => opts.print_result = true,
            "--print-boot-ms" => opts.print_boot_ms = true,
            "--print-fuel" => opts.print_fuel = true,
            "--no-lockdown" => opts.no_lockdown = true,
            "--allow-eval" => opts.allow_eval = true,
            "--stats" => opts.print_stats = true,
            "--stats-detail" => {
                opts.print_stats = true;
                opts.stats_detail = true;
            }
            "--fuel" => {
                if i + 1 >= args.len() {
                    return Err("--fuel requires an unsigned integer value".to_string());
                }
                i += 1;
                opts.fuel_budget = Some(parse_fuel_value(&args[i])?);
            }
            arg if arg.starts_with("--fuel=") => {
                let raw = &arg["--fuel=".len()..];
                opts.fuel_budget = Some(parse_fuel_value(raw)?);
            }
            "--max-heap-mb" => {
                if i + 1 >= args.len() {
                    return Err("--max-heap-mb requires an integer in 1..=2047".to_string());
                }
                i += 1;
                opts.max_heap_mb = Some(parse_max_heap_mb(&args[i])?);
            }
            arg if arg.starts_with("--max-heap-mb=") => {
                let raw = &arg["--max-heap-mb=".len()..];
                opts.max_heap_mb = Some(parse_max_heap_mb(raw)?);
            }
            "--load-snapshot" | "--snapshot" => {
                if i + 1 >= args.len() {
                    return Err(format!("{} requires a snapshot file path", args[i]));
                }
                i += 1;
                opts.load_snap = Some(args[i].clone());
            }
            "--save-snapshot" => {
                if i + 1 >= args.len() {
                    return Err("--save-snapshot requires a snapshot file path".to_string());
                }
                i += 1;
                opts.save_snap = Some(args[i].clone());
            }
            "--call" => {
                if i + 1 >= args.len() {
                    return Err("--call requires a global function name".to_string());
                }
                i += 1;
                opts.call_entry = Some(args[i].clone());
            }
            #[cfg(feature = "inspect")]
            "--cpu-profile" => {
                if i + 1 >= args.len() {
                    return Err("--cpu-profile requires an output file path".to_string());
                }
                i += 1;
                opts.cpu_profile = Some(args[i].clone());
            }
            #[cfg(feature = "inspect")]
            arg if arg.starts_with("--cpu-profile=") => {
                let raw = &arg["--cpu-profile=".len()..];
                if raw.is_empty() {
                    return Err("--cpu-profile requires an output file path".to_string());
                }
                opts.cpu_profile = Some(raw.to_string());
            }
            #[cfg(feature = "inspect")]
            "--fuel-profile" => {
                if i + 1 >= args.len() {
                    return Err("--fuel-profile requires an output file path".to_string());
                }
                i += 1;
                opts.fuel_profile = Some(args[i].clone());
            }
            #[cfg(feature = "inspect")]
            arg if arg.starts_with("--fuel-profile=") => {
                let raw = &arg["--fuel-profile=".len()..];
                if raw.is_empty() {
                    return Err("--fuel-profile requires an output file path".to_string());
                }
                opts.fuel_profile = Some(raw.to_string());
            }
            #[cfg(feature = "inspect")]
            "--heap-snapshot" => {
                if i + 1 >= args.len() {
                    return Err("--heap-snapshot requires an output file path".to_string());
                }
                i += 1;
                opts.heap_snapshot = Some(args[i].clone());
            }
            #[cfg(feature = "inspect")]
            arg if arg.starts_with("--heap-snapshot=") => {
                let raw = &arg["--heap-snapshot=".len()..];
                if raw.is_empty() {
                    return Err("--heap-snapshot requires an output file path".to_string());
                }
                opts.heap_snapshot = Some(raw.to_string());
            }
            #[cfg(not(feature = "inspect"))]
            flag @ ("--cpu-profile" | "--fuel-profile" | "--heap-snapshot") => {
                return Err(format!("{flag} requires building ibex3 with `--features inspect`"));
            }
            #[cfg(not(feature = "inspect"))]
            arg if arg.starts_with("--cpu-profile=")
                || arg.starts_with("--fuel-profile=")
                || arg.starts_with("--heap-snapshot=") =>
            {
                let flag = arg.split('=').next().unwrap_or(arg);
                return Err(format!("{flag} requires building ibex3 with `--features inspect`"));
            }
            "-h" | "--help" => return Ok(CliAction::Help),
            other => {
                if opts.path.is_none() {
                    opts.path = Some(other.to_string());
                }
            }
        }
        i += 1;
    }

    if opts.path.is_none() && opts.load_snap.is_none() {
        return Err(usage().to_string());
    }
    Ok(CliAction::Run(opts))
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let opts = match parse_cli_args(&args) {
        Ok(CliAction::Help) => {
            eprintln!("{}", usage());
            process::exit(0);
        }
        Ok(CliAction::Run(opts)) => opts,
        Err(msg) => {
            if msg == usage() {
                eprintln!("{msg}");
            } else {
                eprintln!("ibex3: {msg}");
                eprintln!("{}", usage());
            }
            process::exit(2);
        }
    };

    let CliOptions {
        path,
        load_snap,
        save_snap,
        call_entry,
        print_result,
        print_boot_ms,
        print_fuel,
        fuel_budget,
        max_heap_mb,
        no_lockdown,
        allow_eval,
        print_stats,
        stats_detail,
        #[cfg(feature = "inspect")]
        cpu_profile,
        #[cfg(feature = "inspect")]
        fuel_profile,
        #[cfg(feature = "inspect")]
        heap_snapshot,
    } = opts;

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
    if let Some(mb) = max_heap_mb {
        cfg.max_heap_bytes = mb.saturating_mul(1024 * 1024);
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
    if stats_detail {
        vm.slow_stats.detail = true;
    }
    #[cfg(feature = "eval")]
    {
        vm.eval_compiler = Some(Box::new(|vm, src| {
            let ibc = ibex_compile::compile_source(src, &ibex_compile::CompileOptions::default())
                .map_err(|e| vm.make_syntax_error(&e.to_string()))?;
            vm.run_module(ibc).map_err(|e| match e {
                ibex_vm::VmError::Thrown(_) => vm.roots.pending_exception,
                other => vm.make_type_error(&other.to_string()),
            })
        }));
    }

    #[cfg(feature = "inspect")]
    {
        if cpu_profile.is_some() || fuel_profile.is_some() {
            ibex_inspect::Profiler::attach(
                &mut vm,
                ibex_inspect::ProfilerConfig {
                    record_cpu: cpu_profile.is_some(),
                    record_fuel: fuel_profile.is_some(),
                    ..ibex_inspect::ProfilerConfig::default()
                },
            );
        }
    }

    let mut last_val = ibex_value::Value::UNDEFINED;
    let mut exit_code = 0i32;
    if let Some(ref file_path) = path {
        let bytes = match fs::read(file_path) {
            Ok(b) => b,
            Err(e) => {
                eprintln!("ibex3: failed to read {file_path}: {e}");
                process::exit(1);
            }
        };
        match vm.run_module(bytes) {
            Ok(v) => {
                if let Some(reason) = vm.promise_rejection(v) {
                    eprintln!("ibex3: uncaught rejection: {}", vm.format_value(reason));
                    exit_code = 1;
                } else {
                    last_val = v;
                }
            }
            Err(e) => {
                eprintln!("ibex3: {e}");
                exit_code = 1;
            }
        }
    }
    let boot_ms = boot_t0.elapsed().as_secs_f64() * 1000.0;

    if exit_code == 0
        && let Some(ref fn_name) = call_entry
    {
        match vm.call_global(fn_name, &[]) {
            Ok(v) => last_val = v,
            Err(e) => {
                eprintln!("ibex3: {e}");
                exit_code = 1;
            }
        }
    }

    #[cfg(feature = "inspect")]
    {
        if let Some(mut prof) = ibex_inspect::Profiler::detach(&mut vm) {
            if let Some(ref cpu_path) = cpu_profile {
                match fs::File::create(cpu_path).and_then(|mut f| prof.write_cpuprofile(&mut f)) {
                    Ok(()) => {}
                    Err(e) => {
                        eprintln!("ibex3: failed to write CPU profile {cpu_path}: {e}");
                        exit_code = 1;
                    }
                }
            }
            if let Some(ref fuel_path) = fuel_profile {
                match fs::File::create(fuel_path).and_then(|mut f| prof.write_folded_fuel(&mut f)) {
                    Ok(()) => {}
                    Err(e) => {
                        eprintln!("ibex3: failed to write fuel profile {fuel_path}: {e}");
                        exit_code = 1;
                    }
                }
            }
        }
        if let Some(ref snap_path) = heap_snapshot {
            match fs::File::create(snap_path) {
                Ok(mut f) => {
                    if let Err(e) = ibex_inspect::write_heap_snapshot(&mut vm, &mut f) {
                        eprintln!("ibex3: failed to write heap snapshot {snap_path}: {e}");
                        exit_code = 1;
                    }
                }
                Err(e) => {
                    eprintln!("ibex3: failed to create {snap_path}: {e}");
                    exit_code = 1;
                }
            }
        }
    }

    if exit_code == 0 && print_result {
        println!("{}", vm.format_value(last_val));
    }
    if print_boot_ms {
        eprintln!("boot_ms={boot_ms:.3}");
    }
    if print_fuel {
        eprintln!("fuel_spent={}", vm.fuel_spent());
    }
    if exit_code == 0
        && let Some(ref out_snap) = save_snap
    {
        match save_snapshot(&mut vm).and_then(|b| {
            fs::write(out_snap, b).map_err(|e| ibex_vm::VmError::Internal(e.to_string()))
        }) {
            Ok(()) => {}
            Err(e) => {
                eprintln!("ibex3: failed to save snapshot {out_snap}: {e}");
                exit_code = 1;
            }
        }
    }
    if print_stats {
        let gs = vm.heap_stats();
        let fmt_buckets = |b: &[u64]| -> String {
            b.iter().map(u64::to_string).collect::<Vec<_>>().join(",")
        };
        eprintln!(
            "stats: minor_gcs={} minor_gc_total_us={} minor_gc_max_us={} minor_gc_buckets={} major_gcs={} major_gc_total_us={} major_gc_max_us={} major_gc_buckets={} slow_get={} slow_put={} slow_new_obj={} slow_call={} slow_budget={} slow_get_val={} slow_put_val={} slow_construct={} slow_builtin={} slow_add={}",
            gs.minor_gc_count,
            gs.minor_gc_total_us,
            gs.minor_gc_max_us,
            fmt_buckets(&gs.minor_gc_buckets),
            gs.major_gc_count,
            gs.major_gc_total_us,
            gs.major_gc_max_us,
            fmt_buckets(&gs.major_gc_buckets),
            vm.slow_get_by_id_cnt,
            vm.slow_put_by_id_cnt,
            vm.slow_new_obj_cnt,
            vm.slow_call_cnt,
            vm.slow_budget_cnt,
            vm.slow_stats.get_by_val,
            vm.slow_stats.put_by_val,
            vm.slow_stats.construct,
            vm.slow_stats.call_builtin,
            vm.slow_stats.add
        );
        let detail = vm.format_slow_stats_detail();
        if !detail.is_empty() {
            eprint!("{detail}");
        }
    }
    if exit_code != 0 {
        process::exit(exit_code);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(items: &[&str]) -> Vec<String> {
        items.iter().map(|x| (*x).to_string()).collect()
    }

    #[test]
    fn cli_fuel_omitted_keeps_default_none() {
        let action = parse_cli_args(&s(&["mod.ibc"])).unwrap();
        match action {
            CliAction::Run(opts) => {
                assert_eq!(opts.path.as_deref(), Some("mod.ibc"));
                assert_eq!(opts.fuel_budget, None);
            }
            CliAction::Help => panic!("expected Run"),
        }
    }

    #[test]
    fn cli_fuel_accepts_zero_and_valid_u64() {
        for (argv, expected) in [
            (s(&["--fuel", "0", "mod.ibc"]), 0u64),
            (s(&["--fuel", "42", "mod.ibc"]), 42u64),
            (s(&["--fuel=0", "mod.ibc"]), 0u64),
            (s(&["--fuel=18446744073709551615", "mod.ibc"]), u64::MAX),
        ] {
            let action = parse_cli_args(&argv).unwrap();
            match action {
                CliAction::Run(opts) => assert_eq!(opts.fuel_budget, Some(expected)),
                CliAction::Help => panic!("expected Run"),
            }
        }
    }

    #[test]
    fn cli_fuel_rejects_invalid_or_missing_values() {
        let bad_cases = [
            s(&["--fuel", "not-a-number", "mod.ibc"]),
            s(&["--fuel", "-1", "mod.ibc"]),
            s(&["--fuel", "99999999999999999999999999", "mod.ibc"]),
            s(&["--fuel", "", "mod.ibc"]),
            s(&["--fuel=abc", "mod.ibc"]),
            s(&["--fuel=", "mod.ibc"]),
            s(&["mod.ibc", "--fuel"]),
        ];
        for argv in bad_cases {
            let err = parse_cli_args(&argv).expect_err(&format!("expected error for {argv:?}"));
            assert!(
                err.contains("--fuel"),
                "error should mention --fuel, got: {err}"
            );
        }
    }

    #[cfg(feature = "inspect")]
    #[test]
    fn cli_inspect_flags_parse_correctly() {
        let action = parse_cli_args(&s(&[
            "--cpu-profile",
            "out.cpuprofile",
            "--fuel-profile=out.folded",
            "--heap-snapshot",
            "out.heapsnapshot",
            "mod.ibc",
        ]))
        .unwrap();
        match action {
            CliAction::Run(opts) => {
                assert_eq!(opts.cpu_profile.as_deref(), Some("out.cpuprofile"));
                assert_eq!(opts.fuel_profile.as_deref(), Some("out.folded"));
                assert_eq!(opts.heap_snapshot.as_deref(), Some("out.heapsnapshot"));
                assert_eq!(opts.path.as_deref(), Some("mod.ibc"));
            }
            CliAction::Help => panic!("expected Run"),
        }
        assert!(parse_cli_args(&s(&["mod.ibc", "--cpu-profile"])).is_err());
        assert!(parse_cli_args(&s(&["mod.ibc", "--fuel-profile"])).is_err());
        assert!(parse_cli_args(&s(&["mod.ibc", "--heap-snapshot"])).is_err());
    }

    #[cfg(not(feature = "inspect"))]
    #[test]
    fn cli_non_inspect_build_rejects_inspect_flags() {
        for argv in [
            s(&["--cpu-profile", "a.cpuprofile", "mod.ibc"]),
            s(&["--fuel-profile=a.folded", "mod.ibc"]),
            s(&["--heap-snapshot", "a.heapsnapshot", "mod.ibc"]),
        ] {
            let err = parse_cli_args(&argv).expect_err("expected error without inspect feature");
            assert!(
                err.contains("--features inspect"),
                "error should guide rebuilding with --features inspect, got: {err}"
            );
        }
    }

    #[test]
    fn cli_max_heap_mb_validates_range() {
        for (argv, expected) in [
            (s(&["--max-heap-mb", "1", "mod.ibc"]), 1usize),
            (s(&["--max-heap-mb=2047", "mod.ibc"]), 2047usize),
        ] {
            match parse_cli_args(&argv).unwrap() {
                CliAction::Run(opts) => assert_eq!(opts.max_heap_mb, Some(expected)),
                CliAction::Help => panic!("expected Run"),
            }
        }
        for bad in [
            s(&["--max-heap-mb", "0", "mod.ibc"]),
            s(&["--max-heap-mb=0", "mod.ibc"]),
            s(&["--max-heap-mb=2048", "mod.ibc"]),
            s(&["--max-heap-mb", "999999", "mod.ibc"]),
            s(&["--max-heap-mb", "abc", "mod.ibc"]),
            s(&["mod.ibc", "--max-heap-mb"]),
        ] {
            let err = parse_cli_args(&bad).expect_err(&format!("expected error for {bad:?}"));
            assert!(err.contains("--max-heap-mb"), "got: {err}");
        }
    }
}
