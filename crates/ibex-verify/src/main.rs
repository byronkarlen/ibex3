//! Thin `ibex3-verify` CLI exposing the `LLP 0018` developer-confidence verification suite
//! (`replay`, `audit`, `sim`, `diff`, `canary`, `explore`, `export-regression`) while keeping
//! default `ibex3` (`crates/ibex-cli`) untouched at 0 added bytes (`LLP 0018.000 §2.4`).
//!
//! @ref LLP 0018.000#24-finding-verifyreport-json-ddmin-shrinker--ibex3-verify-cli — ibex3-verify CLI

use ibex_agent::{JsonValue, ReplayValue};
use ibex_compile::BoundaryCastScope;
use ibex_verify::*;
use std::collections::{BTreeMap, HashSet};
use std::path::Path;
use std::process::ExitCode;

fn print_usage() {
    eprintln!(
        "ibex3-verify — deterministic verification suite for JS/TS code on ibex3

USAGE:
  ibex3-verify replay <witness.json> [--allow-unreplayable] [--no-fuel-check] [--json]
  ibex3-verify audit <file.ts|file.ibc> [--entry <fn>] [--args-json <json>]
      [--retention-k <N>] [--max-fuel <N>] [--max-cap <tool=N>]
      [--expect-complexity <O1|ON|ONLogN|ON2>] [--warn-dict-shapes] [--json]
  ibex3-verify sim <file.ts|file.ibc> [--mode <schedule|fault-sweep|crash-resume|upgrade|perturb>]
      [--v2 <file.ts|file.ibc>] [--entry <fn>] [--max-schedules <N>] [--seed <u64>] [--json]
  ibex3-verify diff <old.ts|old.ibc> <new.ts|new.ibc> [--entry <fn>] [--args-json <json>]
      [--fail-on-escalation] [--ignore-path <path>] [--ignore-read-order] [--json]
  ibex3-verify canary <file.ts|file.ibc> --secret-tool <name> [--secret-path <path>]
      [--allow-sink <tool>] [--entry <fn>] [--json]
  ibex3-verify explore <file.ts> --entry <fn> --schema <schema.json>
      [--trials <N>] [--seed <u64>] [--check-boundaries] [--json]
  ibex3-verify export-regression <witness.json> --out <path> [--allow-unreplayable]"
    );
}

fn load_world(
    path: &str,
    entry: Option<&str>,
    args: Vec<ReplayValue>,
    host_model: Box<dyn HostModel>,
    cfg: HostConfig,
) -> Result<TestWorld, String> {
    let p = Path::new(path);
    if path.ends_with(".ibc") {
        let bytes = std::fs::read(p).map_err(|e| format!("failed to read {path}: {e}"))?;
        let code = match entry {
            Some(en) => CodeSpec::module("", path, en, args),
            None => CodeSpec::snippet("", path),
        };
        TestWorld::from_ibc(bytes, code, host_model, cfg, false)
    } else {
        let source = std::fs::read_to_string(p).map_err(|e| format!("failed to read {path}: {e}"))?;
        let code = match entry {
            Some(en) => CodeSpec::module(source, path, en, args),
            None => CodeSpec::snippet(source, path),
        };
        TestWorld::new(code, host_model, cfg)
    }
}

fn parse_args_json(raw: &str) -> Result<Vec<ReplayValue>, String> {
    let j = JsonValue::parse(raw)?;
    match j {
        JsonValue::Array(items) => Ok(items.iter().map(ReplayValue::from_json).collect()),
        other => Ok(vec![ReplayValue::from_json(&other)]),
    }
}

fn emit_report(report: &VerifyReport, as_json: bool) -> ExitCode {
    if as_json {
        println!("{}", report.to_json_string());
    } else {
        println!(
            "ibex3-verify: {} (trials={}, fuel={}, findings={})",
            if report.passed { "PASS" } else { "FAIL" },
            report.trials_run,
            report.fuel_spent,
            report.findings.len()
        );
        for f in &report.findings {
            let loc = f
                .span
                .as_ref()
                .map(|s| format!(" @ {}:{}:{}", s.file, s.line, s.col))
                .unwrap_or_default();
            println!(
                "  [{}] {}:{} — {}{loc}",
                f.severity.as_str(),
                f.checker,
                f.code,
                f.message
            );
        }
    }
    if report.passed {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

fn cmd_replay(args: &[String]) -> Result<ExitCode, String> {
    if args.is_empty() {
        return Err("replay requires <witness.json>".into());
    }
    let path = &args[0];
    let mut allow_unreplayable = false;
    let mut check_fuel_parity = true;
    let mut as_json = false;
    for a in &args[1..] {
        match a.as_str() {
            "--allow-unreplayable" => allow_unreplayable = true,
            "--no-fuel-check" => check_fuel_parity = false,
            "--json" => as_json = true,
            other => return Err(format!("unknown replay option: {other}")),
        }
    }
    let raw = std::fs::read_to_string(path).map_err(|e| format!("read {path}: {e}"))?;
    let witness = WitnessArtifact::from_json_str(&raw)?;
    let opts = ExportOptions {
        allow_unreplayable,
        check_fuel_parity,
    };
    let (fuel_spent, findings) = match verify_witness_offline(&witness, &opts) {
        Ok(out) => (out.fuel_spent, Vec::new()),
        Err(msg) => (
            0,
            vec![Finding::error("replay", "REPLAY_VERIFICATION_FAILED", msg)],
        ),
    };
    let report = VerifyReport::from_findings(
        witness.scenario.source_sha256.clone(),
        witness.scenario.ibc_sha256.clone(),
        witness.scenario.host_config.rng_seed,
        1,
        fuel_spent,
        witness.journal.digest(),
        findings,
    );
    Ok(emit_report(&report, as_json))
}

fn cmd_audit(args: &[String]) -> Result<ExitCode, String> {
    if args.is_empty() {
        return Err("audit requires <file.ts|file.ibc>".into());
    }
    let path = &args[0];
    let mut entry: Option<String> = None;
    let mut call_args: Vec<ReplayValue> = Vec::new();
    let mut retention_k: Option<usize> = None;
    let mut max_fuel: Option<u64> = None;
    let mut max_cap_calls: BTreeMap<String, u32> = BTreeMap::new();
    let mut expect_complexity: Option<ComplexityClass> = None;
    let mut warn_dict = false;
    let mut as_json = false;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--entry" => {
                i += 1;
                entry = Some(args.get(i).ok_or("--entry requires value")?.clone());
            }
            "--args-json" => {
                i += 1;
                call_args = parse_args_json(args.get(i).ok_or("--args-json requires value")?)?;
            }
            "--retention-k" => {
                i += 1;
                retention_k = Some(
                    args.get(i)
                        .ok_or("--retention-k requires N")?
                        .parse::<usize>()
                        .map_err(|_| "invalid --retention-k")?,
                );
            }
            "--max-fuel" => {
                i += 1;
                max_fuel = Some(
                    args.get(i)
                        .ok_or("--max-fuel requires N")?
                        .parse::<u64>()
                        .map_err(|_| "invalid --max-fuel")?,
                );
            }
            "--max-cap" => {
                i += 1;
                let spec = args.get(i).ok_or("--max-cap requires tool=N")?;
                let (t, n) = spec
                    .split_once('=')
                    .ok_or("--max-cap must be formatted as tool=N")?;
                let limit = n.parse::<u32>().map_err(|_| "invalid --max-cap count")?;
                max_cap_calls.insert(t.to_owned(), limit);
            }
            "--expect-complexity" => {
                i += 1;
                let s = args.get(i).ok_or("--expect-complexity requires class")?;
                expect_complexity = Some(
                    ComplexityClass::from_str_opt(s)
                        .ok_or_else(|| format!("unknown complexity class '{s}'"))?,
                );
            }
            "--warn-dict-shapes" => warn_dict = true,
            "--json" => as_json = true,
            other => return Err(format!("unknown audit option: {other}")),
        }
        i += 1;
    }

    let mut host_cfg = HostConfig::default();
    if let Some(mf) = max_fuel {
        host_cfg.fuel_budget = host_cfg.fuel_budget.max(mf.saturating_add(1));
    }
    let world = load_world(
        path,
        entry.as_deref(),
        call_args,
        Box::new(KvHostModel::new()),
        host_cfg,
    )?;
    let rec = world.run_trial()?;
    let mut trials = 1u64;
    let mut fuel = rec.report.fuel_spent;
    let digest = rec.journal.digest();
    let mut findings = check_quiescence(&rec, &HygieneConfig::default());
    if !rec.report.ok && !findings.iter().any(|f| f.code == "HYGIENE_HUNG_PROMISE") {
        let msg = rec
            .report
            .error
            .as_ref()
            .map(|e| e.summary())
            .unwrap_or_else(|| "audited turn failed".into());
        let stack = match rec.report.error.as_ref() {
            Some(ibex_verify::verify_rt::TurnError::Thrown(rep)) => rep.vm_frames.clone(),
            Some(ibex_verify::verify_rt::TurnError::Stop(ctx)) => ctx.frames.clone(),
            _ => Vec::new(),
        };
        let span = stack.last().and_then(SourceSpan::from_frame);
        findings.push(
            Finding::error("audit", "AUDIT_TURN_FAILED", msg)
                .with_span(span)
                .with_stack(stack),
        );
    }

    let cost_cfg = CostEnvelopeConfig {
        max_fuel,
        max_cap_calls,
        max_charged_bytes: None,
        max_minor_gcs: None,
        warn_on_dict_shape_decay: warn_dict,
        baseline_dict_shapes: 0,
    };
    findings.extend(check_cost_envelope(&world, &rec, &cost_cfg)?);

    if let Some(k) = retention_k {
        let r_cfg = RetentionConfig {
            interval_turns: k,
            ..RetentionConfig::default()
        };
        let r_rep = check_retention(&world, &r_cfg)?;
        trials += (r_cfg.warmup_turns + 2 * k) as u64;
        findings.extend(r_rep.findings);
    }

    if let Some(cls) = expect_complexity {
        let s_cfg = ScalingConfig {
            expected_fuel: cls,
            ..ScalingConfig::default()
        };
        let s_rep = check_scaling(&world, &s_cfg)?;
        trials += s_rep.samples.len() as u64;
        fuel = fuel.saturating_add(s_rep.samples.iter().map(|s| s.fuel_spent).sum::<u64>());
        findings.extend(s_rep.findings);
    }

    let report = VerifyReport::from_findings(
        world.source_sha256().to_owned(),
        world.ibc_sha256().to_owned(),
        world.host_config().rng_seed,
        trials,
        fuel,
        digest,
        findings,
    );
    Ok(emit_report(&report, as_json))
}

fn cmd_sim(args: &[String]) -> Result<ExitCode, String> {
    if args.is_empty() {
        return Err("sim requires <file.ts|file.ibc>".into());
    }
    let path = &args[0];
    let mut mode = "schedule".to_owned();
    let mut v2_path: Option<String> = None;
    let mut entry: Option<String> = None;
    let mut max_schedules = 64usize;
    let mut seed_explicit = false;
    let mut seed = 0x517c_c1b7_2722_0a95u64;
    let mut as_json = false;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--mode" => {
                i += 1;
                mode = args.get(i).ok_or("--mode requires value")?.clone();
            }
            "--v2" => {
                i += 1;
                v2_path = Some(args.get(i).ok_or("--v2 requires path")?.clone());
            }
            "--entry" => {
                i += 1;
                entry = Some(args.get(i).ok_or("--entry requires value")?.clone());
            }
            "--max-schedules" => {
                i += 1;
                max_schedules = args
                    .get(i)
                    .ok_or("--max-schedules requires N")?
                    .parse::<usize>()
                    .map_err(|_| "invalid --max-schedules")?;
            }
            "--seed" => {
                i += 1;
                seed = args
                    .get(i)
                    .ok_or("--seed requires u64")?
                    .parse::<u64>()
                    .map_err(|_| "invalid --seed")?;
                seed_explicit = true;
            }
            "--json" => as_json = true,
            other => return Err(format!("unknown sim option: {other}")),
        }
        i += 1;
    }

    let mut host_cfg = HostConfig::default();
    if seed_explicit {
        host_cfg.rng_seed = seed;
    }
    let world = load_world(
        path,
        entry.as_deref(),
        Vec::new(),
        Box::new(KvHostModel::new()),
        host_cfg.clone(),
    )?;
    let (trials, fuel, findings) = match mode.as_str() {
        "schedule" => {
            let cfg = ScheduleExploreConfig {
                strategy: if seed_explicit {
                    ScheduleStrategy::SeededRandom
                } else {
                    ScheduleStrategy::Exhaustive
                },
                max_schedules,
                seed,
                ..ScheduleExploreConfig::default()
            };
            let rep = HostScheduleExplorer::explore(&world, &cfg, &[], None)?;
            (rep.schedules_explored as u64, rep.total_fuel, rep.findings)
        }
        "fault-sweep" => {
            let rep = run_fault_sweep(&world, &FaultSweepConfig::default(), None)?;
            (rep.sites_tested as u64 + 1, rep.total_fuel, rep.findings)
        }
        "crash-resume" => {
            let rep = run_crash_restart(&world, &CrashRestartConfig::idempotent(), None)?;
            ((rep.cuts.len() * 2 + 1) as u64, rep.total_fuel, rep.findings)
        }
        "upgrade" => {
            let v2_p = v2_path.ok_or("--mode upgrade requires --v2 <file>")?;
            let v2_world = load_world(
                &v2_p,
                entry.as_deref(),
                Vec::new(),
                Box::new(KvHostModel::new()),
                host_cfg,
            )?;
            let rep = run_upgrade_rehearsal(&world, &v2_world, &UpgradeRehearsalConfig::default())?;
            ((rep.cuts.len() * 2 + 2) as u64, rep.total_fuel, rep.findings)
        }
        "perturb" => {
            let rep = run_perturbation_sweep(&world, &PerturbationConfig::default())?;
            (rep.trials_run as u64, rep.total_fuel, rep.findings)
        }
        other => return Err(format!("unknown --mode '{other}'")),
    };

    let report = VerifyReport::from_findings(
        world.source_sha256().to_owned(),
        world.ibc_sha256().to_owned(),
        seed,
        trials,
        fuel,
        String::new(),
        findings,
    );
    Ok(emit_report(&report, as_json))
}

fn cmd_diff(args: &[String]) -> Result<ExitCode, String> {
    if args.len() < 2 {
        return Err("diff requires <old.ts|old.ibc> <new.ts|new.ibc>".into());
    }
    let old_path = &args[0];
    let new_path = &args[1];
    let mut entry: Option<String> = None;
    let mut call_args: Vec<ReplayValue> = Vec::new();
    let mut fail_on_escalation = false;
    let mut ignore_paths: Vec<String> = Vec::new();
    let mut ignore_read_order = false;
    let mut as_json = false;

    let mut i = 2;
    while i < args.len() {
        match args[i].as_str() {
            "--entry" => {
                i += 1;
                entry = Some(args.get(i).ok_or("--entry requires value")?.clone());
            }
            "--args-json" => {
                i += 1;
                call_args = parse_args_json(args.get(i).ok_or("--args-json requires value")?)?;
            }
            "--fail-on-escalation" => fail_on_escalation = true,
            "--ignore-path" => {
                i += 1;
                ignore_paths.push(args.get(i).ok_or("--ignore-path requires path")?.clone());
            }
            "--ignore-read-order" => ignore_read_order = true,
            "--json" => as_json = true,
            other => return Err(format!("unknown diff option: {other}")),
        }
        i += 1;
    }

    let old_w = load_world(
        old_path,
        entry.as_deref(),
        call_args.clone(),
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )?;
    let new_w = load_world(
        new_path,
        entry.as_deref(),
        call_args,
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )?;
    let policy = DiffPolicy {
        ignore_paths,
        ignore_read_call_order: ignore_read_order,
        ..DiffPolicy::default()
    };
    let old_rec = old_w.run_trial()?;
    let new_rec = new_w.run_trial()?;
    let either_instrumented =
        old_w.is_boundary_instrumented() || new_w.is_boundary_instrumented();
    let sdiff = compare_turn_records(0, &old_rec, &new_rec, &policy, either_instrumented);
    let mut findings = sdiff.findings;

    if fail_on_escalation {
        let auth_policy = AuthorityDiffPolicy {
            forbid_escalation: true,
        };
        let static_auth =
            diff_static_cap_manifests(old_w.ibc_bytes(), new_w.ibc_bytes(), &auth_policy)?;
        findings.extend(static_auth.findings);
        let runtime_auth = diff_runtime_authority(
            std::slice::from_ref(&old_rec),
            std::slice::from_ref(&new_rec),
            &auth_policy,
        );
        findings.extend(runtime_auth.findings);
    }

    let fuel = sdiff.old_fuel + sdiff.new_fuel;
    let report = VerifyReport::from_findings(
        new_w.source_sha256().to_owned(),
        new_w.ibc_sha256().to_owned(),
        new_w.host_config().rng_seed,
        2,
        fuel,
        String::new(),
        findings,
    );
    Ok(emit_report(&report, as_json))
}

fn cmd_canary(args: &[String]) -> Result<ExitCode, String> {
    if args.is_empty() {
        return Err("canary requires <file.ts|file.ibc>".into());
    }
    let path = &args[0];
    let mut entry: Option<String> = None;
    let mut secret_tool: Option<String> = None;
    let mut secret_path: Option<String> = None;
    let mut allowed_sinks: HashSet<String> = HashSet::new();
    let mut as_json = false;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--entry" => {
                i += 1;
                entry = Some(args.get(i).ok_or("--entry requires value")?.clone());
            }
            "--secret-tool" => {
                i += 1;
                secret_tool = Some(args.get(i).ok_or("--secret-tool requires name")?.clone());
            }
            "--secret-path" => {
                i += 1;
                secret_path = Some(args.get(i).ok_or("--secret-path requires path")?.clone());
            }
            "--allow-sink" => {
                i += 1;
                allowed_sinks.insert(args.get(i).ok_or("--allow-sink requires tool")?.clone());
            }
            "--json" => as_json = true,
            other => return Err(format!("unknown canary option: {other}")),
        }
        i += 1;
    }

    let st = secret_tool.ok_or("canary requires --secret-tool <name>")?;
    let world = load_world(
        path,
        entry.as_deref(),
        Vec::new(),
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )?;
    let cfg = CanaryConfig {
        seed: 1,
        specs: vec![CanarySpec::for_tool("secret", st, secret_path.as_deref())],
        allowed_sinks,
        allow_return_sink: false,
    };
    let rep = run_canary_check(&world, &cfg)?;
    let report = VerifyReport::from_findings(
        world.source_sha256().to_owned(),
        world.ibc_sha256().to_owned(),
        cfg.seed,
        1,
        0,
        String::new(),
        rep.findings,
    );
    Ok(emit_report(&report, as_json))
}

fn cmd_explore(args: &[String]) -> Result<ExitCode, String> {
    if args.is_empty() {
        return Err("explore requires <file.ts>".into());
    }
    let path = &args[0];
    let mut entry: Option<String> = None;
    let mut schema_path: Option<String> = None;
    let mut trials = 128usize;
    let mut seed = 0x243f_6a88_85a3_08d3u64;
    let mut check_boundaries = false;
    let mut as_json = false;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--entry" => {
                i += 1;
                entry = Some(args.get(i).ok_or("--entry requires value")?.clone());
            }
            "--schema" => {
                i += 1;
                schema_path = Some(args.get(i).ok_or("--schema requires path")?.clone());
            }
            "--trials" => {
                i += 1;
                trials = args
                    .get(i)
                    .ok_or("--trials requires N")?
                    .parse::<usize>()
                    .map_err(|_| "invalid --trials")?;
            }
            "--seed" => {
                i += 1;
                seed = args
                    .get(i)
                    .ok_or("--seed requires u64")?
                    .parse::<u64>()
                    .map_err(|_| "invalid --seed")?;
            }
            "--check-boundaries" => check_boundaries = true,
            "--json" => as_json = true,
            other => return Err(format!("unknown explore option: {other}")),
        }
        i += 1;
    }

    let entry_name = entry.ok_or("explore requires --entry <fn>")?;
    let schema_p = schema_path.ok_or("explore requires --schema <schema.json>")?;
    let schema_str =
        std::fs::read_to_string(&schema_p).map_err(|e| format!("read {schema_p}: {e}"))?;
    let schema = JsonValue::parse(&schema_str)?;
    let world = load_world(
        path,
        Some(&entry_name),
        Vec::new(),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )?;
    let cfg = ExploreConfig {
        seed,
        max_trials: trials,
        run_boundary_truth_pass: check_boundaries,
        boundary_cast_scope: BoundaryCastScope::TrustBoundaries,
        ..ExploreConfig::default()
    };
    let rep = explore_domain(&world, &ValueDomain::JsonSchema(schema), &cfg)?;
    let report = VerifyReport::from_findings(
        world.source_sha256().to_owned(),
        world.ibc_sha256().to_owned(),
        seed,
        rep.trials_run as u64,
        rep.total_fuel,
        String::new(),
        rep.findings,
    );
    Ok(emit_report(&report, as_json))
}

fn cmd_export_regression(args: &[String]) -> Result<ExitCode, String> {
    if args.is_empty() {
        return Err("export-regression requires <witness.json> --out <path>".into());
    }
    let in_path = &args[0];
    let mut out_path: Option<String> = None;
    let mut allow_unreplayable = false;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--out" => {
                i += 1;
                out_path = Some(args.get(i).ok_or("--out requires path")?.clone());
            }
            "--allow-unreplayable" => allow_unreplayable = true,
            other => return Err(format!("unknown export-regression option: {other}")),
        }
        i += 1;
    }

    let out = out_path.ok_or("export-regression requires --out <path>")?;
    let raw = std::fs::read_to_string(in_path).map_err(|e| format!("read {in_path}: {e}"))?;
    let witness = WitnessArtifact::from_json_str(&raw)?;
    let outcome = export_verified_regression(
        &witness,
        Path::new(&out),
        &ExportOptions {
            allow_unreplayable,
            check_fuel_parity: true,
        },
    )?;
    println!(
        "exported verified regression to {out} (fidelity={:?}, fuel={})",
        outcome.fidelity, outcome.fuel_spent
    );
    Ok(ExitCode::SUCCESS)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help") {
        print_usage();
        return ExitCode::SUCCESS;
    }
    let res = match args[0].as_str() {
        "replay" => cmd_replay(&args[1..]),
        "audit" => cmd_audit(&args[1..]),
        "sim" => cmd_sim(&args[1..]),
        "diff" => cmd_diff(&args[1..]),
        "canary" => cmd_canary(&args[1..]),
        "explore" => cmd_explore(&args[1..]),
        "export-regression" => cmd_export_regression(&args[1..]),
        other => Err(format!("unknown subcommand '{other}'")),
    };
    match res {
        Ok(code) => code,
        Err(msg) => {
            eprintln!("ibex3-verify error: {msg}");
            ExitCode::from(2)
        }
    }
}
