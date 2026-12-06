//! Integration tests for `LLP 0018.000` (`TestWorld`, `HostModel`, `VerifyCapabilityResolver`
//! for `exact:*` bundles, three-part witness `StrictSeq`/`PureReplay`, stack capture & `ddmin`).

use ibex_verify::verify_rt::{
    EffectClass, FifoSchedulePolicy, JsonValue, ReplayEvent, ReplayFidelity, ReplayValue,
    ToolMeta, ToolOutcome, ToolRegistry,
};
use ibex_compile::{
    CompileOptions, ModuleFormat, ModuleResolver, ResolveError, ResolveRequest, ResolvedModule,
    compile_with_resolver,
};
use ibex_verify::*;
use std::sync::Arc;

struct ExactKvResolver {
    entry_src: String,
}

impl ModuleResolver for ExactKvResolver {
    fn resolve(&mut self, req: ResolveRequest<'_>) -> Result<ResolvedModule, ResolveError> {
        if req.specifier == "exact:kv" {
            return Ok(ResolvedModule {
                id: "exact:kv".into(),
                format: ModuleFormat::VirtualCap,
                source: String::new(),
                package_id: "app".into(),
                side_effects: true,
                inject_globals: Vec::new(),
            });
        }
        if req.specifier == "entry.ts" {
            return Ok(ResolvedModule {
                id: "entry.ts".into(),
                format: ModuleFormat::Esm,
                source: self.entry_src.clone(),
                package_id: "app".into(),
                side_effects: true,
                inject_globals: Vec::new(),
            });
        }
        Err(ResolveError::new(format!("not found: {}", req.specifier)))
    }
}

#[test]
fn dual_targets_module_and_snippet_with_independent_host_clones() {
    // 1. ES module export with args + durable KvHostModel
    let mod_src = r#"
export function writeAndRead(k: string, v: number): number {
  tools.kv_put({ key: k, value: v });
  return tools.kv_get({ key: k }) * 2;
}
"#;
    let code = CodeSpec::module(
        mod_src,
        "calc.ts",
        "writeAndRead",
        vec![
            ReplayValue::String("score".into()),
            ReplayValue::NumberBits(21.0f64.to_bits()),
        ],
    );
    let world = TestWorld::new(code, Box::new(KvHostModel::new()), HostConfig::default()).unwrap();

    let r1 = world.run_trial().unwrap();
    assert!(r1.report.ok, "err={:?}", r1.report.error);
    assert_eq!(
        r1.report.result_replay,
        Some(ReplayValue::NumberBits(42.0f64.to_bits()))
    );
    // Verify per-CapInvoke stack capture points straight at calc.ts!
    assert_eq!(r1.report.tool_calls.len(), 2);
    assert!(!r1.report.tool_calls[0].stack.is_empty());
    assert_eq!(r1.report.tool_calls[0].stack.last().unwrap().source_file, "calc.ts");
    assert_eq!(r1.report.tool_calls[0].stack.last().unwrap().fn_name, "writeAndRead");

    // Verify independent HostModel::clone_box() isolation: base model is untouched!
    assert_eq!(world.host_model().state_snapshot(), ReplayValue::Object(vec![]));
    let r2 = world.run_trial().unwrap();
    assert_eq!(r2.report.result_replay, r1.report.result_replay);
    assert_eq!(r2.report.fuel_spent, r1.report.fuel_spent);

    // 2. Code-Mode AgentSnippet target
    let snip = CodeSpec::snippet(
        r#"
tools.kv_put({ key: "greeting", value: "hello" });
return tools.kv_get({ key: "greeting" }) + " world";
"#,
        "turn.ts",
    );
    let sw = TestWorld::new(snip, Box::new(KvHostModel::new()), HostConfig::default()).unwrap();
    let sr = sw.run_trial().unwrap();
    assert!(sr.report.ok, "err={:?}", sr.report.error);
    assert_eq!(
        sr.report.result_replay,
        Some(ReplayValue::String("hello world".into()))
    );
}

#[test]
fn exact_virtual_capability_bundle_runs_through_verify_capability_resolver() {
    let src = r#"
import { put, get } from "exact:kv";

export function upsertUser(id: string): string {
  put({ key: id, value: "active" });
  return get({ key: id });
}
"#;
    let mut resolver = ExactKvResolver {
        entry_src: src.into(),
    };
    let opts = CompileOptions {
        is_typescript: true,
        return_module_namespace: true,
        filename: "entry.ts".into(),
        ..CompileOptions::default()
    };
    let ibc = compile_with_resolver("entry.ts", &mut resolver, &opts).expect("compile exact:kv");

    let kv = KvHostModel::new().with_exact_cap(true);
    let code = CodeSpec::module(
        src,
        "entry.ts",
        "upsertUser",
        vec![ReplayValue::String("u42".into())],
    );
    let world = TestWorld::from_ibc(ibc, code, Box::new(kv), HostConfig::default(), false).unwrap();
    let rec = world.run_trial().unwrap();
    assert!(rec.report.ok, "err={:?}", rec.report.error);
    assert_eq!(
        rec.report.result_replay,
        Some(ReplayValue::String("active".into()))
    );
    assert_eq!(rec.report.tool_calls.len(), 2);
    assert_eq!(rec.report.tool_calls[0].tool, "exact_kv_put");
    assert_eq!(rec.report.tool_calls[1].tool, "exact_kv_get");
    // Stack captured on exact:* capability call too!
    assert!(!rec.report.tool_calls[0].stack.is_empty());
    assert_eq!(
        rec.report.tool_calls[0].stack.last().unwrap().fn_name,
        "upsertUser"
    );
    // Durable host state updated!
    assert_eq!(
        rec.host_state,
        ReplayValue::Object(vec![("u42".into(), ReplayValue::String("active".into()))])
    );
}

#[test]
fn ddmin_shrinks_32_element_vector_and_nested_replay_value() {
    let items: Vec<u32> = (0..32).collect();
    let shrunk = ddmin_slice(&items, 128, |slice| slice.contains(&7) && slice.contains(&23));
    assert_eq!(shrunk, vec![7, 23]);

    let rv = ReplayValue::Object(vec![
        ("name".into(), ReplayValue::String("abcdefghijkl".into())),
        ("count".into(), ReplayValue::NumberBits(999.0f64.to_bits())),
        (
            "items".into(),
            ReplayValue::Array(
                (0..10)
                    .map(|i| ReplayValue::NumberBits((i as f64).to_bits()))
                    .collect(),
            ),
        ),
    ]);
    let min_rv = shrink_replay_value(&rv, 256, |cand| {
        if let ReplayValue::Object(entries) = cand
            && let Some((_, ReplayValue::NumberBits(bits))) =
                entries.iter().find(|(k, _)| k == "count")
        {
            return f64::from_bits(*bits) >= 10.0;
        }
        false
    });
    if let ReplayValue::Object(entries) = min_rv {
        let name = entries.iter().find(|(k, _)| k == "name").unwrap().1.clone();
        let count = entries.iter().find(|(k, _)| k == "count").unwrap().1.clone();
        let arr = entries.iter().find(|(k, _)| k == "items").unwrap().1.clone();
        assert_eq!(name, ReplayValue::String(String::new()));
        assert_eq!(arr, ReplayValue::Array(Vec::new()));
        if let ReplayValue::NumberBits(b) = count {
            assert!(f64::from_bits(b) >= 10.0 && f64::from_bits(b) <= 16.0);
        } else {
            panic!("expected NumberBits");
        }
    } else {
        panic!("expected Object");
    }
}

#[derive(Clone)]
struct PureMathModel;

impl HostModel for PureMathModel {
    fn clone_box(&self) -> Box<dyn HostModel> {
        Box::new(Self)
    }
    fn register_tools(&self, registry: &mut ToolRegistry) -> Result<(), String> {
        let mut meta = ToolMeta::new(
            "double",
            "pure double",
            JsonValue::object([("type", JsonValue::String("object".into()))]),
        );
        meta.effect = EffectClass::Pure;
        registry.register(
            meta,
            Arc::new(|_vm, args| {
                let x = args.get("x").and_then(JsonValue::as_f64).unwrap_or(0.0);
                Ok(ToolOutcome::Sync(JsonValue::Number(x * 2.0)))
            }),
        )
    }
    fn state_snapshot(&self) -> ReplayValue {
        ReplayValue::Null
    }
}

#[test]
fn pure_replay_allows_pure_tools_and_refuses_mutating_tools() {
    // 1. Pure tool succeeds in PureReplay even when call order flips!
    let src = r#"
export function run(): number {
  return tools.double({ x: 3 }) + tools.double({ x: 5 });
}
"#;
    let w1 = TestWorld::new(
        CodeSpec::module(src, "p.ts", "run", vec![]),
        Box::new(PureMathModel),
        HostConfig::default(),
    )
    .unwrap();
    let rec = w1.run_trial().unwrap();
    assert!(rec.report.ok);

    let reordered_src = r#"
export function run(): number {
  return tools.double({ x: 5 }) + tools.double({ x: 3 });
}
"#;
    let w2 = TestWorld::new(
        CodeSpec::module(reordered_src, "p2.ts", "run", vec![]),
        Box::new(PureMathModel),
        HostConfig::default(),
    )
    .unwrap();
    let mut pol = FifoSchedulePolicy;
    let r2 = w2
        .run_trial_with_options(
            TrialOptions {
                execution_mode: ExecutionMode::PureReplay(rec.journal),
                ..TrialOptions::default()
            },
            &mut pol,
        )
        .unwrap();
    assert!(r2.report.ok, "err={:?}", r2.report.error);
    assert_eq!(
        r2.report.result_replay,
        Some(ReplayValue::NumberBits(16.0f64.to_bits()))
    );

    // 2. Mutating KvHostModel tool MUST be refused by PureReplay!
    let mut_w = TestWorld::new(
        CodeSpec::snippet(r#"tools.kv_put({ key: "a", value: 1 }); return 1;"#, "m.ts"),
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )
    .unwrap();
    let mut pol2 = FifoSchedulePolicy;
    let dummy_journal = HostJournal::new(ReplayFidelity::Faithful, Vec::<ReplayEvent>::new());
    let err = mut_w
        .run_trial_with_options(
            TrialOptions {
                execution_mode: ExecutionMode::PureReplay(dummy_journal),
                ..TrialOptions::default()
            },
            &mut pol2,
        )
        .unwrap_err();
    assert!(err.contains("PureReplay refused"), "got: {err}");
}

#[derive(Clone)]
struct ReplayEdgeHostModel;

impl HostModel for ReplayEdgeHostModel {
    fn clone_box(&self) -> Box<dyn HostModel> {
        Box::new(self.clone())
    }
    fn register_tools(&self, registry: &mut ToolRegistry) -> Result<(), String> {
        let obj_schema = JsonValue::object([("type", JsonValue::String("object".into()))]);
        registry.register(
            ToolMeta::new("ping", "0-arg object tool", obj_schema.clone()),
            Arc::new(|_vm, _args| Ok(ToolOutcome::Sync(JsonValue::String("pong".into())))),
        )?;
        registry.register(
            ToolMeta::new("failErr", "throws Error", obj_schema.clone()),
            Arc::new(|_vm, _args| Err(ToolError::Failed("boom".into()))),
        )?;
        registry.register(
            ToolMeta::new("failType", "throws TypeError", obj_schema.clone()),
            Arc::new(|_vm, _args| Err(ToolError::InvalidArgs("bad param".into()))),
        )?;
        registry.register(
            ToolMeta::new("failDeny", "throws CAP_DENIED", obj_schema.clone()),
            Arc::new(|_vm, _args| {
                Err(ToolError::Denied {
                    reason: "policy_block".into(),
                    message: "access denied".into(),
                })
            }),
        )?;
        let mut fast_meta = ToolMeta::new("fast", "fast async", obj_schema.clone());
        fast_meta.is_async = true;
        registry.register(
            fast_meta,
            Arc::new(|_vm, _args| {
                Ok(ToolOutcome::PendingAsync(PendingAsyncSpec::Local {
                    delay_ms: 10,
                    outcome: Ok(ReplayValue::String("winner".into())),
                }))
            }),
        )?;
        let mut slow_meta = ToolMeta::new("slow", "slow async loser", obj_schema);
        slow_meta.is_async = true;
        registry.register(
            slow_meta,
            Arc::new(|_vm, _args| {
                Ok(ToolOutcome::PendingAsync(PendingAsyncSpec::Local {
                    delay_ms: 100,
                    outcome: Ok(ReplayValue::String("loser".into())),
                }))
            }),
        )?;
        Ok(())
    }
    fn state_snapshot(&self) -> ReplayValue {
        ReplayValue::Null
    }
}

#[test]
fn strict_seq_handles_promise_race_sync_errors_0arg_objects_pseudonym_and_strict_date_error() {
    // 1. Promise.race unsettled loser + sync errors (no double prefix, TypeError/CAP_DENIED preserved)
    //    + 0-arg `{"type":"object"}` tool replay identically offline via StrictSeq witness!
    let src = r#"
const p = tools.ping();
let e1 = "", e2 = "", e3 = "";
try { tools.failErr({}); } catch (e: any) { e1 = e.name + ":" + e.message; }
try { tools.failType({}); } catch (e: any) { e2 = e.name + ":" + e.message; }
try { tools.failDeny({}); } catch (e: any) { e3 = e.code + ":" + e.message; }
const w = await Promise.race([tools.fast({}), tools.slow({})]);
return { p, e1, e2, e3, w };
"#;
    let world = TestWorld::new(
        CodeSpec::snippet(src, "edge_replay.ts"),
        Box::new(ReplayEdgeHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let rec = world.run_trial().unwrap();
    assert!(rec.report.ok, "err={:?}", rec.report.error);
    let witness = WitnessArtifact {
        scenario: world.scenario(),
        journal: rec.journal,
        expect: Some(Expect {
            result: rec.report.result_replay,
            error: None,
            host_state: ReplayValue::Null,
            fuel_for_ibc: Some((world.ibc_sha256().to_owned(), rec.report.fuel_spent)),
        }),
    };
    let out = verify_witness_offline(&witness, &ExportOptions::strict())
        .expect("StrictSeq witness replay must handle Promise.race loser, sync error classes, and 0-arg objects");
    assert!(out.result_matched && out.fuel_checked);

    // 2. PseudonymRedactor preserves prefixes/equality on matched secrets and fails closed on unmatched tainted strings.
    let ps = PseudonymRedactor::new("salt", vec!["sk_supersecret12345678".into()]);
    let (a, p1, l1) = ps.transform_str_tainted("sk_supersecret12345678");
    let (b, p2, l2) = ps.transform_str_tainted("sk_supersecret12345678");
    assert!(p1 && p2 && !l1 && !l2);
    assert_eq!(a, b);
    assert!(a.starts_with("sk_") && a != "sk_supersecret12345678");
    let (u, pu, lu) = ps.transform_str_tainted("UNMATCHED_RAW_SECRET");
    assert!(!pu && lu && u == "[REDACTED:TAINTED]");

    // 3. ReplayValue::from_js_strict rejects Date & Error (never collapsing them to Object([])!).
    let mut vm = ibex_vm::Vm::new(ibex_vm::VmConfig::default()).unwrap();
    let mod_opts = ibex_compile::CompileOptions {
        is_script: false,
        return_module_namespace: true,
        ..ibex_compile::CompileOptions::default()
    };
    let d_ibc =
        ibex_compile::compile_source("export default new Date(1700000000000);", &mod_opts).unwrap();
    let d_ns = vm.run_module(d_ibc).unwrap();
    let d_atom = vm.try_intern_atom("default").unwrap();
    let d_val = ibex_vm::object::get_prop_result(&mut vm, d_ns, d_atom, None).unwrap();
    assert!(d_val.is_object());
    assert!(ReplayValue::from_js_strict(&vm, d_val).is_err());

    let e_ibc =
        ibex_compile::compile_source("export default new Error('secret');", &mod_opts).unwrap();
    let e_ns = vm.run_module(e_ibc).unwrap();
    let e_atom = vm.try_intern_atom("default").unwrap();
    let e_val = ibex_vm::object::get_prop_result(&mut vm, e_ns, e_atom, None).unwrap();
    assert!(e_val.is_object());
    assert!(ReplayValue::from_js_strict(&vm, e_val).is_err());
}
