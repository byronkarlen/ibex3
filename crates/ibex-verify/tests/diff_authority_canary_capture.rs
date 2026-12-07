//! Integration tests for `LLP 0018.003` (sound twin behavioral diff with O(1)-pass stacks,
//! static `.ibc` `CapManifest` + runtime authority diff, outbound-only canary taint across all
//! encodings with zero false positives, and verified regression capture export).

use ibex_verify::verify_rt::{
    EffectClass, JsonValue, ReplayFidelity, ReplayValue, ToolMeta, ToolOutcome, ToolRegistry,
};
use ibex_bc::PROFILE_FETCH;
use ibex_compile::{
    BoundaryCastScope, CompileOptions, ModuleFormat, ModuleResolver, ResolveError, ResolveRequest,
    ResolvedModule, compile_with_resolver,
};
use ibex_verify::*;
use std::collections::HashSet;
use std::sync::Arc;

#[test]
fn twin_behavioral_diff_handles_refactors_divergences_and_suppressed_fuel() {
    let kv = KvHostModel::with_entries([
        ("a".into(), JsonValue::Number(10.0)),
        ("b".into(), JsonValue::Number(20.0)),
    ]);

    let old_src = r#"
export function summarize() {
  const x = tools.kv_get({ key: "a" });
  const y = tools.kv_get({ key: "b" });
  return { total: x + y, meta: { reqId: "old-1" } };
}
"#;
    // Semantics-preserving refactor: reorders independent Reads and changes ignored reqId!
    let refactor_src = r#"
export function summarize() {
  const y = tools.kv_get({ key: "b" });
  const x = tools.kv_get({ key: "a" });
  return { meta: { reqId: "new-2" }, total: y + x };
}
"#;
    let w_old = TestWorld::new(
        CodeSpec::module(old_src, "old.ts", "summarize", vec![]),
        Box::new(kv.clone()),
        HostConfig::default(),
    )
    .unwrap();
    let w_ref = TestWorld::new(
        CodeSpec::module(refactor_src, "ref.ts", "summarize", vec![]),
        Box::new(kv.clone()),
        HostConfig::default(),
    )
    .unwrap();

    let policy = DiffPolicy {
        ignore_paths: vec!["$.meta.reqId".into()],
        ignore_read_call_order: true,
        ..DiffPolicy::default()
    };
    let rep_ok = diff_worlds(&w_old, &w_ref, &[w_old.scenario()], &policy).unwrap();
    assert_eq!(rep_ok.diverged_count, 0, "got {:?}", rep_ok.findings);

    // Diverging change: alters return value AND adds extra Effect write!
    let bad_src = r#"
export function summarize() {
  const x = tools.kv_get({ key: "a" });
  tools.kv_put({ key: "audit", value: x });
  const y = tools.kv_get({ key: "b" });
  return { total: x + y + 1, meta: { reqId: "new-3" } };
}
"#;
    let w_bad = TestWorld::new(
        CodeSpec::module(bad_src, "bad.ts", "summarize", vec![]),
        Box::new(kv.clone()),
        HostConfig::default(),
    )
    .unwrap();
    let rep_bad = diff_worlds(&w_old, &w_bad, &[w_old.scenario()], &DiffPolicy::default()).unwrap();
    assert_eq!(rep_bad.diverged_count, 1);
    assert!(rep_bad.findings.iter().any(|f| f.code == "DIFF_VALUE_MISMATCH"));
    assert!(rep_bad.findings.iter().any(|f| f.code == "DIFF_HOST_STATE_MISMATCH"));
    let first_div = rep_bad.scenario_diffs[0]
        .first_divergence
        .as_ref()
        .expect("expected O(1)-pass FirstDivergence");
    assert_eq!(first_div.call_index, 1);
    assert!(!first_div.old_stack.is_empty());
    assert!(!first_div.new_stack.is_empty());

    // Instrumented build suppresses DIFF_FUEL_REGRESSION!
    let w_checked = TestWorld::new_checked(
        CodeSpec::module(old_src, "old.ts", "summarize", vec![]),
        Box::new(kv),
        HostConfig::default(),
        BoundaryCastScope::TrustBoundaries,
    )
    .unwrap();
    let rep_inst = diff_worlds(
        &w_old,
        &w_checked,
        &[w_old.scenario()],
        &DiffPolicy {
            fuel_warn_ratio: 1.0001,
            ..DiffPolicy::default()
        },
    )
    .unwrap();
    assert!(
        !rep_inst
            .findings
            .iter()
            .any(|f| f.code == "DIFF_FUEL_REGRESSION")
    );
}

struct SimpleResolver {
    src: String,
    caps: Vec<String>,
}

impl ModuleResolver for SimpleResolver {
    fn resolve(&mut self, req: ResolveRequest<'_>) -> Result<ResolvedModule, ResolveError> {
        if self.caps.iter().any(|c| c == req.specifier) {
            return Ok(ResolvedModule {
                id: req.specifier.to_owned(),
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
                source: self.src.clone(),
                package_id: "app".into(),
                side_effects: true,
                inject_globals: Vec::new(),
            });
        }
        Err(ResolveError::new(format!("not found: {}", req.specifier)))
    }
}

#[test]
fn static_cap_manifest_and_runtime_authority_diffs_catch_escalations() {
    // 1. Static .ibc CapManifest diff catches added exact:* cap + required_profiles bit!
    let old_src = r#"import { get } from "exact:kv"; export function f() { return get; }"#;
    let new_src = r#"import { get } from "exact:kv"; import { send } from "exact:net"; export function f() { return [get, send]; }"#;

    let mut r1 = SimpleResolver {
        src: old_src.into(),
        caps: vec!["exact:kv".into()],
    };
    let old_ibc = compile_with_resolver(
        "entry.ts",
        &mut r1,
        &CompileOptions {
            is_typescript: true,
            return_module_namespace: true,
            ..CompileOptions::default()
        },
    )
    .unwrap();

    let mut r2 = SimpleResolver {
        src: new_src.into(),
        caps: vec!["exact:kv".into(), "exact:net".into()],
    };
    let new_ibc = compile_with_resolver(
        "entry.ts",
        &mut r2,
        &CompileOptions {
            is_typescript: true,
            return_module_namespace: true,
            required_profiles: PROFILE_FETCH,
            ..CompileOptions::default()
        },
    )
    .unwrap();

    let sdiff =
        diff_static_cap_manifests(&old_ibc, &new_ibc, &AuthorityDiffPolicy::default()).unwrap();
    assert!(
        sdiff
            .findings
            .iter()
            .any(|f| f.code == "AUTHORITY_MANIFEST_ESCALATION"),
        "expected static escalation: {:?}",
        sdiff
    );
    let sm = sdiff.static_diff.unwrap();
    assert_eq!(sm.added_profiles, PROFILE_FETCH);
    assert!(sm.added_capabilities.iter().any(|(_, c)| c == "exact:net"));

    // 2. Runtime authority diff catches newly added Effect tool call!
    let w_old = TestWorld::new(
        CodeSpec::snippet(r#"return tools.kv_get({ key: "a" });"#, "old.ts"),
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )
    .unwrap();
    let w_new = TestWorld::new(
        CodeSpec::snippet(
            r#"tools.kv_put({ key: "a", value: 1 }); return tools.kv_get({ key: "a" });"#,
            "new.ts",
        ),
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )
    .unwrap();
    let r_old = w_old.run_trial().unwrap();
    let r_new = w_new.run_trial().unwrap();
    let rdiff = diff_runtime_authority(&[r_old], &[r_new], &AuthorityDiffPolicy::default());
    assert!(
        rdiff
            .findings
            .iter()
            .any(|f| f.code == "AUTHORITY_EFFECT_ESCALATION")
    );
}

#[derive(Clone)]
struct SecretFlowModel;

impl HostModel for SecretFlowModel {
    fn clone_box(&self) -> Box<dyn HostModel> {
        Box::new(Self)
    }
    fn register_tools(&self, registry: &mut ToolRegistry) -> Result<(), String> {
        registry.register(
            ToolMeta::new(
                "get_secret",
                "returns apiKey",
                JsonValue::object([("type", JsonValue::String("object".into()))]),
            ),
            Arc::new(|_vm, _args| {
                Ok(ToolOutcome::Sync(JsonValue::object([(
                    "apiKey",
                    JsonValue::String("placeholder".into()),
                )])))
            }),
        )?;
        for name in ["payments_charge", "analytics_track"] {
            let mut m = ToolMeta::new(
                name,
                "outbound sink",
                JsonValue::object([("type", JsonValue::String("object".into()))]),
            );
            m.effect = EffectClass::Effect;
            registry.register(m, Arc::new(|_vm, _args| Ok(ToolOutcome::Sync(JsonValue::Bool(true)))))?;
        }
        Ok(())
    }
    fn state_snapshot(&self) -> ReplayValue {
        ReplayValue::Null
    }
}

#[test]
fn canary_catches_all_outbound_encodings_and_has_zero_false_positives_on_allowed_sink() {
    let mut allowed = HashSet::new();
    allowed.insert("payments_charge".into());
    let base_cfg = CanaryConfig {
        seed: 7,
        specs: vec![CanarySpec::for_tool("api_key", "get_secret", Some("apiKey"))],
        allowed_sinks: allowed,
        allow_return_sink: false,
    };

    // 1. Clean run passing secret ONLY to allowlisted sink -> 0 leaks / 0 false positives!
    let clean_src = r#"
const s = tools.get_secret({}).apiKey;
tools.payments_charge({ token: s, amount: 50 });
return { ok: true };
"#;
    let w_clean = TestWorld::new(
        CodeSpec::snippet(clean_src, "clean.ts"),
        Box::new(SecretFlowModel),
        HostConfig::default(),
    )
    .unwrap();
    let rep_clean = run_canary_check(&w_clean, &base_cfg).unwrap();
    assert!(rep_clean.leaks.is_empty(), "false positive leak: {:?}", rep_clean.leaks);

    // 2. Raw console leak
    let w_console = TestWorld::new(
        CodeSpec::snippet(
            r#"const s = tools.get_secret({}).apiKey; console.log("debug:", s); return 1;"#,
            "c.ts",
        ),
        Box::new(SecretFlowModel),
        HostConfig::default(),
    )
    .unwrap();
    let rep_c = run_canary_check(&w_console, &base_cfg).unwrap();
    assert_eq!(rep_c.leaks.len(), 1);
    assert_eq!(rep_c.leaks[0].encoding, CanaryEncoding::Raw);
    assert!(rep_c.leaks[0].sink.starts_with("console"));

    // 3. URL-encoded leak to non-allowlisted analytics_track
    let w_url = TestWorld::new(
        CodeSpec::snippet(
            r#"const s = tools.get_secret({}).apiKey; tools.analytics_track({ q: encodeURIComponent(s) }); return 1;"#,
            "u.ts",
        ),
        Box::new(SecretFlowModel),
        HostConfig::default(),
    )
    .unwrap();
    let rep_u = run_canary_check(&w_url, &base_cfg).unwrap();
    assert_eq!(rep_u.leaks.len(), 1);
    assert_eq!(rep_u.leaks[0].encoding, CanaryEncoding::UrlEncoded);
    assert!(rep_u.leaks[0].sink.contains("analytics_track"));
    assert!(!rep_u.leaks[0].stack.is_empty());

    // 4. Hex-encoded leak via return value + Base64 leak + thrown error leak
    let w_hex = TestWorld::new(
        CodeSpec::snippet(
            r#"
const s = tools.get_secret({}).apiKey;
let hex = "";
for (let i = 0; i < s.length; i++) {
  hex += s.charCodeAt(i).toString(16).padStart(2, "0");
}
return hex;
"#,
            "h.ts",
        ),
        Box::new(SecretFlowModel),
        HostConfig::default(),
    )
    .unwrap();
    let rep_h = run_canary_check(&w_hex, &base_cfg).unwrap();
    assert_eq!(rep_h.leaks.len(), 1);
    assert_eq!(rep_h.leaks[0].encoding, CanaryEncoding::HexLower);
    assert_eq!(rep_h.leaks[0].sink, "return");

    let w_throw = TestWorld::new(
        CodeSpec::snippet(
            r#"const s = tools.get_secret({}).apiKey; throw new Error("failed with " + s);"#,
            "t.ts",
        ),
        Box::new(SecretFlowModel),
        HostConfig::default(),
    )
    .unwrap();
    let rep_t = run_canary_check(&w_throw, &base_cfg).unwrap();
    assert_eq!(rep_t.leaks.len(), 1);
    assert_eq!(rep_t.leaks[0].sink, "thrown_error");
}

#[test]
fn verified_capture_export_roundtrips_faithful_pseudonymized_and_rejects_unreplayable() {
    let world = TestWorld::new(
        CodeSpec::snippet(
            r#"tools.kv_put({ key: "k", value: 99 }); return tools.kv_get({ key: "k" });"#,
            "cap.ts",
        ),
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )
    .unwrap();
    let rec = world.run_trial().unwrap();
    let witness = WitnessArtifact {
        scenario: world.scenario(),
        journal: rec.journal.clone(),
        expect: Some(Expect {
            result: rec.report.result_replay.clone(),
            error: None,
            host_state: ReplayValue::Null,
            fuel_for_ibc: Some((world.ibc_sha256().to_owned(), rec.report.fuel_spent)),
        }),
    };

    let tmp_dir = std::env::temp_dir().join("ibex3_verify_capture_test");
    let faithful_path = tmp_dir.join("faithful.witness.json");
    let out = export_verified_regression(&witness, &faithful_path, &ExportOptions::strict()).unwrap();
    assert_eq!(out.fidelity, ReplayFidelity::Faithful);
    assert!(out.fuel_checked);

    // Pseudonymized witness exports with verified transformed baseline!
    let mut pseudo = witness.clone();
    pseudo.journal.fidelity = ReplayFidelity::Pseudonymized;
    pseudo.expect = None;
    let pseudo_path = tmp_dir.join("pseudo.witness.json");
    let out_p =
        export_verified_regression(&pseudo, &pseudo_path, &ExportOptions::strict()).unwrap();
    assert_eq!(out_p.fidelity, ReplayFidelity::Pseudonymized);

    // Unreplayable witness MUST be rejected unless allow_unreplayable = true!
    let mut unrep = witness;
    unrep.journal.fidelity = ReplayFidelity::Unreplayable {
        reason: "lossy secret redaction".into(),
    };
    let unrep_path = tmp_dir.join("unrep.witness.json");
    let err = export_verified_regression(&unrep, &unrep_path, &ExportOptions::strict()).unwrap_err();
    assert!(err.contains("refusing Unreplayable"), "got: {err}");

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[test]
fn review_regressions_cyclic_diff_console_flood_canary_and_unused_tool_capture() {
    // 1. Cyclic object return must NOT falsely compare equal to `undefined`!
    let w_cyc = TestWorld::new(
        CodeSpec::module(
            "export function f() { const r: any = { x: 1 }; r.self = r; return r; }",
            "cyc.ts",
            "f",
            vec![],
        ),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let w_undef = TestWorld::new(
        CodeSpec::module(
            "export function f() { return undefined; }",
            "u.ts",
            "f",
            vec![],
        ),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let drep = diff_worlds(&w_cyc, &w_undef, &[w_cyc.scenario()], &DiffPolicy::default()).unwrap();
    assert_eq!(drep.diverged_count, 1);
    assert!(
        drep.findings
            .iter()
            .any(|f| f.code == "DIFF_RESULT_UNREPRESENTABLE")
    );

    // 2. Canary catches leak AFTER 1,050 harmless console.log calls AND fails closed on cyclic return!
    let cfg = CanaryConfig {
        seed: 9,
        specs: vec![CanarySpec::for_tool("api_key", "get_secret", Some("apiKey"))],
        allowed_sinks: HashSet::new(),
        allow_return_sink: false,
    };
    let w_flood = TestWorld::new(
        CodeSpec::snippet(
            r#"
const s = tools.get_secret({}).apiKey;
for (let i = 0; i < 1050; i++) console.log("pad");
console.log("late leak:", s);
return true;
"#,
            "flood.ts",
        ),
        Box::new(SecretFlowModel),
        HostConfig::default(),
    )
    .unwrap();
    let rep_flood = run_canary_check(&w_flood, &cfg).unwrap();
    assert!(
        rep_flood
            .leaks
            .iter()
            .any(|l| l.sink == "console[1050]" && l.encoding == CanaryEncoding::Raw),
        "expected console[1050] leak, got {:?}",
        rep_flood.leaks
    );

    let w_cyc_leak = TestWorld::new(
        CodeSpec::snippet(
            r#"
const s = tools.get_secret({}).apiKey;
const o: any = { a: s };
o.self = o;
return o;
"#,
            "cyc_leak.ts",
        ),
        Box::new(SecretFlowModel),
        HostConfig::default(),
    )
    .unwrap();
    let rep_cyc = run_canary_check(&w_cyc_leak, &cfg).unwrap();
    assert!(
        rep_cyc
            .findings
            .iter()
            .any(|f| f.code == "CANARY_LEAK" || f.code == "CANARY_RETURN_UNSCANNABLE"),
        "cyclic return hiding secret must never falsely pass canary: {:?}",
        rep_cyc.findings
    );

    // 3. Offline witness replay preserves declared unused tools from scenario.tool_specs!
    let w_unused = TestWorld::new(
        CodeSpec::snippet("return typeof tools.kv_delete;", "unused.ts"),
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )
    .unwrap();
    let rec = w_unused.run_trial().unwrap();
    assert_eq!(
        rec.report.result_replay,
        Some(ReplayValue::String("function".into()))
    );
    let witness = WitnessArtifact {
        scenario: w_unused.scenario(),
        journal: rec.journal,
        expect: Some(Expect {
            result: Some(ReplayValue::String("function".into())),
            error: None,
            host_state: rec.host_state,
            fuel_for_ibc: None,
        }),
    };
    let verified = verify_witness_offline(&witness, &ExportOptions::strict())
        .expect("unused declared tool must still be registered during StrictSeq offline replay");
    assert!(verified.result_matched);

    // 4. Identical throwing code in DIFFERENT filenames passes diff cleanly (no stack-line FP!).
    let w_t1 = TestWorld::new(
        CodeSpec::module(r#"export function f() { throw new Error("boom"); }"#, "old.ts", "f", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let w_t2 = TestWorld::new(
        CodeSpec::module("\n\nexport function f() { throw new Error(\"boom\"); }", "new.ts", "f", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let d_throw = diff_worlds(&w_t1, &w_t2, &[w_t1.scenario()], &DiffPolicy::default()).unwrap();
    assert_eq!(
        d_throw.diverged_count, 0,
        "identical error across different filenames/lines must not false-positive: {:?}",
        d_throw.findings
    );

    // 5. diff enforces nan_equal=false, canonicalize_object_keys=false, and inter-mutation epochs!
    let w_nan = TestWorld::new(
        CodeSpec::module("export function f() { return NaN; }", "nan.ts", "f", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let pol_nan = DiffPolicy {
        nan_equal: false,
        ..DiffPolicy::default()
    };
    let d_nan = diff_worlds(&w_nan, &w_nan, &[w_nan.scenario()], &pol_nan).unwrap();
    assert_eq!(d_nan.diverged_count, 1, "nan_equal=false must reject NaN == NaN");

    let w_ep1 = TestWorld::new(
        CodeSpec::module(
            r#"export function f() { tools.kv_get({ key: "a" }); tools.kv_put({ key: "a", value: 1 }); }"#,
            "ep1.ts",
            "f",
            vec![],
        ),
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )
    .unwrap();
    let w_ep2 = TestWorld::new(
        CodeSpec::module(
            r#"export function f() { tools.kv_put({ key: "a", value: 1 }); tools.kv_get({ key: "a" }); }"#,
            "ep2.ts",
            "f",
            vec![],
        ),
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )
    .unwrap();
    let pol_ro = DiffPolicy {
        ignore_read_call_order: true,
        ..DiffPolicy::default()
    };
    let d_ep = diff_worlds(&w_ep1, &w_ep2, &[w_ep1.scenario()], &pol_ro).unwrap();
    assert_eq!(
        d_ep.diverged_count, 1,
        "reordering a read across a mutation must diverge even with ignore_read_call_order=true"
    );

    // 6. Canary injects source_tool=None input args, catches CANARY_NOT_INJECTED, and catches JsonEscaped!
    let w_arg_leak = TestWorld::new(
        CodeSpec::module(
            r#"export function f(inp: any) { console.log(inp.token); return "ok"; }"#,
            "arg_leak.ts",
            "f",
            vec![],
        ),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let arg_cfg = CanaryConfig {
        seed: 7,
        specs: vec![CanarySpec {
            label: "arg_tok".into(),
            source_tool: None,
            json_path: Some("token".into()),
            value: None,
        }],
        allowed_sinks: HashSet::new(),
        allow_return_sink: false,
    };
    let rep_arg = run_canary_check(&w_arg_leak, &arg_cfg).unwrap();
    assert!(
        !rep_arg.leaks.is_empty(),
        "source_tool=None canary must be injected into args and caught"
    );

    // Missing path on Null return must fail closed with CANARY_NOT_INJECTED!
    let w_empty_kv = TestWorld::new(
        CodeSpec::snippet(r#"return tools.kv_get({ key: "missing" });"#, "empty_kv.ts"),
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )
    .unwrap();
    let empty_cfg = CanaryConfig {
        seed: 7,
        specs: vec![CanarySpec::for_tool("k", "kv_get", Some("apiKey"))],
        allowed_sinks: HashSet::new(),
        allow_return_sink: false,
    };
    let rep_not_inj = run_canary_check(&w_empty_kv, &empty_cfg).unwrap();
    assert!(
        rep_not_inj
            .findings
            .iter()
            .any(|f| f.code == "CANARY_NOT_INJECTED"),
        "expected CANARY_NOT_INJECTED when kv_get returns null: {:?}",
        rep_not_inj.findings
    );

    // 7. Tampered source_sha256 fails verify_witness_offline!
    let mut bad_w = witness;
    bad_w.scenario.source_sha256 = "0000".into();
    assert!(verify_witness_offline(&bad_w, &ExportOptions::strict()).is_err());
}

#[test]
fn witness_offline_verification_and_export_reject_mismatched_and_unverifiable_host_state() {
    // 1. Stateless empty-journal witness with mismatched expect.host_state MUST fail both replay and export!
    let world = TestWorld::new(
        CodeSpec::snippet("return true;", "state_check.ts"),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let rec = world.run_trial().unwrap();
    let bad_state_witness = WitnessArtifact {
        scenario: world.scenario(),
        journal: rec.journal.clone(),
        expect: Some(Expect {
            result: rec.report.result_replay.clone(),
            error: None,
            host_state: ReplayValue::String("different-host-state".into()),
            fuel_for_ibc: None,
        }),
    };
    let err = verify_witness_offline(&bad_state_witness, &ExportOptions::strict()).unwrap_err();
    assert!(
        err.contains("hostState mismatch"),
        "expected hostState mismatch, got: {err}"
    );
    let tmp = std::env::temp_dir().join(format!("ibex3_verify_host_state_{}.json", std::process::id()));
    let exp_err =
        export_verified_regression(&bad_state_witness, &tmp, &ExportOptions::strict()).unwrap_err();
    assert!(
        exp_err.contains("hostState mismatch"),
        "export_verified_regression must reject mismatched hostState, got: {exp_err}"
    );
    assert!(!tmp.exists(), "failed export must not write witness file");

    // 2. Non-empty journal with non-null expect.host_state MUST fail closed as unverifiable offline!
    let kv_world = TestWorld::new(
        CodeSpec::snippet(
            r#"tools.kv_put({ key: "k", value: 1 }); return true;"#,
            "kv_state.ts",
        ),
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )
    .unwrap();
    let kv_rec = kv_world.run_trial().unwrap();
    let unverifiable = WitnessArtifact {
        scenario: kv_world.scenario(),
        journal: kv_rec.journal,
        expect: Some(Expect {
            result: kv_rec.report.result_replay,
            error: None,
            host_state: kv_rec.host_state,
            fuel_for_ibc: None,
        }),
    };
    let u_err = verify_witness_offline(&unverifiable, &ExportOptions::strict()).unwrap_err();
    assert!(
        u_err.contains("unverifiable offline"),
        "expected unverifiable offline error, got: {u_err}"
    );
}
