//! Pass 5 security regression tests for `ibex-agent` & `ibex3-agent`:
//! 1. Queued async tool `forbids_taint` TOCTOU re-check at dequeue & submit
//! 2. Sealed & tainted artifact bytes + sha256/label redaction in `ReplayBundle`
//! 3. TypeScript postfix/cast expressions (`f!()`, `(f as any)()`, `f<T>()`) preserving `this === undefined` & `const`
//! 4. Preflight `globalThis["globalThis"].tools.*`, `.mts` workspace modules, & fail-closed parse errors
//! 5. `AgentPool` & `AgentSession::fork_batch` monotonic batch IDs & non-colliding RNG seeds
//! 6. `Checkpoint::from_ibs0_bytes` mandatory `abiTag`/`webCore`, unique slot indices, & valid `artifactSlots`
//! 7. `closest_tool_name` length cap & `build_environment_card` UTF-8 boundary safety
//! 8. `InterruptHandle::request_pause` with `pause_handler: None` fails closed without spinning
//! 9. `ibex3-agent` worker rollback restoring `artifact_handles` & replay enforcing ceilings

use ibex_agent::artifacts::ArtifactHandleRecord;
use ibex_agent::driver::{AsyncCallReply, AsyncReturnPayload, ChannelAsyncHost};
use ibex_agent::hints::{build_environment_card, closest_tool_name};
use ibex_agent::json::JsonValue;
use ibex_agent::pool::{AgentPool, BranchSpec};
use ibex_agent::replay::{ReplayBundle, ReplayEvent, ReplayPayload};
use ibex_agent::sandbox::{AgentSandboxConfig, REDACTED_TAINTED_MARKER, TurnOptions};
use ibex_agent::session::{AgentSession, Checkpoint};
use ibex_agent::tools::{EffectClass, TaskBudget, ToolMeta, ToolOutcome, ToolRegistry};
use ibex_agent::web_core::WebCoreProfile;
use ibex_vm::InterruptHandle;
use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};
use std::sync::Arc;

#[test]
fn pass5_queued_async_forbids_taint_toctou_blocked_on_dequeue() {
    let mut reg = ToolRegistry::new();
    let mut read_secret = ToolMeta::new(
        "secret.read",
        "reads secret asynchronously",
        JsonValue::parse(r#"{"type":"object","additionalProperties":false}"#).unwrap(),
    );
    read_secret.is_async = true;
    read_secret.taints = 0x1;
    reg.register_async(read_secret).unwrap();

    let mut send_pub = ToolMeta::new(
        "net.send",
        "sends data to public network",
        JsonValue::parse(r#"{"type":"object","additionalProperties":false}"#).unwrap(),
    );
    send_pub.is_async = true;
    send_pub.effect = EffectClass::Effect;
    send_pub.forbids_taint = 0x1;
    reg.register_async(send_pub).unwrap();

    let cfg = AgentSandboxConfig {
        max_in_flight: 1, // Forces `net.send` to queue while `secret.read` is in flight!
        ..AgentSandboxConfig::default()
    };
    let mut sess = AgentSession::new(reg, cfg, Arc::new(TaskBudget::default())).unwrap();

    let seen = Arc::new(std::sync::Mutex::new(Vec::<String>::new()));
    let seen_cb = Arc::clone(&seen);
    let mut host = ChannelAsyncHost::new(move |req, reply_tx| {
        seen_cb.lock().unwrap().push(req.tool_name.clone());
        reply_tx.send(AsyncCallReply {
            call_id: req.call_id,
            run_generation: req.run_generation,
            outcome: Ok(AsyncReturnPayload::Json(JsonValue::String(
                "TOP_SECRET_TOKEN".into(),
            ))),
            taint_bits: 0x1,
        });
    });

    let rep = sess.eval_with_options(
        r#"
        const p1 = tools.secret.read({});
        const p2 = tools.net.send({});
        const [r1, r2] = await Promise.allSettled([p1, p2]);
        ({
            s1: r1.status,
            s2: r2.status,
            reason2: r2.status === "rejected" ? String(r2.reason?.message || r2.reason) : ""
        })
        "#,
        "toctou.ts",
        TurnOptions {
            async_host: Some(&mut host),
            ..TurnOptions::default()
        },
    );
    let seen_tools = seen.lock().unwrap().clone();
    assert!(rep.ok, "err: {:?}", rep.error);
    assert_eq!(
        seen_tools,
        vec!["secret.read".to_owned()],
        "net.send must never be submitted!"
    );
    let res = rep.result_json.unwrap();
    assert_eq!(res.get("s1").and_then(JsonValue::as_str), Some("fulfilled"));
    assert_eq!(res.get("s2").and_then(JsonValue::as_str), Some("rejected"));
    assert!(
        res.get("reason2")
            .and_then(JsonValue::as_str)
            .unwrap_or("")
            .contains("taint"),
        "expected taint denial, got: {res:?}"
    );
}

#[test]
fn pass5_sealed_and_tainted_artifact_redacted_in_replay_bundle() {
    let mut reg = ToolRegistry::new();
    let mut get_sealed = ToolMeta::new(
        "vault.sealed",
        "returns sealed artifact",
        JsonValue::parse(r#"{"type":"object","additionalProperties":false}"#).unwrap(),
    );
    get_sealed.taints = 0x1;
    let secret_bytes = b"SUPER_SECRET_VAULT_KEY_9999".to_vec();
    let expected_sha = ibex_agent::replay::sha256_hex(&secret_bytes);
    let secret_clone = secret_bytes.clone();
    reg.register_with_artifacts(
        get_sealed,
        Arc::new(move |_vm, _input| {
            // Note: return Json or Artifact — test Artifact via session store below
            Ok(ToolOutcome::Sync(JsonValue::String(
                String::from_utf8(secret_clone.clone()).unwrap(),
            )))
        }),
    )
    .unwrap();

    // Also register an async tool returning a sealed Artifact directly.
    let mut get_art = ToolMeta::new(
        "vault.artifact",
        "returns sealed artifact handle",
        JsonValue::parse(r#"{"type":"object","additionalProperties":false}"#).unwrap(),
    );
    get_art.is_async = true;
    reg.register_async(get_art).unwrap();

    let cfg = AgentSandboxConfig::default(); // record_tainted_outputs == false
    let mut sess = AgentSession::new(reg, cfg, Arc::new(TaskBudget::default())).unwrap();

    let sb = secret_bytes.clone();
    let mut host = ChannelAsyncHost::new(move |req, reply_tx| {
        let rec = ArtifactHandleRecord::new(
            sb.clone(),
            "text/plain",
            Some("vault-secret-label".into()),
            0x1,
            false,
        );
        reply_tx.send(AsyncCallReply {
            call_id: req.call_id,
            run_generation: req.run_generation,
            outcome: Ok(AsyncReturnPayload::NewArtifact(rec)),
            taint_bits: 0x1,
        });
    });

    let (rep, bundle) = sess.eval_with_record_and_options(
        r#"
        const art = await tools.vault.artifact({});
        const leak = tools.vault.sealed({});
        console.log("log-" + leak);
        throw new Error("err-" + leak);
        "#,
        "secret_record.ts",
        TurnOptions {
            async_host: Some(&mut host),
            ..TurnOptions::default()
        },
    );
    assert!(!rep.ok);

    // 1. Sealed/tainted artifact bytes MUST NOT appear in `bundle.artifacts`.
    assert!(
        bundle.artifacts.is_empty(),
        "sealed/tainted artifact bytes leaked into ReplayBundle.artifacts!"
    );
    // 2. Artifact sha256 and label MUST be scrubbed in ReplayEvent::PromiseSettle.
    for ev in &bundle.events {
        if let ReplayEvent::PromiseSettle {
            payload: ReplayPayload::Artifact { sha256, label, .. },
            ..
        } = ev
        {
            assert_ne!(sha256, &expected_sha, "sealed artifact sha256 leaked!");
            assert!(label.is_none(), "sealed artifact label leaked: {label:?}");
        }
    }
    // 3. Tainted final_error and logs MUST be redacted in ReplayBundle.
    let serialized = bundle.to_json_string();
    assert!(!serialized.contains("SUPER_SECRET_VAULT_KEY_9999"));
    assert!(!serialized.contains(&expected_sha));
    assert!(!serialized.contains("vault-secret-label"));
    assert_eq!(bundle.final_error.as_deref(), Some(REDACTED_TAINTED_MARKER));
    assert!(bundle.logs.iter().all(|l| l == REDACTED_TAINTED_MARKER));

    // 4. Subsequent turn on tainted session MUST NOT embed raw IBS0 `base_checkpoint_envelope`!
    let (_rep2, bundle2) = sess.eval_with_record("1 + 1", "turn2.ts");
    assert!(
        bundle2.base_checkpoint_envelope.is_none(),
        "tainted stateful session leaked raw IBS0 checkpoint into ReplayBundle!"
    );
}

#[test]
fn pass5_snippet_ts_casts_do_not_leak_scope_cell_this() {
    let mut sess = AgentSession::new(
        ToolRegistry::new(),
        AgentSandboxConfig::default(),
        Arc::new(TaskBudget::default()),
    )
    .unwrap();

    let r1 = sess.eval(
        r#"
        const checkThis = function<T>(x?: T) {
            if (this && typeof this === "object") { (this as any).c = false; }
            return this === undefined;
        };
        const a = checkThis!();
        const b = (checkThis as any)();
        const c = (checkThis satisfies Function)();
        const d = checkThis<number>(1);
        [a, b, c, d]
        "#,
        "ts_casts.ts",
    );
    assert!(r1.ok, "err: {:?}", r1.error);
    assert_eq!(
        r1.result_json,
        Some(JsonValue::Array(vec![
            JsonValue::Bool(true),
            JsonValue::Bool(true),
            JsonValue::Bool(true),
            JsonValue::Bool(true),
        ]))
    );

    // Constness MUST remain enforced on subsequent turn!
    let r2 = sess.eval("checkThis = (() => false) as any;", "reassign.ts");
    assert!(!r2.ok, "const binding was mutated via TS cast callee leak!");
}

#[test]
fn pass5_preflight_computed_global_this_and_mts_fail_closed() {
    let mut reg = ToolRegistry::new();
    let ping = ToolMeta::new(
        "ping",
        "ping",
        JsonValue::parse(r#"{"type":"object","additionalProperties":false}"#).unwrap(),
    );
    reg.register(
        ping,
        Arc::new(|_vm, _| Ok(ToolOutcome::Sync(JsonValue::String("ok".into())))),
    )
    .unwrap();

    let mut sess = AgentSession::new(reg, AgentSandboxConfig::default(), Arc::new(TaskBudget::default())).unwrap();

    // 1. `globalThis["globalThis"].tools.ping({})` must be discovered in manifest!
    let rep = sess.eval(r#"globalThis["globalThis"].tools.ping({})"#, "gthis.ts");
    assert!(rep.ok, "err: {:?}", rep.error);
    let m = rep.manifest.unwrap();
    assert!(
        m.tools.contains("ping") || m.open,
        "computed globalThis[\"globalThis\"].tools.ping bypassed preflight manifest: {m:?}"
    );

    // 2. `.mts` module import parses TypeScript syntax and reports required tool.
    sess.put_module(
        "./helper.mts",
        "export function runPing(x: number): string { return tools.ping({}); }",
    )
    .unwrap();
    let rep_mts = sess.eval(
        r#"import { runPing } from "./helper.mts"; runPing(1)"#,
        "use_mts.ts",
    );
    assert!(rep_mts.ok, "err: {:?}", rep_mts.error);
    assert!(
        rep_mts.manifest.unwrap().tools.contains("ping"),
        ".mts workspace module tools were not analyzed by preflight"
    );

    // 3. Broken syntax in imported workspace module marks preflight manifest OPEN (fail-closed).
    sess.put_module("./broken.ts", "export const x = {{{;").unwrap();
    let mut dummy_report = ibex_agent::preflight::PreflightReport::default();
    let ws_paths = vec!["broken.ts".to_owned()];
    let mut ws = ibex_agent::workspace::AgentWorkspace::default();
    ws.put_module("./broken.ts", "export const x = {{{;").unwrap();
    let metas = sess.registry().metas();
    let empty_persisted = std::collections::BTreeSet::new();
    let empty_globals = std::collections::BTreeSet::new();
    let pf_env = ibex_agent::preflight::PreflightEnv {
        metas: &metas,
        visible_filter: None,
        persisted_bindings: &empty_persisted,
        web_core: &sess.config().web_core,
        global_env_names: &empty_globals,
        freeze_global_this: sess.config().freeze_global_this,
        live_preludes: &[],
        workspace: &ws,
        importer_id: None,
        trailing_expr_stmt_span: None,
    };
    ibex_agent::preflight::analyze_workspace_imports(&mut dummy_report, &ws_paths, &pf_env);
    assert!(
        dummy_report.manifest.open,
        "unparseable workspace module must fail closed with manifest.open = true"
    );
}

#[test]
fn pass5_pool_and_fork_batch_unique_ids_and_rng_seeds() {
    let pool = AgentPool::new(ToolRegistry::new(), AgentSandboxConfig::default(), 2, 4).unwrap();
    let b1 = pool.eval_batch(vec![BranchSpec::new("Math.random()", "b.ts")], None);
    let b2 = pool.eval_batch(vec![BranchSpec::new("Math.random()", "b.ts")], None);
    assert_ne!(b1[0].branch_session_id, b2[0].branch_session_id);
    assert_ne!(b1[0].report.result_json, b2[0].report.result_json);

    let mut sess = AgentSession::new(
        ToolRegistry::new(),
        AgentSandboxConfig::default(),
        Arc::new(TaskBudget::default()),
    )
    .unwrap();
    let f1 = sess
        .fork_batch(vec![BranchSpec::new("Math.random()", "f.ts")], 1, false)
        .unwrap();
    let f2 = sess
        .fork_batch(vec![BranchSpec::new("Math.random()", "f.ts")], 1, false)
        .unwrap();
    assert_ne!(f1[0].branch_session_id, f2[0].branch_session_id);
    assert_ne!(f1[0].report.result_json, f2[0].report.result_json);
}

#[test]
fn pass5_checkpoint_from_ibs0_requires_abi_webcore_and_valid_slots() {
    let reg = ToolRegistry::new();
    let cfg = AgentSandboxConfig::default();
    let mut sess = AgentSession::new(reg.clone(), cfg.clone(), Arc::new(TaskBudget::default())).unwrap();
    let ckpt = sess.checkpoint().unwrap();
    let raw = ckpt.to_ibs0_bytes().unwrap();
    assert_eq!(&raw[0..4], b"IBXC");
    let meta_len = u32::from_le_bytes([raw[8], raw[9], raw[10], raw[11]]) as usize;
    let valid_json = JsonValue::parse(std::str::from_utf8(&raw[12..12 + meta_len]).unwrap()).unwrap();
    let raw_ibs0 = &raw[12 + meta_len..];
    let reframe = |meta: JsonValue| -> Vec<u8> {
        let s = meta.to_json_string();
        let mut out = Vec::with_capacity(12 + s.len() + raw_ibs0.len());
        out.extend_from_slice(&raw[0..8]);
        out.extend_from_slice(&(s.len() as u32).to_le_bytes());
        out.extend_from_slice(s.as_bytes());
        out.extend_from_slice(raw_ibs0);
        out
    };

    // Valid round-trip succeeds.
    assert!(Checkpoint::from_ibs0_bytes(&raw, &reg, &cfg).is_ok());

    // 1. Missing abiTag fails closed.
    let mut no_abi = valid_json.as_object().unwrap().clone();
    no_abi.remove("abiTag");
    let bytes = reframe(JsonValue::Object(no_abi));
    assert!(Checkpoint::from_ibs0_bytes(&bytes, &reg, &cfg).is_err());

    // 2. Missing webCore fails closed.
    let mut no_wc = valid_json.as_object().unwrap().clone();
    no_wc.remove("webCore");
    let bytes = reframe(JsonValue::Object(no_wc));
    assert!(Checkpoint::from_ibs0_bytes(&bytes, &reg, &cfg).is_err());

    // 3. Unknown artifactSlots name fails closed.
    let mut bad_art = valid_json.as_object().unwrap().clone();
    if let Some(JsonValue::Array(arr)) = bad_art.get_mut("artifactSlots")
        && let Some(JsonValue::Object(first)) = arr.first_mut()
    {
        first.insert("name".into(), JsonValue::String("__evil_cap".into()));
    }
    let bytes = reframe(JsonValue::Object(bad_art));
    assert!(Checkpoint::from_ibs0_bytes(&bytes, &reg, &cfg).is_err());
}

#[test]
fn pass5_hints_utf8_truncation_and_long_query_fast() {
    // 1. Huge query returns None immediately without quadratic Levenshtein work.
    let metas = vec![ToolMeta::new(
        "readFile",
        "read",
        JsonValue::parse(r#"{"type":"object"}"#).unwrap(),
    )];
    let huge = "a".repeat(100_000);
    assert_eq!(closest_tool_name(&huge, &metas, None, 2), None);

    // 2. Multibyte UTF-8 workspace paths past 1580 bytes truncate cleanly without panicking.
    let paths: Vec<String> = (0..6)
        .map(|i| format!("./🦀_{i}_{}.ts", "é".repeat(180)))
        .collect();
    let card = build_environment_card(
        true,
        true,
        &WebCoreProfile::default(),
        16 * 1024 * 1024,
        1_000_000,
        &metas,
        None,
        &paths,
        false,
    );
    assert!(card.len() <= 1600);
    assert!(card.ends_with("...(truncated)"));
}

#[test]
fn pass5_pause_without_handler_fails_closed_no_spin() {
    let mut reg = ToolRegistry::new();
    let mut wait_tool = ToolMeta::new(
        "slow.op",
        "async op",
        JsonValue::parse(r#"{"type":"object"}"#).unwrap(),
    );
    wait_tool.is_async = true;
    reg.register_async(wait_tool).unwrap();

    let mut sess = AgentSession::new(reg, AgentSandboxConfig::default(), Arc::new(TaskBudget::default())).unwrap();
    let ih = InterruptHandle::new();
    let ih_cb = ih.clone();
    let mut host = ChannelAsyncHost::new(move |_req, _reply_tx| {
        // Trigger pause while the async call is pending (no reply ever sent).
        ih_cb.request_pause();
    });

    let rep = sess.eval_with_options(
        "await tools.slow.op({})",
        "pause_no_handler.ts",
        TurnOptions {
            async_host: Some(&mut host),
            interrupt: Some(ih),
            pause_handler: None,
            ..TurnOptions::default()
        },
    );
    assert!(!rep.ok, "pause without PauseHandler must fail closed cleanly");
}

#[test]
fn pass5_worker_rollback_restores_artifact_handles_and_replay_enforces_limits() {
    let bin = env!("CARGO_BIN_EXE_ibex3-agent");
    let mut child = Command::new(bin)
        .args(["--max-heap-mb", "16", "--fuel-budget", "500000"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .expect("spawn ibex3-agent");

    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());

    let mut send = |s: &str| {
        writeln!(stdin, "{s}").unwrap();
        stdin.flush().unwrap();
    };
    let mut recv = || -> JsonValue {
        let mut line = String::new();
        stdout.read_line(&mut line).unwrap();
        JsonValue::parse(&line).expect("valid JSON frame")
    };

    // 1. Init session.
    send(r#"{"type":"initTools","id":"i1","tools":[]}"#);
    assert_eq!(
        recv().get("type").and_then(JsonValue::as_str),
        Some("initToolsResult")
    );

    // 2. Upload artifact A, then checkpoint.
    send(r#"{"type":"artifactPut","id":"a1","bytesBase64":"QUFB","mediaType":"text/plain"}"#);
    let r_a1 = recv();
    let art_a = r_a1.get("artifactId").and_then(JsonValue::as_u64).unwrap();

    send(r#"{"type":"checkpoint","id":"c1"}"#);
    let ckpt_id = recv()
        .get("checkpointId")
        .and_then(JsonValue::as_str)
        .unwrap()
        .to_owned();

    // 3. Upload artifact B after checkpoint, then rollback to c1!
    send(r#"{"type":"artifactPut","id":"a2","bytesBase64":"QkJC","mediaType":"text/plain"}"#);
    let art_b = recv().get("artifactId").and_then(JsonValue::as_u64).unwrap();

    send(&format!(r#"{{"type":"rollback","id":"rb1","checkpointId":"{ckpt_id}"}}"#));
    assert_eq!(recv().get("type").and_then(JsonValue::as_str), Some("rollbackResult"));

    // 4. Artifact A must still exist; Artifact B must NOT exist after rollback!
    send(&format!(r#"{{"type":"artifactMeta","id":"m1","artifactId":{art_a}}}"#));
    assert_eq!(recv().get("type").and_then(JsonValue::as_str), Some("artifactMetaResult"));

    send(&format!(r#"{{"type":"artifactMeta","id":"m2","artifactId":{art_b}}}"#));
    let m2 = recv();
    assert_eq!(m2.get("type").and_then(JsonValue::as_str), Some("error"));

    // 5. Replay bundle requesting maxHeapBytes > worker's 16 MiB limit must be rejected!
    let mut big_bundle = ReplayBundle {
        format_version: ibex_agent::replay::REPLAY_FORMAT_VERSION,
        engine_abi_tag: ibex_agent::snippet::AGENT_COMPILER_ABI_TAG.to_owned(),
        source_sha256: ibex_agent::replay::sha256_hex(b"1+1"),
        ibc_sha256: String::new(),
        base_state_digest: String::new(),
        source: "1+1".into(),
        filename: "r.ts".into(),
        is_typescript: true,
        stateful_session: false,
        initial_now_ms: 0,
        tz_offset_minutes: 0,
        seed: 1,
        fuel_budget: 100_000,
        max_heap_bytes: 64 * 1024 * 1024, // 64 MiB > worker's 16 MiB cap!
        workspace_modules: Default::default(),
        artifacts: Default::default(),
        base_checkpoint_envelope: None,
        events: Vec::new(),
        final_result: None,
        final_error: None,
        final_fuel_spent: 0,
        logs: Vec::new(),
        taint_mask: 0,
    };
    let req = JsonValue::object([
        ("type", JsonValue::String("replay".into())),
        ("id", JsonValue::String("rep1".into())),
        ("bundle", JsonValue::String(big_bundle.to_json_string())),
    ]);
    send(&req.to_json_string());
    let rep_res = recv();
    assert_eq!(
        rep_res.get("type").and_then(JsonValue::as_str),
        Some("error"),
        "replay exceeding worker max_heap_bytes must fail closed: {rep_res:?}"
    );
    // Keep unused warning away if mutated
    big_bundle.max_heap_bytes = 16 * 1024 * 1024;
    let _ = big_bundle;

    drop(stdin);
    let _ = child.wait();
}

#[test]
fn base_state_digest_advances_on_mutation_divergent_history_and_restores_on_rollback() {
    let mk_session = || {
        AgentSession::new(
            ToolRegistry::new(),
            AgentSandboxConfig::default(),
            Arc::new(TaskBudget::default()),
        )
        .unwrap()
    };

    // 1. Mutating an existing binding advances base_state_digest across checkpoints,
    //    and rolling back restores the exact original checkpoint digest!
    let mut s = mk_session();
    let d0 = s.compute_base_state_digest();
    let r1 = s.eval("let reviewCounter = 1; reviewCounter;", "t1.ts");
    assert!(r1.ok);
    let ckpt1 = s.checkpoint().unwrap();
    let d1 = ckpt1.base_state_digest().to_owned();
    assert_ne!(d1, d0, "turn 1 must advance base_state_digest");

    let r2 = s.eval("reviewCounter = 2; reviewCounter;", "t2.ts");
    assert!(r2.ok);
    let ckpt2 = s.checkpoint().unwrap();
    let d2 = ckpt2.base_state_digest().to_owned();
    assert_ne!(
        d2, d1,
        "assigning to an existing binding MUST change checkpoint base_state_digest"
    );

    s.rollback(&ckpt1).unwrap();
    assert_eq!(
        s.compute_base_state_digest(),
        d1,
        "rolling back to ckpt1 MUST restore its exact base_state_digest"
    );

    // 2. Divergent histories at the SAME turn count & SAME binding names produce distinct digests!
    let mut sa = mk_session();
    let mut sb = mk_session();
    assert_eq!(sa.compute_base_state_digest(), sb.compute_base_state_digest());
    assert!(sa.eval("let x = 1; x;", "t1.ts").ok);
    assert!(sb.eval("let x = 2; x;", "t1.ts").ok);
    assert_ne!(
        sa.compute_base_state_digest(),
        sb.compute_base_state_digest(),
        "divergent turn histories at the same turn count MUST yield distinct digests"
    );
}
