//! Comprehensive integration & adversarial test suite covering all four accepted
//! `LLP 0017` sub-RFCs (`0017.000`, `0017.001`, `0017.002`, `0017.003`).

use ibex_agent::{
    AgentError, AgentSandboxConfig, AgentSession, ArtifactHandleRecord, Checkpoint,
    DivergencePolicy, EffectClass, EffectLedgerEntry, EffectReceiptStatus, EffectSink,
    ImportBlobAuthority, ImportHostAuthority, JsonValue, PreludeModule, RedactionPolicy,
    ResumeOptions, TaskBudget, ToolMeta, ToolOutcome, ToolRegistry, TurnOptions,
    replay_bundle_offline,
};
use std::collections::BTreeMap;
use std::io::Write;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

fn obj_schema(props: &[(&str, &str)], req: &[&str], closed: bool) -> JsonValue {
    let mut pmap = BTreeMap::new();
    for &(k, ty) in props {
        pmap.insert(
            k.to_owned(),
            JsonValue::object([("type", JsonValue::String(ty.to_owned()))]),
        );
    }
    let mut top = BTreeMap::new();
    top.insert("type".into(), JsonValue::String("object".into()));
    top.insert("properties".into(), JsonValue::Object(pmap));
    if !req.is_empty() {
        top.insert(
            "required".into(),
            JsonValue::Array(req.iter().map(|s| JsonValue::String((*s).to_owned())).collect()),
        );
    }
    if closed {
        top.insert("additionalProperties".into(), JsonValue::Bool(false));
    }
    JsonValue::Object(top)
}

fn tool_meta(name: &str, desc: &str, effect: EffectClass, input_schema: JsonValue) -> ToolMeta {
    let mut m = ToolMeta::new(name, desc, input_schema);
    m.effect = effect;
    m
}

#[test]
fn llp_0017_000_monotonic_turn_epoch_and_multi_attempt_resume() {
    #[derive(Default)]
    struct SinkRec {
        intents: Mutex<Vec<EffectLedgerEntry>>,
    }
    impl EffectSink for SinkRec {
        fn record_intent(&self, entry: &EffectLedgerEntry) {
            self.intents.lock().unwrap().push(entry.clone());
        }
        fn record_outcome(&self, _call_seq: u64, _status: &EffectReceiptStatus) {}
    }

    let sink = Arc::new(SinkRec::default());
    let calls = Arc::new(AtomicUsize::new(0));
    let c_clone = Arc::clone(&calls);

    let mut reg = ToolRegistry::new();
    reg.register(
        tool_meta(
            "counter.inc",
            "increment counter",
            EffectClass::Effect,
            obj_schema(&[("step", "number")], &["step"], true),
        ),
        Arc::new(move |_vm, args| {
            let n = c_clone.fetch_add(1, Ordering::SeqCst) + 1;
            let step = args.get("step").and_then(JsonValue::as_f64).unwrap_or(1.0);
            Ok(ToolOutcome::Sync(JsonValue::object([
                ("callNo", JsonValue::Number(n as f64)),
                ("step", JsonValue::Number(step)),
            ])))
        }),
    )
    .unwrap();

    let cfg = AgentSandboxConfig {
        session_id: "sess-monotonic-test".into(),
        effect_sink: Some(sink.clone()),
        ..AgentSandboxConfig::default()
    };
    let mut sess = AgentSession::new(reg.clone(), cfg.clone(), Arc::new(TaskBudget::default())).unwrap();

    // 1. Consecutive stateful turns calling identical args MUST mint distinct idempotencyKeys!
    let r1 = sess.eval("tools.counter.inc({ step: 1 })", "t1.ts");
    let r2 = sess.eval("tools.counter.inc({ step: 1 })", "t2.ts");
    assert!(r1.ok && r2.ok);
    let intents = sink.intents.lock().unwrap().clone();
    assert_eq!(intents.len(), 2);
    assert_ne!(
        intents[0].idempotency_key, intents[1].idempotency_key,
        "consecutive stateful turns MUST NOT collide on idempotencyKey!"
    );
    assert!(sess.turn_epoch() >= 2);

    // 2. Multi-attempt repair-and-resume preserves cumulative committed receipts!
    calls.store(0, Ordering::SeqCst);
    let pre = sess.checkpoint().unwrap();
    let fail1 = sess.eval(
        "const a = tools.counter.inc({ step: 10 }); throw new Error('boom1');",
        "attempt1.ts",
    );
    assert!(!fail1.ok);
    assert_eq!(calls.load(Ordering::SeqCst), 1);
    assert_eq!(fail1.effect_ledger.entries.len(), 1);

    // Attempt 2: roll back to `pre`, resume with fail1's ledger, commit step 20, then fail again!
    sess.rollback(&pre).unwrap();
    let fail2 = sess
        .eval_resuming(
            "const a = tools.counter.inc({ step: 10 }); const b = tools.counter.inc({ step: 20 }); throw new Error('boom2');",
            "attempt2.ts",
            ResumeOptions {
                ledger: fail1.effect_ledger.clone(),
                replay_reads: false,
                divergence_policy: DivergencePolicy::FailOnOrphanedCommitted,
            },
            TurnOptions::default(),
        )
        .unwrap();
    assert!(!fail2.ok);
    // Step 10 replayed (0 duplicate calls!), Step 20 ran live (total = 2)!
    assert_eq!(calls.load(Ordering::SeqCst), 2);
    // CRITICAL: fail2.effect_ledger MUST retain BOTH step 10 AND step 20!
    assert_eq!(
        fail2.effect_ledger.entries.len(),
        2,
        "replayed committed receipt must be retained in effect_ledger for multi-attempt repair!"
    );

    // Attempt 3: roll back to `pre`, resume with fail2's ledger -> BOTH step 10 & 20 replay, step 30 runs live!
    sess.rollback(&pre).unwrap();
    let ok3 = sess
        .eval_resuming(
            "const a = tools.counter.inc({ step: 10 }); const b = tools.counter.inc({ step: 20 }); const c = tools.counter.inc({ step: 30 }); return { a, b, c };",
            "attempt3.ts",
            ResumeOptions {
                ledger: fail2.effect_ledger.clone(),
                replay_reads: false,
                divergence_policy: DivergencePolicy::FailOnOrphanedCommitted,
            },
            TurnOptions::default(),
        )
        .unwrap();
    assert!(ok3.ok, "err: {:?}", ok3.error);
    assert_eq!(calls.load(Ordering::SeqCst), 3, "only step 30 should execute live on attempt 3");

    // 3. Mismatched `base_state_digest` fails closed!
    let mut bad_ledger = fail2.effect_ledger;
    bad_ledger.base_state_digest = "0000deadbeef".into();
    let mismatch = sess.eval_resuming(
        "return 1;",
        "bad_base.ts",
        ResumeOptions {
            ledger: bad_ledger,
            replay_reads: false,
            divergence_policy: DivergencePolicy::FailOnOrphanedCommitted,
        },
        TurnOptions::default(),
    );
    assert!(matches!(mismatch, Err(AgentError::ReplayDiverged(_))));
}

#[test]
fn llp_0017_000_ibxc_v2_artifact_topology_host_authority_and_cross_order_rollback() {
    let mut reg_a = ToolRegistry::new();
    reg_a
        .register(
            tool_meta("alpha", "returns alpha", EffectClass::Read, obj_schema(&[], &[], false)),
            Arc::new(|_vm, _| Ok(ToolOutcome::Sync(JsonValue::String("ALPHA".into())))),
        )
        .unwrap();
    reg_a
        .register(
            tool_meta("beta", "returns beta", EffectClass::Read, obj_schema(&[], &[], false)),
            Arc::new(|_vm, _| Ok(ToolOutcome::Sync(JsonValue::String("BETA".into())))),
        )
        .unwrap();

    let cfg = AgentSandboxConfig::default();
    let sess_a = AgentSession::new(reg_a.clone(), cfg.clone(), Arc::new(TaskBudget::default())).unwrap();

    // Put 3 artifacts: slot 0 closed (vacant fence!), slot 1 & 2 share IDENTICAL bytes with
    // different `guest_readable` flags!
    let shared_bytes = b"identical-secret-payload".to_vec();
    let h0_closed = sess_a
        .put_artifact(ArtifactHandleRecord::new(
            b"closed-slot".to_vec(),
            "text/plain",
            None,
            0,
            true,
        ))
        .unwrap();
    let h1_open = sess_a
        .put_artifact(ArtifactHandleRecord::new(
            shared_bytes.clone(),
            "text/plain",
            Some("open".into()),
            0x0,
            true,
        ))
        .unwrap();
    let h2_sealed = sess_a
        .put_artifact(ArtifactHandleRecord::new(
            shared_bytes.clone(),
            "text/plain",
            Some("sealed".into()),
            0x4,
            false,
        ))
        .unwrap();

    // Register a helper tool returning handles by index so guest JS holds all 3 handles!
    let mut reg_art = reg_a.clone();
    let handles = Arc::new(vec![h0_closed, h1_open, h2_sealed]);
    let h_clone = Arc::clone(&handles);
    reg_art
        .register(
            tool_meta(
                "getHandle",
                "return handle",
                EffectClass::Read,
                obj_schema(&[("idx", "number")], &["idx"], true),
            ),
            Arc::new(move |_vm, args| {
                let idx = args.get("idx").and_then(JsonValue::as_u64).unwrap_or(0) as usize;
                Ok(ToolOutcome::Artifact(h_clone[idx]))
            }),
        )
        .unwrap();

    // Recreate sess_a with reg_art and put the 3 artifacts in order:
    let mut sess_a = AgentSession::new(reg_art.clone(), cfg.clone(), Arc::new(TaskBudget::default())).unwrap();
    let a0 = sess_a
        .put_artifact(ArtifactHandleRecord::new(
            b"closed-slot".to_vec(),
            "text/plain",
            None,
            0,
            true,
        ))
        .unwrap();
    let a1 = sess_a
        .put_artifact(ArtifactHandleRecord::new(
            shared_bytes.clone(),
            "text/plain",
            Some("open".into()),
            0x0,
            true,
        ))
        .unwrap();
    let a2 = sess_a
        .put_artifact(ArtifactHandleRecord::new(
            shared_bytes.clone(),
            "text/plain",
            Some("sealed".into()),
            0x4,
            false,
        ))
        .unwrap();
    assert_eq!((a0.id, a1.id, a2.id), (0, 1, 2));

    let r_grab = sess_a.eval(
        "const h0 = tools.getHandle({ idx: 0 }); const h1 = tools.getHandle({ idx: 1 }); const h2 = tools.getHandle({ idx: 2 }); return true;",
        "grab.ts",
    );
    assert!(r_grab.ok, "err: {:?}", r_grab.error);
    // Close slot 0 BEFORE checkpointing -> creates a vacant slot with bumped generation!
    assert!(sess_a.artifact_store().lock().unwrap().close(a0).is_some());

    let ckpt = sess_a.checkpoint().unwrap();
    let env_bytes = ckpt.to_ibs0_bytes().unwrap();
    assert_eq!(&env_bytes[0..4], b"IBXC", "must emit binary IBXC v2 framing");
    assert_eq!(u32::from_le_bytes([env_bytes[4], env_bytes[5], env_bytes[6], env_bytes[7]]), 2);

    // 1. Importing WITHOUT host blobs MUST fail closed!
    assert!(matches!(
        Checkpoint::from_ibs0_bytes(&env_bytes, &reg_art, &cfg),
        Err(AgentError::Snapshot(_))
    ));

    // 2. Importing WITH explicit host blob authority & session floors!
    let sha = ibex_agent::sha256_hex(&shared_bytes);
    let mut blobs = BTreeMap::new();
    blobs.insert(
        sha.clone(),
        ImportBlobAuthority {
            bytes: Arc::from(shared_bytes.as_slice()),
            min_taint_mask: 0x10,
            allow_guest_read: true,
        },
    );
    let imported = Checkpoint::from_ibs0_bytes_with_blobs(
        &env_bytes,
        &reg_art,
        &cfg,
        &blobs,
        ImportHostAuthority {
            min_taint_mask: 0x20,
            min_turn_epoch: 50,
        },
    )
    .unwrap();
    assert_eq!(imported.taint_mask() & 0x20, 0x20);
    assert!(imported.turn_epoch() >= 50);

    // 3. Cross-session `rollback()` into a session whose tools were registered in REVERSED order!
    let mut reg_rev = ToolRegistry::new();
    reg_rev
        .register(
            tool_meta("beta", "returns beta", EffectClass::Read, obj_schema(&[], &[], false)),
            Arc::new(|_vm, _| Ok(ToolOutcome::Sync(JsonValue::String("BETA".into())))),
        )
        .unwrap();
    reg_rev
        .register(
            tool_meta("alpha", "returns alpha", EffectClass::Read, obj_schema(&[], &[], false)),
            Arc::new(|_vm, _| Ok(ToolOutcome::Sync(JsonValue::String("ALPHA".into())))),
        )
        .unwrap();
    reg_rev
        .register(
            tool_meta(
                "getHandle",
                "dummy",
                EffectClass::Read,
                obj_schema(&[("idx", "number")], &["idx"], true),
            ),
            Arc::new(|_vm, _| Ok(ToolOutcome::Sync(JsonValue::Null))),
        )
        .unwrap();

    let mut sess_b = AgentSession::new(reg_rev, cfg.clone(), Arc::new(TaskBudget::default())).unwrap();
    sess_b.adopt_checkpoint(&imported).unwrap();

    // Verify cross-order CapSlots bind to the EXACT right Rust callbacks!
    let r_tools = sess_b.eval("return { a: tools.alpha({}), b: tools.beta({}) };", "rev.ts");
    assert!(r_tools.ok, "err: {:?}", r_tools.error);
    let tj = r_tools.result_json.unwrap();
    assert_eq!(tj.get("a").and_then(JsonValue::as_str), Some("ALPHA"));
    assert_eq!(tj.get("b").and_then(JsonValue::as_str), Some("BETA"));

    // Verify vacant-slot generation fence: allocating a brand-new artifact MUST NOT alias closed `h0`!
    let r_art = sess_b.eval(
        r#"
        const fresh = artifacts.fromText("brand-new");
        return {
            h0Live: artifacts.isArtifact(h0),
            h1Live: artifacts.isArtifact(h1),
            h1Text: artifacts.text(h1),
            h2Readable: artifacts.meta(h2).readable,
            freshLive: artifacts.isArtifact(fresh),
            freshText: artifacts.text(fresh),
        };
        "#,
        "fence.ts",
    );
    assert!(r_art.ok, "err: {:?}", r_art.error);
    let aj = r_art.result_json.unwrap();
    assert_eq!(aj.get("h0Live").and_then(JsonValue::as_bool), Some(false), "closed slot h0 MUST NOT alias!");
    assert_eq!(aj.get("h1Live").and_then(JsonValue::as_bool), Some(true));
    assert_eq!(aj.get("h1Text").and_then(JsonValue::as_str), Some("identical-secret-payload"));
    assert_eq!(aj.get("h2Readable").and_then(JsonValue::as_bool), Some(false), "h2 must remain sealed!");
    assert_eq!(aj.get("freshText").and_then(JsonValue::as_str), Some("brand-new"));
    // Host `min_taint_mask` 0x10 latched when h1 was read + session floor 0x20!
    assert_eq!(sess_b.taint_mask() & 0x30, 0x30);

    // Reading sealed h2 MUST still throw authentic FLAG_CAP_DENIED!
    let r_sealed = sess_b.eval("artifacts.text(h2)", "sealed.ts");
    assert!(!r_sealed.ok);
    assert_eq!(r_sealed.exit_code(), 6);

    // 4. Multi-turn ReplayBundle with live artifacts replays offline cleanly!
    let mut cfg_rec = cfg;
    cfg_rec.record_tainted_outputs = true;
    let mut sess_rec = AgentSession::new(reg_art.clone(), cfg_rec.clone(), Arc::new(TaskBudget::default())).unwrap();
    let _ = sess_rec.eval("const saved = artifacts.fromText('persisted-art'); return 1;", "m1.ts");
    let (live_rep, bundle) = sess_rec.eval_with_record("return artifacts.text(saved);", "m2.ts");
    assert!(live_rep.ok, "err: {:?}", live_rep.error);
    assert_eq!(live_rep.result_json, Some(JsonValue::String("persisted-art".into())));
    let replayed = replay_bundle_offline(&bundle, &reg_art, &cfg_rec, None).unwrap();
    assert!(replayed.ok, "replay err: {:?}", replayed.error);
    assert_eq!(replayed.result_json, live_rep.result_json);
}

#[test]
fn llp_0017_000_live_read_guarded_plan_and_commit_plan() {
    let price = Arc::new(AtomicUsize::new(100));
    let buys = Arc::new(Mutex::new(Vec::<u64>::new()));
    let p_r = Arc::clone(&price);
    let b_w = Arc::clone(&buys);

    let mut reg = ToolRegistry::new();
    reg.register(
        tool_meta("market.price", "read live price", EffectClass::Read, obj_schema(&[], &[], false)),
        Arc::new(move |_vm, _| {
            Ok(ToolOutcome::Sync(JsonValue::Number(
                p_r.load(Ordering::SeqCst) as f64,
            )))
        }),
    )
    .unwrap();
    reg.register(
        tool_meta(
            "market.buy",
            "buy at price",
            EffectClass::Effect,
            obj_schema(&[("amount", "number")], &["amount"], true),
        ),
        Arc::new(move |_vm, args| {
            let amt = args.get("amount").and_then(JsonValue::as_u64).unwrap_or(0);
            b_w.lock().unwrap().push(amt);
            Ok(ToolOutcome::Sync(JsonValue::object([("bought", JsonValue::Number(amt as f64))])))
        }),
    )
    .unwrap();

    let mut sess = AgentSession::new(reg, AgentSandboxConfig::default(), Arc::new(TaskBudget::default())).unwrap();
    let code = "const p = tools.market.price({}); return tools.market.buy({ amount: p });";

    // 1. Plan at price=100 -> 0 live buys!
    let plan = sess.plan(code, "buy.ts").unwrap();
    assert!(plan.report.ok);
    assert_eq!(plan.staged_effects.len(), 1);
    assert!(buys.lock().unwrap().is_empty());

    // 2. Price changes to 500 BEFORE commit_plan -> MUST fail closed with `plan_diverged` & 0 buys!
    price.store(500, Ordering::SeqCst);
    let diverged = sess.commit_plan(&plan.handle, TurnOptions::default()).unwrap();
    assert!(!diverged.ok);
    assert_eq!(diverged.exit_code(), 6, "plan_diverged must throw authentic FLAG_CAP_DENIED");
    assert!(buys.lock().unwrap().is_empty(), "0 live writes when plan diverges!");

    // 3. Re-plan at price=500, price stays 500 -> commit_plan SUCCEEDS and executes 1 buy(500)!
    let plan2 = sess.plan(code, "buy2.ts").unwrap();
    assert!(plan2.report.ok);
    let committed = sess.commit_plan(&plan2.handle, TurnOptions::default()).unwrap();
    assert!(committed.ok, "err: {:?}", committed.error);
    assert_eq!(*buys.lock().unwrap(), vec![500]);

    // 4. Intervening turn mutates session -> stale plan handle fails closed with PlanStale!
    let _ = sess.eval("const x = 1;", "mut.ts");
    let stale = sess.commit_plan(&plan2.handle, TurnOptions::default());
    assert!(matches!(stale, Err(AgentError::PlanStale(_))));
}

#[test]
fn llp_0017_001_abort_on_stdin_eof_and_batch_piping() {
    let bin = env!("CARGO_BIN_EXE_ibex3-agent");

    // 1. With `--abort-on-stdin-eof`, closing stdin during an infinite loop preempts promptly!
    let mut child = Command::new(bin)
        .args(["--abort-on-stdin-eof", "--fuel", "500000000", "--timeout-ms", "60000"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        let mut stdin = child.stdin.take().unwrap();
        writeln!(
            stdin,
            r#"{{"type":"run","id":"inf","code":"while (true) {{}}"}}"#
        )
        .unwrap();
        stdin.flush().unwrap();
        // Give the worker a moment to enter the infinite loop, then close stdin (parent death!).
        std::thread::sleep(Duration::from_millis(80));
        drop(stdin);
    }
    let start = Instant::now();
    let status = child.wait().unwrap();
    let elapsed = start.elapsed();
    assert!(
        elapsed < Duration::from_secs(2),
        "worker with --abort-on-stdin-eof took {elapsed:?} to exit after stdin EOF"
    );
    assert!(status.success(), "worker exited with {status:?}");

    // 2. Without `--abort-on-stdin-eof`, batch piping executes queued run to completion!
    let mut batch = Command::new(bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        let mut stdin = batch.stdin.take().unwrap();
        writeln!(stdin, r#"{{"type":"run","id":"b1","code":"return 40 + 2;"}}"#).unwrap();
    }
    let out = batch.wait_with_output().unwrap();
    assert!(out.status.success());
    let stdout_str = String::from_utf8(out.stdout).unwrap();
    assert!(
        stdout_str.contains(r#""result":42"#),
        "batch piping must drain queued run: {stdout_str}"
    );
}

#[test]
fn llp_0017_002_preflight_precision_shape_ground_truth_and_safe_result_schema() {
    let mut reg = ToolRegistry::new();
    reg.register(
        tool_meta(
            "fs.read",
            "read file",
            EffectClass::Read,
            obj_schema(&[("path", "string")], &["path"], true),
        ),
        Arc::new(|_vm, _| Ok(ToolOutcome::Sync(JsonValue::String("ok".into())))),
    )
    .unwrap();
    let mut user_meta = tool_meta("user.get", "get user", EffectClass::Read, obj_schema(&[], &[], false));
    user_meta.output_schema = Some(obj_schema(
        &[("id", "number"), ("email", "string")],
        &["id", "email"],
        true,
    ));
    reg.register(
        user_meta,
        Arc::new(|_vm, _| {
            Ok(ToolOutcome::Sync(JsonValue::object([
                ("id", JsonValue::Number(7.0)),
                ("email", JsonValue::String("alice@example.com".into())),
            ])))
        }),
    )
    .unwrap();
    let mut sec_meta = tool_meta("secret.read", "tainted secret", EffectClass::Read, obj_schema(&[], &[], false));
    sec_meta.taints = 0x1;
    reg.register(
        sec_meta,
        Arc::new(|_vm, _| {
            Ok(ToolOutcome::Sync(JsonValue::object([
                ("apiKey", JsonValue::String("sk-super-secret-value".into())),
            ])))
        }),
    )
    .unwrap();
    let mut notify_meta = tool_meta(
        "notify",
        "async notify",
        EffectClass::Effect,
        obj_schema(&[("msg", "string")], &["msg"], true),
    );
    notify_meta.is_async = true;
    reg.register(
        notify_meta,
        Arc::new(|_vm, _| Ok(ToolOutcome::Sync(JsonValue::Bool(true)))),
    )
    .unwrap();

    let mut sess = AgentSession::new(reg.clone(), AgentSandboxConfig::default(), Arc::new(TaskBudget::default())).unwrap();

    // 1. TS ambient/utility types + Object.prototype bare idents produce ZERO E_* diagnostics!
    let ts_ok = sess.check(
        r#"
        type Dict = Record<string, number>;
        type Opt = Partial<{ a: number }>;
        function check(x: Dict, y: Opt, a?: ArtifactRef): boolean {
            return typeof unknownVar === "undefined" && typeof hasOwnProperty === "function" && typeof toString === "function";
        }
        return check({ k: 1 }, {});
        "#,
        "ts_clean.ts",
    );
    assert!(ts_ok.ok, "unexpected TS check error: {:?}", ts_ok.error);
    assert!(
        ts_ok.preflight_diagnostics.iter().all(|d| !d.code.starts_with('E')),
        "TS types & Object.prototype idents must produce 0 E_* diagnostics: {:?}",
        ts_ok.preflight_diagnostics
    );

    // 2. Unbound typo fails at 0 fuel with Levenshtein did-you-mean!
    let typo = sess.eval("const results = [1, 2]; return resutls.map(x => x * 2);", "typo.ts");
    assert!(!typo.ok);
    assert_eq!(typo.fuel_spent, 0);
    assert!(typo.preflight_diagnostics.iter().any(|d| d.code == "E_UNBOUND_IDENT"));
    assert!(
        typo.hint.as_deref().unwrap_or("").contains("results"),
        "expected 'results' did-you-mean hint, got {:?}",
        typo.hint
    );

    // 3. Sound non-escaping 1-hop `const` propagation vs mutated object!
    let bad_const = sess.check("const req = { path: 123 }; tools.fs.read(req);", "c_bad.ts");
    assert!(!bad_const.ok);
    assert!(bad_const.preflight_diagnostics.iter().any(|d| d.code == "E_TOOL_SCHEMA"));

    let mutated_const = sess.check(
        "const req = { path: 123 }; req.path = '/ok'; tools.fs.read(req);",
        "c_mut.ts",
    );
    assert!(mutated_const.ok, "mutated const must NOT false-positive: {:?}", mutated_const.error);

    // 4. `W_UNKNOWN_OUTPUT_PROP`, `W_FLOATING_TOOL_CALL`, local `async` `W_MISSING_AWAIT`!
    let out_prop = sess.check("const u = tools.user.get({}); return u.emial;", "prop.ts");
    assert!(out_prop.ok);
    assert!(
        out_prop
            .preflight_diagnostics
            .iter()
            .any(|d| d.code == "W_UNKNOWN_OUTPUT_PROP" && d.message.contains("email")),
        "expected W_UNKNOWN_OUTPUT_PROP with 'email' hint: {:?}",
        out_prop.preflight_diagnostics
    );

    let floating = sess.check("tools.notify({ msg: 'hi' }); return 1;", "float.ts");
    assert!(
        floating.preflight_diagnostics.iter().any(|d| d.code == "W_FLOATING_TOOL_CALL"),
        "expected W_FLOATING_TOOL_CALL: {:?}",
        floating.preflight_diagnostics
    );

    let async_ok = sess.check(
        "async function helper() { return [1, 2]; } const a = helper(); return await Promise.all([a]);",
        "async_ok.ts",
    );
    assert!(
        async_ok.preflight_diagnostics.is_empty(),
        "Promise.all([a]) must emit 0 warnings: {:?}",
        async_ok.preflight_diagnostics
    );

    let async_miss = sess.check(
        "async function helper() { return [1, 2]; } return helper().length;",
        "async_miss.ts",
    );
    assert!(
        async_miss.preflight_diagnostics.iter().any(|d| d.code == "W_MISSING_AWAIT"),
        "expected W_MISSING_AWAIT on helper().length: {:?}",
        async_miss.preflight_diagnostics
    );

    // 5. Inert binding `.d.ts` (never invokes getters!) + confidentiality-safe `resultShape`!
    let b_turn = sess.eval(
        r#"
        let getterRan = false;
        const rows = [{ id: 1, ok: true }];
        const trap = { get secret() { getterRan = true; return "BOOM"; }, safe: 1 };
        const u = tools.user.get({});
        return u.id;
        "#,
        "shapes.ts",
    );
    assert!(b_turn.ok, "err: {:?}", b_turn.error);
    // Untainted tool gets purely structural `resultShape` with ZERO scalar values!
    let u_shape = b_turn.tool_calls[0].result_shape.as_deref().unwrap_or("");
    assert!(u_shape.contains("email: string") && u_shape.contains("id: number"), "got: {u_shape}");
    assert!(!u_shape.contains("alice@example.com"), "resultShape must NEVER leak scalar values!");

    let bindings = sess.bindings();
    let rows_b = bindings.iter().find(|b| b.name == "rows").unwrap();
    assert!(rows_b.inferred_ts_type.contains("Array<{ id: number; ok: boolean }>"), "got: {}", rows_b.inferred_ts_type);
    let dts = sess.emit_dts();
    assert!(dts.contains("declare const rows: Array<{ id: number; ok: boolean }>"));
    assert_eq!(sess.eval("getterRan", "chk_trap.ts").result_json, Some(JsonValue::Bool(false)));

    // Tainted tool under DEFAULT RedactionPolicy MUST omit `resultShape`!
    let t_rep = sess.eval("tools.secret.read({})", "tainted_shape.ts");
    assert!(t_rep.ok);
    assert!(
        t_rep.tool_calls[0].result_shape.is_none(),
        "tainted tool MUST omit resultShape even under default RedactionPolicy!"
    );

    // 6. Safe `resultSchema` + `rollbackOnInvalidResult`!
    // 6a. Tainted valid object passes `resultSchema` even with `redact_result: true`!
    let mut cfg_red = AgentSandboxConfig {
        redaction: RedactionPolicy::strict_for_mask(0x1),
        retain_oversized_result: true,
        max_inline_result_bytes: 64,
        ..AgentSandboxConfig::default()
    };
    cfg_red.redaction.redact_result = true;
    let mut sess_s = AgentSession::new(reg.clone(), cfg_red, Arc::new(TaskBudget::default())).unwrap();
    let schema = obj_schema(&[("ok", "boolean")], &["ok"], false);
    let r_tainted_ok = sess_s.eval_with_options(
        "const s = tools.secret.read({}); return { ok: true, leak: s.apiKey };",
        "s1.ts",
        TurnOptions {
            result_schema: Some(schema.clone()),
            ..TurnOptions::default()
        },
    );
    assert!(r_tainted_ok.ok, "tainted valid result should pass resultSchema: {:?}", r_tainted_ok.error);

    // 6b. Tainted invalid object omits raw values in schema error!
    let r_tainted_bad = sess_s.eval_with_options(
        "const s2 = tools.secret.read({}); return { ok: s2.apiKey };",
        "s2.ts",
        TurnOptions {
            result_schema: Some(schema.clone()),
            ..TurnOptions::default()
        },
    );
    assert!(!r_tainted_bad.ok);
    assert_eq!(r_tainted_bad.error.as_ref().unwrap().kind, "result_schema_invalid");
    assert!(!r_tainted_bad.error.as_ref().unwrap().message.contains("sk-super-secret-value"));

    // 6c. Oversized valid object retained in `$_` passes `resultSchema`!
    let mut sess_big = AgentSession::new(
        reg.clone(),
        AgentSandboxConfig {
            retain_oversized_result: true,
            max_inline_result_bytes: 32,
            ..AgentSandboxConfig::default()
        },
        Arc::new(TaskBudget::default()),
    )
    .unwrap();
    let r_big = sess_big.eval_with_options(
        "return { ok: true, pad: 'x'.repeat(200) };",
        "s_big.ts",
        TurnOptions {
            result_schema: Some(schema.clone()),
            ..TurnOptions::default()
        },
    );
    assert!(r_big.ok, "oversized valid result retained in $_ must pass resultSchema: {:?}", r_big.error);

    // 6d. Read-only turn failing `resultSchema` with `rollbackOnInvalidResult: true` rolls back heap!
    let r_ro_fail = sess_big.eval_with_options(
        "const leakedBinding = 999; return { ok: 'not-bool' };",
        "s_ro.ts",
        TurnOptions {
            result_schema: Some(schema.clone()),
            rollback_on_invalid_result: true,
            ..TurnOptions::default()
        },
    );
    assert!(!r_ro_fail.ok);
    assert!(
        !sess_big.bindings().iter().any(|b| b.name == "leakedBinding"),
        "read-only invalid result must roll back heap bindings!"
    );

    // 6e. Effectful turn committing 1 Effect then failing `resultSchema` MUST NOT roll back & MUST keep effect_ledger!
    let r_eff_fail = sess_big.eval_with_options(
        "const keptBinding = 777; await tools.notify({ msg: 'sent' }); return { ok: 'bad' };",
        "s_eff.ts",
        TurnOptions {
            result_schema: Some(schema),
            rollback_on_invalid_result: true,
            ..TurnOptions::default()
        },
    );
    assert!(!r_eff_fail.ok);
    assert_eq!(r_eff_fail.error.as_ref().unwrap().kind, "result_schema_invalid");
    assert!(
        sess_big.bindings().iter().any(|b| b.name == "keptBinding"),
        "effectful turn MUST NOT roll back heap on resultSchema failure!"
    );
    assert_eq!(r_eff_fail.effect_ledger.entries.len(), 1);
}

#[test]
fn llp_0017_003_prelude_emit_dts_drift_and_artifact_json_queries() {
    // 1. Compile typed TS prelude with private `interface Row` using `ibex3c --emit-dts`
    //    (WITHOUT passing `--return-exports` manually!).
    let tmp = std::env::temp_dir().join(format!("ibex-0017-pre-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&tmp);
    let src_path = tmp.join("math.ts");
    let ibc_path = tmp.join("math.ibc");
    let dts_path = tmp.join("math.d.ts");
    std::fs::write(
        &src_path,
        r#"
interface Row { id: number; label: string; }
export function makeRow(id: number, label: string): Row {
    return { id, label };
}
export const SCALE: number = 10;
"#,
    )
    .unwrap();

    // Locate `ibex3c` binary next to `ibex3-agent` or via cargo target dir.
    let agent_bin = std::path::PathBuf::from(env!("CARGO_BIN_EXE_ibex3-agent"));
    let target_dir = agent_bin.parent().unwrap();
    let ibex3c = target_dir.join("ibex3c");
    if !ibex3c.exists() {
        // Compile directly via ibex-compile if ibex3c wasn't built yet in this cargo invocation.
        let src = std::fs::read_to_string(&src_path).unwrap();
        let ibc = ibex_compile::compile_module_with_exports(
            &src,
            &ibex_compile::CompileOptions {
                is_typescript: true,
                filename: "math.ts".into(),
                return_module_namespace: true,
                ..Default::default()
            },
        )
        .unwrap();
        let sha = ibex_agent::sha256_hex(&ibc);
        let ex = ibex_compile::extract_module_dts(&src, "math.ts", Some(&sha)).unwrap();
        std::fs::write(&ibc_path, &ibc).unwrap();
        std::fs::write(&dts_path, &ex.dts).unwrap();
    } else {
        let out = Command::new(&ibex3c)
            .args([
                src_path.to_str().unwrap(),
                "-o",
                ibc_path.to_str().unwrap(),
                "--emit-dts",
                dts_path.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "ibex3c --emit-dts failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let ibc_bytes = std::fs::read(&ibc_path).unwrap();
    let dts_text = std::fs::read_to_string(&dts_path).unwrap();
    assert!(dts_text.contains("// ibex3-ibc-sha256:"));
    assert!(dts_text.contains("interface Row"));
    assert!(dts_text.contains("export function makeRow(id: number, label: string): Row;"));

    // Boot session with verified sidecar prelude!
    let cfg = AgentSandboxConfig {
        prelude_ibcs: vec![PreludeModule::with_dts("math", ibc_bytes.clone(), dts_text.clone())],
        max_heap_bytes: 16 * 1024 * 1024,
        ..AgentSandboxConfig::default()
    };
    let mut sess = AgentSession::new(ToolRegistry::new(), cfg.clone(), Arc::new(TaskBudget::default())).unwrap();
    let full_dts = sess.emit_dts();
    assert!(full_dts.contains("declare namespace prelude {"));
    assert!(full_dts.contains("namespace math {"));
    assert!(full_dts.contains("export function makeRow(id: number, label: string): Row;"));

    // Valid call works; unknown member `prelude.math.bogus` fails at 0 fuel!
    let ok_call = sess.eval("prelude.math.makeRow(3, 'hi')", "pre_ok.ts");
    assert!(ok_call.ok, "err: {:?}", ok_call.error);
    let bad_call = sess.check("prelude.math.bogus(1)", "pre_bad.ts");
    assert!(!bad_call.ok);
    assert!(bad_call.preflight_diagnostics.iter().any(|d| d.code == "E_UNKNOWN_PRELUDE_MEMBER"));

    // Checkpoint & restore into a session with empty `config.prelude_ibcs`: Tier 1 live introspection
    // STILL keeps `prelude.math` visible in `emit_dts()` and `check()`!
    let ckpt = sess.checkpoint().unwrap();
    let mut restored = AgentSession::from_checkpoint(
        &ckpt,
        ToolRegistry::new(),
        AgentSandboxConfig {
            max_heap_bytes: 16 * 1024 * 1024,
            ..AgentSandboxConfig::default()
        },
        Arc::new(TaskBudget::default()),
    )
    .unwrap();
    assert!(restored.emit_dts().contains("namespace math {"));
    assert!(restored.check("prelude.math.makeRow(1, 'a')", "pre_rest_ok.ts").ok);
    assert!(!restored.check("prelude.math.nope()", "pre_rest_bad.ts").ok);

    // 2. Stale `.d.ts` drift rejection (both mutated hash AND mutated export name)!
    let bad_hash_dts = dts_text.replace("ibex3-ibc-sha256: ", "ibex3-ibc-sha256: 0000").chars().take(dts_text.len()).collect::<String>();
    let _ = bad_hash_dts;
    let bad_export_dts = "export function renamedFn(): number;\n".to_owned();
    let err_drift = AgentSession::new(
        ToolRegistry::new(),
        AgentSandboxConfig {
            prelude_ibcs: vec![PreludeModule::with_dts("math", ibc_bytes.clone(), bad_export_dts)],
            ..AgentSandboxConfig::default()
        },
        Arc::new(TaskBudget::default()),
    );
    assert!(err_drift.is_err(), "stale .d.ts export name MUST fail boot loudly!");

    let bad_sha_dts = format!(
        "// ibex3-ibc-sha256: {}\nexport function makeRow(id: number, label: string): unknown;\n",
        "0".repeat(64)
    );
    let err_sha = AgentSession::new(
        ToolRegistry::new(),
        AgentSandboxConfig {
            prelude_ibcs: vec![PreludeModule::with_dts("math", ibc_bytes.clone(), bad_sha_dts)],
            ..AgentSandboxConfig::default()
        },
        Arc::new(TaskBudget::default()),
    );
    assert!(err_sha.is_err(), "mismatched ibex3-ibc-sha256 MUST fail boot loudly!");

    // 3. Bare `.ibc` Tier 1 floor + typed workspace signatures + workspace async missing-`await`!
    let mut bare_sess = AgentSession::new(
        ToolRegistry::new(),
        AgentSandboxConfig {
            prelude_ibcs: vec![PreludeModule::new("math", ibc_bytes)],
            ..AgentSandboxConfig::default()
        },
        Arc::new(TaskBudget::default()),
    )
    .unwrap();
    let make_row_meta = bare_sess.live_preludes()[0]
        .exports
        .iter()
        .find(|e| e.name == "makeRow")
        .unwrap();
    assert!(make_row_meta.is_function);
    assert_eq!(make_row_meta.arity, Some(2));

    bare_sess
        .put_module(
            "./helper.ts",
            "export interface Item { id: number; }\nexport async function loadItems(limit: number): Promise<Item[]> { return [{ id: limit }]; }\n",
        )
        .unwrap();
    assert!(bare_sess.emit_dts().contains("export function loadItems(limit: number): Promise<Item[]>;"));
    let ws_miss = bare_sess.check(
        "import { loadItems } from './helper.ts'; return loadItems(5).length;",
        "ws_miss.ts",
    );
    assert!(
        ws_miss.preflight_diagnostics.iter().any(|d| d.code == "W_MISSING_AWAIT"),
        "expected W_MISSING_AWAIT on workspace async export: {:?}",
        ws_miss.preflight_diagnostics
    );

    // 4. `artifacts.jsonOutline` & `artifacts.jsonSelect` on 4 MiB minified JSON in a 16 MiB heap!
    let mut big_json = String::with_capacity(4_200_000);
    big_json.push_str(r#"{"meta":{"ok":true},"items":["#);
    for i in 0..20_000usize {
        if i > 0 {
            big_json.push(',');
        }
        big_json.push_str(&format!(
            r#"{{"id":{i},"name":"row-{i}","blob":"{}"}}"#,
            "z".repeat(160)
        ));
    }
    big_json.push_str("]}");
    assert!(big_json.len() > 3_800_000);

    let mut reg_art = ToolRegistry::new();
    let open_id_holder = Arc::new(Mutex::new(None));
    let tainted_id_holder = Arc::new(Mutex::new(None));
    let sealed_id_holder = Arc::new(Mutex::new(None));
    let o_c = Arc::clone(&open_id_holder);
    let t_c = Arc::clone(&tainted_id_holder);
    let s_c = Arc::clone(&sealed_id_holder);
    reg_art
        .register(
            tool_meta(
                "art.get",
                "get test artifact",
                EffectClass::Read,
                obj_schema(&[("which", "string")], &["which"], true),
            ),
            Arc::new(move |_vm, args| {
                let w = args.get("which").and_then(JsonValue::as_str).unwrap_or("open");
                let id = match w {
                    "tainted" => t_c.lock().unwrap().unwrap(),
                    "sealed" => s_c.lock().unwrap().unwrap(),
                    _ => o_c.lock().unwrap().unwrap(),
                };
                Ok(ToolOutcome::Artifact(id))
            }),
        )
        .unwrap();

    let mut art_sess = AgentSession::new(
        reg_art,
        AgentSandboxConfig {
            max_heap_bytes: 16 * 1024 * 1024,
            fuel_budget: 2_000_000,
            ..AgentSandboxConfig::default()
        },
        Arc::new(TaskBudget::default()),
    )
    .unwrap();
    *open_id_holder.lock().unwrap() = Some(
        art_sess
            .put_artifact(ArtifactHandleRecord::new(
                big_json.as_bytes().to_vec(),
                "application/json",
                Some("big.json".into()),
                0x0,
                true,
            ))
            .unwrap(),
    );
    *tainted_id_holder.lock().unwrap() = Some(
        art_sess
            .put_artifact(ArtifactHandleRecord::new(
                br#"{"secret":"pw","n":1}"#.to_vec(),
                "application/json",
                None,
                0x8,
                true,
            ))
            .unwrap(),
    );
    *sealed_id_holder.lock().unwrap() = Some(
        art_sess
            .put_artifact(ArtifactHandleRecord::new(
                br#"{"secret":"sealed"}"#.to_vec(),
                "application/json",
                None,
                0x8,
                false,
            ))
            .unwrap(),
    );

    let q_rep = art_sess.eval(
        r#"
        const big = tools.art.get({ which: "open" });
        const outline = artifacts.jsonOutline(big);
        const sel = artifacts.jsonSelect(big, "/items", { offset: 15000, limit: 3, fields: ["id", "name"] });
        return {
            outlineBytes: JSON.stringify(outline).length,
            itemCount: outline.keys.items.length,
            hasIdKey: "id" in outline.keys.items.sample.keys,
            selLen: sel.value.length,
            firstId: sel.value[0].id,
            thirdName: sel.value[2].name,
            hasBlob: "blob" in sel.value[0],
            totalLength: sel.totalLength,
        };
        "#,
        "json_query.ts",
    );
    assert!(q_rep.ok, "err: {:?}", q_rep.error);
    let qj = q_rep.result_json.unwrap();
    assert!(qj.get("outlineBytes").and_then(JsonValue::as_u64).unwrap() < 2048);
    assert_eq!(qj.get("itemCount").and_then(JsonValue::as_u64), Some(20_000));
    assert_eq!(qj.get("hasIdKey").and_then(JsonValue::as_bool), Some(true));
    assert_eq!(qj.get("selLen").and_then(JsonValue::as_u64), Some(3));
    assert_eq!(qj.get("firstId").and_then(JsonValue::as_u64), Some(15_000));
    assert_eq!(qj.get("thirdName").and_then(JsonValue::as_str), Some("row-15002"));
    assert_eq!(qj.get("hasBlob").and_then(JsonValue::as_bool), Some(false));
    assert_eq!(qj.get("totalLength").and_then(JsonValue::as_u64), Some(20_000));

    // Low fuel budget aborts cleanly (exitCode == 3) mid-scan!
    let oof = art_sess.eval_with_options(
        "return artifacts.jsonOutline(big);",
        "json_oof.ts",
        TurnOptions {
            fuel_budget: Some(500),
            ..TurnOptions::default()
        },
    );
    assert!(!oof.ok);
    assert_eq!(oof.exit_code(), 3, "low fuel must abort jsonOutline with exitCode=3");

    // Sealed artifact throws authentic FLAG_CAP_DENIED (exitCode == 6)!
    let sealed_q = art_sess.eval(
        "const s = tools.art.get({ which: 'sealed' }); return artifacts.jsonOutline(s);",
        "json_sealed.ts",
    );
    assert!(!sealed_q.ok);
    assert_eq!(sealed_q.exit_code(), 6);

    // Tainted artifact latches taint_mask on jsonOutline!
    assert_eq!(art_sess.taint_mask(), 0);
    let taint_q = art_sess.eval(
        "const t = tools.art.get({ which: 'tainted' }); return artifacts.jsonSelect(t, '/n');",
        "json_taint.ts",
    );
    assert!(taint_q.ok);
    assert_eq!(art_sess.taint_mask() & 0x8, 0x8);

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn llp_0017_blind_review_regressions() {
    use ibex_agent::artifact_json::{
        JsonOutlineOptions, JsonScanError, JsonSelectOptions, json_outline_bytes, json_select_bytes,
    };

    // 1. artifact_json.rs: unpaired high surrogate preserves following escape, rejects \u+041,
    //    rejects non-canonical /01, rejects trailing garbage, propagates InvalidJson past maxDepth,
    //    and never reports totalLength=0 when element 0 exceeds maxBytes!
    let surr_sel = json_select_bytes(
        br#"{"s":"\uD800\u0041"}"#,
        "/s",
        &JsonSelectOptions::default(),
        |_| Ok(()),
    )
    .unwrap();
    assert_eq!(
        surr_sel.get("value").and_then(JsonValue::as_str),
        Some("\u{FFFD}A"),
        "unpaired high surrogate must NOT delete following \\u0041"
    );
    assert!(matches!(
        json_select_bytes(br#"{"s":"\u+041"}"#, "/s", &JsonSelectOptions::default(), |_| Ok(())),
        Err(JsonScanError::InvalidJson(_))
    ));
    assert!(matches!(
        json_select_bytes(br#"[10,20]"#, "/01", &JsonSelectOptions::default(), |_| Ok(())),
        Err(JsonScanError::NotFound(_))
    ));
    assert!(matches!(
        json_outline_bytes(b"true false", &JsonOutlineOptions::default(), |_| Ok(())),
        Err(JsonScanError::InvalidJson(_))
    ));
    assert!(matches!(
        json_outline_bytes(
            br#"{"k":[}"#,
            &JsonOutlineOptions {
                max_depth: 1,
                ..JsonOutlineOptions::default()
            },
            |_| Ok(()),
        ),
        Err(JsonScanError::InvalidJson(_))
    ));
    let big_elem0_json = format!(r#"["{}"]"#, "x".repeat(400));
    let oversized_elem0 = json_select_bytes(
        big_elem0_json.as_bytes(),
        "",
        &JsonSelectOptions {
            max_bytes: 256,
            ..JsonSelectOptions::default()
        },
        |_| Ok(()),
    )
    .unwrap();
    assert_eq!(oversized_elem0.get("totalLength"), None, "oversized elem 0 must NOT report totalLength=0");
    assert_eq!(oversized_elem0.get("truncated").and_then(JsonValue::as_bool), Some(true));

    // 2. resultSchema with additionalProperties schema MUST NOT leak tainted dynamic key!
    let mut reg = ToolRegistry::new();
    let mut sec_meta = tool_meta("secret.get", "reads secret", EffectClass::Read, obj_schema(&[], &[], true));
    sec_meta.taints = 0x1;
    reg.register(
        sec_meta,
        Arc::new(|_vm, _args| {
            Ok(ToolOutcome::Sync(JsonValue::object([(
                "k",
                JsonValue::String("TOP_SECRET_KEY_NAME".into()),
            )])))
        }),
    )
    .unwrap();
    let mut eff_meta = tool_meta("act.write", "writes n", EffectClass::Effect, obj_schema(&[("n", "number")], &["n"], true));
    eff_meta.is_async = false;
    let writes = Arc::new(AtomicUsize::new(0));
    let w_cb = Arc::clone(&writes);
    reg.register(
        eff_meta,
        Arc::new(move |_vm, args| {
            let n = args.get("n").and_then(JsonValue::as_f64).unwrap_or(0.0);
            w_cb.fetch_add(1, Ordering::SeqCst);
            Ok(ToolOutcome::Sync(JsonValue::Number(n)))
        }),
    )
    .unwrap();

    let mut cfg = AgentSandboxConfig {
        redaction: RedactionPolicy::strict_for_mask(0x1),
        ..AgentSandboxConfig::default()
    };
    cfg.redaction.redact_errors = true;
    let mut sess = AgentSession::new(reg.clone(), cfg, Arc::new(TaskBudget::default())).unwrap();
    let dyn_schema = JsonValue::object([
        ("type", JsonValue::String("object".into())),
        (
            "additionalProperties",
            JsonValue::object([("type", JsonValue::String("number".into()))]),
        ),
    ]);
    let bad_dyn = sess.eval_with_options(
        "const s = tools.secret.get({}); return { [s.k]: 'not-a-number' };",
        "dyn.ts",
        TurnOptions {
            result_schema: Some(dyn_schema),
            ..TurnOptions::default()
        },
    );
    assert!(!bad_dyn.ok);
    let err_msg = &bad_dyn.error.as_ref().unwrap().message;
    assert!(
        !err_msg.contains("TOP_SECRET_KEY_NAME"),
        "tainted dynamic key leaked in resultSchema error: {err_msg}"
    );

    // 3. Redacted EffectLedger entry MUST refuse replay rather than replaying placeholder string!
    let ledger_json = bad_dyn.effect_ledger.to_json_value(
        &sess.config().redaction,
        false,
        bad_dyn.taint_mask,
    );
    let parsed_redacted = ibex_agent::replay::EffectLedger::from_json_value(&ledger_json);
    assert!(
        parsed_redacted.is_err(),
        "redacted committed receipt must fail closed on from_json_value"
    );

    // 4. Guest try/catch MUST NOT swallow `plan_diverged` in commit_plan!
    let mut sess_p = AgentSession::new(reg.clone(), AgentSandboxConfig::default(), Arc::new(TaskBudget::default())).unwrap();
    let plan = sess_p
        .plan(
            "try { tools.act.write({ n: input.n }); } catch (e) {} return 'swallowed';",
            "swallow.ts",
        )
        .unwrap();
    // Wait: plan with input.n=1 then commit with input.n=2!
    let plan_ok = sess_p
        .plan_with_options(
            "try { tools.act.write({ n: input.n }); } catch (e) {} return 'swallowed';",
            "swallow2.ts",
            TurnOptions {
                input: Some(JsonValue::object([("n", JsonValue::Number(1.0))])),
                ..TurnOptions::default()
            },
        )
        .unwrap();
    assert!(plan_ok.report.ok);
    let _ = plan;
    let commit_swallowed = sess_p
        .commit_plan(
            &plan_ok.handle,
            TurnOptions {
                input: Some(JsonValue::object([("n", JsonValue::Number(2.0))])),
                ..TurnOptions::default()
            },
        )
        .unwrap();
    assert!(
        !commit_swallowed.ok,
        "guest try/catch must NEVER swallow plan_diverged!"
    );
    assert_eq!(writes.load(Ordering::SeqCst), 0);

    // 5. eval_resuming MUST reject early return that silently drops trailing Committed Effect!
    let r_two = sess_p.eval("tools.act.write({ n: 1 }); tools.act.write({ n: 2 }); return 'ok';", "two.ts");
    assert!(r_two.ok);
    let mut sess_early = AgentSession::new(reg.clone(), AgentSandboxConfig::default(), Arc::new(TaskBudget::default())).unwrap();
    let early_err = sess_early.eval_resuming(
        "tools.act.write({ n: 1 }); return 'stopped-early';",
        "early.ts",
        ResumeOptions {
            ledger: r_two.effect_ledger.clone(),
            replay_reads: false,
            divergence_policy: DivergencePolicy::FailOnOrphanedCommitted,
        },
        TurnOptions::default(),
    );
    assert!(
        matches!(early_err, Err(AgentError::OrphanedCommittedEffects { .. })),
        "early return dropping committed effect #2 must fail closed: {early_err:?}"
    );

    // 6. async generator `async function*` emits ZERO W_MISSING_AWAIT warnings!
    let chk_ag = sess_early.check(
        "async function* ag() { yield 1; } const it = ag(); const p = it.next(); const r = it.return(); return [p, r];",
        "ag.ts",
    );
    assert!(chk_ag.ok);
    assert!(
        !chk_ag.preflight_diagnostics.iter().any(|d| d.code == "W_MISSING_AWAIT"),
        "async generator must not trigger W_MISSING_AWAIT: {:?}",
        chk_ag.preflight_diagnostics
    );
}
