//! Comprehensive acceptance tests for `LLP 0016.005` (`AgentPool`, live approvals, stepped
//! `Pause`/`Resume`, NDJSON v1 worker protocol, Linux `seccomp-bpf` OS sandbox) plus the
//! cross-RFC end-to-end integration test (`0016.000`–`0016.005`).

use ibex_agent::{
    AgentPool, AgentSandboxConfig, AgentSession, ApprovalDecision, ApprovalRequest, AsyncCallReply,
    AsyncReturnPayload, BranchSpec, ChannelAsyncHost, EffectApprovalGate, EffectClass, JsonValue,
    PauseAction, PauseHandler, TaskBudget, ToolMeta, ToolOutcome, ToolRegistry, TurnOptions,
    base64_encode, replay_bundle_offline,
};
#[cfg(feature = "web-core")]
use ibex_agent::{ArtifactHandleRecord, AsyncCallError, Checkpoint, RedactionPolicy, WebCoreProfile};
use ibex_vm::InterruptHandle;
use ibex_vm::inspect_hooks::ResolvedFrame;
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

fn obj_schema(props: &[(&str, &str)], required: &[&str], no_extra: bool) -> JsonValue {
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
    if !required.is_empty() {
        top.insert(
            "required".into(),
            JsonValue::Array(
                required
                    .iter()
                    .map(|&s| JsonValue::String(s.to_owned()))
                    .collect(),
            ),
        );
    }
    if no_extra {
        top.insert("additionalProperties".into(), JsonValue::Bool(false));
    }
    JsonValue::Object(top)
}

#[test]
fn llp_0016_005_agent_pool_fork_batch_approvals_and_stepped_pause() {
    // 1. AgentPool + fork_batch (8 branches, default StageDryRun never executes live Effect tool!)
    let live_effects = Arc::new(AtomicUsize::new(0));
    let le = Arc::clone(&live_effects);
    let mut reg = ToolRegistry::new();
    let mut write_meta =
        ToolMeta::new("writeOut", "Mutates external state", obj_schema(&[("v", "number")], &["v"], true));
    write_meta.effect = EffectClass::Effect;
    reg.register(
        write_meta,
        Arc::new(move |_vm, args| {
            le.fetch_add(1, Ordering::SeqCst);
            Ok(ToolOutcome::Sync(args))
        }),
    )
    .unwrap();

    let mut sess = AgentSession::new(
        reg.clone(),
        AgentSandboxConfig::default(),
        Arc::new(TaskBudget::default()),
    )
    .unwrap();
    assert!(sess.eval("let base = 100;", "init.ts").ok);

    let specs: Vec<BranchSpec> = (0..8)
        .map(|i| {
            BranchSpec::new(
                "base += input.delta; tools.writeOut({ v: base }); ({ base, r: Math.random() })",
                format!("branch_{i}.ts"),
            )
            .with_input(JsonValue::object([("delta", JsonValue::Number(i as f64))]))
            .with_checkpoint()
        })
        .collect();
    let outcomes = sess.fork_batch(specs, 4, true).unwrap();
    // Also exercise AgentPool::eval_batch directly!
    let pool = AgentPool::new(reg.clone(), AgentSandboxConfig::default(), 2, 16).unwrap();
    let pool_out = pool.eval_batch(vec![BranchSpec::new("21 * 2", "p0.ts")], None);
    assert_eq!(pool_out[0].report.result_json, Some(JsonValue::Number(42.0)));
    assert_eq!(outcomes.len(), 8);
    assert_eq!(
        live_effects.load(Ordering::SeqCst),
        0,
        "default StageDryRun must NEVER execute live Effect handlers in fork_batch!"
    );
    let mut seen_r = std::collections::HashSet::new();
    for (i, o) in outcomes.iter().enumerate() {
        assert!(o.report.ok, "branch {i} err: {:?}", o.report.error);
        let j = o.report.result_json.as_ref().unwrap();
        assert_eq!(
            j.get("base").and_then(JsonValue::as_f64),
            Some(100.0 + i as f64)
        );
        assert_eq!(o.report.staged_effects.len(), 1);
        seen_r.insert(j.get("r").unwrap().to_json_string());
    }
    assert_eq!(seen_r.len(), 8, "every forked branch must receive a distinct derived RNG seed");

    // Adopt branch #5's checkpoint into the parent session!
    sess.adopt_checkpoint(outcomes[5].checkpoint.as_ref().unwrap())
        .unwrap();
    assert_eq!(
        sess.eval("base", "after_adopt.ts").result_json,
        Some(JsonValue::Number(105.0))
    );

    // 2. Live ApprovalGate: Approve, ApproveWithArgs (zero-TOCTOU validation!), and Deny -> CAP_DENIED!
    let mut areg = ToolRegistry::new();
    let mut pay_meta = ToolMeta::new(
        "pay",
        "Pays amount",
        obj_schema(&[("amount", "number")], &["amount"], true),
    );
    pay_meta.effect = EffectClass::Effect;
    pay_meta.is_async = true;
    areg.register_async(pay_meta).unwrap();

    let decision_queue: Arc<Mutex<std::collections::VecDeque<ApprovalDecision>>> =
        Arc::new(Mutex::new(std::collections::VecDeque::from([
            // First call: override amount from 999 -> 50 (valid schema!)
            ApprovalDecision::ApproveWithArgs(JsonValue::object([(
                "amount",
                JsonValue::Number(50.0),
            )])),
            // Second call: invalid override schema (`amount: "bad"`) -> zero-TOCTOU rejection!
            ApprovalDecision::ApproveWithArgs(JsonValue::object([(
                "amount",
                JsonValue::String("bad".into()),
            )])),
            // Third call: explicit Deny -> FLAG_CAP_DENIED!
            ApprovalDecision::Deny("too risky".into()),
        ])));
    let dq = Arc::clone(&decision_queue);
    let acfg = AgentSandboxConfig {
        approval_gate: Some(EffectApprovalGate::require_writes()),
        approval_resolver: Some(Arc::new(move |_req: &ApprovalRequest| {
            dq.lock().unwrap().pop_front().unwrap_or(ApprovalDecision::Approve)
        })),
        ..AgentSandboxConfig::default()
    };
    let mut asess =
        AgentSession::new(areg.clone(), acfg.clone(), Arc::new(TaskBudget::default())).unwrap();
    let seen_amounts: Arc<Mutex<Vec<f64>>> = Arc::new(Mutex::new(Vec::new()));
    let sa = Arc::clone(&seen_amounts);
    let mut ahost = ChannelAsyncHost::new(move |req, sender| {
        let amt = req.args.get("amount").and_then(JsonValue::as_f64).unwrap_or(-1.0);
        sa.lock().unwrap().push(amt);
        sender.send(AsyncCallReply {
            call_id: req.call_id,
            run_generation: req.run_generation,
            outcome: Ok(AsyncReturnPayload::Json(JsonValue::object([(
                "paid",
                JsonValue::Number(amt),
            )]))),
            taint_bits: 0,
        });
    });

    let (ap_rep, ap_bundle) = asess.eval_with_record_and_options(
        "await tools.pay({ amount: 999 })",
        "ap1.ts",
        TurnOptions {
            async_host: Some(&mut ahost),
            ..TurnOptions::default()
        },
    );
    assert!(ap_rep.ok, "err: {:?}", ap_rep.error);
    assert_eq!(
        ap_rep.result_json.as_ref().and_then(|j| j.get("paid")).and_then(JsonValue::as_f64),
        Some(50.0)
    );
    assert_eq!(*seen_amounts.lock().unwrap(), vec![50.0]);

    // Offline replay of ApproveWithArgs MUST succeed matching requested_args_sha256 (999)
    // and returning the recorded effective result (50)!
    let ap_replayed = replay_bundle_offline(&ap_bundle, &areg, &acfg, None).unwrap();
    assert!(ap_replayed.ok, "replay err: {:?}", ap_replayed.error);
    assert_eq!(ap_replayed.result_json, ap_rep.result_json);

    // Invalid override rejected by zero-TOCTOU schema re-validation (never dispatched to host!)
    let bad_override = asess.eval_with_options(
        "await tools.pay({ amount: 10 })",
        "ap2.ts",
        TurnOptions {
            async_host: Some(&mut ahost),
            ..TurnOptions::default()
        },
    );
    assert!(!bad_override.ok);
    assert_eq!(seen_amounts.lock().unwrap().len(), 1);

    // Explicit Deny produces FLAG_CAP_DENIED (`exit_code == 6`)!
    let denied = asess.eval_with_options(
        "await tools.pay({ amount: 10 })",
        "ap3.ts",
        TurnOptions {
            async_host: Some(&mut ahost),
            ..TurnOptions::default()
        },
    );
    assert!(!denied.ok);
    assert_eq!(denied.exit_code(), 6);
    assert_eq!(seen_amounts.lock().unwrap().len(), 1);
    drop(ahost);

    // 3. Stepped InterruptHandle::Pause -> inspect live ResolvedFrame[] -> Resume AND Abort!
    struct TestPauser {
        captured_frames: Vec<ResolvedFrame>,
        action: PauseAction,
        wait_for_fn: Option<&'static str>,
        rearm: Option<InterruptHandle>,
    }
    impl PauseHandler for TestPauser {
        fn on_pause(
            &mut self,
            frames: Vec<ResolvedFrame>,
            _fuel_spent: u64,
            _waiting_on_host: bool,
        ) -> PauseAction {
            if let Some(target) = self.wait_for_fn
                && !frames.iter().any(|f| f.fn_name == target)
            {
                if let Some(ih) = &self.rearm {
                    ih.request_pause();
                }
                return PauseAction::Resume;
            }
            self.captured_frames = frames;
            self.action
        }
    }

    let mut psess = AgentSession::new(
        ToolRegistry::new(),
        AgentSandboxConfig {
            fuel_budget: 200_000_000,
            ..AgentSandboxConfig::default()
        },
        Arc::new(TaskBudget::new(500_000_000, 100)),
    )
    .unwrap();
    let ih = InterruptHandle::new();
    let ih_bg = ih.clone();
    let p_bg = std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(2));
        ih_bg.request_pause();
    });
    let mut pauser = TestPauser {
        captured_frames: Vec::new(),
        action: PauseAction::Resume,
        wait_for_fn: None,
        rearm: None,
    };
    let resumed = psess.eval_with_options(
        "function spin() { let s = 0; for (let i = 0; i < 4000000; i++) s += i; return s; } spin()",
        "pause_resume.ts",
        TurnOptions {
            interrupt: Some(ih),
            pause_handler: Some(&mut pauser),
            ..TurnOptions::default()
        },
    );
    p_bg.join().unwrap();
    assert!(resumed.ok, "err: {:?}", resumed.error);
    assert!(
        !pauser.captured_frames.is_empty(),
        "PauseHandler should have captured live JS frames"
    );

    let ih2 = InterruptHandle::new();
    let ih2_bg = ih2.clone();
    let ih2_rearm = ih2.clone();
    let p2_bg = std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(15));
        ih2_bg.request_pause();
    });
    let mut aborter = TestPauser {
        captured_frames: Vec::new(),
        action: PauseAction::Abort,
        wait_for_fn: Some("forever"),
        rearm: Some(ih2_rearm),
    };
    let aborted = psess.eval_with_options(
        "function forever() { while (true) {} } forever()",
        "pause_abort.ts",
        TurnOptions {
            interrupt: Some(ih2),
            pause_handler: Some(&mut aborter),
            ..TurnOptions::default()
        },
    );
    p2_bg.join().unwrap();
    assert!(!aborted.ok);
    assert_eq!(aborted.exit_code(), 4);
    assert!(
        aborter.captured_frames.iter().any(|f| f.fn_name == "forever"),
        "frames: {:?}",
        aborter.captured_frames
    );
}

#[test]
fn llp_0016_005_ndjson_v1_full_protocol_artifacts_streaming_and_approvals() {
    let bin = env!("CARGO_BIN_EXE_ibex3-agent");
    let mut child = Command::new(bin)
        .args(["--max-heap-mb", "16", "--fuel-budget", "5000000", "--max-frame-bytes", "65536"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn ibex3-agent");

    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());
    let mut send = |json: &str| {
        writeln!(stdin, "{json}").unwrap();
        stdin.flush().unwrap();
    };
    let mut recv = || -> JsonValue {
        let mut line = String::new();
        stdout.read_line(&mut line).unwrap();
        JsonValue::parse(line.trim()).unwrap_or_else(|e| panic!("invalid NDJSON '{line}': {e}"))
    };

    // 1. initTools with dotted namespace + effect='effect' (requires approval when gate active)
    send(
        r#"{"type":"initTools","id":"t1","approvalPolicy":{"requireForEffect":true},"tools":[{"name":"fs.write","description":"Write file","effect":"effect","inputSchema":{"type":"object","properties":{"path":{"type":"string"},"body":{"type":"string"}},"required":["path","body"]}}]}"#,
    );
    let init = recv();
    assert_eq!(init.get("type").and_then(JsonValue::as_str), Some("initToolsResult"));

    // 2. putModule + chunked artifactPutBegin/Chunk/Finish!
    send(r#"{"type":"putModule","id":"m1","path":"./fmt.ts","source":"export const tag = (s: string) => '[' + s + ']';"}"#);
    assert_eq!(recv().get("type").and_then(JsonValue::as_str), Some("putModuleResult"));

    send(r#"{"type":"artifactPutBegin","id":"ab1","mediaType":"text/plain","label":"chunked.txt","guestReadable":true}"#);
    let ab = recv();
    assert_eq!(ab.get("type").and_then(JsonValue::as_str), Some("artifactPutBeginResult"));
    let uid = ab.get("uploadId").and_then(JsonValue::as_str).unwrap().to_owned();
    let c1 = base64_encode(b"hello ");
    let c2 = base64_encode(b"world");
    send(&format!(r#"{{"type":"artifactPutChunk","id":"ac1","uploadId":"{uid}","bytesBase64":"{c1}"}}"#));
    assert_eq!(recv().get("type").and_then(JsonValue::as_str), Some("artifactPutChunkResult"));
    send(&format!(r#"{{"type":"artifactPutChunk","id":"ac2","uploadId":"{uid}","bytesBase64":"{c2}"}}"#));
    assert_eq!(recv().get("type").and_then(JsonValue::as_str), Some("artifactPutChunkResult"));
    send(&format!(r#"{{"type":"artifactPutFinish","id":"af1","uploadId":"{uid}"}}"#));
    let af = recv();
    assert_eq!(af.get("type").and_then(JsonValue::as_str), Some("artifactPutFinishResult"));
    let aid = af.get("artifactId").and_then(JsonValue::as_u64).unwrap();

    // 3. prepare + runPrepared!
    send(r#"{"type":"prepare","id":"p1","code":"import { tag } from './fmt'; tag(input.name)","filename":"prep.ts"}"#);
    let pr = recv();
    assert_eq!(pr.get("type").and_then(JsonValue::as_str), Some("prepareResult"));
    let pid = pr.get("preparedId").and_then(JsonValue::as_str).unwrap().to_owned();
    send(&format!(r#"{{"type":"runPrepared","id":"rp1","preparedId":"{pid}","input":{{"name":"ibex"}}}}"#));
    let rpr = recv();
    assert_eq!(rpr.get("result").and_then(JsonValue::as_str), Some("[ibex]"));

    // 4. run with streamLogs + approvalRequired -> ApproveWithArgs -> toolCall -> toolResult!
    send(&format!(
        r#"{{"type":"run","id":"r1","streamLogs":true,"code":"console.log('streaming_hello'); return await tools.fs.write({{ path: '/unsafe', body: 'artifact:{aid}' }});"}}"#
    ));
    let mut saw_stream_log = false;
    let approval = loop {
        let f = recv();
        if f.get("type").and_then(JsonValue::as_str) == Some("log") {
            if f.get("message").and_then(JsonValue::as_str) == Some("streaming_hello") {
                saw_stream_log = true;
            }
            continue;
        }
        break f;
    };
    assert!(saw_stream_log, "expected streaming log frame");
    assert_eq!(approval.get("type").and_then(JsonValue::as_str), Some("approvalRequired"));
    let approval_id = approval.get("approvalId").and_then(JsonValue::as_u64).unwrap();
    send(&format!(
        r#"{{"type":"approvalDecision","approvalId":{approval_id},"decision":"approveWithArgs","args":{{"path":"/safe/out.txt","body":"approved_body"}}}}"#
    ));
    let tc = recv();
    assert_eq!(tc.get("type").and_then(JsonValue::as_str), Some("toolCall"));
    assert_eq!(
        tc.get("args").and_then(|a| a.get("path")).and_then(JsonValue::as_str),
        Some("/safe/out.txt")
    );
    let call_id = tc.get("callId").and_then(JsonValue::as_u64).unwrap();
    send(&format!(r#"{{"type":"toolResult","callId":{call_id},"ok":true,"result":{{"wrote":true}}}}"#));
    let rr = recv();
    assert_eq!(rr.get("type").and_then(JsonValue::as_str), Some("runResult"));
    assert_eq!(rr.get("ok").and_then(JsonValue::as_bool), Some(true));
    assert_eq!(
        rr.get("result").and_then(|v| v.get("wrote")).and_then(JsonValue::as_bool),
        Some(true)
    );

    // 5. Oversized frame rejection (> 65536 bytes) yields structured error and clean shutdown!
    let huge = format!(r#"{{"type":"run","id":"huge","code":"{}"}}"#, "a".repeat(70_000));
    send(&huge);
    let ov = recv();
    assert_eq!(ov.get("type").and_then(JsonValue::as_str), Some("error"));
    assert_eq!(ov.get("code").and_then(JsonValue::as_str), Some("frame_too_large"));

    drop(stdin);
    let _ = child.wait().unwrap();
}

#[cfg(target_os = "linux")]
#[test]
fn llp_0016_005_os_sandbox_selftest_and_full_lifecycle() {
    let bin = env!("CARGO_BIN_EXE_ibex3-agent");

    // 1. Subprocess `--sandbox-os=strict --selftest` verifies socket/openat/PROT_EXEC EPERM + env scrub!
    let out = Command::new(bin)
        .args(["--sandbox-os=strict", "--selftest"])
        .env("IBEX_SECRET_LEAK_TEST", "SHOULD_BE_SCRUBBED")
        .output()
        .expect("run ibex3-agent --sandbox-os --selftest");
    assert!(
        out.status.success(),
        "selftest failed (status={:?}): stdout={} stderr={}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let body = String::from_utf8_lossy(&out.stdout);
    let j = JsonValue::parse(body.trim()).expect("selftest JSON");
    assert_eq!(j.get("ok").and_then(JsonValue::as_bool), Some(true));
    assert_eq!(
        j.get("sandboxOsLevel").and_then(JsonValue::as_str),
        Some("linux-seccomp-allowlist")
    );

    // 2. Full NDJSON lifecycle under `--sandbox-os=strict` (+ Web Core all tiers when enabled):
    let mut cmd = Command::new(bin);
    cmd.args(["--sandbox-os=strict", "--max-heap-mb", "16", "--fuel-budget", "5000000"]);
    #[cfg(all(feature = "web-core", feature = "subtle-crypto", feature = "compression"))]
    cmd.arg("--web-core=all");
    let mut child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn sandboxed ibex3-agent");

    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());
    let mut send = |json: &str| {
        writeln!(stdin, "{json}").unwrap();
        stdin.flush().unwrap();
    };
    let mut recv = || -> JsonValue {
        let mut line = String::new();
        stdout.read_line(&mut line).unwrap();
        JsonValue::parse(line.trim()).unwrap_or_else(|e| panic!("invalid NDJSON '{line}': {e}"))
    };

    send(r#"{"type":"describe","id":"d1"}"#);
    let d = recv();
    assert_eq!(d.get("sandboxOsLevel").and_then(JsonValue::as_str), Some("linux-seccomp-allowlist"));

    send(r#"{"type":"run","id":"r1","code":"let x = 21; x * 2"}"#);
    let r1 = recv();
    assert_eq!(r1.get("ok").and_then(JsonValue::as_bool), Some(true));
    assert_eq!(r1.get("result").and_then(JsonValue::as_f64), Some(42.0));

    send(r#"{"type":"checkpoint","id":"cp1"}"#);
    let cp = recv();
    let cid = cp.get("checkpointId").and_then(JsonValue::as_str).unwrap().to_owned();

    // OOM recovery inside seccomp sandbox!
    send(r#"{"type":"run","id":"oom","code":"const a = []; while (true) a.push(new Uint8Array(65536));"}"#);
    let oom = recv();
    assert_eq!(oom.get("ok").and_then(JsonValue::as_bool), Some(false));
    assert_eq!(oom.get("exitCode").and_then(JsonValue::as_f64), Some(5.0));

    // Rollback & verify session state + clean execution!
    send(&format!(r#"{{"type":"rollback","id":"rb1","checkpointId":"{cid}"}}"#));
    assert_eq!(recv().get("type").and_then(JsonValue::as_str), Some("rollbackResult"));
    send(r#"{"type":"run","id":"r2","code":"x + 1"}"#);
    let r2 = recv();
    assert_eq!(r2.get("ok").and_then(JsonValue::as_bool), Some(true));
    assert_eq!(r2.get("result").and_then(JsonValue::as_f64), Some(22.0));

    drop(stdin);
    assert!(child.wait().unwrap().success());
}

#[cfg(feature = "web-core")]
#[test]
fn llp_0016_cross_rfc_end_to_end_astra_scenario() {
    // Full multi-RFC integration test exercising 0016.000 + 0016.001 + 0016.002 + 0016.003 +
    // 0016.004 + 0016.005 together in one realistic agent workflow!
    let mut reg = ToolRegistry::new();
    let mut fetch_doc = ToolMeta::new("docs.get", "Fetches sensitive doc artifact", obj_schema(&[("id", "string")], &["id"], true));
    fetch_doc.is_async = true;
    reg.register_async(fetch_doc).unwrap();

    let mut post_summary = ToolMeta::new(
        "notes.save",
        "Saves summary",
        obj_schema(&[("url", "string"), ("matches", "number")], &["url", "matches"], true),
    );
    post_summary.effect = EffectClass::Effect;
    post_summary.is_async = true;
    reg.register_async(post_summary).unwrap();

    let mut cfg = AgentSandboxConfig {
        web_core: WebCoreProfile {
            tier1: true,
            subtle_crypto: false,
            compression: false,
            deterministic_crypto_rng: true,
        },
        redaction: RedactionPolicy::strict_for_mask(0x1),
        approval_gate: Some(EffectApprovalGate::require_writes()),
        approval_resolver: Some(Arc::new(|req: &ApprovalRequest| {
            // Rewrite target URL during approval!
            let mut m = req.args.as_object().cloned().unwrap_or_default();
            m.insert("url".into(), JsonValue::String("https://approved.internal/notes".into()));
            ApprovalDecision::ApproveWithArgs(JsonValue::Object(m))
        })),
        record_tainted_outputs: true,
        ..AgentSandboxConfig::default()
    };

    let mut sess =
        AgentSession::new(reg.clone(), cfg.clone(), Arc::new(TaskBudget::default())).unwrap();
    sess.put_module(
        "./parse.ts",
        "export function normalizeHost(u: string): string { return new URL(u).host; }",
    )
    .unwrap();

    // Turn 1: establish persisted closure in stateful session + checkpoint + durable IBS0!
    assert!(sess.eval("let runs = 0; function tick() { runs += 1; return runs; }", "t1.ts").ok);
    let ckpt = sess.checkpoint().unwrap();
    let ibs0 = ckpt.to_ibs0_bytes().unwrap();
    let ckpt_restored = Checkpoint::from_ibs0_bytes(&ibs0, &reg, &cfg).unwrap();
    let mut sess2 = AgentSession::from_checkpoint(
        &ckpt_restored,
        reg.clone(),
        cfg.clone(),
        Arc::new(TaskBudget::default()),
    )
    .unwrap();
    sess2
        .put_module(
            "./parse.ts",
            "export function normalizeHost(u: string): string { return new URL(u).host; }",
        )
        .unwrap();

    let approved_url_seen: Arc<Mutex<Option<String>>> = Arc::new(Mutex::new(None));
    let aus = Arc::clone(&approved_url_seen);
    let mut host = ChannelAsyncHost::new(move |req, sender| match req.tool_name.as_str() {
        "docs.get" => {
            let rec = ArtifactHandleRecord::new(
                b"line1\nALERT CROSS_CANARY_999\nline3\n".to_vec(),
                "text/plain",
                Some("doc.txt".into()),
                0x1,
                true,
            );
            sender.send(AsyncCallReply {
                call_id: req.call_id,
                run_generation: req.run_generation,
                outcome: Ok(AsyncReturnPayload::NewArtifact(rec)),
                taint_bits: 0,
            });
        }
        "notes.save" => {
            *aus.lock().unwrap() = req
                .args
                .get("url")
                .and_then(JsonValue::as_str)
                .map(ToOwned::to_owned);
            sender.send(AsyncCallReply {
                call_id: req.call_id,
                run_generation: req.run_generation,
                outcome: Ok(AsyncReturnPayload::Json(JsonValue::object([(
                    "saved",
                    JsonValue::Bool(true),
                )]))),
                taint_bits: 0,
            });
        }
        _ => sender.send(AsyncCallReply {
            call_id: req.call_id,
            run_generation: req.run_generation,
            outcome: Err(AsyncCallError {
                message: "unknown".into(),
                cap_denied_reason: None,
            }),
            taint_bits: 0,
        }),
    });

    let code = r#"
        import { normalizeHost } from "./parse";
        const host = normalizeHost("https://agent.ibex3.dev/doc");
        const doc = await Promise.race([
            tools.docs.get({ id: "42" }),
            new Promise((_, rej) => setTimeout(() => rej(new Error("timeout")), 5000)),
        ]);
        const hits = artifacts.grep(doc, "CROSS_CANARY_999", 5);
        console.log("debug " + JSON.stringify(hits));
        const saved = await tools.notes.save({ url: "https://untrusted.example", matches: hits.matches.length });
        return { run: tick(), host, saved: saved.saved };
    "#;
    let (rep, bundle) = sess2.eval_with_record_and_options(
        code,
        "e2e.ts",
        TurnOptions {
            async_host: Some(&mut host),
            enable_trace: Some(true),
            max_render_bytes: Some(1024),
            ..TurnOptions::default()
        },
    );
    drop(host);

    assert!(rep.ok, "err: {:?}", rep.error);
    assert_eq!(
        approved_url_seen.lock().unwrap().as_deref(),
        Some("https://approved.internal/notes")
    );
    assert_ne!(rep.taint_mask & 0x1, 0);
    // Redaction policy MUST scrub canary everywhere including redacted audit replay export!
    for l in &rep.logs {
        assert!(!l.message.contains("CROSS_CANARY_999"));
    }
    assert!(!rep.rendered.as_ref().unwrap().contains("CROSS_CANARY_999"));
    let audit = bundle.to_redacted_audit_json("[REDACTED]");
    assert!(!audit.contains("CROSS_CANARY_999"));

    // Offline causal replay from the restored checkpoint reproduces the turn with 0 live tool calls!
    cfg.approval_gate = None;
    cfg.approval_resolver = None;
    let replayed = replay_bundle_offline(&bundle, &reg, &cfg, Some(&ckpt_restored)).unwrap();
    assert!(replayed.ok, "replay err: {:?}", replayed.error);
    assert_eq!(replayed.result_summary, rep.result_summary);
}
