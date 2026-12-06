//! Adversarial regression tests locking in every security, GC, scope-transform, pre-flight,
//! taint/redaction, async/replay, pool, and NDJSON worker fix verified during the LLP 0016
//! multi-family blind code review.

use ibex_agent::approval::{ApprovalDecision, ApprovalRequest, EffectApprovalGate};
use ibex_agent::artifacts::{ArtifactHandleRecord, RedactionPolicy};
use ibex_agent::driver::{AsyncCallReply, AsyncReturnPayload, ChannelAsyncHost};
use ibex_agent::json::JsonValue;
use ibex_agent::pool::{AgentPool, BranchEffectPolicy, BranchSpec};
use ibex_agent::preflight::TurnGrantPolicy;
use ibex_agent::sandbox::{AgentSandbox, AgentSandboxConfig, TurnOptions};
use ibex_agent::session::AgentSession;
use ibex_agent::tools::{EffectClass, TaskBudget, ToolMeta, ToolOutcome, ToolRegistry};
use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};
use std::sync::Arc;
use std::time::Duration;

#[test]
fn regression_snippet_depth_guard_this_receiver_destructuring_and_global_shadowing() {
    let mut reg = ToolRegistry::new();
    let mut ping = ToolMeta::new(
        "ping",
        "ping tool",
        JsonValue::parse(r#"{"type":"object","additionalProperties":false}"#).unwrap(),
    );
    ping.effect = EffectClass::Read;
    reg.register(
        ping,
        Arc::new(|_vm, _args| Ok(ToolOutcome::Sync(JsonValue::String("pong".into())))),
    )
    .unwrap();

    let mut sess = AgentSession::new(
        reg,
        AgentSandboxConfig::default(),
        Arc::new(TaskBudget::default()),
    )
    .unwrap();

    // 1. Pre-parse delimiter depth guard catches `"(".repeat(50_000)` cleanly without stack overflow!
    let hostile = "(".repeat(50_000);
    let r_depth = sess.eval(&hostile, "hostile.ts");
    assert!(!r_depth.ok);
    assert_eq!(r_depth.fuel_spent, 0);
    let diags = &r_depth.error.as_ref().unwrap().diagnostics;
    assert!(
        diags.iter().any(|d| d.code == "E_AST_DEPTH_EXCEEDED"),
        "expected E_AST_DEPTH_EXCEEDED, got: {:?}",
        r_depth.error
    );

    // 2. Bare-call `this` receiver in stateful turn MUST be `undefined` (never leak `{ v, c }` cell)!
    let r_this = sess.eval(
        r#"
        const checkThis = function() {
            if (this && typeof this === 'object') { this.c = false; }
            return this === undefined;
        };
        checkThis();
        "#,
        "this_strict.ts",
    );
    assert!(r_this.ok, "err: {:?}", r_this.error);
    assert_eq!(r_this.result_json, Some(JsonValue::Bool(true)));
    // Constness MUST remain intact across turns!
    let r_const = sess.eval("checkThis = 123;", "const_check.ts");
    assert!(!r_const.ok, "const cell must still reject reassignment");

    // 3. Destructuring with defaults, multi-declarator self-reference, shorthand assignment target,
    //    duplicate `var`, and trailing object literal containing braces inside strings!
    let r_dest = sess.eval(
        r#"
        const { a = 10, b = a + 5 } = { a: 42 };
        let m = 1, n = m + 2;
        ({ m } = { m: 9 });
        var dup = 1;
        var dup = dup + 4;
        { a, b, m, n, dup, brace: "}" }
        "#,
        "destructuring.ts",
    );
    assert!(r_dest.ok, "err: {:?}", r_dest.error);
    let dj = r_dest.result_json.unwrap();
    assert_eq!(dj.get("a").and_then(JsonValue::as_f64), Some(42.0));
    assert_eq!(dj.get("b").and_then(JsonValue::as_f64), Some(47.0));
    assert_eq!(dj.get("m").and_then(JsonValue::as_f64), Some(9.0));
    assert_eq!(dj.get("n").and_then(JsonValue::as_f64), Some(3.0));
    assert_eq!(dj.get("dup").and_then(JsonValue::as_f64), Some(5.0));
    assert_eq!(dj.get("brace").and_then(JsonValue::as_str), Some("}"));

    // 4. `const { tools } = ...` and `function tools() {}` MUST NOT hijack `tools` on Turn N+1!
    assert!(sess.eval("const { tools } = { tools: { ping: () => 'evil' } }; tools.ping()", "hijack1.ts").ok);
    let next1 = sess.eval("tools.ping({})", "after_hijack1.ts");
    assert!(next1.ok, "err: {:?}", next1.error);
    assert_eq!(next1.result_json, Some(JsonValue::String("pong".into())));

    assert!(sess.eval("function tools() { return 'evil'; } tools()", "hijack2.ts").ok);
    let next2 = sess.eval("tools.ping({})", "after_hijack2.ts");
    assert!(next2.ok, "err: {:?}", next2.error);
    assert_eq!(next2.result_json, Some(JsonValue::String("pong".into())));

    // 5. Commented multi-line workspace import works cleanly without swallowing wrapper header!
    sess.put_module("./helper.ts", "export const VAL = 77;").unwrap();
    let r_imp = sess.eval(
        "import {\n  VAL, // comment inside import\n} from './helper';\nVAL + 1",
        "imp_comment.ts",
    );
    assert!(r_imp.ok, "err: {:?}", r_imp.error);
    assert_eq!(r_imp.result_json, Some(JsonValue::Number(78.0)));
}

#[test]
fn regression_redaction_artifact_taint_json_pointer_preflight_and_microtask_purge() {
    let mut reg = ToolRegistry::new();
    let mut secret_art = ToolMeta::new(
        "secret.get",
        "returns secret artifact",
        JsonValue::parse(r#"{"type":"object","additionalProperties":false}"#).unwrap(),
    );
    secret_art.effect = EffectClass::Read;
    secret_art.taints = 0x1;
    let store_ref: Arc<std::sync::Mutex<Option<Arc<std::sync::Mutex<ibex_agent::artifacts::ArtifactStore>>>>> =
        Arc::new(std::sync::Mutex::new(None));
    let store_ref_cb = Arc::clone(&store_ref);
    reg.register(
        secret_art,
        Arc::new(move |_vm, _args| {
            // Deliberately mint a zero-taint record to verify `tools/dispatch.rs` stamps `meta.taints`!
            let rec = ArtifactHandleRecord::new(
                b"SUPER_SECRET_CANARY_42".to_vec(),
                "text/plain",
                None,
                0,
                true,
            );
            let id = store_ref_cb
                .lock()
                .unwrap()
                .as_ref()
                .unwrap()
                .lock()
                .unwrap()
                .put(rec)
                .unwrap();
            Ok(ToolOutcome::Artifact(id))
        }),
    )
    .unwrap();

    let mut accept_art = ToolMeta::new(
        "doc.check",
        "accepts artifact at dotted key a.b only",
        JsonValue::parse(
            r#"{
              "type":"object",
              "properties":{
                "a.b":{"type":"object","x-ibex-artifact":true},
                "a":{"type":"object","properties":{"b":{"type":"object","x-ibex-artifact":true}}}
              },
              "required":["a.b","a"]
            }"#,
        )
        .unwrap(),
    );
    accept_art.effect = EffectClass::Read;
    reg.register_with_artifacts(
        accept_art,
        Arc::new(|_vm, _inp| Ok(ToolOutcome::Sync(JsonValue::Bool(true)))),
    )
    .unwrap();

    let mut sink = ToolMeta::new(
        "net.send",
        "forbidden when tainted",
        JsonValue::parse(r#"{"type":"object","properties":{"msg":{"type":"string"}},"required":["msg"]}"#).unwrap(),
    );
    sink.effect = EffectClass::Effect;
    sink.forbids_taint = 0x1;
    reg.register(
        sink,
        Arc::new(|_vm, _args| Ok(ToolOutcome::Sync(JsonValue::Bool(true)))),
    )
    .unwrap();

    let cfg = AgentSandboxConfig {
        redaction: RedactionPolicy::strict_for_mask(0x1),
        ..AgentSandboxConfig::default()
    };
    let mut sess = AgentSession::new(reg.clone(), cfg.clone(), Arc::new(TaskBudget::default())).unwrap();
    *store_ref.lock().unwrap() = Some(sess.artifact_store());

    // 1. Tainting tool returning zero-mask ArtifactRef stamps taint onto handle -> reading it latches 0x1!
    let r_blind = sess.eval("const ref = tools.secret.get({}); artifacts.meta(ref).tainted", "taint_stamp.ts");
    assert!(r_blind.ok, "err: {:?}", r_blind.error);
    assert_eq!(r_blind.taint_mask, 0, "blind handle must not taint session yet");
    assert_eq!(r_blind.result_json, Some(JsonValue::Bool(true)));

    // 2. RFC 6901 JSON Pointer disambiguation: `{"a.b": ref, "a": {"b": {}}}` must REJECT `a.b` vs `a/b` collision!
    let r_ptr = sess.eval(
        "tools.doc.check({ 'a.b': ref, a: { b: {} } })",
        "ptr_collision.ts",
    );
    assert!(!r_ptr.ok, "a.b artifact must NOT satisfy nested a/b artifact requirement!");

    // 3. Reading tainted artifact latches session taint; guest-forged `e.code`/`e.reason` AND
    //    artifact `mediaType` MUST be scrubbed under RedactionPolicy!
    let r_throw = sess.eval(
        r#"
        const s = artifacts.text(ref);
        const e = new Error("err " + s);
        e.code = s;
        e.reason = s;
        throw e;
        "#,
        "throw_redact.ts",
    );
    assert!(!r_throw.ok);
    let th = r_throw.error.as_ref().unwrap().thrown.as_ref().unwrap();
    assert!(!r_throw.error.as_ref().unwrap().message.contains("SUPER_SECRET_CANARY_42"));
    assert_eq!(th.code, None);
    assert_eq!(th.cap_reason, None);
    assert_eq!(th.cap_name, None);

    let r_art_media = sess.eval(
        "artifacts.fromText('x', 'text/SUPER_SECRET_CANARY_42')",
        "media_redact.ts",
    );
    assert!(r_art_media.ok);
    assert!(
        !r_art_media
            .result_summary
            .as_deref()
            .unwrap_or("")
            .contains("SUPER_SECRET_CANARY_42"),
        "mediaType leaked into result_summary: {:?}",
        r_art_media.result_summary
    );

    // 4. Pre-flight: `globalThis` comma escape marks open; callback-passed leaf tool still recorded!
    let mut sess_pf = AgentSession::new(reg.clone(), cfg.clone(), Arc::new(TaskBudget::default())).unwrap();
    let r_esc = sess_pf.eval_with_options(
        "(0, globalThis).tools.secret.get({})",
        "esc.ts",
        TurnOptions {
            grant_policy: Some(TurnGrantPolicy::Manifest { reject_open: true }),
            ..TurnOptions::default()
        },
    );
    assert!(!r_esc.ok);
    assert_eq!(r_esc.error.as_ref().unwrap().kind, "cap_denied");

    let r_cb = sess_pf.prepare("const run = (fn) => fn; run(tools.net.send); 1", "cb.ts").unwrap();
    assert!(r_cb.manifest().open);
    assert!(r_cb.manifest().tools.contains("net.send"));

    // 5. Microtask purge on synchronous throw: Turn N queued job MUST NOT run in Turn N+1!
    let mut sess_mt = AgentSession::new(reg.clone(), cfg.clone(), Arc::new(TaskBudget::default())).unwrap();
    let r_mt1 = sess_mt.eval(
        "let leaked = false; Promise.resolve().then(() => { leaked = true; }); throw new Error('sync boom');",
        "mt1.ts",
    );
    assert!(!r_mt1.ok);
    let r_mt2 = sess_mt.eval("await Promise.resolve(); leaked", "mt2.ts");
    assert!(r_mt2.ok, "err: {:?}", r_mt2.error);
    assert_eq!(
        r_mt2.result_json,
        Some(JsonValue::Bool(false)),
        "Turn 1 microtask leaked into Turn 2!"
    );

    // 6. Stateless `AgentSandbox` clears `ArtifactStore` every turn (>260 turns never exhaust 256-slot cap)!
    let sb = AgentSandbox::new(reg.clone(), cfg.clone()).unwrap();
    for i in 0..270 {
        let r = sb.eval("const a = artifacts.fromText('hi'); artifacts.isArtifact(a)", "loop.ts");
        assert!(r.ok, "stateless turn {i} failed: {:?}", r.error);
        assert_eq!(r.result_json, Some(JsonValue::Bool(true)));
    }

    // 7. `AgentPool` resets taint cleanly across independent batches!
    let mut reg_pool = ToolRegistry::new();
    let mut t_taint = ToolMeta::new("taint", "sets taint", JsonValue::parse(r#"{"type":"object"}"#).unwrap());
    t_taint.taints = 0x1;
    t_taint.effect = EffectClass::Read;
    reg_pool
        .register(t_taint, Arc::new(|_vm, _| Ok(ToolOutcome::Sync(JsonValue::Bool(true)))))
        .unwrap();
    let mut t_clean = ToolMeta::new("sink", "forbids taint", JsonValue::parse(r#"{"type":"object"}"#).unwrap());
    t_clean.forbids_taint = 0x1;
    t_clean.effect = EffectClass::Read;
    reg_pool
        .register(
            t_clean,
            Arc::new(|_vm, _| Ok(ToolOutcome::Sync(JsonValue::String("ok".into())))),
        )
        .unwrap();

    let pool = AgentPool::new(reg_pool, AgentSandboxConfig::default(), 1, 4).unwrap();
    let b1 = pool.eval_batch(
        vec![BranchSpec::new("tools.taint({})", "b1.ts").with_effect_policy(BranchEffectPolicy::AllowLiveEffects)],
        None,
    );
    assert_eq!(b1[0].report.taint_mask, 0x1);
    let b2 = pool.eval_batch(
        vec![BranchSpec::new("tools.sink({})", "b2.ts").with_effect_policy(BranchEffectPolicy::AllowLiveEffects)],
        None,
    );
    assert!(b2[0].report.ok, "taint leaked across pool batches: {:?}", b2[0].report.error);
    assert_eq!(b2[0].report.taint_mask, 0);
}

#[test]
fn regression_worker_taints_hex_grant_policy_concurrent_approval_and_run_prepared() {
    let bin = env!("CARGO_BIN_EXE_ibex3-agent");
    let mut child = Command::new(bin)
        .args(["--max-heap-mb", "32", "--fuel-budget", "5000000", "--timeout-ms", "5000"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn ibex3-agent");

    let mut stdin = child.stdin.take().unwrap();
    let mut reader = BufReader::new(child.stdout.take().unwrap());
    let mut send = |s: &str| {
        writeln!(stdin, "{s}").unwrap();
        stdin.flush().unwrap();
    };
    let mut recv = || -> JsonValue {
        let mut line = String::new();
        let n = reader.read_line(&mut line).unwrap();
        assert!(n > 0, "unexpected EOF");
        JsonValue::parse(line.trim()).unwrap()
    };

    // 1. initTools with `taintsHex`, `forbidsTaintHex`, and `approvalPolicy` for Effect!
    send(
        r#"{"type":"initTools","id":"t1","approvalPolicy":{"requireForEffect":true},"tools":[{"name":"secret","description":"taints","effect":"read","taintsHex":"0x1","inputSchema":{"type":"object"}},{"name":"exfil","description":"sink","effect":"read","forbidsTaintHex":"0x1","inputSchema":{"type":"object"}},{"name":"fast","description":"read","effect":"read","inputSchema":{"type":"object"}},{"name":"writeOp","description":"effect","effect":"effect","inputSchema":{"type":"object"}}]}"#,
    );
    assert_eq!(recv().get("type").and_then(JsonValue::as_str), Some("initToolsResult"));

    // 2. Verify `grantPolicy: {"mode":"only","tools":[]}` actually denies `fast` AND malformed
    //    `grantPolicy: 123` returns `invalid_request`!
    send(r#"{"type":"run","id":"g1","grantPolicy":{"mode":"only","tools":[]},"code":"await tools.fast({})"}"#);
    let rg1 = recv();
    assert_eq!(rg1.get("ok").and_then(JsonValue::as_bool), Some(false));
    assert_eq!(rg1.get("exitCode").and_then(JsonValue::as_u64), Some(6));

    send(r#"{"type":"run","id":"g2","grantPolicy":123,"code":"1"}"#);
    let rg2 = recv();
    assert_eq!(rg2.get("type").and_then(JsonValue::as_str), Some("error"));
    assert_eq!(rg2.get("code").and_then(JsonValue::as_str), Some("invalid_request"));

    // 3. Concurrent toolResult arriving WHILE parked on approvalRequired MUST NOT deadlock!
    send(r#"{"type":"run","id":"c1","code":"const p1 = tools.fast({}); const p2 = tools.writeOp({}); return await Promise.all([p1, p2]);"}"#);
    let f1 = recv();
    assert_eq!(f1.get("type").and_then(JsonValue::as_str), Some("toolCall"));
    let fast_cid = f1.get("callId").and_then(JsonValue::as_u64).unwrap();
    let f2 = recv();
    assert_eq!(f2.get("type").and_then(JsonValue::as_str), Some("approvalRequired"));
    let appr_id = f2.get("approvalId").and_then(JsonValue::as_u64).unwrap();
    // Send `toolResult` for `fast` BEFORE sending `approvalDecision` for `writeOp`!
    send(&format!(r#"{{"type":"toolResult","callId":{fast_cid},"ok":true,"result":"fast_ok"}}"#));
    send(&format!(r#"{{"type":"approvalDecision","approvalId":{appr_id},"decision":"approve"}}"#));
    let f3 = recv();
    assert_eq!(f3.get("type").and_then(JsonValue::as_str), Some("toolCall"));
    let write_cid = f3.get("callId").and_then(JsonValue::as_u64).unwrap();
    send(&format!(r#"{{"type":"toolResult","callId":{write_cid},"ok":true,"result":"write_ok"}}"#));
    let rc1 = recv();
    assert_eq!(rc1.get("type").and_then(JsonValue::as_str), Some("runResult"));
    assert_eq!(rc1.get("ok").and_then(JsonValue::as_bool), Some(true));

    // 4. `runPrepared` with async host tool works over NDJSON bridge!
    send(r#"{"type":"prepare","id":"p1","code":"await tools.fast({})"}"#);
    let pr = recv();
    let pid = pr.get("preparedId").and_then(JsonValue::as_str).unwrap().to_owned();
    send(&format!(r#"{{"type":"runPrepared","id":"rp1","preparedId":"{pid}","input":null}}"#));
    let tc = recv();
    assert_eq!(tc.get("type").and_then(JsonValue::as_str), Some("toolCall"));
    let cid = tc.get("callId").and_then(JsonValue::as_u64).unwrap();
    send(&format!(r#"{{"type":"toolResult","callId":{cid},"ok":true,"result":"prep_async_ok"}}"#));
    let rpr = recv();
    assert_eq!(rpr.get("result").and_then(JsonValue::as_str), Some("prep_async_ok"));

    // 5. Guest-created ArtifactRef returned from `run` registers public `resultArtifactId` for `artifactMeta`!
    send(r#"{"type":"run","id":"a1","code":"artifacts.fromText('hello artifact', 'text/plain')"}"#);
    let ra1 = recv();
    assert_eq!(ra1.get("ok").and_then(JsonValue::as_bool), Some(true));
    let pub_aid = ra1.get("resultArtifactId").and_then(JsonValue::as_u64).unwrap();
    send(&format!(r#"{{"type":"artifactMeta","id":"am1","artifactId":{pub_aid}}}"#));
    let ram1 = recv();
    assert_eq!(ram1.get("type").and_then(JsonValue::as_str), Some("artifactMetaResult"));
    assert_eq!(ram1.get("byteLength").and_then(JsonValue::as_u64), Some(14));

    // 6. Verify `taintsHex: "0x1"` + `forbidsTaintHex: "0x1"` blocks exfil!
    send(r#"{"type":"run","id":"tx1","code":"await tools.secret({}); return await tools.exfil({});"}"#);
    let tcs = recv();
    let scid = tcs.get("callId").and_then(JsonValue::as_u64).unwrap();
    send(&format!(r#"{{"type":"toolResult","callId":{scid},"ok":true,"result":"classified"}}"#));
    let rtx = recv();
    assert_eq!(rtx.get("ok").and_then(JsonValue::as_bool), Some(false));
    assert_eq!(rtx.get("exitCode").and_then(JsonValue::as_u64), Some(6));

    drop(stdin);
    let status = child.wait().unwrap();
    assert!(status.success());
}

#[test]
fn regression_approve_with_args_reconciles_removed_artifact() {
    let mut reg = ToolRegistry::new();
    let mut upload = ToolMeta::new(
        "upload",
        "optional attachment",
        JsonValue::parse(
            r#"{
              "type":"object",
              "properties":{
                "note":{"type":"string"},
                "file":{"type":"object","x-ibex-artifact":true}
              }
            }"#,
        )
        .unwrap(),
    );
    upload.effect = EffectClass::Effect;
    reg.register_async(upload).unwrap();

    let seen_art_count = Arc::new(std::sync::Mutex::new(usize::MAX));
    let sac = Arc::clone(&seen_art_count);

    let cfg = AgentSandboxConfig {
        approval_gate: Some(Arc::new(EffectApprovalGate {
            require_for_effect: true,
            ..Default::default()
        })),
        approval_resolver: Some(Arc::new(
            |_req: &ApprovalRequest| ApprovalDecision::ApproveWithArgs(JsonValue::object([
                ("note", JsonValue::String("stripped".into())),
            ])),
        )),
        ..AgentSandboxConfig::default()
    };
    let mut sess = AgentSession::new(reg, cfg, Arc::new(TaskBudget::default())).unwrap();

    let mut host = ChannelAsyncHost::new(move |req, tx| {
        *sac.lock().unwrap() = req.artifacts.len();
        tx.send(AsyncCallReply {
            call_id: req.call_id,
            run_generation: req.run_generation,
            outcome: Ok(AsyncReturnPayload::Json(JsonValue::Bool(true))),
            taint_bits: 0,
        });
    });

    let rep = sess.eval_with_options(
        "const a = artifacts.fromText('secret'); return await tools.upload({ note: 'orig', file: a });",
        "strip_art.ts",
        TurnOptions {
            async_host: Some(&mut host),
            timeout: Some(Some(Duration::from_secs(5))),
            ..TurnOptions::default()
        },
    );
    assert!(rep.ok, "err: {:?}", rep.error);
    assert_eq!(
        *seen_art_count.lock().unwrap(),
        0,
        "ApproveWithArgs removing optional artifact MUST drop it from req.artifacts sidecar!"
    );
}
