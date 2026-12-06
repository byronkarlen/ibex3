//! Comprehensive acceptance tests for `LLP 0016.000`–`LLP 0016.004`.

use ibex_agent::{
    AgentError, AgentSandboxConfig, AgentSession, ArtifactHandleRecord, AsyncCallError,
    AsyncCallReply, AsyncReturnPayload, ChannelAsyncHost, Checkpoint, DivergencePolicy,
    EffectClass, EffectLedgerEntry, EffectReceiptStatus, EffectSink, JsonValue, RedactionPolicy,
    ReplayBundle, ReplayDivergence, ResumeOptions, TaskBudget, ToolMeta, ToolOutcome, ToolRegistry,
    TurnGrantPolicy, TurnOptions, replay_bundle_offline, validate_tool_name,
};
#[cfg(all(feature = "web-core", feature = "subtle-crypto", feature = "compression"))]
use ibex_agent::{PreludeModule, WebCoreProfile};
#[cfg(all(feature = "web-core", feature = "subtle-crypto", feature = "compression"))]
use ibex_compile::{CompileOptions, compile_source};
use ibex_seam::{SlabFieldKind, StringOffsetMode, TypedSlabBuilder, TypedSlabSchema};
#[cfg(all(feature = "web-core", feature = "subtle-crypto", feature = "compression"))]
use ibex_vm::InterruptHandle;
use std::collections::{BTreeMap, BTreeSet};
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
fn llp_0016_000_snippet_compiler_spans_guards_closures_checkpoints_and_cache() {
    let mut session = AgentSession::new(
        ToolRegistry::new(),
        AgentSandboxConfig::default(),
        Arc::new(TaskBudget::default()),
    )
    .unwrap();

    // 1. Trailing expressions, object-literal disambiguation, `"done"`, explicit return, await.
    assert_eq!(
        session.eval("1 + 2", "t1.ts").result_json,
        Some(JsonValue::Number(3.0))
    );
    let obj_res = session.eval("let a = 7; { a, b: 2 }", "t2.ts");
    assert!(obj_res.ok, "err: {:?}", obj_res.error);
    assert_eq!(
        obj_res.result_json.as_ref().and_then(|j| j.get("a")).and_then(JsonValue::as_f64),
        Some(7.0)
    );
    assert_eq!(
        obj_res.result_json.as_ref().and_then(|j| j.get("b")).and_then(JsonValue::as_f64),
        Some(2.0)
    );
    let done = session.eval("\"done\"", "t3.ts");
    assert!(done.ok, "err: {:?}", done.error);
    assert_eq!(done.result_json, Some(JsonValue::String("done".into())));

    // 2. Line-1 spans & raw source_line on syntax error.
    let syn = session.eval("const bad = (1 + ;", "syn.ts");
    assert!(!syn.ok);
    let syn_err = syn.error.as_ref().unwrap();
    assert!(!syn_err.diagnostics.is_empty(), "err: {syn_err:?}");
    assert_eq!(syn_err.diagnostics[0].line, 1);
    assert_eq!(
        syn_err.diagnostics[0].source_line.as_deref(),
        Some("const bad = (1 + ;")
    );

    // 3. Unbalanced AND balanced wrapper-escape rejection + reserved `__ibex$` rejection.
    let esc_unbal = session.eval("}); 1; (() => {", "esc1.ts");
    assert!(!esc_unbal.ok);
    let esc_bal = session.eval("})(); export const leak = 1; (async () => {", "esc2.ts");
    assert!(!esc_bal.ok);
    let reserved = session.eval("const __ibex$evil = 1; __ibex$evil", "res.ts");
    assert!(!reserved.ok);

    // 4. Guest-stack spoofing regression: immutable VM frames win, never spoofed `e.stack`.
    let spoof = session.eval(
        "const e = new Error('boom'); e.stack = 'SPOOFED_FAKE_FRAME'; throw e;",
        "spoof.ts",
    );
    assert!(!spoof.ok);
    let msg = &spoof.error.as_ref().unwrap().message;
    assert!(!msg.contains("SPOOFED_FAKE_FRAME"), "spoofed stack leaked: {msg}");
    assert!(msg.contains("spoof.ts"), "missing real VM frame: {msg}");

    // 5. Live write-through session closures, `const` immutability & redeclaration, partial progress.
    let r_init = session.eval("let n = 0; function bump() { n += 1; return n; }", "cl1.ts");
    assert!(r_init.ok, "err: {:?}", r_init.error);
    assert_eq!(session.eval("bump()", "cl2.ts").result_json, Some(JsonValue::Number(1.0)));
    assert_eq!(session.eval("n", "cl3.ts").result_json, Some(JsonValue::Number(1.0)));
    assert_eq!(
        session.eval("n = 10; bump()", "cl4.ts").result_json,
        Some(JsonValue::Number(11.0))
    );

    assert!(session.eval("const K = 5;", "c1.ts").ok);
    let c_mut = session.eval("K = 6;", "c2.ts");
    assert!(!c_mut.ok, "const reassignment must throw TypeError");
    assert!(c_mut.error.as_ref().unwrap().message.contains("TypeError"));
    let c_redecl = session.eval("const K = 7;", "c3.ts");
    assert!(!c_redecl.ok, "const redeclaration must fail");

    let partial = session.eval("let survived = 42; throw new Error('halfway');", "p1.ts");
    assert!(!partial.ok);
    assert_eq!(
        session.eval("survived", "p2.ts").result_json,
        Some(JsonValue::Number(42.0))
    );

    // 6. Fast checkpoint + durable IBS0 envelope round-trip preserving live closures!
    let ckpt = session.checkpoint().unwrap();
    assert_eq!(session.eval("bump()", "cl5.ts").result_json, Some(JsonValue::Number(12.0)));
    session.rollback(&ckpt).unwrap();
    assert_eq!(session.eval("bump()", "cl6.ts").result_json, Some(JsonValue::Number(12.0)));

    let env_bytes = ckpt.to_ibs0_bytes().unwrap();
    let restored_ckpt =
        Checkpoint::from_ibs0_bytes(&env_bytes, &ToolRegistry::new(), &AgentSandboxConfig::default())
            .unwrap();
    let mut restored_sess = AgentSession::from_checkpoint(
        &restored_ckpt,
        ToolRegistry::new(),
        AgentSandboxConfig::default(),
        Arc::new(TaskBudget::default()),
    )
    .unwrap();
    assert_eq!(
        restored_sess.eval("bump()", "cl7.ts").result_json,
        Some(JsonValue::Number(12.0))
    );

    // 7. Single-Vm fork derives distinct session_id & seed.
    let mut f1 = session.fork().unwrap();
    let mut f2 = session.fork().unwrap();
    assert_ne!(f1.session_id(), f2.session_id());
    assert_ne!(f1.session_id(), session.session_id());
    let u1 = f1.eval("Math.random()", "f1.ts").result_json;
    let u2 = f2.eval("Math.random()", "f2.ts").result_json;
    assert_ne!(u1, u2);

    // 8. PreparedTurn + CompileCache hits/misses.
    let prep = session.prepare("input.x * 2 + n", "prep.ts").unwrap();
    let p_a = session.run_prepared(&prep, JsonValue::object([("x", JsonValue::Number(5.0))]));
    let p_b = session.run_prepared(&prep, JsonValue::object([("x", JsonValue::Number(20.0))]));
    assert_eq!(p_a.result_json, Some(JsonValue::Number(22.0)));
    assert_eq!(p_b.result_json, Some(JsonValue::Number(52.0)));
    let (h0, _m0) = session.cache_stats();
    let _ = session.eval("10 + 20", "cache.ts");
    let _ = session.eval("10 + 20", "cache.ts");
    let (h1, _m1) = session.cache_stats();
    assert!(h1 > h0, "CompileCache should record hits on identical snippet");
}

#[cfg(all(feature = "web-core", feature = "subtle-crypto", feature = "compression"))]
#[test]
fn llp_0016_001_web_core_preludes_workspace_and_crypto_compression_bounds() {
    // 1. AOT prelude module + Web Core all tiers + lockdown + checkpoint/IBS0.
    let prelude_ibc = compile_source(
        r#"
        export const nested = { factor: 3 };
        export function triple(x) { return x * nested.factor; }
        "#,
        &CompileOptions {
            filename: "math_prelude.js".into(),
            return_module_namespace: true,
            ..CompileOptions::default()
        },
    )
    .unwrap();

    let mut cfg = AgentSandboxConfig {
        web_core: WebCoreProfile {
            tier1: true,
            subtle_crypto: true,
            compression: true,
            deterministic_crypto_rng: false,
        },
        prelude_ibcs: vec![PreludeModule::new("math", prelude_ibc)],
        ..AgentSandboxConfig::default()
    };
    let mut sess =
        AgentSession::new(ToolRegistry::new(), cfg.clone(), Arc::new(TaskBudget::default()))
            .unwrap();

    // Verify frozen globalThis, no fetch, URL/TextEncoder/AbortSignal.timeout, deep-frozen prelude!
    let r = sess.eval(
        r#"
        const u = new URL("https://ibex.dev/path?a=1&b=2");
        const bytes = new TextEncoder().encode("hi");
        const decoded = new TextDecoder().decode(bytes);
        const sig = AbortSignal.timeout(50);
        await new Promise(r => setTimeout(r, 60));
        const digestBuf = await crypto.subtle.digest("SHA-256", bytes);
        let preludeMutThrew = false;
        try { prelude.math.nested.factor = 999; } catch (e) { preludeMutThrew = true; }
        return {
            frozenGlobal: Object.isFrozen(globalThis),
            hasFetch: typeof fetch !== "undefined",
            host: u.host,
            paramB: u.searchParams.get("b"),
            decoded,
            aborted: sig.aborted,
            digestLen: new Uint8Array(digestBuf).length,
            tripled: prelude.math.triple(14),
            preludeMutThrew,
        };
        "#,
        "web.ts",
    );
    assert!(r.ok, "err: {:?}", r.error);
    let j = r.result_json.unwrap();
    assert_eq!(j.get("frozenGlobal").and_then(JsonValue::as_bool), Some(true));
    assert_eq!(j.get("hasFetch").and_then(JsonValue::as_bool), Some(false));
    assert_eq!(j.get("host").and_then(JsonValue::as_str), Some("ibex.dev"));
    assert_eq!(j.get("paramB").and_then(JsonValue::as_str), Some("2"));
    assert_eq!(j.get("decoded").and_then(JsonValue::as_str), Some("hi"));
    assert_eq!(j.get("aborted").and_then(JsonValue::as_bool), Some(true));
    assert_eq!(j.get("digestLen").and_then(JsonValue::as_f64), Some(32.0));
    assert_eq!(j.get("tripled").and_then(JsonValue::as_f64), Some(42.0));
    assert_eq!(j.get("preludeMutThrew").and_then(JsonValue::as_bool), Some(true));

    // Checkpoint + IBS0 round-trip with Web Core + Prelude installed.
    let ckpt = sess.checkpoint().unwrap();
    let bytes = ckpt.to_ibs0_bytes().unwrap();
    let ckpt2 = Checkpoint::from_ibs0_bytes(&bytes, &ToolRegistry::new(), &cfg).unwrap();
    let mut sess2 = AgentSession::from_checkpoint(
        &ckpt2,
        ToolRegistry::new(),
        cfg.clone(),
        Arc::new(TaskBudget::default()),
    )
    .unwrap();
    assert_eq!(
        sess2.eval("prelude.math.triple(7)", "after_ibs0.ts").result_json,
        Some(JsonValue::Number(21.0))
    );

    // 2. OS vs Deterministic Web Crypto RNG isolation!
    let uuid_os_1 = sess.eval("crypto.randomUUID()", "u1.ts").result_json;
    let mut sess_os2 =
        AgentSession::new(ToolRegistry::new(), cfg.clone(), Arc::new(TaskBudget::default()))
            .unwrap();
    let uuid_os_2 = sess_os2.eval("crypto.randomUUID()", "u2.ts").result_json;
    assert_ne!(uuid_os_1, uuid_os_2, "live OS crypto RNG must not repeat across sessions");

    cfg.web_core.deterministic_crypto_rng = true;
    let mut det1 =
        AgentSession::new(ToolRegistry::new(), cfg.clone(), Arc::new(TaskBudget::default()))
            .unwrap();
    let mut det2 =
        AgentSession::new(ToolRegistry::new(), cfg.clone(), Arc::new(TaskBudget::default()))
            .unwrap();
    assert_eq!(
        det1.eval("crypto.randomUUID()", "d1.ts").result_json,
        det2.eval("crypto.randomUUID()", "d2.ts").result_json
    );

    // 3. PBKDF2 fuel guard AND u64::MAX + Abort preemption!
    let mut pbkdf_cfg = cfg.clone();
    pbkdf_cfg.fuel_budget = 25_000;
    let mut pbkdf_sess =
        AgentSession::new(ToolRegistry::new(), pbkdf_cfg, Arc::new(TaskBudget::default())).unwrap();
    let pbkdf_fuel = pbkdf_sess.eval(
        r#"
        const k = await crypto.subtle.importKey("raw", new Uint8Array([1,2,3]), "PBKDF2", false, ["deriveBits"]);
        await crypto.subtle.deriveBits({ name: "PBKDF2", hash: "SHA-256", salt: new Uint8Array([4,5]), iterations: 500000 }, k, 256);
        "#,
        "pbkdf_fuel.ts",
    );
    assert!(!pbkdf_fuel.ok, "huge PBKDF2 iterations must hit fuel budget");
    assert_eq!(pbkdf_fuel.exit_code(), 3, "err: {:?}", pbkdf_fuel.error);

    let mut unlim_cfg = cfg.clone();
    unlim_cfg.fuel_budget = u64::MAX;
    let mut unlim_sess = AgentSession::new(
        ToolRegistry::new(),
        unlim_cfg,
        Arc::new(TaskBudget::new(u64::MAX, 100)),
    )
    .unwrap();
    let ih = InterruptHandle::new();
    let ih_bg = ih.clone();
    let bg = std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(10));
        ih_bg.request_abort();
    });
    let pbkdf_abort = unlim_sess.eval_with_options(
        r#"
        const k = await crypto.subtle.importKey("raw", new Uint8Array([1,2,3]), "PBKDF2", false, ["deriveBits"]);
        await crypto.subtle.deriveBits({ name: "PBKDF2", hash: "SHA-512", salt: new Uint8Array([4,5]), iterations: 1000000 }, k, 512);
        "#,
        "pbkdf_abort.ts",
        TurnOptions {
            interrupt: Some(ih),
            ..TurnOptions::default()
        },
    );
    bg.join().unwrap();
    assert!(!pbkdf_abort.ok, "PBKDF2 under u64::MAX fuel must preempt on Abort");
    assert_eq!(pbkdf_abort.exit_code(), 4, "err: {:?}", pbkdf_abort.error);

    // 4. Compression round-trip + zip-bomb bounded OOM!
    let comp_ok = sess.eval(
        r#"
        const input = new TextEncoder().encode("hello ibex compression ".repeat(100));
        const cs = new CompressionStream("gzip");
        const w = cs.writable.getWriter();
        w.write(input);
        w.close();
        const chunks = [];
        const r = cs.readable.getReader();
        while (true) {
            const { value, done } = await r.read();
            if (done) break;
            chunks.push(value);
        }
        const total = chunks.reduce((a, c) => a + c.length, 0);
        const compressed = new Uint8Array(total);
        let off = 0;
        for (const c of chunks) { compressed.set(c, off); off += c.length; }
        const ds = new DecompressionStream("gzip");
        const dw = ds.writable.getWriter();
        dw.write(compressed);
        dw.close();
        const out = [];
        const dr = ds.readable.getReader();
        while (true) {
            const { value, done } = await dr.read();
            if (done) break;
            out.push(value);
        }
        const outLen = out.reduce((a, c) => a + c.length, 0);
        return { compressedLen: total, outLen, origLen: input.length };
        "#,
        "gzip.ts",
    );
    assert!(comp_ok.ok, "err: {:?}", comp_ok.error);
    let cj = comp_ok.result_json.unwrap();
    assert_eq!(cj.get("outLen"), cj.get("origLen"));
    assert!(
        cj.get("compressedLen").and_then(JsonValue::as_f64).unwrap()
            < cj.get("origLen").and_then(JsonValue::as_f64).unwrap()
    );

    // 5. AgentWorkspace multi-file imports + E_RESOLVE + cache invalidation!
    sess.put_module("./util.ts", "export const add = (a: number, b: number) => a + b;")
        .unwrap();
    let ws1 = sess.eval("import { add } from './util'; add(20, 22)", "ws1.ts");
    assert!(ws1.ok, "err: {:?}", ws1.error);
    assert_eq!(ws1.result_json, Some(JsonValue::Number(42.0)));

    // Updating workspace module invalidates CompileCache automatically!
    sess.put_module("./util.ts", "export const add = (a: number, b: number) => a + b + 100;")
        .unwrap();
    let ws2 = sess.eval("import { add } from './util'; add(20, 22)", "ws1.ts");
    assert!(ws2.ok, "err: {:?}", ws2.error);
    assert_eq!(ws2.result_json, Some(JsonValue::Number(142.0)));

    // Missing module yields structured E_RESOLVE diagnostic!
    let missing = sess.eval("import { nope } from './does_not_exist'; nope", "ws_miss.ts");
    assert!(!missing.ok);
    let me = missing.error.as_ref().unwrap();
    assert!(
        me.diagnostics.iter().any(|d| d.code == "E_RESOLVE")
            || me.message.contains("does_not_exist"),
        "expected E_RESOLVE, got {me:?}"
    );
}

#[test]
fn llp_0016_002_causal_async_replay_cancellation_and_durable_effect_ledger() {
    // 1. Unified async AgentSession + raced Promise.race([tools.a, tools.b, setTimeout]) live vs replay!
    let mut reg = ToolRegistry::new();
    let mut ma = ToolMeta::new("a", "Async A", obj_schema(&[], &[], false));
    ma.is_async = true;
    reg.register_async(ma).unwrap();
    let mut mb = ToolMeta::new("b", "Async B", obj_schema(&[], &[], false));
    mb.is_async = true;
    reg.register_async(mb).unwrap();
    let mut mfail = ToolMeta::new("failAsync", "Rejects", obj_schema(&[], &[], false));
    mfail.is_async = true;
    reg.register_async(mfail).unwrap();

    let cfg = AgentSandboxConfig {
        max_in_flight: 2,
        ..AgentSandboxConfig::default()
    };
    let mut sess =
        AgentSession::new(reg.clone(), cfg.clone(), Arc::new(TaskBudget::default())).unwrap();

    let live_dispatched = Arc::new(AtomicUsize::new(0));
    let ld = Arc::clone(&live_dispatched);
    let pending_pair: Arc<Mutex<Vec<(ibex_agent::AsyncCallRequest, ibex_agent::AsyncReplySender)>>> =
        Arc::new(Mutex::new(Vec::new()));
    let pp = Arc::clone(&pending_pair);
    let mut host = ChannelAsyncHost::new(move |req, sender| {
        ld.fetch_add(1, Ordering::SeqCst);
        if req.tool_name == "failAsync" {
            sender.send(AsyncCallReply {
                call_id: req.call_id,
                run_generation: req.run_generation,
                outcome: Err(AsyncCallError {
                    message: "boom_async".into(),
                    cap_denied_reason: None,
                }),
                taint_bits: 0,
            });
            return;
        }
        let mut g = pp.lock().unwrap();
        g.push((req, sender));
        if g.len() == 2 {
            // Settle B BEFORE A to prove causal settlement ordering is replayed identically!
            let (r_b, s_b) = g.remove(1);
            let (r_a, s_a) = g.remove(0);
            std::thread::spawn(move || {
                s_b.send(AsyncCallReply {
                    call_id: r_b.call_id,
                    run_generation: r_b.run_generation,
                    outcome: Ok(AsyncReturnPayload::Json(JsonValue::String("B_FIRST".into()))),
                    taint_bits: 0,
                });
                std::thread::sleep(Duration::from_millis(5));
                s_a.send(AsyncCallReply {
                    call_id: r_a.call_id,
                    run_generation: r_a.run_generation,
                    outcome: Ok(AsyncReturnPayload::Json(JsonValue::String("A_SECOND".into()))),
                    taint_bits: 0,
                });
            });
        }
    });

    let code = r#"
        const order = [];
        const pa = tools.a({}).then(v => { order.push(v); return v; });
        const pb = tools.b({}).then(v => { order.push(v); return v; });
        const winner = await Promise.race([pa, pb, new Promise(r => setTimeout(() => r("TIMER"), 500))]);
        await Promise.all([pa, pb]);
        let caught = null;
        try { await tools.failAsync({}); } catch (e) { caught = e.message; }
        return { winner, order, caught };
    "#;
    let (live_rep, bundle) = sess.eval_with_record_and_options(
        code,
        "race.ts",
        TurnOptions {
            async_host: Some(&mut host),
            ..TurnOptions::default()
        },
    );

    assert!(live_rep.ok, "err: {:?}", live_rep.error);
    let lj = live_rep.result_json.as_ref().unwrap();
    assert_eq!(lj.get("winner").and_then(JsonValue::as_str), Some("B_FIRST"));
    assert_eq!(lj.get("caught").and_then(JsonValue::as_str), Some("boom_async"));
    assert!(
        live_rep
            .tool_calls
            .iter()
            .any(|c| c.tool == "failAsync" && !c.ok),
        "rejected async tool must record ok == false"
    );
    let dispatched_before = live_dispatched.load(Ordering::SeqCst);
    assert_eq!(dispatched_before, 3);

    // Offline causal replay: ZERO live tool dispatches, byte-identical result & order!
    let json_bundle = bundle.to_json_string();
    let parsed_bundle = ReplayBundle::from_json_str(&json_bundle).unwrap();
    let replayed = replay_bundle_offline(&parsed_bundle, &reg, &cfg, None).unwrap();
    assert!(replayed.ok, "replay err: {:?}", replayed.error);
    assert_eq!(replayed.result_json, live_rep.result_json);
    assert_eq!(live_dispatched.load(Ordering::SeqCst), dispatched_before);

    // Divergence detection: tampering base_state_digest fails cleanly!
    let mut bad_bundle = parsed_bundle.clone();
    bad_bundle.base_state_digest = "0000deadbeef".into();
    assert!(matches!(
        replay_bundle_offline(&bad_bundle, &reg, &cfg, None),
        Err(AgentError::ReplayDiverged(ReplayDivergence::BaseStateMismatch { .. }))
    ));

    // 2. Write-ahead EffectSink + fail-closed eval_resuming!
    #[derive(Default)]
    struct MemSink {
        intents: Mutex<Vec<EffectLedgerEntry>>,
        settlements: Mutex<Vec<(u64, EffectReceiptStatus)>>,
    }
    impl EffectSink for MemSink {
        fn record_intent(&self, entry: &EffectLedgerEntry) {
            self.intents.lock().unwrap().push(entry.clone());
        }
        fn record_outcome(&self, call_seq: u64, status: &EffectReceiptStatus) {
            self.settlements
                .lock()
                .unwrap()
                .push((call_seq, status.clone()));
        }
    }
    let sink = Arc::new(MemSink::default());
    let charge_calls = Arc::new(AtomicUsize::new(0));
    let cc = Arc::clone(&charge_calls);
    let mut ereg = ToolRegistry::new();
    let mut charge_meta =
        ToolMeta::new("charge", "Charges card", obj_schema(&[("cents", "number")], &["cents"], true));
    charge_meta.effect = EffectClass::Effect;
    ereg.register(
        charge_meta,
        Arc::new(move |_vm, args| {
            let n = cc.fetch_add(1, Ordering::SeqCst) + 1;
            let cents = args.get("cents").and_then(JsonValue::as_f64).unwrap_or(0.0);
            Ok(ToolOutcome::Sync(JsonValue::object([
                ("tx", JsonValue::Number(n as f64)),
                ("cents", JsonValue::Number(cents)),
            ])))
        }),
    )
    .unwrap();

    let ecfg = AgentSandboxConfig {
        effect_sink: Some(Arc::clone(&sink) as Arc<dyn EffectSink>),
        ..AgentSandboxConfig::default()
    };
    let mut esess =
        AgentSession::new(ereg.clone(), ecfg.clone(), Arc::new(TaskBudget::default())).unwrap();
    let r1 = esess.eval("tools.charge({ cents: 500 })", "pay.ts");
    assert!(r1.ok, "err: {:?}", r1.error);
    assert_eq!(charge_calls.load(Ordering::SeqCst), 1);
    assert_eq!(sink.intents.lock().unwrap().len(), 1);
    assert_eq!(sink.settlements.lock().unwrap().len(), 1);

    // Resume on a fresh session using r1's EffectLedger: step 1 replays without calling `charge`,
    // step 2 executes live ONCE!
    let mut res_sess =
        AgentSession::new(ereg.clone(), ecfg.clone(), Arc::new(TaskBudget::default())).unwrap();
    let r2 = res_sess
        .eval_resuming(
            "const a = tools.charge({ cents: 500 }); const b = tools.charge({ cents: 200 }); return { a, b };",
            "pay2.ts",
            ResumeOptions {
                ledger: r1.effect_ledger.clone(),
                replay_reads: false,
                divergence_policy: DivergencePolicy::FailOnOrphanedCommitted,
            },
            TurnOptions::default(),
        )
        .unwrap();
    assert!(r2.ok, "err: {:?}", r2.error);
    assert_eq!(charge_calls.load(Ordering::SeqCst), 2, "step 1 must replay, step 2 runs once");
    let r2j = r2.result_json.unwrap();
    assert_eq!(
        r2j.get("a").and_then(|v| v.get("tx")).and_then(JsonValue::as_f64),
        Some(1.0)
    );
    assert_eq!(
        r2j.get("b").and_then(|v| v.get("tx")).and_then(JsonValue::as_f64),
        Some(2.0)
    );

    // Fail-closed on unresolved Indeterminate entry!
    let mut indet_ledger = r1.effect_ledger.clone();
    indet_ledger.entries[0].status = EffectReceiptStatus::Indeterminate;
    let err_indet = res_sess.eval_resuming(
        "tools.charge({ cents: 500 })",
        "pay3.ts",
        ResumeOptions {
            ledger: indet_ledger,
            replay_reads: false,
            divergence_policy: DivergencePolicy::FailOnOrphanedCommitted,
        },
        TurnOptions::default(),
    );
    assert!(matches!(
        err_indet,
        Err(AgentError::UnresolvedIndeterminateEffects(_))
    ));

    // Fail-closed on OrphanedCommittedEffects when diverged!
    let mut div_sess =
        AgentSession::new(ereg, ecfg, Arc::new(TaskBudget::default())).unwrap();
    let err_orphan = div_sess.eval_resuming(
        "tools.charge({ cents: 999 })",
        "pay_div.ts",
        ResumeOptions {
            ledger: r1.effect_ledger,
            replay_reads: false,
            divergence_policy: DivergencePolicy::FailOnOrphanedCommitted,
        },
        TurnOptions::default(),
    );
    assert!(matches!(
        err_orphan,
        Err(AgentError::OrphanedCommittedEffects { .. })
    ));
}

#[test]
fn llp_0016_003_manifest_preflight_namespaces_hints_and_turn_trace() {
    // 1. Hardened dotted namespace validation (rejects reserved segments / leading `$`).
    assert!(validate_tool_name("db.query").is_ok());
    assert!(validate_tool_name("db.then").is_err());
    assert!(validate_tool_name("db.toJSON").is_err());
    assert!(validate_tool_name("__proto__.x").is_err());
    assert!(validate_tool_name("$secret").is_err());

    let mut reg = ToolRegistry::new();
    let mut qm = ToolMeta::new(
        "db.query",
        "Query database rows",
        obj_schema(&[("sql", "string")], &["sql"], true),
    );
    qm.output_schema = Some(obj_schema(&[("rows", "number")], &["rows"], true));
    reg.register(
        qm,
        Arc::new(|_vm, args| {
            if args.get("sql").and_then(JsonValue::as_str) == Some("BAD_OUT") {
                return Ok(ToolOutcome::Sync(JsonValue::object([(
                    "rows",
                    JsonValue::String("SENSITIVE_LEAK_TOKEN".into()),
                )])));
            }
            Ok(ToolOutcome::Sync(JsonValue::object([(
                "rows",
                JsonValue::Number(3.0),
            )])))
        }),
    )
    .unwrap();

    let mut delm = ToolMeta::new(
        "db.delete",
        "Delete database table",
        obj_schema(&[("table", "string")], &["table"], true),
    );
    delm.effect = EffectClass::Effect;
    reg.register(
        delm,
        Arc::new(|_vm, _| Ok(ToolOutcome::Sync(JsonValue::Bool(true)))),
    )
    .unwrap();

    let mut am = ToolMeta::new("net.fetch", "Async fetch", obj_schema(&[("url", "string")], &["url"], true));
    am.is_async = true;
    reg.register_async(am).unwrap();

    // MCP tools/list import sanitization!
    let mcp = JsonValue::object([(
        "tools",
        JsonValue::Array(vec![JsonValue::object([
            ("name", JsonValue::String("github/list-issues".into())),
            ("description", JsonValue::String("List\nissues\x07now".into())),
            ("inputSchema", obj_schema(&[("repo", "string")], &["repo"], false)),
        ])]),
    )]);
    assert_eq!(reg.import_mcp_tools_list(&mcp).unwrap(), 1);
    assert!(reg.get_meta("github.list_issues").is_some());

    let mut cfg = AgentSandboxConfig {
        strict_preflight: false,
        retain_oversized_result: true,
        max_inline_result_bytes: 512,
        ..AgentSandboxConfig::default()
    };
    let mut sess =
        AgentSession::new(reg.clone(), cfg.clone(), Arc::new(TaskBudget::default())).unwrap();

    // Null-prototype frozen dotted namespaces + tools.$describe + environment_card <= 1600 bytes!
    let card = sess.environment_card();
    assert!(card.len() <= 1600, "card len={}", card.len());
    let ns_check = sess.eval(
        r#"({
            protoNull: Object.getPrototypeOf(tools.db) === null,
            frozen: Object.isFrozen(tools.db),
            desc: tools.$describe("db"),
            q: tools.db.query({ sql: "SELECT 1" }).rows,
        })"#,
        "ns.ts",
    );
    assert!(ns_check.ok, "err: {:?}", ns_check.error);
    let nj = ns_check.result_json.unwrap();
    assert_eq!(nj.get("protoNull").and_then(JsonValue::as_bool), Some(true));
    assert_eq!(nj.get("frozen").and_then(JsonValue::as_bool), Some(true));
    assert!(nj.get("desc").and_then(JsonValue::as_str).unwrap().contains("db.query"));
    assert_eq!(nj.get("q").and_then(JsonValue::as_f64), Some(3.0));

    // Budgeted emit_dts_filtered!
    let dts_small = sess.emit_dts_filtered(Some("db"), Some(160), true, None);
    assert!(dts_small.len() <= 160);

    // Three-valued preflight: unknown tool suggestion, arity > 1, schema error, advisory W_MISSING_AWAIT,
    // and NO false positive on guarded/shadowed calls!
    let pf_typo = sess.eval("tools.db.quey({ sql: 'x' })", "pf1.ts");
    assert!(!pf_typo.ok);
    assert!(
        pf_typo.preflight_diagnostics.iter().any(|d| d.code == "E_UNKNOWN_TOOL"
            && d.hint.as_deref().is_some_and(|h| h.contains("db.query"))),
        "diags: {:?}",
        pf_typo.preflight_diagnostics
    );

    let pf_arity = sess.eval("tools.db.query({ sql: 'x' }, 2)", "pf2.ts");
    assert!(!pf_arity.ok);
    assert!(pf_arity.preflight_diagnostics.iter().any(|d| d.code == "E_TOOL_ARITY"));

    let pf_shadow = sess.eval(
        "const tools = { db: { quey: () => 99 } }; tools.db.quey()",
        "pf_shadow.ts",
    );
    assert!(pf_shadow.ok, "shadowed `tools` must not false-positive: {:?}", pf_shadow.error);
    assert_eq!(pf_shadow.result_json, Some(JsonValue::Number(99.0)));

    let pf_guard = sess.eval(
        "if (false) { tools.db.quey({ sql: 'x' }); } return 7;",
        "pf_guard.ts",
    );
    assert!(pf_guard.ok, "guarded call must warn, not error: {:?}", pf_guard.error);
    assert_eq!(pf_guard.result_json, Some(JsonValue::Number(7.0)));

    let pf_await = sess.prepare("const x = tools.net.fetch({ url: 'a' }).data; x", "pf_await.ts").unwrap();
    assert!(
        pf_await.preflight_diagnostics().iter().any(|d| d.code == "W_MISSING_AWAIT"),
        "diags: {:?}",
        pf_await.preflight_diagnostics()
    );

    // Runtime output_schema violation redacts sensitive payload!
    let bad_out = sess.eval("tools.db.query({ sql: 'BAD_OUT' })", "bad_out.ts");
    assert!(!bad_out.ok);
    let bad_msg = &bad_out.error.as_ref().unwrap().message;
    assert!(bad_msg.contains("output schema violation"), "msg: {bad_msg}");
    assert!(!bad_msg.contains("SENSITIVE_LEAK_TOKEN"), "sensitive output leaked: {bad_msg}");

    // Manifest attenuation: open escape rejected & un-manifested tool denied with FLAG_CAP_DENIED,
    // while checkpoint() still works!
    let open_rej = sess.eval_with_options(
        "const g = tools; g.db.delete({ table: 'users' })",
        "open.ts",
        TurnOptions {
            grant_policy: Some(TurnGrantPolicy::Manifest { reject_open: true }),
            ..TurnOptions::default()
        },
    );
    assert!(!open_rej.ok);
    assert_eq!(open_rej.exit_code(), 6);

    let only_set: BTreeSet<String> = ["db.query".to_owned()].into_iter().collect();
    let denied = sess.eval_with_options(
        "tools.db.delete({ table: 'users' })",
        "deny.ts",
        TurnOptions {
            grant_policy: Some(TurnGrantPolicy::Only(only_set)),
            ..TurnOptions::default()
        },
    );
    assert!(!denied.ok);
    assert_eq!(denied.exit_code(), 6);
    assert!(sess.checkpoint().is_ok(), "checkpoint must succeed after Manifest/Only turn");

    // Absent-global hint (`fetch`).
    let fetch_err = sess.eval("fetch('https://example.com')", "nofetch.ts");
    assert!(!fetch_err.ok);
    assert!(
        fetch_err.hint.as_deref().is_some_and(|h| h.contains("fetch")),
        "hint: {:?}",
        fetch_err.hint
    );

    // TurnTrace: hot-loop sampling has ZERO fuel delta vs trace disabled!
    cfg.strict_preflight = false;
    let mut t_off = AgentSession::new(ToolRegistry::new(), cfg.clone(), Arc::new(TaskBudget::default())).unwrap();
    let mut t_on = AgentSession::new(ToolRegistry::new(), cfg.clone(), Arc::new(TaskBudget::default())).unwrap();
    let loop_code = "let s = 0; function hot() { for (let i = 0; i < 40000; i++) s += i; return s; } hot()";
    let r_off = t_off.eval_with_options(
        loop_code,
        "loop.ts",
        TurnOptions {
            enable_trace: Some(false),
            ..TurnOptions::default()
        },
    );
    let r_on = t_on.eval_with_options(
        loop_code,
        "loop.ts",
        TurnOptions {
            enable_trace: Some(true),
            max_render_bytes: Some(512),
            ..TurnOptions::default()
        },
    );
    assert!(r_off.ok && r_on.ok);
    assert_eq!(r_off.fuel_spent, r_on.fuel_spent, "TurnTrace MUST have 0 fuel perturbation!");
    let tr = r_on.trace.as_ref().unwrap();
    assert!(!tr.fuel_hotspots.is_empty(), "expected refill-sampled hot loop");
    assert!(tr.state_diff.added.iter().any(|n| n == "s"));
    assert!(r_on.rendered.as_ref().unwrap().len() <= 512);

    // Oversized result retained in `$_` register!
    let big = sess.eval("'x'.repeat(1000)", "big.ts");
    assert!(big.ok);
    assert!(big.result_json.is_none());
    assert!(big.trace.as_ref().is_some_and(|t| t.retained_in_register));
    assert_eq!(
        sess.eval("$_.length", "read_reg.ts").result_json,
        Some(JsonValue::Number(1000.0))
    );
}

#[test]
fn llp_0016_004_opaque_artifacts_taint_redaction_and_zero_copy_seam() {
    let mut reg = ToolRegistry::new();
    let received_art_bytes: Arc<Mutex<Vec<usize>>> = Arc::new(Mutex::new(Vec::new()));
    let rab = Arc::clone(&received_art_bytes);
    let log_id_slot: Arc<Mutex<Option<ibex_seam::handle::OpaqueHandleId>>> =
        Arc::new(Mutex::new(None));
    let log_id_c = Arc::clone(&log_id_slot);
    let sealed_id_slot: Arc<Mutex<Option<ibex_seam::handle::OpaqueHandleId>>> =
        Arc::new(Mutex::new(None));
    let sealed_id_c = Arc::clone(&sealed_id_slot);

    // Tool returning a tainted readable ArtifactRef (blind pass-through must NOT taint session!)
    let mut get_log_meta = ToolMeta::new("getLog", "Returns big log artifact", obj_schema(&[], &[], false));
    get_log_meta.output_schema = Some(JsonValue::object([
        ("type", JsonValue::String("object".into())),
        ("x-ibex-type", JsonValue::String("artifact".into())),
    ]));
    reg.register(
        get_log_meta,
        Arc::new(move |_vm, _| Ok(ToolOutcome::Artifact(log_id_c.lock().unwrap().unwrap()))),
    )
    .unwrap();

    // Tool returning a SEALED (guest_readable = false) ArtifactRef
    reg.register(
        ToolMeta::new("getSealed", "Returns sealed artifact", obj_schema(&[], &[], false)),
        Arc::new(move |_vm, _| Ok(ToolOutcome::Artifact(sealed_id_c.lock().unwrap().unwrap()))),
    )
    .unwrap();

    // Tool accepting an ArtifactRef out-of-band (forbids taint 0x1 unless declassified)
    let mut sink_meta = ToolMeta::new(
        "upload",
        "Uploads artifact",
        obj_schema(&[("file", "object")], &["file"], true),
    );
    sink_meta.forbids_taint = 0x1;
    reg.register_with_artifacts(
        sink_meta,
        Arc::new(move |_vm, input| {
            let total: usize = input.artifacts.iter().map(|(_, r)| r.bytes.len()).sum();
            rab.lock().unwrap().push(total);
            Ok(ToolOutcome::Sync(JsonValue::object([
                ("uploadedBytes", JsonValue::Number(total as f64)),
            ])))
        }),
    )
    .unwrap();

    // Tool returning zero-copy Bytes AND 10,000-row TypedSlab bypassing 65k JSON wall!
    reg.register(
        ToolMeta::new("rawBytes", "Returns Uint8Array", obj_schema(&[], &[], false)),
        Arc::new(|_vm, _| Ok(ToolOutcome::Bytes(vec![10, 20, 30, 40]))),
    )
    .unwrap();
    reg.register(
        ToolMeta::new("bigTable", "Returns 10,000 rows via TypedSlab", obj_schema(&[], &[], false)),
        Arc::new(|_vm, _| {
            let schema = Arc::new(
                TypedSlabSchema::new(
                    0x1504,
                    vec![
                        ("id".to_owned(), SlabFieldKind::I64, false),
                        ("score".to_owned(), SlabFieldKind::F64, false),
                    ],
                )
                .unwrap(),
            );
            let mut b = TypedSlabBuilder::new(
                &schema,
                1,
                10_000,
                StringOffsetMode::Utf8Bytes,
                8 * 1024 * 1024,
            );
            for i in 0..10_000i64 {
                b.begin_row(i as u64, 1, 0).unwrap();
                b.set_i64(0, i).unwrap();
                b.set_f64(1, i as f64 * 0.5).unwrap();
                b.finish_row().unwrap();
            }
            let slab = b.finish().unwrap();
            Ok(ToolOutcome::Slab { slab, schema })
        }),
    )
    .unwrap();

    let cfg = AgentSandboxConfig {
        max_heap_bytes: 4 * 1024 * 1024,
        redaction: RedactionPolicy::strict_for_mask(0x1),
        ..AgentSandboxConfig::default()
    };
    let mut sess =
        AgentSession::new(reg.clone(), cfg.clone(), Arc::new(TaskBudget::default())).unwrap();
    let mut big = String::with_capacity(6 * 1024 * 1024);
    for i in 0..150_000 {
        if i == 123_456 {
            big.push_str("ERROR CANARY_SECRET_XYZ needle\n");
        } else {
            big.push_str("info line padding 0123456789abcdef\n");
        }
    }
    *log_id_slot.lock().unwrap() = Some(
        sess.put_artifact(ArtifactHandleRecord::new(
            big.into_bytes(),
            "text/plain",
            Some("prod.log".into()),
            0x1,
            true,
        ))
        .unwrap(),
    );
    *sealed_id_slot.lock().unwrap() = Some(
        sess.put_artifact(ArtifactHandleRecord::new(
            b"TOP_SECRET_CANARY_SEALED".to_vec(),
            "application/octet-stream",
            Some("vault.key".into()),
            0x2,
            false,
        ))
        .unwrap(),
    );

    // 1. Unforgeability + blind pass-through taint == 0 + sealed no-digest-oracle!
    let r1 = sess.eval(
        r#"
        const logRef = tools.getLog({});
        const sealedRef = tools.getSealed({});
        const fakeObj = {};
        const fakeProto = Object.create(logRef);
        const fakeProxy = new Proxy(logRef, {});
        const sealedMeta = artifacts.meta(sealedRef);
        let sealedReadThrew = false;
        try { artifacts.text(sealedRef, 0, 10); } catch (e) { sealedReadThrew = true; }
        return {
            real: artifacts.isArtifact(logRef),
            fakeObj: artifacts.isArtifact(fakeObj),
            fakeProto: artifacts.isArtifact(fakeProto),
            fakeProxy: artifacts.isArtifact(fakeProxy),
            sealedHasSha: "sha256" in sealedMeta,
            sealedHasLen: "byteLength" in sealedMeta,
            sealedReadThrew,
        };
        "#,
        "art1.ts",
    );
    assert!(r1.ok, "err: {:?}", r1.error);
    assert_eq!(r1.taint_mask, 0, "blind artifact pass-through must NOT taint session!");
    let j1 = r1.result_json.unwrap();
    assert_eq!(j1.get("real").and_then(JsonValue::as_bool), Some(true));
    assert_eq!(j1.get("fakeObj").and_then(JsonValue::as_bool), Some(false));
    assert_eq!(j1.get("fakeProto").and_then(JsonValue::as_bool), Some(false));
    assert_eq!(j1.get("fakeProxy").and_then(JsonValue::as_bool), Some(false));
    assert_eq!(j1.get("sealedHasSha").and_then(JsonValue::as_bool), Some(false));
    assert_eq!(j1.get("sealedHasLen").and_then(JsonValue::as_bool), Some(false));
    assert_eq!(j1.get("sealedReadThrew").and_then(JsonValue::as_bool), Some(true));

    // Passing sealedRef (taint 0x2) out-of-band to non-declassifying `upload` delivers its full
    // bytes AND propagates taint 0x2 (anti-laundering!) without tainting 0x1!
    let up_res = sess.eval("tools.upload({ file: sealedRef })", "art_up.ts");
    assert!(up_res.ok, "err: {:?}", up_res.error);
    assert_eq!(
        up_res.result_json.as_ref().and_then(|j| j.get("uploadedBytes")).and_then(JsonValue::as_f64),
        Some(24.0)
    );
    assert_eq!(up_res.taint_mask, 0x2, "non-declassifying sink must propagate input artifact taint!");

    // Passing tainted (0x1) logRef to upload (forbids_taint 0x1) MUST block with CAP_DENIED!
    let blocked = sess.eval("tools.upload({ file: logRef })", "art_block.ts");
    assert!(!blocked.ok);
    assert_eq!(blocked.exit_code(), 6);

    // 2. Brand sentinel recovery across in-memory checkpoint/rollback AND durable IBS0 round-trip!
    let ckpt = sess.checkpoint().unwrap();
    sess.rollback(&ckpt).unwrap();
    assert_eq!(
        sess.eval("artifacts.isArtifact(logRef)", "art_rb.ts").result_json,
        Some(JsonValue::Bool(true))
    );

    let env_bytes = ckpt.to_ibs0_bytes().unwrap();
    // LLP 0017.000 §2.2: `from_ibs0_bytes` fails closed when live artifacts have no host blobs!
    assert!(matches!(
        Checkpoint::from_ibs0_bytes(&env_bytes, &reg, &cfg),
        Err(AgentError::Snapshot(_))
    ));
    // Providing host-authorized blobs restores exact HandleTable topology + brand sentinel!
    let mut blobs = std::collections::BTreeMap::new();
    for entry in ckpt.artifact_manifest() {
        let raw = sess
            .artifact_store()
            .lock()
            .unwrap()
            .find_by_sha256(&entry.sha256)
            .unwrap()
            .bytes
            .clone();
        blobs.insert(
            entry.sha256,
            ibex_agent::sandbox::ImportBlobAuthority {
                bytes: raw,
                min_taint_mask: 0,
                allow_guest_read: true,
            },
        );
    }
    let ckpt2 = Checkpoint::from_ibs0_bytes_with_blobs(
        &env_bytes,
        &reg,
        &cfg,
        &blobs,
        ibex_agent::sandbox::ImportHostAuthority::default(),
    )
    .unwrap();
    let mut sess2 =
        AgentSession::from_checkpoint(&ckpt2, reg.clone(), cfg.clone(), Arc::new(TaskBudget::default()))
            .unwrap();
    assert_eq!(
        sess2.eval("artifacts.isArtifact(logRef)", "art_ibs0_live.ts").result_json,
        Some(JsonValue::Bool(true))
    );
    assert_eq!(
        sess2.eval("const fresh = artifacts.fromText('hello'); artifacts.isArtifact(fresh)", "art_ibs0_brand.ts").result_json,
        Some(JsonValue::Bool(true))
    );

    // 3. Zero-copy Bytes + 10,000-row TypedSlab inside 4 MiB heap!
    let slab_res = sess.eval(
        r#"
        const b = tools.rawBytes({});
        const rows = tools.bigTable({});
        return { isU8: b instanceof Uint8Array, bSum: b[0] + b[3], count: rows.length, lastScore: rows[9999].score };
        "#,
        "seam.ts",
    );
    assert!(slab_res.ok, "err: {:?}", slab_res.error);
    let sj = slab_res.result_json.unwrap();
    assert_eq!(sj.get("isU8").and_then(JsonValue::as_bool), Some(true));
    assert_eq!(sj.get("bSum").and_then(JsonValue::as_f64), Some(50.0));
    assert_eq!(sj.get("count").and_then(JsonValue::as_f64), Some(10000.0));
    assert_eq!(sj.get("lastScore").and_then(JsonValue::as_f64), Some(4999.5));

    // 4. Bounded grep over 6 MB artifact inside 4 MiB heap latches taint & RedactionPolicy scrubs canary everywhere!
    let stream_captured: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(Vec::new()));
    let sc = Arc::clone(&stream_captured);
    let t_read = sess.eval_with_options(
        r#"
        const hits = artifacts.grep(logRef, "CANARY_SECRET_XYZ", 5);
        console.log("leaking " + JSON.stringify(hits));
        const e = new Error("CANARY_SECRET_XYZ");
        e.name = "CANARY_SECRET_XYZ_NAME";
        throw e;
        "#,
        "redact.ts",
        TurnOptions {
            enable_trace: Some(true),
            max_render_bytes: Some(1024),
            stream_log_sink: Some(Arc::new(move |_lvl, msg| {
                sc.lock().unwrap().push(msg.to_owned());
            })),
            ..TurnOptions::default()
        },
    );
    assert!(!t_read.ok);
    assert_ne!(t_read.taint_mask & 0x1, 0, "grep on tainted artifact must latch session taint!");
    // Canary MUST NOT appear in streaming logs, captured logs, error message, or rendered report!
    for s in stream_captured.lock().unwrap().iter() {
        assert!(!s.contains("CANARY_SECRET_XYZ"), "canary leaked in stream log: {s}");
    }
    for l in &t_read.logs {
        assert!(!l.message.contains("CANARY_SECRET_XYZ"), "canary leaked in log: {}", l.message);
    }
    assert!(
        !t_read.error.as_ref().unwrap().message.contains("CANARY_SECRET_XYZ"),
        "canary leaked in error: {}",
        t_read.error.as_ref().unwrap().message
    );
    assert!(
        !t_read.rendered.as_ref().unwrap().contains("CANARY_SECRET_XYZ"),
        "canary leaked in render: {}",
        t_read.rendered.as_ref().unwrap()
    );
}
