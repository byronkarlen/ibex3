//! Comprehensive WPT-derived + Node.js v24 differential spec compliance, security, snapshot,
//! OCap lockdown, and host-bridge test suite for `ibex-web-core` (`LLP 0010`).

use ibex_compile::{CompileOptions, compile_source};
use ibex_value::Value;
use ibex_vm::{HostClock, Vm, VmConfig};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

fn run_mod(vm: &mut Vm, src: &str) -> Result<Value, String> {
    let ibc = compile_source(
        src,
        &CompileOptions {
            filename: "test.mjs".into(),
            ..Default::default()
        },
    )
    .map_err(|e| format!("compile error: {e:?}"))?;
    let v = vm
        .run_module(ibc)
        .map_err(|e| format!("runtime error: {e:?}"))?;
    vm.drain_microtasks()
        .map_err(|e| format!("microtask error: {e:?}"))?;
    Ok(v)
}

fn eval_json_async(vm: &mut Vm, module_src: &str, call_expr: &str) -> String {
    let wrapped = format!(
        "{module_src}\n\
         globalThis.__res = null;\n\
         globalThis.__err = null;\n\
         Promise.resolve().then(() => {call_expr}).then(\n\
           (v) => {{ globalThis.__res = JSON.stringify(v); }},\n\
           (e) => {{ globalThis.__err = String(e && e.stack ? e.stack : e); }}\n\
         );\n"
    );
    run_mod(vm, &wrapped).expect("module run failed");
    let err_a = vm.roots.atoms.intern("__err");
    let err_v = ibex_vm::object::get_prop_by_atom(
        vm,
        Value::from_object(vm.roots.intrinsics.global_obj),
        err_a,
    );
    if !err_v.is_null() && !err_v.is_undefined() {
        panic!("JS promise rejected: {}", vm.format_value(err_v));
    }
    let res_a = vm.roots.atoms.intern("__res");
    let res_v = ibex_vm::object::get_prop_by_atom(
        vm,
        Value::from_object(vm.roots.intrinsics.global_obj),
        res_a,
    );
    assert!(
        res_v.is_string(),
        "expected JSON string, got {}",
        vm.format_value(res_v)
    );
    vm.format_value(res_v)
}

#[test]
fn tier1_only_leaves_higher_tiers_undefined() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    ibex_web_core::install(&mut vm).unwrap();
    let json = eval_json_async(
        &mut vm,
        "",
        "({\n\
            hasCore: typeof Event === 'function' && typeof EventTarget === 'function' && typeof AbortSignal === 'function' && typeof performance === 'object',\n\
            noFetch: typeof Headers === 'undefined' && typeof Blob === 'undefined' && typeof File === 'undefined' && typeof FormData === 'undefined' && typeof ReadableStream === 'undefined' && typeof Request === 'undefined' && typeof Response === 'undefined',\n\
            noWs: typeof WebSocket === 'undefined' && typeof MessageEvent === 'undefined' && typeof CloseEvent === 'undefined',\n\
        })",
    );
    assert_eq!(json, r#"{"hasCore":true,"noFetch":true,"noWs":true}"#);
}

#[test]
fn forged_abort_signal_rejected_and_isolated() {
    let mut vm1 = Vm::new(VmConfig::default()).unwrap();
    let mut vm2 = Vm::new(VmConfig::default()).unwrap();
    ibex_web_core::install(&mut vm1).unwrap();
    ibex_web_core::install(&mut vm2).unwrap();

    run_mod(
        &mut vm1,
        "globalThis.ac1 = new AbortController();\n\
         globalThis.sig1 = ac1.signal;\n\
         globalThis.forged = { '\\0#ac_signal': { '\\0#as_id': 1 }, aborted: false };\n",
    )
    .unwrap();
    run_mod(
        &mut vm2,
        "globalThis.ac2 = new AbortController(); globalThis.sig2 = ac2.signal;",
    )
    .unwrap();

    let fired1 = Arc::new(AtomicUsize::new(0));
    let f1 = Arc::clone(&fired1);
    let a_sig1 = vm1.roots.atoms.intern("sig1");
    let g1 = vm1.roots.intrinsics.global_obj;
    let sig1 = ibex_vm::object::get_prop_by_atom(&mut vm1, Value::from_object(g1), a_sig1);
    let h1 = ibex_web_core::register_abort_hook(
        &vm1,
        sig1,
        Box::new(move || {
            f1.fetch_add(1, Ordering::SeqCst);
        }),
    )
    .expect("real signal hook");

    // Forged object must be rejected with TypeError
    let a_forged = vm1.roots.atoms.intern("forged");
    let g1 = vm1.roots.intrinsics.global_obj;
    let forged = ibex_vm::object::get_prop_by_atom(&mut vm1, Value::from_object(g1), a_forged);
    assert!(
        ibex_web_core::register_abort_hook(&vm1, forged, Box::new(|| {})).is_err(),
        "forged AbortSignal must fail register_abort_hook"
    );
    assert!(!ibex_web_core::is_signal_aborted(&vm1, forged));

    // Aborting VM2's signal (same numeric ID 1 in a different VM) must NOT fire VM1's hook!
    run_mod(&mut vm2, "ac2.abort();").unwrap();
    assert_eq!(fired1.load(Ordering::SeqCst), 0);

    // Live hook must block capture_realm_template and save_snapshot!
    assert!(
        vm1.capture_realm_template().is_err(),
        "capture_realm_template must fail with live abort hooks"
    );
    assert!(
        ibex_vm::save_snapshot(&mut vm1).is_err(),
        "save_snapshot must fail with live abort hooks"
    );

    // Unregistering hook allows snapshotting again
    assert!(ibex_web_core::unregister_abort_hook(h1));
    assert!(vm1.capture_realm_template().is_ok());
    assert!(ibex_vm::save_snapshot(&mut vm1).is_ok());
}

#[test]
fn performance_time_origin_resets_across_realm_template_without_calling_unused_callback() {
    let mut cfg = VmConfig::default();
    cfg.host_env.clock = HostClock::Fixed(1000);
    let mut base = Vm::new(cfg).unwrap();
    ibex_web_core::install(&mut base).unwrap();

    // Capture warmed template
    let tpl = base.capture_realm_template().expect("capture template");

    // Session 1: starts at 1000, advances to 1250 -> timeOrigin stays 1000, now() == 250
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.reset_from_template(&tpl).expect("from template");
    vm.set_host_clock(HostClock::Fixed(1000));
    let j1 = eval_json_async(&mut vm, "", "[performance.timeOrigin, performance.now()]");
    assert_eq!(j1, "[1000,0]");
    vm.set_host_clock(HostClock::Fixed(1250));
    let j2 = eval_json_async(&mut vm, "", "[performance.timeOrigin, performance.now()]");
    assert_eq!(j2, "[1000,250]");

    // Reset into Session 2 with Fixed(5000): timeOrigin must reset to 5000!
    vm.reset_from_template(&tpl).unwrap();
    vm.set_host_clock(HostClock::Fixed(5000));
    let j3 = eval_json_async(&mut vm, "", "[performance.timeOrigin, performance.now()]");
    assert_eq!(j3, "[5000,0]");

    // Reset with HostClock::Callback: callback must NOT be invoked during reset!
    let calls = Arc::new(AtomicUsize::new(0));
    let c2 = Arc::clone(&calls);
    vm.set_host_clock(HostClock::Callback(Arc::new(move || {
        c2.fetch_add(1, Ordering::SeqCst);
        9000
    })));
    vm.reset_from_template(&tpl).unwrap();
    assert_eq!(
        calls.load(Ordering::SeqCst),
        0,
        "reset_from_template_with_root must not invoke HostClock::Callback"
    );
}

#[test]
fn ocap_lockdown_freezes_webidl_accessors() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    ibex_web_core::install(&mut vm).unwrap();
    #[cfg(feature = "web-fetch")]
    ibex_web_core::install_web_fetch(&mut vm).unwrap();
    #[cfg(feature = "websocket")]
    ibex_web_core::install_websocket(&mut vm, None).unwrap();
    vm.lockdown_intrinsics();

    let json = eval_json_async(
        &mut vm,
        "",
        "(() => {\n\
            const check = (proto, prop) => {\n\
                const d = Object.getOwnPropertyDescriptor(proto, prop);\n\
                return Boolean(d && (!d.get || Object.isFrozen(d.get)) && (!d.set || Object.isFrozen(d.set)));\n\
            };\n\
            return {\n\
                eventType: check(Event.prototype, 'type'),\n\
                sigAborted: check(AbortSignal.prototype, 'aborted'),\n\
                perfOrigin: check(Performance.prototype, 'timeOrigin'),\n\
            };\n\
        })()",
    );
    assert_eq!(
        json,
        r#"{"eventType":true,"sigAborted":true,"perfOrigin":true}"#
    );
}

#[cfg(all(feature = "web-fetch", feature = "websocket"))]
#[test]
fn ibs0_v7_snapshot_roundtrip_with_all_web_core_tiers() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    ibex_web_core::install(&mut vm).unwrap();
    ibex_web_core::install_web_fetch(&mut vm).unwrap();
    ibex_web_core::install_websocket(&mut vm, None).unwrap();
    let snap = ibex_vm::save_snapshot(&mut vm).expect("save IBS0 v7 snapshot");
    let mut restored =
        Vm::from_snapshot_with_natives(&snap, 64 * 1024 * 1024, ibex_web_core::snapshot_natives())
            .expect("load IBS0 v7");
    let json2 = eval_json_async(
        &mut restored,
        "",
        "(async () => {\n\
            const h = new Headers([['X-Snap', 'ok']]);\n\
            const r = Response.json({ a: 1 });\n\
            const d = await r.json();\n\
            const e = new CustomEvent('hi', { detail: d.a });\n\
            return [h.get('x-snap'), d.a, e.detail, typeof WebSocket === 'function'];\n\
        })()",
    );
    assert_eq!(json2, r#"["ok",1,1,true]"#);
}

#[cfg(feature = "web-fetch")]
#[test]
fn rust_fetch_bridge_roundtrip_and_immutable_headers() {
    use ibex_web_data::{Headers, HttpResponse, SharedBytes};

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    ibex_web_core::install(&mut vm).unwrap();
    ibex_web_core::install_web_fetch(&mut vm).unwrap();

    run_mod(
        &mut vm,
        "globalThis.fd = new FormData();\n\
         fd.append('k', 'v');\n\
         globalThis.ac = new AbortController();\n\
         globalThis.req = new Request('https://example.com/post', { method: 'POST', headers: { 'X-One': '1' }, body: 'payload', signal: ac.signal });\n",
    )
    .unwrap();
    let a_req = vm.roots.atoms.intern("req");
    let g = vm.roots.intrinsics.global_obj;
    let req_v = ibex_vm::object::get_prop_by_atom(&mut vm, Value::from_object(g), a_req);
    let (http_req, sig) = ibex_web_core::extract_fetch_request(&mut vm, &[req_v]).expect("extract");
    assert_eq!(http_req.method.as_str(), "POST");
    assert_eq!(http_req.url, "https://example.com/post");
    assert_eq!(http_req.headers.get("x-one").unwrap().as_deref(), Some("1"));
    assert_eq!(
        http_req.body.as_ref().map(|b| b.as_slice()),
        Some(&b"payload"[..])
    );
    assert!(sig.is_some());

    // Build a Response from Rust HttpResponse and verify immutable headers + ReadableStream body
    let mut headers = Headers::new();
    headers.append("Content-Type", "application/json").unwrap();
    headers.append("Set-Cookie", "s=1").unwrap();
    headers.append("Set-Cookie", "t=2").unwrap();
    let resp = HttpResponse {
        status: 200,
        status_text: "OK".into(),
        url: "https://example.com/final".into(),
        redirected: true,
        headers,
        body: Some(SharedBytes::from_vec(br#"{"hello":"rust"}"#.to_vec())),
    };
    let js_resp = ibex_web_core::make_fetch_response(&mut vm, &resp).expect("make_fetch_response");
    let a_resp = vm.roots.atoms.intern("__host_resp");
    let g = vm.roots.intrinsics.global_obj;
    ibex_vm::object::put_own_prop_unchecked(&mut vm, g, a_resp, js_resp).unwrap();

    let json = eval_json_async(
        &mut vm,
        "",
        "(async () => {\n\
            let immutableErr = 'OK';\n\
            try { __host_resp.headers.set('x', '1'); } catch (e) { immutableErr = e.name; }\n\
            const isStream = __host_resp.body instanceof ReadableStream;\n\
            const cookies = __host_resp.headers.getSetCookie();\n\
            const data = await __host_resp.json();\n\
            return [__host_resp.status, __host_resp.url, __host_resp.redirected, immutableErr, isStream, cookies, data.hello];\n\
        })()",
    );
    assert_eq!(
        json,
        r#"[200,"https://example.com/final",true,"TypeError",true,["s=1","t=2"],"rust"]"#
    );
}

#[cfg(feature = "websocket")]
#[test]
fn websocket_host_transport_lifecycle_and_snapshot_gate() {
    use ibex_web_core::{
        WsHostActions, install_websocket, ws_deliver_binary, ws_deliver_close, ws_deliver_error,
        ws_deliver_open, ws_deliver_text,
    };
    use std::sync::Mutex;

    #[derive(Clone, Default)]
    struct MockWs {
        log: Arc<Mutex<Vec<String>>>,
    }
    impl WsHostActions for MockWs {
        fn on_open(&mut self, id: u64, url: String, protos: Vec<String>) {
            self.log
                .lock()
                .unwrap()
                .push(format!("open:{id}:{url}:{protos:?}"));
        }
        fn on_send_text(&mut self, id: u64, text: String) {
            self.log.lock().unwrap().push(format!("text:{id}:{text}"));
        }
        fn on_send_binary(&mut self, id: u64, bytes: Vec<u8>) {
            self.log.lock().unwrap().push(format!("bin:{id}:{bytes:?}"));
        }
        fn on_close(&mut self, id: u64, code: u16, reason: String) {
            self.log
                .lock()
                .unwrap()
                .push(format!("close:{id}:{code}:{reason}"));
        }
    }

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    ibex_web_core::install(&mut vm).unwrap();
    let mock = MockWs::default();
    let log = Arc::clone(&mock.log);
    install_websocket(&mut vm, Some(Box::new(mock))).unwrap();

    run_mod(
        &mut vm,
        "globalThis.events = [];\n\
         globalThis.ws = new WebSocket('https://example.com/ws', ['chat']);\n\
         globalThis.sendWhileConnecting = 'OK';\n\
         try { ws.send('early'); } catch (e) { globalThis.sendWhileConnecting = e.name; }\n\
         ws.onopen = () => events.push('open:' + ws.readyState + ':' + ws.protocol);\n\
         ws.onmessage = (e) => {\n\
           if (typeof e.data === 'string') events.push('msg:' + e.data);\n\
           else if (e.data instanceof ArrayBuffer) events.push('ab:' + Array.from(new Uint8Array(e.data)).join(','));\n\
         };\n\
         ws.onerror = () => events.push('err');\n\
         ws.onclose = (e) => events.push('close:' + e.code + ':' + e.reason + ':' + e.wasClean + ':' + ws.readyState);\n",
    )
    .unwrap();

    // Open WebSocket must block snapshotting!
    assert!(vm.capture_realm_template().is_err());
    assert!(ibex_vm::save_snapshot(&mut vm).is_err());

    ws_deliver_open(&mut vm, 1, "chat", "").unwrap();
    run_mod(
        &mut vm,
        "ws.binaryType = 'arraybuffer';\n\
         ws.send('hello');\n\
         ws.send(new Uint8Array([9, 8, 7]));\n",
    )
    .unwrap();
    ws_deliver_text(&mut vm, 1, "world").unwrap();
    ws_deliver_binary(&mut vm, 1, &[1, 2, 3]).unwrap();
    ws_deliver_error(&mut vm, 1).unwrap();
    run_mod(&mut vm, "ws.close(1000, 'bye');").unwrap();
    ws_deliver_close(&mut vm, 1, 1000, "bye", true).unwrap();

    // Once closed, snapshotting works again!
    assert!(vm.capture_realm_template().is_ok());

    let js_res = eval_json_async(&mut vm, "", "[sendWhileConnecting, ws.url, events]");
    assert_eq!(
        js_res,
        r#"["InvalidStateError","wss://example.com/ws",["open:1:chat","msg:world","ab:1,2,3","err","close:1000:bye:true:3"]]"#
    );
    assert_eq!(
        *log.lock().unwrap(),
        vec![
            r#"open:1:wss://example.com/ws:["chat"]"#,
            "text:1:hello",
            "bin:1:[9, 8, 7]",
            "close:1:1000:bye",
        ]
    );
}

#[cfg(all(feature = "web-fetch", feature = "websocket"))]
#[test]
fn differential_wpt_vectors_match_node_v24_exactly() {
    let vectors = include_str!("wpt_vectors.mjs");
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    ibex_web_core::install(&mut vm).unwrap();
    ibex_web_core::install_web_fetch(&mut vm).unwrap();
    ibex_web_core::install_websocket(&mut vm, None).unwrap();

    let ibex_json = eval_json_async(&mut vm, vectors, "runAll()");

    // Run the exact same vectors in Node.js v24+ and compare byte-for-byte!
    let node_path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/wpt_vectors.mjs");
    let node_out = std::process::Command::new("node")
        .arg("--input-type=module")
        .arg("-e")
        .arg(format!(
            "import {{ runAll }} from {node_path:?}; console.log(JSON.stringify(await runAll()));"
        ))
        .output()
        .expect("failed to run node for differential oracle");
    assert!(
        node_out.status.success(),
        "node oracle failed: {}",
        String::from_utf8_lossy(&node_out.stderr)
    );
    let node_json = String::from_utf8(node_out.stdout)
        .unwrap()
        .trim()
        .to_string();

    if ibex_json != node_json {
        // Pretty diff by top-level section
        panic!(
            "Differential mismatch vs Node.js!\n--- IBEX ---\n{ibex_json}\n--- NODE ---\n{node_json}"
        );
    }

    // Additional strict WHATWG assertions where Ibex matches browsers/WPT even more strictly than Node
    let strict = eval_json_async(
        &mut vm,
        "",
        "(async () => {\n\
            const t = new EventTarget();\n\
            const ev = new Event('re');\n\
            let reName = 'NONE';\n\
            t.addEventListener('re', () => { try { t.dispatchEvent(ev); } catch (e) { reName = (e instanceof DOMException ? 'DOM:' : '') + e.name; } });\n\
            t.dispatchEvent(ev);\n\
            const loneCr = await new Blob(['a\\rb'], { endings: 'native' }).text();\n\
            const ws = new WebSocket('ws://example.com/c');\n\
            let badCode = 'OK', longReason = 'OK';\n\
            try { ws.close(1001); } catch (e) { badCode = (e instanceof DOMException ? 'DOM:' : '') + e.name; }\n\
            try { ws.close(1000, 'x'.repeat(124)); } catch (e) { longReason = (e instanceof DOMException ? 'DOM:' : '') + e.name; }\n\
            return [reName, loneCr, badCode, longReason];\n\
        })()",
    );
    assert_eq!(
        strict,
        r#"["DOM:InvalidStateError","a\nb","DOM:InvalidAccessError","DOM:SyntaxError"]"#
    );

    // Also run the full differential WPT suite under OCap lockdown_intrinsics_with_options(false)!
    let mut locked_vm = Vm::new(VmConfig::default()).unwrap();
    ibex_web_core::install(&mut locked_vm).unwrap();
    ibex_web_core::install_web_fetch(&mut locked_vm).unwrap();
    ibex_web_core::install_websocket(&mut locked_vm, None).unwrap();
    locked_vm.lockdown_intrinsics_with_options(false);
    let locked_json = eval_json_async(&mut locked_vm, vectors, "runAll()");
    assert_eq!(
        locked_json, node_json,
        "locked-down VM must still match Node v24!"
    );
}

#[cfg(all(feature = "websocket", not(feature = "web-fetch")))]
#[test]
fn tier3_alone_without_web_fetch_degrades_gracefully() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    ibex_web_core::install_websocket(&mut vm, None).unwrap();
    let json = eval_json_async(
        &mut vm,
        "",
        "(() => {\n\
            const ws = new WebSocket('ws://example.com/solo');\n\
            return [typeof Blob === 'undefined', typeof Headers === 'undefined', ws.binaryType];\n\
        })()",
    );
    assert_eq!(json, r#"[true,true,"arraybuffer"]"#);
}

#[cfg(all(
    feature = "web-fetch",
    feature = "websocket",
    feature = "subtle-crypto"
))]
#[test]
fn llp0013_websocket_ocap_blocks_constructor_escape_attributes_caps_and_locks_web_core() {
    use ibex_web_core::{
        WsCapError, WsHostActions, install, install_subtle_crypto, install_web_fetch,
        install_websocket_with_options, lockdown_web_core, unregister_websocket_host,
        ws_create_instance_with_cap, ws_deliver_binary_checked, ws_deliver_close, ws_deliver_open,
        ws_deliver_text_checked, ws_ids_for_cap, ws_prototype,
    };
    use std::sync::Mutex;

    const CAP_PKG_A: u64 = 101;
    const CAP_PKG_B: u64 = 202;

    #[derive(Clone)]
    struct CapPolicyWsHost {
        log: Arc<Mutex<Vec<String>>>,
        revoked: Arc<Mutex<std::collections::HashSet<u64>>>,
        active_conns: Arc<Mutex<usize>>,
        max_conns: usize,
        inbound_bytes: Arc<Mutex<usize>>,
        max_inbound_bytes: usize,
        terminated: Arc<Mutex<Vec<(u64, u64)>>>,
    }

    impl CapPolicyWsHost {
        fn new(max_conns: usize, max_inbound_bytes: usize) -> Self {
            Self {
                log: Arc::new(Mutex::new(Vec::new())),
                revoked: Arc::new(Mutex::new(std::collections::HashSet::new())),
                active_conns: Arc::new(Mutex::new(0)),
                max_conns,
                inbound_bytes: Arc::new(Mutex::new(0)),
                max_inbound_bytes,
                terminated: Arc::new(Mutex::new(Vec::new())),
            }
        }
    }

    impl WsHostActions for CapPolicyWsHost {
        fn on_open(&mut self, ws_id: u64, url: String, _protocols: Vec<String>) {
            self.log
                .lock()
                .unwrap()
                .push(format!("unattributed-open:{ws_id}:{url}"));
        }
        fn on_send_text(&mut self, ws_id: u64, text: String) {
            self.log
                .lock()
                .unwrap()
                .push(format!("unattributed-send:{ws_id}:{text}"));
        }
        fn on_send_binary(&mut self, _ws_id: u64, _bytes: Vec<u8>) {}
        fn on_close(&mut self, _ws_id: u64, _code: u16, _reason: String) {}

        fn on_open_with_cap(
            &mut self,
            cap_id: u64,
            ws_id: u64,
            url: String,
            _protocols: Vec<String>,
        ) -> Result<(), WsCapError> {
            if self.revoked.lock().unwrap().contains(&cap_id) {
                return Err(WsCapError::new("revoked", "capability revoked"));
            }
            let allowed = match cap_id {
                CAP_PKG_A => url.starts_with("wss://allowed-a.example/"),
                CAP_PKG_B => url.starts_with("wss://allowed-b.example/"),
                _ => false,
            };
            if !allowed {
                return Err(WsCapError::new(
                    "outside_grant",
                    format!("origin refused for cap {cap_id}: {url}"),
                ));
            }
            let mut active = self.active_conns.lock().unwrap();
            if *active >= self.max_conns {
                return Err(WsCapError::new(
                    "budget_exhausted",
                    "max concurrent sockets reached",
                ));
            }
            *active += 1;
            self.log
                .lock()
                .unwrap()
                .push(format!("open:{cap_id}:{ws_id}:{url}"));
            Ok(())
        }

        fn on_send_text_with_cap(
            &mut self,
            cap_id: u64,
            ws_id: u64,
            text: String,
        ) -> Result<(), WsCapError> {
            if self.revoked.lock().unwrap().contains(&cap_id) {
                return Err(WsCapError::new("revoked", "capability revoked"));
            }
            self.log
                .lock()
                .unwrap()
                .push(format!("send:{cap_id}:{ws_id}:{text}"));
            Ok(())
        }

        fn on_send_binary_with_cap(
            &mut self,
            cap_id: u64,
            ws_id: u64,
            bytes: Vec<u8>,
        ) -> Result<(), WsCapError> {
            if self.revoked.lock().unwrap().contains(&cap_id) {
                return Err(WsCapError::new("revoked", "capability revoked"));
            }
            self.log
                .lock()
                .unwrap()
                .push(format!("send-bin:{cap_id}:{ws_id}:{}", bytes.len()));
            Ok(())
        }

        fn on_close_with_cap(&mut self, cap_id: u64, ws_id: u64, code: u16, reason: String) {
            // Intentionally does NOT release active_conns (socket is only CLOSING).
            self.log
                .lock()
                .unwrap()
                .push(format!("close:{cap_id}:{ws_id}:{code}:{reason}"));
        }

        fn on_inbound_frame_with_cap(
            &mut self,
            cap_id: u64,
            _ws_id: u64,
            byte_len: usize,
        ) -> Result<(), WsCapError> {
            if self.revoked.lock().unwrap().contains(&cap_id) {
                return Err(WsCapError::new("revoked", "capability revoked"));
            }
            let mut used = self.inbound_bytes.lock().unwrap();
            if *used + byte_len > self.max_inbound_bytes {
                return Err(WsCapError::new(
                    "budget_exhausted",
                    "inbound byte cap exceeded",
                ));
            }
            *used += byte_len;
            Ok(())
        }

        fn on_socket_terminated(&mut self, cap_id: u64, ws_id: u64) {
            let mut active = self.active_conns.lock().unwrap();
            *active = active.saturating_sub(1);
            self.terminated.lock().unwrap().push((cap_id, ws_id));
            self.log
                .lock()
                .unwrap()
                .push(format!("terminated:{cap_id}:{ws_id}"));
        }
    }

    let host = CapPolicyWsHost::new(1, 10);
    let log = host.log.clone();
    let revoked = host.revoked.clone();
    let active_conns = host.active_conns.clone();
    let terminated = host.terminated.clone();

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    install(&mut vm).unwrap();
    install_web_fetch(&mut vm).unwrap();
    install_websocket_with_options(&mut vm, Some(Box::new(host)), false).unwrap();
    install_subtle_crypto(&mut vm).unwrap();
    lockdown_web_core(&mut vm);

    // Mint per-package HostCap constructors carrying CAP_PKG_A / CAP_PKG_B.
    let proto = ws_prototype(&mut vm);
    assert!(
        proto.is_object(),
        "WebSocket.prototype must be retrievable even when expose_global=false"
    );
    let (ws_a_ctor, _slot_a) = vm
        .mint_host_ctor_cap(
            "WebSocket",
            proto,
            Box::new(|vm, _slot, args| ws_create_instance_with_cap(vm, CAP_PKG_A, args)),
        )
        .unwrap();
    let r_a = vm.push_root(ws_a_ctor);
    let a_key = vm.roots.atoms.intern("__pkgA_WS");
    let g_ptr = vm.roots.intrinsics.global_obj;
    let a_val = vm.root_at(r_a);
    ibex_vm::object::put_own_prop_unchecked(&mut vm, g_ptr, a_key, a_val).unwrap();
    vm.pop_roots(r_a);

    // 1. Verify globalThis.WebSocket is absent, PkgA opens allowed origin, constructor escape FAILS,
    //    denied origin & concurrency budget throw frozen structured CAP_DENIED TypeErrors, and
    //    lockdown_web_core froze prototypes & globals!
    let json = eval_json_async(
        &mut vm,
        "",
        r#"(() => {
            const globalWsAbsent = typeof globalThis.WebSocket === "undefined";
            const s = new __pkgA_WS("wss://allowed-a.example/chat");
            s.binaryType = "arraybuffer";
            const isInstance = s instanceof __pkgA_WS;
            globalThis.__liveSocket = s;
            globalThis.__received = [];
            s.onmessage = (ev) => {
                globalThis.__received.push(typeof ev.data === "string" ? ev.data : ("bin:" + ev.data.byteLength));
            };
            // Re-enter new __pkgA_WS(...) directly inside onclose to prove ws_deliver_close
            // released both Mutex<WsHostState> and the concurrency lease BEFORE entering JS!
            s.onclose = () => {
                globalThis.__reopened = new __pkgA_WS("wss://allowed-a.example/reopened");
            };

            let ctorEscapeBlocked = false;
            try {
                new s.constructor("wss://evil.example/steal");
            } catch (e) {
                ctorEscapeBlocked = (e instanceof TypeError) && String(e.message).includes("Illegal constructor");
            }

            let deniedOriginFrozenStructured = false;
            try {
                new __pkgA_WS("wss://allowed-b.example/nope");
            } catch (e) {
                deniedOriginFrozenStructured = (e instanceof TypeError)
                    && Object.isFrozen(e)
                    && e.code === "CAP_DENIED"
                    && e.reason === "outside_grant"
                    && e.cap === "exact:ws";
            }

            let budgetFrozenStructured = false;
            try {
                new __pkgA_WS("wss://allowed-a.example/second");
            } catch (e) {
                budgetFrozenStructured = (e instanceof TypeError)
                    && Object.isFrozen(e)
                    && e.code === "CAP_DENIED"
                    && e.reason === "budget_exhausted"
                    && e.cap === "exact:ws";
            }

            let protoPolluteBlocked = false;
            try {
                Object.getPrototypeOf(s).evil = 1;
            } catch (e) {
                protoPolluteBlocked = true;
            }

            let urlProtoFrozen = false;
            try {
                URL.prototype.evil = 1;
            } catch (e) {
                urlProtoFrozen = true;
            }

            let subtleFrozen = false;
            try {
                crypto.subtle.evil = 1;
            } catch (e) {
                subtleFrozen = true;
            }

            const urlDesc = Object.getOwnPropertyDescriptor(globalThis, "URL");
            const headersDesc = Object.getOwnPropertyDescriptor(globalThis, "Headers");

            return {
                globalWsAbsent,
                isInstance,
                ctorEscapeBlocked,
                deniedOriginFrozenStructured,
                budgetFrozenStructured,
                protoPolluteBlocked,
                urlProtoFrozen,
                subtleFrozen,
                urlLocked: urlDesc.writable === false && urlDesc.configurable === false,
                headersLocked: headersDesc.writable === false && headersDesc.configurable === false,
            };
        })()"#,
    );
    assert_eq!(
        json,
        r#"{"globalWsAbsent":true,"isInstance":true,"ctorEscapeBlocked":true,"deniedOriginFrozenStructured":true,"budgetFrozenStructured":true,"protoPolluteBlocked":true,"urlProtoFrozen":true,"subtleFrozen":true,"urlLocked":true,"headersLocked":true}"#
    );

    // Only the single authorized socket for CAP_PKG_A is registered; denied/escaped attempts never entered host state!
    let ids_a = ws_ids_for_cap(&vm, CAP_PKG_A);
    assert_eq!(ids_a.len(), 1);
    assert!(ws_ids_for_cap(&vm, CAP_PKG_B).is_empty());
    assert_eq!(*active_conns.lock().unwrap(), 1);
    let ws_id = ids_a[0];

    // 2. Deliver open + checked inbound frames (byte cap = 10: 4 + 3 allowed, next 8 suppressed).
    ws_deliver_open(&mut vm, ws_id, "", "").unwrap();
    assert!(ws_deliver_text_checked(&mut vm, ws_id, "ping").unwrap());
    assert!(ws_deliver_binary_checked(&mut vm, ws_id, &[1, 2, 3]).unwrap());
    assert!(
        !ws_deliver_text_checked(&mut vm, ws_id, "12345678").unwrap(),
        "oversized inbound frame must be suppressed before JS sees it"
    );
    assert_eq!(
        eval_json_async(&mut vm, "", "globalThis.__received"),
        r#"["ping","bin:3"]"#
    );

    // 3. JS ws.close() transitions to CLOSING only — MUST NOT invoke on_socket_terminated or
    //    release concurrency budget!
    let close_req_check = eval_json_async(
        &mut vm,
        "",
        r#"(() => {
            __liveSocket.close(1000, "bye");
            try {
                new __pkgA_WS("wss://allowed-a.example/while-closing");
                return false;
            } catch (e) {
                return (e instanceof TypeError) && Object.isFrozen(e)
                    && e.code === "CAP_DENIED" && e.reason === "budget_exhausted";
            }
        })()"#,
    );
    assert_eq!(close_req_check, "true");
    assert_eq!(*active_conns.lock().unwrap(), 1);
    assert!(terminated.lock().unwrap().is_empty());

    // 4. Terminal ws_deliver_close releases the concurrency lease & mutex BEFORE JS onclose runs,
    //    so onclose re-enters new __pkgA_WS(...) with zero deadlock and claims the freed slot!
    ws_deliver_close(&mut vm, ws_id, 1000, "bye", true).unwrap();
    assert_eq!(*terminated.lock().unwrap(), vec![(CAP_PKG_A, ws_id)]);
    assert_eq!(*active_conns.lock().unwrap(), 1);
    let ids_after_reopen = ws_ids_for_cap(&vm, CAP_PKG_A);
    assert_eq!(ids_after_reopen.len(), 1);
    let ws_id2 = ids_after_reopen[0];
    assert_ne!(ws_id2, ws_id);

    // 5. Open reopened socket, send attributed text, revoke CAP_PKG_A, verify send + inbound fail closed!
    ws_deliver_open(&mut vm, ws_id2, "", "").unwrap();
    let send_ok = eval_json_async(&mut vm, "", r#"(__reopened.send("hello"), true)"#);
    assert_eq!(send_ok, "true");

    revoked.lock().unwrap().insert(CAP_PKG_A);
    let send_revoked = eval_json_async(
        &mut vm,
        "",
        r#"(() => {
            try {
                __reopened.send("after-revoke");
                return false;
            } catch (e) {
                return (e instanceof TypeError)
                    && Object.isFrozen(e)
                    && e.code === "CAP_DENIED"
                    && e.reason === "revoked"
                    && e.cap === "exact:ws";
            }
        })()"#,
    );
    assert_eq!(send_revoked, "true");
    assert!(!ws_deliver_text_checked(&mut vm, ws_id2, "x").unwrap());
    assert!(!ws_deliver_binary_checked(&mut vm, ws_id2, b"x").unwrap());

    // 6. Session teardown via unregister_websocket_host fires on_socket_terminated for remaining sockets!
    unregister_websocket_host(&vm);
    assert_eq!(*active_conns.lock().unwrap(), 0);
    assert_eq!(
        *terminated.lock().unwrap(),
        vec![(CAP_PKG_A, ws_id), (CAP_PKG_A, ws_id2)]
    );

    let recorded = log.lock().unwrap().clone();
    assert_eq!(
        recorded,
        vec![
            format!("open:{CAP_PKG_A}:{ws_id}:wss://allowed-a.example/chat"),
            format!("close:{CAP_PKG_A}:{ws_id}:1000:bye"),
            format!("terminated:{CAP_PKG_A}:{ws_id}"),
            format!("open:{CAP_PKG_A}:{ws_id2}:wss://allowed-a.example/reopened"),
            format!("send:{CAP_PKG_A}:{ws_id2}:hello"),
            format!("terminated:{CAP_PKG_A}:{ws_id2}"),
        ]
    );
}
