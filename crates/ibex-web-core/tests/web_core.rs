use ibex_compile::{CompileOptions, compile_source};
use ibex_vm::{Vm, VmConfig};
use ibex_web_core::{install, is_signal_aborted, register_abort_hook, unregister_abort_hook};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

fn run_web_js(src: &str) -> Vec<String> {
    let ibc = compile_source(src, &CompileOptions::default()).expect("compile failed");
    let mut vm = Vm::new(VmConfig::default()).expect("vm init failed");
    install(&mut vm).expect("web-core install failed");
    let logs = Arc::new(std::sync::Mutex::new(Vec::<String>::new()));
    let logs_clone = logs.clone();
    vm.print_sink = Some(Box::new(move |s| {
        logs_clone.lock().unwrap().push(s.to_owned());
    }));
    vm.run_module(ibc).expect("js runtime error");
    vm.drain_microtasks().expect("microtask drain error");
    let out = logs.lock().unwrap().clone();
    drop(vm);
    out
}

#[test]
fn dom_exception_properties_codes_and_inheritance() {
    let out = run_web_js(
        r#"
        const d0 = new DOMException();
        const d1 = new DOMException("aborted!", "AbortError");
        const d2 = new DOMException("missing", "NotFoundError");
        const d3 = new DOMException("bad syntax", "SyntaxError");
        const d4 = new DOMException("custom msg", "CustomError");
        console.log(d0 instanceof Error, d0 instanceof DOMException, d0.name, d0.message, d0.code);
        console.log(d1.name, d1.message, d1.code, DOMException.ABORT_ERR);
        console.log(d2.code, d3.code, d4.code, Object.prototype.toString.call(d1));
        "#,
    );
    assert_eq!(
        out,
        vec![
            "true true Error  0",
            "AbortError aborted! 20 20",
            "8 12 0 [object DOMException]",
        ]
    );
}

#[test]
fn text_encoder_decoder_and_base64_roundtrip() {
    let out = run_web_js(
        r#"
        const enc = new TextEncoder();
        const dec = new TextDecoder();
        const decFatal = new TextDecoder("UTF-8", { fatal: true });
        const decKeepBom = new TextDecoder("utf8", { ignoreBOM: true });

        const bytes = enc.encode("Hello café 🚀");
        console.log(enc.encoding, dec.encoding, bytes instanceof Uint8Array, bytes.length);
        console.log(dec.decode(bytes));

        // encodeInto stops before splitting multi-byte UTF-8 sequence and counts UTF-16 code units
        const dst5 = new Uint8Array(5);
        const r5 = enc.encodeInto("A🚀B", dst5);
        const dst4 = new Uint8Array(4);
        const r4 = enc.encodeInto("A🚀B", dst4);
        console.log(r5.read, r5.written, dst5[0], dec.decode(dst5.subarray(0, r5.written)), r4.read, r4.written);

        // BOM stripping vs ignoreBOM
        const withBom = new Uint8Array([0xEF, 0xBB, 0xBF, 0x68, 0x69]);
        console.log(dec.decode(withBom), decKeepBom.decode(withBom).charCodeAt(0));

        // Invalid UTF-8: replacement vs fatal TypeError
        const bad = new Uint8Array([0x41, 0xFF, 0xC0, 0xAF, 0x42]);
        const rep = dec.decode(bad);
        let fatalThrew = false;
        try { decFatal.decode(bad); } catch (e) { fatalThrew = e instanceof TypeError; }
        console.log(rep.length, rep.charCodeAt(1) === 0xFFFD, fatalThrew);

        // Decode from ArrayBuffer and DataView slice
        const ab = new ArrayBuffer(8);
        new Uint8Array(ab).set([0, 0, 105, 98, 101, 120, 0, 0]);
        const dv = new DataView(ab, 2, 4);
        console.log(dec.decode(dv));

        // atob / btoa
        const b64 = btoa("hello exact3!");
        console.log(b64, atob("  " + b64 + "\n"));
        let btoaErr = "";
        try { btoa("🚀"); } catch (e) { btoaErr = e.name + ":" + e.code; }
        let atobErr = "";
        try { atob("!!!"); } catch (e) { atobErr = e.name + ":" + e.code; }
        console.log(btoaErr, atobErr);
        "#,
    );
    assert_eq!(
        out,
        vec![
            "utf-8 utf-8 true 16",
            "Hello café 🚀",
            "3 5 65 A🚀 1 1",
            "hi 65279",
            "5 true true",
            "ibex",
            "aGVsbG8gZXhhY3QzIQ== hello exact3!",
            "InvalidCharacterError:5 InvalidCharacterError:5",
        ]
    );
}

#[test]
fn url_and_search_params_exact3_and_live_sync() {
    let out = run_web_js(
        r#"
        const u = new URL("/items?tag=exact", "https://example.test");
        console.log(u.href, u.origin, u.protocol, u.host, u.hostname, u.port, u.pathname, u.search);
        console.log(u.searchParams.get("tag"), u.searchParams.size);

        // Live sync: searchParams -> URL
        u.searchParams.append("tag", "ibex");
        u.searchParams.set("q", "hello world");
        console.log(u.search, u.href, u.searchParams.getAll("tag").join(","));

        // Live sync: URL.search -> searchParams
        u.search = "?b=2&a=1&b=3";
        console.log(u.searchParams.size, u.searchParams.has("b", "3"), u.searchParams.has("b", "9"));
        u.searchParams.sort();
        console.log(u.searchParams.toString());
        u.searchParams.delete("b", "2");
        console.log(u.searchParams.toString());

        // Setters & relative resolution
        const u2 = new URL("../v2/data?x=1#sec", "https://user:pw@Example.TEST:443/api/v1/old");
        console.log(u2.href, u2.username, u2.password, u2.hash);
        u2.port = "8443";
        u2.pathname = "/next";
        u2.hash = "top";
        console.log(u2.toJSON(), u2.host, u2.port);

        // URLSearchParams iterators & constructors
        const p1 = new URLSearchParams([["k1", "v1"], ["k2", "v2"]]);
        const items = [];
        for (const [k, v] of p1) items.push(k + "=" + v);
        const p2 = new URLSearchParams({ a: "10", b: "20" });
        const fe = [];
        p2.forEach((v, k) => fe.push(k + ":" + v));
        console.log(items.join(","), fe.join(","), URL.canParse("https://a.test"), URL.canParse("not a url"));
        "#,
    );
    assert_eq!(
        out,
        vec![
            "https://example.test/items?tag=exact https://example.test https: example.test example.test  /items ?tag=exact",
            "exact 1",
            "?tag=exact&tag=ibex&q=hello+world https://example.test/items?tag=exact&tag=ibex&q=hello+world exact,ibex",
            "3 true false",
            "a=1&b=2&b=3",
            "a=1&b=3",
            "https://user:pw@example.test/api/v2/data?x=1#sec user pw #sec",
            "https://user:pw@example.test:8443/next?x=1#top example.test:8443 8443",
            "k1=v1,k2=v2 a:10,b:20 true false",
        ]
    );
}

#[test]
fn abort_controller_signal_any_and_rust_host_hooks() {
    let ibc = compile_source(
        r#"
        const log = [];
        const c1 = new AbortController();
        const c2 = new AbortController();
        const anySig = AbortSignal.any([c1.signal, c2.signal]);
        globalThis.__sig1 = c1.signal;
        globalThis.__sig2 = c2.signal;
        globalThis.__anySig = anySig;
        globalThis.__ctrl1 = c1;
        globalThis.__ctrl2 = c2;
        globalThis.__abortedAlready = AbortSignal.abort("preset");

        const fn1 = (ev) => log.push("l1:" + ev.type + ":" + c1.signal.reason.name);
        const fnRemoved = () => log.push("SHOULD_NOT_RUN");
        c1.signal.addEventListener("abort", fn1);
        c1.signal.addEventListener("abort", fnRemoved);
        c1.signal.removeEventListener("abort", fnRemoved);
        anySig.onabort = () => log.push("any:" + anySig.aborted + ":" + anySig.reason.name);

        globalThis.__trigger = () => {
            c1.abort();
            c1.abort("ignored-second");
            let threw = "";
            try { c1.signal.throwIfAborted(); } catch (e) { threw = e.name + ":" + e.code; }
            log.push("threw:" + threw);
            return log.join("|");
        };
        "#,
        &CompileOptions::default(),
    )
    .unwrap();

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    install(&mut vm).unwrap();
    vm.run_module(ibc).unwrap();

    let sig1 = vm.get_global("__sig1");
    let sig2 = vm.get_global("__sig2");
    let any_sig = vm.get_global("__anySig");
    let already = vm.get_global("__abortedAlready");

    assert!(!is_signal_aborted(&vm, sig1));
    assert!(!is_signal_aborted(&vm, any_sig));
    assert!(is_signal_aborted(&vm, already));

    let hits_sig1 = Arc::new(AtomicUsize::new(0));
    let hits_any = Arc::new(AtomicUsize::new(0));
    let hits_sig2 = Arc::new(AtomicUsize::new(0));
    let hits_already = Arc::new(AtomicUsize::new(0));

    let h1_cnt = hits_sig1.clone();
    let _h1 = register_abort_hook(
        &vm,
        sig1,
        Box::new(move || {
            h1_cnt.fetch_add(1, Ordering::SeqCst);
        }),
    )
    .unwrap();
    let ha_cnt = hits_any.clone();
    let _ha = register_abort_hook(
        &vm,
        any_sig,
        Box::new(move || {
            ha_cnt.fetch_add(1, Ordering::SeqCst);
        }),
    )
    .unwrap();
    let h2_cnt = hits_sig2.clone();
    let h2 = register_abort_hook(
        &vm,
        sig2,
        Box::new(move || {
            h2_cnt.fetch_add(1, Ordering::SeqCst);
        }),
    )
    .unwrap();
    assert!(unregister_abort_hook(h2.clone()));
    assert!(!unregister_abort_hook(h2));

    // Registering on an already-aborted signal fires immediately!
    let hal_cnt = hits_already.clone();
    let _hal = register_abort_hook(
        &vm,
        already,
        Box::new(move || {
            hal_cnt.fetch_add(1, Ordering::SeqCst);
        }),
    )
    .unwrap();
    assert_eq!(hits_already.load(Ordering::SeqCst), 1);

    // Trigger c1.abort() from JS -> fires JS listeners + host hooks on both c1.signal AND anySig!
    let trigger = vm.get_global("__trigger");
    let res = vm
        .call_value(trigger, ibex_value::Value::UNDEFINED, &[])
        .unwrap();
    assert_eq!(
        vm.format_value(res),
        "l1:abort:AbortError|any:true:AbortError|threw:AbortError:20"
    );
    assert_eq!(hits_sig1.load(Ordering::SeqCst), 1);
    assert_eq!(hits_any.load(Ordering::SeqCst), 1);
    assert_eq!(hits_sig2.load(Ordering::SeqCst), 0);
    let sig1_after = vm.get_global("__sig1");
    let any_after = vm.get_global("__anySig");
    assert!(is_signal_aborted(&vm, sig1_after));
    assert!(is_signal_aborted(&vm, any_after));
}

#[test]
fn exact3_es2024_builtins_dataview_errors_typedarray_and_structured_clone() {
    let out = run_web_js(
        r#"
        // DataView all types + endianness + bounds + ArrayBuffer.isView
        const ab = new ArrayBuffer(28);
        const dv = new DataView(ab, 4, 24);
        dv.setInt8(0, -42);
        dv.setUint8(1, 250);
        dv.setInt16(2, -1234, true);
        dv.setUint16(4, 0xABCD, false);
        dv.setInt32(6, -100000, true);
        dv.setFloat32(10, 1.5, false);
        dv.setBigInt64(14, -9007199254740995n, true);
        let oob = false;
        try { dv.getUint16(23); } catch (e) { oob = e instanceof RangeError; }
        console.log(
            dv.buffer === ab,
            dv.byteOffset,
            dv.byteLength,
            ArrayBuffer.isView(dv),
            dv.getInt8(0),
            dv.getUint8(1),
            dv.getInt16(2, true),
            dv.getUint16(4, false),
            dv.getInt32(6, true),
            dv.getFloat32(10, false),
            dv.getBigInt64(14, true).toString(),
            oob
        );

        // EvalError & URIError
        const ee = new EvalError("bad eval");
        const ue = new URIError("bad uri");
        let decodeUriErr = false;
        try { decodeURIComponent("%ZZ"); } catch (e) { decodeUriErr = e instanceof URIError; }
        console.log(ee instanceof Error, ee instanceof EvalError, ee.name, ee.message, ue instanceof Error, ue instanceof URIError, decodeUriErr);

        // TypedArray.prototype.toSorted / toReversed / with / slice
        const ta = new Int32Array([30, -5, 10, 2]);
        const sorted = ta.toSorted();
        const rev = ta.toReversed();
        const replaced = ta.with(-1, 99);
        console.log(ta[0], sorted[0], sorted[3], rev[0], replaced[3]);

        // structuredClone with TypedArray, Date, RegExp, circular object
        const orig = { arr: new Uint8Array([7, 8, 9]), d: new Date(1700000000000), re: /abc/gi };
        orig.self = orig;
        const cloned = structuredClone(orig);
        cloned.arr[0] = 77;
        console.log(orig.arr[0], cloned.arr[0], cloned.d.getTime(), cloned.re.source, cloned.self === cloned);

        // queueMicrotask
        queueMicrotask(() => console.log("microtask-ran"));
        "#,
    );
    assert_eq!(
        out,
        vec![
            "true 4 24 true -42 250 -1234 43981 -100000 1.5 -9007199254740995 true",
            "true true EvalError bad eval true true true",
            "30 -5 30 2 99",
            "7 77 1700000000000 abc true",
            "microtask-ran",
        ]
    );
}

#[test]
fn detached_array_buffer_throws_type_error_on_dataview_and_text_decoder() {
    let ibc = compile_source(
        r#"
        const ab = new ArrayBuffer(8);
        const dv = new DataView(ab);
        dv.setUint32(0, 0x11223344, false);
        globalThis.__ab = ab;
        globalThis.__dv = dv;
        globalThis.__checkAfterDetach = () => {
            const res = [];
            try { dv.getUint8(0); res.push("no"); } catch (e) { res.push(e.name); }
            try { void dv.byteLength; res.push("no"); } catch (e) { res.push(e.name); }
            try { new DataView(ab); res.push("no"); } catch (e) { res.push(e.name); }
            try { new TextDecoder().decode(dv); res.push("no"); } catch (e) { res.push(e.name); }
            return res.join(",");
        };
        "#,
        &CompileOptions::default(),
    )
    .unwrap();
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    install(&mut vm).unwrap();
    vm.run_module(ibc).unwrap();
    let ab = vm.get_global("__ab");
    vm.detach_array_buffer(ab).unwrap();
    let check = vm.get_global("__checkAfterDetach");
    let out = vm
        .call_value(check, ibex_value::Value::UNDEFINED, &[])
        .unwrap();
    assert_eq!(
        vm.format_value(out),
        "TypeError,TypeError,TypeError,TypeError"
    );
}

#[test]
fn es2024_json_groupby_split_tospliced_with_fill_edge_cases() {
    let out = run_web_js(
        r#"
        // JSON.stringify function replacer + string space + toJSON
        const obj = { a: 1, b: 2, c: { toJSON(k) { return "k=" + k; } } };
        const s1 = JSON.stringify(obj, (k, v) => k === "b" ? undefined : (typeof v === "number" ? v * 10 : v), "..");
        console.log(s1.replaceAll("\n", "|"));

        // JSON.parse reviver deleting keys via undefined & nested bottom-up order
        const order = [];
        const p = JSON.parse('{"a":1,"b":{"x":2,"drop":3},"arr":[1,2,3]}', (k, v) => {
            order.push(k);
            if (k === "drop") return undefined;
            if (typeof v === "number") return v + 10;
            return v;
        });
        console.log(p.a, p.b.x, "drop" in p.b, p.arr.join(","), order.join(","));

        // Object.groupBy null prototype + iterable
        const g = Object.groupBy("abca", (ch, idx) => ch);
        console.log(Object.getPrototypeOf(g), g.a.join(""), g.b.join(""), g.c.join(""));

        // Array.prototype.toSpliced / with / fill negative bounds & RangeError
        const base = [10, 20, 30, 40];
        let withOob = false;
        try { base.with(4, 1); } catch (e) { withOob = e instanceof RangeError; }
        let withNegOob = false;
        try { base.with(-5, 1); } catch (e) { withNegOob = e instanceof RangeError; }
        const filled = [1, 2, 3, 4, 5].fill(9, -3, -1);
        console.log(base.toSpliced(-2, 1, 99, 100).join(","), base.with(-2, 77).join(","), base.join(","), withOob, withNegOob, filled.join(","));

        // String.prototype.split limit=0, ToUint32(-1), RegExp limit
        console.log(
            "a,b,c".split(",", 0).length,
            "a,b,c".split(",", -1).join("|"),
            "a1b2c3d".split(/\d/, 2).join("|"),
            "abc".split("", 2).join("|")
        );
        "#,
    );
    assert_eq!(
        out,
        vec![
            r#"{|.."a": 10,|.."c": "k=c"|}"#,
            "11 12 false 11,12,13 a,x,drop,b,0,1,2,arr,",
            "null aa b c",
            "10,20,99,100,40 10,20,77,40 10,20,30,40 true true 1,2,9,9,5",
            "0 a|b|c a|b a|b",
        ]
    );
}

#[test]
fn url_ipv6_non_special_and_invalid_errors() {
    let out = run_web_js(
        r#"
        const ipv6 = new URL("http://[::1]:8080/p");
        const data = new URL("data:text/plain;base64,SGVsbG8=");
        const parsedNull = URL.parse("http://[::invalid");
        let threw = false;
        try { new URL("/rel-without-base"); } catch (e) { threw = e instanceof TypeError; }
        console.log(ipv6.hostname, ipv6.port, ipv6.origin, data.protocol, data.origin, data.pathname, parsedNull, threw);
        "#,
    );
    assert_eq!(
        out,
        vec!["[::1] 8080 http://[::1]:8080 data: null text/plain;base64,SGVsbG8= null true"]
    );
}

#[cfg(feature = "web-fetch")]
#[test]
fn request_null_body_preserves_inherited_post_body_and_edges() {
    let src = r#"
        (async () => {
            // 1. new Request(original, { body: null }) preserves POST payload and consumes original.
            const orig1 = new Request("https://example.com/", { method: "POST", body: "payload" });
            const req1 = new Request(orig1, { body: null });
            const t1 = await req1.text();

            // 2. new Request(original, { body: undefined }) behaves identically.
            const orig2 = new Request("https://example.com/", { method: "POST", body: "payload" });
            const req2 = new Request(orig2, { body: undefined });
            const t2 = await req2.text();

            // 3. Changing method to PUT with body: null still transfers payload.
            const orig3 = new Request("https://example.com/", { method: "POST", body: "payload" });
            const req3 = new Request(orig3, { method: "PUT", body: null });
            const t3 = await req3.text();

            // 4. Changing method to GET/HEAD with body: null throws TypeError without consuming original.
            const orig4 = new Request("https://example.com/", { method: "POST", body: "payload" });
            let getNullThrew = false;
            try { new Request(orig4, { method: "GET", body: null }); } catch (e) { getNullThrew = e instanceof TypeError; }
            let headNullThrew = false;
            try { new Request(orig4, { method: "HEAD", body: null }); } catch (e) { headNullThrew = e instanceof TypeError; }
            const orig4StillUnused = !orig4.bodyUsed;
            const orig4Text = await orig4.text();

            // 5. Explicit replacement body leaves original unconsumed.
            const orig5 = new Request("https://example.com/", { method: "POST", body: "payload" });
            const req5 = new Request(orig5, { body: "replacement" });
            const orig5UnusedAfter = !orig5.bodyUsed;
            const req5Text = await req5.text();
            const orig5Text = await orig5.text();

            // 6. URL + { method: "POST", body: null } has null body and empty text.
            const req6 = new Request("https://example.com/", { method: "POST", body: null });
            const t6 = await req6.text();

            // 7. Already-used POST Request: { body: null } throws TypeError, { body: "fresh" } succeeds.
            const orig7 = new Request("https://example.com/", { method: "POST", body: "payload" });
            await orig7.text();
            let usedNullThrew = false;
            try { new Request(orig7, { body: null }); } catch (e) { usedNullThrew = e instanceof TypeError; }
            const req7Fresh = new Request(orig7, { body: "fresh" });
            const t7Fresh = await req7Fresh.text();

            // 8. Streaming POST Request + { body: null } transfers stream and marks original used.
            const stream = new ReadableStream({
                start(c) {
                    c.enqueue(new TextEncoder().encode("stream-payload"));
                    c.close();
                }
            });
            const orig8 = new Request("https://example.com/", { method: "POST", body: stream });
            const req8 = new Request(orig8, { body: null });
            const t8 = await req8.text();

            console.log(JSON.stringify({
                c1: t1 === "payload" && orig1.bodyUsed === true,
                c2: t2 === "payload" && orig2.bodyUsed === true,
                c3: t3 === "payload" && req3.method === "PUT" && orig3.bodyUsed === true,
                c4: getNullThrew && headNullThrew && orig4StillUnused && orig4Text === "payload",
                c5: orig5UnusedAfter && req5Text === "replacement" && orig5Text === "payload",
                c6: req6.method === "POST" && req6.body === null && t6 === "",
                c7: usedNullThrew && t7Fresh === "fresh",
                c8: t8 === "stream-payload" && orig8.bodyUsed === true,
            }));
        })();
    "#;
    let ibc = compile_source(src, &CompileOptions::default()).expect("compile failed");
    let mut vm = Vm::new(VmConfig::default()).expect("vm init failed");
    install(&mut vm).expect("web-core install failed");
    ibex_web_core::install_web_fetch(&mut vm).expect("web-fetch install failed");
    let logs = Arc::new(std::sync::Mutex::new(Vec::<String>::new()));
    let logs_clone = logs.clone();
    vm.print_sink = Some(Box::new(move |s| {
        logs_clone.lock().unwrap().push(s.to_owned());
    }));
    vm.run_module(ibc).expect("js runtime error");
    vm.drain_microtasks().expect("microtask drain error");
    let out = logs.lock().unwrap().clone();
    assert_eq!(
        out,
        vec![
            r#"{"c1":true,"c2":true,"c3":true,"c4":true,"c5":true,"c6":true,"c7":true,"c8":true}"#
        ]
    );
}
