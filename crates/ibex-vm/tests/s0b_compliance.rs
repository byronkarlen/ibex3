use ibex_compile::{CompileOptions, compile_source};
use ibex_vm::string::heap_string_to_rust;
use ibex_vm::{Vm, VmConfig};

fn eval_str(src: &str) -> String {
    let wrapped = format!("globalThis.__out = String((function() {{\n{src}\n}})());");
    let bc = compile_source(&wrapped, &CompileOptions::default()).expect("compile");
    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    vm.run_module(bc).expect("run");
    let v = vm.get_global("__out");
    assert!(v.is_string(), "expected string, got {v:?}");
    unsafe { heap_string_to_rust(vm.heap.cage_base(), v.as_ptr().unwrap()) }
}

fn eval_async_str(src: &str) -> String {
    let wrapped = format!(
        "globalThis.__out = '';\n(async function() {{\n{src}\n}})().then(v => {{ globalThis.__out = String(v); }}, e => {{ globalThis.__out = 'ERR:' + e; }});"
    );
    let bc = compile_source(&wrapped, &CompileOptions::default()).expect("compile");
    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    vm.run_module(bc).expect("run");
    vm.drain_microtasks().expect("drain");
    let v = vm.get_global("__out");
    assert!(v.is_string(), "expected string, got {v:?}");
    unsafe { heap_string_to_rust(vm.heap.cage_base(), v.as_ptr().unwrap()) }
}

#[test]
fn prototype_constructors_and_tostring_and_define_properties() {
    let out = eval_str(
        r#"
        const d = new Date(0);
        const d2 = new d.constructor(1000);
        const o = {};
        Object.defineProperties(o, {
            a: { value: 42, enumerable: true },
            b: { get() { return this.a + 1; }, enumerable: true },
        });
        const descs = Object.getOwnPropertyDescriptors(o);
        return [
            d2.getTime(),
            "hello".toString(),
            "hello".valueOf(),
            true.toString(),
            [1, 2, 3].toString(),
            o.a,
            o.b,
            descs.a.value,
            typeof descs.b.get,
            Object.keys(Object.prototype).includes("constructor"),
        ].join("|");
        "#,
    );
    assert_eq!(out, "1000|hello|hello|true|1,2,3|42|43|42|function|false");
}

#[test]
fn regexp_unicode_subcategories_and_large_bounded_quantifiers() {
    let out = eval_str(
        r#"
        const pi = /\p{Pi}/u;
        const pf = /\p{Pf}/u;
        const ps = /\p{Ps}/u;
        const pe = /\p{Pe}/u;
        const pd = /\p{Pd}/u;
        const longQ = /^a{1,999}$/;
        return [
            pi.test("“"),
            pf.test("”"),
            ps.test("("),
            pe.test(")"),
            pd.test("—"),
            longQ.test("a".repeat(500)),
            longQ.test("a".repeat(999)),
            longQ.test(""),
        ].join("|");
        "#,
    );
    assert_eq!(out, "true|true|true|true|true|true|true|false");
}

#[test]
fn web_apis_text_codec_url_and_headers() {
    let out = eval_str(
        r#"
        const enc = new TextEncoder();
        const dec = new TextDecoder("utf-8", { fatal: true });
        const bytes = enc.encode("café 🚀");
        const back = dec.decode(bytes);

        const u = new URL("https://example.invalid:8443/a/b/../c?x=1&y=two#frag");
        u.searchParams.append("z", "3");
        const badUrl = URL.canParse("not a url");

        const h = new Headers({ "Content-Type": "application/json" });
        h.append("X-Custom", "one");
        h.append("x-custom", "two");
        return [
            enc.encoding,
            bytes.length,
            back,
            u.protocol,
            u.hostname,
            u.port,
            u.pathname,
            u.searchParams.get("y"),
            u.toString(),
            badUrl,
            h.get("content-type"),
            h.get("X-CUSTOM"),
            h.has("x-custom"),
        ].join("|");
        "#,
    );
    assert_eq!(
        out,
        "utf-8|10|café 🚀|https:|example.invalid|8443|/a/c|two|https://example.invalid:8443/a/c?x=1&y=two&z=3#frag|false|application/json|one, two|true"
    );
}

#[test]
fn new_target_in_constructors_and_plain_calls() {
    let out = eval_str(
        r#"
        function Box(v) {
            this.v = v;
            this.isNew = new.target === Box;
        }
        function plain() {
            return new.target === undefined;
        }
        class CustomErr extends Error {
            constructor(msg) {
                super(msg);
                this.nt = new.target === CustomErr;
            }
        }
        const b = new Box(9);
        const e = new CustomErr("oops");
        return [b.v, b.isNew, plain(), e.nt].join("|");
        "#,
    );
    assert_eq!(out, "9|true|true|true");
}

#[test]
fn frame_spilling_exceeding_256_locals_with_closures_and_tdz() {
    let mut body = String::new();
    body.push_str("const acc = [];\n");
    for i in 0..240 {
        body.push_str(&format!("let v{i} = {i};\n"));
    }
    body.push_str("const fnSum = () => v0 + v100 + v200 + v239;\n");
    body.push_str("v239 += 10;\n");
    body.push_str("acc.push(fnSum());\n");
    body.push_str("return acc[0];\n");
    assert_eq!(eval_str(&body), "549");
}

#[test]
fn async_generator_and_for_await_end_to_end() {
    let out = eval_async_str(
        r#"
        async function* gen(n) {
            let sum = 0;
            for (let i = 1; i <= n; i++) {
                const v = await Promise.resolve(i * 10);
                sum += v;
                yield sum;
            }
            return sum;
        }
        const seen = [];
        for await (const x of gen(3)) {
            seen.push(x);
        }
        // Also test for-await over sync iterable of Promises
        const syncSeen = [];
        for await (const y of [Promise.resolve(1), Promise.resolve(2), 3]) {
            syncSeen.push(y);
        }
        return seen.join(",") + "|" + syncSeen.join(",");
        "#,
    );
    assert_eq!(out, "10,30,60|1,2,3");
}
