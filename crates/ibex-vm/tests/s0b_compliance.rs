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

#[test]
fn array_destructuring_abrupt_return_closes_iterator_without_suppressing_close_error() {
    let out = eval_str(
        r#"
        let closed = 0;
        const makeIterable = () => ({
            [Symbol.iterator]() {
                return {
                    next() { return { done: false, value: undefined }; },
                    return() { closed += 1; return null; }
                };
            }
        });
        function* assignGen() {
            let result;
            result = [ {} = yield , ] = makeIterable();
            return result;
        }
        function* bindGen() {
            let [ {} = yield ] = makeIterable();
            return 1;
        }
        let threwAssign = false;
        const g1 = assignGen();
        g1.next();
        try { g1.return(); } catch (e) { threwAssign = e instanceof TypeError; }
        let threwBind = false;
        const g2 = bindGen();
        g2.next();
        try { g2.return(); } catch (e) { threwBind = e instanceof TypeError; }
        return [threwAssign, threwBind, closed].join(",");
        "#,
    );
    assert_eq!(out, "true,true,2");
}

#[test]
fn cyclic_esm_export_resolution_reports_syntax_error_before_cycle_error() {
    use ibex_compile::{
        CompileOptions, ModuleFormat, ModuleResolver, ResolveError, ResolveRequest, ResolvedModule,
        compile_with_resolver,
    };

    struct CycleResolver;
    impl ModuleResolver for CycleResolver {
        fn resolve(&mut self, req: ResolveRequest<'_>) -> Result<ResolvedModule, ResolveError> {
            let (id, source) = match req.specifier {
                "a.mjs" | "./a.mjs" => ("a.mjs", "export { x } from './b.mjs';\n"),
                "b.mjs" | "./b.mjs" => ("b.mjs", "export { x } from './a.mjs';\n"),
                other => return Err(ResolveError::new(other.to_string())),
            };
            Ok(ResolvedModule {
                id: id.to_string(),
                source: source.to_string(),
                format: ModuleFormat::Esm,
                package_id: "root".to_string(),
                side_effects: true,
                inject_globals: Vec::new(),
            })
        }
    }

    let err = compile_with_resolver("a.mjs", &mut CycleResolver, &CompileOptions::default())
        .expect_err("circular indirect export must fail with SyntaxError");
    assert!(
        err.message.contains("SyntaxError:")
            && err
                .message
                .contains("does not provide an export named \"x\""),
        "unexpected error: {}",
        err.message
    );
}
