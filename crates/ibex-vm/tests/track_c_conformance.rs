//! Track C ES2024 conformance regression tests covering:
//! 1. Synthetic-shape getter PIC guard (`fn.caller` / `SYNTH_SHAPE_*` OOB panic fix)
//! 2. Array `for..in` non-enumerable own index descriptor filtering
//! 3. Proxy `setPrototypeOf` / `getOwnPropertyDescriptor` (`RegExp.lastIndex`) / `set` / holey array prototype trap
//! 4. Strict vs sloppy `delete` on non-configurable properties (`Boolean.prototype`, `RegExp.lastIndex`, closure `prototype`, Proxy)
//! 5. `JSON.parse` reviver non-configurable array element preservation & `JSON.stringify` BigInt `toJSON` primitive receiver
//! 6. `BigInt` / `Symbol` `[[Construct]]` (`isConstructor`, `new`, `super()`, signed-radix `SyntaxError`)
//! 7. Template literal `ToString` (`PrimHint::String`) for `BigInt` and `Symbol` wrapper objects
//! 8. `Promise` constructor executor check before `GetPrototypeFromConstructor`
//! 9. `RegExp.prototype.flags` accessor lookup & `String.prototype.replaceAll` with `Symbol.replace = undefined`
//! 10. `FUNC_FLAG_NON_CONSTRUCTOR` for arrows, concise methods, and accessors

use ibex_compile::{CompileOptions, compile_source};
use ibex_vm::{Vm, VmConfig};

fn run_ok(src: &str, lockdown: bool) {
    let ibc = compile_source(src, &CompileOptions::default()).expect("compile failed");
    let cfg = VmConfig {
        lockdown,
        ..VmConfig::default()
    };
    let mut vm = Vm::new(cfg).expect("vm init failed");
    vm.run_module(ibc).expect("script failed");
}

#[test]
fn synthetic_shape_getter_pic_does_not_oob_panic() {
    run_ok(
        r#"
        "use strict";
        function f() {}
        let caught = 0;
        for (let i = 0; i < 16; i++) {
            try { void f.caller; } catch (e) { if (e instanceof TypeError) caught++; }
            try { void f.arguments; } catch (e) { if (e instanceof TypeError) caught++; }
        }
        if (caught !== 32) throw new Error("expected 32 TypeErrors, got " + caught);
        "#,
        false,
    );
}

#[test]
fn array_for_in_respects_non_enumerable_index_descriptor() {
    run_ok(
        r#"
        "use strict";
        const arr = [];
        Object.defineProperties(arr, {
            0: { value: 11, enumerable: false, configurable: true },
            1: { value: 22, enumerable: true, configurable: true },
        });
        const keys = [];
        for (const k in arr) keys.push(k);
        if (keys.join(",") !== "1") throw new Error("unexpected keys: " + keys.join(","));
        "#,
        false,
    );
}

#[test]
fn proxy_regexp_last_index_and_holey_array_proto_traps() {
    run_ok(
        r#"
        "use strict";
        // RegExp.lastIndex non-configurable descriptor through Proxy
        const re = /abc/g;
        const p1 = new Proxy(new Proxy(re, {}), {});
        const d = Object.getOwnPropertyDescriptor(p1, "lastIndex");
        if (!d || d.value !== 0 || !d.writable || d.enumerable || d.configurable) {
            throw new Error("bad lastIndex desc");
        }
        let threw = false;
        try { delete p1.lastIndex; } catch (e) { threw = e instanceof TypeError; }
        if (!threw) throw new Error("expected TypeError deleting RegExp.lastIndex");

        // Non-extensible setPrototypeOf invariant
        const target = Object.preventExtensions({});
        const p2 = new Proxy(new Proxy(target, {}), {});
        if (Reflect.setPrototypeOf(p2, {}) !== false) {
            throw new Error("expected setPrototypeOf false on non-extensible target");
        }

        // Holey array index write falls through to prototype Proxy trap
        let trapCount = 0;
        const protoProxy = new Proxy({}, {
            set(t, k, v) { trapCount++; return true; }
        });
        const origProto = Object.getPrototypeOf([]);
        const holey = new Array(2);
        Object.setPrototypeOf(holey, protoProxy);
        for (let i = 0; i < 4; i++) holey[1] = 42;
        Object.setPrototypeOf(holey, origProto);
        if (trapCount !== 4) throw new Error("expected 4 proto set traps, got " + trapCount);
        "#,
        false,
    );
}

#[test]
fn strict_delete_throws_on_non_configurable_and_sloppy_returns_false() {
    run_ok(
        r#"
        "use strict";
        let threw = false;
        try { delete Boolean.prototype; } catch (e) { threw = e instanceof TypeError; }
        if (!threw) throw new Error("strict delete Boolean.prototype must throw TypeError");
        function g() {}
        threw = false;
        try { delete g.prototype; } catch (e) { threw = e instanceof TypeError; }
        if (!threw) throw new Error("strict delete g.prototype must throw TypeError");
        "#,
        false,
    );
    run_ok(
        r#"
        if (delete Boolean.prototype !== false) {
            throw new Error("sloppy delete Boolean.prototype must return false");
        }
        "#,
        false,
    );
}

#[test]
fn json_reviver_non_configurable_array_and_bigint_tojson_receiver() {
    run_ok(
        r#"
        "use strict";
        const arrCreate = JSON.parse("[1, 2]", function(key, value) {
            if (key === "0") Object.defineProperty(this, "1", { configurable: false });
            if (key === "1") return 22;
            return value;
        });
        if (arrCreate[0] !== 1 || arrCreate[1] !== 2) {
            throw new Error("reviver create corrupted non-configurable elem: " + arrCreate[1]);
        }
        const arrDelete = JSON.parse("[1, 2]", function(key, value) {
            if (key === "0") Object.defineProperty(this, "1", { configurable: false });
            if (key === "1") return undefined;
            return value;
        });
        if (arrDelete[0] !== 1 || arrDelete[1] !== 2) {
            throw new Error("reviver delete corrupted non-configurable elem: " + arrDelete[1]);
        }
        Object.defineProperty(BigInt.prototype, "toJSON", {
            configurable: true,
            get() {
                "use strict";
                return () => typeof this;
            }
        });
        const s = JSON.stringify(1n);
        delete BigInt.prototype.toJSON;
        if (s !== '"bigint"') throw new Error("expected '\"bigint\"', got " + s);
        "#,
        false,
    );
}

#[test]
fn bigint_symbol_constructors_template_toprimitive_promise_and_regexp_replace_all() {
    run_ok(
        r#"
        "use strict";
        function isCtor(f) {
            try { Reflect.construct(function(){}, [], f); return true; }
            catch (e) { return false; }
        }
        if (!isCtor(BigInt) || !isCtor(Symbol)) throw new Error("BigInt/Symbol must be constructors");
        for (const bad of ["-0x1", "+0x1", "-0b1", "-0o7", "1_0", "10n"]) {
            let ok = false;
            try { BigInt(bad); } catch (e) { ok = e instanceof SyntaxError; }
            if (!ok) throw new Error("BigInt(" + bad + ") must throw SyntaxError");
        }
        class SubSym extends Symbol {}
        let symThrew = false;
        try { new SubSym(); } catch (e) { symThrew = e instanceof TypeError; }
        if (!symThrew) throw new Error("new SubSym() must throw TypeError");

        // Template literal ToString uses PrimHint::String
        const origBiStr = BigInt.prototype.toString;
        BigInt.prototype.toString = function() { return origBiStr.call(this) + "foo"; };
        if (`${Object(1n)}` !== "1foo") throw new Error("template BigInt wrapper failed");
        BigInt.prototype.toString = origBiStr;

        // Promise executor check before newTarget.prototype
        const bound = (function(){}).bind();
        Object.defineProperty(bound, "prototype", { get() { throw new RangeError("too early"); } });
        let pThrew = false;
        try { Reflect.construct(Promise, [], bound); } catch (e) { pThrew = e instanceof TypeError; }
        if (!pThrew) throw new Error("Promise must check executor before newTarget.prototype");

        // RegExp.prototype.flags getter override + replaceAll Symbol.replace = undefined
        const customRE = /./g;
        Object.defineProperty(customRE, Symbol.replace, { value: undefined });
        const replaced = "--- /./g ---".replaceAll(customRE, "a($1$<$<)");
        if (replaced !== "--- a($1$<$<) ---") throw new Error("bad replaceAll: " + replaced);

        const origFlagsDesc = Object.getOwnPropertyDescriptor(RegExp.prototype, "flags");
        Object.defineProperty(RegExp.prototype, "flags", { get() { return undefined; }, configurable: true });
        let mThrew = false;
        try { "".matchAll(/a/g); } catch (e) { mThrew = e instanceof TypeError; }
        Object.defineProperty(RegExp.prototype, "flags", origFlagsDesc);
        if (!mThrew) throw new Error("matchAll must observe overridden RegExp.prototype.flags");

        // Non-constructor functions (named arrow, concise method, getter)
        const arrow = () => {};
        const getter = Object.getOwnPropertyDescriptor({ get f() {} }, "f").get;
        const method = ({ m() {} }).m;
        if (isCtor(arrow) || isCtor(getter) || isCtor(method) || isCtor(function*(){})) {
            throw new Error("arrow/getter/method/generator must not be constructors");
        }
        Object.defineProperty(getter, "prototype", { get() { throw new RangeError("poison"); } });
        let hiThrew = false;
        try { getter[Symbol.hasInstance]({}); } catch (e) { hiThrew = e instanceof RangeError; }
        if (!hiThrew) throw new Error("getter should not have non-configurable own prototype");
        "#,
        false,
    );
}

#[test]
fn regexp_replace_and_flags_fast_path_observes_proto_overrides() {
    run_ok(
        r#"
        // Baseline fast path (non-global, global, sticky, empty match, $&, $1, $$)
        if ("/a?token=abc123&x=1".replace(/token=[a-zA-Z0-9_-]+/, "token=[REDACTED]") !== "/a?token=[REDACTED]&x=1") {
            throw new Error("plain replace mismatch");
        }
        if ("a1b2".replace(/(\d)/g, "[$1$$]") !== "a[1$]b[2$]") {
            throw new Error("global capture replace mismatch");
        }
        const sticky = /foo/y;
        sticky.lastIndex = 3;
        if ("barfoo".replace(sticky, "baz") !== "barbaz" || sticky.lastIndex !== 6) {
            throw new Error("sticky replace mismatch");
        }

        // 1) Overriding RegExp.prototype[Symbol.replace] must be observed
        const origSymRep = RegExp.prototype[Symbol.replace];
        RegExp.prototype[Symbol.replace] = function(s, r) { return "custom:" + s + ":" + r; };
        const r1 = "abc".replace(/b/, "X");
        RegExp.prototype[Symbol.replace] = origSymRep;
        if (r1 !== "custom:abc:X") throw new Error("Symbol.replace override missed: " + r1);

        // 2) Overriding RegExp.prototype.exec must be observed
        const origExec = RegExp.prototype.exec;
        let execCalls = 0;
        RegExp.prototype.exec = function(s) { execCalls++; return origExec.call(this, s); };
        const r2 = "abc".replace(/b/, "Y");
        RegExp.prototype.exec = origExec;
        if (r2 !== "aYc" || execCalls !== 1) throw new Error("exec override missed: " + r2 + "/" + execCalls);

        // 3) Overriding a flag getter (RegExp.prototype.global) must be observed
        const origGlobalDesc = Object.getOwnPropertyDescriptor(RegExp.prototype, "global");
        Object.defineProperty(RegExp.prototype, "global", { get() { return false; }, configurable: true });
        const r3 = "aba".replace(/a/g, "Z");
        const f3 = (/a/g).flags;
        Object.defineProperty(RegExp.prototype, "global", origGlobalDesc);
        if (r3 !== "Zba" || f3 !== "") throw new Error("global getter override missed: " + r3 + "/" + f3);

        // 4) Defining Object.prototype.unicodeSets must be observed by RegExp.prototype.flags
        Object.defineProperty(Object.prototype, "unicodeSets", { get() { return true; }, configurable: true });
        const f4 = (/a/).flags;
        delete Object.prototype.unicodeSets;
        if (f4 !== "v") throw new Error("Object.prototype.unicodeSets missed: " + f4);

        // 5) Own non-writable lastIndex on a global RegExp must throw TypeError
        const frozenLi = /a/g;
        Object.defineProperty(frozenLi, "lastIndex", { value: 1, writable: false });
        let liThrew = false;
        try { "aba".replace(frozenLi, "X"); } catch (e) { liThrew = e instanceof TypeError; }
        if (!liThrew) throw new Error("non-writable lastIndex must throw TypeError");
        "#,
        false,
    );
}

#[test]
fn wave8_promise_fast_paths_native_getter_pic_and_json_gc_stress() {
    // 1. Promise.resolve / .then / Promise.all fast paths + ES2024 override invalidation
    let mut vm1 = Vm::new(VmConfig {
        lockdown: false,
        ..VmConfig::default()
    })
    .unwrap();
    let ibc1 = compile_source(
        r#"
        let results = [];
        // Baseline fast path: primitives, plain promises, empty array, rejection, thenable fallback
        Promise.all([]).then(v => { results.push("empty:" + v.length); });
        Promise.all([Promise.resolve(1), 2, Promise.resolve("ok")]).then(v => {
            results.push("mix:" + v.join(","));
        });
        Promise.all([Promise.resolve(10), Promise.reject("boom"), Promise.resolve(20)]).catch(e => {
            results.push("rej:" + e);
        });
        // Non-Promise thenable inside Promise.all must bail out to full ES2024 path!
        let thenableCalled = 0;
        const thenable = { then(res) { thenableCalled++; res(99); } };
        Promise.all([Promise.resolve(1), thenable]).then(v => {
            results.push("thenable:" + v.join(",") + ":" + thenableCalled);
        });

        // Override Promise.resolve directly on constructor (does NOT bump proto_epoch!)
        const origResolve = Promise.resolve;
        let customResHits = 0;
        Promise.resolve = function(x) { customResHits++; return origResolve.call(Promise, typeof x === "number" ? x + 100 : x); };
        Promise.all([1, 2]).then(v => {
            results.push("resOverride:" + v.join(",") + ":" + customResHits);
        });
        Promise.resolve = origResolve;

        // Override Promise[Symbol.species] directly on constructor
        const origSpecDesc = Object.getOwnPropertyDescriptor(Promise, Symbol.species);
        let speciesHits = 0;
        Object.defineProperty(Promise, Symbol.species, {
            get() { speciesHits++; return Promise; },
            configurable: true,
        });
        Promise.resolve(7).then(v => { results.push("spec:" + v + ":" + speciesHits); });
        Object.defineProperty(Promise, Symbol.species, origSpecDesc);

        // Override Array.prototype[Symbol.iterator]
        const origIter = Array.prototype[Symbol.iterator];
        let iterHits = 0;
        Array.prototype[Symbol.iterator] = function() { iterHits++; return origIter.call(this); };
        Promise.all([3, 4]).then(v => { results.push("iter:" + v.join(",") + ":" + iterHits); });
        Array.prototype[Symbol.iterator] = origIter;

        // Native getter PIC hit + prototype override + own shadow invalidation
        const re1 = /abc/gi;
        const re2 = /xyz/m;
        let fSum = "";
        for (let i = 0; i < 16; i++) {
            const r = (i & 1) ? re1 : re2;
            if (i === 8) {
                const origFlags = Object.getOwnPropertyDescriptor(RegExp.prototype, "flags");
                Object.defineProperty(RegExp.prototype, "flags", { get() { return "CUSTOM"; }, configurable: true });
                fSum += r.flags + ",";
                Object.defineProperty(RegExp.prototype, "flags", origFlags);
            } else {
                fSum += r.flags + ",";
            }
        }
        if (fSum.indexOf("CUSTOM,") < 0 || fSum.indexOf("gi,") < 0) {
            throw new Error("native getter PIC override missed: " + fSum);
        }

        // JSON.parse nursery fast paths (0-byte, 1-byte, ASCII, Unicode, nested arrays/objects)
        const parsed = JSON.parse('{"e":"","o":"x","s":"hello-world","u":"caf\\u00e9","n":[1,2.5,3],"b":true,"z":null}');
        if (parsed.e !== "" || parsed.o !== "x" || parsed.s !== "hello-world" || parsed.u !== "caf\u00e9" || parsed.n[1] !== 2.5 || !parsed.b || parsed.z !== null) {
            throw new Error("JSON.parse fast path mismatch");
        }

        globalThis.__w8Check = () => {
            const joined = results.join("|");
            for (const want of [
                "empty:0",
                "mix:1,2,ok",
                "rej:boom",
                "thenable:1,99:1",
                "resOverride:101,102:2",
                "spec:7:1",
                "iter:3,4:1",
            ]) {
                if (joined.indexOf(want) < 0) {
                    throw new Error("missing " + want + " in: " + joined);
                }
            }
        };
        "#,
        &CompileOptions::default(),
    )
    .unwrap();
    vm1.run_module(ibc1).unwrap();
    vm1.drain_microtasks().unwrap();
    vm1.call_global("__w8Check", &[]).unwrap();

    // 2. Verify JSON.parse nursery paths under gc_stress + major GC
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.heap.gc_stress = true;
    let ibc = compile_source(
        r#"
        let out = [];
        for (let i = 0; i < 8; i++) {
            out.push(JSON.parse('{"a":"","b":"Z","c":"long_ascii_key_value_0123456789","d":[1,2,3],"e":{"k":true}}'));
        }
        globalThis.__parsedLen = out.length;
        globalThis.__parsedOk = out[7].c === "long_ascii_key_value_0123456789" && out[7].b === "Z" && out[7].e.k === true;
        "#,
        &CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(ibc).unwrap();
    vm.heap.collect_major(&mut vm.roots).unwrap();
    assert_eq!(vm.get_global("__parsedLen").as_f64(), Some(8.0));
    assert_eq!(vm.get_global("__parsedOk").as_bool(), Some(true));
}

#[test]
fn es2024_async_ticks_promise_all_and_global_decl() {
    // 1. Explicit vs implicit return in async generator + yield* .return() thenable ticks
    //    + for-await-of tick counts & Promise.prototype.constructor lookups (sync & async).
    let cfg = VmConfig {
        lockdown: false,
        ..Default::default()
    };
    let mut vm = Vm::new(cfg).unwrap();
    let ibc = compile_source(
        r#"
        const log1 = [];
        async function* g1() {}
        async function* g2() { return; }
        async function* g3() { return undefined; }
        async function* g4() { return void 0; }
        Promise.resolve(0).then(() => log1.push("t1")).then(() => log1.push("t2"));
        g1().next().then(() => log1.push("g1"));
        g2().next().then(() => log1.push("g2"));
        g3().next().then(() => log1.push("g3"));
        g4().next().then(() => log1.push("g4"));

        const log2 = [];
        const ai = {
            [Symbol.asyncIterator]() { return this; },
            next() { return { done: false }; },
            get return() { log2.push("get return"); }
        };
        async function* ys() { log2.push("start"); yield* ai; }
        Promise.resolve(0).then(() => log2.push("t1")).then(() => log2.push("t2")).then(() => log2.push("t3"));
        const it = ys();
        it.next();
        it.return({ get then() { log2.push("get then"); } });

        // Promise.all([]) must observe Array.prototype.then!
        // Run before redefining Promise.prototype.constructor so SpeciesConstructor in `.then`
        // does not log into `log3`.
        let allRes = null;
        let allErr = null;
        const sentinel = { ok: 42 };
        Array.prototype.then = function(resolve) { resolve(sentinel); };
        Promise.all([]).then(v => { allRes = v; });
        delete Array.prototype.then;
        Object.defineProperty(Array.prototype, "then", {
            get() { throw "poison"; },
            configurable: true,
        });
        Promise.all([]).then(() => {}, e => { allErr = e; });
        delete Array.prototype.then;

        const log3 = [];
        async function syncForAwait() {
            const p = Promise.resolve(0);
            log3.push("pre");
            for await (const x of [p]) { log3.push("loop:" + x); }
            log3.push("post");
        }
        Promise.resolve(0)
            .then(() => log3.push("t1"))
            .then(() => log3.push("t2"))
            .then(() => log3.push("t3"))
            .then(() => log3.push("t4"));
        Object.defineProperty(Promise.prototype, "constructor", {
            get() { log3.push("ctor"); return Promise; },
            configurable: true,
        });
        syncForAwait();

        globalThis.__check = () => {
            if (log1.join(",") !== "t1,g1,g2,t2,g3,g4") throw new Error("log1: " + log1.join(","));
            if (log2.join(",") !== "start,t1,get then,t2,get return,get then,t3") throw new Error("log2: " + log2.join(","));
            if (log3.join(",") !== "pre,ctor,ctor,t1,t2,loop:0,ctor,t3,t4,post") throw new Error("log3: " + log3.join(","));
            if (allRes !== sentinel) throw new Error("allRes mismatch");
            if (allErr !== "poison") throw new Error("allErr mismatch: " + allErr);
        };
        "#,
        &CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(ibc).unwrap();
    vm.drain_microtasks().unwrap();
    vm.call_global("__check", &[]).unwrap();

    // 2. Sloppy-mode top-level var & function declarations create non-configurable global props.
    let mut vm2 = Vm::new(VmConfig::default()).unwrap();
    let ibc2 = compile_source(
        r#"
        var brandNewVar;
        function brandNewFn() {}
        var d1 = Object.getOwnPropertyDescriptor(this, "brandNewVar");
        var d2 = Object.getOwnPropertyDescriptor(this, "brandNewFn");
        if (!d1 || d1.configurable !== false || d1.writable !== true || d1.enumerable !== true) {
            throw new Error("var descriptor: " + JSON.stringify(d1));
        }
        if (!d2 || d2.configurable !== false || d2.writable !== true || d2.enumerable !== true) {
            throw new Error("fn descriptor: " + JSON.stringify(d2));
        }
        "#,
        &CompileOptions::default(),
    )
    .unwrap();
    vm2.run_module(ibc2).unwrap();
}

#[test]
fn object_proto_method_spread_copy_data_props_and_tagged_templates() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let ibc = compile_source(
        r#"
        "use strict";
        // 1. Object literal __proto__ method vs colon/shorthand/computed/accessor + resumable paths.
        const protoObj = { inherited: 42 };
        const m1 = { __proto__() { return 12; } };
        if (!Object.hasOwn(m1, "__proto__") || Object.getPrototypeOf(m1) !== Object.prototype || m1.__proto__() !== 12 || m1.__proto__.name !== "__proto__") {
            throw new Error("m1 failed");
        }
        const __proto__ = protoObj;
        const sh1 = { __proto__ };
        if (!Object.hasOwn(sh1, "__proto__") || Object.getPrototypeOf(sh1) !== Object.prototype || sh1.__proto__ !== protoObj) {
            throw new Error("sh1 failed");
        }
        const comp1 = { ["__proto__"]: protoObj };
        if (!Object.hasOwn(comp1, "__proto__") || Object.getPrototypeOf(comp1) !== Object.prototype) {
            throw new Error("comp1 failed");
        }
        const acc1 = { get __proto__() { return 77; } };
        if (!Object.hasOwn(acc1, "__proto__") || Object.getPrototypeOf(acc1) !== Object.prototype || acc1.__proto__ !== 77) {
            throw new Error("acc1 failed");
        }
        const col1 = { __proto__: protoObj };
        const col2 = { "__proto__": protoObj };
        const colNull = { __proto__: null };
        const colPrim = { __proto__: 123 };
        if (Object.hasOwn(col1, "__proto__") || Object.getPrototypeOf(col1) !== protoObj) throw new Error("col1 failed");
        if (Object.hasOwn(col2, "__proto__") || Object.getPrototypeOf(col2) !== protoObj) throw new Error("col2 failed");
        if (Object.hasOwn(colNull, "__proto__") || Object.getPrototypeOf(colNull) !== null) throw new Error("colNull failed");
        if (Object.hasOwn(colPrim, "__proto__") || Object.getPrototypeOf(colPrim) !== Object.prototype) throw new Error("colPrim failed");
        const combo = { __proto__: protoObj, __proto__() { return 99; } };
        if (!Object.hasOwn(combo, "__proto__") || Object.getPrototypeOf(combo) !== protoObj || combo.__proto__() !== 99 || combo.inherited !== 42) {
            throw new Error("combo failed");
        }

        // 2. Object spread CopyDataProperties (own setter, getter-only, inherited setter/non-writable,
        // non-enumerables, symbols, primitives, string, array + extra props, Proxy, __proto__ key, shadowed Object).
        let setCalls = 0;
        const sp1 = { set total(v) { setCalls++; }, ...{ total: 12 } };
        const sp1d = Object.getOwnPropertyDescriptor(sp1, "total");
        if (setCalls !== 0 || sp1.total !== 12 || !sp1d.writable || !sp1d.enumerable || !sp1d.configurable || sp1d.set !== undefined) {
            throw new Error("sp1 failed: " + setCalls + "," + sp1.total);
        }
        const spGet = { get x() { return 1; }, ...{ x: 2 } };
        const spGetD = Object.getOwnPropertyDescriptor(spGet, "x");
        if (spGet.x !== 2 || !spGetD.writable) throw new Error("spGet failed");

        let protoSetCalls = 0;
        const pWithSetter = { set x(v) { protoSetCalls++; } };
        const spInh = { __proto__: pWithSetter, ...{ x: 9 } };
        if (protoSetCalls !== 0 || spInh.x !== 9 || !Object.hasOwn(spInh, "x")) throw new Error("spInh failed");

        const pFrozen = Object.freeze({ x: 1 });
        const spFrz = { __proto__: pFrozen, ...{ x: 5 } };
        if (spFrz.x !== 5 || !Object.hasOwn(spFrz, "x")) throw new Error("spFrz failed");

        const symEnum = Symbol("e");
        const symHidden = Symbol("h");
        const srcMixed = { a: 1, [symEnum]: 2 };
        Object.defineProperty(srcMixed, "hidden", { value: 3, enumerable: false });
        Object.defineProperty(srcMixed, symHidden, { value: 4, enumerable: false });
        const spMixed = { set a(v) { setCalls++; }, set [symEnum](v) { setCalls++; }, ...srcMixed };
        if (setCalls !== 0 || spMixed.a !== 1 || spMixed[symEnum] !== 2 || Object.hasOwn(spMixed, "hidden") || Object.hasOwn(spMixed, symHidden)) {
            throw new Error("spMixed failed");
        }

        const spPrim = { set 0(v) { setCalls++; }, ...null, ...undefined, ...42, ...true, ...Symbol("s"), ..."ab" };
        if (setCalls !== 0 || spPrim[0] !== "a" || spPrim[1] !== "b" || Object.keys(spPrim).join(",") !== "0,1") {
            throw new Error("spPrim failed");
        }

        const spProtoKey = { ...JSON.parse('{"__proto__":{"p":1}}') };
        if (!Object.hasOwn(spProtoKey, "__proto__") || Object.getPrototypeOf(spProtoKey) !== Object.prototype || spProtoKey.__proto__.p !== 1) {
            throw new Error("spProtoKey failed");
        }

        const arrSrc = [10, 20];
        arrSrc.extra = 30;
        arrSrc[symEnum] = 40;
        const spArr = { set 0(v) { setCalls++; }, set extra(v) { setCalls++; }, ...arrSrc };
        if (setCalls !== 0 || spArr[0] !== 10 || spArr[1] !== 20 || spArr.extra !== 30 || spArr[symEnum] !== 40) {
            throw new Error("spArr failed");
        }

        const proxyLog = [];
        const proxySrc = new Proxy({ k1: 1, k2: 2 }, {
            ownKeys() { proxyLog.push("ownKeys"); return ["k1", "skip", "k2"]; },
            getOwnPropertyDescriptor(t, k) {
                proxyLog.push("gopd:" + String(k));
                if (k === "skip") return { value: 0, enumerable: false, configurable: true };
                return { value: t[k], enumerable: true, configurable: true };
            },
            get(t, k) { proxyLog.push("get:" + String(k)); return t[k] * 10; },
        });
        const spProxy = { set k1(v) { setCalls++; }, ...proxySrc };
        if (setCalls !== 0 || spProxy.k1 !== 10 || spProxy.k2 !== 20 || Object.hasOwn(spProxy, "skip")) {
            throw new Error("spProxy failed");
        }
        if (proxyLog.join(",") !== "ownKeys,gopd:k1,get:k1,gopd:skip,gopd:k2,get:k2") {
            throw new Error("proxyLog: " + proxyLog.join(","));
        }

        // Source getter mutating later property before it is visited.
        const mutSrc = {
            get a() { delete this.b; Object.defineProperty(this, "c", { enumerable: false }); return 7; },
            b: 8,
            c: 9,
            d: 10,
        };
        const spMut = { ...mutSrc };
        if (spMut.a !== 7 || Object.hasOwn(spMut, "b") || Object.hasOwn(spMut, "c") || spMut.d !== 10) {
            throw new Error("spMut failed");
        }

        // Shadowing `Object` must not affect object spread.
        (() => {
            const Object = { assign() { throw new Error("Object.assign should not be called"); } };
            const r = { set k(v) { setCalls++; }, ...{ k: 55 } };
            if (setCalls !== 0 || r.k !== 55) throw new Error("shadow Object failed");
        })();

        // 3 & 4. Tagged template receiver preservation + suspending substitutions (async, generator, async generator).
        const o = {
            base: 10,
            tag(s, ...vals) {
                const b = this ? this.base : 0;
                return [this === o, s.join("|"), vals.reduce((a, x) => a + x, b)];
            },
        };
        if (!o.tag`x`[0] || !(o.tag)`x`[0] || !((o.tag))`x`[0] || !(o["tag"])`x`[0] || !(o?.tag)`x`[0] || (0, o.tag)`x`[0]) {
            throw new Error("sync tagged template receiver failed");
        }
        class BaseTag {
            tag(s, v) { return [this instanceof DerivedTag, s[0], v]; }
        }
        class DerivedTag extends BaseTag {
            #priv(s, v) { return [this === this, s[0], v * 2]; }
            run() {
                const a = (super.tag)`a${3}`;
                const b = (super["tag"])`b${4}`;
                const c = (this.#priv)`c${5}`;
                return a[0] && a[1] === "a" && a[2] === 3 && b[0] && b[2] === 4 && c[0] && c[2] === 10;
            }
        }
        if (!new DerivedTag().run()) throw new Error("super/private parenthesized tag failed");

        const add1 = (s, v) => v + 1;
        let asyncResult = null;
        let asyncErr = null;
        (async () => {
            const a1 = add1`${await 4}`;
            const a2 = o.tag`a${await 4}b${await 5}c`;
            const a3 = (o.tag)`a${await 1}b${await 2}c`;
            const a4 = (o[await Promise.resolve("tag")])`k${await 6}`;
            const a5 = ((await Promise.resolve(o))?.tag)`q${await 7}`;
            const outer = (s, x, y) => `${x}:${y}`;
            const a6 = outer`${add1`${await 4}`}-${await 9}`;
            const rObj1 = { a: await 1, __proto__() { return 12; } };
            const rObj2 = { set total(v) { setCalls++; }, ...(await Promise.resolve({ total: 88 })) };
            const rObj3 = { __proto__: protoObj, a: await 1, __proto__() { return super.inherited + this.a; } };
            asyncResult = { a1, a2, a3, a4, a5, a6, rObj1, rObj2, rObj3 };
        })().catch((e) => { asyncErr = e; });

        // Generator & async generator tests
        function* genAll() {
            const g1 = add1`${yield "s1"}`;
            const g2 = (o.tag)`p${yield "s2"}q${yield "s3"}r`;
            const g3 = { a: yield "s4", __proto__() { return 21; } };
            const g4 = { set total(v) { setCalls++; }, ...(yield "s5") };
            return { g1, g2, g3, g4 };
        }
        const git = genAll();
        if (git.next().value !== "s1") throw new Error("g s1");
        if (git.next(4).value !== "s2") throw new Error("g s2");
        if (git.next(3).value !== "s3") throw new Error("g s3");
        if (git.next(5).value !== "s4") throw new Error("g s4");
        if (git.next(99).value !== "s5") throw new Error("g s5");
        const gDone = git.next({ total: 77 }).value;
        if (gDone.g1 !== 5) throw new Error("g1");
        if (!gDone.g2[0] || gDone.g2[1] !== "p|q|r" || gDone.g2[2] !== 18) throw new Error("g2");
        if (!Object.hasOwn(gDone.g3, "__proto__") || Object.getPrototypeOf(gDone.g3) !== Object.prototype || gDone.g3.__proto__() !== 21) throw new Error("g3");
        if (setCalls !== 0 || gDone.g4.total !== 77 || !Object.getOwnPropertyDescriptor(gDone.g4, "total").writable) throw new Error("g4");

        let agRes = null;
        async function* agen() {
            const v = (o.tag)`x${await 2}y${yield 10}z`;
            yield v;
        }
        (async () => {
            const it = agen();
            const first = await it.next();
            const second = await it.next(3);
            agRes = [first.value, second.value];
        })().catch((e) => { asyncErr = e; });

        globalThis.__verifyAll = () => {
            if (asyncErr) throw asyncErr;
            if (!asyncResult) throw new Error("async did not settle");
            if (asyncResult.a1 !== 5) throw new Error("a1: " + asyncResult.a1);
            if (!asyncResult.a2[0] || asyncResult.a2[1] !== "a|b|c" || asyncResult.a2[2] !== 19) throw new Error("a2");
            if (!asyncResult.a3[0] || asyncResult.a3[2] !== 13) throw new Error("a3");
            if (!asyncResult.a4[0] || asyncResult.a4[2] !== 16) throw new Error("a4");
            if (!asyncResult.a5[0] || asyncResult.a5[2] !== 17) throw new Error("a5");
            if (asyncResult.a6 !== "5:9") throw new Error("a6");
            if (!Object.hasOwn(asyncResult.rObj1, "__proto__") || Object.getPrototypeOf(asyncResult.rObj1) !== Object.prototype || asyncResult.rObj1.__proto__() !== 12) {
                throw new Error("rObj1");
            }
            if (setCalls !== 0 || asyncResult.rObj2.total !== 88 || !Object.getOwnPropertyDescriptor(asyncResult.rObj2, "total").writable) {
                throw new Error("rObj2");
            }
            if (!Object.hasOwn(asyncResult.rObj3, "__proto__") || Object.getPrototypeOf(asyncResult.rObj3) !== protoObj || asyncResult.rObj3.__proto__() !== 43) {
                throw new Error("rObj3");
            }
            if (!agRes || agRes[0] !== 10 || !agRes[1][0] || agRes[1][1] !== "x|y|z" || agRes[1][2] !== 15) {
                throw new Error("agRes");
            }
        };
        "#,
        &CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(ibc).unwrap();
    vm.drain_microtasks().unwrap();
    vm.call_global("__verifyAll", &[]).unwrap();
}
