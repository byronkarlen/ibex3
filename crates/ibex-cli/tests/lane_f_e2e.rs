//! End-to-end JS + CLI regression tests for Lane F VM & runtime hardening (all 10 issues).

use ibex_compile::{CompileOptions, compile_source};
use ibex_heap::DEFAULT_MAX_HEAP_BYTES;
use ibex_vm::{Vm, VmConfig, save_snapshot};
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::{Arc, Mutex};
use std::time::{SystemTime, UNIX_EPOCH};

fn run_js_with_cfg(src: &str, cfg: VmConfig, gc_stress: bool) -> Result<String, String> {
    let ibc = compile_source(src, &CompileOptions::default())
        .map_err(|e| format!("compile error: {e:?}"))?;
    let mut vm = Vm::new(cfg).map_err(|e| format!("vm init error: {e:?}"))?;
    if gc_stress {
        vm.heap.gc_stress = true;
        vm.state.gc_stress = 1;
    }
    let out = Arc::new(Mutex::new(Vec::<String>::new()));
    let out_clone = out.clone();
    vm.print_sink = Some(Box::new(move |line| {
        out_clone.lock().unwrap().push(line.to_owned());
    }));
    vm.run_module(ibc).map_err(|e| format!("{e:?}"))?;
    vm.drain_microtasks().map_err(|e| format!("{e:?}"))?;
    Ok(out.lock().unwrap().join("\n"))
}

fn run_js(src: &str) -> Result<String, String> {
    run_js_with_cfg(src, VmConfig::default(), false)
}

fn run_js_gc_stress(src: &str) -> Result<String, String> {
    run_js_with_cfg(src, VmConfig::default(), true)
}

fn unique_temp_dir(prefix: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("{prefix}-{}-{nanos}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// Issue 1: Native builtin arguments & `this` survive moving GC under `gc_stress = true`.
#[test]
fn issue_1_native_arguments_moving_gc() {
    let src = r#"
        const out = [];
        // Collection constructors with allocating iterable
        const s = new Set([1, 2, 3, 2, 1]);
        out.push(s.size);
        const m = new Map([["a", 1], ["b", 2], ["c", 3]]);
        out.push(m.get("b"));
        const k1 = { id: 1 }, k2 = { id: 2 };
        const wm = new WeakMap([[k1, "v1"], [k2, "v2"]]);
        out.push(wm.get(k2));
        const ws = new WeakSet([k1, k2]);
        out.push(ws.has(k1));

        // Object.assign / keys / values / entries
        const target = { x: 1 };
        Object.assign(target, { y: 2 }, { z: 3 });
        out.push(Object.keys(target).join(","));
        out.push(Object.values(target).join(","));

        // Array push / concat / toSorted / sort / from with allocating callbacks
        const arr = [3, 1, 2];
        arr.push(4, 0);
        const cat = arr.concat([9, 8], 7);
        const sorted = cat.toSorted((a, b) => {
            const tmp = { a, b, s: String(a) + String(b) };
            return tmp.a - tmp.b;
        });
        out.push(sorted.join(","));
        const mapped = Array.from([1, 2, 3], function(v, i) {
            const box = { v: v * this.mul + i };
            return box.v;
        }, { mul: 10 });
        out.push(mapped.join(","));

        // Function.bind / Function.apply
        function sum3(a, b, c) { return this.base + a + b + c; }
        const bound = sum3.bind({ base: 100 }, 10);
        out.push(bound(20, 30));
        out.push(sum3.apply({ base: 5 }, [1, 2, 3]));

        // Math.min / Math.max with allocating valueOf
        const mk = (n) => ({ valueOf() { const tmp = { n, arr: [1, 2, 3] }; return tmp.n; } });
        out.push(Math.min(mk(5), mk(2), mk(9)));
        out.push(Math.max(mk(5), mk(2), mk(9)));

        print(out.join("|"));
    "#;
    assert_eq!(
        run_js_gc_stress(src).unwrap(),
        "3|2|v2|true|x,y,z|1,2,3|0,1,2,3,4,7,8,9|10,21,32|160|11|2|9"
    );
}

/// Issue 2: Unreachable native callbacks/iterators/promises are reclaimed on major GC.
#[test]
fn issue_2_native_callback_reclamation_in_js() {
    let src = r#"
        for (let i = 0; i < 40; i++) {
            const it = [i, i + 1].values();
            it.next();
            const f = ((x, y) => x + y).bind(null, i);
            f(1);
            const r = Proxy.revocable({ i }, {});
            r.revoke();
        }
        globalThis.liveIter = [100, 200].values();
        globalThis.liveIter.next();
        globalThis.liveBound = ((a, b) => a + b).bind(null, 40);
        "ok";
    "#;
    let ibc = compile_source(src, &CompileOptions::default()).unwrap();
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.run_module(ibc).unwrap();
    vm.drain_microtasks().unwrap();

    // Built-in iterators are heap-resident (zero BoundCallback entries); snapshot triggers
    // major GC and reclaims all discarded bound functions and revocable proxies down to `liveBound`.
    let snap = save_snapshot(&mut vm).unwrap();
    assert_eq!(
        vm.roots.bound_callbacks.len(),
        1,
        "only liveBound should survive in bound_callbacks after major GC"
    );

    let mut vm2 = Vm::from_snapshot(&snap, DEFAULT_MAX_HEAP_BYTES).unwrap();
    let check = compile_source(
        "globalThis.out = liveIter.next().value + ':' + liveBound(2);",
        &CompileOptions::default(),
    )
    .unwrap();
    vm2.run_module(check).unwrap();
    let res = vm2.get_global("out");
    assert_eq!(vm2.format_value(res), "200:42");
}

/// Issue 4: Snapshot-restore + load 2nd module preserves module A closure identity in CLI.
#[test]
fn issue_4_cli_snapshot_plus_second_module() {
    let dir = unique_temp_dir("ibex3-multi-mod");
    let a_ibc = dir.join("a.ibc");
    let b_ibc = dir.join("b.ibc");
    let a_ibs = dir.join("a.ibs");

    let mod_a = compile_source(
        "function helperA() { return 10; } function a() { return helperA() + 1; }",
        &CompileOptions::default(),
    )
    .unwrap();
    let mod_b = compile_source(
        "function helperB() { return 20; } function b() { return helperB() + 2; } function both() { return a() * 100 + b(); }",
        &CompileOptions::default(),
    )
    .unwrap();
    fs::write(&a_ibc, &mod_a).unwrap();
    fs::write(&b_ibc, &mod_b).unwrap();

    let bin = env!("CARGO_BIN_EXE_ibex3");

    // Step 1: Run a.ibc and save snapshot a.ibs
    let out1 = Command::new(bin)
        .args([
            a_ibc.to_str().unwrap(),
            "--save-snapshot",
            a_ibs.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        out1.status.success(),
        "save snapshot failed: {}",
        String::from_utf8_lossy(&out1.stderr)
    );

    // Step 2: Load snapshot a.ibs + load b.ibc + call a() -> MUST return 11 (not 22!)
    let out_a = Command::new(bin)
        .args([
            "--load-snapshot",
            a_ibs.to_str().unwrap(),
            b_ibc.to_str().unwrap(),
            "--call",
            "a",
            "--print-result",
        ])
        .output()
        .unwrap();
    assert!(
        out_a.status.success(),
        "call a failed: {}",
        String::from_utf8_lossy(&out_a.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out_a.stdout).trim(), "11");

    // Step 3: Load snapshot a.ibs + load b.ibc + call b() -> 22
    let out_b = Command::new(bin)
        .args([
            "--load-snapshot",
            a_ibs.to_str().unwrap(),
            b_ibc.to_str().unwrap(),
            "--call",
            "b",
            "--print-result",
        ])
        .output()
        .unwrap();
    assert!(out_b.status.success());
    assert_eq!(String::from_utf8_lossy(&out_b.stdout).trim(), "22");

    // Step 4: Cross-module call both() -> 1122
    let out_both = Command::new(bin)
        .args([
            "--load-snapshot",
            a_ibs.to_str().unwrap(),
            b_ibc.to_str().unwrap(),
            "--call",
            "both",
            "--print-result",
        ])
        .output()
        .unwrap();
    assert!(
        out_both.status.success(),
        "call both failed: {}",
        String::from_utf8_lossy(&out_both.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out_both.stdout).trim(), "1122");

    let _ = fs::remove_dir_all(&dir);
}

/// Issue 5: Full BigInt arithmetic, bitwise, error cases, and exact mixed Number/BigInt comparisons.
#[test]
fn issue_5_bigint_numeric_operators() {
    let src = r#"
        function expectErr(fn, name) {
            try { fn(); return "NO_ERR"; }
            catch (e) { return e.name === name ? "OK" : ("WRONG:" + e.name); }
        }
        const checks = [
            // Arithmetic & unary
            (10n + 20n) === 30n,
            (10n - 25n) === -15n,
            (6n * -7n) === -42n,
            (43n / 5n) === 8n,
            (-43n / 5n) === -8n,
            (43n % 5n) === 3n,
            (-43n % 5n) === -3n,
            (2n ** 10n) === 1024n,
            (0n ** 0n) === 1n,
            (-(-9n)) === 9n,

            // Bitwise
            (0b1100n & 0b1010n) === 0b1000n,
            (0b1100n | 0b1010n) === 0b1110n,
            (0b1100n ^ 0b1010n) === 0b0110n,
            (~0n) === -1n,
            (~5n) === -6n,
            (~(-1n)) === 0n,
            (1n << 70n) === 1180591620717411303424n,
            ((-16n) >> 2n) === -4n,
            ((-1n) >> 10n) === -1n,
            (16n << (-2n)) === 4n,
            (4n >> (-2n)) === 16n,

            // Exact mixed BigInt/Number comparisons around 2^53 (both operand orders)
            9007199254740993n > 9007199254740992,
            9007199254740992 < 9007199254740993n,
            !(9007199254740993n <= 9007199254740992),
            !(9007199254740992 >= 9007199254740993n),
            !(9007199254740993n == 9007199254740992),
            9007199254740993n != 9007199254740992,
            9007199254740992n == 9007199254740992,
            -9007199254740993n < -9007199254740992,
            -9007199254740992 > -9007199254740993n,
            1n < 1.5,
            1.5 > 1n,
            -1n > -1.5,
            -1.5 < -1n,
            !(1n == 1.5),
            1n == 1,
            1n !== 1,
            !(1n < NaN),
            !(1n > NaN),
            !(1n <= NaN),
            !(1n >= NaN),
            !(NaN < 1n),
            1n < Infinity,
            1n > -Infinity,
            Infinity > 1n,
            -Infinity < 1n,

            // Error cases
            expectErr(() => 1n + 1, "TypeError") === "OK",
            expectErr(() => 1 + 1n, "TypeError") === "OK",
            expectErr(() => 1n - 1, "TypeError") === "OK",
            expectErr(() => 1n * 2, "TypeError") === "OK",
            expectErr(() => 1n / 2, "TypeError") === "OK",
            expectErr(() => 1n % 2, "TypeError") === "OK",
            expectErr(() => 2n ** 3, "TypeError") === "OK",
            expectErr(() => 2 ** 3n, "TypeError") === "OK",
            expectErr(() => 1n & 1, "TypeError") === "OK",
            expectErr(() => 1n | 1, "TypeError") === "OK",
            expectErr(() => 1n ^ 1, "TypeError") === "OK",
            expectErr(() => 1n << 1, "TypeError") === "OK",
            expectErr(() => 1n >> 1, "TypeError") === "OK",
            expectErr(() => 1n >>> 1n, "TypeError") === "OK",
            expectErr(() => +1n, "TypeError") === "OK",
            expectErr(() => 1n / 0n, "RangeError") === "OK",
            expectErr(() => 1n % 0n, "RangeError") === "OK",
            expectErr(() => 2n ** -1n, "RangeError") === "OK",
        ];
        const failed = checks.map((ok, i) => ok ? -1 : i).filter(i => i >= 0);
        print(failed.length === 0 ? "ALL_PASS" : ("FAIL:" + failed.join(",")));
    "#;
    assert_eq!(run_js(src).unwrap(), "ALL_PASS");
}

/// Issue 6: ECMAScript ToPrimitive (`[Symbol.toPrimitive]`, `valueOf`, `toString`) hooks.
#[test]
fn issue_6_primitive_coercion_hooks() {
    let src = r#"
        const hints = [];
        const custom = {
            [Symbol.toPrimitive](hint) {
                hints.push(hint);
                return hint === "string" ? "S" : 7;
            }
        };
        const r_plus = +custom;          // number -> 7
        const r_neg = -custom;           // number -> -7
        const r_add_n = custom + 3;      // default -> 10
        const r_add_s = custom + "!";    // default -> "7!"
        const r_lt = custom < 10;        // number -> true
        const r_eq = custom == 7;        // default -> true
        const r_num = Number(custom);    // number -> 7

        // OrdinaryToPrimitive: valueOf before toString for number/default; fallback when valueOf returns object
        const vo = { valueOf() { return 5; }, toString() { return "99"; } };
        const fallback = { valueOf() { return {}; }, toString() { return "12"; } };
        const bad = { valueOf() { return {}; }, toString() { return {}; } };
        const boom = { valueOf() { throw new RangeError("boom"); } };

        let badErr = "";
        try { +bad; } catch (e) { badErr = e.name; }
        let boomErr = "";
        try { boom + 1; } catch (e) { boomErr = e.message; }

        // Left-to-right operand evaluation order for relational operators (> and >= too!)
        const order = [];
        const a = { valueOf() { order.push("L"); return 10; } };
        const b = { valueOf() { order.push("R"); return 5; } };
        const gt_res = a > b;

        print([
            hints.join(","),
            r_plus, r_neg, r_add_n, r_add_s, r_lt, r_eq, r_num,
            +vo, vo + 1, vo == 5, vo < 6,
            +fallback, fallback + 1,
            badErr, boomErr,
            gt_res, order.join("")
        ].join("|"));
    "#;
    assert_eq!(
        run_js(src).unwrap(),
        "number,number,default,default,number,default,number|7|-7|10|7!|true|true|7|5|6|true|true|12|121|TypeError|boom|true|LR"
    );
}

/// Issue 7: Callable Proxy classification (`typeof`, Promise, RegExp replace, Array HOFs, bind, revoked).
#[test]
fn issue_7_callable_proxy_classification() {
    let src = r#"
        const p = new Proxy((v) => v * 2, {});
        const nested = new Proxy(p, {});
        const nonCall = new Proxy({}, {});
        const rev = Proxy.revocable((v) => v + 1, {});
        const beforeRevType = typeof rev.proxy;
        rev.revoke();
        const afterRevType = typeof rev.proxy;

        let nonCallErr = "";
        try { nonCall(); } catch (e) { nonCallErr = e.name; }
        let revokedErr = "";
        try { rev.proxy(1); } catch (e) { revokedErr = e.name; }

        const mapped = [1, 2, 3].map(p).join(",");
        const rep = "ab".replace(/a/, new Proxy(() => "Z", {}));
        const bound = p.bind(null, 21)();

        const holder = {};
        Object.defineProperty(holder, "val", { get: new Proxy(() => 88, {}) });

        globalThis.promiseOut = -1;
        Promise.resolve(5).then(nested).then(p).then((v) => { globalThis.promiseOut = v; });

        globalThis.res = [
            typeof p,
            typeof nested,
            typeof nonCall,
            beforeRevType,
            afterRevType,
            nonCallErr,
            revokedErr,
            mapped,
            rep,
            bound,
            holder.val,
        ].join("|");
    "#;
    let ibc = compile_source(src, &CompileOptions::default()).unwrap();
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.run_module(ibc).unwrap();
    vm.drain_microtasks().unwrap();
    let val = vm.get_global("res");
    assert_eq!(
        vm.format_value(val),
        "function|function|object|function|function|TypeError|TypeError|2,4,6|Zb|42|88"
    );
    let pout = vm.get_global("promiseOut");
    assert_eq!(pout.as_f64(), Some(20.0));
}

/// Issue 8: `Array.from`, `Map`, `Set`, `WeakMap`, `WeakSet` honor `[Symbol.iterator]` (own & inherited).
#[test]
fn issue_8_builtin_iterator_fast_paths() {
    // 1. Standard lockdown: own [Symbol.iterator] overrides, Set/TypedArray/array-like Array.from
    let src = r#"
        const a = [1, 2];
        a[Symbol.iterator] = function() {
            let i = 0;
            const vals = [10, 20, 30];
            return { next() { return i < vals.length ? { value: vals[i++], done: false } : { value: undefined, done: true }; } };
        };
        const fromArr = Array.from(a).join(",");
        const setVals = Array.from(new Set(a)).join(",");

        const pairs = [["orig", 1]];
        pairs[Symbol.iterator] = function() {
            let done = false;
            return { next() { if (!done) { done = true; return { value: ["custom", 99], done: false }; } return { value: undefined, done: true }; } };
        };
        const mapVal = new Map(pairs).get("custom");
        const mapOrig = new Map(pairs).has("orig");

        const kOrig = {}, kCustom = {};
        const wmPairs = [[kOrig, 1]];
        wmPairs[Symbol.iterator] = function() {
            let done = false;
            return { next() { if (!done) { done = true; return { value: [kCustom, 77], done: false }; } return { value: undefined, done: true }; } };
        };
        const wm = new WeakMap(wmPairs);

        const wsArr = [kOrig];
        wsArr[Symbol.iterator] = function() {
            let done = false;
            return { next() { if (!done) { done = true; return { value: kCustom, done: false }; } return { value: undefined, done: true }; } };
        };
        const ws = new WeakSet(wsArr);

        // Array.from with Set, TypedArray, array-like, null Symbol.iterator fallback, mapFn + thisArg
        const fromSet = Array.from(new Set([4, 5])).join(",");
        const fromTa = Array.from(new Uint8Array([7, 8, 9])).join(",");
        const fromLike = Array.from({ length: 3, 0: "a", 1: "b", 2: "c" }).join("");
        const nullIter = { length: 2, 0: "x", 1: "y", [Symbol.iterator]: null };
        const fromNullIter = Array.from(nullIter).join("");
        const mapped = Array.from(new Set([2, 3]), function(v, i) { return v * this.k + i; }, { k: 10 }).join(",");

        print([
            fromArr, setVals, mapVal, mapOrig,
            wm.get(kCustom), wm.has(kOrig),
            ws.has(kCustom), ws.has(kOrig),
            fromSet, fromTa, fromLike, fromNullIter, mapped
        ].join("|"));
    "#;
    assert_eq!(
        run_js(src).unwrap(),
        "10,20,30|10,20,30|99|false|77|false|true|false|4,5|7,8,9|abc|xy|20,31"
    );

    // 2. Inherited Array.prototype[Symbol.iterator] override under no_lockdown = true
    let inherited_src = r#"
        Array.prototype[Symbol.iterator] = function() {
            let done = false;
            return { next() { if (!done) { done = true; return { value: 42, done: false }; } return { value: undefined, done: true }; } };
        };
        const r1 = Array.from([1, 2, 3]).join(",");
        const r2 = Array.from(new Set([1, 2, 3])).join(",");
        print(r1 + "|" + r2);
    "#;
    assert_eq!(
        run_js_with_cfg(
            inherited_src,
            VmConfig {
                lockdown: false,
                ..VmConfig::default()
            },
            false,
        )
        .unwrap(),
        "42|42"
    );
}

/// Issue 9: Exhausted iterators stay exhausted; live Map/Set iterators observe post-clear insertions.
#[test]
fn issue_9_collection_iterator_lifecycle() {
    let src = r#"
        // 1. Exhausted Array iterator stays exhausted after push
        const arr = [1];
        const ai = arr.values();
        const a1 = ai.next();
        const a2 = ai.next();
        arr.push(2, 3);
        const a3 = ai.next();

        // 2. Exhausted Set iterator stays exhausted after add
        const s = new Set([10]);
        const si = s.values();
        const s1 = si.next();
        const s2 = si.next();
        s.add(20);
        const s3 = si.next();

        // 3. Exhausted Map iterator stays exhausted after set
        const m = new Map([["a", 1]]);
        const mi = m.entries();
        const m1 = mi.next();
        const m2 = mi.next();
        m.set("b", 2);
        const m3 = mi.next();

        // 4. Live Set iterator observes entries added after clear()
        const sLive = new Set(["x", "y"]);
        const sli = sLive.values();
        const sl1 = sli.next().value; // "x"
        sLive.clear();
        sLive.add("p");
        sLive.add("q");
        const sl2 = sli.next().value; // "p"
        const sl3 = sli.next().value; // "q"
        const sl4 = sli.next().done;  // true

        // 5. Live Map iterator observes entries added after clear()
        const mLive = new Map([["k1", 1], ["k2", 2]]);
        const mli = mLive.keys();
        const ml1 = mli.next().value; // "k1"
        mLive.clear();
        mLive.set("k3", 3);
        const ml2 = mli.next().value; // "k3"
        const ml3 = mli.next().done;  // true

        // 6. Map.forEach observes entries inserted after clear() during iteration
        const seen = [];
        const mf = new Map([["a", 1], ["b", 2]]);
        let cleared = false;
        mf.forEach((v, k) => {
            seen.push(k + ":" + v);
            if (!cleared) {
                cleared = true;
                mf.clear();
                mf.set("c", 3);
            }
        });

        print([
            a1.value, a2.done, a3.done,
            s1.value, s2.done, s3.done,
            m1.value[0], m2.done, m3.done,
            sl1, sl2, sl3, sl4,
            ml1, ml2, ml3,
            seen.join(",")
        ].join("|"));
    "#;
    assert_eq!(
        run_js(src).unwrap(),
        "1|true|true|10|true|true|a|true|true|x|p|q|true|k1|k3|true|a:1,c:3"
    );
}

/// Issue 10: `Function(...)` / `new Function(...)` capability-safe default denial + opt-in `--features eval --allow-eval`.
#[test]
fn issue_10_function_constructor_denied_by_default() {
    // Without eval hook / allow_eval, Function(...) and new Function(...) must throw TypeError.
    let src = r#"
        let e1 = "", e2 = "";
        try { Function("return 7")(); } catch (e) { e1 = e.name; }
        try { new Function("a", "b", "return a + b")(3, 4); } catch (e) { e2 = e.name; }
        print(e1 + "|" + e2);
    "#;
    assert_eq!(run_js(src).unwrap(), "TypeError|TypeError");

    // CLI without --allow-eval must also deny Function(...)
    let dir = unique_temp_dir("ibex3-fn-deny");
    let ibc_path = dir.join("fn_deny.ibc");
    let ibc = compile_source(src, &CompileOptions::default()).unwrap();
    fs::write(&ibc_path, &ibc).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ibex3"))
        .args([ibc_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(out.status.success());
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "TypeError|TypeError");
    let _ = fs::remove_dir_all(&dir);
}

#[cfg(feature = "eval")]
#[test]
fn issue_10_function_constructor_opt_in_eval() {
    let dir = unique_temp_dir("ibex3-fn-allow");
    let ibc_path = dir.join("fn_allow.ibc");
    let src = r#"
        const f0 = Function("return 7");
        const f1 = new Function("a", "b", "return a + b");
        const f2 = new Function("x, y", "return x * y");
        print([f0(), f1(3, 4), f2(6, 7), typeof f1].join("|"));
    "#;
    let ibc = compile_source(src, &CompileOptions::default()).unwrap();
    fs::write(&ibc_path, &ibc).unwrap();

    let out = Command::new(env!("CARGO_BIN_EXE_ibex3"))
        .args([ibc_path.to_str().unwrap(), "--allow-eval"])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "Function() with --allow-eval failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "7|7|42|function");

    let _ = fs::remove_dir_all(&dir);
}
