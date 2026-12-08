//! Regression tests for GC-rooting bugs uncovered by running the full 33,801-test
//! upstream `tc39/test262` suite under `IBEX_GC_STRESS=1`.
//!
//! Every test forces `vm.heap.gc_stress = true` + `vm.state.gc_stress = 1` so every
//! allocation triggers a minor/major GC cycle and immediately catches unrooted handles.

use ibex_compile::{CompileOptions, compile_source};
use ibex_vm::{Vm, VmConfig};

fn eval_gc_stress(src: &str) -> String {
    let ibc = compile_source(src, &CompileOptions::default()).expect("compile");
    let mut vm = Vm::new(VmConfig {
        fuel_budget: 5_000_000,
        ..VmConfig::default()
    })
    .expect("vm");
    vm.heap.gc_stress = true;
    vm.state.gc_stress = 1;
    let _ = vm.run_module(ibc).expect("run");
    let v = vm.get_global("__out");
    vm.format_value(v)
}

#[test]
fn gc_stress_generator_and_async_generator_prototypes() {
    let out = eval_gc_stress(
        r#"
        function* g1() { yield 1; }
        async function* ag1() { yield 2; }
        const it1 = g1();
        const ait1 = ag1();
        const ok1 = Object.getPrototypeOf(it1) === g1.prototype;
        const ok2 = Object.getPrototypeOf(ait1) === ag1.prototype;

        function* g2() { yield 3; }
        const genProto = Object.getPrototypeOf(g1.prototype);
        g2.prototype = 42;
        const ok3 = Object.getPrototypeOf(g2()) === genProto;

        async function* ag2() { yield 4; }
        const agenProto = Object.getPrototypeOf(ag1.prototype);
        ag2.prototype = null;
        const ok4 = Object.getPrototypeOf(ag2()) === agenProto;

        class C {
          *m() { yield 10; }
          async *am() { yield 20; }
        }
        const c = new C();
        const ok5 = Object.getPrototypeOf(c.m()) === C.prototype.m.prototype;
        const ok6 = Object.getPrototypeOf(c.am()) === C.prototype.am.prototype;

        globalThis.__out = JSON.stringify([ok1, ok2, ok3, ok4, ok5, ok6]);
        "#,
    );
    assert_eq!(out, "[true,true,true,true,true,true]");
}

#[test]
fn gc_stress_array_from_and_generic_coercion_rooting() {
    let out = eval_gc_stress(
        r#"
        const iterable = {
          [Symbol.iterator]() {
            let i = 0;
            const vals = ["x", "y", "z"];
            return {
              next() {
                if (i < vals.length) return { value: vals[i++], done: false };
                return { value: undefined, done: true };
              }
            };
          }
        };
        const fromIter = Array.from(iterable, function(v, i) { return this.p + v + i; }, { p: "@" });
        function CustomCtor() { this.tag = "custom"; }
        const fromCustom = Array.from.call(CustomCtor, iterable, v => v.toUpperCase());

        const c1 = Array.prototype.concat.call("ab", ["c"]);
        const f1 = Array.prototype.flat.call("ab", { valueOf() { return 1; } });
        const fm1 = Array.prototype.flatMap.call("ab", x => [x, x]);
        const idx1 = Array.prototype.indexOf.call("abca", "c", { valueOf() { return 1; } });
        const lidx1 = Array.prototype.lastIndexOf.call("abca", "a", { valueOf() { return 2; } });
        const inc1 = Array.prototype.includes.call("abc", "b", { valueOf() { return 1; } });
        const sl1 = Array.prototype.slice.call("abcd", { valueOf() { return 1; } }, { valueOf() { return 3; } });
        const at1 = Array.prototype.at.call("abcd", { valueOf() { return -1; } });
        const ts1 = Array.prototype.toSorted.call("cba", (a, b) => (a < b ? -1 : a > b ? 1 : 0));

        const cwObj = { length: 3, 0: "a", 1: "b", 2: "c" };
        Array.prototype.copyWithin.call(cwObj, { valueOf() { return 0; } }, { valueOf() { return 2; } });
        const fillObj = { length: 2 };
        Array.prototype.fill.call(fillObj, "z", { valueOf() { return 0; } }, { valueOf() { return 2; } });

        globalThis.__out = JSON.stringify({
          fromIter,
          customTag: fromCustom.tag,
          customLen: fromCustom.length,
          custom0: fromCustom[0],
          c1Len: c1.length,
          f1,
          fm1,
          idx1,
          lidx1,
          inc1,
          sl1,
          at1,
          ts1,
          cw0: cwObj[0],
          fill1: fillObj[1],
        });
        "#,
    );
    assert_eq!(
        out,
        r#"{"fromIter":["@x0","@y1","@z2"],"customTag":"custom","customLen":3,"custom0":"X","c1Len":2,"f1":["a","b"],"fm1":["a","a","b","b"],"idx1":2,"lidx1":0,"inc1":true,"sl1":["b","c"],"at1":"d","ts1":["a","b","c"],"cw0":"c","fill1":"z"}"#
    );
}

#[test]
fn gc_stress_bigint_typed_array_join_and_map_group_by() {
    let out = eval_gc_stress(
        r#"
        const bi = new BigInt64Array([1n, -2n, 3n, 4n, 5n]).join(":");
        const bu = new BigUint64Array([0n, 10n, 20n]).join();
        const m = Map.groupBy("abcde", (c, i) => (i % 2 === 0 ? "even" : "odd"));
        globalThis.__out = JSON.stringify({
          bi,
          bu,
          even: m.get("even"),
          odd: m.get("odd"),
        });
        "#,
    );
    assert_eq!(
        out,
        r#"{"bi":"1:-2:3:4:5","bu":"0,10,20","even":["a","c","e"],"odd":["b","d"]}"#
    );
}

#[test]
fn gc_stress_descriptor_slow_by_val_and_exception_rooting() {
    let out = eval_gc_stress(
        r#"
        "use strict";
        const dObj = Object.getOwnPropertyDescriptor({ a: 42 }, { toString() { return "a"; } });
        const dArr = Object.getOwnPropertyDescriptor([10, 20], { toString() { return "1"; } });
        const dRe = Object.getOwnPropertyDescriptor(/abc/, { toString() { return "lastIndex"; } });

        let reErr = "";
        try {
          /[a-z]/.test({ toString() { throw new Error("re-boom"); } });
        } catch (e) {
          reErr = (e instanceof Error) + ":" + e.message;
        }

        let getKeyErr = "";
        try {
          const o = {};
          const _ = o[{ toString() { throw new Error("get-boom"); } }];
        } catch (e) {
          getKeyErr = (e instanceof Error) + ":" + e.message;
        }

        let putKeyErr = "";
        try {
          const o = {};
          o[{ toString() { throw new Error("put-boom"); } }] = 1;
        } catch (e) {
          putKeyErr = (e instanceof Error) + ":" + e.message;
        }

        const keyObj = { toString() { return "m"; } };
        class Comp {
          [keyObj]() { return 99; }
        }
        const compRes = new Comp().m();

        // Numeric index on Array with own accessor/non-writable descriptor in ArrayCell.props
        const accArr = [1, 2];
        let seen = 0;
        Object.defineProperty(accArr, 0, {
          set(v) { seen = v; },
          get() { return seen; },
          configurable: true,
        });
        accArr[0] = 101;

        const roArr = [5];
        Object.defineProperty(roArr, 0, { value: 5, writable: false });
        let roThrew = false;
        try {
          roArr[0] = 9;
        } catch (e) {
          roThrew = e instanceof TypeError;
        }

        globalThis.__out = JSON.stringify({
          dObj: dObj.value,
          dArr: dArr.value,
          dRe: dRe.value,
          reErr,
          getKeyErr,
          putKeyErr,
          compRes,
          accVal: accArr[0],
          seen,
          roThrew,
          roVal: roArr[0],
        });
        "#,
    );
    assert_eq!(
        out,
        r#"{"dObj":42,"dArr":20,"dRe":0,"reErr":"true:re-boom","getKeyErr":"true:get-boom","putKeyErr":"true:put-boom","compRes":99,"accVal":101,"seen":101,"roThrew":true,"roVal":5}"#
    );
}

#[test]
fn proactive_major_gc_reclaims_bound_callbacks_in_long_lived_async_realm() {
    // Regression: a long-lived async realm creating tens of thousands of short-lived Promises
    // and Promise.all combinators inside a tight 8 MiB max_heap_bytes must compact dead
    // BoundCallback entries and release kernel_aux_charged_bytes instead of turning minor GC
    // O(N^2) or latching OOM before major GC runs.
    let src = r#"
        async function work(i) {
            const p = new Promise((resolve) => resolve({ idx: i, tag: "req-" + i }));
            const arr = await Promise.all([p, Promise.resolve(i + 1), Promise.resolve(i + 2)]);
            return arr[0].idx + arr[1] + arr[2];
        }
        let sum = 0;
        (async () => {
            for (let i = 0; i < 6000; i++) {
                sum += await work(i);
            }
            globalThis.__done = sum;
        })();
    "#;
    let ibc = ibex_compile::compile_source(src, &ibex_compile::CompileOptions::default())
        .expect("compile");
    let mut vm = ibex_vm::Vm::new(ibex_vm::VmConfig {
        max_heap_bytes: 8 * 1024 * 1024,
        callback_gc_threshold: 4096,
        ..Default::default()
    })
    .expect("Vm::new");
    vm.run_module(ibc).expect("run_module must not OOM");
    vm.drain_microtasks().expect("drain_microtasks must not OOM");

    let expected: i64 = (0..6000i64).map(|i| i + (i + 1) + (i + 2)).sum();
    let got = vm.get_global("__done").as_f64().expect("__done number") as i64;
    assert_eq!(got, expected);
    assert!(
        vm.roots.bound_callbacks.len() < 8192,
        "bound_callbacks should be compacted by major GC, got {}",
        vm.roots.bound_callbacks.len()
    );
    assert!(
        vm.heap_stats().major_gc_count >= 1,
        "expected proactive major GC to run, got 0"
    );
    let majors_before = vm.heap_stats().major_gc_count;
    vm.collect_minor().expect("explicit collect_minor");
    vm.collect_major().expect("explicit collect_major");
    assert_eq!(vm.heap_stats().major_gc_count, majors_before + 1);
}

#[test]
fn shape_table_oom_preserves_dispatch_oom_and_is_not_catchable_or_formatted_via_getters() {
    // Regression: when `put_prop_with_ic` hits `sync_atom_aux_bytes` OOM on shape-table growth
    // (which sets `DISPATCH_OOM` without poisoning `heap`) and constructs a fallback RangeError
    // via `alloc_gc`, `alloc_gc` must fail closed immediately instead of clearing `DISPATCH_OOM`
    // to `DISPATCH_OK` and reclaiming dead heap objects so the RangeError becomes catchable.
    let src = r#"
        const wide = {};
        for (let j = 0; j < 256; j++) wide["w" + j] = 0;
        export function tryCatchShapeOom() {
            try {
                for (let i = 0; ; i++) Object.assign({ ["s" + i]: 0 }, wide);
            } catch (e) {
                return "escaped:" + e;
            }
        }
        globalThis.__nameGetterRan = false;
        export function thrownFake() {
            throw {
                toString() {
                    for (let i = 0; ; i++) Object.assign({ ["s" + i]: 0 }, wide);
                },
                get name() {
                    globalThis.__nameGetterRan = true;
                    return "FakeError";
                },
                message: "x",
            };
        }
    "#;
    let opts = ibex_compile::CompileOptions {
        return_module_namespace: true,
        ..Default::default()
    };
    let ibc = ibex_compile::compile_module_with_exports(src, &opts).expect("compile");

    // 1. Inside try/catch: shape-table OOM must not be caught.
    {
        let mut vm = ibex_vm::Vm::new(ibex_vm::VmConfig {
            max_heap_bytes: 8 * 1024 * 1024,
            ..Default::default()
        })
        .expect("Vm::new");
        let ns = vm.run_module(ibc.clone()).expect("run_module");
        let r_ns = vm.push_root(ns);
        let a = vm.roots.atoms.intern("tryCatchShapeOom");
        let ns_live = vm.root_at(r_ns);
        let f = ibex_vm::object::get_prop_by_atom(&mut vm, ns_live, a);
        let res = vm.call_value(f, ibex_value::Value::UNDEFINED, &[]);
        assert!(
            res.is_err(),
            "shape-table OOM inside try/catch must not be caught, got {res:?}"
        );
        assert!(
            vm.memory_exhausted() && vm.state.status == ibex_vm::abi::DISPATCH_OOM,
            "shape-table OOM must preserve DISPATCH_OOM (status={}, memory_exhausted={})",
            vm.state.status,
            vm.memory_exhausted()
        );
    }

    // 2. Inside format_thrown -> custom toString(): shape-table OOM must latch memory_exhausted
    //    and prevent the fallback `get name()` getter from running.
    {
        let mut vm = ibex_vm::Vm::new(ibex_vm::VmConfig {
            max_heap_bytes: 8 * 1024 * 1024,
            ..Default::default()
        })
        .expect("Vm::new");
        let ns = vm.run_module(ibc).expect("run_module");
        let r_ns = vm.push_root(ns);
        let a_fn = vm.roots.atoms.intern("thrownFake");
        let ns_live = vm.root_at(r_ns);
        let f = ibex_vm::object::get_prop_by_atom(&mut vm, ns_live, a_fn);
        let exc = vm
            .call_value(f, ibex_value::Value::UNDEFINED, &[])
            .expect_err("expected thrown fakeError");
        let formatted = vm.format_thrown(exc);
        assert!(
            vm.memory_exhausted(),
            "format_thrown after shape-table OOM must leave memory_exhausted=true (formatted={formatted:?})"
        );
        assert!(
            !formatted.contains("FakeError"),
            "fallback name getter must not run after shape-table OOM (formatted={formatted:?})"
        );
        assert_eq!(
            vm.get_global("__nameGetterRan"),
            ibex_value::Value::FALSE,
            "name getter must not have executed"
        );
    }
}
