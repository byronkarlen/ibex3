//! P0-1 regression tests: generic `Array.prototype.*` on non-Array receivers must never crash
//! (SIGSEGV/SIGABRT) and must follow ES2024 generic array-like semantics.

use ibex_compile::{CompileOptions, compile_source};
use ibex_vm::{Vm, VmConfig};

fn eval_js(src: &str) -> String {
    let ibc = compile_source(src, &CompileOptions::default()).expect("compile");
    let mut vm = Vm::new(VmConfig {
        fuel_budget: 5_000_000,
        ..VmConfig::default()
    })
    .expect("vm");
    let _ = vm.run_module(ibc).expect("run");
    let v = vm.get_global("__out");
    vm.format_value(v)
}

#[test]
fn array_methods_on_date_and_error_and_plain_objects_never_crash() {
    let out = eval_js(
        r#"
        const d = new Date(0);
        d.length = 2;
        d[0] = 10;
        d[1] = 20;

        const filtered = Array.prototype.filter.call(d, (v, i, o) => o instanceof Date && v > 10);
        const mapped = Array.prototype.map.call(d, v => v * 2);
        let sum = 0;
        Array.prototype.forEach.call(d, v => { sum += v; });
        const red = Array.prototype.reduce.call(d, (a, b) => a + b, 0);
        const redR = Array.prototype.reduceRight.call(d, (a, b) => a - b);

        const err = new Error("boom");
        err.length = 1;
        err[0] = 7;
        const eMap = Array.prototype.map.call(err, x => x + 1);

        const obj = { length: "4", 0: "a", 2: "c", 3: "d" };
        Array.prototype.reverse.call(obj);

        const pObj = { length: 1, 0: "x" };
        const newLen = Array.prototype.push.call(pObj, "y", "z");
        const popped = Array.prototype.pop.call(pObj);
        const shifted = Array.prototype.shift.call(pObj);
        const unLen = Array.prototype.unshift.call(pObj, "w");
        const sliced = Array.prototype.slice.call(d, 0, 2);
        const joined = Array.prototype.join.call(d, "-");
        const idx = Array.prototype.indexOf.call(d, 20);
        const inc = Array.prototype.includes.call(d, 10);
        const at1 = Array.prototype.at.call(d, -1);
        const toRev = Array.prototype.toReversed.call(d);
        const toSort = Array.prototype.toSorted.call(d, (a, b) => b - a);
        const iterVals = Array.from(Array.prototype.values.call(d));

        globalThis.__out = JSON.stringify({
          filtered, mapped, sum, red, redR, eMap,
          rev0: obj[0], rev1: obj[1], rev2: obj[2], rev3: obj[3],
          newLen, popped, shifted, unLen, p0: pObj[0], p1: pObj[1],
          sliced, joined, idx, inc, at1, toRev, toSort, iterVals
        });
        "#,
    );
    assert_eq!(
        out,
        r#"{"filtered":[20],"mapped":[20,40],"sum":30,"red":30,"redR":10,"eMap":[8],"rev0":"d","rev1":"c","rev3":"a","newLen":3,"popped":"z","shifted":"x","unLen":2,"p0":"w","p1":"y","sliced":[10,20],"joined":"10-20","idx":1,"inc":true,"at1":20,"toRev":[20,10],"toSort":[20,10],"iterVals":[10,20]}"#
    );
}

#[test]
fn array_methods_on_null_undefined_primitives_and_max_safe_int_throw_cleanly() {
    let out = eval_js(
        r#"
        const methods = [
          "push", "pop", "shift", "unshift", "slice", "splice", "join",
          "indexOf", "includes", "map", "filter", "forEach", "some", "every",
          "find", "findIndex", "findLast", "findLastIndex", "reduce", "reduceRight",
          "reverse", "sort", "at", "toReversed", "toSorted", "flatMap"
        ];
        let nullThrows = 0;
        let undefThrows = 0;
        for (const m of methods) {
          try { Array.prototype[m].call(null, x => x); } catch (e) { if (e instanceof TypeError) nullThrows++; }
          try { Array.prototype[m].call(undefined, x => x); } catch (e) { if (e instanceof TypeError) undefThrows++; }
        }
        // ES2024 push near 2^53 - 1 must throw TypeError, not loop/timeout
        let pushLimitThrew = false;
        try {
          Array.prototype.push.call({ length: 9007199254740991 }, 1);
        } catch (e) {
          pushLimitThrew = e instanceof TypeError;
        }
        // Primitive string array-like works safely
        const strMap = Array.prototype.map.call("abc", c => c.toUpperCase()).join("");
        // Primitive number array-like has length 0
        const numFilter = Array.prototype.filter.call(42, () => true).length;
        globalThis.__out = JSON.stringify({ total: methods.length, nullThrows, undefThrows, pushLimitThrew, strMap, numFilter });
        "#,
    );
    assert_eq!(
        out,
        r#"{"total":26,"nullThrows":26,"undefThrows":26,"pushLimitThrew":true,"strMap":"ABC","numFilter":0}"#
    );
}

#[test]
fn repeated_define_property_on_dict_object_does_not_clone_shapes_or_bypass_heap_cap() {
    let ibc = compile_source(
        r#"
        const ns = {};
        for (let i = 0; i < 300; i++) {
          Object.defineProperty(ns, "k" + i, { value: i, writable: true, enumerable: true, configurable: true });
        }
        // Repeated attribute updates on an already-dict object (> DICT_PROPERTY_THRESHOLD=256) must mutate in-place
        for (let r = 0; r < 10; r++) {
          for (let i = 0; i < 300; i++) {
            Object.defineProperty(ns, "k" + i, { writable: (r % 2) === 0 });
          }
        }
        globalThis.__out = ns.k0 + ":" + ns.k299;
        "#,
        &CompileOptions::default(),
    )
    .expect("compile");
    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 8 * 1024 * 1024,
        ..VmConfig::default()
    })
    .expect("vm");
    let shapes_before = vm.shapes.new_dict_shape(0);
    vm.run_module(ibc).expect("run");
    let v = vm.get_global("__out");
    assert_eq!(vm.format_value(v), "0:299");
    // Unshared dict updates should not create thousands of shapes (only <= 257 initial transitions + 1 dict shape).
    let shapes_after = vm.shapes.new_dict_shape(0);
    let delta = shapes_after - shapes_before;
    assert!(
        delta < 300,
        "expected < 300 new shapes after 3000 dict defineProperty updates, got delta={delta}"
    );
}

#[test]
fn yield_star_sync_and_async_and_locale_case_work() {
    let out = eval_js(
        r#"
        function* inner() {
          const a = yield 1;
          try {
            const b = yield a + 10;
            return b * 2;
          } catch (e) {
            yield "caught:" + e;
            return 99;
          }
        }
        function* outer() {
          const r = yield* inner();
          yield r;
          yield* [100, 200];
        }
        const g = outer();
        const s1 = g.next();
        const s2 = g.next(5);
        const s3 = g.next(7);
        const s4 = g.next();
        const s5 = g.next();
        const s6 = g.next();

        const g2 = outer();
        const t1 = g2.next();
        const t2 = g2.next(2);
        const t3 = g2.throw("err");
        const t4 = g2.next();

        Error.stackTraceLimit = 2;
        const loc = "HeLLo".toLocaleLowerCase() + ":" + "heLLo".toLocaleUpperCase();
        globalThis.__out = JSON.stringify({
          seq: [s1.value, s2.value, s3.value, s4.value, s5.value, s6.done],
          thr: [t1.value, t2.value, t3.value, t4.value],
          loc
        });
        "#,
    );
    assert_eq!(
        out,
        r#"{"seq":[1,15,14,100,200,true],"thr":[1,12,"caught:err",99],"loc":"hello:HELLO"}"#
    );
}

#[test]
fn class_field_nested_functions_capture_outer_bindings() {
    let out = eval_js(
        r#"
        const modConst = 10;
        let modMut = 1;
        function makeOuter(outerParam) {
          function g() {
            class A {
              arrow = () => modConst + outerParam + modMut;
              fnExpr = function() { return modConst * 2 + outerParam; };
              deep = () => () => outerParam + modMut;
              obj = { m() { return modConst + 5; } };
              static st = () => modConst + outerParam;
              nested = class { inner = () => modConst + outerParam + 1; };
            }
            const Expr = class { f = () => outerParam * 3; };
            const a = new A();
            modMut = 2;
            const b = new a.nested();
            return [
              a.arrow(),
              a.fnExpr(),
              a.deep()(),
              a.obj.m(),
              A.st(),
              b.inner(),
              new Expr().f(),
            ];
          }
          return g();
        }
        class LocalInNestedStaticBlock {
          inner = class {
            m() {}
            static {
              let x = 1;
              this.read = () => x;
            }
          };
        }
        class ArrowParamNestedClass {
          make = (x) => class {
            value = x;
          };
        }
        function outerStaticBlockCapture(x) {
          function g() {
            return class {
              inner = class {
                static {
                  this.value = x;
                }
              };
            };
          }
          const C = g();
          return new C().inner.value;
        }
        function isolatedNestedClassCapture(x) {
          function g() {
            return class {
              inner = class {
                f = () => x + 100;
              };
            };
          }
          const C = g();
          const Inner = new C().inner;
          return new Inner().f();
        }
        globalThis.__out = JSON.stringify({
          base: makeOuter(7),
          staticLocal: new LocalInNestedStaticBlock().inner.read(),
          arrowParamClass: new (new ArrowParamNestedClass().make(99))().value,
          staticOuter: outerStaticBlockCapture(42),
          isolatedNested: isolatedNestedClassCapture(5),
        });
        "#,
    );
    assert_eq!(
        out,
        r#"{"base":[19,27,9,15,17,18,21],"staticLocal":1,"arrowParamClass":99,"staticOuter":42,"isolatedNested":105}"#
    );
}
