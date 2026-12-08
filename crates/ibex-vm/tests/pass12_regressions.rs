//! Pass 12 VM & compiler regression tests (Bugs A6, A8).

use ibex_compile::{CompileOptions, compile_source};
use ibex_vm::{Vm, VmConfig};
use std::sync::{Arc, Mutex};

fn run_js(src: &str) -> String {
    let ibc = compile_source(
        src,
        &CompileOptions {
            is_typescript: false,
            ..Default::default()
        },
    )
    .expect("compile_source failed");
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let logs: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(Vec::new()));
    let logs_cb = Arc::clone(&logs);
    vm.print_sink = Some(Box::new(move |line| {
        logs_cb.lock().unwrap().push(line.to_owned());
    }));
    vm.run_module(ibc).expect("run_module failed");
    logs.lock().unwrap().join("\n")
}

#[test]
fn typeof_function_prototype_matches_fused_typeof_eq() {
    let src = r#"
        function isFn(x) { return typeof x === "function"; }
        function isNotFn(x) { return typeof x !== "function"; }
        function isObj(x) { return typeof x === "object"; }
        let fp = Function.prototype;
        print(typeof fp);
        print(isFn(fp), isNotFn(fp), isObj(fp));
        print(isFn(() => 1), isFn({}), isFn(null));
    "#;
    assert_eq!(
        run_js(src),
        "function\ntrue false false\ntrue false false"
    );
}

#[test]
fn nested_class_field_captures_outer_field_local_variable() {
    // Bug A8: inner class field initializer referencing a local variable declared
    // inside an outer class field initializer (e.g. arrow/IIFE or nested class expr)
    // must capture it through the outer field init function, not skip capture.
    let src = r#"
        class Outer {
            make = (() => {
                let x = 41;
                class Inner {
                    val = x + 1;
                    inc = () => { x += 10; return this.val + x; };
                }
                return new Inner();
            })();
        }
        const o = new Outer();
        print(o.make.val, o.make.inc());

        // Direct outer class field initializer with block/nested class referencing outer binding
        function build(seed) {
            class Box {
                nested = (() => {
                    let k = seed * 2;
                    return new (class {
                        v = k + 3;
                    })();
                })();
            }
            return new Box().nested.v;
        }
        print(build(10));
    "#;
    assert_eq!(run_js(src), "42 93\n23");
}

#[test]
fn typed_array_prototype_to_string_is_same_object_as_array_prototype_to_string() {
    let src = r#"
        const taProto = Object.getPrototypeOf(Uint8Array.prototype);
        print(taProto.toString === Array.prototype.toString);
        const u = new Uint8Array([1, 2, 3]);
        u.join = () => "custom";
        print(u.toString());
    "#;
    assert_eq!(run_js(src), "true\ncustom");
}
