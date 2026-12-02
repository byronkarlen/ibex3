//! End-to-end JS & ES module regression tests for Lane E (Issues #1-#10), compiling real
//! JS / `.mjs` sources with `ibex-compile` and executing directly in `ibex-vm` (`ibex3`).

use ibex_compile::{CompileOptions, compile_file, compile_source};
use ibex_vm::{Vm, VmConfig};
use std::path::PathBuf;
use std::sync::{Arc, Mutex};

fn run_js(src: &str) -> String {
    let ibc = compile_source(src, &CompileOptions::default())
        .unwrap_or_else(|e| panic!("compile failed: {e}"));
    run_ibc(ibc)
}

fn run_ibc(ibc: Vec<u8>) -> String {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let out = Arc::new(Mutex::new(Vec::<String>::new()));
    let out_clone = out.clone();
    vm.print_sink = Some(Box::new(move |line| {
        out_clone.lock().unwrap().push(line.to_owned());
    }));
    vm.run_module(ibc)
        .unwrap_or_else(|e| panic!("ibex3 execution failed: {e}"));
    out.lock().unwrap().join("\n")
}

#[test]
fn e2e_issue_01_accessors_literal_define_property_class_and_exceptions() {
    let out = run_js(
        r#"
        let n = 0;
        const o = { get x() { n++; return 7; } };
        const v1 = o.x;
        const v2 = o.x;

        const d = { _a: 1 };
        Object.defineProperty(d, 'a', {
            get() { return this._a * 10; },
            set(v) { this._a = v + 1; },
            enumerable: true,
            configurable: true,
        });
        d.a = 4;

        class Box {
            constructor(v) { this._v = v; }
            get value() { return this._v + 100; }
            set value(v) { this._v = v * 2; }
        }
        const b = new Box(5);
        const before = b.value;
        b.value = 9;
        const after = b.value;

        let threw = "";
        const errObj = { get boom() { throw new Error("getter-err"); } };
        try { void errObj.boom; } catch (e) { threw = e.message; }

        let roSet = false;
        const ro = { get only() { return 1; } };
        try { ro.only = 2; } catch (e) { roSet = true; }

        console.log(typeof v1, v1, v2, n, d.a, before, after, threw, roSet);
        "#,
    );
    assert_eq!(out, "number 7 7 2 50 105 118 getter-err true");
}

#[test]
fn e2e_issue_01_es_module_live_bindings_and_reexports_in_ibex3() {
    let dir = std::env::temp_dir().join(format!("ibex3-lane-e-esm-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    struct Cleanup(PathBuf);
    impl Drop for Cleanup {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
    let _cleanup = Cleanup(dir.clone());

    std::fs::write(
        dir.join("lib.mjs"),
        r#"
        export const q = 7;
        export let count = 1;
        export function inc() { count++; }
        "#,
    )
    .unwrap();
    std::fs::write(
        dir.join("reexport.mjs"),
        r#"
        export { q, count as liveCount, inc };
        import { q, count, inc } from './lib.mjs';
        "#,
    )
    .unwrap();
    let entry = dir.join("entry.mjs");
    std::fs::write(
        &entry,
        r#"
        import { q, liveCount, inc } from './reexport.mjs';
        import * as ns from './lib.mjs';
        const before = liveCount;
        inc();
        inc();
        console.log(q, before, liveCount, ns.q, ns.count);
        "#,
    )
    .unwrap();

    let ibc = compile_file(&entry, &CompileOptions::default()).unwrap();
    let out = run_ibc(ibc);
    assert_eq!(out, "7 1 3 7 3");
}

#[test]
fn e2e_issue_02_property_descriptors_and_seal() {
    let out = run_js(
        r#"
        const x = {};
        Object.defineProperty(x, 'a', { value: 7 });
        const d = Object.getOwnPropertyDescriptor(x, 'a');
        const delA = delete x.a;
        let assignRo = false;
        try { x.a = 99; } catch (e) { assignRo = true; }
        let redefErr = false;
        try { Object.defineProperty(x, 'a', { value: 8 }); } catch (e) { redefErr = true; }

        const s = { a: 1 };
        Object.seal(s);
        s.a = 2;
        const delS = delete s.a;
        let addSealed = false;
        try { s.b = 3; } catch (e) { addSealed = true; }

        console.log(
            Object.keys(x).join(','),
            d.value,
            d.writable,
            d.enumerable,
            d.configurable,
            delA,
            assignRo,
            redefErr,
            s.a,
            Object.isSealed(s),
            Object.isFrozen(s),
            delS,
            addSealed
        );
        "#,
    );
    assert_eq!(out, " 7 false false false false true true 2 true false false true");
}

#[test]
fn e2e_issue_03_prototype_cache_identity_and_invalidation() {
    let out = run_js(
        r#"
        function read(o) { const v = o.x; return v; }
        const a = { k: 0 };
        const b = { k: 0 };
        const pa = { x: 1 };
        const pb = { x: 2 };
        Object.setPrototypeOf(a, pa);
        Object.setPrototypeOf(b, pb);
        const r1 = read(a);
        const r2 = read(b);

        // Warm miss on intermediate prototype, then add & delete property
        const grand = {};
        const mid = Object.create(grand);
        const child = Object.create(mid);
        const m1 = read(child);
        mid.x = 5;
        const m2 = read(child);
        delete mid.x;
        const m3 = read(child);
        grand.x = 9;
        const m4 = read(child);
        console.log(r1, r2, m1, m2, m3, m4);
        "#,
    );
    assert_eq!(out, "1 2 undefined 5 undefined 9");
}

#[test]
fn e2e_issue_04_prototype_cycles_and_deep_chains() {
    let out = run_js(
        r#"
        let direct = false;
        const a = {};
        try { Object.setPrototypeOf(a, a); } catch (e) { direct = e instanceof TypeError; }

        let indirect = false;
        const b = Object.create(a);
        const c = Object.create(b);
        try { Object.setPrototypeOf(a, c); } catch (e) { indirect = e instanceof TypeError; }

        let protoSet = false;
        try { a.__proto__ = c; } catch (e) { protoSet = e instanceof TypeError; }

        let p = { x: 7 };
        for (let i = 0; i < 80; i++) p = Object.create(p);
        console.log(direct, indirect, protoSet, p.x, "x" in p);
        "#,
    );
    assert_eq!(out, "true true true 7 true");
}

#[test]
fn e2e_issue_05_own_key_enumeration_arrays_and_integer_order() {
    let out = run_js(
        r#"
        const a = [3, 4];
        a.z = 9;
        const sparse = [];
        sparse[2] = "two";
        sparse[0] = "zero";
        sparse.tag = "ok";
        const obj = { b: 0, 2: 0, 1: 0, a: 0 };
        console.log(
            Object.keys(a).join(','),
            Object.values(a).join(','),
            Object.entries(a).length,
            Object.keys(sparse).join(','),
            Object.keys(obj).join(','),
            JSON.stringify(obj)
        );
        "#,
    );
    assert_eq!(
        out,
        r#"0,1,z 3,4,9 3 0,2,tag 1,2,b,a {"1":0,"2":0,"b":0,"a":0}"#
    );
}

#[test]
fn e2e_issue_06_own_proto_property() {
    let out = run_js(
        r#"
        const o = JSON.parse('{"__proto__":7}');
        const k = Object.keys(o).join(',');
        const before = o.__proto__;
        delete o.__proto__;
        const afterDel = o.__proto__ === Object.prototype;

        const o2 = {};
        const initProto = o2.__proto__ === Object.prototype;
        Object.defineProperty(o2, "__proto__", { value: 42, configurable: true, enumerable: true });
        const ownVal = o2.__proto__;
        delete o2.__proto__;
        const restored = o2.__proto__ === Object.prototype;
        console.log(k, before, afterDel, initProto, ownVal, restored);
        "#,
    );
    assert_eq!(out, "__proto__ 7 true true 42 true");
}

#[test]
fn e2e_issue_07_array_hole_transitions() {
    let out = run_js(
        r#"
        const a = [1, 2];
        a.length = 1;
        a.length = 3;
        a[2] = 6;
        const b = [];
        b.length = 3;
        let mapCalls = 0;
        b.map(() => { mapCalls++; return 1; });

        const c = [undefined, 1];
        delete c[1];
        let forEachCalls = 0;
        c.forEach(() => { forEachCalls++; });

        console.log(
            a[1],
            1 in a,
            a.hasOwnProperty(1),
            Object.hasOwn(a, 1),
            1 in b,
            mapCalls,
            0 in c,
            1 in c,
            forEachCalls
        );
        "#,
    );
    assert_eq!(out, "undefined false false false false 0 true false 1");
}

#[test]
fn e2e_issue_08_array_copy_within() {
    let out = run_js(
        r#"
        const a = [1, 2, 3];
        const ret = a.copyWithin(1, 0, 2);
        const b = [1, 2, 3, 4, 5];
        b.copyWithin(0, 2, 5);
        const c = [1, 2, 3, 4];
        delete c[0];
        c.copyWithin(2, 0, 2);
        console.log(typeof [].copyWithin, ret === a, a.join(','), b.join(','), 2 in c, c[3]);
        "#,
    );
    assert_eq!(out, "function true 1,1,2 3,4,5,4,5 false 2");
}

#[test]
fn e2e_issue_09_typedarray_buffer_views_and_subarray() {
    let out = run_js(
        r#"
        const b = new ArrayBuffer(8);
        const a = new Uint8Array(b, 2, 2);
        a[0] = 33;
        const full = new Uint8Array(b);

        const u = new Uint8Array([10, 20, 30]);
        const v = u.subarray(1, 2);
        v[0] = 5;

        const nested = a.subarray(1);
        nested[0] = 44;

        let badAlign = false;
        try { new Int32Array(b, 1, 1); } catch (e) { badAlign = e instanceof RangeError; }

        console.log(a.length, a.byteOffset, a.byteLength, full[2], full[3], v.length, u[0], u[1], badAlign);
        "#,
    );
    assert_eq!(out, "2 2 2 33 44 1 10 5 true");
}

#[test]
fn e2e_issue_10_typedarray_set_sources_and_overlap() {
    let out = run_js(
        r#"
        const a = new Int32Array(4);
        a.set([4, 5]);
        a.set([9, 10], 2);

        const f = new Float64Array(3);
        f.set(new Uint8Array([1, 2, 3]));

        // Overlapping same-buffer copy via subarray
        const ov = new Int32Array([1, 2, 3, 4, 5]);
        ov.set(ov.subarray(0, 3), 2);

        // Out-of-range throws RangeError
        let oob = false;
        try { a.set([1, 2, 3], 3); } catch (e) { oob = e instanceof RangeError; }

        console.log(a[0], a[1], a[2], a[3], f[0], f[2], ov[0], ov[2], ov[4], oob);
        "#,
    );
    assert_eq!(out, "4 5 9 10 1 3 1 1 3 true");
}
