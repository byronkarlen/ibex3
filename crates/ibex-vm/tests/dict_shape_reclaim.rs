//! Regression tests for dictionary-shape reuse, major-GC reclamation, cache invalidation,
//! and deterministic heap-cap accounting on `delete` (GitHub issue #1).

use ibex_compile::{CompileOptions, compile_source};
use ibex_vm::{Vm, VmConfig, VmError};

fn run_vm(src: &str, cfg: VmConfig) -> Result<Vm, VmError> {
    let ibc = compile_source(src, &CompileOptions::default()).expect("compile");
    let mut vm = Vm::new(cfg)?;
    let _ = vm.run_module(ibc)?;
    Ok(vm)
}

fn get_out(vm: &mut Vm) -> String {
    let v = vm.get_global("__out");
    vm.format_value(v)
}

#[test]
fn in_place_delete_on_dict_shape_allocates_at_most_one_shape() {
    let mut vm = Vm::new(VmConfig {
        fuel_budget: 20_000_000,
        ..VmConfig::default()
    })
    .expect("vm");
    let init_ibc = compile_source(
        r#"
        globalThis.churnSameObject = function() {
            const o = { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8, i: 9, keep: 42 };
            delete o.a; delete o.b; delete o.c;
            delete o.d; delete o.e; delete o.f;
            delete o.g; delete o.h; delete o.i;
            for (let n = 0; n < 200; n++) {
                o.temp = n;
                delete o.temp;
            }
            o.a = 100;
            return JSON.stringify([Object.keys(o), o.keep, o.a, o.b === undefined]);
        };
        "#,
        &CompileOptions::default(),
    )
    .expect("compile init");
    let _ = vm.run_module(init_ibc).expect("init");
    let shapes_before = vm.shapes.len();

    let call_ibc = compile_source("globalThis.__out = churnSameObject();", &CompileOptions::default())
        .expect("compile call");
    let _ = vm.run_module(call_ibc).expect("call");
    let out = get_out(&mut vm);
    assert_eq!(out, r#"[["keep","a"],42,100,true]"#);

    let shapes_after = vm.shapes.len();
    // Creating `{ a..keep }` adds non-dict literal shapes; deleting 9 + 200 keys on the same
    // dictionary object must allocate at most 1 dictionary shape (not 209).
    let dict_count = vm.dict_mode_shape_count();
    assert!(
        dict_count <= 2,
        "expected <= 2 dict shapes after 209 deletes on one object, got {dict_count} (total shapes {shapes_before} -> {shapes_after})"
    );
}

#[test]
fn major_gc_reclaims_dead_dict_shapes_and_bounds_table() {
    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 16 * 1024 * 1024,
        fuel_budget: 100_000_000,
        ..VmConfig::default()
    })
    .expect("vm");
    let init_ibc = compile_source(
        r#"
        globalThis.__out = 0;
        globalThis.deleteLoop = function(iters) {
            let sum = 0;
            for (let i = 0; i < iters; i++) {
                const o = { a: i, b: i + 1, c: i + 2, d: i + 3 };
                delete o.a;
                delete o.b;
                delete o.c;
                sum += o.d;
            }
            return sum;
        };
        "#,
        &CompileOptions::default(),
    )
    .expect("compile init");
    let _ = vm.run_module(init_ibc).expect("init");
    vm.collect_major().expect("baseline gc");
    let base_shapes = vm.shapes.len();
    let base_dicts = vm.dict_mode_shape_count();
    let base_charged = vm.heap.charged_bytes();

    let run_ibc = compile_source(
        "globalThis.__out = deleteLoop(15000);",
        &CompileOptions::default(),
    )
    .expect("compile run");
    let _ = vm.run_module(run_ibc.clone()).expect("run 15k delete loop #1");
    let peak_after_1 = vm.shapes.len();
    assert!(
        peak_after_1 < base_shapes + 3000,
        "ShapeTable grew unboundedly during 15,000 delete iterations: {base_shapes} -> {peak_after_1}"
    );

    let _ = vm.run_module(run_ibc).expect("run 15k delete loop #2");
    let peak_after_2 = vm.shapes.len();
    assert!(
        peak_after_2 < base_shapes + 1200,
        "ShapeTable exceeded bounded window across repeated 15k delete loops: base={base_shapes}, after1={peak_after_1}, after2={peak_after_2}"
    );

    vm.collect_major().expect("post-loop gc");
    let after_dicts = vm.dict_mode_shape_count();
    let after_shapes = vm.shapes.len();
    let after_charged = vm.heap.charged_bytes();

    assert_eq!(
        after_dicts, base_dicts,
        "dead dictionary shapes leaked across major GC: base={base_dicts}, after={after_dicts}"
    );
    assert!(
        after_shapes <= base_shapes + 16,
        "ShapeTable length did not shrink back after major GC: base={base_shapes}, after={after_shapes}"
    );
    assert!(
        after_charged <= base_charged + 64 * 1024,
        "charged heap bytes grew after major GC: base={base_charged}, after={after_charged}"
    );
}

#[test]
fn delete_loop_enforces_max_heap_bytes_deterministically() {
    // Pre-allocate live objects, then transition every one to a live dictionary shape in a pure
    // `delete` loop with zero allocations inside the loop. Must hit OutOfMemory rather than
    // silently bypassing `max_heap_bytes`.
    let res = run_vm(
        r#"
        const live = [];
        for (let i = 0; i < 25000; i++) {
            live.push({ a: i, b: i + 1, c: i + 2, d: i + 3 });
        }
        for (let i = 0; i < live.length; i++) {
            delete live[i].a;
        }
        globalThis.__out = live.length;
        "#,
        VmConfig {
            max_heap_bytes: 4 * 1024 * 1024,
            fuel_budget: 100_000_000,
            ..VmConfig::default()
        },
    );
    assert!(
        matches!(res, Err(VmError::OutOfMemory)),
        "expected OutOfMemory under 4 MiB cap during live dict-shape delete loop, got {:?}",
        res.as_ref().map(|_| "Ok")
    );
}

#[test]
fn dict_in_place_delete_invalidates_by_val_and_mega_caches() {
    let mut vm = run_vm(
        r#"
        function readId(o) { return o.x; }
        function writeId(o, v) { o.x = v; }
        function readVal(o, k) { return o[k]; }
        function writeVal(o, k, v) { o[k] = v; }

        const o = { x: 1, y: 2, z: 3 };
        delete o.z; // o is now dictionary-shaped

        const key = "x";
        for (let i = 0; i < 20; i++) {
            writeId(o, i);
            if (readId(o) !== i) throw new Error("mega_get mismatch");
            writeVal(o, key, i + 10);
            if (readVal(o, key) !== i + 10) throw new Error("by_val_get mismatch");
        }

        // Delete `x` in place on the dictionary shape!
        const delOk = delete o.x;
        const r1 = readId(o);
        const r2 = readVal(o, key);
        const hasBefore = ("x" in o);

        // Write `x` back through cached put paths — must re-insert into prop_map!
        writeId(o, 77);
        const hasAfterId = ("x" in o) && Object.keys(o).join(",") === "y,x" && readId(o) === 77;

        delete o[key];
        writeVal(o, key, 88);
        const hasAfterVal = ("x" in o) && Object.keys(o).join(",") === "y,x" && readVal(o, key) === 88;

        globalThis.__out = JSON.stringify([delOk, r1 === undefined, r2 === undefined, hasBefore, hasAfterId, hasAfterVal]);
        "#,
        VmConfig {
            fuel_budget: 10_000_000,
            ..VmConfig::default()
        },
    )
    .expect("run");
    assert_eq!(
        get_out(&mut vm),
        "[true,true,true,false,true,true]"
    );
}

#[test]
fn dict_in_place_delete_on_prototype_invalidates_child_caches() {
    let mut vm = run_vm(
        r#"
        const proto = { a: 10, b: 20, c: 30 };
        delete proto.c; // proto is now a dictionary prototype
        const child = Object.create(proto);
        function getA(o) { return o.a; }
        function getVal(o, k) { return o[k]; }

        let before = 0;
        for (let i = 0; i < 10; i++) {
            before = getA(child) + getVal(child, "a");
        }
        delete proto.a;
        const afterId = getA(child);
        const afterVal = getVal(child, "a");
        globalThis.__out = JSON.stringify([before, afterId === undefined, afterVal === undefined]);
        "#,
        VmConfig {
            fuel_budget: 10_000_000,
            ..VmConfig::default()
        },
    )
    .expect("run");
    assert_eq!(get_out(&mut vm), "[20,true,true]");
}

#[test]
fn dict_object_assign_and_define_property_under_gc_stress() {
    let ibc = compile_source(
        r#"
        const results = [];
        for (let i = 0; i < 40; i++) {
            const src = { a: i, b: i + 1, c: i + 2, d: i + 3, e: i + 4, f: i + 5, g: i + 6, h: i + 7, j: i + 8 };
            delete src.b;
            delete src.d;
            const copy = Object.assign({}, src);
            Object.defineProperty(copy, "extra", { value: i * 10, enumerable: true, configurable: true, writable: true });
            results.push(copy.a + copy.j + copy.extra + (copy.b === undefined ? 1 : 0));
        }
        globalThis.__out = JSON.stringify([results.length, results[0], results[39]]);
        "#,
        &CompileOptions::default(),
    )
    .expect("compile");
    let mut vm = Vm::new(VmConfig {
        fuel_budget: 20_000_000,
        ..VmConfig::default()
    })
    .expect("vm");
    vm.heap.gc_stress = true;
    vm.state.gc_stress = 1;
    let _ = vm.run_module(ibc).expect("run under gc_stress");
    assert_eq!(get_out(&mut vm), "[40,9,477]");
}

#[test]
fn realm_template_rewind_stays_sound_with_dict_deletes() {
    let init_ibc = compile_source(
        r#"
        globalThis.baseObj = { k1: 1, k2: 2, k3: 3 };
        delete globalThis.baseObj.k3;
        globalThis.runTurn = function(n) {
            let acc = baseObj.k1 + baseObj.k2;
            for (let i = 0; i < n; i++) {
                const o = { a: i, b: i + 1, c: i + 2 };
                delete o.a;
                delete o.b;
                acc += o.c;
            }
            return acc;
        };
        "#,
        &CompileOptions::default(),
    )
    .expect("compile init");
    let mut vm = Vm::new(VmConfig {
        fuel_budget: 50_000_000,
        ..VmConfig::default()
    })
    .expect("vm");
    let _ = vm.run_module(init_ibc).expect("init");
    let tmpl = vm.capture_realm_template().expect("capture template");
    let call_small = compile_source("globalThis.__out = runTurn(10);", &CompileOptions::default())
        .expect("compile small");
    let call_big = compile_source("globalThis.__out = runTurn(1500);", &CompileOptions::default())
        .expect("compile big");

    for round in 0..4 {
        vm.reset_from_template(&tmpl).expect("reset");
        let ibc = if round % 2 == 0 {
            call_small.clone()
        } else {
            call_big.clone()
        };
        let _ = vm.run_module(ibc).expect("turn");
        let got = get_out(&mut vm);
        if round % 2 == 0 {
            assert_eq!(got, "68");
        } else {
            assert_eq!(got, "1127253");
        }
    }
}
