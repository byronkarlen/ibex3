//! Pass 11 security, GC, snapshot, ECMA-402, and ES2024 regression tests.

use ibex_compile::{CompileOptions, compile_source};
use ibex_heap::{BoxedDoubleCell, CellHeader, CellKind, ObjectCell, StringInlineCell, object_size, string_inline_size};
use ibex_value::{HeapPtr32, SmallValue, Value};
use ibex_vm::{Vm, VmConfig, VmError};

fn run_js(src: &str, gc_stress: bool) -> String {
    let ibc = compile_source(src, &CompileOptions::default()).expect("compile");
    let mut vm = Vm::new(VmConfig {
        lockdown: false,
        ..Default::default()
    })
    .expect("vm");
    vm.heap.gc_stress = gc_stress;
    vm.state.gc_stress = u32::from(gc_stress);
    vm.run_module(ibc).expect("run");
    let a = vm.roots.atoms.intern("__out");
    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let v = ibex_vm::object::get_prop_by_atom(&mut vm, g, a);
    vm.format_value(v)
}

#[test]
fn pass11_set_generator_proto_does_not_share_dict_shapes() {
    let src = r#"
        // 1. Dict-mode generator iterator (old_iter_shape & new_iter_shape are dict shapes)
        Object.defineProperty(Object.prototype, Symbol.iterator, {
            configurable: true,
            set(fn) {
                delete this.throw;
                Object.defineProperty(this, Symbol.iterator, {
                    value: fn,
                    writable: true,
                    enumerable: true,
                    configurable: true,
                });
            },
        });
        function* g() { yield 10; yield 20; }
        // 2. Also turn g's own props object into dictionary mode (props_shape is dict)
        g.tmp = 1;
        delete g.tmp;
        const it1 = g();
        const it2 = g();
        it1.leaked = 999;
        delete it1.return;
        const vals = [];
        for (const v of it2) vals.push(v);
        delete Object.prototype[Symbol.iterator];
        globalThis.__out = JSON.stringify({
            leakedInIt2: "leaked" in it2,
            returnInIt2: "return" in it2,
            vals,
        });
    "#;
    let expected = r#"{"leakedInIt2":false,"returnInIt2":true,"vals":[10,20]}"#;
    for gc_stress in [false, true] {
        assert_eq!(run_js(src, gc_stress), expected, "gc_stress={gc_stress}");
    }
}

#[test]
fn pass11_string_oob_index_walks_prototype_chain() {
    let src = r#"
        String.prototype[5] = "inherited";
        function readAt(s, i) { return s[i]; }
        const out = [readAt("abc", 0), readAt("abc", 5), readAt("abc", "5"), readAt("abc", 9)];
        delete String.prototype[5];
        globalThis.__out = JSON.stringify(out);
    "#;
    let expected = r#"["a","inherited","inherited",null]"#;
    for gc_stress in [false, true] {
        assert_eq!(run_js(src, gc_stress), expected, "gc_stress={gc_stress}");
    }
}

#[test]
fn pass11_remembered_overflow_escalates_on_rust_inline_nursery_allocs() {
    let cap = 4 * 1024 * 1024;
    let mut vm = Vm::new(VmConfig {
        lockdown: false,
        max_heap_bytes: cap,
        ..Default::default()
    })
    .unwrap();
    vm.heap.gc_stress = false;
    vm.state.gc_stress = 0;

    let live_old = vm.alloc_gc(object_size(2)).unwrap();
    unsafe {
        let p = vm.heap.ptr_to_raw(live_old) as *mut ObjectCell;
        (*p).header = CellHeader::new(CellKind::Object, 0, 2, vm.shapes.root_shape_id());
        (*p).overflow = HeapPtr32::NULL;
        (*p).proto = HeapPtr32::NULL;
        let slots = (p as *mut u8).add(16) as *mut SmallValue;
        *slots.add(0) = SmallValue::UNDEFINED;
        *slots.add(1) = SmallValue::UNDEFINED;
    }
    let r_old = vm.push_root(Value::from_object(live_old));

    let big_bytes = 256 * 1024;
    while cap.saturating_sub(vm.heap.charged_bytes()) > big_bytes + 64 * 1024 {
        let chunk = vm.alloc_gc(string_inline_size(big_bytes)).unwrap();
        unsafe {
            let s = vm.heap.ptr_to_raw(chunk) as *mut StringInlineCell;
            (*s).header = CellHeader::new(CellKind::StringInline, 0, 0, big_bytes as u32);
            (*s).hash = 0;
            (*s).byte_len = big_bytes as u32;
        }
    }
    vm.heap.collect_minor(&mut vm.roots).unwrap();
    vm.sync_state_from_heap();
    let live_old = vm.root_at(r_old).as_ptr().unwrap();
    assert!(!vm.heap.is_nursery(live_old));

    let n_live = vm.alloc_gc(16).unwrap();
    assert!(vm.heap.is_nursery(n_live));
    unsafe {
        let b = vm.heap.ptr_to_raw(n_live) as *mut BoxedDoubleCell;
        (*b).header = CellHeader::new(CellKind::BoxedDouble, 0, 0, 0);
        (*b).value = 13.75;
        let p = vm.heap.ptr_to_raw(live_old) as *mut ObjectCell;
        let slots = (p as *mut u8).add(16) as *mut SmallValue;
        *slots.add(0) = SmallValue::from_boxed_double(n_live);
    }
    while cap.saturating_sub(vm.heap.charged_bytes()) >= 512 {
        let pad_bytes = 240;
        let pad = vm.heap.try_alloc_nursery(string_inline_size(pad_bytes)).unwrap();
        unsafe {
            let s = vm.heap.ptr_to_raw(pad) as *mut StringInlineCell;
            (*s).header = CellHeader::new(CellKind::StringInline, 0, 0, pad_bytes as u32);
            (*s).hash = 0;
            (*s).byte_len = pad_bytes as u32;
        }
    }
    vm.sync_state_from_heap();

    vm.heap.write_barrier_ptr(live_old, n_live);
    assert!(vm.heap.remembered_overflow);

    let majors_before = vm.heap.major_gcs;
    let _ = vm.pack_small_value(Value::from_f64(1.5)).unwrap();
    assert_eq!(
        vm.heap.major_gcs,
        majors_before + 1,
        "pack_small_value must escalate remembered_overflow to major GC"
    );
    assert!(!vm.heap.remembered_overflow);
    vm.pop_roots(r_old);
}

#[test]
fn pass11_object_assign_array_typed_array_collections_and_boxed_string() {
    let src = r#"
        // 1. Array: non-enum skipped, own getter invoked once in order, sparse index not duplicated, late prop ignored
        const log = [];
        const a = [1, 2];
        Object.defineProperty(a, 0, { value: 10, enumerable: false });
        Object.defineProperty(a, 1, { enumerable: true, get() { log.push("get1"); return 42; } });
        Object.defineProperty(a, 2, { value: 99, enumerable: true, writable: false });
        const arrTgt = {
            set 0(v) { log.push("set0:" + v); },
            set 1(v) { log.push("set1:" + v); a.late = 7; },
            set 2(v) { log.push("set2:" + v); },
            set late(v) { log.push("setLate:" + v); },
        };
        Object.assign(arrTgt, a);

        // 2. TypedArray: mid-loop resize/detach skips OOB indices and ignores late props
        const ab = new ArrayBuffer(4, { maxByteLength: 8 });
        const ta = new Uint8Array(ab);
        ta[0] = 10; ta[1] = 20; ta[2] = 30;
        const taTgt = {
            set 0(v) { ab.resize(1); ta.late = 9; }
        };
        Object.assign(taTgt, ta);

        // 3. Map / Set / WeakMap / WeakSet / WeakRef own props
        const sym = Symbol("k");
        const m = new Map(); m.foo = 42; m[sym] = "ms";
        const s = new Set(); s.bar = 99;
        const wm = new WeakMap(); wm.baz = 7;
        const wr = new WeakRef({}); wr.tag = "wr";
        const fromM = Object.assign({}, m);
        const fromS = Object.assign({}, s);
        const fromWm = Object.assign({}, wm);
        const fromWr = Object.assign({}, wr);

        // 4. Boxed String copies virtual indices + own props
        const bs = new String("hi");
        bs.extra = 5;
        const fromBs = Object.assign({}, bs);

        globalThis.__out = JSON.stringify({
            log,
            taHas1: "1" in taTgt,
            taHasLate: "late" in taTgt,
            mFoo: fromM.foo,
            mSym: fromM[sym],
            sBar: fromS.bar,
            wmBaz: fromWm.baz,
            wrTag: fromWr.tag,
            bs0: fromBs[0],
            bs1: fromBs[1],
            bsExtra: fromBs.extra,
        });
    "#;
    let expected = r#"{"log":["get1","set1:42","set2:99"],"taHas1":false,"taHasLate":false,"mFoo":42,"mSym":"ms","sBar":99,"wmBaz":7,"wrTag":"wr","bs0":"h","bs1":"i","bsExtra":5}"#;
    for gc_stress in [false, true] {
        assert_eq!(run_js(src, gc_stress), expected, "gc_stress={gc_stress}");
    }
}

#[test]
fn pass11_json_stringify_sparse_array_no_atom_leak_or_corruption() {
    // 1. Fresh 4 MiB VM: JSON.stringify(new Array(40000)) must not OOM or leak 40,000 atoms.
    let src1 = r#"
        const s = JSON.stringify(new Array(40000));
        globalThis.__out = String(s.length) + ":" + s.startsWith("[null,null,") + ":" + s.endsWith(",null,null]");
    "#;
    let ibc1 = compile_source(src1, &CompileOptions::default()).unwrap();
    let mut vm1 = Vm::new(VmConfig {
        lockdown: false,
        max_heap_bytes: 4 * 1024 * 1024,
        ..Default::default()
    })
    .unwrap();
    let atoms_before = vm1.roots.atoms.cells.len();
    vm1.run_module(ibc1).unwrap();
    let a = vm1.roots.atoms.intern("__out");
    let g = Value::from_object(vm1.roots.intrinsics.global_obj);
    let v1 = ibex_vm::object::get_prop_by_atom(&mut vm1, g, a);
    let out1 = vm1.format_value(v1);
    assert_eq!(out1, "200001:true:true");
    assert!(
        vm1.roots.atoms.cells.len() - atoms_before < 100,
        "sparse JSON.stringify leaked {} atoms",
        vm1.roots.atoms.cells.len() - atoms_before
    );

    // 2. Inherited prototype element on sparse array still works (both compact & pretty).
    let src2 = r#"
        Array.prototype[1] = "proto1";
        const a = new Array(3);
        a[0] = 7;
        const c = JSON.stringify(a);
        const p = JSON.stringify(a, null, 2).replace(/\s+/g, "");
        delete Array.prototype[1];
        globalThis.__out = c + "|" + p;
    "#;
    assert_eq!(run_js(src2, false), r#"[7,"proto1",null]|[7,"proto1",null]"#);

    // 3. Even when AtomTable is nearly at capacity, ordinary sparse arrays must neither
    // OOM nor silently alias atom 0 ("length"), and non-ordinary sparse chains must OOM
    // cleanly rather than returning "[2500,2500,...]".
    let src3 = r#"
        const s = JSON.stringify(new Array(2500));
        globalThis.__out = String(s.includes("2500")) + ":" + s.startsWith("[null,") + ":" + s.endsWith(",null]");
    "#;
    let ibc3 = compile_source(src3, &CompileOptions::default()).unwrap();
    let mut vm3 = Vm::new(VmConfig {
        lockdown: false,
        max_heap_bytes: 4 * 1024 * 1024,
        ..Default::default()
    })
    .unwrap();
    let _ = vm3.roots.atoms.intern("__out");
    let mut k = 0usize;
    while vm3.heap.max_heap_bytes.saturating_sub(vm3.heap.charged_bytes()) > 256 * 1024 {
        let name = format!("fill_k_{k}");
        if vm3.try_intern_atom(&name).is_err() {
            break;
        }
        k += 1;
    }
    vm3.run_module(ibc3).unwrap();
    let a3 = vm3.roots.atoms.intern("__out");
    let g3 = Value::from_object(vm3.roots.intrinsics.global_obj);
    let v3 = ibex_vm::object::get_prop_by_atom(&mut vm3, g3, a3);
    let out3 = vm3.format_value(v3);
    assert_eq!(out3, "false:true:true");

    // 4. Non-ordinary prototype chain when AtomTable hits OOM must fail cleanly (never alias atom 0).
    let src4 = r#"
        const custom = Object.create(Array.prototype);
        const a = new Array(2000);
        Object.setPrototypeOf(a, custom);
        globalThis.__out = JSON.stringify(a);
    "#;
    let ibc4 = compile_source(src4, &CompileOptions::default()).unwrap();
    let mut vm4 = Vm::new(VmConfig {
        lockdown: false,
        max_heap_bytes: 2 * 1024 * 1024,
        ..Default::default()
    })
    .unwrap();
    let mut k4 = 0usize;
    while vm4.heap.max_heap_bytes.saturating_sub(vm4.heap.charged_bytes()) > 128 * 1024 {
        let name = format!("sat_{k4}");
        if vm4.try_intern_atom(&name).is_err() {
            break;
        }
        k4 += 1;
    }
    match vm4.run_module(ibc4) {
        Err(VmError::OutOfMemory) => {}
        Ok(_) => {
            let a4 = vm4.roots.atoms.intern("__out");
            let g4 = Value::from_object(vm4.roots.intrinsics.global_obj);
            let v4 = ibex_vm::object::get_prop_by_atom(&mut vm4, g4, a4);
            let out4 = vm4.format_value(v4);
            assert!(
                !out4.contains("2000"),
                "atom-0 length corruption detected in JSON output"
            );
        }
        Err(other) => panic!("expected OutOfMemory or clean JSON without length aliasing, got {other:?}"),
    }
}

#[test]
fn pass11_snapshot_rejects_oversized_template_cache_and_zero_module_mid0() {
    fn recompute_checksum(bytes: &mut [u8]) {
        let h = ibex_vm::snapshot::snapshot_checksum(&bytes[16..]);
        bytes[8..16].copy_from_slice(&h.to_le_bytes());
    }

    // 1. Snapshot with 1 module: append oversized 2 MiB template_cache key -> rejected under 512 KiB cap.
    let ibc = compile_source("globalThis.arr = [];", &CompileOptions::default()).unwrap();
    let mut vm = Vm::new(VmConfig {
        lockdown: false,
        ..Default::default()
    })
    .unwrap();
    vm.run_module(ibc).unwrap();
    let a = vm.roots.atoms.intern("arr");
    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let arr_val = ibex_vm::object::get_prop_by_atom(&mut vm, g, a);
    let mut snap = vm.save_snapshot().expect("save");
    // Last 4 bytes of valid snapshot are `tc_len = 0u32`.
    let n = snap.len();
    assert_eq!(&snap[n - 4..], &0u32.to_le_bytes());
    snap.truncate(n - 4);
    snap.extend_from_slice(&1u32.to_le_bytes()); // tc_len = 1
    snap.extend_from_slice(&0u32.to_le_bytes()); // mid = 0
    let huge = vec![b'x'; 2 * 1024 * 1024];
    snap.extend_from_slice(&(huge.len() as u32).to_le_bytes());
    snap.extend_from_slice(&huge);
    snap.extend_from_slice(&arr_val.raw().to_le_bytes());
    recompute_checksum(&mut snap);
    let err = Vm::from_snapshot(&snap, 512 * 1024)
        .err()
        .expect("oversized template_cache must fail");
    assert!(matches!(err, VmError::OutOfMemory), "expected OutOfMemory, got {err:?}");

    // 2. Zero-module snapshot: forged template_cache entry with mid = 0 must be rejected.
    let mut empty_vm = Vm::new(VmConfig {
        lockdown: false,
        ..Default::default()
    })
    .unwrap();
    let empty_arr = ibex_vm::object::alloc_array(
        &mut empty_vm,
        0,
        ibex_heap::ElementsKind::PackedDouble,
    )
    .unwrap();
    let g_e = Value::from_object(empty_vm.roots.intrinsics.global_obj);
    let a_e = empty_vm.roots.atoms.intern("e");
    ibex_vm::object::put_prop_with_ic(&mut empty_vm, g_e, a_e, Value::from_object(empty_arr), None)
        .unwrap();
    let mut snap0 = empty_vm.save_snapshot().expect("save0");
    let a_e2 = empty_vm.roots.atoms.intern("e");
    let g_e2 = Value::from_object(empty_vm.roots.intrinsics.global_obj);
    let arr_e_val = ibex_vm::object::get_prop_by_atom(&mut empty_vm, g_e2, a_e2);
    let n0 = snap0.len();
    assert_eq!(&snap0[n0 - 4..], &0u32.to_le_bytes());
    snap0.truncate(n0 - 4);
    snap0.extend_from_slice(&1u32.to_le_bytes()); // tc_len = 1
    snap0.extend_from_slice(&0u32.to_le_bytes()); // mid = 0 (out of bounds when saved_modules.is_empty())
    snap0.extend_from_slice(&4u32.to_le_bytes());
    snap0.extend_from_slice(b"site");
    snap0.extend_from_slice(&arr_e_val.raw().to_le_bytes());
    recompute_checksum(&mut snap0);
    let err0 = Vm::from_snapshot(&snap0, 64 * 1024 * 1024)
        .err()
        .expect("zero-module template_cache must be rejected");
    assert!(matches!(err0, VmError::Verify(_)), "expected Verify error, got {err0:?}");
}

#[cfg(feature = "intl")]
#[test]
fn pass11_intl_datetimeformat_uses_ecma402_tonumber() {
    let src = r#"
        const dtf = new Intl.DateTimeFormat("en-US", { timeZone: "UTC" });
        let forgedErr = "none";
        try {
            dtf.format(Object.create(new Date(0)));
        } catch (e) {
            forgedErr = e.name;
        }
        const d = new Date(0);
        d.valueOf = () => 86_400_000;
        const overridden = dtf.format(d);
        const objVal = dtf.format({ valueOf() { return 0; } });
        globalThis.__out = JSON.stringify({ forgedErr, overridden, objVal });
    "#;
    let out = run_js(src, false);
    assert_eq!(
        out,
        r#"{"forgedErr":"TypeError","overridden":"1/2/1970","objVal":"1/1/1970"}"#
    );
}
