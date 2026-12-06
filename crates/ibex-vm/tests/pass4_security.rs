//! Pass 4 security regression tests covering:
//! 1. `object_fast.rs` template-space write barriers under minor GC (`Object.assign` on template targets)
//! 2. `object_fast.rs` non-writable `Object.prototype` properties respected when `lockdown: false`
//! 3. `shape.rs` `ShapeEnumCache` aux-byte charging against `max_heap_bytes` (O(N²) host-RAM DoS)
//! 4. `dispatch_coll.c` & `iter_ops.rs` Map/Set deleted-tombstone iterator DoS fuel metering
//! 5. Uncatchable `BudgetExceeded` propagation across `eval()` hooks

use ibex_compile::{CompileOptions, compile_source};
use ibex_value::Value;
use ibex_vm::{Vm, VmConfig, VmError};

fn compile(src: &str) -> Vec<u8> {
    compile_source(src, &CompileOptions::default()).expect("compile failed")
}

#[test]
fn object_assign_template_target_write_barrier_survives_minor_gc() {
    // Allocate a mutable `ObjectCell` directly in the template region `[8, template_ptr)` below
    // `nursery_start`. `Object.assign(tplObj, src)` exercises both existing-slot overwrites
    // and transition/overflow writes on a template-space container holding fresh nursery values.
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let empty_shape = vm.state.empty_shape_id;
    let obj_proto = vm.roots.intrinsics.object_proto;
    let tpl_ptr = vm
        .heap
        .alloc_template(ibex_heap::object_size(4))
        .expect("template alloc failed");
    unsafe {
        let raw = vm.heap.ptr_to_raw(tpl_ptr);
        let cell = raw as *mut ibex_heap::ObjectCell;
        (*cell).header = ibex_heap::CellHeader::new(ibex_heap::CellKind::Object, 0, 4, empty_shape);
        (*cell).proto = obj_proto;
        (*cell).overflow = ibex_value::HeapPtr32::NULL;
        let slots = raw.add(core::mem::size_of::<ibex_heap::ObjectCell>()) as *mut ibex_value::SmallValue;
        for i in 0..4 {
            *slots.add(i) = ibex_value::SmallValue::UNDEFINED;
        }
    }
    assert!(
        !vm.heap.is_nursery(tpl_ptr) && tpl_ptr.raw() < vm.heap.nursery_start,
        "expected tplObj in template region below nursery_start (raw={}, nursery_start={})",
        tpl_ptr.raw(),
        vm.heap.nursery_start
    );
    vm.set_global("tplObj", Value::from_object(tpl_ptr)).unwrap();

    let assign_and_gc = compile(
        r#"
        const src = {
            wb_a: { tag: "nursery_a" },
            wb_b: { tag: "nursery_b" },
            wb_c: { tag: "nursery_c" },
            wb_d: { tag: "nursery_d" },
            wb_e: { tag: "nursery_e" },
            wb_f: { tag: "nursery_f" },
            wb_g: { tag: "nursery_g" },
            wb_h: { tag: "nursery_h" },
        };
        Object.assign(globalThis.tplObj, src);
        // Second assign overwrites existing inline + overflow slots on the template container.
        Object.assign(globalThis.tplObj, {
            wb_a: { tag: "nursery_a2" },
            wb_h: { tag: "nursery_h2" },
        });
        // Churn nursery garbage to force multiple minor collections.
        let sink = 0;
        for (let i = 0; i < 6000; i++) {
            const tmp = { x: i, s: "g" + i };
            sink += tmp.x;
        }
        const o = globalThis.tplObj;
        globalThis.__wb_ok =
            o.wb_a.tag === "nursery_a2" &&
            o.wb_b.tag === "nursery_b" &&
            o.wb_c.tag === "nursery_c" &&
            o.wb_d.tag === "nursery_d" &&
            o.wb_e.tag === "nursery_e" &&
            o.wb_f.tag === "nursery_f" &&
            o.wb_g.tag === "nursery_g" &&
            o.wb_h.tag === "nursery_h2" &&
            sink > 0;
        "#,
    );
    vm.run_module(assign_and_gc).unwrap();
    assert_eq!(vm.get_global("__wb_ok"), Value::TRUE);
}

#[test]
fn object_assign_respects_non_writable_object_prototype_without_lockdown() {
    let mut vm = Vm::new(VmConfig {
        lockdown: false,
        ..VmConfig::default()
    })
    .unwrap();
    let ibc = compile(
        r#"
        Object.defineProperty(Object.prototype, "roKey", {
            value: 1,
            writable: false,
            enumerable: false,
            configurable: true,
        });
        let errName = "NO_THROW";
        try {
            Object.assign({}, { roKey: 2 });
        } catch (e) {
            errName = e.name;
        }
        delete Object.prototype.roKey;
        globalThis.__assign_ro_err = errName;
        "#,
    );
    vm.run_module(ibc).unwrap();
    let val = vm.get_global("__assign_ro_err");
    let got = vm.format_value(val);
    assert_eq!(
        got, "TypeError",
        "Object.assign must not bypass non-writable Object.prototype properties"
    );
}

#[test]
fn shape_enum_cache_charged_to_max_heap_bytes() {
    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 4 * 1024 * 1024,
        fuel_budget: 20_000_000,
        ..VmConfig::default()
    })
    .unwrap();
    // Stay below `DICT_PROPERTY_THRESHOLD` (64) per object while branching unique shape chains
    // and calling `Object.keys(o)` on each step, exercising `ShapeEnumCache` aux-byte charging.
    let ibc = compile(
        r#"
        let total = 0;
        for (let g = 0; g < 600; g++) {
            const o = {};
            for (let k = 0; k < 48; k++) {
                o["p_" + g + "_" + k] = k;
                total += Object.keys(o).length;
            }
        }
        globalThis.__total = total;
        "#,
    );
    let err = vm.run_module(ibc).unwrap_err();
    assert!(
        matches!(err, VmError::OutOfMemory),
        "expected OutOfMemory from ShapeEnumCache aux-byte cap, got {err:?}"
    );
}

#[test]
fn map_and_set_tombstone_iterator_dos_respects_fuel_budget() {
    for kind in ["Map", "Set"] {
        let mut vm = Vm::new(VmConfig {
            fuel_budget: 50_000_000,
            ..VmConfig::default()
        })
        .unwrap();
        let setup_src = if kind == "Map" {
            r#"
            const col = new Map();
            for (let i = 0; i < 4000; i++) col.set(i, i);
            for (let i = 0; i < 3999; i++) col.delete(i);
            globalThis.__col = col;
            "#
        } else {
            r#"
            const col = new Set();
            for (let i = 0; i < 4000; i++) col.add(i);
            for (let i = 0; i < 3999; i++) col.delete(i);
            globalThis.__col = col;
            "#
        };
        vm.run_module(compile(setup_src)).unwrap();

        // Now tighten fuel budget so scanning 3,999 tombstones × 500 iterations (~2M skips)
        // MUST exhaust fuel deterministically instead of bypassing fuel inside C/Rust!
        vm.set_fuel_budget(25_000);
        let attack = compile(
            r#"
            const col = globalThis.__col;
            let last = 0;
            for (let i = 0; i < 500; i++) {
                last = col.values().next().value;
            }
            globalThis.__last = last;
            "#,
        );
        let err = vm.run_module(attack).unwrap_err();
        assert!(
            matches!(err, VmError::BudgetExceeded),
            "{kind} tombstone iterator DoS must hit BudgetExceeded, got {err:?}"
        );
    }
}

#[test]
fn eval_budget_exceeded_cannot_be_swallowed_by_try_catch() {
    let mut vm = Vm::new(VmConfig {
        allow_eval: true,
        fuel_budget: 5_000,
        ..VmConfig::default()
    })
    .unwrap();
    vm.eval_compiler = Some(Box::new(|vm, src| {
        let ibc = compile_source(src, &CompileOptions::default())
            .map_err(|e| vm.make_syntax_error(&e.to_string()))?;
        vm.run_module(ibc).map_err(|e| match e {
            VmError::Thrown(_) => vm.roots.pending_exception,
            VmError::BudgetExceeded => {
                vm.state.status = ibex_vm::abi::DISPATCH_BUDGET;
                Value::UNDEFINED
            }
            VmError::OutOfMemory => {
                vm.state.status = ibex_vm::abi::DISPATCH_OOM;
                Value::UNDEFINED
            }
            other => vm.make_type_error(&other.to_string()),
        })
    }));
    let ibc = compile(
        r#"
        globalThis.__caught = false;
        try {
            eval("while (true) {}");
        } catch (e) {
            globalThis.__caught = true;
        }
        "#,
    );
    let err = vm.run_module(ibc).unwrap_err();
    assert!(
        matches!(err, VmError::BudgetExceeded),
        "expected uncatchable BudgetExceeded from eval(), got {err:?}"
    );
    assert_eq!(vm.get_global("__caught"), Value::FALSE);
}
