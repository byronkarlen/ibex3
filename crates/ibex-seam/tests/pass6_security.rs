//! Pass 6 security regression tests for `ibex-seam`:
//! 1. `SlabPublishCache::publish_js_array` enforces `max_bytes` BEFORE preallocation so sparse
//!    `new Array(0xffffffff)` or huge `{ length: 1e9 }` returns `SlabError::BudgetExceeded`
//!    without host OOM abort or `usize` overflow.
//! 2. `read_dynamic_value` rejects cycles, excessive depth, sparse arrays, and exponential DAGs.
//! 3. `serde_bridge::from_js_with_limits` rejects oversized non-ASCII strings BEFORE allocating
//!    the UTF-8 `String` on the host heap.

use ibex_compile::{CompileOptions, compile_source};
use ibex_seam::{
    RowIdentityMode, SlabError, SlabFieldKind, SlabPublishCache, StringOffsetMode, TypedSlabSchema,
    read_dynamic_value,
};
use ibex_vm::{Vm, VmConfig};

fn eval_js(vm: &mut Vm, body: &str) -> ibex_value::Value {
    let wrapped = format!("globalThis.__p6 = (function() {{ {body} }})();");
    let ibc = compile_source(&wrapped, &CompileOptions::default()).expect("compile failed");
    vm.run_module(ibc).expect("run failed");
    let a = vm.roots.atoms.intern("__p6");
    let g = ibex_value::Value::from_object(vm.roots.intrinsics.global_obj);
    ibex_vm::object::get_prop_by_atom(vm, g, a)
}

#[test]
fn slab_publish_rejects_sparse_and_huge_array_like_before_prealloc() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let schema =
        TypedSlabSchema::new(1, vec![("x".into(), SlabFieldKind::F64, false)]).unwrap();
    let reg = schema.register_in_vm(&mut vm).unwrap();
    let mut cache = SlabPublishCache::new(1);

    let sparse = eval_js(&mut vm, "return new Array(0xffffffff);");
    let err = cache
        .publish_js_array(
            &mut vm,
            &reg,
            sparse,
            None,
            StringOffsetMode::Utf8Bytes,
            RowIdentityMode::FrozenOnly,
            64 * 1024,
        )
        .unwrap_err();
    assert!(
        matches!(err, SlabError::BudgetExceeded { limit: 65536, .. }),
        "expected BudgetExceeded for sparse array, got {err:?}"
    );

    let array_like = eval_js(&mut vm, "return { length: 1000000000 };");
    let err2 = cache
        .publish_js_array(
            &mut vm,
            &reg,
            array_like,
            None,
            StringOffsetMode::Utf8Bytes,
            RowIdentityMode::FrozenOnly,
            64 * 1024,
        )
        .unwrap_err();
    assert!(
        matches!(err2, SlabError::BudgetExceeded { limit: 65536, .. }),
        "expected BudgetExceeded for huge array-like, got {err2:?}"
    );
}

#[test]
fn read_dynamic_value_rejects_cycles_depth_sparse_and_dag() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();

    let cyclic_arr = eval_js(&mut vm, "const a = []; a.push(a); return a;");
    assert!(read_dynamic_value(&vm, cyclic_arr).is_err());

    let cyclic_obj = eval_js(&mut vm, "const o = {}; o.self = o; return o;");
    assert!(read_dynamic_value(&vm, cyclic_obj).is_err());

    let sparse = eval_js(&mut vm, "return new Array(0xffffffff);");
    assert!(read_dynamic_value(&vm, sparse).is_err());

    let deep = eval_js(
        &mut vm,
        "let x = 1; for (let i = 0; i < 80; i++) x = [x]; return x;",
    );
    assert!(read_dynamic_value(&vm, deep).is_err());

    let dag = eval_js(
        &mut vm,
        "let x = 1; for (let i = 0; i < 24; i++) x = [x, x]; return x;",
    );
    assert!(read_dynamic_value(&vm, dag).is_err());
}

#[cfg(feature = "serde")]
#[test]
fn serde_from_js_rejects_oversized_non_ascii_string_within_budget() {
    use ibex_seam::serde_bridge::{SerdeLimits, from_js_with_limits};

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let utf16 = eval_js(&mut vm, "return 'é'.repeat(20000);");
    let limits = SerdeLimits {
        max_depth: 64,
        max_nodes: 1024,
        max_bytes: 256,
    };
    let res: Result<String, _> = from_js_with_limits(&vm, utf16, limits);
    assert!(res.is_err(), "oversized non-ASCII string must fail byte budget");
}
