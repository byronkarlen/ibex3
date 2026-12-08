//! Static library runtime (`libibex_aot_rt.a`) linked into standalone AOT binaries produced by `ibex3c --aot`.
//!
//! Anchors `ibex_aot_main` and all `ibex_slow_*` / `ibex_aot_dispatch_interpreted` symbols
//! so LTO preserves every C-ABI entry point required by generated AOT C11 modules.
//!
//! @ref LLP 0004#settled-decisions-post-blind-panel — standalone AOT staticlib runtime

use ibex_vm::abi::IbexAotFn;
use ibex_vm::subsystems::{
    CollectionsHooks, DateHooks, JsonHooks, PromiseHooks, RegExpHooks, SubsystemHooks,
    TypedArrayHooks, UriCloneHooks,
};
use ibex_vm::subsystems_init::{
    COLLECTIONS_HOOKS, DATE_HOOKS, JSON_HOOKS, PROMISE_HOOKS, REGEXP_HOOKS, TYPED_ARRAY_HOOKS,
    URI_CLONE_HOOKS,
};
use ibex_vm::{aot_rt, compact_slow, slow};

/// Full-ES2024 entry point (exported without `#[used]` so `ld -dead_strip` drops it when a
/// `--aot-size` binary links `ibex_aot_main_trimmed` instead).
#[unsafe(no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn ibex_aot_main(
    ibc_ptr: *const u8,
    ibc_len: usize,
    expected_hash: u64,
    abi_version: u32,
    fns_ptr: *const Option<IbexAotFn>,
    num_fns: usize,
) -> i32 {
    unsafe { aot_rt::ibex_aot_main(ibc_ptr, ibc_len, expected_hash, abi_version, fns_ptr, num_fns) }
}

/// Trimmed entry point accepting a C-ABI [`SubsystemHooks`] table for link-time dead-stripping.
#[unsafe(no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn ibex_aot_main_trimmed(
    ibc_ptr: *const u8,
    ibc_len: usize,
    expected_hash: u64,
    abi_version: u32,
    fns_ptr: *const Option<IbexAotFn>,
    num_fns: usize,
    hooks_ptr: *const SubsystemHooks,
) -> i32 {
    unsafe {
        aot_rt::ibex_aot_main_trimmed(
            ibc_ptr,
            ibc_len,
            expected_hash,
            abi_version,
            fns_ptr,
            num_fns,
            hooks_ptr,
        )
    }
}

/// Link-time optional subsystem hook accessors (exported without `#[used]` so unreferenced
/// subsystems and their entire transitive call graphs are dropped by `ld -dead_strip`).
#[unsafe(no_mangle)]
pub extern "C" fn ibex_subsys_json() -> *const JsonHooks {
    &JSON_HOOKS
}

#[unsafe(no_mangle)]
pub extern "C" fn ibex_subsys_date() -> *const DateHooks {
    &DATE_HOOKS
}

#[unsafe(no_mangle)]
pub extern "C" fn ibex_subsys_regexp() -> *const RegExpHooks {
    &REGEXP_HOOKS
}

#[unsafe(no_mangle)]
pub extern "C" fn ibex_subsys_typed_array() -> *const TypedArrayHooks {
    &TYPED_ARRAY_HOOKS
}

#[unsafe(no_mangle)]
pub extern "C" fn ibex_subsys_collections() -> *const CollectionsHooks {
    &COLLECTIONS_HOOKS
}

#[unsafe(no_mangle)]
pub extern "C" fn ibex_subsys_promise() -> *const PromiseHooks {
    &PROMISE_HOOKS
}

#[unsafe(no_mangle)]
pub extern "C" fn ibex_subsys_uri_clone() -> *const UriCloneHooks {
    &URI_CLONE_HOOKS
}

unsafe extern "C" {
    fn ibex_rt_instanceof_fast();
}

#[repr(transparent)]
struct Anchor(*const ());
unsafe impl Sync for Anchor {}

#[used]
#[allow(dead_code)]
static AOT_EXPORT_ANCHORS: &[Anchor] = &[
    Anchor(slow::ibex_slow_write_barrier as *const ()),
    Anchor(slow::ibex_slow_budget as *const ()),
    Anchor(slow::ibex_slow_load_str as *const ()),
    Anchor(slow::ibex_slow_add as *const ()),
    Anchor(slow::ibex_slow_num_binop as *const ()),
    Anchor(slow::ibex_slow_num_unop as *const ()),
    Anchor(slow::ibex_slow_to_number as *const ()),
    Anchor(slow::ibex_slow_to_bool as *const ()),
    Anchor(slow::ibex_slow_strict_eq as *const ()),
    Anchor(slow::ibex_slow_abstract_eq as *const ()),
    Anchor(slow::ibex_slow_lt as *const ()),
    Anchor(slow::ibex_slow_le as *const ()),
    Anchor(slow::ibex_slow_typeof as *const ()),
    Anchor(slow::ibex_slow_instanceof as *const ()),
    Anchor(slow::ibex_slow_in as *const ()),
    Anchor(slow::ibex_slow_new_object as *const ()),
    Anchor(slow::ibex_slow_new_object_proto as *const ()),
    Anchor(slow::ibex_slow_new_object_buf as *const ()),
    Anchor(slow::ibex_slow_new_array as *const ()),
    Anchor(slow::ibex_slow_new_array_buf as *const ()),
    Anchor(slow::ibex_slow_array_push as *const ()),
    Anchor(slow::ibex_slow_get_length as *const ()),
    Anchor(slow::ibex_slow_get_by_id as *const ()),
    Anchor(slow::ibex_slow_put_by_id as *const ()),
    Anchor(slow::ibex_slow_put_own_slot as *const ()),
    Anchor(slow::ibex_slow_get_by_val as *const ()),
    Anchor(slow::ibex_slow_put_by_val as *const ()),
    Anchor(slow::ibex_slow_delete_by_id as *const ()),
    Anchor(slow::ibex_slow_delete_by_val as *const ()),
    Anchor(slow::ibex_slow_new_closure as *const ()),
    Anchor(slow::ibex_slow_new_closure1 as *const ()),
    Anchor(slow::ibex_slow_get_prop_for_call as *const ()),
    Anchor(slow::ibex_slow_new_cell as *const ()),
    Anchor(slow::ibex_slow_store_cell as *const ()),
    Anchor(slow::ibex_slow_box_double as *const ()),
    Anchor(slow::ibex_slow_verify_fn as *const ()),
    Anchor(slow::ibex_slow_call_native as *const ()),
    Anchor(slow::ibex_slow_construct as *const ()),
    Anchor(slow::ibex_slow_call_builtin as *const ()),
    Anchor(slow::ibex_slow_throw as *const ()),
    Anchor(compact_slow::ibex_slow_throw_error as *const ()),
    Anchor(compact_slow::ibex_slow_require_object as *const ()),
    Anchor(compact_slow::ibex_slow_iter_open as *const ()),
    Anchor(compact_slow::ibex_slow_iter_next as *const ()),
    Anchor(compact_slow::ibex_slow_iter_close as *const ()),
    Anchor(compact_slow::ibex_slow_define_own as *const ()),
    Anchor(slow::ibex_slow_find_handler_in_frame as *const ()),
    Anchor(slow::ibex_slow_stack_overflow as *const ()),
    Anchor(slow::ibex_aot_dispatch_interpreted as *const ()),
    Anchor(ibex_rt_instanceof_fast as *const ()),
];
