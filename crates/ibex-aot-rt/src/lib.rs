//! Static library runtime (`libibex_aot_rt.a`) linked into standalone AOT binaries produced by `ibex3c --aot`.
//!
//! Anchors `ibex_aot_main` and all `ibex_slow_*` / `ibex_aot_dispatch_interpreted` symbols
//! so LTO preserves every C-ABI entry point required by generated AOT C11 modules.
//!
//! @ref LLP 0004#settled-decisions-post-blind-panel — standalone AOT staticlib runtime

use ibex_vm::{aot_rt, slow};

unsafe extern "C" {
    fn ibex_rt_mega_get();
    fn ibex_rt_mega_get_own();
    fn ibex_rt_mega_put();
    fn ibex_rt_by_val_get();
    fn ibex_rt_by_val_put();
    fn ibex_rt_by_val_has_own();
    fn ibex_rt_sym_val_get();
    fn ibex_rt_sym_val_put();
    fn ibex_rt_obj_get_length();
    fn ibex_rt_str_concat_fast();
    fn ibex_rt_define_own_by_id();
    fn ibex_aot_dispatch_interpreted_c();
    fn ibex_aot_try_fn_call_fast();
    fn ibex_rt_instanceof_fast();
    fn ibex_try_call_coll_fast();
    fn ibex_try_private_brand_get();
    fn ibex_try_shape_keys_alloc();
}

#[repr(transparent)]
struct Anchor(*const ());
unsafe impl Sync for Anchor {}

#[used]
#[allow(dead_code)]
static AOT_EXPORT_ANCHORS: &[Anchor] = &[
    Anchor(aot_rt::ibex_aot_main as *const ()),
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
    Anchor(slow::ibex_slow_find_handler_in_frame as *const ()),
    Anchor(slow::ibex_slow_stack_overflow as *const ()),
    Anchor(slow::ibex_aot_dispatch_interpreted as *const ()),
    Anchor(ibex_rt_mega_get as *const ()),
    Anchor(ibex_rt_mega_get_own as *const ()),
    Anchor(ibex_rt_mega_put as *const ()),
    Anchor(ibex_rt_by_val_get as *const ()),
    Anchor(ibex_rt_by_val_put as *const ()),
    Anchor(ibex_rt_by_val_has_own as *const ()),
    Anchor(ibex_rt_sym_val_get as *const ()),
    Anchor(ibex_rt_sym_val_put as *const ()),
    Anchor(ibex_rt_obj_get_length as *const ()),
    Anchor(ibex_rt_str_concat_fast as *const ()),
    Anchor(ibex_rt_define_own_by_id as *const ()),
    Anchor(ibex_aot_dispatch_interpreted_c as *const ()),
    Anchor(ibex_aot_try_fn_call_fast as *const ()),
    Anchor(ibex_rt_instanceof_fast as *const ()),
    Anchor(ibex_try_call_coll_fast as *const ()),
    Anchor(ibex_try_private_brand_get as *const ()),
    Anchor(ibex_try_shape_keys_alloc as *const ()),
    Anchor(ibex_vm::ic_cache::ibex_slow_define_own_by_id as *const ()),
];
