//! Opt-in zero-policy pure-Rust Web Core primitives for `ibex-vm` (`+web-core`).
//!
//! Installs `DOMException`, `TextEncoder`, `TextDecoder`, `atob`, `btoa`, `URL`,
//! `URLSearchParams`, `AbortController`, and `AbortSignal` onto a [`Vm`] via
//! `ibex-vm`'s external native dispatcher — adding **0 bytes** to `ibex-vm` / `ibex3`
//! when not linked.
//!
//! @ref LLP 0006.002#1-ota-safe-modular-linking-only-pay-for-what-you-use — opt-in ibex-web-core crate

pub mod abort;
pub mod dom_exception;
pub mod text_codec;
pub mod url_api;
pub mod url_parser;

pub use abort::{AbortHookId, is_signal_aborted, register_abort_hook, unregister_abort_hook};
pub use dom_exception::make_dom_exception;

use ibex_value::{HeapPtr32, Value};
use ibex_vm::descriptor::builtin_define_property;
use ibex_vm::object::{alloc_object_with_proto, put_own_prop_unchecked};
use ibex_vm::{Vm, VmError, alloc_external_native_fn, register_external_native};
use std::sync::OnceLock;

static WEB_CORE_MOD_ID: OnceLock<u16> = OnceLock::new();

fn web_core_mod_id() -> u16 {
    *WEB_CORE_MOD_ID.get_or_init(|| register_external_native(dispatch_web_core))
}

fn dispatch_web_core(vm: &mut Vm, this_val: Value, args: &[Value], op: u16) -> Result<Value, Value> {
    let mod_id = web_core_mod_id();
    match op {
        1..=19 => dom_exception::dispatch(vm, this_val, args, op),
        20..=39 => text_codec::dispatch(vm, this_val, args, op),
        40..=79 => url_api::dispatch(vm, this_val, args, op, mod_id),
        80..=99 => abort::dispatch(vm, this_val, args, op),
        _ => Ok(Value::UNDEFINED),
    }
}

pub(crate) fn def_val(vm: &mut Vm, target: HeapPtr32, name: &str, val: Value) -> Result<(), VmError> {
    let atom = vm.roots.atoms.intern(name);
    put_own_prop_unchecked(vm, target, atom, val).map_err(|_| VmError::OutOfMemory)
}

pub(crate) fn def_method(
    vm: &mut Vm,
    target: HeapPtr32,
    name: &str,
    mod_id: u16,
    op_id: u16,
) -> Result<(), VmError> {
    let saved = vm.push_root(Value::from_object(target));
    let fn_ptr = alloc_external_native_fn(vm, name, mod_id, op_id).map_err(|_| {
        vm.pop_roots(saved);
        VmError::OutOfMemory
    })?;
    let atom = vm.roots.atoms.intern(name);
    let t_live = vm.root_at(saved).as_ptr().unwrap();
    vm.pop_roots(saved);
    put_own_prop_unchecked(vm, t_live, atom, Value::from_object(fn_ptr))
        .map_err(|_| VmError::OutOfMemory)
}

pub(crate) fn def_accessor(
    vm: &mut Vm,
    target: HeapPtr32,
    name: &str,
    mod_id: u16,
    get_op: Option<u16>,
    set_op: Option<u16>,
) -> Result<(), VmError> {
    let saved = vm.push_root(Value::from_object(target));
    let getter = match get_op {
        Some(op) => {
            let p = alloc_external_native_fn(vm, &format!("get {name}"), mod_id, op).map_err(
                |_| {
                    vm.pop_roots(saved);
                    VmError::OutOfMemory
                },
            )?;
            Value::from_object(p)
        }
        None => Value::UNDEFINED,
    };
    let r_get = vm.push_root(getter);
    let setter = match set_op {
        Some(op) => {
            let p = alloc_external_native_fn(vm, &format!("set {name}"), mod_id, op).map_err(
                |_| {
                    vm.pop_roots(saved);
                    VmError::OutOfMemory
                },
            )?;
            Value::from_object(p)
        }
        None => Value::UNDEFINED,
    };
    let r_set = vm.push_root(setter);

    let op = vm.roots.intrinsics.object_proto;
    let desc = alloc_object_with_proto(vm, op, 4).map_err(|_| {
        vm.pop_roots(saved);
        VmError::OutOfMemory
    })?;
    let r_desc = vm.push_root(Value::from_object(desc));
    if get_op.is_some() {
        let a_get = vm.roots.atoms.intern("get");
        let g_live = vm.root_at(r_get);
        put_own_prop_unchecked(vm, vm.root_at(r_desc).as_ptr().unwrap(), a_get, g_live)
            .map_err(|_| {
                vm.pop_roots(saved);
                VmError::OutOfMemory
            })?;
    }
    if set_op.is_some() {
        let a_set = vm.roots.atoms.intern("set");
        let s_live = vm.root_at(r_set);
        put_own_prop_unchecked(vm, vm.root_at(r_desc).as_ptr().unwrap(), a_set, s_live)
            .map_err(|_| {
                vm.pop_roots(saved);
                VmError::OutOfMemory
            })?;
    }
    let a_enum = vm.roots.atoms.intern("enumerable");
    let a_conf = vm.roots.atoms.intern("configurable");
    let _ = put_own_prop_unchecked(vm, vm.root_at(r_desc).as_ptr().unwrap(), a_enum, Value::TRUE);
    let _ = put_own_prop_unchecked(vm, vm.root_at(r_desc).as_ptr().unwrap(), a_conf, Value::TRUE);
    let key_s = vm.alloc_ascii(name.as_bytes()).map_err(|_| {
        vm.pop_roots(saved);
        VmError::OutOfMemory
    })?;
    let t_live = vm.root_at(saved);
    let d_live = vm.root_at(r_desc);
    let _ = builtin_define_property(vm, t_live, Value::from_string(key_s), d_live);
    vm.pop_roots(saved);
    Ok(())
}

/// Install all zero-policy Web Core globals (`DOMException`, `TextEncoder`, `TextDecoder`,
/// `atob`, `btoa`, `URL`, `URLSearchParams`, `AbortController`, `AbortSignal`) onto `vm`.
pub fn install(vm: &mut Vm) -> Result<(), VmError> {
    let mod_id = web_core_mod_id();
    dom_exception::install_dom_exception(vm, mod_id)?;
    text_codec::install_text_codec(vm, mod_id)?;
    url_api::install_url_api(vm, mod_id)?;
    abort::install_abort_api(vm, mod_id)?;
    vm.sync_state_from_heap();
    Ok(())
}
