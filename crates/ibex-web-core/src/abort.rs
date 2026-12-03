//! WHATWG `AbortController` and `AbortSignal` with immediate Rust host cancellation hooks
//! (`register_abort_hook` / `unregister_abort_hook`) for Exact3 `ExactHttpHost` and `exact-fs`.
//!
//! @ref LLP 0006.002#2-unified-host-networking-exacthttphost--apple-urlsession — AbortController/AbortSignal host cancellation

use crate::dom_exception::make_dom_exception;
use crate::{def_accessor, def_method, def_val};
use ibex_heap::{CellHeader, CellKind, ElementsKind};
use ibex_value::Value;
use ibex_vm::array::{alloc_array, array_get, array_len, array_push, array_set, array_set_length};
use ibex_vm::collections::{SYM_TO_STRING_TAG, collect_iterable, symbol_to_prop_key};
use ibex_vm::object::{
    alloc_object_with_proto, get_prop_by_atom, get_prop_result, js_strict_eq,
    put_own_prop_unchecked, read_own_slot,
};
use ibex_vm::string::value_to_bool;
use ibex_vm::{Vm, VmError, alloc_external_native_fn};
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};

pub const OP_ABORT_CONTROLLER_CTOR: u16 = 80;
pub const OP_ABORT_CONTROLLER_SIGNAL: u16 = 81;
pub const OP_ABORT_CONTROLLER_ABORT: u16 = 82;
pub const OP_ABORT_SIGNAL_CTOR: u16 = 83;
pub const OP_ABORT_SIGNAL_ABORTED: u16 = 84;
pub const OP_ABORT_SIGNAL_REASON: u16 = 85;
pub const OP_ABORT_SIGNAL_GET_ONABORT: u16 = 86;
pub const OP_ABORT_SIGNAL_SET_ONABORT: u16 = 87;
pub const OP_ABORT_SIGNAL_THROW_IF_ABORTED: u16 = 88;
pub const OP_ABORT_SIGNAL_ADD_LISTENER: u16 = 89;
pub const OP_ABORT_SIGNAL_REMOVE_LISTENER: u16 = 90;
pub const OP_ABORT_SIGNAL_STATIC_ABORT: u16 = 91;
pub const OP_ABORT_SIGNAL_STATIC_ANY: u16 = 92;

const CTRL_SIGNAL_KEY: &str = "\0#ac_signal";
const SIG_ID_KEY: &str = "\0#as_id";
const SIG_ABORTED_KEY: &str = "\0#as_aborted";
const SIG_REASON_KEY: &str = "\0#as_reason";
const SIG_ONABORT_KEY: &str = "\0#as_onabort";
const SIG_LISTENERS_KEY: &str = "\0#as_listeners";
const SIG_ONCE_KEY: &str = "\0#as_once";
const SIG_DEPENDENTS_KEY: &str = "\0#as_dependents";

type AbortHookFn = Box<dyn FnOnce() + Send + 'static>;
type HookRegistryMap = HashMap<u64, Vec<(u64, AbortHookFn)>>;

/// Opaque registration handle returned by [`register_abort_hook`].
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct AbortHookId {
    signal_id: u64,
    hook_id: u64,
}

static NEXT_SIGNAL_ID: AtomicU64 = AtomicU64::new(1);
static NEXT_HOOK_ID: AtomicU64 = AtomicU64::new(1);

fn hook_registry() -> &'static Mutex<HookRegistryMap> {
    static REG: OnceLock<Mutex<HookRegistryMap>> = OnceLock::new();
    REG.get_or_init(|| Mutex::new(HashMap::new()))
}

fn fire_host_hooks(signal_id: u64) {
    let hooks = {
        let mut map = hook_registry().lock().unwrap();
        map.remove(&signal_id)
    };
    if let Some(list) = hooks {
        for (_, cb) in list {
            cb();
        }
    }
}

/// Register a Rust host cancellation callback on a JS `AbortSignal`.
///
/// If the signal is already aborted, `hook` is invoked immediately before returning.
/// Otherwise `hook` is invoked synchronously when `controller.abort()` (or any upstream
/// signal in `AbortSignal.any(...)`) fires. Call [`unregister_abort_hook`] when the
/// underlying host operation completes normally to avoid retaining stale hooks.
pub fn register_abort_hook(
    vm: &Vm,
    signal: Value,
    hook: AbortHookFn,
) -> Result<AbortHookId, VmError> {
    let signal_id = read_signal_id(vm, signal)
        .ok_or_else(|| VmError::Internal("register_abort_hook requires an AbortSignal".into()))?;
    let hook_id = NEXT_HOOK_ID.fetch_add(1, Ordering::Relaxed);
    if is_signal_aborted(vm, signal) {
        hook();
        return Ok(AbortHookId { signal_id, hook_id });
    }
    let mut map = hook_registry().lock().unwrap();
    map.entry(signal_id).or_default().push((hook_id, hook));
    Ok(AbortHookId { signal_id, hook_id })
}

/// Unregister a previously registered host abort hook (returns `true` if still pending).
pub fn unregister_abort_hook(id: AbortHookId) -> bool {
    let mut map = hook_registry().lock().unwrap();
    let Some(list) = map.get_mut(&id.signal_id) else {
        return false;
    };
    let prev = list.len();
    list.retain(|(hid, _)| *hid != id.hook_id);
    let removed = list.len() != prev;
    if list.is_empty() {
        map.remove(&id.signal_id);
    }
    removed
}

/// Returns `true` if `signal` is an `AbortSignal` that has already been aborted.
pub fn is_signal_aborted(vm: &Vm, signal: Value) -> bool {
    read_hidden_val(vm, signal, SIG_ABORTED_KEY)
        .and_then(|v| v.as_bool())
        .unwrap_or(false)
}

fn read_hidden_val(vm: &Vm, obj: Value, key: &str) -> Option<Value> {
    let ptr = obj.as_ptr().filter(|_| obj.is_object())?;
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) {
        return None;
    }
    let atom = vm.roots.atoms.lookup(key)?;
    let desc = vm.shapes.lookup(hdr.extra, atom)?;
    Some(read_own_slot(vm, ptr, desc.slot))
}

fn read_signal_id(vm: &Vm, signal: Value) -> Option<u64> {
    read_hidden_val(vm, signal, SIG_ID_KEY)
        .and_then(|v| v.as_f64())
        .map(|n| n as u64)
}

pub fn install_abort_api(vm: &mut Vm, mod_id: u16) -> Result<(), VmError> {
    let op = vm.roots.intrinsics.object_proto;
    let a_tag = vm.roots.atoms.intern(&symbol_to_prop_key(SYM_TO_STRING_TAG));

    // AbortSignal.prototype & AbortSignal
    let sig_proto = alloc_object_with_proto(vm, op, 12).map_err(|_| VmError::OutOfMemory)?;
    let r_sp = vm.push_root(Value::from_object(sig_proto));
    def_accessor(vm, vm.root_at(r_sp).as_ptr().unwrap(), "aborted", mod_id, Some(OP_ABORT_SIGNAL_ABORTED), None)?;
    def_accessor(vm, vm.root_at(r_sp).as_ptr().unwrap(), "reason", mod_id, Some(OP_ABORT_SIGNAL_REASON), None)?;
    def_accessor(
        vm,
        vm.root_at(r_sp).as_ptr().unwrap(),
        "onabort",
        mod_id,
        Some(OP_ABORT_SIGNAL_GET_ONABORT),
        Some(OP_ABORT_SIGNAL_SET_ONABORT),
    )?;
    def_method(vm, vm.root_at(r_sp).as_ptr().unwrap(), "throwIfAborted", mod_id, OP_ABORT_SIGNAL_THROW_IF_ABORTED)?;
    def_method(vm, vm.root_at(r_sp).as_ptr().unwrap(), "addEventListener", mod_id, OP_ABORT_SIGNAL_ADD_LISTENER)?;
    def_method(vm, vm.root_at(r_sp).as_ptr().unwrap(), "removeEventListener", mod_id, OP_ABORT_SIGNAL_REMOVE_LISTENER)?;
    let tag = vm.alloc_ascii(b"AbortSignal").map_err(|_| VmError::OutOfMemory)?;
    put_own_prop_unchecked(vm, vm.root_at(r_sp).as_ptr().unwrap(), a_tag, Value::from_string(tag))
        .map_err(|_| VmError::OutOfMemory)?;

    let sig_ctor = alloc_external_native_fn(vm, "AbortSignal", mod_id, OP_ABORT_SIGNAL_CTOR)
        .map_err(|_| VmError::OutOfMemory)?;
    let r_sc = vm.push_root(Value::from_object(sig_ctor));
    def_method(vm, vm.root_at(r_sc).as_ptr().unwrap(), "abort", mod_id, OP_ABORT_SIGNAL_STATIC_ABORT)?;
    def_method(vm, vm.root_at(r_sc).as_ptr().unwrap(), "any", mod_id, OP_ABORT_SIGNAL_STATIC_ANY)?;
    let pv = vm.root_at(r_sp);
    def_val(vm, vm.root_at(r_sc).as_ptr().unwrap(), "prototype", pv)?;
    let cv = vm.root_at(r_sc);
    def_val(vm, vm.root_at(r_sp).as_ptr().unwrap(), "constructor", cv)?;
    let cv = vm.root_at(r_sc);
    def_val(vm, vm.roots.intrinsics.global_obj, "AbortSignal", cv)?;

    // AbortController.prototype & AbortController
    let op = vm.roots.intrinsics.object_proto;
    let ctrl_proto = alloc_object_with_proto(vm, op, 6).map_err(|_| VmError::OutOfMemory)?;
    let r_cp = vm.push_root(Value::from_object(ctrl_proto));
    def_accessor(vm, vm.root_at(r_cp).as_ptr().unwrap(), "signal", mod_id, Some(OP_ABORT_CONTROLLER_SIGNAL), None)?;
    def_method(vm, vm.root_at(r_cp).as_ptr().unwrap(), "abort", mod_id, OP_ABORT_CONTROLLER_ABORT)?;
    let tag = vm.alloc_ascii(b"AbortController").map_err(|_| VmError::OutOfMemory)?;
    put_own_prop_unchecked(vm, vm.root_at(r_cp).as_ptr().unwrap(), a_tag, Value::from_string(tag))
        .map_err(|_| VmError::OutOfMemory)?;

    let ctrl_ctor = alloc_external_native_fn(vm, "AbortController", mod_id, OP_ABORT_CONTROLLER_CTOR)
        .map_err(|_| VmError::OutOfMemory)?;
    let r_cc = vm.push_root(Value::from_object(ctrl_ctor));
    let pv = vm.root_at(r_cp);
    def_val(vm, vm.root_at(r_cc).as_ptr().unwrap(), "prototype", pv)?;
    let cv = vm.root_at(r_cc);
    def_val(vm, vm.root_at(r_cp).as_ptr().unwrap(), "constructor", cv)?;
    let cv = vm.root_at(r_cc);
    def_val(vm, vm.roots.intrinsics.global_obj, "AbortController", cv)?;

    vm.pop_roots(r_sp);
    Ok(())
}

fn alloc_abort_signal(vm: &mut Vm, aborted: bool, reason: Value) -> Result<Value, Value> {
    let saved = vm.push_root(reason);
    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let a_as = vm.roots.atoms.intern("AbortSignal");
    let ctor = get_prop_by_atom(vm, g, a_as);
    let proto = if ctor.is_object() {
        get_prop_by_atom(vm, ctor, vm.wk.prototype)
            .as_ptr()
            .unwrap_or(vm.roots.intrinsics.object_proto)
    } else {
        vm.roots.intrinsics.object_proto
    };
    let obj = alloc_object_with_proto(vm, proto, 8).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let r_obj = vm.push_root(Value::from_object(obj));
    let listeners = alloc_array(vm, 4, ElementsKind::PackedValues).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let r_lis = vm.push_root(Value::from_object(listeners));
    let once_flags = alloc_array(vm, 4, ElementsKind::PackedValues).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let r_once = vm.push_root(Value::from_object(once_flags));
    let deps = alloc_array(vm, 4, ElementsKind::PackedValues).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let r_deps = vm.push_root(Value::from_object(deps));

    let id = NEXT_SIGNAL_ID.fetch_add(1, Ordering::Relaxed);
    let a_id = vm.roots.atoms.intern(SIG_ID_KEY);
    let a_aborted = vm.roots.atoms.intern(SIG_ABORTED_KEY);
    let a_reason = vm.roots.atoms.intern(SIG_REASON_KEY);
    let a_onabort = vm.roots.atoms.intern(SIG_ONABORT_KEY);
    let a_lis = vm.roots.atoms.intern(SIG_LISTENERS_KEY);
    let a_once = vm.roots.atoms.intern(SIG_ONCE_KEY);
    let a_deps = vm.roots.atoms.intern(SIG_DEPENDENTS_KEY);

    let p = vm.root_at(r_obj).as_ptr().unwrap();
    let _ = put_own_prop_unchecked(vm, p, a_id, Value::from_f64(id as f64));
    let p = vm.root_at(r_obj).as_ptr().unwrap();
    let _ = put_own_prop_unchecked(vm, p, a_aborted, Value::from_bool(aborted));
    let p = vm.root_at(r_obj).as_ptr().unwrap();
    let rv = vm.root_at(saved);
    let _ = put_own_prop_unchecked(vm, p, a_reason, rv);
    let p = vm.root_at(r_obj).as_ptr().unwrap();
    let _ = put_own_prop_unchecked(vm, p, a_onabort, Value::NULL);
    let p = vm.root_at(r_obj).as_ptr().unwrap();
    let lv = vm.root_at(r_lis);
    let _ = put_own_prop_unchecked(vm, p, a_lis, lv);
    let p = vm.root_at(r_obj).as_ptr().unwrap();
    let ov = vm.root_at(r_once);
    let _ = put_own_prop_unchecked(vm, p, a_once, ov);
    let p = vm.root_at(r_obj).as_ptr().unwrap();
    let dv = vm.root_at(r_deps);
    let _ = put_own_prop_unchecked(vm, p, a_deps, dv);

    let out = vm.root_at(r_obj);
    vm.pop_roots(saved);
    Ok(out)
}

fn default_abort_reason(vm: &mut Vm, reason_arg: Value) -> Result<Value, Value> {
    if !reason_arg.is_undefined() {
        return Ok(reason_arg);
    }
    make_dom_exception(vm, "This operation was aborted", "AbortError")
}

fn make_abort_event(vm: &mut Vm, target: Value) -> Result<Value, Value> {
    let saved = vm.push_root(target);
    let op = vm.roots.intrinsics.object_proto;
    let ev = alloc_object_with_proto(vm, op, 4).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let r_ev = vm.push_root(Value::from_object(ev));
    let s_abort = vm.alloc_ascii(b"abort").map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let a_type = vm.roots.atoms.intern("type");
    let a_target = vm.roots.atoms.intern("target");
    let a_current = vm.roots.atoms.intern("currentTarget");
    let _ = put_own_prop_unchecked(
        vm,
        vm.root_at(r_ev).as_ptr().unwrap(),
        a_type,
        Value::from_string(s_abort),
    );
    let t = vm.root_at(saved);
    let _ = put_own_prop_unchecked(vm, vm.root_at(r_ev).as_ptr().unwrap(), a_target, t);
    let t = vm.root_at(saved);
    let _ = put_own_prop_unchecked(vm, vm.root_at(r_ev).as_ptr().unwrap(), a_current, t);
    let out = vm.root_at(r_ev);
    vm.pop_roots(saved);
    Ok(out)
}

fn signal_abort_now(vm: &mut Vm, signal: Value, reason: Value) -> Result<(), Value> {
    if is_signal_aborted(vm, signal) {
        return Ok(());
    }
    let Some(sig_id) = read_signal_id(vm, signal) else {
        return Ok(());
    };
    let saved = vm.push_root(signal);
    let r_reason = vm.push_root(reason);

    let a_aborted = vm.roots.atoms.intern(SIG_ABORTED_KEY);
    let a_reason = vm.roots.atoms.intern(SIG_REASON_KEY);
    let p = vm.root_at(saved).as_ptr().unwrap();
    let _ = put_own_prop_unchecked(vm, p, a_aborted, Value::TRUE);
    let p = vm.root_at(saved).as_ptr().unwrap();
    let rv = vm.root_at(r_reason);
    let _ = put_own_prop_unchecked(vm, p, a_reason, rv);

    // 1. Fire Rust host hooks immediately so in-flight HTTP/FS ops cancel synchronously!
    fire_host_hooks(sig_id);

    // 2. Dispatch JS `onabort` + `addEventListener("abort", ...)` listeners
    let event = make_abort_event(vm, vm.root_at(saved)).inspect_err(|_| vm.pop_roots(saved))?;
    let r_ev = vm.push_root(event);

    if let Some(onabort) = read_hidden_val(vm, vm.root_at(saved), SIG_ONABORT_KEY)
        && ibex_vm::proxy::is_callable(vm, onabort)
    {
        let r_cb = vm.push_root(onabort);
        let recv = vm.root_at(saved);
        let ev = vm.root_at(r_ev);
        let res = vm.call_value(vm.root_at(r_cb), recv, &[ev]);
        vm.pop_roots(r_cb);
        res.inspect_err(|_| vm.pop_roots(saved))?;
    }

    if let Some(lis_v) = read_hidden_val(vm, vm.root_at(saved), SIG_LISTENERS_KEY)
        && let Some(lp) = lis_v.as_ptr().filter(|_| lis_v.is_object())
    {
        let once_v = read_hidden_val(vm, vm.root_at(saved), SIG_ONCE_KEY).unwrap_or(Value::UNDEFINED);
        let len = array_len(vm, lp);
        let snap_base = vm.roots.handles.len();
        let mut once_vec = Vec::with_capacity(len);
        for i in 0..len {
            let fn_v = array_get(vm, lp, i);
            vm.push_root(fn_v);
            let is_once = once_v
                .as_ptr()
                .filter(|_| once_v.is_object())
                .map(|op| array_get(vm, op, i).as_bool().unwrap_or(false))
                .unwrap_or(false);
            once_vec.push(is_once);
        }
        // Remove `{ once: true }` listeners before invoking
        if once_vec.iter().any(|&b| b) {
            let lp_live = read_hidden_val(vm, vm.root_at(saved), SIG_LISTENERS_KEY)
                .unwrap()
                .as_ptr()
                .unwrap();
            let op_live = read_hidden_val(vm, vm.root_at(saved), SIG_ONCE_KEY)
                .unwrap()
                .as_ptr()
                .unwrap();
            let mut keep_idx = 0usize;
            for (i, &is_once) in once_vec.iter().enumerate() {
                if !is_once {
                    let fn_v = vm.root_at(snap_base + i);
                    let _ = array_set(vm, lp_live, keep_idx, fn_v);
                    let _ = array_set(vm, op_live, keep_idx, Value::FALSE);
                    keep_idx += 1;
                }
            }
            array_set_length(vm, lp_live, keep_idx as u32);
            array_set_length(vm, op_live, keep_idx as u32);
        }
        for i in 0..len {
            let fn_v = vm.root_at(snap_base + i);
            if ibex_vm::proxy::is_callable(vm, fn_v) {
                let recv = vm.root_at(saved);
                let ev = vm.root_at(r_ev);
                vm.call_value(fn_v, recv, &[ev])
                    .inspect_err(|_| vm.pop_roots(saved))?;
            }
        }
        vm.pop_roots(snap_base);
    }

    // 3. Propagate abort to any dependent `AbortSignal.any(...)` signals
    if let Some(deps_v) = read_hidden_val(vm, vm.root_at(saved), SIG_DEPENDENTS_KEY)
        && let Some(dp) = deps_v.as_ptr().filter(|_| deps_v.is_object())
    {
        let len = array_len(vm, dp);
        let dep_base = vm.roots.handles.len();
        for i in 0..len {
            let d = array_get(vm, dp, i);
            vm.push_root(d);
        }
        for i in 0..len {
            let dep_sig = vm.root_at(dep_base + i);
            let r_val = vm.root_at(r_reason);
            signal_abort_now(vm, dep_sig, r_val).inspect_err(|_| vm.pop_roots(saved))?;
        }
        vm.pop_roots(dep_base);
    }

    vm.pop_roots(saved);
    Ok(())
}

fn require_signal(vm: &mut Vm, this_val: Value) -> Result<u64, Value> {
    read_signal_id(vm, this_val)
        .ok_or_else(|| vm.make_type_error("AbortSignal method called on incompatible receiver"))
}

pub fn dispatch(vm: &mut Vm, this_val: Value, args: &[Value], op: u16) -> Result<Value, Value> {
    match op {
        OP_ABORT_CONTROLLER_CTOR => {
            let signal = alloc_abort_signal(vm, false, Value::UNDEFINED)?;
            let r_sig = vm.push_root(signal);
            let g = Value::from_object(vm.roots.intrinsics.global_obj);
            let a_ac = vm.roots.atoms.intern("AbortController");
            let ctor = get_prop_by_atom(vm, g, a_ac);
            let proto = if ctor.is_object() {
                get_prop_by_atom(vm, ctor, vm.wk.prototype)
                    .as_ptr()
                    .unwrap_or(vm.roots.intrinsics.object_proto)
            } else {
                vm.roots.intrinsics.object_proto
            };
            let ctrl = alloc_object_with_proto(vm, proto, 2).map_err(|_| {
                vm.pop_roots(r_sig);
                vm.make_range_error("Out of memory")
            })?;
            let r_ctrl = vm.push_root(Value::from_object(ctrl));
            let a_sig = vm.roots.atoms.intern(CTRL_SIGNAL_KEY);
            let sig_live = vm.root_at(r_sig);
            let _ = put_own_prop_unchecked(vm, vm.root_at(r_ctrl).as_ptr().unwrap(), a_sig, sig_live);
            let out = vm.root_at(r_ctrl);
            vm.pop_roots(r_sig);
            Ok(out)
        }
        OP_ABORT_CONTROLLER_SIGNAL => read_hidden_val(vm, this_val, CTRL_SIGNAL_KEY)
            .ok_or_else(|| vm.make_type_error("AbortController.signal getter called on incompatible receiver")),
        OP_ABORT_CONTROLLER_ABORT => {
            let sig = read_hidden_val(vm, this_val, CTRL_SIGNAL_KEY).ok_or_else(|| {
                vm.make_type_error("AbortController.abort called on incompatible receiver")
            })?;
            let r_sig = vm.push_root(sig);
            let reason_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
            let reason = default_abort_reason(vm, reason_arg).inspect_err(|_| vm.pop_roots(r_sig))?;
            let sig_live = vm.root_at(r_sig);
            let res = signal_abort_now(vm, sig_live, reason);
            vm.pop_roots(r_sig);
            res?;
            Ok(Value::UNDEFINED)
        }
        OP_ABORT_SIGNAL_CTOR => Err(vm.make_type_error("Illegal constructor")),
        OP_ABORT_SIGNAL_ABORTED => {
            let _ = require_signal(vm, this_val)?;
            Ok(Value::from_bool(is_signal_aborted(vm, this_val)))
        }
        OP_ABORT_SIGNAL_REASON => {
            let _ = require_signal(vm, this_val)?;
            Ok(read_hidden_val(vm, this_val, SIG_REASON_KEY).unwrap_or(Value::UNDEFINED))
        }
        OP_ABORT_SIGNAL_GET_ONABORT => {
            let _ = require_signal(vm, this_val)?;
            Ok(read_hidden_val(vm, this_val, SIG_ONABORT_KEY).unwrap_or(Value::NULL))
        }
        OP_ABORT_SIGNAL_SET_ONABORT => {
            let _ = require_signal(vm, this_val)?;
            let v = args.first().copied().unwrap_or(Value::NULL);
            let store = if ibex_vm::proxy::is_callable(vm, v) { v } else { Value::NULL };
            let a_on = vm.roots.atoms.intern(SIG_ONABORT_KEY);
            let _ = put_own_prop_unchecked(vm, this_val.as_ptr().unwrap(), a_on, store);
            Ok(Value::UNDEFINED)
        }
        OP_ABORT_SIGNAL_THROW_IF_ABORTED => {
            let _ = require_signal(vm, this_val)?;
            if is_signal_aborted(vm, this_val) {
                let reason = read_hidden_val(vm, this_val, SIG_REASON_KEY).unwrap_or(Value::UNDEFINED);
                return Err(reason);
            }
            Ok(Value::UNDEFINED)
        }
        OP_ABORT_SIGNAL_ADD_LISTENER => {
            let _ = require_signal(vm, this_val)?;
            let r_this = vm.push_root(this_val);
            let r_cb = vm.push_root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
            let r_opts = vm.push_root(args.get(2).copied().unwrap_or(Value::UNDEFINED));
            let ev_type = ibex_vm::coerce::to_string_val(
                vm,
                args.first().copied().unwrap_or(Value::UNDEFINED),
            )
            .inspect_err(|_| vm.pop_roots(r_this))?;
            let cb = vm.root_at(r_cb);
            if ev_type != "abort" || !ibex_vm::proxy::is_callable(vm, cb) {
                vm.pop_roots(r_this);
                return Ok(Value::UNDEFINED);
            }
            let opts = vm.root_at(r_opts);
            let once = if opts.is_object() {
                let a_once = vm.roots.atoms.intern("once");
                let ov = get_prop_result(vm, opts, a_once, None)
                    .inspect_err(|_| vm.pop_roots(r_this))?;
                unsafe { value_to_bool(vm.heap.cage_base(), ov) }
            } else {
                false
            };
            if let Some(lis_v) = read_hidden_val(vm, vm.root_at(r_this), SIG_LISTENERS_KEY)
                && let Some(lp) = lis_v.as_ptr().filter(|_| lis_v.is_object())
            {
                let len = array_len(vm, lp);
                let cb_live = vm.root_at(r_cb);
                let mut dup = false;
                for i in 0..len {
                    if js_strict_eq(vm, array_get(vm, lp, i), cb_live) {
                        dup = true;
                        break;
                    }
                }
                if !dup {
                    let _ = array_push(vm, lp, cb_live);
                    if let Some(ov) = read_hidden_val(vm, vm.root_at(r_this), SIG_ONCE_KEY)
                        && let Some(op) = ov.as_ptr().filter(|_| ov.is_object())
                    {
                        let _ = array_push(vm, op, Value::from_bool(once));
                    }
                }
            }
            vm.pop_roots(r_this);
            Ok(Value::UNDEFINED)
        }
        OP_ABORT_SIGNAL_REMOVE_LISTENER => {
            let _ = require_signal(vm, this_val)?;
            let r_this = vm.push_root(this_val);
            let r_cb = vm.push_root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
            let ev_type = ibex_vm::coerce::to_string_val(
                vm,
                args.first().copied().unwrap_or(Value::UNDEFINED),
            )
            .inspect_err(|_| vm.pop_roots(r_this))?;
            if ev_type != "abort" {
                vm.pop_roots(r_this);
                return Ok(Value::UNDEFINED);
            }
            let cb_live = vm.root_at(r_cb);
            if let Some(lis_v) = read_hidden_val(vm, vm.root_at(r_this), SIG_LISTENERS_KEY)
                && let Some(lp) = lis_v.as_ptr().filter(|_| lis_v.is_object())
            {
                let once_v = read_hidden_val(vm, vm.root_at(r_this), SIG_ONCE_KEY).unwrap_or(Value::UNDEFINED);
                let len = array_len(vm, lp);
                let mut out_i = 0usize;
                for i in 0..len {
                    let item = array_get(vm, lp, i);
                    if js_strict_eq(vm, item, cb_live) {
                        continue;
                    }
                    if out_i != i {
                        let _ = array_set(vm, lp, out_i, item);
                        if let Some(op) = once_v.as_ptr().filter(|_| once_v.is_object()) {
                            let flag = array_get(vm, op, i);
                            let _ = array_set(vm, op, out_i, flag);
                        }
                    }
                    out_i += 1;
                }
                array_set_length(vm, lp, out_i as u32);
                if let Some(op) = once_v.as_ptr().filter(|_| once_v.is_object()) {
                    array_set_length(vm, op, out_i as u32);
                }
            }
            vm.pop_roots(r_this);
            Ok(Value::UNDEFINED)
        }
        OP_ABORT_SIGNAL_STATIC_ABORT => {
            let reason = default_abort_reason(vm, args.first().copied().unwrap_or(Value::UNDEFINED))?;
            alloc_abort_signal(vm, true, reason)
        }
        OP_ABORT_SIGNAL_STATIC_ANY => {
            let iterable = args.first().copied().unwrap_or(Value::UNDEFINED);
            let signals = collect_iterable(vm, iterable)?;
            let base_r = vm.roots.handles.len();
            for &s in &signals {
                if read_signal_id(vm, s).is_none() {
                    vm.pop_roots(base_r);
                    return Err(vm.make_type_error("AbortSignal.any requires AbortSignal instances"));
                }
                vm.push_root(s);
            }
            for i in 0..signals.len() {
                let s = vm.root_at(base_r + i);
                if is_signal_aborted(vm, s) {
                    let reason = read_hidden_val(vm, s, SIG_REASON_KEY).unwrap_or(Value::UNDEFINED);
                    let out = alloc_abort_signal(vm, true, reason);
                    vm.pop_roots(base_r);
                    return out;
                }
            }
            let composite = alloc_abort_signal(vm, false, Value::UNDEFINED)
                .inspect_err(|_| vm.pop_roots(base_r))?;
            let r_comp = vm.push_root(composite);
            for i in 0..signals.len() {
                let src = vm.root_at(base_r + i);
                if let Some(deps_v) = read_hidden_val(vm, src, SIG_DEPENDENTS_KEY)
                    && let Some(dp) = deps_v.as_ptr().filter(|_| deps_v.is_object())
                {
                    let comp_live = vm.root_at(r_comp);
                    let _ = array_push(vm, dp, comp_live);
                }
            }
            let out = vm.root_at(r_comp);
            vm.pop_roots(base_r);
            Ok(out)
        }
        _ => Ok(Value::UNDEFINED),
    }
}
