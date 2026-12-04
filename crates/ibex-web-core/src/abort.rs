//! Per-VM unforgeable `AbortController` / `AbortSignal` host cancellation hooks and
//! deterministic `Performance` clock primitives (`LLP 0010`).
//!
//! All `Event` / `CustomEvent` / `EventTarget` / `AbortSignal` / `AbortController` /
//! `Performance` classes are compiled ahead of time from `js/web_core_classes.js` into `.ibc`
//! bytecode by `build.rs`. This Rust module provides only the thin per-VM host hook table and
//! non-executing O(1) `&Vm` signal-inspection helpers (zero process-global registry, zero
//! forgeable `"\0#..."` properties, zero JS reentry on `&Vm`).
//!
//! @ref LLP 0010#layer-0-vm--compiler-prerequisites-ibex-heap-ibex-bc-ibex-vm-ibex-compile-ibex-aot — per-VM abort hook registry & O(1) non-executing signal check
//! @ref LLP 0010#layer-2-spec-closed-modular-opt-in-web-core-cratesibex-web-core — Tier 1 core WebIDL classes

use crate::dom_exception::make_dom_exception;
use ibex_heap::{CellHeader, CellKind};
use ibex_value::Value;
use ibex_vm::object::{put_own_prop_unchecked, read_own_slot};
use ibex_vm::{AbortHookCallback, AbortHookTable, Vm, VmError};
use std::sync::Weak;

pub const OP_CORE_STAMP_SIGNAL: u16 = 80;
pub const OP_CORE_FIRE_ABORT_HOOKS: u16 = 81;
pub const OP_CORE_PERF_NOW: u16 = 82;
pub const OP_CORE_TIME_ORIGIN: u16 = 83;
pub const OP_CORE_MAKE_ABORT_ERROR: u16 = 84;

/// Opaque per-VM registration handle returned by [`register_abort_hook`].
#[derive(Clone, Debug)]
pub struct AbortHookId {
    table: Weak<AbortHookTable>,
    signal_id: u64,
    hook_id: u64,
}

/// Read `(signal_id, aborted)` from an `AbortSignal`'s unforgeable private atom slot.
/// Strictly non-executing on `&Vm` (O(1) shape + slot read, zero GC, zero fuel).
fn read_signal_meta(vm: &Vm, signal: Value) -> Option<(u64, bool)> {
    let atom = vm.roots.abort_signal_atom;
    if atom == 0 || !vm.roots.atoms.is_private_atom(atom) {
        return None;
    }
    let ptr = signal.as_ptr().filter(|_| signal.is_object())?;
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) {
        return None;
    }
    let desc = vm.shapes.lookup(hdr.extra, atom)?;
    let packed = read_own_slot(vm, ptr, desc.slot).as_f64()?;
    if !packed.is_finite() || packed < 2.0 {
        return None;
    }
    let bits = packed as u64;
    Some((bits >> 1, (bits & 1) != 0))
}

/// Register a Rust host cancellation callback on a JS `AbortSignal` (per-VM isolated).
///
/// If the signal is already aborted, `hook` is invoked immediately before returning.
/// Otherwise `hook` is invoked synchronously when `controller.abort()` (or any upstream
/// signal in `AbortSignal.any(...)`) fires on this `Vm`. Dropping or resetting the `Vm`
/// automatically purges pending hooks without leaking.
pub fn register_abort_hook(
    vm: &Vm,
    signal: Value,
    hook: AbortHookCallback,
) -> Result<AbortHookId, VmError> {
    let (signal_id, aborted) = read_signal_meta(vm, signal)
        .ok_or_else(|| VmError::Internal("register_abort_hook requires an AbortSignal".into()))?;
    if aborted {
        hook();
        return Ok(AbortHookId {
            table: Weak::new(),
            signal_id,
            hook_id: 0,
        });
    }
    let hook_id = vm.abort_hooks.register(signal_id, hook);
    Ok(AbortHookId {
        table: std::sync::Arc::downgrade(&vm.abort_hooks),
        signal_id,
        hook_id,
    })
}

/// Unregister a previously registered host abort hook (returns `true` if still pending).
pub fn unregister_abort_hook(id: AbortHookId) -> bool {
    let Some(table) = id.table.upgrade() else {
        return false;
    };
    table.unregister(id.signal_id, id.hook_id)
}

/// Returns `true` if `signal` is an `AbortSignal` that has already been aborted.
/// Strictly O(1), non-executing on `&Vm`, and immune to JS property forgery.
pub fn is_signal_aborted(vm: &Vm, signal: Value) -> bool {
    read_signal_meta(vm, signal).is_some_and(|(_, aborted)| aborted)
}

pub fn dispatch(vm: &mut Vm, _this_val: Value, args: &[Value], op: u16) -> Result<Value, Value> {
    match op {
        OP_CORE_STAMP_SIGNAL => {
            let sig = args.first().copied().unwrap_or(Value::UNDEFINED);
            let id = args.get(1).and_then(|v| v.as_f64()).unwrap_or(0.0) as u64;
            let aborted = args.get(2).and_then(|v| v.as_bool()).unwrap_or(false);
            let atom = vm.roots.abort_signal_atom;
            let Some(ptr) = sig.as_ptr().filter(|_| sig.is_object()) else {
                return Err(vm.make_type_error("stampSignal requires an object"));
            };
            let packed = ((id << 1) | u64::from(aborted)) as f64;
            put_own_prop_unchecked(vm, ptr, atom, Value::from_f64(packed))
                .map_err(|_| vm.make_range_error("out of memory"))?;
            Ok(Value::UNDEFINED)
        }
        OP_CORE_FIRE_ABORT_HOOKS => {
            let id = args.first().and_then(|v| v.as_f64()).unwrap_or(0.0) as u64;
            vm.abort_hooks.fire(id);
            Ok(Value::UNDEFINED)
        }
        OP_CORE_PERF_NOW => Ok(Value::from_f64(vm.perf_now_ms())),
        OP_CORE_TIME_ORIGIN => Ok(Value::from_f64(vm.time_origin_ms())),
        OP_CORE_MAKE_ABORT_ERROR => make_dom_exception(vm, "This operation was aborted", "AbortError"),
        _ => Ok(Value::UNDEFINED),
    }
}
