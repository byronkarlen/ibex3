//! Direct JSON-free marshaling helpers for `exact-js-ibex` (`LLP 0006.001` Phase 1):
//! - Cap-checked owned `Uint8Array` / `ArrayBuffer` creation
//! - [`BufferOwnership::DetachedOnReturn`] RAII [`DetachedBufferScope`] detaching buffers on
//!   normal return, JS throw, OOM, or unwind
//! - Direct plain JS object & array reading/writing without JSON serialization
//!
//! @ref LLP 0006.001#4-direct-marshaling-phase-1---contract-row-zero-copy-seam-phase-2 — direct JSON-free value helpers

use crate::{SeamError, intern_host_string};
use ibex_heap::{
    ArrayBufferCell, CellHeader, CellKind, ElementsKind, TypedArrayCell, TypedArrayKind,
};
use ibex_value::Value;
use ibex_vm::descriptor::order_own_prop_keys;
use ibex_vm::object::{
    alloc_array, alloc_object_with_proto, array_get, array_len, array_push, get_prop_by_atom,
    put_own_prop_unchecked, read_own_slot,
};
use ibex_vm::shape::{PROP_ACCESSOR, PROP_ENUMERABLE};
use ibex_vm::string::heap_string_to_rust;
use ibex_vm::typed_array::{
    alloc_array_buffer_from_box, alloc_shared_array_buffer, alloc_typed_array_view,
    is_typed_array_detached,
};
use ibex_vm::{HostRoot, Vm};
use std::sync::Arc;

/// Ownership discipline for byte buffers passed into a guest JS turn.
///
/// @ref LLP 0006.001#2-phase-0-prerequisites-in-ibex3-explicit-exists-vs-to-build — BufferOwnership::DetachedOnReturn
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum BufferOwnership {
    /// Guest owns the copied `ArrayBuffer` beyond turn exit.
    Owned,
    /// Guest receives a cap-checked owned `ArrayBuffer` that is deterministically detached
    /// when the [`DetachedBufferScope`] drops (even on JS throw, timeout, or OOM).
    DetachedOnReturn,
}

/// RAII scope that tracks `ArrayBuffer`s allocated with [`BufferOwnership::DetachedOnReturn`]
/// via GC-traced [`HostRoot`]s and deterministically detaches every tracked buffer on `Drop`.
pub struct DetachedBufferScope<'vm> {
    vm: &'vm mut Vm,
    tracked_buffers: Vec<(HostRoot, Option<HostRoot>)>,
    turn_id: u32,
}

impl<'vm> DetachedBufferScope<'vm> {
    #[inline]
    pub fn new(vm: &'vm mut Vm) -> Self {
        Self::with_turn_id(vm, 0)
    }

    #[inline]
    pub fn with_turn_id(vm: &'vm mut Vm, turn_id: u32) -> Self {
        Self {
            vm,
            tracked_buffers: Vec::new(),
            turn_id,
        }
    }

    #[inline]
    pub fn vm(&mut self) -> &mut Vm {
        self.vm
    }

    #[inline]
    pub fn vm_ref(&self) -> &Vm {
        self.vm
    }

    #[inline]
    pub fn tracked_count(&self) -> usize {
        self.tracked_buffers.len()
    }

    /// Track an existing `ArrayBuffer` `Value` for deterministic detachment on drop.
    pub fn track_array_buffer(&mut self, ab_val: Value) {
        let root = self.vm.pin_host_root(ab_val, self.turn_id);
        self.tracked_buffers.push((root, None));
    }

    fn track_array_buffer_with_view(&mut self, ab_val: Value, view_val: Value) {
        let ab_root = self.vm.pin_host_root(ab_val, self.turn_id);
        let view_root = self.vm.pin_host_root(view_val, self.turn_id);
        self.tracked_buffers.push((ab_root, Some(view_root)));
    }

    /// Allocate a cap-checked owned `Uint8Array` populated with `bytes`. If `ownership` is
    /// [`BufferOwnership::DetachedOnReturn`], pins its backing `ArrayBuffer` and sole view so it is
    /// deterministically detached in O(1) when this scope drops.
    pub fn alloc_uint8_array(
        &mut self,
        bytes: &[u8],
        ownership: BufferOwnership,
    ) -> Result<Value, SeamError> {
        let (ta_val, ab_val) = alloc_uint8_array_from_bytes(self.vm, bytes)?;
        if ownership == BufferOwnership::DetachedOnReturn {
            self.track_array_buffer_with_view(ab_val, ta_val);
        }
        Ok(ta_val)
    }

    /// Expose a host-shared `Arc<[u8]>` as a zero-copy read-only `Uint8Array` (`EPT_KIND_BUFFER_RO`).
    ///
    /// @ref LLP 0007.001#12-design-fail-closed-ept_kind_buffer_ro--strict-read-only-buffers — O(1) SharedBytes handoff
    pub fn alloc_shared_uint8_array(
        &mut self,
        data: Arc<[u8]>,
        ownership: BufferOwnership,
    ) -> Result<Value, SeamError> {
        let (ta_val, ab_val) = alloc_shared_uint8_array_from_arc(self.vm, data)?;
        if ownership == BufferOwnership::DetachedOnReturn {
            self.track_array_buffer_with_view(ab_val, ta_val);
        }
        Ok(ta_val)
    }

    /// Allocate a cap-checked `ArrayBuffer` populated with `bytes`, tracking it for detachment
    /// when `ownership == BufferOwnership::DetachedOnReturn`.
    pub fn alloc_array_buffer(
        &mut self,
        bytes: &[u8],
        ownership: BufferOwnership,
    ) -> Result<Value, SeamError> {
        let ab_val = alloc_array_buffer_from_bytes(self.vm, bytes)?;
        if ownership == BufferOwnership::DetachedOnReturn {
            self.track_array_buffer(ab_val);
        }
        Ok(ab_val)
    }

    /// Explicitly detach all tracked buffers and unpin their `HostRoot`s (also called by `Drop`).
    pub fn detach_all(&mut self) {
        let roots = core::mem::take(&mut self.tracked_buffers);
        for (ab_root, view_root) in roots {
            let ab_val = self.vm.read_host_root(&ab_root);
            let view_val = view_root
                .as_ref()
                .and_then(|vr| self.vm.read_host_root(vr));
            if let Some(ab_val) = ab_val {
                let _ = self.vm.detach_array_buffer_with_hint(ab_val, view_val);
            }
            let _ = self.vm.unpin_host_root(ab_root);
            if let Some(vr) = view_root {
                let _ = self.vm.unpin_host_root(vr);
            }
        }
    }
}

impl Drop for DetachedBufferScope<'_> {
    fn drop(&mut self) {
        self.detach_all();
    }
}

/// Run `f` inside a [`DetachedBufferScope`], detaching all tracked buffers on exit (normal or error).
pub fn with_detached_buffers<R, F: FnOnce(&mut DetachedBufferScope<'_>) -> R>(
    vm: &mut Vm,
    f: F,
) -> R {
    let mut scope = DetachedBufferScope::new(vm);
    f(&mut scope)
}

/// Allocate a cap-checked owned `FLAG_EXTERNAL` `ArrayBuffer` initialized with `bytes` (single write).
pub fn alloc_array_buffer_from_bytes(vm: &mut Vm, bytes: &[u8]) -> Result<Value, SeamError> {
    if vm.heap.is_poisoned() || bytes.len() > vm.heap.max_heap_bytes {
        return Err(SeamError::OutOfMemory);
    }
    let ab_ptr = alloc_array_buffer_from_box(vm, bytes.to_vec().into_boxed_slice())?;
    Ok(Value::from_object(ab_ptr))
}

/// Allocate a cap-checked `Uint8Array` backed by an owned `ArrayBuffer` initialized with `bytes`.
/// Returns `(uint8_array_value, backing_array_buffer_value)`.
pub fn alloc_uint8_array_from_bytes(
    vm: &mut Vm,
    bytes: &[u8],
) -> Result<(Value, Value), SeamError> {
    if vm.heap.is_poisoned() || bytes.len() > vm.heap.max_heap_bytes {
        return Err(SeamError::OutOfMemory);
    }
    let ab_ptr = alloc_array_buffer_from_box(vm, bytes.to_vec().into_boxed_slice())?;
    let mut scope = vm.root_scope();
    let h_ab = scope.root(Value::from_object(ab_ptr));
    let ta_ptr = match alloc_typed_array_view(scope.vm(), TypedArrayKind::Uint8, ab_ptr, 0, bytes.len()) {
        Ok(p) => p,
        Err(e) => {
            let ab_live = scope.get(h_ab);
            let _ = scope.vm().detach_array_buffer(ab_live);
            return Err(e.into());
        }
    };
    let ab_live = scope.get(h_ab);
    Ok((Value::from_object(ta_ptr), ab_live))
}

/// Expose a host-shared `Arc<[u8]>` as a zero-copy read-only `Uint8Array` (`EPT_KIND_BUFFER_RO`).
/// Returns `(uint8_array_value, backing_array_buffer_value)`.
///
/// @ref LLP 0007.001#12-design-fail-closed-ept_kind_buffer_ro--strict-read-only-buffers — zero-copy shared Uint8Array
pub fn alloc_shared_uint8_array_from_arc(
    vm: &mut Vm,
    data: Arc<[u8]>,
) -> Result<(Value, Value), SeamError> {
    let byte_len = data.len();
    if vm.heap.is_poisoned() || byte_len > vm.heap.max_heap_bytes {
        return Err(SeamError::OutOfMemory);
    }
    let ab_ptr = alloc_shared_array_buffer(vm, data)?;
    let mut scope = vm.root_scope();
    let h_ab = scope.root(Value::from_object(ab_ptr));
    let ta_ptr = match alloc_typed_array_view(scope.vm(), TypedArrayKind::Uint8, ab_ptr, 0, byte_len) {
        Ok(p) => p,
        Err(e) => {
            let ab_live = scope.get(h_ab);
            let _ = scope.vm().detach_array_buffer(ab_live);
            return Err(e.into());
        }
    };
    let ab_live = scope.get(h_ab);
    Ok((Value::from_object(ta_ptr), ab_live))
}

/// Read raw bytes directly from a JS `Uint8Array` (or any `TypedArray` view) or `ArrayBuffer`.
/// Returns `Some(vec![])` for a detached/empty buffer, or `None` if `val` is not a byte buffer.
pub fn read_uint8_bytes(vm: &Vm, val: Value) -> Option<Vec<u8>> {
    let ptr = val.as_ptr().filter(|_| val.is_object())?;
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::TypedArray) => {
            let ta = unsafe { &*(raw as *const TypedArrayCell) };
            if is_typed_array_detached(vm, ta) {
                return Some(Vec::new());
            }
            let byte_len = ibex_vm::typed_array::typed_array_effective_byte_len(vm, ta);
            if byte_len == 0 {
                return Some(Vec::new());
            }
            let slice = unsafe {
                vm.heap.ept.resolve_subslice(
                    ta.ept_handle,
                    ibex_heap::EPT_KIND_BUFFER,
                    ta.byte_offset as usize,
                    byte_len,
                )
            }
            .unwrap_or(&[]);
            Some(slice.to_vec())
        }
        Some(CellKind::ArrayBuffer) => {
            let ab = unsafe { &*(raw as *const ArrayBufferCell) };
            let len = ab.header.extra as usize;
            if len == 0 {
                return Some(Vec::new());
            }
            let slice = unsafe {
                vm.heap
                    .ept
                    .resolve_subslice(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER, 0, len)
            }
            .unwrap_or(&[]);
            Some(slice.to_vec())
        }
        _ => None,
    }
}

/// Allocate an empty plain JS object (`{}`) inheriting from `Object.prototype`.
pub fn new_plain_object(vm: &mut Vm, inline_cap: u16) -> Result<Value, SeamError> {
    if vm.heap.is_poisoned() {
        return Err(SeamError::OutOfMemory);
    }
    let proto = vm.roots.intrinsics.object_proto;
    let ptr = alloc_object_with_proto(vm, proto, inline_cap.max(4))?;
    Ok(Value::from_object(ptr))
}

/// Define/set own property `key = val` on plain JS object `obj` (GC-safe, cap-checked `AtomTable`).
pub fn set_plain_prop(vm: &mut Vm, obj: Value, key: &str, val: Value) -> Result<(), SeamError> {
    if vm.heap.is_poisoned() {
        return Err(SeamError::OutOfMemory);
    }
    if !obj.is_object() {
        return Err(SeamError::TypeMismatch {
            path: key.to_owned(),
            expected: "object",
        });
    }
    let mut scope = vm.root_scope();
    let h_obj = scope.root(obj);
    let h_val = scope.root(val);
    let atom = scope.vm().try_intern_atom(key)?;
    let obj_ptr = scope.get_ptr(h_obj);
    let val_live = scope.get(h_val);
    put_own_prop_unchecked(scope.vm(), obj_ptr, atom, val_live)?;
    Ok(())
}

/// Read property `key` from JS object `obj` without JSON.
pub fn get_plain_prop(vm: &mut Vm, obj: Value, key: &str) -> Result<Value, SeamError> {
    if vm.heap.is_poisoned() {
        return Err(SeamError::OutOfMemory);
    }
    if !obj.is_object() {
        return Err(SeamError::TypeMismatch {
            path: key.to_owned(),
            expected: "object",
        });
    }
    let Some(atom) = vm.roots.atoms.lookup(key) else {
        return Ok(Value::UNDEFINED);
    };
    Ok(get_prop_by_atom(vm, obj, atom))
}

/// Enumerate all own enumerable `(key, Value)` pairs of a plain JS `ObjectCell` directly.
pub fn plain_object_entries(vm: &Vm, obj: Value) -> Result<Vec<(String, Value)>, SeamError> {
    if vm.heap.is_poisoned() {
        return Err(SeamError::OutOfMemory);
    }
    let Some(ptr) = obj.as_ptr().filter(|_| obj.is_object()) else {
        return Err(SeamError::TypeMismatch {
            path: "object".to_owned(),
            expected: "object",
        });
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) {
        return Err(SeamError::TypeMismatch {
            path: "object".to_owned(),
            expected: "plain object",
        });
    }
    let keys = order_own_prop_keys(&vm.roots.atoms, vm.shapes.own_keys_in_order(hdr.extra));
    let mut out = Vec::with_capacity(keys.len());
    for (atom, desc) in keys {
        if (desc.attrs & PROP_ENUMERABLE) == 0 || (desc.attrs & PROP_ACCESSOR) != 0 {
            continue;
        }
        let name = vm.roots.atoms.get_str(atom);
        if name.starts_with('\0') {
            continue;
        }
        out.push((name.to_owned(), read_own_slot(vm, ptr, desc.slot)));
    }
    Ok(out)
}

/// Allocate an empty plain JS array (`[]`) with initial element capacity `cap`.
pub fn new_plain_array(vm: &mut Vm, cap: usize) -> Result<Value, SeamError> {
    if vm.heap.is_poisoned() {
        return Err(SeamError::OutOfMemory);
    }
    let ptr = alloc_array(vm, cap, ElementsKind::PackedValues)?;
    Ok(Value::from_object(ptr))
}

/// Push `val` onto plain JS array `arr` (GC-safe).
pub fn push_plain_array(vm: &mut Vm, arr: Value, val: Value) -> Result<(), SeamError> {
    if vm.heap.is_poisoned() {
        return Err(SeamError::OutOfMemory);
    }
    let Some(ptr) = arr.as_ptr().filter(|_| arr.is_object()) else {
        return Err(SeamError::TypeMismatch {
            path: "array".to_owned(),
            expected: "array",
        });
    };
    array_push(vm, ptr, val)?;
    Ok(())
}

/// Schema-free dynamic value tree for direct JSON-free marshaling (`exact_plan::Value` bridge).
#[derive(Clone, Debug, PartialEq)]
pub enum DynamicValue {
    Null,
    Undefined,
    Bool(bool),
    Number(f64),
    Int64(i64),
    String(String),
    Bytes(Vec<u8>),
    Array(Vec<DynamicValue>),
    Object(Vec<(String, DynamicValue)>),
}

/// Marshal a [`DynamicValue`] directly into the VM using cap-checked `HostArena` strings and
/// `BufferOwnership` byte buffers (zero JSON serialization!).
pub fn write_dynamic_value(
    scope: &mut DetachedBufferScope<'_>,
    val: &DynamicValue,
    buf_ownership: BufferOwnership,
) -> Result<Value, SeamError> {
    match val {
        DynamicValue::Null => Ok(Value::NULL),
        DynamicValue::Undefined => Ok(Value::UNDEFINED),
        DynamicValue::Bool(b) => Ok(Value::from_bool(*b)),
        DynamicValue::Number(n) => Ok(Value::from_f64(*n)),
        DynamicValue::Int64(i) => Ok(Value::from_f64(*i as f64)),
        DynamicValue::String(s) => intern_host_string(scope.vm(), s),
        DynamicValue::Bytes(bytes) => scope.alloc_uint8_array(bytes, buf_ownership),
        DynamicValue::Array(items) => {
            let arr = new_plain_array(scope.vm(), items.len())?;
            let r_arr = scope.vm().push_root(arr);
            for item in items {
                let v = match write_dynamic_value(scope, item, buf_ownership) {
                    Ok(v) => v,
                    Err(e) => {
                        scope.vm().pop_roots(r_arr);
                        return Err(e);
                    }
                };
                let arr_live = scope.vm().root_at(r_arr);
                if let Err(e) = push_plain_array(scope.vm(), arr_live, v) {
                    scope.vm().pop_roots(r_arr);
                    return Err(e);
                }
            }
            let out = scope.vm().root_at(r_arr);
            scope.vm().pop_roots(r_arr);
            Ok(out)
        }
        DynamicValue::Object(entries) => {
            let obj = new_plain_object(scope.vm(), (entries.len().min(64) as u16).max(4))?;
            let r_obj = scope.vm().push_root(obj);
            for (k, v) in entries {
                let js_v = match write_dynamic_value(scope, v, buf_ownership) {
                    Ok(js_v) => js_v,
                    Err(e) => {
                        scope.vm().pop_roots(r_obj);
                        return Err(e);
                    }
                };
                let obj_live = scope.vm().root_at(r_obj);
                if let Err(e) = set_plain_prop(scope.vm(), obj_live, k, js_v) {
                    scope.vm().pop_roots(r_obj);
                    return Err(e);
                }
            }
            let out = scope.vm().root_at(r_obj);
            scope.vm().pop_roots(r_obj);
            Ok(out)
        }
    }
}

const MAX_DYNAMIC_DEPTH: usize = 64;
const MAX_DYNAMIC_NODES: usize = 262_144;
const MAX_DYNAMIC_BYTES: usize = 32 * 1024 * 1024;

struct DynamicReadBudget {
    seen: Vec<u32>,
    remaining_nodes: usize,
    remaining_bytes: usize,
}

impl DynamicReadBudget {
    fn new() -> Self {
        Self {
            seen: Vec::new(),
            remaining_nodes: MAX_DYNAMIC_NODES,
            remaining_bytes: MAX_DYNAMIC_BYTES,
        }
    }

    #[inline]
    fn charge_node(&mut self) -> Result<(), SeamError> {
        if self.remaining_nodes == 0 {
            return Err(SeamError::OutOfMemory);
        }
        self.remaining_nodes -= 1;
        Ok(())
    }

    #[inline]
    fn charge_bytes(&mut self, n: usize) -> Result<(), SeamError> {
        if n > self.remaining_bytes {
            return Err(SeamError::OutOfMemory);
        }
        self.remaining_bytes -= n;
        Ok(())
    }
}

fn read_dynamic_value_inner(
    vm: &Vm,
    val: Value,
    depth: usize,
    budget: &mut DynamicReadBudget,
) -> Result<DynamicValue, SeamError> {
    if depth > MAX_DYNAMIC_DEPTH {
        return Err(SeamError::TypeMismatch {
            path: "value".to_owned(),
            expected: "value within nesting depth limit",
        });
    }
    budget.charge_node()?;
    if val.is_null() {
        return Ok(DynamicValue::Null);
    }
    if val.is_undefined() || val.is_empty() {
        return Ok(DynamicValue::Undefined);
    }
    if let Some(b) = val.as_bool() {
        return Ok(DynamicValue::Bool(b));
    }
    if let Some(n) = val.as_f64() {
        return Ok(DynamicValue::Number(n));
    }
    if val.is_string() {
        let ptr = val.as_ptr().unwrap();
        let (raw, two_byte, unit_len, _) = unsafe { ibex_vm::string::string_parts(&vm.heap, ptr) };
        let min_utf8 = if two_byte { unit_len as usize } else { raw.len() };
        budget.charge_bytes(min_utf8)?;
        let s = unsafe { heap_string_to_rust(&vm.heap, ptr) };
        if s.len() > min_utf8 {
            budget.charge_bytes(s.len() - min_utf8)?;
        }
        return Ok(DynamicValue::String(s));
    }
    if let Some(ptr) = val.as_ptr().filter(|_| val.is_object()) {
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::TypedArray | CellKind::ArrayBuffer) => {
                let slice = crate::views::as_bytes(vm, val).unwrap_or(&[]);
                budget.charge_bytes(slice.len())?;
                return Ok(DynamicValue::Bytes(slice.to_vec()));
            }
            Some(CellKind::Array) => {
                let raw_ptr = ptr.raw();
                if budget.seen.contains(&raw_ptr) {
                    return Err(SeamError::TypeMismatch {
                        path: "value".to_owned(),
                        expected: "acyclic array",
                    });
                }
                let len = array_len(vm, ptr);
                if len > budget.remaining_nodes {
                    return Err(SeamError::OutOfMemory);
                }
                budget.seen.push(raw_ptr);
                let mut out = Vec::with_capacity(len);
                for i in 0..len {
                    match read_dynamic_value_inner(vm, array_get(vm, ptr, i), depth + 1, budget) {
                        Ok(v) => out.push(v),
                        Err(e) => {
                            budget.seen.pop();
                            return Err(e);
                        }
                    }
                }
                budget.seen.pop();
                return Ok(DynamicValue::Array(out));
            }
            Some(CellKind::Object) => {
                let raw_ptr = ptr.raw();
                if budget.seen.contains(&raw_ptr) {
                    return Err(SeamError::TypeMismatch {
                        path: "value".to_owned(),
                        expected: "acyclic object",
                    });
                }
                let entries = plain_object_entries(vm, val)?;
                if entries.len() > budget.remaining_nodes {
                    return Err(SeamError::OutOfMemory);
                }
                budget.seen.push(raw_ptr);
                let mut out = Vec::with_capacity(entries.len());
                for (k, v) in entries {
                    if let Err(e) = budget.charge_bytes(k.len()) {
                        budget.seen.pop();
                        return Err(e);
                    }
                    match read_dynamic_value_inner(vm, v, depth + 1, budget) {
                        Ok(dv) => out.push((k, dv)),
                        Err(e) => {
                            budget.seen.pop();
                            return Err(e);
                        }
                    }
                }
                budget.seen.pop();
                return Ok(DynamicValue::Object(out));
            }
            _ => {}
        }
    }
    Err(SeamError::TypeMismatch {
        path: "value".to_owned(),
        expected: "primitive, bytes, array, or plain object",
    })
}

/// Read a JS `Value` directly back into a [`DynamicValue`] tree without JSON serialization.
/// Enforces cycle rejection, nesting depth cap (`64`), and node/byte budgets so adversarial
/// cyclic, sparse, or DAG graphs cannot stack-overflow or OOM the host.
pub fn read_dynamic_value(vm: &Vm, val: Value) -> Result<DynamicValue, SeamError> {
    if vm.heap.is_poisoned() {
        return Err(SeamError::OutOfMemory);
    }
    let mut budget = DynamicReadBudget::new();
    read_dynamic_value_inner(vm, val, 0, &mut budget)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ibex_vm::VmConfig;

    #[test]
    fn detached_on_return_raii_guard_detaches_on_normal_and_error_exit() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();

        // 1. Normal scope exit detaches Uint8Array's backing ArrayBuffer automatically
        with_detached_buffers(&mut vm, |scope| {
            let ta = scope
                .alloc_uint8_array(&[10, 20, 30, 40], BufferOwnership::DetachedOnReturn)
                .unwrap();
            assert_eq!(
                read_uint8_bytes(scope.vm_ref(), ta),
                Some(vec![10, 20, 30, 40])
            );
            scope.vm().set_global("borrowed", ta).unwrap();
            assert_eq!(scope.tracked_count(), 1);
        });
        let stashed = vm.get_global("borrowed");
        assert_eq!(read_uint8_bytes(&vm, stashed), Some(vec![]));
        assert_eq!(vm.live_host_root_count(), 0);

        // 2. Early error return (simulated JS throw / OOM) STILL detaches via Drop!
        let err_res: Result<(), &'static str> = with_detached_buffers(&mut vm, |scope| {
            let ta = scope
                .alloc_uint8_array(&[1, 2, 3], BufferOwnership::DetachedOnReturn)
                .unwrap();
            scope.vm().set_global("stashedOnThrow", ta).unwrap();
            Err("simulated JS throw")
        });
        assert!(err_res.is_err());
        let after_throw = vm.get_global("stashedOnThrow");
        assert_eq!(read_uint8_bytes(&vm, after_throw), Some(vec![]));
        assert_eq!(vm.live_host_root_count(), 0);
    }

    #[test]
    fn direct_dynamic_value_roundtrip_and_cap_checked_host_arena() {
        let mut vm = Vm::new(VmConfig {
            max_heap_bytes: 4 * 1024 * 1024,
            ..VmConfig::default()
        })
        .unwrap();

        let input = DynamicValue::Object(vec![
            ("msg".into(), DynamicValue::String("hello-zero-json".into())),
            ("count".into(), DynamicValue::Int64(42)),
            ("ok".into(), DynamicValue::Bool(true)),
            ("empty".into(), DynamicValue::Null),
            (
                "bytes".into(),
                DynamicValue::Bytes(vec![0xde, 0xad, 0xbe, 0xef]),
            ),
            (
                "list".into(),
                DynamicValue::Array(vec![
                    DynamicValue::Number(1.5),
                    DynamicValue::String("x".into()),
                ]),
            ),
        ]);

        let roundtrip = with_detached_buffers(&mut vm, |scope| {
            let js_val =
                write_dynamic_value(scope, &input, BufferOwnership::DetachedOnReturn).unwrap();
            read_dynamic_value(scope.vm_ref(), js_val).unwrap()
        });
        assert_eq!(
            roundtrip,
            DynamicValue::Object(vec![
                ("msg".into(), DynamicValue::String("hello-zero-json".into())),
                ("count".into(), DynamicValue::Number(42.0)),
                ("ok".into(), DynamicValue::Bool(true)),
                ("empty".into(), DynamicValue::Null),
                (
                    "bytes".into(),
                    DynamicValue::Bytes(vec![0xde, 0xad, 0xbe, 0xef])
                ),
                (
                    "list".into(),
                    DynamicValue::Array(vec![
                        DynamicValue::Number(1.5),
                        DynamicValue::String("x".into()),
                    ]),
                ),
            ])
        );

        // Cap-checked HostArena via intern_host_string refuses unbounded growth!
        let big = "a".repeat(256 * 1024);
        let mut oom = false;
        for _ in 0..32 {
            if matches!(
                intern_host_string(&mut vm, &big),
                Err(SeamError::OutOfMemory)
            ) {
                oom = true;
                break;
            }
        }
        assert!(
            oom,
            "intern_host_string must enforce max_heap_bytes via cap-checked HostArena"
        );
    }
}
