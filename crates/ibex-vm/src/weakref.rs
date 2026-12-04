//! Deterministic ES2024 `WeakRef` constructor and `WeakRef.prototype.deref()`.
//!
//! Live `WeakRef` targets are traced strongly during allocation-triggered minor/major GC
//! so execution is 100% deterministic across snapshots, `IBEX_GC_STRESS=1`, AOT, and heap caps.
//! Targets are cleared ONLY when the host invokes `Vm::clear_weak_refs()` between turns.
//!
//! @ref LLP 0005.005#3-deterministic-weakref--always-on-minormajor-gc-pause-telemetry — deterministic WeakRef builtins

use crate::vm::Vm;
use ibex_heap::{CellHeader, CellKind, WeakRefCell};
use ibex_value::{HeapPtr32, SmallValue, Value};

/// `new WeakRef(target)`: accepts any Object or non-registered Symbol per ES2024.
pub(crate) fn builtin_weakref_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let target = args.first().copied().unwrap_or(Value::UNDEFINED);
    let valid = if target.is_object() {
        true
    } else if let Some(sym) = target.as_symbol() {
        !vm.symbols.registered.contains(&sym.0)
    } else {
        false
    };
    if !valid {
        return Err(vm.make_type_error("Invalid value used as weak reference target"));
    }

    let r_target = vm.push_root(target);
    let ptr = match vm.alloc_gc(core::mem::size_of::<WeakRefCell>()) {
        Ok(p) => p,
        Err(_) => {
            vm.pop_roots(r_target);
            return Err(vm.make_range_error("Out of memory"));
        }
    };
    let live_target = vm.root_at(r_target);
    vm.pop_roots(r_target);

    let sv = if let Some(tp) = live_target.as_ptr() {
        SmallValue::from_object(tp)
    } else if let Some(sym) = live_target.as_symbol() {
        SmallValue::from_symbol(sym)
    } else {
        SmallValue::UNDEFINED
    };

    let proto = vm.roots.intrinsics.weakref_proto;
    unsafe {
        let wr = vm.heap.ptr_to_raw(ptr) as *mut WeakRefCell;
        (*wr).header = CellHeader::new(CellKind::WeakRef, 0, 0, 0);
        (*wr).proto = proto;
        (*wr).target = sv;
        (*wr).props = HeapPtr32::NULL;
        (*wr).pad = 0;
    }
    Ok(Value::from_object(ptr))
}

/// `WeakRef.prototype.deref()`: returns the target object/symbol or `undefined` if cleared.
pub(crate) fn builtin_weakref_deref(vm: &mut Vm, this: Value) -> Result<Value, Value> {
    let Some(ptr) = this.as_ptr().filter(|_| this.is_object()) else {
        return Err(vm.make_type_error("WeakRef.prototype.deref requires a WeakRef receiver"));
    };
    let (is_wr, target_sv) = unsafe {
        let wr = &*(vm.heap.ptr_to_raw(ptr) as *const WeakRefCell);
        (wr.header.kind() == Some(CellKind::WeakRef), wr.target)
    };
    if !is_wr {
        return Err(vm.make_type_error("WeakRef.prototype.deref requires a WeakRef receiver"));
    }
    Ok(vm.unpack_small_value(target_sv))
}

impl Vm {
    /// Allocate a deterministic ES2024 `WeakRef` targeting `target` (immune to JS global tampering).
    pub fn alloc_weak_ref(&mut self, target: Value) -> Result<Value, Value> {
        builtin_weakref_ctor(self, &[target])
    }

    /// Read the target of a `WeakRef` without throwing (`None` if not a WeakRef or already cleared).
    pub fn deref_weak_ref(&self, wr: Value) -> Option<Value> {
        let ptr = wr.as_ptr().filter(|_| wr.is_object())?;
        let cell = unsafe { &*(self.heap.ptr_to_raw(ptr) as *const WeakRefCell) };
        if cell.header.kind() != Some(CellKind::WeakRef) {
            return None;
        }
        let target = self.unpack_small_value(cell.target);
        if target.is_undefined() {
            None
        } else {
            Some(target)
        }
    }
}
