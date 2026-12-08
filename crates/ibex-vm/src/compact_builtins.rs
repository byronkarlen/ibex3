//! Compact VM-internal builtins emitted by the bytecode compiler (`575..=580`)
//! for ES2024 iteration protocol (`for..of` / array destructuring) and
//! descriptor-free class/accessor property definition.

use crate::abi::{DISPATCH_OK, DISPATCH_THROW};
use crate::collections::SYM_ITERATOR;
use crate::descriptor::{ParsedDesc, define_property_parsed};
use crate::object::{alloc_array, array_push, get_prop_result};
use crate::string::value_to_bool;
use crate::vm::Vm;
use ibex_heap::ElementsKind;
use ibex_value::Value;

/// Builtin 575 (`IterOpen(iterable)`): ES2024 `GetIterator(iterable, sync)` -> `iterator`.
pub fn builtin_iter_open(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let iterable = args.first().copied().unwrap_or(Value::UNDEFINED);
    if iterable.is_null() || iterable.is_undefined() {
        return Err(vm.make_type_error("Value is not iterable"));
    }
    let saved = vm.push_root(iterable);
    let a_iter = vm.roots.atoms.intern_symbol(SYM_ITERATOR);
    let method = match get_prop_result(vm, vm.root_at(saved), a_iter, None) {
        Ok(m) => m,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    let iter = match vm.call_value(method, vm.root_at(saved), &[]) {
        Ok(it) => it,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    vm.pop_roots(saved);
    if !iter.is_object() {
        return Err(vm.make_type_error("Result of the Symbol.iterator method is not an object"));
    }
    Ok(iter)
}

/// Builtin 576 (`IterStep(iterator, next)`): invoke `next.call(iterator)`, verify object result,
/// read `.done`, and return `undefined` when done or the live result object when not done.
/// Caller reads `.value` directly so `.value` getter errors still keep `done = true`.
pub fn builtin_iter_step(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let iterator = args.first().copied().unwrap_or(Value::UNDEFINED);
    let next = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let res = vm.call_value(next, iterator, &[])?;
    if !res.is_object() {
        return Err(vm.make_type_error("Iterator result is not an object"));
    }
    let saved = vm.push_root(res);
    let a_done = vm.roots.atoms.intern("done");
    let done_val = match get_prop_result(vm, vm.root_at(saved), a_done, None) {
        Ok(v) => v,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    let is_done = unsafe { value_to_bool(vm.heap.cage_base(), done_val) };
    let out = if is_done {
        Value::UNDEFINED
    } else {
        vm.root_at(saved)
    };
    vm.pop_roots(saved);
    Ok(out)
}

#[inline]
fn try_suppress_throw(vm: &mut Vm, suppress: bool, err: Value) -> Result<Value, Value> {
    if suppress && (vm.state.status == DISPATCH_OK || vm.state.status == DISPATCH_THROW) {
        vm.state.status = DISPATCH_OK;
        vm.state.exception = Value::UNDEFINED;
        vm.roots.pending_exception = Value::UNDEFINED;
        vm.last_throw_frames.clear();
        Ok(Value::UNDEFINED)
    } else {
        Err(err)
    }
}

/// Builtins 577 (`IterClose(iterator)`) and 578 (`IterCloseSuppress(iterator)`):
/// ES2024 `IteratorClose(iterator, completion)`.
pub fn builtin_iter_close(vm: &mut Vm, args: &[Value], suppress: bool) -> Result<Value, Value> {
    let iterator = args.first().copied().unwrap_or(Value::UNDEFINED);
    let saved = vm.push_root(iterator);
    let a_ret = vm.roots.atoms.intern("return");
    let ret_fn = match get_prop_result(vm, vm.root_at(saved), a_ret, None) {
        Ok(v) => v,
        Err(e) => {
            vm.pop_roots(saved);
            return try_suppress_throw(vm, suppress, e);
        }
    };
    if ret_fn.is_undefined() || ret_fn.is_null() {
        vm.pop_roots(saved);
        return Ok(Value::UNDEFINED);
    }
    if !crate::proxy::is_callable(vm, ret_fn) {
        vm.pop_roots(saved);
        return if suppress {
            Ok(Value::UNDEFINED)
        } else {
            Err(vm.make_type_error("Iterator return is not callable"))
        };
    }
    let closed = match vm.call_value(ret_fn, vm.root_at(saved), &[]) {
        Ok(v) => v,
        Err(e) => {
            vm.pop_roots(saved);
            return try_suppress_throw(vm, suppress, e);
        }
    };
    vm.pop_roots(saved);
    if !suppress && !closed.is_object() {
        return Err(vm.make_type_error("Iterator return result is not an object"));
    }
    Ok(Value::UNDEFINED)
}

/// Builtin 579 (`IterRest(iterator, next)`): drain remaining iterator values into a new `Array`.
pub fn builtin_iter_rest(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let iterator = args.first().copied().unwrap_or(Value::UNDEFINED);
    let next = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let saved = vm.push_root(iterator);
    let next_r = vm.push_root(next);
    let arr = alloc_array(vm, 4, ElementsKind::PackedValues).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let arr_r = vm.push_root(Value::from_object(arr));
    let a_done = vm.roots.atoms.intern("done");
    let a_val = vm.roots.atoms.intern("value");
    loop {
        let res = match vm.call_value(vm.root_at(next_r), vm.root_at(saved), &[]) {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        if !res.is_object() {
            vm.pop_roots(saved);
            return Err(vm.make_type_error("Iterator result is not an object"));
        }
        let res_r = vm.push_root(res);
        let done_v = match get_prop_result(vm, vm.root_at(res_r), a_done, None) {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        if unsafe { value_to_bool(vm.heap.cage_base(), done_v) } {
            vm.pop_roots(res_r);
            break;
        }
        let val = match get_prop_result(vm, vm.root_at(res_r), a_val, None) {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        vm.pop_roots(res_r);
        let arr_ptr = vm.root_at(arr_r).as_ptr().unwrap();
        if array_push(vm, arr_ptr, val).is_err() {
            vm.pop_roots(saved);
            return Err(vm.make_range_error("Out of memory"));
        }
    }
    let out = vm.root_at(arr_r);
    vm.pop_roots(saved);
    Ok(out)
}

/// Builtin 580 (`DefinePropFast(target, key, value, flags)`): define a data or accessor property
/// without allocating a temporary JS property descriptor object.
///
/// `flags` bitmask:
/// - bit 0 (`1`): `enumerable`
/// - bit 1 (`2`): `configurable`
/// - bit 2 (`4`): `writable` (data property only)
/// - bit 3 (`8`): getter (`get: value`)
/// - bit 4 (`16`): setter (`set: value`)
pub fn builtin_define_prop_fast(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let target = args.first().copied().unwrap_or(Value::UNDEFINED);
    let key = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let value = args.get(2).copied().unwrap_or(Value::UNDEFINED);
    let flags = args.get(3).and_then(|v| v.as_f64()).unwrap_or(0.0) as u32;
    let enumerable = (flags & 1) != 0;
    let configurable = (flags & 2) != 0;
    let writable = (flags & 4) != 0;
    let is_get = (flags & 8) != 0;
    let is_set = (flags & 16) != 0;
    let pd = if is_get {
        ParsedDesc {
            has_value: false,
            value: Value::UNDEFINED,
            has_writable: false,
            writable: false,
            has_enumerable: true,
            enumerable,
            has_configurable: true,
            configurable,
            has_get: true,
            get: value,
            has_set: false,
            set: Value::UNDEFINED,
        }
    } else if is_set {
        ParsedDesc {
            has_value: false,
            value: Value::UNDEFINED,
            has_writable: false,
            writable: false,
            has_enumerable: true,
            enumerable,
            has_configurable: true,
            configurable,
            has_get: false,
            get: Value::UNDEFINED,
            has_set: true,
            set: value,
        }
    } else {
        ParsedDesc {
            has_value: true,
            value,
            has_writable: true,
            writable,
            has_enumerable: true,
            enumerable,
            has_configurable: true,
            configurable,
            has_get: false,
            get: Value::UNDEFINED,
            has_set: false,
            set: Value::UNDEFINED,
        }
    };
    define_property_parsed(vm, target, key, pd)
}

/// Builtin 581 (`CheckNotNullish(val)`): throw `TypeError` when `val` is `null` or `undefined`.
pub fn builtin_check_not_nullish(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let val = args.first().copied().unwrap_or(Value::UNDEFINED);
    if val.is_null() || val.is_undefined() {
        return Err(vm.make_type_error("Cannot destructure or access property of null or undefined"));
    }
    Ok(Value::UNDEFINED)
}
