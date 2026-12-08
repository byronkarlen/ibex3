//! Runtime slow paths & builtins for IBC v2 compact opcodes:
//! `ThrowError`, `RequireObject`, `IterOpen`, `IterNext`, `IterClose`, `IterRest` (575),
//! and `DefineOwn`.
//!
//! @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — compact fused opcodes

use crate::abi::{DISPATCH_BUDGET, DISPATCH_OK, DISPATCH_OOM, VmState};
use crate::builtins::BuiltinId;
use crate::collections::collections_builtins::is_intrinsic_native;
use crate::object::{alloc_array, array_push, get_prop_result};
use crate::slow::{set_throw, settle_slow_call, vm_from_state};
use crate::string::value_to_bool;
use crate::symbol::SYM_ITERATOR;
use crate::vm::Vm;
use ibex_heap::ElementsKind;
use ibex_value::Value;

/// `GetIterator(src, sync)`: call `src[Symbol.iterator]` and require an object result.
pub fn iter_open(vm: &mut Vm, src: Value) -> Result<Value, Value> {
    if src.is_null() || src.is_undefined() {
        return Err(vm.make_type_error("Cannot read properties of null or undefined"));
    }
    let saved = vm.push_root(src);
    let a_iter = vm.roots.atoms.intern_symbol(SYM_ITERATOR);
    let res = match get_prop_result(vm, src, a_iter, None) {
        Ok(method) => vm.call_value(method, vm.root_at(saved), &[]),
        Err(e) => Err(e),
    };
    vm.pop_roots(saved);
    let iterator = res?;
    if !iterator.is_object() {
        return Err(vm.make_type_error("Result of the Symbol.iterator method is not an object"));
    }
    Ok(iterator)
}

/// `IteratorStep` + `IteratorValue`: `Ok(None)` once `result.done` is truthy.
pub fn iter_next(vm: &mut Vm, iter: Value, next: Value) -> Result<Option<Value>, Value> {
    if is_intrinsic_native(vm, next, BuiltinId::IteratorNext) {
        return crate::iter_ops::step_iterator_raw(vm, iter);
    }
    let result = vm.call_value(next, iter, &[])?;
    if !result.is_object() {
        return Err(vm.make_type_error("Iterator result is not an object"));
    }
    let saved = vm.push_root(result);
    let a_done = vm.wk.done;
    let out = match get_prop_result(vm, result, a_done, None) {
        Ok(done) if unsafe { value_to_bool(vm.heap.cage_base(), done) } => Ok(None),
        Ok(_) => {
            let a_value = vm.wk.value;
            get_prop_result(vm, vm.root_at(saved), a_value, None).map(Some)
        }
        Err(e) => Err(e),
    };
    vm.pop_roots(saved);
    out
}

/// `IteratorClose` for normal (`suppress == false`) or abrupt (`suppress == true`) completions.
pub fn iter_close(vm: &mut Vm, iter: Value, suppress: bool) -> Result<(), Value> {
    let saved = vm.push_root(iter);
    let a_return = vm.wk.return_;
    let method = match get_prop_result(vm, iter, a_return, None) {
        Ok(m) => m,
        Err(e) => {
            vm.pop_roots(saved);
            if suppress && vm.state.status != DISPATCH_OOM && vm.state.status != DISPATCH_BUDGET {
                vm.state.status = DISPATCH_OK;
                vm.state.exception = Value::UNDEFINED;
                vm.roots.pending_exception = Value::UNDEFINED;
                return Ok(());
            }
            return Err(e);
        }
    };
    if method.is_null() || method.is_undefined() {
        vm.pop_roots(saved);
        return Ok(());
    }
    if !crate::proxy::is_callable(vm, method) {
        vm.pop_roots(saved);
        if suppress {
            return Ok(());
        }
        return Err(vm.make_type_error("Iterator return is not callable"));
    }
    let res = vm.call_value(method, vm.root_at(saved), &[]);
    vm.pop_roots(saved);
    match res {
        Ok(v) => {
            if !suppress && !v.is_object() {
                return Err(vm.make_type_error("Iterator return result is not an object"));
            }
            Ok(())
        }
        Err(e) => {
            if suppress && vm.state.status != DISPATCH_OOM && vm.state.status != DISPATCH_BUDGET {
                vm.state.status = DISPATCH_OK;
                vm.state.exception = Value::UNDEFINED;
                vm.roots.pending_exception = Value::UNDEFINED;
                return Ok(());
            }
            Err(e)
        }
    }
}

/// Builtin 575 (`IterRest(iter, next)`): drain remaining items from an already-open iterator
/// into a fresh JS array (`const [a, ...rest] = xs`).
pub fn builtin_iter_rest(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let iter = args.first().copied().unwrap_or(Value::UNDEFINED);
    let next = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let saved = vm.push_root(iter);
    vm.push_root(next);
    let arr = alloc_array(vm, 0, ElementsKind::PackedDouble).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let arr_r = vm.push_root(Value::from_object(arr));
    let mut steps = 0u64;
    loop {
        let cur_iter = vm.root_at(saved);
        let cur_next = vm.root_at(saved + 1);
        match iter_next(vm, cur_iter, cur_next) {
            Ok(Some(v)) => {
                let vr = vm.push_root(v);
                let arr_ptr = vm.root_at(arr_r).as_ptr().unwrap();
                let res = array_push(vm, arr_ptr, vm.root_at(vr));
                vm.pop_roots(vr);
                if res.is_err() {
                    vm.pop_roots(saved);
                    return Err(vm.make_range_error("Out of memory"));
                }
                steps += 1;
                if steps.is_multiple_of(32) && vm.charge_runtime_fuel(4).is_err() {
                    vm.pop_roots(saved);
                    return Err(Value::UNDEFINED);
                }
            }
            Ok(None) => {
                let out = vm.root_at(arr_r);
                vm.pop_roots(saved);
                return Ok(out);
            }
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        }
    }
}

/// `DefineOwn obj, key, val, flags`: define an own property descriptor immune to `globalThis.Object`
/// and `Object.prototype` setter tampering.
///
/// @ref LLP 0007.026#3-settled-design — zero-descriptor DefineOwn & CreateDataProperty fast path
pub fn define_own(vm: &mut Vm, obj: Value, key: Value, val: Value, flags: u8) -> Result<(), Value> {
    use ibex_bc::spec::{
        DEFINE_ENUMERABLE, DEFINE_HAS_WRITABLE, DEFINE_KIND_GET, DEFINE_KIND_MASK,
        DEFINE_KIND_SET, DEFINE_KIND_VALUE, DEFINE_NON_CONFIGURABLE, DEFINE_WRITABLE,
    };
    const FLAGS_CREATE_DATA_PROP: u8 =
        DEFINE_KIND_VALUE | DEFINE_ENUMERABLE | DEFINE_HAS_WRITABLE | DEFINE_WRITABLE;
    if !obj.is_object() {
        return Err(vm.make_type_error("Object.defineProperty called on non-object"));
    }
    let mut scope = vm.root_scope();
    let h_obj = scope.root(obj);
    let h_key = scope.root(key);
    let h_val = scope.root(val);
    let key_live = scope.get(h_key);
    let atom = crate::es2024_wave2::to_property_key_atom(scope.vm(), key_live)?;
    let o_live = scope.get(h_obj);
    let k_live = scope.get(h_key);
    let v_live = scope.get(h_val);
    if flags == FLAGS_CREATE_DATA_PROP {
        return crate::builtins::create_data_property_by_atom(
            scope.vm(),
            o_live,
            Some(k_live),
            atom,
            v_live,
        )
        .map(|_| ());
    }
    let kind = flags & DEFINE_KIND_MASK;
    let has_writable = (flags & DEFINE_HAS_WRITABLE) != 0;
    let is_val = kind != DEFINE_KIND_GET && kind != DEFINE_KIND_SET;
    let pd = crate::descriptor::ParsedDesc {
        has_value: is_val,
        value: if is_val { v_live } else { Value::UNDEFINED },
        has_writable,
        writable: has_writable && (flags & DEFINE_WRITABLE) != 0,
        has_enumerable: true,
        enumerable: (flags & DEFINE_ENUMERABLE) != 0,
        has_configurable: true,
        configurable: (flags & DEFINE_NON_CONFIGURABLE) == 0,
        has_get: kind == DEFINE_KIND_GET,
        get: if kind == DEFINE_KIND_GET { v_live } else { Value::UNDEFINED },
        has_set: kind == DEFINE_KIND_SET,
        set: if kind == DEFINE_KIND_SET { v_live } else { Value::UNDEFINED },
    };
    crate::descriptor::define_property_parsed(scope.vm(), o_live, k_live, atom, pd, None)
        .map(|_| ())
}

/// `ThrowError kind, sid`: construct the intrinsic error and leave it as pending exception.
#[unsafe(no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn ibex_slow_throw_error(state: *mut VmState, kind: u32, str_id: u32) {
    let vm = unsafe { vm_from_state(state) };
    let id = match kind as u8 {
        ibex_bc::spec::ERROR_KIND_TYPE => BuiltinId::TypeErrorCtor,
        ibex_bc::spec::ERROR_KIND_RANGE => BuiltinId::RangeErrorCtor,
        ibex_bc::spec::ERROR_KIND_REFERENCE => BuiltinId::ReferenceErrorCtor,
        ibex_bc::spec::ERROR_KIND_SYNTAX => BuiltinId::SyntaxErrorCtor,
        _ => BuiltinId::ErrorCtor,
    };
    let msg = match vm.get_mod_string(str_id) {
        Ok(ptr) => Value::from_string(ptr),
        Err(_) => {
            vm.state.status = DISPATCH_OOM;
            return;
        }
    };
    let exc = match crate::es2024_wave::builtin_error_ctor(vm, id, &[msg]) {
        Ok(e) | Err(e) => e,
    };
    set_throw(vm, exc);
}

/// `RequireObject src` slow path when `src` is `null` or `undefined`.
#[unsafe(no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn ibex_slow_require_object(state: *mut VmState) {
    let vm = unsafe { vm_from_state(state) };
    let exc = vm.make_type_error("Cannot destructure property of undefined or null");
    set_throw(vm, exc);
}

#[unsafe(no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn ibex_slow_iter_open(state: *mut VmState, src_raw: u64) -> u64 {
    let vm = unsafe { vm_from_state(state) };
    let res = iter_open(vm, Value(src_raw));
    settle_slow_call(vm, res)
}

/// Writes the step value (or `undefined`) to `*out` and returns 1 when the iterator is done.
#[unsafe(no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn ibex_slow_iter_next(
    state: *mut VmState,
    iter_raw: u64,
    next_raw: u64,
    out: *mut u64,
) -> u32 {
    let vm = unsafe { vm_from_state(state) };
    let (value, done) = match iter_next(vm, Value(iter_raw), Value(next_raw)) {
        Ok(step) => {
            let _ = vm.end_turn_if_spent();
            (step.unwrap_or(Value::UNDEFINED), u32::from(step.is_none()))
        }
        Err(e) => {
            set_throw(vm, e);
            (Value::UNDEFINED, 0)
        }
    };
    unsafe { *out = value.raw() };
    done
}

#[unsafe(no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn ibex_slow_iter_close(state: *mut VmState, iter_raw: u64, flags: u32) {
    let vm = unsafe { vm_from_state(state) };
    let res = iter_close(vm, Value(iter_raw), flags != 0).map(|()| Value::UNDEFINED);
    settle_slow_call(vm, res);
}

#[unsafe(no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn ibex_slow_define_own(
    state: *mut VmState,
    obj_raw: u64,
    key_raw: u64,
    val_raw: u64,
    flags: u32,
) {
    let vm = unsafe { vm_from_state(state) };
    vm.slow_stats.define_own += 1;
    let res = define_own(vm, Value(obj_raw), Value(key_raw), Value(val_raw), flags as u8)
        .map(|()| Value::UNDEFINED);
    settle_slow_call(vm, res);
}
