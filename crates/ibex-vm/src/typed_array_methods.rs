//! ES2024 `%TypedArray%.prototype` methods:
//! `at`, `indexOf`, `lastIndexOf`, `includes`, `join`/`toString`, `copyWithin`, `reverse`,
//! `sort`, `forEach`, `map`, `filter`, `every`, `some`, `find`, `findIndex`, `findLast`,
//! `findLastIndex`, `reduce`, and `reduceRight`.

use crate::builtin_ids::BuiltinId;
use crate::coerce::{to_number, to_string_val};
use crate::string::value_to_bool;
use crate::proxy::is_callable;
use crate::typed_array::{
    is_typed_array_detached, require_typed_array, typed_array_effective_len,
    typed_array_elem_size, typed_array_get_f64, typed_array_get_val, typed_array_set_f64,
    typed_array_set_val,
};
use crate::vm::Vm;
use ibex_heap::{TypedArrayCell, TypedArrayKind};
use ibex_value::{HeapPtr32, Value};
use std::cmp::Ordering;

pub fn dispatch(
    vm: &mut Vm,
    id: BuiltinId,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    match id {
        BuiltinId::TypedArrayAt => ta_at(vm, this_val, args),
        BuiltinId::TypedArrayIndexOf => ta_index_of(vm, this_val, args),
        BuiltinId::TypedArrayLastIndexOf => ta_last_index_of(vm, this_val, args),
        BuiltinId::TypedArrayIncludes => ta_includes(vm, this_val, args),
        BuiltinId::TypedArrayJoin => ta_join(vm, this_val, args),
        BuiltinId::TypedArrayCopyWithin => ta_copy_within(vm, this_val, args),
        BuiltinId::TypedArrayReverse => ta_reverse(vm, this_val),
        BuiltinId::TypedArraySort => ta_sort(vm, this_val, args),
        BuiltinId::TypedArrayForEach => ta_for_each(vm, this_val, args),
        BuiltinId::TypedArrayMap => ta_map(vm, this_val, args),
        BuiltinId::TypedArrayFilter => ta_filter(vm, this_val, args),
        BuiltinId::TypedArrayEvery => ta_every(vm, this_val, args),
        BuiltinId::TypedArraySome => ta_some(vm, this_val, args),
        BuiltinId::TypedArrayFind => ta_find(vm, this_val, args, false, false),
        BuiltinId::TypedArrayFindIndex => ta_find(vm, this_val, args, false, true),
        BuiltinId::TypedArrayFindLast => ta_find(vm, this_val, args, true, false),
        BuiltinId::TypedArrayFindLastIndex => ta_find(vm, this_val, args, true, true),
        BuiltinId::TypedArrayReduce => ta_reduce(vm, this_val, args, false),
        BuiltinId::TypedArrayReduceRight => ta_reduce(vm, this_val, args, true),
        _ => Ok(Value::UNDEFINED),
    }
}

fn is_truthy(vm: &Vm, v: Value) -> bool {
    unsafe { value_to_bool(vm.heap.cage_base(), v) }
}

fn to_int_or_inf(vm: &mut Vm, v: Value) -> Result<f64, Value> {
    let n = to_number(vm, v)?;
    if n.is_nan() || n == 0.0 {
        Ok(0.0)
    } else if n.is_infinite() {
        Ok(n)
    } else {
        Ok(n.trunc())
    }
}

fn get_elem_checked(vm: &mut Vm, ptr: HeapPtr32, idx: usize) -> Result<Value, Value> {
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
    if is_typed_array_detached(vm, ta) {
        Ok(Value::UNDEFINED)
    } else {
        typed_array_get_val(vm, ptr, idx)
    }
}

fn ta_at(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, _, len) = require_typed_array(vm, this_val, "at")?;
    let saved = vm.push_root(this_val);
    let rel = to_int_or_inf(vm, args.first().copied().unwrap_or(Value::UNDEFINED))
        .inspect_err(|_| vm.pop_roots(saved))?;
    let ptr = vm.root_at(saved).as_ptr().unwrap();
    vm.pop_roots(saved);
    let k = if rel >= 0.0 { rel } else { (len as f64) + rel };
    if k < 0.0 || k >= len as f64 || !k.is_finite() {
        return Ok(Value::UNDEFINED);
    }
    get_elem_checked(vm, ptr, k as usize)
}

fn ta_index_of(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, kind, len) = require_typed_array(vm, this_val, "indexOf")?;
    if len == 0 {
        return Ok(Value::from_f64(-1.0));
    }
    let search = args.first().copied().unwrap_or(Value::UNDEFINED);
    let saved = vm.push_root(this_val);
    let r_search = vm.push_root(search);
    let from = if let Some(&fi) = args.get(1) {
        to_int_or_inf(vm, fi).inspect_err(|_| vm.pop_roots(saved))?
    } else {
        0.0
    };
    let ptr = vm.root_at(saved).as_ptr().unwrap();
    let search_live = vm.root_at(r_search);
    if from >= len as f64 {
        vm.pop_roots(saved);
        return Ok(Value::from_f64(-1.0));
    }
    let start = if from >= 0.0 {
        from as usize
    } else {
        ((len as f64) + from).max(0.0) as usize
    };
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
    if is_typed_array_detached(vm, ta) {
        vm.pop_roots(saved);
        return Ok(Value::from_f64(-1.0));
    }
    if matches!(kind, ibex_heap::TypedArrayKind::BigInt64 | ibex_heap::TypedArrayKind::BigUint64) {
        if !search_live.is_bigint() {
            vm.pop_roots(saved);
            return Ok(Value::from_f64(-1.0));
        }
        for i in start..len {
            let p_live = vm.root_at(saved).as_ptr().unwrap();
            let v = typed_array_get_val(vm, p_live, i).inspect_err(|_| vm.pop_roots(saved))?;
            let s_live = vm.root_at(r_search);
            if crate::bigint::bigint_cmp(vm, v.as_ptr().unwrap(), s_live.as_ptr().unwrap()) == std::cmp::Ordering::Equal {
                vm.pop_roots(saved);
                return Ok(Value::from_f64(i as f64));
            }
        }
        vm.pop_roots(saved);
        return Ok(Value::from_f64(-1.0));
    }
    vm.pop_roots(saved);
    if !search_live.is_number() {
        return Ok(Value::from_f64(-1.0));
    }
    let target = search_live.as_f64().unwrap();
    if target.is_nan() {
        return Ok(Value::from_f64(-1.0));
    }
    for i in start..len {
        if typed_array_get_f64(vm, ptr, i) == target {
            return Ok(Value::from_f64(i as f64));
        }
    }
    Ok(Value::from_f64(-1.0))
}

fn ta_last_index_of(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, kind, len) = require_typed_array(vm, this_val, "lastIndexOf")?;
    if len == 0 {
        return Ok(Value::from_f64(-1.0));
    }
    let search = args.first().copied().unwrap_or(Value::UNDEFINED);
    let saved = vm.push_root(this_val);
    let r_search = vm.push_root(search);
    let from = if let Some(&fi) = args.get(1) {
        to_int_or_inf(vm, fi).inspect_err(|_| vm.pop_roots(saved))?
    } else {
        (len as f64) - 1.0
    };
    let ptr = vm.root_at(saved).as_ptr().unwrap();
    let search_live = vm.root_at(r_search);
    let k = if from >= 0.0 {
        from.min((len - 1) as f64)
    } else {
        (len as f64) + from
    };
    if k < 0.0 {
        vm.pop_roots(saved);
        return Ok(Value::from_f64(-1.0));
    }
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
    if is_typed_array_detached(vm, ta) {
        vm.pop_roots(saved);
        return Ok(Value::from_f64(-1.0));
    }
    if matches!(kind, ibex_heap::TypedArrayKind::BigInt64 | ibex_heap::TypedArrayKind::BigUint64) {
        if !search_live.is_bigint() {
            vm.pop_roots(saved);
            return Ok(Value::from_f64(-1.0));
        }
        for i in (0..=(k as usize)).rev() {
            let p_live = vm.root_at(saved).as_ptr().unwrap();
            let v = typed_array_get_val(vm, p_live, i).inspect_err(|_| vm.pop_roots(saved))?;
            let s_live = vm.root_at(r_search);
            if crate::bigint::bigint_cmp(vm, v.as_ptr().unwrap(), s_live.as_ptr().unwrap()) == std::cmp::Ordering::Equal {
                vm.pop_roots(saved);
                return Ok(Value::from_f64(i as f64));
            }
        }
        vm.pop_roots(saved);
        return Ok(Value::from_f64(-1.0));
    }
    vm.pop_roots(saved);
    if !search_live.is_number() {
        return Ok(Value::from_f64(-1.0));
    }
    let target = search_live.as_f64().unwrap();
    if target.is_nan() {
        return Ok(Value::from_f64(-1.0));
    }
    for i in (0..=(k as usize)).rev() {
        if typed_array_get_f64(vm, ptr, i) == target {
            return Ok(Value::from_f64(i as f64));
        }
    }
    Ok(Value::from_f64(-1.0))
}

fn ta_includes(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, kind, len) = require_typed_array(vm, this_val, "includes")?;
    if len == 0 {
        return Ok(Value::FALSE);
    }
    let search = args.first().copied().unwrap_or(Value::UNDEFINED);
    let saved = vm.push_root(this_val);
    let r_search = vm.push_root(search);
    let from = if let Some(&fi) = args.get(1) {
        to_int_or_inf(vm, fi).inspect_err(|_| vm.pop_roots(saved))?
    } else {
        0.0
    };
    let ptr = vm.root_at(saved).as_ptr().unwrap();
    let search_live = vm.root_at(r_search);
    if from >= len as f64 {
        vm.pop_roots(saved);
        return Ok(Value::FALSE);
    }
    let start = if from >= 0.0 {
        from as usize
    } else {
        ((len as f64) + from).max(0.0) as usize
    };
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
    if is_typed_array_detached(vm, ta) {
        vm.pop_roots(saved);
        return Ok(Value::FALSE);
    }
    if matches!(kind, ibex_heap::TypedArrayKind::BigInt64 | ibex_heap::TypedArrayKind::BigUint64) {
        if !search_live.is_bigint() {
            vm.pop_roots(saved);
            return Ok(Value::FALSE);
        }
        for i in start..len {
            let p_live = vm.root_at(saved).as_ptr().unwrap();
            let v = typed_array_get_val(vm, p_live, i).inspect_err(|_| vm.pop_roots(saved))?;
            let s_live = vm.root_at(r_search);
            if crate::bigint::bigint_cmp(vm, v.as_ptr().unwrap(), s_live.as_ptr().unwrap()) == std::cmp::Ordering::Equal {
                vm.pop_roots(saved);
                return Ok(Value::TRUE);
            }
        }
        vm.pop_roots(saved);
        return Ok(Value::FALSE);
    }
    vm.pop_roots(saved);
    if !search_live.is_number() {
        return Ok(Value::FALSE);
    }
    let target = search_live.as_f64().unwrap();
    for i in start..len {
        let v = typed_array_get_f64(vm, ptr, i);
        if (target.is_nan() && v.is_nan()) || v == target {
            return Ok(Value::TRUE);
        }
    }
    Ok(Value::FALSE)
}

fn ta_join(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, _, len) = require_typed_array(vm, this_val, "join")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let sep = match args.first().copied() {
        None => ",".to_owned(),
        Some(v) if v.is_undefined() => ",".to_owned(),
        Some(v) => to_string_val(scope.vm(), v)?,
    };
    let mut out = String::with_capacity(len.saturating_mul(4));
    for i in 0..len {
        if i > 0 {
            out.push_str(&sep);
        }
        let ptr = scope.get_ptr(h_this);
        let detached = unsafe {
            let ta = &*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const TypedArrayCell);
            is_typed_array_detached(scope.vm_ref(), ta)
        };
        if !detached {
            let v = typed_array_get_val(scope.vm(), ptr, i)?;
            let s_item = scope.vm().format_value(v);
            out.push_str(&s_item);
        }
    }
    let s = scope
        .vm()
        .alloc_str(&out)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    Ok(Value::from_string(s))
}

fn ta_copy_within(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, kind, len) = require_typed_array(vm, this_val, "copyWithin")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_a0 = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_a1 = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let h_a2 = scope.root(args.get(2).copied().unwrap_or(Value::UNDEFINED));
    let a0 = scope.get(h_a0);
    let to = crate::typed_array_es2024::ta_relative_index(scope.vm(), a0, 0, len as i64)? as usize;
    let a1 = scope.get(h_a1);
    let from = crate::typed_array_es2024::ta_relative_index(scope.vm(), a1, 0, len as i64)? as usize;
    let a2 = scope.get(h_a2);
    let end =
        crate::typed_array_es2024::ta_relative_index(scope.vm(), a2, len as i64, len as i64)? as usize;
    let ptr = scope.get_ptr(h_this);
    let ta = unsafe { &*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
    if is_typed_array_detached(scope.vm_ref(), ta) {
        return Err(scope
            .vm()
            .make_type_error("Cannot perform copyWithin on a detached ArrayBuffer"));
    }
    let count = end.saturating_sub(from).min(len.saturating_sub(to));
    if count > 0 && from != to {
        let es = typed_array_elem_size(kind);
        unsafe {
            core::ptr::copy(ta.data_ptr.add(from * es), ta.data_ptr.add(to * es), count * es);
        }
    }
    Ok(scope.get(h_this))
}

fn ta_reverse(vm: &mut Vm, this_val: Value) -> Result<Value, Value> {
    let (_, _, len) = require_typed_array(vm, this_val, "reverse")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    for i in 0..(len / 2) {
        let j = len - 1 - i;
        let ptr = scope.get_ptr(h_this);
        let a = typed_array_get_val(scope.vm(), ptr, i)?;
        let h_a = scope.root(a);
        let ptr = scope.get_ptr(h_this);
        let b = typed_array_get_val(scope.vm(), ptr, j)?;
        let ptr = scope.get_ptr(h_this);
        typed_array_set_val(scope.vm(), ptr, i, b)?;
        let ptr = scope.get_ptr(h_this);
        let av = scope.get(h_a);
        typed_array_set_val(scope.vm(), ptr, j, av)?;
    }
    Ok(scope.get(h_this))
}

#[inline]
fn compare_ta_numeric(a: f64, b: f64) -> Ordering {
    match (a.is_nan(), b.is_nan()) {
        (true, true) => Ordering::Equal,
        (true, false) => Ordering::Greater,
        (false, true) => Ordering::Less,
        (false, false) => {
            if a < b {
                Ordering::Less
            } else if a > b {
                Ordering::Greater
            } else if a == 0.0 {
                match (a.is_sign_negative(), b.is_sign_negative()) {
                    (true, false) => Ordering::Less,
                    (false, true) => Ordering::Greater,
                    _ => Ordering::Equal,
                }
            } else {
                Ordering::Equal
            }
        }
    }
}

pub(crate) fn sort_bigint_typed_array(
    vm: &mut Vm,
    src_val: Value,
    dst_val: Value,
    kind: TypedArrayKind,
    len: usize,
    cmp_fn: Value,
) -> Result<Value, Value> {
    let signed = kind == TypedArrayKind::BigInt64;
    let src_ptr = src_val.as_ptr().unwrap();
    let mut vals: Vec<u64> = {
        let ta = unsafe { &*(vm.heap.ptr_to_raw(src_ptr) as *const TypedArrayCell) };
        let eff = len.min(typed_array_effective_len(vm, ta));
        let mut v = Vec::with_capacity(eff);
        for i in 0..eff {
            v.push(unsafe { core::ptr::read_unaligned((ta.data_ptr as *const u64).add(i)) });
        }
        v
    };
    let mut scope = vm.root_scope();
    let h_dst = scope.root(dst_val);
    let h_cmp = scope.root(cmp_fn);
    if cmp_fn.is_undefined() {
        if signed {
            vals.sort_by_key(|&a| a as i64);
        } else {
            vals.sort_unstable();
        }
    } else {
        let n = vals.len();
        let mut buf = vec![0u64; n];
        let mut width = 1usize;
        while width < n {
            let mut start = 0;
            while start < n {
                let mid = (start + width).min(n);
                let end = (start + 2 * width).min(n);
                let (mut l, mut r, mut k) = (start, mid, start);
                while l < mid && r < end {
                    let a_bi = if signed {
                        crate::bigint::BigIntVal::from_i64(vals[l] as i64)
                    } else {
                        crate::bigint::BigIntVal::from_u64(vals[l])
                    };
                    let b_bi = if signed {
                        crate::bigint::BigIntVal::from_i64(vals[r] as i64)
                    } else {
                        crate::bigint::BigIntVal::from_u64(vals[r])
                    };
                    let a_val = crate::bigint::alloc_bigint(scope.vm(), &a_bi)
                        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                    let h_a = scope.root(a_val);
                    let b_val = crate::bigint::alloc_bigint(scope.vm(), &b_bi)
                        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                    let a_live = scope.get(h_a);
                    let cmp_live = scope.get(h_cmp);
                    let res = scope.vm().call_value(cmp_live, Value::UNDEFINED, &[a_live, b_val])?;
                    let d = to_number(scope.vm(), res)?;
                    if d.is_nan() || d <= 0.0 {
                        buf[k] = vals[l];
                        l += 1;
                    } else {
                        buf[k] = vals[r];
                        r += 1;
                    }
                    k += 1;
                }
                while l < mid {
                    buf[k] = vals[l];
                    l += 1;
                    k += 1;
                }
                while r < end {
                    buf[k] = vals[r];
                    r += 1;
                    k += 1;
                }
                vals[start..end].copy_from_slice(&buf[start..end]);
                start += 2 * width;
            }
            width *= 2;
        }
    }
    let live_dst = scope.get(h_dst);
    let dst_ptr = live_dst.as_ptr().unwrap();
    let ta = unsafe { &*(scope.vm_ref().heap.ptr_to_raw(dst_ptr) as *const TypedArrayCell) };
    if !is_typed_array_detached(scope.vm_ref(), ta) {
        let eff = vals.len().min(typed_array_effective_len(scope.vm_ref(), ta));
        for (i, &u) in vals.iter().take(eff).enumerate() {
            unsafe { core::ptr::write_unaligned((ta.data_ptr as *mut u64).add(i), u) };
        }
    }
    Ok(live_dst)
}

fn ta_sort(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let cmp_fn = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !cmp_fn.is_undefined() && !is_callable(vm, cmp_fn) {
        return Err(vm.make_type_error("TypedArray.prototype.sort comparator is not a function"));
    }
    let (ptr, kind, len) = require_typed_array(vm, this_val, "sort")?;
    if matches!(kind, TypedArrayKind::BigInt64 | TypedArrayKind::BigUint64) {
        return sort_bigint_typed_array(vm, this_val, this_val, kind, len, cmp_fn);
    }
    let mut vals: Vec<f64> = (0..len).map(|i| typed_array_get_f64(vm, ptr, i)).collect();
    if cmp_fn.is_undefined() {
        vals.sort_by(|a, b| compare_ta_numeric(*a, *b));
        for (i, v) in vals.into_iter().enumerate() {
            typed_array_set_f64(vm, ptr, i, v);
        }
        return Ok(this_val);
    }
    // Stable insertion/merge sort when a JS comparefn is supplied
    let saved = vm.push_root(this_val);
    let r_cmp = vm.push_root(cmp_fn);
    let mut buf = vec![0.0; len];
    let mut width = 1usize;
    while width < len {
        let mut start = 0;
        while start < len {
            let mid = (start + width).min(len);
            let end = (start + 2 * width).min(len);
            let (mut l, mut r, mut k) = (start, mid, start);
            while l < mid && r < end {
                let cmp_live = vm.root_at(r_cmp);
                let res = vm
                    .call_value(
                        cmp_live,
                        Value::UNDEFINED,
                        &[Value::from_f64(vals[l]), Value::from_f64(vals[r])],
                    )
                    .inspect_err(|_| vm.pop_roots(saved))?;
                let d = to_number(vm, res).inspect_err(|_| vm.pop_roots(saved))?;
                if d.is_nan() || d <= 0.0 {
                    buf[k] = vals[l];
                    l += 1;
                } else {
                    buf[k] = vals[r];
                    r += 1;
                }
                k += 1;
            }
            while l < mid {
                buf[k] = vals[l];
                l += 1;
                k += 1;
            }
            while r < end {
                buf[k] = vals[r];
                r += 1;
                k += 1;
            }
            vals[start..end].copy_from_slice(&buf[start..end]);
            start += 2 * width;
        }
        width *= 2;
    }
    let live_this = vm.root_at(saved);
    let ptr_live = live_this.as_ptr().unwrap();
    vm.pop_roots(saved);
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr_live) as *const TypedArrayCell) };
    if !is_typed_array_detached(vm, ta) {
        for (i, v) in vals.into_iter().enumerate() {
            typed_array_set_f64(vm, ptr_live, i, v);
        }
    }
    Ok(live_this)
}

fn require_callback(vm: &mut Vm, args: &[Value], method: &str) -> Result<(Value, Value), Value> {
    let cb = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !is_callable(vm, cb) {
        return Err(vm.make_type_error(&format!(
            "TypedArray.prototype.{method} callback is not a function"
        )));
    }
    let this_arg = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    Ok((cb, this_arg))
}

fn ta_for_each(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, _, len) = require_typed_array(vm, this_val, "forEach")?;
    let (cb, this_arg) = require_callback(vm, args, "forEach")?;
    let saved = vm.push_root(this_val);
    let r_cb = vm.push_root(cb);
    let r_this = vm.push_root(this_arg);
    for i in 0..len {
        let ta_val = vm.root_at(saved);
        let elem = get_elem_checked(vm, ta_val.as_ptr().unwrap(), i)
            .inspect_err(|_| vm.pop_roots(saved))?;
        let ta_val = vm.root_at(saved);
        let cb_live = vm.root_at(r_cb);
        let th_live = vm.root_at(r_this);
        vm.call_value(cb_live, th_live, &[elem, Value::from_f64(i as f64), ta_val])
            .inspect_err(|_| vm.pop_roots(saved))?;
    }
    vm.pop_roots(saved);
    Ok(Value::UNDEFINED)
}

fn ta_map(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, kind, len) = require_typed_array(vm, this_val, "map")?;
    let (cb, this_arg) = require_callback(vm, args, "map")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_cb = scope.root(cb);
    let h_ta = scope.root(this_arg);
    let tv = scope.get(h_this);
    let out = crate::typed_array_es2024::typed_array_species_create(
        scope.vm(),
        tv,
        kind,
        &[Value::from_f64(len as f64)],
        Some(len),
    )?;
    let h_out = scope.root(out);
    for i in 0..len {
        let ta_val = scope.get(h_this);
        let elem = get_elem_checked(scope.vm(), ta_val.as_ptr().unwrap(), i)?;
        let ta_val = scope.get(h_this);
        let cb_live = scope.get(h_cb);
        let th_live = scope.get(h_ta);
        let mapped = scope
            .vm()
            .call_value(cb_live, th_live, &[elem, Value::from_f64(i as f64), ta_val])?;
        let out_ptr = scope.get_ptr(h_out);
        typed_array_set_val(scope.vm(), out_ptr, i, mapped)?;
    }
    Ok(scope.get(h_out))
}

fn ta_filter(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, kind, len) = require_typed_array(vm, this_val, "filter")?;
    let (cb, this_arg) = require_callback(vm, args, "filter")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_cb = scope.root(cb);
    let h_ta = scope.root(this_arg);
    let mut kept = Vec::new();
    for i in 0..len {
        let ta_val = scope.get(h_this);
        let elem = get_elem_checked(scope.vm(), ta_val.as_ptr().unwrap(), i)?;
        let h_el = scope.root(elem);
        let ta_val = scope.get(h_this);
        let cb_live = scope.get(h_cb);
        let th_live = scope.get(h_ta);
        let keep = scope
            .vm()
            .call_value(cb_live, th_live, &[elem, Value::from_f64(i as f64), ta_val])?;
        if is_truthy(scope.vm_ref(), keep) {
            kept.push(h_el);
        }
    }
    let tv = scope.get(h_this);
    let out = crate::typed_array_es2024::typed_array_species_create(
        scope.vm(),
        tv,
        kind,
        &[Value::from_f64(kept.len() as f64)],
        Some(kept.len()),
    )?;
    let h_out = scope.root(out);
    for (i, hv) in kept.into_iter().enumerate() {
        let v = scope.get(hv);
        let out_ptr = scope.get_ptr(h_out);
        typed_array_set_val(scope.vm(), out_ptr, i, v)?;
    }
    Ok(scope.get(h_out))
}

fn ta_every(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, _, len) = require_typed_array(vm, this_val, "every")?;
    let (cb, this_arg) = require_callback(vm, args, "every")?;
    let saved = vm.push_root(this_val);
    let r_cb = vm.push_root(cb);
    let r_this = vm.push_root(this_arg);
    for i in 0..len {
        let ta_val = vm.root_at(saved);
        let elem = get_elem_checked(vm, ta_val.as_ptr().unwrap(), i)
            .inspect_err(|_| vm.pop_roots(saved))?;
        let ta_val = vm.root_at(saved);
        let cb_live = vm.root_at(r_cb);
        let th_live = vm.root_at(r_this);
        let ok = vm
            .call_value(cb_live, th_live, &[elem, Value::from_f64(i as f64), ta_val])
            .inspect_err(|_| vm.pop_roots(saved))?;
        if !is_truthy(vm, ok) {
            vm.pop_roots(saved);
            return Ok(Value::FALSE);
        }
    }
    vm.pop_roots(saved);
    Ok(Value::TRUE)
}

fn ta_some(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, _, len) = require_typed_array(vm, this_val, "some")?;
    let (cb, this_arg) = require_callback(vm, args, "some")?;
    let saved = vm.push_root(this_val);
    let r_cb = vm.push_root(cb);
    let r_this = vm.push_root(this_arg);
    for i in 0..len {
        let ta_val = vm.root_at(saved);
        let elem = get_elem_checked(vm, ta_val.as_ptr().unwrap(), i)
            .inspect_err(|_| vm.pop_roots(saved))?;
        let ta_val = vm.root_at(saved);
        let cb_live = vm.root_at(r_cb);
        let th_live = vm.root_at(r_this);
        let ok = vm
            .call_value(cb_live, th_live, &[elem, Value::from_f64(i as f64), ta_val])
            .inspect_err(|_| vm.pop_roots(saved))?;
        if is_truthy(vm, ok) {
            vm.pop_roots(saved);
            return Ok(Value::TRUE);
        }
    }
    vm.pop_roots(saved);
    Ok(Value::FALSE)
}

fn ta_find(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
    reverse: bool,
    return_index: bool,
) -> Result<Value, Value> {
    let name = match (reverse, return_index) {
        (false, false) => "find",
        (false, true) => "findIndex",
        (true, false) => "findLast",
        (true, true) => "findLastIndex",
    };
    let (_, _, len) = require_typed_array(vm, this_val, name)?;
    let (cb, this_arg) = require_callback(vm, args, name)?;
    let saved = vm.push_root(this_val);
    let r_cb = vm.push_root(cb);
    let r_this = vm.push_root(this_arg);
    for step in 0..len {
        let i = if reverse { len - 1 - step } else { step };
        let ta_val = vm.root_at(saved);
        let elem = get_elem_checked(vm, ta_val.as_ptr().unwrap(), i)
            .inspect_err(|_| vm.pop_roots(saved))?;
        let r_elem = vm.push_root(elem);
        let ta_val = vm.root_at(saved);
        let cb_live = vm.root_at(r_cb);
        let th_live = vm.root_at(r_this);
        let ok = vm
            .call_value(cb_live, th_live, &[vm.root_at(r_elem), Value::from_f64(i as f64), ta_val])
            .inspect_err(|_| vm.pop_roots(saved))?;
        let found_val = vm.root_at(r_elem);
        vm.pop_roots(r_elem);
        if is_truthy(vm, ok) {
            vm.pop_roots(saved);
            return Ok(if return_index {
                Value::from_f64(i as f64)
            } else {
                found_val
            });
        }
    }
    vm.pop_roots(saved);
    Ok(if return_index {
        Value::from_f64(-1.0)
    } else {
        Value::UNDEFINED
    })
}

fn ta_reduce(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
    right: bool,
) -> Result<Value, Value> {
    let name = if right { "reduceRight" } else { "reduce" };
    let (_ptr, _, len) = require_typed_array(vm, this_val, name)?;
    let cb = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !is_callable(vm, cb) {
        return Err(vm.make_type_error(&format!(
            "TypedArray.prototype.{name} callback is not a function"
        )));
    }
    let has_init = args.len() >= 2;
    if !has_init && len == 0 {
        return Err(vm.make_type_error("Reduce of empty typed array with no initial value"));
    }
    let saved = vm.push_root(this_val);
    let r_cb = vm.push_root(cb);
    let (init_acc, start_step) = if has_init {
        (args[1], 0usize)
    } else {
        let first_idx = if right { len - 1 } else { 0 };
        let first_v = typed_array_get_val(vm, vm.root_at(saved).as_ptr().unwrap(), first_idx)
            .inspect_err(|_| vm.pop_roots(saved))?;
        (first_v, 1usize)
    };
    let r_acc = vm.push_root(init_acc);
    for step in start_step..len {
        let i = if right { len - 1 - step } else { step };
        let ta_val = vm.root_at(saved);
        let elem = get_elem_checked(vm, ta_val.as_ptr().unwrap(), i)
            .inspect_err(|_| vm.pop_roots(saved))?;
        let ta_val = vm.root_at(saved);
        let acc = vm.root_at(r_acc);
        let cb_live = vm.root_at(r_cb);
        let next = vm
            .call_value(
                cb_live,
                Value::UNDEFINED,
                &[acc, elem, Value::from_f64(i as f64), ta_val],
            )
            .inspect_err(|_| vm.pop_roots(saved))?;
        vm.roots.handles[r_acc] = next;
    }
    let res = vm.root_at(r_acc);
    vm.pop_roots(saved);
    Ok(res)
}
