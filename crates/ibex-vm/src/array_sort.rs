//! Generic ES2024 `Array.prototype.sort` and `Array.prototype.toSorted`.

use super::*;

pub fn builtin_array_to_sorted(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let arg0 = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !arg0.is_undefined() && !crate::proxy::is_callable(vm, arg0) {
        return Err(
            vm.make_type_error("The comparison function must be either a function or undefined")
        );
    }
    let mut scope = vm.root_scope();
    let h_cmp = scope.root(arg0);
    let this_val = require_coercible(scope.vm(), this_val, "toSorted")?;
    let h_this = scope.root(this_val);
    let len = to_length(scope.vm(), this_val)?;
    if len > u32::MAX as u64 {
        return Err(scope.vm().make_range_error("Invalid array length"));
    }
    let out = alloc_array(
        scope.vm(),
        (len as usize).min(1024),
        ElementsKind::PackedValues,
    )
    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_out = scope.root(Value::from_object(out));
    for i in 0..len {
        charge_loop_fuel(scope.vm(), i)?;
        let tv = scope.get(h_this);
        let v = elem_get(scope.vm(), tv, i)?;
        let o = scope.get_ptr(h_out);
        array_push(scope.vm(), o, v).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    }
    let cloned = scope.get(h_out);
    let cmp = scope.get(h_cmp);
    crate::builtins::call_builtin(
        scope.vm(),
        crate::builtins::BuiltinId::ArraySort,
        cloned,
        &[cmp],
        0,
    )
}

enum SortKey<'vm> {
    Vm(crate::root::Handle<'vm>),
    Text(Vec<u16>),
}

fn sort_key_of<'vm>(
    scope: &mut crate::root::RootScope<'vm>,
    prim: Value,
) -> Result<SortKey<'vm>, Value> {
    if prim.is_string() {
        return Ok(SortKey::Vm(scope.root(prim)));
    }
    if prim.is_symbol() {
        return Err(scope
            .vm()
            .make_type_error("Cannot convert a Symbol value to a string"));
    }
    let text = scope.vm().format_primitive(prim);
    if !prim.is_bigint() {
        return Ok(SortKey::Text(text.encode_utf16().collect()));
    }
    let ptr = scope
        .vm()
        .alloc_str(&text)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    Ok(SortKey::Vm(scope.root(Value::from_string(ptr))))
}

fn sort_key_cmp(
    scope: &crate::root::RootScope<'_>,
    a: &SortKey<'_>,
    b: &SortKey<'_>,
) -> core::cmp::Ordering {
    use crate::string::{heap_string_cmp_units, heap_strings_cmp};
    let heap = &scope.vm_ref().heap;
    unsafe {
        match (a, b) {
            (SortKey::Vm(x), SortKey::Vm(y)) => {
                heap_strings_cmp(heap, scope.get_ptr(*x), scope.get_ptr(*y))
            }
            (SortKey::Vm(x), SortKey::Text(y)) => heap_string_cmp_units(heap, scope.get_ptr(*x), y),
            (SortKey::Text(x), SortKey::Vm(y)) => {
                heap_string_cmp_units(heap, scope.get_ptr(*y), x).reverse()
            }
            (SortKey::Text(x), SortKey::Text(y)) => x.cmp(y),
        }
    }
}

pub fn builtin_array_sort(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let arg0 = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !arg0.is_undefined() && !crate::proxy::is_callable(vm, arg0) {
        return Err(
            vm.make_type_error("The comparison function must be either a function or undefined")
        );
    }
    let mut scope = vm.root_scope();
    let h_cmp = scope.root(arg0);
    let this_val = require_coercible(scope.vm(), this_val, "sort")?;
    let h_this = scope.root(this_val);
    let len = to_length(scope.vm(), this_val)?;
    if len <= 1 {
        return Ok(scope.get(h_this));
    }
    let len_usize = len.min(10_000_000) as usize;
    let mut elem_handles = Vec::with_capacity(len_usize.min(1024));
    let mut undef_count = 0usize;
    let mut sparse_indices: Option<Vec<u64>> = None;
    if len > 65_536
        && let Some(arr_ptr) = is_array_cell(scope.vm_ref(), scope.get(h_this))
    {
        // Fast sparse collection for huge sparse ArrayCell (avoids O(2^32) scan).
        let (dense_len, props_ptr) = unsafe {
            let arr = &*(scope.vm_ref().heap.ptr_to_raw(arr_ptr) as *const ibex_heap::ArrayCell);
            let dlen = if arr.storage.is_null() {
                0usize
            } else if arr.header.aux() == (ElementsKind::PackedDouble as u16) {
                (*(scope.vm_ref().heap.ptr_to_raw(arr.storage)
                    as *const ibex_heap::DoubleArrayCell))
                    .len as usize
            } else {
                (*(scope.vm_ref().heap.ptr_to_raw(arr.storage)
                    as *const ibex_heap::SmallValueArrayCell))
                    .len as usize
            };
            (dlen.min(len as usize), arr.props)
        };
        let mut present = Vec::new();
        for i in 0..dense_len {
            if array_has(scope.vm_ref(), arr_ptr, i) {
                present.push(i as u64);
            }
        }
        if !props_ptr.is_null() {
            let ps = unsafe {
                (*(scope.vm_ref().heap.ptr_to_raw(props_ptr) as *const ibex_heap::ObjectCell))
                    .header
                    .extra
            };
            for (atom, _) in scope.vm_ref().shapes.own_keys_in_order(ps) {
                if let Some(i) = crate::descriptor::parse_array_index_str(
                    scope.vm_ref().roots.atoms.get_str(atom),
                ) && (i as u64) < len
                    && (i as usize) >= dense_len
                {
                    present.push(i as u64);
                }
            }
            present.sort_unstable();
            present.dedup();
        }
        for &i in &present {
            let tv = scope.get(h_this);
            let v = elem_get(scope.vm(), tv, i)?;
            if v.is_undefined() {
                undef_count += 1;
            } else {
                elem_handles.push(scope.root(v));
            }
        }
        sparse_indices = Some(present);
    } else {
        for i in 0..len {
            charge_loop_fuel(scope.vm(), i)?;
            let tv = scope.get(h_this);
            if !elem_has(scope.vm(), tv, i)? {
                continue;
            }
            let tv = scope.get(h_this);
            let v = elem_get(scope.vm(), tv, i)?;
            if v.is_undefined() {
                undef_count += 1;
            } else {
                elem_handles.push(scope.root(v));
            }
        }
    }
    let item_count = elem_handles.len();
    if item_count > 1 {
        if scope.get(h_cmp).is_undefined() {
            let mut keys =
                crate::root::VmScratch::try_with_capacity(&mut scope.vm().heap, item_count)
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            for &h in &elem_handles {
                let v = scope.get(h);
                let key = if v.is_string() {
                    SortKey::Vm(h)
                } else {
                    let prim = match crate::coerce::to_primitive(
                        scope.vm(),
                        v,
                        crate::coerce::PrimHint::String,
                    ) {
                        Ok(p) => p,
                        Err(e) => {
                            keys.release(&mut scope.vm().heap);
                            return Err(e);
                        }
                    };
                    match sort_key_of(&mut scope, prim) {
                        Ok(k) => k,
                        Err(e) => {
                            keys.release(&mut scope.vm().heap);
                            return Err(e);
                        }
                    }
                };
                if keys.try_push(&mut scope.vm().heap, key).is_err() {
                    keys.release(&mut scope.vm().heap);
                    return Err(scope.vm().make_range_error("Out of memory"));
                }
            }
            // @ref LLP 0015#42-honest-crust-kernel-tcb--sound-short-borrow-locala-api-piloted-first — Local<'a> + VmScratch 3-file pilot (array_generic)
            let mut order =
                match crate::root::VmScratch::try_with_capacity(&mut scope.vm().heap, item_count) {
                    Ok(o) => o,
                    Err(_) => {
                        keys.release(&mut scope.vm().heap);
                        return Err(scope.vm().make_range_error("Out of memory"));
                    }
                };
            for i in 0..item_count {
                let _ = order.try_push(&mut scope.vm().heap, i);
            }
            order.sort_by(|&a, &b| sort_key_cmp(&scope, &keys[a], &keys[b]));
            keys.release(&mut scope.vm().heap);
            let mut reordered =
                match crate::root::VmScratch::try_with_capacity(&mut scope.vm().heap, item_count) {
                    Ok(r) => r,
                    Err(_) => {
                        order.release(&mut scope.vm().heap);
                        return Err(scope.vm().make_range_error("Out of memory"));
                    }
                };
            for idx in order.into_iter_releasing(&mut scope.vm().heap) {
                let _ = reordered.try_push(&mut scope.vm().heap, elem_handles[idx]);
            }
            elem_handles.clear();
            elem_handles.extend(reordered.into_iter_releasing(&mut scope.vm().heap));
        } else {
            let mut order =
                crate::root::VmScratch::try_with_capacity(&mut scope.vm().heap, item_count)
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            for i in 0..item_count {
                let _ = order.try_push(&mut scope.vm().heap, i);
            }
            let mut scratch = match crate::root::VmScratch::try_from_elem(
                &mut scope.vm().heap,
                0usize,
                item_count,
            ) {
                Ok(s) => s,
                Err(_) => {
                    order.release(&mut scope.vm().heap);
                    return Err(scope.vm().make_range_error("Out of memory"));
                }
            };
            let mut width = 1usize;
            while width < item_count {
                let mut left = 0usize;
                while left < item_count {
                    let mid = (left + width).min(item_count);
                    let right = (left + 2 * width).min(item_count);
                    let (mut i, mut j, mut k) = (left, mid, left);
                    while i < mid && j < right {
                        let a = scope.get_local(elem_handles[order[i]]).value();
                        let b = scope.get_local(elem_handles[order[j]]).value();
                        let cb = scope.get_local(h_cmp).value();
                        let cmp = match scope.vm().call_value(cb, Value::UNDEFINED, &[a, b]) {
                            Ok(v) => v,
                            Err(e) => {
                                scratch.release(&mut scope.vm().heap);
                                order.release(&mut scope.vm().heap);
                                return Err(e);
                            }
                        };
                        let n = match crate::coerce::to_number(scope.vm(), cmp) {
                            Ok(n) => n,
                            Err(e) => {
                                scratch.release(&mut scope.vm().heap);
                                order.release(&mut scope.vm().heap);
                                return Err(e);
                            }
                        };
                        if n <= 0.0 || n.is_nan() {
                            scratch[k] = order[i];
                            i += 1;
                        } else {
                            scratch[k] = order[j];
                            j += 1;
                        }
                        k += 1;
                    }
                    while i < mid {
                        scratch[k] = order[i];
                        i += 1;
                        k += 1;
                    }
                    while j < right {
                        scratch[k] = order[j];
                        j += 1;
                        k += 1;
                    }
                    order[left..right].copy_from_slice(&scratch[left..right]);
                    left += 2 * width;
                }
                width *= 2;
            }
            scratch.release(&mut scope.vm().heap);
            let reordered: Vec<_> = order
                .into_iter_releasing(&mut scope.vm().heap)
                .map(|idx| elem_handles[idx])
                .collect();
            elem_handles = reordered;
        }
    }
    for (i, &h) in elem_handles.iter().enumerate() {
        let tv = scope.get(h_this);
        let v = scope.get(h);
        elem_set(scope.vm(), tv, i as u64, v)?;
    }
    for i in item_count..(item_count + undef_count) {
        let tv = scope.get(h_this);
        elem_set(scope.vm(), tv, i as u64, Value::UNDEFINED)?;
    }
    let total_defined = (item_count + undef_count) as u64;
    if let Some(present) = sparse_indices {
        for idx in present {
            if idx >= total_defined {
                let tv = scope.get(h_this);
                elem_delete(scope.vm(), tv, idx)?;
            }
        }
    } else {
        for i in total_defined..len {
            charge_loop_fuel(scope.vm(), i)?;
            let tv = scope.get(h_this);
            elem_delete(scope.vm(), tv, i)?;
        }
    }
    Ok(scope.get(h_this))
}

