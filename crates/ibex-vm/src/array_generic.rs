//! Safe generic ES2024 `Array.prototype.*` implementations.
//!
//! Preserves zero-overhead `ArrayCell` fast paths when `this` is a genuine `CellKind::Array`
//! while safely handling arbitrary array-like receivers (`Date`, plain `Object`, `Error`,
//! `TypedArray`, `Proxy`, `String`, primitives, and `null`/`undefined`) without unsafe casts
//! or unguarded huge-length loops.

use crate::array::{
    alloc_array, array_delete, array_get, array_has, array_len, array_pop, array_push, array_set,
    array_set_length,
};
use crate::object::{
    delete_prop_by_atom, get_prop_result, has_prop_by_atom, js_strict_eq, put_prop_with_ic,
};
use crate::string::value_to_bool;
use crate::vm::Vm;
use ibex_heap::{CellHeader, CellKind, ElementsKind};
use ibex_value::{HeapPtr32, Value};

pub const MAX_SAFE_INT: u64 = 9_007_199_254_740_991;

/// What the joins open on one VM share (`Vm::join`), cleared when its realm is reset.
#[derive(Default)]
pub(crate) struct JoinState {
    pub(crate) receivers: Vec<usize>,
    calls: usize,
    live_units: usize,
}

impl JoinState {
    pub(crate) fn clear(&mut self) {
        self.receivers.clear();
        self.calls = 0;
        self.live_units = 0;
    }
}

const MAX_JOIN_DEPTH: usize = 512;
const JOIN_BYTES_PER_FUEL: usize = 1024;

#[inline]
pub fn is_array_cell(vm: &Vm, val: Value) -> Option<HeapPtr32> {
    let ptr = val.as_ptr().filter(|_| val.is_object())?;
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    (hdr.kind() == Some(CellKind::Array)).then_some(ptr)
}

#[inline]
fn cell_kind(vm: &Vm, val: Value) -> Option<CellKind> {
    let ptr = val.as_ptr().filter(|_| val.is_object())?;
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    hdr.kind()
}

#[inline]
fn charge_loop_fuel(vm: &mut Vm, step: u64) -> Result<(), Value> {
    if (step & 1023) == 1023 {
        vm.charge_runtime_fuel(1024).map_err(|_| Value::UNDEFINED)?;
    }
    Ok(())
}

#[inline]
pub fn require_coercible(vm: &mut Vm, this_val: Value, method: &str) -> Result<Value, Value> {
    if this_val.is_null() || this_val.is_undefined() {
        return Err(vm.make_type_error(&format!(
            "Array.prototype.{method} called on null or undefined"
        )));
    }
    crate::es2024_ops::to_object(vm, this_val)
}

/// ES2024 `LengthOfArrayLike(obj)`.
pub fn to_length(vm: &mut Vm, obj: Value) -> Result<u64, Value> {
    if let Some(ptr) = is_array_cell(vm, obj) {
        return Ok(array_len(vm, ptr) as u64);
    }
    if obj.is_string() {
        let s = vm.format_value(obj);
        return Ok(s.encode_utf16().count() as u64);
    }
    if cell_kind(vm, obj) == Some(CellKind::TypedArray) {
        let ptr = obj.as_ptr().unwrap();
        let props =
            unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::TypedArrayCell)).props };
        if props.is_null() && vm.shapes.proto_epoch <= 4 {
            let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::TypedArrayCell) };
            return Ok(crate::typed_array::typed_array_effective_len(vm, ta) as u64);
        }
    }
    let lv = get_prop_result(vm, obj, vm.wk.length, None)?;
    let n = crate::coerce::to_number(vm, lv)?;
    if n.is_nan() || n <= 0.0 {
        Ok(0)
    } else if n.is_infinite() {
        Ok(MAX_SAFE_INT)
    } else {
        Ok((n.trunc() as u64).min(MAX_SAFE_INT))
    }
}

pub fn elem_has(vm: &mut Vm, obj: Value, idx: u64) -> Result<bool, Value> {
    if let Some(ptr) = is_array_cell(vm, obj)
        && idx <= u32::MAX as u64
        && array_has(vm, ptr, idx as usize)
    {
        return Ok(true);
    }
    if obj.is_string() {
        let s = vm.format_value(obj);
        return Ok(idx < s.encode_utf16().count() as u64);
    }
    if cell_kind(vm, obj) == Some(CellKind::TypedArray) {
        let ptr = obj.as_ptr().unwrap();
        return Ok(crate::typed_array_es2024::valid_ta_index(vm, ptr, idx as f64).is_some());
    }
    if crate::es2024_ops::boxed_string_index(vm, obj, idx).is_some() {
        return Ok(true);
    }
    if crate::proxy::is_proxy(vm, obj) {
        let atom = vm.roots.atoms.intern(&idx.to_string());
        return crate::proxy::proxy_has(vm, obj.as_ptr().unwrap(), atom);
    }
    // Check prototype chain for Array/TypedArray/Object(boxed string)/Proxy before bailing on un-interned atom.
    if obj.is_object() {
        let mut cur = obj.as_ptr().unwrap();
        while !cur.is_null() {
            let hdr = unsafe { *(vm.heap.ptr_to_raw(cur) as *const CellHeader) };
            match hdr.kind() {
                Some(CellKind::Array) => {
                    if idx <= u32::MAX as u64 && array_has(vm, cur, idx as usize) {
                        return Ok(true);
                    }
                }
                Some(CellKind::TypedArray) => {
                    return Ok(
                        crate::typed_array_es2024::valid_ta_index(vm, cur, idx as f64).is_some(),
                    );
                }
                Some(CellKind::Object) => {
                    if crate::es2024_ops::boxed_string_index(vm, Value::from_object(cur), idx)
                        .is_some()
                    {
                        return Ok(true);
                    }
                }
                Some(CellKind::Proxy) => {
                    let atom = vm.roots.atoms.intern(&idx.to_string());
                    return crate::proxy::proxy_has(vm, cur, atom);
                }
                _ => {}
            }
            cur = crate::object::prototype_of(vm, Value::from_object(cur));
        }
    }
    let s = idx.to_string();
    let Some(atom) = vm.roots.atoms.lookup(&s) else {
        return Ok(false);
    };
    Ok(has_prop_by_atom(vm, obj, atom))
}

pub fn elem_get(vm: &mut Vm, obj: Value, idx: u64) -> Result<Value, Value> {
    if let Some(ptr) = is_array_cell(vm, obj)
        && idx <= u32::MAX as u64
    {
        let props = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayCell)).props };
        if props.is_null() && array_has(vm, ptr, idx as usize) {
            return Ok(array_get(vm, ptr, idx as usize));
        }
        if !props.is_null() {
            let atom = vm.roots.atoms.intern(&idx.to_string());
            let ps = unsafe {
                (*(vm.heap.ptr_to_raw(props) as *const ibex_heap::ObjectCell))
                    .header
                    .extra
            };
            if vm.shapes.lookup(ps, atom).is_some() {
                return get_prop_result(vm, obj, atom, None);
            }
            if array_has(vm, ptr, idx as usize) {
                return Ok(array_get(vm, ptr, idx as usize));
            }
        }
    }
    if obj.is_string() {
        let s = vm.format_value(obj);
        let units: Vec<u16> = s.encode_utf16().collect();
        if (idx as usize) < units.len() {
            let ch = String::from_utf16_lossy(&units[idx as usize..idx as usize + 1]);
            let sp = vm
                .alloc_str(&ch)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            return Ok(Value::from_string(sp));
        }
        return Ok(Value::UNDEFINED);
    }
    if cell_kind(vm, obj) == Some(CellKind::TypedArray) {
        let ptr = obj.as_ptr().unwrap();
        return crate::typed_array::typed_array_get_val(vm, ptr, idx as usize);
    }
    let atom = vm.roots.atoms.intern(&idx.to_string());
    get_prop_result(vm, obj, atom, None)
}

pub fn elem_set(vm: &mut Vm, obj: Value, idx: u64, val: Value) -> Result<(), Value> {
    if let Some(ptr) = is_array_cell(vm, obj)
        && idx < u32::MAX as u64
    {
        let (hdr, props) = unsafe {
            let a = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayCell);
            (a.header, a.props)
        };
        if hdr.is_frozen_cell() {
            return Err(vm.make_type_error("Cannot mutate frozen array"));
        }
        let i = idx as usize;
        if !props.is_null() {
            let atom = vm.roots.atoms.intern(&idx.to_string());
            let ps = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ibex_heap::ObjectCell)).header.extra };
            if vm.shapes.lookup(ps, atom).is_some() {
                return put_prop_with_ic(vm, obj, atom, val, None);
            }
        }
        let has_own = array_has(vm, ptr, i);
        if !has_own {
            let atom = vm.roots.atoms.intern(&idx.to_string());
            if crate::es2024_ops::check_inherited_put(vm, obj, atom, val)? { return Ok(()); }
        }
        if i >= hdr.extra as usize && !crate::object_es2024::is_array_length_writable(vm, ptr) {
            return Err(vm.make_type_error("Cannot assign to read only property 'length'"));
        }
        if !has_own && !crate::descriptor::is_object_extensible(vm, ptr) {
            return Err(vm.make_type_error("Cannot add property, object is not extensible"));
        }
        return array_set(vm, ptr, i, val).map_err(|_| vm.make_range_error("Out of memory"));
    }
    if !obj.is_object() {
        return Err(vm.make_type_error("Cannot assign to property on non-object"));
    }
    if cell_kind(vm, obj) == Some(CellKind::TypedArray) {
        let ptr = obj.as_ptr().unwrap();
        crate::typed_array::typed_array_set_val(vm, ptr, idx as usize, val)?;
        return Ok(());
    }
    let atom = vm.roots.atoms.intern(&idx.to_string());
    put_prop_with_ic(vm, obj, atom, val, None)
}

pub fn elem_delete(vm: &mut Vm, obj: Value, idx: u64) -> Result<(), Value> {
    if let Some(ptr) = is_array_cell(vm, obj)
        && idx <= u32::MAX as u64
    {
        let (hdr, props) = unsafe {
            let a = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayCell);
            (a.header, a.props)
        };
        if hdr.is_frozen_cell() || crate::descriptor::is_object_sealed(vm, ptr) {
            if array_has(vm, ptr, idx as usize) {
                return Err(vm.make_type_error("Cannot delete property of frozen or sealed array"));
            }
            return Ok(());
        }
        if !props.is_null() {
            let atom = vm.roots.atoms.intern(&idx.to_string());
            let ps = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ibex_heap::ObjectCell)).header.extra };
            if let Some(desc) = vm.shapes.lookup(ps, atom)
                && (desc.attrs & crate::shape::PROP_CONFIGURABLE) == 0
            {
                return Err(vm.make_type_error("Cannot delete non-configurable property"));
            }
        }
        array_delete(vm, ptr, idx as usize).map_err(|_| vm.make_range_error("Out of memory"))?;
        return Ok(());
    }
    if !obj.is_object() {
        return Err(vm.make_type_error("Cannot delete property on non-object"));
    }
    let atom = vm.roots.atoms.intern(&idx.to_string());
    if crate::proxy::is_proxy(vm, obj) {
        if !crate::proxy::proxy_delete(vm, obj.as_ptr().unwrap(), atom)? {
            return Err(vm.make_type_error("Proxy 'deleteProperty' trap returned falsish"));
        }
        return Ok(());
    }
    if !delete_prop_by_atom(vm, obj, atom) {
        return Err(vm.make_type_error("Cannot delete property"));
    }
    Ok(())
}

pub fn set_length_prop(vm: &mut Vm, obj: Value, new_len: u64) -> Result<(), Value> {
    if let Some(ptr) = is_array_cell(vm, obj) {
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        if hdr.is_frozen_cell() || !crate::object_es2024::is_array_length_writable(vm, ptr) {
            return Err(vm.make_type_error("Cannot assign to read only property 'length'"));
        }
        if new_len > u32::MAX as u64 {
            return Err(vm.make_range_error("Invalid array length"));
        }
        array_set_length(vm, ptr, new_len as u32)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        return Ok(());
    }
    if !obj.is_object() {
        return Err(vm.make_type_error("Cannot assign length on non-object"));
    }
    put_prop_with_ic(vm, obj, vm.wk.length, Value::from_f64(new_len as f64), None)
}

fn clamp_rel_u64(n: f64, len: u64) -> u64 {
    if n.is_nan() {
        0
    } else if n.is_infinite() {
        if n.is_sign_negative() { 0 } else { len }
    } else {
        let k = n.trunc();
        if k < 0.0 {
            let adj = (len as f64) + k;
            if adj <= 0.0 { 0 } else { adj as u64 }
        } else {
            (k as u64).min(len)
        }
    }
}

pub fn builtin_array_push(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_args = scope.root_slice(args);
    let this_val = require_coercible(scope.vm(), this_val, "push")?;
    let h_this = scope.root(this_val);
    let mut len = to_length(scope.vm(), this_val)?;
    if len.saturating_add(args.len() as u64) > MAX_SAFE_INT {
        return Err(scope.vm().make_type_error("Array length exceeds 2^53 - 1"));
    }
    if let Some(ptr) = is_array_cell(scope.vm_ref(), scope.get(h_this))
        && len + (args.len() as u64) <= u32::MAX as u64
        && crate::object_es2024::is_array_length_writable(scope.vm_ref(), ptr)
        && unsafe {
            let a = &*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayCell);
            let ap = scope.vm_ref().roots.intrinsics.array_proto;
            let op = scope.vm_ref().roots.intrinsics.object_proto;
            let ap_obj = &*(scope.vm_ref().heap.ptr_to_raw(ap) as *const ibex_heap::ObjectCell);
            let op_obj = &*(scope.vm_ref().heap.ptr_to_raw(op) as *const ibex_heap::ObjectCell);
            a.props.is_null() && a.proto == ap && ap_obj.proto == op && op_obj.proto.is_null()
                && !scope.vm_ref().shapes.has_accessor(ap_obj.header.extra)
                && !scope.vm_ref().shapes.has_accessor(op_obj.header.extra)
        }
        && crate::descriptor::is_object_extensible(scope.vm_ref(), ptr)
    {
        crate::pic_cache::refresh_array_push_clean_epoch(scope.vm());
        let mut new_len = array_len(scope.vm_ref(), ptr);
        for i in 0..args.len() {
            let a = scope.get_ptr(h_this);
            let v = scope.slice_get(h_args, i);
            new_len = array_push(scope.vm(), a, v)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        }
        return Ok(Value::from_f64(new_len as f64));
    }
    for i in 0..args.len() {
        let tv = scope.get(h_this);
        let v = scope.slice_get(h_args, i);
        elem_set(scope.vm(), tv, len, v)?;
        len += 1;
    }
    let tv = scope.get(h_this);
    set_length_prop(scope.vm(), tv, len)?;
    Ok(Value::from_f64(len as f64))
}

pub fn builtin_array_pop(vm: &mut Vm, this_val: Value) -> Result<Value, Value> {
    let this_val = require_coercible(vm, this_val, "pop")?;
    if let Some(ptr) = is_array_cell(vm, this_val)
        && crate::object_es2024::is_array_length_writable(vm, ptr)
        && !crate::descriptor::is_object_sealed(vm, ptr)
        && unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayCell)).props }.is_null()
    {
        let len = array_len(vm, ptr);
        if len == 0 {
            return Ok(Value::UNDEFINED);
        }
        if array_has(vm, ptr, len - 1) {
            return Ok(array_pop(vm, ptr));
        }
    }
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let len = to_length(scope.vm(), this_val)?;
    if len == 0 {
        let tv = scope.get(h_this);
        set_length_prop(scope.vm(), tv, 0)?;
        return Ok(Value::UNDEFINED);
    }
    let new_len = len - 1;
    let tv = scope.get(h_this);
    let elem = elem_get(scope.vm(), tv, new_len)?;
    let h_elem = scope.root(elem);
    let tv = scope.get(h_this);
    elem_delete(scope.vm(), tv, new_len)?;
    let tv = scope.get(h_this);
    set_length_prop(scope.vm(), tv, new_len)?;
    Ok(scope.get(h_elem))
}

pub fn builtin_array_shift(vm: &mut Vm, this_val: Value) -> Result<Value, Value> {
    if let Some(res) = crate::pic_cache::try_fast_array_shift(vm, this_val)? {
        return Ok(res);
    }
    let this_val = require_coercible(vm, this_val, "shift")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let len = to_length(scope.vm(), this_val)?;
    if len == 0 {
        let tv = scope.get(h_this);
        set_length_prop(scope.vm(), tv, 0)?;
        return Ok(Value::UNDEFINED);
    }
    let tv = scope.get(h_this);
    let first = elem_get(scope.vm(), tv, 0)?;
    let h_first = scope.root(first);
    for i in 1..len {
        charge_loop_fuel(scope.vm(), i)?;
        let tv = scope.get(h_this);
        if elem_has(scope.vm(), tv, i)? {
            let tv = scope.get(h_this);
            let v = elem_get(scope.vm(), tv, i)?;
            let tv = scope.get(h_this);
            elem_set(scope.vm(), tv, i - 1, v)?;
        } else {
            let tv = scope.get(h_this);
            elem_delete(scope.vm(), tv, i - 1)?;
        }
    }
    let tv = scope.get(h_this);
    elem_delete(scope.vm(), tv, len - 1)?;
    let tv = scope.get(h_this);
    set_length_prop(scope.vm(), tv, len - 1)?;
    Ok(scope.get(h_first))
}

pub fn builtin_array_unshift(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_args = scope.root_slice(args);
    let this_val = require_coercible(scope.vm(), this_val, "unshift")?;
    let h_this = scope.root(this_val);
    let len = to_length(scope.vm(), this_val)?;
    let arg_count = args.len() as u64;
    if arg_count > 0 {
        if len.saturating_add(arg_count) > MAX_SAFE_INT {
            return Err(scope.vm().make_type_error("Array length exceeds 2^53 - 1"));
        }
        let mut k = len;
        let mut step = 0u64;
        while k > 0 {
            charge_loop_fuel(scope.vm(), step)?;
            step += 1;
            let from = k - 1;
            let to = from + arg_count;
            let tv = scope.get(h_this);
            if elem_has(scope.vm(), tv, from)? {
                let tv = scope.get(h_this);
                let v = elem_get(scope.vm(), tv, from)?;
                let tv = scope.get(h_this);
                elem_set(scope.vm(), tv, to, v)?;
            } else {
                let tv = scope.get(h_this);
                elem_delete(scope.vm(), tv, to)?;
            }
            k -= 1;
        }
        for j in 0..args.len() {
            let tv = scope.get(h_this);
            let v = scope.slice_get(h_args, j);
            elem_set(scope.vm(), tv, j as u64, v)?;
        }
    }
    let new_len = len + arg_count;
    let tv = scope.get(h_this);
    set_length_prop(scope.vm(), tv, new_len)?;
    Ok(Value::from_f64(new_len as f64))
}

pub fn builtin_array_slice(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    if let Some(res) = crate::pic_cache::try_fast_array_slice(vm, this_val, args)? {
        return Ok(res);
    }
    let mut scope = vm.root_scope();
    let h_arg0 = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_arg1 = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let this_val = require_coercible(scope.vm(), this_val, "slice")?;
    let h_this = scope.root(this_val);
    let len = to_length(scope.vm(), this_val)?;
    let a0 = scope.get(h_arg0);
    let start = if a0.is_undefined() {
        0
    } else {
        clamp_rel_u64(crate::coerce::to_number(scope.vm(), a0)?, len)
    };
    let a1 = scope.get(h_arg1);
    let end = if a1.is_undefined() {
        len
    } else {
        clamp_rel_u64(crate::coerce::to_number(scope.vm(), a1)?, len)
    };
    let count = end.saturating_sub(start);
    let tv = scope.get(h_this);
    let out = crate::es2024_wave2::array_species_create(scope.vm(), tv, count)?;
    let h_out = scope.root(out);
    for i in 0..count {
        charge_loop_fuel(scope.vm(), i)?;
        let tv = scope.get(h_this);
        let src_i = start + i;
        if elem_has(scope.vm(), tv, src_i)? {
            let tv = scope.get(h_this);
            let v = elem_get(scope.vm(), tv, src_i)?;
            let o = scope.get(h_out);
            crate::es2024_wave2::create_data_property_idx(scope.vm(), o, i, v)?;
        }
    }
    let o = scope.get(h_out);
    set_length_prop(scope.vm(), o, count)?;
    Ok(scope.get(h_out))
}

pub fn builtin_array_splice(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_args = scope.root_slice(args);
    let this_val = require_coercible(scope.vm(), this_val, "splice")?;
    let h_this = scope.root(this_val);
    let len = to_length(scope.vm(), this_val)?;
    let start = if args.is_empty() {
        0
    } else {
        let a0 = scope.slice_get(h_args, 0);
        clamp_rel_u64(crate::coerce::to_number(scope.vm(), a0)?, len)
    };
    let del_count = if args.is_empty() {
        0
    } else if args.len() == 1 {
        len - start
    } else {
        let a1 = scope.slice_get(h_args, 1);
        let d = crate::coerce::to_number(scope.vm(), a1)?;
        if d.is_nan() || d <= 0.0 {
            0
        } else if d.is_infinite() {
            len - start
        } else {
            (d.trunc() as u64).min(len - start)
        }
    };
    let ins_count = args.len().saturating_sub(2) as u64;
    if (len - del_count).saturating_add(ins_count) > MAX_SAFE_INT {
        return Err(scope.vm().make_type_error("Array length exceeds 2^53 - 1"));
    }
    let tv = scope.get(h_this);
    let removed = crate::es2024_wave2::array_species_create(scope.vm(), tv, del_count)?;
    let h_rem = scope.root(removed);
    for i in 0..del_count {
        charge_loop_fuel(scope.vm(), i)?;
        let tv = scope.get(h_this);
        if elem_has(scope.vm(), tv, start + i)? {
            let tv = scope.get(h_this);
            let v = elem_get(scope.vm(), tv, start + i)?;
            let r = scope.get(h_rem);
            crate::es2024_wave2::create_data_property_idx(scope.vm(), r, i, v)?;
        }
    }
    let r = scope.get(h_rem);
    set_length_prop(scope.vm(), r, del_count)?;
    if ins_count < del_count {
        for k in start..(len - del_count) {
            charge_loop_fuel(scope.vm(), k - start)?;
            let from = k + del_count;
            let to = k + ins_count;
            let tv = scope.get(h_this);
            if elem_has(scope.vm(), tv, from)? {
                let tv = scope.get(h_this);
                let v = elem_get(scope.vm(), tv, from)?;
                let tv = scope.get(h_this);
                elem_set(scope.vm(), tv, to, v)?;
            } else {
                let tv = scope.get(h_this);
                elem_delete(scope.vm(), tv, to)?;
            }
        }
        let mut k = len;
        let new_len = len - del_count + ins_count;
        while k > new_len {
            k -= 1;
            let tv = scope.get(h_this);
            elem_delete(scope.vm(), tv, k)?;
        }
    } else if ins_count > del_count {
        let mut k = len - del_count;
        let mut step = 0u64;
        while k > start {
            charge_loop_fuel(scope.vm(), step)?;
            step += 1;
            k -= 1;
            let from = k + del_count;
            let to = k + ins_count;
            let tv = scope.get(h_this);
            if elem_has(scope.vm(), tv, from)? {
                let tv = scope.get(h_this);
                let v = elem_get(scope.vm(), tv, from)?;
                let tv = scope.get(h_this);
                elem_set(scope.vm(), tv, to, v)?;
            } else {
                let tv = scope.get(h_this);
                elem_delete(scope.vm(), tv, to)?;
            }
        }
    }
    for j in 0..ins_count as usize {
        let tv = scope.get(h_this);
        let v = scope.slice_get(h_args, 2 + j);
        elem_set(scope.vm(), tv, start + (j as u64), v)?;
    }
    let tv = scope.get(h_this);
    set_length_prop(scope.vm(), tv, len - del_count + ins_count)?;
    Ok(scope.get(h_rem))
}

pub fn builtin_array_join(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let sep = args.first().copied().unwrap_or(Value::UNDEFINED);
    if let Some(res) = crate::fast_paths::try_fast_array_join(vm, this_val, sep)? { return Ok(res); }
    join_receiver(vm, this_val, sep, false)
}

pub fn builtin_array_to_locale_string(vm: &mut Vm, this_val: Value) -> Result<Value, Value> {
    join_receiver(vm, this_val, Value::UNDEFINED, true)
}

fn join_receiver(vm: &mut Vm, this_val: Value, arg0: Value, locale: bool) -> Result<Value, Value> {
    if vm.join.calls == MAX_JOIN_DEPTH {
        return Err(vm.make_range_error("Maximum call stack size exceeded"));
    }
    vm.join.calls += 1;
    let joined = join_counted(vm, this_val, arg0, locale);
    vm.join.calls -= 1;
    joined
}

fn join_counted(vm: &mut Vm, this_val: Value, arg0: Value, locale: bool) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_arg0 = scope.root(arg0);
    let method = if locale { "toLocaleString" } else { "join" };
    let this_val = require_coercible(scope.vm(), this_val, method)?;
    let h_this = scope.root(this_val);
    let len = to_length(scope.vm(), this_val)?;
    let a0 = scope.get(h_arg0);
    let sep = if a0.is_undefined() {
        ",".to_owned()
    } else {
        crate::coerce::to_string_val(scope.vm(), a0)?
    };
    let receiver = scope.get(h_this);
    let vm = scope.vm();
    if vm.join.receivers.iter().any(|&r| vm.root_at(r) == receiver) {
        let empty = vm.get_empty_str().map_err(|_| join_heap_full(vm))?;
        return Ok(Value::from_string(empty));
    }
    let r_this = vm.push_root(receiver);
    vm.join.receivers.push(r_this);
    vm.state.join_active = vm.join.receivers.len() as u32;
    let mut units = 0;
    let joined = join_elements(vm, r_this, len, &sep, locale, &mut units);
    vm.join.live_units -= units;
    vm.join.receivers.pop();
    vm.state.join_active = vm.join.receivers.len() as u32;
    joined
}

fn join_elements(
    vm: &mut Vm,
    r_this: usize,
    len: u64,
    sep: &str,
    locale: bool,
    units: &mut usize,
) -> Result<Value, Value> {
    let sep_units = sep.encode_utf16().count();
    let mut out = String::new();
    for i in 0..len {
        charge_loop_fuel(vm, i)?;
        let v = elem_get(vm, vm.root_at(r_this), i)?;
        let (heap, text) = if v.is_undefined() || v.is_null() {
            (None, String::new())
        } else {
            let v = if locale {
                invoke_to_locale_string(vm, v)?
            } else {
                v
            };
            let prim = if v.is_object() {
                crate::coerce::to_primitive(vm, v, crate::coerce::PrimHint::String)?
            } else {
                v
            };
            match prim.as_ptr().filter(|_| prim.is_string()) {
                Some(p) => (Some(p), String::new()),
                None => (None, crate::coerce::to_string_val(vm, prim)?),
            }
        };
        let piece_units = match heap {
            Some(p) => unsafe { crate::string::string_parts(&vm.heap, p).2 as usize },
            None => text.encode_utf16().count(),
        };
        let sep_here = if i > 0 { sep_units } else { 0 };
        join_reserve(vm, units, sep_here + piece_units)?;
        if i > 0 {
            out.push_str(sep);
        }
        match heap {
            Some(p) => unsafe { crate::string::push_heap_string(&mut out, &vm.heap, p) },
            None => out.push_str(&text),
        }
    }
    let sp = vm.alloc_str(&out).map_err(|_| join_heap_full(vm))?;
    Ok(Value::from_string(sp))
}

fn invoke_to_locale_string(vm: &mut Vm, v: Value) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_v = scope.root(v);
    let atom = scope.vm().roots.atoms.intern("toLocaleString");
    let f = get_prop_result(scope.vm(), v, atom, None)?;
    if !crate::proxy::is_callable(scope.vm_ref(), f) {
        return Err(scope
            .vm()
            .make_type_error("toLocaleString is not a function"));
    }
    let v = scope.get(h_v);
    scope.vm().call_value(f, v, &[])
}

fn join_reserve(vm: &mut Vm, units: &mut usize, more: usize) -> Result<(), Value> {
    if vm.join.live_units.saturating_add(more) > vm.heap.max_heap_bytes {
        return Err(join_heap_full(vm));
    }
    vm.charge_runtime_fuel((more / JOIN_BYTES_PER_FUEL) as u64)
        .map_err(|_| Value::UNDEFINED)?;
    vm.join.live_units += more;
    *units += more;
    Ok(())
}

fn join_heap_full(vm: &mut Vm) -> Value {
    vm.state.status = crate::abi::DISPATCH_OOM;
    Value::UNDEFINED
}

pub fn builtin_array_index_of_or_includes(
    vm: &mut Vm,
    is_includes: bool,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_needle = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_from = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let this_val = require_coercible(
        scope.vm(),
        this_val,
        if is_includes { "includes" } else { "indexOf" },
    )?;
    let h_this = scope.root(this_val);
    let len = to_length(scope.vm(), this_val)?;
    if len == 0 {
        return Ok(if is_includes {
            Value::FALSE
        } else {
            Value::from_f64(-1.0)
        });
    }
    let from_arg = scope.get(h_from);
    let start = if from_arg.is_undefined() {
        0
    } else {
        let n = crate::coerce::to_number(scope.vm(), from_arg)?;
        if n.is_nan() {
            0
        } else if n >= len as f64 {
            return Ok(if is_includes {
                Value::FALSE
            } else {
                Value::from_f64(-1.0)
            });
        } else {
            let t = n.trunc();
            if t < 0.0 {
                let k = (len as f64) + t;
                if k < 0.0 { 0 } else { k as u64 }
            } else {
                t as u64
            }
        }
    };
    for i in start..len {
        charge_loop_fuel(scope.vm(), i - start)?;
        let tv = scope.get(h_this);
        if !is_includes && !elem_has(scope.vm(), tv, i)? {
            continue;
        }
        let tv = scope.get(h_this);
        let v = elem_get(scope.vm(), tv, i)?;
        let needle = scope.get(h_needle);
        let eq = if is_includes && needle.is_number() && v.is_number() {
            let a = needle.as_f64_unchecked();
            let b = v.as_f64_unchecked();
            a == b || (a.is_nan() && b.is_nan())
        } else {
            js_strict_eq(scope.vm_ref(), v, needle)
        };
        if eq {
            return Ok(if is_includes {
                Value::TRUE
            } else {
                Value::from_f64(i as f64)
            });
        }
    }
    Ok(if is_includes {
        Value::FALSE
    } else {
        Value::from_f64(-1.0)
    })
}

#[derive(Copy, Clone, Eq, PartialEq)]
pub enum IterOp {
    Map,
    Filter,
    ForEach,
    Some,
    Every,
    Find,
    FindIndex,
    FindLast,
    FindLastIndex,
}

pub fn builtin_array_iter(
    vm: &mut Vm,
    op: IterOp,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    if let Some(res) = crate::fast_paths::try_fast_array_iter(vm, op, this_val, args)? { return Ok(res); }
    let mut scope = vm.root_scope();
    let h_cb = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_this_arg = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let this_val = require_coercible(scope.vm(), this_val, "iteration method")?;
    let h_arr = scope.root(this_val);
    let arr_v = scope.get(h_arr);
    let len = to_length(scope.vm(), arr_v)?;
    if !crate::proxy::is_callable(scope.vm_ref(), scope.get(h_cb)) {
        return Err(scope.vm().make_type_error("callback is not a function"));
    }
    let cb0 = scope.get(h_cb);
    let fast_cb = crate::array::resolve_fast_closure(scope.vm(), cb0);
    let h_out = match op {
        IterOp::Map => { let av = scope.get(h_arr); let out = crate::es2024_wave2::array_species_create(scope.vm(), av, len)?; Some(scope.root(out)) }
        IterOp::Filter => { let av = scope.get(h_arr); let out = crate::es2024_wave2::array_species_create(scope.vm(), av, 0)?; Some(scope.root(out)) }
        _ => None,
    };
    let mut filter_to: u64 = 0;
    let skip_holes = matches!(op, IterOp::Map | IterOp::Filter | IterOp::ForEach | IterOp::Some | IterOp::Every);
    let reverse = matches!(op, IterOp::FindLast | IterOp::FindLastIndex);
    for step in 0..len {
        charge_loop_fuel(scope.vm(), step)?;
        let i = if reverse { len - 1 - step } else { step };
        let mut iter = scope.sub_scope();
        let arr_live = iter.get(h_arr);
        let elem = match crate::array::try_fast_array_elem(iter.vm_ref(), arr_live, i) {
            crate::array::FastArrayElem::Present(v) => v,
            crate::array::FastArrayElem::Hole => {
                if skip_holes { continue; }
                Value::UNDEFINED
            }
            crate::array::FastArrayElem::Slow => {
                if skip_holes && !elem_has(iter.vm(), arr_live, i)? { continue; }
                let arr_live = iter.get(h_arr);
                elem_get(iter.vm(), arr_live, i)?
            }
        };
        let h_elem = iter.root(elem);
        let (cb_live, this_arg, arr_live) = (iter.get(h_cb), iter.get(h_this_arg), iter.get(h_arr));
        let r = crate::array::call_iter_cb(
            iter.vm(),
            fast_cb,
            cb_live,
            this_arg,
            &[elem, Value::from_f64(i as f64), arr_live],
        )?;
        let elem_live = iter.get(h_elem);
        let truthy = unsafe { value_to_bool(iter.vm_ref().heap.cage_base(), r) };
        match op {
            IterOp::Map => {
                let o = iter.get(h_out.unwrap());
                if !crate::array::try_fast_array_write(iter.vm(), o, i, r)? {
                    crate::es2024_wave2::create_data_property_idx(iter.vm(), o, i, r)?;
                }
            }
            IterOp::Filter if truthy => {
                let o = iter.get(h_out.unwrap());
                if !crate::array::try_fast_array_write(iter.vm(), o, filter_to, elem_live)? {
                    crate::es2024_wave2::create_data_property_idx(iter.vm(), o, filter_to, elem_live)?;
                }
                filter_to += 1;
            }
            IterOp::Some if truthy => return Ok(Value::TRUE),
            IterOp::Every if !truthy => return Ok(Value::FALSE),
            IterOp::Find | IterOp::FindLast if truthy => return Ok(elem_live),
            IterOp::FindIndex | IterOp::FindLastIndex if truthy => {
                return Ok(Value::from_f64(i as f64));
            }
            _ => {}
        }
    }
    Ok(match op {
        IterOp::Map | IterOp::Filter => scope.get(h_out.unwrap()),
        IterOp::Some => Value::FALSE,
        IterOp::Every => Value::TRUE,
        IterOp::FindIndex | IterOp::FindLastIndex => Value::from_f64(-1.0),
        IterOp::ForEach | IterOp::Find | IterOp::FindLast => Value::UNDEFINED,
    })
}

pub fn builtin_array_reduce(
    vm: &mut Vm,
    right: bool,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    crate::pic_cache::refresh_array_push_clean_epoch(vm);
    let mut scope = vm.root_scope();
    let h_cb = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_init = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let has_init = args.len() >= 2;
    let this_val = require_coercible(
        scope.vm(),
        this_val,
        if right { "reduceRight" } else { "reduce" },
    )?;
    let h_arr = scope.root(this_val);
    let arr_v = scope.get(h_arr);
    let len = to_length(scope.vm(), arr_v)?;
    if !crate::proxy::is_callable(scope.vm_ref(), scope.get(h_cb)) {
        return Err(scope.vm().make_type_error("callback is not a function"));
    }
    let cb0 = scope.get(h_cb);
    let fast_cb = crate::array::resolve_fast_closure(scope.vm(), cb0);
    let mut k: u64 = if right { len } else { 0 };
    let mut step = 0u64;
    let init_acc = if has_init {
        scope.get(h_init)
    } else {
        let mut found = None;
        while (right && k > 0) || (!right && k < len) {
            charge_loop_fuel(scope.vm(), step)?;
            step += 1;
            let idx = if right { k -= 1; k } else { let cur = k; k += 1; cur };
            let arr_live = scope.get(h_arr);
            match crate::array::try_fast_array_elem(scope.vm_ref(), arr_live, idx) {
                crate::array::FastArrayElem::Present(v) => { found = Some(v); break; }
                crate::array::FastArrayElem::Hole => {}
                crate::array::FastArrayElem::Slow => {
                    if elem_has(scope.vm(), arr_live, idx)? {
                        let arr_live = scope.get(h_arr);
                        found = Some(elem_get(scope.vm(), arr_live, idx)?);
                        break;
                    }
                }
            }
        }
        match found {
            Some(v) => v,
            None => return Err(scope.vm().make_type_error("Reduce of empty array with no initial value")),
        }
    };
    let h_acc = scope.root(init_acc);
    while (right && k > 0) || (!right && k < len) {
        charge_loop_fuel(scope.vm(), step)?;
        step += 1;
        let idx = if right { k -= 1; k } else { let cur = k; k += 1; cur };
        let arr_live = scope.get(h_arr);
        let elem = match crate::array::try_fast_array_elem(scope.vm_ref(), arr_live, idx) {
            crate::array::FastArrayElem::Present(v) => v,
            crate::array::FastArrayElem::Hole => continue,
            crate::array::FastArrayElem::Slow => {
                if !elem_has(scope.vm(), arr_live, idx)? { continue; }
                let arr_live = scope.get(h_arr);
                elem_get(scope.vm(), arr_live, idx)?
            }
        };
        let (cb_live, acc_live, arr_live) = (scope.get(h_cb), scope.get(h_acc), scope.get(h_arr));
        let r = crate::array::call_iter_cb(
            scope.vm(),
            fast_cb,
            cb_live,
            Value::UNDEFINED,
            &[acc_live, elem, Value::from_f64(idx as f64), arr_live],
        )?;
        scope.set(h_acc, r);
    }
    Ok(scope.get(h_acc))
}

pub fn builtin_array_reverse(vm: &mut Vm, this_val: Value) -> Result<Value, Value> {
    let this_val = require_coercible(vm, this_val, "reverse")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let len = to_length(scope.vm(), this_val)?;
    let mid = len / 2;
    for lower in 0..mid {
        charge_loop_fuel(scope.vm(), lower)?;
        let upper = len - 1 - lower;
        let tv = scope.get(h_this);
        let lower_exists = elem_has(scope.vm(), tv, lower)?;
        let lower_val = if lower_exists {
            let tv = scope.get(h_this);
            elem_get(scope.vm(), tv, lower)?
        } else {
            Value::UNDEFINED
        };
        let h_lo = scope.root(lower_val);
        let tv = scope.get(h_this);
        let upper_exists = elem_has(scope.vm(), tv, upper)?;
        let upper_val = if upper_exists {
            let tv = scope.get(h_this);
            elem_get(scope.vm(), tv, upper)?
        } else {
            Value::UNDEFINED
        };
        let h_hi = scope.root(upper_val);
        match (lower_exists, upper_exists) {
            (true, true) => {
                let tv = scope.get(h_this);
                let hi = scope.get(h_hi);
                elem_set(scope.vm(), tv, lower, hi)?;
                let tv = scope.get(h_this);
                let lo = scope.get(h_lo);
                elem_set(scope.vm(), tv, upper, lo)?;
            }
            (false, true) => {
                let tv = scope.get(h_this);
                let hi = scope.get(h_hi);
                elem_set(scope.vm(), tv, lower, hi)?;
                let tv = scope.get(h_this);
                elem_delete(scope.vm(), tv, upper)?;
            }
            (true, false) => {
                let tv = scope.get(h_this);
                elem_delete(scope.vm(), tv, lower)?;
                let tv = scope.get(h_this);
                let lo = scope.get(h_lo);
                elem_set(scope.vm(), tv, upper, lo)?;
            }
            (false, false) => {}
        }
    }
    Ok(scope.get(h_this))
}

pub fn builtin_array_at(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_idx = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let this_val = require_coercible(scope.vm(), this_val, "at")?;
    let h_this = scope.root(this_val);
    let len = to_length(scope.vm(), this_val)?;
    let idx_v = scope.get(h_idx);
    let n = crate::coerce::to_number(scope.vm(), idx_v)?;
    let rel = if n.is_nan() {
        0.0
    } else if n.is_infinite() {
        n
    } else {
        n.trunc()
    };
    let k = if rel >= 0.0 { rel } else { (len as f64) + rel };
    if k < 0.0 || k >= len as f64 {
        return Ok(Value::UNDEFINED);
    }
    let tv = scope.get(h_this);
    elem_get(scope.vm(), tv, k as u64)
}

pub fn builtin_array_to_reversed(vm: &mut Vm, this_val: Value) -> Result<Value, Value> {
    let this_val = require_coercible(vm, this_val, "toReversed")?;
    let mut scope = vm.root_scope();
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
    for step in 0..len {
        charge_loop_fuel(scope.vm(), step)?;
        let from = len - 1 - step;
        let tv = scope.get(h_this);
        let v = elem_get(scope.vm(), tv, from)?;
        let o = scope.get_ptr(h_out);
        array_push(scope.vm(), o, v).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    }
    Ok(scope.get(h_out))
}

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

/// ES2024 `Array.prototype.lastIndexOf(searchElement [, fromIndex])`.
pub fn array_last_index_of(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_search = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let has_from = args.len() >= 2;
    let h_from = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let this_obj = require_coercible(scope.vm(), this_val, "lastIndexOf")?;
    let h_this = scope.root(this_obj);
    let tv0 = scope.get(h_this);
    let len = to_length(scope.vm(), tv0)?;
    if len == 0 {
        return Ok(Value::from_f64(-1.0));
    }
    let n = if has_from {
        let from_v = scope.get(h_from);
        let fi = crate::coerce::to_number(scope.vm(), from_v)?;
        if fi.is_nan() || fi == 0.0 { 0.0 } else if fi.is_infinite() { fi } else { fi.trunc() }
    } else {
        (len - 1) as f64
    };
    let mut k = if n >= 0.0 { n.min((len - 1) as f64) as i64 } else { (len as f64 + n) as i64 };
    while k >= 0 {
        charge_loop_fuel(scope.vm(), k as u64)?;
        let tv = scope.get(h_this);
        if elem_has(scope.vm(), tv, k as u64)? {
            let tv = scope.get(h_this);
            let el = elem_get(scope.vm(), tv, k as u64)?;
            let sv = scope.get(h_search);
            if crate::object::js_strict_eq(scope.vm(), el, sv) {
                return Ok(Value::from_f64(k as f64));
            }
        }
        k -= 1;
    }
    Ok(Value::from_f64(-1.0))
}
