//! ES2024 `DataView` constructor, prototype accessors (`buffer`, `byteLength`, `byteOffset`),
//! and big-endian / little-endian typed numeric & BigInt readers/writers.
//!
//! @ref LLP 0006.001#2-phase-0-prerequisites-in-ibex3-explicit-exists-vs-to-build — DataView intrinsic

use crate::bigint::{BigIntVal, alloc_bigint, read_bigint};
use crate::builtins::BuiltinId;
use crate::collections::{SYM_TO_STRING_TAG, symbol_to_prop_key};
use crate::descriptor::builtin_define_property;
use crate::object::{
    alloc_native_fn, alloc_object_with_proto, get_prop_by_atom, put_own_prop_unchecked, to_int32,
};
use crate::string::value_to_bool;
use crate::vm::Vm;
use ibex_heap::{ArrayBufferCell, CellHeader, CellKind, OutOfMemory};
use ibex_value::{HeapPtr32, Value};

const DV_BUF_KEY: &str = "\0#dv_buf";
const DV_OFF_KEY: &str = "\0#dv_off";
const DV_LEN_KEY: &str = "\0#dv_len";

#[inline]
fn is_ab_detached(vm: &Vm, ab_ptr: HeapPtr32) -> bool {
    let ab = unsafe { &*(vm.heap.ptr_to_raw(ab_ptr) as *const ArrayBufferCell) };
    !vm.heap.ept.is_live(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER)
}

#[inline]
fn ab_byte_len(vm: &Vm, ab_ptr: HeapPtr32) -> usize {
    let ab = unsafe { &*(vm.heap.ptr_to_raw(ab_ptr) as *const ArrayBufferCell) };
    if !vm.heap.ept.is_live(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER) {
        0
    } else {
        ab.header.extra as usize
    }
}

/// Extract raw `(array_buffer_ptr, byte_offset, fixed_byte_len_or_auto)` if `v` is a `DataView`.
/// Does NOT check whether the underlying `ArrayBuffer` is detached or shrunk out of bounds.
fn try_dataview_raw(vm: &Vm, v: Value) -> Option<(HeapPtr32, usize, Option<usize>)> {
    let ptr = v.as_ptr().filter(|_| v.is_object())?;
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) {
        return None;
    }
    let a_buf = vm.roots.atoms.lookup_internal(DV_BUF_KEY)?;
    let shape_id = hdr.extra;
    let desc_buf = vm.shapes.lookup(shape_id, a_buf)?;
    let buf_val = crate::object::read_own_slot(vm, ptr, desc_buf.slot);
    let ab_ptr = buf_val.as_ptr().filter(|_| buf_val.is_object())?;
    let ab_hdr = unsafe { *(vm.heap.ptr_to_raw(ab_ptr) as *const CellHeader) };
    if ab_hdr.kind() != Some(CellKind::ArrayBuffer) {
        return None;
    }
    let a_off = vm.roots.atoms.lookup_internal(DV_OFF_KEY)?;
    let a_len = vm.roots.atoms.lookup_internal(DV_LEN_KEY)?;
    let off = vm
        .shapes
        .lookup(shape_id, a_off)
        .and_then(|d| crate::object::read_own_slot(vm, ptr, d.slot).as_f64())
        .filter(|&n| n.is_finite() && n >= 0.0)? as usize;
    let len_val = vm
        .shapes
        .lookup(shape_id, a_len)
        .map(|d| crate::object::read_own_slot(vm, ptr, d.slot))?;
    let fixed_len = if len_val.is_undefined() {
        None
    } else {
        let n = len_val.as_f64().filter(|&n| n.is_finite() && n >= 0.0)?;
        Some(n as usize)
    };
    Some((ab_ptr, off, fixed_len))
}

/// Returns `true` if `v` is a `DataView` instance.
pub fn is_dataview(vm: &Vm, v: Value) -> bool {
    try_dataview_raw(vm, v).is_some()
}

/// Extract `(array_buffer_ptr, byte_offset, effective_byte_length)` if `v` is an in-bounds `DataView`.
/// Returns `None` if `v` is not a `DataView` or if its underlying resizable buffer shrank out of bounds.
pub fn try_dataview_parts(vm: &Vm, v: Value) -> Option<(HeapPtr32, usize, usize)> {
    let (ab_ptr, off, fixed_len) = try_dataview_raw(vm, v)?;
    let ab_hdr = unsafe { *(vm.heap.ptr_to_raw(ab_ptr) as *const CellHeader) };
    let ab_len = ab_hdr.extra as usize;
    let len = match fixed_len {
        None => ab_len.checked_sub(off)?,
        Some(n) => {
            if off.checked_add(n).is_none_or(|end| end > ab_len) {
                return None;
            }
            n
        }
    };
    Some((ab_ptr, off, len))
}

fn require_dataview(vm: &mut Vm, v: Value) -> Result<(HeapPtr32, usize, usize), Value> {
    let (ab_ptr, off, fixed_len) = try_dataview_raw(vm, v).ok_or_else(|| {
        vm.make_type_error("Method called on incompatible receiver (not a DataView)")
    })?;
    if is_ab_detached(vm, ab_ptr) {
        return Err(vm.make_type_error("Cannot perform DataView operation on a detached ArrayBuffer"));
    }
    let ab_len = ab_byte_len(vm, ab_ptr);
    let len = match fixed_len {
        None => ab_len.checked_sub(off).ok_or_else(|| {
            vm.make_type_error("DataView is out of bounds for resized ArrayBuffer")
        })?,
        Some(n) => {
            if off.checked_add(n).is_none_or(|end| end > ab_len) {
                return Err(vm.make_type_error("DataView is out of bounds for resized ArrayBuffer"));
            }
            n
        }
    };
    Ok((ab_ptr, off, len))
}

fn to_index(vm: &mut Vm, v: Value) -> Result<usize, Value> {
    if v.is_undefined() {
        return Ok(0);
    }
    let n = crate::coerce::to_number(vm, v)?;
    if n.is_nan() || n == 0.0 {
        return Ok(0);
    }
    if !n.is_finite() {
        return Err(vm.make_range_error("Invalid DataView index"));
    }
    let t = n.trunc();
    if t < 0.0 || t > 9_007_199_254_740_991.0 {
        return Err(vm.make_range_error("Invalid DataView index"));
    }
    if t > (usize::MAX as f64) {
        return Err(vm.make_range_error("Invalid DataView index"));
    }
    Ok(t as usize)
}

fn to_bigint_64(vm: &mut Vm, v: Value) -> Result<u64, Value> {
    let prim = if v.is_object() {
        crate::coerce::to_primitive(vm, v, crate::coerce::PrimHint::Number)?
    } else {
        v
    };
    let bi = if prim.is_bigint() {
        read_bigint(vm, prim.as_ptr().unwrap())
    } else if let Some(b) = prim.as_bool() {
        BigIntVal::from_u64(if b { 1 } else { 0 })
    } else if prim.is_string() {
        let s = unsafe { crate::string::heap_string_to_rust(&vm.heap, prim.as_ptr().unwrap()) };
        BigIntVal::parse_str(&s)
            .map_err(|_| vm.make_syntax_error("Cannot convert string to BigInt"))?
    } else {
        return Err(vm.make_type_error("Cannot convert value to a BigInt"));
    };
    let lo = bi.limbs.first().copied().unwrap_or(0) as u64;
    let hi = bi.limbs.get(1).copied().unwrap_or(0) as u64;
    let mag = lo | (hi << 32);
    Ok(if bi.neg { mag.wrapping_neg() } else { mag })
}

pub(crate) fn define_getter(
    vm: &mut Vm,
    proto: HeapPtr32,
    name: &str,
    getter_id: BuiltinId,
) -> Result<(), OutOfMemory> {
    let saved = vm.push_root(Value::from_object(proto));
    let fn_name = if let Some(sym) = crate::collections::parse_symbol_prop_key(name) {
        match vm.symbols.description(sym) {
            Some(d) => format!("get [{d}]"),
            None => "get ".to_string(),
        }
    } else {
        format!("get {name}")
    };
    let getter = alloc_native_fn(vm, getter_id as u32, &fn_name, 0)?;
    let r_get = vm.push_root(Value::from_object(getter));
    let op = vm.roots.intrinsics.object_proto;
    let desc = alloc_object_with_proto(vm, op, 4)?;
    let r_desc = vm.push_root(Value::from_object(desc));
    let a_get = vm.roots.atoms.intern("get");
    let a_enum = vm.roots.atoms.intern("enumerable");
    let a_conf = vm.roots.atoms.intern("configurable");
    let d_live = vm.root_at(r_desc).as_ptr().unwrap();
    let g_live = vm.root_at(r_get);
    put_own_prop_unchecked(vm, d_live, a_get, g_live)?;
    let d_live = vm.root_at(r_desc).as_ptr().unwrap();
    put_own_prop_unchecked(vm, d_live, a_enum, Value::FALSE)?;
    let d_live = vm.root_at(r_desc).as_ptr().unwrap();
    put_own_prop_unchecked(vm, d_live, a_conf, Value::TRUE)?;
    let key_v = if let Some(sym) = crate::collections::parse_symbol_prop_key(name) {
        Value::from_symbol(sym)
    } else {
        Value::from_string(vm.alloc_ascii(name.as_bytes())?)
    };
    let p_live = vm.root_at(saved);
    let d_live = vm.root_at(r_desc);
    let _ = builtin_define_property(vm, p_live, key_v, d_live);
    vm.pop_roots(saved);
    Ok(())
}

fn def_method(vm: &mut Vm, target: HeapPtr32, name: &str, id: BuiltinId) -> Result<(), OutOfMemory> {
    let saved = vm.push_root(Value::from_object(target));
    let fn_ptr = alloc_native_fn(vm, id as u32, name, 0)?;
    let atom = vm.roots.atoms.intern(name);
    let t_live = vm.root_at(saved).as_ptr().unwrap();
    vm.pop_roots(saved);
    put_own_prop_unchecked(vm, t_live, atom, Value::from_object(fn_ptr))
}

/// Register `globalThis.DataView` and `DataView.prototype` during `init_intrinsics`.
pub fn init_dataview_intrinsics(vm: &mut Vm) -> Result<(), OutOfMemory> {
    let op = vm.roots.intrinsics.object_proto;
    let dv_proto = alloc_object_with_proto(vm, op, 28)?;
    let r_proto = vm.push_root(Value::from_object(dv_proto));

    define_getter(vm, vm.root_at(r_proto).as_ptr().unwrap(), "buffer", BuiltinId::DataViewGetBuffer)?;
    define_getter(
        vm,
        vm.root_at(r_proto).as_ptr().unwrap(),
        "byteLength",
        BuiltinId::DataViewGetByteLength,
    )?;
    define_getter(
        vm,
        vm.root_at(r_proto).as_ptr().unwrap(),
        "byteOffset",
        BuiltinId::DataViewGetByteOffset,
    )?;

    for (name, id) in [
        ("getInt8", BuiltinId::DataViewGetInt8),
        ("getUint8", BuiltinId::DataViewGetUint8),
        ("getInt16", BuiltinId::DataViewGetInt16),
        ("getUint16", BuiltinId::DataViewGetUint16),
        ("getInt32", BuiltinId::DataViewGetInt32),
        ("getUint32", BuiltinId::DataViewGetUint32),
        ("getFloat32", BuiltinId::DataViewGetFloat32),
        ("getFloat64", BuiltinId::DataViewGetFloat64),
        ("getBigInt64", BuiltinId::DataViewGetBigInt64),
        ("getBigUint64", BuiltinId::DataViewGetBigUint64),
        ("setInt8", BuiltinId::DataViewSetInt8),
        ("setUint8", BuiltinId::DataViewSetUint8),
        ("setInt16", BuiltinId::DataViewSetInt16),
        ("setUint16", BuiltinId::DataViewSetUint16),
        ("setInt32", BuiltinId::DataViewSetInt32),
        ("setUint32", BuiltinId::DataViewSetUint32),
        ("setFloat32", BuiltinId::DataViewSetFloat32),
        ("setFloat64", BuiltinId::DataViewSetFloat64),
        ("setBigInt64", BuiltinId::DataViewSetBigInt64),
        ("setBigUint64", BuiltinId::DataViewSetBigUint64),
    ] {
        def_method(vm, vm.root_at(r_proto).as_ptr().unwrap(), name, id)?;
    }

    let tag_s = vm.alloc_ascii(b"DataView")?;
    let tag_k = symbol_to_prop_key(SYM_TO_STRING_TAG);
    let p_live = vm.root_at(r_proto).as_ptr().unwrap();
    crate::es2024_wave::def_attrs_oom(vm, p_live, &tag_k, Value::from_string(tag_s), false, false, true)?;

    let ctor = alloc_native_fn(vm, BuiltinId::DataViewCtor as u32, "DataView", 0)?;
    let r_ctor = vm.push_root(Value::from_object(ctor));
    let p_val = vm.root_at(r_proto);
    crate::es2024_wave::def_attrs_oom(vm, vm.root_at(r_ctor).as_ptr().unwrap(), "prototype", p_val, false, false, false)?;
    let c_val = vm.root_at(r_ctor);
    crate::es2024_wave::def_attrs_oom(vm, vm.root_at(r_proto).as_ptr().unwrap(), "constructor", c_val, true, false, true)?;

    let g = vm.roots.intrinsics.global_obj;
    let c_val = vm.root_at(r_ctor);
    crate::es2024_wave::def_attrs_oom(vm, g, "DataView", c_val, true, false, true)?;
    vm.pop_roots(r_proto);
    Ok(())
}

/// Allocate a `DataView` object viewing `ab_ptr[byte_offset .. byte_offset + byte_len]`.
pub fn alloc_dataview(
    vm: &mut Vm,
    ab_ptr: HeapPtr32,
    byte_offset: usize,
    byte_len: usize,
) -> Result<HeapPtr32, OutOfMemory> {
    alloc_dataview_opt(vm, ab_ptr, byte_offset, Some(byte_len))
}

fn alloc_dataview_opt(
    vm: &mut Vm,
    ab_ptr: HeapPtr32,
    byte_offset: usize,
    byte_len: Option<usize>,
) -> Result<HeapPtr32, OutOfMemory> {
    let saved = vm.push_root(Value::from_object(ab_ptr));
    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let a_dv = vm.roots.atoms.intern("DataView");
    let dv_ctor = get_prop_by_atom(vm, g, a_dv);
    let proto = if dv_ctor.is_object() {
        let pv = get_prop_by_atom(vm, dv_ctor, vm.wk.prototype);
        pv.as_ptr()
            .filter(|_| pv.is_object())
            .unwrap_or(vm.roots.intrinsics.object_proto)
    } else {
        vm.roots.intrinsics.object_proto
    };
    let obj = alloc_object_with_proto(vm, proto, 4)?;
    let r_obj = vm.push_root(Value::from_object(obj));
    let a_buf = vm.roots.atoms.intern_internal(DV_BUF_KEY);
    let a_off = vm.roots.atoms.intern_internal(DV_OFF_KEY);
    let a_len = vm.roots.atoms.intern_internal(DV_LEN_KEY);
    let ab_val = vm.root_at(saved);
    put_own_prop_unchecked(vm, vm.root_at(r_obj).as_ptr().unwrap(), a_buf, ab_val)?;
    put_own_prop_unchecked(
        vm,
        vm.root_at(r_obj).as_ptr().unwrap(),
        a_off,
        Value::from_f64(byte_offset as f64),
    )?;
    let len_v = match byte_len {
        Some(n) => Value::from_f64(n as f64),
        None => Value::UNDEFINED,
    };
    put_own_prop_unchecked(vm, vm.root_at(r_obj).as_ptr().unwrap(), a_len, len_v)?;
    let out = vm.root_at(r_obj).as_ptr().unwrap();
    vm.state.dataview_shape_id =
        unsafe { (*(vm.heap.ptr_to_raw(out) as *const CellHeader)).extra };
    vm.pop_roots(saved);
    Ok(out)
}

/// `new DataView(buffer, byteOffset?, byteLength?)`
pub fn builtin_dataview_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let buf_val = args.first().copied().unwrap_or(Value::UNDEFINED);
    let Some(ab_ptr) = buf_val.as_ptr().filter(|_| buf_val.is_object()) else {
        return Err(vm.make_type_error("First argument to DataView constructor must be an ArrayBuffer"));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ab_ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::ArrayBuffer) {
        return Err(vm.make_type_error("First argument to DataView constructor must be an ArrayBuffer"));
    }
    let saved = vm.push_root(buf_val);
    let r_off = vm.push_root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let r_len = vm.push_root(args.get(2).copied().unwrap_or(Value::UNDEFINED));

    let offset = match to_index(vm, vm.root_at(r_off)) {
        Ok(n) => n,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    let ab_live = vm.root_at(saved).as_ptr().unwrap();
    if is_ab_detached(vm, ab_live) {
        vm.pop_roots(saved);
        return Err(vm.make_type_error("Cannot construct a DataView with a detached ArrayBuffer"));
    }
    let buf_len = ab_byte_len(vm, ab_live);
    if offset > buf_len {
        vm.pop_roots(saved);
        return Err(vm.make_range_error("Start offset is outside the bounds of the buffer"));
    }
    let len_arg = vm.root_at(r_len);
    let is_resizable = unsafe {
        ((*(vm.heap.ptr_to_raw(ab_live) as *const CellHeader)).flags() & ibex_heap::FLAG_AB_RESIZABLE)
            != 0
    };
    let view_len = if len_arg.is_undefined() {
        if is_resizable { None } else { Some(buf_len - offset) }
    } else {
        let n = match to_index(vm, len_arg) {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        if offset.checked_add(n).is_none_or(|end| end > buf_len) {
            vm.pop_roots(saved);
            return Err(vm.make_range_error("Invalid DataView length"));
        }
        Some(n)
    };
    let ab_live = vm.root_at(saved).as_ptr().unwrap();
    if is_ab_detached(vm, ab_live) {
        vm.pop_roots(saved);
        return Err(vm.make_type_error("Cannot construct a DataView with a detached ArrayBuffer"));
    }
    let dv = alloc_dataview_opt(vm, ab_live, offset, view_len).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    vm.pop_roots(saved);
    Ok(Value::from_object(dv))
}

fn view_byte_ptr_ro(
    vm: &mut Vm,
    ab_ptr: HeapPtr32,
    view_off: usize,
    view_len: usize,
    get_off: usize,
    elem_size: usize,
) -> Result<*const u8, Value> {
    if is_ab_detached(vm, ab_ptr) {
        return Err(vm.make_type_error("Cannot perform DataView operation on a detached ArrayBuffer"));
    }
    let end = get_off
        .checked_add(elem_size)
        .ok_or_else(|| vm.make_range_error("Offset is outside the bounds of the DataView"))?;
    if end > view_len {
        return Err(vm.make_range_error("Offset is outside the bounds of the DataView"));
    }
    let ab = unsafe { &*(vm.heap.ptr_to_raw(ab_ptr) as *const ArrayBufferCell) };
    let Some((ab_dp, ab_ept_len)) = vm.heap.ept.resolve_buffer_ro(ab.ept_handle) else {
        return Err(vm.make_type_error("Cannot perform DataView operation on a detached ArrayBuffer"));
    };
    let total_end = view_off
        .checked_add(end)
        .ok_or_else(|| vm.make_range_error("Offset is outside the bounds of the DataView"))?;
    if total_end > (ab.header.extra as usize).min(ab_ept_len) {
        return Err(vm.make_range_error("Offset is outside the bounds of the DataView"));
    }
    Ok(unsafe { ab_dp.add(view_off + get_off) })
}

fn view_byte_ptr_rw(
    vm: &mut Vm,
    ab_ptr: HeapPtr32,
    view_off: usize,
    view_len: usize,
    get_off: usize,
    elem_size: usize,
) -> Result<*mut u8, Value> {
    if is_ab_detached(vm, ab_ptr) {
        return Err(vm.make_type_error("Cannot perform DataView operation on a detached ArrayBuffer"));
    }
    let end = get_off
        .checked_add(elem_size)
        .ok_or_else(|| vm.make_range_error("Offset is outside the bounds of the DataView"))?;
    if end > view_len {
        return Err(vm.make_range_error("Offset is outside the bounds of the DataView"));
    }
    let ab = unsafe { &*(vm.heap.ptr_to_raw(ab_ptr) as *const ArrayBufferCell) };
    let Some((ab_dp, ab_ept_len)) = vm.heap.ept.resolve_buffer_rw(ab.ept_handle) else {
        if vm.heap.ept.is_readonly_buffer(ab.ept_handle) {
            return Err(vm.make_type_error("Cannot modify read-only shared ArrayBuffer"));
        }
        return Err(vm.make_type_error("Cannot perform DataView operation on a detached ArrayBuffer"));
    };
    let total_end = view_off
        .checked_add(end)
        .ok_or_else(|| vm.make_range_error("Offset is outside the bounds of the DataView"))?;
    if total_end > (ab.header.extra as usize).min(ab_ept_len) {
        return Err(vm.make_range_error("Offset is outside the bounds of the DataView"));
    }
    Ok(unsafe { ab_dp.add(view_off + get_off) })
}

/// Dispatch all `DataView` constructor, getter, and read/write methods.
pub fn dispatch_dataview(
    vm: &mut Vm,
    id: BuiltinId,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    match id {
        BuiltinId::DataViewCtor => builtin_dataview_ctor(vm, args),
        BuiltinId::DataViewGetBuffer => {
            let (ab_ptr, _, _) = try_dataview_raw(vm, this_val).ok_or_else(|| {
                vm.make_type_error("Method called on incompatible receiver (not a DataView)")
            })?;
            Ok(Value::from_object(ab_ptr))
        }
        BuiltinId::DataViewGetByteLength => {
            let (ab_ptr, _, view_len) = require_dataview(vm, this_val)?;
            if is_ab_detached(vm, ab_ptr) {
                return Err(vm.make_type_error("Cannot get byteLength of a detached DataView"));
            }
            Ok(Value::from_f64(view_len as f64))
        }
        BuiltinId::DataViewGetByteOffset => {
            let (ab_ptr, view_off, _) = require_dataview(vm, this_val)?;
            if is_ab_detached(vm, ab_ptr) {
                return Err(vm.make_type_error("Cannot get byteOffset of a detached DataView"));
            }
            Ok(Value::from_f64(view_off as f64))
        }
        BuiltinId::DataViewGetInt8
        | BuiltinId::DataViewGetUint8
        | BuiltinId::DataViewGetInt16
        | BuiltinId::DataViewGetUint16
        | BuiltinId::DataViewGetInt32
        | BuiltinId::DataViewGetUint32
        | BuiltinId::DataViewGetFloat32
        | BuiltinId::DataViewGetFloat64
        | BuiltinId::DataViewGetBigInt64
        | BuiltinId::DataViewGetBigUint64 => {
            let saved = vm.push_root(this_val);
            let r_off = vm.push_root(args.first().copied().unwrap_or(Value::UNDEFINED));
            let r_le = vm.push_root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
            let _ = require_dataview(vm, vm.root_at(saved)).inspect_err(|_| vm.pop_roots(saved))?;
            let get_off = to_index(vm, vm.root_at(r_off)).inspect_err(|_| vm.pop_roots(saved))?;
            let le = unsafe { value_to_bool(vm.heap.cage_base(), vm.root_at(r_le)) };
            let (ab_ptr, view_off, view_len) =
                require_dataview(vm, vm.root_at(saved)).inspect_err(|_| vm.pop_roots(saved))?;
            let elem_size = match id {
                BuiltinId::DataViewGetInt8 | BuiltinId::DataViewGetUint8 => 1,
                BuiltinId::DataViewGetInt16 | BuiltinId::DataViewGetUint16 => 2,
                BuiltinId::DataViewGetInt32
                | BuiltinId::DataViewGetUint32
                | BuiltinId::DataViewGetFloat32 => 4,
                _ => 8,
            };
            let ptr = view_byte_ptr_ro(vm, ab_ptr, view_off, view_len, get_off, elem_size)
                .inspect_err(|_| vm.pop_roots(saved))?;
            vm.pop_roots(saved);
            match id {
                BuiltinId::DataViewGetInt8 => Ok(Value::from_f64(unsafe { *(ptr as *const i8) } as f64)),
                BuiltinId::DataViewGetUint8 => Ok(Value::from_f64(unsafe { *ptr } as f64)),
                BuiltinId::DataViewGetInt16 => {
                    let b = unsafe { *(ptr as *const [u8; 2]) };
                    let v = if le { i16::from_le_bytes(b) } else { i16::from_be_bytes(b) };
                    Ok(Value::from_f64(v as f64))
                }
                BuiltinId::DataViewGetUint16 => {
                    let b = unsafe { *(ptr as *const [u8; 2]) };
                    let v = if le { u16::from_le_bytes(b) } else { u16::from_be_bytes(b) };
                    Ok(Value::from_f64(v as f64))
                }
                BuiltinId::DataViewGetInt32 => {
                    let b = unsafe { *(ptr as *const [u8; 4]) };
                    let v = if le { i32::from_le_bytes(b) } else { i32::from_be_bytes(b) };
                    Ok(Value::from_f64(v as f64))
                }
                BuiltinId::DataViewGetUint32 => {
                    let b = unsafe { *(ptr as *const [u8; 4]) };
                    let v = if le { u32::from_le_bytes(b) } else { u32::from_be_bytes(b) };
                    Ok(Value::from_f64(v as f64))
                }
                BuiltinId::DataViewGetFloat32 => {
                    let b = unsafe { *(ptr as *const [u8; 4]) };
                    let bits = if le { u32::from_le_bytes(b) } else { u32::from_be_bytes(b) };
                    Ok(Value::from_f64(f32::from_bits(bits) as f64))
                }
                BuiltinId::DataViewGetFloat64 => {
                    let b = unsafe { *(ptr as *const [u8; 8]) };
                    let bits = if le { u64::from_le_bytes(b) } else { u64::from_be_bytes(b) };
                    Ok(Value::from_f64(f64::from_bits(bits)))
                }
                BuiltinId::DataViewGetBigInt64 => {
                    let b = unsafe { *(ptr as *const [u8; 8]) };
                    let v = if le { i64::from_le_bytes(b) } else { i64::from_be_bytes(b) };
                    alloc_bigint(vm, &BigIntVal::from_i64(v))
                        .map_err(|_| vm.make_range_error("Out of memory"))
                }
                BuiltinId::DataViewGetBigUint64 => {
                    let b = unsafe { *(ptr as *const [u8; 8]) };
                    let v = if le { u64::from_le_bytes(b) } else { u64::from_be_bytes(b) };
                    alloc_bigint(vm, &BigIntVal::from_u64(v))
                        .map_err(|_| vm.make_range_error("Out of memory"))
                }
                _ => Ok(Value::UNDEFINED),
            }
        }
        BuiltinId::DataViewSetInt8
        | BuiltinId::DataViewSetUint8
        | BuiltinId::DataViewSetInt16
        | BuiltinId::DataViewSetUint16
        | BuiltinId::DataViewSetInt32
        | BuiltinId::DataViewSetUint32
        | BuiltinId::DataViewSetFloat32
        | BuiltinId::DataViewSetFloat64
        | BuiltinId::DataViewSetBigInt64
        | BuiltinId::DataViewSetBigUint64 => {
            let saved = vm.push_root(this_val);
            let r_off = vm.push_root(args.first().copied().unwrap_or(Value::UNDEFINED));
            let r_val = vm.push_root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
            let r_le = vm.push_root(args.get(2).copied().unwrap_or(Value::UNDEFINED));
            let _ = require_dataview(vm, vm.root_at(saved)).inspect_err(|_| vm.pop_roots(saved))?;
            let set_off = to_index(vm, vm.root_at(r_off)).inspect_err(|_| vm.pop_roots(saved))?;
            let is_big = matches!(
                id,
                BuiltinId::DataViewSetBigInt64 | BuiltinId::DataViewSetBigUint64
            );
            let (num_v, big_v) = if is_big {
                let u = to_bigint_64(vm, vm.root_at(r_val)).inspect_err(|_| vm.pop_roots(saved))?;
                (0.0, u)
            } else {
                let n = crate::coerce::to_number(vm, vm.root_at(r_val))
                    .inspect_err(|_| vm.pop_roots(saved))?;
                (n, 0u64)
            };
            let le = unsafe { value_to_bool(vm.heap.cage_base(), vm.root_at(r_le)) };
            let (ab_ptr, view_off, view_len) =
                require_dataview(vm, vm.root_at(saved)).inspect_err(|_| vm.pop_roots(saved))?;
            let elem_size = match id {
                BuiltinId::DataViewSetInt8 | BuiltinId::DataViewSetUint8 => 1,
                BuiltinId::DataViewSetInt16 | BuiltinId::DataViewSetUint16 => 2,
                BuiltinId::DataViewSetInt32
                | BuiltinId::DataViewSetUint32
                | BuiltinId::DataViewSetFloat32 => 4,
                _ => 8,
            };
            let ptr = view_byte_ptr_rw(vm, ab_ptr, view_off, view_len, set_off, elem_size)
                .inspect_err(|_| vm.pop_roots(saved))?;
            vm.pop_roots(saved);
            unsafe {
                match id {
                    BuiltinId::DataViewSetInt8 => *(ptr as *mut i8) = to_int32(num_v) as i8,
                    BuiltinId::DataViewSetUint8 => *ptr = to_int32(num_v) as u8,
                    BuiltinId::DataViewSetInt16 => {
                        let v = to_int32(num_v) as i16;
                        let b = if le { v.to_le_bytes() } else { v.to_be_bytes() };
                        *(ptr as *mut [u8; 2]) = b;
                    }
                    BuiltinId::DataViewSetUint16 => {
                        let v = to_int32(num_v) as u16;
                        let b = if le { v.to_le_bytes() } else { v.to_be_bytes() };
                        *(ptr as *mut [u8; 2]) = b;
                    }
                    BuiltinId::DataViewSetInt32 => {
                        let v = to_int32(num_v);
                        let b = if le { v.to_le_bytes() } else { v.to_be_bytes() };
                        *(ptr as *mut [u8; 4]) = b;
                    }
                    BuiltinId::DataViewSetUint32 => {
                        let v = to_int32(num_v) as u32;
                        let b = if le { v.to_le_bytes() } else { v.to_be_bytes() };
                        *(ptr as *mut [u8; 4]) = b;
                    }
                    BuiltinId::DataViewSetFloat32 => {
                        let bits = (num_v as f32).to_bits();
                        let b = if le { bits.to_le_bytes() } else { bits.to_be_bytes() };
                        *(ptr as *mut [u8; 4]) = b;
                    }
                    BuiltinId::DataViewSetFloat64 => {
                        let bits = num_v.to_bits();
                        let b = if le { bits.to_le_bytes() } else { bits.to_be_bytes() };
                        *(ptr as *mut [u8; 8]) = b;
                    }
                    BuiltinId::DataViewSetBigInt64 => {
                        let v = big_v as i64;
                        let b = if le { v.to_le_bytes() } else { v.to_be_bytes() };
                        *(ptr as *mut [u8; 8]) = b;
                    }
                    BuiltinId::DataViewSetBigUint64 => {
                        let b = if le { big_v.to_le_bytes() } else { big_v.to_be_bytes() };
                        *(ptr as *mut [u8; 8]) = b;
                    }
                    _ => {}
                }
            }
            Ok(Value::UNDEFINED)
        }
        _ => Ok(Value::UNDEFINED),
    }
}
