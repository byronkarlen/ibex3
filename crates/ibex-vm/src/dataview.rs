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
    !vm.heap.ept.is_buffer_attached(ab.ept_handle)
}

#[inline]
fn ab_byte_len(vm: &Vm, ab_ptr: HeapPtr32) -> usize {
    let ab = unsafe { &*(vm.heap.ptr_to_raw(ab_ptr) as *const ArrayBufferCell) };
    if !vm.heap.ept.is_buffer_attached(ab.ept_handle) {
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
        crate::coerce::parse_js_string_to_bigint(&s)
            .ok_or_else(|| vm.make_syntax_error("Cannot convert string to BigInt"))?
    } else {
        return Err(vm.make_type_error("Cannot convert value to a BigInt"));
    };
    let lo = bi.limbs.first().copied().unwrap_or(0) as u64;
    let hi = bi.limbs.get(1).copied().unwrap_or(0) as u64;
    let mag = lo | (hi << 32);
    Ok(if bi.neg { mag.wrapping_neg() } else { mag })
}

/// @ref LLP 0015#42-honest-crust-kernel-tcb--sound-short-borrow-locala-api-piloted-first — RootScope + Local<'a> in dataview
pub(crate) fn define_getter(
    vm: &mut Vm,
    proto: HeapPtr32,
    name: &str,
    getter_id: BuiltinId,
) -> Result<(), OutOfMemory> {
    let mut scope = vm.root_scope();
    let h_proto = scope.root(Value::from_object(proto));
    let fn_name = if let Some(sym) = crate::collections::parse_symbol_prop_key(name) {
        match scope.vm_ref().symbols.description(sym) {
            Some(d) => format!("get [{d}]"),
            None => "get ".to_string(),
        }
    } else {
        format!("get {name}")
    };
    let getter = alloc_native_fn(scope.vm(), getter_id as u32, &fn_name, 0)?;
    let h_get = scope.root(Value::from_object(getter));
    let op = scope.vm_ref().roots.intrinsics.object_proto;
    let desc = alloc_object_with_proto(scope.vm(), op, 4)?;
    let h_desc = scope.root(Value::from_object(desc));
    let a_get = scope.vm().roots.atoms.intern("get");
    let a_enum = scope.vm().roots.atoms.intern("enumerable");
    let a_conf = scope.vm().roots.atoms.intern("configurable");
    let d_live = scope.get_ptr(h_desc);
    let g_live = scope.get_local(h_get).value();
    put_own_prop_unchecked(scope.vm(), d_live, a_get, g_live)?;
    let d_live = scope.get_ptr(h_desc);
    put_own_prop_unchecked(scope.vm(), d_live, a_enum, Value::FALSE)?;
    let d_live = scope.get_ptr(h_desc);
    put_own_prop_unchecked(scope.vm(), d_live, a_conf, Value::TRUE)?;
    let key_v = if let Some(sym) = crate::collections::parse_symbol_prop_key(name) {
        Value::from_symbol(sym)
    } else {
        Value::from_string(scope.vm().alloc_ascii(name.as_bytes())?)
    };
    let p_live = scope.get_local(h_proto).value();
    let d_live = scope.get_local(h_desc).value();
    let _ = builtin_define_property(scope.vm(), p_live, key_v, d_live);
    Ok(())
}

fn def_method(vm: &mut Vm, target: HeapPtr32, name: &str, id: BuiltinId) -> Result<(), OutOfMemory> {
    let mut scope = vm.root_scope();
    let h_target = scope.root(Value::from_object(target));
    let fn_ptr = alloc_native_fn(scope.vm(), id as u32, name, 0)?;
    let atom = scope.vm().roots.atoms.intern(name);
    let t_live = scope.get_ptr(h_target);
    put_own_prop_unchecked(scope.vm(), t_live, atom, Value::from_object(fn_ptr))
}

/// Register `globalThis.DataView` and `DataView.prototype` during `init_intrinsics`.
pub fn init_dataview_intrinsics(vm: &mut Vm) -> Result<(), OutOfMemory> {
    let mut scope = vm.root_scope();
    let op = scope.vm_ref().roots.intrinsics.object_proto;
    let dv_proto = alloc_object_with_proto(scope.vm(), op, 28)?;
    let h_proto = scope.root(Value::from_object(dv_proto));

    let p = scope.get_ptr(h_proto);
    define_getter(scope.vm(), p, "buffer", BuiltinId::DataViewGetBuffer)?;
    let p = scope.get_ptr(h_proto);
    define_getter(scope.vm(), p, "byteLength", BuiltinId::DataViewGetByteLength)?;
    let p = scope.get_ptr(h_proto);
    define_getter(scope.vm(), p, "byteOffset", BuiltinId::DataViewGetByteOffset)?;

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
        let p = scope.get_ptr(h_proto);
        def_method(scope.vm(), p, name, id)?;
    }

    let tag_s = scope.vm().alloc_ascii(b"DataView")?;
    let tag_k = symbol_to_prop_key(SYM_TO_STRING_TAG);
    let p_live = scope.get_ptr(h_proto);
    crate::es2024_wave::def_attrs_oom(
        scope.vm(),
        p_live,
        &tag_k,
        Value::from_string(tag_s),
        false,
        false,
        true,
    )?;

    let ctor = alloc_native_fn(scope.vm(), BuiltinId::DataViewCtor as u32, "DataView", 0)?;
    let h_ctor = scope.root(Value::from_object(ctor));
    let p_val = scope.get_local(h_proto).value();
    let c_ptr = scope.get_ptr(h_ctor);
    crate::es2024_wave::def_attrs_oom(scope.vm(), c_ptr, "prototype", p_val, false, false, false)?;
    let c_val = scope.get_local(h_ctor).value();
    let p_ptr = scope.get_ptr(h_proto);
    crate::es2024_wave::def_attrs_oom(scope.vm(), p_ptr, "constructor", c_val, true, false, true)?;

    let g = scope.vm_ref().roots.intrinsics.global_obj;
    let c_val = scope.get_local(h_ctor).value();
    crate::es2024_wave::def_attrs_oom(scope.vm(), g, "DataView", c_val, true, false, true)?;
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
    let mut scope = vm.root_scope();
    let h_ab = scope.root(Value::from_object(ab_ptr));
    let g = Value::from_object(scope.vm_ref().roots.intrinsics.global_obj);
    let a_dv = scope.vm().roots.atoms.intern("DataView");
    let dv_ctor = get_prop_by_atom(scope.vm(), g, a_dv);
    let proto = if dv_ctor.is_object() {
        let wk_proto = scope.vm_ref().wk.prototype;
        let pv = get_prop_by_atom(scope.vm(), dv_ctor, wk_proto);
        pv.as_ptr()
            .filter(|_| pv.is_object())
            .unwrap_or(scope.vm_ref().roots.intrinsics.object_proto)
    } else {
        scope.vm_ref().roots.intrinsics.object_proto
    };
    let obj = alloc_object_with_proto(scope.vm(), proto, 4)?;
    let h_obj = scope.root(Value::from_object(obj));
    let a_buf = scope.vm().roots.atoms.intern_internal(DV_BUF_KEY);
    let a_off = scope.vm().roots.atoms.intern_internal(DV_OFF_KEY);
    let a_len = scope.vm().roots.atoms.intern_internal(DV_LEN_KEY);
    let ab_val = scope.get_local(h_ab).value();
    let obj_ptr = scope.get_ptr(h_obj);
    put_own_prop_unchecked(scope.vm(), obj_ptr, a_buf, ab_val)?;
    let obj_ptr = scope.get_ptr(h_obj);
    put_own_prop_unchecked(scope.vm(), obj_ptr, a_off, Value::from_f64(byte_offset as f64))?;
    let len_v = match byte_len {
        Some(n) => Value::from_f64(n as f64),
        None => Value::UNDEFINED,
    };
    let obj_ptr = scope.get_ptr(h_obj);
    put_own_prop_unchecked(scope.vm(), obj_ptr, a_len, len_v)?;
    let out = scope.get_ptr(h_obj);
    // @ref LLP 0007.023#21-flag_dataview-1--12-on-cellkindobject--c-arraybufferisview331-cellrs-dispatch_abih-dataviewrs-dispatch_fast_w16c — stamp permanent DataView flag
    let sh = unsafe {
        let hdr = &mut *(scope.vm().heap.ptr_to_raw(out) as *mut CellHeader);
        hdr.meta |= ibex_heap::FLAG_DATAVIEW;
        hdr.extra
    };
    scope.vm().state.dataview_shape_id = sh;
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
    let mut scope = vm.root_scope();
    let h_buf = scope.root(buf_val);
    let h_off = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let h_len = scope.root(args.get(2).copied().unwrap_or(Value::UNDEFINED));

    let off_v = scope.get_local(h_off).value();
    let offset = to_index(scope.vm(), off_v)?;
    let ab_live = scope.get_ptr(h_buf);
    if is_ab_detached(scope.vm_ref(), ab_live) {
        return Err(scope
            .vm()
            .make_type_error("Cannot construct a DataView with a detached ArrayBuffer"));
    }
    let buf_len = ab_byte_len(scope.vm_ref(), ab_live);
    if offset > buf_len {
        return Err(scope
            .vm()
            .make_range_error("Start offset is outside the bounds of the buffer"));
    }
    let len_arg = scope.get_local(h_len).value();
    let is_resizable = unsafe {
        ((*(scope.vm_ref().heap.ptr_to_raw(ab_live) as *const CellHeader)).flags()
            & ibex_heap::FLAG_AB_RESIZABLE)
            != 0
    };
    let view_len = if len_arg.is_undefined() {
        if is_resizable { None } else { Some(buf_len - offset) }
    } else {
        let n = to_index(scope.vm(), len_arg)?;
        if offset.checked_add(n).is_none_or(|end| end > buf_len) {
            return Err(scope.vm().make_range_error("Invalid DataView length"));
        }
        Some(n)
    };
    let ab_live = scope.get_ptr(h_buf);
    if is_ab_detached(scope.vm_ref(), ab_live) {
        return Err(scope
            .vm()
            .make_type_error("Cannot construct a DataView with a detached ArrayBuffer"));
    }
    let dv = alloc_dataview_opt(scope.vm(), ab_live, offset, view_len)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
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
            let mut scope = vm.root_scope();
            let h_this = scope.root(this_val);
            let h_off = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
            let h_le = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
            let this_v = scope.get_local(h_this).value();
            let _ = require_dataview(scope.vm(), this_v)?;
            let off_v = scope.get_local(h_off).value();
            let get_off = to_index(scope.vm(), off_v)?;
            let le = unsafe {
                value_to_bool(scope.vm_ref().heap.cage_base(), scope.get_local(h_le).value())
            };
            let this_v = scope.get_local(h_this).value();
            let (ab_ptr, view_off, view_len) = require_dataview(scope.vm(), this_v)?;
            let elem_size = match id {
                BuiltinId::DataViewGetInt8 | BuiltinId::DataViewGetUint8 => 1,
                BuiltinId::DataViewGetInt16 | BuiltinId::DataViewGetUint16 => 2,
                BuiltinId::DataViewGetInt32
                | BuiltinId::DataViewGetUint32
                | BuiltinId::DataViewGetFloat32 => 4,
                _ => 8,
            };
            let mut raw = [0u8; 8];
            #[cfg(feature = "shared-memory")]
            let is_shared = crate::typed_array_shared::is_ab_shared_atomic(scope.vm_ref(), ab_ptr);
            #[cfg(not(feature = "shared-memory"))]
            let is_shared = false;
            if is_shared {
                #[cfg(feature = "shared-memory")]
                crate::typed_array_shared::dv_shared_read_bytes(
                    scope.vm(),
                    ab_ptr,
                    view_off,
                    view_len,
                    get_off,
                    &mut raw[..elem_size],
                )?;
            } else {
                let ptr = view_byte_ptr_ro(scope.vm(), ab_ptr, view_off, view_len, get_off, elem_size)?;
                unsafe { core::ptr::copy_nonoverlapping(ptr, raw.as_mut_ptr(), elem_size) };
            }
            match id {
                BuiltinId::DataViewGetInt8 => Ok(Value::from_f64((raw[0] as i8) as f64)),
                BuiltinId::DataViewGetUint8 => Ok(Value::from_f64(raw[0] as f64)),
                BuiltinId::DataViewGetInt16 => {
                    let b = [raw[0], raw[1]];
                    let v = if le { i16::from_le_bytes(b) } else { i16::from_be_bytes(b) };
                    Ok(Value::from_f64(v as f64))
                }
                BuiltinId::DataViewGetUint16 => {
                    let b = [raw[0], raw[1]];
                    let v = if le { u16::from_le_bytes(b) } else { u16::from_be_bytes(b) };
                    Ok(Value::from_f64(v as f64))
                }
                BuiltinId::DataViewGetInt32 => {
                    let b = [raw[0], raw[1], raw[2], raw[3]];
                    let v = if le { i32::from_le_bytes(b) } else { i32::from_be_bytes(b) };
                    Ok(Value::from_f64(v as f64))
                }
                BuiltinId::DataViewGetUint32 => {
                    let b = [raw[0], raw[1], raw[2], raw[3]];
                    let v = if le { u32::from_le_bytes(b) } else { u32::from_be_bytes(b) };
                    Ok(Value::from_f64(v as f64))
                }
                BuiltinId::DataViewGetFloat32 => {
                    let b = [raw[0], raw[1], raw[2], raw[3]];
                    let bits = if le { u32::from_le_bytes(b) } else { u32::from_be_bytes(b) };
                    Ok(Value::from_f64(f32::from_bits(bits) as f64))
                }
                BuiltinId::DataViewGetFloat64 => {
                    let bits = if le { u64::from_le_bytes(raw) } else { u64::from_be_bytes(raw) };
                    Ok(Value::from_f64(f64::from_bits(bits)))
                }
                BuiltinId::DataViewGetBigInt64 => {
                    let v = if le { i64::from_le_bytes(raw) } else { i64::from_be_bytes(raw) };
                    alloc_bigint(scope.vm(), &BigIntVal::from_i64(v))
                        .map_err(|_| scope.vm().make_range_error("Out of memory"))
                }
                BuiltinId::DataViewGetBigUint64 => {
                    let v = if le { u64::from_le_bytes(raw) } else { u64::from_be_bytes(raw) };
                    alloc_bigint(scope.vm(), &BigIntVal::from_u64(v))
                        .map_err(|_| scope.vm().make_range_error("Out of memory"))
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
            let mut scope = vm.root_scope();
            let h_this = scope.root(this_val);
            let h_off = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
            let h_val = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
            let h_le = scope.root(args.get(2).copied().unwrap_or(Value::UNDEFINED));
            let this_v = scope.get_local(h_this).value();
            let _ = require_dataview(scope.vm(), this_v)?;
            let off_v = scope.get_local(h_off).value();
            let set_off = to_index(scope.vm(), off_v)?;
            let is_big = matches!(
                id,
                BuiltinId::DataViewSetBigInt64 | BuiltinId::DataViewSetBigUint64
            );
            let val_v = scope.get_local(h_val).value();
            let (num_v, big_v) = if is_big {
                let u = to_bigint_64(scope.vm(), val_v)?;
                (0.0, u)
            } else {
                let n = crate::coerce::to_number(scope.vm(), val_v)?;
                (n, 0u64)
            };
            let le = unsafe {
                value_to_bool(scope.vm_ref().heap.cage_base(), scope.get_local(h_le).value())
            };
            let this_v = scope.get_local(h_this).value();
            let (ab_ptr, view_off, view_len) = require_dataview(scope.vm(), this_v)?;
            let elem_size = match id {
                BuiltinId::DataViewSetInt8 | BuiltinId::DataViewSetUint8 => 1,
                BuiltinId::DataViewSetInt16 | BuiltinId::DataViewSetUint16 => 2,
                BuiltinId::DataViewSetInt32
                | BuiltinId::DataViewSetUint32
                | BuiltinId::DataViewSetFloat32 => 4,
                _ => 8,
            };
            let mut raw = [0u8; 8];
            match id {
                BuiltinId::DataViewSetInt8 => raw[0] = (to_int32(num_v) as i8) as u8,
                BuiltinId::DataViewSetUint8 => raw[0] = to_int32(num_v) as u8,
                BuiltinId::DataViewSetInt16 => {
                    let v = to_int32(num_v) as i16;
                    raw[..2].copy_from_slice(&if le { v.to_le_bytes() } else { v.to_be_bytes() });
                }
                BuiltinId::DataViewSetUint16 => {
                    let v = to_int32(num_v) as u16;
                    raw[..2].copy_from_slice(&if le { v.to_le_bytes() } else { v.to_be_bytes() });
                }
                BuiltinId::DataViewSetInt32 => {
                    let v = to_int32(num_v);
                    raw[..4].copy_from_slice(&if le { v.to_le_bytes() } else { v.to_be_bytes() });
                }
                BuiltinId::DataViewSetUint32 => {
                    let v = to_int32(num_v) as u32;
                    raw[..4].copy_from_slice(&if le { v.to_le_bytes() } else { v.to_be_bytes() });
                }
                BuiltinId::DataViewSetFloat32 => {
                    let bits = (num_v as f32).to_bits();
                    raw[..4].copy_from_slice(&if le { bits.to_le_bytes() } else { bits.to_be_bytes() });
                }
                BuiltinId::DataViewSetFloat64 => {
                    let bits = num_v.to_bits();
                    raw.copy_from_slice(&if le { bits.to_le_bytes() } else { bits.to_be_bytes() });
                }
                BuiltinId::DataViewSetBigInt64 => {
                    let v = big_v as i64;
                    raw.copy_from_slice(&if le { v.to_le_bytes() } else { v.to_be_bytes() });
                }
                BuiltinId::DataViewSetBigUint64 => {
                    raw.copy_from_slice(&if le { big_v.to_le_bytes() } else { big_v.to_be_bytes() });
                }
                _ => {}
            }
            #[cfg(feature = "shared-memory")]
            let is_shared = crate::typed_array_shared::is_ab_shared_atomic(scope.vm_ref(), ab_ptr);
            #[cfg(not(feature = "shared-memory"))]
            let is_shared = false;
            if is_shared {
                #[cfg(feature = "shared-memory")]
                crate::typed_array_shared::dv_shared_write_bytes(
                    scope.vm(),
                    ab_ptr,
                    view_off,
                    view_len,
                    set_off,
                    &raw[..elem_size],
                )?;
            } else {
                let ptr = view_byte_ptr_rw(scope.vm(), ab_ptr, view_off, view_len, set_off, elem_size)?;
                unsafe { core::ptr::copy_nonoverlapping(raw.as_ptr(), ptr, elem_size) };
            }
            Ok(Value::UNDEFINED)
        }
        _ => Ok(Value::UNDEFINED),
    }
}
