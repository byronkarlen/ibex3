//! Capability-free WinterCG / WHATWG Web-standard data types:
//! `TextEncoder`, `TextDecoder`, `URLSearchParams`, `URL`, and `Headers`.
//!
//! Zero ambient authority (no network, filesystem, or clock access).
//! Instance state lives in GC-traced properties and arrays, or in host records in
//! `VmRoots::host_slots`, so GC compaction and `VmSnapshotTemplate` resets need no external
//! side table.

use crate::builtin_ids::BuiltinId;
use crate::coerce::to_string_val;
use crate::collections::{SYM_ITERATOR, SYM_TO_STRING_TAG};
use crate::dataview::try_dataview_parts;
use crate::object::{
    alloc_array, alloc_native_fn, alloc_object_with_proto, array_get, array_len, array_push,
    get_prop_result, put_own_prop_unchecked,
};
use crate::string::value_to_bool;
use crate::typed_array::{
    alloc_array_buffer_from_box, alloc_typed_array_view, is_typed_array_detached,
    typed_array_effective_len, typed_array_elem_size, typed_array_kind_from_u16,
};
use crate::vm::Vm;
use ibex_heap::{
    ArrayBufferCell, CellHeader, CellKind, ElementsKind, OutOfMemory, ProxyCell, TypedArrayCell,
    TypedArrayKind,
};
use ibex_value::{HeapPtr32, Value};

// Bound-cap dispatch tags under `BuiltinId::WebApi`
const WA_TEXT_ENCODER_CTOR: u32 = 1;
const WA_TEXT_ENCODER_ENCODE: u32 = 2;
const WA_TEXT_ENCODER_ENCODE_INTO: u32 = 3;
const WA_TEXT_DECODER_CTOR: u32 = 4;
const WA_TEXT_DECODER_DECODE: u32 = 5;

const WA_USP_CTOR: u32 = 10;
const WA_USP_APPEND: u32 = 11;
const WA_USP_DELETE: u32 = 12;
const WA_USP_GET: u32 = 13;
const WA_USP_GET_ALL: u32 = 14;
const WA_USP_HAS: u32 = 15;
const WA_USP_SET: u32 = 16;
const WA_USP_SORT: u32 = 17;
const WA_USP_TO_STRING: u32 = 18;
const WA_USP_ENTRIES: u32 = 19;
const WA_USP_KEYS: u32 = 20;
const WA_USP_VALUES: u32 = 21;
const WA_USP_FOR_EACH: u32 = 22;

const WA_URL_CTOR: u32 = 30;
const WA_URL_TO_STRING: u32 = 31;
const WA_URL_CAN_PARSE: u32 = 32;

const WA_HEADERS_CTOR: u32 = 40;
const WA_HEADERS_APPEND: u32 = 41;
const WA_HEADERS_DELETE: u32 = 42;
const WA_HEADERS_GET: u32 = 43;
const WA_HEADERS_HAS: u32 = 44;
const WA_HEADERS_SET: u32 = 45;
const WA_HEADERS_GET_SET_COOKIE: u32 = 46;
const WA_HEADERS_ENTRIES: u32 = 47;
const WA_HEADERS_KEYS: u32 = 48;
const WA_HEADERS_VALUES: u32 = 49;
const WA_HEADERS_FOR_EACH: u32 = 50;

const WA_USP_GET_SIZE: u32 = 51;

/// A `URLSearchParams` or `Headers` instance keeps its pairs in a host record in
/// `VmRoots::host_slots`, the VM-internal `WeakMap` guest code never reaches, keyed by the
/// instance: an `Array` holding the record's tag, then `name, value, name, value, ...`. Guest
/// code can neither forge a record nor block one by freezing the instance, which carries no
/// own property. The prototypes the constructors install are kept the same way under the
/// global object, so creating an instance runs no guest getter. An embedder's records in the
/// same map use other tags and keys.
/// A record holds at most `MAX_PAIRS` pairs; one that would pass it is refused with
/// `RangeError` before it is stored. The limit bounds each method's work, and keeps every
/// index of the record's `Array` below `DENSE_INDEX_LIMIT`, past which `array_set` stores an
/// index as a property that `array_get` does not read.
const MAX_PAIRS: usize = 1 << 16;
const _: () = assert!(1 + 2 * MAX_PAIRS < crate::array::DENSE_INDEX_LIMIT);
const USP_RECORD: i32 = 0x100;
const HDR_RECORD: i32 = 0x101;
const PROTOS_RECORD: i32 = 0x102;
const PROTO_TEXT_ENCODER: usize = 1;
const PROTO_TEXT_DECODER: usize = 2;
const PROTO_USP: usize = 3;
const PROTO_URL: usize = 4;
const PROTO_HEADERS: usize = 5;

fn def_wa_method(vm: &mut Vm, target: HeapPtr32, name: &str, cap: u32) -> Result<(), OutOfMemory> {
    let saved = vm.push_root(Value::from_object(target));
    let fn_ptr = alloc_native_fn(vm, BuiltinId::WebApi as u32, name, cap)?;
    let atom = vm.roots.atoms.intern(name);
    let t_live = vm.root_at(saved).as_ptr().unwrap();
    vm.pop_roots(saved);
    put_own_prop_unchecked(vm, t_live, atom, Value::from_object(fn_ptr))
}

fn install_class(
    vm: &mut Vm,
    name: &str,
    ctor_cap: u32,
    methods: &[(&str, u32)],
    static_methods: &[(&str, u32)],
    iter_cap: Option<u32>,
) -> Result<HeapPtr32, OutOfMemory> {
    let op = vm.roots.intrinsics.object_proto;
    let proto = alloc_object_with_proto(vm, op, (methods.len() + 4) as u16)?;
    let r_proto = vm.push_root(Value::from_object(proto));

    for &(m_name, cap) in methods {
        let p = vm.root_at(r_proto).as_ptr().unwrap();
        def_wa_method(vm, p, m_name, cap)?;
    }
    if let Some(ic) = iter_cap {
        let fn_ptr = alloc_native_fn(vm, BuiltinId::WebApi as u32, "[Symbol.iterator]", ic)?;
        let a_iter = vm.roots.atoms.intern_symbol(SYM_ITERATOR);
        let p = vm.root_at(r_proto).as_ptr().unwrap();
        put_own_prop_unchecked(vm, p, a_iter, Value::from_object(fn_ptr))?;
    }
    let tag_s = vm.alloc_ascii(name.as_bytes())?;
    let a_tag = vm.roots.atoms.intern_symbol(SYM_TO_STRING_TAG);
    put_own_prop_unchecked(
        vm,
        vm.root_at(r_proto).as_ptr().unwrap(),
        a_tag,
        Value::from_string(tag_s),
    )?;

    let ctor = alloc_native_fn(vm, BuiltinId::WebApi as u32, name, ctor_cap)?;
    let r_ctor = vm.push_root(Value::from_object(ctor));
    for &(s_name, cap) in static_methods {
        let c = vm.root_at(r_ctor).as_ptr().unwrap();
        def_wa_method(vm, c, s_name, cap)?;
    }
    let a_proto = vm.wk.prototype;
    let a_ctor = vm.roots.atoms.intern("constructor");
    let p_val = vm.root_at(r_proto);
    put_own_prop_unchecked(vm, vm.root_at(r_ctor).as_ptr().unwrap(), a_proto, p_val)?;
    let c_val = vm.root_at(r_ctor);
    put_own_prop_unchecked(vm, vm.root_at(r_proto).as_ptr().unwrap(), a_ctor, c_val)?;

    let a_name = vm.roots.atoms.intern(name);
    let g = vm.roots.intrinsics.global_obj;
    let c_val = vm.root_at(r_ctor);
    put_own_prop_unchecked(vm, g, a_name, c_val)?;
    let proto = vm.root_at(r_proto).as_ptr().unwrap();
    vm.pop_roots(r_proto);
    Ok(proto)
}

/// Register `TextEncoder`, `TextDecoder`, `URLSearchParams`, `URL`, and `Headers` on `globalThis`.
pub fn init_web_api_intrinsics(vm: &mut Vm) -> Result<(), OutOfMemory> {
    let protos = alloc_array(vm, 6, ElementsKind::PackedValues)?;
    let r_protos = vm.push_root(Value::from_object(protos));
    let tag = Value::from_i32(PROTOS_RECORD);
    array_push(vm, vm.root_at(r_protos).as_ptr().unwrap(), tag)?;
    let keep = |vm: &mut Vm, proto: HeapPtr32| {
        let protos = vm.root_at(r_protos).as_ptr().unwrap();
        array_push(vm, protos, Value::from_object(proto)).map(drop)
    };
    let proto = install_class(
        vm,
        "TextEncoder",
        WA_TEXT_ENCODER_CTOR,
        &[
            ("encode", WA_TEXT_ENCODER_ENCODE),
            ("encodeInto", WA_TEXT_ENCODER_ENCODE_INTO),
        ],
        &[],
        None,
    )?;
    keep(vm, proto)?;
    let proto = install_class(
        vm,
        "TextDecoder",
        WA_TEXT_DECODER_CTOR,
        &[("decode", WA_TEXT_DECODER_DECODE)],
        &[],
        None,
    )?;
    keep(vm, proto)?;
    let proto = install_class(
        vm,
        "URLSearchParams",
        WA_USP_CTOR,
        &[
            ("append", WA_USP_APPEND),
            ("delete", WA_USP_DELETE),
            ("get", WA_USP_GET),
            ("getAll", WA_USP_GET_ALL),
            ("has", WA_USP_HAS),
            ("set", WA_USP_SET),
            ("sort", WA_USP_SORT),
            ("toString", WA_USP_TO_STRING),
            ("entries", WA_USP_ENTRIES),
            ("keys", WA_USP_KEYS),
            ("values", WA_USP_VALUES),
            ("forEach", WA_USP_FOR_EACH),
        ],
        &[],
        Some(WA_USP_ENTRIES),
    )?;
    keep(vm, proto)?;
    let r_usp = vm.push_root(Value::from_object(proto));
    let getter = alloc_native_fn(vm, BuiltinId::WebApi as u32, "get size", WA_USP_GET_SIZE)?;
    let pair =
        crate::descriptor::alloc_accessor_pair(vm, Value::from_object(getter), Value::UNDEFINED)?;
    let a_size = vm.roots.atoms.intern("size");
    let attrs = crate::shape::PROP_ACCESSOR
        | crate::shape::PROP_CONFIGURABLE
        | crate::shape::PROP_ENUMERABLE;
    let usp_proto = vm.root_at(r_usp).as_ptr().unwrap();
    vm.pop_roots(r_usp);
    let shape_id = unsafe {
        (*(vm.heap.ptr_to_raw(usp_proto) as *const ibex_heap::ObjectCell))
            .header
            .extra
    };
    if let Some((next_shape, slot)) = vm.shapes.transition_add(shape_id, a_size, attrs) {
        let r_p = vm.push_root(Value::from_object(usp_proto));
        let r_v = vm.push_root(pair);
        let live_p = vm.root_at(r_p).as_ptr().unwrap();
        let live_v = vm.root_at(r_v);
        if let Err(e) = crate::object::write_own_slot(vm, live_p, slot, live_v) {
            vm.pop_roots(r_p);
            return Err(e);
        }
        let live_p = vm.root_at(r_p).as_ptr().unwrap();
        vm.pop_roots(r_p);
        unsafe {
            (*(vm.heap.ptr_to_raw(live_p) as *mut ibex_heap::ObjectCell))
                .header
                .extra = next_shape;
        }
    }
    let proto = install_class(
        vm,
        "URL",
        WA_URL_CTOR,
        &[("toString", WA_URL_TO_STRING), ("toJSON", WA_URL_TO_STRING)],
        &[("canParse", WA_URL_CAN_PARSE)],
        None,
    )?;
    keep(vm, proto)?;
    let proto = install_class(
        vm,
        "Headers",
        WA_HEADERS_CTOR,
        &[
            ("append", WA_HEADERS_APPEND),
            ("delete", WA_HEADERS_DELETE),
            ("get", WA_HEADERS_GET),
            ("has", WA_HEADERS_HAS),
            ("set", WA_HEADERS_SET),
            ("getSetCookie", WA_HEADERS_GET_SET_COOKIE),
            ("entries", WA_HEADERS_ENTRIES),
            ("keys", WA_HEADERS_KEYS),
            ("values", WA_HEADERS_VALUES),
            ("forEach", WA_HEADERS_FOR_EACH),
        ],
        &[],
        Some(WA_HEADERS_ENTRIES),
    )?;
    keep(vm, proto)?;
    let global = Value::from_object(vm.roots.intrinsics.global_obj);
    let protos = vm.root_at(r_protos);
    vm.pop_roots(r_protos);
    set_host_record(vm, global, protos)
}

/// The record of tag `tag` stored under `key` in `VmRoots::host_slots`, if there is one.
fn host_record(vm: &Vm, key: Value, tag: i32) -> Option<HeapPtr32> {
    let wm = vm.roots.host_slots;
    if !key.is_object() || wm.is_null() {
        return None;
    }
    let rec = crate::collections::map_get(vm, wm, key)?;
    let p = rec.as_ptr().filter(|_| rec.is_object())?;
    let hdr = unsafe { *(vm.heap.ptr_to_raw(p) as *const CellHeader) };
    let is_array = hdr.kind() == Some(CellKind::Array);
    (is_array && array_get(vm, p, 0).as_f64() == Some(f64::from(tag))).then_some(p)
}

/// Store `record` under `key` in `VmRoots::host_slots`, creating the map on first use.
fn set_host_record(vm: &mut Vm, key: Value, record: Value) -> Result<(), OutOfMemory> {
    let r_key = vm.push_root(key);
    vm.push_root(record);
    if vm.roots.host_slots.is_null() {
        let wp = vm.roots.intrinsics.weakmap_proto;
        match crate::collections::alloc_collection(vm, CellKind::WeakMap, wp) {
            Ok(wm) => vm.roots.host_slots = wm,
            Err(e) => {
                vm.pop_roots(r_key);
                return Err(e);
            }
        }
    }
    let (key, record) = (vm.root_at(r_key), vm.root_at(r_key + 1));
    vm.pop_roots(r_key);
    let wm = vm.roots.host_slots;
    crate::collections::map_set(vm, wm, key, record, true)
}

/// The prototype the constructor at `slot` of the prototypes record installed.
fn installed_proto(vm: &mut Vm, slot: usize) -> Result<HeapPtr32, Value> {
    let global = Value::from_object(vm.roots.intrinsics.global_obj);
    let proto = host_record(vm, global, PROTOS_RECORD).map(|rec| array_get(vm, rec, slot));
    match proto.and_then(|p| p.as_ptr().filter(|_| p.is_object())) {
        Some(p) => Ok(p),
        None => Err(vm.make_type_error("web API prototypes are not installed")),
    }
}

fn oom(vm: &mut Vm) -> Value {
    vm.make_range_error("Out of memory")
}

/// Charge fuel proportional to `bytes` processed in Rust Web API helpers.
fn charge_bytes_fuel(vm: &mut Vm, bytes: usize) -> Result<(), Value> {
    let units = ((bytes / 64).max(1)) as u64;
    vm.charge_runtime_fuel(units).map_err(|_| Value::UNDEFINED)
}

/// Dispatch all `BuiltinId::WebApi` calls by `bound_cap`.
/// Roots `this_val` and `args` across all allocations/coercions for GC-stress safety.
pub fn dispatch_web_api(
    vm: &mut Vm,
    cap: u32,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let r_this = vm.push_root(this_val);
    let r_a0 = vm.push_root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let r_a1 = vm.push_root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let res = match cap {
        WA_TEXT_ENCODER_CTOR => text_encoder_ctor(vm),
        WA_TEXT_ENCODER_ENCODE => text_encoder_encode(vm, r_a0),
        WA_TEXT_ENCODER_ENCODE_INTO => text_encoder_encode_into(vm, r_a0, r_a1),
        WA_TEXT_DECODER_CTOR => text_decoder_ctor(vm, r_a0, r_a1),
        WA_TEXT_DECODER_DECODE => text_decoder_decode(vm, r_this, r_a0),

        WA_USP_CTOR => usp_ctor(vm, r_a0),
        WA_USP_APPEND => usp_append(vm, r_this, r_a0, r_a1),
        WA_USP_DELETE => usp_delete(vm, r_this, r_a0, r_a1),
        WA_USP_GET => usp_get(vm, r_this, r_a0),
        WA_USP_GET_ALL => usp_get_all(vm, r_this, r_a0),
        WA_USP_HAS => usp_has(vm, r_this, r_a0, r_a1),
        WA_USP_SET => usp_set(vm, r_this, r_a0, r_a1),
        WA_USP_SORT => usp_sort(vm, r_this),
        WA_USP_TO_STRING => usp_to_string(vm, r_this),
        WA_USP_ENTRIES => pairs_iter_array(vm, r_this, USP_RECORD, 0),
        WA_USP_KEYS => pairs_iter_array(vm, r_this, USP_RECORD, 1),
        WA_USP_VALUES => pairs_iter_array(vm, r_this, USP_RECORD, 2),
        WA_USP_FOR_EACH => pairs_for_each(vm, r_this, USP_RECORD, r_a0, r_a1),
        WA_USP_GET_SIZE => usp_size(vm, r_this),

        WA_URL_CTOR => url_ctor(vm, args.len(), r_a0, r_a1),
        WA_URL_TO_STRING => url_to_string(vm, r_this),
        WA_URL_CAN_PARSE => url_can_parse(vm, args.len(), r_a0, r_a1),

        WA_HEADERS_CTOR => headers_ctor(vm, r_a0),
        WA_HEADERS_APPEND => headers_append(vm, r_this, r_a0, r_a1),
        WA_HEADERS_DELETE => headers_delete(vm, r_this, r_a0),
        WA_HEADERS_GET => headers_get(vm, r_this, r_a0),
        WA_HEADERS_HAS => headers_has(vm, r_this, r_a0),
        WA_HEADERS_SET => headers_set(vm, r_this, r_a0, r_a1),
        WA_HEADERS_GET_SET_COOKIE => headers_get_set_cookie(vm, r_this),
        WA_HEADERS_ENTRIES => pairs_iter_array(vm, r_this, HDR_RECORD, 0),
        WA_HEADERS_KEYS => pairs_iter_array(vm, r_this, HDR_RECORD, 1),
        WA_HEADERS_VALUES => pairs_iter_array(vm, r_this, HDR_RECORD, 2),
        WA_HEADERS_FOR_EACH => pairs_for_each(vm, r_this, HDR_RECORD, r_a0, r_a1),

        _ => Ok(Value::UNDEFINED),
    };
    vm.pop_roots(r_this);
    res
}

// ============================================================================
// TextEncoder / TextDecoder
// ============================================================================

fn text_encoder_ctor(vm: &mut Vm) -> Result<Value, Value> {
    let proto = installed_proto(vm, PROTO_TEXT_ENCODER)?;
    let obj = alloc_object_with_proto(vm, proto, 4).map_err(|_| oom(vm))?;
    let r_obj = vm.push_root(Value::from_object(obj));
    let enc_s = vm.alloc_ascii(b"utf-8").map_err(|_| {
        vm.pop_roots(r_obj);
        oom(vm)
    })?;
    let a_enc = vm.roots.atoms.intern("encoding");
    let live = vm.root_at(r_obj).as_ptr().unwrap();
    put_own_prop_unchecked(vm, live, a_enc, Value::from_string(enc_s)).map_err(|_| {
        vm.pop_roots(r_obj);
        oom(vm)
    })?;
    let out = vm.root_at(r_obj);
    vm.pop_roots(r_obj);
    Ok(out)
}

fn text_encoder_encode(vm: &mut Vm, r_src: usize) -> Result<Value, Value> {
    let v = vm.root_at(r_src);
    let input = if v.is_undefined() {
        String::new()
    } else {
        to_string_val(vm, v)?
    };
    charge_bytes_fuel(vm, input.len())?;
    if input.len() > vm.heap.max_heap_bytes {
        return Err(heap_full(vm));
    }
    let bytes = input.into_bytes().into_boxed_slice();
    let len = bytes.len();
    let ab = alloc_array_buffer_from_box(vm, bytes).map_err(|_| oom(vm))?;
    let ta = alloc_typed_array_view(vm, TypedArrayKind::Uint8, ab, 0, len).map_err(|_| oom(vm))?;
    Ok(Value::from_object(ta))
}

fn text_encoder_encode_into(vm: &mut Vm, r_src: usize, r_dst: usize) -> Result<Value, Value> {
    let src_v = vm.root_at(r_src);
    let src = if src_v.is_undefined() {
        String::new()
    } else {
        to_string_val(vm, src_v)?
    };
    // Reload `dst_val` from its GC root after `to_string_val` (which may invoke user code & GC).
    let dst_val = vm.root_at(r_dst);
    let Some(dst_ptr) = dst_val.as_ptr().filter(|_| dst_val.is_object()) else {
        return Err(vm.make_type_error("TextEncoder.encodeInto destination must be a Uint8Array"));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(dst_ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::TypedArray) || hdr.aux() != TypedArrayKind::Uint8 as u16 {
        return Err(vm.make_type_error("TextEncoder.encodeInto destination must be a Uint8Array"));
    }
    if hdr.is_frozen_cell() {
        return Err(vm.make_type_error("Cannot write to frozen Uint8Array"));
    }
    let (cap, ept_handle, byte_offset) = {
        let ta = unsafe { &*(vm.heap.ptr_to_raw(dst_ptr) as *const TypedArrayCell) };
        let eff = if is_typed_array_detached(vm, ta) {
            0
        } else {
            typed_array_effective_len(vm, ta)
        };
        (eff, ta.ept_handle, ta.byte_offset as usize)
    };
    charge_bytes_fuel(vm, src.len().min(cap.saturating_mul(4)))?;
    if vm.heap.ept.is_readonly_buffer(ept_handle) {
        return Err(vm.make_type_error("Cannot modify read-only shared ArrayBuffer"));
    }
    let mut read_u16 = 0usize;
    let mut written = 0usize;
    if cap > 0
        && let Some(dst_slice) = unsafe {
            vm.heap
                .ept
                .resolve_subslice_mut(ept_handle, ibex_heap::EPT_KIND_BUFFER, byte_offset, cap)
        }
    {
        let mut buf = [0u8; 4];
        for ch in src.chars() {
            let encoded = ch.encode_utf8(&mut buf).as_bytes();
            if written + encoded.len() > cap {
                break;
            }
            dst_slice[written..written + encoded.len()].copy_from_slice(encoded);
            written += encoded.len();
            read_u16 += ch.len_utf16();
        }
    }
    let op = vm.roots.intrinsics.object_proto;
    let res = alloc_object_with_proto(vm, op, 4).map_err(|_| oom(vm))?;
    let r_res = vm.push_root(Value::from_object(res));
    let a_read = vm.roots.atoms.intern("read");
    let a_written = vm.roots.atoms.intern("written");
    put_own_prop_unchecked(
        vm,
        vm.root_at(r_res).as_ptr().unwrap(),
        a_read,
        Value::from_f64(read_u16 as f64),
    )
    .map_err(|_| {
        vm.pop_roots(r_res);
        oom(vm)
    })?;
    put_own_prop_unchecked(
        vm,
        vm.root_at(r_res).as_ptr().unwrap(),
        a_written,
        Value::from_f64(written as f64),
    )
    .map_err(|_| {
        vm.pop_roots(r_res);
        oom(vm)
    })?;
    let out = vm.root_at(r_res);
    vm.pop_roots(r_res);
    Ok(out)
}

fn text_decoder_ctor(vm: &mut Vm, r_label: usize, r_opts: usize) -> Result<Value, Value> {
    let label_v = vm.root_at(r_label);
    let label = if label_v.is_undefined() {
        "utf-8".to_owned()
    } else {
        to_string_val(vm, label_v)?.trim().to_ascii_lowercase()
    };
    let canonical = match label.as_str() {
        "utf-8" | "utf8" | "unicode-1-1-utf-8" => "utf-8",
        "latin1" | "iso-8859-1" | "ascii" | "us-ascii" | "windows-1252" => "windows-1252",
        _ => return Err(vm.make_range_error(&format!("Unsupported TextDecoder encoding: {label}"))),
    };
    let opts = vm.root_at(r_opts);
    let (fatal, ignore_bom) = if opts.is_object() {
        let a_fatal = vm.roots.atoms.intern("fatal");
        let a_bom = vm.roots.atoms.intern("ignoreBOM");
        let fv = get_prop_result(vm, vm.root_at(r_opts), a_fatal, None)?;
        let fatal = unsafe { value_to_bool(vm.heap.cage_base(), fv) };
        let bv = get_prop_result(vm, vm.root_at(r_opts), a_bom, None)?;
        let ignore_bom = unsafe { value_to_bool(vm.heap.cage_base(), bv) };
        (fatal, ignore_bom)
    } else {
        (false, false)
    };

    let proto = installed_proto(vm, PROTO_TEXT_DECODER)?;
    let obj = alloc_object_with_proto(vm, proto, 4).map_err(|_| oom(vm))?;
    let r_obj = vm.push_root(Value::from_object(obj));
    let enc_s = vm.alloc_ascii(canonical.as_bytes()).map_err(|_| {
        vm.pop_roots(r_obj);
        oom(vm)
    })?;
    let a_enc = vm.roots.atoms.intern("encoding");
    let a_fatal = vm.roots.atoms.intern("fatal");
    let a_bom = vm.roots.atoms.intern("ignoreBOM");
    put_own_prop_unchecked(
        vm,
        vm.root_at(r_obj).as_ptr().unwrap(),
        a_enc,
        Value::from_string(enc_s),
    )
    .map_err(|_| {
        vm.pop_roots(r_obj);
        oom(vm)
    })?;
    put_own_prop_unchecked(
        vm,
        vm.root_at(r_obj).as_ptr().unwrap(),
        a_fatal,
        Value::from_bool(fatal),
    )
    .map_err(|_| {
        vm.pop_roots(r_obj);
        oom(vm)
    })?;
    put_own_prop_unchecked(
        vm,
        vm.root_at(r_obj).as_ptr().unwrap(),
        a_bom,
        Value::from_bool(ignore_bom),
    )
    .map_err(|_| {
        vm.pop_roots(r_obj);
        oom(vm)
    })?;
    let out = vm.root_at(r_obj);
    vm.pop_roots(r_obj);
    Ok(out)
}

fn extract_buffer_source_bytes(vm: &mut Vm, val: Value) -> Result<Vec<u8>, Value> {
    if val.is_undefined() {
        return Ok(Vec::new());
    }
    let Some(ptr) = val.as_ptr().filter(|_| val.is_object()) else {
        return Err(
            vm.make_type_error("TextDecoder.decode requires an ArrayBuffer or ArrayBufferView")
        );
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::ArrayBuffer) => {
            let (len, ept_handle) = {
                let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
                (ab.header.extra as usize, ab.ept_handle)
            };
            if len > vm.heap.max_heap_bytes {
                return Err(heap_full(vm));
            }
            charge_bytes_fuel(vm, len)?;
            let slice = unsafe {
                vm.heap
                    .ept
                    .resolve_subslice(ept_handle, ibex_heap::EPT_KIND_BUFFER, 0, len)
                    .unwrap_or(&[])
            };
            Ok(slice.to_vec())
        }
        Some(CellKind::TypedArray) => {
            let (detached, byte_len, ept_handle, byte_offset) = {
                let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
                let kind =
                    typed_array_kind_from_u16(ta.header.aux()).unwrap_or(TypedArrayKind::Uint8);
                let byte_len = typed_array_effective_len(vm, ta) * typed_array_elem_size(kind);
                (
                    is_typed_array_detached(vm, ta),
                    byte_len,
                    ta.ept_handle,
                    ta.byte_offset as usize,
                )
            };
            if detached {
                return Ok(Vec::new());
            }
            if byte_len > vm.heap.max_heap_bytes {
                return Err(heap_full(vm));
            }
            charge_bytes_fuel(vm, byte_len)?;
            let slice = unsafe {
                vm.heap
                    .ept
                    .resolve_subslice(
                        ept_handle,
                        ibex_heap::EPT_KIND_BUFFER,
                        byte_offset,
                        byte_len,
                    )
                    .unwrap_or(&[])
            };
            Ok(slice.to_vec())
        }
        Some(CellKind::Object) => {
            if let Some((ab_ptr, off, len)) = try_dataview_parts(vm, val) {
                let (ab_len, ept_handle) = {
                    let ab = unsafe { &*(vm.heap.ptr_to_raw(ab_ptr) as *const ArrayBufferCell) };
                    (ab.header.extra as usize, ab.ept_handle)
                };
                if off.checked_add(len).is_none_or(|end| end > ab_len) {
                    return Ok(Vec::new());
                }
                if len > vm.heap.max_heap_bytes {
                    return Err(heap_full(vm));
                }
                charge_bytes_fuel(vm, len)?;
                let slice = unsafe {
                    vm.heap
                        .ept
                        .resolve_subslice(ept_handle, ibex_heap::EPT_KIND_BUFFER, off, len)
                        .unwrap_or(&[])
                };
                return Ok(slice.to_vec());
            }
            Err(vm.make_type_error("TextDecoder.decode requires an ArrayBuffer or ArrayBufferView"))
        }
        _ => {
            Err(vm.make_type_error("TextDecoder.decode requires an ArrayBuffer or ArrayBufferView"))
        }
    }
}

fn text_decoder_decode(vm: &mut Vm, r_this: usize, r_in: usize) -> Result<Value, Value> {
    let a_enc = vm.roots.atoms.intern("encoding");
    let a_fatal = vm.roots.atoms.intern("fatal");
    let a_bom = vm.roots.atoms.intern("ignoreBOM");
    let enc_s = if vm.root_at(r_this).is_object() {
        let ev = get_prop_result(vm, vm.root_at(r_this), a_enc, None)?;
        to_string_val(vm, ev)?
    } else {
        "utf-8".to_owned()
    };
    let fatal = if vm.root_at(r_this).is_object() {
        let fv = get_prop_result(vm, vm.root_at(r_this), a_fatal, None)?;
        unsafe { value_to_bool(vm.heap.cage_base(), fv) }
    } else {
        false
    };
    let ignore_bom = if vm.root_at(r_this).is_object() {
        let bv = get_prop_result(vm, vm.root_at(r_this), a_bom, None)?;
        unsafe { value_to_bool(vm.heap.cage_base(), bv) }
    } else {
        false
    };
    let bytes = extract_buffer_source_bytes(vm, vm.root_at(r_in))?;
    if bytes.len().saturating_mul(3) > vm.heap.max_heap_bytes.saturating_mul(2)
        && bytes.len() > vm.heap.max_heap_bytes / 2
    {
        return Err(heap_full(vm));
    }

    let decoded = if enc_s == "windows-1252" {
        bytes.iter().map(|&b| b as char).collect::<String>()
    } else {
        let slice = if !ignore_bom && bytes.starts_with(&[0xEF, 0xBB, 0xBF]) {
            &bytes[3..]
        } else {
            &bytes[..]
        };
        if fatal {
            match core::str::from_utf8(slice) {
                Ok(s) => s.to_owned(),
                Err(_) => {
                    return Err(
                        vm.make_type_error("The encoded data was not valid for encoding utf-8")
                    );
                }
            }
        } else {
            String::from_utf8_lossy(slice).into_owned()
        }
    };
    let sp = vm.alloc_str(&decoded).map_err(|_| oom(vm))?;
    Ok(Value::from_string(sp))
}

// ============================================================================
// Pair records (URLSearchParams & Headers)
// ============================================================================

/// The text of a string a pair record holds.
fn record_str(vm: &Vm, v: Value) -> String {
    match v.as_ptr().filter(|_| v.is_string()) {
        Some(p) => unsafe { crate::string::heap_string_to_rust(&vm.heap, p) },
        None => String::new(),
    }
}

/// The pairs of the receiver at `r_this`, which must be an instance whose record has `tag`:
/// any other receiver throws `TypeError`. Reading charges one fuel unit per pair.
///
/// A record built here holds at most `MAX_PAIRS` pairs, every index of which `array_get` reads
/// densely, and its text was copied onto the heap pair by pair. A restored snapshot can carry
/// any record, so both are checked before any text is copied: more pairs, or text whose heap
/// bytes, counted at each use, pass the heap limit, throw `RangeError`. What this returns is
/// then at most twice the heap limit as UTF-8.
fn read_pairs(vm: &mut Vm, r_this: usize, tag: i32) -> Result<Vec<(String, String)>, Value> {
    let Some(rec) = host_record(vm, vm.root_at(r_this), tag) else {
        return Err(vm.make_type_error("Illegal invocation"));
    };
    let n = array_len(vm, rec).saturating_sub(1) / 2;
    if n > MAX_PAIRS {
        return Err(vm.make_range_error("a pair list holds at most 65,536 pairs"));
    }
    vm.charge_runtime_fuel(n as u64)
        .map_err(|_| Value::UNDEFINED)?;
    let text_bytes = (1..=2 * n).fold(0usize, |sum, i| {
        let v = array_get(vm, rec, i);
        let bytes = match v.as_ptr().filter(|_| v.is_string()) {
            Some(p) => unsafe { crate::string::string_parts(&vm.heap, p).0.len() },
            None => 0,
        };
        sum.saturating_add(bytes)
    });
    if text_bytes > vm.heap.max_heap_bytes {
        return Err(vm.make_range_error("a pair list holds more text than the heap"));
    }
    // Reading allocates nothing on the heap, so `rec` stays where it is.
    let mut out = Vec::with_capacity(n.min(64));
    for i in 0..n {
        let k = record_str(vm, array_get(vm, rec, 1 + 2 * i));
        let v = record_str(vm, array_get(vm, rec, 2 + 2 * i));
        out.push((k, v));
    }
    Ok(out)
}

/// A pair record under construction: an `Array` rooted at `root` that holds the tag and then
/// each pair as it is appended. A name and a value are copied onto the heap when their pair is
/// appended, so the heap limit bounds the record's text and the host holds one string at a
/// time, however often an init repeats one long string.
struct RecordBuilder {
    root: usize,
    pairs: usize,
}

/// A heap refusal while a record is built ends the turn (`Vm::memory_exhausted`), as any
/// allocation the guest cannot shrink does; it is not a guest exception.
fn heap_full(vm: &mut Vm) -> Value {
    vm.state.status = crate::abi::DISPATCH_OOM;
    Value::UNDEFINED
}

impl RecordBuilder {
    fn push(&mut self, vm: &mut Vm, name: &str, value: &str) -> Result<(), Value> {
        if self.pairs == MAX_PAIRS {
            return Err(vm.make_range_error("a pair list holds at most 65,536 pairs"));
        }
        for text in [name, value] {
            // The VM's cached empty and one-character strings are shared, not copied.
            let sp = match text.as_bytes() {
                [] => vm.get_empty_str(),
                &[b] if b.is_ascii() => vm.get_ascii_char_str(b),
                _ => vm.alloc_str(text),
            };
            let sp = sp.map_err(|_| heap_full(vm))?;
            let arr = vm.root_at(self.root).as_ptr().unwrap();
            array_push(vm, arr, Value::from_string(sp)).map_err(|_| heap_full(vm))?;
        }
        self.pairs += 1;
        Ok(())
    }
}

/// Build a record with `tag` by `fill` and store it for the instance at `r_this`, replacing the
/// one it had. A refusal anywhere leaves the instance's record as it was.
fn build_record(
    vm: &mut Vm,
    r_this: usize,
    tag: i32,
    fill: impl FnOnce(&mut Vm, &mut RecordBuilder) -> Result<(), Value>,
) -> Result<(), Value> {
    let arr = alloc_array(vm, 8, ElementsKind::PackedValues).map_err(|_| heap_full(vm))?;
    let root = vm.push_root(Value::from_object(arr));
    let mut rec = RecordBuilder { root, pairs: 0 };
    let res = array_push(vm, arr, Value::from_i32(tag))
        .map_err(|_| heap_full(vm))
        .and_then(|_| fill(vm, &mut rec))
        .and_then(|()| {
            let (key, record) = (vm.root_at(r_this), vm.root_at(root));
            set_host_record(vm, key, record).map_err(|_| heap_full(vm))
        });
    // Also drops what a refused `fill` left rooted above the record.
    vm.pop_roots(root);
    res
}

/// Replace the record of the instance at `r_this` with `tag` and `pairs`.
fn write_pairs(
    vm: &mut Vm,
    r_this: usize,
    tag: i32,
    pairs: &[(String, String)],
) -> Result<(), Value> {
    build_record(vm, r_this, tag, |vm, rec| {
        pairs.iter().try_for_each(|(k, v)| rec.push(vm, k, v))
    })
}

/// How an init's pair is stored: as read (`URLSearchParams`), or with the name lowercased and
/// the value trimmed (`Headers`).
type Normalize = fn(String, String) -> (String, String);

/// Build the record of the new instance at `r_this` from the init object at `r_init`: an
/// `Array` is a sequence of pairs, anything else a record of its own enumerable properties.
/// Each item or property charges one fuel unit before it is read.
fn init_record(
    vm: &mut Vm,
    r_this: usize,
    r_init: usize,
    tag: i32,
    what: &str,
    normalize: Normalize,
) -> Result<(), Value> {
    build_record(vm, r_this, tag, |vm, rec| {
        if is_array_value(vm, vm.root_at(r_init)) {
            sequence_into(vm, r_init, rec, what, normalize)
        } else {
            properties_into(vm, r_init, rec, what, normalize)
        }
    })
}

fn not_a_pair(vm: &mut Vm, what: &str) -> Value {
    vm.make_type_error(&format!(
        "{what} sequence pair must be an array of length 2"
    ))
}

/// Append the pairs of a sequence init, `[[name, value], ...]`, whose `Array` is at `r_init`.
/// Each item must be an `Array` of length 2.
fn sequence_into(
    vm: &mut Vm,
    r_init: usize,
    rec: &mut RecordBuilder,
    what: &str,
    normalize: Normalize,
) -> Result<(), Value> {
    let len = array_len(vm, vm.root_at(r_init).as_ptr().unwrap());
    for i in 0..len {
        vm.charge_runtime_fuel(1).map_err(|_| Value::UNDEFINED)?;
        // A guest `toString` may shrink the init; `array_get` reads past its end as a hole.
        let item = array_get(vm, vm.root_at(r_init).as_ptr().unwrap(), i);
        let is_pair = item.as_ptr().filter(|_| item.is_object()).is_some_and(|p| {
            let hdr = unsafe { *(vm.heap.ptr_to_raw(p) as *const CellHeader) };
            hdr.kind() == Some(CellKind::Array) && array_len(vm, p) == 2
        });
        if !is_pair {
            return Err(not_a_pair(vm, what));
        }
        let r_it = vm.push_root(item);
        let k = array_get(vm, vm.root_at(r_it).as_ptr().unwrap(), 0);
        let k = to_string_val(vm, k)?;
        let v = array_get(vm, vm.root_at(r_it).as_ptr().unwrap(), 1);
        let v = to_string_val(vm, v)?;
        vm.pop_roots(r_it);
        let (k, v) = normalize(k, v);
        rec.push(vm, &k, &v)?;
    }
    Ok(())
}

/// Append the pairs of a record init, `{ name: value, ... }`, at `r_init`: its own enumerable
/// string-keyed properties and their values. A typed array or a `String` object is iterable,
/// so WebIDL reads it as a sequence, none of whose items is a pair: an empty one adds nothing
/// and any other is refused before a single index is named. A proxy is judged by the object
/// it forwards to before any trap runs, since enumerating its keys enumerates that object's,
/// and an `ownKeys` trap naming more keys than a record holds is refused before any is read.
fn properties_into(
    vm: &mut Vm,
    r_init: usize,
    rec: &mut RecordBuilder,
    what: &str,
    normalize: Normalize,
) -> Result<(), Value> {
    let target = forwarded_target(vm, vm.root_at(r_init))?;
    if let Some(len) = indexed_len(vm, target) {
        return if len == 0 {
            Ok(())
        } else {
            Err(not_a_pair(vm, what))
        };
    }
    if is_array_value(vm, target) && array_len(vm, target.as_ptr().unwrap()) > MAX_PAIRS {
        return Err(vm.make_range_error("a pair list holds at most 65,536 pairs"));
    }
    // The names are heap strings, charged to the heap as they are made.
    let init = vm.root_at(r_init);
    let keys = if crate::proxy::is_proxy(vm, init) {
        crate::proxy::proxy_keys_values_entries_within(vm, init, 0, Some(MAX_PAIRS))?
    } else {
        crate::descriptor::builtin_object_keys_values_entries(vm, init, 0)?
    };
    let r_keys = vm.push_root(keys);
    let n = array_len(vm, keys.as_ptr().unwrap());
    if n > MAX_PAIRS {
        return Err(vm.make_range_error("a pair list holds at most 65,536 pairs"));
    }
    for i in 0..n {
        vm.charge_runtime_fuel(1).map_err(|_| Value::UNDEFINED)?;
        let k = record_str(vm, array_get(vm, vm.root_at(r_keys).as_ptr().unwrap(), i));
        let atom = vm.roots.atoms.intern(&k);
        let val = get_prop_result(vm, vm.root_at(r_init), atom, None)?;
        let v = to_string_val(vm, val)?;
        let (k, v) = normalize(k, v);
        rec.push(vm, &k, &v)?;
    }
    vm.pop_roots(r_keys);
    Ok(())
}

/// The most proxies a pair init's chain may hold. Enumerating the init forwards each key's
/// descriptor and value read down the chain by native recursion, a frame per link, so a longer
/// chain is refused before any trap runs; at this length the recursion stays well within a
/// thread's default stack.
const MAX_FORWARDED_LINKS: usize = 1024;

/// The object a chain of proxies at `v` forwards to, or `v` when it is no proxy. A revoked
/// link ends the walk at that proxy, whose enumeration then refuses it. A chain of more than
/// `MAX_FORWARDED_LINKS` proxies throws `RangeError`.
fn forwarded_target(vm: &mut Vm, mut v: Value) -> Result<Value, Value> {
    for _ in 0..=MAX_FORWARDED_LINKS {
        if !crate::proxy::is_proxy(vm, v) {
            return Ok(v);
        }
        let cell = unsafe { &*(vm.heap.ptr_to_raw(v.as_ptr().unwrap()) as *const ProxyCell) };
        if cell.header.extra != 0 || cell.target.is_null() {
            return Ok(v);
        }
        v = Value::from_object(cell.target);
    }
    Err(vm.make_range_error("Maximum call stack size exceeded"))
}

/// The element count of a typed array or a `String` object, whose index keys are not stored
/// as properties.
fn indexed_len(vm: &Vm, v: Value) -> Option<usize> {
    let p = v.as_ptr().filter(|_| v.is_object())?;
    let hdr = unsafe { *(vm.heap.ptr_to_raw(p) as *const CellHeader) };
    if hdr.kind() == Some(CellKind::TypedArray) {
        let ta = unsafe { &*(vm.heap.ptr_to_raw(p) as *const TypedArrayCell) };
        return Some(if is_typed_array_detached(vm, ta) {
            0
        } else {
            typed_array_effective_len(vm, ta)
        });
    }
    let prim = crate::es2024_ops::unbox_primitive(vm, v)?;
    let sp = prim.as_ptr().filter(|_| prim.is_string())?;
    Some(unsafe { crate::string::string_parts(&vm.heap, sp).2 as usize })
}

fn pairs_iter_array(vm: &mut Vm, r_this: usize, tag: i32, mode: u8) -> Result<Value, Value> {
    let pairs = read_pairs(vm, r_this, tag)?;
    let arr = alloc_array(vm, pairs.len(), ElementsKind::PackedValues).map_err(|_| oom(vm))?;
    let r_arr = vm.push_root(Value::from_object(arr));
    for (k, v) in pairs {
        match mode {
            0 => {
                let entry = alloc_array(vm, 2, ElementsKind::PackedValues).map_err(|_| {
                    vm.pop_roots(r_arr);
                    oom(vm)
                })?;
                let r_e = vm.push_root(Value::from_object(entry));
                let ks = vm.alloc_str(&k).map_err(|_| {
                    vm.pop_roots(r_arr);
                    oom(vm)
                })?;
                array_push(
                    vm,
                    vm.root_at(r_e).as_ptr().unwrap(),
                    Value::from_string(ks),
                )
                .map_err(|_| {
                    vm.pop_roots(r_arr);
                    oom(vm)
                })?;
                let vs = vm.alloc_str(&v).map_err(|_| {
                    vm.pop_roots(r_arr);
                    oom(vm)
                })?;
                array_push(
                    vm,
                    vm.root_at(r_e).as_ptr().unwrap(),
                    Value::from_string(vs),
                )
                .map_err(|_| {
                    vm.pop_roots(r_arr);
                    oom(vm)
                })?;
                let ev = vm.root_at(r_e);
                vm.pop_roots(r_e);
                array_push(vm, vm.root_at(r_arr).as_ptr().unwrap(), ev).map_err(|_| {
                    vm.pop_roots(r_arr);
                    oom(vm)
                })?;
            }
            1 => {
                let ks = vm.alloc_str(&k).map_err(|_| {
                    vm.pop_roots(r_arr);
                    oom(vm)
                })?;
                array_push(
                    vm,
                    vm.root_at(r_arr).as_ptr().unwrap(),
                    Value::from_string(ks),
                )
                .map_err(|_| {
                    vm.pop_roots(r_arr);
                    oom(vm)
                })?;
            }
            _ => {
                let vs = vm.alloc_str(&v).map_err(|_| {
                    vm.pop_roots(r_arr);
                    oom(vm)
                })?;
                array_push(
                    vm,
                    vm.root_at(r_arr).as_ptr().unwrap(),
                    Value::from_string(vs),
                )
                .map_err(|_| {
                    vm.pop_roots(r_arr);
                    oom(vm)
                })?;
            }
        }
    }
    // Keep `r_arr` rooted across `values` property lookup and call.
    let a_vals = vm.roots.atoms.intern("values");
    let fn_val =
        get_prop_result(vm, vm.root_at(r_arr), a_vals, None).inspect_err(|_| vm.pop_roots(r_arr))?;
    let res = if fn_val.is_object() {
        let r_fn = vm.push_root(fn_val);
        let out = vm.root_at(r_arr);
        let call_res = vm.call_value(vm.root_at(r_fn), out, &[]);
        vm.pop_roots(r_fn);
        call_res
    } else {
        Ok(vm.root_at(r_arr))
    };
    vm.pop_roots(r_arr);
    res
}

fn pairs_for_each(
    vm: &mut Vm,
    r_this: usize,
    tag: i32,
    r_cb: usize,
    r_ta: usize,
) -> Result<Value, Value> {
    let pairs = read_pairs(vm, r_this, tag)?;
    for (k, v) in pairs {
        let vs = vm.alloc_str(&v).map_err(|_| oom(vm))?;
        let r_v = vm.push_root(Value::from_string(vs));
        let ks = vm.alloc_str(&k).map_err(|_| {
            vm.pop_roots(r_v);
            oom(vm)
        })?;
        let r_k = vm.push_root(Value::from_string(ks));
        let call_args = [vm.root_at(r_v), vm.root_at(r_k), vm.root_at(r_this)];
        let call_res = vm.call_value(vm.root_at(r_cb), vm.root_at(r_ta), &call_args);
        vm.pop_roots(r_v);
        call_res?;
    }
    Ok(Value::UNDEFINED)
}

// ============================================================================
// URLSearchParams
// ============================================================================

fn form_decode(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'+' => {
                out.push(b' ');
                i += 1;
            }
            b'%' if i + 2 < bytes.len() => {
                if let (Some(hi), Some(lo)) = (hex_val(bytes[i + 1]), hex_val(bytes[i + 2])) {
                    out.push((hi << 4) | lo);
                    i += 3;
                } else {
                    out.push(b'%');
                    i += 1;
                }
            }
            b => {
                out.push(b);
                i += 1;
            }
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

fn form_encode(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for &b in s.as_bytes() {
        match b {
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'*' | b'-' | b'.' | b'_' => {
                out.push(b as char);
            }
            b' ' => out.push('+'),
            _ => {
                const HEX: &[u8; 16] = b"0123456789ABCDEF";
                out.push('%');
                out.push(HEX[(b >> 4) as usize] as char);
                out.push(HEX[(b & 0xF) as usize] as char);
            }
        }
    }
    out
}

#[inline]
fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// The pairs of a query string, each decoded when it is read.
fn query_pairs(query: &str) -> impl Iterator<Item = (String, String)> + '_ {
    let q = query.strip_prefix('?').unwrap_or(query);
    q.split('&')
        .filter(|part| !part.is_empty())
        .map(|part| match part.split_once('=') {
            Some((k, v)) => (form_decode(k), form_decode(v)),
            None => (form_decode(part), String::new()),
        })
}

/// A new `URLSearchParams` holding the pairs of `query`, charging fuel for raw scan length and
/// each decoded pair.
fn alloc_usp_from_query(vm: &mut Vm, query: &str) -> Result<Value, Value> {
    charge_bytes_fuel(vm, query.len())?;
    alloc_paired(vm, PROTO_USP, |vm, r_obj| {
        build_record(vm, r_obj, USP_RECORD, |vm, rec| {
            for (k, v) in query_pairs(query) {
                vm.charge_runtime_fuel(1).map_err(|_| Value::UNDEFINED)?;
                rec.push(vm, &k, &v)?;
            }
            Ok(())
        })
    })
}

fn serialize_query_pairs_checked(
    vm: &mut Vm,
    pairs: &[(String, String)],
) -> Result<String, Value> {
    let raw_bytes: usize = pairs
        .iter()
        .fold(0usize, |acc, (k, v)| acc.saturating_add(k.len()).saturating_add(v.len()));
    charge_bytes_fuel(vm, raw_bytes)?;
    if raw_bytes > vm.heap.max_heap_bytes {
        return Err(heap_full(vm));
    }
    let mut out = String::new();
    for (i, (k, v)) in pairs.iter().enumerate() {
        if i > 0 {
            out.push('&');
        }
        out.push_str(&form_encode(k));
        out.push('=');
        out.push_str(&form_encode(v));
        if out.len() > vm.heap.max_heap_bytes {
            return Err(heap_full(vm));
        }
    }
    Ok(out)
}

/// A new instance with the prototype at `proto_slot`, whose record `fill` builds.
fn alloc_paired(
    vm: &mut Vm,
    proto_slot: usize,
    fill: impl FnOnce(&mut Vm, usize) -> Result<(), Value>,
) -> Result<Value, Value> {
    let proto = installed_proto(vm, proto_slot)?;
    let obj = alloc_object_with_proto(vm, proto, 0).map_err(|_| oom(vm))?;
    let r_obj = vm.push_root(Value::from_object(obj));
    let res = fill(vm, r_obj);
    let out = vm.root_at(r_obj);
    vm.pop_roots(r_obj);
    res.map(|()| out)
}

fn alloc_usp_with_pairs(vm: &mut Vm, pairs: &[(String, String)]) -> Result<Value, Value> {
    alloc_paired(vm, PROTO_USP, |vm, r_obj| {
        write_pairs(vm, r_obj, USP_RECORD, pairs)
    })
}

fn usp_ctor(vm: &mut Vm, r_init: usize) -> Result<Value, Value> {
    let init = vm.root_at(r_init);
    if init.is_undefined() || init.is_null() {
        alloc_usp_with_pairs(vm, &[])
    } else if !init.is_object() {
        let query = to_string_val(vm, init)?;
        alloc_usp_from_query(vm, &query)
    } else if host_record(vm, init, USP_RECORD).is_some() {
        let pairs = read_pairs(vm, r_init, USP_RECORD)?;
        alloc_usp_with_pairs(vm, &pairs)
    } else {
        alloc_paired(vm, PROTO_USP, |vm, r_obj| {
            init_record(vm, r_obj, r_init, USP_RECORD, "URLSearchParams", |k, v| {
                (k, v)
            })
        })
    }
}

fn is_array_value(vm: &Vm, v: Value) -> bool {
    v.as_ptr().filter(|_| v.is_object()).is_some_and(|p| {
        let hdr = unsafe { *(vm.heap.ptr_to_raw(p) as *const CellHeader) };
        hdr.kind() == Some(CellKind::Array)
    })
}

fn usp_size(vm: &mut Vm, r_this: usize) -> Result<Value, Value> {
    match host_record(vm, vm.root_at(r_this), USP_RECORD) {
        Some(rec) => Ok(Value::from_f64(
            (array_len(vm, rec).saturating_sub(1) / 2) as f64,
        )),
        None => Err(vm.make_type_error("Illegal invocation")),
    }
}

fn usp_append(vm: &mut Vm, r_this: usize, r_a0: usize, r_a1: usize) -> Result<Value, Value> {
    let k = to_string_val(vm, vm.root_at(r_a0))?;
    let v = to_string_val(vm, vm.root_at(r_a1))?;
    let mut pairs = read_pairs(vm, r_this, USP_RECORD)?;
    pairs.push((k, v));
    write_pairs(vm, r_this, USP_RECORD, &pairs)?;
    Ok(Value::UNDEFINED)
}

fn usp_set(vm: &mut Vm, r_this: usize, r_a0: usize, r_a1: usize) -> Result<Value, Value> {
    let k = to_string_val(vm, vm.root_at(r_a0))?;
    let v = to_string_val(vm, vm.root_at(r_a1))?;
    let mut pairs = read_pairs(vm, r_this, USP_RECORD)?;
    let mut replaced = false;
    let mut next = Vec::with_capacity(pairs.len() + 1);
    for (ek, ev) in pairs.drain(..) {
        if ek == k {
            if !replaced {
                next.push((k.clone(), v.clone()));
                replaced = true;
            }
        } else {
            next.push((ek, ev));
        }
    }
    if !replaced {
        next.push((k, v));
    }
    write_pairs(vm, r_this, USP_RECORD, &next)?;
    Ok(Value::UNDEFINED)
}

fn usp_delete(vm: &mut Vm, r_this: usize, r_a0: usize, r_a1: usize) -> Result<Value, Value> {
    let k = to_string_val(vm, vm.root_at(r_a0))?;
    let a1 = vm.root_at(r_a1);
    let val_filter = if a1.is_undefined() {
        None
    } else {
        Some(to_string_val(vm, a1)?)
    };
    let mut pairs = read_pairs(vm, r_this, USP_RECORD)?;
    pairs.retain(|(ek, ev)| ek != &k || val_filter.as_ref().is_some_and(|vf| ev != vf));
    write_pairs(vm, r_this, USP_RECORD, &pairs)?;
    Ok(Value::UNDEFINED)
}

fn usp_get(vm: &mut Vm, r_this: usize, r_a0: usize) -> Result<Value, Value> {
    let k = to_string_val(vm, vm.root_at(r_a0))?;
    let pairs = read_pairs(vm, r_this, USP_RECORD)?;
    for (ek, ev) in pairs {
        if ek == k {
            let s = vm.alloc_str(&ev).map_err(|_| oom(vm))?;
            return Ok(Value::from_string(s));
        }
    }
    Ok(Value::NULL)
}

fn usp_get_all(vm: &mut Vm, r_this: usize, r_a0: usize) -> Result<Value, Value> {
    let k = to_string_val(vm, vm.root_at(r_a0))?;
    let pairs = read_pairs(vm, r_this, USP_RECORD)?;
    let arr = alloc_array(vm, 4, ElementsKind::PackedValues).map_err(|_| oom(vm))?;
    let r_arr = vm.push_root(Value::from_object(arr));
    for (ek, ev) in pairs {
        if ek == k {
            let s = vm.alloc_str(&ev).map_err(|_| {
                vm.pop_roots(r_arr);
                oom(vm)
            })?;
            array_push(
                vm,
                vm.root_at(r_arr).as_ptr().unwrap(),
                Value::from_string(s),
            )
            .map_err(|_| {
                vm.pop_roots(r_arr);
                oom(vm)
            })?;
        }
    }
    let out = vm.root_at(r_arr);
    vm.pop_roots(r_arr);
    Ok(out)
}

fn usp_has(vm: &mut Vm, r_this: usize, r_a0: usize, r_a1: usize) -> Result<Value, Value> {
    let k = to_string_val(vm, vm.root_at(r_a0))?;
    let a1 = vm.root_at(r_a1);
    let val_filter = if a1.is_undefined() {
        None
    } else {
        Some(to_string_val(vm, a1)?)
    };
    let pairs = read_pairs(vm, r_this, USP_RECORD)?;
    let found = pairs
        .iter()
        .any(|(ek, ev)| ek == &k && val_filter.as_ref().is_none_or(|vf| ev == vf));
    Ok(Value::from_bool(found))
}

fn usp_sort(vm: &mut Vm, r_this: usize) -> Result<Value, Value> {
    let mut pairs = read_pairs(vm, r_this, USP_RECORD)?;
    let n = pairs.len();
    if n > 1 {
        let total_key_bytes: usize = pairs
            .iter()
            .fold(0usize, |acc, (k, _)| acc.saturating_add(k.len().max(1)));
        let log_n = (usize::BITS - n.leading_zeros()) as usize;
        charge_bytes_fuel(vm, total_key_bytes.saturating_mul(log_n))?;
        pairs.sort_by(|a, b| a.0.encode_utf16().cmp(b.0.encode_utf16()));
    }
    write_pairs(vm, r_this, USP_RECORD, &pairs)?;
    Ok(Value::UNDEFINED)
}

fn usp_to_string(vm: &mut Vm, r_this: usize) -> Result<Value, Value> {
    let pairs = read_pairs(vm, r_this, USP_RECORD)?;
    let s = serialize_query_pairs_checked(vm, &pairs)?;
    let sp = vm.alloc_str(&s).map_err(|_| oom(vm))?;
    Ok(Value::from_string(sp))
}

// ============================================================================
// URL (WHATWG / RFC 3986 capability-free parser)
// ============================================================================

struct ParsedUrl {
    protocol: String, // e.g. "https:"
    username: String,
    password: String,
    hostname: String,
    port: String,
    pathname: String,
    search: String, // "" or "?..."
    hash: String,   // "" or "#..."
}

impl ParsedUrl {
    fn is_special_scheme(scheme: &str) -> bool {
        matches!(scheme, "http" | "https" | "ws" | "wss" | "ftp" | "file")
    }

    fn default_port(scheme: &str) -> Option<&'static str> {
        match scheme {
            "http" | "ws" => Some("80"),
            "https" | "wss" => Some("443"),
            "ftp" => Some("21"),
            _ => None,
        }
    }

    fn host(&self) -> String {
        if self.port.is_empty() {
            self.hostname.clone()
        } else {
            format!("{}:{}", self.hostname, self.port)
        }
    }

    fn origin(&self) -> String {
        let scheme = self.protocol.trim_end_matches(':');
        if matches!(scheme, "http" | "https" | "ws" | "wss" | "ftp") && !self.hostname.is_empty() {
            format!("{}//{}", self.protocol, self.host())
        } else {
            "null".to_owned()
        }
    }

    fn href(&self) -> String {
        let mut out = String::new();
        out.push_str(&self.protocol);
        let scheme = self.protocol.trim_end_matches(':');
        if Self::is_special_scheme(scheme) || !self.hostname.is_empty() {
            out.push_str("//");
            if !self.username.is_empty() || !self.password.is_empty() {
                out.push_str(&self.username);
                if !self.password.is_empty() {
                    out.push(':');
                    out.push_str(&self.password);
                }
                out.push('@');
            }
            out.push_str(&self.host());
        }
        out.push_str(&self.pathname);
        out.push_str(&self.search);
        out.push_str(&self.hash);
        out
    }
}

include!("web_apis_url.rs");
