//! Capability-free WinterCG / WHATWG Web-standard data types:
//! `TextEncoder`, `TextDecoder`, `URLSearchParams`, `URL`, and `Headers`.
//!
//! Zero ambient authority (no network, filesystem, or clock access; compliant with LLP 0001 §5).
//! All instance state lives in GC-traced JS properties/arrays so GC compaction and
//! `VmSnapshotTemplate` resets require zero external side tables.

use crate::builtin_ids::BuiltinId;
use crate::coerce::to_string_val;
use crate::collections::{SYM_ITERATOR, SYM_TO_STRING_TAG, symbol_to_prop_key};
use crate::dataview::try_dataview_parts;
use crate::descriptor::collect_own_property_names;
use crate::object::{
    alloc_array, alloc_native_fn, alloc_object_with_proto, array_get, array_len, array_push,
    get_prop_by_atom, get_prop_result, put_own_prop_unchecked,
};
use crate::string::value_to_bool;
use crate::typed_array::{
    alloc_array_buffer_from_box, alloc_typed_array_view, is_typed_array_detached,
    typed_array_effective_len, typed_array_elem_size, typed_array_kind_from_u16,
};
use crate::vm::Vm;
use ibex_heap::{
    ArrayBufferCell, CellHeader, CellKind, ElementsKind, OutOfMemory, TypedArrayCell,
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

const USP_PAIRS_KEY: &str = "\0#usp_pairs";
const HDR_PAIRS_KEY: &str = "\0#hdr_pairs";

fn def_wa_method(
    vm: &mut Vm,
    target: HeapPtr32,
    name: &str,
    cap: u32,
) -> Result<(), OutOfMemory> {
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
) -> Result<(), OutOfMemory> {
    let op = vm.roots.intrinsics.object_proto;
    let proto = alloc_object_with_proto(vm, op, (methods.len() + 4) as u16)?;
    let r_proto = vm.push_root(Value::from_object(proto));

    for &(m_name, cap) in methods {
        let p = vm.root_at(r_proto).as_ptr().unwrap();
        def_wa_method(vm, p, m_name, cap)?;
    }
    if let Some(ic) = iter_cap {
        let iter_key = symbol_to_prop_key(SYM_ITERATOR);
        let p = vm.root_at(r_proto).as_ptr().unwrap();
        def_wa_method(vm, p, &iter_key, ic)?;
    }
    let tag_s = vm.alloc_ascii(name.as_bytes())?;
    let a_tag = vm.roots.atoms.intern(&symbol_to_prop_key(SYM_TO_STRING_TAG));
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
    vm.pop_roots(r_proto);
    let _ = vm.roots.atoms.intern(USP_PAIRS_KEY);
    let _ = vm.roots.atoms.intern(HDR_PAIRS_KEY);
    Ok(())
}

/// Register `TextEncoder`, `TextDecoder`, `URLSearchParams`, `URL`, and `Headers` on `globalThis`.
pub fn init_web_api_intrinsics(vm: &mut Vm) -> Result<(), OutOfMemory> {
    install_class(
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
    install_class(
        vm,
        "TextDecoder",
        WA_TEXT_DECODER_CTOR,
        &[("decode", WA_TEXT_DECODER_DECODE)],
        &[],
        None,
    )?;
    install_class(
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
    install_class(
        vm,
        "URL",
        WA_URL_CTOR,
        &[("toString", WA_URL_TO_STRING), ("toJSON", WA_URL_TO_STRING)],
        &[("canParse", WA_URL_CAN_PARSE)],
        None,
    )?;
    install_class(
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
    let _ = vm.roots.atoms.intern(USP_PAIRS_KEY);
    let _ = vm.roots.atoms.intern(HDR_PAIRS_KEY);
    Ok(())
}

fn global_proto(vm: &mut Vm, ctor_name: &str) -> HeapPtr32 {
    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let a = vm.roots.atoms.intern(ctor_name);
    let c = get_prop_by_atom(vm, g, a);
    if c.is_object() {
        let pv = get_prop_by_atom(vm, c, vm.wk.prototype);
        if let Some(p) = pv.as_ptr().filter(|_| pv.is_object()) {
            return p;
        }
    }
    vm.roots.intrinsics.object_proto
}

fn oom(vm: &mut Vm) -> Value {
    vm.make_range_error("Out of memory")
}

fn value_to_string_rust(vm: &mut Vm, v: Value) -> String {
    to_string_val(vm, v).unwrap_or_default()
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
        WA_TEXT_ENCODER_ENCODE => {
            let a0 = vm.root_at(r_a0);
            text_encoder_encode(vm, &[a0])
        }
        WA_TEXT_ENCODER_ENCODE_INTO => {
            let a0 = vm.root_at(r_a0);
            let a1 = vm.root_at(r_a1);
            text_encoder_encode_into(vm, &[a0, a1])
        }
        WA_TEXT_DECODER_CTOR => text_decoder_ctor(vm, r_a0, r_a1),
        WA_TEXT_DECODER_DECODE => {
            let tv = vm.root_at(r_this);
            let a0 = vm.root_at(r_a0);
            text_decoder_decode(vm, tv, &[a0])
        }

        WA_USP_CTOR => usp_ctor(vm, r_a0),
        WA_USP_APPEND => usp_append(vm, r_this, r_a0, r_a1),
        WA_USP_DELETE => usp_delete(vm, r_this, r_a0, r_a1),
        WA_USP_GET => usp_get(vm, r_this, r_a0),
        WA_USP_GET_ALL => usp_get_all(vm, r_this, r_a0),
        WA_USP_HAS => usp_has(vm, r_this, r_a0, r_a1),
        WA_USP_SET => usp_set(vm, r_this, r_a0, r_a1),
        WA_USP_SORT => usp_sort(vm, r_this),
        WA_USP_TO_STRING => usp_to_string(vm, r_this),
        WA_USP_ENTRIES => pairs_iter_array(vm, r_this, USP_PAIRS_KEY, 0),
        WA_USP_KEYS => pairs_iter_array(vm, r_this, USP_PAIRS_KEY, 1),
        WA_USP_VALUES => pairs_iter_array(vm, r_this, USP_PAIRS_KEY, 2),
        WA_USP_FOR_EACH => pairs_for_each(vm, r_this, USP_PAIRS_KEY, r_a0, r_a1),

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
        WA_HEADERS_ENTRIES => pairs_iter_array(vm, r_this, HDR_PAIRS_KEY, 0),
        WA_HEADERS_KEYS => pairs_iter_array(vm, r_this, HDR_PAIRS_KEY, 1),
        WA_HEADERS_VALUES => pairs_iter_array(vm, r_this, HDR_PAIRS_KEY, 2),
        WA_HEADERS_FOR_EACH => pairs_for_each(vm, r_this, HDR_PAIRS_KEY, r_a0, r_a1),

        _ => Ok(Value::UNDEFINED),
    };
    vm.pop_roots(r_this);
    res
}

// ============================================================================
// TextEncoder / TextDecoder
// ============================================================================

fn text_encoder_ctor(vm: &mut Vm) -> Result<Value, Value> {
    let proto = global_proto(vm, "TextEncoder");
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

fn text_encoder_encode(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let input = match args.first().copied() {
        None => String::new(),
        Some(v) if v.is_undefined() => String::new(),
        Some(v) => value_to_string_rust(vm, v),
    };
    let bytes = input.into_bytes().into_boxed_slice();
    let len = bytes.len();
    let ab = alloc_array_buffer_from_box(vm, bytes).map_err(|_| oom(vm))?;
    let ta = alloc_typed_array_view(vm, TypedArrayKind::Uint8, ab, 0, len).map_err(|_| oom(vm))?;
    Ok(Value::from_object(ta))
}

fn text_encoder_encode_into(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let src = match args.first().copied() {
        None => String::new(),
        Some(v) if v.is_undefined() => String::new(),
        Some(v) => value_to_string_rust(vm, v),
    };
    let dst_val = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let Some(dst_ptr) = dst_val.as_ptr().filter(|_| dst_val.is_object()) else {
        return Err(vm.make_type_error("TextEncoder.encodeInto destination must be a Uint8Array"));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(dst_ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::TypedArray) {
        return Err(vm.make_type_error("TextEncoder.encodeInto destination must be a Uint8Array"));
    }
    let ta = unsafe { &*(vm.heap.ptr_to_raw(dst_ptr) as *const TypedArrayCell) };
    let cap = typed_array_effective_len(vm, ta);
    let data_ptr = ta.data_ptr;
    let mut read_u16 = 0usize;
    let mut written = 0usize;
    if !data_ptr.is_null() {
        let mut buf = [0u8; 4];
        for ch in src.chars() {
            let encoded = ch.encode_utf8(&mut buf).as_bytes();
            if written + encoded.len() > cap {
                break;
            }
            unsafe {
                core::ptr::copy_nonoverlapping(encoded.as_ptr(), data_ptr.add(written), encoded.len());
            }
            written += encoded.len();
            read_u16 += ch.len_utf16();
        }
    }
    let op = vm.roots.intrinsics.object_proto;
    let res = alloc_object_with_proto(vm, op, 4).map_err(|_| oom(vm))?;
    let r_res = vm.push_root(Value::from_object(res));
    let a_read = vm.roots.atoms.intern("read");
    let a_written = vm.roots.atoms.intern("written");
    put_own_prop_unchecked(vm, vm.root_at(r_res).as_ptr().unwrap(), a_read, Value::from_f64(read_u16 as f64))
        .map_err(|_| {
            vm.pop_roots(r_res);
            oom(vm)
        })?;
    put_own_prop_unchecked(vm, vm.root_at(r_res).as_ptr().unwrap(), a_written, Value::from_f64(written as f64))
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
        value_to_string_rust(vm, label_v).trim().to_ascii_lowercase()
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
        let bv = get_prop_result(vm, vm.root_at(r_opts), a_bom, None)?;
        unsafe {
            (
                value_to_bool(vm.heap.cage_base(), fv),
                value_to_bool(vm.heap.cage_base(), bv),
            )
        }
    } else {
        (false, false)
    };

    let proto = global_proto(vm, "TextDecoder");
    let obj = alloc_object_with_proto(vm, proto, 4).map_err(|_| oom(vm))?;
    let r_obj = vm.push_root(Value::from_object(obj));
    let enc_s = vm.alloc_ascii(canonical.as_bytes()).map_err(|_| {
        vm.pop_roots(r_obj);
        oom(vm)
    })?;
    let a_enc = vm.roots.atoms.intern("encoding");
    let a_fatal = vm.roots.atoms.intern("fatal");
    let a_bom = vm.roots.atoms.intern("ignoreBOM");
    put_own_prop_unchecked(vm, vm.root_at(r_obj).as_ptr().unwrap(), a_enc, Value::from_string(enc_s))
        .map_err(|_| {
            vm.pop_roots(r_obj);
            oom(vm)
        })?;
    put_own_prop_unchecked(vm, vm.root_at(r_obj).as_ptr().unwrap(), a_fatal, Value::from_bool(fatal))
        .map_err(|_| {
            vm.pop_roots(r_obj);
            oom(vm)
        })?;
    put_own_prop_unchecked(vm, vm.root_at(r_obj).as_ptr().unwrap(), a_bom, Value::from_bool(ignore_bom))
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
        return Err(vm.make_type_error("TextDecoder.decode requires an ArrayBuffer or ArrayBufferView"));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::ArrayBuffer) => {
            let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
            if ab.data_ptr.is_null() {
                return Ok(Vec::new());
            }
            let len = ab.header.extra as usize;
            let slice = unsafe { core::slice::from_raw_parts(ab.data_ptr, len) };
            Ok(slice.to_vec())
        }
        Some(CellKind::TypedArray) => {
            let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
            if is_typed_array_detached(vm, ta) || ta.data_ptr.is_null() {
                return Ok(Vec::new());
            }
            let kind = typed_array_kind_from_u16(ta.header.aux()).unwrap_or(TypedArrayKind::Uint8);
            let byte_len = typed_array_effective_len(vm, ta) * typed_array_elem_size(kind);
            let slice = unsafe { core::slice::from_raw_parts(ta.data_ptr, byte_len) };
            Ok(slice.to_vec())
        }
        Some(CellKind::Object) => {
            if let Some((ab_ptr, off, len)) = try_dataview_parts(vm, val) {
                let ab = unsafe { &*(vm.heap.ptr_to_raw(ab_ptr) as *const ArrayBufferCell) };
                if ab.data_ptr.is_null() || off + len > ab.header.extra as usize {
                    return Ok(Vec::new());
                }
                let slice = unsafe { core::slice::from_raw_parts(ab.data_ptr.add(off), len) };
                return Ok(slice.to_vec());
            }
            Err(vm.make_type_error("TextDecoder.decode requires an ArrayBuffer or ArrayBufferView"))
        }
        _ => Err(vm.make_type_error("TextDecoder.decode requires an ArrayBuffer or ArrayBufferView")),
    }
}

fn text_decoder_decode(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let input_val = args.first().copied().unwrap_or(Value::UNDEFINED);
    let r_this = vm.push_root(this_val);
    let r_in = vm.push_root(input_val);
    let a_enc = vm.roots.atoms.intern("encoding");
    let a_fatal = vm.roots.atoms.intern("fatal");
    let a_bom = vm.roots.atoms.intern("ignoreBOM");
    let enc_s = if this_val.is_object() {
        let ev = get_prop_by_atom(vm, vm.root_at(r_this), a_enc);
        value_to_string_rust(vm, ev)
    } else {
        "utf-8".to_owned()
    };
    let fatal = if this_val.is_object() {
        unsafe { value_to_bool(vm.heap.cage_base(), get_prop_by_atom(vm, vm.root_at(r_this), a_fatal)) }
    } else {
        false
    };
    let ignore_bom = if this_val.is_object() {
        unsafe { value_to_bool(vm.heap.cage_base(), get_prop_by_atom(vm, vm.root_at(r_this), a_bom)) }
    } else {
        false
    };
    let bytes = extract_buffer_source_bytes(vm, vm.root_at(r_in))
        .inspect_err(|_| vm.pop_roots(r_this))?;
    vm.pop_roots(r_this);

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
                Err(_) => return Err(vm.make_type_error("The encoded data was not valid for encoding utf-8")),
            }
        } else {
            String::from_utf8_lossy(slice).into_owned()
        }
    };
    let sp = vm.alloc_str(&decoded).map_err(|_| oom(vm))?;
    Ok(Value::from_string(sp))
}

// ============================================================================
// Shared GC-traced `[k, v]` pair array helpers (URLSearchParams & Headers)
// ============================================================================

fn read_pairs(vm: &mut Vm, r_this: usize, key: &str) -> Result<Vec<(String, String)>, Value> {
    let this_val = vm.root_at(r_this);
    if !this_val.is_object() {
        return Err(vm.make_type_error("Illegal invocation"));
    }
    let a = vm.roots.atoms.intern(key);
    let arr_val = get_prop_by_atom(vm, vm.root_at(r_this), a);
    if arr_val.as_ptr().filter(|_| arr_val.is_object()).is_none() {
        return Err(vm.make_type_error("Illegal invocation"));
    }
    let r_arr = vm.push_root(arr_val);
    let len = array_len(vm, vm.root_at(r_arr).as_ptr().unwrap());
    let mut out = Vec::with_capacity(len / 2);
    let mut i = 0;
    while i + 1 < len {
        let kv = array_get(vm, vm.root_at(r_arr).as_ptr().unwrap(), i);
        let k = value_to_string_rust(vm, kv);
        let vv = array_get(vm, vm.root_at(r_arr).as_ptr().unwrap(), i + 1);
        let v = value_to_string_rust(vm, vv);
        out.push((k, v));
        i += 2;
    }
    vm.pop_roots(r_arr);
    Ok(out)
}

fn write_pairs(
    vm: &mut Vm,
    r_this: usize,
    key: &str,
    pairs: &[(String, String)],
) -> Result<(), Value> {
    let arr = alloc_array(vm, pairs.len() * 2, ElementsKind::PackedValues).map_err(|_| oom(vm))?;
    let r_arr = vm.push_root(Value::from_object(arr));
    for (k, v) in pairs {
        let ks = vm.alloc_str(k).map_err(|_| {
            vm.pop_roots(r_arr);
            oom(vm)
        })?;
        array_push(vm, vm.root_at(r_arr).as_ptr().unwrap(), Value::from_string(ks)).map_err(|_| {
            vm.pop_roots(r_arr);
            oom(vm)
        })?;
        let vs = vm.alloc_str(v).map_err(|_| {
            vm.pop_roots(r_arr);
            oom(vm)
        })?;
        array_push(vm, vm.root_at(r_arr).as_ptr().unwrap(), Value::from_string(vs)).map_err(|_| {
            vm.pop_roots(r_arr);
            oom(vm)
        })?;
    }
    let a = vm.roots.atoms.intern(key);
    let live_this = vm.root_at(r_this).as_ptr().unwrap();
    let arr_val = vm.root_at(r_arr);
    vm.pop_roots(r_arr);
    put_own_prop_unchecked(vm, live_this, a, arr_val).map_err(|_| oom(vm))
}

fn pairs_iter_array(vm: &mut Vm, r_this: usize, key: &str, mode: u8) -> Result<Value, Value> {
    let pairs = read_pairs(vm, r_this, key)?;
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
                array_push(vm, vm.root_at(r_e).as_ptr().unwrap(), Value::from_string(ks)).map_err(|_| {
                    vm.pop_roots(r_arr);
                    oom(vm)
                })?;
                let vs = vm.alloc_str(&v).map_err(|_| {
                    vm.pop_roots(r_arr);
                    oom(vm)
                })?;
                array_push(vm, vm.root_at(r_e).as_ptr().unwrap(), Value::from_string(vs)).map_err(|_| {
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
                array_push(vm, vm.root_at(r_arr).as_ptr().unwrap(), Value::from_string(ks)).map_err(|_| {
                    vm.pop_roots(r_arr);
                    oom(vm)
                })?;
            }
            _ => {
                let vs = vm.alloc_str(&v).map_err(|_| {
                    vm.pop_roots(r_arr);
                    oom(vm)
                })?;
                array_push(vm, vm.root_at(r_arr).as_ptr().unwrap(), Value::from_string(vs)).map_err(|_| {
                    vm.pop_roots(r_arr);
                    oom(vm)
                })?;
            }
        }
    }
    let out = vm.root_at(r_arr);
    vm.pop_roots(r_arr);
    // Return an Array iterator via Array.prototype.values
    let a_vals = vm.roots.atoms.intern("values");
    let fn_val = get_prop_by_atom(vm, out, a_vals);
    if fn_val.is_object() {
        return vm.call_value(fn_val, out, &[]);
    }
    Ok(out)
}

fn pairs_for_each(
    vm: &mut Vm,
    r_this: usize,
    key: &str,
    r_cb: usize,
    r_ta: usize,
) -> Result<Value, Value> {
    let pairs = read_pairs(vm, r_this, key)?;
    for (k, v) in pairs {
        let vs = vm.alloc_str(&v).map_err(|_| oom(vm))?;
        let r_v = vm.push_root(Value::from_string(vs));
        let ks = vm.alloc_str(&k).map_err(|_| {
            vm.pop_roots(r_v);
            oom(vm)
        })?;
        let call_args = [vm.root_at(r_v), Value::from_string(ks), vm.root_at(r_this)];
        vm.pop_roots(r_v);
        vm.call_value(vm.root_at(r_cb), vm.root_at(r_ta), &call_args)?;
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

fn parse_query_pairs(query: &str) -> Vec<(String, String)> {
    let q = query.strip_prefix('?').unwrap_or(query);
    if q.is_empty() {
        return Vec::new();
    }
    let mut pairs = Vec::new();
    for part in q.split('&') {
        if part.is_empty() {
            continue;
        }
        if let Some((k, v)) = part.split_once('=') {
            pairs.push((form_decode(k), form_decode(v)));
        } else {
            pairs.push((form_decode(part), String::new()));
        }
    }
    pairs
}

fn serialize_query_pairs(pairs: &[(String, String)]) -> String {
    let mut out = String::new();
    for (i, (k, v)) in pairs.iter().enumerate() {
        if i > 0 {
            out.push('&');
        }
        out.push_str(&form_encode(k));
        out.push('=');
        out.push_str(&form_encode(v));
    }
    out
}

fn alloc_usp_with_pairs(vm: &mut Vm, pairs: &[(String, String)]) -> Result<Value, Value> {
    let proto = global_proto(vm, "URLSearchParams");
    let obj = alloc_object_with_proto(vm, proto, 4).map_err(|_| oom(vm))?;
    let r_obj = vm.push_root(Value::from_object(obj));
    if let Err(e) = write_pairs(vm, r_obj, USP_PAIRS_KEY, pairs) {
        vm.pop_roots(r_obj);
        return Err(e);
    }
    let a_size = vm.roots.atoms.intern("size");
    put_own_prop_unchecked(
        vm,
        vm.root_at(r_obj).as_ptr().unwrap(),
        a_size,
        Value::from_f64(pairs.len() as f64),
    )
    .map_err(|_| {
        vm.pop_roots(r_obj);
        oom(vm)
    })?;
    let out = vm.root_at(r_obj);
    vm.pop_roots(r_obj);
    Ok(out)
}

fn usp_ctor(vm: &mut Vm, r_init: usize) -> Result<Value, Value> {
    let init = vm.root_at(r_init);
    let pairs = if init.is_undefined() || init.is_null() {
        Vec::new()
    } else if init.is_string() {
        parse_query_pairs(&value_to_string_rust(vm, init))
    } else if init.is_object() {
        if let Ok(existing) = read_pairs(vm, r_init, USP_PAIRS_KEY) {
            existing
        } else {
            let ptr = vm.root_at(r_init).as_ptr().unwrap();
            let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
            if hdr.kind() == Some(CellKind::Array) {
                let len = array_len(vm, ptr);
                let mut v = Vec::with_capacity(len);
                for i in 0..len {
                    let item = array_get(vm, vm.root_at(r_init).as_ptr().unwrap(), i);
                    if item.as_ptr().filter(|_| item.is_object()).is_none() {
                        return Err(vm.make_type_error("URLSearchParams sequence pair must be an array of length 2"));
                    }
                    let r_it = vm.push_root(item);
                    let k = value_to_string_rust(vm, array_get(vm, vm.root_at(r_it).as_ptr().unwrap(), 0));
                    let val = value_to_string_rust(vm, array_get(vm, vm.root_at(r_it).as_ptr().unwrap(), 1));
                    vm.pop_roots(r_it);
                    v.push((k, val));
                }
                v
            } else {
                let keys = collect_own_property_names(vm, vm.root_at(r_init));
                let mut v = Vec::with_capacity(keys.len());
                for k in keys {
                    let atom = vm.roots.atoms.intern(&k);
                    let val = get_prop_result(vm, vm.root_at(r_init), atom, None)?;
                    v.push((k, value_to_string_rust(vm, val)));
                }
                v
            }
        }
    } else {
        parse_query_pairs(&value_to_string_rust(vm, init))
    };
    alloc_usp_with_pairs(vm, &pairs)
}

fn update_usp_size(vm: &mut Vm, r_this: usize, len: usize) -> Result<(), Value> {
    let a_size = vm.roots.atoms.intern("size");
    put_own_prop_unchecked(
        vm,
        vm.root_at(r_this).as_ptr().unwrap(),
        a_size,
        Value::from_f64(len as f64),
    )
    .map_err(|_| oom(vm))
}

fn usp_append(vm: &mut Vm, r_this: usize, r_a0: usize, r_a1: usize) -> Result<Value, Value> {
    let k = value_to_string_rust(vm, vm.root_at(r_a0));
    let v = value_to_string_rust(vm, vm.root_at(r_a1));
    let mut pairs = read_pairs(vm, r_this, USP_PAIRS_KEY)?;
    pairs.push((k, v));
    write_pairs(vm, r_this, USP_PAIRS_KEY, &pairs)?;
    update_usp_size(vm, r_this, pairs.len())?;
    Ok(Value::UNDEFINED)
}

fn usp_set(vm: &mut Vm, r_this: usize, r_a0: usize, r_a1: usize) -> Result<Value, Value> {
    let k = value_to_string_rust(vm, vm.root_at(r_a0));
    let v = value_to_string_rust(vm, vm.root_at(r_a1));
    let mut pairs = read_pairs(vm, r_this, USP_PAIRS_KEY)?;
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
    write_pairs(vm, r_this, USP_PAIRS_KEY, &next)?;
    update_usp_size(vm, r_this, next.len())?;
    Ok(Value::UNDEFINED)
}

fn usp_delete(vm: &mut Vm, r_this: usize, r_a0: usize, r_a1: usize) -> Result<Value, Value> {
    let k = value_to_string_rust(vm, vm.root_at(r_a0));
    let a1 = vm.root_at(r_a1);
    let val_filter = (!a1.is_undefined()).then(|| value_to_string_rust(vm, a1));
    let mut pairs = read_pairs(vm, r_this, USP_PAIRS_KEY)?;
    pairs.retain(|(ek, ev)| ek != &k || val_filter.as_ref().is_some_and(|vf| ev != vf));
    write_pairs(vm, r_this, USP_PAIRS_KEY, &pairs)?;
    update_usp_size(vm, r_this, pairs.len())?;
    Ok(Value::UNDEFINED)
}

fn usp_get(vm: &mut Vm, r_this: usize, r_a0: usize) -> Result<Value, Value> {
    let k = value_to_string_rust(vm, vm.root_at(r_a0));
    let pairs = read_pairs(vm, r_this, USP_PAIRS_KEY)?;
    for (ek, ev) in pairs {
        if ek == k {
            let s = vm.alloc_str(&ev).map_err(|_| oom(vm))?;
            return Ok(Value::from_string(s));
        }
    }
    Ok(Value::NULL)
}

fn usp_get_all(vm: &mut Vm, r_this: usize, r_a0: usize) -> Result<Value, Value> {
    let k = value_to_string_rust(vm, vm.root_at(r_a0));
    let pairs = read_pairs(vm, r_this, USP_PAIRS_KEY)?;
    let arr = alloc_array(vm, 4, ElementsKind::PackedValues).map_err(|_| oom(vm))?;
    let r_arr = vm.push_root(Value::from_object(arr));
    for (ek, ev) in pairs {
        if ek == k {
            let s = vm.alloc_str(&ev).map_err(|_| {
                vm.pop_roots(r_arr);
                oom(vm)
            })?;
            array_push(vm, vm.root_at(r_arr).as_ptr().unwrap(), Value::from_string(s)).map_err(|_| {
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
    let k = value_to_string_rust(vm, vm.root_at(r_a0));
    let a1 = vm.root_at(r_a1);
    let val_filter = (!a1.is_undefined()).then(|| value_to_string_rust(vm, a1));
    let pairs = read_pairs(vm, r_this, USP_PAIRS_KEY)?;
    let found = pairs.iter().any(|(ek, ev)| ek == &k && val_filter.as_ref().is_none_or(|vf| ev == vf));
    Ok(Value::from_bool(found))
}

fn usp_sort(vm: &mut Vm, r_this: usize) -> Result<Value, Value> {
    let mut pairs = read_pairs(vm, r_this, USP_PAIRS_KEY)?;
    pairs.sort_by(|a, b| a.0.encode_utf16().cmp(b.0.encode_utf16()));
    write_pairs(vm, r_this, USP_PAIRS_KEY, &pairs)?;
    Ok(Value::UNDEFINED)
}

fn usp_to_string(vm: &mut Vm, r_this: usize) -> Result<Value, Value> {
    let pairs = read_pairs(vm, r_this, USP_PAIRS_KEY)?;
    let s = serialize_query_pairs(&pairs);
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

fn normalize_path(path: &str) -> String {
    let mut segs: Vec<&str> = Vec::new();
    let leading_slash = path.starts_with('/');
    let trailing_slash = path.ends_with('/') || path.ends_with("/.") || path.ends_with("/..");
    for seg in path.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                segs.pop();
            }
            s => segs.push(s),
        }
    }
    let mut out = String::new();
    if leading_slash {
        out.push('/');
    }
    out.push_str(&segs.join("/"));
    if trailing_slash && !out.ends_with('/') {
        out.push('/');
    }
    if out.is_empty() && leading_slash {
        out.push('/');
    }
    out
}

fn parse_url_str(input_raw: &str, base_raw: Option<&str>) -> Result<ParsedUrl, &'static str> {
    let input = input_raw.trim();
    if input.is_empty() && base_raw.is_none() {
        return Err("Invalid URL");
    }

    // Check if input begins with a valid scheme: ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ) ":"
    let scheme_end = input.find(':').filter(|&idx| {
        idx > 0
            && input.as_bytes()[0].is_ascii_alphabetic()
            && input.as_bytes()[1..idx]
                .iter()
                .all(|&b| b.is_ascii_alphanumeric() || matches!(b, b'+' | b'-' | b'.'))
    });

    if let Some(colon) = scheme_end {
        let scheme = input[..colon].to_ascii_lowercase();
        let rest = &input[colon + 1..];
        let (before_hash, hash) = match rest.find('#') {
            Some(i) => (&rest[..i], rest[i..].to_owned()),
            None => (rest, String::new()),
        };
        let (before_query, search) = match before_hash.find('?') {
            Some(i) => {
                let q = &before_hash[i..];
                (&before_hash[..i], if q == "?" { String::new() } else { q.to_owned() })
            }
            None => (before_hash, String::new()),
        };

        if let Some(after_slashes) = before_query.strip_prefix("//") {
            let (authority, path_raw) = match after_slashes.find('/') {
                Some(i) => (&after_slashes[..i], &after_slashes[i..]),
                None => (after_slashes, "/"),
            };
            let (userinfo, hostport) = match authority.rfind('@') {
                Some(i) => (Some(&authority[..i]), &authority[i + 1..]),
                None => (None, authority),
            };
            let (username, password) = match userinfo {
                Some(ui) => match ui.find(':') {
                    Some(i) => (ui[..i].to_owned(), ui[i + 1..].to_owned()),
                    None => (ui.to_owned(), String::new()),
                },
                None => (String::new(), String::new()),
            };
            let (hostname_raw, port_raw) = if hostport.starts_with('[') {
                let close = hostport.find(']').ok_or("Invalid URL")?;
                let h = &hostport[..=close];
                let rem = &hostport[close + 1..];
                if rem.is_empty() {
                    (h, "")
                } else if let Some(p) = rem.strip_prefix(':') {
                    (h, p)
                } else {
                    return Err("Invalid URL");
                }
            } else if let Some(i) = hostport.rfind(':') {
                (&hostport[..i], &hostport[i + 1..])
            } else {
                (hostport, "")
            };
            if ParsedUrl::is_special_scheme(&scheme) && scheme != "file" && hostname_raw.is_empty()
            {
                return Err("Invalid URL");
            }
            if hostname_raw
                .bytes()
                .any(|b| b <= 0x20 || matches!(b, b'?' | b'#' | b'\\' | b'/' | b'@'))
            {
                return Err("Invalid URL");
            }
            let port = if port_raw.is_empty() {
                String::new()
            } else {
                let pnum: u16 = port_raw.parse().map_err(|_| "Invalid URL")?;
                let pstr = pnum.to_string();
                if ParsedUrl::default_port(&scheme) == Some(pstr.as_str()) {
                    String::new()
                } else {
                    pstr
                }
            };
            let pathname = if ParsedUrl::is_special_scheme(&scheme) {
                normalize_path(path_raw)
            } else {
                path_raw.to_owned()
            };
            return Ok(ParsedUrl {
                protocol: format!("{scheme}:"),
                username,
                password,
                hostname: hostname_raw.to_ascii_lowercase(),
                port,
                pathname,
                search,
                hash,
            });
        } else if ParsedUrl::is_special_scheme(&scheme) && scheme != "file" {
            return Err("Invalid URL");
        } else {
            return Ok(ParsedUrl {
                protocol: format!("{scheme}:"),
                username: String::new(),
                password: String::new(),
                hostname: String::new(),
                port: String::new(),
                pathname: before_query.to_owned(),
                search,
                hash,
            });
        }
    }

    // Relative URL: resolve against base
    let base = parse_url_str(base_raw.ok_or("Invalid URL")?, None)?;
    if input.is_empty() {
        return Ok(base);
    }
    if let Some(after_slashes) = input.strip_prefix("//") {
        return parse_url_str(&format!("{}//{after_slashes}", base.protocol), None);
    }
    if input.starts_with('#') {
        return Ok(ParsedUrl {
            hash: input.to_owned(),
            ..base
        });
    }
    if input.starts_with('?') {
        let (q, h) = match input.find('#') {
            Some(i) => (&input[..i], input[i..].to_owned()),
            None => (input, String::new()),
        };
        return Ok(ParsedUrl {
            search: if q == "?" { String::new() } else { q.to_owned() },
            hash: h,
            ..base
        });
    }
    let (before_hash, hash) = match input.find('#') {
        Some(i) => (&input[..i], input[i..].to_owned()),
        None => (input, String::new()),
    };
    let (path_part, search) = match before_hash.find('?') {
        Some(i) => {
            let q = &before_hash[i..];
            (&before_hash[..i], if q == "?" { String::new() } else { q.to_owned() })
        }
        None => (before_hash, String::new()),
    };
    let merged_path = if path_part.starts_with('/') {
        normalize_path(path_part)
    } else {
        let dir = match base.pathname.rfind('/') {
            Some(i) => &base.pathname[..=i],
            None => "/",
        };
        normalize_path(&format!("{dir}{path_part}"))
    };
    Ok(ParsedUrl {
        pathname: merged_path,
        search,
        hash,
        ..base
    })
}

fn url_ctor(vm: &mut Vm, argc: usize, r_a0: usize, r_a1: usize) -> Result<Value, Value> {
    if argc == 0 {
        return Err(vm.make_type_error("Invalid URL"));
    }
    let input = value_to_string_rust(vm, vm.root_at(r_a0));
    let a1 = vm.root_at(r_a1);
    let base = (!a1.is_undefined()).then(|| value_to_string_rust(vm, a1));
    let parsed = parse_url_str(&input, base.as_deref())
        .map_err(|_| vm.make_type_error(&format!("Invalid URL: {input}")))?;

    let proto = global_proto(vm, "URL");
    let obj = alloc_object_with_proto(vm, proto, 14).map_err(|_| oom(vm))?;
    let r_obj = vm.push_root(Value::from_object(obj));

    let href = parsed.href();
    let origin = parsed.origin();
    let host = parsed.host();
    let pairs = parse_query_pairs(&parsed.search);

    for (name, val) in [
        ("href", href.as_str()),
        ("origin", origin.as_str()),
        ("protocol", parsed.protocol.as_str()),
        ("username", parsed.username.as_str()),
        ("password", parsed.password.as_str()),
        ("host", host.as_str()),
        ("hostname", parsed.hostname.as_str()),
        ("port", parsed.port.as_str()),
        ("pathname", parsed.pathname.as_str()),
        ("search", parsed.search.as_str()),
        ("hash", parsed.hash.as_str()),
    ] {
        let s = vm.alloc_str(val).map_err(|_| {
            vm.pop_roots(r_obj);
            oom(vm)
        })?;
        let atom = vm.roots.atoms.intern(name);
        put_own_prop_unchecked(vm, vm.root_at(r_obj).as_ptr().unwrap(), atom, Value::from_string(s))
            .map_err(|_| {
                vm.pop_roots(r_obj);
                oom(vm)
            })?;
    }
    let sp_val = alloc_usp_with_pairs(vm, &pairs).inspect_err(|_| vm.pop_roots(r_obj))?;
    let a_sp = vm.roots.atoms.intern("searchParams");
    put_own_prop_unchecked(vm, vm.root_at(r_obj).as_ptr().unwrap(), a_sp, sp_val).map_err(|_| {
        vm.pop_roots(r_obj);
        oom(vm)
    })?;

    let out = vm.root_at(r_obj);
    vm.pop_roots(r_obj);
    Ok(out)
}

fn url_to_string(vm: &mut Vm, r_this: usize) -> Result<Value, Value> {
    if !vm.root_at(r_this).is_object() {
        return Err(vm.make_type_error("Illegal invocation"));
    }
    let a_sp = vm.roots.atoms.intern("searchParams");
    let sp_val = get_prop_by_atom(vm, vm.root_at(r_this), a_sp);
    let qs = if sp_val.is_object() {
        let r_sp = vm.push_root(sp_val);
        let q = if let Ok(pairs) = read_pairs(vm, r_sp, USP_PAIRS_KEY) {
            let s = serialize_query_pairs(&pairs);
            if s.is_empty() { String::new() } else { format!("?{s}") }
        } else {
            String::new()
        };
        vm.pop_roots(r_sp);
        q
    } else {
        String::new()
    };
    let a_href = vm.roots.atoms.intern("href");
    let href_val = get_prop_by_atom(vm, vm.root_at(r_this), a_href);
    let mut href = value_to_string_rust(vm, href_val);
    if !qs.is_empty() {
        let a_search = vm.roots.atoms.intern("search");
        let cur_search_v = get_prop_by_atom(vm, vm.root_at(r_this), a_search);
        let cur_search = value_to_string_rust(vm, cur_search_v);
        if cur_search != qs {
            let a_hash = vm.roots.atoms.intern("hash");
            let hash_v = get_prop_by_atom(vm, vm.root_at(r_this), a_hash);
            let hash = value_to_string_rust(vm, hash_v);
            let base = href.split(&['?', '#'][..]).next().unwrap_or(&href);
            href = format!("{base}{qs}{hash}");
        }
    }
    let s = vm.alloc_str(&href).map_err(|_| oom(vm))?;
    Ok(Value::from_string(s))
}

fn url_can_parse(vm: &mut Vm, argc: usize, r_a0: usize, r_a1: usize) -> Result<Value, Value> {
    if argc == 0 {
        return Ok(Value::FALSE);
    }
    let input = value_to_string_rust(vm, vm.root_at(r_a0));
    let a1 = vm.root_at(r_a1);
    let base = (!a1.is_undefined()).then(|| value_to_string_rust(vm, a1));
    Ok(Value::from_bool(parse_url_str(&input, base.as_deref()).is_ok()))
}

// ============================================================================
// Headers
// ============================================================================

fn headers_ctor(vm: &mut Vm, r_init: usize) -> Result<Value, Value> {
    let mut pairs: Vec<(String, String)> = Vec::new();
    if vm.root_at(r_init).is_object() {
        if let Ok(existing) = read_pairs(vm, r_init, HDR_PAIRS_KEY) {
            pairs = existing;
        } else {
            let ptr = vm.root_at(r_init).as_ptr().unwrap();
            let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
            if hdr.kind() == Some(CellKind::Array) {
                let len = array_len(vm, ptr);
                for i in 0..len {
                    let item = array_get(vm, vm.root_at(r_init).as_ptr().unwrap(), i);
                    if item.as_ptr().filter(|_| item.is_object()).is_none() {
                        return Err(vm.make_type_error("Headers init pair must be an array of length 2"));
                    }
                    let r_it = vm.push_root(item);
                    let k = value_to_string_rust(vm, array_get(vm, vm.root_at(r_it).as_ptr().unwrap(), 0))
                        .to_ascii_lowercase();
                    let v = value_to_string_rust(vm, array_get(vm, vm.root_at(r_it).as_ptr().unwrap(), 1))
                        .trim()
                        .to_owned();
                    vm.pop_roots(r_it);
                    pairs.push((k, v));
                }
            } else {
                let keys = collect_own_property_names(vm, vm.root_at(r_init));
                for k in keys {
                    let atom = vm.roots.atoms.intern(&k);
                    let val = get_prop_result(vm, vm.root_at(r_init), atom, None)?;
                    let v = value_to_string_rust(vm, val).trim().to_owned();
                    pairs.push((k.to_ascii_lowercase(), v));
                }
            }
        }
    }
    let proto = global_proto(vm, "Headers");
    let obj = alloc_object_with_proto(vm, proto, 4).map_err(|_| oom(vm))?;
    let r_obj = vm.push_root(Value::from_object(obj));
    if let Err(e) = write_pairs(vm, r_obj, HDR_PAIRS_KEY, &pairs) {
        vm.pop_roots(r_obj);
        return Err(e);
    }
    let out = vm.root_at(r_obj);
    vm.pop_roots(r_obj);
    Ok(out)
}

fn headers_append(vm: &mut Vm, r_this: usize, r_a0: usize, r_a1: usize) -> Result<Value, Value> {
    let k = value_to_string_rust(vm, vm.root_at(r_a0)).to_ascii_lowercase();
    let v = value_to_string_rust(vm, vm.root_at(r_a1)).trim().to_owned();
    let mut pairs = read_pairs(vm, r_this, HDR_PAIRS_KEY)?;
    pairs.push((k, v));
    write_pairs(vm, r_this, HDR_PAIRS_KEY, &pairs)?;
    Ok(Value::UNDEFINED)
}

fn headers_set(vm: &mut Vm, r_this: usize, r_a0: usize, r_a1: usize) -> Result<Value, Value> {
    let k = value_to_string_rust(vm, vm.root_at(r_a0)).to_ascii_lowercase();
    let v = value_to_string_rust(vm, vm.root_at(r_a1)).trim().to_owned();
    let mut pairs = read_pairs(vm, r_this, HDR_PAIRS_KEY)?;
    pairs.retain(|(ek, _)| ek != &k);
    pairs.push((k, v));
    write_pairs(vm, r_this, HDR_PAIRS_KEY, &pairs)?;
    Ok(Value::UNDEFINED)
}

fn headers_delete(vm: &mut Vm, r_this: usize, r_a0: usize) -> Result<Value, Value> {
    let k = value_to_string_rust(vm, vm.root_at(r_a0)).to_ascii_lowercase();
    let mut pairs = read_pairs(vm, r_this, HDR_PAIRS_KEY)?;
    pairs.retain(|(ek, _)| ek != &k);
    write_pairs(vm, r_this, HDR_PAIRS_KEY, &pairs)?;
    Ok(Value::UNDEFINED)
}

fn headers_get(vm: &mut Vm, r_this: usize, r_a0: usize) -> Result<Value, Value> {
    let k = value_to_string_rust(vm, vm.root_at(r_a0)).to_ascii_lowercase();
    let pairs = read_pairs(vm, r_this, HDR_PAIRS_KEY)?;
    let vals: Vec<&str> = pairs
        .iter()
        .filter(|(ek, _)| ek == &k)
        .map(|(_, ev)| ev.as_str())
        .collect();
    if vals.is_empty() {
        return Ok(Value::NULL);
    }
    let joined = vals.join(", ");
    let s = vm.alloc_str(&joined).map_err(|_| oom(vm))?;
    Ok(Value::from_string(s))
}

fn headers_has(vm: &mut Vm, r_this: usize, r_a0: usize) -> Result<Value, Value> {
    let k = value_to_string_rust(vm, vm.root_at(r_a0)).to_ascii_lowercase();
    let pairs = read_pairs(vm, r_this, HDR_PAIRS_KEY)?;
    Ok(Value::from_bool(pairs.iter().any(|(ek, _)| ek == &k)))
}

fn headers_get_set_cookie(vm: &mut Vm, r_this: usize) -> Result<Value, Value> {
    let pairs = read_pairs(vm, r_this, HDR_PAIRS_KEY)?;
    let arr = alloc_array(vm, 2, ElementsKind::PackedValues).map_err(|_| oom(vm))?;
    let r_arr = vm.push_root(Value::from_object(arr));
    for (ek, ev) in pairs {
        if ek == "set-cookie" {
            let s = vm.alloc_str(&ev).map_err(|_| {
                vm.pop_roots(r_arr);
                oom(vm)
            })?;
            array_push(vm, vm.root_at(r_arr).as_ptr().unwrap(), Value::from_string(s)).map_err(|_| {
                vm.pop_roots(r_arr);
                oom(vm)
            })?;
        }
    }
    let out = vm.root_at(r_arr);
    vm.pop_roots(r_arr);
    Ok(out)
}
