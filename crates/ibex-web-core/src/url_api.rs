//! WHATWG `URL` and `URLSearchParams` JS bindings with live two-way `search` <-> `searchParams` sync.
//!
//! @ref LLP 0006.002#1-ota-safe-modular-linking-only-pay-for-what-you-use — opt-in ibex-web-core URL & URLSearchParams

use crate::url_parser::{
    ParsedUrl, canonicalize_urlencoded, decode_urlencoded_component, form_urlencode_cow,
    form_urlencode_into, parse_urlencoded, serialize_urlencoded,
};
use crate::{def_accessor, def_method, def_val};
use ibex_heap::{CellHeader, CellKind, ElementsKind};
use ibex_value::Value;
use ibex_vm::array::{alloc_array, array_get, array_len, array_push};
use ibex_vm::collections::{
    SYM_ITERATOR, SYM_TO_STRING_TAG, collect_iterable,
};
use ibex_vm::descriptor::{order_own_prop_keys, read_own_prop_value};
use ibex_vm::object::{
    alloc_object_with_proto, get_prop_by_atom, get_prop_result, put_own_prop_unchecked,
    read_own_slot,
};
use ibex_vm::shape::PROP_ENUMERABLE;
use ibex_vm::string::{heap_string_to_rust, string_parts};
use ibex_vm::{Vm, VmError, alloc_external_native_fn};
use std::borrow::Cow;

pub const OP_URL_CTOR: u16 = 40;
pub const OP_URL_GET_HREF: u16 = 41;
pub const OP_URL_SET_HREF: u16 = 42;
pub const OP_URL_GET_ORIGIN: u16 = 43;
pub const OP_URL_GET_PROTOCOL: u16 = 44;
pub const OP_URL_SET_PROTOCOL: u16 = 45;
pub const OP_URL_GET_USERNAME: u16 = 46;
pub const OP_URL_SET_USERNAME: u16 = 47;
pub const OP_URL_GET_PASSWORD: u16 = 48;
pub const OP_URL_SET_PASSWORD: u16 = 49;
pub const OP_URL_GET_HOST: u16 = 50;
pub const OP_URL_SET_HOST: u16 = 51;
pub const OP_URL_GET_HOSTNAME: u16 = 52;
pub const OP_URL_SET_HOSTNAME: u16 = 53;
pub const OP_URL_GET_PORT: u16 = 54;
pub const OP_URL_SET_PORT: u16 = 55;
pub const OP_URL_GET_PATHNAME: u16 = 56;
pub const OP_URL_SET_PATHNAME: u16 = 57;
pub const OP_URL_GET_SEARCH: u16 = 58;
pub const OP_URL_SET_SEARCH: u16 = 59;
pub const OP_URL_GET_SEARCH_PARAMS: u16 = 60;
pub const OP_URL_GET_HASH: u16 = 61;
pub const OP_URL_SET_HASH: u16 = 62;
pub const OP_URL_CAN_PARSE: u16 = 63;
pub const OP_URL_PARSE: u16 = 64;

pub const OP_USP_CTOR: u16 = 65;
pub const OP_USP_APPEND: u16 = 66;
pub const OP_USP_DELETE: u16 = 67;
pub const OP_USP_GET: u16 = 68;
pub const OP_USP_GET_ALL: u16 = 69;
pub const OP_USP_HAS: u16 = 70;
pub const OP_USP_SET: u16 = 71;
pub const OP_USP_SORT: u16 = 72;
pub const OP_USP_TO_STRING: u16 = 73;
pub const OP_USP_SIZE: u16 = 74;
pub const OP_USP_ENTRIES: u16 = 75;
pub const OP_USP_KEYS: u16 = 76;
pub const OP_USP_VALUES: u16 = 77;
pub const OP_USP_FOR_EACH: u16 = 78;
pub const OP_USP_ITER_NEXT: u16 = 79;

const URL_HREF_KEY: &str = "\0#url_href";
const URL_PARAMS_KEY: &str = "\0#url_params";
const USP_DATA_KEY: &str = "\0#usp_data";
const USP_OWNER_KEY: &str = "\0#usp_owner";
const ITER_LIST_KEY: &str = "\0#usp_it_list";
const ITER_IDX_KEY: &str = "\0#usp_it_idx";
const ITER_KIND_KEY: &str = "\0#usp_it_kind";

pub fn install_url_api(vm: &mut Vm, mod_id: u16) -> Result<(), VmError> {
    let op = vm.roots.intrinsics.object_proto;
    let a_tag = vm.roots.atoms.intern_symbol(SYM_TO_STRING_TAG);

    // URLSearchParams.prototype & URLSearchParams
    let usp_proto = alloc_object_with_proto(vm, op, 20).map_err(|_| VmError::OutOfMemory)?;
    let r_uspp = vm.push_root(Value::from_object(usp_proto));
    for (name, op_id) in [
        ("append", OP_USP_APPEND),
        ("delete", OP_USP_DELETE),
        ("get", OP_USP_GET),
        ("getAll", OP_USP_GET_ALL),
        ("has", OP_USP_HAS),
        ("set", OP_USP_SET),
        ("sort", OP_USP_SORT),
        ("toString", OP_USP_TO_STRING),
        ("entries", OP_USP_ENTRIES),
        ("keys", OP_USP_KEYS),
        ("values", OP_USP_VALUES),
        ("forEach", OP_USP_FOR_EACH),
    ] {
        def_method(vm, vm.root_at(r_uspp).as_ptr().unwrap(), name, mod_id, op_id)?;
    }
    let a_iter = vm.roots.atoms.intern_symbol(SYM_ITERATOR);
    let fn_ptr = ibex_vm::alloc_external_native_fn(vm, "[Symbol.iterator]", mod_id, OP_USP_ENTRIES)
        .map_err(|_| VmError::OutOfMemory)?;
    put_own_prop_unchecked(vm, vm.root_at(r_uspp).as_ptr().unwrap(), a_iter, Value::from_object(fn_ptr))
        .map_err(|_| VmError::OutOfMemory)?;
    def_accessor(vm, vm.root_at(r_uspp).as_ptr().unwrap(), "size", mod_id, Some(OP_USP_SIZE), None)?;
    let usp_tag = vm.alloc_ascii(b"URLSearchParams").map_err(|_| VmError::OutOfMemory)?;
    put_own_prop_unchecked(vm, vm.root_at(r_uspp).as_ptr().unwrap(), a_tag, Value::from_string(usp_tag))
        .map_err(|_| VmError::OutOfMemory)?;

    let usp_ctor = alloc_external_native_fn(vm, "URLSearchParams", mod_id, OP_USP_CTOR)
        .map_err(|_| VmError::OutOfMemory)?;
    let r_uspc = vm.push_root(Value::from_object(usp_ctor));
    let pv = vm.root_at(r_uspp);
    def_val(vm, vm.root_at(r_uspc).as_ptr().unwrap(), "prototype", pv)?;
    let cv = vm.root_at(r_uspc);
    def_val(vm, vm.root_at(r_uspp).as_ptr().unwrap(), "constructor", cv)?;
    let cv = vm.root_at(r_uspc);
    def_val(vm, vm.roots.intrinsics.global_obj, "URLSearchParams", cv)?;

    // URL.prototype & URL
    let op = vm.roots.intrinsics.object_proto;
    let url_proto = alloc_object_with_proto(vm, op, 20).map_err(|_| VmError::OutOfMemory)?;
    let r_urlp = vm.push_root(Value::from_object(url_proto));
    for (name, get_op, set_op) in [
        ("href", Some(OP_URL_GET_HREF), Some(OP_URL_SET_HREF)),
        ("origin", Some(OP_URL_GET_ORIGIN), None),
        ("protocol", Some(OP_URL_GET_PROTOCOL), Some(OP_URL_SET_PROTOCOL)),
        ("username", Some(OP_URL_GET_USERNAME), Some(OP_URL_SET_USERNAME)),
        ("password", Some(OP_URL_GET_PASSWORD), Some(OP_URL_SET_PASSWORD)),
        ("host", Some(OP_URL_GET_HOST), Some(OP_URL_SET_HOST)),
        ("hostname", Some(OP_URL_GET_HOSTNAME), Some(OP_URL_SET_HOSTNAME)),
        ("port", Some(OP_URL_GET_PORT), Some(OP_URL_SET_PORT)),
        ("pathname", Some(OP_URL_GET_PATHNAME), Some(OP_URL_SET_PATHNAME)),
        ("search", Some(OP_URL_GET_SEARCH), Some(OP_URL_SET_SEARCH)),
        ("searchParams", Some(OP_URL_GET_SEARCH_PARAMS), None),
        ("hash", Some(OP_URL_GET_HASH), Some(OP_URL_SET_HASH)),
    ] {
        def_accessor(vm, vm.root_at(r_urlp).as_ptr().unwrap(), name, mod_id, get_op, set_op)?;
    }
    def_method(vm, vm.root_at(r_urlp).as_ptr().unwrap(), "toString", mod_id, OP_URL_GET_HREF)?;
    def_method(vm, vm.root_at(r_urlp).as_ptr().unwrap(), "toJSON", mod_id, OP_URL_GET_HREF)?;
    let url_tag = vm.alloc_ascii(b"URL").map_err(|_| VmError::OutOfMemory)?;
    put_own_prop_unchecked(vm, vm.root_at(r_urlp).as_ptr().unwrap(), a_tag, Value::from_string(url_tag))
        .map_err(|_| VmError::OutOfMemory)?;

    let url_ctor =
        alloc_external_native_fn(vm, "URL", mod_id, OP_URL_CTOR).map_err(|_| VmError::OutOfMemory)?;
    let r_urlc = vm.push_root(Value::from_object(url_ctor));
    def_method(vm, vm.root_at(r_urlc).as_ptr().unwrap(), "canParse", mod_id, OP_URL_CAN_PARSE)?;
    def_method(vm, vm.root_at(r_urlc).as_ptr().unwrap(), "parse", mod_id, OP_URL_PARSE)?;
    let pv = vm.root_at(r_urlp);
    def_val(vm, vm.root_at(r_urlc).as_ptr().unwrap(), "prototype", pv)?;
    let cv = vm.root_at(r_urlc);
    def_val(vm, vm.root_at(r_urlp).as_ptr().unwrap(), "constructor", cv)?;
    let cv = vm.root_at(r_urlc);
    def_val(vm, vm.roots.intrinsics.global_obj, "URL", cv)?;

    vm.pop_roots(r_uspp);
    Ok(())
}

#[inline]
fn read_hidden_str_val(vm: &Vm, obj: Value, key: &str) -> Option<Value> {
    let ptr = obj.as_ptr().filter(|_| obj.is_object())?;
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) {
        return None;
    }
    let atom = vm.roots.atoms.lookup_internal(key)?;
    let desc = vm.shapes.lookup(hdr.extra, atom)?;
    let v = read_own_slot(vm, ptr, desc.slot);
    v.is_string().then_some(v)
}

#[inline]
fn borrow_js_str<'a>(vm: &'a Vm, val: Value) -> Cow<'a, str> {
    let ptr = val.as_ptr().unwrap();
    let (raw, is_tb, _, _) = unsafe { string_parts(&vm.heap, ptr) };
    if !is_tb && raw.is_ascii() {
        // SAFETY: verified ASCII bytes, valid UTF-8.
        Cow::Borrowed(unsafe { core::str::from_utf8_unchecked(raw) })
    } else {
        Cow::Owned(unsafe { heap_string_to_rust(&vm.heap, ptr) })
    }
}

#[inline]
fn alloc_str_fast(vm: &mut Vm, s: &str) -> Result<Value, Value> {
    if s.is_empty() {
        let sp = vm
            .get_empty_str()
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        return Ok(Value::from_string(sp));
    }
    let sp = if s.is_ascii() {
        vm.alloc_ascii(s.as_bytes())
    } else {
        vm.alloc_str(s)
    }
    .map_err(|_| vm.make_range_error("Out of memory"))?;
    Ok(Value::from_string(sp))
}

fn read_hidden_val(vm: &Vm, obj: Value, key: &str) -> Option<Value> {
    let ptr = obj.as_ptr().filter(|_| obj.is_object())?;
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) {
        return None;
    }
    let atom = vm.roots.atoms.lookup_internal(key)?;
    let desc = vm.shapes.lookup(hdr.extra, atom)?;
    Some(read_own_slot(vm, ptr, desc.slot))
}

fn write_hidden_str(vm: &mut Vm, r_obj: usize, key: &str, s: &str) -> Result<(), Value> {
    let sv = alloc_str_fast(vm, s)?;
    let atom = vm.roots.atoms.intern_internal(key);
    let ptr = vm.root_at(r_obj).as_ptr().unwrap();
    put_own_prop_unchecked(vm, ptr, atom, sv)
        .map_err(|_| vm.make_range_error("Out of memory"))
}

/// Zero-alloc component slicer over a canonical `ParsedUrl::href()` string.
fn slice_canonical_href(href: &str, op: u16) -> Cow<'_, str> {
    let Some(colon) = href.find(':') else {
        return Cow::Borrowed("");
    };
    let scheme = &href[..colon];
    if op == OP_URL_GET_PROTOCOL {
        return Cow::Borrowed(&href[..=colon]);
    }
    let rest = &href[colon + 1..];
    let (before_hash, hash) = match rest.find('#') {
        Some(i) => (
            &rest[..i],
            if i + 1 < rest.len() { &rest[i..] } else { "" },
        ),
        None => (rest, ""),
    };
    if op == OP_URL_GET_HASH {
        return Cow::Borrowed(hash);
    }
    let (before_q, search) = match before_hash.find('?') {
        Some(i) => (
            &before_hash[..i],
            if i + 1 < before_hash.len() {
                &before_hash[i..]
            } else {
                ""
            },
        ),
        None => (before_hash, ""),
    };
    if op == OP_URL_GET_SEARCH {
        return Cow::Borrowed(search);
    }
    if let Some(after) = before_q.strip_prefix("//") {
        let (auth, pathname) = match after.find('/') {
            Some(i) => (&after[..i], &after[i..]),
            None => (after, ""),
        };
        if op == OP_URL_GET_PATHNAME {
            return Cow::Borrowed(pathname);
        }
        let (userinfo, hostport) = match auth.find('@') {
            Some(i) => (&auth[..i], &auth[i + 1..]),
            None => ("", auth),
        };
        match op {
            OP_URL_GET_USERNAME => {
                return Cow::Borrowed(match userinfo.find(':') {
                    Some(c) => &userinfo[..c],
                    None => userinfo,
                });
            }
            OP_URL_GET_PASSWORD => {
                return Cow::Borrowed(match userinfo.find(':') {
                    Some(c) => &userinfo[c + 1..],
                    None => "",
                });
            }
            OP_URL_GET_HOST => return Cow::Borrowed(hostport),
            OP_URL_GET_ORIGIN => {
                if matches!(scheme, "http" | "https" | "ws" | "wss" | "ftp") {
                    if userinfo.is_empty() {
                        return Cow::Borrowed(&href[..colon + 3 + hostport.len()]);
                    }
                    return Cow::Owned(format!("{scheme}://{hostport}"));
                }
                return Cow::Borrowed("null");
            }
            OP_URL_GET_HOSTNAME | OP_URL_GET_PORT => {
                let (hostname, port) = if hostport.starts_with('[') {
                    match hostport.find(']') {
                        Some(end) if hostport.as_bytes().get(end + 1) == Some(&b':') => {
                            (&hostport[..=end], &hostport[end + 2..])
                        }
                        _ => (hostport, ""),
                    }
                } else if let Some(c) = hostport.rfind(':') {
                    (&hostport[..c], &hostport[c + 1..])
                } else {
                    (hostport, "")
                };
                return Cow::Borrowed(if op == OP_URL_GET_HOSTNAME {
                    hostname
                } else {
                    port
                });
            }
            _ => return Cow::Borrowed(""),
        }
    }
    match op {
        OP_URL_GET_PATHNAME => Cow::Borrowed(before_q),
        OP_URL_GET_ORIGIN => {
            if scheme == "blob"
                && let Ok(inner) = ParsedUrl::parse(before_q, None)
            {
                return Cow::Owned(inner.origin());
            }
            Cow::Borrowed("null")
        }
        _ => Cow::Borrowed(""),
    }
}

fn read_url_getter(vm: &mut Vm, this_val: Value, op: u16) -> Result<Value, Value> {
    let Some(href_val) = read_hidden_str_val(vm, this_val, URL_HREF_KEY) else {
        return Err(vm.make_type_error("URL method called on incompatible receiver"));
    };
    if op == OP_URL_GET_HREF {
        return Ok(href_val);
    }
    let mut stack = [0u8; 256];
    let (stack_len, heap_opt): (usize, Option<String>) = {
        let href = borrow_js_str(vm, href_val);
        let part = slice_canonical_href(&href, op);
        if part.len() <= stack.len() {
            stack[..part.len()].copy_from_slice(part.as_bytes());
            (part.len(), None)
        } else {
            (0, Some(part.into_owned()))
        }
    };
    if let Some(owned) = heap_opt {
        alloc_str_fast(vm, &owned)
    } else {
        let s = unsafe { core::str::from_utf8_unchecked(&stack[..stack_len]) };
        alloc_str_fast(vm, s)
    }
}

fn require_url(vm: &mut Vm, this_val: Value) -> Result<ParsedUrl, Value> {
    let Some(href_val) = read_hidden_str_val(vm, this_val, URL_HREF_KEY) else {
        return Err(vm.make_type_error("URL method called on incompatible receiver"));
    };
    let href = borrow_js_str(vm, href_val);
    ParsedUrl::parse(&href, None).map_err(|e| vm.make_type_error(e))
}

fn sync_url_to_params(vm: &mut Vm, r_url: usize, parsed: &ParsedUrl) -> Result<(), Value> {
    write_hidden_str(vm, r_url, URL_HREF_KEY, &parsed.href())?;
    if let Some(params_v) = read_hidden_val(vm, vm.root_at(r_url), URL_PARAMS_KEY)
        && params_v.is_object()
    {
        let r_p = vm.push_root(params_v);
        let canon = canonicalize_urlencoded(parsed.query.as_deref().unwrap_or(""));
        let res = write_hidden_str(vm, r_p, USP_DATA_KEY, &canon);
        vm.pop_roots(r_p);
        res?;
    }
    Ok(())
}

fn alloc_usp_obj(vm: &mut Vm, serialized: &str, owner: Value) -> Result<Value, Value> {
    let saved = vm.push_root(owner);
    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let a_usp = vm.roots.atoms.intern("URLSearchParams");
    let ctor = get_prop_by_atom(vm, g, a_usp);
    let proto = if ctor.is_object() {
        get_prop_by_atom(vm, ctor, vm.wk.prototype)
            .as_ptr()
            .unwrap_or(vm.roots.intrinsics.object_proto)
    } else {
        vm.roots.intrinsics.object_proto
    };
    let obj = alloc_object_with_proto(vm, proto, 4).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let r_obj = vm.push_root(Value::from_object(obj));
    write_hidden_str(vm, r_obj, USP_DATA_KEY, serialized).inspect_err(|_| vm.pop_roots(saved))?;
    let a_owner = vm.roots.atoms.intern_internal(USP_OWNER_KEY);
    let owner_live = vm.root_at(saved);
    put_own_prop_unchecked(vm, vm.root_at(r_obj).as_ptr().unwrap(), a_owner, owner_live).map_err(
        |_| {
            vm.pop_roots(saved);
            vm.make_range_error("Out of memory")
        },
    )?;
    let out = vm.root_at(r_obj);
    vm.pop_roots(saved);
    Ok(out)
}

fn alloc_url_obj(vm: &mut Vm, parsed: &ParsedUrl) -> Result<Value, Value> {
    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let a_url = vm.roots.atoms.intern("URL");
    let ctor = get_prop_by_atom(vm, g, a_url);
    let proto = if ctor.is_object() {
        get_prop_by_atom(vm, ctor, vm.wk.prototype)
            .as_ptr()
            .unwrap_or(vm.roots.intrinsics.object_proto)
    } else {
        vm.roots.intrinsics.object_proto
    };
    let obj = alloc_object_with_proto(vm, proto, 4)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let r_obj = vm.push_root(Value::from_object(obj));
    write_hidden_str(vm, r_obj, URL_HREF_KEY, &parsed.href())
        .inspect_err(|_| vm.pop_roots(r_obj))?;
    // `URL_PARAMS_KEY` is materialized lazily on first `.searchParams` read.
    let out = vm.root_at(r_obj);
    vm.pop_roots(r_obj);
    Ok(out)
}

fn parse_url_args(vm: &mut Vm, args: &[Value]) -> Result<ParsedUrl, Value> {
    if args.is_empty() {
        return Err(vm.make_type_error("URL constructor requires at least 1 argument"));
    }
    let a0 = args[0];
    let a1 = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    // Zero-alloc fast path for the common `new URL("https://...")` call.
    if a0.is_string() && a1.is_undefined() {
        let input_s = borrow_js_str(vm, a0);
        return ParsedUrl::parse(&input_s, None).map_err(|e| vm.make_type_error(e));
    }
    let saved = vm.push_root(a0);
    let r_base = vm.push_root(a1);
    let input_s = ibex_vm::coerce::to_string_val(vm, vm.root_at(saved))
        .inspect_err(|_| vm.pop_roots(saved))?;
    let base_arg = vm.root_at(r_base);
    let parsed_base = if base_arg.is_undefined() {
        None
    } else {
        let base_s = ibex_vm::coerce::to_string_val(vm, base_arg)
            .inspect_err(|_| vm.pop_roots(saved))?;
        let b = ParsedUrl::parse(&base_s, None).map_err(|e| {
            vm.pop_roots(saved);
            vm.make_type_error(e)
        })?;
        Some(b)
    };
    vm.pop_roots(saved);
    ParsedUrl::parse(&input_s, parsed_base.as_ref()).map_err(|e| vm.make_type_error(e))
}

fn read_usp_pairs(vm: &mut Vm, this_val: Value) -> Result<Vec<(String, String)>, Value> {
    let Some(raw_v) = read_hidden_str_val(vm, this_val, USP_DATA_KEY) else {
        return Err(vm.make_type_error("URLSearchParams method called on incompatible receiver"));
    };
    let raw = borrow_js_str(vm, raw_v);
    Ok(parse_urlencoded(&raw))
}

/// Write canonical `application/x-www-form-urlencoded` data to `URLSearchParams` and splice the
/// query directly into its owning `URL`'s canonical `href` (without re-parsing the full URL).
fn write_usp_serialized(vm: &mut Vm, r_this: usize, serialized: &str) -> Result<(), Value> {
    write_hidden_str(vm, r_this, USP_DATA_KEY, serialized)?;
    if let Some(owner) = read_hidden_val(vm, vm.root_at(r_this), USP_OWNER_KEY)
        && owner.is_object()
    {
        let r_owner = vm.push_root(owner);
        let new_href = read_hidden_str_val(vm, vm.root_at(r_owner), URL_HREF_KEY).map(|hv| {
            let href = borrow_js_str(vm, hv);
            let (before_hash, frag) = match href.find('#') {
                Some(i) => (&href[..i], &href[i..]),
                None => (href.as_ref(), ""),
            };
            let base = match before_hash.find('?') {
                Some(i) => &before_hash[..i],
                None => before_hash,
            };
            let q_extra = if serialized.is_empty() { 0 } else { 1 + serialized.len() };
            let mut out = String::with_capacity(base.len() + q_extra + frag.len());
            out.push_str(base);
            if !serialized.is_empty() {
                out.push('?');
                out.push_str(serialized);
            }
            out.push_str(frag);
            out
        });
        let res = if let Some(h) = new_href {
            write_hidden_str(vm, r_owner, URL_HREF_KEY, &h)
        } else {
            Ok(())
        };
        vm.pop_roots(r_owner);
        return res;
    }
    Ok(())
}

fn write_usp_pairs(vm: &mut Vm, r_this: usize, pairs: &[(String, String)]) -> Result<(), Value> {
    let serialized = serialize_urlencoded(pairs);
    write_usp_serialized(vm, r_this, &serialized)
}

fn make_usp_iterator(vm: &mut Vm, this_val: Value, kind: u8, mod_id: u16) -> Result<Value, Value> {
    let pairs = read_usp_pairs(vm, this_val)?;
    let arr = alloc_array(vm, pairs.len().max(4), ElementsKind::PackedValues)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let r_arr = vm.push_root(Value::from_object(arr));
    for (k, v) in pairs {
        match kind {
            0 => {
                // entries: [k, v]
                let pair_arr = alloc_array(vm, 2, ElementsKind::PackedValues).map_err(|_| {
                    vm.pop_roots(r_arr);
                    vm.make_range_error("Out of memory")
                })?;
                let r_p = vm.push_root(Value::from_object(pair_arr));
                let ks = vm.alloc_str(&k).map_err(|_| {
                    vm.pop_roots(r_arr);
                    vm.make_range_error("Out of memory")
                })?;
                let _ = array_push(vm, vm.root_at(r_p).as_ptr().unwrap(), Value::from_string(ks));
                let vs = vm.alloc_str(&v).map_err(|_| {
                    vm.pop_roots(r_arr);
                    vm.make_range_error("Out of memory")
                })?;
                let _ = array_push(vm, vm.root_at(r_p).as_ptr().unwrap(), Value::from_string(vs));
                let pv = vm.root_at(r_p);
                vm.pop_roots(r_p);
                let _ = array_push(vm, vm.root_at(r_arr).as_ptr().unwrap(), pv);
            }
            1 => {
                let ks = vm.alloc_str(&k).map_err(|_| {
                    vm.pop_roots(r_arr);
                    vm.make_range_error("Out of memory")
                })?;
                let _ = array_push(vm, vm.root_at(r_arr).as_ptr().unwrap(), Value::from_string(ks));
            }
            _ => {
                let vs = vm.alloc_str(&v).map_err(|_| {
                    vm.pop_roots(r_arr);
                    vm.make_range_error("Out of memory")
                })?;
                let _ = array_push(vm, vm.root_at(r_arr).as_ptr().unwrap(), Value::from_string(vs));
            }
        }
    }
    let op = vm.roots.intrinsics.object_proto;
    let it = alloc_object_with_proto(vm, op, 6).map_err(|_| {
        vm.pop_roots(r_arr);
        vm.make_range_error("Out of memory")
    })?;
    let r_it = vm.push_root(Value::from_object(it));
    let a_list = vm.roots.atoms.intern_internal(ITER_LIST_KEY);
    let a_idx = vm.roots.atoms.intern_internal(ITER_IDX_KEY);
    let a_kind = vm.roots.atoms.intern_internal(ITER_KIND_KEY);
    let arr_v = vm.root_at(r_arr);
    let _ = put_own_prop_unchecked(vm, vm.root_at(r_it).as_ptr().unwrap(), a_list, arr_v);
    let _ = put_own_prop_unchecked(vm, vm.root_at(r_it).as_ptr().unwrap(), a_idx, Value::from_f64(0.0));
    let _ = put_own_prop_unchecked(
        vm,
        vm.root_at(r_it).as_ptr().unwrap(),
        a_kind,
        Value::from_f64(kind as f64),
    );
    let next_fn = alloc_external_native_fn(vm, "next", mod_id, OP_USP_ITER_NEXT).map_err(|_| {
        vm.pop_roots(r_arr);
        vm.make_range_error("Out of memory")
    })?;
    let a_next = vm.roots.atoms.intern("next");
    let _ = put_own_prop_unchecked(
        vm,
        vm.root_at(r_it).as_ptr().unwrap(),
        a_next,
        Value::from_object(next_fn),
    );
    let self_iter = ibex_vm::object::alloc_native_fn(
        vm,
        ibex_vm::builtin_ids::BuiltinId::ReturnThis as u32,
        "[Symbol.iterator]",
        0,
    )
    .map_err(|_| {
        vm.pop_roots(r_arr);
        vm.make_range_error("Out of memory")
    })?;
    let a_iter = vm.roots.atoms.intern_symbol(SYM_ITERATOR);
    let _ = put_own_prop_unchecked(
        vm,
        vm.root_at(r_it).as_ptr().unwrap(),
        a_iter,
        Value::from_object(self_iter),
    );
    let out = vm.root_at(r_it);
    vm.pop_roots(r_arr);
    Ok(out)
}

pub fn dispatch(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
    op: u16,
    mod_id: u16,
) -> Result<Value, Value> {
    match op {
        OP_URL_CTOR => {
            let parsed = parse_url_args(vm, args)?;
            alloc_url_obj(vm, &parsed)
        }
        OP_URL_CAN_PARSE => Ok(Value::from_bool(parse_url_args(vm, args).is_ok())),
        OP_URL_PARSE => match parse_url_args(vm, args) {
            Ok(parsed) => alloc_url_obj(vm, &parsed),
            Err(_) => Ok(Value::NULL),
        },
        OP_URL_GET_HREF
        | OP_URL_GET_ORIGIN
        | OP_URL_GET_PROTOCOL
        | OP_URL_GET_USERNAME
        | OP_URL_GET_PASSWORD
        | OP_URL_GET_HOST
        | OP_URL_GET_HOSTNAME
        | OP_URL_GET_PORT
        | OP_URL_GET_PATHNAME
        | OP_URL_GET_SEARCH
        | OP_URL_GET_HASH => read_url_getter(vm, this_val, op),
        OP_URL_SET_HREF => {
            if read_hidden_str_val(vm, this_val, URL_HREF_KEY).is_none() {
                return Err(vm.make_type_error("URL method called on incompatible receiver"));
            }
            let r_this = vm.push_root(this_val);
            let s = ibex_vm::coerce::to_string_val(
                vm,
                args.first().copied().unwrap_or(Value::UNDEFINED),
            )
            .inspect_err(|_| vm.pop_roots(r_this))?;
            let parsed = ParsedUrl::parse(&s, None).map_err(|e| {
                vm.pop_roots(r_this);
                vm.make_type_error(e)
            })?;
            let res = sync_url_to_params(vm, r_this, &parsed);
            vm.pop_roots(r_this);
            res?;
            Ok(Value::UNDEFINED)
        }
        OP_URL_SET_PROTOCOL => {
            let mut parsed = require_url(vm, this_val)?;
            let r_this = vm.push_root(this_val);
            let s = ibex_vm::coerce::to_string_val(
                vm,
                args.first().copied().unwrap_or(Value::UNDEFINED),
            )
            .inspect_err(|_| vm.pop_roots(r_this))?;
            parsed.set_protocol(&s);
            let res = write_hidden_str(vm, r_this, URL_HREF_KEY, &parsed.href());
            vm.pop_roots(r_this);
            res?;
            Ok(Value::UNDEFINED)
        }
        OP_URL_SET_USERNAME => {
            let mut parsed = require_url(vm, this_val)?;
            let r_this = vm.push_root(this_val);
            let s = ibex_vm::coerce::to_string_val(
                vm,
                args.first().copied().unwrap_or(Value::UNDEFINED),
            )
            .inspect_err(|_| vm.pop_roots(r_this))?;
            parsed.set_username(&s);
            let res = write_hidden_str(vm, r_this, URL_HREF_KEY, &parsed.href());
            vm.pop_roots(r_this);
            res?;
            Ok(Value::UNDEFINED)
        }
        OP_URL_SET_PASSWORD => {
            let mut parsed = require_url(vm, this_val)?;
            let r_this = vm.push_root(this_val);
            let s = ibex_vm::coerce::to_string_val(
                vm,
                args.first().copied().unwrap_or(Value::UNDEFINED),
            )
            .inspect_err(|_| vm.pop_roots(r_this))?;
            parsed.set_password(&s);
            let res = write_hidden_str(vm, r_this, URL_HREF_KEY, &parsed.href());
            vm.pop_roots(r_this);
            res?;
            Ok(Value::UNDEFINED)
        }
        OP_URL_SET_HOST => {
            let mut parsed = require_url(vm, this_val)?;
            let r_this = vm.push_root(this_val);
            let s = ibex_vm::coerce::to_string_val(
                vm,
                args.first().copied().unwrap_or(Value::UNDEFINED),
            )
            .inspect_err(|_| vm.pop_roots(r_this))?;
            parsed.set_host(&s);
            let res = write_hidden_str(vm, r_this, URL_HREF_KEY, &parsed.href());
            vm.pop_roots(r_this);
            res?;
            Ok(Value::UNDEFINED)
        }
        OP_URL_SET_HOSTNAME => {
            let mut parsed = require_url(vm, this_val)?;
            let r_this = vm.push_root(this_val);
            let s = ibex_vm::coerce::to_string_val(
                vm,
                args.first().copied().unwrap_or(Value::UNDEFINED),
            )
            .inspect_err(|_| vm.pop_roots(r_this))?;
            parsed.set_hostname(&s);
            let res = write_hidden_str(vm, r_this, URL_HREF_KEY, &parsed.href());
            vm.pop_roots(r_this);
            res?;
            Ok(Value::UNDEFINED)
        }
        OP_URL_SET_PORT => {
            let mut parsed = require_url(vm, this_val)?;
            let r_this = vm.push_root(this_val);
            let s = ibex_vm::coerce::to_string_val(
                vm,
                args.first().copied().unwrap_or(Value::UNDEFINED),
            )
            .inspect_err(|_| vm.pop_roots(r_this))?;
            parsed.set_port(&s);
            let res = write_hidden_str(vm, r_this, URL_HREF_KEY, &parsed.href());
            vm.pop_roots(r_this);
            res?;
            Ok(Value::UNDEFINED)
        }
        OP_URL_SET_PATHNAME => {
            let mut parsed = require_url(vm, this_val)?;
            let r_this = vm.push_root(this_val);
            let s = ibex_vm::coerce::to_string_val(
                vm,
                args.first().copied().unwrap_or(Value::UNDEFINED),
            )
            .inspect_err(|_| vm.pop_roots(r_this))?;
            parsed.set_pathname(&s);
            let res = write_hidden_str(vm, r_this, URL_HREF_KEY, &parsed.href());
            vm.pop_roots(r_this);
            res?;
            Ok(Value::UNDEFINED)
        }
        OP_URL_SET_SEARCH => {
            let mut parsed = require_url(vm, this_val)?;
            let r_this = vm.push_root(this_val);
            let s = ibex_vm::coerce::to_string_val(
                vm,
                args.first().copied().unwrap_or(Value::UNDEFINED),
            )
            .inspect_err(|_| vm.pop_roots(r_this))?;
            parsed.set_search(&s);
            let res = sync_url_to_params(vm, r_this, &parsed);
            vm.pop_roots(r_this);
            res?;
            Ok(Value::UNDEFINED)
        }
        OP_URL_GET_SEARCH_PARAMS => {
            let Some(href_val) = read_hidden_str_val(vm, this_val, URL_HREF_KEY) else {
                return Err(vm.make_type_error("URL method called on incompatible receiver"));
            };
            if let Some(existing) = read_hidden_val(vm, this_val, URL_PARAMS_KEY)
                && existing.is_object()
            {
                return Ok(existing);
            }
            let canon = {
                let href = borrow_js_str(vm, href_val);
                let search = slice_canonical_href(&href, OP_URL_GET_SEARCH);
                canonicalize_urlencoded(&search)
            };
            let r_this = vm.push_root(this_val);
            let params = alloc_usp_obj(vm, &canon, vm.root_at(r_this))
                .inspect_err(|_| vm.pop_roots(r_this))?;
            let r_p = vm.push_root(params);
            let a_params = vm.roots.atoms.intern_internal(URL_PARAMS_KEY);
            let p_live = vm.root_at(r_p);
            put_own_prop_unchecked(vm, vm.root_at(r_this).as_ptr().unwrap(), a_params, p_live)
                .map_err(|_| {
                    vm.pop_roots(r_this);
                    vm.make_range_error("Out of memory")
                })?;
            let out = vm.root_at(r_p);
            vm.pop_roots(r_this);
            Ok(out)
        }
        OP_URL_SET_HASH => {
            let mut parsed = require_url(vm, this_val)?;
            let r_this = vm.push_root(this_val);
            let s = ibex_vm::coerce::to_string_val(
                vm,
                args.first().copied().unwrap_or(Value::UNDEFINED),
            )
            .inspect_err(|_| vm.pop_roots(r_this))?;
            parsed.set_hash(&s);
            let res = write_hidden_str(vm, r_this, URL_HREF_KEY, &parsed.href());
            vm.pop_roots(r_this);
            res?;
            Ok(Value::UNDEFINED)
        }

        // URLSearchParams
        OP_USP_CTOR => {
            let init = args.first().copied().unwrap_or(Value::UNDEFINED);
            if init.is_undefined() {
                return alloc_usp_obj(vm, "", Value::UNDEFINED);
            }
            if init.is_string() {
                let ser = {
                    let s = borrow_js_str(vm, init);
                    canonicalize_urlencoded(&s)
                };
                return alloc_usp_obj(vm, &ser, Value::UNDEFINED);
            }
            if init.is_object()
                && let Some(raw_v) = read_hidden_str_val(vm, init, USP_DATA_KEY)
            {
                let ser = borrow_js_str(vm, raw_v).into_owned();
                return alloc_usp_obj(vm, &ser, Value::UNDEFINED);
            }
            let pairs = if init.is_object() {
                let r_init = vm.push_root(init);
                let a_iter = vm.roots.atoms.intern_symbol(SYM_ITERATOR);
                let iter_fn = get_prop_result(vm, init, a_iter, None)
                    .inspect_err(|_| vm.pop_roots(r_init))?;
                let res = if !iter_fn.is_undefined() && !iter_fn.is_null() {
                    let items = collect_iterable(vm, vm.root_at(r_init))
                        .inspect_err(|_| vm.pop_roots(r_init))?;
                    let base_r = vm.roots.handles.len();
                    for &it in &items {
                        vm.push_root(it);
                    }
                    let mut ps = Vec::with_capacity(items.len());
                    for i in 0..items.len() {
                        let pair_v = vm.root_at(base_r + i);
                        let pair_items = collect_iterable(vm, pair_v)
                            .inspect_err(|_| vm.pop_roots(r_init))?;
                        if pair_items.len() != 2 {
                            vm.pop_roots(r_init);
                            return Err(vm.make_type_error(
                                "URLSearchParams sequence item must have exactly 2 elements",
                            ));
                        }
                        let r_p1 = vm.push_root(pair_items[1]);
                        let k = ibex_vm::coerce::to_string_val(vm, pair_items[0])
                            .inspect_err(|_| vm.pop_roots(r_init))?;
                        let v = ibex_vm::coerce::to_string_val(vm, vm.root_at(r_p1))
                            .inspect_err(|_| vm.pop_roots(r_init))?;
                        vm.pop_roots(r_p1);
                        ps.push((k, v));
                    }
                    ps
                } else {
                    let ptr = vm.root_at(r_init).as_ptr().unwrap();
                    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
                    let mut ps = Vec::new();
                    if hdr.kind() == Some(CellKind::Object) {
                        let keys: Vec<(u32, ibex_vm::shape::PropDesc, String)> =
                            order_own_prop_keys(
                                &vm.roots.atoms,
                                vm.shapes.own_keys_in_order(hdr.extra),
                            )
                            .into_iter()
                            .filter(|&(a, d)| {
                                (d.attrs & PROP_ENUMERABLE) != 0
                                    && !vm.roots.atoms.is_hidden_atom(a)
                            })
                            .map(|(a, d)| (a, d, vm.roots.atoms.get_str(a).to_owned()))
                            .collect();
                        for (_, desc, ks) in keys {
                            let obj_v = vm.root_at(r_init);
                            let vv = read_own_prop_value(vm, obj_v, obj_v.as_ptr().unwrap(), desc)
                                .inspect_err(|_| vm.pop_roots(r_init))?;
                            let vs = ibex_vm::coerce::to_string_val(vm, vv)
                                .inspect_err(|_| vm.pop_roots(r_init))?;
                            ps.push((ks, vs));
                        }
                    }
                    ps
                };
                vm.pop_roots(r_init);
                res
            } else {
                let s = ibex_vm::coerce::to_string_val(vm, init)?;
                return alloc_usp_obj(vm, &canonicalize_urlencoded(&s), Value::UNDEFINED);
            };
            let ser = serialize_urlencoded(&pairs);
            alloc_usp_obj(vm, &ser, Value::UNDEFINED)
        }
        OP_USP_APPEND => {
            let Some(raw_v) = read_hidden_str_val(vm, this_val, USP_DATA_KEY) else {
                return Err(
                    vm.make_type_error("URLSearchParams method called on incompatible receiver")
                );
            };
            let arg0 = args.first().copied().unwrap_or(Value::UNDEFINED);
            let arg1 = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            let r_this = vm.push_root(this_val);
            let next_ser = if arg0.is_string() && arg1.is_string() {
                let existing = borrow_js_str(vm, raw_v);
                let k = borrow_js_str(vm, arg0);
                let v = borrow_js_str(vm, arg1);
                let mut out = String::with_capacity(existing.len() + k.len() + v.len() + 4);
                out.push_str(&existing);
                if !out.is_empty() {
                    out.push('&');
                }
                form_urlencode_into(&mut out, &k);
                out.push('=');
                form_urlencode_into(&mut out, &v);
                out
            } else {
                let r_v = vm.push_root(arg1);
                let k = ibex_vm::coerce::to_string_val(vm, arg0)
                    .inspect_err(|_| vm.pop_roots(r_this))?;
                let v = ibex_vm::coerce::to_string_val(vm, vm.root_at(r_v))
                    .inspect_err(|_| vm.pop_roots(r_this))?;
                let live_raw_v = read_hidden_str_val(vm, vm.root_at(r_this), USP_DATA_KEY)
                    .ok_or_else(|| {
                        vm.pop_roots(r_this);
                        vm.make_type_error("URLSearchParams method called on incompatible receiver")
                    })?;
                let existing = borrow_js_str(vm, live_raw_v);
                let mut out = String::with_capacity(existing.len() + k.len() + v.len() + 4);
                out.push_str(&existing);
                if !out.is_empty() {
                    out.push('&');
                }
                form_urlencode_into(&mut out, &k);
                out.push('=');
                form_urlencode_into(&mut out, &v);
                out
            };
            let res = write_usp_serialized(vm, r_this, &next_ser);
            vm.pop_roots(r_this);
            res?;
            Ok(Value::UNDEFINED)
        }
        OP_USP_DELETE => {
            if read_hidden_str_val(vm, this_val, USP_DATA_KEY).is_none() {
                return Err(
                    vm.make_type_error("URLSearchParams method called on incompatible receiver")
                );
            }
            let r_this = vm.push_root(this_val);
            let val_arg = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            let r_v = vm.push_root(val_arg);
            let k = ibex_vm::coerce::to_string_val(
                vm,
                args.first().copied().unwrap_or(Value::UNDEFINED),
            )
            .inspect_err(|_| vm.pop_roots(r_this))?;
            let v_opt = if vm.root_at(r_v).is_undefined() {
                None
            } else {
                Some(
                    ibex_vm::coerce::to_string_val(vm, vm.root_at(r_v))
                        .inspect_err(|_| vm.pop_roots(r_this))?,
                )
            };
            let next_ser = {
                let raw_v = read_hidden_str_val(vm, vm.root_at(r_this), USP_DATA_KEY).unwrap();
                let raw = borrow_js_str(vm, raw_v);
                let k_enc = form_urlencode_cow(&k);
                let v_enc = v_opt.as_deref().map(form_urlencode_cow);
                let mut out = String::with_capacity(raw.len());
                for part in raw.split('&') {
                    if part.is_empty() {
                        continue;
                    }
                    let (kr, vr) = match part.find('=') {
                        Some(i) => (&part[..i], &part[i + 1..]),
                        None => (part, ""),
                    };
                    if kr == k_enc.as_ref() && v_enc.as_deref().is_none_or(|ve| vr == ve) {
                        continue;
                    }
                    if !out.is_empty() {
                        out.push('&');
                    }
                    out.push_str(part);
                }
                out
            };
            let res = write_usp_serialized(vm, r_this, &next_ser);
            vm.pop_roots(r_this);
            res?;
            Ok(Value::UNDEFINED)
        }
        OP_USP_GET => {
            let Some(raw_v) = read_hidden_str_val(vm, this_val, USP_DATA_KEY) else {
                return Err(
                    vm.make_type_error("URLSearchParams method called on incompatible receiver")
                );
            };
            let arg0 = args.first().copied().unwrap_or(Value::UNDEFINED);
            let (raw_live, k_owned): (Value, Option<String>) = if arg0.is_string() {
                (raw_v, None)
            } else {
                let r_this = vm.push_root(this_val);
                let k = ibex_vm::coerce::to_string_val(vm, arg0)
                    .inspect_err(|_| vm.pop_roots(r_this))?;
                let rv = read_hidden_str_val(vm, vm.root_at(r_this), USP_DATA_KEY).unwrap();
                vm.pop_roots(r_this);
                (rv, Some(k))
            };
            let mut stack = [0u8; 256];
            let found: Option<(usize, Option<String>)> = {
                let raw = borrow_js_str(vm, raw_live);
                let k_cow: Cow<'_, str> = match &k_owned {
                    Some(s) => Cow::Borrowed(s.as_str()),
                    None => borrow_js_str(vm, arg0),
                };
                let k_enc = form_urlencode_cow(&k_cow);
                let mut hit = None;
                if !raw.is_empty() {
                    for part in raw.split('&') {
                        let (kr, vr) = match part.find('=') {
                            Some(i) => (&part[..i], &part[i + 1..]),
                            None => (part, ""),
                        };
                        if kr == k_enc.as_ref() {
                            let val = decode_urlencoded_component(vr);
                            if val.len() <= stack.len() {
                                stack[..val.len()].copy_from_slice(val.as_bytes());
                                hit = Some((val.len(), None));
                            } else {
                                hit = Some((0, Some(val.into_owned())));
                            }
                            break;
                        }
                    }
                }
                hit
            };
            match found {
                Some((_, Some(owned))) => alloc_str_fast(vm, &owned),
                Some((len, None)) => {
                    let s = unsafe { core::str::from_utf8_unchecked(&stack[..len]) };
                    alloc_str_fast(vm, s)
                }
                None => Ok(Value::NULL),
            }
        }
        OP_USP_GET_ALL => {
            if read_hidden_str_val(vm, this_val, USP_DATA_KEY).is_none() {
                return Err(
                    vm.make_type_error("URLSearchParams method called on incompatible receiver")
                );
            }
            let r_this = vm.push_root(this_val);
            let k = ibex_vm::coerce::to_string_val(
                vm,
                args.first().copied().unwrap_or(Value::UNDEFINED),
            )
            .inspect_err(|_| vm.pop_roots(r_this))?;
            let vals: Vec<String> = {
                let raw_v = read_hidden_str_val(vm, vm.root_at(r_this), USP_DATA_KEY).unwrap();
                let raw = borrow_js_str(vm, raw_v);
                let k_enc = form_urlencode_cow(&k);
                let mut out = Vec::new();
                if !raw.is_empty() {
                    for part in raw.split('&') {
                        let (kr, vr) = match part.find('=') {
                            Some(i) => (&part[..i], &part[i + 1..]),
                            None => (part, ""),
                        };
                        if kr == k_enc.as_ref() {
                            out.push(decode_urlencoded_component(vr).into_owned());
                        }
                    }
                }
                out
            };
            vm.pop_roots(r_this);
            let arr = alloc_array(vm, vals.len().max(4), ElementsKind::PackedValues)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let r_arr = vm.push_root(Value::from_object(arr));
            for v in vals {
                let sv = alloc_str_fast(vm, &v).inspect_err(|_| vm.pop_roots(r_arr))?;
                let _ = array_push(vm, vm.root_at(r_arr).as_ptr().unwrap(), sv);
            }
            let out = vm.root_at(r_arr);
            vm.pop_roots(r_arr);
            Ok(out)
        }
        OP_USP_HAS => {
            let Some(raw_v) = read_hidden_str_val(vm, this_val, USP_DATA_KEY) else {
                return Err(
                    vm.make_type_error("URLSearchParams method called on incompatible receiver")
                );
            };
            let arg0 = args.first().copied().unwrap_or(Value::UNDEFINED);
            let arg1 = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            if arg0.is_string() && (arg1.is_undefined() || arg1.is_string()) {
                let raw = borrow_js_str(vm, raw_v);
                if raw.is_empty() {
                    return Ok(Value::FALSE);
                }
                let k = borrow_js_str(vm, arg0);
                let k_enc = form_urlencode_cow(&k);
                let v_cow = (!arg1.is_undefined()).then(|| borrow_js_str(vm, arg1));
                let v_enc = v_cow.as_deref().map(form_urlencode_cow);
                let hit = raw.split('&').any(|part| {
                    let (kr, vr) = match part.find('=') {
                        Some(i) => (&part[..i], &part[i + 1..]),
                        None => (part, ""),
                    };
                    kr == k_enc.as_ref() && v_enc.as_deref().is_none_or(|ve| vr == ve)
                });
                return Ok(Value::from_bool(hit));
            }
            let r_this = vm.push_root(this_val);
            let r_v = vm.push_root(arg1);
            let k = ibex_vm::coerce::to_string_val(vm, arg0)
                .inspect_err(|_| vm.pop_roots(r_this))?;
            let v_opt = if vm.root_at(r_v).is_undefined() {
                None
            } else {
                Some(
                    ibex_vm::coerce::to_string_val(vm, vm.root_at(r_v))
                        .inspect_err(|_| vm.pop_roots(r_this))?,
                )
            };
            let hit = {
                let live_raw = read_hidden_str_val(vm, vm.root_at(r_this), USP_DATA_KEY).unwrap();
                let raw = borrow_js_str(vm, live_raw);
                if raw.is_empty() {
                    false
                } else {
                    let k_enc = form_urlencode_cow(&k);
                    let v_enc = v_opt.as_deref().map(form_urlencode_cow);
                    raw.split('&').any(|part| {
                        let (kr, vr) = match part.find('=') {
                            Some(i) => (&part[..i], &part[i + 1..]),
                            None => (part, ""),
                        };
                        kr == k_enc.as_ref() && v_enc.as_deref().is_none_or(|ve| vr == ve)
                    })
                }
            };
            vm.pop_roots(r_this);
            Ok(Value::from_bool(hit))
        }
        OP_USP_SET => {
            if read_hidden_str_val(vm, this_val, USP_DATA_KEY).is_none() {
                return Err(
                    vm.make_type_error("URLSearchParams method called on incompatible receiver")
                );
            }
            let r_this = vm.push_root(this_val);
            let r_v = vm.push_root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
            let k = ibex_vm::coerce::to_string_val(
                vm,
                args.first().copied().unwrap_or(Value::UNDEFINED),
            )
            .inspect_err(|_| vm.pop_roots(r_this))?;
            let v = ibex_vm::coerce::to_string_val(vm, vm.root_at(r_v))
                .inspect_err(|_| vm.pop_roots(r_this))?;
            let next_ser = {
                let raw_v = read_hidden_str_val(vm, vm.root_at(r_this), USP_DATA_KEY).unwrap();
                let raw = borrow_js_str(vm, raw_v);
                let k_enc = form_urlencode_cow(&k);
                let mut found = false;
                let mut out = String::with_capacity(raw.len() + k_enc.len() + v.len() + 4);
                for part in raw.split('&') {
                    if part.is_empty() {
                        continue;
                    }
                    let kr = match part.find('=') {
                        Some(i) => &part[..i],
                        None => part,
                    };
                    if kr == k_enc.as_ref() {
                        if !found {
                            if !out.is_empty() {
                                out.push('&');
                            }
                            out.push_str(&k_enc);
                            out.push('=');
                            form_urlencode_into(&mut out, &v);
                            found = true;
                        }
                    } else {
                        if !out.is_empty() {
                            out.push('&');
                        }
                        out.push_str(part);
                    }
                }
                if !found {
                    if !out.is_empty() {
                        out.push('&');
                    }
                    out.push_str(&k_enc);
                    out.push('=');
                    form_urlencode_into(&mut out, &v);
                }
                out
            };
            let res = write_usp_serialized(vm, r_this, &next_ser);
            vm.pop_roots(r_this);
            res?;
            Ok(Value::UNDEFINED)
        }
        OP_USP_SORT => {
            let mut pairs = read_usp_pairs(vm, this_val)?;
            let r_this = vm.push_root(this_val);
            // Stable UTF-16 code-unit sort per WHATWG URL spec
            pairs.sort_by(|a, b| a.0.encode_utf16().cmp(b.0.encode_utf16()));
            let res = write_usp_pairs(vm, r_this, &pairs);
            vm.pop_roots(r_this);
            res?;
            Ok(Value::UNDEFINED)
        }
        OP_USP_TO_STRING => read_hidden_str_val(vm, this_val, USP_DATA_KEY).ok_or_else(|| {
            vm.make_type_error("URLSearchParams method called on incompatible receiver")
        }),
        OP_USP_SIZE => {
            let Some(raw_v) = read_hidden_str_val(vm, this_val, USP_DATA_KEY) else {
                return Err(
                    vm.make_type_error("URLSearchParams method called on incompatible receiver")
                );
            };
            let raw = borrow_js_str(vm, raw_v);
            let count = if raw.is_empty() {
                0usize
            } else {
                raw.bytes().filter(|&b| b == b'&').count() + 1
            };
            Ok(Value::from_f64(count as f64))
        }
        OP_USP_ENTRIES => make_usp_iterator(vm, this_val, 0, mod_id),
        OP_USP_KEYS => make_usp_iterator(vm, this_val, 1, mod_id),
        OP_USP_VALUES => make_usp_iterator(vm, this_val, 2, mod_id),
        OP_USP_FOR_EACH => {
            let cb = args.first().copied().unwrap_or(Value::UNDEFINED);
            if !ibex_vm::proxy::is_callable(vm, cb) {
                return Err(vm.make_type_error("URLSearchParams.forEach callback is not a function"));
            }
            let this_arg = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            let pairs = read_usp_pairs(vm, this_val)?;
            let saved = vm.push_root(this_val);
            let r_cb = vm.push_root(cb);
            let r_ta = vm.push_root(this_arg);
            for (k, v) in pairs {
                let vs = vm.alloc_str(&v).map_err(|_| {
                    vm.pop_roots(saved);
                    vm.make_range_error("Out of memory")
                })?;
                let r_vs = vm.push_root(Value::from_string(vs));
                let ks = vm.alloc_str(&k).map_err(|_| {
                    vm.pop_roots(saved);
                    vm.make_range_error("Out of memory")
                })?;
                let vv = vm.root_at(r_vs);
                let cb_live = vm.root_at(r_cb);
                let ta_live = vm.root_at(r_ta);
                let self_live = vm.root_at(saved);
                vm.pop_roots(r_vs);
                vm.call_value(cb_live, ta_live, &[vv, Value::from_string(ks), self_live])
                    .inspect_err(|_| vm.pop_roots(saved))?;
            }
            vm.pop_roots(saved);
            Ok(Value::UNDEFINED)
        }
        OP_USP_ITER_NEXT => {
            let r_this = vm.push_root(this_val);
            let list_v = read_hidden_val(vm, this_val, ITER_LIST_KEY).unwrap_or(Value::UNDEFINED);
            let idx = read_hidden_val(vm, this_val, ITER_IDX_KEY)
                .and_then(|v| v.as_f64())
                .unwrap_or(0.0) as usize;
            let (val, done) = if let Some(lp) = list_v.as_ptr().filter(|_| list_v.is_object()) {
                let len = array_len(vm, lp);
                if idx < len {
                    let elem = array_get(vm, lp, idx);
                    let a_idx = vm.roots.atoms.intern_internal(ITER_IDX_KEY);
                    let _ = put_own_prop_unchecked(
                        vm,
                        vm.root_at(r_this).as_ptr().unwrap(),
                        a_idx,
                        Value::from_f64((idx + 1) as f64),
                    );
                    (elem, false)
                } else {
                    (Value::UNDEFINED, true)
                }
            } else {
                (Value::UNDEFINED, true)
            };
            let r_val = vm.push_root(val);
            let op = vm.roots.intrinsics.object_proto;
            let res = alloc_object_with_proto(vm, op, 4).map_err(|_| {
                vm.pop_roots(r_this);
                vm.make_range_error("Out of memory")
            })?;
            let r_res = vm.push_root(Value::from_object(res));
            let a_val = vm.roots.atoms.intern("value");
            let a_done = vm.roots.atoms.intern("done");
            let v_live = vm.root_at(r_val);
            let _ = put_own_prop_unchecked(vm, vm.root_at(r_res).as_ptr().unwrap(), a_val, v_live);
            let _ = put_own_prop_unchecked(
                vm,
                vm.root_at(r_res).as_ptr().unwrap(),
                a_done,
                Value::from_bool(done),
            );
            let out = vm.root_at(r_res);
            vm.pop_roots(r_this);
            Ok(out)
        }
        _ => Ok(Value::UNDEFINED),
    }
}

/// Returns `true` iff `ip` is a globally routable public unicast IP address (rejecting loopback,
/// RFC 1918 private networks, CGNAT `100.64.0.0/10`, link-local / cloud metadata `169.254.0.0/16`,
/// unspecified, broadcast, multicast, documentation, IPv6 ULA `fc00::/7`, IPv6 link-local
/// `fe80::/10`, and IPv4-mapped / NAT64 / 6to4 embeddings of non-public IPv4 addresses).
pub fn is_public_unicast_ip(ip: std::net::IpAddr) -> bool {
    match ip {
        std::net::IpAddr::V4(v4) => is_public_unicast_ipv4(v4),
        std::net::IpAddr::V6(v6) => {
            if let Some(mapped) = v6.to_ipv4_mapped() {
                return is_public_unicast_ipv4(mapped);
            }
            let segs = v6.segments();
            // Well-known NAT64 prefix 64:ff9b::/96 or local NAT64 64:ff9b:1::/48 -> check embedded IPv4.
            if segs[0] == 0x0064 && segs[1] == 0xff9b {
                let embedded = std::net::Ipv4Addr::new(
                    (segs[6] >> 8) as u8,
                    segs[6] as u8,
                    (segs[7] >> 8) as u8,
                    segs[7] as u8,
                );
                return is_public_unicast_ipv4(embedded);
            }
            // 6to4 2002::/16 embeds IPv4 in segments[1..=2].
            if segs[0] == 0x2002 {
                let embedded = std::net::Ipv4Addr::new(
                    (segs[1] >> 8) as u8,
                    segs[1] as u8,
                    (segs[2] >> 8) as u8,
                    segs[2] as u8,
                );
                return is_public_unicast_ipv4(embedded);
            }
            // Deprecated IPv4-compatible ::w.x.y.z (0:0:0:0:0:0:x:y) and IPv4-translated ::ffff:0:0/96
            if segs[0..6] == [0, 0, 0, 0, 0, 0] || segs[0..6] == [0, 0, 0, 0, 0xffff, 0] {
                return false;
            }
            // Unspecified, loopback, multicast, ULA (fc00::/7), link-local (fe80::/10),
            // site-local (fec0::/10), documentation (2001:db8::/32), Teredo (2001::/32),
            // discard-only (100::/64).
            if v6.is_unspecified()
                || v6.is_loopback()
                || v6.is_multicast()
                || (segs[0] & 0xfe00) == 0xfc00
                || (segs[0] & 0xffc0) == 0xfe80
                || (segs[0] & 0xffc0) == 0xfec0
                || (segs[0] == 0x2001 && (segs[1] == 0x0db8 || segs[1] == 0x0000))
                || (segs[0] == 0x0100 && segs[1] == 0 && segs[2] == 0 && segs[3] == 0)
            {
                return false;
            }
            true
        }
    }
}

fn is_public_unicast_ipv4(v4: std::net::Ipv4Addr) -> bool {
    let [a, b, c, _d] = v4.octets();
    if a == 0 // 0.0.0.0/8 unspecified / "this network"
        || a == 10 // 10.0.0.0/8 RFC 1918
        || (a == 100 && (64..=127).contains(&b)) // 100.64.0.0/10 CGNAT RFC 6598
        || a == 127 // 127.0.0.0/8 loopback
        || (a == 169 && b == 254) // 169.254.0.0/16 link-local & cloud metadata IMDS
        || (a == 172 && (16..=31).contains(&b)) // 172.16.0.0/12 RFC 1918
        || (a == 192 && b == 0 && c == 0) // 192.0.0.0/24 IETF protocol assignments
        || (a == 192 && b == 0 && c == 2) // 192.0.2.0/24 TEST-NET-1
        || (a == 192 && b == 168) // 192.168.0.0/16 RFC 1918
        || (a == 198 && (b == 18 || b == 19)) // 198.18.0.0/15 benchmarking
        || (a == 198 && b == 51 && c == 100) // 198.51.100.0/24 TEST-NET-2
        || (a == 203 && b == 0 && c == 113) // 203.0.113.0/24 TEST-NET-3
        || a >= 224 // 224.0.0.0/4 multicast + 240.0.0.0/4 reserved/broadcast
    {
        return false;
    }
    true
}

/// Validate a guest-supplied outbound URL (`fetch` / `WebSocket`) against common SSRF vectors:
/// - Restricts scheme to `http`, `https`, `ws`, or `wss`.
/// - Rejects empty hostnames, `localhost`, `*.localhost`, `*.local`, `*.internal`, `*.home.arpa`,
///   and cloud metadata hostnames (`metadata.google.internal`, `metadata.goog`).
/// - Parses canonical IPv4 and bracketed IPv6 literals and enforces [`is_public_unicast_ip`].
///
/// **Host note:** To also prevent DNS-rebinding attacks, outbound host connectors MUST validate
/// every DNS-resolved `SocketAddr::ip()` with [`is_public_unicast_ip`] immediately before connecting
/// (and on every HTTP redirect hop).
pub fn validate_ssrf_safe_url(url_str: &str) -> Result<ParsedUrl, String> {
    let parsed = ParsedUrl::parse(url_str, None).map_err(|e| format!("invalid URL: {e}"))?;
    if !matches!(parsed.scheme.as_str(), "http" | "https" | "ws" | "wss") {
        return Err(format!(
            "disallowed URL scheme '{}' (only http/https/ws/wss permitted)",
            parsed.scheme
        ));
    }
    if !parsed.username.is_empty() || !parsed.password.is_empty() {
        return Err("URL must not contain embedded userinfo credentials".to_owned());
    }
    let raw_host = parsed
        .host
        .as_deref()
        .filter(|h| !h.is_empty())
        .ok_or_else(|| "URL missing hostname".to_owned())?;
    let host_lc = raw_host.trim_end_matches('.').to_ascii_lowercase();
    if host_lc.is_empty() {
        return Err("URL has empty hostname".to_owned());
    }
    if host_lc == "localhost"
        || host_lc.ends_with(".localhost")
        || host_lc.ends_with(".local")
        || host_lc.ends_with(".internal")
        || host_lc.ends_with(".home.arpa")
        || host_lc == "metadata.goog"
        || host_lc.ends_with(".metadata.goog")
    {
        return Err(format!("disallowed internal/local hostname '{raw_host}'"));
    }
    if host_lc.starts_with('[') && host_lc.ends_with(']') {
        let inner = &host_lc[1..host_lc.len() - 1];
        let v6: std::net::Ipv6Addr = inner
            .parse()
            .map_err(|_| format!("invalid IPv6 literal '{raw_host}'"))?;
        if !is_public_unicast_ip(std::net::IpAddr::V6(v6)) {
            return Err(format!("disallowed non-public IPv6 address '{raw_host}'"));
        }
    } else if let Ok(v4) = host_lc.parse::<std::net::Ipv4Addr>()
        && !is_public_unicast_ip(std::net::IpAddr::V4(v4))
    {
        return Err(format!("disallowed non-public IPv4 address '{raw_host}'"));
    }
    Ok(parsed)
}
