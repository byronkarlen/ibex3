//! Tier 2 (`web-fetch`) Rust bridge delegating normative RFC 9110, MIME, multipart, URL-encoded,
//! and HTTP method/status codecs to `crates/ibex-web-data` (`LLP 0010`).
//!
//! @ref LLP 0010#layer-2-spec-closed-modular-opt-in-web-core-cratesibex-web-core — Tier 2 web-fetch Rust bridge

use crate::{WEB_SLOT_CORE, WEB_SLOT_FETCH, def_method, web_fetch_mod_id};
use ibex_heap::{
    ArrayBufferCell, CellHeader, CellKind, ElementsKind, TypedArrayCell, TypedArrayKind,
};
use ibex_value::{HeapPtr32, Value};
use ibex_vm::array::{alloc_array, array_get, array_len, array_push};
use ibex_vm::coerce::to_string_val;
use ibex_vm::json::json_parse_bytes;
use ibex_vm::object::{alloc_object_with_proto, get_prop_by_atom};
use ibex_vm::string::string_parts;
use ibex_vm::typed_array::{
    alloc_array_buffer_from_box, alloc_typed_array_view, is_typed_array_detached,
    typed_array_effective_byte_len,
};
use ibex_vm::{Vm, VmError};
use ibex_web_data::{
    Blob, File, FormData, FormValue, HttpMethod, HttpRequest, HttpResponse, RedirectMode,
    SharedBytes, WebDataError, WebErrorKind, decode_multipart, decode_urlencoded,
    is_null_body_status, is_tchar, normalize_header_value, normalize_line_endings,
    normalize_mime_type, validate_header_name, validate_status_text,
};

use std::collections::HashSet;
use std::sync::{Arc, Mutex};

const OP_VALIDATE_HEADER_NAME: u16 = 100;
const OP_NORMALIZE_HEADER_VALUE: u16 = 101;
const OP_NORMALIZE_MIME_TYPE: u16 = 102;
const OP_NORMALIZE_LINE_ENDINGS: u16 = 103;
const OP_ENCODE_MULTIPART: u16 = 104;
const OP_DECODE_MULTIPART: u16 = 105;
const OP_DECODE_URLENCODED: u16 = 106;
const OP_PARSE_HTTP_METHOD: u16 = 107;
const OP_VALIDATE_STATUS_TEXT: u16 = 108;
const OP_IS_NULL_BODY_STATUS: u16 = 109;
const OP_STREAM_PULL: u16 = 110;
const OP_STREAM_CANCEL: u16 = 111;
const OP_PARSE_JSON_UTF8: u16 = 112;

const HTTP_STREAM_EXT_SLOT: usize = 1;

/// Host-supplied streaming HTTP response body actions invoked synchronously on the session thread
/// when JS pulls from or cancels a streamed `Response.body` (`PR #3219` / `LLP 0010`).
pub trait HttpStreamHostActions: Send + 'static {
    fn on_pull(&mut self, stream_id: u64, max_bytes: usize);
    fn on_cancel(&mut self, stream_id: u64, reason: String);
}

#[derive(Default)]
struct NoopHttpStreamActions;
impl HttpStreamHostActions for NoopHttpStreamActions {
    fn on_pull(&mut self, _id: u64, _max_bytes: usize) {}
    fn on_cancel(&mut self, _id: u64, _reason: String) {}
}

struct HttpStreamHostState {
    actions: Box<dyn HttpStreamHostActions>,
    open_ids: HashSet<u64>,
}

fn stream_state(vm: &Vm) -> Option<Arc<Mutex<HttpStreamHostState>>> {
    vm.abort_hooks
        .host_ext_slot(HTTP_STREAM_EXT_SLOT)
        .and_then(|a| a.downcast::<Mutex<HttpStreamHostState>>().ok())
}

/// Attach or replace the per-VM streaming HTTP body action sink.
pub fn set_http_stream_host(vm: &Vm, actions: Option<Box<dyn HttpStreamHostActions>>) {
    let sink: Box<dyn HttpStreamHostActions> =
        actions.unwrap_or_else(|| Box::new(NoopHttpStreamActions));
    let state: Arc<Mutex<HttpStreamHostState>> = Arc::new(Mutex::new(HttpStreamHostState {
        actions: sink,
        open_ids: HashSet::new(),
    }));
    vm.abort_hooks
        .set_host_ext_slot(HTTP_STREAM_EXT_SLOT, Some(state));
}

static WEB_FETCH_DATA_IBC: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/web_fetch_data.ibc"));
static WEB_STREAMS_IBC: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/web_streams.ibc"));
static WEB_FETCH_HTTP_IBC: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/web_fetch_http.ibc"));

fn web_data_err_to_js(vm: &mut Vm, err: WebDataError) -> Value {
    let msg = err.to_string();
    match err.kind() {
        WebErrorKind::TypeError => vm.make_type_error(&msg),
        WebErrorKind::RangeError => vm.make_range_error(&msg),
        WebErrorKind::SyntaxError => vm.make_syntax_error(&msg),
        WebErrorKind::InvalidAccessError => {
            crate::make_dom_exception(vm, &msg, "InvalidAccessError").unwrap_or_else(|e| e)
        }
    }
}

fn alloc_u8_array_from_box(vm: &mut Vm, data: Box<[u8]>) -> Result<Value, Value> {
    let len = data.len();
    let mut scope = vm.root_scope();
    let ab = alloc_array_buffer_from_box(scope.vm(), data)
        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
    let h_ab = scope.root(Value::from_object(ab));
    let ab_ptr = scope.get_ptr(h_ab);
    let ta = alloc_typed_array_view(scope.vm(), TypedArrayKind::Uint8, ab_ptr, 0, len)
        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
    Ok(Value::from_object(ta))
}

fn alloc_u8_array(vm: &mut Vm, bytes: &[u8]) -> Result<Value, Value> {
    alloc_u8_array_from_box(vm, bytes.to_vec().into_boxed_slice())
}

/// Zero-copy borrow of the underlying byte slice of a non-detached `TypedArray` or `ArrayBuffer`.
fn borrow_u8_bytes(vm: &Vm, val: Value) -> Option<&[u8]> {
    let ptr = val.as_ptr().filter(|_| val.is_object())?;
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::TypedArray) => {
            let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
            if is_typed_array_detached(vm, ta) {
                return None;
            }
            let byte_len = typed_array_effective_byte_len(vm, ta);
            unsafe {
                vm.heap.ept.resolve_subslice(
                    ta.ept_handle,
                    ibex_heap::EPT_KIND_BUFFER,
                    ta.byte_offset as usize,
                    byte_len,
                )
            }
        }
        Some(CellKind::ArrayBuffer) => {
            let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
            unsafe {
                vm.heap.ept.resolve_subslice(
                    ab.ept_handle,
                    ibex_heap::EPT_KIND_BUFFER,
                    0,
                    ab.header.extra as usize,
                )
            }
        }
        _ => None,
    }
}

#[inline]
fn alloc_ascii_or_str(vm: &mut Vm, s: &str) -> Result<HeapPtr32, VmError> {
    if s.is_ascii() {
        vm.alloc_ascii(s.as_bytes()).map_err(|_| VmError::OutOfMemory)
    } else {
        vm.alloc_str(s).map_err(|_| VmError::OutOfMemory)
    }
}

fn alloc_trusted_header_pairs(vm: &mut Vm, raw_hdrs: &[(String, String)]) -> Result<Value, VmError> {
    let mut scope = vm.root_scope();
    let hdr_arr = alloc_array(scope.vm(), raw_hdrs.len(), ElementsKind::PackedValues)
        .map_err(|_| VmError::OutOfMemory)?;
    let h_hdrs = scope.root(Value::from_object(hdr_arr));
    for (k, v) in raw_hdrs {
        let pair = alloc_array(scope.vm(), 2, ElementsKind::PackedValues)
            .map_err(|_| VmError::OutOfMemory)?;
        let h_pair = scope.root(Value::from_object(pair));
        let ks = alloc_ascii_or_str(scope.vm(), k)?;
        let pp = scope.get_ptr(h_pair);
        let _ = array_push(scope.vm(), pp, Value::from_string(ks));
        let vs = alloc_ascii_or_str(scope.vm(), v)?;
        let pp = scope.get_ptr(h_pair);
        let _ = array_push(scope.vm(), pp, Value::from_string(vs));
        let pv = scope.get(h_pair);
        let hp = scope.get_ptr(h_hdrs);
        let _ = array_push(scope.vm(), hp, pv);
    }
    Ok(scope.get(h_hdrs))
}

fn form_data_to_js_entries(vm: &mut Vm, fd: &FormData) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let out = alloc_array(scope.vm(), fd.entries().len(), ElementsKind::PackedValues)
        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
    let h_out = scope.root(Value::from_object(out));
    for (name, val) in fd.entries() {
        let row = alloc_array(scope.vm(), 5, ElementsKind::PackedValues)
            .map_err(|_| scope.vm().make_range_error("out of memory"))?;
        let h_row = scope.root(Value::from_object(row));
        let k_s = scope
            .vm()
            .alloc_str(name)
            .map_err(|_| scope.vm().make_range_error("out of memory"))?;
        let row_p = scope.get_ptr(h_row);
        let _ = array_push(scope.vm(), row_p, Value::from_string(k_s));
        match val {
            FormValue::Text(t) => {
                let row_p = scope.get_ptr(h_row);
                let _ = array_push(scope.vm(), row_p, Value::FALSE);
                let t_s = scope
                    .vm()
                    .alloc_str(t)
                    .map_err(|_| scope.vm().make_range_error("out of memory"))?;
                let row_p = scope.get_ptr(h_row);
                let _ = array_push(scope.vm(), row_p, Value::from_string(t_s));
            }
            FormValue::File(f) => {
                let row_p = scope.get_ptr(h_row);
                let _ = array_push(scope.vm(), row_p, Value::TRUE);
                let fn_s = scope
                    .vm()
                    .alloc_str(f.name())
                    .map_err(|_| scope.vm().make_range_error("out of memory"))?;
                let row_p = scope.get_ptr(h_row);
                let _ = array_push(scope.vm(), row_p, Value::from_string(fn_s));
                let ct_s = scope
                    .vm()
                    .alloc_str(f.content_type())
                    .map_err(|_| scope.vm().make_range_error("out of memory"))?;
                let row_p = scope.get_ptr(h_row);
                let _ = array_push(scope.vm(), row_p, Value::from_string(ct_s));
                let u8_v = alloc_u8_array(scope.vm(), f.blob().bytes().as_slice())?;
                let h_u8 = scope.root(u8_v);
                let row_p = scope.get_ptr(h_row);
                let u8_live = scope.get(h_u8);
                let _ = array_push(scope.vm(), row_p, u8_live);
            }
        }
        let out_p = scope.get_ptr(h_out);
        let row_v = scope.get(h_row);
        let _ = array_push(scope.vm(), out_p, row_v);
    }
    Ok(scope.get(h_out))
}

pub(crate) fn dispatch(vm: &mut Vm, _this: Value, args: &[Value], op: u16) -> Result<Value, Value> {
    let arg = |i: usize| args.get(i).copied().unwrap_or(Value::UNDEFINED);
    match op {
        OP_VALIDATE_HEADER_NAME => {
            let v = arg(0);
            if v.is_string() {
                let ptr = v.as_ptr().unwrap();
                let (raw, is_tb, _, _) = unsafe { string_parts(&vm.heap, ptr) };
                if !is_tb {
                    if raw.is_empty() {
                        return Err(web_data_err_to_js(
                            vm,
                            WebDataError::InvalidHeaderName(String::new()),
                        ));
                    }
                    let mut valid = true;
                    let mut has_upper = false;
                    for &b in raw {
                        if !is_tchar(b) {
                            valid = false;
                            break;
                        }
                        if b.is_ascii_uppercase() {
                            has_upper = true;
                        }
                    }
                    if valid {
                        if !has_upper {
                            return Ok(v);
                        }
                        if raw.len() <= 128 {
                            let mut buf = [0u8; 128];
                            let n = raw.len();
                            for (dst, &b) in buf[..n].iter_mut().zip(raw.iter()) {
                                *dst = b.to_ascii_lowercase();
                            }
                            let p = vm
                                .alloc_ascii(&buf[..n])
                                .map_err(|_| vm.make_range_error("out of memory"))?;
                            return Ok(Value::from_string(p));
                        }
                        let lower: Vec<u8> = raw.iter().map(|b| b.to_ascii_lowercase()).collect();
                        let p = vm
                            .alloc_ascii(&lower)
                            .map_err(|_| vm.make_range_error("out of memory"))?;
                        return Ok(Value::from_string(p));
                    }
                }
            }
            let s = to_string_val(vm, v)?;
            let normalized = validate_header_name(&s).map_err(|e| web_data_err_to_js(vm, e))?;
            let p = vm
                .alloc_ascii(normalized.as_bytes())
                .map_err(|_| vm.make_range_error("out of memory"))?;
            Ok(Value::from_string(p))
        }
        OP_NORMALIZE_HEADER_VALUE => {
            let v = arg(0);
            if v.is_string() {
                let ptr = v.as_ptr().unwrap();
                let (raw, is_tb, _, _) = unsafe { string_parts(&vm.heap, ptr) };
                if !is_tb {
                    let is_ws = |b: u8| matches!(b, b'\t' | b'\n' | b'\r' | b' ');
                    let mut start = 0usize;
                    let mut end = raw.len();
                    while start < end && is_ws(raw[start]) {
                        start += 1;
                    }
                    while end > start && is_ws(raw[end - 1]) {
                        end -= 1;
                    }
                    let trimmed = &raw[start..end];
                    if trimmed.iter().any(|&b| matches!(b, 0x00 | b'\n' | b'\r')) {
                        return Err(web_data_err_to_js(
                            vm,
                            WebDataError::InvalidHeaderValue(
                                "value contains NUL or interior CR/LF byte".to_owned(),
                            ),
                        ));
                    }
                    if start == 0 && end == raw.len() {
                        return Ok(v);
                    }
                    if trimmed.is_ascii() {
                        let copy = trimmed.to_vec();
                        let p = vm
                            .alloc_ascii(&copy)
                            .map_err(|_| vm.make_range_error("out of memory"))?;
                        return Ok(Value::from_string(p));
                    }
                }
            }
            let s = to_string_val(vm, v)?;
            let normalized = normalize_header_value(&s).map_err(|e| web_data_err_to_js(vm, e))?;
            let p = vm
                .alloc_str(&normalized)
                .map_err(|_| vm.make_range_error("out of memory"))?;
            Ok(Value::from_string(p))
        }
        OP_NORMALIZE_MIME_TYPE => {
            let v = arg(0);
            if v.is_string() {
                let ptr = v.as_ptr().unwrap();
                let (raw, is_tb, _, _) = unsafe { string_parts(&vm.heap, ptr) };
                if !is_tb {
                    let mut valid = true;
                    let mut has_upper = false;
                    for &b in raw {
                        if !(0x20..=0x7E).contains(&b) {
                            valid = false;
                            break;
                        }
                        if b.is_ascii_uppercase() {
                            has_upper = true;
                        }
                    }
                    if !valid {
                        let p = vm
                            .alloc_ascii(b"")
                            .map_err(|_| vm.make_range_error("out of memory"))?;
                        return Ok(Value::from_string(p));
                    }
                    if !has_upper {
                        return Ok(v);
                    }
                    if raw.len() <= 128 {
                        let mut buf = [0u8; 128];
                        let n = raw.len();
                        for (dst, &b) in buf[..n].iter_mut().zip(raw.iter()) {
                            *dst = b.to_ascii_lowercase();
                        }
                        let p = vm
                            .alloc_ascii(&buf[..n])
                            .map_err(|_| vm.make_range_error("out of memory"))?;
                        return Ok(Value::from_string(p));
                    }
                    let lower: Vec<u8> = raw.iter().map(|b| b.to_ascii_lowercase()).collect();
                    let p = vm
                        .alloc_ascii(&lower)
                        .map_err(|_| vm.make_range_error("out of memory"))?;
                    return Ok(Value::from_string(p));
                }
            }
            let s = to_string_val(vm, v)?;
            let out = normalize_mime_type(&s);
            let p = vm
                .alloc_ascii(out.as_bytes())
                .map_err(|_| vm.make_range_error("out of memory"))?;
            Ok(Value::from_string(p))
        }
        OP_NORMALIZE_LINE_ENDINGS => {
            let s = to_string_val(vm, arg(0))?;
            let native = arg(1).as_bool().unwrap_or(false);
            let out = normalize_line_endings(&s, native);
            let p = vm
                .alloc_str(&out)
                .map_err(|_| vm.make_range_error("out of memory"))?;
            Ok(Value::from_string(p))
        }
        OP_ENCODE_MULTIPART => {
            let arr_v = arg(0);
            let Some(arr_ptr) = arr_v.as_ptr().filter(|_| arr_v.is_object()) else {
                return Err(vm.make_type_error("encodeMultipart expects entries array"));
            };
            let mut scope = vm.root_scope();
            let h_arr = scope.root(arr_v);
            let n = array_len(scope.vm_ref(), arr_ptr);
            let mut fd = FormData::new();
            let now_ms = scope.vm_ref().now_ms();
            for i in 0..n {
                let row_v = array_get(scope.vm_ref(), scope.get_ptr(h_arr), i);
                let Some(row_ptr) = row_v.as_ptr().filter(|_| row_v.is_object()) else {
                    continue;
                };
                let h_row = scope.root(row_v);
                let name_v = array_get(scope.vm_ref(), row_ptr, 0);
                let name = to_string_val(scope.vm(), name_v)?;
                let is_file = array_get(scope.vm_ref(), scope.get_ptr(h_row), 1)
                    .as_bool()
                    .unwrap_or(false);
                if is_file {
                    let fn_v = array_get(scope.vm_ref(), scope.get_ptr(h_row), 2);
                    let fname = to_string_val(scope.vm(), fn_v)?;
                    let ct_v = array_get(scope.vm_ref(), scope.get_ptr(h_row), 3);
                    let ctype = to_string_val(scope.vm(), ct_v)?;
                    let bytes_v = array_get(scope.vm_ref(), scope.get_ptr(h_row), 4);
                    let shared = borrow_u8_bytes(scope.vm_ref(), bytes_v)
                        .map(SharedBytes::from_slice)
                        .unwrap_or_else(SharedBytes::empty);
                    let blob = Blob::new(shared, &ctype);
                    fd.append_file(name, File::new(blob, fname, now_ms));
                } else {
                    let t_v = array_get(scope.vm_ref(), scope.get_ptr(h_row), 2);
                    let text = to_string_val(scope.vm(), t_v)?;
                    fd.append_text(name, text);
                }
            }
            let mut rnd = [0u8; 16];
            scope
                .vm()
                .host_crypto_random_bytes(&mut rnd)
                .map_err(|msg| scope.vm().make_type_error(&msg))?;
            let mut boundary = String::with_capacity(48);
            boundary.push_str("----IbexFormBoundary");
            for b in rnd {
                use core::fmt::Write;
                let _ = write!(&mut boundary, "{b:02x}");
            }
            let (ct, body) = fd.encode_multipart(&boundary);
            let res = alloc_array(scope.vm(), 2, ElementsKind::PackedValues)
                .map_err(|_| scope.vm().make_range_error("out of memory"))?;
            let h_res = scope.root(Value::from_object(res));
            let ct_s = scope
                .vm()
                .alloc_str(&ct)
                .map_err(|_| scope.vm().make_range_error("out of memory"))?;
            let res_p = scope.get_ptr(h_res);
            let _ = array_push(scope.vm(), res_p, Value::from_string(ct_s));
            let u8_v = alloc_u8_array(scope.vm(), body.as_slice())?;
            let h_u8 = scope.root(u8_v);
            let u8_live = scope.get(h_u8);
            let res_p = scope.get_ptr(h_res);
            let _ = array_push(scope.vm(), res_p, u8_live);
            Ok(scope.get(h_res))
        }
        OP_DECODE_MULTIPART => {
            let mut scope = vm.root_scope();
            let h_b = scope.root(arg(1));
            let ct = to_string_val(scope.vm(), arg(0))?;
            let now_ms = scope.vm_ref().now_ms();
            let b_val = scope.get(h_b);
            let fd = {
                let bytes = borrow_u8_bytes(scope.vm_ref(), b_val).unwrap_or(&[]);
                decode_multipart(&ct, bytes, now_ms)
            }
            .map_err(|e| web_data_err_to_js(scope.vm(), e))?;
            form_data_to_js_entries(scope.vm(), &fd)
        }
        OP_DECODE_URLENCODED => {
            let fd = {
                let bytes = borrow_u8_bytes(vm, arg(0)).unwrap_or(&[]);
                decode_urlencoded(bytes)
            };
            form_data_to_js_entries(vm, &fd)
        }
        OP_PARSE_HTTP_METHOD => {
            let s = to_string_val(vm, arg(0))?;
            let m = HttpMethod::parse(&s).map_err(|e| web_data_err_to_js(vm, e))?;
            let p = vm
                .alloc_str(m.as_str())
                .map_err(|_| vm.make_range_error("out of memory"))?;
            Ok(Value::from_string(p))
        }
        OP_VALIDATE_STATUS_TEXT => {
            let s = to_string_val(vm, arg(0))?;
            let _ = validate_status_text(&s).map_err(|e| web_data_err_to_js(vm, e))?;
            Ok(Value::UNDEFINED)
        }
        OP_IS_NULL_BODY_STATUS => {
            let st = arg(0).as_f64().unwrap_or(0.0) as u16;
            Ok(Value::from_bool(is_null_body_status(st)))
        }
        OP_STREAM_PULL => {
            let id = arg(0).as_f64().unwrap_or(0.0) as u64;
            let max_bytes = arg(1).as_f64().unwrap_or(16384.0).max(1.0) as usize;
            if let Some(st) = stream_state(vm) {
                st.lock().unwrap().actions.on_pull(id, max_bytes);
            }
            Ok(Value::UNDEFINED)
        }
        OP_STREAM_CANCEL => {
            let id = arg(0).as_f64().unwrap_or(0.0) as u64;
            let reason = to_string_val(vm, arg(1))?;
            if let Some(st) = stream_state(vm) {
                let mut g = st.lock().unwrap();
                if g.open_ids.remove(&id) {
                    vm.abort_hooks.dec_live_resources();
                }
                g.actions.on_cancel(id, reason);
            }
            Ok(Value::UNDEFINED)
        }
        OP_PARSE_JSON_UTF8 => {
            let mut scope = vm.root_scope();
            let h_buf = scope.root(arg(0));
            let prep = {
                let Some(raw) = borrow_u8_bytes(scope.vm_ref(), scope.get(h_buf)) else {
                    return Err(scope.vm().make_type_error(
                        "parseJsonUtf8 expects a non-detached TypedArray or ArrayBuffer",
                    ));
                };
                // WHATWG Fetch JSON parsing strips a single leading UTF-8 BOM (EF BB BF).
                let stripped = raw.strip_prefix(&[0xEF, 0xBB, 0xBF]).unwrap_or(raw);
                if core::str::from_utf8(stripped).is_ok() {
                    Ok((stripped.as_ptr(), stripped.len(), None))
                } else {
                    // Invalid UTF-8 bytes inside JSON strings map to U+FFFD per WHATWG UTF-8 decode.
                    crate::text_codec::decode_utf8_whatwg(stripped, false, true)
                        .map(|cow| (core::ptr::null(), 0usize, Some(cow.into_owned())))
                }
            };
            match prep {
                Ok((ptr, len, None)) => {
                    // SAFETY: `h_buf` roots the `TypedArray`/`ArrayBuffer` for the duration of the
                    // parse, pinning its external `Box<[u8]>` backing store against GC collection,
                    // and `json_parse_bytes` executes zero JS callbacks (cannot detach or mutate it).
                    let pinned = unsafe { core::slice::from_raw_parts(ptr, len) };
                    json_parse_bytes(scope.vm(), pinned)
                }
                Ok((_, _, Some(decoded))) => json_parse_bytes(scope.vm(), decoded.as_bytes()),
                Err(()) => Err(scope.vm().make_syntax_error("JSON.parse: invalid UTF-8")),
            }
        }
        _ => Ok(Value::UNDEFINED),
    }
}

/// Install Tier 2 (`PROFILE_WEB_FETCH`) globals onto `vm`: `Headers`, `Blob`, `File`, `FormData`,
/// WHATWG `Streams` (`ReadableStream`, `WritableStream`, `TransformStream`, default + BYOB
/// readers, queuing strategies), `Request`, and `Response`.
///
/// Automatically ensures Tier 1 (`core`) is installed first if not already present.
pub fn install_web_fetch(vm: &mut Vm) -> Result<(), VmError> {
    if vm.web_slot(WEB_SLOT_CORE).is_undefined() {
        crate::install(vm)?;
    }
    let mod_id = web_fetch_mod_id(vm);
    let bridge =
        alloc_object_with_proto(vm, HeapPtr32::NULL, 14).map_err(|_| VmError::OutOfMemory)?;
    let r_b = vm.push_root(Value::from_object(bridge));
    for (name, op) in [
        ("validateHeaderName", OP_VALIDATE_HEADER_NAME),
        ("normalizeHeaderValue", OP_NORMALIZE_HEADER_VALUE),
        ("normalizeMimeType", OP_NORMALIZE_MIME_TYPE),
        ("normalizeLineEndings", OP_NORMALIZE_LINE_ENDINGS),
        ("encodeMultipart", OP_ENCODE_MULTIPART),
        ("decodeMultipart", OP_DECODE_MULTIPART),
        ("decodeUrlencoded", OP_DECODE_URLENCODED),
        ("parseHttpMethod", OP_PARSE_HTTP_METHOD),
        ("validateStatusText", OP_VALIDATE_STATUS_TEXT),
        ("isNullBodyStatus", OP_IS_NULL_BODY_STATUS),
        ("streamPull", OP_STREAM_PULL),
        ("streamCancel", OP_STREAM_CANCEL),
        ("parseJsonUtf8", OP_PARSE_JSON_UTF8),
    ] {
        def_method(vm, vm.root_at(r_b).as_ptr().unwrap(), name, mod_id, op)?;
    }
    // 1. Streams tier (provides ReadableStream / WritableStream / TransformStream + byte stream helper)
    let ns_st = vm
        .run_module(WEB_STREAMS_IBC.to_vec())
        .inspect_err(|_| vm.pop_roots(r_b))?;
    let r_ns_st = vm.push_root(ns_st);
    let a_init = vm.roots.atoms.intern("init");
    let init_st = get_prop_by_atom(vm, vm.root_at(r_ns_st), a_init);
    let b_live = vm.root_at(r_b);
    let streams_internal = vm
        .call_value(init_st, Value::UNDEFINED, &[b_live])
        .map_err(|e| {
            let msg = vm.format_value(e);
            vm.pop_roots(r_b);
            VmError::Thrown(msg)
        })?;
    let r_st = vm.push_root(streams_internal);

    // 2. Data tier (Headers, Blob, File, FormData)
    let ns_data = vm
        .run_module(WEB_FETCH_DATA_IBC.to_vec())
        .inspect_err(|_| vm.pop_roots(r_b))?;
    let r_nd = vm.push_root(ns_data);
    let init_data = get_prop_by_atom(vm, vm.root_at(r_nd), a_init);
    let b_live = vm.root_at(r_b);
    let st_live = vm.root_at(r_st);
    let data_internal = vm
        .call_value(init_data, Value::UNDEFINED, &[b_live, st_live])
        .map_err(|e| {
            let msg = vm.format_value(e);
            vm.pop_roots(r_b);
            VmError::Thrown(msg)
        })?;
    let r_di = vm.push_root(data_internal);
    // Install `Headers` from Rust so it cleanly upgrades `ibex-vm/web-apis`'s lightweight
    // `Headers` even when workspace feature unification enables `web-apis` under lockdown.
    let a_headers = vm.roots.atoms.intern("Headers");
    let headers_ctor = get_prop_by_atom(vm, vm.root_at(r_di), a_headers);
    if headers_ctor.is_object() {
        vm.set_global("Headers", headers_ctor)
            .inspect_err(|_| vm.pop_roots(r_b))?;
    }

    // 3. HTTP tier (Request, Response)
    let ns_http = vm
        .run_module(WEB_FETCH_HTTP_IBC.to_vec())
        .inspect_err(|_| vm.pop_roots(r_b))?;
    let r_nh = vm.push_root(ns_http);
    let init_http = get_prop_by_atom(vm, vm.root_at(r_nh), a_init);
    let b_live = vm.root_at(r_b);
    let core_live = vm.web_slot(WEB_SLOT_CORE);
    let di_live = vm.root_at(r_di);
    let st_live = vm.root_at(r_st);
    let fetch_internal = vm
        .call_value(
            init_http,
            Value::UNDEFINED,
            &[b_live, core_live, di_live, st_live],
        )
        .map_err(|e| {
            let msg = vm.format_value(e);
            vm.pop_roots(r_b);
            VmError::Thrown(msg)
        })?;
    vm.pop_roots(r_b);

    vm.set_web_slot(WEB_SLOT_FETCH, fetch_internal);
    vm.sync_state_from_heap();
    Ok(())
}

/// Construct an immutable JS `Headers` instance from Rust `(name, value)` pairs.
pub fn make_immutable_headers(vm: &mut Vm, pairs: &[(String, String)]) -> Result<Value, VmError> {
    let slot = vm.web_slot(WEB_SLOT_FETCH);
    if slot.is_undefined() {
        return Err(VmError::Internal(
            "install_web_fetch must be called before make_immutable_headers".into(),
        ));
    }
    let mut normalized = Vec::with_capacity(pairs.len());
    for (k, v) in pairs {
        let nk = validate_header_name(k).map_err(|e| VmError::Thrown(e.to_string()))?;
        let nv = normalize_header_value(v).map_err(|e| VmError::Thrown(e.to_string()))?;
        normalized.push((nk, nv));
    }
    let mut scope = vm.root_scope();
    let arr = alloc_trusted_header_pairs(scope.vm(), &normalized)?;
    let h_arr = scope.root(arr);
    let a_fn = scope.vm().roots.atoms.intern("headersMakeImmutableTrusted");
    let slot_v = scope.vm_ref().web_slot(WEB_SLOT_FETCH);
    let func = get_prop_by_atom(scope.vm(), slot_v, a_fn);
    let av = scope.get(h_arr);
    scope
        .vm()
        .call_value(func, Value::UNDEFINED, &[av])
        .map_err(|e| VmError::Thrown(scope.vm().format_value(e)))
}

/// Construct a full spec-compliant JS `Response` with `"immutable"` `Headers` and lazy
/// `ReadableStream` body from an `ibex_web_data::HttpResponse`.
pub fn make_fetch_response(vm: &mut Vm, resp: &HttpResponse) -> Result<Value, VmError> {
    let slot = vm.web_slot(WEB_SLOT_FETCH);
    if slot.is_undefined() {
        return Err(VmError::Internal(
            "install_web_fetch must be called before make_fetch_response".into(),
        ));
    }
    let mut scope = vm.root_scope();
    let st_s = alloc_ascii_or_str(scope.vm(), &resp.status_text)?;
    let h_st = scope.root(Value::from_string(st_s));
    let url_s = alloc_ascii_or_str(scope.vm(), &resp.url)?;
    let h_url = scope.root(Value::from_string(url_s));
    let hdr_arr = alloc_trusted_header_pairs(scope.vm(), resp.headers.raw_entries())?;
    let h_hdrs = scope.root(hdr_arr);
    let body_v = match &resp.body {
        Some(sb) => alloc_u8_array(scope.vm(), sb.as_slice()).map_err(|_| VmError::OutOfMemory)?,
        None => Value::NULL,
    };
    let h_body = scope.root(body_v);
    let type_s = scope
        .vm()
        .alloc_ascii(b"basic")
        .map_err(|_| VmError::OutOfMemory)?;
    let h_type = scope.root(Value::from_string(type_s));

    let a_fn = scope.vm().roots.atoms.intern("responseMakeInternal");
    let slot_v = scope.vm_ref().web_slot(WEB_SLOT_FETCH);
    let func = get_prop_by_atom(scope.vm(), slot_v, a_fn);
    let args = [
        Value::from_f64(resp.status as f64),
        scope.get(h_st),
        scope.get(h_url),
        Value::from_bool(resp.redirected),
        scope.get(h_hdrs),
        scope.get(h_body),
        scope.get(h_type),
    ];
    scope
        .vm()
        .call_value(func, Value::UNDEFINED, &args)
        .map_err(|e| VmError::Thrown(scope.vm().format_value(e)))
}

/// Construct a wire-level streaming JS `Response` as soon as response headers arrive (before EOF!).
///
/// The `Response.body` is a pull-driven byte `ReadableStream` wired to [`HttpStreamHostActions`];
/// chunk delivery, EOF, and errors are driven on the session thread via
/// [`http_stream_deliver_chunk`], [`http_stream_deliver_close`], and [`http_stream_deliver_error`].
pub fn make_streaming_fetch_response(
    vm: &mut Vm,
    stream_id: u64,
    head: &HttpResponse,
    signal: Option<Value>,
) -> Result<Value, VmError> {
    let slot = vm.web_slot(WEB_SLOT_FETCH);
    if slot.is_undefined() {
        return Err(VmError::Internal(
            "install_web_fetch must be called before make_streaming_fetch_response".into(),
        ));
    }
    if !is_null_body_status(head.status)
        && let Some(st) = stream_state(vm)
        && st.lock().unwrap().open_ids.insert(stream_id)
    {
        vm.abort_hooks.inc_live_resources();
    }
    let mut scope = vm.root_scope();
    let h_sig = signal.map(|s| scope.root(s));
    let st_s = alloc_ascii_or_str(scope.vm(), &head.status_text)?;
    let h_st = scope.root(Value::from_string(st_s));
    let url_s = alloc_ascii_or_str(scope.vm(), &head.url)?;
    let h_url = scope.root(Value::from_string(url_s));
    let hdr_arr = alloc_trusted_header_pairs(scope.vm(), head.headers.raw_entries())?;
    let h_hdrs = scope.root(hdr_arr);
    let type_s = scope
        .vm()
        .alloc_ascii(b"basic")
        .map_err(|_| VmError::OutOfMemory)?;
    let h_type = scope.root(Value::from_string(type_s));

    let a_fn = scope.vm().roots.atoms.intern("responseMakeStreaming");
    let slot_v = scope.vm_ref().web_slot(WEB_SLOT_FETCH);
    let func = get_prop_by_atom(scope.vm(), slot_v, a_fn);
    let sig_v = h_sig.map_or(Value::NULL, |h| scope.get(h));
    let args = [
        Value::from_f64(stream_id as f64),
        Value::from_f64(head.status as f64),
        scope.get(h_st),
        scope.get(h_url),
        Value::from_bool(head.redirected),
        scope.get(h_hdrs),
        scope.get(h_type),
        sig_v,
    ];
    scope
        .vm()
        .call_value(func, Value::UNDEFINED, &args)
        .map_err(|e| VmError::Thrown(scope.vm().format_value(e)))
}

/// Deliver an inbound body chunk to an open streaming `Response.body`.
pub fn http_stream_deliver_chunk(vm: &mut Vm, stream_id: u64, bytes: &[u8]) -> Result<(), VmError> {
    http_stream_deliver_chunk_owned(vm, stream_id, bytes.to_vec())
}

/// Deliver an owned inbound body chunk to an open streaming `Response.body` without an extra copy.
pub fn http_stream_deliver_chunk_owned(
    vm: &mut Vm,
    stream_id: u64,
    bytes: Vec<u8>,
) -> Result<(), VmError> {
    let slot = vm.web_slot(WEB_SLOT_FETCH);
    if slot.is_undefined() {
        return Err(VmError::Internal("web-fetch tier not installed".into()));
    }
    let mut scope = vm.root_scope();
    let u8_v = alloc_u8_array_from_box(scope.vm(), bytes.into_boxed_slice())
        .map_err(|_| VmError::OutOfMemory)?;
    let h_u8 = scope.root(u8_v);
    let a_fn = scope.vm().roots.atoms.intern("streamDeliverChunk");
    let slot_v = scope.vm_ref().web_slot(WEB_SLOT_FETCH);
    let func = get_prop_by_atom(scope.vm(), slot_v, a_fn);
    let args = [Value::from_f64(stream_id as f64), scope.get(h_u8)];
    scope
        .vm()
        .call_value(func, Value::UNDEFINED, &args)
        .map(|_| ())
        .map_err(|e| VmError::Thrown(scope.vm().format_value(e)))
}

/// Close an open streaming `Response.body` cleanly at EOF.
pub fn http_stream_deliver_close(vm: &mut Vm, stream_id: u64) -> Result<(), VmError> {
    if let Some(st) = stream_state(vm)
        && st.lock().unwrap().open_ids.remove(&stream_id)
    {
        vm.abort_hooks.dec_live_resources();
    }
    let slot = vm.web_slot(WEB_SLOT_FETCH);
    if slot.is_undefined() {
        return Ok(());
    }
    let a_fn = vm.roots.atoms.intern("streamDeliverClose");
    let func = get_prop_by_atom(vm, slot, a_fn);
    vm.call_value(func, Value::UNDEFINED, &[Value::from_f64(stream_id as f64)])
        .map(|_| ())
        .map_err(|e| VmError::Thrown(vm.format_value(e)))
}

/// Error an open streaming `Response.body` with a `Value` (or `DOMException` / `TypeError`).
pub fn http_stream_deliver_error(
    vm: &mut Vm,
    stream_id: u64,
    err_val: Value,
) -> Result<(), VmError> {
    if let Some(st) = stream_state(vm)
        && st.lock().unwrap().open_ids.remove(&stream_id)
    {
        vm.abort_hooks.dec_live_resources();
    }
    let slot = vm.web_slot(WEB_SLOT_FETCH);
    if slot.is_undefined() {
        return Ok(());
    }
    let mut scope = vm.root_scope();
    let h_err = scope.root(err_val);
    let a_fn = scope.vm().roots.atoms.intern("streamDeliverError");
    let slot_v = scope.vm_ref().web_slot(WEB_SLOT_FETCH);
    let func = get_prop_by_atom(scope.vm(), slot_v, a_fn);
    let args = [Value::from_f64(stream_id as f64), scope.get(h_err)];
    scope
        .vm()
        .call_value(func, Value::UNDEFINED, &args)
        .map(|_| ())
        .map_err(|e| VmError::Thrown(scope.vm().format_value(e)))
}

/// Extract an `ibex_web_data::HttpRequest` + optional `AbortSignal` from JS `fetch(input, init)` args.
pub fn extract_fetch_request(
    vm: &mut Vm,
    args: &[Value],
) -> Result<(HttpRequest, Option<Value>), Value> {
    let slot = vm.web_slot(WEB_SLOT_FETCH);
    if slot.is_undefined() {
        return Err(vm.make_type_error("web-fetch tier is not installed"));
    }
    let a_fn = vm.roots.atoms.intern("requestExtractSync");
    let func = get_prop_by_atom(vm, slot, a_fn);
    let a0 = args.first().copied().unwrap_or(Value::UNDEFINED);
    let a1 = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let info = vm.call_value(func, Value::UNDEFINED, &[a0, a1])?;

    let mut scope = vm.root_scope();
    let h_info = scope.root(info);
    let a_method = scope.vm().roots.atoms.intern("method");
    let a_url = scope.vm().roots.atoms.intern("url");
    let a_headers = scope.vm().roots.atoms.intern("headers");
    let a_body = scope.vm().roots.atoms.intern("body");
    let a_redirect = scope.vm().roots.atoms.intern("redirect");
    let a_signal = scope.vm().roots.atoms.intern("signal");

    let info_v = scope.get(h_info);
    let method_v = get_prop_by_atom(scope.vm(), info_v, a_method);
    let method_s = to_string_val(scope.vm(), method_v)?;
    let info_v = scope.get(h_info);
    let url_v = get_prop_by_atom(scope.vm(), info_v, a_url);
    let url_s = to_string_val(scope.vm(), url_v)?;
    let info_v = scope.get(h_info);
    let redirect_v = get_prop_by_atom(scope.vm(), info_v, a_redirect);
    let redirect_s = to_string_val(scope.vm(), redirect_v)?;
    let redirect = match redirect_s.as_str() {
        "error" => RedirectMode::Error,
        "manual" => RedirectMode::Manual,
        _ => RedirectMode::Follow,
    };

    let method = HttpMethod::parse(&method_s).map_err(|e| web_data_err_to_js(scope.vm(), e))?;
    let mut req = HttpRequest::request(method, url_s);
    req.redirect = redirect;

    let info_v = scope.get(h_info);
    let hdrs_v = get_prop_by_atom(scope.vm(), info_v, a_headers);
    if let Some(hdrs_ptr) = hdrs_v.as_ptr().filter(|_| hdrs_v.is_object()) {
        let h_hdrs = scope.root(hdrs_v);
        let n = array_len(scope.vm_ref(), hdrs_ptr);
        for i in 0..n {
            let p_v = array_get(scope.vm_ref(), scope.get_ptr(h_hdrs), i);
            let Some(p_ptr) = p_v.as_ptr().filter(|_| p_v.is_object()) else {
                continue;
            };
            let h_p = scope.root(p_v);
            let k_v = array_get(scope.vm_ref(), p_ptr, 0);
            let k = to_string_val(scope.vm(), k_v)?;
            let v_v = array_get(scope.vm_ref(), scope.get_ptr(h_p), 1);
            let v = to_string_val(scope.vm(), v_v)?;
            req.headers
                .append(&k, &v)
                .map_err(|e| web_data_err_to_js(scope.vm(), e))?;
        }
    }

    let info_v = scope.get(h_info);
    let body_v = get_prop_by_atom(scope.vm(), info_v, a_body);
    if let Some(bytes) = borrow_u8_bytes(scope.vm_ref(), body_v) {
        req.body = Some(SharedBytes::from_slice(bytes));
    }

    let info_v = scope.get(h_info);
    let sig_v = get_prop_by_atom(scope.vm(), info_v, a_signal);
    let signal = sig_v.is_object().then_some(sig_v);
    Ok((req, signal))
}
