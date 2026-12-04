//! Tier 3 (`websocket`) Rust bridge delegating RFC 6455 / WHATWG WebSocket validation to
//! `ibex-web-data::ws` and forwarding open/send/close to a host-mediated transport (`LLP 0010`).
//!
//! @ref LLP 0010#layer-2-spec-closed-modular-opt-in-web-core-cratesibex-web-core — Tier 3 WebSocket bridge

use crate::{WEB_SLOT_CORE, WEB_SLOT_WS, def_method, web_ws_mod_id};
use ibex_heap::{ArrayBufferCell, CellHeader, CellKind, TypedArrayCell, TypedArrayKind};
use ibex_value::{HeapPtr32, Value};
use ibex_vm::array::{array_get, array_len};
use ibex_vm::coerce::to_string_val;
use ibex_vm::object::{alloc_object_with_proto, get_prop_by_atom};
use ibex_vm::typed_array::{
    alloc_array_buffer_from_box, alloc_typed_array_view, is_typed_array_detached,
};
use ibex_vm::{Vm, VmError};
use ibex_web_data::{
    WebDataError, WebErrorKind, parse_ws_url, validate_ws_close_code, validate_ws_close_reason,
    validate_ws_protocols,
};
use std::collections::HashSet;
use std::sync::{Arc, Mutex};

const OP_WS_PARSE_URL: u16 = 200;
const OP_WS_VALIDATE_PROTOCOLS: u16 = 201;
const OP_WS_VALIDATE_CLOSE_CODE: u16 = 202;
const OP_WS_VALIDATE_CLOSE_REASON: u16 = 203;
const OP_WS_HOST_OPEN: u16 = 204;
const OP_WS_HOST_SEND_TEXT: u16 = 205;
const OP_WS_HOST_SEND_BINARY: u16 = 206;
const OP_WS_HOST_CLOSE: u16 = 207;

static WEBSOCKET_IBC: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/websocket.ibc"));

/// Host-supplied WebSocket action sink invoked synchronously on the session thread when JS calls
/// `new WebSocket(...)`, `ws.send(...)`, or `ws.close(...)`.
pub trait WsHostActions: Send + 'static {
    fn on_open(&mut self, ws_id: u64, url: String, protocols: Vec<String>);
    fn on_send_text(&mut self, ws_id: u64, text: String);
    fn on_send_binary(&mut self, ws_id: u64, bytes: Vec<u8>);
    fn on_close(&mut self, ws_id: u64, code: u16, reason: String);
}

#[derive(Default)]
struct NoopWsActions;
impl WsHostActions for NoopWsActions {
    fn on_open(&mut self, _id: u64, _url: String, _protocols: Vec<String>) {}
    fn on_send_text(&mut self, _id: u64, _text: String) {}
    fn on_send_binary(&mut self, _id: u64, _bytes: Vec<u8>) {}
    fn on_close(&mut self, _id: u64, _code: u16, _reason: String) {}
}

struct WsHostState {
    actions: Box<dyn WsHostActions>,
    open_ids: HashSet<u64>,
}

fn ws_state(vm: &Vm) -> Option<Arc<Mutex<WsHostState>>> {
    vm.abort_hooks
        .host_ext()
        .and_then(|a| a.downcast::<Mutex<WsHostState>>().ok())
}

/// Attach or replace the per-VM WebSocket host action sink (e.g. after restoring a `RealmTemplate`).
pub fn set_websocket_host(vm: &Vm, actions: Option<Box<dyn WsHostActions>>) {
    let sink: Box<dyn WsHostActions> = actions.unwrap_or_else(|| Box::new(NoopWsActions));
    let state: Arc<Mutex<WsHostState>> = Arc::new(Mutex::new(WsHostState {
        actions: sink,
        open_ids: HashSet::new(),
    }));
    vm.abort_hooks.set_host_ext(Some(state));
}

fn ws_err_to_js(vm: &mut Vm, err: WebDataError) -> Value {
    let msg = err.to_string();
    match err.kind() {
        WebErrorKind::TypeError => vm.make_type_error(&msg),
        WebErrorKind::RangeError => vm.make_range_error(&msg),
        WebErrorKind::SyntaxError => {
            crate::make_dom_exception(vm, &msg, "SyntaxError").unwrap_or_else(|e| e)
        }
        WebErrorKind::InvalidAccessError => {
            crate::make_dom_exception(vm, &msg, "InvalidAccessError").unwrap_or_else(|e| e)
        }
    }
}

fn read_bytes(vm: &Vm, val: Value) -> Vec<u8> {
    let Some(ptr) = val.as_ptr().filter(|_| val.is_object()) else {
        return Vec::new();
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::TypedArray) => {
            let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
            if is_typed_array_detached(vm, ta) || ta.data_ptr.is_null() {
                return Vec::new();
            }
            unsafe { core::slice::from_raw_parts(ta.data_ptr, ta.byte_len as usize) }.to_vec()
        }
        Some(CellKind::ArrayBuffer) => {
            let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
            if ab.data_ptr.is_null() {
                return Vec::new();
            }
            unsafe { core::slice::from_raw_parts(ab.data_ptr, ab.header.extra as usize) }.to_vec()
        }
        _ => Vec::new(),
    }
}

pub(crate) fn dispatch(vm: &mut Vm, _this: Value, args: &[Value], op: u16) -> Result<Value, Value> {
    let arg = |i: usize| args.get(i).copied().unwrap_or(Value::UNDEFINED);
    match op {
        OP_WS_PARSE_URL => {
            let s = to_string_val(vm, arg(0))?;
            let norm = parse_ws_url(&s).map_err(|e| ws_err_to_js(vm, e))?;
            let p = vm
                .alloc_str(&norm)
                .map_err(|_| vm.make_range_error("out of memory"))?;
            Ok(Value::from_string(p))
        }
        OP_WS_VALIDATE_PROTOCOLS => {
            let arr_v = arg(0);
            let mut list = Vec::new();
            if let Some(arr_ptr) = arr_v.as_ptr().filter(|_| arr_v.is_object()) {
                let mut scope = vm.root_scope();
                let h_arr = scope.root(arr_v);
                let n = array_len(scope.vm_ref(), arr_ptr);
                for i in 0..n {
                    let v = array_get(scope.vm_ref(), scope.get_ptr(h_arr), i);
                    list.push(to_string_val(scope.vm(), v)?);
                }
            }
            validate_ws_protocols(&list).map_err(|e| ws_err_to_js(vm, e))?;
            Ok(Value::UNDEFINED)
        }
        OP_WS_VALIDATE_CLOSE_CODE => {
            let code = arg(0).as_f64().unwrap_or(0.0) as u16;
            validate_ws_close_code(code).map_err(|e| ws_err_to_js(vm, e))?;
            Ok(Value::UNDEFINED)
        }
        OP_WS_VALIDATE_CLOSE_REASON => {
            let reason = to_string_val(vm, arg(0))?;
            validate_ws_close_reason(&reason).map_err(|e| ws_err_to_js(vm, e))?;
            Ok(Value::UNDEFINED)
        }
        OP_WS_HOST_OPEN => {
            let id = arg(0).as_f64().unwrap_or(0.0) as u64;
            let url = to_string_val(vm, arg(1))?;
            let mut protos = Vec::new();
            let pv = arg(2);
            if let Some(pp) = pv.as_ptr().filter(|_| pv.is_object()) {
                let mut scope = vm.root_scope();
                let h_p = scope.root(pv);
                let n = array_len(scope.vm_ref(), pp);
                for i in 0..n {
                    let item = array_get(scope.vm_ref(), scope.get_ptr(h_p), i);
                    protos.push(to_string_val(scope.vm(), item)?);
                }
            }
            if let Some(st) = ws_state(vm) {
                let mut guard = st.lock().unwrap();
                if guard.open_ids.insert(id) {
                    vm.abort_hooks.inc_live_resources();
                }
                guard.actions.on_open(id, url, protos);
            }
            Ok(Value::UNDEFINED)
        }
        OP_WS_HOST_SEND_TEXT => {
            let id = arg(0).as_f64().unwrap_or(0.0) as u64;
            let text = to_string_val(vm, arg(1))?;
            if let Some(st) = ws_state(vm) {
                st.lock().unwrap().actions.on_send_text(id, text);
            }
            Ok(Value::UNDEFINED)
        }
        OP_WS_HOST_SEND_BINARY => {
            let id = arg(0).as_f64().unwrap_or(0.0) as u64;
            let bytes = read_bytes(vm, arg(1));
            if let Some(st) = ws_state(vm) {
                st.lock().unwrap().actions.on_send_binary(id, bytes);
            }
            Ok(Value::UNDEFINED)
        }
        OP_WS_HOST_CLOSE => {
            let id = arg(0).as_f64().unwrap_or(0.0) as u64;
            let code = arg(1).as_f64().unwrap_or(1005.0) as u16;
            let reason = to_string_val(vm, arg(2))?;
            if let Some(st) = ws_state(vm) {
                st.lock().unwrap().actions.on_close(id, code, reason);
            }
            Ok(Value::UNDEFINED)
        }
        _ => Ok(Value::UNDEFINED),
    }
}

/// Install Tier 3 (`PROFILE_WS`) globals (`MessageEvent`, `CloseEvent`, and optionally ambient
/// `WebSocket`) onto `vm`, attaching a host action sink.
pub fn install_websocket(
    vm: &mut Vm,
    actions: Option<Box<dyn WsHostActions>>,
) -> Result<(), VmError> {
    install_websocket_with_options(vm, actions, true)
}

/// Install Tier 3 (`PROFILE_WS`) with explicit control over whether ambient `globalThis.WebSocket`
/// is exposed (pass `expose_global = false` in OCap hosts that mint per-package `exact:ws`).
pub fn install_websocket_with_options(
    vm: &mut Vm,
    actions: Option<Box<dyn WsHostActions>>,
    expose_global: bool,
) -> Result<(), VmError> {
    if vm.web_slot(WEB_SLOT_CORE).is_undefined() {
        crate::install(vm)?;
    }
    set_websocket_host(vm, actions);

    let mod_id = web_ws_mod_id();
    let bridge = alloc_object_with_proto(vm, HeapPtr32::NULL, 12).map_err(|_| VmError::OutOfMemory)?;
    let r_b = vm.push_root(Value::from_object(bridge));
    crate::def_val(
        vm,
        vm.root_at(r_b).as_ptr().unwrap(),
        "exposeGlobal",
        Value::from_bool(expose_global),
    )?;
    for (name, op) in [
        ("parseWsUrl", OP_WS_PARSE_URL),
        ("validateWsProtocols", OP_WS_VALIDATE_PROTOCOLS),
        ("validateWsCloseCode", OP_WS_VALIDATE_CLOSE_CODE),
        ("validateWsCloseReason", OP_WS_VALIDATE_CLOSE_REASON),
        ("hostOpen", OP_WS_HOST_OPEN),
        ("hostSendText", OP_WS_HOST_SEND_TEXT),
        ("hostSendBinary", OP_WS_HOST_SEND_BINARY),
        ("hostClose", OP_WS_HOST_CLOSE),
    ] {
        def_method(vm, vm.root_at(r_b).as_ptr().unwrap(), name, mod_id, op)?;
    }
    let ns = vm.run_module(WEBSOCKET_IBC.to_vec()).inspect_err(|_| vm.pop_roots(r_b))?;
    let r_ns = vm.push_root(ns);
    let a_init = vm.roots.atoms.intern("init");
    let init_fn = get_prop_by_atom(vm, vm.root_at(r_ns), a_init);
    let b_live = vm.root_at(r_b);
    let core_live = vm.web_slot(WEB_SLOT_CORE);
    let ws_internal = vm
        .call_value(init_fn, Value::UNDEFINED, &[b_live, core_live])
        .map_err(|e| {
            let msg = vm.format_value(e);
            vm.pop_roots(r_b);
            VmError::Thrown(msg)
        })?;
    vm.pop_roots(r_b);

    vm.set_web_slot(WEB_SLOT_WS, ws_internal);
    vm.sync_state_from_heap();
    Ok(())
}

/// Construct a spec-compliant `WebSocket` instance via the installed Tier 3 runtime (for
/// capability-gated hosts minting per-package `exact:ws` constructors without ambient `globalThis.WebSocket`).
pub fn ws_create_instance(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let slot = vm.web_slot(WEB_SLOT_WS);
    if slot.is_undefined() {
        return Err(vm.make_type_error("WebSocket tier is not installed"));
    }
    let a = vm.roots.atoms.intern("wsCreate");
    let func = get_prop_by_atom(vm, slot, a);
    let a0 = args.first().copied().unwrap_or(Value::UNDEFINED);
    let a1 = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    vm.call_value(func, Value::UNDEFINED, &[a0, a1])
}

/// Detach any host WebSocket action sink registered for `vm` (call on session teardown).
pub fn unregister_websocket_host(vm: &Vm) {
    if let Some(st) = ws_state(vm) {
        let count = st.lock().unwrap().open_ids.len();
        for _ in 0..count {
            vm.abort_hooks.dec_live_resources();
        }
    }
    vm.abort_hooks.set_host_ext(None);
}

fn call_ws_deliver(vm: &mut Vm, method: &str, args: &[Value]) -> Result<(), VmError> {
    let slot = vm.web_slot(WEB_SLOT_WS);
    if slot.is_undefined() {
        return Err(VmError::Internal("install_websocket must be called first".into()));
    }
    let a = vm.roots.atoms.intern(method);
    let func = get_prop_by_atom(vm, slot, a);
    vm.call_value(func, Value::UNDEFINED, args)
        .map(|_| ())
        .map_err(|e| VmError::Thrown(vm.format_value(e)))
}

pub fn ws_deliver_open(vm: &mut Vm, ws_id: u64, protocol: &str, extensions: &str) -> Result<(), VmError> {
    let mut scope = vm.root_scope();
    let ps = scope.vm().alloc_str(protocol).map_err(|_| VmError::OutOfMemory)?;
    let h_p = scope.root(Value::from_string(ps));
    let es = scope.vm().alloc_str(extensions).map_err(|_| VmError::OutOfMemory)?;
    let h_e = scope.root(Value::from_string(es));
    let args = [Value::from_f64(ws_id as f64), scope.get(h_p), scope.get(h_e)];
    call_ws_deliver(scope.vm(), "wsDeliverOpen", &args)
}

pub fn ws_deliver_text(vm: &mut Vm, ws_id: u64, text: &str) -> Result<(), VmError> {
    let mut scope = vm.root_scope();
    let ts = scope.vm().alloc_str(text).map_err(|_| VmError::OutOfMemory)?;
    let h_t = scope.root(Value::from_string(ts));
    let args = [Value::from_f64(ws_id as f64), scope.get(h_t)];
    call_ws_deliver(scope.vm(), "wsDeliverText", &args)
}

pub fn ws_deliver_binary(vm: &mut Vm, ws_id: u64, bytes: &[u8]) -> Result<(), VmError> {
    let mut scope = vm.root_scope();
    let ab = alloc_array_buffer_from_box(scope.vm(), bytes.to_vec().into_boxed_slice())
        .map_err(|_| VmError::OutOfMemory)?;
    let h_ab = scope.root(Value::from_object(ab));
    let ab_ptr = scope.get_ptr(h_ab);
    let ta = alloc_typed_array_view(scope.vm(), TypedArrayKind::Uint8, ab_ptr, 0, bytes.len())
        .map_err(|_| VmError::OutOfMemory)?;
    let h_ta = scope.root(Value::from_object(ta));
    let args = [Value::from_f64(ws_id as f64), scope.get(h_ta)];
    call_ws_deliver(scope.vm(), "wsDeliverBinary", &args)
}

pub fn ws_deliver_error(vm: &mut Vm, ws_id: u64) -> Result<(), VmError> {
    call_ws_deliver(vm, "wsDeliverError", &[Value::from_f64(ws_id as f64)])
}

pub fn ws_deliver_close(
    vm: &mut Vm,
    ws_id: u64,
    code: u16,
    reason: &str,
    was_clean: bool,
) -> Result<(), VmError> {
    if let Some(st) = ws_state(vm)
        && st.lock().unwrap().open_ids.remove(&ws_id)
    {
        vm.abort_hooks.dec_live_resources();
    }
    let mut scope = vm.root_scope();
    let rs = scope.vm().alloc_str(reason).map_err(|_| VmError::OutOfMemory)?;
    let h_r = scope.root(Value::from_string(rs));
    let args = [
        Value::from_f64(ws_id as f64),
        Value::from_f64(code as f64),
        scope.get(h_r),
        Value::from_bool(was_clean),
    ];
    call_ws_deliver(scope.vm(), "wsDeliverClose", &args)
}
