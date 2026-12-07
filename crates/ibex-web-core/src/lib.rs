//! Opt-in spec-closed Web platform tiers for `ibex-vm` (`LLP 0010`):
//!
//! - **Tier 1 — `core` (`install`, default):** `DOMException`, `TextEncoder`/`TextDecoder`,
//!   `atob`/`btoa`, `URL`/`URLSearchParams`, `Event`/`CustomEvent`/`EventTarget`,
//!   `AbortController`/`AbortSignal`, and `Performance`/`performance`.
//! - **Tier 2 — `web-fetch` (`install_web_fetch`, feature `web-fetch`):** `Headers`, `Blob`,
//!   `File`, `FormData`, WHATWG `Streams` (`ReadableStream`, `WritableStream`, `TransformStream`,
//!   default + BYOB readers, queuing strategies), `Request`, and `Response`.
//! - **Tier 3 — `websocket` (`install_websocket`, feature `websocket`):** `MessageEvent`,
//!   `CloseEvent`, and `WebSocket`.
//!
//! Adds **0 bytes** to `ibex-vm` / `ibex3` when not linked, and **0 bytes** for disabled tiers.
//!
//! @ref LLP 0006.002#1-ota-safe-modular-linking-only-pay-for-what-you-use — opt-in ibex-web-core crate
//! @ref LLP 0010#layer-2-spec-closed-modular-opt-in-web-core-cratesibex-web-core — spec-closed AOT Web Core tiers

pub mod abort;
#[cfg(feature = "compression")]
pub mod compression;
pub mod dom_exception;
#[cfg(feature = "web-fetch")]
pub mod fetch_bridge;
#[cfg(feature = "subtle-crypto")]
mod crypto_hw;
#[cfg(feature = "subtle-crypto")]
pub mod subtle_crypto;
pub mod text_codec;
pub mod url_api;
pub mod url_parser;
#[cfg(feature = "websocket")]
pub mod ws_bridge;

pub use abort::{AbortHookId, is_signal_aborted, register_abort_hook, unregister_abort_hook};
#[cfg(feature = "compression")]
pub use compression::install_compression;
pub use dom_exception::make_dom_exception;
pub use url_api::{is_public_unicast_ip, validate_ssrf_safe_url};
#[cfg(feature = "web-fetch")]
pub use fetch_bridge::{
    HttpStreamHostActions, extract_fetch_request, http_stream_deliver_chunk,
    http_stream_deliver_chunk_owned, http_stream_deliver_close, http_stream_deliver_error,
    install_web_fetch, make_fetch_response, make_immutable_headers, make_streaming_fetch_response,
    set_http_stream_host,
};
#[cfg(feature = "subtle-crypto")]
pub use crypto_hw::try_sha256_hw;
#[cfg(feature = "subtle-crypto")]
pub use subtle_crypto::{
    CryptoError, HashAlg, PureRustCryptoBackend, SubtleCryptoBackend, install_subtle_crypto,
    set_subtle_crypto_backend,
};
#[cfg(feature = "websocket")]
pub use ws_bridge::{
    WsCapError, WsHostActions, install_websocket, install_websocket_with_options,
    set_websocket_host, unregister_websocket_host, ws_create_instance, ws_create_instance_with_cap,
    ws_deliver_binary, ws_deliver_binary_checked, ws_deliver_binary_checked_owned,
    ws_deliver_binary_owned, ws_deliver_close, ws_deliver_error, ws_deliver_open, ws_deliver_text,
    ws_deliver_text_checked, ws_ids_for_cap, ws_prototype,
};

use ibex_value::{HeapPtr32, Value};
use ibex_vm::descriptor::builtin_define_property;
use ibex_vm::object::{alloc_object_with_proto, get_prop_by_atom, put_own_prop_unchecked};
use ibex_vm::{
    ExternalNativeFn, Vm, VmError, alloc_external_native_fn, register_named_external_native,
};

/// Internal `Vm::web_slots` index assignments (GC-traced, template-relocated, IBS0-persisted).
pub(crate) const WEB_SLOT_CORE: usize = 0;
#[cfg(feature = "web-fetch")]
pub(crate) const WEB_SLOT_FETCH: usize = 1;
#[cfg(feature = "websocket")]
pub(crate) const WEB_SLOT_WS: usize = 2;

static WEB_CORE_CLASSES_IBC: &[u8] =
    include_bytes!(concat!(env!("OUT_DIR"), "/web_core_classes.ibc"));

/// Named external native dispatchers for restoring an `IBS0` snapshot with `ibex-web-core`.
#[allow(unused_mut)]
pub fn snapshot_natives() -> Vec<(&'static str, ExternalNativeFn)> {
    let mut out: Vec<(&'static str, ExternalNativeFn)> = vec![("ibex-web-core", dispatch_web_core)];
    #[cfg(feature = "web-fetch")]
    out.push(("ibex-web-core/fetch", fetch_bridge::dispatch));
    #[cfg(feature = "websocket")]
    out.push(("ibex-web-core/ws", ws_bridge::dispatch));
    #[cfg(feature = "compression")]
    out.push(("ibex-web-core/compression", compression::dispatch));
    #[cfg(feature = "subtle-crypto")]
    out.push(("ibex-web-core/crypto", subtle_crypto::dispatch));
    out
}

pub(crate) fn web_core_mod_id(vm: &mut Vm) -> u16 {
    register_named_external_native(vm, "ibex-web-core", dispatch_web_core)
}

#[cfg(feature = "web-fetch")]
pub(crate) fn web_fetch_mod_id(vm: &mut Vm) -> u16 {
    register_named_external_native(vm, "ibex-web-core/fetch", fetch_bridge::dispatch)
}

#[cfg(feature = "websocket")]
pub(crate) fn web_ws_mod_id(vm: &mut Vm) -> u16 {
    register_named_external_native(vm, "ibex-web-core/ws", ws_bridge::dispatch)
}

fn dispatch_web_core(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
    op: u16,
) -> Result<Value, Value> {
    let mod_id = web_core_mod_id(vm);
    match op {
        1..=19 => dom_exception::dispatch(vm, this_val, args, op),
        20..=39 => text_codec::dispatch(vm, this_val, args, op),
        40..=79 => url_api::dispatch(vm, this_val, args, op, mod_id),
        80..=99 => abort::dispatch(vm, this_val, args, op),
        _ => Ok(Value::UNDEFINED),
    }
}

pub(crate) fn def_val(
    vm: &mut Vm,
    target: HeapPtr32,
    name: &str,
    val: Value,
) -> Result<(), VmError> {
    let atom = vm.roots.atoms.intern(name);
    put_own_prop_unchecked(vm, target, atom, val).map_err(|_| VmError::OutOfMemory)
}

pub(crate) fn def_method(
    vm: &mut Vm,
    target: HeapPtr32,
    name: &str,
    mod_id: u16,
    op_id: u16,
) -> Result<(), VmError> {
    let saved = vm.push_root(Value::from_object(target));
    let fn_ptr = alloc_external_native_fn(vm, name, mod_id, op_id).map_err(|_| {
        vm.pop_roots(saved);
        VmError::OutOfMemory
    })?;
    let atom = vm.roots.atoms.intern(name);
    let t_live = vm.root_at(saved).as_ptr().unwrap();
    vm.pop_roots(saved);
    put_own_prop_unchecked(vm, t_live, atom, Value::from_object(fn_ptr))
        .map_err(|_| VmError::OutOfMemory)
}

pub(crate) fn def_accessor(
    vm: &mut Vm,
    target: HeapPtr32,
    name: &str,
    mod_id: u16,
    get_op: Option<u16>,
    set_op: Option<u16>,
) -> Result<(), VmError> {
    let saved = vm.push_root(Value::from_object(target));
    let getter = match get_op {
        Some(op) => {
            let p =
                alloc_external_native_fn(vm, &format!("get {name}"), mod_id, op).map_err(|_| {
                    vm.pop_roots(saved);
                    VmError::OutOfMemory
                })?;
            Value::from_object(p)
        }
        None => Value::UNDEFINED,
    };
    let r_get = vm.push_root(getter);
    let setter = match set_op {
        Some(op) => {
            let p =
                alloc_external_native_fn(vm, &format!("set {name}"), mod_id, op).map_err(|_| {
                    vm.pop_roots(saved);
                    VmError::OutOfMemory
                })?;
            Value::from_object(p)
        }
        None => Value::UNDEFINED,
    };
    let r_set = vm.push_root(setter);

    let op = vm.roots.intrinsics.object_proto;
    let desc = alloc_object_with_proto(vm, op, 4).map_err(|_| {
        vm.pop_roots(saved);
        VmError::OutOfMemory
    })?;
    let r_desc = vm.push_root(Value::from_object(desc));
    if get_op.is_some() {
        let a_get = vm.roots.atoms.intern("get");
        let g_live = vm.root_at(r_get);
        put_own_prop_unchecked(vm, vm.root_at(r_desc).as_ptr().unwrap(), a_get, g_live).map_err(
            |_| {
                vm.pop_roots(saved);
                VmError::OutOfMemory
            },
        )?;
    }
    if set_op.is_some() {
        let a_set = vm.roots.atoms.intern("set");
        let s_live = vm.root_at(r_set);
        put_own_prop_unchecked(vm, vm.root_at(r_desc).as_ptr().unwrap(), a_set, s_live).map_err(
            |_| {
                vm.pop_roots(saved);
                VmError::OutOfMemory
            },
        )?;
    }
    let a_enum = vm.roots.atoms.intern("enumerable");
    let a_conf = vm.roots.atoms.intern("configurable");
    let _ = put_own_prop_unchecked(
        vm,
        vm.root_at(r_desc).as_ptr().unwrap(),
        a_enum,
        Value::TRUE,
    );
    let _ = put_own_prop_unchecked(
        vm,
        vm.root_at(r_desc).as_ptr().unwrap(),
        a_conf,
        Value::TRUE,
    );
    let key_s = vm.alloc_ascii(name.as_bytes()).map_err(|_| {
        vm.pop_roots(saved);
        VmError::OutOfMemory
    })?;
    let t_live = vm.root_at(saved);
    let d_live = vm.root_at(r_desc);
    let _ = builtin_define_property(vm, t_live, Value::from_string(key_s), d_live);
    vm.pop_roots(saved);
    Ok(())
}

/// Decode and run an AOT-compiled `.ibc` factory module (`export function init(bridge)`), passing
/// `bridge_obj` privately and returning its internal bridge object.
pub(crate) fn run_aot_init(vm: &mut Vm, ibc: &[u8], bridge: Value) -> Result<Value, VmError> {
    let saved = vm.push_root(bridge);
    let ns = vm
        .run_module(ibc.to_vec())
        .inspect_err(|_| vm.pop_roots(saved))?;
    let r_ns = vm.push_root(ns);
    let a_init = vm.roots.atoms.intern("init");
    let ns_live = vm.root_at(r_ns);
    let init_fn = get_prop_by_atom(vm, ns_live, a_init);
    let bridge_live = vm.root_at(saved);
    let res = vm.call_value(init_fn, Value::UNDEFINED, &[bridge_live]);
    vm.pop_roots(saved);
    res.map_err(|exc| VmError::Thrown(vm.format_value(exc)))
}

/// Install Tier 1 (`PROFILE_WEB_CORE`) globals onto `vm`: `DOMException`, `TextEncoder`,
/// `TextDecoder`, `atob`, `btoa`, `URL`, `URLSearchParams`, `Event`, `CustomEvent`,
/// `EventTarget`, `AbortController`, `AbortSignal`, `Performance`, and `performance`.
pub fn install(vm: &mut Vm) -> Result<(), VmError> {
    let mod_id = web_core_mod_id(vm);
    dom_exception::install_dom_exception(vm, mod_id)?;
    text_codec::install_text_codec(vm, mod_id)?;
    url_api::install_url_api(vm, mod_id)?;

    if vm.roots.abort_signal_atom == 0 {
        vm.roots.abort_signal_atom = vm.roots.atoms.alloc_private_atom();
    }
    let bridge =
        alloc_object_with_proto(vm, HeapPtr32::NULL, 8).map_err(|_| VmError::OutOfMemory)?;
    let r_b = vm.push_root(Value::from_object(bridge));
    def_method(
        vm,
        vm.root_at(r_b).as_ptr().unwrap(),
        "stampSignal",
        mod_id,
        abort::OP_CORE_STAMP_SIGNAL,
    )?;
    def_method(
        vm,
        vm.root_at(r_b).as_ptr().unwrap(),
        "fireAbortHooks",
        mod_id,
        abort::OP_CORE_FIRE_ABORT_HOOKS,
    )?;
    def_method(
        vm,
        vm.root_at(r_b).as_ptr().unwrap(),
        "perfNow",
        mod_id,
        abort::OP_CORE_PERF_NOW,
    )?;
    def_method(
        vm,
        vm.root_at(r_b).as_ptr().unwrap(),
        "timeOrigin",
        mod_id,
        abort::OP_CORE_TIME_ORIGIN,
    )?;
    def_method(
        vm,
        vm.root_at(r_b).as_ptr().unwrap(),
        "makeAbortError",
        mod_id,
        abort::OP_CORE_MAKE_ABORT_ERROR,
    )?;
    let b_live = vm.root_at(r_b);
    vm.pop_roots(r_b);

    let core_internal = run_aot_init(vm, WEB_CORE_CLASSES_IBC, b_live)?;
    vm.set_web_slot(WEB_SLOT_CORE, core_internal);
    vm.sync_state_from_heap();
    Ok(())
}

/// Deeply freeze all installed `ibex-web-core` constructors, prototypes, methods, and hidden
/// OCap classes (`expose_global = false` `WebSocket` / `WebSocket.prototype` and `crypto.subtle`),
/// and lock their `globalThis` descriptors (`writable: false, configurable: false`).
///
/// Leaves `globalThis` extensibility unchanged unless `freeze_global_this == true`.
///
/// @ref LLP 0013#5-concrete-ibex3-gaps-closed-under-this-rfc — Web Core prototype & globalThis lockdown
pub fn lockdown_web_core(vm: &mut Vm) {
    lockdown_web_core_with_options(vm, false);
}

/// Same as [`lockdown_web_core`], optionally freezing `globalThis` itself for multi-package sessions.
pub fn lockdown_web_core_with_options(vm: &mut Vm, freeze_global_this: bool) {
    #[cfg(feature = "websocket")]
    {
        let ws_slot = vm.web_slot(WEB_SLOT_WS);
        if ws_slot.is_object() {
            for key in ["WebSocket", "WebSocketProto", "MessageEvent", "CloseEvent"] {
                let a = vm.roots.atoms.intern(key);
                let v = get_prop_by_atom(vm, ws_slot, a);
                if v.is_object()
                    && let Some(p) = v.as_ptr()
                {
                    ibex_vm::object::freeze_intrinsic(vm, p);
                }
            }
        }
    }
    #[cfg(feature = "subtle-crypto")]
    {
        let crypto_val = vm.get_global("crypto");
        if crypto_val.is_object() {
            let a_subtle = vm.roots.atoms.intern("subtle");
            let subtle_val = get_prop_by_atom(vm, crypto_val, a_subtle);
            if subtle_val.is_object()
                && let Some(p) = subtle_val.as_ptr()
            {
                ibex_vm::object::freeze_intrinsic(vm, p);
            }
        }
    }
    vm.lockdown_intrinsics_with_options(freeze_global_this);
}
