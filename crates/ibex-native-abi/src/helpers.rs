//! Handle wrapping/unwrapping (`HostHandleCodec`) and JS promise/error/signal helpers
//! for [`NativeModuleHost`] (`LLP 0011`).

use crate::c_abi::IbexHandleC;
use crate::runtime::{EventListenerEntry, LiveHandle, NativeModuleHost, PendingAsync};
use crate::wire::HandleCodec;
use ibex_heap::{CellHeader, CellKind};
use ibex_seam::OpaqueHandleId;
use ibex_value::{SymbolId, Value};
use ibex_vm::descriptor::freeze_object;
use ibex_vm::object::{
    alloc_object_with_proto, get_prop_result, put_own_prop_unchecked, read_own_slot,
};
use ibex_vm::promise::{PROMISE_REJECTED, alloc_promise, resolve_promise, settle_promise};
use ibex_vm::{Vm, VmError};
use ibex_web_core::{make_dom_exception, unregister_abort_hook};

/// Default per-principal active event listener cap across all native modules on one host.
pub const DEFAULT_MAX_LISTENERS_PER_PRINCIPAL: usize = 256;

pub(crate) struct HostHandleCodec<'a> {
    pub(crate) host: &'a NativeModuleHost,
    pub(crate) module_id: u32,
    pub(crate) principal: String,
    pub(crate) used_keys: Vec<u64>,
    pub(crate) defer_error_destroy: bool,
    pub(crate) rejected_handles: Vec<(u16, OpaqueHandleId)>,
}

impl HandleCodec for HostHandleCodec<'_> {
    fn unwrap_handle(
        &mut self,
        vm: &mut Vm,
        val: Value,
        class_name: &str,
    ) -> Result<OpaqueHandleId, Value> {
        let class_id = {
            let st = self.host.state.borrow();
            let m = &st.modules[self.module_id as usize];
            m.binding
                .schema
                .find_class(class_name)
                .map(|c| c.class_id)
                .ok_or_else(|| vm.make_type_error(&format!("unknown native class '{class_name}'")))?
        };
        let Some(key) = self.host.read_handle_key(vm, self.module_id, class_id, val) else {
            return Err(vm.make_type_error(&format!(
                "expected valid instance of native class '{class_name}'"
            )));
        };
        let st = self.host.state.borrow();
        let Some(entry) = st.handles.get(&key) else {
            return Err(vm.make_type_error(&format!(
                "native '{class_name}' handle has been disposed"
            )));
        };
        if entry.disposed || entry.module_id != self.module_id || entry.class_id != class_id {
            return Err(vm.make_type_error(&format!(
                "native '{class_name}' handle has been disposed"
            )));
        }
        self.used_keys.push(key);
        Ok(entry.handle)
    }

    fn wrap_handle(
        &mut self,
        vm: &mut Vm,
        handle: OpaqueHandleId,
        class_name: &str,
    ) -> Result<Value, Value> {
        let (class_id, external_bytes, proto_ptr, priv_atom) = {
            let st = self.host.state.borrow();
            let m = &st.modules[self.module_id as usize];
            let cls = m
                .binding
                .schema
                .find_class(class_name)
                .ok_or_else(|| vm.make_type_error(&format!("unknown native class '{class_name}'")))?;
            let current = st
                .class_live_counts
                .get(&(self.module_id, cls.class_id))
                .copied()
                .unwrap_or(0);
            if current >= cls.max_live_handles {
                let vt = m.binding.vtable;
                let cid = cls.class_id;
                let already_owned = st.native_handles.contains_key(&(self.module_id, cid, handle));
                drop(st);
                if self.defer_error_destroy {
                    self.rejected_handles.push((cid, handle));
                } else if !already_owned && let Some(destroy) = vt.destroy_handle {
                    unsafe { destroy(vt.userdata, cid, IbexHandleC::from(handle)) };
                }
                return Err(make_native_error(
                    vm,
                    "QuotaExceededError",
                    &format!("max_live_handles quota exceeded for '{class_name}'"),
                ));
            }
            let proto_val = m
                .class_protos
                .get(&cls.class_id)
                .and_then(|r| vm.read_host_root(r))
                .and_then(|v| v.as_ptr())
                .unwrap_or(vm.roots.intrinsics.object_proto);
            let atom = *m
                .class_atoms
                .get(&cls.class_id)
                .ok_or_else(|| vm.make_type_error("native class not initialized"))?;
            (cls.class_id, cls.external_bytes, proto_val, atom)
        };

        let obj = alloc_object_with_proto(vm, proto_ptr, 2)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        let r_obj = vm.push_root(Value::from_object(obj));

        let key = {
            let mut st = self.host.state.borrow_mut();
            let k = st.next_handle_key;
            st.next_handle_key = st.next_handle_key.wrapping_add(1).max(1);
            k
        };

        put_own_prop_unchecked(
            vm,
            vm.root_at(r_obj).as_ptr().unwrap(),
            priv_atom,
            Value::from_f64(key as f64),
        )
        .map_err(|_| {
            vm.pop_roots(r_obj);
            vm.make_range_error("Out of memory")
        })?;

        let wr_val = vm.alloc_weak_ref(vm.root_at(r_obj)).inspect_err(|_| {
            vm.pop_roots(r_obj);
        })?;
        let weak_root = vm.pin_host_root(wr_val, 0);

        {
            let mut st = self.host.state.borrow_mut();
            *st.class_live_counts.entry((self.module_id, class_id)).or_insert(0) += 1;
            st.native_handles
                .entry((self.module_id, class_id, handle))
                .or_default()
                .live_wrappers += 1;
            st.inc_resource(vm);
            st.handles.insert(
                key,
                LiveHandle {
                    module_id: self.module_id,
                    class_id,
                    principal: self.principal.clone(),
                    handle,
                    weak_ref: weak_root,
                    external_bytes,
                    active_ops: 0,
                    disposed: false,
                },
            );
        }

        let out = vm.root_at(r_obj);
        vm.pop_roots(r_obj);
        Ok(out)
    }
}

pub(crate) fn extract_abort_signal_option(
    vm: &mut Vm,
    opt: Option<Value>,
) -> Result<Option<Value>, Value> {
    let Some(v) = opt else {
        return Ok(None);
    };
    if v.is_undefined() || v.is_null() || !v.is_object() {
        return Ok(None);
    }
    let r_opt = vm.push_root(v);
    let a_sig = vm.roots.atoms.intern("signal");
    let sig_res = get_prop_result(vm, vm.root_at(r_opt), a_sig, None);
    vm.pop_roots(r_opt);
    let sig = sig_res?;
    if sig.is_undefined() || sig.is_null() {
        Ok(None)
    } else {
        Ok(Some(sig))
    }
}

pub(crate) fn read_signal_reason(vm: &mut Vm, sig: Value) -> Value {
    let r_sig = vm.push_root(sig);
    let a_reason = vm.roots.atoms.intern("reason");
    let res = get_prop_result(vm, vm.root_at(r_sig), a_reason, None);
    vm.pop_roots(r_sig);
    match res {
        Ok(v) if !v.is_undefined() => v,
        _ => make_dom_exception(vm, "This operation was aborted", "AbortError")
            .unwrap_or_else(|_| vm.make_type_error("This operation was aborted")),
    }
}

pub(crate) fn make_native_error(vm: &mut Vm, code: &str, message: &str) -> Value {
    if code == "CAP_DENIED" {
        return vm.make_cap_denied_error("outside_grant", "exact:mod", message);
    }
    if let Some(rest) = code.strip_prefix("CAP_DENIED:") {
        let (reason, cap) = rest.split_once(':').unwrap_or((rest, "exact:mod"));
        return vm.make_cap_denied_error(reason, cap, message);
    }
    match code {
        "AbortError"
        | "SecurityError"
        | "QuotaExceededError"
        | "NotFoundError"
        | "InvalidStateError"
        | "NotSupportedError"
        | "NetworkError"
        | "TimeoutError" => {
            make_dom_exception(vm, message, code).unwrap_or_else(|_| vm.make_type_error(message))
        }
        "TypeError" => vm.make_type_error(message),
        "RangeError" => vm.make_range_error(message),
        _ => {
            let proto = vm.roots.intrinsics.error_proto;
            let err = vm.make_error_with_proto(proto, "Error", message);
            let r_err = vm.push_root(err);
            if let Ok(sp) = vm.alloc_str(code) {
                let a_code = vm.roots.atoms.intern("code");
                let _ = put_own_prop_unchecked(
                    vm,
                    vm.root_at(r_err).as_ptr().unwrap(),
                    a_code,
                    Value::from_string(sp),
                );
            }
            let out = vm.root_at(r_err);
            vm.pop_roots(r_err);
            out
        }
    }
}

pub(crate) fn make_resolved_promise(vm: &mut Vm, val: Value) -> Result<Value, Value> {
    let r_val = vm.push_root(val);
    let p = alloc_promise(vm).map_err(|_| {
        vm.pop_roots(r_val);
        vm.make_range_error("Out of memory")
    })?;
    let r_p = vm.push_root(Value::from_object(p));
    let p_ptr = vm.root_at(r_p).as_ptr().unwrap();
    let v_live = vm.root_at(r_val);
    resolve_promise(vm, p_ptr, v_live).map_err(|_| {
        vm.pop_roots(r_val);
        vm.make_range_error("Out of memory")
    })?;
    let out = vm.root_at(r_p);
    vm.pop_roots(r_val);
    Ok(out)
}

pub(crate) fn make_rejected_promise(vm: &mut Vm, reason: Value) -> Result<Value, Value> {
    let r_reason = vm.push_root(reason);
    let p = alloc_promise(vm).map_err(|_| {
        vm.pop_roots(r_reason);
        vm.make_range_error("Out of memory")
    })?;
    let r_p = vm.push_root(Value::from_object(p));
    let p_ptr = vm.root_at(r_p).as_ptr().unwrap();
    let r_live = vm.root_at(r_reason);
    settle_promise(vm, p_ptr, PROMISE_REJECTED, r_live).map_err(|_| {
        vm.pop_roots(r_reason);
        vm.make_range_error("Out of memory")
    })?;
    let out = vm.root_at(r_p);
    vm.pop_roots(r_reason);
    Ok(out)
}

pub(crate) fn ensure_symbol_dispose(_vm: &mut Vm) -> Result<SymbolId, VmError> {
    // Pre-registered on `Symbol.dispose` during intrinsic bootstrap before lockdown.
    Ok(ibex_vm::symbol::SYM_DISPOSE)
}

impl NativeModuleHost {
    /// Override the maximum number of active event listeners one principal may hold simultaneously.
    pub fn set_max_listeners_per_principal(&self, limit: usize) {
        self.state.borrow_mut().max_listeners_per_principal = limit;
    }

    fn ensure_subscription_proto(
        &self,
        vm: &mut Vm,
    ) -> Result<(ibex_value::HeapPtr32, (u32, u32, u32)), Value> {
        {
            let st = self.state.borrow();
            if let (Some(root), Some(atoms)) = (&st.sub_proto, st.sub_atoms)
                && let Some(v) = vm.read_host_root(root)
                && let Some(p) = v.as_ptr().filter(|_| v.is_object())
            {
                return Ok((p, atoms));
            }
        }
        let a_lid = vm.roots.atoms.alloc_private_atom();
        let a_mid = vm.roots.atoms.alloc_private_atom();
        let a_eid = vm.roots.atoms.alloc_private_atom();
        let atoms = (a_lid, a_mid, a_eid);

        let op = vm.roots.intrinsics.object_proto;
        let proto = alloc_object_with_proto(vm, op, 2)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        let r_proto = vm.push_root(Value::from_object(proto));
        let host_rem = self.clone();
        let (rem_fn, rem_slot) = vm
            .mint_host_method_cap(
                "remove",
                Box::new(move |vm, _slot, this_val, _args| {
                    let Some(ptr) = this_val.as_ptr().filter(|_| this_val.is_object()) else {
                        return Ok(Value::UNDEFINED);
                    };
                    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
                    if hdr.kind() != Some(CellKind::Object) {
                        return Ok(Value::UNDEFINED);
                    }
                    let (Some(dl), Some(dm), Some(de)) = (
                        vm.shapes.lookup(hdr.extra, a_lid),
                        vm.shapes.lookup(hdr.extra, a_mid),
                        vm.shapes.lookup(hdr.extra, a_eid),
                    ) else {
                        return Ok(Value::UNDEFINED);
                    };
                    let lid = read_own_slot(vm, ptr, dl.slot).as_f64().unwrap_or(0.0) as u64;
                    let mid = read_own_slot(vm, ptr, dm.slot).as_f64().unwrap_or(0.0) as u32;
                    let eid = read_own_slot(vm, ptr, de.slot).as_f64().unwrap_or(0.0) as u16;
                    if lid != 0 {
                        host_rem.remove_listener_by_id(vm, mid, eid, lid);
                    }
                    Ok(Value::UNDEFINED)
                }),
            )
            .map_err(|_| {
                vm.pop_roots(r_proto);
                vm.make_range_error("Out of memory")
            })?;
        let r_fn = vm.push_root(rem_fn);
        let a_remove = vm.roots.atoms.intern("remove");
        let p_live = vm.root_at(r_proto).as_ptr().unwrap();
        let fn_live = vm.root_at(r_fn);
        vm.pop_roots(r_fn);
        put_own_prop_unchecked(vm, p_live, a_remove, fn_live).map_err(|_| {
            vm.pop_roots(r_proto);
            vm.make_range_error("Out of memory")
        })?;
        let p_live = vm.root_at(r_proto).as_ptr().unwrap();
        freeze_object(vm, p_live);
        let proto_val = vm.root_at(r_proto);
        let root = vm.pin_host_root(proto_val, 0);
        let out_ptr = proto_val.as_ptr().unwrap();
        vm.pop_roots(r_proto);

        let mut st = self.state.borrow_mut();
        st.minted_caps.push(rem_slot);
        st.sub_proto = Some(root);
        st.sub_atoms = Some(atoms);
        Ok((out_ptr, atoms))
    }

    pub(crate) fn js_add_listener(
        &self,
        vm: &mut Vm,
        module_id: u32,
        principal: &str,
        args: &[Value],
    ) -> Result<Value, Value> {
        let name_val = args.first().copied().unwrap_or(Value::UNDEFINED);
        let cb_val = args.get(1).copied().unwrap_or(Value::UNDEFINED);
        let ev_name = ibex_vm::coerce::to_string_val(vm, name_val)?;
        if !cb_val.is_object() {
            return Err(vm.make_type_error("addListener callback must be a function"));
        }
        let r_cb = vm.push_root(cb_val);
        let (event_id, listener_id, notify_vtable) = {
            let mut st = self.state.borrow_mut();
            let (mod_name, ev_decl, vtable) = {
                let m = &st.modules[module_id as usize];
                let Some(ev) = m.binding.schema.events.iter().find(|e| e.name == ev_name) else {
                    vm.pop_roots(r_cb);
                    return Err(vm.make_type_error(&format!("unknown event '{ev_name}'")));
                };
                (
                    m.binding.schema.module_name.clone(),
                    ev.clone(),
                    m.binding.vtable,
                )
            };
            if let Err((code, msg)) =
                st.hooks
                    .before_subscribe_for_principal(principal, module_id, &mod_name, &ev_decl)
            {
                drop(st);
                vm.pop_roots(r_cb);
                return Err(make_native_error(vm, &code, &msg));
            }
            let active_for_principal: usize = st
                .listeners
                .values()
                .flat_map(|list| list.iter())
                .filter(|e| e.principal == principal)
                .count();
            if active_for_principal >= st.max_listeners_per_principal {
                drop(st);
                vm.pop_roots(r_cb);
                return Err(vm.make_cap_denied_error(
                    "budget_exhausted",
                    &format!("exact:mod/{mod_name}"),
                    "maximum active event listeners for principal exceeded",
                ));
            }
            let event_id = ev_decl.event_id;
            let lid = st.next_listener_id;
            st.next_listener_id = st.next_listener_id.wrapping_add(1).max(1);
            let root = vm.pin_host_root(vm.root_at(r_cb), 0);
            let list = st.listeners.entry((module_id, event_id)).or_default();
            let was_empty = list.is_empty();
            list.push(EventListenerEntry {
                id: lid,
                principal: principal.to_owned(),
                callback: root,
            });
            (event_id, lid, if was_empty { Some(vtable) } else { None })
        };
        vm.pop_roots(r_cb);

        if let Some(vt) = notify_vtable
            && let Some(obs) = vt.observe_event
        {
            unsafe { obs(vt.userdata, event_id, 1) };
        }

        // Return lightweight subscription inheriting from shared `sub_proto` (0 CapTable slots!).
        let (sub_proto, (a_lid, a_mid, a_eid)) = self.ensure_subscription_proto(vm)?;
        let sub = alloc_object_with_proto(vm, sub_proto, 4)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        let r_sub = vm.push_root(Value::from_object(sub));
        let sub_live = vm.root_at(r_sub).as_ptr().unwrap();
        put_own_prop_unchecked(vm, sub_live, a_lid, Value::from_f64(listener_id as f64)).map_err(
            |_| {
                vm.pop_roots(r_sub);
                vm.make_range_error("Out of memory")
            },
        )?;
        let sub_live = vm.root_at(r_sub).as_ptr().unwrap();
        put_own_prop_unchecked(vm, sub_live, a_mid, Value::from_f64(module_id as f64)).map_err(
            |_| {
                vm.pop_roots(r_sub);
                vm.make_range_error("Out of memory")
            },
        )?;
        let sub_live = vm.root_at(r_sub).as_ptr().unwrap();
        put_own_prop_unchecked(vm, sub_live, a_eid, Value::from_f64(event_id as f64)).map_err(
            |_| {
                vm.pop_roots(r_sub);
                vm.make_range_error("Out of memory")
            },
        )?;
        let out = vm.root_at(r_sub);
        vm.pop_roots(r_sub);
        Ok(out)
    }

    /// Revoke all native module capabilities, cancel in-flight async calls, destroy live handles,
    /// and detach event listeners owned strictly by `principal` without disturbing sibling packages.
    ///
    /// @ref LLP 0013.000#25-security-audit-hardening-pass-post-7754afb-panel-findings-closed — per-principal revocation
    pub fn revoke_principal(&self, vm: &mut Vm, principal: &str) {
        let (caps, pending, handles, mut to_destroy, unpin_cbs, notify_events, vtables) = {
            let mut st = self.state.borrow_mut();
            let caps = st.principal_caps.remove(principal).unwrap_or_default();

            let handle_keys: Vec<u64> = st
                .handles
                .iter()
                .filter_map(|(&k, h)| (h.principal == principal).then_some(k))
                .collect();
            let revoked_key_set: std::collections::HashSet<u64> =
                handle_keys.iter().copied().collect();

            // Cancel ALL async ops owned by `principal` OR pinned to any revoked handle wrapper
            // (closing cross-principal handle-borrowing races).
            let pending_ids: Vec<u64> = st
                .pending_async
                .iter()
                .filter_map(|(&id, p)| {
                    (p.principal == principal
                        || p.pinned_handles.iter().any(|k| revoked_key_set.contains(k)))
                    .then_some(id)
                })
                .collect();
            let mut pending: Vec<PendingAsync> = Vec::with_capacity(pending_ids.len());
            for id in pending_ids {
                if let Some(p) = st.pending_async.remove(&id) {
                    pending.push(p);
                }
            }

            let mut handles: Vec<LiveHandle> = Vec::with_capacity(handle_keys.len());
            let mut to_destroy = Vec::new();
            for k in handle_keys {
                if let Some(h) = st.handles.remove(&k) {
                    if !h.disposed {
                        if let Some(cnt) = st.class_live_counts.get_mut(&(h.module_id, h.class_id)) {
                            *cnt = cnt.saturating_sub(1);
                        }
                        if st.release_wrapper_ref((h.module_id, h.class_id, h.handle)) {
                            let vt = st.modules[h.module_id as usize].binding.vtable;
                            to_destroy.push((vt, h.class_id, h.handle));
                        }
                    }
                    handles.push(h);
                }
            }

            let mut unpin_cbs = Vec::new();
            let mut notify_events = Vec::new();
            for (&(mid, eid), list) in &mut st.listeners {
                if list.is_empty() {
                    continue;
                }
                let mut kept = Vec::with_capacity(list.len());
                for e in list.drain(..) {
                    if e.principal == principal {
                        unpin_cbs.push(e.callback);
                    } else {
                        kept.push(e);
                    }
                }
                *list = kept;
                if list.is_empty() {
                    notify_events.push((mid, eid));
                }
            }

            let vtables: Vec<crate::c_abi::IbexNativeVTable> =
                st.modules.iter().map(|m| m.binding.vtable).collect();
            (caps, pending, handles, to_destroy, unpin_cbs, notify_events, vtables)
        };

        for slot in caps {
            vm.revoke_cap(slot);
        }

        for p in pending {
            let vt = vtables[p.module_id as usize];
            if let Some(cancel) = vt.cancel_async {
                unsafe { cancel(vt.userdata, p.cancel_token) };
            }
            if let Some(hid) = &p.abort_hook {
                unregister_abort_hook(hid.clone());
            }
            if let Some(sr) = p.signal_root {
                vm.unpin_host_root(sr);
            }
            {
                let mut st = self.state.borrow_mut();
                for &k in &p.pinned_handles {
                    if let Some(h) = st.handles.get_mut(&k) {
                        h.active_ops = h.active_ops.saturating_sub(1);
                    }
                }
                for &nk in &p.pinned_native {
                    if let Some(d) = st.release_op_ref(nk) {
                        to_destroy.push(d);
                    }
                }
                st.dec_resource(vm);
            }
            let err = vm.make_cap_denied_error("revoked", "exact:mod", "principal capability revoked");
            let _ = vm.reject_host_promise(&p.promise, err);
        }

        for h in handles {
            if !h.disposed {
                vm.unpin_host_root(h.weak_ref);
                self.state.borrow_mut().dec_resource(vm);
            }
        }
        for (vt, cid, handle) in to_destroy {
            if let Some(destroy) = vt.destroy_handle {
                unsafe { destroy(vt.userdata, cid, IbexHandleC::from(handle)) };
            }
        }

        for cb in unpin_cbs {
            vm.unpin_host_root(cb);
        }
        for (mid, eid) in notify_events {
            let vt = vtables[mid as usize];
            if let Some(obs) = vt.observe_event {
                unsafe { obs(vt.userdata, eid, 0) };
            }
        }
    }

    pub(crate) fn remove_listener_by_id(
        &self,
        vm: &mut Vm,
        module_id: u32,
        event_id: u16,
        listener_id: u64,
    ) {
        let (removed_root, notify_vtable) = {
            let mut st = self.state.borrow_mut();
            let vtable = st.modules[module_id as usize].binding.vtable;
            let Some(list) = st.listeners.get_mut(&(module_id, event_id)) else {
                return;
            };
            let Some(pos) = list.iter().position(|e| e.id == listener_id) else {
                return;
            };
            let entry = list.remove(pos);
            let now_empty = list.is_empty();
            (entry.callback, if now_empty { Some(vtable) } else { None })
        };
        vm.unpin_host_root(removed_root);
        if let Some(vt) = notify_vtable
            && let Some(obs) = vt.observe_event
        {
            unsafe { obs(vt.userdata, event_id, 0) };
        }
    }

    pub(crate) fn js_remove_all_listeners(
        &self,
        vm: &mut Vm,
        module_id: u32,
        principal: &str,
        args: &[Value],
    ) -> Result<Value, Value> {
        let filter_name = if let Some(&v) = args.first()
            && !v.is_undefined()
            && !v.is_null()
        {
            Some(ibex_vm::coerce::to_string_val(vm, v)?)
        } else {
            None
        };

        let mut roots_to_unpin = Vec::new();
        let mut notify_events = Vec::new();
        let vtable = {
            let mut st = self.state.borrow_mut();
            let vtable = st.modules[module_id as usize].binding.vtable;
            let events: Vec<(u16, String)> = st.modules[module_id as usize]
                .binding
                .schema
                .events
                .iter()
                .map(|e| (e.event_id, e.name.clone()))
                .collect();
            for (eid, ename) in events {
                if let Some(ref f) = filter_name
                    && f != &ename
                {
                    continue;
                }
                if let Some(list) = st.listeners.get_mut(&(module_id, eid))
                    && !list.is_empty()
                {
                    let mut kept = Vec::with_capacity(list.len());
                    for e in list.drain(..) {
                        if e.principal == principal {
                            roots_to_unpin.push(e.callback);
                        } else {
                            kept.push(e);
                        }
                    }
                    *list = kept;
                    if list.is_empty() {
                        notify_events.push(eid);
                    }
                }
            }
            vtable
        };

        for r in roots_to_unpin {
            vm.unpin_host_root(r);
        }
        if let Some(obs) = vtable.observe_event {
            for eid in notify_events {
                unsafe { obs(vtable.userdata, eid, 0) };
            }
        }
        Ok(Value::UNDEFINED)
    }
}
