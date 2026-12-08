//! NativeModuleHost lifecycle, turn draining, handle reclamation, and teardown.

use super::*;

impl NativeModuleHost {
    pub(super) fn release_pending_resources(&self, vm: &mut Vm, p: &PendingAsync) {
        if let Some(hid) = &p.abort_hook {
            unregister_abort_hook(hid.clone());
        }
        if let Some(sr) = &p.signal_root {
            vm.unpin_host_root(HostRoot {
                index: sr.index,
                generation: sr.generation,
                turn_id: sr.turn_id,
            });
        }
        let deferred_destroys = {
            let mut st = self.state.borrow_mut();
            for &k in &p.pinned_handles {
                if let Some(h) = st.handles.get_mut(&k) {
                    h.active_ops = h.active_ops.saturating_sub(1);
                }
            }
            let mut destroys = Vec::new();
            for &nk in &p.pinned_native {
                if let Some(d) = st.release_op_ref(nk) {
                    destroys.push(d);
                }
            }
            st.dec_resource(vm);
            destroys
        };
        for (vt, cid, handle) in deferred_destroys {
            if let Some(destroy) = vt.destroy_handle {
                unsafe { destroy(vt.userdata, cid, IbexHandleC::from(handle)) };
            }
        }
    }

    pub(super) fn js_dispose_handle(
        &self,
        vm: &mut Vm,
        module_id: u32,
        class_id: u16,
        this_val: Value,
    ) -> Result<Value, Value> {
        let Some(key) = self.read_handle_key(vm, module_id, class_id, this_val) else {
            return Err(vm.make_type_error("dispose() called on invalid native handle receiver"));
        };
        let to_release = {
            let mut st = self.state.borrow_mut();
            let (handle, wroot, no_active_ops) = {
                let Some(entry) = st.handles.get_mut(&key) else {
                    return Ok(Value::UNDEFINED);
                };
                if entry.disposed {
                    return Ok(Value::UNDEFINED);
                }
                entry.disposed = true;
                let wroot = HostRoot {
                    index: entry.weak_ref.index,
                    generation: entry.weak_ref.generation,
                    turn_id: entry.weak_ref.turn_id,
                };
                (entry.handle, wroot, entry.active_ops == 0)
            };
            let vtable = st.modules[module_id as usize].binding.vtable;
            if let Some(c) = st.class_live_counts.get_mut(&(module_id, class_id)) {
                *c = c.saturating_sub(1);
            }
            st.dec_resource(vm);
            let should_destroy = st.release_wrapper_ref((module_id, class_id, handle));
            if no_active_ops {
                st.handles.remove(&key);
            }
            Some((vtable, handle, wroot, should_destroy))
        };
        if let Some((vtable, handle, wroot, should_destroy)) = to_release {
            vm.unpin_host_root(wroot);
            if should_destroy && let Some(destroy) = vtable.destroy_handle {
                unsafe { destroy(vtable.userdata, class_id, IbexHandleC::from(handle)) };
            }
        }
        Ok(Value::UNDEFINED)
    }

    pub(crate) fn read_handle_key(
        &self,
        vm: &Vm,
        module_id: u32,
        class_id: u16,
        val: Value,
    ) -> Option<u64> {
        let atom = {
            let st = self.state.borrow();
            *st.modules.get(module_id as usize)?.class_atoms.get(&class_id)?
        };
        let ptr = val.as_ptr().filter(|_| val.is_object())?;
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        if hdr.kind() != Some(CellKind::Object) {
            return None;
        }
        let desc = vm.shapes.lookup(hdr.extra, atom)?;
        let n = read_own_slot(vm, ptr, desc.slot).as_f64()?;
        if !n.is_finite() || n < 1.0 {
            return None;
        }
        Some(n as u64)
    }

    /// Between-turn host pump:
    /// 1. Settles aborted async ops (rejecting once with `signal.reason`, invoking `cancel_async`
    ///    strictly on the session thread).
    /// 2. Drains `NativeInbox` async resolutions/rejections and bounded events (plus replay events).
    /// 3. Reclaims any unreachable native handle wrappers whose `WeakRef` was cleared by
    ///    `Vm::clear_weak_refs()`.
    ///
    /// Returns the number of items processed (aborts + completions + events + reclaimed handles).
    pub fn drain_turn(&self, vm: &mut Vm) -> Result<usize, VmError> {
        let mut count = 0usize;

        // 1. Process fired AbortSignals on the session thread.
        let aborted_ids: Vec<u64> = {
            let st = self.state.borrow();
            st.pending_async
                .iter()
                .filter_map(|(&op_id, p)| {
                    p.aborted_flag
                        .as_ref()
                        .filter(|f| f.load(Ordering::Acquire))
                        .map(|_| op_id)
                })
                .collect()
        };
        for op_id in aborted_ids {
            let entry = self.state.borrow_mut().pending_async.remove(&op_id);
            if let Some(p) = entry {
                let reason = p
                    .signal_root
                    .as_ref()
                    .and_then(|sr| vm.read_host_root(sr))
                    .map(|sv| read_signal_reason(vm, sv))
                    .unwrap_or_else(|| {
                        make_dom_exception(vm, "This operation was aborted", "AbortError")
                            .unwrap_or(Value::UNDEFINED)
                    });
                let vtable = self.state.borrow().modules[p.module_id as usize]
                    .binding
                    .vtable;
                if let Some(cancel) = vtable.cancel_async {
                    unsafe { cancel(vtable.userdata, p.cancel_token) };
                }
                self.release_pending_resources(vm, &p);
                let _ = vm.reject_host_promise(&p.promise, reason);
                count += 1;
            }
        }

        // 2. Drain inbox completions and events + any offline replay events.
        let mut batch = Vec::new();
        self.state.borrow().inbox.drain(&mut batch);
        let replay_events = self.state.borrow_mut().hooks.poll_replay_events();
        for (module_id, event_id, payload) in replay_events {
            batch.push(NativeInbound::Event {
                module_id,
                event_id,
                payload,
            });
        }

        for item in batch {
            match item {
                NativeInbound::AsyncResolve { token, payload } => {
                    let entry = self.state.borrow_mut().pending_async.remove(&token.op_id);
                    let Some(p) = entry else {
                        continue; // Already aborted/settled/revoked — drop cleanly!
                    };
                    let schema = self.state.borrow().modules[p.module_id as usize]
                        .binding
                        .schema
                        .clone();
                    self.state.borrow_mut().hooks.on_async_settled(
                        p.module_id,
                        p.op_decl_id,
                        Ok(&payload),
                    );
                    let mut reader = WireReader::new(&payload);
                    let mut codec = HostHandleCodec {
                        host: self,
                        module_id: p.module_id,
                        principal: p.principal.clone(),
                        used_keys: Vec::new(),
                        defer_error_destroy: false,
                        rejected_handles: Vec::new(),
                    };
                    let decoded =
                        decode_wire_to_js(vm, &schema, &p.ret_type, &mut reader, &mut codec, 0);
                    self.release_pending_resources(vm, &p);
                    match decoded {
                        Ok(val) => {
                            let _ = vm.resolve_host_promise(&p.promise, val);
                        }
                        Err(err) => {
                            let _ = vm.reject_host_promise(&p.promise, err);
                        }
                    }
                    count += 1;
                }
                NativeInbound::AsyncReject {
                    token,
                    code,
                    message,
                } => {
                    let entry = self.state.borrow_mut().pending_async.remove(&token.op_id);
                    let Some(p) = entry else {
                        continue;
                    };
                    self.state.borrow_mut().hooks.on_async_settled(
                        p.module_id,
                        p.op_decl_id,
                        Err((&code, &message)),
                    );
                    let err = make_native_error(vm, &code, &message);
                    self.release_pending_resources(vm, &p);
                    let _ = vm.reject_host_promise(&p.promise, err);
                    count += 1;
                }
                NativeInbound::Event {
                    module_id,
                    event_id,
                    payload,
                } => {
                    let (schema, ev_ty, listeners) = {
                        let mut st = self.state.borrow_mut();
                        let Some(m) = st.modules.get(module_id as usize) else {
                            continue;
                        };
                        let Some(ev) = m.binding.schema.find_event(event_id) else {
                            continue;
                        };
                        let schema = m.binding.schema.clone();
                        let ev_ty = ev.payload.clone();
                        st.hooks.on_event_delivered(module_id, event_id, &payload);
                        let list: Vec<(String, Value)> = st
                            .listeners
                            .get(&(module_id, event_id))
                            .map(|list| {
                                list.iter()
                                    .filter_map(|e| {
                                        vm.read_host_root(&e.callback)
                                            .map(|cb| (e.principal.clone(), cb))
                                    })
                                    .collect()
                            })
                            .unwrap_or_default();
                        (schema, ev_ty, list)
                    };
                    if listeners.is_empty() {
                        continue;
                    }
                    let base_root = vm.roots.handles.len();
                    let mut rooted_listeners = Vec::with_capacity(listeners.len());
                    for (principal, cb) in listeners {
                        rooted_listeners.push((principal, vm.push_root(cb)));
                    }
                    // Decode all listeners' payloads BEFORE invoking any callback so shared
                    // `NativeType::Handle` refcounts reach N before listener #1 can call `.dispose()`.
                    let mut deliveries = Vec::with_capacity(rooted_listeners.len());
                    let mut rejected_handles: Vec<(u16, OpaqueHandleId)> = Vec::new();
                    for (principal, r_cb) in rooted_listeners {
                        let mut reader = WireReader::new(&payload);
                        let mut codec = HostHandleCodec {
                            host: self,
                            module_id,
                            principal,
                            used_keys: Vec::new(),
                            defer_error_destroy: true,
                            rejected_handles: Vec::new(),
                        };
                        let decoded =
                            decode_wire_to_js(vm, &schema, &ev_ty, &mut reader, &mut codec, 0);
                        rejected_handles.extend(codec.rejected_handles);
                        if let Ok(js_payload) = decoded {
                            deliveries.push((r_cb, vm.push_root(js_payload)));
                        }
                    }
                    if !rejected_handles.is_empty() {
                        let vt = self.state.borrow().modules[module_id as usize].binding.vtable;
                        let mut seen = std::collections::HashSet::new();
                        for (cid, h) in rejected_handles {
                            if seen.insert((cid, h))
                                && !self.state.borrow().native_handles.contains_key(&(module_id, cid, h))
                                && let Some(destroy) = vt.destroy_handle
                            {
                                unsafe { destroy(vt.userdata, cid, IbexHandleC::from(h)) };
                            }
                        }
                    }
                    for (r_cb, r_payload) in deliveries {
                        let cb_live = vm.root_at(r_cb);
                        let p_live = vm.root_at(r_payload);
                        let _ = vm.call_value(cb_live, Value::UNDEFINED, &[p_live]);
                    }
                    vm.pop_roots(base_root);
                    count += 1;
                }
            }
        }

        // 3. Reclaim any native handles whose JS wrappers were cleared by `Vm::clear_weak_refs()`.
        count += self.reclaim_unreachable_handles(vm);
        Ok(count)
    }

    /// Deterministic between-turn `WeakRef` backstop: destroys any non-disposed native handle
    /// whose JS wrapper was cleared by `Vm::clear_weak_refs()` and has `active_ops == 0`.
    pub fn reclaim_unreachable_handles(&self, vm: &mut Vm) -> usize {
        let mut to_reclaim = Vec::new();
        {
            let st = self.state.borrow();
            for (&key, h) in &st.handles {
                if h.disposed || h.active_ops > 0 {
                    continue;
                }
                let alive = vm
                    .read_host_root(&h.weak_ref)
                    .and_then(|wr| vm.deref_weak_ref(wr))
                    .is_some();
                if !alive {
                    to_reclaim.push(key);
                }
            }
        }
        let mut reclaimed = 0usize;
        for key in to_reclaim {
            let removed = {
                let mut st = self.state.borrow_mut();
                if let Some(h) = st.handles.remove(&key) {
                    let vt = st.modules[h.module_id as usize].binding.vtable;
                    if let Some(c) = st.class_live_counts.get_mut(&(h.module_id, h.class_id)) {
                        *c = c.saturating_sub(1);
                    }
                    st.dec_resource(vm);
                    let should_destroy = st.release_wrapper_ref((h.module_id, h.class_id, h.handle));
                    Some((vt, h, should_destroy))
                } else {
                    None
                }
            };
            if let Some((vt, h, should_destroy)) = removed {
                vm.unpin_host_root(h.weak_ref);
                let _ = h.external_bytes;
                if should_destroy && let Some(destroy) = vt.destroy_handle {
                    unsafe { destroy(vt.userdata, h.class_id, IbexHandleC::from(h.handle)) };
                }
                reclaimed += 1;
            }
        }
        reclaimed
    }

    /// Convenience helper for standalone callers: clears unreachable `WeakRef`s between turns
    /// and destroys their underlying native handles deterministically.
    pub fn gc_and_reclaim_handles(&self, vm: &mut Vm) -> Result<usize, VmError> {
        let _ = vm.clear_weak_refs()?;
        Ok(self.reclaim_unreachable_handles(vm))
    }

    /// Advance `revocation_epoch`, revoke all minted native module `HostCap`s, cancel all
    /// in-flight async calls, destroy all live native handles, and detach event listeners.
    pub fn revoke_all(&self, vm: &mut Vm) {
        let (caps, pending, handles, unique_native, listeners, modules_vtable) = {
            let mut st = self.state.borrow_mut();
            st.revocation_epoch = st.revocation_epoch.wrapping_add(1).max(1);
            st.inbox.set_revocation_epoch(st.revocation_epoch);
            let caps = core::mem::take(&mut st.minted_caps);
            st.principal_caps.clear();
            let pending: Vec<PendingAsync> = st.pending_async.drain().map(|(_, p)| p).collect();
            let handles: Vec<LiveHandle> = st.handles.drain().map(|(_, h)| h).collect();
            let unique_native: Vec<(u32, u16, OpaqueHandleId)> =
                st.native_handles.drain().map(|(nk, _)| nk).collect();
            st.class_live_counts.clear();
            let listeners: Vec<((u32, u16), Vec<EventListenerEntry>)> =
                st.listeners.drain().collect();
            let vtables: Vec<crate::c_abi::IbexNativeVTable> =
                st.modules.iter().map(|m| m.binding.vtable).collect();
            (caps, pending, handles, unique_native, listeners, vtables)
        };

        for slot in caps {
            vm.revoke_cap(slot);
        }

        for p in pending {
            let vt = modules_vtable[p.module_id as usize];
            if let Some(cancel) = vt.cancel_async {
                unsafe { cancel(vt.userdata, p.cancel_token) };
            }
            if let Some(hid) = &p.abort_hook {
                unregister_abort_hook(hid.clone());
            }
            if let Some(sr) = p.signal_root {
                vm.unpin_host_root(sr);
            }
            self.state.borrow_mut().dec_resource(vm);
            let err = make_native_error(vm, "SecurityError", "native module capability revoked");
            let _ = vm.reject_host_promise(&p.promise, err);
        }

        for h in handles {
            if !h.disposed {
                vm.unpin_host_root(h.weak_ref);
                self.state.borrow_mut().dec_resource(vm);
            }
        }
        // Destroy each unique native handle strictly once AFTER all async ops are cancelled.
        for (mid, cid, handle) in unique_native {
            let vt = modules_vtable[mid as usize];
            if let Some(destroy) = vt.destroy_handle {
                unsafe { destroy(vt.userdata, cid, IbexHandleC::from(handle)) };
            }
        }

        for ((mid, eid), list) in listeners {
            if !list.is_empty() {
                for entry in list {
                    vm.unpin_host_root(entry.callback);
                }
                let vt = modules_vtable[mid as usize];
                if let Some(obs) = vt.observe_event {
                    unsafe { obs(vt.userdata, eid, 0) };
                }
            }
        }
    }

    /// Close the inbox and tear down all native resources cleanly before `Vm::drop`.
    /// Any background Swift/Kotlin worker still holding a retained `IbexNativeInbox*` will
    /// observe `ibex_async_resolve` / `ibex_emit_event` returning `0` with zero UAF!
    pub fn teardown(&self, vm: &mut Vm) {
        self.state.borrow().inbox.close();
        self.revoke_all(vm);
        let proto_roots: Vec<HostRoot> = {
            let mut st = self.state.borrow_mut();
            let mut out = Vec::new();
            for m in &mut st.modules {
                out.extend(m.class_protos.drain().map(|(_, r)| r));
            }
            if let Some(sr) = st.sub_proto.take() {
                out.push(sr);
            }
            out
        };
        for r in proto_roots {
            vm.unpin_host_root(r);
        }
    }
}
