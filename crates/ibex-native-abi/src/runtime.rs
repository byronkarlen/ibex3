//! VM runtime binding for direct Swift 6 / Kotlin native modules (`LLP 0011`):
//!
//! - Mints frozen, revocable `HostCap` module functions, ES class constructors/prototypes
//!   with unforgeable `#private` hidden-atom `OpaqueHandleId` slots, `dispose()` /
//!   `[Symbol.dispose]()`, and bounded `addListener` / `removeAllListeners` event APIs.
//! - Runs host policy / grant / `DeliveryJournal` hooks in Rust BEFORE crossing FFI.
//! - Supports `AbortSignal` cancellation (settled once with `signal.reason`, calling
//!   `cancel_async` strictly on the session thread — never inside `AbortHookTable::fire`).
//! - Uses deterministic between-turn `WeakRef` backstop (`reclaim_unreachable_handles`)
//!   and `HostEnv::inc_live_resources` / `dec_live_resources` so live native handles or
//!   in-flight async calls fail closed on `save_snapshot`.
//!
//! @ref LLP 0011#layer-a--ibex3cratesibex-native-abi-opt-in-mechanism-0-bytes-in-bare-ibex-vm — NativeModuleHost runtime
//! @ref LLP 0011#layer-b--exact3-integration-jsibex-session--modulesschema — pre-FFI policy & journal hooks

use crate::c_abi::{
    IbexCallContextC, IbexHandleC, IbexNativeInbox, IbexWireOut, MarshaledWireSlice,
    NativeModuleBinding,
};
use crate::helpers::{
    HostHandleCodec, ensure_symbol_dispose, extract_abort_signal_option, make_native_error,
    make_rejected_promise, make_resolved_promise, read_signal_reason,
};
use crate::inbox::{IbexAsyncTokenC, NativeInbound, NativeInbox};
use crate::schema::{CallOrigin, ClassDecl, EventDecl, NativeModuleSchema, NativeType, OpDecl};
use crate::wire::{
    HandleCodec, WirePayload, WireReader, WireWriter, decode_wire_to_js, encode_js_value,
};
use ibex_heap::{CellHeader, CellKind};
use ibex_seam::OpaqueHandleId;
use ibex_value::{HeapPtr32, SymbolId, Value};
use ibex_vm::descriptor::freeze_object;
use ibex_vm::object::{alloc_object_with_proto, put_own_prop_unchecked, read_own_slot};
use ibex_vm::promise::{PROMISE_REJECTED, settle_promise};
use ibex_vm::{CapSlot, HostPromise, HostRoot, Vm, VmError};
use ibex_web_core::{
    AbortHookId, is_signal_aborted, make_dom_exception, register_abort_hook, unregister_abort_hook,
};
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

/// Decision returned by [`NativeHostHooks::before_call`] BEFORE crossing FFI.
pub enum NativeCallDecision {
    /// Proceed with dispatching to the native vtable using this host-minted context.
    Allow(IbexCallContextC),
    /// Reject/throw immediately in Rust without touching the native vtable.
    Deny { code: String, message: String },
    /// Satisfy the call directly from an offline replay journal (never touches native!).
    ReplayOk(WirePayload),
    /// Reject/throw directly from an offline replay journal (never touches native!).
    ReplayErr { code: String, message: String },
}

/// Optional host policy, grant, and `DeliveryJournal` hook surface invoked strictly in Rust.
pub trait NativeHostHooks {
    fn before_call(
        &mut self,
        _module_id: u32,
        _module_name: &str,
        _op: &OpDecl,
        _args: &WirePayload,
        default_ctx: IbexCallContextC,
    ) -> NativeCallDecision {
        NativeCallDecision::Allow(default_ctx)
    }

    /// Principal-attributed admission hook invoked BEFORE crossing FFI (`LLP 0013.000`).
    /// Default delegates to [`Self::before_call`].
    ///
    /// @ref LLP 0013.000#23-cratesibex-native-abisrcruntimers-per-package-principal-attribution--shared-class-prototypes — principal-attributed before_call
    fn before_call_for_principal(
        &mut self,
        _principal: &str,
        module_id: u32,
        module_name: &str,
        op: &OpDecl,
        args: &WirePayload,
        default_ctx: IbexCallContextC,
    ) -> NativeCallDecision {
        self.before_call(module_id, module_name, op, args, default_ctx)
    }

    /// Principal-attributed admission hook invoked BEFORE registering an event listener (`addListener`).
    /// Returning `Err((code, message))` rejects the subscription without touching `observe_event`.
    fn before_subscribe_for_principal(
        &mut self,
        _principal: &str,
        _module_id: u32,
        _module_name: &str,
        _event: &EventDecl,
    ) -> Result<(), (String, String)> {
        Ok(())
    }

    fn on_sync_result(
        &mut self,
        _module_id: u32,
        _op_id: u16,
        _result: Result<&WirePayload, (&str, &str)>,
    ) {
    }

    fn on_async_settled(
        &mut self,
        _module_id: u32,
        _op_id: u16,
        _result: Result<&WirePayload, (&str, &str)>,
    ) {
    }

    fn on_event_delivered(&mut self, _module_id: u32, _event_id: u16, _payload: &WirePayload) {}

    /// Return any replayed native events scheduled for the current turn (offline replay mode).
    fn poll_replay_events(&mut self) -> Vec<(u32, u16, WirePayload)> {
        Vec::new()
    }
}

struct NoopHooks;
impl NativeHostHooks for NoopHooks {}

pub(crate) struct RegisteredModule {
    pub(crate) binding: NativeModuleBinding,
    pub(crate) class_protos: HashMap<u16, HostRoot>,
    pub(crate) class_atoms: HashMap<u16, u32>,
}

pub(crate) struct LiveHandle {
    pub(crate) module_id: u32,
    pub(crate) class_id: u16,
    pub(crate) principal: String,
    pub(crate) handle: OpaqueHandleId,
    pub(crate) weak_ref: HostRoot,
    pub(crate) external_bytes: usize,
    pub(crate) active_ops: u32,
    pub(crate) disposed: bool,
}

pub(crate) struct PendingAsync {
    pub(crate) module_id: u32,
    pub(crate) op_decl_id: u16,
    pub(crate) principal: String,
    pub(crate) ret_type: NativeType,
    pub(crate) cancel_token: u64,
    pub(crate) promise: HostPromise,
    pub(crate) aborted_flag: Option<Arc<AtomicBool>>,
    pub(crate) abort_hook: Option<AbortHookId>,
    pub(crate) signal_root: Option<HostRoot>,
    pub(crate) pinned_handles: Vec<u64>,
    pub(crate) pinned_native: Vec<(u32, u16, OpaqueHandleId)>,
}

#[derive(Copy, Clone, Debug, Default)]
pub(crate) struct NativeHandleRef {
    pub(crate) live_wrappers: usize,
    pub(crate) active_ops: usize,
}

pub(crate) struct EventListenerEntry {
    pub(crate) id: u64,
    pub(crate) principal: String,
    pub(crate) callback: HostRoot,
}

pub(crate) struct HostState {
    session_id: u64,
    session_gen: u64,
    revocation_epoch: u64,
    next_request_id: u64,
    next_op_id: u64,
    next_cancel_token: u64,
    pub(crate) next_handle_key: u64,
    pub(crate) next_listener_id: u64,
    in_sync_call: bool,
    inbox: NativeInbox,
    pub(crate) modules: Vec<RegisteredModule>,
    module_by_name: HashMap<String, u32>,
    pub(crate) handles: HashMap<u64, LiveHandle>,
    pub(crate) native_handles: HashMap<(u32, u16, OpaqueHandleId), NativeHandleRef>,
    pub(crate) class_live_counts: HashMap<(u32, u16), u32>,
    pub(crate) pending_async: HashMap<u64, PendingAsync>,
    pub(crate) listeners: HashMap<(u32, u16), Vec<EventListenerEntry>>,
    pub(crate) minted_caps: Vec<CapSlot>,
    pub(crate) principal_caps: HashMap<String, Vec<CapSlot>>,
    pub(crate) sub_proto: Option<HostRoot>,
    pub(crate) sub_atoms: Option<(u32, u32, u32)>,
    pub(crate) max_listeners_per_principal: usize,
    live_resources_held: usize,
    pub(crate) hooks: Box<dyn NativeHostHooks>,
    wake_cb: Option<Arc<dyn Fn() + Send + Sync>>,
}

impl HostState {
    fn alloc_ctx(&mut self, origin: CallOrigin) -> IbexCallContextC {
        let req = self.next_request_id;
        self.next_request_id = self.next_request_id.wrapping_add(1).max(1);
        IbexCallContextC::new(
            self.session_id,
            self.session_gen,
            self.revocation_epoch,
            req,
            origin,
            false,
            true,
        )
    }

    pub(crate) fn inc_resource(&mut self, vm: &Vm) {
        self.live_resources_held += 1;
        vm.abort_hooks.inc_live_resources();
    }

    pub(crate) fn dec_resource(&mut self, vm: &Vm) {
        if self.live_resources_held > 0 {
            self.live_resources_held -= 1;
            vm.abort_hooks.dec_live_resources();
        }
    }

    pub(crate) fn record_principal_cap(&mut self, principal: &str, slot: CapSlot) {
        self.minted_caps.push(slot);
        self.principal_caps
            .entry(principal.to_owned())
            .or_default()
            .push(slot);
    }

    /// Decrement `live_wrappers` for a native handle; returns `true` iff both `live_wrappers`
    /// and `active_ops` have reached `0` and the caller must invoke `vtable.destroy_handle`.
    pub(crate) fn release_wrapper_ref(&mut self, nk: (u32, u16, OpaqueHandleId)) -> bool {
        if let Some(rc) = self.native_handles.get_mut(&nk) {
            rc.live_wrappers = rc.live_wrappers.saturating_sub(1);
            if rc.live_wrappers == 0 && rc.active_ops == 0 {
                self.native_handles.remove(&nk);
                return true;
            }
        }
        false
    }

    /// Decrement `active_ops` for a native handle; returns `Some((vtable, class_id, handle))`
    /// iff both `live_wrappers` and `active_ops` have reached `0` (deferred teardown).
    pub(crate) fn release_op_ref(
        &mut self,
        nk: (u32, u16, OpaqueHandleId),
    ) -> Option<(crate::c_abi::IbexNativeVTable, u16, OpaqueHandleId)> {
        if let Some(rc) = self.native_handles.get_mut(&nk) {
            rc.active_ops = rc.active_ops.saturating_sub(1);
            if rc.live_wrappers == 0 && rc.active_ops == 0 {
                self.native_handles.remove(&nk);
                let vt = self.modules.get(nk.0 as usize)?.binding.vtable;
                return Some((vt, nk.1, nk.2));
            }
        }
        None
    }
}

/// Host runtime managing registered native modules, handles, async completions, and events
/// for a single `ibex_vm::Vm` / session instance.
#[derive(Clone)]
pub struct NativeModuleHost {
    pub(crate) state: Rc<RefCell<HostState>>,
}

impl NativeModuleHost {
    pub fn new(session_id: u64, session_gen: u64, revocation_epoch: u64) -> Self {
        Self::with_hooks(session_id, session_gen, revocation_epoch, Box::new(NoopHooks))
    }

    pub fn with_hooks(
        session_id: u64,
        session_gen: u64,
        revocation_epoch: u64,
        hooks: Box<dyn NativeHostHooks>,
    ) -> Self {
        let inbox = NativeInbox::new(session_id, session_gen, revocation_epoch);
        Self {
            state: Rc::new(RefCell::new(HostState {
                session_id,
                session_gen,
                revocation_epoch,
                next_request_id: 1,
                next_op_id: 1,
                next_cancel_token: 1,
                next_handle_key: 1,
                next_listener_id: 1,
                in_sync_call: false,
                inbox,
                modules: Vec::new(),
                module_by_name: HashMap::new(),
                handles: HashMap::new(),
                native_handles: HashMap::new(),
                class_live_counts: HashMap::new(),
                pending_async: HashMap::new(),
                listeners: HashMap::new(),
                minted_caps: Vec::new(),
                principal_caps: HashMap::new(),
                sub_proto: None,
                sub_atoms: None,
                max_listeners_per_principal: crate::helpers::DEFAULT_MAX_LISTENERS_PER_PRINCIPAL,
                live_resources_held: 0,
                hooks,
                wake_cb: None,
            })),
        }
    }

    /// Borrow a clone of the thread-safe, closable [`NativeInbox`].
    pub fn inbox(&self) -> NativeInbox {
        self.state.borrow().inbox.clone()
    }

    /// Install an optional cross-thread wakeup callback triggered when async completions,
    /// events, or aborts become ready.
    pub fn set_wake(&self, wake: Option<Arc<dyn Fn() + Send + Sync>>) {
        let mut st = self.state.borrow_mut();
        st.wake_cb = wake.clone();
        st.inbox.set_wake(wake);
    }

    /// Register a validated [`NativeModuleBinding`], returning its assigned `module_id`.
    pub fn register_module(&self, binding: NativeModuleBinding) -> Result<u32, String> {
        let mut st = self.state.borrow_mut();
        let name = binding.schema.module_name.clone();
        if st.module_by_name.contains_key(&name) {
            return Err(format!("native module '{name}' is already registered"));
        }
        let module_id = st.modules.len() as u32;
        for ev in &binding.schema.events {
            st.inbox
                .configure_event_ring(module_id, ev.event_id, ev.overflow, ev.capacity);
        }
        st.modules.push(RegisteredModule {
            binding,
            class_protos: HashMap::new(),
            class_atoms: HashMap::new(),
        });
        st.module_by_name.insert(name, module_id);
        Ok(module_id)
    }

    pub fn module_id_by_name(&self, name: &str) -> Option<u32> {
        self.state.borrow().module_by_name.get(name).copied()
    }

    pub fn has_pending_work(&self) -> bool {
        let st = self.state.borrow();
        if st.inbox.has_pending() {
            return true;
        }
        st.pending_async.values().any(|p| {
            p.aborted_flag
                .as_ref()
                .is_some_and(|f| f.load(Ordering::Acquire))
        })
    }

    pub fn pending_async_count(&self) -> usize {
        self.state.borrow().pending_async.len()
    }

    pub fn live_handle_count(&self) -> usize {
        self.state
            .borrow()
            .handles
            .values()
            .filter(|h| !h.disposed)
            .count()
    }

    /// Build a frozen, null-prototype JS module namespace object (`exact:mod/<name>`) attributed to
    /// `"app"` (convenience wrapper over [`Self::build_module_namespace_for_principal`]).
    pub fn build_module_namespace(
        &self,
        vm: &mut Vm,
        module_name: &str,
    ) -> Result<Value, VmError> {
        self.build_module_namespace_for_principal(vm, module_name, "app")
    }

    /// Build a frozen, null-prototype JS module namespace object (`exact:mod/<name>`) attributed to
    /// `principal` (e.g., `"app"`, `"pkg-a@1.0.0"`), sharing per-module class prototypes safely across
    /// multiple packages without exposing constructor authority on shared prototypes.
    ///
    /// @ref LLP 0013.000#23-cratesibex-native-abisrcruntimers-per-package-principal-attribution--shared-class-prototypes — per-package native module namespace binding
    pub fn build_module_namespace_for_principal(
        &self,
        vm: &mut Vm,
        module_name: &str,
        principal: &str,
    ) -> Result<Value, VmError> {
        let (module_id, schema) = {
            let st = self.state.borrow();
            let Some(&mid) = st.module_by_name.get(module_name) else {
                return Err(VmError::Internal(format!(
                    "native module '{module_name}' is not registered"
                )));
            };
            (mid, st.modules[mid as usize].binding.schema.clone())
        };

        let sym_dispose = ensure_symbol_dispose(vm)?;
        let ns_ptr = alloc_object_with_proto(vm, HeapPtr32::NULL, 32)
            .map_err(|_| VmError::OutOfMemory)?;
        let r_ns = vm.push_root(Value::from_object(ns_ptr));

        // 1. Set up ES classes (shared prototype + private atom + per-package ctor).
        for cls in &schema.classes {
            if let Err(e) =
                self.build_class(vm, module_id, &schema, cls, sym_dispose, r_ns, principal)
            {
                vm.pop_roots(r_ns);
                return Err(e);
            }
        }

        // 2. Module-level functions (class_id == None).
        for op in schema.ops.iter().filter(|o| o.class_id.is_none()) {
            let host_clone = self.clone();
            let op_id = op.op_id;
            let fn_name = op.name.clone();
            let p_owned = principal.to_owned();
            let (fn_val, slot) = vm
                .mint_host_cap(
                    &fn_name,
                    Box::new(move |vm, _slot, args| {
                        host_clone.invoke_op(vm, module_id, op_id, &p_owned, None, args)
                    }),
                )
                .inspect_err(|_| vm.pop_roots(r_ns))?;
            self.state.borrow_mut().record_principal_cap(principal, slot);
            let r_fn = vm.push_root(fn_val);
            let atom = vm.roots.atoms.intern(&op.name);
            let ns_live = vm.root_at(r_ns).as_ptr().unwrap();
            let fv_live = vm.root_at(r_fn);
            vm.pop_roots(r_fn);
            put_own_prop_unchecked(vm, ns_live, atom, fv_live).map_err(|_| {
                vm.pop_roots(r_ns);
                VmError::OutOfMemory
            })?;
        }

        // 3. Event subscription APIs (`addListener` / `removeAllListeners`) scoped to `principal`.
        if !schema.events.is_empty() {
            let host_add = self.clone();
            let p_add = principal.to_owned();
            let (add_val, add_slot) = vm
                .mint_host_cap(
                    "addListener",
                    Box::new(move |vm, _slot, args| {
                        host_add.js_add_listener(vm, module_id, &p_add, args)
                    }),
                )
                .inspect_err(|_| vm.pop_roots(r_ns))?;
            self.state.borrow_mut().record_principal_cap(principal, add_slot);
            let r_add = vm.push_root(add_val);
            let a_add = vm.roots.atoms.intern("addListener");
            let ns_live = vm.root_at(r_ns).as_ptr().unwrap();
            let av_live = vm.root_at(r_add);
            vm.pop_roots(r_add);
            put_own_prop_unchecked(vm, ns_live, a_add, av_live).map_err(|_| {
                vm.pop_roots(r_ns);
                VmError::OutOfMemory
            })?;

            let host_rem = self.clone();
            let p_rem = principal.to_owned();
            let (rem_val, rem_slot) = vm
                .mint_host_cap(
                    "removeAllListeners",
                    Box::new(move |vm, _slot, args| {
                        host_rem.js_remove_all_listeners(vm, module_id, &p_rem, args)
                    }),
                )
                .inspect_err(|_| vm.pop_roots(r_ns))?;
            self.state.borrow_mut().record_principal_cap(principal, rem_slot);
            let r_rem = vm.push_root(rem_val);
            let a_rem = vm.roots.atoms.intern("removeAllListeners");
            let ns_live = vm.root_at(r_ns).as_ptr().unwrap();
            let rv_live = vm.root_at(r_rem);
            vm.pop_roots(r_rem);
            put_own_prop_unchecked(vm, ns_live, a_rem, rv_live).map_err(|_| {
                vm.pop_roots(r_ns);
                VmError::OutOfMemory
            })?;
        }

        let ns_final = vm.root_at(r_ns);
        vm.pop_roots(r_ns);
        freeze_object(vm, ns_final.as_ptr().unwrap());
        Ok(ns_final)
    }

    #[allow(clippy::too_many_arguments)]
    fn build_class(
        &self,
        vm: &mut Vm,
        module_id: u32,
        schema: &NativeModuleSchema,
        cls: &ClassDecl,
        sym_dispose: SymbolId,
        r_ns: usize,
        principal: &str,
    ) -> Result<(), VmError> {
        let existing_proto = {
            let st = self.state.borrow();
            st.modules[module_id as usize]
                .class_protos
                .get(&cls.class_id)
                .and_then(|r| vm.read_host_root(r))
        };
        let ctor_op: Option<&OpDecl> = schema
            .ops
            .iter()
            .find(|o| o.class_id == Some(cls.class_id) && o.is_constructor);

        let r_proto = if let Some(proto_v) = existing_proto {
            vm.push_root(proto_v)
        } else {
            let op_proto = vm.roots.intrinsics.object_proto;
            let proto_ptr = alloc_object_with_proto(vm, op_proto, 16)
                .map_err(|_| VmError::OutOfMemory)?;
            let r_proto = vm.push_root(Value::from_object(proto_ptr));
            let priv_atom = vm.roots.atoms.alloc_private_atom();
            {
                let mut st = self.state.borrow_mut();
                let m = &mut st.modules[module_id as usize];
                m.class_atoms.insert(cls.class_id, priv_atom);
                let proto_root = vm.pin_host_root(vm.root_at(r_proto), 0);
                m.class_protos.insert(cls.class_id, proto_root);
            }
            let host_disp = self.clone();
            let class_id = cls.class_id;
            let (disp_val, disp_slot) = vm
                .mint_host_method_cap(
                    "dispose",
                    Box::new(move |vm, _slot, this_val, _args| {
                        host_disp.js_dispose_handle(vm, module_id, class_id, this_val)
                    }),
                )
                .inspect_err(|_| vm.pop_roots(r_proto))?;
            self.state.borrow_mut().minted_caps.push(disp_slot);
            let r_disp = vm.push_root(disp_val);
            let a_disp = vm.roots.atoms.intern("dispose");
            let a_sym = vm.roots.atoms.intern_symbol(sym_dispose);
            for a in [a_disp, a_sym] {
                let p = vm.root_at(r_proto).as_ptr().unwrap();
                let dv = vm.root_at(r_disp);
                put_own_prop_unchecked(vm, p, a, dv).map_err(|_| {
                    vm.pop_roots(r_proto);
                    VmError::OutOfMemory
                })?;
            }
            vm.pop_roots(r_disp);

            for op in schema
                .ops
                .iter()
                .filter(|o| o.class_id == Some(cls.class_id) && !o.is_constructor)
            {
                let host_m = self.clone();
                let op_id = op.op_id;
                let (m_val, m_slot) = vm
                    .mint_host_method_cap(
                        &op.name,
                        Box::new(move |vm, _slot, this_val, args| {
                            host_m.invoke_op(vm, module_id, op_id, "app", Some(this_val), args)
                        }),
                    )
                    .inspect_err(|_| vm.pop_roots(r_proto))?;
                self.state.borrow_mut().minted_caps.push(m_slot);
                let r_m = vm.push_root(m_val);
                let atom = vm.roots.atoms.intern(&op.name);
                let p_live = vm.root_at(r_proto).as_ptr().unwrap();
                let mv_live = vm.root_at(r_m);
                vm.pop_roots(r_m);
                put_own_prop_unchecked(vm, p_live, atom, mv_live).map_err(|_| {
                    vm.pop_roots(r_proto);
                    VmError::OutOfMemory
                })?;
            }

            // Shared proto.constructor MUST NOT grant ambient constructor authority across packages!
            let cname = cls.name.clone();
            let (illegal_ctor, illegal_slot) = vm
                .mint_host_cap(
                    &cls.name,
                    Box::new(move |vm, _slot, _args| {
                        Err(vm.make_type_error(&format!("Illegal constructor: {cname}")))
                    }),
                )
                .inspect_err(|_| vm.pop_roots(r_proto))?;
            self.state.borrow_mut().minted_caps.push(illegal_slot);
            let r_ic = vm.push_root(illegal_ctor);
            let a_ctor = vm.roots.atoms.intern("constructor");
            let p_live = vm.root_at(r_proto).as_ptr().unwrap();
            let ic_live = vm.root_at(r_ic);
            vm.pop_roots(r_ic);
            put_own_prop_unchecked(vm, p_live, a_ctor, ic_live).map_err(|_| {
                vm.pop_roots(r_proto);
                VmError::OutOfMemory
            })?;
            freeze_object(vm, vm.root_at(r_proto).as_ptr().unwrap());
            r_proto
        };

        // Per-package constructor HostCap function pointing `.prototype` to the shared frozen proto.
        let proto_val = vm.root_at(r_proto);
        let (ctor_val, ctor_slot) = if let Some(cop) = ctor_op {
            let host_c = self.clone();
            let op_id = cop.op_id;
            let p_owned = principal.to_owned();
            vm.mint_host_ctor_cap(
                &cls.name,
                proto_val,
                Box::new(move |vm, _slot, args| {
                    host_c.invoke_op(vm, module_id, op_id, &p_owned, None, args)
                }),
            )
            .inspect_err(|_| vm.pop_roots(r_proto))?
        } else {
            let cname = cls.name.clone();
            vm.mint_host_ctor_cap(
                &cls.name,
                proto_val,
                Box::new(move |vm, _slot, _args| {
                    Err(vm.make_type_error(&format!("Illegal constructor: {cname}")))
                }),
            )
            .inspect_err(|_| vm.pop_roots(r_proto))?
        };
        self.state.borrow_mut().record_principal_cap(principal, ctor_slot);
        let r_ctor = vm.push_root(ctor_val);
        let a_cls = vm.roots.atoms.intern(&cls.name);
        let ns_live = vm.root_at(r_ns).as_ptr().unwrap();
        let cv_live = vm.root_at(r_ctor);
        vm.pop_roots(r_proto);
        put_own_prop_unchecked(vm, ns_live, a_cls, cv_live).map_err(|_| VmError::OutOfMemory)?;
        Ok(())
    }

    fn invoke_op(
        &self,
        vm: &mut Vm,
        module_id: u32,
        op_id: u16,
        principal: &str,
        this_val: Option<Value>,
        args: &[Value],
    ) -> Result<Value, Value> {
        let (schema, vtable, op) = {
            let st = self.state.borrow();
            if st.in_sync_call {
                return Err(vm.make_type_error("re-entrant native module sync call refused"));
            }
            let m = &st.modules[module_id as usize];
            let Some(op) = m.binding.schema.find_op(op_id).cloned() else {
                return Err(vm.make_type_error("unknown native module operation"));
            };
            (m.binding.schema.clone(), m.binding.vtable, op)
        };

        // 1. Encode positional arguments into IBW1 (and track any Handle keys used in async calls).
        let mut writer = WireWriter::new();
        let mut codec = HostHandleCodec {
            host: self,
            module_id,
            principal: principal.to_owned(),
            used_keys: Vec::new(),
            defer_error_destroy: false,
            rejected_handles: Vec::new(),
        };

        let mut effective_principal = principal.to_owned();
        let mut arg_offset = 0usize;
        if let Some(tv) = this_val
            && let Some(cid) = op.class_id
            && !op.is_constructor
        {
            let cls_name = schema
                .find_class_by_id(cid)
                .map(|c| c.name.as_str())
                .ok_or_else(|| vm.make_type_error("unknown native class"))?;
            let h = codec.unwrap_handle(vm, tv, cls_name)?;
            if let Some(&recv_key) = codec.used_keys.first()
                && let Some(lh) = self.state.borrow().handles.get(&recv_key)
            {
                effective_principal = lh.principal.clone();
                codec.principal = effective_principal.clone();
            }
            let idx = writer
                .push_handle(h)
                .map_err(|e| vm.make_range_error(&e.to_string()))?;
            writer
                .write_u16(idx)
                .map_err(|e| vm.make_range_error(&e.to_string()))?;
            // Skip param 0 if schema explicitly listed receiver as first param, else encode all params.
            if op
                .params
                .first()
                .is_some_and(|p| matches!(&p.ty, NativeType::Handle(c) if c == cls_name))
            {
                arg_offset = 1;
            }
        }

        let explicit_params = &op.params[arg_offset..];
        for (i, param) in explicit_params.iter().enumerate() {
            let val = args.get(i).copied().unwrap_or(Value::UNDEFINED);
            encode_js_value(vm, &schema, &param.ty, val, &mut writer, &mut codec, 0)?;
        }

        // Check optional trailing `{ signal?: AbortSignal }` for async operations.
        let opt_signal = if op.is_async {
            extract_abort_signal_option(vm, args.get(explicit_params.len()).copied())?
        } else {
            None
        };

        let used_keys = codec.used_keys;
        let payload = writer.finish();

        // 2. Consult host policy / grant / DeliveryJournal hook BEFORE touching native vtable.
        let decision = {
            let mut st = self.state.borrow_mut();
            let default_ctx = st.alloc_ctx(CallOrigin::App);
            st.hooks.before_call_for_principal(
                &effective_principal,
                module_id,
                &schema.module_name,
                &op,
                &payload,
                default_ctx,
            )
        };

        if !op.is_async {
            return self.exec_sync(
                vm,
                module_id,
                &effective_principal,
                &schema,
                &vtable,
                &op,
                &payload,
                decision,
            );
        }

        self.exec_async(
            vm,
            module_id,
            &effective_principal,
            &schema,
            &vtable,
            &op,
            &payload,
            decision,
            opt_signal,
            used_keys,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn exec_sync(
        &self,
        vm: &mut Vm,
        module_id: u32,
        principal: &str,
        schema: &NativeModuleSchema,
        vtable: &crate::c_abi::IbexNativeVTable,
        op: &OpDecl,
        args_payload: &WirePayload,
        decision: NativeCallDecision,
    ) -> Result<Value, Value> {
        let out_payload = match decision {
            NativeCallDecision::Deny { code, message } => {
                return Err(make_native_error(vm, &code, &message));
            }
            NativeCallDecision::ReplayOk(p) => p,
            NativeCallDecision::ReplayErr { code, message } => {
                return Err(make_native_error(vm, &code, &message));
            }
            NativeCallDecision::Allow(ctx) => {
                let Some(invoke_sync) = vtable.invoke_sync else {
                    return Err(vm.make_type_error("native module has no invoke_sync entry point"));
                };
                let marshaled = MarshaledWireSlice::from_payload(args_payload);
                let c_slice = marshaled.as_c_slice();
                let mut out_buf = IbexWireOut::default();

                self.state.borrow_mut().in_sync_call = true;
                let status = unsafe {
                    invoke_sync(vtable.userdata, op.op_id, &ctx, &c_slice, &mut out_buf)
                };
                self.state.borrow_mut().in_sync_call = false;

                if status != 0 {
                    let (code, msg) = out_buf
                        .error
                        .unwrap_or_else(|| ("NativeError".to_owned(), format!("sync error {status}")));
                    self.state
                        .borrow_mut()
                        .hooks
                        .on_sync_result(module_id, op.op_id, Err((&code, &msg)));
                    return Err(make_native_error(vm, &code, &msg));
                }
                self.state
                    .borrow_mut()
                    .hooks
                    .on_sync_result(module_id, op.op_id, Ok(&out_buf.payload));
                out_buf.payload
            }
        };

        let mut reader = WireReader::new(&out_payload);
        let mut codec = HostHandleCodec {
            host: self,
            module_id,
            principal: principal.to_owned(),
            used_keys: Vec::new(),
            defer_error_destroy: false,
            rejected_handles: Vec::new(),
        };
        decode_wire_to_js(vm, schema, &op.ret, &mut reader, &mut codec, 0)
    }

    #[allow(clippy::too_many_arguments)]
    fn exec_async(
        &self,
        vm: &mut Vm,
        module_id: u32,
        principal: &str,
        schema: &NativeModuleSchema,
        vtable: &crate::c_abi::IbexNativeVTable,
        op: &OpDecl,
        args_payload: &WirePayload,
        decision: NativeCallDecision,
        opt_signal: Option<Value>,
        used_keys: Vec<u64>,
    ) -> Result<Value, Value> {
        let r_sig = opt_signal.map(|s| vm.push_root(s));
        let live_sig = r_sig.map(|r| vm.root_at(r));

        // Pre-aborted AbortSignal -> return immediately rejected Promise, never crossing FFI!
        if let Some(sig_v) = live_sig
            && is_signal_aborted(vm, sig_v)
        {
            let reason = read_signal_reason(vm, sig_v);
            if let Some(r) = r_sig {
                vm.pop_roots(r);
            }
            return make_rejected_promise(vm, reason);
        }

        match decision {
            NativeCallDecision::Deny { code, message }
            | NativeCallDecision::ReplayErr { code, message } => {
                if let Some(r) = r_sig {
                    vm.pop_roots(r);
                }
                let err = make_native_error(vm, &code, &message);
                make_rejected_promise(vm, err)
            }
            NativeCallDecision::ReplayOk(payload) => {
                if let Some(r) = r_sig {
                    vm.pop_roots(r);
                }
                let mut reader = WireReader::new(&payload);
                let mut codec = HostHandleCodec {
                    host: self,
                    module_id,
                    principal: principal.to_owned(),
                    used_keys: Vec::new(),
                    defer_error_destroy: false,
                    rejected_handles: Vec::new(),
                };
                match decode_wire_to_js(vm, schema, &op.ret, &mut reader, &mut codec, 0) {
                    Ok(v) => make_resolved_promise(vm, v),
                    Err(e) => make_rejected_promise(vm, e),
                }
            }
            NativeCallDecision::Allow(ctx) => {
                let Some(invoke_async) = vtable.invoke_async else {
                    if let Some(r) = r_sig {
                        vm.pop_roots(r);
                    }
                    let err = vm.make_type_error("native module has no invoke_async entry point");
                    return make_rejected_promise(vm, err);
                };

                // Register abort hook (only sets AtomicBool + calls wake; zero FFI inside fire!).
                let (aborted_flag, abort_hook, signal_root) = if let Some(sig_v) = live_sig {
                    let flag = Arc::new(AtomicBool::new(false));
                    let flag_c = Arc::clone(&flag);
                    let wake_c = self.state.borrow().wake_cb.clone();
                    match register_abort_hook(
                        vm,
                        sig_v,
                        Box::new(move || {
                            flag_c.store(true, Ordering::Release);
                            if let Some(w) = &wake_c {
                                w();
                            }
                        }),
                    ) {
                        Ok(hid) => {
                            let sroot = vm.pin_host_root(sig_v, 0);
                            (Some(flag), Some(hid), Some(sroot))
                        }
                        Err(_) => {
                            if let Some(r) = r_sig {
                                vm.pop_roots(r);
                            }
                            let err = vm.make_type_error("signal must be an AbortSignal");
                            return make_rejected_promise(vm, err);
                        }
                    }
                } else {
                    (None, None, None)
                };

                let (prom_val, hp) = match vm.create_host_promise(0) {
                    Ok(pair) => pair,
                    Err(_) => {
                        if let Some(hid) = &abort_hook {
                            unregister_abort_hook(hid.clone());
                        }
                        if let Some(sr) = signal_root {
                            vm.unpin_host_root(sr);
                        }
                        if let Some(r) = r_sig {
                            vm.pop_roots(r);
                        }
                        return Err(vm.make_range_error("Out of memory"));
                    }
                };
                let r_prom = vm.push_root(prom_val);

                let (token, cancel_token, inbox_clone) = {
                    let mut st = self.state.borrow_mut();
                    let op_id = st.next_op_id;
                    st.next_op_id = st.next_op_id.wrapping_add(1).max(1);
                    let cancel_token = st.next_cancel_token;
                    st.next_cancel_token = st.next_cancel_token.wrapping_add(1).max(1);
                    let token = IbexAsyncTokenC {
                        session_id: st.session_id,
                        session_gen: st.session_gen,
                        revocation_epoch: st.revocation_epoch,
                        op_id,
                    };
                    let mut pinned_native = Vec::with_capacity(used_keys.len());
                    for &k in &used_keys {
                        if let Some(h) = st.handles.get_mut(&k) {
                            h.active_ops += 1;
                            let nk = (h.module_id, h.class_id, h.handle);
                            st.native_handles.entry(nk).or_default().active_ops += 1;
                            pinned_native.push(nk);
                        }
                    }
                    st.inc_resource(vm);
                    st.pending_async.insert(
                        op_id,
                        PendingAsync {
                            module_id,
                            op_decl_id: op.op_id,
                            principal: principal.to_owned(),
                            ret_type: op.ret.clone(),
                            cancel_token,
                            promise: hp,
                            aborted_flag,
                            abort_hook,
                            signal_root,
                            pinned_handles: used_keys,
                            pinned_native,
                        },
                    );
                    (token, cancel_token, st.inbox.clone())
                };

                let marshaled = MarshaledWireSlice::from_payload(args_payload);
                let c_slice = marshaled.as_c_slice();
                let mut inbox_wrapper = IbexNativeInbox(inbox_clone);
                let status = unsafe {
                    invoke_async(
                        vtable.userdata,
                        op.op_id,
                        &ctx,
                        token,
                        cancel_token,
                        &mut inbox_wrapper,
                        &c_slice,
                    )
                };

                if status != 0 {
                    // Synchronous launch failure -> remove pending entry & settle newly allocated promise directly.
                    let pending = self.state.borrow_mut().pending_async.remove(&token.op_id);
                    if let Some(p) = pending {
                        self.release_pending_resources(vm, &p);
                        let p_root = p.promise.host_root();
                        let hr = HostRoot {
                            index: p_root.index,
                            generation: p_root.generation,
                            turn_id: p_root.turn_id,
                        };
                        vm.unpin_host_root(hr);
                    }
                    let err = make_native_error(
                        vm,
                        "NativeError",
                        &format!("invoke_async launch failed with status {status}"),
                    );
                    let r_err = vm.push_root(err);
                    let p_ptr = vm.root_at(r_prom).as_ptr().unwrap();
                    let err_live = vm.root_at(r_err);
                    let _ = settle_promise(vm, p_ptr, PROMISE_REJECTED, err_live);
                    vm.pop_roots(r_err);
                }

                let out = vm.root_at(r_prom);
                vm.pop_roots(r_sig.unwrap_or(r_prom));
                Ok(out)
            }
        }
    }

    fn release_pending_resources(&self, vm: &mut Vm, p: &PendingAsync) {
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

    fn js_dispose_handle(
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
