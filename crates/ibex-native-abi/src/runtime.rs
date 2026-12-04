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
use crate::inbox::{IbexAsyncTokenC, NativeInbound, NativeInbox};
use crate::schema::{CallOrigin, ClassDecl, NativeModuleSchema, NativeType, OpDecl};
use crate::wire::{
    HandleCodec, WirePayload, WireReader, WireWriter, decode_wire_to_js, encode_js_value,
};
use ibex_heap::{CellHeader, CellKind};
use ibex_seam::OpaqueHandleId;
use ibex_value::{HeapPtr32, SymbolId, Value};
use ibex_vm::collections::symbol_to_prop_key;
use ibex_vm::descriptor::freeze_object;
use ibex_vm::object::{
    alloc_object_with_proto, get_prop_by_atom, get_prop_result, put_own_prop_unchecked,
    read_own_slot,
};
use ibex_vm::promise::{PROMISE_REJECTED, alloc_promise, resolve_promise, settle_promise};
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

struct RegisteredModule {
    binding: NativeModuleBinding,
    class_protos: HashMap<u16, HostRoot>,
    class_atoms: HashMap<u16, u32>,
}

struct LiveHandle {
    module_id: u32,
    class_id: u16,
    handle: OpaqueHandleId,
    weak_ref: HostRoot,
    external_bytes: usize,
    active_ops: u32,
    disposed: bool,
}

struct PendingAsync {
    module_id: u32,
    op_decl_id: u16,
    ret_type: NativeType,
    cancel_token: u64,
    promise: HostPromise,
    aborted_flag: Option<Arc<AtomicBool>>,
    abort_hook: Option<AbortHookId>,
    signal_root: Option<HostRoot>,
    pinned_handles: Vec<u64>,
}

struct EventListenerEntry {
    id: u64,
    callback: HostRoot,
}

struct HostState {
    session_id: u64,
    session_gen: u64,
    revocation_epoch: u64,
    next_request_id: u64,
    next_op_id: u64,
    next_cancel_token: u64,
    next_handle_key: u64,
    next_listener_id: u64,
    in_sync_call: bool,
    inbox: NativeInbox,
    modules: Vec<RegisteredModule>,
    module_by_name: HashMap<String, u32>,
    handles: HashMap<u64, LiveHandle>,
    class_live_counts: HashMap<(u32, u16), u32>,
    pending_async: HashMap<u64, PendingAsync>,
    listeners: HashMap<(u32, u16), Vec<EventListenerEntry>>,
    minted_caps: Vec<CapSlot>,
    live_resources_held: usize,
    hooks: Box<dyn NativeHostHooks>,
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

    fn inc_resource(&mut self, vm: &Vm) {
        self.live_resources_held += 1;
        vm.abort_hooks.inc_live_resources();
    }

    fn dec_resource(&mut self, vm: &Vm) {
        if self.live_resources_held > 0 {
            self.live_resources_held -= 1;
            vm.abort_hooks.dec_live_resources();
        }
    }
}

/// Host runtime managing registered native modules, handles, async completions, and events
/// for a single `ibex_vm::Vm` / session instance.
#[derive(Clone)]
pub struct NativeModuleHost {
    state: Rc<RefCell<HostState>>,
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
                class_live_counts: HashMap::new(),
                pending_async: HashMap::new(),
                listeners: HashMap::new(),
                minted_caps: Vec::new(),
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

    /// Build a frozen, null-prototype JS module namespace object (`exact:mod/<name>`) containing
    /// revocable `HostCap` functions, ES class constructors/prototypes, and event subscription APIs.
    pub fn build_module_namespace(
        &self,
        vm: &mut Vm,
        module_name: &str,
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

        // 1. Set up ES classes (prototype + private atom + dispose/[Symbol.dispose] + methods + ctor).
        for cls in &schema.classes {
            if let Err(e) = self.build_class(vm, module_id, &schema, cls, sym_dispose, r_ns) {
                vm.pop_roots(r_ns);
                return Err(e);
            }
        }

        // 2. Module-level functions (class_id == None).
        for op in schema.ops.iter().filter(|o| o.class_id.is_none()) {
            let host_clone = self.clone();
            let op_id = op.op_id;
            let fn_name = op.name.clone();
            let (fn_val, slot) = vm
                .mint_host_cap(
                    &fn_name,
                    Box::new(move |vm, _slot, args| {
                        host_clone.invoke_op(vm, module_id, op_id, None, args)
                    }),
                )
                .inspect_err(|_| vm.pop_roots(r_ns))?;
            self.state.borrow_mut().minted_caps.push(slot);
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

        // 3. Event subscription APIs (`addListener` / `removeAllListeners`) when module declares events.
        if !schema.events.is_empty() {
            let host_add = self.clone();
            let (add_val, add_slot) = vm
                .mint_host_cap(
                    "addListener",
                    Box::new(move |vm, _slot, args| host_add.js_add_listener(vm, module_id, args)),
                )
                .inspect_err(|_| vm.pop_roots(r_ns))?;
            self.state.borrow_mut().minted_caps.push(add_slot);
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
            let (rem_val, rem_slot) = vm
                .mint_host_cap(
                    "removeAllListeners",
                    Box::new(move |vm, _slot, args| {
                        host_rem.js_remove_all_listeners(vm, module_id, args)
                    }),
                )
                .inspect_err(|_| vm.pop_roots(r_ns))?;
            self.state.borrow_mut().minted_caps.push(rem_slot);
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

    fn build_class(
        &self,
        vm: &mut Vm,
        module_id: u32,
        schema: &NativeModuleSchema,
        cls: &ClassDecl,
        sym_dispose: SymbolId,
        r_ns: usize,
    ) -> Result<(), VmError> {
        let op_proto = vm.roots.intrinsics.object_proto;
        let proto_ptr = alloc_object_with_proto(vm, op_proto, 16)
            .map_err(|_| VmError::OutOfMemory)?;
        let r_proto = vm.push_root(Value::from_object(proto_ptr));

        // Allocate unforgeable hidden private atom for this class.
        let priv_atom = vm.roots.atoms.alloc_private_atom();
        {
            let mut st = self.state.borrow_mut();
            let m = &mut st.modules[module_id as usize];
            m.class_atoms.insert(cls.class_id, priv_atom);
            if let Some(old_root) = m.class_protos.remove(&cls.class_id) {
                vm.unpin_host_root(old_root);
            }
            let proto_root = vm.pin_host_root(vm.root_at(r_proto), 0);
            m.class_protos.insert(cls.class_id, proto_root);
        }

        // Attach `dispose()` and `[Symbol.dispose]()` on prototype.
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
        put_own_prop_unchecked(
            vm,
            vm.root_at(r_proto).as_ptr().unwrap(),
            a_disp,
            vm.root_at(r_disp),
        )
        .map_err(|_| {
            vm.pop_roots(r_proto);
            VmError::OutOfMemory
        })?;
        let sym_key = symbol_to_prop_key(sym_dispose);
        let a_sym = vm.roots.atoms.intern(&sym_key);
        put_own_prop_unchecked(
            vm,
            vm.root_at(r_proto).as_ptr().unwrap(),
            a_sym,
            vm.root_at(r_disp),
        )
        .map_err(|_| {
            vm.pop_roots(r_proto);
            VmError::OutOfMemory
        })?;
        vm.pop_roots(r_disp);

        // Attach instance methods on prototype.
        let mut ctor_op: Option<&OpDecl> = None;
        for op in schema.ops.iter().filter(|o| o.class_id == Some(cls.class_id)) {
            if op.is_constructor {
                ctor_op = Some(op);
                continue;
            }
            let host_m = self.clone();
            let op_id = op.op_id;
            let (m_val, m_slot) = vm
                .mint_host_method_cap(
                    &op.name,
                    Box::new(move |vm, _slot, this_val, args| {
                        host_m.invoke_op(vm, module_id, op_id, Some(this_val), args)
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

        // Constructor `HostCap` function (if declared; otherwise illegal-constructor stub).
        let proto_val = vm.root_at(r_proto);
        let (ctor_val, ctor_slot) = if let Some(cop) = ctor_op {
            let host_c = self.clone();
            let op_id = cop.op_id;
            vm.mint_host_ctor_cap(
                &cls.name,
                proto_val,
                Box::new(move |vm, _slot, args| host_c.invoke_op(vm, module_id, op_id, None, args)),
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
        self.state.borrow_mut().minted_caps.push(ctor_slot);
        let r_ctor = vm.push_root(ctor_val);

        let a_ctor = vm.roots.atoms.intern("constructor");
        put_own_prop_unchecked(
            vm,
            vm.root_at(r_proto).as_ptr().unwrap(),
            a_ctor,
            vm.root_at(r_ctor),
        )
        .map_err(|_| {
            vm.pop_roots(r_proto);
            VmError::OutOfMemory
        })?;
        freeze_object(vm, vm.root_at(r_proto).as_ptr().unwrap());

        let a_cls = vm.roots.atoms.intern(&cls.name);
        put_own_prop_unchecked(
            vm,
            vm.root_at(r_ns).as_ptr().unwrap(),
            a_cls,
            vm.root_at(r_ctor),
        )
        .map_err(|_| {
            vm.pop_roots(r_proto);
            VmError::OutOfMemory
        })?;

        vm.pop_roots(r_proto);
        Ok(())
    }

    fn invoke_op(
        &self,
        vm: &mut Vm,
        module_id: u32,
        op_id: u16,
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
            used_keys: Vec::new(),
        };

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
            st.hooks
                .before_call(module_id, &schema.module_name, &op, &payload, default_ctx)
        };

        if !op.is_async {
            return self.exec_sync(vm, module_id, &schema, &vtable, &op, &payload, decision);
        }

        self.exec_async(
            vm,
            module_id,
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
            used_keys: Vec::new(),
        };
        decode_wire_to_js(vm, schema, &op.ret, &mut reader, &mut codec, 0)
    }

    #[allow(clippy::too_many_arguments)]
    fn exec_async(
        &self,
        vm: &mut Vm,
        module_id: u32,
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
                    used_keys: Vec::new(),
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
                    for &k in &used_keys {
                        if let Some(h) = st.handles.get_mut(&k) {
                            h.active_ops += 1;
                        }
                    }
                    st.inc_resource(vm);
                    st.pending_async.insert(
                        op_id,
                        PendingAsync {
                            module_id,
                            op_decl_id: op.op_id,
                            ret_type: op.ret.clone(),
                            cancel_token,
                            promise: hp,
                            aborted_flag,
                            abort_hook,
                            signal_root,
                            pinned_handles: used_keys,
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
                    if let Some(p) = self.state.borrow_mut().pending_async.remove(&token.op_id) {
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
        let mut st = self.state.borrow_mut();
        for &k in &p.pinned_handles {
            if let Some(h) = st.handles.get_mut(&k) {
                h.active_ops = h.active_ops.saturating_sub(1);
            }
        }
        st.dec_resource(vm);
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
        let to_destroy = {
            let mut st = self.state.borrow_mut();
            let Some(entry) = st.handles.get_mut(&key) else {
                return Ok(Value::UNDEFINED);
            };
            if entry.disposed {
                return Ok(Value::UNDEFINED);
            }
            entry.disposed = true;
            let handle = entry.handle;
            let wroot = HostRoot {
                index: entry.weak_ref.index,
                generation: entry.weak_ref.generation,
                turn_id: entry.weak_ref.turn_id,
            };
            let vtable = st.modules[module_id as usize].binding.vtable;
            if let Some(c) = st.class_live_counts.get_mut(&(module_id, class_id)) {
                *c = c.saturating_sub(1);
            }
            st.dec_resource(vm);
            Some((vtable, handle, wroot))
        };
        if let Some((vtable, handle, wroot)) = to_destroy {
            vm.unpin_host_root(wroot);
            if let Some(destroy) = vtable.destroy_handle {
                unsafe { destroy(vtable.userdata, class_id, IbexHandleC::from(handle)) };
            }
        }
        Ok(Value::UNDEFINED)
    }

    fn js_add_listener(
        &self,
        vm: &mut Vm,
        module_id: u32,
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
            let m = &st.modules[module_id as usize];
            let Some(ev) = m.binding.schema.events.iter().find(|e| e.name == ev_name) else {
                vm.pop_roots(r_cb);
                return Err(vm.make_type_error(&format!("unknown event '{ev_name}'")));
            };
            let event_id = ev.event_id;
            let vtable = m.binding.vtable;
            let lid = st.next_listener_id;
            st.next_listener_id = st.next_listener_id.wrapping_add(1).max(1);
            let root = vm.pin_host_root(vm.root_at(r_cb), 0);
            let list = st.listeners.entry((module_id, event_id)).or_default();
            let was_empty = list.is_empty();
            list.push(EventListenerEntry {
                id: lid,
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

        // Return `{ remove() }` subscription object.
        let op = vm.roots.intrinsics.object_proto;
        let sub = alloc_object_with_proto(vm, op, 2)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        let r_sub = vm.push_root(Value::from_object(sub));
        let host_rem = self.clone();
        let (rem_fn, rem_slot) = vm
            .mint_host_cap(
                "remove",
                Box::new(move |vm, _slot, _args| {
                    host_rem.remove_listener_by_id(vm, module_id, event_id, listener_id);
                    Ok(Value::UNDEFINED)
                }),
            )
            .map_err(|_| {
                vm.pop_roots(r_sub);
                vm.make_range_error("Out of memory")
            })?;
        self.state.borrow_mut().minted_caps.push(rem_slot);
        let r_fn = vm.push_root(rem_fn);
        let a_remove = vm.roots.atoms.intern("remove");
        let sub_live = vm.root_at(r_sub).as_ptr().unwrap();
        let fn_live = vm.root_at(r_fn);
        vm.pop_roots(r_fn);
        put_own_prop_unchecked(vm, sub_live, a_remove, fn_live).map_err(|_| {
            vm.pop_roots(r_sub);
            vm.make_range_error("Out of memory")
        })?;
        let out = vm.root_at(r_sub);
        vm.pop_roots(r_sub);
        Ok(out)
    }

    fn remove_listener_by_id(&self, vm: &mut Vm, module_id: u32, event_id: u16, listener_id: u64) {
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

    fn js_remove_all_listeners(
        &self,
        vm: &mut Vm,
        module_id: u32,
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
                    for e in list.drain(..) {
                        roots_to_unpin.push(e.callback);
                    }
                    notify_events.push(eid);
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

    fn read_handle_key(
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
                        used_keys: Vec::new(),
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
                    let (schema, ev_ty, cb_vals) = {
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
                        let cbs: Vec<Value> = st
                            .listeners
                            .get(&(module_id, event_id))
                            .map(|list| {
                                list.iter()
                                    .filter_map(|e| vm.read_host_root(&e.callback))
                                    .collect()
                            })
                            .unwrap_or_default();
                        (schema, ev_ty, cbs)
                    };
                    if cb_vals.is_empty() {
                        continue;
                    }
                    let mut reader = WireReader::new(&payload);
                    let mut codec = HostHandleCodec {
                        host: self,
                        module_id,
                        used_keys: Vec::new(),
                    };
                    let Ok(js_payload) =
                        decode_wire_to_js(vm, &schema, &ev_ty, &mut reader, &mut codec, 0)
                    else {
                        continue;
                    };
                    let r_payload = vm.push_root(js_payload);
                    let mut r_cbs = Vec::with_capacity(cb_vals.len());
                    for cb in cb_vals {
                        r_cbs.push(vm.push_root(cb));
                    }
                    for r_cb in r_cbs {
                        let cb_live = vm.root_at(r_cb);
                        let p_live = vm.root_at(r_payload);
                        let _ = vm.call_value(cb_live, Value::UNDEFINED, &[p_live]);
                    }
                    vm.pop_roots(r_payload);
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
                    Some((vt, h))
                } else {
                    None
                }
            };
            if let Some((vt, h)) = removed {
                vm.unpin_host_root(h.weak_ref);
                let _ = h.external_bytes;
                if let Some(destroy) = vt.destroy_handle {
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
        let (caps, pending, handles, listeners, modules_vtable) = {
            let mut st = self.state.borrow_mut();
            st.revocation_epoch = st.revocation_epoch.wrapping_add(1).max(1);
            st.inbox.set_revocation_epoch(st.revocation_epoch);
            let caps = core::mem::take(&mut st.minted_caps);
            let pending: Vec<PendingAsync> = st.pending_async.drain().map(|(_, p)| p).collect();
            let handles: Vec<LiveHandle> = st.handles.drain().map(|(_, h)| h).collect();
            st.class_live_counts.clear();
            let listeners: Vec<((u32, u16), Vec<EventListenerEntry>)> =
                st.listeners.drain().collect();
            let vtables: Vec<crate::c_abi::IbexNativeVTable> =
                st.modules.iter().map(|m| m.binding.vtable).collect();
            (caps, pending, handles, listeners, vtables)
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
                let vt = modules_vtable[h.module_id as usize];
                if let Some(destroy) = vt.destroy_handle {
                    unsafe { destroy(vt.userdata, h.class_id, IbexHandleC::from(h.handle)) };
                }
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
            out
        };
        for r in proto_roots {
            vm.unpin_host_root(r);
        }
    }
}

struct HostHandleCodec<'a> {
    host: &'a NativeModuleHost,
    module_id: u32,
    used_keys: Vec<u64>,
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
        let (class_id, external_bytes, max_live, proto_ptr, priv_atom) = {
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
                // Quota exceeded: destroy handle immediately on native side to prevent leak!
                let vt = m.binding.vtable;
                let cid = cls.class_id;
                drop(st);
                if let Some(destroy) = vt.destroy_handle {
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
            (cls.class_id, cls.external_bytes, cls.max_live_handles, proto_val, atom)
        };
        let _ = max_live;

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
            st.inc_resource(vm);
            st.handles.insert(
                key,
                LiveHandle {
                    module_id: self.module_id,
                    class_id,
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

fn extract_abort_signal_option(vm: &mut Vm, opt: Option<Value>) -> Result<Option<Value>, Value> {
    let Some(v) = opt else {
        return Ok(None);
    };
    if v.is_undefined() || v.is_null() {
        return Ok(None);
    }
    if !v.is_object() {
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

fn read_signal_reason(vm: &mut Vm, sig: Value) -> Value {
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

fn make_native_error(vm: &mut Vm, code: &str, message: &str) -> Value {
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

fn make_resolved_promise(vm: &mut Vm, val: Value) -> Result<Value, Value> {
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

fn make_rejected_promise(vm: &mut Vm, reason: Value) -> Result<Value, Value> {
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

fn ensure_symbol_dispose(vm: &mut Vm) -> Result<SymbolId, VmError> {
    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let a_sym_ctor = vm.roots.atoms.intern("Symbol");
    let sym_ctor = get_prop_by_atom(vm, g, a_sym_ctor);
    let a_dispose = vm.roots.atoms.intern("dispose");
    if sym_ctor.is_object() {
        let existing = get_prop_by_atom(vm, sym_ctor, a_dispose);
        if let Some(sid) = existing.as_symbol() {
            return Ok(sid);
        }
        let sid = vm.symbols.create(Some("Symbol.dispose".to_owned()));
        put_own_prop_unchecked(
            vm,
            sym_ctor.as_ptr().unwrap(),
            a_dispose,
            Value::from_symbol(sid),
        )
        .map_err(|_| VmError::OutOfMemory)?;
        Ok(sid)
    } else {
        Ok(vm.symbols.create(Some("Symbol.dispose".to_owned())))
    }
}
