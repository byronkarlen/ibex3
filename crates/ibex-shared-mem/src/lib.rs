//! Opt-in ES2024 `SharedArrayBuffer`, `Atomics`, and `Atomics.waitAsync` for `ibex3` (`LLP 0012`).
//!
//! Strictly pay-for-what-you-use:
//! - Default `ibex3` builds do NOT link this crate (0 bytes, 0 symbols, 0 instructions).
//! - Even when linked, `SharedArrayBuffer` and `Atomics` are never exposed ambiently; hosts must
//!   explicitly call [`install`] per realm with a scoped [`SharedMemPolicy`].
//!
//! @ref LLP 0012#7-host-api-cratesibex-shared-mem — opt-in shared memory host API

mod atomics;
mod sab;
mod waiter;

pub use ibex_heap::{AtomicRmwOp, OutOfMemory, SharedBacking};
pub use waiter::{SharedMemWakeup, WaitResult, WaiterRegistration};

use ibex_value::Value;
use ibex_vm::typed_array_shared::{ab_shared_backing, alloc_shared_atomic_array_buffer};
use ibex_vm::{
    HostPromise, HostRoot, SharedMemSlot, Vm, VmError, register_named_external_native,
};
use std::collections::{HashMap, VecDeque};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

pub(crate) const OP_SAB_CTOR: u16 = 1;
pub(crate) const OP_SAB_SPECIES: u16 = 2;
pub(crate) const OP_SAB_BYTE_LENGTH: u16 = 3;
pub(crate) const OP_SAB_SLICE: u16 = 4;

pub(crate) const OP_ATOMICS_LOAD: u16 = 10;
pub(crate) const OP_ATOMICS_STORE: u16 = 11;
pub(crate) const OP_ATOMICS_ADD: u16 = 12;
pub(crate) const OP_ATOMICS_SUB: u16 = 13;
pub(crate) const OP_ATOMICS_AND: u16 = 14;
pub(crate) const OP_ATOMICS_OR: u16 = 15;
pub(crate) const OP_ATOMICS_XOR: u16 = 16;
pub(crate) const OP_ATOMICS_EXCHANGE: u16 = 17;
pub(crate) const OP_ATOMICS_CMPXCHG: u16 = 18;
pub(crate) const OP_ATOMICS_IS_LOCK_FREE: u16 = 19;
pub(crate) const OP_ATOMICS_WAIT: u16 = 20;
pub(crate) const OP_ATOMICS_WAIT_ASYNC: u16 = 21;
pub(crate) const OP_ATOMICS_NOTIFY: u16 = 22;

static NEXT_REALM_ID: AtomicU64 = AtomicU64::new(1);

/// Per-realm capability policy governing opt-in `SharedArrayBuffer` and `Atomics`.
#[derive(Clone)]
pub struct SharedMemPolicy {
    /// Whether `Atomics.wait` may block the OS thread (default: `false`, matching browsers & turn-driven UI threads).
    pub can_block: bool,
    /// Per-realm cap on total live `SharedArrayBuffer` bytes (default: 8 MiB).
    pub max_shared_bytes: usize,
    /// Maximum concurrent pending `Atomics.waitAsync` promises per realm (default: 256).
    pub max_async_waiters: usize,
    /// Optional wakeup & timer hook for cross-thread turn-driven `Atomics.waitAsync`.
    pub wakeup: Option<Arc<dyn SharedMemWakeup>>,
    /// Optional cooperative shutdown/watchdog flag polled by blocking `Atomics.wait`.
    pub interrupt: Option<Arc<AtomicBool>>,
}

impl Default for SharedMemPolicy {
    fn default() -> Self {
        Self {
            can_block: false,
            max_shared_bytes: 8 * 1024 * 1024,
            max_async_waiters: 256,
            wakeup: None,
            interrupt: None,
        }
    }
}

pub(crate) struct SharedMemHostState {
    pub(crate) realm_id: u64,
    pub(crate) policy: SharedMemPolicy,
    pub(crate) sab_ctor: HostRoot,
    pub(crate) next_token: u64,
    pub(crate) pending_async: HashMap<u64, HostPromise>,
    pub(crate) ready_queue: waiter::ReadyQueue,
}

impl Drop for SharedMemHostState {
    fn drop(&mut self) {
        // Atomically purge all pending async waiters belonging to this torn-down realm so a dead
        // realm can never leak entries or steal future `Atomics.notify` wakeups on shared buffers.
        waiter::cancel_realm_waiters(self.realm_id);
    }
}

fn dispatch_shared_mem(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
    op_id: u16,
) -> Result<Value, Value> {
    match op_id {
        OP_SAB_CTOR => sab::builtin_sab_ctor(vm, args),
        OP_SAB_SPECIES => Ok(this_val),
        OP_SAB_BYTE_LENGTH => sab::builtin_sab_byte_length(vm, this_val),
        OP_SAB_SLICE => sab::builtin_sab_slice(vm, this_val, args),
        OP_ATOMICS_LOAD => atomics::builtin_atomics_load(vm, args),
        OP_ATOMICS_STORE => atomics::builtin_atomics_store(vm, args),
        OP_ATOMICS_ADD => atomics::builtin_atomics_rmw(vm, AtomicRmwOp::Add, args),
        OP_ATOMICS_SUB => atomics::builtin_atomics_rmw(vm, AtomicRmwOp::Sub, args),
        OP_ATOMICS_AND => atomics::builtin_atomics_rmw(vm, AtomicRmwOp::And, args),
        OP_ATOMICS_OR => atomics::builtin_atomics_rmw(vm, AtomicRmwOp::Or, args),
        OP_ATOMICS_XOR => atomics::builtin_atomics_rmw(vm, AtomicRmwOp::Xor, args),
        OP_ATOMICS_EXCHANGE => atomics::builtin_atomics_rmw(vm, AtomicRmwOp::Exchange, args),
        OP_ATOMICS_CMPXCHG => atomics::builtin_atomics_cmpxchg(vm, args),
        OP_ATOMICS_IS_LOCK_FREE => atomics::builtin_atomics_is_lock_free(vm, args),
        OP_ATOMICS_WAIT => atomics::builtin_atomics_wait(vm, args),
        OP_ATOMICS_WAIT_ASYNC => atomics::builtin_atomics_wait_async(vm, args),
        OP_ATOMICS_NOTIFY => atomics::builtin_atomics_notify(vm, args),
        _ => Err(vm.make_type_error("Unknown ibex-shared-mem op")),
    }
}

/// Explicitly install `SharedArrayBuffer` and `Atomics` onto `vm` with `policy`.
///
/// Idempotent: calling `install` a second time updates `policy` without duplicating globals.
pub fn install(vm: &mut Vm, policy: SharedMemPolicy) -> Result<(), VmError> {
    if let Some(slot) = vm.shared_mem.as_mut()
        && let Some(st) = slot.state.downcast_mut::<SharedMemHostState>()
    {
        slot.max_shared_bytes = policy.max_shared_bytes;
        st.policy = policy;
        return Ok(());
    }
    let mod_id = register_named_external_native(vm, "ibex_shared_mem", dispatch_shared_mem);
    let (sab_ctor_ptr, sab_proto_ptr) = sab::install_shared_array_buffer(vm, mod_id)?;
    let sab_ctor_root = vm.pin_host_root(Value::from_object(sab_ctor_ptr), u32::MAX);
    let sab_proto_root = vm.pin_host_root(Value::from_object(sab_proto_ptr), u32::MAX);
    atomics::install_atomics(vm, mod_id)?;

    let realm_id = NEXT_REALM_ID.fetch_add(1, Ordering::Relaxed);
    let max_shared = policy.max_shared_bytes;
    let host_state = SharedMemHostState {
        realm_id,
        policy,
        sab_ctor: sab_ctor_root,
        next_token: 1,
        pending_async: HashMap::new(),
        ready_queue: Arc::new(Mutex::new(VecDeque::new())),
    };
    vm.shared_mem = Some(SharedMemSlot {
        state: Box::new(host_state),
        sab_proto: sab_proto_root,
        max_shared_bytes: max_shared,
    });
    Ok(())
}

/// Allocate a zero-initialized, 8-byte-aligned cross-thread [`SharedBacking`] in Rust.
pub fn alloc_shared_backing(byte_len: usize) -> Result<Arc<SharedBacking>, OutOfMemory> {
    SharedBacking::new(byte_len).map(Arc::new)
}

/// Import an existing `Arc<SharedBacking>` into `vm` as a JS `SharedArrayBuffer` with zero copies.
///
/// Requires [`install`] to have been called on `vm` first and enforces `policy.max_shared_bytes`
/// and `vm.heap.max_heap_bytes`.
pub fn import_shared_buffer(
    vm: &mut Vm,
    backing: Arc<SharedBacking>,
) -> Result<Value, VmError> {
    let Some((proto_ptr, max_shared)) = vm.shared_mem.as_ref().and_then(|s| {
        vm.read_host_root(&s.sab_proto)
            .and_then(|v| v.as_ptr().filter(|_| v.is_object()))
            .map(|p| (p, s.max_shared_bytes))
    }) else {
        return Err(VmError::Internal(
            "ibex_shared_mem::install must be called before import_shared_buffer".into(),
        ));
    };
    let ab = alloc_shared_atomic_array_buffer(vm, backing, max_shared, proto_ptr)
        .map_err(|_| VmError::OutOfMemory)?;
    Ok(Value::from_object(ab))
}

/// Extract the underlying `Arc<SharedBacking>` from a JS `SharedArrayBuffer` value (or `None`).
pub fn export_shared_buffer(vm: &Vm, val: Value) -> Option<Arc<SharedBacking>> {
    let ptr = val.as_ptr().filter(|_| val.is_object())?;
    ab_shared_backing(vm, ptr)
}

/// Number of pending `Atomics.waitAsync` promises currently registered on `vm`.
pub fn pending_wait_async_count(vm: &Vm) -> usize {
    vm.shared_mem
        .as_ref()
        .and_then(|s| s.state.downcast_ref::<SharedMemHostState>())
        .map_or(0, |st| st.pending_async.len())
}

/// Resolve all ready completions belonging to `vm` directly via `resolve_promise` (safe both
/// during an active same-realm `Atomics.notify` call and between turns!).
pub(crate) fn drain_same_turn_ready(vm: &mut Vm) -> Result<usize, VmError> {
    let ready: Vec<(u64, WaitResult)> = {
        let Some(slot) = vm.shared_mem.as_ref() else {
            return Ok(0);
        };
        let Some(st) = slot.state.downcast_ref::<SharedMemHostState>() else {
            return Ok(0);
        };
        let mut q = st.ready_queue.lock().unwrap_or_else(|e| e.into_inner());
        q.drain(..).collect()
    };
    if ready.is_empty() {
        return Ok(0);
    }
    let mut resolved = 0usize;
    for (token, outcome) in ready {
        let hp_opt = vm
            .shared_mem
            .as_mut()
            .and_then(|s| s.state.downcast_mut::<SharedMemHostState>())
            .and_then(|st| st.pending_async.remove(&token));
        let Some(hp) = hp_opt else {
            continue;
        };
        let Some(p_val) = vm.read_host_root(hp.host_root()) else {
            continue;
        };
        let Some(p_ptr) = p_val.as_ptr().filter(|_| p_val.is_object()) else {
            let _ = vm.unpin_host_root(hp.into_host_root());
            continue;
        };
        let mut scope = vm.root_scope();
        let h_p = scope.root(Value::from_object(p_ptr));
        let s_ptr = scope
            .vm()
            .alloc_str(outcome.as_js_str())
            .map_err(|_| VmError::OutOfMemory)?;
        let p_live = scope.get_ptr(h_p);
        ibex_vm::promise::resolve_promise(scope.vm(), p_live, Value::from_string(s_ptr))
            .map_err(|_| VmError::OutOfMemory)?;
        let _ = scope.vm().unpin_host_root(hp.into_host_root());
        resolved += 1;
    }
    Ok(resolved)
}

/// Turn-driven drain for `Atomics.waitAsync`:
/// 1. Atomically expires any overdue finite-timeout waiters for this realm under the WaiterTable lock.
/// 2. Settles all ready `Atomics.waitAsync` promises with `"ok"` or `"timed-out"`.
/// 3. Drains microtasks if at least one promise was settled and the VM is idle.
///
/// Returns the number of `waitAsync` promises settled.
pub fn drain_wait_async(vm: &mut Vm) -> Result<usize, VmError> {
    if let Some(realm_id) = vm
        .shared_mem
        .as_ref()
        .and_then(|s| s.state.downcast_ref::<SharedMemHostState>())
        .map(|st| st.realm_id)
    {
        waiter::expire_overdue_for_realm(realm_id);
    }
    let resolved = drain_same_turn_ready(vm)?;
    if resolved > 0 && vm.roots.active_frames == 0 {
        let _ = vm.drain_microtasks_stepped_with_fuel(u64::MAX)?;
    }
    Ok(resolved)
}
