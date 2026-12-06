//! Host-owned generational `CapTable` outside the GC heap and frozen unforgeable `HostCap`
//! callable cells with synchronous revocation and GC-driven slot reclamation.
//!
//! @ref LLP 0006.005#3-unforgeable-attenuated-revocable-hostcap--generational-captable — generational CapTable & HostCap

use crate::abi::CapFastEntry;
use crate::builtins::BuiltinId;
pub use crate::cap_table_core::{CapMeta, CapSlot, CapTableCore, DEFAULT_MAX_CAPS, RevocationEpoch};
use crate::fast_host::make_cap_fast_entry;
use crate::object::alloc_native_fn;
use crate::vm::{Vm, VmError};
use core::ffi::c_void;
use ibex_heap::{CellHeader, CellKind, FLAG_FROZEN, FLAG_IMMUTABLE_PROTO, NativeFnCell};
use ibex_value::{HostCap, Value};

/// Rust capability invocation callback invoked when guest JS calls a minted `HostCap`.
pub type CapCallback = Box<dyn FnMut(&mut Vm, CapSlot, &[Value]) -> Result<Value, Value>>;

/// Rust capability invocation callback that also receives the JS `this` receiver (for prototype methods).
pub type MethodCapCallback =
    Box<dyn FnMut(&mut Vm, CapSlot, Value, &[Value]) -> Result<Value, Value>>;

pub(crate) enum CapHandler {
    Fn(CapCallback),
    Method(MethodCapCallback),
}

struct CapTableInner {
    core: CapTableCore,
    callbacks: Vec<Option<CapHandler>>,
    fast_entries: Vec<CapFastEntry>,
}

/// Shared handle to a [`CapTable`]'s inner storage so turn-scoped guards (`Vm::with_fast_host_ctx`)
/// always revoke slots on the originating table even if `Vm` is swapped or moved during `run`.
///
/// @ref LLP 0007.002#21-move-safety-fix-for-with_fast_host_ctx — move-safe CapTable revocation handle
#[derive(Clone)]
pub(crate) struct CapTableHandle(std::rc::Rc<core::cell::UnsafeCell<CapTableInner>>);

impl CapTableHandle {
    #[inline(always)]
    unsafe fn as_ref(&self) -> &CapTableInner {
        unsafe { &*self.0.get() }
    }

    #[inline(always)]
    #[allow(clippy::mut_from_ref)]
    unsafe fn as_mut(&self) -> &mut CapTableInner {
        unsafe { &mut *self.0.get() }
    }

    /// Synchronously revoke `handle` directly on the originating `CapTableInner`, zeroing
    /// `fast_entries[idx]` in place (invalidating C/AOT fast dispatch even on a moved `Vm`).
    ///
    /// # Safety
    /// Caller must ensure no `&CapTableInner` or `&mut CapTableInner` reference is live on the
    /// current call stack (upheld by `RevokeGuard::drop` after `run(vm)` exits/unwinds).
    pub(crate) unsafe fn revoke_scoped(&self, handle: CapSlot) {
        let inner = unsafe { self.as_mut() };
        if inner.core.revoke(handle) {
            let idx = handle.slot as usize;
            inner.callbacks[idx] = None;
            inner.fast_entries[idx] = CapFastEntry::EMPTY;
        }
    }
}

/// Host-owned generational capability table living strictly outside the GC heap.
///
/// Delegates all slot, generation, epoch, revocation, and GC mark-sweep transitions to the
/// Verus-verified [`CapTableCore`] state machine while storing `Option<CapHandler>` callbacks
/// in lockstep by slot index.
pub struct CapTable {
    inner: CapTableHandle,
}

impl Default for CapTable {
    fn default() -> Self {
        Self::new()
    }
}

impl CapTable {
    pub fn new() -> Self {
        Self {
            inner: CapTableHandle(std::rc::Rc::new(core::cell::UnsafeCell::new(
                CapTableInner {
                    core: CapTableCore::new(),
                    callbacks: Vec::new(),
                    fast_entries: Vec::new(),
                },
            ))),
        }
    }

    #[inline(always)]
    pub(crate) fn clone_handle(&self) -> CapTableHandle {
        self.inner.clone()
    }

    #[inline(always)]
    fn inner(&self) -> &CapTableInner {
        unsafe { self.inner.as_ref() }
    }

    #[inline(always)]
    fn inner_mut(&mut self) -> &mut CapTableInner {
        unsafe { self.inner.as_mut() }
    }

    #[inline(always)]
    pub fn fast_raw_parts(&self) -> (*const CapFastEntry, u32) {
        let inner = self.inner();
        (inner.fast_entries.as_ptr(), inner.fast_entries.len() as u32)
    }

    #[inline]
    pub fn max_caps(&self) -> usize {
        self.inner().core.max_caps()
    }

    #[inline]
    pub fn set_max_caps(&mut self, max_caps: usize) {
        self.inner_mut().core.set_max_caps(max_caps);
    }

    /// Map a 32-bit generation to a non-zero 16-bit tag (`1..=65535`) stored in `NativeFnCell.header.aux`.
    /// Tag `0` is reserved for legacy `make_host_cap_fn` wrappers.
    #[inline]
    pub const fn gen_tag(generation: u32) -> u16 {
        CapTableCore::gen_tag(generation)
    }

    #[inline]
    pub fn epoch(&self) -> RevocationEpoch {
        self.inner().core.epoch()
    }

    /// Number of GC-live `HostCap` slots currently allocated in this table (including revoked
    /// slots whose JS wrapper has not yet been collected).
    #[inline]
    pub fn live_count(&self) -> usize {
        self.inner().core.live_count()
    }

    /// Number of currently callable (live and unrevoked in the current epoch) capabilities.
    pub fn active_count(&self) -> usize {
        self.inner().core.active_count()
    }

    /// Mint a new generational capability slot holding `callback`, enforcing `max_caps`.
    pub fn try_mint(&mut self, callback: CapCallback) -> Option<(CapSlot, u16)> {
        let (handle, tag, is_new) = self.inner_mut().core.try_alloc_slot()?;
        self.install_handler(
            handle.slot as usize,
            is_new,
            CapHandler::Fn(callback),
            CapFastEntry::EMPTY,
        );
        Some((handle, tag))
    }

    /// Mint a generational capability slot backed by BOTH a C-ABI fast leaf entry and an ES2024 fallback callback.
    pub(crate) fn try_mint_with_fast(
        &mut self,
        callback: CapCallback,
        fn_ptr: *const c_void,
        ctx: *mut c_void,
        kind_arity: u32,
    ) -> Option<(CapSlot, u16)> {
        let (handle, tag, is_new) = self.inner_mut().core.try_alloc_slot()?;
        self.install_handler(
            handle.slot as usize,
            is_new,
            CapHandler::Fn(callback),
            make_cap_fast_entry(fn_ptr, ctx, kind_arity, tag),
        );
        Some((handle, tag))
    }

    /// Mint a new generational capability slot holding a receiver-aware `MethodCapCallback`,
    /// enforcing `max_caps`.
    pub fn try_mint_method(&mut self, callback: MethodCapCallback) -> Option<(CapSlot, u16)> {
        let (handle, tag, is_new) = self.inner_mut().core.try_alloc_slot()?;
        self.install_handler(
            handle.slot as usize,
            is_new,
            CapHandler::Method(callback),
            CapFastEntry::EMPTY,
        );
        Some((handle, tag))
    }

    /// Mint a new generational capability slot holding `callback`.
    pub fn mint(&mut self, callback: CapCallback) -> (CapSlot, u16) {
        let (handle, tag, is_new) = self.inner_mut().core.alloc_slot_unchecked();
        self.install_handler(
            handle.slot as usize,
            is_new,
            CapHandler::Fn(callback),
            CapFastEntry::EMPTY,
        );
        (handle, tag)
    }

    /// Mint a new generational capability slot holding a receiver-aware `MethodCapCallback`.
    pub fn mint_method(&mut self, callback: MethodCapCallback) -> (CapSlot, u16) {
        let (handle, tag, is_new) = self.inner_mut().core.alloc_slot_unchecked();
        self.install_handler(
            handle.slot as usize,
            is_new,
            CapHandler::Method(callback),
            CapFastEntry::EMPTY,
        );
        (handle, tag)
    }

    fn install_handler(&mut self, idx: usize, is_new: bool, handler: CapHandler, fast: CapFastEntry) {
        let inner = self.inner_mut();
        if is_new {
            inner.callbacks.push(Some(handler));
            inner.fast_entries.push(fast);
        } else {
            inner.callbacks[idx] = Some(handler);
            inner.fast_entries[idx] = fast;
        }
    }

    /// Synchronously revoke a single capability handle, immediately dropping its Rust callback
    /// and clearing its fast-leaf entry.
    pub fn revoke(&mut self, handle: CapSlot) -> bool {
        let inner = self.inner_mut();
        if !inner.core.revoke(handle) {
            return false;
        }
        let idx = handle.slot as usize;
        inner.callbacks[idx] = None;
        inner.fast_entries[idx] = CapFastEntry::EMPTY;
        true
    }

    /// Synchronously revoke all capabilities minted in previous epochs and bump [`RevocationEpoch`].
    pub fn revoke_all(&mut self) -> RevocationEpoch {
        let inner = self.inner_mut();
        let ep = inner.core.revoke_all();
        for cb in &mut inner.callbacks {
            *cb = None;
        }
        inner.fast_entries.fill(CapFastEntry::EMPTY);
        ep
    }

    /// Returns `true` iff `handle` is live, unrevoked, and belongs to the current epoch.
    #[inline]
    pub fn is_valid(&self, handle: CapSlot) -> bool {
        self.inner().core.is_valid(handle)
    }

    pub(crate) fn take_callback(&mut self, slot: u32, gen_tag: u16) -> Option<(CapSlot, CapHandler)> {
        let inner = self.inner_mut();
        let handle = inner.core.authorize_invoke(slot, gen_tag)?;
        let cb = inner.callbacks.get_mut(slot as usize)?.take()?;
        Some((handle, cb))
    }

    pub(crate) fn restore_callback(&mut self, handle: CapSlot, cb: CapHandler) {
        let inner = self.inner_mut();
        if inner.core.is_valid(handle)
            && let Some(slot) = inner.callbacks.get_mut(handle.slot as usize)
        {
            *slot = Some(cb);
        }
    }

    pub(crate) fn begin_gc_mark(&mut self) {
        self.inner_mut().core.begin_gc_mark();
    }

    #[inline]
    pub(crate) fn mark_live(&mut self, slot: u32, gen_tag: u16) {
        self.inner_mut().core.mark_live(slot, gen_tag);
    }

    /// Reclaim every `CapEntry` whose JS `HostCap` cell was unreachable during major GC.
    /// Permanently retires slots once `generation == 65_535` so 16-bit `gen_tag` never wraps.
    pub(crate) fn sweep_unmarked(&mut self) -> usize {
        let inner = self.inner_mut();
        let callbacks = &mut inner.callbacks;
        let fast_entries = &mut inner.fast_entries;
        inner.core.sweep_unmarked_with(|idx| {
            callbacks[idx] = None;
            fast_entries[idx] = CapFastEntry::EMPTY;
        })
    }

    /// Clear all active entries on `RealmTemplate` reset while monotonically bumping `epoch`
    /// and advancing previously active slot generations so stale `CapSlot` handles from prior
    /// turns can never alias newly minted dynamic slots.
    pub fn clear(&mut self) {
        let inner = self.inner_mut();
        inner.core.clear();
        for cb in &mut inner.callbacks {
            *cb = None;
        }
        inner.fast_entries.fill(CapFastEntry::EMPTY);
    }

    /// Rebind a known prelude `CapSlot` at its exact `(slot, generation)` after a
    /// `RealmTemplate` reset so frozen `NativeFnCell` handles in the restored heap
    /// dispatch to `callback` with zero heap mutation.
    pub(crate) fn bind_prelude_slot(
        &mut self,
        handle: CapSlot,
        callback: CapCallback,
    ) -> Result<(), VmError> {
        let inner = self.inner_mut();
        let new_len = match inner.core.bind_prelude_meta(handle) {
            Ok(len) => len,
            Err("oom") => return Err(VmError::OutOfMemory),
            Err("bad_gen") => {
                return Err(VmError::Verify(format!(
                    "invalid prelude CapSlot generation {}",
                    handle.generation
                )));
            }
            Err("slot_oob") => {
                return Err(VmError::Verify(format!(
                    "prelude CapSlot {} exceeds max_caps {}",
                    handle.slot,
                    inner.core.max_caps()
                )));
            }
            Err(_) => {
                return Err(VmError::Verify(format!(
                    "duplicate prelude CapSlot binding for slot {}",
                    handle.slot
                )));
            }
        };
        if inner.callbacks.len() < new_len {
            inner.callbacks.resize_with(new_len, || None);
            inner.fast_entries.resize(new_len, CapFastEntry::EMPTY);
        }
        inner.callbacks[handle.slot as usize] = Some(CapHandler::Fn(callback));
        inner.fast_entries[handle.slot as usize] = CapFastEntry::EMPTY;
        Ok(())
    }
}

impl Vm {
    /// Mint an unforgeable, frozen (`FLAG_FROZEN | FLAG_IMMUTABLE_PROTO`) JS `HostCap` callable
    /// backed by the host-owned generational [`CapTable`].
    ///
    /// @ref LLP 0006.005#3-unforgeable-attenuated-revocable-hostcap--generational-captable — Vm::mint_host_cap
    /// @ref LLP 0013#5-concrete-ibex3-gaps-closed-under-this-rfc — CapTable max_caps enforcement
    pub fn mint_host_cap(
        &mut self,
        name: &str,
        callback: CapCallback,
    ) -> Result<(Value, CapSlot), VmError> {
        if self.roots.cap_table.live_count() >= self.roots.cap_table.max_caps() {
            return Err(VmError::OutOfMemory);
        }
        // Allocate the JS cell first so OOM never leaks a CapTable slot.
        let ptr = alloc_native_fn(self, BuiltinId::InvokeHostCap as u32, name, 0)
            .map_err(|_| VmError::OutOfMemory)?;
        let (handle, gen_tag) = self
            .roots
            .cap_table
            .try_mint(callback)
            .ok_or(VmError::OutOfMemory)?;
        unsafe {
            let nf = self.heap.ptr_to_raw(ptr) as *mut NativeFnCell;
            (*nf).header = CellHeader::new(
                CellKind::NativeFn,
                FLAG_FROZEN | FLAG_IMMUTABLE_PROTO,
                gen_tag,
                BuiltinId::InvokeHostCap as u32,
            );
            (*nf).bound_cap = handle.slot;
        }
        self.sync_cap_fast_state();
        Ok((Value::from_object(ptr), handle))
    }

    /// Mint an unforgeable, frozen JS `HostCap` method callable that also receives `this_val`.
    pub fn mint_host_method_cap(
        &mut self,
        name: &str,
        callback: MethodCapCallback,
    ) -> Result<(Value, CapSlot), VmError> {
        if self.roots.cap_table.live_count() >= self.roots.cap_table.max_caps() {
            return Err(VmError::OutOfMemory);
        }
        let ptr = alloc_native_fn(self, BuiltinId::InvokeHostCap as u32, name, 0)
            .map_err(|_| VmError::OutOfMemory)?;
        let (handle, gen_tag) = self
            .roots
            .cap_table
            .try_mint_method(callback)
            .ok_or(VmError::OutOfMemory)?;
        unsafe {
            let nf = self.heap.ptr_to_raw(ptr) as *mut NativeFnCell;
            (*nf).header = CellHeader::new(
                CellKind::NativeFn,
                FLAG_FROZEN | FLAG_IMMUTABLE_PROTO,
                gen_tag,
                BuiltinId::InvokeHostCap as u32,
            );
            (*nf).bound_cap = handle.slot;
        }
        self.sync_cap_fast_state();
        Ok((Value::from_object(ptr), handle))
    }

    /// Mint an unforgeable, frozen JS `HostCap` constructor with a frozen `.prototype` property.
    pub fn mint_host_ctor_cap(
        &mut self,
        name: &str,
        proto: Value,
        callback: CapCallback,
    ) -> Result<(Value, CapSlot), VmError> {
        if self.roots.cap_table.live_count() >= self.roots.cap_table.max_caps() {
            return Err(VmError::OutOfMemory);
        }
        let r_proto = self.push_root(proto);
        let ptr = match alloc_native_fn(self, BuiltinId::InvokeHostCap as u32, name, 0) {
            Ok(p) => p,
            Err(_) => {
                self.pop_roots(r_proto);
                return Err(VmError::OutOfMemory);
            }
        };
        let r_fn = self.push_root(Value::from_object(ptr));
        let a_proto = self.wk.prototype;
        if crate::object::put_own_prop_unchecked(
            self,
            self.root_at(r_fn).as_ptr().unwrap(),
            a_proto,
            self.root_at(r_proto),
        )
        .is_err()
        {
            self.pop_roots(r_proto);
            return Err(VmError::OutOfMemory);
        }
        let fn_ptr = self.root_at(r_fn).as_ptr().unwrap();
        let aux_props = unsafe { (*(self.heap.ptr_to_raw(fn_ptr) as *const NativeFnCell)).props };
        if !aux_props.is_null() {
            crate::descriptor::freeze_object(self, aux_props);
        }
        let Some((handle, gen_tag)) = self.roots.cap_table.try_mint(callback) else {
            self.pop_roots(r_proto);
            return Err(VmError::OutOfMemory);
        };
        unsafe {
            let nf = self.heap.ptr_to_raw(fn_ptr) as *mut NativeFnCell;
            (*nf).header = CellHeader::new(
                CellKind::NativeFn,
                FLAG_FROZEN | FLAG_IMMUTABLE_PROTO,
                gen_tag,
                BuiltinId::InvokeHostCap as u32,
            );
            (*nf).bound_cap = handle.slot;
        }
        let out = self.root_at(r_fn);
        self.pop_roots(r_proto);
        self.sync_cap_fast_state();
        Ok((out, handle))
    }

    /// Synchronously revoke a single [`CapSlot`] capability.
    pub fn revoke_cap(&mut self, handle: CapSlot) -> bool {
        let ok = self.roots.cap_table.revoke(handle);
        self.sync_cap_fast_state();
        ok
    }

    /// Synchronously revoke all live capabilities in this VM and advance the revocation epoch.
    pub fn revoke_all_caps(&mut self) -> RevocationEpoch {
        let ep = self.roots.cap_table.revoke_all();
        self.sync_cap_fast_state();
        ep
    }

    /// Mirror `CapTable::fast_entries` raw pointer and length into `VmState`.
    #[inline(always)]
    pub(crate) fn sync_cap_fast_state(&mut self) {
        let (ptr, len) = self.roots.cap_table.fast_raw_parts();
        self.state.cap_fast_entries = ptr;
        self.state.num_cap_fast = len;
    }

    /// Check whether `handle` is still live and unrevoked.
    #[inline]
    pub fn is_cap_valid(&self, handle: CapSlot) -> bool {
        self.roots.cap_table.is_valid(handle)
    }

    /// Number of GC-live `HostCap` slots currently held by this VM's `CapTable`.
    #[inline]
    pub fn cap_live_count(&self) -> usize {
        self.roots.cap_table.live_count()
    }

    /// Configured maximum number of GC-live `HostCap` slots allowed in this VM.
    #[inline]
    pub fn max_caps(&self) -> usize {
        self.roots.cap_table.max_caps()
    }

    /// Set the maximum number of GC-live `HostCap` slots allowed in this VM.
    #[inline]
    pub fn set_max_caps(&mut self, max_caps: usize) {
        self.roots.cap_table.set_max_caps(max_caps);
    }

    /// Construct a frozen guest `TypeError` carrying non-writable, non-configurable own properties
    /// `code = "CAP_DENIED"`, `reason`, and `cap` (`LLP 0013 §3.6`).
    ///
    /// @ref LLP 0013.000#21-cratesibex-vm-gate-1-approval-hook-frozen-cap_denied--pooled-prelude-ctor-caps — frozen CAP_DENIED JS error helper
    pub fn make_cap_denied_error(&mut self, reason: &str, cap: &str, message: &str) -> Value {
        let err = self.make_type_error(message);
        let Some(err_ptr) = err.as_ptr().filter(|_| err.is_object()) else {
            return err;
        };
        let mut scope = self.root_scope();
        let h_err = scope.root(err);
        for (key, val_str) in [("code", "CAP_DENIED"), ("reason", reason), ("cap", cap)] {
            if let Ok(sp) = scope.vm().alloc_str(val_str) {
                let h_val = scope.root(Value::from_string(sp));
                let atom = scope.vm().roots.atoms.intern(key);
                let p = scope.get_ptr(h_err);
                let v = scope.get(h_val);
                let _ = crate::object::put_own_prop_unchecked(scope.vm(), p, atom, v);
            }
        }
        let final_ptr = scope.get(h_err).as_ptr().unwrap_or(err_ptr);
        unsafe {
            let cell = scope.vm().heap.ptr_to_raw(final_ptr) as *mut ibex_heap::ObjectCell;
            (*cell).header.meta |= ibex_heap::FLAG_CAP_DENIED;
        }
        crate::descriptor::freeze_object(scope.vm(), final_ptr);
        scope.get(h_err)
    }

    /// Current [`RevocationEpoch`] of this VM's `CapTable`.
    #[inline]
    pub fn cap_revocation_epoch(&self) -> RevocationEpoch {
        self.roots.cap_table.epoch()
    }

    /// Dispatch an invocation of a `NativeFnCell` with `BuiltinId::InvokeHostCap`.
    pub(crate) fn invoke_host_cap(
        &mut self,
        slot: u32,
        gen_tag: u16,
        this_val: Value,
        args: &[Value],
    ) -> Result<Value, Value> {
        if gen_tag == 0 {
            // Legacy `make_host_cap_fn` path.
            let Some(mut handler) = self.host_cap_handler.take() else {
                return Err(self.make_type_error("HostCap invoked without registered host handler"));
            };
            let res = handler(self, HostCap(slot), args);
            self.host_cap_handler = Some(handler);
            return res;
        }
        let Some((handle, mut cb)) = self.roots.cap_table.take_callback(slot, gen_tag) else {
            return Err(self.make_type_error("Capability has been revoked"));
        };
        let res = match &mut cb {
            CapHandler::Fn(f) => f(self, handle, args),
            CapHandler::Method(m) => m(self, handle, this_val, args),
        };
        self.roots.cap_table.restore_callback(handle, cb);
        res
    }
}
