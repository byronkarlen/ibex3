//! Host-owned generational `CapTable` outside the GC heap and frozen unforgeable `HostCap`
//! callable cells with synchronous revocation and GC-driven slot reclamation.
//!
//! @ref LLP 0006.005#3-unforgeable-attenuated-revocable-hostcap--generational-captable — generational CapTable & HostCap

use crate::builtins::BuiltinId;
use crate::object::alloc_native_fn;
use crate::vm::{Vm, VmError};
use ibex_heap::{CellHeader, CellKind, FLAG_FROZEN, FLAG_IMMUTABLE_PROTO, NativeFnCell};
use ibex_value::{HostCap, Value};

/// Monotonic revocation epoch bumped by [`CapTable::revoke_all`].
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct RevocationEpoch(pub u64);

/// Generational capability handle owned by the Rust host.
/// Never exposed as a raw integer or pointer to guest JavaScript.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct CapSlot {
    pub slot: u32,
    pub generation: u32,
}

/// Rust capability invocation callback invoked when guest JS calls a minted `HostCap`.
pub type CapCallback = Box<dyn FnMut(&mut Vm, CapSlot, &[Value]) -> Result<Value, Value>>;

/// Rust capability invocation callback that also receives the JS `this` receiver (for prototype methods).
pub type MethodCapCallback =
    Box<dyn FnMut(&mut Vm, CapSlot, Value, &[Value]) -> Result<Value, Value>>;

pub(crate) enum CapHandler {
    Fn(CapCallback),
    Method(MethodCapCallback),
}

struct CapEntry {
    generation: u32,
    epoch: RevocationEpoch,
    alive: bool,
    revoked: bool,
    gc_marked: bool,
    callback: Option<CapHandler>,
}

/// Default maximum number of GC-live `HostCap` slots permitted per `CapTable`.
///
/// @ref LLP 0013#5-concrete-ibex3-gaps-closed-under-this-rfc — CapTable max_caps ceiling
pub const DEFAULT_MAX_CAPS: usize = 4096;

/// Host-owned generational capability table living strictly outside the GC heap.
///
/// - Each live `HostCap` JS cell is a frozen `NativeFnCell` (`FLAG_FROZEN | FLAG_IMMUTABLE_PROTO`)
///   carrying `bound_cap = slot` and non-zero `header.aux() = gen_tag`.
/// - Major GC marks reachable `HostCap` cells via `RootVisitor::on_live_host_cap` and sweeps
///   unreachable slots in `finish_major_gc`, dropping callbacks and recycling slots with a bumped
///   generation so stale handles are never aliased.
pub struct CapTable {
    entries: Vec<CapEntry>,
    free_list: Vec<u32>,
    epoch: RevocationEpoch,
    live_count: usize,
    max_caps: usize,
}

impl Default for CapTable {
    fn default() -> Self {
        Self::new()
    }
}

impl CapTable {
    pub fn new() -> Self {
        Self {
            entries: Vec::new(),
            free_list: Vec::new(),
            epoch: RevocationEpoch(1),
            live_count: 0,
            max_caps: DEFAULT_MAX_CAPS,
        }
    }

    #[inline]
    pub fn max_caps(&self) -> usize {
        self.max_caps
    }

    #[inline]
    pub fn set_max_caps(&mut self, max_caps: usize) {
        self.max_caps = max_caps;
    }

    /// Map a 32-bit generation to a non-zero 16-bit tag (`1..=65535`) stored in `NativeFnCell.header.aux`.
    /// Tag `0` is reserved for legacy `make_host_cap_fn` wrappers.
    #[inline]
    pub const fn gen_tag(generation: u32) -> u16 {
        ((generation.wrapping_sub(1) % 65_535) + 1) as u16
    }

    #[inline]
    pub fn epoch(&self) -> RevocationEpoch {
        self.epoch
    }

    /// Number of GC-live `HostCap` slots currently allocated in this table (including revoked
    /// slots whose JS wrapper has not yet been collected).
    #[inline]
    pub fn live_count(&self) -> usize {
        self.live_count
    }

    /// Number of currently callable (live and unrevoked in the current epoch) capabilities.
    pub fn active_count(&self) -> usize {
        let ep = self.epoch;
        self.entries
            .iter()
            .filter(|e| e.alive && !e.revoked && e.epoch == ep)
            .count()
    }

    /// Mint a new generational capability slot holding `callback`, enforcing `max_caps`.
    pub fn try_mint(&mut self, callback: CapCallback) -> Option<(CapSlot, u16)> {
        if self.live_count >= self.max_caps {
            return None;
        }
        Some(self.mint_handler(CapHandler::Fn(callback)))
    }

    /// Mint a new generational capability slot holding a receiver-aware `MethodCapCallback`,
    /// enforcing `max_caps`.
    pub fn try_mint_method(&mut self, callback: MethodCapCallback) -> Option<(CapSlot, u16)> {
        if self.live_count >= self.max_caps {
            return None;
        }
        Some(self.mint_handler(CapHandler::Method(callback)))
    }

    /// Mint a new generational capability slot holding `callback`.
    pub fn mint(&mut self, callback: CapCallback) -> (CapSlot, u16) {
        self.mint_handler(CapHandler::Fn(callback))
    }

    /// Mint a new generational capability slot holding a receiver-aware `MethodCapCallback`.
    pub fn mint_method(&mut self, callback: MethodCapCallback) -> (CapSlot, u16) {
        self.mint_handler(CapHandler::Method(callback))
    }

    fn mint_handler(&mut self, handler: CapHandler) -> (CapSlot, u16) {
        let ep = self.epoch;
        if let Some(slot) = self.free_list.pop() {
            let e = &mut self.entries[slot as usize];
            debug_assert!(!e.alive);
            e.epoch = ep;
            e.alive = true;
            e.revoked = false;
            e.gc_marked = false;
            e.callback = Some(handler);
            self.live_count += 1;
            let handle = CapSlot {
                slot,
                generation: e.generation,
            };
            (handle, Self::gen_tag(e.generation))
        } else {
            let slot = self.entries.len() as u32;
            let generation = 1u32;
            self.entries.push(CapEntry {
                generation,
                epoch: ep,
                alive: true,
                revoked: false,
                gc_marked: false,
                callback: Some(handler),
            });
            self.live_count += 1;
            (CapSlot { slot, generation }, Self::gen_tag(generation))
        }
    }

    /// Synchronously revoke a single capability handle, immediately dropping its Rust callback.
    pub fn revoke(&mut self, handle: CapSlot) -> bool {
        let Some(e) = self.entries.get_mut(handle.slot as usize) else {
            return false;
        };
        if !e.alive || e.generation != handle.generation || e.revoked {
            return false;
        }
        e.revoked = true;
        e.callback = None;
        true
    }

    /// Synchronously revoke all capabilities minted in previous epochs and bump [`RevocationEpoch`].
    pub fn revoke_all(&mut self) -> RevocationEpoch {
        self.epoch = RevocationEpoch(self.epoch.0.wrapping_add(1).max(1));
        for e in &mut self.entries {
            if e.alive {
                e.revoked = true;
                e.callback = None;
            }
        }
        self.epoch
    }

    /// Returns `true` iff `handle` is live, unrevoked, and belongs to the current epoch.
    #[inline]
    pub fn is_valid(&self, handle: CapSlot) -> bool {
        self.entries.get(handle.slot as usize).is_some_and(|e| {
            e.alive && !e.revoked && e.generation == handle.generation && e.epoch == self.epoch
        })
    }

    pub(crate) fn take_callback(&mut self, slot: u32, gen_tag: u16) -> Option<(CapSlot, CapHandler)> {
        let ep = self.epoch;
        let e = self.entries.get_mut(slot as usize)?;
        if !e.alive || e.revoked || e.epoch != ep || Self::gen_tag(e.generation) != gen_tag {
            return None;
        }
        let cb = e.callback.take()?;
        Some((
            CapSlot {
                slot,
                generation: e.generation,
            },
            cb,
        ))
    }

    pub(crate) fn restore_callback(&mut self, handle: CapSlot, cb: CapHandler) {
        if let Some(e) = self.entries.get_mut(handle.slot as usize)
            && e.alive
            && !e.revoked
            && e.generation == handle.generation
            && e.epoch == self.epoch
        {
            e.callback = Some(cb);
        }
    }

    pub(crate) fn begin_gc_mark(&mut self) {
        for e in &mut self.entries {
            e.gc_marked = false;
        }
    }

    #[inline]
    pub(crate) fn mark_live(&mut self, slot: u32, gen_tag: u16) {
        if let Some(e) = self.entries.get_mut(slot as usize)
            && e.alive
            && Self::gen_tag(e.generation) == gen_tag
        {
            e.gc_marked = true;
        }
    }

    /// Reclaim every `CapEntry` whose JS `HostCap` cell was unreachable during major GC.
    pub(crate) fn sweep_unmarked(&mut self) -> usize {
        let mut reclaimed = 0usize;
        for (idx, e) in self.entries.iter_mut().enumerate() {
            if e.alive && !e.gc_marked {
                e.alive = false;
                e.revoked = true;
                e.callback = None;
                e.generation = e.generation.wrapping_add(1).max(1);
                self.free_list.push(idx as u32);
                self.live_count -= 1;
                reclaimed += 1;
            }
        }
        reclaimed
    }

    /// Clear all entries and reset epoch (used by `Vm::reset_from_template`).
    pub fn clear(&mut self) {
        self.entries.clear();
        self.free_list.clear();
        self.epoch = RevocationEpoch(1);
        self.live_count = 0;
    }

    /// Rebind a known prelude `CapSlot` at its exact `(slot, generation)` after a
    /// `RealmTemplate` reset so frozen `NativeFnCell` handles in the restored heap
    /// dispatch to `callback` with zero heap mutation.
    pub(crate) fn bind_prelude_slot(
        &mut self,
        handle: CapSlot,
        callback: CapCallback,
    ) -> Result<(), VmError> {
        if self.live_count >= self.max_caps {
            return Err(VmError::OutOfMemory);
        }
        let idx = handle.slot as usize;
        if idx >= self.entries.len() {
            let old_len = self.entries.len();
            self.entries.resize_with(idx + 1, || CapEntry {
                generation: 1,
                epoch: self.epoch,
                alive: false,
                revoked: true,
                gc_marked: false,
                callback: None,
            });
            for gap in old_len..idx {
                self.free_list.push(gap as u32);
            }
        } else {
            self.free_list.retain(|&s| s != handle.slot);
        }
        let e = &mut self.entries[idx];
        if e.alive {
            return Err(VmError::Verify(format!(
                "duplicate prelude CapSlot binding for slot {}",
                handle.slot
            )));
        }
        e.generation = handle.generation;
        e.epoch = self.epoch;
        e.alive = true;
        e.revoked = false;
        e.gc_marked = false;
        e.callback = Some(CapHandler::Fn(callback));
        self.live_count += 1;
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
        Ok((out, handle))
    }

    /// Synchronously revoke a single [`CapSlot`] capability.
    pub fn revoke_cap(&mut self, handle: CapSlot) -> bool {
        self.roots.cap_table.revoke(handle)
    }

    /// Synchronously revoke all live capabilities in this VM and advance the revocation epoch.
    pub fn revoke_all_caps(&mut self) -> RevocationEpoch {
        self.roots.cap_table.revoke_all()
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
