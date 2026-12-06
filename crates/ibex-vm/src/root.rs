//! Scope-branded transient GC handles (`Handle<'scope>`, `HandleSlice<'scope>`) and RAII
//! `RootScope` for allocating and re-entrant Rust VM helpers.
//!
//! @ref LLP 0005.001#tier-1--rootscope-scope-branded-handlescope-and-from-space-poisoning — RootScope and scope-branded handles

use crate::vm::Vm;
use core::marker::PhantomData;
use ibex_heap::{Heap, OutOfMemory};
use ibex_value::{HeapPtr32, Value};

/// Short-borrow GC-safe handle tied to an immutable borrow `&'a RootScope` / `&'a Vm`.
///
/// Because `'a` borrows the scope immutably, Rust's borrow checker statically forbids keeping
/// a `Local<'a>` alive across any `&mut Vm` / `scope.vm()` allocating or re-entrant call —
/// eliminating stale unrooted `HeapPtr32` bugs by construction (`LLP 0015` §4.2).
///
/// @ref LLP 0015#42-honest-crust-kernel-tcb--sound-short-borrow-locala-api-piloted-first — short-borrow Local<'a>
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct Local<'a>(Value, PhantomData<&'a ()>);

impl<'a> Local<'a> {
    #[inline(always)]
    pub const fn value(self) -> Value {
        self.0
    }

    #[inline(always)]
    pub const fn as_ptr(self) -> Option<HeapPtr32> {
        self.0.as_ptr()
    }

    #[inline(always)]
    pub const fn is_object(self) -> bool {
        self.0.is_object()
    }

    #[inline(always)]
    pub const fn is_string(self) -> bool {
        self.0.is_string()
    }

    #[inline(always)]
    pub const fn is_undefined(self) -> bool {
        self.0.is_undefined()
    }

    #[inline(always)]
    pub const fn is_null(self) -> bool {
        self.0.is_null()
    }
}

/// Fallible, `T2`-budgeted temporary Rust scratch buffer charged against `Heap::charge_aux`.
///
/// Prevents built-ins (`JSON.parse`, `Array.prototype.sort`, `Object.*`) from bypassing
/// `Heap::max_heap_bytes` with unbounded temporary `Vec<T>` allocations.
///
/// @ref LLP 0015#42-honest-crust-kernel-tcb--sound-short-borrow-locala-api-piloted-first — fallible budgeted VmScratch
pub struct VmScratch<T> {
    buf: Vec<T>,
    charged_bytes: usize,
}

impl<T> Default for VmScratch<T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T> VmScratch<T> {
    #[inline]
    pub const fn new() -> Self {
        Self {
            buf: Vec::new(),
            charged_bytes: 0,
        }
    }

    /// Allocate a scratch buffer with capacity for `cap` elements, charging `Heap::charge_aux` upfront.
    pub fn try_with_capacity(heap: &mut Heap, cap: usize) -> Result<Self, OutOfMemory> {
        let bytes = cap
            .checked_mul(core::mem::size_of::<T>())
            .ok_or(OutOfMemory)?;
        if bytes > 0 {
            heap.charge_aux(bytes)?;
        }
        let mut buf = Vec::new();
        if buf.try_reserve_exact(cap).is_err() {
            heap.release_aux(bytes);
            return Err(OutOfMemory);
        }
        let actual_bytes = buf.capacity().saturating_mul(core::mem::size_of::<T>());
        if actual_bytes > bytes
            && let Err(e) = heap.charge_aux(actual_bytes - bytes)
        {
            heap.release_aux(bytes);
            return Err(e);
        }
        Ok(Self {
            buf,
            charged_bytes: actual_bytes.max(bytes),
        })
    }

    /// Allocate a scratch buffer filled with `len` copies of `val`, charged to `Heap::charge_aux`.
    pub fn try_from_elem(heap: &mut Heap, val: T, len: usize) -> Result<Self, OutOfMemory>
    where
        T: Clone,
    {
        let mut s = Self::try_with_capacity(heap, len)?;
        s.buf.resize(len, val);
        Ok(s)
    }

    /// Push `val`, charging any vector capacity growth to `Heap::charge_aux` before reallocating.
    #[inline]
    pub fn try_push(&mut self, heap: &mut Heap, val: T) -> Result<(), OutOfMemory> {
        if self.buf.len() == self.buf.capacity() {
            let next_cap = self.buf.capacity().saturating_mul(2).max(8);
            let next_bytes = next_cap
                .checked_mul(core::mem::size_of::<T>())
                .ok_or(OutOfMemory)?;
            if next_bytes > self.charged_bytes {
                let delta = next_bytes - self.charged_bytes;
                heap.charge_aux(delta)?;
                self.charged_bytes = next_bytes;
            }
            if self.buf.try_reserve(1).is_err() {
                return Err(OutOfMemory);
            }
        }
        self.buf.push(val);
        Ok(())
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.buf.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.buf.is_empty()
    }

    #[inline]
    pub fn charged_bytes(&self) -> usize {
        self.charged_bytes
    }

    #[inline]
    pub fn as_slice(&self) -> &[T] {
        &self.buf
    }

    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        &mut self.buf
    }

    #[inline]
    pub fn into_iter_releasing(mut self, heap: &mut Heap) -> std::vec::IntoIter<T> {
        heap.release_aux(self.charged_bytes);
        self.charged_bytes = 0;
        core::mem::take(&mut self.buf).into_iter()
    }

    /// Explicitly release charged bytes back to `heap`.
    #[inline]
    pub fn release(mut self, heap: &mut Heap) {
        heap.release_aux(self.charged_bytes);
        self.charged_bytes = 0;
        let _ = core::mem::take(&mut self.buf);
    }
}

#[cfg(debug_assertions)]
impl<T> Drop for VmScratch<T> {
    fn drop(&mut self) {
        debug_assert!(
            self.charged_bytes == 0 || std::thread::panicking(),
            "VmScratch dropped with {} unreleased aux-budget bytes; call release() or into_iter_releasing()",
            self.charged_bytes
        );
    }
}

impl<T> core::ops::Deref for VmScratch<T> {
    type Target = [T];
    #[inline]
    fn deref(&self) -> &[T] {
        &self.buf
    }
}

impl<T> core::ops::DerefMut for VmScratch<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut [T] {
        &mut self.buf
    }
}

/// Scope-branded `Copy` handle indexing a GC-traced slot in `VmRoots::handles`.
///
/// Never borrows `&mut Vm` directly, yet its lifetime parameter `'scope` statically prevents
/// the handle from outliving its enclosing [`RootScope`] or being dereferenced after the scope
/// drops and truncates the handle stack.
///
/// @ref LLP 0005.001#tier-1--rootscope-scope-branded-handlescope-and-from-space-poisoning — scope-branded Handle
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct Handle<'scope>(u32, PhantomData<&'scope ()>);

impl<'scope> Handle<'scope> {
    /// Raw slot index in `VmRoots::handles` (valid only while the owning [`RootScope`] is alive).
    #[inline(always)]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Scope-branded `Copy` slice of contiguous GC-traced slots in `VmRoots::handles`.
///
/// @ref LLP 0005.001#tier-1--rootscope-scope-branded-handlescope-and-from-space-poisoning — scope-branded HandleSlice
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct HandleSlice<'scope> {
    start: u32,
    len: u32,
    _scope: PhantomData<&'scope ()>,
}

/// RAII root-stack guard that unconditionally truncates `VmRoots::handles` back to `mark`
/// on `Drop`, eliminating root-slot leaks on early `?` error returns and unwinds.
///
/// @ref LLP 0005.001#tier-1--rootscope-scope-branded-handlescope-and-from-space-poisoning — RAII RootScope
pub struct RootScope<'vm> {
    vm: &'vm mut Vm,
    mark: usize,
}

impl<'vm> RootScope<'vm> {
    #[inline]
    pub fn new(vm: &'vm mut Vm) -> Self {
        let mark = vm.roots.handles.len();
        Self { vm, mark }
    }

    /// Push `val` onto the VM root stack and return a scope-branded `Handle`.
    #[inline(always)]
    pub fn root(&mut self, val: Value) -> Handle<'vm> {
        let idx = self.vm.roots.handles.len() as u32;
        let will_grow = self.vm.roots.handles.len() == self.vm.roots.handles.capacity();
        if will_grow {
            let grow_bytes = self
                .vm
                .roots
                .handles
                .capacity()
                .max(16)
                .saturating_mul(core::mem::size_of::<Value>());
            self.vm.precheck_aux_growth(grow_bytes);
        }
        self.vm.roots.handles.push(val);
        if will_grow {
            let _ = self.vm.sync_kernel_aux_bytes();
        }
        Handle(idx, PhantomData)
    }

    /// Push an entire slice of values contiguously onto the VM root stack.
    #[inline]
    pub fn root_slice(&mut self, vals: &[Value]) -> HandleSlice<'vm> {
        let start = self.vm.roots.handles.len() as u32;
        let old_cap = self.vm.roots.handles.capacity();
        if self.vm.roots.handles.len().saturating_add(vals.len()) > old_cap {
            let grow_bytes = vals
                .len()
                .max(old_cap)
                .saturating_mul(core::mem::size_of::<Value>());
            self.vm.precheck_aux_growth(grow_bytes);
        }
        self.vm.roots.handles.extend_from_slice(vals);
        if self.vm.roots.handles.capacity() != old_cap {
            let _ = self.vm.sync_kernel_aux_bytes();
        }
        HandleSlice {
            start,
            len: vals.len() as u32,
            _scope: PhantomData,
        }
    }

    /// Read the current (possibly GC-relocated) `Value` stored in `h`.
    #[inline(always)]
    pub fn get(&self, h: Handle<'vm>) -> Value {
        self.vm.roots.handles[h.0 as usize]
    }

    /// Borrow the current (possibly GC-relocated) `Value` as a short-borrow [`Local<'a>`]
    /// tied to `&'a self`, preventing use across any subsequent `&mut self` / `scope.vm()` call.
    #[inline(always)]
    pub fn get_local<'a>(&'a self, h: Handle<'vm>) -> Local<'a> {
        Local(self.vm.roots.handles[h.0 as usize], PhantomData)
    }

    /// Read the current (possibly GC-relocated) `HeapPtr32` stored in `h`.
    #[inline(always)]
    pub fn get_ptr(&self, h: Handle<'vm>) -> HeapPtr32 {
        self.vm.roots.handles[h.0 as usize]
            .as_ptr()
            .expect("rooted Handle does not contain a HeapPtr32")
    }

    /// Update the rooted slot `h` with a new `Value`.
    #[inline(always)]
    pub fn set(&mut self, h: Handle<'vm>, val: Value) {
        self.vm.roots.handles[h.0 as usize] = val;
    }

    /// Number of elements in a rooted `HandleSlice`.
    #[inline(always)]
    pub fn slice_len(&self, s: HandleSlice<'vm>) -> usize {
        s.len as usize
    }

    /// Read element `idx` from a rooted `HandleSlice`.
    #[inline(always)]
    pub fn slice_get(&self, s: HandleSlice<'vm>, idx: usize) -> Value {
        debug_assert!(idx < s.len as usize);
        self.vm.roots.handles[s.start as usize + idx]
    }

    /// Copy the current (post-GC) values of `s` into a fresh `Vec<Value>` for call boundaries.
    #[inline]
    pub fn slice_to_vec(&self, s: HandleSlice<'vm>) -> Vec<Value> {
        let start = s.start as usize;
        let end = start + s.len as usize;
        self.vm.roots.handles[start..end].to_vec()
    }

    /// Borrow the underlying `&mut Vm` to perform allocations or nested calls.
    #[inline(always)]
    pub fn vm(&mut self) -> &mut Vm {
        self.vm
    }

    /// Read-only borrow of the underlying `&Vm`.
    #[inline(always)]
    pub fn vm_ref(&self) -> &Vm {
        self.vm
    }

    /// Create a nested RAII sub-scope (e.g., inside a loop body to avoid unbounded root growth).
    #[inline]
    pub fn sub_scope(&mut self) -> RootScope<'_> {
        RootScope::new(self.vm)
    }
}

impl Drop for RootScope<'_> {
    #[inline(always)]
    fn drop(&mut self) {
        self.vm.roots.handles.truncate(self.mark);
    }
}

impl Vm {
    /// Open a new RAII [`RootScope`] for transient GC handles.
    #[inline]
    pub fn root_scope(&mut self) -> RootScope<'_> {
        RootScope::new(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi::{StateBox, VmState};
    use core::ptr::NonNull;

    /// Miri-validated single-active-context C dispatch <-> Rust slow-path re-entry mock
    /// exercising `StateBox(NonNull<VmState>)` + `NonNull<Vm>` under both Stacked Borrows
    /// and Tree Borrows.
    ///
    /// @ref LLP 0015#42-honest-crust-kernel-tcb--sound-short-borrow-locala-api-piloted-first — Miri C re-entry test
    #[test]
    fn miri_dispatch_reentry_single_active_context() {
        struct MockVm {
            state: StateBox,
            heap_nursery_ptr: u32,
            slow_calls: u32,
        }

        fn mock_slow_path(state: *mut VmState, bump: u32) -> u32 {
            // Reconstruct `&mut MockVm` via `NonNull` exactly like `slow.rs::vm_from_state`:
            let vm_nn = unsafe { NonNull::new_unchecked((*state).vm_ptr as *mut MockVm) };
            let vm = unsafe { &mut *vm_nn.as_ptr() };
            vm.heap_nursery_ptr = unsafe { (*state).nursery_ptr };
            vm.slow_calls += 1;
            vm.heap_nursery_ptr += bump;
            vm.state.nursery_ptr = vm.heap_nursery_ptr;
            vm.state.nursery_ptr
        }

        fn mock_c_dispatch(state: *mut VmState) -> u32 {
            unsafe {
                (*state).nursery_ptr += 16;
                let after1 = mock_slow_path(state, 32);
                // C frame continues reading/writing `state` through the ORIGINAL `state_ptr`!
                assert_eq!((*state).nursery_ptr, after1);
                (*state).nursery_ptr += 8;
                let after2 = mock_slow_path(state, 64);
                assert_eq!((*state).nursery_ptr, after2);
                (*state).nursery_ptr
            }
        }

        let mut vm = MockVm {
            state: StateBox::new(unsafe { core::mem::zeroed() }),
            heap_nursery_ptr: 4096,
            slow_calls: 0,
        };
        vm.state.nursery_ptr = 4096;

        // Exact entry sequence from `Vm::enter_c_dispatch`:
        let vm_nn = NonNull::from(&mut vm);
        let state_ptr = unsafe {
            let sp = (*vm_nn.as_ptr()).state.as_ptr();
            (*sp).vm_ptr = vm_nn.as_ptr().cast();
            sp
        };
        let end_ptr = mock_c_dispatch(state_ptr);
        assert_eq!(end_ptr, 4096 + 16 + 32 + 8 + 64);
        assert_eq!(vm.state.nursery_ptr, end_ptr);
        assert_eq!(vm.heap_nursery_ptr, end_ptr);
        assert_eq!(vm.slow_calls, 2);
    }

    #[test]
    fn miri_local_short_borrow_value_semantics() {
        let backing = Value::from_f64(42.5);
        let local = Local(backing, PhantomData);
        assert_eq!(local.value(), backing);
        assert!(!local.is_object());
        assert!(!local.is_string());
        assert!(!local.is_undefined());
        assert!(!local.is_null());
        assert!(local.as_ptr().is_none());
    }
}
