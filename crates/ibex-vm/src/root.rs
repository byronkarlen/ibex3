//! Scope-branded transient GC handles (`Handle<'scope>`, `HandleSlice<'scope>`) and RAII
//! `RootScope` for allocating and re-entrant Rust VM helpers.
//!
//! @ref LLP 0005.001#tier-1--rootscope-scope-branded-handlescope-and-from-space-poisoning — RootScope and scope-branded handles

use crate::vm::Vm;
use core::marker::PhantomData;
use ibex_value::{HeapPtr32, Value};

/// Scope-branded `Copy` handle indexing a GC-traced slot in `VmRoots::handles`.
///
/// Never borrows `&mut Vm` directly, yet its lifetime parameter `'scope` statically prevents
/// the handle from outliving its enclosing [`RootScope`] or being dereferenced after the scope
/// drops and truncates the handle stack.
///
/// @ref LLP 0005.001#tier-1--rootscope-scope-branded-handlescope-and-from-space-poisoning — scope-branded Handle
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct Handle<'scope>(u32, PhantomData<&'scope ()>);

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
        self.vm.roots.handles.push(val);
        Handle(idx, PhantomData)
    }

    /// Push an entire slice of values contiguously onto the VM root stack.
    #[inline]
    pub fn root_slice(&mut self, vals: &[Value]) -> HandleSlice<'vm> {
        let start = self.vm.roots.handles.len() as u32;
        self.vm.roots.handles.extend_from_slice(vals);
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
