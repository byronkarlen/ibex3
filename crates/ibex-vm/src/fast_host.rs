//! CapTable-integrated fast leaf C-ABI host calls (`BuiltinId::InvokeHostCap = 7`).
//!
//! Stateless (`fn(f64, ...) -> f64`) and turn-scoped stateful (`fn(&mut S, f64, ...) -> f64`)
//! leaf capabilities dispatch directly from C (`dispatch_abi.h::ibex_try_call_cap_fast`) and AOT
//! without `PREP_SLOW()` or a Rust VM safepoint, while sharing `CapTable`'s Verus-verified
//! slot, generation, revocation, GC-marking, `max_caps`, and `T3` invariants.
//!
//! @ref LLP 0007.001#22-design-unified-capfastentry-inside-captable-no-new-builtinid — CapTable fast leaf host calls

use crate::abi::{CAP_FAST_F64_1, CAP_FAST_F64_2, CAP_FAST_F64_3, CAP_FAST_F64_4, CapFastEntry};
use crate::builtins::BuiltinId;
use crate::cap_table::{CapCallback, CapSlot, CapTableHandle};
pub use crate::fast_host_desc::{FastLeafRet, FastLeafScalarRet, StatefulFastLeaf, StatelessFastLeaf};
pub use crate::fast_host_str::{BorrowedOptStr, BorrowedStr, StrRet};
use crate::object::alloc_native_fn;
use crate::vm::{Vm, VmError};
use core::ffi::c_void;
use ibex_heap::{CellHeader, CellKind, FLAG_FROZEN, FLAG_IMMUTABLE_PROTO, NativeFnCell};
use ibex_value::Value;

// ---------------------------------------------------------------------------
// Stateless trampolines: `ctx` stores the Rust `fn(f64, ...) -> f64` pointer.
// On AAPCS64 and SysV x86-64, `ctx` is passed in integer reg 0 while `f64` args
// are already in FP regs 0..3, compiling to a single tail-jump instruction.
// ---------------------------------------------------------------------------

unsafe extern "C" fn tramp_stateless_1(ctx: *mut c_void, a0: f64) -> f64 {
    let f: fn(f64) -> f64 = unsafe { core::mem::transmute(ctx) };
    f(a0)
}

unsafe extern "C" fn tramp_stateless_2(ctx: *mut c_void, a0: f64, a1: f64) -> f64 {
    let f: fn(f64, f64) -> f64 = unsafe { core::mem::transmute(ctx) };
    f(a0, a1)
}

unsafe extern "C" fn tramp_stateless_3(ctx: *mut c_void, a0: f64, a1: f64, a2: f64) -> f64 {
    let f: fn(f64, f64, f64) -> f64 = unsafe { core::mem::transmute(ctx) };
    f(a0, a1, a2)
}

unsafe extern "C" fn tramp_stateless_4(
    ctx: *mut c_void,
    a0: f64,
    a1: f64,
    a2: f64,
    a3: f64,
) -> f64 {
    let f: fn(f64, f64, f64, f64) -> f64 = unsafe { core::mem::transmute(ctx) };
    f(a0, a1, a2, a3)
}

// ---------------------------------------------------------------------------
// Scoped stateful trampolines: `ctx` points to a guard-owned `BoundLeaf<S, F>`.
// ---------------------------------------------------------------------------

pub(crate) type RawTrampoline = (*mut c_void, unsafe fn(*mut c_void));

#[repr(C)]
struct BoundLeaf<S, F> {
    state: *mut S,
    func: F,
}

unsafe extern "C" fn tramp_stateful_1<S>(ctx: *mut c_void, a0: f64) -> f64 {
    let b = unsafe { &*(ctx as *const BoundLeaf<S, fn(&mut S, f64) -> f64>) };
    (b.func)(unsafe { &mut *b.state }, a0)
}

unsafe extern "C" fn tramp_stateful_2<S>(ctx: *mut c_void, a0: f64, a1: f64) -> f64 {
    let b = unsafe { &*(ctx as *const BoundLeaf<S, fn(&mut S, f64, f64) -> f64>) };
    (b.func)(unsafe { &mut *b.state }, a0, a1)
}

unsafe extern "C" fn tramp_stateful_3<S>(ctx: *mut c_void, a0: f64, a1: f64, a2: f64) -> f64 {
    let b = unsafe { &*(ctx as *const BoundLeaf<S, fn(&mut S, f64, f64, f64) -> f64>) };
    (b.func)(unsafe { &mut *b.state }, a0, a1, a2)
}

unsafe extern "C" fn tramp_stateful_4<S>(
    ctx: *mut c_void,
    a0: f64,
    a1: f64,
    a2: f64,
    a3: f64,
) -> f64 {
    let b = unsafe { &*(ctx as *const BoundLeaf<S, fn(&mut S, f64, f64, f64, f64) -> f64>) };
    (b.func)(unsafe { &mut *b.state }, a0, a1, a2, a3)
}

#[inline]
fn coerce_args_n<const N: usize>(vm: &mut Vm, args: &[Value]) -> Result<[f64; N], Value> {
    let argc = args.len();
    let mut scope = vm.root_scope();
    let h_args = scope.root_slice(args);
    let mut out = [f64::NAN; N];
    for (i, slot) in out.iter_mut().enumerate() {
        let v = if i < argc {
            scope.slice_get(h_args, i)
        } else {
            Value::UNDEFINED
        };
        *slot = crate::coerce::to_number(scope.vm(), v)?;
    }
    Ok(out)
}

impl Vm {
    pub(crate) fn mint_fast_host_cap_raw(
        &mut self,
        name: &str,
        fn_ptr: *const c_void,
        ctx: *mut c_void,
        kind_arity: u32,
        fallback: CapCallback,
    ) -> Result<(Value, CapSlot), VmError> {
        if self.roots.cap_table.live_count() >= self.roots.cap_table.max_caps() {
            return Err(VmError::OutOfMemory);
        }
        let ptr = alloc_native_fn(self, BuiltinId::InvokeHostCap as u32, name, 0)
            .map_err(|_| VmError::OutOfMemory)?;
        let (handle, gen_tag) = self
            .roots
            .cap_table
            .try_mint_with_fast(fallback, fn_ptr, ctx, kind_arity)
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

    /// Mint a generic stateless fast leaf `HostCap` supporting any combination of
    /// `(f64, &str, &[u8])` arguments and scalar return types (`f64`, `bool`, `Option<f64>`,
    /// `()`, `i32`, `u32`). Pure `f64 -> f64` leaves route directly to the inline
    /// `CAP_FAST_F64_1..4` register path; slice/multi-return leaves route through the shared
    /// `noinline` descriptor helper.
    ///
    /// @ref LLP 0007.002#24-generic-sealed-trait-rust-api — generic stateless fast host cap
    pub fn mint_fast_host_cap<Args, Ret, F>(
        &mut self,
        name: &str,
        f: F,
    ) -> Result<(Value, CapSlot), VmError>
    where
        Ret: FastLeafRet,
        F: StatelessFastLeaf<Args, Ret>,
    {
        let prep = f.prepare_stateless();
        self.mint_fast_host_cap_raw(
            name,
            prep.fn_ptr,
            prep.ctx,
            prep.kind_arity,
            prep.fallback,
        )
    }

    /// Mint a stateless fast leaf `HostCap` (`fn(f64) -> f64`) with ES2024 `to_number` fallback.
    pub fn mint_fast_host_cap_f64_1(
        &mut self,
        name: &str,
        f: fn(f64) -> f64,
    ) -> Result<(Value, CapSlot), VmError> {
        let fallback: CapCallback = Box::new(move |vm, handle, args| {
            let [a0] = coerce_args_n::<1>(vm, args)?;
            if !vm.is_cap_valid(handle) {
                return Err(vm.make_type_error("Capability has been revoked"));
            }
            Ok(Value::from_f64(f(a0)))
        });
        self.mint_fast_host_cap_raw(
            name,
            tramp_stateless_1 as *const c_void,
            f as *mut c_void,
            CAP_FAST_F64_1,
            fallback,
        )
    }

    /// Mint a stateless fast leaf `HostCap` (`fn(f64, f64) -> f64`) with ES2024 `to_number` fallback.
    pub fn mint_fast_host_cap_f64_2(
        &mut self,
        name: &str,
        f: fn(f64, f64) -> f64,
    ) -> Result<(Value, CapSlot), VmError> {
        let fallback: CapCallback = Box::new(move |vm, handle, args| {
            let [a0, a1] = coerce_args_n::<2>(vm, args)?;
            if !vm.is_cap_valid(handle) {
                return Err(vm.make_type_error("Capability has been revoked"));
            }
            Ok(Value::from_f64(f(a0, a1)))
        });
        self.mint_fast_host_cap_raw(
            name,
            tramp_stateless_2 as *const c_void,
            f as *mut c_void,
            CAP_FAST_F64_2,
            fallback,
        )
    }

    /// Mint a stateless fast leaf `HostCap` (`fn(f64, f64, f64) -> f64`) with ES2024 fallback.
    pub fn mint_fast_host_cap_f64_3(
        &mut self,
        name: &str,
        f: fn(f64, f64, f64) -> f64,
    ) -> Result<(Value, CapSlot), VmError> {
        let fallback: CapCallback = Box::new(move |vm, handle, args| {
            let [a0, a1, a2] = coerce_args_n::<3>(vm, args)?;
            if !vm.is_cap_valid(handle) {
                return Err(vm.make_type_error("Capability has been revoked"));
            }
            Ok(Value::from_f64(f(a0, a1, a2)))
        });
        self.mint_fast_host_cap_raw(
            name,
            tramp_stateless_3 as *const c_void,
            f as *mut c_void,
            CAP_FAST_F64_3,
            fallback,
        )
    }

    /// Mint a stateless fast leaf `HostCap` (`fn(f64, f64, f64, f64) -> f64`) with ES2024 fallback.
    pub fn mint_fast_host_cap_f64_4(
        &mut self,
        name: &str,
        f: fn(f64, f64, f64, f64) -> f64,
    ) -> Result<(Value, CapSlot), VmError> {
        let fallback: CapCallback = Box::new(move |vm, handle, args| {
            let [a0, a1, a2, a3] = coerce_args_n::<4>(vm, args)?;
            if !vm.is_cap_valid(handle) {
                return Err(vm.make_type_error("Capability has been revoked"));
            }
            Ok(Value::from_f64(f(a0, a1, a2, a3)))
        });
        self.mint_fast_host_cap_raw(
            name,
            tramp_stateless_4 as *const c_void,
            f as *mut c_void,
            CAP_FAST_F64_4,
            fallback,
        )
    }

    /// Execute `run` with one or more turn-scoped stateful fast leaf `HostCap`s borrowing `state: &mut S`.
    ///
    /// Every capability minted inside `setup` is unconditionally revoked on the originating
    /// `CapTable` (synchronously clearing `CapFastEntry` and `CapTable` callbacks, even if `run`
    /// swaps or moves `vm` via `std::mem::swap`) before `with_fast_host_ctx` returns or unwinds,
    /// ensuring `&mut S` never dangles and requires zero `unsafe` in embedder code.
    ///
    /// @ref LLP 0007.001#22-design-unified-capfastentry-inside-captable-no-new-builtinid — safe turn-scoped stateful host ctx
    /// @ref LLP 0007.002#21-move-safety-fix-for-with_fast_host_ctx — move-safe CapTableHandle revocation
    /// @ref LLP 0007.009#3-zero-alloc-with_fast_host_ctx--zst-closure-elision-cratesibex-vmsrcfast_hostrs-fast_host_descrs — inline RevokeGuard buffers
    pub fn with_fast_host_ctx<S, R>(
        &mut self,
        state: &mut S,
        setup: impl FnOnce(&mut FastHostScopeBuilder<'_, S>) -> Result<(), VmError>,
        run: impl FnOnce(&mut Vm) -> R,
    ) -> Result<R, VmError> {
        struct RevokeGuard {
            cap_table: CapTableHandle,
            slots_inline: [CapSlot; 16],
            slots_len: u8,
            slots_overflow: Vec<CapSlot>,
            // Raw allocations created via `Box::into_raw` so moving into this buffer never
            // re-asserts `Box` `noalias` and invalidates the `ctx` pointers stored in `CapTable`.
            tramps_inline: [RawTrampoline; 16],
            tramps_len: u8,
            tramps_overflow: Vec<RawTrampoline>,
        }
        impl Drop for RevokeGuard {
            fn drop(&mut self) {
                for slot in &self.slots_inline[..self.slots_len as usize] {
                    unsafe { self.cap_table.revoke_scoped(*slot) };
                }
                for slot in self.slots_overflow.drain(..) {
                    unsafe { self.cap_table.revoke_scoped(slot) };
                }
                for &(raw, drop_fn) in &self.tramps_inline[..self.tramps_len as usize] {
                    unsafe { drop_fn(raw) };
                }
                for (raw, drop_fn) in self.tramps_overflow.drain(..) {
                    unsafe { drop_fn(raw) };
                }
            }
        }
        unsafe fn noop_drop(_: *mut c_void) {}

        let mut guard = RevokeGuard {
            cap_table: self.roots.cap_table.clone_handle(),
            slots_inline: [CapSlot { slot: 0, generation: 0 }; 16],
            slots_len: 0,
            slots_overflow: Vec::new(),
            tramps_inline: [(core::ptr::null_mut(), noop_drop); 16],
            tramps_len: 0,
            tramps_overflow: Vec::new(),
        };
        let state_ptr: *mut S = state;
        {
            let mut builder = FastHostScopeBuilder {
                vm: self,
                state_ptr,
                slots_inline: &mut guard.slots_inline,
                slots_len: &mut guard.slots_len,
                slots_overflow: &mut guard.slots_overflow,
                tramps_inline: &mut guard.tramps_inline,
                tramps_len: &mut guard.tramps_len,
                tramps_overflow: &mut guard.tramps_overflow,
            };
            setup(&mut builder)?;
        }
        let result = run(self);
        drop(guard);
        Ok(result)
    }
}

unsafe fn drop_bound_leaf<S, F>(raw: *mut c_void) {
    unsafe { drop(Box::from_raw(raw as *mut BoundLeaf<S, F>)) };
}

/// Builder passed to `setup` in [`Vm::with_fast_host_ctx`] to mint turn-scoped stateful leaf caps.
pub struct FastHostScopeBuilder<'a, S> {
    vm: &'a mut Vm,
    state_ptr: *mut S,
    slots_inline: &'a mut [CapSlot; 16],
    slots_len: &'a mut u8,
    slots_overflow: &'a mut Vec<CapSlot>,
    tramps_inline: &'a mut [RawTrampoline; 16],
    tramps_len: &'a mut u8,
    tramps_overflow: &'a mut Vec<RawTrampoline>,
}

impl<S: 'static> FastHostScopeBuilder<'_, S> {
    #[inline(always)]
    fn push_slot(&mut self, slot: CapSlot) {
        let len = *self.slots_len as usize;
        if len < 16 {
            self.slots_inline[len] = slot;
            *self.slots_len = (len + 1) as u8;
        } else {
            self.slots_overflow.push(slot);
        }
    }

    #[inline(always)]
    fn push_trampoline(&mut self, owner: RawTrampoline) {
        let len = *self.tramps_len as usize;
        if len < 16 {
            self.tramps_inline[len] = owner;
            *self.tramps_len = (len + 1) as u8;
        } else {
            self.tramps_overflow.push(owner);
        }
    }

    /// Mint a generic turn-scoped stateful fast leaf `HostCap` borrowing `&mut S`.
    ///
    /// @ref LLP 0007.002#24-generic-sealed-trait-rust-api — generic stateful fast host cap
    pub fn mint<Args, Ret, F>(&mut self, name: &str, f: F) -> Result<(Value, CapSlot), VmError>
    where
        Ret: FastLeafRet,
        F: StatefulFastLeaf<S, Args, Ret>,
    {
        let prep = unsafe { f.prepare_stateful(self.state_ptr) };
        let res = self.vm.mint_fast_host_cap_raw(
            name,
            prep.fn_ptr,
            prep.ctx,
            prep.kind_arity,
            prep.fallback,
        );
        let (val, slot) = match res {
            Ok(pair) => pair,
            Err(e) => {
                if let Some((raw, drop_fn)) = prep.guard_owner {
                    unsafe { drop_fn(raw) };
                }
                return Err(e);
            }
        };
        if let Some(owner) = prep.guard_owner {
            self.push_trampoline(owner);
        }
        self.push_slot(slot);
        Ok((val, slot))
    }

    /// Mint a generic turn-scoped stateful fast leaf `HostCap` and bind it to `globalThis[name]`.
    pub fn bind_global<Args, Ret, F>(&mut self, name: &str, f: F) -> Result<CapSlot, VmError>
    where
        Ret: FastLeafRet,
        F: StatefulFastLeaf<S, Args, Ret>,
    {
        let (val, slot) = self.mint(name, f)?;
        self.vm.set_global(name, val)?;
        Ok(slot)
    }

    /// Ergonomic helper for inline closures borrowing `&str` from `&mut S` (avoids rustc HRTB
    /// closure inference limitations; zero host-side `String` allocation).
    pub fn bind_global_str<F>(&mut self, name: &str, f: F) -> Result<CapSlot, VmError>
    where
        F: for<'a> Fn(&'a mut S, &'a str) -> &'a str + 'static,
    {
        self.bind_global::<(&'static str,), BorrowedStr, F>(name, f)
    }

    /// Ergonomic helper for inline closures returning `Option<&str>` borrowed from `&mut S`
    /// (zero host-side `String` allocation; `None` returns JS `undefined`).
    pub fn bind_global_opt_str<F>(&mut self, name: &str, f: F) -> Result<CapSlot, VmError>
    where
        F: for<'a> Fn(&'a mut S, &'a str) -> Option<&'a str> + 'static,
    {
        self.bind_global::<(&'static str,), BorrowedOptStr, F>(name, f)
    }

    pub fn mint_f64_1(
        &mut self,
        name: &str,
        f: fn(&mut S, f64) -> f64,
    ) -> Result<(Value, CapSlot), VmError> {
        let raw = Box::into_raw(Box::new(BoundLeaf {
            state: self.state_ptr,
            func: f,
        })) as *mut c_void;
        let state_ptr = self.state_ptr;
        let fallback: CapCallback = Box::new(move |vm, handle, args| {
            let [a0] = coerce_args_n::<1>(vm, args)?;
            if !vm.is_cap_valid(handle) {
                return Err(vm.make_type_error("Capability has been revoked"));
            }
            Ok(Value::from_f64(f(unsafe { &mut *state_ptr }, a0)))
        });
        let res = self.vm.mint_fast_host_cap_raw(
            name,
            tramp_stateful_1::<S> as *const c_void,
            raw,
            CAP_FAST_F64_1,
            fallback,
        );
        let (val, slot) = match res {
            Ok(pair) => pair,
            Err(e) => {
                unsafe { drop_bound_leaf::<S, fn(&mut S, f64) -> f64>(raw) };
                return Err(e);
            }
        };
        self.push_trampoline((raw, drop_bound_leaf::<S, fn(&mut S, f64) -> f64>));
        self.push_slot(slot);
        Ok((val, slot))
    }

    pub fn mint_f64_2(
        &mut self,
        name: &str,
        f: fn(&mut S, f64, f64) -> f64,
    ) -> Result<(Value, CapSlot), VmError> {
        let raw = Box::into_raw(Box::new(BoundLeaf {
            state: self.state_ptr,
            func: f,
        })) as *mut c_void;
        let state_ptr = self.state_ptr;
        let fallback: CapCallback = Box::new(move |vm, handle, args| {
            let [a0, a1] = coerce_args_n::<2>(vm, args)?;
            if !vm.is_cap_valid(handle) {
                return Err(vm.make_type_error("Capability has been revoked"));
            }
            Ok(Value::from_f64(f(unsafe { &mut *state_ptr }, a0, a1)))
        });
        let res = self.vm.mint_fast_host_cap_raw(
            name,
            tramp_stateful_2::<S> as *const c_void,
            raw,
            CAP_FAST_F64_2,
            fallback,
        );
        let (val, slot) = match res {
            Ok(pair) => pair,
            Err(e) => {
                unsafe { drop_bound_leaf::<S, fn(&mut S, f64, f64) -> f64>(raw) };
                return Err(e);
            }
        };
        self.push_trampoline((raw, drop_bound_leaf::<S, fn(&mut S, f64, f64) -> f64>));
        self.push_slot(slot);
        Ok((val, slot))
    }

    pub fn mint_f64_3(
        &mut self,
        name: &str,
        f: fn(&mut S, f64, f64, f64) -> f64,
    ) -> Result<(Value, CapSlot), VmError> {
        let raw = Box::into_raw(Box::new(BoundLeaf {
            state: self.state_ptr,
            func: f,
        })) as *mut c_void;
        let state_ptr = self.state_ptr;
        let fallback: CapCallback = Box::new(move |vm, handle, args| {
            let [a0, a1, a2] = coerce_args_n::<3>(vm, args)?;
            if !vm.is_cap_valid(handle) {
                return Err(vm.make_type_error("Capability has been revoked"));
            }
            Ok(Value::from_f64(f(unsafe { &mut *state_ptr }, a0, a1, a2)))
        });
        let res = self.vm.mint_fast_host_cap_raw(
            name,
            tramp_stateful_3::<S> as *const c_void,
            raw,
            CAP_FAST_F64_3,
            fallback,
        );
        let (val, slot) = match res {
            Ok(pair) => pair,
            Err(e) => {
                unsafe { drop_bound_leaf::<S, fn(&mut S, f64, f64, f64) -> f64>(raw) };
                return Err(e);
            }
        };
        self.push_trampoline((raw, drop_bound_leaf::<S, fn(&mut S, f64, f64, f64) -> f64>));
        self.push_slot(slot);
        Ok((val, slot))
    }

    pub fn mint_f64_4(
        &mut self,
        name: &str,
        f: fn(&mut S, f64, f64, f64, f64) -> f64,
    ) -> Result<(Value, CapSlot), VmError> {
        let raw = Box::into_raw(Box::new(BoundLeaf {
            state: self.state_ptr,
            func: f,
        })) as *mut c_void;
        let state_ptr = self.state_ptr;
        let fallback: CapCallback = Box::new(move |vm, handle, args| {
            let [a0, a1, a2, a3] = coerce_args_n::<4>(vm, args)?;
            if !vm.is_cap_valid(handle) {
                return Err(vm.make_type_error("Capability has been revoked"));
            }
            Ok(Value::from_f64(f(
                unsafe { &mut *state_ptr },
                a0,
                a1,
                a2,
                a3,
            )))
        });
        let res = self.vm.mint_fast_host_cap_raw(
            name,
            tramp_stateful_4::<S> as *const c_void,
            raw,
            CAP_FAST_F64_4,
            fallback,
        );
        let (val, slot) = match res {
            Ok(pair) => pair,
            Err(e) => {
                unsafe { drop_bound_leaf::<S, fn(&mut S, f64, f64, f64, f64) -> f64>(raw) };
                return Err(e);
            }
        };
        self.push_trampoline((raw, drop_bound_leaf::<S, fn(&mut S, f64, f64, f64, f64) -> f64>));
        self.push_slot(slot);
        Ok((val, slot))
    }

    pub fn bind_global_f64_1(
        &mut self,
        name: &str,
        f: fn(&mut S, f64) -> f64,
    ) -> Result<CapSlot, VmError> {
        let (val, slot) = self.mint_f64_1(name, f)?;
        self.vm.set_global(name, val)?;
        Ok(slot)
    }

    pub fn bind_global_f64_2(
        &mut self,
        name: &str,
        f: fn(&mut S, f64, f64) -> f64,
    ) -> Result<CapSlot, VmError> {
        let (val, slot) = self.mint_f64_2(name, f)?;
        self.vm.set_global(name, val)?;
        Ok(slot)
    }

    pub fn bind_global_f64_3(
        &mut self,
        name: &str,
        f: fn(&mut S, f64, f64, f64) -> f64,
    ) -> Result<CapSlot, VmError> {
        let (val, slot) = self.mint_f64_3(name, f)?;
        self.vm.set_global(name, val)?;
        Ok(slot)
    }

    pub fn bind_global_f64_4(
        &mut self,
        name: &str,
        f: fn(&mut S, f64, f64, f64, f64) -> f64,
    ) -> Result<CapSlot, VmError> {
        let (val, slot) = self.mint_f64_4(name, f)?;
        self.vm.set_global(name, val)?;
        Ok(slot)
    }
}

/// Convenience helper for direct `CapFastEntry` creation inside `CapTable`.
#[inline]
pub(crate) const fn make_cap_fast_entry(
    fn_ptr: *const c_void,
    ctx: *mut c_void,
    kind_arity: u32,
    gen_tag: u16,
) -> CapFastEntry {
    CapFastEntry {
        fn_ptr,
        ctx,
        kind_arity,
        gen_tag: gen_tag as u32,
    }
}
