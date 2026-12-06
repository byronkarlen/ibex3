//! String-returning generic descriptor fast leaves for `CapTable` (`LLP 0007.003` §3).
//!
//! Supports `&str` / `Option<&str>` (borrowing `&mut S` with zero host allocation!), `String`,
//! `Option<String>`, and stateless `&'static str` / `Option<&'static str>` returns on
//! `with_fast_host_ctx` and `mint_fast_host_cap` through `CAP_FAST_FLAG_RET_STR`.
//!
//! Fast-path ASCII returns (`<= 4096` bytes) bump-allocate directly in the JS nursery with
//! zero GC safepoints (safe for pre-spill AOT `compact_ics`). On nursery full, non-ASCII,
//! or >4 KiB strings, the returned `String` is stashed in the leaf's own `Cell<Option<String>>`
//! and consumed by the immediately following slow-path `fallback`, guaranteeing exact single
//! invocation of the host closure.
//!
//! @ref LLP 0007.003#32-zero-gc-nursery-fast-allocation--single-invocation-stash-on-overflow — string-returning CapFast leaves

use crate::abi::{
    CAP_ARG_BYTES, CAP_ARG_F64, CAP_ARG_STR, CAP_FAST_STR_RET_1, CapFastArg, VmState,
    pack_cap_fast_desc_str,
};
use crate::cap_table::CapCallback;
use crate::fast_host_desc::{
    FastLeafRet, FastStrScratch, PreparedFastLeaf, StatefulFastLeaf, StatelessFastLeaf,
    decode_fast_bytes, decode_fast_str, resolve_buffer_arg_ro, sealed, validate_buffer_arg_type,
};
use crate::vm::Vm;
use core::cell::Cell;
use core::ffi::c_void;
use ibex_heap::{CellHeader, CellKind, StringInlineCell};
use ibex_value::{HeapPtr32, Value};

const FAST_STR_MAX_INLINE_BYTES: usize = 4096;

/// Marker return type for owned/static string-returning leaves (`String`, `Option<String>`, etc.).
pub struct StrRet<R>(core::marker::PhantomData<R>);
/// Marker return type for stateful closures returning `&'a str` borrowed from `&'a mut S`.
pub struct BorrowedStr;
/// Marker return type for stateful closures returning `Option<&'a str>` borrowed from `&'a mut S`.
pub struct BorrowedOptStr;

impl<R: 'static> sealed::Sealed for StrRet<R> {}
impl<R: 'static> FastLeafRet for StrRet<R> {}

impl sealed::Sealed for String {}
impl FastLeafRet for String {}

impl sealed::Sealed for Option<String> {}
impl FastLeafRet for Option<String> {}

impl sealed::Sealed for &'static str {}
impl FastLeafRet for &'static str {}

impl sealed::Sealed for Option<&'static str> {}
impl FastLeafRet for Option<&'static str> {}

impl sealed::Sealed for BorrowedStr {}
impl FastLeafRet for BorrowedStr {}

impl sealed::Sealed for BorrowedOptStr {}
impl FastLeafRet for BorrowedOptStr {}

/// Owned string return types for stateful leaves (`String`, `Option<String>`).
/// Borrowed `&str`/`Option<&str>` (including `'static` literals) route through `BorrowedStr`/`BorrowedOptStr`.
pub trait FastLeafOwnedStrRet: FastLeafRet {
    #[doc(hidden)]
    fn as_opt_str(&self) -> Option<&str>;
    #[doc(hidden)]
    fn into_opt_string(self) -> Option<String>;
}

impl FastLeafOwnedStrRet for String {
    #[inline(always)]
    fn as_opt_str(&self) -> Option<&str> {
        Some(self.as_str())
    }
    #[inline(always)]
    fn into_opt_string(self) -> Option<String> {
        Some(self)
    }
}

impl FastLeafOwnedStrRet for Option<String> {
    #[inline(always)]
    fn as_opt_str(&self) -> Option<&str> {
        self.as_deref()
    }
    #[inline(always)]
    fn into_opt_string(self) -> Option<String> {
        self
    }
}

/// String return types for stateless leaves (`String`, `Option<String>`, `&'static str`, `Option<&'static str>`).
pub trait FastLeafStatelessStrRet: FastLeafRet {
    #[doc(hidden)]
    fn as_opt_str(&self) -> Option<&str>;
    #[doc(hidden)]
    fn into_opt_string(self) -> Option<String>;
}

impl FastLeafStatelessStrRet for String {
    #[inline(always)]
    fn as_opt_str(&self) -> Option<&str> {
        Some(self.as_str())
    }
    #[inline(always)]
    fn into_opt_string(self) -> Option<String> {
        Some(self)
    }
}

impl FastLeafStatelessStrRet for Option<String> {
    #[inline(always)]
    fn as_opt_str(&self) -> Option<&str> {
        self.as_deref()
    }
    #[inline(always)]
    fn into_opt_string(self) -> Option<String> {
        self
    }
}

impl FastLeafStatelessStrRet for &'static str {
    #[inline(always)]
    fn as_opt_str(&self) -> Option<&str> {
        Some(self)
    }
    #[inline(always)]
    fn into_opt_string(self) -> Option<String> {
        Some((*self).to_owned())
    }
}

impl FastLeafStatelessStrRet for Option<&'static str> {
    #[inline(always)]
    fn as_opt_str(&self) -> Option<&str> {
        *self
    }
    #[inline(always)]
    fn into_opt_string(self) -> Option<String> {
        self.map(str::to_owned)
    }
}

struct StatelessStrLeaf<F> {
    func: F,
    pending: Cell<Option<String>>,
}

struct BoundStrLeaf<S, F> {
    state: *mut S,
    func: F,
    pending: Cell<Option<String>>,
}

/// Raw heap owner created via `Box::into_raw` so moving it into a closure never re-asserts
/// `Box` `noalias` and invalidates the `ctx` pointer stored in `CapTable`.
struct OwnedRawStr<T>(*mut T);

impl<T> OwnedRawStr<T> {
    fn new(val: T) -> Self {
        Self(Box::into_raw(Box::new(val)))
    }
    fn as_c_void(&self) -> *mut c_void {
        self.0 as *mut c_void
    }
    unsafe fn as_ref(&self) -> &T {
        unsafe { &*self.0 }
    }
}

impl<T> Drop for OwnedRawStr<T> {
    fn drop(&mut self) {
        unsafe { drop(Box::from_raw(self.0)) };
    }
}

unsafe fn drop_bound_str_leaf<S, F>(raw: *mut c_void) {
    unsafe { drop(Box::from_raw(raw as *mut BoundStrLeaf<S, F>)) };
}

#[inline(always)]
fn has_pending(cell: &Cell<Option<String>>) -> bool {
    let cur = cell.take();
    let is_some = cur.is_some();
    if is_some {
        cell.set(cur);
    }
    is_some
}

/// Zero-GC nursery bump-allocation for ASCII string returns (`<= 4096` bytes).
/// Returns `true` and writes `*out_ret` on success, or `false` if the caller must stash
/// the string for the slow fallback (non-ASCII, long string, or nursery full).
#[inline]
unsafe fn try_alloc_str_in_nursery(vm: &mut VmState, s: &str, out_ret: *mut u64) -> bool {
    let bytes = s.as_bytes();
    let len = bytes.len();
    if len == 0 {
        if !vm.empty_str.is_null() {
            unsafe { *out_ret = Value::from_string(vm.empty_str).raw() };
            return true;
        }
        return false;
    }
    if len == 1 {
        let b = bytes[0];
        if b < 128 && !vm.ascii_chars.is_null() {
            let p = unsafe { *vm.ascii_chars.add(b as usize) };
            if !p.is_null() {
                unsafe { *out_ret = Value::from_string(p).raw() };
                return true;
            }
        }
    }
    if len > FAST_STR_MAX_INLINE_BYTES {
        return false;
    }
    let sz = ibex_heap::string_inline_size(len) as u32;
    let Some(next) = vm.nursery_ptr.checked_add(sz) else {
        return false;
    };
    if next > vm.nursery_end {
        return false;
    }
    let off = vm.nursery_ptr;
    unsafe {
        let raw = vm.cage_base.add(off as usize);
        let dst = raw.add(core::mem::size_of::<StringInlineCell>());
        let mut hi = 0u8;
        let mut i = 0usize;
        while i + 8 <= len {
            let w = core::ptr::read_unaligned(bytes.as_ptr().add(i) as *const u64);
            core::ptr::write_unaligned(dst.add(i) as *mut u64, w);
            if (w & 0x8080_8080_8080_8080) != 0 {
                return false;
            }
            i += 8;
        }
        while i < len {
            let b = *bytes.get_unchecked(i);
            *dst.add(i) = b;
            hi |= b;
            i += 1;
        }
        if (hi & 0x80) != 0 {
            return false;
        }
        let cell = raw as *mut StringInlineCell;
        (*cell).header = CellHeader::new(CellKind::StringInline, 0, 0, len as u32);
        (*cell).hash = 0;
        (*cell).byte_len = len as u32;
        vm.nursery_ptr = next;
        *out_ret = Value::from_string(HeapPtr32::new(off)).raw();
    }
    true
}

#[inline]
fn alloc_opt_str_slow(vm: &mut Vm, opt: Option<&str>) -> Result<Value, Value> {
    match opt {
        Some(s) => {
            let sp = vm
                .alloc_str(s)
                .map_err(|_| vm.make_type_error("Out of memory"))?;
            Ok(Value::from_string(sp))
        }
        None => Ok(Value::UNDEFINED),
    }
}

#[inline]
unsafe fn finish_fast_str_opt(
    vm: &mut VmState,
    opt: Option<&str>,
    pending: &Cell<Option<String>>,
    out_ret: *mut u64,
) -> i32 {
    match opt {
        None => {
            unsafe { *out_ret = Value::UNDEFINED.raw() };
            1
        }
        Some(s) => {
            if unsafe { try_alloc_str_in_nursery(vm, s, out_ret) } {
                1
            } else {
                pending.set(Some(s.to_owned()));
                0
            }
        }
    }
}

#[inline]
unsafe fn finish_fast_owned_opt(
    vm: &mut VmState,
    opt: Option<String>,
    pending: &Cell<Option<String>>,
    out_ret: *mut u64,
) -> i32 {
    match opt {
        None => {
            unsafe { *out_ret = Value::UNDEFINED.raw() };
            1
        }
        Some(s) => {
            if unsafe { try_alloc_str_in_nursery(vm, &s, out_ret) } {
                1
            } else {
                pending.set(Some(s));
                0
            }
        }
    }
}

macro_rules! str_arg_kind {
    (f64) => { CAP_ARG_F64 };
    (str) => { CAP_ARG_STR };
    (bytes) => { CAP_ARG_BYTES };
}
macro_rules! str_arg_marker {
    (f64) => { f64 };
    (str) => { &'static str };
    (bytes) => { &'static [u8] };
}
macro_rules! str_arg_hrtb {
    (f64, $lt:lifetime) => { f64 };
    (str, $lt:lifetime) => { &$lt str };
    (bytes, $lt:lifetime) => { &$lt [u8] };
}
macro_rules! str_scratch_decl {
    (str, $s:ident) => { let mut $s = FastStrScratch::new(); };
    (f64, $s:ident) => {};
    (bytes, $s:ident) => {};
}
macro_rules! str_decode_fast {
    (f64, $args:expr, $idx:expr, $s:ident) => { unsafe { (*$args.add($idx)).u.f } };
    (str, $args:expr, $idx:expr, $s:ident) => {
        match decode_fast_str(unsafe { &*$args.add($idx) }, &mut $s) {
            Some(v) => v,
            None => return 0,
        }
    };
    (bytes, $args:expr, $idx:expr, $s:ident) => { decode_fast_bytes(unsafe { &*$args.add($idx) }) };
}
macro_rules! str_coerce_p2 {
    (f64, $sc:ident, $v:expr) => { crate::coerce::to_number($sc.vm(), $v)? };
    (str, $sc:ident, $v:expr) => { crate::coerce::to_string_val($sc.vm(), $v)? };
    (bytes, $sc:ident, $v:expr) => { validate_buffer_arg_type($sc.vm(), $v)? };
}
macro_rules! str_resolve_p4 {
    (f64, $vm:ident, $v:expr, $c:ident) => { $c };
    (str, $vm:ident, $v:expr, $c:ident) => { $c.as_str() };
    (bytes, $vm:ident, $v:expr, $c:ident) => { resolve_buffer_arg_ro($vm, $v)? };
}

macro_rules! impl_str_leaf_arity {
    ($arity:expr, [$k0_code:expr, $k1_code:expr, $k2_code:expr, $k3_code:expr], $(($idx:tt, $k:ident, $sc:ident, $a:ident, $c:ident)),*) => {
        // 1. Stateless owned/static string return (`String`, `Option<String>`, `&'static str`, `Option<&'static str>`)
        impl<F, R> StatelessFastLeaf<($(str_arg_marker!($k),)*), StrRet<R>> for F
        where
            F: for<'a> Fn($(str_arg_hrtb!($k, 'a)),*) -> R + 'static,
            R: FastLeafStatelessStrRet,
        {
            #[allow(unused_variables, unused_mut, clippy::redundant_closure_call)]
            fn prepare_stateless(self) -> PreparedFastLeaf {
                unsafe extern "C" fn tramp<F, R>(
                    vm: *mut VmState,
                    ctx: *mut c_void,
                    args: *const CapFastArg,
                    out_ret: *mut u64,
                ) -> i32
                where
                    F: for<'a> Fn($(str_arg_hrtb!($k, 'a)),*) -> R + 'static,
                    R: FastLeafStatelessStrRet,
                {
                    let vm_ref = unsafe { &mut *vm };
                    if vm_ref.gc_stress != 0 {
                        return 0;
                    }
                    let leaf = unsafe { &*(ctx as *const StatelessStrLeaf<F>) };
                    if has_pending(&leaf.pending) {
                        return 0;
                    }
                    $(str_scratch_decl!($k, $sc);)*
                    $(let $a = str_decode_fast!($k, args, $idx, $sc);)*
                    let r = (leaf.func)($($a),*);
                    unsafe { finish_fast_owned_opt(vm_ref, r.into_opt_string(), &leaf.pending, out_ret) }
                }
                let owned_leaf = OwnedRawStr::new(StatelessStrLeaf {
                    func: self,
                    pending: Cell::new(None),
                });
                let ctx = owned_leaf.as_c_void();
                let fallback: CapCallback = Box::new(move |vm, handle, args| {
                    let leaf = unsafe { owned_leaf.as_ref() };
                    if !vm.is_cap_valid(handle) {
                        leaf.pending.set(None);
                        return Err(vm.make_type_error("Capability has been revoked"));
                    }
                    if let Some(stashed) = leaf.pending.take() {
                        return alloc_opt_str_slow(vm, Some(&stashed));
                    }
                    let argc = args.len();
                    let mut scope = vm.root_scope();
                    let h_args = scope.root_slice(args);
                    $(
                        let $c = {
                            let v = if $idx < argc { scope.slice_get(h_args, $idx) } else { Value::UNDEFINED };
                            str_coerce_p2!($k, scope, v)
                        };
                    )*
                    if !scope.vm().is_cap_valid(handle) {
                        return Err(scope.vm().make_type_error("Capability has been revoked"));
                    }
                    let res_str = {
                        let vm_ro = scope.vm_ref();
                        $(
                            let $a = match (|| -> Result<_, &'static str> {
                                let v = if $idx < argc { scope.slice_get(h_args, $idx) } else { Value::UNDEFINED };
                                Ok(str_resolve_p4!($k, vm_ro, v, $c))
                            })() {
                                Ok(v) => v,
                                Err(msg) => return Err(scope.vm().make_type_error(msg)),
                            };
                        )*
                        (leaf.func)($($a),*)
                    };
                    alloc_opt_str_slow(scope.vm(), res_str.as_opt_str())
                });
                PreparedFastLeaf {
                    fn_ptr: tramp::<F, R> as *const c_void,
                    ctx,
                    kind_arity: pack_cap_fast_desc_str($arity, [$k0_code, $k1_code, $k2_code, $k3_code]),
                    fallback,
                    guard_owner: None,
                }
            }
        }

        // 2. Stateful owned string return (`String`, `Option<String>`)
        impl<S, F, R> StatefulFastLeaf<S, ($(str_arg_marker!($k),)*), StrRet<R>> for F
        where
            S: 'static,
            F: for<'a> Fn(&mut S, $(str_arg_hrtb!($k, 'a)),*) -> R + 'static,
            R: FastLeafOwnedStrRet,
        {
            #[allow(unused_variables, unused_mut, clippy::redundant_closure_call)]
            unsafe fn prepare_stateful(self, state_ptr: *mut S) -> PreparedFastLeaf {
                unsafe extern "C" fn tramp<S, F, R>(
                    vm: *mut VmState,
                    ctx: *mut c_void,
                    args: *const CapFastArg,
                    out_ret: *mut u64,
                ) -> i32
                where
                    F: for<'a> Fn(&mut S, $(str_arg_hrtb!($k, 'a)),*) -> R + 'static,
                    R: FastLeafOwnedStrRet,
                {
                    let vm_ref = unsafe { &mut *vm };
                    if vm_ref.gc_stress != 0 {
                        return 0;
                    }
                    let b = unsafe { &*(ctx as *const BoundStrLeaf<S, F>) };
                    if has_pending(&b.pending) {
                        return 0;
                    }
                    $(str_scratch_decl!($k, $sc);)*
                    $(let $a = str_decode_fast!($k, args, $idx, $sc);)*
                    let r = (b.func)(unsafe { &mut *b.state }, $($a),*);
                    unsafe { finish_fast_owned_opt(vm_ref, r.into_opt_string(), &b.pending, out_ret) }
                }
                let leaf_ptr = Box::into_raw(Box::new(BoundStrLeaf {
                    state: state_ptr,
                    func: self,
                    pending: Cell::new(None),
                }));
                let fallback: CapCallback = Box::new(move |vm, handle, args| {
                    if !vm.is_cap_valid(handle) {
                        return Err(vm.make_type_error("Capability has been revoked"));
                    }
                    let leaf = unsafe { &*leaf_ptr };
                    if let Some(stashed) = leaf.pending.take() {
                        return alloc_opt_str_slow(vm, Some(&stashed));
                    }
                    let argc = args.len();
                    let mut scope = vm.root_scope();
                    let h_args = scope.root_slice(args);
                    $(
                        let $c = {
                            let v = if $idx < argc { scope.slice_get(h_args, $idx) } else { Value::UNDEFINED };
                            str_coerce_p2!($k, scope, v)
                        };
                    )*
                    if !scope.vm().is_cap_valid(handle) {
                        return Err(scope.vm().make_type_error("Capability has been revoked"));
                    }
                    let res_str = {
                        let vm_ro = scope.vm_ref();
                        $(
                            let $a = match (|| -> Result<_, &'static str> {
                                let v = if $idx < argc { scope.slice_get(h_args, $idx) } else { Value::UNDEFINED };
                                Ok(str_resolve_p4!($k, vm_ro, v, $c))
                            })() {
                                Ok(v) => v,
                                Err(msg) => return Err(scope.vm().make_type_error(msg)),
                            };
                        )*
                        let leaf = unsafe { &*leaf_ptr };
                        (leaf.func)(unsafe { &mut *leaf.state }, $($a),*)
                    };
                    alloc_opt_str_slow(scope.vm(), res_str.as_opt_str())
                });
                PreparedFastLeaf {
                    fn_ptr: tramp::<S, F, R> as *const c_void,
                    ctx: leaf_ptr as *mut c_void,
                    kind_arity: pack_cap_fast_desc_str($arity, [$k0_code, $k1_code, $k2_code, $k3_code]),
                    fallback,
                    guard_owner: Some((leaf_ptr as *mut c_void, drop_bound_str_leaf::<S, F>)),
                }
            }
        }

        // 3. Stateful borrowed `&str` return (`for<'a> Fn(&'a mut S, ...) -> &'a str`) — zero host alloc!
        impl<S, F> StatefulFastLeaf<S, ($(str_arg_marker!($k),)*), BorrowedStr> for F
        where
            S: 'static,
            F: for<'a> Fn(&'a mut S, $(str_arg_hrtb!($k, 'a)),*) -> &'a str + 'static,
        {
            #[allow(unused_variables, unused_mut, clippy::redundant_closure_call)]
            unsafe fn prepare_stateful(self, state_ptr: *mut S) -> PreparedFastLeaf {
                unsafe extern "C" fn tramp<S, F>(
                    vm: *mut VmState,
                    ctx: *mut c_void,
                    args: *const CapFastArg,
                    out_ret: *mut u64,
                ) -> i32
                where
                    F: for<'a> Fn(&'a mut S, $(str_arg_hrtb!($k, 'a)),*) -> &'a str + 'static,
                {
                    let vm_ref = unsafe { &mut *vm };
                    if vm_ref.gc_stress != 0 {
                        return 0;
                    }
                    let b = unsafe { &*(ctx as *const BoundStrLeaf<S, F>) };
                    if has_pending(&b.pending) {
                        return 0;
                    }
                    $(str_scratch_decl!($k, $sc);)*
                    $(let $a = str_decode_fast!($k, args, $idx, $sc);)*
                    let s: &str = (b.func)(unsafe { &mut *b.state }, $($a),*);
                    unsafe { finish_fast_str_opt(vm_ref, Some(s), &b.pending, out_ret) }
                }
                let leaf_ptr = Box::into_raw(Box::new(BoundStrLeaf {
                    state: state_ptr,
                    func: self,
                    pending: Cell::new(None),
                }));
                let fallback: CapCallback = Box::new(move |vm, handle, args| {
                    if !vm.is_cap_valid(handle) {
                        return Err(vm.make_type_error("Capability has been revoked"));
                    }
                    let leaf = unsafe { &*leaf_ptr };
                    if let Some(stashed) = leaf.pending.take() {
                        return alloc_opt_str_slow(vm, Some(&stashed));
                    }
                    let argc = args.len();
                    let mut scope = vm.root_scope();
                    let h_args = scope.root_slice(args);
                    $(
                        let $c = {
                            let v = if $idx < argc { scope.slice_get(h_args, $idx) } else { Value::UNDEFINED };
                            str_coerce_p2!($k, scope, v)
                        };
                    )*
                    if !scope.vm().is_cap_valid(handle) {
                        return Err(scope.vm().make_type_error("Capability has been revoked"));
                    }
                    let owned = {
                        let vm_ro = scope.vm_ref();
                        $(
                            let $a = match (|| -> Result<_, &'static str> {
                                let v = if $idx < argc { scope.slice_get(h_args, $idx) } else { Value::UNDEFINED };
                                Ok(str_resolve_p4!($k, vm_ro, v, $c))
                            })() {
                                Ok(v) => v,
                                Err(msg) => return Err(scope.vm().make_type_error(msg)),
                            };
                        )*
                        let leaf = unsafe { &*leaf_ptr };
                        (leaf.func)(unsafe { &mut *leaf.state }, $($a),*).to_owned()
                    };
                    alloc_opt_str_slow(scope.vm(), Some(&owned))
                });
                PreparedFastLeaf {
                    fn_ptr: tramp::<S, F> as *const c_void,
                    ctx: leaf_ptr as *mut c_void,
                    kind_arity: pack_cap_fast_desc_str($arity, [$k0_code, $k1_code, $k2_code, $k3_code]),
                    fallback,
                    guard_owner: Some((leaf_ptr as *mut c_void, drop_bound_str_leaf::<S, F>)),
                }
            }
        }

        // 4. Stateful borrowed `Option<&str>` return (`for<'a> Fn(&'a mut S, ...) -> Option<&'a str>`) — zero host alloc!
        impl<S, F> StatefulFastLeaf<S, ($(str_arg_marker!($k),)*), BorrowedOptStr> for F
        where
            S: 'static,
            F: for<'a> Fn(&'a mut S, $(str_arg_hrtb!($k, 'a)),*) -> Option<&'a str> + 'static,
        {
            #[allow(unused_variables, unused_mut, clippy::redundant_closure_call)]
            unsafe fn prepare_stateful(self, state_ptr: *mut S) -> PreparedFastLeaf {
                unsafe extern "C" fn tramp<S, F>(
                    vm: *mut VmState,
                    ctx: *mut c_void,
                    args: *const CapFastArg,
                    out_ret: *mut u64,
                ) -> i32
                where
                    F: for<'a> Fn(&'a mut S, $(str_arg_hrtb!($k, 'a)),*) -> Option<&'a str> + 'static,
                {
                    let vm_ref = unsafe { &mut *vm };
                    if vm_ref.gc_stress != 0 {
                        return 0;
                    }
                    let b = unsafe { &*(ctx as *const BoundStrLeaf<S, F>) };
                    if has_pending(&b.pending) {
                        return 0;
                    }
                    $(str_scratch_decl!($k, $sc);)*
                    $(let $a = str_decode_fast!($k, args, $idx, $sc);)*
                    let opt: Option<&str> = (b.func)(unsafe { &mut *b.state }, $($a),*);
                    unsafe { finish_fast_str_opt(vm_ref, opt, &b.pending, out_ret) }
                }
                let leaf_ptr = Box::into_raw(Box::new(BoundStrLeaf {
                    state: state_ptr,
                    func: self,
                    pending: Cell::new(None),
                }));
                let fallback: CapCallback = Box::new(move |vm, handle, args| {
                    if !vm.is_cap_valid(handle) {
                        return Err(vm.make_type_error("Capability has been revoked"));
                    }
                    let leaf = unsafe { &*leaf_ptr };
                    if let Some(stashed) = leaf.pending.take() {
                        return alloc_opt_str_slow(vm, Some(&stashed));
                    }
                    let argc = args.len();
                    let mut scope = vm.root_scope();
                    let h_args = scope.root_slice(args);
                    $(
                        let $c = {
                            let v = if $idx < argc { scope.slice_get(h_args, $idx) } else { Value::UNDEFINED };
                            str_coerce_p2!($k, scope, v)
                        };
                    )*
                    if !scope.vm().is_cap_valid(handle) {
                        return Err(scope.vm().make_type_error("Capability has been revoked"));
                    }
                    let owned = {
                        let vm_ro = scope.vm_ref();
                        $(
                            let $a = match (|| -> Result<_, &'static str> {
                                let v = if $idx < argc { scope.slice_get(h_args, $idx) } else { Value::UNDEFINED };
                                Ok(str_resolve_p4!($k, vm_ro, v, $c))
                            })() {
                                Ok(v) => v,
                                Err(msg) => return Err(scope.vm().make_type_error(msg)),
                            };
                        )*
                        let leaf = unsafe { &*leaf_ptr };
                        (leaf.func)(unsafe { &mut *leaf.state }, $($a),*).map(str::to_owned)
                    };
                    alloc_opt_str_slow(scope.vm(), owned.as_deref())
                });
                PreparedFastLeaf {
                    fn_ptr: tramp::<S, F> as *const c_void,
                    ctx: leaf_ptr as *mut c_void,
                    kind_arity: pack_cap_fast_desc_str($arity, [$k0_code, $k1_code, $k2_code, $k3_code]),
                    fallback,
                    guard_owner: Some((leaf_ptr as *mut c_void, drop_bound_str_leaf::<S, F>)),
                }
            }
        }
    };
}

macro_rules! impl_str_leaf {
    () => {
        impl_str_leaf_arity!(0, [0, 0, 0, 0], );
    };
    ($k0:ident) => {
        impl_str_leaf_arity!(1, [str_arg_kind!($k0), 0, 0, 0], (0, $k0, sc0, a0, c0));
    };
    ($k0:ident, $k1:ident) => {
        impl_str_leaf_arity!(
            2,
            [str_arg_kind!($k0), str_arg_kind!($k1), 0, 0],
            (0, $k0, sc0, a0, c0),
            (1, $k1, sc1, a1, c1)
        );
    };
    ($k0:ident, $k1:ident, $k2:ident) => {
        impl_str_leaf_arity!(
            3,
            [str_arg_kind!($k0), str_arg_kind!($k1), str_arg_kind!($k2), 0],
            (0, $k0, sc0, a0, c0),
            (1, $k1, sc1, a1, c1),
            (2, $k2, sc2, a2, c2)
        );
    };
}

// 1-arg `(&str) -> R` direct register-ABI `CAP_FAST_STR_RET_1` specialization (`LLP 0007.009` §2).
// @ref LLP 0007.009#2-register-abi-cap_fast_str_ret_1--hoisted-indexofincludes-cratesibex-vm — direct register-ABI string-returning leaf
impl<R, F> StatelessFastLeaf<(&'static str,), StrRet<R>> for F
where
    R: FastLeafStatelessStrRet + 'static,
    F: Fn(&str) -> R + 'static,
{
    fn prepare_stateless(self) -> PreparedFastLeaf {
        unsafe extern "C" fn tramp<R: FastLeafStatelessStrRet, F: Fn(&str) -> R>(
            vm: *mut VmState,
            ctx: *mut c_void,
            ptr: *const u8,
            len: usize,
            out_ret: *mut u64,
        ) -> i32 {
            let vm_ref = unsafe { &mut *vm };
            if vm_ref.gc_stress != 0 {
                return 0;
            }
            let leaf = unsafe { &*(ctx as *const StatelessStrLeaf<F>) };
            if has_pending(&leaf.pending) {
                return 0;
            }
            let s0 = if len == 0 {
                ""
            } else {
                unsafe { core::str::from_utf8_unchecked(core::slice::from_raw_parts(ptr, len)) }
            };
            let ret = (leaf.func)(s0);
            unsafe { finish_fast_str_opt(vm_ref, ret.as_opt_str(), &leaf.pending, out_ret) }
        }
        let owner = OwnedRawStr::new(StatelessStrLeaf {
            func: self,
            pending: Cell::new(None),
        });
        let ctx_ptr = owner.as_c_void();
        let fallback: CapCallback = Box::new(move |vm, handle, args| {
            if !vm.is_cap_valid(handle) {
                return Err(vm.make_type_error("Capability has been revoked"));
            }
            let leaf = unsafe { owner.as_ref() };
            if let Some(stashed) = leaf.pending.take() {
                return alloc_opt_str_slow(vm, Some(&stashed));
            }
            let v0 = args.first().copied().unwrap_or(Value::UNDEFINED);
            let s0 = crate::coerce::to_string_val(vm, v0)?;
            if !vm.is_cap_valid(handle) {
                return Err(vm.make_type_error("Capability has been revoked"));
            }
            let ret = (leaf.func)(&s0);
            alloc_opt_str_slow(vm, ret.as_opt_str())
        });
        PreparedFastLeaf {
            fn_ptr: tramp::<R, F> as *const c_void,
            ctx: ctx_ptr,
            kind_arity: CAP_FAST_STR_RET_1,
            fallback,
            guard_owner: None,
        }
    }
}

impl<S, R, F> StatefulFastLeaf<S, (&'static str,), StrRet<R>> for F
where
    S: 'static,
    R: FastLeafStatelessStrRet + 'static,
    F: Fn(&mut S, &str) -> R + 'static,
{
    unsafe fn prepare_stateful(self, state_ptr: *mut S) -> PreparedFastLeaf {
        unsafe extern "C" fn tramp<S, R: FastLeafStatelessStrRet, F: Fn(&mut S, &str) -> R>(
            vm: *mut VmState,
            ctx: *mut c_void,
            ptr: *const u8,
            len: usize,
            out_ret: *mut u64,
        ) -> i32 {
            let vm_ref = unsafe { &mut *vm };
            if vm_ref.gc_stress != 0 {
                return 0;
            }
            let b = unsafe { &*(ctx as *const BoundStrLeaf<S, F>) };
            if has_pending(&b.pending) {
                return 0;
            }
            let s0 = if len == 0 {
                ""
            } else {
                unsafe { core::str::from_utf8_unchecked(core::slice::from_raw_parts(ptr, len)) }
            };
            let ret = (b.func)(unsafe { &mut *b.state }, s0);
            unsafe { finish_fast_str_opt(vm_ref, ret.as_opt_str(), &b.pending, out_ret) }
        }
        let leaf_ptr = Box::into_raw(Box::new(BoundStrLeaf {
            state: state_ptr,
            func: self,
            pending: Cell::new(None),
        }));
        let fallback: CapCallback = Box::new(move |vm, handle, args| {
            if !vm.is_cap_valid(handle) {
                return Err(vm.make_type_error("Capability has been revoked"));
            }
            let leaf = unsafe { &*leaf_ptr };
            if let Some(stashed) = leaf.pending.take() {
                return alloc_opt_str_slow(vm, Some(&stashed));
            }
            let v0 = args.first().copied().unwrap_or(Value::UNDEFINED);
            let s0 = crate::coerce::to_string_val(vm, v0)?;
            if !vm.is_cap_valid(handle) {
                return Err(vm.make_type_error("Capability has been revoked"));
            }
            let ret = (leaf.func)(unsafe { &mut *leaf.state }, &s0);
            alloc_opt_str_slow(vm, ret.as_opt_str())
        });
        PreparedFastLeaf {
            fn_ptr: tramp::<S, R, F> as *const c_void,
            ctx: leaf_ptr as *mut c_void,
            kind_arity: CAP_FAST_STR_RET_1,
            fallback,
            guard_owner: Some((leaf_ptr as *mut c_void, drop_bound_str_leaf::<S, F>)),
        }
    }
}

impl<S, F> StatefulFastLeaf<S, (&'static str,), BorrowedStr> for F
where
    S: 'static,
    F: for<'a> Fn(&'a mut S, &'a str) -> &'a str + 'static,
{
    unsafe fn prepare_stateful(self, state_ptr: *mut S) -> PreparedFastLeaf {
        unsafe extern "C" fn tramp<S, F>(
            vm: *mut VmState,
            ctx: *mut c_void,
            ptr: *const u8,
            len: usize,
            out_ret: *mut u64,
        ) -> i32
        where
            F: for<'a> Fn(&'a mut S, &'a str) -> &'a str + 'static,
        {
            let vm_ref = unsafe { &mut *vm };
            if vm_ref.gc_stress != 0 {
                return 0;
            }
            let b = unsafe { &*(ctx as *const BoundStrLeaf<S, F>) };
            if has_pending(&b.pending) {
                return 0;
            }
            let s0 = if len == 0 {
                ""
            } else {
                unsafe { core::str::from_utf8_unchecked(core::slice::from_raw_parts(ptr, len)) }
            };
            let s: &str = (b.func)(unsafe { &mut *b.state }, s0);
            unsafe { finish_fast_str_opt(vm_ref, Some(s), &b.pending, out_ret) }
        }
        let leaf_ptr = Box::into_raw(Box::new(BoundStrLeaf {
            state: state_ptr,
            func: self,
            pending: Cell::new(None),
        }));
        let fallback: CapCallback = Box::new(move |vm, handle, args| {
            if !vm.is_cap_valid(handle) {
                return Err(vm.make_type_error("Capability has been revoked"));
            }
            let leaf = unsafe { &*leaf_ptr };
            if let Some(stashed) = leaf.pending.take() {
                return alloc_opt_str_slow(vm, Some(&stashed));
            }
            let v0 = args.first().copied().unwrap_or(Value::UNDEFINED);
            let s0 = crate::coerce::to_string_val(vm, v0)?;
            if !vm.is_cap_valid(handle) {
                return Err(vm.make_type_error("Capability has been revoked"));
            }
            let owned = (leaf.func)(unsafe { &mut *leaf.state }, &s0).to_owned();
            alloc_opt_str_slow(vm, Some(&owned))
        });
        PreparedFastLeaf {
            fn_ptr: tramp::<S, F> as *const c_void,
            ctx: leaf_ptr as *mut c_void,
            kind_arity: CAP_FAST_STR_RET_1,
            fallback,
            guard_owner: Some((leaf_ptr as *mut c_void, drop_bound_str_leaf::<S, F>)),
        }
    }
}

impl<S, F> StatefulFastLeaf<S, (&'static str,), BorrowedOptStr> for F
where
    S: 'static,
    F: for<'a> Fn(&'a mut S, &'a str) -> Option<&'a str> + 'static,
{
    unsafe fn prepare_stateful(self, state_ptr: *mut S) -> PreparedFastLeaf {
        unsafe extern "C" fn tramp<S, F>(
            vm: *mut VmState,
            ctx: *mut c_void,
            ptr: *const u8,
            len: usize,
            out_ret: *mut u64,
        ) -> i32
        where
            F: for<'a> Fn(&'a mut S, &'a str) -> Option<&'a str> + 'static,
        {
            let vm_ref = unsafe { &mut *vm };
            if vm_ref.gc_stress != 0 {
                return 0;
            }
            let b = unsafe { &*(ctx as *const BoundStrLeaf<S, F>) };
            if has_pending(&b.pending) {
                return 0;
            }
            let s0 = if len == 0 {
                ""
            } else {
                unsafe { core::str::from_utf8_unchecked(core::slice::from_raw_parts(ptr, len)) }
            };
            let opt: Option<&str> = (b.func)(unsafe { &mut *b.state }, s0);
            unsafe { finish_fast_str_opt(vm_ref, opt, &b.pending, out_ret) }
        }
        let leaf_ptr = Box::into_raw(Box::new(BoundStrLeaf {
            state: state_ptr,
            func: self,
            pending: Cell::new(None),
        }));
        let fallback: CapCallback = Box::new(move |vm, handle, args| {
            if !vm.is_cap_valid(handle) {
                return Err(vm.make_type_error("Capability has been revoked"));
            }
            let leaf = unsafe { &*leaf_ptr };
            if let Some(stashed) = leaf.pending.take() {
                return alloc_opt_str_slow(vm, Some(&stashed));
            }
            let v0 = args.first().copied().unwrap_or(Value::UNDEFINED);
            let s0 = crate::coerce::to_string_val(vm, v0)?;
            if !vm.is_cap_valid(handle) {
                return Err(vm.make_type_error("Capability has been revoked"));
            }
            let owned = (leaf.func)(unsafe { &mut *leaf.state }, &s0).map(str::to_owned);
            alloc_opt_str_slow(vm, owned.as_deref())
        });
        PreparedFastLeaf {
            fn_ptr: tramp::<S, F> as *const c_void,
            ctx: leaf_ptr as *mut c_void,
            kind_arity: CAP_FAST_STR_RET_1,
            fallback,
            guard_owner: Some((leaf_ptr as *mut c_void, drop_bound_str_leaf::<S, F>)),
        }
    }
}

// 0-arg
impl_str_leaf!();
// 1-arg
impl_str_leaf!(f64);
impl_str_leaf!(bytes);
// 2-arg
impl_str_leaf!(f64, f64);
impl_str_leaf!(str, f64);
impl_str_leaf!(f64, str);
impl_str_leaf!(str, str);
impl_str_leaf!(bytes, f64);
impl_str_leaf!(f64, bytes);
impl_str_leaf!(str, bytes);
impl_str_leaf!(bytes, str);
// 3-arg
impl_str_leaf!(f64, f64, f64);
impl_str_leaf!(str, f64, f64);
impl_str_leaf!(str, str, f64);
