//! Generic sealed-trait descriptor fast leaves for `CapTable` (`LLP 0007.002` §2).
//!
//! Supports arbitrary combinations of `(f64, &str, &[u8])` arguments (up to 4) and scalar
//! return types (`f64`, `bool`, `Option<f64>`, `()`, `i32`, `u32`) through ONE shared `noinline`
//! C helper (`ibex_try_call_cap_fast_desc`) while routing pure `f64 -> f64` leaves straight to
//! the inline `CAP_FAST_F64_1..4` register path.
//!
//! @ref LLP 0007.002#22-packed-32-bit-descriptor-abi-unchanged-24-byte-capfastentry — descriptor CapFast traits
//! @ref LLP 0007.002#23-containment-utf-8-and-coercion-soundness — safe Rust UTF-8 + stack transcoding + post-coercion buffer resolution

use crate::abi::{
    CAP_ARG_BYTES, CAP_ARG_F64, CAP_ARG_STR, CAP_FAST_F64_1, CAP_FAST_F64_2, CAP_FAST_F64_3,
    CAP_FAST_F64_4, CAP_FAST_F64_VAL_1, CAP_FAST_F64_VAL_2, CAP_FAST_F64_VAL_3,
    CAP_FAST_F64_VAL_4, CAP_FAST_STR_F64_2_VAL, CAP_FAST_STR_F64_VAL, CAP_FAST_STR_VAL_1,
    CapFastArg, pack_cap_fast_desc,
};
use crate::cap_table::CapCallback;
use crate::vm::Vm;
use core::ffi::c_void;
use core::mem::MaybeUninit;
use ibex_heap::{ArrayBufferCell, CellHeader, CellKind, TypedArrayCell};
use ibex_value::Value;

pub(crate) mod sealed {
    pub trait Sealed {}
}

/// Return types allowed on zero-safepoint fast leaf `HostCap`s (scalars + string returns).
pub trait FastLeafRet: sealed::Sealed + 'static {}

/// Scalar return types allowed on zero-allocation fast leaf `HostCap`s (unable to forge heap pointers).
pub trait FastLeafScalarRet: FastLeafRet {
    #[doc(hidden)]
    const IS_PURE_F64: bool = false;
    #[doc(hidden)]
    fn into_js_value(self) -> Value;
    #[doc(hidden)]
    #[inline(always)]
    fn into_f64_fast(self) -> f64
    where
        Self: Sized,
    {
        unreachable!("into_f64_fast called on non-f64 FastLeafScalarRet")
    }
}

impl sealed::Sealed for f64 {}
impl FastLeafRet for f64 {}
impl FastLeafScalarRet for f64 {
    const IS_PURE_F64: bool = true;
    #[inline(always)]
    fn into_js_value(self) -> Value {
        Value::from_f64(self)
    }
    #[inline(always)]
    fn into_f64_fast(self) -> f64 {
        self
    }
}

impl sealed::Sealed for bool {}
impl FastLeafRet for bool {}
impl FastLeafScalarRet for bool {
    #[inline(always)]
    fn into_js_value(self) -> Value {
        Value::from_bool(self)
    }
}

impl sealed::Sealed for Option<f64> {}
impl FastLeafRet for Option<f64> {}
impl FastLeafScalarRet for Option<f64> {
    #[inline(always)]
    fn into_js_value(self) -> Value {
        match self {
            Some(v) => Value::from_f64(v),
            None => Value::UNDEFINED,
        }
    }
}

impl sealed::Sealed for () {}
impl FastLeafRet for () {}
impl FastLeafScalarRet for () {
    #[inline(always)]
    fn into_js_value(self) -> Value {
        Value::UNDEFINED
    }
}

impl sealed::Sealed for i32 {}
impl FastLeafRet for i32 {}
impl FastLeafScalarRet for i32 {
    #[inline(always)]
    fn into_js_value(self) -> Value {
        Value::from_f64(self as f64)
    }
}

impl sealed::Sealed for u32 {}
impl FastLeafRet for u32 {}
impl FastLeafScalarRet for u32 {
    #[inline(always)]
    fn into_js_value(self) -> Value {
        Value::from_f64(self as f64)
    }
}

/// Uninitialized 512-byte stack scratch buffer for zero-heap-allocation Latin-1 / UTF-16
/// transcoding inside descriptor fast leaf trampolines (zero overhead on the ASCII hot path).
pub(crate) struct FastStrScratch {
    buf: [MaybeUninit<u8>; 512],
}

impl FastStrScratch {
    #[inline(always)]
    pub(crate) fn new() -> Self {
        Self {
            buf: [MaybeUninit::uninit(); 512],
        }
    }
}

/// Safely decode a C-validated `CapFastArg` string (`flags == 0` -> 1-byte Latin-1,
/// `flags == 1` -> 2-byte little-endian UTF-16) into `&str` with zero `from_utf8_unchecked`.
///
/// - Pure ASCII (`raw.is_ascii()`): zero-copy `&str` borrow directly from the validated slice!
/// - Short Latin-1 (`<= 256` B) or short UTF-16 (`<= 128` code units, lossy lone surrogates):
///   transcodes into `scratch` with zero heap allocation (eliminating the non-ASCII cliff).
/// - Longer non-ASCII strings: returns `None` so C bails cleanly to the ES2024 Rust fallback.
#[inline]
pub(crate) fn decode_fast_str<'a>(
    arg: &CapFastArg,
    scratch: &'a mut FastStrScratch,
) -> Option<&'a str> {
    let len = arg.len as usize;
    if len == 0 {
        return Some("");
    }
    let ptr = unsafe { arg.u.ptr };
    if ptr.is_null() {
        return None;
    }
    let raw = unsafe { core::slice::from_raw_parts(ptr, len) };
    if arg.flags == 0 {
        if raw.is_ascii() {
            // SAFETY: `raw.is_ascii()` was just proven in safe Rust on the line above;
            // every byte is < 0x80, so Latin-1 == valid UTF-8 with no cross-FFI trust.
            return Some(unsafe { core::str::from_utf8_unchecked(raw) });
        }
        decode_latin1_into_scratch(raw, scratch)
    } else {
        decode_utf16_into_scratch(raw, scratch)
    }
}

#[inline(never)]
fn decode_latin1_into_scratch<'a>(raw: &[u8], scratch: &'a mut FastStrScratch) -> Option<&'a str> {
    if raw.len() > 256 {
        return None;
    }
    let mut out = 0usize;
    for &b in raw {
        if b < 0x80 {
            scratch.buf[out].write(b);
            out += 1;
        } else {
            scratch.buf[out].write(0xC0 | (b >> 6));
            scratch.buf[out + 1].write(0x80 | (b & 0x3F));
            out += 2;
        }
    }
    let bytes = unsafe { core::slice::from_raw_parts(scratch.buf.as_ptr() as *const u8, out) };
    core::str::from_utf8(bytes).ok()
}

#[inline(never)]
fn decode_utf16_into_scratch<'a>(raw: &[u8], scratch: &'a mut FastStrScratch) -> Option<&'a str> {
    if (raw.len() & 1) != 0 {
        return None;
    }
    let units = raw.len() / 2;
    if units > 128 {
        return None;
    }
    let mut u16_buf = [0u16; 128];
    let (pairs, _) = raw.as_chunks::<2>();
    for (dst, &[lo, hi]) in u16_buf[..units].iter_mut().zip(pairs.iter()) {
        *dst = u16::from_le_bytes([lo, hi]);
    }
    let mut out = 0usize;
    let mut utf8_char = [0u8; 4];
    for decoded in core::char::decode_utf16(u16_buf[..units].iter().copied()) {
        let ch = decoded.unwrap_or(char::REPLACEMENT_CHARACTER);
        let s = ch.encode_utf8(&mut utf8_char).as_bytes();
        if out + s.len() > scratch.buf.len() {
            return None;
        }
        for &b in s {
            scratch.buf[out].write(b);
            out += 1;
        }
    }
    let bytes = unsafe { core::slice::from_raw_parts(scratch.buf.as_ptr() as *const u8, out) };
    core::str::from_utf8(bytes).ok()
}

/// Safely decode a C-validated `CapFastArg` byte slice (`len == 0` normalized to `&[]`).
#[inline(always)]
pub(crate) fn decode_fast_bytes<'a>(arg: &CapFastArg) -> &'a [u8] {
    let len = arg.len as usize;
    if len == 0 {
        return &[];
    }
    let ptr = unsafe { arg.u.ptr };
    debug_assert!(!ptr.is_null());
    unsafe { core::slice::from_raw_parts(ptr, len) }
}

/// Validate in Phase 2 (before later argument coercions) that `val` is a `TypedArray` or
/// `ArrayBuffer` object without resolving its backing bytes yet (preventing `ArrayBuffer.transfer()`
/// in a later argument's coercion from invalidating an already-borrowed slice).
pub(crate) fn validate_buffer_arg_type(vm: &mut Vm, val: Value) -> Result<(), Value> {
    let Some(ptr) = val.as_ptr().filter(|_| val.is_object()) else {
        return Err(vm.make_type_error("Expected Uint8Array or ArrayBuffer"));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::TypedArray | CellKind::ArrayBuffer) => Ok(()),
        _ => Err(vm.make_type_error("Expected Uint8Array or ArrayBuffer")),
    }
}

/// Resolve a rooted `TypedArray` or `ArrayBuffer` (including `SharedBytes` `EPT_KIND_BUFFER_RO`)
/// immediately before invoking the leaf callback (Phase 4, strictly after all JS coercions and
/// post-coercion `is_cap_valid(handle)` verification).
pub(crate) fn resolve_buffer_arg_ro(vm: &Vm, val: Value) -> Result<&[u8], &'static str> {
    let Some(ptr) = val.as_ptr().filter(|_| val.is_object()) else {
        return Err("Expected Uint8Array or ArrayBuffer");
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::TypedArray) => {
            let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
            if crate::typed_array::is_typed_array_detached(vm, ta) {
                return Err("ArrayBuffer is detached");
            }
            let byte_len = crate::typed_array::typed_array_effective_byte_len(vm, ta);
            if byte_len == 0 {
                return Ok(&[]);
            }
            unsafe {
                vm.heap.ept.resolve_subslice(
                    ta.ept_handle,
                    ibex_heap::EPT_KIND_BUFFER,
                    ta.byte_offset as usize,
                    byte_len,
                )
            }
            .ok_or("ArrayBuffer is detached")
        }
        Some(CellKind::ArrayBuffer) => {
            let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
            if !vm.heap.ept.is_live(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER) {
                return Err("ArrayBuffer is detached");
            }
            let byte_len = ab.header.extra as usize;
            if byte_len == 0 {
                return Ok(&[]);
            }
            unsafe {
                vm.heap
                    .ept
                    .resolve_subslice(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER, 0, byte_len)
            }
            .ok_or("ArrayBuffer is detached")
        }
        _ => Err("Expected Uint8Array or ArrayBuffer"),
    }
}

/// Prepared registration payload for a stateless or stateful fast leaf capability.
pub struct PreparedFastLeaf {
    pub(crate) fn_ptr: *const c_void,
    pub(crate) ctx: *mut c_void,
    pub(crate) kind_arity: u32,
    pub(crate) fallback: CapCallback,
    pub(crate) guard_owner: Option<crate::fast_host::RawTrampoline>,
}

/// Raw heap owner created via `Box::into_raw` so moving it into a closure never re-asserts
/// `Box` `noalias` and invalidates the `ctx` pointer stored in `CapTable`.
struct OwnedRaw<T>(*mut T);

impl<T> OwnedRaw<T> {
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

impl<T> Drop for OwnedRaw<T> {
    fn drop(&mut self) {
        unsafe { drop(Box::from_raw(self.0)) };
    }
}

unsafe fn drop_bound_desc_leaf<S, F>(raw: *mut c_void) {
    unsafe { drop(Box::from_raw(raw as *mut BoundDescLeaf<S, F>)) };
}

/// Marker trait for stateless fast leaf functions accepted by [`Vm::mint_fast_host_cap`].
pub trait StatelessFastLeaf<Args, Ret: FastLeafRet>: 'static {
    #[doc(hidden)]
    fn prepare_stateless(self) -> PreparedFastLeaf;
}

/// Marker trait for stateful turn-scoped fast leaf functions accepted by
/// [`crate::fast_host::FastHostScopeBuilder::mint`] and `bind_global`.
pub trait StatefulFastLeaf<S: 'static, Args, Ret: FastLeafRet>: 'static {
    #[doc(hidden)]
    /// # Safety
    /// `state_ptr` must remain valid and uniquely borrowable until the returned capability slot is revoked.
    unsafe fn prepare_stateful(self, state_ptr: *mut S) -> PreparedFastLeaf;
}

#[repr(C)]
struct BoundDescLeaf<S, F> {
    state: *mut S,
    func: F,
}

// ---------------------------------------------------------------------------
// Arg-kind macro helpers for generating zero-boilerplate stateless + stateful
// descriptor trampolines and 5-phase coercion-then-revalidate-then-resolve
// ES2024 fallbacks for every `(f64, &str, &[u8])` signature.
// ---------------------------------------------------------------------------

macro_rules! arg_kind_code {
    (f64) => { CAP_ARG_F64 };
    (str) => { CAP_ARG_STR };
    (bytes) => { CAP_ARG_BYTES };
}

macro_rules! arg_marker_ty {
    (f64) => { f64 };
    (str) => { &'static str };
    (bytes) => { &'static [u8] };
}

macro_rules! arg_hrtb_ty {
    (f64, $lt:lifetime) => { f64 };
    (str, $lt:lifetime) => { &$lt str };
    (bytes, $lt:lifetime) => { &$lt [u8] };
}

macro_rules! scratch_decl {
    (str, $scratch:ident) => {
        let mut $scratch = FastStrScratch::new();
    };
    (f64, $scratch:ident) => {};
    (bytes, $scratch:ident) => {};
}

macro_rules! decode_fast_arg {
    (f64, $args:expr, $idx:expr, $scratch:ident) => {
        unsafe { (*$args.add($idx)).u.f }
    };
    (str, $args:expr, $idx:expr, $scratch:ident) => {
        match decode_fast_str(unsafe { &*$args.add($idx) }, &mut $scratch) {
            Some(s) => s,
            None => return 0,
        }
    };
    (bytes, $args:expr, $idx:expr, $scratch:ident) => {
        decode_fast_bytes(unsafe { &*$args.add($idx) })
    };
}

macro_rules! coerce_phase2 {
    (f64, $scope:ident, $val:expr) => {
        crate::coerce::to_number($scope.vm(), $val)?
    };
    (str, $scope:ident, $val:expr) => {
        crate::coerce::to_string_val($scope.vm(), $val)?
    };
    (bytes, $scope:ident, $val:expr) => {
        validate_buffer_arg_type($scope.vm(), $val)?
    };
}

macro_rules! resolve_phase4 {
    (f64, $vm:ident, $val:expr, $coerced:ident) => {
        $coerced
    };
    (str, $vm:ident, $val:expr, $coerced:ident) => {
        $coerced.as_str()
    };
    (bytes, $vm:ident, $val:expr, $coerced:ident) => {
        resolve_buffer_arg_ro($vm, $val)?
    };
}

macro_rules! impl_desc_leaf {
    // 0 args
    () => {
        impl<F, R> StatelessFastLeaf<(), R> for F
        where
            F: Fn() -> R + 'static,
            R: FastLeafScalarRet,
        {
            fn prepare_stateless(self) -> PreparedFastLeaf {
                unsafe extern "C" fn tramp<F, R>(
                    ctx: *mut c_void,
                    _args: *const CapFastArg,
                    out_ret: *mut u64,
                ) -> i32
                where
                    F: Fn() -> R + 'static,
                    R: FastLeafScalarRet,
                {
                    let f = unsafe { &*(ctx as *const F) };
                    unsafe { *out_ret = f().into_js_value().0 };
                    1
                }
                let owned = OwnedRaw::new(self);
                let ctx = owned.as_c_void();
                let fallback: CapCallback = Box::new(move |vm, handle, _args| {
                    if !vm.is_cap_valid(handle) {
                        return Err(vm.make_type_error("Capability has been revoked"));
                    }
                    Ok((unsafe { owned.as_ref() })().into_js_value())
                });
                PreparedFastLeaf {
                    fn_ptr: tramp::<F, R> as *const c_void,
                    ctx,
                    kind_arity: pack_cap_fast_desc(0, [0, 0, 0, 0]),
                    fallback,
                    guard_owner: None,
                }
            }
        }

        impl<S, F, R> StatefulFastLeaf<S, (), R> for F
        where
            S: 'static,
            F: Fn(&mut S) -> R + Copy + 'static,
            R: FastLeafScalarRet,
        {
            unsafe fn prepare_stateful(self, state_ptr: *mut S) -> PreparedFastLeaf {
                unsafe extern "C" fn tramp<S, F, R>(
                    ctx: *mut c_void,
                    _args: *const CapFastArg,
                    out_ret: *mut u64,
                ) -> i32
                where
                    F: Fn(&mut S) -> R + 'static,
                    R: FastLeafScalarRet,
                {
                    let b = unsafe { &*(ctx as *const BoundDescLeaf<S, F>) };
                    let r = (b.func)(unsafe { &mut *b.state });
                    unsafe { *out_ret = r.into_js_value().0 };
                    1
                }
                let ctx = Box::into_raw(Box::new(BoundDescLeaf {
                    state: state_ptr,
                    func: self,
                })) as *mut c_void;
                let fallback: CapCallback = Box::new(move |vm, handle, _args| {
                    if !vm.is_cap_valid(handle) {
                        return Err(vm.make_type_error("Capability has been revoked"));
                    }
                    Ok(self(unsafe { &mut *state_ptr }).into_js_value())
                });
                PreparedFastLeaf {
                    fn_ptr: tramp::<S, F, R> as *const c_void,
                    ctx,
                    kind_arity: pack_cap_fast_desc(0, [0, 0, 0, 0]),
                    fallback,
                    guard_owner: Some((ctx, drop_bound_desc_leaf::<S, F>)),
                }
            }
        }
    };

    // 1 arg
    ($k0:ident) => {
        impl<F, R> StatelessFastLeaf<(arg_marker_ty!($k0),), R> for F
        where
            F: for<'a> Fn(arg_hrtb_ty!($k0, 'a)) -> R + 'static,
            R: FastLeafScalarRet,
        {
            #[allow(unused_variables, unused_mut, clippy::redundant_closure_call)]
            fn prepare_stateless(self) -> PreparedFastLeaf {
                unsafe extern "C" fn tramp_desc<F, R>(
                    ctx: *mut c_void,
                    args: *const CapFastArg,
                    out_ret: *mut u64,
                ) -> i32
                where
                    F: for<'a> Fn(arg_hrtb_ty!($k0, 'a)) -> R + 'static,
                    R: FastLeafScalarRet,
                {
                    let f = unsafe { &*(ctx as *const F) };
                    scratch_decl!($k0, s0);
                    let a0 = decode_fast_arg!($k0, args, 0, s0);
                    unsafe { *out_ret = f(a0).into_js_value().0 };
                    1
                }
                let owned = OwnedRaw::new(self);
                let ctx = owned.as_c_void();
                let fallback: CapCallback = Box::new(move |vm, handle, args| {
                    let argc = args.len();
                    let mut scope = vm.root_scope();
                    let h_args = scope.root_slice(args);
                    let v0 = if 0 < argc { scope.slice_get(h_args, 0) } else { Value::UNDEFINED };
                    let c0 = coerce_phase2!($k0, scope, v0);
                    if !scope.vm().is_cap_valid(handle) {
                        return Err(scope.vm().make_type_error("Capability has been revoked"));
                    }
                    let rv0 = if 0 < argc { scope.slice_get(h_args, 0) } else { Value::UNDEFINED };
                    let res = (|| -> Result<Value, &'static str> {
                        let vm_ref: &Vm = scope.vm();
                        let r0 = resolve_phase4!($k0, vm_ref, rv0, c0);
                        Ok((unsafe { owned.as_ref() })(r0).into_js_value())
                    })();
                    match res {
                        Ok(v) => Ok(v),
                        Err(msg) => Err(scope.vm().make_type_error(msg)),
                    }
                });
                PreparedFastLeaf {
                    fn_ptr: tramp_desc::<F, R> as *const c_void,
                    ctx,
                    kind_arity: pack_cap_fast_desc(1, [arg_kind_code!($k0), 0, 0, 0]),
                    fallback,
                    guard_owner: None,
                }
            }
        }

        impl<S, F, R> StatefulFastLeaf<S, (arg_marker_ty!($k0),), R> for F
        where
            S: 'static,
            F: for<'a> Fn(&mut S, arg_hrtb_ty!($k0, 'a)) -> R + Copy + 'static,
            R: FastLeafScalarRet,
        {
            #[allow(unused_variables, unused_mut, clippy::redundant_closure_call)]
            unsafe fn prepare_stateful(self, state_ptr: *mut S) -> PreparedFastLeaf {
                unsafe extern "C" fn tramp_desc<S, F, R>(
                    ctx: *mut c_void,
                    args: *const CapFastArg,
                    out_ret: *mut u64,
                ) -> i32
                where
                    F: for<'a> Fn(&mut S, arg_hrtb_ty!($k0, 'a)) -> R + 'static,
                    R: FastLeafScalarRet,
                {
                    let b = unsafe { &*(ctx as *const BoundDescLeaf<S, F>) };
                    scratch_decl!($k0, s0);
                    let a0 = decode_fast_arg!($k0, args, 0, s0);
                    let r = (b.func)(unsafe { &mut *b.state }, a0);
                    unsafe { *out_ret = r.into_js_value().0 };
                    1
                }
                unsafe extern "C" fn tramp_desc_zst<S, F, R>(
                    ctx: *mut c_void,
                    args: *const CapFastArg,
                    out_ret: *mut u64,
                ) -> i32
                where
                    F: for<'a> Fn(&mut S, arg_hrtb_ty!($k0, 'a)) -> R + Copy + 'static,
                    R: FastLeafScalarRet,
                {
                    let f: F = unsafe { core::ptr::read(core::ptr::NonNull::<F>::dangling().as_ptr()) };
                    scratch_decl!($k0, s0);
                    let a0 = decode_fast_arg!($k0, args, 0, s0);
                    let r = f(unsafe { &mut *(ctx as *mut S) }, a0);
                    unsafe { *out_ret = r.into_js_value().0 };
                    1
                }
                let (fn_ptr, ctx, guard_owner) = if core::mem::size_of::<F>() == 0 {
                    (tramp_desc_zst::<S, F, R> as *const c_void, state_ptr as *mut c_void, None)
                } else {
                    let ctx = Box::into_raw(Box::new(BoundDescLeaf {
                        state: state_ptr,
                        func: self,
                    })) as *mut c_void;
                    (tramp_desc::<S, F, R> as *const c_void, ctx, Some((ctx, drop_bound_desc_leaf::<S, F> as unsafe fn(*mut c_void))))
                };
                let fallback: CapCallback = Box::new(move |vm, handle, args| {
                    let argc = args.len();
                    let mut scope = vm.root_scope();
                    let h_args = scope.root_slice(args);
                    let v0 = if 0 < argc { scope.slice_get(h_args, 0) } else { Value::UNDEFINED };
                    let c0 = coerce_phase2!($k0, scope, v0);
                    if !scope.vm().is_cap_valid(handle) {
                        return Err(scope.vm().make_type_error("Capability has been revoked"));
                    }
                    let rv0 = if 0 < argc { scope.slice_get(h_args, 0) } else { Value::UNDEFINED };
                    let res = (|| -> Result<Value, &'static str> {
                        let vm_ref: &Vm = scope.vm();
                        let r0 = resolve_phase4!($k0, vm_ref, rv0, c0);
                        Ok(self(unsafe { &mut *state_ptr }, r0).into_js_value())
                    })();
                    match res {
                        Ok(v) => Ok(v),
                        Err(msg) => Err(scope.vm().make_type_error(msg)),
                    }
                });
                PreparedFastLeaf {
                    fn_ptr,
                    ctx,
                    kind_arity: pack_cap_fast_desc(1, [arg_kind_code!($k0), 0, 0, 0]),
                    fallback,
                    guard_owner,
                }
            }
        }
    };

    // 2 args
    ($k0:ident, $k1:ident) => {
        impl<F, R> StatelessFastLeaf<(arg_marker_ty!($k0), arg_marker_ty!($k1)), R> for F
        where
            F: for<'a, 'b> Fn(arg_hrtb_ty!($k0, 'a), arg_hrtb_ty!($k1, 'b)) -> R + 'static,
            R: FastLeafScalarRet,
        {
            #[allow(unused_variables, unused_mut, clippy::redundant_closure_call)]
            fn prepare_stateless(self) -> PreparedFastLeaf {
                unsafe extern "C" fn tramp_desc<F, R>(
                    ctx: *mut c_void,
                    args: *const CapFastArg,
                    out_ret: *mut u64,
                ) -> i32
                where
                    F: for<'a, 'b> Fn(arg_hrtb_ty!($k0, 'a), arg_hrtb_ty!($k1, 'b)) -> R + 'static,
                    R: FastLeafScalarRet,
                {
                    let f = unsafe { &*(ctx as *const F) };
                    scratch_decl!($k0, s0);
                    scratch_decl!($k1, s1);
                    let a0 = decode_fast_arg!($k0, args, 0, s0);
                    let a1 = decode_fast_arg!($k1, args, 1, s1);
                    unsafe { *out_ret = f(a0, a1).into_js_value().0 };
                    1
                }
                let owned = OwnedRaw::new(self);
                let ctx = owned.as_c_void();
                let fallback: CapCallback = Box::new(move |vm, handle, args| {
                    let argc = args.len();
                    let mut scope = vm.root_scope();
                    let h_args = scope.root_slice(args);
                    let v0 = if 0 < argc { scope.slice_get(h_args, 0) } else { Value::UNDEFINED };
                    let c0 = coerce_phase2!($k0, scope, v0);
                    let v1 = if 1 < argc { scope.slice_get(h_args, 1) } else { Value::UNDEFINED };
                    let c1 = coerce_phase2!($k1, scope, v1);
                    if !scope.vm().is_cap_valid(handle) {
                        return Err(scope.vm().make_type_error("Capability has been revoked"));
                    }
                    let rv0 = if 0 < argc { scope.slice_get(h_args, 0) } else { Value::UNDEFINED };
                    let rv1 = if 1 < argc { scope.slice_get(h_args, 1) } else { Value::UNDEFINED };
                    let res = (|| -> Result<Value, &'static str> {
                        let vm_ref: &Vm = scope.vm();
                        let r0 = resolve_phase4!($k0, vm_ref, rv0, c0);
                        let r1 = resolve_phase4!($k1, vm_ref, rv1, c1);
                        Ok((unsafe { owned.as_ref() })(r0, r1).into_js_value())
                    })();
                    match res {
                        Ok(v) => Ok(v),
                        Err(msg) => Err(scope.vm().make_type_error(msg)),
                    }
                });
                PreparedFastLeaf {
                    fn_ptr: tramp_desc::<F, R> as *const c_void,
                    ctx,
                    kind_arity: pack_cap_fast_desc(2, [arg_kind_code!($k0), arg_kind_code!($k1), 0, 0]),
                    fallback,
                    guard_owner: None,
                }
            }
        }

        impl<S, F, R> StatefulFastLeaf<S, (arg_marker_ty!($k0), arg_marker_ty!($k1)), R> for F
        where
            S: 'static,
            F: for<'a, 'b> Fn(&mut S, arg_hrtb_ty!($k0, 'a), arg_hrtb_ty!($k1, 'b)) -> R + Copy + 'static,
            R: FastLeafScalarRet,
        {
            #[allow(unused_variables, unused_mut, clippy::redundant_closure_call)]
            unsafe fn prepare_stateful(self, state_ptr: *mut S) -> PreparedFastLeaf {
                unsafe extern "C" fn tramp_desc<S, F, R>(
                    ctx: *mut c_void,
                    args: *const CapFastArg,
                    out_ret: *mut u64,
                ) -> i32
                where
                    F: for<'a, 'b> Fn(&mut S, arg_hrtb_ty!($k0, 'a), arg_hrtb_ty!($k1, 'b)) -> R + 'static,
                    R: FastLeafScalarRet,
                {
                    let b = unsafe { &*(ctx as *const BoundDescLeaf<S, F>) };
                    scratch_decl!($k0, s0);
                    scratch_decl!($k1, s1);
                    let a0 = decode_fast_arg!($k0, args, 0, s0);
                    let a1 = decode_fast_arg!($k1, args, 1, s1);
                    let r = (b.func)(unsafe { &mut *b.state }, a0, a1);
                    unsafe { *out_ret = r.into_js_value().0 };
                    1
                }
                let ctx = Box::into_raw(Box::new(BoundDescLeaf {
                    state: state_ptr,
                    func: self,
                })) as *mut c_void;
                let fallback: CapCallback = Box::new(move |vm, handle, args| {
                    let argc = args.len();
                    let mut scope = vm.root_scope();
                    let h_args = scope.root_slice(args);
                    let v0 = if 0 < argc { scope.slice_get(h_args, 0) } else { Value::UNDEFINED };
                    let c0 = coerce_phase2!($k0, scope, v0);
                    let v1 = if 1 < argc { scope.slice_get(h_args, 1) } else { Value::UNDEFINED };
                    let c1 = coerce_phase2!($k1, scope, v1);
                    if !scope.vm().is_cap_valid(handle) {
                        return Err(scope.vm().make_type_error("Capability has been revoked"));
                    }
                    let rv0 = if 0 < argc { scope.slice_get(h_args, 0) } else { Value::UNDEFINED };
                    let rv1 = if 1 < argc { scope.slice_get(h_args, 1) } else { Value::UNDEFINED };
                    let res = (|| -> Result<Value, &'static str> {
                        let vm_ref: &Vm = scope.vm();
                        let r0 = resolve_phase4!($k0, vm_ref, rv0, c0);
                        let r1 = resolve_phase4!($k1, vm_ref, rv1, c1);
                        Ok(self(unsafe { &mut *state_ptr }, r0, r1).into_js_value())
                    })();
                    match res {
                        Ok(v) => Ok(v),
                        Err(msg) => Err(scope.vm().make_type_error(msg)),
                    }
                });
                PreparedFastLeaf {
                    fn_ptr: tramp_desc::<S, F, R> as *const c_void,
                    ctx,
                    kind_arity: pack_cap_fast_desc(2, [arg_kind_code!($k0), arg_kind_code!($k1), 0, 0]),
                    fallback,
                    guard_owner: Some((ctx, drop_bound_desc_leaf::<S, F>)),
                }
            }
        }
    };

    // 3 args
    ($k0:ident, $k1:ident, $k2:ident) => {
        impl<F, R> StatelessFastLeaf<(arg_marker_ty!($k0), arg_marker_ty!($k1), arg_marker_ty!($k2)), R> for F
        where
            F: for<'a, 'b, 'c> Fn(arg_hrtb_ty!($k0, 'a), arg_hrtb_ty!($k1, 'b), arg_hrtb_ty!($k2, 'c)) -> R + 'static,
            R: FastLeafScalarRet,
        {
            #[allow(unused_variables, unused_mut, clippy::redundant_closure_call)]
            fn prepare_stateless(self) -> PreparedFastLeaf {
                unsafe extern "C" fn tramp_desc<F, R>(
                    ctx: *mut c_void,
                    args: *const CapFastArg,
                    out_ret: *mut u64,
                ) -> i32
                where
                    F: for<'a, 'b, 'c> Fn(arg_hrtb_ty!($k0, 'a), arg_hrtb_ty!($k1, 'b), arg_hrtb_ty!($k2, 'c)) -> R + 'static,
                    R: FastLeafScalarRet,
                {
                    let f = unsafe { &*(ctx as *const F) };
                    scratch_decl!($k0, s0);
                    scratch_decl!($k1, s1);
                    scratch_decl!($k2, s2);
                    let a0 = decode_fast_arg!($k0, args, 0, s0);
                    let a1 = decode_fast_arg!($k1, args, 1, s1);
                    let a2 = decode_fast_arg!($k2, args, 2, s2);
                    unsafe { *out_ret = f(a0, a1, a2).into_js_value().0 };
                    1
                }
                let owned = OwnedRaw::new(self);
                let ctx = owned.as_c_void();
                let fallback: CapCallback = Box::new(move |vm, handle, args| {
                    let argc = args.len();
                    let mut scope = vm.root_scope();
                    let h_args = scope.root_slice(args);
                    let v0 = if 0 < argc { scope.slice_get(h_args, 0) } else { Value::UNDEFINED };
                    let c0 = coerce_phase2!($k0, scope, v0);
                    let v1 = if 1 < argc { scope.slice_get(h_args, 1) } else { Value::UNDEFINED };
                    let c1 = coerce_phase2!($k1, scope, v1);
                    let v2 = if 2 < argc { scope.slice_get(h_args, 2) } else { Value::UNDEFINED };
                    let c2 = coerce_phase2!($k2, scope, v2);
                    if !scope.vm().is_cap_valid(handle) {
                        return Err(scope.vm().make_type_error("Capability has been revoked"));
                    }
                    let rv0 = if 0 < argc { scope.slice_get(h_args, 0) } else { Value::UNDEFINED };
                    let rv1 = if 1 < argc { scope.slice_get(h_args, 1) } else { Value::UNDEFINED };
                    let rv2 = if 2 < argc { scope.slice_get(h_args, 2) } else { Value::UNDEFINED };
                    let res = (|| -> Result<Value, &'static str> {
                        let vm_ref: &Vm = scope.vm();
                        let r0 = resolve_phase4!($k0, vm_ref, rv0, c0);
                        let r1 = resolve_phase4!($k1, vm_ref, rv1, c1);
                        let r2 = resolve_phase4!($k2, vm_ref, rv2, c2);
                        Ok((unsafe { owned.as_ref() })(r0, r1, r2).into_js_value())
                    })();
                    match res {
                        Ok(v) => Ok(v),
                        Err(msg) => Err(scope.vm().make_type_error(msg)),
                    }
                });
                PreparedFastLeaf {
                    fn_ptr: tramp_desc::<F, R> as *const c_void,
                    ctx,
                    kind_arity: pack_cap_fast_desc(3, [arg_kind_code!($k0), arg_kind_code!($k1), arg_kind_code!($k2), 0]),
                    fallback,
                    guard_owner: None,
                }
            }
        }

        impl<S, F, R> StatefulFastLeaf<S, (arg_marker_ty!($k0), arg_marker_ty!($k1), arg_marker_ty!($k2)), R> for F
        where
            S: 'static,
            F: for<'a, 'b, 'c> Fn(&mut S, arg_hrtb_ty!($k0, 'a), arg_hrtb_ty!($k1, 'b), arg_hrtb_ty!($k2, 'c)) -> R + Copy + 'static,
            R: FastLeafScalarRet,
        {
            #[allow(unused_variables, unused_mut, clippy::redundant_closure_call)]
            unsafe fn prepare_stateful(self, state_ptr: *mut S) -> PreparedFastLeaf {
                unsafe extern "C" fn tramp_desc<S, F, R>(
                    ctx: *mut c_void,
                    args: *const CapFastArg,
                    out_ret: *mut u64,
                ) -> i32
                where
                    F: for<'a, 'b, 'c> Fn(&mut S, arg_hrtb_ty!($k0, 'a), arg_hrtb_ty!($k1, 'b), arg_hrtb_ty!($k2, 'c)) -> R + 'static,
                    R: FastLeafScalarRet,
                {
                    let b = unsafe { &*(ctx as *const BoundDescLeaf<S, F>) };
                    scratch_decl!($k0, s0);
                    scratch_decl!($k1, s1);
                    scratch_decl!($k2, s2);
                    let a0 = decode_fast_arg!($k0, args, 0, s0);
                    let a1 = decode_fast_arg!($k1, args, 1, s1);
                    let a2 = decode_fast_arg!($k2, args, 2, s2);
                    let r = (b.func)(unsafe { &mut *b.state }, a0, a1, a2);
                    unsafe { *out_ret = r.into_js_value().0 };
                    1
                }
                let ctx = Box::into_raw(Box::new(BoundDescLeaf {
                    state: state_ptr,
                    func: self,
                })) as *mut c_void;
                let fallback: CapCallback = Box::new(move |vm, handle, args| {
                    let argc = args.len();
                    let mut scope = vm.root_scope();
                    let h_args = scope.root_slice(args);
                    let v0 = if 0 < argc { scope.slice_get(h_args, 0) } else { Value::UNDEFINED };
                    let c0 = coerce_phase2!($k0, scope, v0);
                    let v1 = if 1 < argc { scope.slice_get(h_args, 1) } else { Value::UNDEFINED };
                    let c1 = coerce_phase2!($k1, scope, v1);
                    let v2 = if 2 < argc { scope.slice_get(h_args, 2) } else { Value::UNDEFINED };
                    let c2 = coerce_phase2!($k2, scope, v2);
                    if !scope.vm().is_cap_valid(handle) {
                        return Err(scope.vm().make_type_error("Capability has been revoked"));
                    }
                    let rv0 = if 0 < argc { scope.slice_get(h_args, 0) } else { Value::UNDEFINED };
                    let rv1 = if 1 < argc { scope.slice_get(h_args, 1) } else { Value::UNDEFINED };
                    let rv2 = if 2 < argc { scope.slice_get(h_args, 2) } else { Value::UNDEFINED };
                    let res = (|| -> Result<Value, &'static str> {
                        let vm_ref: &Vm = scope.vm();
                        let r0 = resolve_phase4!($k0, vm_ref, rv0, c0);
                        let r1 = resolve_phase4!($k1, vm_ref, rv1, c1);
                        let r2 = resolve_phase4!($k2, vm_ref, rv2, c2);
                        Ok(self(unsafe { &mut *state_ptr }, r0, r1, r2).into_js_value())
                    })();
                    match res {
                        Ok(v) => Ok(v),
                        Err(msg) => Err(scope.vm().make_type_error(msg)),
                    }
                });
                PreparedFastLeaf {
                    fn_ptr: tramp_desc::<S, F, R> as *const c_void,
                    ctx,
                    kind_arity: pack_cap_fast_desc(3, [arg_kind_code!($k0), arg_kind_code!($k1), arg_kind_code!($k2), 0]),
                    fallback,
                    guard_owner: Some((ctx, drop_bound_desc_leaf::<S, F>)),
                }
            }
        }
    };
}

// Pure f64 -> R (routes `R = f64` to CAP_FAST_F64_1..4, other scalars to CAP_FAST_F64_VAL_1..4!)
// @ref LLP 0007.005#1-inline-getglobalbyid-cap_fast_f64_val_14-and-top-level-math-unary-fast-path — direct register multi-return CapFast
macro_rules! impl_pure_f64_leaf {
    ($arity:expr, $cap_const:ident, $val_const:ident, ($($pname:ident : $pty:ty),*), ($($idx:expr),*)) => {
        impl<F, R> StatelessFastLeaf<($($pty,)*), R> for F
        where
            F: Fn($($pty),*) -> R + 'static,
            R: FastLeafScalarRet,
        {
            fn prepare_stateless(self) -> PreparedFastLeaf {
                unsafe extern "C" fn tramp_f64<F, R>(ctx: *mut c_void, $($pname: f64),*) -> f64
                where
                    F: Fn($($pty),*) -> R + 'static,
                    R: FastLeafScalarRet,
                {
                    let f = unsafe { &*(ctx as *const F) };
                    f($($pname),*).into_f64_fast()
                }
                unsafe extern "C" fn tramp_val<F, R>(ctx: *mut c_void, $($pname: f64),*) -> u64
                where
                    F: Fn($($pty),*) -> R + 'static,
                    R: FastLeafScalarRet,
                {
                    let f = unsafe { &*(ctx as *const F) };
                    f($($pname),*).into_js_value().0
                }
                let owned = OwnedRaw::new(self);
                let ctx = owned.as_c_void();
                let fallback: CapCallback = Box::new(move |vm, handle, args| {
                    let argc = args.len();
                    let mut scope = vm.root_scope();
                    let h_args = scope.root_slice(args);
                    let ($($pname,)*) = ($({
                        let v = if $idx < argc { scope.slice_get(h_args, $idx) } else { Value::UNDEFINED };
                        crate::coerce::to_number(scope.vm(), v)?
                    },)*);
                    if !scope.vm().is_cap_valid(handle) {
                        return Err(scope.vm().make_type_error("Capability has been revoked"));
                    }
                    Ok((unsafe { owned.as_ref() })($($pname),*).into_js_value())
                });
                let (fn_ptr, kind_arity) = if R::IS_PURE_F64 {
                    (tramp_f64::<F, R> as *const c_void, $cap_const)
                } else {
                    (tramp_val::<F, R> as *const c_void, $val_const)
                };
                PreparedFastLeaf {
                    fn_ptr,
                    ctx,
                    kind_arity,
                    fallback,
                    guard_owner: None,
                }
            }
        }

        impl<S, F, R> StatefulFastLeaf<S, ($($pty,)*), R> for F
        where
            S: 'static,
            F: Fn(&mut S, $($pty),*) -> R + Copy + 'static,
            R: FastLeafScalarRet,
        {
            unsafe fn prepare_stateful(self, state_ptr: *mut S) -> PreparedFastLeaf {
                unsafe extern "C" fn tramp_f64<S, F, R>(ctx: *mut c_void, $($pname: f64),*) -> f64
                where
                    F: Fn(&mut S, $($pty),*) -> R + 'static,
                    R: FastLeafScalarRet,
                {
                    let b = unsafe { &*(ctx as *const BoundDescLeaf<S, F>) };
                    (b.func)(unsafe { &mut *b.state }, $($pname),*).into_f64_fast()
                }
                unsafe extern "C" fn tramp_val<S, F, R>(ctx: *mut c_void, $($pname: f64),*) -> u64
                where
                    F: Fn(&mut S, $($pty),*) -> R + 'static,
                    R: FastLeafScalarRet,
                {
                    let b = unsafe { &*(ctx as *const BoundDescLeaf<S, F>) };
                    (b.func)(unsafe { &mut *b.state }, $($pname),*).into_js_value().0
                }
                unsafe extern "C" fn tramp_f64_zst<S, F, R>(ctx: *mut c_void, $($pname: f64),*) -> f64
                where
                    F: Fn(&mut S, $($pty),*) -> R + Copy + 'static,
                    R: FastLeafScalarRet,
                {
                    let f: F = unsafe { core::ptr::read(core::ptr::NonNull::<F>::dangling().as_ptr()) };
                    f(unsafe { &mut *(ctx as *mut S) }, $($pname),*).into_f64_fast()
                }
                unsafe extern "C" fn tramp_val_zst<S, F, R>(ctx: *mut c_void, $($pname: f64),*) -> u64
                where
                    F: Fn(&mut S, $($pty),*) -> R + Copy + 'static,
                    R: FastLeafScalarRet,
                {
                    let f: F = unsafe { core::ptr::read(core::ptr::NonNull::<F>::dangling().as_ptr()) };
                    f(unsafe { &mut *(ctx as *mut S) }, $($pname),*).into_js_value().0
                }
                let (fn_ptr, ctx, kind_arity, guard_owner) = if core::mem::size_of::<F>() == 0 {
                    let (fp, ka) = if R::IS_PURE_F64 {
                        (tramp_f64_zst::<S, F, R> as *const c_void, $cap_const)
                    } else {
                        (tramp_val_zst::<S, F, R> as *const c_void, $val_const)
                    };
                    (fp, state_ptr as *mut c_void, ka, None)
                } else {
                    let ctx = Box::into_raw(Box::new(BoundDescLeaf {
                        state: state_ptr,
                        func: self,
                    })) as *mut c_void;
                    let (fp, ka) = if R::IS_PURE_F64 {
                        (tramp_f64::<S, F, R> as *const c_void, $cap_const)
                    } else {
                        (tramp_val::<S, F, R> as *const c_void, $val_const)
                    };
                    (fp, ctx, ka, Some((ctx, drop_bound_desc_leaf::<S, F> as unsafe fn(*mut c_void))))
                };
                let fallback: CapCallback = Box::new(move |vm, handle, args| {
                    let argc = args.len();
                    let mut scope = vm.root_scope();
                    let h_args = scope.root_slice(args);
                    let ($($pname,)*) = ($({
                        let v = if $idx < argc { scope.slice_get(h_args, $idx) } else { Value::UNDEFINED };
                        crate::coerce::to_number(scope.vm(), v)?
                    },)*);
                    if !scope.vm().is_cap_valid(handle) {
                        return Err(scope.vm().make_type_error("Capability has been revoked"));
                    }
                    Ok(self(unsafe { &mut *state_ptr }, $($pname),*).into_js_value())
                });
                PreparedFastLeaf {
                    fn_ptr,
                    ctx,
                    kind_arity,
                    fallback,
                    guard_owner,
                }
            }
        }
    };
}

// 0-arg leaf
impl_desc_leaf!();

// Pure f64 1..=4 (auto-routed to inline CAP_FAST_F64_1..4 or CAP_FAST_F64_VAL_1..4!)
impl_pure_f64_leaf!(1, CAP_FAST_F64_1, CAP_FAST_F64_VAL_1, (a0: f64), (0));
impl_pure_f64_leaf!(2, CAP_FAST_F64_2, CAP_FAST_F64_VAL_2, (a0: f64, a1: f64), (0, 1));
impl_pure_f64_leaf!(3, CAP_FAST_F64_3, CAP_FAST_F64_VAL_3, (a0: f64, a1: f64, a2: f64), (0, 1, 2));
impl_pure_f64_leaf!(4, CAP_FAST_F64_4, CAP_FAST_F64_VAL_4, (a0: f64, a1: f64, a2: f64, a3: f64), (0, 1, 2, 3));

// Direct register-ABI `(&str, f64...) -> R` leaves (UTF-8 guaranteed by C fast path/fallback).
// @ref LLP 0007.008#1-register-abi-str--capfast-leaves-abirs-dispatch_abih-dispatch_fast_inlineh-dispatch_nativec-fast_host_descrs — direct register string-arg CapFast
macro_rules! impl_str_fast_leaf {
    ($kind_const:ident $(, ($pname:ident : $pty:ty, $idx:expr))*) => {
        impl<F, R> StatelessFastLeaf<(arg_marker_ty!(str), $($pty,)*), R> for F
        where
            F: for<'a> Fn(&'a str $(, $pty)*) -> R + 'static,
            R: FastLeafScalarRet,
        {
            fn prepare_stateless(self) -> PreparedFastLeaf {
                unsafe extern "C" fn tramp_str<F, R>(
                    ctx: *mut c_void,
                    ptr: *const u8,
                    len: usize
                    $(, $pname: $pty)*
                ) -> u64
                where
                    F: for<'a> Fn(&'a str $(, $pty)*) -> R + 'static,
                    R: FastLeafScalarRet,
                {
                    let s = if len == 0 {
                        ""
                    } else {
                        unsafe { core::str::from_utf8_unchecked(core::slice::from_raw_parts(ptr, len)) }
                    };
                    let f = unsafe { &*(ctx as *const F) };
                    f(s $(, $pname)*).into_js_value().0
                }
                let owned = OwnedRaw::new(self);
                let ctx = owned.as_c_void();
                let fallback: CapCallback = Box::new(move |vm, handle, args| {
                    let argc = args.len();
                    let mut scope = vm.root_scope();
                    let h_args = scope.root_slice(args);
                    let v0 = if 0 < argc { scope.slice_get(h_args, 0) } else { Value::UNDEFINED };
                    let s0 = crate::coerce::to_string_val(scope.vm(), v0)?;
                    let ($($pname,)*) = ($({
                        let v = if $idx < argc { scope.slice_get(h_args, $idx) } else { Value::UNDEFINED };
                        crate::coerce::to_number(scope.vm(), v)?
                    },)*);
                    if !scope.vm().is_cap_valid(handle) {
                        return Err(scope.vm().make_type_error("Capability has been revoked"));
                    }
                    Ok((unsafe { owned.as_ref() })(&s0 $(, $pname)*).into_js_value())
                });
                PreparedFastLeaf {
                    fn_ptr: tramp_str::<F, R> as *const c_void,
                    ctx,
                    kind_arity: $kind_const,
                    fallback,
                    guard_owner: None,
                }
            }
        }

        impl<S, F, R> StatefulFastLeaf<S, (arg_marker_ty!(str), $($pty,)*), R> for F
        where
            S: 'static,
            F: for<'a> Fn(&mut S, &'a str $(, $pty)*) -> R + Copy + 'static,
            R: FastLeafScalarRet,
        {
            unsafe fn prepare_stateful(self, state_ptr: *mut S) -> PreparedFastLeaf {
                unsafe extern "C" fn tramp_str<S, F, R>(
                    ctx: *mut c_void,
                    ptr: *const u8,
                    len: usize
                    $(, $pname: $pty)*
                ) -> u64
                where
                    F: for<'a> Fn(&mut S, &'a str $(, $pty)*) -> R + 'static,
                    R: FastLeafScalarRet,
                {
                    let s = if len == 0 {
                        ""
                    } else {
                        unsafe { core::str::from_utf8_unchecked(core::slice::from_raw_parts(ptr, len)) }
                    };
                    let b = unsafe { &*(ctx as *const BoundDescLeaf<S, F>) };
                    (b.func)(unsafe { &mut *b.state }, s $(, $pname)*).into_js_value().0
                }
                unsafe extern "C" fn tramp_str_zst<S, F, R>(
                    ctx: *mut c_void,
                    ptr: *const u8,
                    len: usize
                    $(, $pname: $pty)*
                ) -> u64
                where
                    F: for<'a> Fn(&mut S, &'a str $(, $pty)*) -> R + Copy + 'static,
                    R: FastLeafScalarRet,
                {
                    let s = if len == 0 {
                        ""
                    } else {
                        unsafe { core::str::from_utf8_unchecked(core::slice::from_raw_parts(ptr, len)) }
                    };
                    let f: F = unsafe { core::ptr::read(core::ptr::NonNull::<F>::dangling().as_ptr()) };
                    f(unsafe { &mut *(ctx as *mut S) }, s $(, $pname)*).into_js_value().0
                }
                let (fn_ptr, ctx, guard_owner) = if core::mem::size_of::<F>() == 0 {
                    (tramp_str_zst::<S, F, R> as *const c_void, state_ptr as *mut c_void, None)
                } else {
                    let ctx = Box::into_raw(Box::new(BoundDescLeaf {
                        state: state_ptr,
                        func: self,
                    })) as *mut c_void;
                    (tramp_str::<S, F, R> as *const c_void, ctx, Some((ctx, drop_bound_desc_leaf::<S, F> as unsafe fn(*mut c_void))))
                };
                let fallback: CapCallback = Box::new(move |vm, handle, args| {
                    let argc = args.len();
                    let mut scope = vm.root_scope();
                    let h_args = scope.root_slice(args);
                    let v0 = if 0 < argc { scope.slice_get(h_args, 0) } else { Value::UNDEFINED };
                    let s0 = crate::coerce::to_string_val(scope.vm(), v0)?;
                    let ($($pname,)*) = ($({
                        let v = if $idx < argc { scope.slice_get(h_args, $idx) } else { Value::UNDEFINED };
                        crate::coerce::to_number(scope.vm(), v)?
                    },)*);
                    if !scope.vm().is_cap_valid(handle) {
                        return Err(scope.vm().make_type_error("Capability has been revoked"));
                    }
                    Ok(self(unsafe { &mut *state_ptr }, &s0 $(, $pname)*).into_js_value())
                });
                PreparedFastLeaf {
                    fn_ptr,
                    ctx,
                    kind_arity: $kind_const,
                    fallback,
                    guard_owner,
                }
            }
        }
    };
}

// 1-arg slice leaves (`(&str)` routed to register-ABI CAP_FAST_STR_VAL_1)
impl_str_fast_leaf!(CAP_FAST_STR_VAL_1);
impl_desc_leaf!(bytes);

// 2-arg slice leaves (`(&str, f64)` routed to register-ABI CAP_FAST_STR_F64_VAL)
impl_str_fast_leaf!(CAP_FAST_STR_F64_VAL, (a1: f64, 1));
impl_desc_leaf!(f64, str);
impl_desc_leaf!(str, str);
impl_desc_leaf!(bytes, f64);
impl_desc_leaf!(f64, bytes);
impl_desc_leaf!(bytes, bytes);
impl_desc_leaf!(str, bytes);
impl_desc_leaf!(bytes, str);

// 3-arg slice leaves (`(&str, f64, f64)` routed to register-ABI CAP_FAST_STR_F64_2_VAL)
impl_str_fast_leaf!(CAP_FAST_STR_F64_2_VAL, (a1: f64, 1), (a2: f64, 2));
impl_desc_leaf!(f64, str, f64);
impl_desc_leaf!(str, str, f64);
impl_desc_leaf!(bytes, f64, f64);
impl_desc_leaf!(str, bytes, f64);
