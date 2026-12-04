//! Versioned C-ABI (`ibex_native_abi.h`) structs, `IbexNativeVTable`, and `extern "C"` entry
//! points callable from Swift 6 (`@_cdecl`) and Android JNI (`LLP 0011`).
//!
//! @ref LLP 0011#layer-a--ibex3cratesibex-native-abi-opt-in-mechanism-0-bytes-in-bare-ibex-vm — versioned C-ABI

#![allow(clippy::missing_safety_doc)]

use crate::inbox::{IbexAsyncTokenC, NativeInbox};
use crate::schema::{CallOrigin, IBEX_NATIVE_ABI_VERSION, NativeModuleSchema};
use crate::wire::{WireAttachments, WirePayload};
use core::ffi::c_void;
use ibex_seam::ffi::{
    IbexPublishedFrame, IbexSharedBytes, IbexTypedSlab, clone_ffi_bytes, clone_ffi_frame,
    clone_ffi_slab, into_ffi_bytes, into_ffi_frame, into_ffi_slab,
};
use ibex_seam::{OpaqueHandleId, SharedBytes};

/// Read-only host-minted call context matching `IbexCallContextC` in `ibex_native_abi.h`.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub struct IbexCallContextC {
    pub session_id: u64,
    pub session_gen: u64,
    pub revocation_epoch: u64,
    pub request_id: u64,
    pub origin: u32,
    pub user_activation: u8,
    pub foreground: u8,
    pub reserved: u16,
}

impl IbexCallContextC {
    pub fn new(
        session_id: u64,
        session_gen: u64,
        revocation_epoch: u64,
        request_id: u64,
        origin: CallOrigin,
        user_activation: bool,
        foreground: bool,
    ) -> Self {
        Self {
            session_id,
            session_gen,
            revocation_epoch,
            request_id,
            origin: origin as u32,
            user_activation: u8::from(user_activation),
            foreground: u8::from(foreground),
            reserved: 0,
        }
    }
}

/// Generational, partition-fenced native handle identity matching `IbexHandleC`.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub struct IbexHandleC {
    pub id: u32,
    pub generation: u32,
    pub tag: u16,
    pub reserved: u16,
    pub account_partition_epoch: u32,
}

impl From<OpaqueHandleId> for IbexHandleC {
    fn from(h: OpaqueHandleId) -> Self {
        Self {
            id: h.id,
            generation: h.generation,
            tag: h.tag,
            reserved: 0,
            account_partition_epoch: h.account_partition_epoch,
        }
    }
}

impl From<IbexHandleC> for OpaqueHandleId {
    fn from(h: IbexHandleC) -> Self {
        Self {
            id: h.id,
            generation: h.generation,
            tag: h.tag,
            account_partition_epoch: h.account_partition_epoch,
        }
    }
}

/// Borrowed wire slice + attachment table matching `IbexWireSliceC`.
#[repr(C)]
#[derive(Copy, Clone)]
pub struct IbexWireSliceC {
    pub data: *const u8,
    pub len: usize,
    pub bytes_items: *const *const IbexSharedBytes,
    pub bytes_count: usize,
    pub slab_items: *const *const IbexTypedSlab,
    pub slab_count: usize,
    pub frame_items: *const *const IbexPublishedFrame,
    pub frame_count: usize,
    pub handle_items: *const IbexHandleC,
    pub handle_count: usize,
}

/// Opaque C-ABI handle wrapping a thread-safe [`NativeInbox`].
pub struct IbexNativeInbox(pub(crate) NativeInbox);

/// Opaque mutable output buffer passed into synchronous native calls.
#[derive(Default)]
pub struct IbexWireOut {
    pub payload: WirePayload,
    pub error: Option<(String, String)>,
}

/// Static module vtable matching `IbexNativeVTable` in `ibex_native_abi.h`.
#[repr(C)]
#[derive(Copy, Clone)]
pub struct IbexNativeVTable {
    pub abi_version: u32,
    pub reserved: u32,
    pub schema_hash: u64,
    pub module_name_ptr: *const u8,
    pub module_name_len: usize,
    pub userdata: *mut c_void,
    pub invoke_sync: Option<
        unsafe extern "C" fn(
            userdata: *mut c_void,
            op_id: u16,
            ctx: *const IbexCallContextC,
            args: *const IbexWireSliceC,
            out_buf: *mut IbexWireOut,
        ) -> i32,
    >,
    pub invoke_async: Option<
        unsafe extern "C" fn(
            userdata: *mut c_void,
            op_id: u16,
            ctx: *const IbexCallContextC,
            token: IbexAsyncTokenC,
            cancel_token: u64,
            inbox: *mut IbexNativeInbox,
            args: *const IbexWireSliceC,
        ) -> i32,
    >,
    pub cancel_async: Option<unsafe extern "C" fn(userdata: *mut c_void, cancel_token: u64)>,
    pub destroy_handle:
        Option<unsafe extern "C" fn(userdata: *mut c_void, class_id: u16, handle: IbexHandleC)>,
    pub observe_event:
        Option<unsafe extern "C" fn(userdata: *mut c_void, event_id: u16, active: u8)>,
}

// Safety: VTable function pointers and userdata follow the C-ABI Send contract (Swift 6 Sendable / JVM).
unsafe impl Send for IbexNativeVTable {}
unsafe impl Sync for IbexNativeVTable {}

/// Validated binding pairing a static [`NativeModuleSchema`] with an [`IbexNativeVTable`].
#[derive(Clone)]
pub struct NativeModuleBinding {
    pub schema: NativeModuleSchema,
    pub vtable: IbexNativeVTable,
}

impl NativeModuleBinding {
    /// Validate ABI version, module name, and canonical `schema_hash` (fail-closed on any mismatch!).
    pub fn new(schema: NativeModuleSchema, vtable: IbexNativeVTable) -> Result<Self, String> {
        schema.validate()?;
        if vtable.abi_version != IBEX_NATIVE_ABI_VERSION {
            return Err(format!(
                "ABI version mismatch for '{}': host expects {}, module reported {}",
                schema.module_name, IBEX_NATIVE_ABI_VERSION, vtable.abi_version
            ));
        }
        let expected_hash = schema.schema_hash();
        if vtable.schema_hash != expected_hash {
            return Err(format!(
                "schema_hash mismatch for '{}': host expects 0x{:016x}, native binary reported 0x{:016x}",
                schema.module_name, expected_hash, vtable.schema_hash
            ));
        }
        if !vtable.module_name_ptr.is_null() && vtable.module_name_len > 0 {
            let slice = unsafe {
                core::slice::from_raw_parts(vtable.module_name_ptr, vtable.module_name_len)
            };
            let vname = core::str::from_utf8(slice).map_err(|_| "invalid UTF-8 module_name")?;
            if vname != schema.module_name {
                return Err(format!(
                    "module name mismatch: schema='{}', vtable='{vname}'",
                    schema.module_name
                ));
            }
        }
        Ok(Self { schema, vtable })
    }
}

/// RAII wrapper keeping temporary C-ABI attachment pointers alive across a single FFI call.
pub struct MarshaledWireSlice {
    data: Vec<u8>,
    bytes_ptrs: Vec<*mut IbexSharedBytes>,
    slab_ptrs: Vec<*mut IbexTypedSlab>,
    frame_ptrs: Vec<*mut IbexPublishedFrame>,
    handles: Vec<IbexHandleC>,
}

impl MarshaledWireSlice {
    pub fn from_payload(payload: &WirePayload) -> Self {
        let bytes_ptrs = payload
            .attachments
            .bytes
            .iter()
            .cloned()
            .map(into_ffi_bytes)
            .collect();
        let slab_ptrs = payload
            .attachments
            .slabs
            .iter()
            .cloned()
            .map(into_ffi_slab)
            .collect();
        let frame_ptrs = payload
            .attachments
            .frames
            .iter()
            .cloned()
            .map(into_ffi_frame)
            .collect();
        let handles = payload
            .attachments
            .handles
            .iter()
            .copied()
            .map(IbexHandleC::from)
            .collect();
        Self {
            data: payload.data.clone(),
            bytes_ptrs,
            slab_ptrs,
            frame_ptrs,
            handles,
        }
    }

    pub fn as_c_slice(&self) -> IbexWireSliceC {
        IbexWireSliceC {
            data: if self.data.is_empty() {
                core::ptr::null()
            } else {
                self.data.as_ptr()
            },
            len: self.data.len(),
            bytes_items: self.bytes_ptrs.as_ptr().cast(),
            bytes_count: self.bytes_ptrs.len(),
            slab_items: self.slab_ptrs.as_ptr().cast(),
            slab_count: self.slab_ptrs.len(),
            frame_items: self.frame_ptrs.as_ptr().cast(),
            frame_count: self.frame_ptrs.len(),
            handle_items: self.handles.as_ptr(),
            handle_count: self.handles.len(),
        }
    }
}

impl Drop for MarshaledWireSlice {
    fn drop(&mut self) {
        for &p in &self.bytes_ptrs {
            unsafe { ibex_seam::ffi::ibex_bytes_release(p) };
        }
        for &p in &self.slab_ptrs {
            unsafe { ibex_seam::ffi::ibex_slab_release(p) };
        }
        for &p in &self.frame_ptrs {
            unsafe { ibex_seam::ffi::ibex_frame_release(p) };
        }
    }
}

/// Copy a borrowed `IbexWireSliceC` into an owned [`WirePayload`] (retaining attachments by refcount).
pub unsafe fn wire_slice_to_owned(slice: *const IbexWireSliceC) -> WirePayload {
    if slice.is_null() {
        return WirePayload::default();
    }
    let s = unsafe { &*slice };
    let data = if s.data.is_null() || s.len == 0 {
        Vec::new()
    } else {
        unsafe { core::slice::from_raw_parts(s.data, s.len) }.to_vec()
    };
    let mut attachments = WireAttachments::default();
    if !s.bytes_items.is_null() && s.bytes_count > 0 {
        let items = unsafe { core::slice::from_raw_parts(s.bytes_items, s.bytes_count) };
        for &p in items {
            if let Some(b) = unsafe { clone_ffi_bytes(p) } {
                attachments.bytes.push(b);
            }
        }
    }
    if !s.slab_items.is_null() && s.slab_count > 0 {
        let items = unsafe { core::slice::from_raw_parts(s.slab_items, s.slab_count) };
        for &p in items {
            if let Some(sl) = unsafe { clone_ffi_slab(p) } {
                attachments.slabs.push(sl);
            }
        }
    }
    if !s.frame_items.is_null() && s.frame_count > 0 {
        let items = unsafe { core::slice::from_raw_parts(s.frame_items, s.frame_count) };
        for &p in items {
            if let Some(fr) = unsafe { clone_ffi_frame(p) } {
                attachments.frames.push(fr);
            }
        }
    }
    if !s.handle_items.is_null() && s.handle_count > 0 {
        let items = unsafe { core::slice::from_raw_parts(s.handle_items, s.handle_count) };
        for &h in items {
            attachments.handles.push(OpaqueHandleId::from(h));
        }
    }
    WirePayload { data, attachments }
}

// ---------------------------------------------------------------------------
// Exported C-ABI Functions (ibex_native_abi.h)
// ---------------------------------------------------------------------------

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_wire_out_write(
    out: *mut IbexWireOut,
    data: *const u8,
    len: usize,
) -> u8 {
    if out.is_null() {
        return 0;
    }
    let o = unsafe { &mut *out };
    if !data.is_null() && len > 0 {
        o.payload
            .data
            .extend_from_slice(unsafe { core::slice::from_raw_parts(data, len) });
    }
    1
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_wire_out_set_error(
    out: *mut IbexWireOut,
    code_ptr: *const u8,
    code_len: usize,
    msg_ptr: *const u8,
    msg_len: usize,
) -> u8 {
    if out.is_null() {
        return 0;
    }
    let code = if code_ptr.is_null() || code_len == 0 {
        "NativeError".to_owned()
    } else {
        String::from_utf8_lossy(unsafe { core::slice::from_raw_parts(code_ptr, code_len) })
            .into_owned()
    };
    let msg = if msg_ptr.is_null() || msg_len == 0 {
        String::new()
    } else {
        String::from_utf8_lossy(unsafe { core::slice::from_raw_parts(msg_ptr, msg_len) })
            .into_owned()
    };
    unsafe { (*out).error = Some((code, msg)) };
    1
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_wire_out_push_bytes_copy(
    out: *mut IbexWireOut,
    data: *const u8,
    len: usize,
) -> u16 {
    if out.is_null() {
        return u16::MAX;
    }
    let slice = if data.is_null() || len == 0 {
        &[][..]
    } else {
        unsafe { core::slice::from_raw_parts(data, len) }
    };
    let o = unsafe { &mut *out };
    let idx = o.payload.attachments.bytes.len() as u16;
    o.payload.attachments.bytes.push(SharedBytes::from_slice(slice));
    idx
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_wire_out_push_bytes_ref(
    out: *mut IbexWireOut,
    handle: *const IbexSharedBytes,
) -> u16 {
    if out.is_null() {
        return u16::MAX;
    }
    let Some(sb) = (unsafe { clone_ffi_bytes(handle) }) else {
        return u16::MAX;
    };
    let o = unsafe { &mut *out };
    let idx = o.payload.attachments.bytes.len() as u16;
    o.payload.attachments.bytes.push(sb);
    idx
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_wire_out_push_slab_ref(
    out: *mut IbexWireOut,
    handle: *const IbexTypedSlab,
) -> u16 {
    if out.is_null() {
        return u16::MAX;
    }
    let Some(sl) = (unsafe { clone_ffi_slab(handle) }) else {
        return u16::MAX;
    };
    let o = unsafe { &mut *out };
    let idx = o.payload.attachments.slabs.len() as u16;
    o.payload.attachments.slabs.push(sl);
    idx
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_wire_out_push_frame_ref(
    out: *mut IbexWireOut,
    handle: *const IbexPublishedFrame,
) -> u16 {
    if out.is_null() {
        return u16::MAX;
    }
    let Some(fr) = (unsafe { clone_ffi_frame(handle) }) else {
        return u16::MAX;
    };
    let o = unsafe { &mut *out };
    let idx = o.payload.attachments.frames.len() as u16;
    o.payload.attachments.frames.push(fr);
    idx
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_wire_out_push_handle(
    out: *mut IbexWireOut,
    handle: IbexHandleC,
) -> u16 {
    if out.is_null() {
        return u16::MAX;
    }
    let o = unsafe { &mut *out };
    let idx = o.payload.attachments.handles.len() as u16;
    o.payload
        .attachments
        .handles
        .push(OpaqueHandleId::from(handle));
    idx
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_inbox_retain(inbox: *const IbexNativeInbox) -> *mut IbexNativeInbox {
    if inbox.is_null() {
        return core::ptr::null_mut();
    }
    Box::into_raw(Box::new(IbexNativeInbox(unsafe { (*inbox).0.clone() })))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_inbox_release(inbox: *mut IbexNativeInbox) {
    if !inbox.is_null() {
        unsafe { drop(Box::from_raw(inbox)) };
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_async_resolve(
    inbox: *const IbexNativeInbox,
    token: IbexAsyncTokenC,
    result: *const IbexWireSliceC,
) -> u8 {
    if inbox.is_null() {
        return 0;
    }
    let payload = unsafe { wire_slice_to_owned(result) };
    u8::from(unsafe { (*inbox).0.resolve_async(token, payload) })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_async_reject(
    inbox: *const IbexNativeInbox,
    token: IbexAsyncTokenC,
    code_ptr: *const u8,
    code_len: usize,
    msg_ptr: *const u8,
    msg_len: usize,
) -> u8 {
    if inbox.is_null() {
        return 0;
    }
    let code = if code_ptr.is_null() || code_len == 0 {
        "NativeError".to_owned()
    } else {
        String::from_utf8_lossy(unsafe { core::slice::from_raw_parts(code_ptr, code_len) })
            .into_owned()
    };
    let msg = if msg_ptr.is_null() || msg_len == 0 {
        String::new()
    } else {
        String::from_utf8_lossy(unsafe { core::slice::from_raw_parts(msg_ptr, msg_len) })
            .into_owned()
    };
    u8::from(unsafe { (*inbox).0.reject_async(token, code, msg) })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_emit_event(
    inbox: *const IbexNativeInbox,
    module_id: u32,
    event_id: u16,
    payload: *const IbexWireSliceC,
) -> u8 {
    if inbox.is_null() {
        return 0;
    }
    let owned = unsafe { wire_slice_to_owned(payload) };
    u8::from(unsafe { (*inbox).0.emit_event(module_id, event_id, owned) })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_bytes_from_copy(
    data: *const u8,
    len: usize,
) -> *mut IbexSharedBytes {
    let slice = if data.is_null() || len == 0 {
        &[][..]
    } else {
        unsafe { core::slice::from_raw_parts(data, len) }
    };
    into_ffi_bytes(SharedBytes::from_slice(slice))
}
