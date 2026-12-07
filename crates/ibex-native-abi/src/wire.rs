//! Schema-directed positional binary wire codec (`IBW1`) with zero-copy `LLP 0007` attachments
//! (`SharedBytes`, `TypedSlab`, `PublishedFrame`, `OpaqueHandleId`) and bounded decode budgets.
//!
//! @ref LLP 0011#layer-a--ibex3cratesibex-native-abi-opt-in-mechanism-0-bytes-in-bare-ibex-vm — IBW1 positional wire codec

use crate::schema::{NativeModuleSchema, NativeType};
use ibex_heap::{ArrayBufferCell, CellHeader, CellKind, ElementsKind, TypedArrayCell, TypedArrayKind};
use ibex_seam::{OpaqueHandleId, PublishedFrame, SharedBytes, TypedSlab};
use ibex_value::{HeapPtr32, Value};
use ibex_vm::coerce::{to_number, to_string_val};
use ibex_vm::dataview::try_dataview_parts;
use ibex_vm::object::{
    alloc_array, alloc_object_with_proto, array_get, array_len, array_push, get_prop_result,
    put_own_prop_unchecked,
};
use ibex_vm::string::value_to_bool;
use ibex_vm::typed_array::{
    alloc_array_buffer_from_box, alloc_typed_array_view, is_typed_array_detached,
};
use ibex_vm::Vm;

pub const DEFAULT_WIRE_MAX_BYTES: usize = 16 * 1024 * 1024;
pub const DEFAULT_WIRE_MAX_DEPTH: usize = 64;
pub const DEFAULT_WIRE_MAX_ATTACHMENTS: usize = 256;

/// Dynamic TLV tags used ONLY for `NativeType::Dynamic`.
pub const DYN_UNDEFINED: u8 = 0;
pub const DYN_NULL: u8 = 1;
pub const DYN_FALSE: u8 = 2;
pub const DYN_TRUE: u8 = 3;
pub const DYN_I32: u8 = 4;
pub const DYN_F64: u8 = 5;
pub const DYN_UTF8: u8 = 6;
pub const DYN_BYTES_REF: u8 = 7;
pub const DYN_ARRAY: u8 = 8;
pub const DYN_OBJECT: u8 = 9;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WireError {
    UnexpectedEof,
    BudgetExceeded(&'static str),
    InvalidUtf8,
    InvalidTag(u8),
    InvalidAttachment(u16),
    TypeError(String),
    UnknownSchemaType(String),
}

impl core::fmt::Display for WireError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::UnexpectedEof => write!(f, "wire: unexpected end of buffer"),
            Self::BudgetExceeded(m) => write!(f, "wire: budget exceeded ({m})"),
            Self::InvalidUtf8 => write!(f, "wire: invalid UTF-8 string"),
            Self::InvalidTag(t) => write!(f, "wire: invalid tag {t}"),
            Self::InvalidAttachment(i) => write!(f, "wire: attachment index {i} out of bounds"),
            Self::TypeError(m) => write!(f, "wire: type error: {m}"),
            Self::UnknownSchemaType(t) => write!(f, "wire: unknown schema type '{t}'"),
        }
    }
}

impl std::error::Error for WireError {}

/// Zero-copy `LLP 0007` attachment side-table carried alongside an `IBW1` byte buffer.
#[derive(Clone, Default)]
pub struct WireAttachments {
    pub bytes: Vec<SharedBytes>,
    pub slabs: Vec<TypedSlab>,
    pub frames: Vec<PublishedFrame>,
    pub handles: Vec<OpaqueHandleId>,
}

impl WireAttachments {
    pub fn total_count(&self) -> usize {
        self.bytes.len() + self.slabs.len() + self.frames.len() + self.handles.len()
    }
}

/// Complete owned `IBW1` wire payload + zero-copy attachments (safe to send across threads or journal!).
#[derive(Clone, Default)]
pub struct WirePayload {
    pub data: Vec<u8>,
    pub attachments: WireAttachments,
}

pub struct WireWriter {
    pub data: Vec<u8>,
    pub attachments: WireAttachments,
    max_bytes: usize,
    max_attachments: usize,
}

impl WireWriter {
    pub fn new() -> Self {
        Self::with_limits(DEFAULT_WIRE_MAX_BYTES, DEFAULT_WIRE_MAX_ATTACHMENTS)
    }

    pub fn with_limits(max_bytes: usize, max_attachments: usize) -> Self {
        Self {
            data: Vec::with_capacity(64),
            attachments: WireAttachments::default(),
            max_bytes,
            max_attachments,
        }
    }

    pub fn finish(self) -> WirePayload {
        WirePayload {
            data: self.data,
            attachments: self.attachments,
        }
    }

    #[inline]
    fn ensure_cap(&self, extra: usize) -> Result<(), WireError> {
        if self.data.len().saturating_add(extra) > self.max_bytes {
            Err(WireError::BudgetExceeded("max_bytes"))
        } else {
            Ok(())
        }
    }

    #[inline]
    pub fn write_u8(&mut self, v: u8) -> Result<(), WireError> {
        self.ensure_cap(1)?;
        self.data.push(v);
        Ok(())
    }

    #[inline]
    pub fn write_u16(&mut self, v: u16) -> Result<(), WireError> {
        self.ensure_cap(2)?;
        self.data.extend_from_slice(&v.to_le_bytes());
        Ok(())
    }

    #[inline]
    pub fn write_i32(&mut self, v: i32) -> Result<(), WireError> {
        self.ensure_cap(4)?;
        self.data.extend_from_slice(&v.to_le_bytes());
        Ok(())
    }

    #[inline]
    pub fn write_u32(&mut self, v: u32) -> Result<(), WireError> {
        self.ensure_cap(4)?;
        self.data.extend_from_slice(&v.to_le_bytes());
        Ok(())
    }

    #[inline]
    pub fn write_i64(&mut self, v: i64) -> Result<(), WireError> {
        self.ensure_cap(8)?;
        self.data.extend_from_slice(&v.to_le_bytes());
        Ok(())
    }

    #[inline]
    pub fn write_f64(&mut self, v: f64) -> Result<(), WireError> {
        self.ensure_cap(8)?;
        self.data.extend_from_slice(&v.to_le_bytes());
        Ok(())
    }

    pub fn write_str(&mut self, s: &str) -> Result<(), WireError> {
        let len = u32::try_from(s.len()).map_err(|_| WireError::BudgetExceeded("string_len"))?;
        self.ensure_cap(4 + s.len())?;
        self.data.extend_from_slice(&len.to_le_bytes());
        self.data.extend_from_slice(s.as_bytes());
        Ok(())
    }

    pub fn push_bytes(&mut self, b: SharedBytes) -> Result<u16, WireError> {
        if self.attachments.total_count() >= self.max_attachments {
            return Err(WireError::BudgetExceeded("max_attachments"));
        }
        let idx = u16::try_from(self.attachments.bytes.len())
            .map_err(|_| WireError::BudgetExceeded("bytes_attachments"))?;
        self.attachments.bytes.push(b);
        Ok(idx)
    }

    pub fn push_slab(&mut self, s: TypedSlab) -> Result<u16, WireError> {
        if self.attachments.total_count() >= self.max_attachments {
            return Err(WireError::BudgetExceeded("max_attachments"));
        }
        let idx = u16::try_from(self.attachments.slabs.len())
            .map_err(|_| WireError::BudgetExceeded("slab_attachments"))?;
        self.attachments.slabs.push(s);
        Ok(idx)
    }

    pub fn push_frame(&mut self, f: PublishedFrame) -> Result<u16, WireError> {
        if self.attachments.total_count() >= self.max_attachments {
            return Err(WireError::BudgetExceeded("max_attachments"));
        }
        let idx = u16::try_from(self.attachments.frames.len())
            .map_err(|_| WireError::BudgetExceeded("frame_attachments"))?;
        self.attachments.frames.push(f);
        Ok(idx)
    }

    pub fn push_handle(&mut self, h: OpaqueHandleId) -> Result<u16, WireError> {
        if self.attachments.total_count() >= self.max_attachments {
            return Err(WireError::BudgetExceeded("max_attachments"));
        }
        let idx = u16::try_from(self.attachments.handles.len())
            .map_err(|_| WireError::BudgetExceeded("handle_attachments"))?;
        self.attachments.handles.push(h);
        Ok(idx)
    }
}

impl Default for WireWriter {
    fn default() -> Self {
        Self::new()
    }
}

pub struct WireReader<'a> {
    data: &'a [u8],
    pos: usize,
    attachments: &'a WireAttachments,
}

impl<'a> WireReader<'a> {
    pub fn new(payload: &'a WirePayload) -> Self {
        Self {
            data: &payload.data,
            pos: 0,
            attachments: &payload.attachments,
        }
    }

    pub fn from_parts(data: &'a [u8], attachments: &'a WireAttachments) -> Self {
        Self {
            data,
            pos: 0,
            attachments,
        }
    }

    pub fn remaining(&self) -> usize {
        self.data.len().saturating_sub(self.pos)
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], WireError> {
        let end = self.pos.checked_add(n).ok_or(WireError::UnexpectedEof)?;
        if end > self.data.len() {
            return Err(WireError::UnexpectedEof);
        }
        let s = &self.data[self.pos..end];
        self.pos = end;
        Ok(s)
    }

    #[inline]
    pub fn read_u8(&mut self) -> Result<u8, WireError> {
        Ok(self.take(1)?[0])
    }

    #[inline]
    pub fn read_u16(&mut self) -> Result<u16, WireError> {
        Ok(u16::from_le_bytes(self.take(2)?.try_into().unwrap()))
    }

    #[inline]
    pub fn read_i32(&mut self) -> Result<i32, WireError> {
        Ok(i32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }

    #[inline]
    pub fn read_u32(&mut self) -> Result<u32, WireError> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }

    #[inline]
    pub fn read_i64(&mut self) -> Result<i64, WireError> {
        Ok(i64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }

    #[inline]
    pub fn read_f64(&mut self) -> Result<f64, WireError> {
        Ok(f64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }

    pub fn read_str(&mut self) -> Result<&'a str, WireError> {
        let len = self.read_u32()? as usize;
        let bytes = self.take(len)?;
        core::str::from_utf8(bytes).map_err(|_| WireError::InvalidUtf8)
    }

    pub fn get_bytes(&self, idx: u16) -> Result<SharedBytes, WireError> {
        self.attachments
            .bytes
            .get(idx as usize)
            .cloned()
            .ok_or(WireError::InvalidAttachment(idx))
    }

    pub fn get_handle(&self, idx: u16) -> Result<OpaqueHandleId, WireError> {
        self.attachments
            .handles
            .get(idx as usize)
            .copied()
            .ok_or(WireError::InvalidAttachment(idx))
    }
}

/// Callback interface for wrapping/unwrapping JS class handles during wire encoding/decoding.
pub trait HandleCodec {
    fn unwrap_handle(&mut self, vm: &mut Vm, val: Value, class_name: &str)
    -> Result<OpaqueHandleId, Value>;
    fn wrap_handle(
        &mut self,
        vm: &mut Vm,
        handle: OpaqueHandleId,
        class_name: &str,
    ) -> Result<Value, Value>;
}

/// Copy a JS `ArrayBuffer` / `TypedArray` / `DataView` into an immutable `SharedBytes` snapshot.
pub fn js_buffer_to_shared_bytes(vm: &mut Vm, val: Value) -> Result<SharedBytes, Value> {
    let Some(ptr) = val.as_ptr().filter(|_| val.is_object()) else {
        return Err(vm.make_type_error("expected ArrayBuffer or ArrayBufferView"));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    let bytes: Vec<u8> = match hdr.kind() {
        Some(CellKind::ArrayBuffer) => {
            let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
            let copied = unsafe {
                vm.heap.ept.resolve_subslice(
                    ab.ept_handle,
                    ibex_heap::EPT_KIND_BUFFER,
                    0,
                    ab.header.extra as usize,
                )
            }
            .map(|s| s.to_vec());
            copied.ok_or_else(|| vm.make_type_error("detached ArrayBuffer"))?
        }
        Some(CellKind::TypedArray) => {
            let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
            if is_typed_array_detached(vm, ta) {
                return Err(vm.make_type_error("detached TypedArray"));
            }
            let copied = unsafe {
                vm.heap.ept.resolve_subslice(
                    ta.ept_handle,
                    ibex_heap::EPT_KIND_BUFFER,
                    ta.byte_offset as usize,
                    ta.byte_len as usize,
                )
            }
            .map(|s| s.to_vec());
            copied.ok_or_else(|| vm.make_type_error("detached TypedArray"))?
        }
        Some(CellKind::Object) => {
            if let Some((ab_ptr, off, len)) = try_dataview_parts(vm, val) {
                let ab = unsafe { &*(vm.heap.ptr_to_raw(ab_ptr) as *const ArrayBufferCell) };
                let ab_len = ab.header.extra as usize;
                if !vm.heap.ept.is_live(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER) {
                    return Err(vm.make_type_error("detached DataView"));
                }
                if off.checked_add(len).is_none_or(|end| end > ab_len) {
                    return Err(vm.make_range_error("DataView out of bounds"));
                }
                let copied = unsafe {
                    vm.heap
                        .ept
                        .resolve_subslice(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER, off, len)
                }
                .map(|s| s.to_vec());
                copied.ok_or_else(|| vm.make_type_error("detached DataView"))?
            } else {
                return Err(vm.make_type_error("expected ArrayBuffer or ArrayBufferView"));
            }
        }
        _ => return Err(vm.make_type_error("expected ArrayBuffer or ArrayBufferView")),
    };
    Ok(SharedBytes::from_vec(bytes))
}

fn wire_err_to_js(vm: &mut Vm, e: WireError) -> Value {
    match e {
        WireError::BudgetExceeded(m) => vm.make_range_error(&format!("wire budget exceeded: {m}")),
        other => vm.make_type_error(&other.to_string()),
    }
}

/// Encode a single JS `Value` into `writer` according to its schema [`NativeType`].
pub fn encode_js_value(
    vm: &mut Vm,
    schema: &NativeModuleSchema,
    ty: &NativeType,
    val: Value,
    writer: &mut WireWriter,
    handles: &mut dyn HandleCodec,
    depth: usize,
) -> Result<(), Value> {
    if depth > DEFAULT_WIRE_MAX_DEPTH {
        return Err(vm.make_range_error("native wire encoding exceeded max depth"));
    }
    match ty {
        NativeType::Unit => Ok(()),
        NativeType::Bool => {
            let b = unsafe { value_to_bool(vm.heap.cage_base(), val) };
            writer.write_u8(u8::from(b)).map_err(|e| wire_err_to_js(vm, e))
        }
        NativeType::I32 => {
            let n = to_number(vm, val)?;
            writer.write_i32(n as i32).map_err(|e| wire_err_to_js(vm, e))
        }
        NativeType::I64 => {
            let n = to_number(vm, val)?;
            writer.write_i64(n as i64).map_err(|e| wire_err_to_js(vm, e))
        }
        NativeType::F64 => {
            let n = to_number(vm, val)?;
            writer.write_f64(n).map_err(|e| wire_err_to_js(vm, e))
        }
        NativeType::String => {
            let s = to_string_val(vm, val)?;
            writer.write_str(&s).map_err(|e| wire_err_to_js(vm, e))
        }
        NativeType::Bytes => {
            let sb = js_buffer_to_shared_bytes(vm, val)?;
            let idx = writer.push_bytes(sb).map_err(|e| wire_err_to_js(vm, e))?;
            writer.write_u16(idx).map_err(|e| wire_err_to_js(vm, e))
        }
        NativeType::Slab | NativeType::Frame => {
            Err(vm.make_type_error("Slab/Frame JS inputs require explicit seam handle"))
        }
        NativeType::Handle(cls) => {
            let h = handles.unwrap_handle(vm, val, cls)?;
            let idx = writer.push_handle(h).map_err(|e| wire_err_to_js(vm, e))?;
            writer.write_u16(idx).map_err(|e| wire_err_to_js(vm, e))
        }
        NativeType::Enum(en) => {
            let s = to_string_val(vm, val)?;
            let decl = schema
                .find_enum(en)
                .ok_or_else(|| vm.make_type_error(&format!("unknown enum '{en}'")))?;
            let pos = decl
                .variants
                .iter()
                .position(|v| v == &s)
                .ok_or_else(|| vm.make_type_error(&format!("invalid variant '{s}' for enum '{en}'")))?;
            writer.write_u16(pos as u16).map_err(|e| wire_err_to_js(vm, e))
        }
        NativeType::Record(rn) => {
            if !val.is_object() {
                return Err(vm.make_type_error(&format!("expected object for record '{rn}'")));
            }
            let decl = schema
                .find_record(rn)
                .ok_or_else(|| vm.make_type_error(&format!("unknown record '{rn}'")))?;
            let saved = vm.push_root(val);
            for field in &decl.fields {
                let atom = vm.roots.atoms.intern(&field.name);
                let fv = get_prop_result(vm, vm.root_at(saved), atom, None)
                    .inspect_err(|_| vm.pop_roots(saved))?;
                encode_js_value(vm, schema, &field.ty, fv, writer, handles, depth + 1)
                    .inspect_err(|_| vm.pop_roots(saved))?;
            }
            vm.pop_roots(saved);
            Ok(())
        }
        NativeType::Option(inner) => {
            if val.is_undefined() || val.is_null() {
                writer.write_u8(0).map_err(|e| wire_err_to_js(vm, e))
            } else {
                writer.write_u8(1).map_err(|e| wire_err_to_js(vm, e))?;
                encode_js_value(vm, schema, inner, val, writer, handles, depth + 1)
            }
        }
        NativeType::Array(inner) => {
            if !val.is_object() {
                return Err(vm.make_type_error("expected Array"));
            }
            let ptr = val.as_ptr().unwrap();
            let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
            if hdr.kind() != Some(CellKind::Array) {
                return Err(vm.make_type_error("expected Array"));
            }
            let saved = vm.push_root(val);
            let len = array_len(vm, ptr);
            writer
                .write_u32(len as u32)
                .map_err(|e| {
                    vm.pop_roots(saved);
                    wire_err_to_js(vm, e)
                })?;
            for i in 0..len {
                let elem = array_get(vm, vm.root_at(saved).as_ptr().unwrap(), i);
                encode_js_value(vm, schema, inner, elem, writer, handles, depth + 1)
                    .inspect_err(|_| vm.pop_roots(saved))?;
            }
            vm.pop_roots(saved);
            Ok(())
        }
        NativeType::Dynamic => encode_js_dynamic(vm, val, writer, depth),
    }
}

fn encode_js_dynamic(
    vm: &mut Vm,
    val: Value,
    writer: &mut WireWriter,
    depth: usize,
) -> Result<(), Value> {
    if depth > DEFAULT_WIRE_MAX_DEPTH {
        return Err(vm.make_range_error("dynamic wire exceeded max depth"));
    }
    if val.is_undefined() {
        return writer.write_u8(DYN_UNDEFINED).map_err(|e| wire_err_to_js(vm, e));
    }
    if val.is_null() {
        return writer.write_u8(DYN_NULL).map_err(|e| wire_err_to_js(vm, e));
    }
    if let Some(b) = val.as_bool() {
        return writer
            .write_u8(if b { DYN_TRUE } else { DYN_FALSE })
            .map_err(|e| wire_err_to_js(vm, e));
    }
    if let Some(n) = val.as_f64() {
        if n.fract() == 0.0 && n >= i32::MIN as f64 && n <= i32::MAX as f64 && !(n == 0.0 && n.is_sign_negative()) {
            writer.write_u8(DYN_I32).map_err(|e| wire_err_to_js(vm, e))?;
            return writer.write_i32(n as i32).map_err(|e| wire_err_to_js(vm, e));
        }
        writer.write_u8(DYN_F64).map_err(|e| wire_err_to_js(vm, e))?;
        return writer.write_f64(n).map_err(|e| wire_err_to_js(vm, e));
    }
    if val.is_string() {
        let s = to_string_val(vm, val)?;
        writer.write_u8(DYN_UTF8).map_err(|e| wire_err_to_js(vm, e))?;
        return writer.write_str(&s).map_err(|e| wire_err_to_js(vm, e));
    }
    if val.is_object() {
        let ptr = val.as_ptr().unwrap();
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::ArrayBuffer | CellKind::TypedArray) => {
                let sb = js_buffer_to_shared_bytes(vm, val)?;
                let idx = writer.push_bytes(sb).map_err(|e| wire_err_to_js(vm, e))?;
                writer.write_u8(DYN_BYTES_REF).map_err(|e| wire_err_to_js(vm, e))?;
                return writer.write_u16(idx).map_err(|e| wire_err_to_js(vm, e));
            }
            Some(CellKind::Array) => {
                let saved = vm.push_root(val);
                let len = array_len(vm, ptr);
                writer.write_u8(DYN_ARRAY).map_err(|e| { vm.pop_roots(saved); wire_err_to_js(vm, e) })?;
                writer.write_u32(len as u32).map_err(|e| { vm.pop_roots(saved); wire_err_to_js(vm, e) })?;
                for i in 0..len {
                    let elem = array_get(vm, vm.root_at(saved).as_ptr().unwrap(), i);
                    encode_js_dynamic(vm, elem, writer, depth + 1).inspect_err(|_| vm.pop_roots(saved))?;
                }
                vm.pop_roots(saved);
                return Ok(());
            }
            _ => {
                let saved = vm.push_root(val);
                let keys =
                    ibex_vm::descriptor::collect_own_property_names(vm, vm.root_at(saved));
                writer.write_u8(DYN_OBJECT).map_err(|e| { vm.pop_roots(saved); wire_err_to_js(vm, e) })?;
                writer.write_u32(keys.len() as u32).map_err(|e| { vm.pop_roots(saved); wire_err_to_js(vm, e) })?;
                for key in keys {
                    let atom = key.to_atom(&mut vm.roots.atoms);
                    let kname = vm.roots.atoms.get_str(atom).to_owned();
                    writer.write_str(&kname).map_err(|e| { vm.pop_roots(saved); wire_err_to_js(vm, e) })?;
                    let fv = get_prop_result(vm, vm.root_at(saved), atom, None)
                        .inspect_err(|_| vm.pop_roots(saved))?;
                    encode_js_dynamic(vm, fv, writer, depth + 1).inspect_err(|_| vm.pop_roots(saved))?;
                }
                vm.pop_roots(saved);
                return Ok(());
            }
        }
    }
    Err(vm.make_type_error("unsupported JS value for native Dynamic wire"))
}

/// Decode one value from `reader` directly onto the JS heap according to its schema [`NativeType`].
pub fn decode_wire_to_js(
    vm: &mut Vm,
    schema: &NativeModuleSchema,
    ty: &NativeType,
    reader: &mut WireReader<'_>,
    handles: &mut dyn HandleCodec,
    depth: usize,
) -> Result<Value, Value> {
    if depth > DEFAULT_WIRE_MAX_DEPTH {
        return Err(vm.make_range_error("native wire decoding exceeded max depth"));
    }
    match ty {
        NativeType::Unit => Ok(Value::UNDEFINED),
        NativeType::Bool => Ok(Value::from_bool(
            reader.read_u8().map_err(|e| wire_err_to_js(vm, e))? != 0,
        )),
        NativeType::I32 => Ok(Value::from_f64(
            reader.read_i32().map_err(|e| wire_err_to_js(vm, e))? as f64,
        )),
        NativeType::I64 => Ok(Value::from_f64(
            reader.read_i64().map_err(|e| wire_err_to_js(vm, e))? as f64,
        )),
        NativeType::F64 => Ok(Value::from_f64(
            reader.read_f64().map_err(|e| wire_err_to_js(vm, e))?,
        )),
        NativeType::String => {
            let s = reader.read_str().map_err(|e| wire_err_to_js(vm, e))?;
            let sp = vm.alloc_str(s).map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(sp))
        }
        NativeType::Bytes => {
            let idx = reader.read_u16().map_err(|e| wire_err_to_js(vm, e))?;
            let sb = reader.get_bytes(idx).map_err(|e| wire_err_to_js(vm, e))?;
            let bytes = sb.as_slice().to_vec();
            let len = bytes.len();
            let mut scope = vm.root_scope();
            let ab = alloc_array_buffer_from_box(scope.vm(), bytes.into_boxed_slice())
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            let h_ab = scope.root(Value::from_object(ab));
            let ab_ptr = scope.get_ptr(h_ab);
            let ta = alloc_typed_array_view(scope.vm(), TypedArrayKind::Uint8, ab_ptr, 0, len)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            Ok(Value::from_object(ta))
        }
        NativeType::Slab => {
            let idx = reader.read_u16().map_err(|e| wire_err_to_js(vm, e))?;
            let slab = reader
                .attachments
                .slabs
                .get(idx as usize)
                .cloned()
                .ok_or_else(|| wire_err_to_js(vm, WireError::InvalidAttachment(idx)))?;
            let bytes = slab.as_bytes().to_vec();
            let len = bytes.len();
            let mut scope = vm.root_scope();
            let ab = alloc_array_buffer_from_box(scope.vm(), bytes.into_boxed_slice())
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            let h_ab = scope.root(Value::from_object(ab));
            let ab_ptr = scope.get_ptr(h_ab);
            let ta = alloc_typed_array_view(scope.vm(), TypedArrayKind::Uint8, ab_ptr, 0, len)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            Ok(Value::from_object(ta))
        }
        NativeType::Frame => {
            let idx = reader.read_u16().map_err(|e| wire_err_to_js(vm, e))?;
            let frame = reader
                .attachments
                .frames
                .get(idx as usize)
                .cloned()
                .ok_or_else(|| wire_err_to_js(vm, WireError::InvalidAttachment(idx)))?;
            let kind = frame.kind();
            let used = frame.used_elems();
            let bytes = frame.as_bytes().to_vec();
            let mut scope = vm.root_scope();
            let ab = alloc_array_buffer_from_box(scope.vm(), bytes.into_boxed_slice())
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            let h_ab = scope.root(Value::from_object(ab));
            let ab_ptr = scope.get_ptr(h_ab);
            let ta = alloc_typed_array_view(scope.vm(), kind, ab_ptr, 0, used)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            Ok(Value::from_object(ta))
        }
        NativeType::Handle(cls) => {
            let idx = reader.read_u16().map_err(|e| wire_err_to_js(vm, e))?;
            let h = reader.get_handle(idx).map_err(|e| wire_err_to_js(vm, e))?;
            handles.wrap_handle(vm, h, cls)
        }
        NativeType::Enum(en) => {
            let disc = reader.read_u16().map_err(|e| wire_err_to_js(vm, e))? as usize;
            let decl = schema
                .find_enum(en)
                .ok_or_else(|| vm.make_type_error(&format!("unknown enum '{en}'")))?;
            let var = decl
                .variants
                .get(disc)
                .ok_or_else(|| vm.make_type_error(&format!("invalid enum discriminant {disc}")))?;
            let sp = vm.alloc_str(var).map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(sp))
        }
        NativeType::Record(rn) => {
            let decl = schema
                .find_record(rn)
                .ok_or_else(|| vm.make_type_error(&format!("unknown record '{rn}'")))?;
            let op = vm.roots.intrinsics.object_proto;
            let obj = alloc_object_with_proto(vm, op, decl.fields.len().min(64) as u16)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let saved = vm.push_root(Value::from_object(obj));
            for field in &decl.fields {
                let fv = decode_wire_to_js(vm, schema, &field.ty, reader, handles, depth + 1)
                    .inspect_err(|_| vm.pop_roots(saved))?;
                let r_fv = vm.push_root(fv);
                let atom = vm.roots.atoms.intern(&field.name);
                let obj_ptr = vm.root_at(saved).as_ptr().unwrap();
                let fv_live = vm.root_at(r_fv);
                vm.pop_roots(r_fv);
                put_own_prop_unchecked(vm, obj_ptr, atom, fv_live).map_err(|_| {
                    vm.pop_roots(saved);
                    vm.make_range_error("Out of memory")
                })?;
            }
            let out = vm.root_at(saved);
            vm.pop_roots(saved);
            Ok(out)
        }
        NativeType::Option(inner) => {
            let tag = reader.read_u8().map_err(|e| wire_err_to_js(vm, e))?;
            if tag == 0 {
                Ok(Value::UNDEFINED)
            } else {
                decode_wire_to_js(vm, schema, inner, reader, handles, depth + 1)
            }
        }
        NativeType::Array(inner) => {
            let len = reader.read_u32().map_err(|e| wire_err_to_js(vm, e))? as usize;
            let arr = alloc_array(vm, len.min(1024), ElementsKind::PackedValues)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let saved = vm.push_root(Value::from_object(arr));
            for _ in 0..len {
                let ev = decode_wire_to_js(vm, schema, inner, reader, handles, depth + 1)
                    .inspect_err(|_| vm.pop_roots(saved))?;
                let arr_ptr = vm.root_at(saved).as_ptr().unwrap();
                array_push(vm, arr_ptr, ev).map_err(|_| {
                    vm.pop_roots(saved);
                    vm.make_range_error("Out of memory")
                })?;
            }
            let out = vm.root_at(saved);
            vm.pop_roots(saved);
            Ok(out)
        }
        NativeType::Dynamic => decode_dynamic_to_js(vm, reader, depth),
    }
}

fn decode_dynamic_to_js(
    vm: &mut Vm,
    reader: &mut WireReader<'_>,
    depth: usize,
) -> Result<Value, Value> {
    if depth > DEFAULT_WIRE_MAX_DEPTH {
        return Err(vm.make_range_error("dynamic wire exceeded max depth"));
    }
    let tag = reader.read_u8().map_err(|e| wire_err_to_js(vm, e))?;
    match tag {
        DYN_UNDEFINED => Ok(Value::UNDEFINED),
        DYN_NULL => Ok(Value::NULL),
        DYN_FALSE => Ok(Value::FALSE),
        DYN_TRUE => Ok(Value::TRUE),
        DYN_I32 => Ok(Value::from_f64(
            reader.read_i32().map_err(|e| wire_err_to_js(vm, e))? as f64,
        )),
        DYN_F64 => Ok(Value::from_f64(
            reader.read_f64().map_err(|e| wire_err_to_js(vm, e))?,
        )),
        DYN_UTF8 => {
            let s = reader.read_str().map_err(|e| wire_err_to_js(vm, e))?;
            let sp = vm.alloc_str(s).map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(sp))
        }
        DYN_BYTES_REF => {
            let idx = reader.read_u16().map_err(|e| wire_err_to_js(vm, e))?;
            let sb = reader.get_bytes(idx).map_err(|e| wire_err_to_js(vm, e))?;
            let bytes = sb.as_slice().to_vec();
            let len = bytes.len();
            let mut scope = vm.root_scope();
            let ab = alloc_array_buffer_from_box(scope.vm(), bytes.into_boxed_slice())
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            let h_ab = scope.root(Value::from_object(ab));
            let ab_ptr = scope.get_ptr(h_ab);
            let ta = alloc_typed_array_view(scope.vm(), TypedArrayKind::Uint8, ab_ptr, 0, len)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            Ok(Value::from_object(ta))
        }
        DYN_ARRAY => {
            let len = reader.read_u32().map_err(|e| wire_err_to_js(vm, e))? as usize;
            let arr = alloc_array(vm, len.min(1024), ElementsKind::PackedValues)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let saved = vm.push_root(Value::from_object(arr));
            for _ in 0..len {
                let ev = decode_dynamic_to_js(vm, reader, depth + 1)
                    .inspect_err(|_| vm.pop_roots(saved))?;
                let ptr = vm.root_at(saved).as_ptr().unwrap();
                array_push(vm, ptr, ev).map_err(|_| {
                    vm.pop_roots(saved);
                    vm.make_range_error("Out of memory")
                })?;
            }
            let out = vm.root_at(saved);
            vm.pop_roots(saved);
            Ok(out)
        }
        DYN_OBJECT => {
            let len = reader.read_u32().map_err(|e| wire_err_to_js(vm, e))? as usize;
            let op = vm.roots.intrinsics.object_proto;
            let obj = alloc_object_with_proto(vm, op, len.min(64) as u16)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let saved = vm.push_root(Value::from_object(obj));
            for _ in 0..len {
                let k = reader.read_str().map_err(|e| { vm.pop_roots(saved); wire_err_to_js(vm, e) })?.to_owned();
                let v = decode_dynamic_to_js(vm, reader, depth + 1)
                    .inspect_err(|_| vm.pop_roots(saved))?;
                let r_v = vm.push_root(v);
                let atom = vm.roots.atoms.intern(&k);
                let ptr = vm.root_at(saved).as_ptr().unwrap();
                let v_live = vm.root_at(r_v);
                vm.pop_roots(r_v);
                put_own_prop_unchecked(vm, ptr, atom, v_live).map_err(|_| {
                    vm.pop_roots(saved);
                    vm.make_range_error("Out of memory")
                })?;
            }
            let out = vm.root_at(saved);
            vm.pop_roots(saved);
            Ok(out)
        }
        other => Err(wire_err_to_js(vm, WireError::InvalidTag(other))),
    }
}

#[allow(dead_code)]
fn _ptr_anchor(_: HeapPtr32) {}
