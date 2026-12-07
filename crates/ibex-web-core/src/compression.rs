//! Opt-in WHATWG Compression Streams (`CompressionStream`, `DecompressionStream`) bridge
//! supporting incremental streaming `"gzip"`, `"deflate"`, and `"deflate-raw"` via `flate2`
//! (`rust_backend`).
//!
//! @ref LLP 0010#layer-2-spec-closed-modular-opt-in-web-core-cratesibex-web-core — opt-in Compression Streams tier

use crate::{WEB_SLOT_FETCH, def_method, run_aot_init};
use flate2::Compression;
use flate2::write::{
    DeflateDecoder, DeflateEncoder, GzDecoder, GzEncoder, ZlibDecoder, ZlibEncoder,
};
use ibex_heap::{ArrayBufferCell, CellHeader, CellKind, TypedArrayCell, TypedArrayKind};
use ibex_value::{HeapPtr32, Value};
use ibex_vm::coerce::to_string_val;
use ibex_vm::dataview::try_dataview_parts;
use ibex_vm::object::alloc_object_with_proto;
use ibex_vm::typed_array::{
    alloc_array_buffer_from_box, alloc_typed_array_view, is_typed_array_detached,
};
use ibex_vm::{Vm, VmError, register_named_external_native};
use std::collections::HashMap;
use std::io::{self, Write};
use std::sync::{Arc, Mutex};

const OP_COMP_NEW: u16 = 1;
const OP_COMP_WRITE: u16 = 2;
const OP_COMP_FINISH: u16 = 3;
const OP_COMP_ABORT: u16 = 4;
const HOST_EXT_SLOT_COMPRESSION: usize = 2;
const MAX_OPEN_CODECS: usize = 64;
const CODEC_AUX_BYTES: usize = 64 * 1024;

static WEB_COMPRESSION_IBC: &[u8] =
    include_bytes!(concat!(env!("OUT_DIR"), "/web_compression.ibc"));

struct CodecTableState {
    next_id: u64,
    codecs: HashMap<u64, StreamCodec>,
}

struct CodecTable(Mutex<CodecTableState>);

fn vm_codecs(vm: &Vm) -> Arc<CodecTable> {
    if let Some(ext) = vm.abort_hooks.host_ext_slot(HOST_EXT_SLOT_COMPRESSION)
        && let Ok(tbl) = ext.downcast::<CodecTable>()
    {
        return tbl;
    }
    let tbl = Arc::new(CodecTable(Mutex::new(CodecTableState {
        next_id: 1,
        codecs: HashMap::new(),
    })));
    vm.abort_hooks.set_host_ext_slot(
        HOST_EXT_SLOT_COMPRESSION,
        Some(Arc::clone(&tbl) as Arc<dyn std::any::Any + Send + Sync>),
    );
    tbl
}

fn comp_mod_id(vm: &mut Vm) -> u16 {
    register_named_external_native(vm, "ibex-web-core/compression", dispatch)
}

/// Heap-bounded output sink for `flate2` encoders/decoders so decompression bombs abort inside
/// `write()` before exceeding the VM's remaining `max_heap_bytes` budget.
///
/// @ref LLP 0016.001#21-fuel-bounded-interruptible-web-core-natives-cratesibex-web-coresrc — BoundedWriter zip-bomb guard
struct BoundedVecWriter {
    buf: Vec<u8>,
    limit: usize,
}

impl BoundedVecWriter {
    fn new(limit: usize) -> Self {
        Self {
            buf: Vec::new(),
            limit,
        }
    }

    fn set_limit(&mut self, limit: usize) {
        self.limit = limit;
    }

    fn take_buf(&mut self) -> Vec<u8> {
        std::mem::take(&mut self.buf)
    }

    fn into_buf(self) -> Vec<u8> {
        self.buf
    }
}

impl Write for BoundedVecWriter {
    fn write(&mut self, data: &[u8]) -> io::Result<usize> {
        if self.buf.len().saturating_add(data.len()) > self.limit {
            return Err(io::Error::new(
                io::ErrorKind::OutOfMemory,
                "compression output exceeds heap limit",
            ));
        }
        self.buf.extend_from_slice(data);
        Ok(data.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

enum StreamCodec {
    GzEnc(GzEncoder<BoundedVecWriter>),
    ZlibEnc(ZlibEncoder<BoundedVecWriter>),
    RawEnc(DeflateEncoder<BoundedVecWriter>),
    GzDec(GzDecoder<BoundedVecWriter>),
    ZlibDec(ZlibDecoder<BoundedVecWriter>),
    RawDec(DeflateDecoder<BoundedVecWriter>),
}

impl StreamCodec {
    fn new(is_compress: bool, format: &str, limit: usize) -> Option<Self> {
        let lvl = Compression::default();
        let sink = BoundedVecWriter::new(limit);
        match (is_compress, format) {
            (true, "gzip") => Some(Self::GzEnc(GzEncoder::new(sink, lvl))),
            (true, "deflate") => Some(Self::ZlibEnc(ZlibEncoder::new(sink, lvl))),
            (true, "deflate-raw") => Some(Self::RawEnc(DeflateEncoder::new(sink, lvl))),
            (false, "gzip") => Some(Self::GzDec(GzDecoder::new(sink))),
            (false, "deflate") => Some(Self::ZlibDec(ZlibDecoder::new(sink))),
            (false, "deflate-raw") => Some(Self::RawDec(DeflateDecoder::new(sink))),
            _ => None,
        }
    }

    fn writer_mut(&mut self) -> &mut BoundedVecWriter {
        match self {
            Self::GzEnc(w) => w.get_mut(),
            Self::ZlibEnc(w) => w.get_mut(),
            Self::RawEnc(w) => w.get_mut(),
            Self::GzDec(w) => w.get_mut(),
            Self::ZlibDec(w) => w.get_mut(),
            Self::RawDec(w) => w.get_mut(),
        }
    }

    fn write_slice_accum(&mut self, chunk: &[u8], limit: usize) -> io::Result<usize> {
        if chunk.is_empty() {
            return Ok(0);
        }
        let prev_len = {
            let w = self.writer_mut();
            w.set_limit(limit);
            w.buf.len()
        };
        match self {
            Self::GzEnc(w) => w.write_all(chunk)?,
            Self::ZlibEnc(w) => w.write_all(chunk)?,
            Self::RawEnc(w) => w.write_all(chunk)?,
            Self::GzDec(w) => {
                w.write_all(chunk)?;
                if w.header().is_some() {
                    w.flush()?;
                }
            }
            Self::ZlibDec(w) => {
                w.write_all(chunk)?;
                w.flush()?;
            }
            Self::RawDec(w) => {
                w.write_all(chunk)?;
                w.flush()?;
            }
        }
        Ok(self.writer_mut().buf.len().saturating_sub(prev_len))
    }

    fn take_output(&mut self) -> Vec<u8> {
        self.writer_mut().take_buf()
    }

    fn finish(mut self, limit: usize) -> io::Result<Vec<u8>> {
        match &mut self {
            Self::GzEnc(w) => w.get_mut().set_limit(limit),
            Self::ZlibEnc(w) => w.get_mut().set_limit(limit),
            Self::RawEnc(w) => w.get_mut().set_limit(limit),
            Self::GzDec(w) => w.get_mut().set_limit(limit),
            Self::ZlibDec(w) => w.get_mut().set_limit(limit),
            Self::RawDec(w) => w.get_mut().set_limit(limit),
        }
        let writer = match self {
            Self::GzEnc(w) => w.finish()?,
            Self::ZlibEnc(w) => w.finish()?,
            Self::RawEnc(w) => w.finish()?,
            Self::GzDec(w) => w.finish()?,
            Self::ZlibDec(w) => w.finish()?,
            Self::RawDec(w) => w.finish()?,
        };
        Ok(writer.into_buf())
    }
}

fn remaining_heap_budget(vm: &Vm) -> usize {
    vm.heap
        .max_heap_bytes
        .saturating_sub(vm.heap.charged_bytes())
}

fn remove_codec(vm: &mut Vm, id: u64) -> Option<StreamCodec> {
    let removed = vm_codecs(vm).0.lock().unwrap().codecs.remove(&id);
    if removed.is_some() {
        vm.abort_hooks.dec_live_resources();
        vm.heap.release_aux(CODEC_AUX_BYTES);
    }
    removed
}

fn alloc_u8_array(vm: &mut Vm, bytes: Vec<u8>) -> Result<Value, Value> {
    let len = bytes.len();
    let mut scope = vm.root_scope();
    let ab = alloc_array_buffer_from_box(scope.vm(), bytes.into_boxed_slice())
        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
    let h_ab = scope.root(Value::from_object(ab));
    let ab_ptr = scope.get_ptr(h_ab);
    let ta = alloc_typed_array_view(scope.vm(), TypedArrayKind::Uint8, ab_ptr, 0, len)
        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
    Ok(Value::from_object(ta))
}

/// Zero-copy borrow of the underlying bytes of a non-detached `TypedArray`, `ArrayBuffer`, or `DataView`.
fn borrow_buffer_bytes(vm: &Vm, val: Value) -> Result<&[u8], &'static str> {
    let ptr = val
        .as_ptr()
        .filter(|_| val.is_object())
        .ok_or("Chunk must be an ArrayBuffer or ArrayBufferView")?;
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::TypedArray) => {
            let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
            if is_typed_array_detached(vm, ta) {
                return Err("Cannot process detached ArrayBufferView");
            }
            let len = ibex_vm::typed_array::typed_array_effective_byte_len(vm, ta);
            if len == 0 {
                return Ok(&[]);
            }
            unsafe {
                vm.heap.ept.resolve_subslice(
                    ta.ept_handle,
                    ibex_heap::EPT_KIND_BUFFER,
                    ta.byte_offset as usize,
                    len,
                )
            }
            .ok_or("Cannot process detached ArrayBufferView")
        }
        Some(CellKind::ArrayBuffer) => {
            let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
            if !vm.heap.ept.is_live(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER) {
                return Err("Cannot process detached ArrayBuffer");
            }
            let len = ab.header.extra as usize;
            if len == 0 {
                return Ok(&[]);
            }
            unsafe {
                vm.heap
                    .ept
                    .resolve_subslice(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER, 0, len)
            }
            .ok_or("Cannot process detached ArrayBuffer")
        }
        Some(CellKind::Object) => {
            let (ab_ptr, off, len) = try_dataview_parts(vm, val)
                .ok_or("Chunk must be an ArrayBuffer or ArrayBufferView")?;
            let ab = unsafe { &*(vm.heap.ptr_to_raw(ab_ptr) as *const ArrayBufferCell) };
            if !vm.heap.ept.is_live(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER) {
                return Err("Cannot process detached DataView");
            }
            if off.saturating_add(len) > ab.header.extra as usize {
                return Err("DataView out of bounds");
            }
            unsafe {
                vm.heap
                    .ept
                    .resolve_subslice(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER, off, len)
            }
            .ok_or("DataView out of bounds")
        }
        _ => Err("Chunk must be an ArrayBuffer or ArrayBufferView"),
    }
}

pub(crate) fn dispatch(vm: &mut Vm, _this: Value, args: &[Value], op: u16) -> Result<Value, Value> {
    let arg = |i: usize| args.get(i).copied().unwrap_or(Value::UNDEFINED);
    match op {
        OP_COMP_NEW => {
            let is_compress = arg(0).as_bool().unwrap_or(false);
            let format = to_string_val(vm, arg(1))?;
            let limit = remaining_heap_budget(vm);
            let Some(codec) = StreamCodec::new(is_compress, &format, limit) else {
                return Err(
                    vm.make_type_error(&format!("Unsupported compression format: '{format}'"))
                );
            };
            let tbl = vm_codecs(vm);
            if tbl.0.lock().unwrap().codecs.len() >= MAX_OPEN_CODECS {
                return Err(vm.make_range_error("Too many open compression streams"));
            }
            vm.heap
                .charge_aux(CODEC_AUX_BYTES)
                .map_err(|_| vm.make_range_error("out of memory"))?;
            let id = {
                let mut st = tbl.0.lock().unwrap();
                let id = st.next_id;
                st.next_id = st.next_id.wrapping_add(1).max(1);
                st.codecs.insert(id, codec);
                id
            };
            vm.abort_hooks.inc_live_resources();
            Ok(Value::from_f64(id as f64))
        }
        OP_COMP_WRITE => {
            let id = arg(0).as_f64().unwrap_or(0.0) as u64;
            let (in_ptr, in_len) = match borrow_buffer_bytes(vm, arg(1)) {
                Ok(bytes) => (bytes.as_ptr(), bytes.len()),
                Err(m) => return Err(vm.make_type_error(m)),
            };
            if in_len == 0 {
                return alloc_u8_array(vm, Vec::new());
            }
            // Process input directly from the non-moving external buffer in bounded 16 KiB slices,
            // accumulating straight into the codec's single `BoundedVecWriter` (zero input copy,
            // zero per-slice output Vec copies, and incremental fuel/OOM metering!).
            const SLICE_BYTES: usize = 16 * 1024;
            let max_total = remaining_heap_budget(vm);
            let tbl = vm_codecs(vm);
            // SAFETY: No JS allocation or GC occurs inside this loop (`charge_runtime_fuel` and
            // `flate2` never touch the GC heap), so the external payload stays live and fixed.
            let input = unsafe { core::slice::from_raw_parts(in_ptr, in_len) };
            for slice in input.chunks(SLICE_BYTES) {
                if vm.charge_runtime_fuel((slice.len() / 16).max(1) as u64).is_err() {
                    let _ = remove_codec(vm, id);
                    return Err(Value::UNDEFINED);
                }
                let res = {
                    let mut st = tbl.0.lock().unwrap();
                    match st.codecs.get_mut(&id) {
                        Some(codec) => codec.write_slice_accum(slice, max_total),
                        None => Err(io::Error::new(
                            io::ErrorKind::BrokenPipe,
                            "stream is closed",
                        )),
                    }
                };
                match res {
                    Ok(produced) => {
                        if vm.charge_runtime_fuel((produced / 16) as u64).is_err() {
                            let _ = remove_codec(vm, id);
                            return Err(Value::UNDEFINED);
                        }
                    }
                    Err(e) if e.kind() == io::ErrorKind::OutOfMemory => {
                        let _ = remove_codec(vm, id);
                        return Err(vm.make_range_error(&format!("Compression stream error: {e}")));
                    }
                    Err(e) => {
                        let _ = remove_codec(vm, id);
                        return Err(vm.make_type_error(&format!("Compression stream error: {e}")));
                    }
                }
            }
            let out = {
                let mut st = tbl.0.lock().unwrap();
                st.codecs
                    .get_mut(&id)
                    .map(StreamCodec::take_output)
                    .unwrap_or_default()
            };
            alloc_u8_array(vm, out)
        }
        OP_COMP_FINISH => {
            let id = arg(0).as_f64().unwrap_or(0.0) as u64;
            if vm.charge_runtime_fuel(1).is_err() {
                return Err(Value::UNDEFINED);
            }
            let limit = remaining_heap_budget(vm);
            let Some(codec) = remove_codec(vm, id) else {
                return Err(vm.make_type_error("Compression stream is already closed"));
            };
            match codec.finish(limit) {
                Ok(out) => {
                    if vm.charge_runtime_fuel((out.len() / 16).max(1) as u64).is_err() {
                        return Err(Value::UNDEFINED);
                    }
                    alloc_u8_array(vm, out)
                }
                Err(e) if e.kind() == io::ErrorKind::OutOfMemory => {
                    Err(vm.make_range_error(&format!("Compression stream error: {e}")))
                }
                Err(e) => Err(vm.make_type_error(&format!("Compression stream error: {e}"))),
            }
        }
        OP_COMP_ABORT => {
            let _ = remove_codec(vm, arg(0).as_f64().unwrap_or(0.0) as u64);
            Ok(Value::UNDEFINED)
        }
        _ => Ok(Value::UNDEFINED),
    }
}

/// Install WHATWG Compression Streams (`CompressionStream`, `DecompressionStream`) onto `vm`.
///
/// Automatically ensures `web-fetch` (and its `TransformStream` dependency) is installed first.
pub fn install_compression(vm: &mut Vm) -> Result<(), VmError> {
    if vm.web_slot(WEB_SLOT_FETCH).is_undefined() {
        crate::install_web_fetch(vm)?;
    }
    let mod_id = comp_mod_id(vm);
    let bridge =
        alloc_object_with_proto(vm, HeapPtr32::NULL, 4).map_err(|_| VmError::OutOfMemory)?;
    let r_b = vm.push_root(Value::from_object(bridge));
    for (name, op) in [
        ("create", OP_COMP_NEW),
        ("write", OP_COMP_WRITE),
        ("finish", OP_COMP_FINISH),
        ("abort", OP_COMP_ABORT),
    ] {
        def_method(vm, vm.root_at(r_b).as_ptr().unwrap(), name, mod_id, op)?;
    }
    let b_live = vm.root_at(r_b);
    vm.pop_roots(r_b);

    let _ = run_aot_init(vm, WEB_COMPRESSION_IBC, b_live)?;
    vm.sync_state_from_heap();
    Ok(())
}
