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
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

const OP_COMP_NEW: u16 = 1;
const OP_COMP_WRITE: u16 = 2;
const OP_COMP_FINISH: u16 = 3;
const OP_COMP_ABORT: u16 = 4;
const HOST_EXT_SLOT_COMPRESSION: usize = 2;

static WEB_COMPRESSION_IBC: &[u8] =
    include_bytes!(concat!(env!("OUT_DIR"), "/web_compression.ibc"));
static NEXT_HANDLE_ID: AtomicU64 = AtomicU64::new(1);

struct CodecTable(Mutex<HashMap<u64, StreamCodec>>);

fn vm_codecs(vm: &Vm) -> Arc<CodecTable> {
    if let Some(ext) = vm.abort_hooks.host_ext_slot(HOST_EXT_SLOT_COMPRESSION)
        && let Ok(tbl) = ext.downcast::<CodecTable>()
    {
        return tbl;
    }
    let tbl = Arc::new(CodecTable(Mutex::new(HashMap::new())));
    vm.abort_hooks.set_host_ext_slot(
        HOST_EXT_SLOT_COMPRESSION,
        Some(Arc::clone(&tbl) as Arc<dyn std::any::Any + Send + Sync>),
    );
    tbl
}

fn comp_mod_id(vm: &mut Vm) -> u16 {
    register_named_external_native(vm, "ibex-web-core/compression", dispatch)
}

enum StreamCodec {
    GzEnc(GzEncoder<Vec<u8>>),
    ZlibEnc(ZlibEncoder<Vec<u8>>),
    RawEnc(DeflateEncoder<Vec<u8>>),
    GzDec(GzDecoder<Vec<u8>>),
    ZlibDec(ZlibDecoder<Vec<u8>>),
    RawDec(DeflateDecoder<Vec<u8>>),
}

impl StreamCodec {
    fn new(is_compress: bool, format: &str) -> Option<Self> {
        let lvl = Compression::default();
        match (is_compress, format) {
            (true, "gzip") => Some(Self::GzEnc(GzEncoder::new(Vec::new(), lvl))),
            (true, "deflate") => Some(Self::ZlibEnc(ZlibEncoder::new(Vec::new(), lvl))),
            (true, "deflate-raw") => Some(Self::RawEnc(DeflateEncoder::new(Vec::new(), lvl))),
            (false, "gzip") => Some(Self::GzDec(GzDecoder::new(Vec::new()))),
            (false, "deflate") => Some(Self::ZlibDec(ZlibDecoder::new(Vec::new()))),
            (false, "deflate-raw") => Some(Self::RawDec(DeflateDecoder::new(Vec::new()))),
            _ => None,
        }
    }

    fn write_chunk(&mut self, chunk: &[u8]) -> io::Result<Vec<u8>> {
        if chunk.is_empty() {
            return Ok(Vec::new());
        }
        match self {
            Self::GzEnc(w) => {
                w.write_all(chunk)?;
                Ok(std::mem::take(w.get_mut()))
            }
            Self::ZlibEnc(w) => {
                w.write_all(chunk)?;
                Ok(std::mem::take(w.get_mut()))
            }
            Self::RawEnc(w) => {
                w.write_all(chunk)?;
                Ok(std::mem::take(w.get_mut()))
            }
            Self::GzDec(w) => {
                w.write_all(chunk)?;
                if w.header().is_some() {
                    w.flush()?;
                }
                Ok(std::mem::take(w.get_mut()))
            }
            Self::ZlibDec(w) => {
                w.write_all(chunk)?;
                w.flush()?;
                Ok(std::mem::take(w.get_mut()))
            }
            Self::RawDec(w) => {
                w.write_all(chunk)?;
                w.flush()?;
                Ok(std::mem::take(w.get_mut()))
            }
        }
    }

    fn finish(self) -> io::Result<Vec<u8>> {
        match self {
            Self::GzEnc(w) => w.finish(),
            Self::ZlibEnc(w) => w.finish(),
            Self::RawEnc(w) => w.finish(),
            Self::GzDec(w) => w.finish(),
            Self::ZlibDec(w) => w.finish(),
            Self::RawDec(w) => w.finish(),
        }
    }
}

fn remove_codec(vm: &Vm, id: u64) -> Option<StreamCodec> {
    let removed = vm_codecs(vm).0.lock().unwrap().remove(&id);
    if removed.is_some() {
        vm.abort_hooks.dec_live_resources();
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

fn read_buffer_bytes(vm: &Vm, val: Value) -> Result<Vec<u8>, &'static str> {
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
            if ta.byte_len == 0 || ta.data_ptr.is_null() {
                return Ok(Vec::new());
            }
            Ok(unsafe { core::slice::from_raw_parts(ta.data_ptr, ta.byte_len as usize) }.to_vec())
        }
        Some(CellKind::ArrayBuffer) => {
            let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
            if ab.data_ptr.is_null() {
                return Err("Cannot process detached ArrayBuffer");
            }
            let len = ab.header.extra as usize;
            Ok(if len == 0 {
                Vec::new()
            } else {
                unsafe { core::slice::from_raw_parts(ab.data_ptr, len) }.to_vec()
            })
        }
        Some(CellKind::Object) => {
            let (ab_ptr, off, len) = try_dataview_parts(vm, val)
                .ok_or("Chunk must be an ArrayBuffer or ArrayBufferView")?;
            let ab = unsafe { &*(vm.heap.ptr_to_raw(ab_ptr) as *const ArrayBufferCell) };
            if ab.data_ptr.is_null() {
                return Err("Cannot process detached DataView");
            }
            if off.saturating_add(len) > ab.header.extra as usize {
                return Err("DataView out of bounds");
            }
            Ok(unsafe { core::slice::from_raw_parts(ab.data_ptr.add(off), len) }.to_vec())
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
            let Some(codec) = StreamCodec::new(is_compress, &format) else {
                return Err(
                    vm.make_type_error(&format!("Unsupported compression format: '{format}'"))
                );
            };
            let id = NEXT_HANDLE_ID.fetch_add(1, Ordering::Relaxed);
            vm_codecs(vm).0.lock().unwrap().insert(id, codec);
            vm.abort_hooks.inc_live_resources();
            Ok(Value::from_f64(id as f64))
        }
        OP_COMP_WRITE => {
            let id = arg(0).as_f64().unwrap_or(0.0) as u64;
            let bytes = read_buffer_bytes(vm, arg(1)).map_err(|m| vm.make_type_error(m))?;
            let res = {
                let tbl = vm_codecs(vm);
                let mut map = tbl.0.lock().unwrap();
                match map.get_mut(&id) {
                    Some(codec) => codec.write_chunk(&bytes),
                    None => Err(io::Error::new(
                        io::ErrorKind::BrokenPipe,
                        "stream is closed",
                    )),
                }
            };
            match res {
                Ok(out) => alloc_u8_array(vm, out),
                Err(e) => {
                    let _ = remove_codec(vm, id);
                    Err(vm.make_type_error(&format!("Compression stream error: {e}")))
                }
            }
        }
        OP_COMP_FINISH => {
            let id = arg(0).as_f64().unwrap_or(0.0) as u64;
            let Some(codec) = remove_codec(vm, id) else {
                return Err(vm.make_type_error("Compression stream is already closed"));
            };
            match codec.finish() {
                Ok(out) => alloc_u8_array(vm, out),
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
