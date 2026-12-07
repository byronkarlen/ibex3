//! WHATWG `TextEncoder`, `TextDecoder`, `atob`, and `btoa`.
//!
//! @ref LLP 0006.002#1-ota-safe-modular-linking-only-pay-for-what-you-use — opt-in ibex-web-core TextEncoder/TextDecoder/atob/btoa

use crate::dom_exception::make_dom_exception;
use crate::{def_accessor, def_method, def_val};
use ibex_heap::{ArrayBufferCell, CellHeader, CellKind, TypedArrayCell, TypedArrayKind};
use ibex_value::Value;
use ibex_vm::collections::SYM_TO_STRING_TAG;
use ibex_vm::object::{alloc_object_with_proto, get_prop_by_atom, get_prop_result, put_own_prop_unchecked};
use ibex_vm::string::{string_parts, value_to_bool};
use ibex_vm::typed_array::{
    alloc_array_buffer_from_box, alloc_typed_array_view, is_typed_array_detached,
};
use std::borrow::Cow;
use ibex_vm::{Vm, VmError, alloc_external_native_fn};

pub const OP_TEXT_ENCODER_CTOR: u16 = 20;
pub const OP_TEXT_ENCODER_ENCODING: u16 = 21;
pub const OP_TEXT_ENCODER_ENCODE: u16 = 22;
pub const OP_TEXT_ENCODER_ENCODE_INTO: u16 = 23;
pub const OP_TEXT_DECODER_CTOR: u16 = 24;
pub const OP_TEXT_DECODER_ENCODING: u16 = 25;
pub const OP_TEXT_DECODER_FATAL: u16 = 26;
pub const OP_TEXT_DECODER_IGNORE_BOM: u16 = 27;
pub const OP_TEXT_DECODER_DECODE: u16 = 28;
pub const OP_ATOB: u16 = 29;
pub const OP_BTOA: u16 = 30;

const TD_FATAL_KEY: &str = "\0#td_fatal";
const TD_IGNORE_BOM_KEY: &str = "\0#td_ignore_bom";
const TD_PENDING_KEY: &str = "\0#td_pending";
const TD_BOM_SEEN_KEY: &str = "\0#td_bom_seen";
const TE_BRAND_KEY: &str = "\0#te_brand";

pub fn install_text_codec(vm: &mut Vm, mod_id: u16) -> Result<(), VmError> {
    let op = vm.roots.intrinsics.object_proto;
    let te_proto = alloc_object_with_proto(vm, op, 8).map_err(|_| VmError::OutOfMemory)?;
    let r_tep = vm.push_root(Value::from_object(te_proto));
    def_accessor(vm, vm.root_at(r_tep).as_ptr().unwrap(), "encoding", mod_id, Some(OP_TEXT_ENCODER_ENCODING), None)?;
    def_method(vm, vm.root_at(r_tep).as_ptr().unwrap(), "encode", mod_id, OP_TEXT_ENCODER_ENCODE)?;
    def_method(vm, vm.root_at(r_tep).as_ptr().unwrap(), "encodeInto", mod_id, OP_TEXT_ENCODER_ENCODE_INTO)?;
    let tag = vm.alloc_ascii(b"TextEncoder").map_err(|_| VmError::OutOfMemory)?;
    let a_tag = vm.roots.atoms.intern_symbol(SYM_TO_STRING_TAG);
    put_own_prop_unchecked(vm, vm.root_at(r_tep).as_ptr().unwrap(), a_tag, Value::from_string(tag))
        .map_err(|_| VmError::OutOfMemory)?;

    let te_ctor = alloc_external_native_fn(vm, "TextEncoder", mod_id, OP_TEXT_ENCODER_CTOR)
        .map_err(|_| VmError::OutOfMemory)?;
    let r_tec = vm.push_root(Value::from_object(te_ctor));
    let pv = vm.root_at(r_tep);
    def_val(vm, vm.root_at(r_tec).as_ptr().unwrap(), "prototype", pv)?;
    let cv = vm.root_at(r_tec);
    def_val(vm, vm.root_at(r_tep).as_ptr().unwrap(), "constructor", cv)?;
    let cv = vm.root_at(r_tec);
    def_val(vm, vm.roots.intrinsics.global_obj, "TextEncoder", cv)?;

    // TextDecoder
    let op = vm.roots.intrinsics.object_proto;
    let td_proto = alloc_object_with_proto(vm, op, 8).map_err(|_| VmError::OutOfMemory)?;
    let r_tdp = vm.push_root(Value::from_object(td_proto));
    def_accessor(vm, vm.root_at(r_tdp).as_ptr().unwrap(), "encoding", mod_id, Some(OP_TEXT_DECODER_ENCODING), None)?;
    def_accessor(vm, vm.root_at(r_tdp).as_ptr().unwrap(), "fatal", mod_id, Some(OP_TEXT_DECODER_FATAL), None)?;
    def_accessor(vm, vm.root_at(r_tdp).as_ptr().unwrap(), "ignoreBOM", mod_id, Some(OP_TEXT_DECODER_IGNORE_BOM), None)?;
    def_method(vm, vm.root_at(r_tdp).as_ptr().unwrap(), "decode", mod_id, OP_TEXT_DECODER_DECODE)?;
    let tag = vm.alloc_ascii(b"TextDecoder").map_err(|_| VmError::OutOfMemory)?;
    put_own_prop_unchecked(vm, vm.root_at(r_tdp).as_ptr().unwrap(), a_tag, Value::from_string(tag))
        .map_err(|_| VmError::OutOfMemory)?;

    let td_ctor = alloc_external_native_fn(vm, "TextDecoder", mod_id, OP_TEXT_DECODER_CTOR)
        .map_err(|_| VmError::OutOfMemory)?;
    let r_tdc = vm.push_root(Value::from_object(td_ctor));
    let pv = vm.root_at(r_tdp);
    def_val(vm, vm.root_at(r_tdc).as_ptr().unwrap(), "prototype", pv)?;
    let cv = vm.root_at(r_tdc);
    def_val(vm, vm.root_at(r_tdp).as_ptr().unwrap(), "constructor", cv)?;
    let cv = vm.root_at(r_tdc);
    def_val(vm, vm.roots.intrinsics.global_obj, "TextDecoder", cv)?;

    // atob / btoa
    def_method(vm, vm.roots.intrinsics.global_obj, "atob", mod_id, OP_ATOB)?;
    def_method(vm, vm.roots.intrinsics.global_obj, "btoa", mod_id, OP_BTOA)?;

    vm.pop_roots(r_tep);
    Ok(())
}

/// Encode a JS string directly into UTF-8 bytes without an intermediate `Vec<u16>`.
fn encode_js_string_utf8(vm: &mut Vm, val: Value) -> Result<Vec<u8>, Value> {
    if val.is_string() {
        let ptr = val.as_ptr().unwrap();
        let (raw, is_tb, _, _) = unsafe { string_parts(&vm.heap, ptr) };
        if !is_tb {
            if raw.is_ascii() {
                return Ok(raw.to_vec());
            }
            let mut out = Vec::with_capacity(raw.len() + (raw.len() >> 2));
            for &b in raw {
                if b < 0x80 {
                    out.push(b);
                } else {
                    out.push(0xC0 | (b >> 6));
                    out.push(0x80 | (b & 0x3F));
                }
            }
            return Ok(out);
        }
        let chunks = raw.as_chunks::<2>().0;
        let mut out = Vec::with_capacity(chunks.len() + (chunks.len() >> 1));
        let mut i = 0;
        let mut tmp = [0u8; 4];
        while i < chunks.len() {
            let u = u16::from_le_bytes(chunks[i]);
            if u < 0x80 {
                out.push(u as u8);
                i += 1;
            } else if u < 0x800 {
                out.push((0xC0 | (u >> 6)) as u8);
                out.push((0x80 | (u & 0x3F)) as u8);
                i += 1;
            } else if (0xD800..=0xDBFF).contains(&u) {
                if i + 1 < chunks.len() {
                    let u2 = u16::from_le_bytes(chunks[i + 1]);
                    if (0xDC00..=0xDFFF).contains(&u2) {
                        let cp = 0x10000 + (((u as u32) - 0xD800) << 10) + ((u2 as u32) - 0xDC00);
                        out.extend_from_slice(
                            char::from_u32(cp).unwrap_or('\u{FFFD}').encode_utf8(&mut tmp).as_bytes(),
                        );
                        i += 2;
                        continue;
                    }
                }
                out.extend_from_slice(&[0xEF, 0xBF, 0xBD]);
                i += 1;
            } else if (0xDC00..=0xDFFF).contains(&u) {
                out.extend_from_slice(&[0xEF, 0xBF, 0xBD]);
                i += 1;
            } else {
                out.push((0xE0 | (u >> 12)) as u8);
                out.push((0x80 | ((u >> 6) & 0x3F)) as u8);
                out.push((0x80 | (u & 0x3F)) as u8);
                i += 1;
            }
        }
        return Ok(out);
    }
    let s = ibex_vm::coerce::to_string_val(vm, val)?;
    Ok(s.into_bytes())
}

/// WHATWG UTF-8 decoder with SIMD `std::str::from_utf8` fast-path for valid UTF-8.
pub(crate) fn decode_utf8_whatwg<'a>(
    bytes: &'a [u8],
    fatal: bool,
    ignore_bom: bool,
) -> Result<Cow<'a, str>, ()> {
    let data = if !ignore_bom && bytes.starts_with(&[0xEF, 0xBB, 0xBF]) {
        &bytes[3..]
    } else {
        bytes
    };
    if let Ok(s) = core::str::from_utf8(data) {
        return Ok(Cow::Borrowed(s));
    }
    if fatal {
        return Err(());
    }
    let mut out = String::with_capacity(data.len());
    let mut i = 0;
    while i < data.len() {
        let b0 = data[i];
        if b0 < 0x80 {
            out.push(b0 as char);
            i += 1;
            continue;
        }
        let (needed, lower, upper, mut cp) = match b0 {
            0xC2..=0xDF => (1usize, 0x80u8, 0xBFu8, (b0 & 0x1F) as u32),
            0xE0 => (2, 0xA0, 0xBF, (b0 & 0x0F) as u32),
            0xE1..=0xEC | 0xEE..=0xEF => (2, 0x80, 0xBF, (b0 & 0x0F) as u32),
            0xED => (2, 0x80, 0x9F, (b0 & 0x0F) as u32),
            0xF0 => (3, 0x90, 0xBF, (b0 & 0x07) as u32),
            0xF1..=0xF3 => (3, 0x80, 0xBF, (b0 & 0x07) as u32),
            0xF4 => (3, 0x80, 0x8F, (b0 & 0x07) as u32),
            _ => {
                out.push('\u{FFFD}');
                i += 1;
                continue;
            }
        };
        let mut ok = true;
        let mut consumed = 1usize;
        for step in 0..needed {
            if i + consumed >= data.len() {
                ok = false;
                break;
            }
            let b = data[i + consumed];
            let (lo, hi) = if step == 0 { (lower, upper) } else { (0x80, 0xBF) };
            if b < lo || b > hi {
                ok = false;
                break;
            }
            cp = (cp << 6) | ((b & 0x3F) as u32);
            consumed += 1;
        }
        if ok && let Some(ch) = char::from_u32(cp) {
            out.push(ch);
        } else {
            out.push('\u{FFFD}');
        }
        i += consumed;
    }
    Ok(Cow::Owned(out))
}

fn is_supported_utf8_label(label: &str) -> bool {
    let trimmed = label.trim().to_ascii_lowercase();
    matches!(
        trimmed.as_str(),
        "utf-8" | "utf8" | "unicode-1-1-utf-8" | "unicode11utf8" | "unicode20utf8" | "x-unicode20utf8"
    )
}

fn borrow_buffer_source_bytes(vm: &Vm, val: Value) -> Result<&[u8], &'static str> {
    if val.is_undefined() {
        return Ok(&[]);
    }
    let Some(ptr) = val.as_ptr().filter(|_| val.is_object()) else {
        return Err("TextDecoder.decode expects an ArrayBuffer or ArrayBufferView");
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::ArrayBuffer) => {
            let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
            let len = ab.header.extra as usize;
            unsafe {
                vm.heap
                    .ept
                    .resolve_subslice(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER, 0, len)
            }
            .ok_or("Cannot decode detached ArrayBuffer")
        }
        Some(CellKind::TypedArray) => {
            let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
            if is_typed_array_detached(vm, ta) {
                return Err("Cannot decode detached TypedArray");
            }
            let len = ibex_vm::typed_array::typed_array_effective_byte_len(vm, ta);
            unsafe {
                vm.heap.ept.resolve_subslice(
                    ta.ept_handle,
                    ibex_heap::EPT_KIND_BUFFER,
                    ta.byte_offset as usize,
                    len,
                )
            }
            .ok_or("Cannot decode detached TypedArray")
        }
        Some(CellKind::Object) => {
            if let Some((ab_ptr, off, len)) = ibex_vm::dataview::try_dataview_parts(vm, val) {
                let ab = unsafe { &*(vm.heap.ptr_to_raw(ab_ptr) as *const ArrayBufferCell) };
                if !vm.heap.ept.is_live(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER) {
                    return Err("Cannot decode detached DataView");
                }
                return unsafe {
                    vm.heap
                        .ept
                        .resolve_subslice(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER, off, len)
                }
                .ok_or("Cannot decode detached DataView");
            }
            Err("TextDecoder.decode expects an ArrayBuffer or ArrayBufferView")
        }
        _ => Err("TextDecoder.decode expects an ArrayBuffer or ArrayBufferView"),
    }
}

/// Read `TextDecoder` internal slots `(fatal, ignore_bom, packed_pending, bom_seen)` directly
/// from the receiver's own shape (zero atom interning, zero prototype walk).
fn require_text_decoder_state(vm: &mut Vm, this_val: Value) -> Result<(bool, bool, u32, bool), Value> {
    let Some(ptr) = this_val.as_ptr().filter(|_| this_val.is_object()) else {
        return Err(vm.make_type_error("TextDecoder method called on incompatible receiver"));
    };
    let Some(a_fatal) = vm.roots.atoms.lookup_internal(TD_FATAL_KEY) else {
        return Err(vm.make_type_error("TextDecoder method called on incompatible receiver"));
    };
    let Some(a_bom) = vm.roots.atoms.lookup_internal(TD_IGNORE_BOM_KEY) else {
        return Err(vm.make_type_error("TextDecoder method called on incompatible receiver"));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) {
        return Err(vm.make_type_error("TextDecoder method called on incompatible receiver"));
    }
    let Some(d_fatal) = vm.shapes.lookup(hdr.extra, a_fatal) else {
        return Err(vm.make_type_error("TextDecoder method called on incompatible receiver"));
    };
    let fatal = ibex_vm::object::read_own_slot(vm, ptr, d_fatal.slot)
        .as_bool()
        .unwrap_or(false);
    let ignore_bom = vm
        .shapes
        .lookup(hdr.extra, a_bom)
        .and_then(|d| ibex_vm::object::read_own_slot(vm, ptr, d.slot).as_bool())
        .unwrap_or(false);
    let pending_raw = vm
        .roots
        .atoms
        .lookup_internal(TD_PENDING_KEY)
        .and_then(|a| vm.shapes.lookup(hdr.extra, a))
        .and_then(|d| ibex_vm::object::read_own_slot(vm, ptr, d.slot).as_f64())
        .unwrap_or(0.0) as u32;
    let bom_seen = vm
        .roots
        .atoms
        .lookup_internal(TD_BOM_SEEN_KEY)
        .and_then(|a| vm.shapes.lookup(hdr.extra, a))
        .and_then(|d| ibex_vm::object::read_own_slot(vm, ptr, d.slot).as_bool())
        .unwrap_or(false);
    Ok((fatal, ignore_bom, pending_raw, bom_seen))
}

fn require_text_decoder(vm: &mut Vm, this_val: Value) -> Result<(bool, bool), Value> {
    let (fatal, ignore_bom, _, _) = require_text_decoder_state(vm, this_val)?;
    Ok((fatal, ignore_bom))
}

fn require_text_encoder(vm: &mut Vm, this_val: Value) -> Result<(), Value> {
    let Some(ptr) = this_val.as_ptr().filter(|_| this_val.is_object()) else {
        return Err(vm.make_type_error("TextEncoder method called on incompatible receiver"));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) {
        return Err(vm.make_type_error("TextEncoder method called on incompatible receiver"));
    }
    let Some(a_brand) = vm.roots.atoms.lookup_internal(TE_BRAND_KEY) else {
        return Err(vm.make_type_error("TextEncoder method called on incompatible receiver"));
    };
    if vm.shapes.lookup(hdr.extra, a_brand).is_none() {
        return Err(vm.make_type_error("TextEncoder method called on incompatible receiver"));
    }
    Ok(())
}

fn base64_encode_bytes(bytes: &[u8]) -> Vec<u8> {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = Vec::with_capacity(bytes.len().div_ceil(3) * 4);
    let (chunks, rem) = bytes.as_chunks::<3>();
    for c in chunks {
        let triple = ((c[0] as u32) << 16) | ((c[1] as u32) << 8) | (c[2] as u32);
        out.push(TABLE[((triple >> 18) & 0x3F) as usize]);
        out.push(TABLE[((triple >> 12) & 0x3F) as usize]);
        out.push(TABLE[((triple >> 6) & 0x3F) as usize]);
        out.push(TABLE[(triple & 0x3F) as usize]);
    }
    if rem.len() == 1 {
        let triple = (rem[0] as u32) << 16;
        out.push(TABLE[((triple >> 18) & 0x3F) as usize]);
        out.push(TABLE[((triple >> 12) & 0x3F) as usize]);
        out.push(b'=');
        out.push(b'=');
    } else if rem.len() == 2 {
        let triple = ((rem[0] as u32) << 16) | ((rem[1] as u32) << 8);
        out.push(TABLE[((triple >> 18) & 0x3F) as usize]);
        out.push(TABLE[((triple >> 12) & 0x3F) as usize]);
        out.push(TABLE[((triple >> 6) & 0x3F) as usize]);
        out.push(b'=');
    }
    out
}

const fn build_b64_lut() -> [u8; 256] {
    let mut t = [0xFFu8; 256];
    let mut i = 0usize;
    while i < 26 {
        t[b'A' as usize + i] = i as u8;
        t[b'a' as usize + i] = (i + 26) as u8;
        i += 1;
    }
    let mut d = 0usize;
    while d < 10 {
        t[b'0' as usize + d] = (d + 52) as u8;
        d += 1;
    }
    t[b'+' as usize] = 62;
    t[b'/' as usize] = 63;
    t[b'=' as usize] = 0xFD;
    t[b'\t' as usize] = 0xFE;
    t[b'\n' as usize] = 0xFE;
    t[0x0C] = 0xFE;
    t[b'\r' as usize] = 0xFE;
    t[b' ' as usize] = 0xFE;
    t
}

static B64_LUT: [u8; 256] = build_b64_lut();

/// Single-pass WHATWG Forgiving Base64 decoder (zero intermediate whitespace-stripped buffer).
fn base64_decode_bytes(raw: &[u8]) -> Result<Vec<u8>, ()> {
    let mut out = Vec::with_capacity((raw.len() / 4) * 3 + 3);
    let mut acc: u32 = 0;
    let mut bits: u32 = 0;
    let mut data_chars: usize = 0;
    let mut pad_count: usize = 0;
    for &b in raw {
        let v = B64_LUT[b as usize];
        if v < 64 {
            if pad_count > 0 {
                return Err(());
            }
            acc = (acc << 6) | (v as u32);
            bits += 6;
            data_chars += 1;
            if bits >= 8 {
                bits -= 8;
                out.push(((acc >> bits) & 0xFF) as u8);
            }
        } else if v == 0xFE {
            continue;
        } else if v == 0xFD {
            pad_count += 1;
            if pad_count > 2 {
                return Err(());
            }
        } else {
            return Err(());
        }
    }
    let total = data_chars + pad_count;
    if (pad_count > 0 && !total.is_multiple_of(4)) || data_chars % 4 == 1 {
        return Err(());
    }
    Ok(out)
}

fn decode_utf8_streaming<'a>(
    bytes: &'a [u8],
    fatal: bool,
    stream: bool,
) -> Result<(Cow<'a, str>, Vec<u8>), ()> {
    if !stream {
        return Ok((decode_utf8_whatwg(bytes, fatal, true)?, Vec::new()));
    }
    let mut split = bytes.len();
    let max_back = bytes.len().min(3);
    for back in 1..=max_back {
        let start = bytes.len() - back;
        let b0 = bytes[start];
        if (b0 & 0xC0) == 0x80 {
            continue;
        }
        let expected = match b0 {
            0xC2..=0xDF => 2,
            0xE0..=0xEF => 3,
            0xF0..=0xF4 => 4,
            _ => 0,
        };
        if expected > back {
            let rem = &bytes[start..];
            let valid_prefix = match (rem.len(), b0) {
                (1, _) => true,
                (2, 0xE0) => (0xA0..=0xBF).contains(&rem[1]),
                (2, 0xED) => (0x80..=0x9F).contains(&rem[1]),
                (2, 0xF0) => (0x90..=0xBF).contains(&rem[1]),
                (2, 0xF4) => (0x80..=0x8F).contains(&rem[1]),
                (2, _) => (0x80..=0xBF).contains(&rem[1]),
                (3, 0xF0) => (0x90..=0xBF).contains(&rem[1]) && (0x80..=0xBF).contains(&rem[2]),
                (3, 0xF4) => (0x80..=0x8F).contains(&rem[1]) && (0x80..=0xBF).contains(&rem[2]),
                (3, _) => (0x80..=0xBF).contains(&rem[1]) && (0x80..=0xBF).contains(&rem[2]),
                _ => false,
            };
            if valid_prefix {
                split = start;
            }
        }
        break;
    }
    let decoded = decode_utf8_whatwg(&bytes[..split], fatal, true)?;
    Ok((decoded, bytes[split..].to_vec()))
}

fn pack_pending_bytes(pending: &[u8]) -> f64 {
    let mut v = (pending.len() as u32) & 0x3;
    for (i, &b) in pending.iter().take(3).enumerate() {
        v |= (b as u32) << (8 * (i + 1));
    }
    v as f64
}

fn unpack_pending_bytes(val: Value) -> Vec<u8> {
    let raw = val.as_f64().unwrap_or(0.0) as u32;
    let len = (raw & 0x3) as usize;
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        out.push(((raw >> (8 * (i + 1))) & 0xFF) as u8);
    }
    out
}

pub fn dispatch(vm: &mut Vm, this_val: Value, args: &[Value], op: u16) -> Result<Value, Value> {
    match op {
        OP_TEXT_ENCODER_CTOR => {
            let g = Value::from_object(vm.roots.intrinsics.global_obj);
            let a_te = vm.roots.atoms.intern("TextEncoder");
            let ctor = get_prop_by_atom(vm, g, a_te);
            let proto = if ctor.is_object() {
                get_prop_by_atom(vm, ctor, vm.wk.prototype)
                    .as_ptr()
                    .unwrap_or(vm.roots.intrinsics.object_proto)
            } else {
                vm.roots.intrinsics.object_proto
            };
            let obj = alloc_object_with_proto(vm, proto, 2)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let r_obj = vm.push_root(Value::from_object(obj));
            let a_brand = vm.roots.atoms.intern_internal(TE_BRAND_KEY);
            put_own_prop_unchecked(vm, vm.root_at(r_obj).as_ptr().unwrap(), a_brand, Value::TRUE)
                .map_err(|_| {
                    vm.pop_roots(r_obj);
                    vm.make_range_error("Out of memory")
                })?;
            let out = vm.root_at(r_obj);
            vm.pop_roots(r_obj);
            Ok(out)
        }
        OP_TEXT_ENCODER_ENCODING => {
            require_text_encoder(vm, this_val)?;
            let s = vm.alloc_ascii(b"utf-8").map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(s))
        }
        OP_TEXT_ENCODER_ENCODE => {
            require_text_encoder(vm, this_val)?;
            let arg = args.first().copied().unwrap_or(Value::UNDEFINED);
            let bytes = if arg.is_undefined() {
                Vec::new()
            } else {
                encode_js_string_utf8(vm, arg)?
            };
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
        OP_TEXT_ENCODER_ENCODE_INTO => {
            require_text_encoder(vm, this_val)?;
            let src_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
            let dst_arg = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            let saved = vm.push_root(src_arg);
            let r_dst = vm.push_root(dst_arg);
            let dst_ptr = dst_arg.as_ptr().filter(|_| dst_arg.is_object()).ok_or_else(|| {
                vm.pop_roots(saved);
                vm.make_type_error("TextEncoder.encodeInto destination must be a Uint8Array")
            })?;
            let hdr = unsafe { *(vm.heap.ptr_to_raw(dst_ptr) as *const CellHeader) };
            if hdr.kind() != Some(CellKind::TypedArray)
                || hdr.aux() != (TypedArrayKind::Uint8 as u16)
            {
                vm.pop_roots(saved);
                return Err(
                    vm.make_type_error("TextEncoder.encodeInto destination must be a Uint8Array")
                );
            }
            let src_live = vm.root_at(saved);
            let owned_coerced: Option<String> = if src_live.is_undefined() || src_live.is_string() {
                None
            } else {
                Some(
                    ibex_vm::coerce::to_string_val(vm, src_live)
                        .inspect_err(|_| vm.pop_roots(saved))?,
                )
            };
            let dst_live = vm.root_at(r_dst).as_ptr().unwrap();
            let (dst_data, cap) = unsafe {
                let ta = &*(vm.heap.ptr_to_raw(dst_live) as *const TypedArrayCell);
                if is_typed_array_detached(vm, ta) {
                    (core::ptr::null_mut(), 0usize)
                } else {
                    let want = ibex_vm::typed_array::typed_array_effective_byte_len(vm, ta);
                    match vm.heap.ept.resolve(ta.ept_handle, ibex_heap::EPT_KIND_BUFFER) {
                        Some((p, blen)) => {
                            let off = ta.byte_offset as usize;
                            let avail = blen.saturating_sub(off).min(want);
                            (p.add(off), avail)
                        }
                        None => (core::ptr::null_mut(), 0usize),
                    }
                }
            };
            let mut read = 0usize;
            let mut written = 0usize;
            if cap > 0 && !dst_data.is_null() {
                if let Some(ref s) = owned_coerced {
                    for ch in s.chars() {
                        let clen = ch.len_utf8();
                        if written + clen > cap {
                            break;
                        }
                        let mut tmp = [0u8; 4];
                        let enc = ch.encode_utf8(&mut tmp).as_bytes();
                        unsafe {
                            core::ptr::copy_nonoverlapping(enc.as_ptr(), dst_data.add(written), clen);
                        }
                        written += clen;
                        read += ch.len_utf16();
                    }
                } else if !vm.root_at(saved).is_undefined() {
                    let sp = vm.root_at(saved).as_ptr().unwrap();
                    let (raw, is_tb, _, _) = unsafe { string_parts(&vm.heap, sp) };
                    if !is_tb {
                        if raw.is_ascii() {
                            let n = raw.len().min(cap);
                            unsafe {
                                core::ptr::copy_nonoverlapping(raw.as_ptr(), dst_data, n);
                            }
                            read = n;
                            written = n;
                        } else {
                            for &b in raw {
                                if b < 0x80 {
                                    if written + 1 > cap {
                                        break;
                                    }
                                    unsafe { *dst_data.add(written) = b };
                                    written += 1;
                                } else {
                                    if written + 2 > cap {
                                        break;
                                    }
                                    unsafe {
                                        *dst_data.add(written) = 0xC0 | (b >> 6);
                                        *dst_data.add(written + 1) = 0x80 | (b & 0x3F);
                                    }
                                    written += 2;
                                }
                                read += 1;
                            }
                        }
                    } else {
                        let chunks = raw.as_chunks::<2>().0;
                        let mut tmp = [0u8; 4];
                        while read < chunks.len() {
                            let u = u16::from_le_bytes(chunks[read]);
                            let (ch, step) = if (0xD800..=0xDBFF).contains(&u) {
                                if read + 1 < chunks.len() {
                                    let u2 = u16::from_le_bytes(chunks[read + 1]);
                                    if (0xDC00..=0xDFFF).contains(&u2) {
                                        let cp = 0x10000
                                            + (((u as u32) - 0xD800) << 10)
                                            + ((u2 as u32) - 0xDC00);
                                        (char::from_u32(cp).unwrap_or('\u{FFFD}'), 2usize)
                                    } else {
                                        ('\u{FFFD}', 1usize)
                                    }
                                } else {
                                    ('\u{FFFD}', 1usize)
                                }
                            } else if (0xDC00..=0xDFFF).contains(&u) {
                                ('\u{FFFD}', 1usize)
                            } else {
                                (char::from_u32(u as u32).unwrap_or('\u{FFFD}'), 1usize)
                            };
                            let encoded = ch.encode_utf8(&mut tmp).as_bytes();
                            if written + encoded.len() > cap {
                                break;
                            }
                            unsafe {
                                core::ptr::copy_nonoverlapping(
                                    encoded.as_ptr(),
                                    dst_data.add(written),
                                    encoded.len(),
                                );
                            }
                            written += encoded.len();
                            read += step;
                        }
                    }
                }
            }
            let op = vm.roots.intrinsics.object_proto;
            let res = alloc_object_with_proto(vm, op, 4).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
            let r_res = vm.push_root(Value::from_object(res));
            let a_read = vm.roots.atoms.intern("read");
            let a_written = vm.roots.atoms.intern("written");
            let _ = put_own_prop_unchecked(
                vm,
                vm.root_at(r_res).as_ptr().unwrap(),
                a_read,
                Value::from_f64(read as f64),
            );
            let _ = put_own_prop_unchecked(
                vm,
                vm.root_at(r_res).as_ptr().unwrap(),
                a_written,
                Value::from_f64(written as f64),
            );
            let out = vm.root_at(r_res);
            vm.pop_roots(saved);
            Ok(out)
        }
        OP_TEXT_DECODER_CTOR => {
            let label_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
            let opts_arg = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            let saved = vm.push_root(label_arg);
            let r_opts = vm.push_root(opts_arg);
            let label = if vm.root_at(saved).is_undefined() {
                "utf-8".to_owned()
            } else {
                ibex_vm::coerce::to_string_val(vm, vm.root_at(saved))
                    .inspect_err(|_| vm.pop_roots(saved))?
            };
            if !is_supported_utf8_label(&label) {
                vm.pop_roots(saved);
                return Err(vm.make_range_error(&format!(
                    "The encoding label provided ('{label}') is invalid"
                )));
            }
            let opts = vm.root_at(r_opts);
            let (fatal, ignore_bom) = if opts.is_undefined() || opts.is_null() {
                (false, false)
            } else if opts.is_object() {
                let a_fatal = vm.roots.atoms.intern("fatal");
                let a_bom = vm.roots.atoms.intern("ignoreBOM");
                let fv = get_prop_result(vm, opts, a_fatal, None)
                    .inspect_err(|_| vm.pop_roots(saved))?;
                let f = unsafe { value_to_bool(vm.heap.cage_base(), fv) };
                let bv = get_prop_result(vm, vm.root_at(r_opts), a_bom, None)
                    .inspect_err(|_| vm.pop_roots(saved))?;
                let b = unsafe { value_to_bool(vm.heap.cage_base(), bv) };
                (f, b)
            } else {
                vm.pop_roots(saved);
                return Err(vm.make_type_error("TextDecoder options must be an object"));
            };
            let g = Value::from_object(vm.roots.intrinsics.global_obj);
            let a_td = vm.roots.atoms.intern("TextDecoder");
            let ctor = get_prop_by_atom(vm, g, a_td);
            let proto = if ctor.is_object() {
                get_prop_by_atom(vm, ctor, vm.wk.prototype)
                    .as_ptr()
                    .unwrap_or(vm.roots.intrinsics.object_proto)
            } else {
                vm.roots.intrinsics.object_proto
            };
            let obj = alloc_object_with_proto(vm, proto, 4).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
            let r_obj = vm.push_root(Value::from_object(obj));
            let a_f = vm.roots.atoms.intern_internal(TD_FATAL_KEY);
            let a_b = vm.roots.atoms.intern_internal(TD_IGNORE_BOM_KEY);
            let _ = put_own_prop_unchecked(
                vm,
                vm.root_at(r_obj).as_ptr().unwrap(),
                a_f,
                Value::from_bool(fatal),
            );
            let _ = put_own_prop_unchecked(
                vm,
                vm.root_at(r_obj).as_ptr().unwrap(),
                a_b,
                Value::from_bool(ignore_bom),
            );
            let out = vm.root_at(r_obj);
            vm.pop_roots(saved);
            Ok(out)
        }
        OP_TEXT_DECODER_ENCODING => {
            let _ = require_text_decoder(vm, this_val)?;
            let s = vm.alloc_ascii(b"utf-8").map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(s))
        }
        OP_TEXT_DECODER_FATAL => {
            let (fatal, _) = require_text_decoder(vm, this_val)?;
            Ok(Value::from_bool(fatal))
        }
        OP_TEXT_DECODER_IGNORE_BOM => {
            let (_, ignore_bom) = require_text_decoder(vm, this_val)?;
            Ok(Value::from_bool(ignore_bom))
        }
        OP_TEXT_DECODER_DECODE => {
            let (fatal, ignore_bom, pending_raw, prev_bom_seen) =
                require_text_decoder_state(vm, this_val)?;
            let input = args.first().copied().unwrap_or(Value::UNDEFINED);
            let opts = args.get(1).copied().unwrap_or(Value::UNDEFINED);

            // Fast path: non-streaming decode with clean decoder state — zero roots, zero
            // hidden-property writes, zero intermediate copies for valid UTF-8.
            if (opts.is_undefined() || opts.is_null()) && (pending_raw & 0x3) == 0 && !prev_bom_seen
            {
                enum FastDecode {
                    Borrowed(*const u8, usize, bool),
                    Owned(String),
                    TypeErr(&'static str),
                    InvalidUtf8,
                }
                let dec_fast = match borrow_buffer_source_bytes(vm, input) {
                    Ok(raw_in) => match decode_utf8_whatwg(raw_in, fatal, ignore_bom) {
                        Ok(Cow::Borrowed(s)) => FastDecode::Borrowed(s.as_ptr(), s.len(), s.is_ascii()),
                        Ok(Cow::Owned(s)) => FastDecode::Owned(s),
                        Err(()) => FastDecode::InvalidUtf8,
                    },
                    Err(msg) => FastDecode::TypeErr(msg),
                };
                return match dec_fast {
                    FastDecode::Borrowed(_, 0, _) => {
                        let sp = vm
                            .get_empty_str()
                            .map_err(|_| vm.make_range_error("Out of memory"))?;
                        Ok(Value::from_string(sp))
                    }
                    FastDecode::Borrowed(ptr, len, is_ascii) => {
                        let r_in = vm.push_root(input);
                        let sp = if is_ascii {
                            // SAFETY: `input` is rooted and external EPT buffers never move on GC.
                            let slice = unsafe { core::slice::from_raw_parts(ptr, len) };
                            vm.alloc_ascii(slice)
                        } else {
                            let slice = unsafe {
                                core::str::from_utf8_unchecked(core::slice::from_raw_parts(ptr, len))
                            };
                            vm.alloc_str(slice)
                        };
                        vm.pop_roots(r_in);
                        let sp = sp.map_err(|_| vm.make_range_error("Out of memory"))?;
                        Ok(Value::from_string(sp))
                    }
                    FastDecode::Owned(owned) => {
                        let sp = vm
                            .alloc_str(&owned)
                            .map_err(|_| vm.make_range_error("Out of memory"))?;
                        Ok(Value::from_string(sp))
                    }
                    FastDecode::TypeErr(msg) => Err(vm.make_type_error(msg)),
                    FastDecode::InvalidUtf8 => Err(vm.make_type_error(
                        "The encoded data was not valid for encoding utf-8",
                    )),
                };
            }

            let saved = vm.push_root(this_val);
            let r_in = vm.push_root(input);
            let r_opts = vm.push_root(opts);
            let stream = if opts.is_undefined() || opts.is_null() {
                false
            } else if opts.is_object() {
                let a_stream = vm.roots.atoms.intern("stream");
                let sv = get_prop_result(vm, vm.root_at(r_opts), a_stream, None)
                    .inspect_err(|_| vm.pop_roots(saved))?;
                unsafe { value_to_bool(vm.heap.cage_base(), sv) }
            } else {
                vm.pop_roots(saved);
                return Err(vm.make_type_error("TextDecoder.decode options must be an object"));
            };
            let a_pend = vm.roots.atoms.intern_internal(TD_PENDING_KEY);
            let a_bom_seen = vm.roots.atoms.intern_internal(TD_BOM_SEEN_KEY);
            let td_v = vm.root_at(saved);
            let prev_pending = unpack_pending_bytes(get_prop_by_atom(vm, td_v, a_pend));
            let mut bom_seen = get_prop_by_atom(vm, td_v, a_bom_seen).as_bool().unwrap_or(false);
            let in_val = vm.root_at(r_in);

            // Zero-copy fast path when no pending bytes exist from a prior streaming chunk.
            let decoded_res: Result<(String, Vec<u8>, bool), ()> = if prev_pending.is_empty() {
                let raw_in = match borrow_buffer_source_bytes(vm, in_val) {
                    Ok(s) => s,
                    Err(msg) => {
                        vm.pop_roots(saved);
                        return Err(vm.make_type_error(msg));
                    }
                };
                let res = if !ignore_bom && !bom_seen {
                    if raw_in.starts_with(&[0xEF, 0xBB, 0xBF]) {
                        bom_seen = true;
                        decode_utf8_streaming(&raw_in[3..], fatal, stream)
                    } else if stream && (raw_in == [0xEF] || raw_in == [0xEF, 0xBB]) {
                        Ok((Cow::Borrowed(""), raw_in.to_vec()))
                    } else {
                        if !raw_in.is_empty() {
                            bom_seen = true;
                        }
                        decode_utf8_streaming(raw_in, fatal, stream)
                    }
                } else {
                    decode_utf8_streaming(raw_in, fatal, stream)
                };
                match res {
                    Ok((Cow::Borrowed(s), next_p)) => {
                        // Allocate directly onto the JS heap from the borrowed UTF-8 slice!
                        let s_ptr = s.as_ptr();
                        let s_len = s.len();
                        let is_ascii = s.is_ascii();
                        let sp = if is_ascii {
                            // Copy from external ArrayBuffer backing store (never moves on GC!)
                            let slice = unsafe { core::slice::from_raw_parts(s_ptr, s_len) };
                            vm.alloc_ascii(slice)
                        } else {
                            let slice = unsafe {
                                core::str::from_utf8_unchecked(core::slice::from_raw_parts(s_ptr, s_len))
                            };
                            vm.alloc_str(slice)
                        }
                        .map_err(|_| {
                            vm.pop_roots(saved);
                            vm.make_range_error("Out of memory")
                        })?;
                        let r_sp = vm.push_root(Value::from_string(sp));
                        if stream || !next_p.is_empty() || bom_seen {
                            let td_ptr = vm.root_at(saved).as_ptr().unwrap();
                            let _ = put_own_prop_unchecked(
                                vm,
                                td_ptr,
                                a_pend,
                                Value::from_f64(if stream { pack_pending_bytes(&next_p) } else { 0.0 }),
                            );
                            let td_ptr = vm.root_at(saved).as_ptr().unwrap();
                            let _ = put_own_prop_unchecked(
                                vm,
                                td_ptr,
                                a_bom_seen,
                                Value::from_bool(stream && bom_seen),
                            );
                        }
                        let out = vm.root_at(r_sp);
                        vm.pop_roots(saved);
                        return Ok(out);
                    }
                    Ok((Cow::Owned(s), next_p)) => Ok((s, next_p, bom_seen)),
                    Err(()) => Err(()),
                }
            } else {
                let mut combined = prev_pending;
                match borrow_buffer_source_bytes(vm, in_val) {
                    Ok(raw_in) => combined.extend_from_slice(raw_in),
                    Err(msg) => {
                        vm.pop_roots(saved);
                        return Err(vm.make_type_error(msg));
                    }
                }
                let res = if !ignore_bom && !bom_seen {
                    if combined.starts_with(&[0xEF, 0xBB, 0xBF]) {
                        bom_seen = true;
                        decode_utf8_streaming(&combined[3..], fatal, stream)
                    } else if stream && (combined == [0xEF] || combined == [0xEF, 0xBB]) {
                        Ok((Cow::Borrowed(""), combined.clone()))
                    } else {
                        if !combined.is_empty() {
                            bom_seen = true;
                        }
                        decode_utf8_streaming(&combined, fatal, stream)
                    }
                } else {
                    decode_utf8_streaming(&combined, fatal, stream)
                };
                res.map(|(cow, next_p)| (cow.into_owned(), next_p, bom_seen))
            };

            let (decoded, next_pending, bom_seen) = decoded_res.map_err(|_| {
                let td_ptr = vm.root_at(saved).as_ptr().unwrap();
                let _ = put_own_prop_unchecked(vm, td_ptr, a_pend, Value::from_f64(0.0));
                let _ = put_own_prop_unchecked(vm, vm.root_at(saved).as_ptr().unwrap(), a_bom_seen, Value::FALSE);
                vm.pop_roots(saved);
                vm.make_type_error("The encoded data was not valid for encoding utf-8")
            })?;

            let td_ptr = vm.root_at(saved).as_ptr().unwrap();
            let _ = put_own_prop_unchecked(
                vm,
                td_ptr,
                a_pend,
                Value::from_f64(if stream { pack_pending_bytes(&next_pending) } else { 0.0 }),
            );
            let td_ptr = vm.root_at(saved).as_ptr().unwrap();
            let _ = put_own_prop_unchecked(
                vm,
                td_ptr,
                a_bom_seen,
                Value::from_bool(stream && bom_seen),
            );
            let sp = vm.alloc_str(&decoded).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
            vm.pop_roots(saved);
            Ok(Value::from_string(sp))
        }
        OP_BTOA => {
            if args.is_empty() {
                return Err(vm.make_type_error("btoa requires 1 argument"));
            }
            let b64 = if args[0].is_string() {
                let ptr = args[0].as_ptr().unwrap();
                let (raw, is_tb, _, _) = unsafe { string_parts(&vm.heap, ptr) };
                if !is_tb {
                    base64_encode_bytes(raw)
                } else {
                    let chunks = raw.as_chunks::<2>().0;
                    let mut bytes = Vec::with_capacity(chunks.len());
                    for &c in chunks {
                        let u = u16::from_le_bytes(c);
                        if u > 0xFF {
                            return Err(make_dom_exception(
                                vm,
                                "The string to be encoded contains characters outside of the Latin1 range.",
                                "InvalidCharacterError",
                            )?);
                        }
                        bytes.push(u as u8);
                    }
                    base64_encode_bytes(&bytes)
                }
            } else {
                let s = ibex_vm::coerce::to_string_val(vm, args[0])?;
                let mut bytes = Vec::with_capacity(s.len());
                for ch in s.chars() {
                    if (ch as u32) > 0xFF {
                        return Err(make_dom_exception(
                            vm,
                            "The string to be encoded contains characters outside of the Latin1 range.",
                            "InvalidCharacterError",
                        )?);
                    }
                    bytes.push(ch as u8);
                }
                base64_encode_bytes(&bytes)
            };
            let sp = vm.alloc_ascii(&b64).map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(sp))
        }
        OP_ATOB => {
            if args.is_empty() {
                return Err(vm.make_type_error("atob requires 1 argument"));
            }
            let decoded = if args[0].is_string() {
                let ptr = args[0].as_ptr().unwrap();
                let (raw, is_tb, _, _) = unsafe { string_parts(&vm.heap, ptr) };
                if !is_tb {
                    base64_decode_bytes(raw)
                } else {
                    let chunks = raw.as_chunks::<2>().0;
                    let mut tmp = Vec::with_capacity(chunks.len());
                    let mut ok = true;
                    for &c in chunks {
                        let u = u16::from_le_bytes(c);
                        if u > 0x7F {
                            ok = false;
                            break;
                        }
                        tmp.push(u as u8);
                    }
                    if ok { base64_decode_bytes(&tmp) } else { Err(()) }
                }
            } else {
                let s = ibex_vm::coerce::to_string_val(vm, args[0])?;
                if s.is_ascii() {
                    base64_decode_bytes(s.as_bytes())
                } else {
                    Err(())
                }
            };
            let bytes = match decoded {
                Ok(b) => b,
                Err(()) => {
                    return Err(make_dom_exception(
                        vm,
                        "The string to be decoded is not correctly encoded.",
                        "InvalidCharacterError",
                    )?);
                }
            };
            // Store as 1-byte Latin-1 heap string (exact code units 0x00..=0xFF)
            let sp = vm.alloc_ascii(&bytes).map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(sp))
        }
        _ => Ok(Value::UNDEFINED),
    }
}
