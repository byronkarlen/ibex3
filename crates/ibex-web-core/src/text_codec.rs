//! WHATWG `TextEncoder`, `TextDecoder`, `atob`, and `btoa`.
//!
//! @ref LLP 0006.002#1-ota-safe-modular-linking-only-pay-for-what-you-use — opt-in ibex-web-core TextEncoder/TextDecoder/atob/btoa

use crate::dom_exception::make_dom_exception;
use crate::{def_accessor, def_method, def_val};
use ibex_heap::{ArrayBufferCell, CellHeader, CellKind, TypedArrayCell, TypedArrayKind};
use ibex_value::Value;
use ibex_vm::collections::{SYM_TO_STRING_TAG, symbol_to_prop_key};
use ibex_vm::object::{alloc_object_with_proto, get_prop_by_atom, get_prop_result, put_own_prop_unchecked};
use ibex_vm::string::{string_parts, value_to_bool};
use ibex_vm::typed_array::{alloc_typed_array, is_typed_array_detached};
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
    let a_tag = vm.roots.atoms.intern(&symbol_to_prop_key(SYM_TO_STRING_TAG));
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

fn read_js_string_utf16(vm: &mut Vm, val: Value) -> Result<Vec<u16>, Value> {
    if val.is_string() {
        let ptr = val.as_ptr().unwrap();
        let (raw, is_tb, _, _) = unsafe { string_parts(vm.heap.cage_base(), ptr) };
        if !is_tb {
            return Ok(raw.iter().map(|&b| b as u16).collect());
        }
        return Ok(raw
            .as_chunks::<2>()
            .0
            .iter()
            .map(|&c| u16::from_le_bytes(c))
            .collect());
    }
    let s = ibex_vm::coerce::to_string_val(vm, val)?;
    Ok(s.encode_utf16().collect())
}

/// Encode UTF-16 code units into UTF-8 replacing lone surrogates with U+FFFD.
fn utf16_to_utf8_bytes(units: &[u16]) -> Vec<u8> {
    let mut out = Vec::with_capacity(units.len());
    let mut i = 0;
    let mut tmp = [0u8; 4];
    while i < units.len() {
        let u = units[i];
        let ch = if (0xD800..=0xDBFF).contains(&u) {
            if i + 1 < units.len() && (0xDC00..=0xDFFF).contains(&units[i + 1]) {
                let cp = 0x10000 + (((u as u32) - 0xD800) << 10) + ((units[i + 1] as u32) - 0xDC00);
                i += 2;
                char::from_u32(cp).unwrap_or('\u{FFFD}')
            } else {
                i += 1;
                '\u{FFFD}'
            }
        } else if (0xDC00..=0xDFFF).contains(&u) {
            i += 1;
            '\u{FFFD}'
        } else {
            i += 1;
            char::from_u32(u as u32).unwrap_or('\u{FFFD}')
        };
        out.extend_from_slice(ch.encode_utf8(&mut tmp).as_bytes());
    }
    out
}

/// WHATWG UTF-8 decoder implementing maximal subpart of ill-formed subsequence replacement.
fn decode_utf8_whatwg(bytes: &[u8], fatal: bool, ignore_bom: bool) -> Result<String, ()> {
    let data = if !ignore_bom && bytes.starts_with(&[0xEF, 0xBB, 0xBF]) {
        &bytes[3..]
    } else {
        bytes
    };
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
                if fatal {
                    return Err(());
                }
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
        if ok {
            if let Some(ch) = char::from_u32(cp) {
                out.push(ch);
            } else if fatal {
                return Err(());
            } else {
                out.push('\u{FFFD}');
            }
        } else {
            if fatal {
                return Err(());
            }
            out.push('\u{FFFD}');
        }
        i += consumed;
    }
    Ok(out)
}

fn is_supported_utf8_label(label: &str) -> bool {
    let trimmed = label.trim().to_ascii_lowercase();
    matches!(
        trimmed.as_str(),
        "utf-8" | "utf8" | "unicode-1-1-utf-8" | "unicode11utf8" | "unicode20utf8" | "x-unicode20utf8"
    )
}

fn extract_buffer_source_bytes(vm: &mut Vm, val: Value) -> Result<Vec<u8>, Value> {
    if val.is_undefined() {
        return Ok(Vec::new());
    }
    let Some(ptr) = val.as_ptr().filter(|_| val.is_object()) else {
        return Err(vm.make_type_error("TextDecoder.decode expects an ArrayBuffer or ArrayBufferView"));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::ArrayBuffer) => {
            let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
            if ab.data_ptr.is_null() {
                return Err(vm.make_type_error("Cannot decode detached ArrayBuffer"));
            }
            let len = ab.header.extra as usize;
            Ok(unsafe { core::slice::from_raw_parts(ab.data_ptr, len) }.to_vec())
        }
        Some(CellKind::TypedArray) => {
            let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
            if is_typed_array_detached(vm, ta) {
                return Err(vm.make_type_error("Cannot decode detached TypedArray"));
            }
            let len = ta.byte_len as usize;
            Ok(unsafe { core::slice::from_raw_parts(ta.data_ptr, len) }.to_vec())
        }
        Some(CellKind::Object) => {
            if let Some((ab_ptr, off, len)) = ibex_vm::dataview::try_dataview_parts(vm, val) {
                let ab = unsafe { &*(vm.heap.ptr_to_raw(ab_ptr) as *const ArrayBufferCell) };
                if ab.data_ptr.is_null() {
                    return Err(vm.make_type_error("Cannot decode detached DataView"));
                }
                return Ok(unsafe { core::slice::from_raw_parts(ab.data_ptr.add(off), len) }.to_vec());
            }
            Err(vm.make_type_error("TextDecoder.decode expects an ArrayBuffer or ArrayBufferView"))
        }
        _ => Err(vm.make_type_error("TextDecoder.decode expects an ArrayBuffer or ArrayBufferView")),
    }
}

fn require_text_decoder(vm: &mut Vm, this_val: Value) -> Result<(bool, bool), Value> {
    let Some(ptr) = this_val.as_ptr().filter(|_| this_val.is_object()) else {
        return Err(vm.make_type_error("TextDecoder method called on incompatible receiver"));
    };
    let Some(a_fatal) = vm.roots.atoms.lookup(TD_FATAL_KEY) else {
        return Err(vm.make_type_error("TextDecoder method called on incompatible receiver"));
    };
    let Some(a_bom) = vm.roots.atoms.lookup(TD_IGNORE_BOM_KEY) else {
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
    let Some(a_brand) = vm.roots.atoms.lookup(TE_BRAND_KEY) else {
        return Err(vm.make_type_error("TextEncoder method called on incompatible receiver"));
    };
    if vm.shapes.lookup(hdr.extra, a_brand).is_none() {
        return Err(vm.make_type_error("TextEncoder method called on incompatible receiver"));
    }
    Ok(())
}

fn base64_encode(bytes: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
    let mut i = 0;
    while i < bytes.len() {
        let b0 = bytes[i] as u32;
        let b1 = if i + 1 < bytes.len() { bytes[i + 1] as u32 } else { 0 };
        let b2 = if i + 2 < bytes.len() { bytes[i + 2] as u32 } else { 0 };
        let triple = (b0 << 16) | (b1 << 8) | b2;
        out.push(TABLE[((triple >> 18) & 0x3F) as usize] as char);
        out.push(TABLE[((triple >> 12) & 0x3F) as usize] as char);
        if i + 1 < bytes.len() {
            out.push(TABLE[((triple >> 6) & 0x3F) as usize] as char);
        } else {
            out.push('=');
        }
        if i + 2 < bytes.len() {
            out.push(TABLE[(triple & 0x3F) as usize] as char);
        } else {
            out.push('=');
        }
        i += 3;
    }
    out
}

fn base64_decode_whatwg(units: &[u16]) -> Result<Vec<u8>, ()> {
    let mut cleaned: Vec<u8> = Vec::with_capacity(units.len());
    for &u in units {
        if u > 0x7F {
            return Err(());
        }
        let b = u as u8;
        if matches!(b, b'\t' | b'\n' | 0x0C | b'\r' | b' ') {
            continue;
        }
        cleaned.push(b);
    }
    if cleaned.len().is_multiple_of(4) {
        if cleaned.ends_with(b"==") {
            cleaned.truncate(cleaned.len() - 2);
        } else if cleaned.ends_with(b"=") {
            cleaned.truncate(cleaned.len() - 1);
        }
    }
    if cleaned.len() % 4 == 1 {
        return Err(());
    }
    let mut out = Vec::with_capacity((cleaned.len() * 3) / 4);
    let mut acc: u32 = 0;
    let mut bits: u32 = 0;
    for b in cleaned {
        let val: u32 = match b {
            b'A'..=b'Z' => (b - b'A') as u32,
            b'a'..=b'z' => (b - b'a' + 26) as u32,
            b'0'..=b'9' => (b - b'0' + 52) as u32,
            b'+' => 62,
            b'/' => 63,
            _ => return Err(()),
        };
        acc = (acc << 6) | val;
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            out.push(((acc >> bits) & 0xFF) as u8);
        }
    }
    Ok(out)
}

fn decode_utf8_streaming(bytes: &[u8], fatal: bool, stream: bool) -> Result<(String, Vec<u8>), ()> {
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
            let a_brand = vm.roots.atoms.intern(TE_BRAND_KEY);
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
                let units = read_js_string_utf16(vm, arg)?;
                utf16_to_utf8_bytes(&units)
            };
            let ta = alloc_typed_array(vm, TypedArrayKind::Uint8, bytes.len())
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            if !bytes.is_empty() {
                let dst = unsafe {
                    (*(vm.heap.ptr_to_raw(ta) as *const TypedArrayCell)).data_ptr
                };
                unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), dst, bytes.len()) };
            }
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
            let units = if vm.root_at(saved).is_undefined() {
                Vec::new()
            } else {
                read_js_string_utf16(vm, vm.root_at(saved)).inspect_err(|_| vm.pop_roots(saved))?
            };
            let dst_live = vm.root_at(r_dst).as_ptr().unwrap();
            let (dst_data, cap) = unsafe {
                let ta = &*(vm.heap.ptr_to_raw(dst_live) as *const TypedArrayCell);
                if is_typed_array_detached(vm, ta) {
                    (core::ptr::null_mut(), 0usize)
                } else {
                    (ta.data_ptr, ta.header.extra as usize)
                }
            };
            let mut read = 0usize;
            let mut written = 0usize;
            let mut tmp = [0u8; 4];
            while read < units.len() {
                let u = units[read];
                let (ch, step) = if (0xD800..=0xDBFF).contains(&u) {
                    if read + 1 < units.len() && (0xDC00..=0xDFFF).contains(&units[read + 1]) {
                        let cp = 0x10000
                            + (((u as u32) - 0xD800) << 10)
                            + ((units[read + 1] as u32) - 0xDC00);
                        (char::from_u32(cp).unwrap_or('\u{FFFD}'), 2usize)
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
            let a_f = vm.roots.atoms.intern(TD_FATAL_KEY);
            let a_b = vm.roots.atoms.intern(TD_IGNORE_BOM_KEY);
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
            let (fatal, ignore_bom) = require_text_decoder(vm, this_val)?;
            let input = args.first().copied().unwrap_or(Value::UNDEFINED);
            let opts = args.get(1).copied().unwrap_or(Value::UNDEFINED);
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
            let raw_in = extract_buffer_source_bytes(vm, vm.root_at(r_in))
                .inspect_err(|_| vm.pop_roots(saved))?;
            let a_pend = vm.roots.atoms.intern(TD_PENDING_KEY);
            let a_bom_seen = vm.roots.atoms.intern(TD_BOM_SEEN_KEY);
            let td_v = vm.root_at(saved);
            let mut combined = unpack_pending_bytes(get_prop_by_atom(vm, td_v, a_pend));
            combined.extend_from_slice(&raw_in);
            let mut bom_seen = get_prop_by_atom(vm, td_v, a_bom_seen).as_bool().unwrap_or(false);

            let (decoded, next_pending) = if !ignore_bom && !bom_seen {
                if combined.starts_with(&[0xEF, 0xBB, 0xBF]) {
                    bom_seen = true;
                    decode_utf8_streaming(&combined[3..], fatal, stream)
                } else if stream && (combined == [0xEF] || combined == [0xEF, 0xBB]) {
                    Ok((String::new(), combined))
                } else {
                    if !combined.is_empty() {
                        bom_seen = true;
                    }
                    decode_utf8_streaming(&combined, fatal, stream)
                }
            } else {
                decode_utf8_streaming(&combined, fatal, stream)
            }
            .map_err(|_| {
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
            let units = read_js_string_utf16(vm, args[0])?;
            let mut bytes = Vec::with_capacity(units.len());
            for u in units {
                if u > 0xFF {
                    return Err(make_dom_exception(
                        vm,
                        "The string to be encoded contains characters outside of the Latin1 range.",
                        "InvalidCharacterError",
                    )?);
                }
                bytes.push(u as u8);
            }
            let b64 = base64_encode(&bytes);
            let sp = vm.alloc_ascii(b64.as_bytes()).map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(sp))
        }
        OP_ATOB => {
            if args.is_empty() {
                return Err(vm.make_type_error("atob requires 1 argument"));
            }
            let units = read_js_string_utf16(vm, args[0])?;
            let bytes = match base64_decode_whatwg(&units) {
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
