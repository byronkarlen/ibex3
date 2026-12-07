//! Fast & full ECMA-262 `JSON.stringify` built directly on `ibex-vm` heap objects.
//!
//! - Zero-clone flat-arena per-shape pre-escaped key cache (bypassing `SHAPE_FLAG_DICT`
//!   and `SHAPE_FLAG_HAS_ACCESSOR` shapes for strict ES2024 soundness).
//! - Prototype-validated `toJSON` fast-skip (re-checked on `proto_epoch` changes).
//! - Lazy array-index key formatting (zero `i.to_string()` allocations on fast paths).
//! - Incremental ASCII tracking to skip full-buffer rescans on ASCII output.
//!
//! @ref LLP 0008#12-targeted-rust-native-optimizations — zero-clone flat-arena JSON.stringify

use crate::json::{write_escaped_ascii, write_i64};
use crate::object::{alloc_object_with_proto, put_own_prop_unchecked};
use crate::shape::{PROP_ENUMERABLE, SHAPE_FLAG_DICT, SHAPE_FLAG_HAS_ACCESSOR};
use crate::string::{heap_string_to_rust, js_f64_to_string, string_parts};
use crate::vm::Vm;
use ibex_heap::{
    ArrayCell, CellHeader, CellKind, DoubleArrayCell, ObjectCell, SmallValueArrayCell,
};
use ibex_value::{HeapPtr32, SmallValue, Value};

pub fn json_stringify(vm: &mut Vm, val: Value) -> Result<Value, Value> {
    json_stringify_full(vm, val, Value::UNDEFINED, Value::UNDEFINED)
}

enum JsonReplacer {
    None,
    Fn(usize), // root index holding callable replacer
    AllowList(Vec<u32>),
}

#[derive(Copy, Clone)]
enum KeyArg<'a> {
    Str(&'a str),
    Index(usize),
}

#[derive(Copy, Clone)]
struct CachedProp {
    prefix_off: usize,
    prefix_len: usize,
    slot: u32,
    atom: u32,
}

#[derive(Copy, Clone)]
enum CachedShape {
    Unknown,
    Uncacheable,
    Ready {
        start: u32,
        count: u16,
        has_own_to_json: bool,
        all_ascii_keys: bool,
    },
}

struct FastStringifyCtx {
    a_to_json: u32,
    cached_proto_epoch: u32,
    obj_proto_has_to_json: bool,
    arr_proto_has_to_json: bool,
    all_ascii: bool,
    key_bytes: Vec<u8>,
    entries: Vec<CachedProp>,
    shapes: Vec<CachedShape>,
    visiting: Vec<usize>,
}

impl FastStringifyCtx {
    fn new(vm: &mut Vm, a_to_json: u32) -> Self {
        let mut ctx = Self {
            a_to_json,
            cached_proto_epoch: u32::MAX,
            obj_proto_has_to_json: true,
            arr_proto_has_to_json: true,
            all_ascii: true,
            key_bytes: Vec::with_capacity(1024),
            entries: Vec::with_capacity(128),
            shapes: vec![CachedShape::Unknown; vm.shapes.shapes.len()],
            visiting: Vec::with_capacity(16),
        };
        ctx.refresh_proto_to_json(vm);
        ctx
    }

    #[inline(always)]
    fn ensure_proto_fresh(&mut self, vm: &Vm) {
        if vm.shapes.proto_epoch != self.cached_proto_epoch {
            self.refresh_proto_to_json(vm);
        }
    }

    fn refresh_proto_to_json(&mut self, vm: &Vm) {
        self.cached_proto_epoch = vm.shapes.proto_epoch;
        self.obj_proto_has_to_json =
            proto_chain_has_prop(vm, vm.roots.intrinsics.object_proto, self.a_to_json);
        self.arr_proto_has_to_json =
            proto_chain_has_prop(vm, vm.roots.intrinsics.array_proto, self.a_to_json);
    }

    #[inline]
    fn get_or_build_shape(&mut self, vm: &Vm, shape_id: u32) -> CachedShape {
        let sid = shape_id as usize;
        if sid >= self.shapes.len() {
            self.shapes.resize(sid + 1, CachedShape::Unknown);
        }
        let existing = self.shapes[sid];
        if !matches!(existing, CachedShape::Unknown) {
            return existing;
        }
        let sh = &vm.shapes.shapes[sid];
        if (sh.flags & (SHAPE_FLAG_DICT | SHAPE_FLAG_HAS_ACCESSOR)) != 0 {
            self.shapes[sid] = CachedShape::Uncacheable;
            return CachedShape::Uncacheable;
        }
        let has_own_to_json = vm.shapes.lookup(shape_id, self.a_to_json).is_some();
        let keys = crate::descriptor::order_own_prop_keys(
            &vm.roots.atoms,
            vm.shapes.own_keys_in_order(shape_id),
        );
        let start = self.entries.len() as u32;
        let mut all_ascii_keys = true;
        for (atom, desc) in keys {
            if (desc.attrs & PROP_ENUMERABLE) == 0 {
                continue;
            }
            if vm.roots.atoms.is_hidden_atom(atom) {
                continue;
            }
            let key_str = vm.roots.atoms.get_str(atom);
            let raw = key_str.as_bytes();
            if all_ascii_keys && !crate::simd::is_ascii_simd(raw) {
                all_ascii_keys = false;
            }
            let prefix_off = self.key_bytes.len();
            write_escaped_ascii(&mut self.key_bytes, raw);
            self.key_bytes.push(b':');
            let prefix_len = self.key_bytes.len() - prefix_off;
            self.entries.push(CachedProp {
                prefix_off,
                prefix_len,
                slot: desc.slot,
                atom,
            });
        }
        let count = (self.entries.len() as u32 - start) as u16;
        let built = CachedShape::Ready {
            start,
            count,
            has_own_to_json,
            all_ascii_keys,
        };
        self.shapes[sid] = built;
        built
    }
}

fn proto_chain_has_prop(vm: &Vm, start_proto: HeapPtr32, atom: u32) -> bool {
    let mut cur = start_proto;
    let mut depth = 0usize;
    while !cur.is_null() && depth < 64 {
        let raw = vm.heap.ptr_to_raw(cur);
        let hdr = unsafe { *(raw as *const CellHeader) };
        if hdr.kind() != Some(CellKind::Object) {
            return true; // Conservative on non-ordinary prototype
        }
        if vm.shapes.lookup(hdr.extra, atom).is_some() {
            return true;
        }
        cur = unsafe { (*(raw as *const ObjectCell)).proto };
        depth += 1;
    }
    depth >= 64
}

/// Full ECMA-262 `JSON.stringify(value, replacer?, space?)` supporting `toJSON(key)`,
/// function or array `replacer`, and numeric or string `space` indentation.
pub fn json_stringify_full(
    vm: &mut Vm,
    val: Value,
    replacer: Value,
    space: Value,
) -> Result<Value, Value> {
    let saved = vm.push_root(val);
    let r_rep = vm.push_root(replacer);
    let r_space = vm.push_root(space);

    // ES2024 §25.5.2 step 4: replacer BEFORE space!
    let rep_live = vm.root_at(r_rep);
    let rep_mode = if crate::proxy::is_callable(vm, rep_live) {
        JsonReplacer::Fn(r_rep)
    } else if crate::es2024_wave2::is_array_es2024(vm, rep_live)
        .inspect_err(|_| vm.pop_roots(saved))?
    {
        let rep_live = vm.root_at(r_rep);
        let len =
            crate::array_generic::to_length(vm, rep_live).inspect_err(|_| vm.pop_roots(saved))?;
        let mut list: Vec<u32> = Vec::with_capacity((len as usize).min(256));
        for i in 0..len {
            let a_i = vm.roots.atoms.intern(&i.to_string());
            let item = crate::object::get_prop_result(vm, vm.root_at(r_rep), a_i, None)
                .inspect_err(|_| vm.pop_roots(saved))?;
            let k_str = if item.is_string() {
                Some(unsafe { heap_string_to_rust(&vm.heap, item.as_ptr().unwrap()) })
            } else if let Some(n) = item.as_f64() {
                Some(js_f64_to_string(n))
            } else if let Some(prim) = crate::es2024_ops::unbox_primitive(vm, item)
                && (prim.is_string() || prim.is_number())
            {
                Some(crate::coerce::to_string_val(vm, item).inspect_err(|_| vm.pop_roots(saved))?)
            } else {
                None
            };
            if let Some(s) = k_str {
                let atom = vm.roots.atoms.intern(&s);
                if !list.contains(&atom) {
                    list.push(atom);
                }
            }
        }
        JsonReplacer::AllowList(list)
    } else {
        JsonReplacer::None
    };

    let mut space_live = vm.root_at(r_space);
    if let Some(prim) = crate::es2024_ops::unbox_primitive(vm, space_live) {
        if prim.is_number() {
            let n =
                crate::coerce::to_number(vm, space_live).inspect_err(|_| vm.pop_roots(saved))?;
            space_live = Value::from_f64(n);
        } else if prim.is_string() {
            let s = crate::coerce::to_string_val(vm, space_live)
                .inspect_err(|_| vm.pop_roots(saved))?;
            let p = vm.alloc_str(&s).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("out of memory")
            })?;
            space_live = Value::from_string(p);
        }
    }
    let gap = if let Some(n) = space_live.as_f64() {
        let count = if n.is_nan() || n <= 0.0 {
            0usize
        } else {
            (n.trunc() as usize).min(10)
        };
        " ".repeat(count)
    } else if space_live.is_string() {
        let s = unsafe { heap_string_to_rust(&vm.heap, space_live.as_ptr().unwrap()) };
        let units: Vec<u16> = s.encode_utf16().take(10).collect();
        String::from_utf16_lossy(&units)
    } else {
        String::new()
    };

    let use_fast = matches!(rep_mode, JsonReplacer::None) && gap.is_empty();
    let val_live = vm.root_at(saved);
    if use_fast {
        let a_to_json = vm.roots.atoms.intern("toJSON");
        let mut buf = Vec::with_capacity(65_536);
        let mut ctx = FastStringifyCtx::new(vm, a_to_json);
        let ok = stringify_val_fast(vm, val_live, KeyArg::Str(""), &mut buf, &mut ctx)
            .inspect_err(|_| vm.pop_roots(saved))?;
        vm.pop_roots(saved);
        if !ok {
            return Ok(Value::UNDEFINED);
        }
        let ptr = if ctx.all_ascii || crate::string::is_all_ascii(&buf) {
            vm.alloc_ascii_owned(buf)
        } else {
            let s = String::from_utf8_lossy(&buf);
            vm.alloc_str(&s)
        }
        .map_err(|_| vm.make_range_error("out of memory"))?;
        return Ok(Value::from_string(ptr));
    }

    // General path with replacer and/or space indentation
    let op = vm.roots.intrinsics.object_proto;
    let wrapper = alloc_object_with_proto(vm, op, 2).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("out of memory")
    })?;
    let r_wrap = vm.push_root(Value::from_object(wrapper));
    let a_empty = vm.roots.atoms.intern("");
    let a_to_json = vm.roots.atoms.intern("toJSON");
    let v0 = vm.root_at(saved);
    put_own_prop_unchecked(vm, vm.root_at(r_wrap).as_ptr().unwrap(), a_empty, v0).map_err(
        |_| {
            vm.pop_roots(saved);
            vm.make_range_error("out of memory")
        },
    )?;
    let mut ctx = PrettyCtx {
        rep: rep_mode,
        gap,
        indent: String::new(),
        a_to_json,
        visiting_roots: Vec::with_capacity(16),
    };
    let mut buf = Vec::with_capacity(256);
    let v0_live = vm.root_at(saved);
    let ok = stringify_prop_general(vm, r_wrap, "", v0_live, &mut ctx, &mut buf)
        .inspect_err(|_| vm.pop_roots(saved))?;
    vm.pop_roots(saved);
    if !ok {
        return Ok(Value::UNDEFINED);
    }
    let ptr = if crate::string::is_all_ascii(&buf) {
        vm.alloc_ascii_owned(buf)
    } else {
        let s = String::from_utf8_lossy(&buf);
        vm.alloc_str(&s)
    }
    .map_err(|_| vm.make_range_error("out of memory"))?;
    Ok(Value::from_string(ptr))
}

struct PrettyCtx {
    rep: JsonReplacer,
    gap: String,
    indent: String,
    a_to_json: u32,
    visiting_roots: Vec<usize>,
}

fn apply_to_json(vm: &mut Vm, val: Value, key: KeyArg<'_>, a_to_json: u32) -> Result<Value, Value> {
    if !val.is_object() && !val.is_bigint() {
        return Ok(val);
    }
    let r_val = vm.push_root(val);
    let lookup_obj = if val.is_bigint() {
        Value::from_object(vm.roots.intrinsics.bigint_proto)
    } else {
        val
    };
    let to_json = crate::object::get_prop_result(vm, lookup_obj, a_to_json, None)
        .inspect_err(|_| vm.pop_roots(r_val))?;
    if crate::proxy::is_callable(vm, to_json) {
        let r_fn = vm.push_root(to_json);
        let key_s = match key {
            KeyArg::Str(s) => vm.alloc_str(s),
            KeyArg::Index(i) => {
                let mut tmp = Vec::with_capacity(20);
                write_i64(&mut tmp, i as i64);
                vm.alloc_ascii_fast(&tmp)
            }
        }
        .map_err(|_| {
            vm.pop_roots(r_val);
            vm.make_range_error("out of memory")
        })?;
        let recv = vm.root_at(r_val);
        let fn_live = vm.root_at(r_fn);
        let res = vm.call_value(fn_live, recv, &[Value::from_string(key_s)]);
        vm.pop_roots(r_val);
        res
    } else {
        let out = vm.root_at(r_val);
        vm.pop_roots(r_val);
        Ok(out)
    }
}

struct StackF64Fmt {
    buf: [u8; 40],
    len: usize,
}

impl core::fmt::Write for StackF64Fmt {
    #[inline]
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        let bytes = s.as_bytes();
        let n = bytes.len().min(self.buf.len() - self.len);
        self.buf[self.len..self.len + n].copy_from_slice(&bytes[..n]);
        self.len += n;
        Ok(())
    }
}

/// Zero-heap-alloc ECMA-262 `Number::toString(n, 10)` directly into an ASCII byte buffer.
#[inline]
pub(crate) fn write_js_f64(out: &mut Vec<u8>, n: f64) {
    if n.is_nan() {
        out.extend_from_slice(b"NaN");
        return;
    }
    if n == 0.0 {
        out.push(b'0');
        return;
    }
    if n.is_infinite() {
        out.extend_from_slice(if n.is_sign_positive() { b"Infinity" } else { b"-Infinity" });
        return;
    }
    let i = n as i64;
    if (i as f64) == n && i.unsigned_abs() < 1_000_000_000_000_000 {
        write_i64(out, i);
        return;
    }
    let neg = n.is_sign_negative();
    let abs = n.abs();
    let mut sf = StackF64Fmt { buf: [0u8; 40], len: 0 };
    let _ = core::fmt::write(&mut sf, format_args!("{abs:e}"));
    let sci = &sf.buf[..sf.len];
    let e_pos = sci.iter().position(|&b| b == b'e').unwrap_or(sci.len());
    let (mantissa, exp_bytes) = (&sci[..e_pos], &sci[e_pos + 1..]);
    let (exp_neg, exp_digits) = match exp_bytes.first() {
        Some(b'-') => (true, &exp_bytes[1..]),
        Some(b'+') => (false, &exp_bytes[1..]),
        _ => (false, exp_bytes),
    };
    let mut exp_abs: i32 = 0;
    for &b in exp_digits {
        exp_abs = exp_abs * 10 + (b - b'0') as i32;
    }
    let exp = if exp_neg { -exp_abs } else { exp_abs };
    let mut digits = [0u8; 24];
    let mut k = 0usize;
    for &b in mantissa {
        if b != b'.' {
            digits[k] = b;
            k += 1;
        }
    }
    let (k_i32, dec_exp) = (k as i32, exp + 1);
    if neg {
        out.push(b'-');
    }
    if k_i32 <= dec_exp && dec_exp <= 21 {
        out.extend_from_slice(&digits[..k]);
        out.resize(out.len() + (dec_exp - k_i32) as usize, b'0');
    } else if dec_exp > 0 && dec_exp <= 21 {
        let split = dec_exp as usize;
        out.extend_from_slice(&digits[..split]);
        out.push(b'.');
        out.extend_from_slice(&digits[split..k]);
    } else if dec_exp > -6 && dec_exp <= 0 {
        out.extend_from_slice(b"0.");
        out.resize(out.len() + (-dec_exp) as usize, b'0');
        out.extend_from_slice(&digits[..k]);
    } else {
        out.push(digits[0]);
        if k > 1 {
            out.push(b'.');
            out.extend_from_slice(&digits[1..k]);
        }
        out.push(b'e');
        out.push(if exp >= 0 { b'+' } else { b'-' });
        write_i64(out, exp.unsigned_abs() as i64);
    }
}

#[inline(always)]
fn write_number_fast(out: &mut Vec<u8>, n: f64) {
    if n.is_finite() {
        write_js_f64(out, n);
    } else {
        out.extend_from_slice(b"null");
    }
}

fn write_escaped_utf16(out: &mut Vec<u8>, raw: &[u8]) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    out.push(b'"');
    let chunks = raw.as_chunks::<2>().0;
    let mut i = 0;
    while i < chunks.len() {
        let u = u16::from_le_bytes(chunks[i]);
        match u {
            0x22 => out.extend_from_slice(b"\\\""),
            0x5c => out.extend_from_slice(b"\\\\"),
            0x08 => out.extend_from_slice(b"\\b"),
            0x09 => out.extend_from_slice(b"\\t"),
            0x0a => out.extend_from_slice(b"\\n"),
            0x0c => out.extend_from_slice(b"\\f"),
            0x0d => out.extend_from_slice(b"\\r"),
            0x00..=0x1f => {
                out.extend_from_slice(&[
                    b'\\',
                    b'u',
                    b'0',
                    b'0',
                    HEX[(u >> 4) as usize & 0xf],
                    HEX[u as usize & 0xf],
                ]);
            }
            0x20..=0x7f => out.push(u as u8),
            0xD800..=0xDBFF => {
                if i + 1 < chunks.len() {
                    let lo = u16::from_le_bytes(chunks[i + 1]);
                    if (0xDC00..=0xDFFF).contains(&lo) {
                        let cp = 0x10000 + (((u as u32 - 0xD800) << 10) | (lo as u32 - 0xDC00));
                        let mut buf = [0u8; 4];
                        out.extend_from_slice(char::from_u32(cp).unwrap().encode_utf8(&mut buf).as_bytes());
                        i += 2;
                        continue;
                    }
                }
                out.extend_from_slice(&[
                    b'\\',
                    b'u',
                    HEX[(u >> 12) as usize & 0xf],
                    HEX[(u >> 8) as usize & 0xf],
                    HEX[(u >> 4) as usize & 0xf],
                    HEX[u as usize & 0xf],
                ]);
            }
            0xDC00..=0xDFFF => {
                out.extend_from_slice(&[
                    b'\\',
                    b'u',
                    HEX[(u >> 12) as usize & 0xf],
                    HEX[(u >> 8) as usize & 0xf],
                    HEX[(u >> 4) as usize & 0xf],
                    HEX[u as usize & 0xf],
                ]);
            }
            _ => {
                let mut buf = [0u8; 4];
                out.extend_from_slice(char::from_u32(u as u32).unwrap().encode_utf8(&mut buf).as_bytes());
            }
        }
        i += 1;
    }
    out.push(b'"');
}

#[inline(always)]
fn write_string_fast(vm: &Vm, ptr: HeapPtr32, out: &mut Vec<u8>, all_ascii: &mut bool) {
    let (raw, is_tb, _, _) = unsafe { string_parts(&vm.heap, ptr) };
    if !is_tb {
        write_escaped_ascii(out, raw);
    } else {
        *all_ascii = false;
        write_escaped_utf16(out, raw);
    }
}

#[inline(always)]
fn read_data_slot_direct(vm: &Vm, obj_ptr: HeapPtr32, slot: u32) -> Value {
    let base = vm.heap.cage_base();
    let raw = unsafe { base.add(obj_ptr.raw() as usize) };
    let obj = unsafe { &*(raw as *const ObjectCell) };
    let icap = obj.header.meta >> 16;
    let sv = if slot < icap {
        unsafe { *(raw.add(16 + (slot as usize) * 4) as *const SmallValue) }
    } else if !obj.overflow.is_null() {
        let ov_raw = unsafe { base.add(obj.overflow.raw() as usize) };
        let ov = unsafe { &*(ov_raw as *const SmallValueArrayCell) };
        let idx = (slot - icap) as usize;
        if idx < ov.len as usize {
            unsafe { *(ov_raw.add(16 + idx * 4) as *const SmallValue) }
        } else {
            return Value::UNDEFINED;
        }
    } else {
        return Value::UNDEFINED;
    };
    if sv == SmallValue::EMPTY {
        Value::UNDEFINED
    } else {
        vm.unpack_small_value(sv)
    }
}

fn stringify_val_fast(
    vm: &mut Vm,
    val: Value,
    key: KeyArg<'_>,
    out: &mut Vec<u8>,
    ctx: &mut FastStringifyCtx,
) -> Result<bool, Value> {
    // Primitive fast paths first (zero object header reads, zero toJSON checks)
    if let Some(n) = val.as_f64() {
        write_number_fast(out, n);
        return Ok(true);
    }
    if val.is_string() {
        write_string_fast(vm, val.as_ptr().unwrap(), out, &mut ctx.all_ascii);
        return Ok(true);
    }
    if let Some(b) = val.as_bool() {
        out.extend_from_slice(if b { b"true" } else { b"false" });
        return Ok(true);
    }
    if val.is_null() {
        out.extend_from_slice(b"null");
        return Ok(true);
    }
    if val.is_undefined() || val.is_symbol() || val.is_host_cap() {
        return Ok(false);
    }
    if val.is_bigint() {
        let converted = apply_to_json(vm, val, key, ctx.a_to_json)?;
        if converted.is_bigint() {
            return Err(vm.make_type_error("Do not know how to serialize a BigInt"));
        }
        if !converted.is_object() {
            if let Some(n) = converted.as_f64() {
                write_number_fast(out, n);
                return Ok(true);
            }
            if converted.is_string() {
                write_string_fast(vm, converted.as_ptr().unwrap(), out, &mut ctx.all_ascii);
                return Ok(true);
            }
            if let Some(b) = converted.as_bool() {
                out.extend_from_slice(if b { b"true" } else { b"false" });
                return Ok(true);
            }
            if converted.is_null() {
                out.extend_from_slice(b"null");
                return Ok(true);
            }
            return Ok(false);
        }
        // Serialize returned object WITHOUT re-invoking toJSON on it!
        return stringify_object_fast(vm, converted, out, ctx);
    }

    if !val.is_object() {
        return Ok(false);
    }

    // Prototype-validated fast-skip of `apply_to_json` for plain objects and plain arrays.
    ctx.ensure_proto_fresh(vm);
    let ptr0 = val.as_ptr().unwrap();
    let raw0 = vm.heap.ptr_to_raw(ptr0);
    let hdr0 = unsafe { *(raw0 as *const CellHeader) };
    let skip_to_json = match hdr0.kind() {
        Some(CellKind::Object) => {
            let proto = unsafe { (*(raw0 as *const ObjectCell)).proto };
            if proto == vm.roots.intrinsics.object_proto && !ctx.obj_proto_has_to_json {
                matches!(
                    ctx.get_or_build_shape(vm, hdr0.extra),
                    CachedShape::Ready {
                        has_own_to_json: false,
                        ..
                    }
                )
            } else {
                false
            }
        }
        Some(CellKind::Array) => {
            let arr = unsafe { &*(raw0 as *const ArrayCell) };
            arr.proto == vm.roots.intrinsics.array_proto
                && !ctx.arr_proto_has_to_json
                && arr.props.is_null()
        }
        Some(CellKind::Closure | CellKind::NativeFn) => {
            // Functions still might have a custom toJSON, so do not skip.
            false
        }
        _ => false,
    };

    let val = if skip_to_json {
        val
    } else {
        let converted = apply_to_json(vm, val, key, ctx.a_to_json)?;
        // Re-handle primitives if `toJSON` returned a non-object value
        if !converted.is_object() {
            if let Some(n) = converted.as_f64() {
                write_number_fast(out, n);
                return Ok(true);
            }
            if converted.is_string() {
                write_string_fast(vm, converted.as_ptr().unwrap(), out, &mut ctx.all_ascii);
                return Ok(true);
            }
            if let Some(b) = converted.as_bool() {
                out.extend_from_slice(if b { b"true" } else { b"false" });
                return Ok(true);
            }
            if converted.is_null() {
                out.extend_from_slice(b"null");
                return Ok(true);
            }
            if converted.is_bigint() {
                return Err(vm.make_type_error("Do not know how to serialize a BigInt"));
            }
            return Ok(false);
        }
        converted
    };

    stringify_object_fast(vm, val, out, ctx)
}

fn stringify_object_fast(
    vm: &mut Vm,
    val: Value,
    out: &mut Vec<u8>,
    ctx: &mut FastStringifyCtx,
) -> Result<bool, Value> {
    if ctx.visiting.len() > 512 {
        return Err(vm.make_range_error("JSON.stringify: maximum nesting depth exceeded"));
    }
    if let Some(prim) = crate::es2024_ops::unbox_primitive(vm, val) {
        if prim.is_number() {
            let n = crate::coerce::to_number(vm, val)?;
            write_number_fast(out, n);
            return Ok(true);
        }
        if prim.is_string() {
            let s = crate::coerce::to_string_val(vm, val)?;
            if !crate::simd::is_ascii_simd(s.as_bytes()) {
                ctx.all_ascii = false;
            }
            write_escaped_ascii(out, s.as_bytes());
            return Ok(true);
        }
        if let Some(b) = prim.as_bool() {
            out.extend_from_slice(if b { b"true" } else { b"false" });
            return Ok(true);
        }
        if prim.is_bigint() {
            return Err(vm.make_type_error("Do not know how to serialize a BigInt"));
        }
    }

    let ptr = val.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::Array) => {
            if ctx
                .visiting
                .iter()
                .any(|&r| vm.root_at(r).as_ptr() == Some(ptr))
            {
                return Err(vm.make_type_error("Converting circular structure to JSON"));
            }
            let arr_root = vm.push_root(val);
            ctx.visiting.push(arr_root);
            out.push(b'[');
            let len = hdr.extra as usize;
            let ek = (hdr.meta >> 16) as u16;
            let has_props =
                !unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ArrayCell)).props }.is_null();
            if ek == 0 && !has_props {
                let storage = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ArrayCell)).storage };
                let base = vm.heap.cage_base();
                let da_len = unsafe {
                    (*(base.add(storage.raw() as usize) as *const DoubleArrayCell)).len as usize
                };
                let data_ptr = unsafe { base.add(storage.raw() as usize + 16) as *const f64 };
                for i in 0..len {
                    if i > 0 {
                        out.push(b',');
                    }
                    if i < da_len {
                        write_number_fast(out, unsafe { *data_ptr.add(i) });
                    } else {
                        out.extend_from_slice(b"null");
                    }
                }
            } else {
                for i in 0..len {
                    if i > 0 {
                        out.push(b',');
                    }
                    let cur_arr_val = vm.root_at(arr_root);
                    let cur_arr = cur_arr_val.as_ptr().unwrap();
                    let cur_has_props =
                        !unsafe { (*(vm.heap.ptr_to_raw(cur_arr) as *const ArrayCell)).props }
                            .is_null();
                    let elem = if cur_has_props {
                        let a_i = vm.roots.atoms.intern(&i.to_string());
                        match crate::object::get_prop_result(vm, cur_arr_val, a_i, None) {
                            Ok(v) => v,
                            Err(e) => {
                                ctx.visiting.pop();
                                vm.pop_roots(arr_root);
                                return Err(e);
                            }
                        }
                    } else {
                        read_packed_sv_elem(vm, cur_arr, i)
                    };
                    // Inline primitive elements without recursion
                    if let Some(n) = elem.as_f64() {
                        write_number_fast(out, n);
                        continue;
                    }
                    if elem.is_string() {
                        write_string_fast(vm, elem.as_ptr().unwrap(), out, &mut ctx.all_ascii);
                        continue;
                    }
                    if let Some(b) = elem.as_bool() {
                        out.extend_from_slice(if b { b"true" } else { b"false" });
                        continue;
                    }
                    if elem.is_null()
                        || elem.is_undefined()
                        || elem.is_symbol()
                        || elem.is_host_cap()
                    {
                        out.extend_from_slice(b"null");
                        continue;
                    }
                    match stringify_val_fast(vm, elem, KeyArg::Index(i), out, ctx) {
                        Ok(true) => {}
                        Ok(false) => out.extend_from_slice(b"null"),
                        Err(e) => {
                            ctx.visiting.pop();
                            vm.pop_roots(arr_root);
                            return Err(e);
                        }
                    }
                }
            }
            ctx.visiting.pop();
            vm.pop_roots(arr_root);
            out.push(b']');
            Ok(true)
        }
        Some(CellKind::Object) => {
            if ctx
                .visiting
                .iter()
                .any(|&r| vm.root_at(r).as_ptr() == Some(ptr))
            {
                return Err(vm.make_type_error("Converting circular structure to JSON"));
            }
            let obj_root = vm.push_root(val);
            ctx.visiting.push(obj_root);
            out.push(b'{');
            let shape_id = hdr.extra;
            let cached = ctx.get_or_build_shape(vm, shape_id);
            match cached {
                CachedShape::Ready {
                    start,
                    count,
                    all_ascii_keys,
                    ..
                } => {
                    if !all_ascii_keys {
                        ctx.all_ascii = false;
                    }
                    let start = start as usize;
                    let count = count as usize;
                    let mut first = true;
                    for i in 0..count {
                        let prop = ctx.entries[start + i];
                        let cur_v = vm.root_at(obj_root);
                        let cur_p = cur_v.as_ptr().unwrap();
                        let live_shape =
                            unsafe { (*(vm.heap.ptr_to_raw(cur_p) as *const CellHeader)).extra };
                        let v = if live_shape == shape_id {
                            read_data_slot_direct(vm, cur_p, prop.slot)
                        } else {
                            match crate::object::get_prop_result(vm, cur_v, prop.atom, None) {
                                Ok(v) => v,
                                Err(e) => {
                                    ctx.visiting.pop();
                                    vm.pop_roots(obj_root);
                                    return Err(e);
                                }
                            }
                        };
                        if v.is_undefined() || v.is_symbol() || v.is_host_cap() {
                            continue;
                        }
                        // Inline primitive fast path (zero recursion, zero key slice clone)
                        if let Some(n) = v.as_f64() {
                            if !first {
                                out.push(b',');
                            }
                            let ps = prop.prefix_off;
                            out.extend_from_slice(&ctx.key_bytes[ps..ps + prop.prefix_len]);
                            write_number_fast(out, n);
                            first = false;
                            continue;
                        }
                        if v.is_string() {
                            if !first {
                                out.push(b',');
                            }
                            let ps = prop.prefix_off;
                            out.extend_from_slice(&ctx.key_bytes[ps..ps + prop.prefix_len]);
                            write_string_fast(vm, v.as_ptr().unwrap(), out, &mut ctx.all_ascii);
                            first = false;
                            continue;
                        }
                        if let Some(b) = v.as_bool() {
                            if !first {
                                out.push(b',');
                            }
                            let ps = prop.prefix_off;
                            out.extend_from_slice(&ctx.key_bytes[ps..ps + prop.prefix_len]);
                            out.extend_from_slice(if b { b"true" } else { b"false" });
                            first = false;
                            continue;
                        }
                        if v.is_null() {
                            if !first {
                                out.push(b',');
                            }
                            let ps = prop.prefix_off;
                            out.extend_from_slice(&ctx.key_bytes[ps..ps + prop.prefix_len]);
                            out.extend_from_slice(b"null");
                            first = false;
                            continue;
                        }
                        // Write borrowed prefix directly into `out` before recursing (callables may have custom `toJSON`)!
                        let prefix_len = out.len();
                        if !first {
                            out.push(b',');
                        }
                        let ps = prop.prefix_off;
                        let pl = prop.prefix_len;
                        out.extend_from_slice(&ctx.key_bytes[ps..ps + pl]);
                        // Pass raw key string only for `toJSON` (borrowed from `AtomTable` -> small stack copy if needed)
                        let key_slice = vm.roots.atoms.get_str(prop.atom);
                        let mut key_stack = [0u8; 64];
                        let res = if key_slice.len() <= key_stack.len() {
                            let klen = key_slice.len();
                            key_stack[..klen].copy_from_slice(key_slice.as_bytes());
                            let kstr =
                                unsafe { core::str::from_utf8_unchecked(&key_stack[..klen]) };
                            stringify_val_fast(vm, v, KeyArg::Str(kstr), out, ctx)
                        } else {
                            let owned = key_slice.to_owned();
                            stringify_val_fast(vm, v, KeyArg::Str(&owned), out, ctx)
                        };
                        match res {
                            Ok(true) => first = false,
                            Ok(false) => out.truncate(prefix_len),
                            Err(e) => {
                                ctx.visiting.pop();
                                vm.pop_roots(obj_root);
                                return Err(e);
                            }
                        }
                    }
                }
                CachedShape::Uncacheable | CachedShape::Unknown => {
                    // Dictionary or accessor-bearing shape: preserve snapshot key order,
                    // read live values via descriptor/accessor dispatch (never stale!).
                    let keys: Vec<(u32, crate::shape::PropDesc)> =
                        crate::descriptor::order_own_prop_keys(
                            &vm.roots.atoms,
                            vm.shapes.own_keys_in_order(shape_id),
                        )
                        .into_iter()
                        .filter(|&(a, d)| {
                            (d.attrs & PROP_ENUMERABLE) != 0 && !vm.roots.atoms.is_hidden_atom(a)
                        })
                        .collect();
                    let mut first = true;
                    for (atom, desc) in keys {
                        let cur_v = vm.root_at(obj_root);
                        let cur_p = cur_v.as_ptr().unwrap();
                        let live_shape =
                            unsafe { (*(vm.heap.ptr_to_raw(cur_p) as *const CellHeader)).extra };
                        let v = if live_shape == shape_id
                            && (vm.shapes.shapes[shape_id as usize].flags & SHAPE_FLAG_DICT) == 0
                        {
                            match crate::descriptor::read_own_prop_value(vm, cur_v, cur_p, desc) {
                                Ok(v) => v,
                                Err(e) => {
                                    ctx.visiting.pop();
                                    vm.pop_roots(obj_root);
                                    return Err(e);
                                }
                            }
                        } else {
                            match crate::object::get_prop_result(vm, cur_v, atom, None) {
                                Ok(v) => v,
                                Err(e) => {
                                    ctx.visiting.pop();
                                    vm.pop_roots(obj_root);
                                    return Err(e);
                                }
                            }
                        };
                        if v.is_undefined() || v.is_symbol() || v.is_host_cap() {
                            continue;
                        }
                        let prefix_len = out.len();
                        if !first {
                            out.push(b',');
                        }
                        let kstr = vm.roots.atoms.get_str(atom).to_owned();
                        if !crate::simd::is_ascii_simd(kstr.as_bytes()) {
                            ctx.all_ascii = false;
                        }
                        write_escaped_ascii(out, kstr.as_bytes());
                        out.push(b':');
                        match stringify_val_fast(vm, v, KeyArg::Str(&kstr), out, ctx) {
                            Ok(true) => first = false,
                            Ok(false) => out.truncate(prefix_len),
                            Err(e) => {
                                ctx.visiting.pop();
                                vm.pop_roots(obj_root);
                                return Err(e);
                            }
                        }
                    }
                }
            }
            ctx.visiting.pop();
            vm.pop_roots(obj_root);
            out.push(b'}');
            Ok(true)
        }
        Some(CellKind::Closure | CellKind::NativeFn) => Ok(false),
        Some(CellKind::Proxy) => {
            if crate::proxy::is_callable(vm, val) {
                return Ok(false);
            }
            if ctx
                .visiting
                .iter()
                .any(|&r| vm.root_at(r).as_ptr() == Some(ptr))
            {
                return Err(vm.make_type_error("Converting circular structure to JSON"));
            }
            let is_arr = crate::es2024_wave2::is_array_es2024(vm, val)?;
            let p_root = vm.push_root(val);
            ctx.visiting.push(p_root);
            let res: Result<bool, Value> = if is_arr {
                let len = crate::array_generic::to_length(vm, vm.root_at(p_root))?;
                out.push(b'[');
                for i in 0..len {
                    if i > 0 {
                        out.push(b',');
                    }
                    let a_i = vm.roots.atoms.intern(&i.to_string());
                    let elem = crate::object::get_prop_result(vm, vm.root_at(p_root), a_i, None)?;
                    if !stringify_val_fast(vm, elem, KeyArg::Index(i as usize), out, ctx)? {
                        out.extend_from_slice(b"null");
                    }
                }
                out.push(b']');
                Ok(true)
            } else {
                let ka = crate::es2024_ops::builtin_object_keys_proxy(vm, vm.root_at(p_root), 0)?;
                let kr = vm.push_root(ka);
                let klen = crate::array::array_len(vm, vm.root_at(kr).as_ptr().unwrap());
                out.push(b'{');
                let mut first = true;
                for i in 0..klen {
                    let kv = crate::array::array_get(vm, vm.root_at(kr).as_ptr().unwrap(), i);
                    if !kv.is_string() {
                        continue;
                    }
                    let kstr =
                        unsafe { heap_string_to_rust(&vm.heap, kv.as_ptr().unwrap()) };
                    let atom = vm.roots.atoms.intern(&kstr);
                    let v = crate::object::get_prop_result(vm, vm.root_at(p_root), atom, None)?;
                    let prefix_len = out.len();
                    if !first {
                        out.push(b',');
                    }
                    if !crate::simd::is_ascii_simd(kstr.as_bytes()) {
                        ctx.all_ascii = false;
                    }
                    write_escaped_ascii(out, kstr.as_bytes());
                    out.push(b':');
                    if stringify_val_fast(vm, v, KeyArg::Str(&kstr), out, ctx)? {
                        first = false;
                    } else {
                        out.truncate(prefix_len);
                    }
                }
                vm.pop_roots(kr);
                out.push(b'}');
                Ok(true)
            };
            ctx.visiting.pop();
            vm.pop_roots(p_root);
            res
        }
        _ => {
            out.extend_from_slice(b"{}");
            Ok(true)
        }
    }
}

#[inline(always)]
fn read_packed_sv_elem(vm: &Vm, arr_ptr: HeapPtr32, idx: usize) -> Value {
    let base = vm.heap.cage_base();
    let arr = unsafe { &*(base.add(arr_ptr.raw() as usize) as *const ArrayCell) };
    let ek = (arr.header.meta >> 16) as u16;
    if ek == 1 && !arr.storage.is_null() {
        let sva_raw = unsafe { base.add(arr.storage.raw() as usize) };
        let sva = unsafe { &*(sva_raw as *const SmallValueArrayCell) };
        if idx < sva.len as usize {
            let sv = unsafe { *(sva_raw.add(16 + idx * 4) as *const SmallValue) };
            if sv != SmallValue::EMPTY {
                return vm.unpack_small_value(sv);
            }
        }
    }
    crate::array::array_get(vm, arr_ptr, idx)
}

fn stringify_prop_general(
    vm: &mut Vm,
    r_holder: usize,
    key: &str,
    raw_val: Value,
    ctx: &mut PrettyCtx,
    out: &mut Vec<u8>,
) -> Result<bool, Value> {
    if ctx.visiting_roots.len() > 512 {
        return Err(vm.make_range_error("JSON.stringify: maximum nesting depth exceeded"));
    }
    let mut val = apply_to_json(vm, raw_val, KeyArg::Str(key), ctx.a_to_json)?;
    if let JsonReplacer::Fn(r_rep) = ctx.rep {
        let r_val = vm.push_root(val);
        let key_s = vm.alloc_str(key).map_err(|_| {
            vm.pop_roots(r_val);
            vm.make_range_error("out of memory")
        })?;
        let rep_fn = vm.root_at(r_rep);
        let holder_live = vm.root_at(r_holder);
        let val_live = vm.root_at(r_val);
        val = vm
            .call_value(rep_fn, holder_live, &[Value::from_string(key_s), val_live])
            .inspect_err(|_| vm.pop_roots(r_val))?;
        vm.pop_roots(r_val);
    }
    if let Some(n) = val.as_f64() {
        write_number_fast(out, n);
        return Ok(true);
    }
    if val.is_null() {
        out.extend_from_slice(b"null");
        return Ok(true);
    }
    if let Some(b) = val.as_bool() {
        out.extend_from_slice(if b { b"true" } else { b"false" });
        return Ok(true);
    }
    if val.is_string() {
        let ptr = val.as_ptr().unwrap();
        let (raw, is_tb, _, _) = unsafe { string_parts(&vm.heap, ptr) };
        if !is_tb {
            write_escaped_ascii(out, raw);
        } else {
            write_escaped_utf16(out, raw);
        }
        return Ok(true);
    }
    if val.is_bigint() {
        return Err(vm.make_type_error("Do not know how to serialize a BigInt"));
    }
    if !val.is_object() || crate::proxy::is_callable(vm, val) {
        return Ok(false);
    }
    if let Some(prim) = crate::es2024_ops::unbox_primitive(vm, val) {
        if prim.is_number() {
            let n = crate::coerce::to_number(vm, val)?;
            write_number_fast(out, n);
            return Ok(true);
        }
        if prim.is_string() {
            let s = crate::coerce::to_string_val(vm, val)?;
            write_escaped_ascii(out, s.as_bytes());
            return Ok(true);
        }
        if let Some(b) = prim.as_bool() {
            out.extend_from_slice(if b { b"true" } else { b"false" });
            return Ok(true);
        }
        if prim.is_bigint() {
            return Err(vm.make_type_error("Do not know how to serialize a BigInt"));
        }
    }
    let ptr = val.as_ptr().unwrap();
    for &vr in &ctx.visiting_roots {
        if vm.root_at(vr).as_ptr() == Some(ptr) {
            return Err(vm.make_type_error("Converting circular structure to JSON"));
        }
    }
    let is_arr = crate::es2024_wave2::is_array_es2024(vm, val)?;
    let r_cur = vm.push_root(val);
    ctx.visiting_roots.push(r_cur);
    let stepback = ctx.indent.clone();
    if !ctx.gap.is_empty() {
        ctx.indent.push_str(&ctx.gap);
    }
    let res = if is_arr {
        let len = crate::array_generic::to_length(vm, vm.root_at(r_cur))?;
        if len == 0 {
            out.extend_from_slice(b"[]");
            Ok(true)
        } else {
            out.push(b'[');
            for i in 0..len {
                if i > 0 {
                    out.push(b',');
                }
                if !ctx.gap.is_empty() {
                    out.push(b'\n');
                    out.extend_from_slice(ctx.indent.as_bytes());
                }
                let k_str = i.to_string();
                let a_i = vm.roots.atoms.intern(&k_str);
                let elem = crate::object::get_prop_result(vm, vm.root_at(r_cur), a_i, None)?;
                if !stringify_prop_general(vm, r_cur, &k_str, elem, ctx, out)? {
                    out.extend_from_slice(b"null");
                }
            }
            if !ctx.gap.is_empty() {
                out.push(b'\n');
                out.extend_from_slice(stepback.as_bytes());
            }
            out.push(b']');
            Ok(true)
        }
    } else {
        let cur_live = vm.root_at(r_cur);
        let keys: Vec<(u32, String)> = match &ctx.rep {
            JsonReplacer::AllowList(list) => list
                .iter()
                .map(|&a| (a, vm.roots.atoms.get_str(a).to_owned()))
                .collect(),
            _ if crate::proxy::is_proxy(vm, cur_live) => {
                let ka = crate::es2024_ops::builtin_object_keys_proxy(vm, cur_live, 0)?;
                let kp = ka.as_ptr().unwrap();
                let klen = crate::array::array_len(vm, kp);
                let mut v = Vec::with_capacity(klen);
                for i in 0..klen {
                    let kv = crate::array::array_get(vm, kp, i);
                    if kv.is_string() {
                        let s = unsafe {
                            heap_string_to_rust(&vm.heap, kv.as_ptr().unwrap())
                        };
                        let a = vm.roots.atoms.intern(&s);
                        v.push((a, s));
                    }
                }
                v
            }
            _ => {
                let ptr_live = cur_live.as_ptr().unwrap();
                let hdr_live = unsafe { *(vm.heap.ptr_to_raw(ptr_live) as *const CellHeader) };
                if hdr_live.kind() == Some(CellKind::Object) {
                    crate::descriptor::order_own_prop_keys(
                        &vm.roots.atoms,
                        vm.shapes.own_keys_in_order(hdr_live.extra),
                    )
                    .into_iter()
                    .filter(|&(a, d)| {
                        (d.attrs & PROP_ENUMERABLE) != 0 && !vm.roots.atoms.is_hidden_atom(a)
                    })
                    .map(|(a, _)| (a, vm.roots.atoms.get_str(a).to_owned()))
                    .collect()
                } else {
                    Vec::new()
                }
            }
        };
        let mut partial: Vec<Vec<u8>> = Vec::with_capacity(keys.len());
        for (atom, k_str) in keys {
            let obj_live = vm.root_at(r_cur);
            let v = crate::object::get_prop_result(vm, obj_live, atom, None)?;
            let mut val_buf = Vec::new();
            if stringify_prop_general(vm, r_cur, &k_str, v, ctx, &mut val_buf)? {
                let mut entry = Vec::with_capacity(k_str.len() + val_buf.len() + 4);
                write_escaped_ascii(&mut entry, k_str.as_bytes());
                entry.push(b':');
                if !ctx.gap.is_empty() {
                    entry.push(b' ');
                }
                entry.extend_from_slice(&val_buf);
                partial.push(entry);
            }
        }
        if partial.is_empty() {
            out.extend_from_slice(b"{}");
        } else {
            out.push(b'{');
            for (i, entry) in partial.iter().enumerate() {
                if i > 0 {
                    out.push(b',');
                }
                if !ctx.gap.is_empty() {
                    out.push(b'\n');
                    out.extend_from_slice(ctx.indent.as_bytes());
                }
                out.extend_from_slice(entry);
            }
            if !ctx.gap.is_empty() {
                out.push(b'\n');
                out.extend_from_slice(stepback.as_bytes());
            }
            out.push(b'}');
        }
        Ok(true)
    };
    ctx.indent = stepback;
    ctx.visiting_roots.pop();
    vm.pop_roots(r_cur);
    res
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn write_js_f64_matches_js_f64_to_string_all_edges() {
        let cases = [
            0.0,
            -0.0,
            1.0,
            -1.0,
            42.0,
            0.123456789,
            0.1 + 0.2,
            1e20,
            -1e20,
            1e21,
            -1e21,
            1.23e21,
            1e-6,
            -1e-6,
            1e-7,
            -1e-7,
            9_007_199_254_740_991.0,
            -9_007_199_254_740_991.0,
            1e15,
            f64::MAX,
            f64::from_bits(1),
            f64::NAN,
            f64::INFINITY,
            f64::NEG_INFINITY,
        ];
        for n in cases {
            let mut buf = Vec::new();
            write_js_f64(&mut buf, n);
            assert_eq!(
                String::from_utf8(buf).unwrap(),
                js_f64_to_string(n),
                "mismatch for {n:?}"
            );
        }
    }
}
