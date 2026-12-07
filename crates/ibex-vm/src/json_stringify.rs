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
use crate::root::VmScratch;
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
    AllowList(VmScratch<u32>),
}

impl JsonReplacer {
    #[inline]
    fn release(self, heap: &mut ibex_heap::Heap) {
        if let Self::AllowList(list) = self {
            list.release(heap);
        }
    }
}

#[derive(Copy, Clone)]
enum KeyArg<'a> {
    Str(&'a str),
    Index(usize),
    Atom(u32),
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

const SHAPE_INLINE_CAP: usize = 32;

/// Re-entrancy-safe reusable scratch buffers for `JSON.stringify` fast path.
/// Taken on entry and cleared + restored on drop so recursive `toJSON()` calls
/// remain completely isolated and steady-state calls avoid `malloc`/`free`.
///
/// @ref LLP 0007.011#21-jsonparse--jsonstringify-fast-paths-cratesibex-vmsrcjsonrs-json_stringifyrs-vmrs — zero-churn stringify scratch & inline shape cache
#[derive(Default)]
struct FastStringifyScratch {
    buf: Vec<u8>,
    key_bytes: Vec<u8>,
    entries: Vec<CachedProp>,
    visiting: Vec<usize>,
}

std::thread_local! {
    static STRINGIFY_SCRATCH: core::cell::RefCell<FastStringifyScratch> =
        const { core::cell::RefCell::new(FastStringifyScratch {
            buf: Vec::new(),
            key_bytes: Vec::new(),
            entries: Vec::new(),
            visiting: Vec::new(),
        }) };
}

fn take_stringify_scratch() -> FastStringifyScratch {
    let mut s = STRINGIFY_SCRATCH.with(|cell| core::mem::take(&mut *cell.borrow_mut()));
    if s.buf.capacity() < 2048 {
        s.buf.reserve(2048 - s.buf.len());
    }
    if s.key_bytes.capacity() < 512 {
        s.key_bytes.reserve(512 - s.key_bytes.len());
    }
    if s.entries.capacity() < 64 {
        s.entries.reserve(64 - s.entries.len());
    }
    if s.visiting.capacity() < 16 {
        s.visiting.reserve(16 - s.visiting.len());
    }
    s
}

fn release_stringify_scratch(mut s: FastStringifyScratch) {
    s.buf.clear();
    s.key_bytes.clear();
    s.entries.clear();
    s.visiting.clear();
    if s.buf.capacity() > 65_536 {
        s.buf = Vec::new();
    }
    if s.key_bytes.capacity() > 8_192 {
        s.key_bytes = Vec::new();
    }
    if s.entries.capacity() > 512 {
        s.entries = Vec::new();
    }
    if s.visiting.capacity() > 64 {
        s.visiting = Vec::new();
    }
    let _ = STRINGIFY_SCRATCH.try_with(|cell| {
        if let Ok(mut slot) = cell.try_borrow_mut()
            && slot.buf.capacity() == 0
        {
            *slot = s;
        }
    });
}

struct FastStringifyCtx {
    a_to_json: u32,
    cached_proto_epoch: u32,
    obj_proto_has_to_json: bool,
    arr_proto_has_to_json: bool,
    all_ascii: bool,
    key_bytes: Vec<u8>,
    entries: Vec<CachedProp>,
    shape_inline: [(u32, CachedShape); SHAPE_INLINE_CAP],
    shape_inline_used: u8,
    shape_overflow: Option<Vec<CachedShape>>,
    visiting: Vec<usize>,
}

impl FastStringifyCtx {
    fn new(
        vm: &mut Vm,
        a_to_json: u32,
        key_bytes: Vec<u8>,
        entries: Vec<CachedProp>,
        visiting: Vec<usize>,
    ) -> Self {
        let mut ctx = Self {
            a_to_json,
            cached_proto_epoch: u32::MAX,
            obj_proto_has_to_json: true,
            arr_proto_has_to_json: true,
            all_ascii: true,
            key_bytes,
            entries,
            shape_inline: [(u32::MAX, CachedShape::Unknown); SHAPE_INLINE_CAP],
            shape_inline_used: 0,
            shape_overflow: None,
            visiting,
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
        if let Some(ref mut shapes) = self.shape_overflow {
            let sid = shape_id as usize;
            if sid >= shapes.len() {
                shapes.resize(sid + 1, CachedShape::Unknown);
            }
            let existing = shapes[sid];
            if !matches!(existing, CachedShape::Unknown) {
                return existing;
            }
            let built = self.build_shape_entry(vm, shape_id);
            if let Some(ref mut shapes) = self.shape_overflow {
                shapes[sid] = built;
            }
            return built;
        }
        let mut slot = ((shape_id.wrapping_mul(0x9e37_79b1)) >> 27) as usize & (SHAPE_INLINE_CAP - 1);
        loop {
            let (k, v) = self.shape_inline[slot];
            if k == shape_id {
                return v;
            }
            if k == u32::MAX {
                let built = self.build_shape_entry(vm, shape_id);
                if (self.shape_inline_used as usize) < 24 {
                    self.shape_inline[slot] = (shape_id, built);
                    self.shape_inline_used += 1;
                } else {
                    let len = vm.shapes.shapes.len().max(shape_id as usize + 1);
                    let mut table = vec![CachedShape::Unknown; len];
                    for &(ek, ev) in &self.shape_inline {
                        if ek != u32::MAX && (ek as usize) < table.len() {
                            table[ek as usize] = ev;
                        }
                    }
                    table[shape_id as usize] = built;
                    self.shape_overflow = Some(table);
                }
                return built;
            }
            slot = (slot + 1) & (SHAPE_INLINE_CAP - 1);
        }
    }

    fn build_shape_entry(&mut self, vm: &Vm, shape_id: u32) -> CachedShape {
        let sid = shape_id as usize;
        let sh = &vm.shapes.shapes[sid];
        if (sh.flags & (SHAPE_FLAG_DICT | SHAPE_FLAG_HAS_ACCESSOR)) != 0 {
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
            let prefix_off = self.key_bytes.len();
            write_escaped_atom(vm, atom, &mut self.key_bytes, &mut all_ascii_keys);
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
        CachedShape::Ready {
            start,
            count,
            has_own_to_json,
            all_ascii_keys,
        }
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
///
/// @ref LLP 0015#42-honest-crust-kernel-tcb--sound-short-borrow-locala-api-piloted-first — RootScope + Local<'a> + VmScratch in json_stringify
pub fn json_stringify_full(
    vm: &mut Vm,
    val: Value,
    replacer: Value,
    space: Value,
) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_val = scope.root(val);
    let h_rep = scope.root(replacer);
    let h_space = scope.root(space);

    // ES2024 §25.5.2 step 4: replacer BEFORE space!
    let rep_live = scope.get_local(h_rep).value();
    let rep_mode = if crate::proxy::is_callable(scope.vm_ref(), rep_live) {
        JsonReplacer::Fn(h_rep.index())
    } else if crate::es2024_wave2::is_array_es2024(scope.vm(), rep_live)? {
        let rep_live = scope.get_local(h_rep).value();
        let len = crate::array_generic::to_length(scope.vm(), rep_live)?;
        let mut list: VmScratch<u32> =
            VmScratch::try_with_capacity(&mut scope.vm().heap, (len as usize).min(256))
                .map_err(|_| scope.vm().make_range_error("out of memory"))?;
        let collect_res: Result<(), Value> = (|| {
            for i in 0..len {
                let a_i = scope.vm().roots.atoms.intern(&i.to_string());
                let rep_cur = scope.get_local(h_rep).value();
                let item = crate::object::get_prop_result(scope.vm(), rep_cur, a_i, None)?;
                let atom_opt = if item.is_string() {
                    let v = scope.vm();
                    Some(unsafe { v.roots.atoms.intern_heap_string(&v.heap, item.as_ptr().unwrap()) })
                } else if let Some(n) = item.as_f64() {
                    Some(scope.vm().roots.atoms.intern(&js_f64_to_string(n)))
                } else if let Some(prim) =
                    crate::es2024_ops::unbox_primitive(scope.vm_ref(), item)
                    && (prim.is_string() || prim.is_number())
                {
                    let p = crate::coerce::to_primitive(scope.vm(), item, crate::coerce::PrimHint::String)?;
                    if p.is_string() {
                        let v = scope.vm();
                        Some(unsafe { v.roots.atoms.intern_heap_string(&v.heap, p.as_ptr().unwrap()) })
                    } else {
                        let s = crate::coerce::to_string_val(scope.vm(), p)?;
                        Some(scope.vm().roots.atoms.intern(&s))
                    }
                } else {
                    None
                };
                if let Some(atom) = atom_opt
                    && !list.contains(&atom)
                {
                    list.try_push(&mut scope.vm().heap, atom)
                        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
                }
            }
            Ok(())
        })();
        if let Err(e) = collect_res {
            list.release(&mut scope.vm().heap);
            return Err(e);
        }
        JsonReplacer::AllowList(list)
    } else {
        JsonReplacer::None
    };

    type StringifyBody = Result<Option<(Vec<u8>, bool, Option<HeapPtr32>)>, Value>;
    let body: StringifyBody = (|| {
        let mut space_live = scope.get_local(h_space).value();
        if let Some(prim) = crate::es2024_ops::unbox_primitive(scope.vm_ref(), space_live) {
            if prim.is_number() {
                let n = crate::coerce::to_number(scope.vm(), space_live)?;
                space_live = Value::from_f64(n);
            } else if prim.is_string() {
                let s = crate::coerce::to_string_val(scope.vm(), space_live)?;
                let p = scope
                    .vm()
                    .alloc_str(&s)
                    .map_err(|_| scope.vm().make_range_error("out of memory"))?;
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
            let s = unsafe {
                heap_string_to_rust(&scope.vm_ref().heap, space_live.as_ptr().unwrap())
            };
            let units: Vec<u16> = s.encode_utf16().take(10).collect();
            String::from_utf16_lossy(&units)
        } else {
            String::new()
        };

        let use_fast = matches!(rep_mode, JsonReplacer::None) && gap.is_empty();
        let val_live = scope.get_local(h_val).value();
        if use_fast {
            let a_to_json = scope.vm().roots.atoms.intern("toJSON");
            let scratch = take_stringify_scratch();
            let mut buf = scratch.buf;
            let mut ctx = FastStringifyCtx::new(
                scope.vm(),
                a_to_json,
                scratch.key_bytes,
                scratch.entries,
                scratch.visiting,
            );
            let res = stringify_val_fast(scope.vm(), val_live, KeyArg::Str(""), &mut buf, &mut ctx);
            let all_ascii = ctx.all_ascii;
            let key_bytes = ctx.key_bytes;
            let entries = ctx.entries;
            let visiting = ctx.visiting;
            let ok = match res {
                Ok(ok) => ok,
                Err(e) => {
                    release_stringify_scratch(FastStringifyScratch {
                        buf,
                        key_bytes,
                        entries,
                        visiting,
                    });
                    return Err(e);
                }
            };
            if !ok {
                release_stringify_scratch(FastStringifyScratch {
                    buf,
                    key_bytes,
                    entries,
                    visiting,
                });
                return Ok(None);
            }
            if buf.len() <= ibex_heap::LARGE_PAYLOAD_THRESHOLD.saturating_sub(32) {
                let ptr = if all_ascii || crate::string::is_all_ascii(&buf) {
                    scope.vm().alloc_ascii_fast(&buf)
                } else {
                    let s = String::from_utf8_lossy(&buf);
                    scope.vm().alloc_str(&s)
                }
                .map_err(|_| scope.vm().make_range_error("out of memory"));
                release_stringify_scratch(FastStringifyScratch {
                    buf,
                    key_bytes,
                    entries,
                    visiting,
                });
                return Ok(Some((Vec::new(), true, Some(ptr?))));
            }
            release_stringify_scratch(FastStringifyScratch {
                buf: Vec::new(),
                key_bytes,
                entries,
                visiting,
            });
            return Ok(Some((buf, all_ascii, None)));
        }

        // General path with replacer and/or space indentation
        let op = scope.vm_ref().roots.intrinsics.object_proto;
        let wrapper = alloc_object_with_proto(scope.vm(), op, 2)
            .map_err(|_| scope.vm().make_range_error("out of memory"))?;
        let h_wrap = scope.root(Value::from_object(wrapper));
        let a_empty = scope.vm().roots.atoms.intern("");
        let a_to_json = scope.vm().roots.atoms.intern("toJSON");
        let v0 = scope.get_local(h_val).value();
        let wrap_ptr = scope.get_ptr(h_wrap);
        put_own_prop_unchecked(scope.vm(), wrap_ptr, a_empty, v0)
            .map_err(|_| scope.vm().make_range_error("out of memory"))?;
        let mut ctx = PrettyCtx {
            rep: &rep_mode,
            gap,
            indent: String::new(),
            a_to_json,
            visiting_roots: Vec::with_capacity(16),
        };
        let mut buf = Vec::with_capacity(256);
        let v0_live = scope.get_local(h_val).value();
        let ok = stringify_prop_general(
            scope.vm(),
            h_wrap.index(),
            KeyArg::Str(""),
            v0_live,
            &mut ctx,
            &mut buf,
        )?;
        if !ok {
            return Ok(None);
        }
        Ok(Some((buf, false, None)))
    })();
    rep_mode.release(&mut scope.vm().heap);
    let Some((buf, all_ascii, pre_alloc)) = body? else {
        return Ok(Value::UNDEFINED);
    };
    if let Some(ptr) = pre_alloc {
        return Ok(Value::from_string(ptr));
    }
    let ptr = if all_ascii || crate::string::is_all_ascii(&buf) {
        scope.vm().alloc_ascii_owned(buf)
    } else {
        let s = String::from_utf8_lossy(&buf);
        scope.vm().alloc_str(&s)
    }
    .map_err(|_| scope.vm().make_range_error("out of memory"))?;
    Ok(Value::from_string(ptr))
}

struct PrettyCtx<'r> {
    rep: &'r JsonReplacer,
    gap: String,
    indent: String,
    a_to_json: u32,
    visiting_roots: Vec<usize>,
}

fn apply_to_json(vm: &mut Vm, val: Value, key: KeyArg<'_>, a_to_json: u32) -> Result<Value, Value> {
    if !val.is_object() && !val.is_bigint() {
        return Ok(val);
    }
    let mut scope = vm.root_scope();
    let h_val = scope.root(val);
    let to_json = crate::object::get_prop_result(scope.vm(), val, a_to_json, None)?;
    if crate::proxy::is_callable(scope.vm_ref(), to_json) {
        let h_fn = scope.root(to_json);
        let key_s = match key {
            KeyArg::Str(s) => scope.vm().alloc_str(s),
            KeyArg::Atom(a) => scope.vm().get_atom_str_cell(a),
            KeyArg::Index(i) => {
                let mut tmp = Vec::with_capacity(20);
                write_i64(&mut tmp, i as i64);
                scope.vm().alloc_ascii_fast(&tmp)
            }
        }
        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
        let recv = scope.get_local(h_val).value();
        let fn_live = scope.get_local(h_fn).value();
        scope.vm().call_value(fn_live, recv, &[Value::from_string(key_s)])
    } else {
        Ok(scope.get_local(h_val).value())
    }
}

#[inline(always)]
fn write_number_fast(out: &mut Vec<u8>, n: f64) {
    if n.is_finite() {
        let i = n as i64;
        if (i as f64) == n && i.unsigned_abs() < 1_000_000_000_000_000 {
            write_i64(out, i);
        } else {
            out.extend_from_slice(js_f64_to_string(n).as_bytes());
        }
    } else {
        out.extend_from_slice(b"null");
    }
}

fn write_escaped_utf16_units(out: &mut Vec<u8>, units: &[u16]) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    out.push(b'"');
    let mut i = 0;
    while i < units.len() {
        let u = units[i];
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
                    b'\\', b'u', b'0', b'0', HEX[(u >> 4) as usize & 0xf], HEX[u as usize & 0xf],
                ]);
            }
            0x20..=0x7f => out.push(u as u8),
            0xD800..=0xDBFF => {
                if i + 1 < units.len() && (0xDC00..=0xDFFF).contains(&units[i + 1]) {
                    let cp = 0x10000 + (((u as u32 - 0xD800) << 10) | (units[i + 1] as u32 - 0xDC00));
                    let mut buf = [0u8; 4];
                    out.extend_from_slice(char::from_u32(cp).unwrap().encode_utf8(&mut buf).as_bytes());
                    i += 2;
                    continue;
                }
                out.extend_from_slice(&[
                    b'\\', b'u', HEX[(u >> 12) as usize & 0xf], HEX[(u >> 8) as usize & 0xf],
                    HEX[(u >> 4) as usize & 0xf], HEX[u as usize & 0xf],
                ]);
            }
            0xDC00..=0xDFFF => {
                out.extend_from_slice(&[
                    b'\\', b'u', HEX[(u >> 12) as usize & 0xf], HEX[(u >> 8) as usize & 0xf],
                    HEX[(u >> 4) as usize & 0xf], HEX[u as usize & 0xf],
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

fn write_escaped_utf16(out: &mut Vec<u8>, raw: &[u8]) {
    let units: Vec<u16> = raw.as_chunks::<2>().0.iter().map(|&c| u16::from_le_bytes(c)).collect();
    write_escaped_utf16_units(out, &units);
}

#[inline]
fn write_escaped_atom(vm: &Vm, atom: u32, out: &mut Vec<u8>, all_ascii: &mut bool) {
    if let Some(u16s) = vm.roots.atoms.get_utf16(atom) {
        *all_ascii = false;
        write_escaped_utf16_units(out, u16s);
    } else {
        let raw = vm.roots.atoms.get_str(atom).as_bytes();
        if *all_ascii && !crate::simd::is_ascii_simd(raw) {
            *all_ascii = false;
        }
        write_escaped_ascii(out, raw);
    }
}

#[cold]
fn write_escaped_latin1(out: &mut Vec<u8>, raw: &[u8]) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    out.push(b'"');
    for &b in raw {
        match b {
            b'"' => out.extend_from_slice(b"\\\""),
            b'\\' => out.extend_from_slice(b"\\\\"),
            0x08 => out.extend_from_slice(b"\\b"),
            0x09 => out.extend_from_slice(b"\\t"),
            0x0a => out.extend_from_slice(b"\\n"),
            0x0c => out.extend_from_slice(b"\\f"),
            0x0d => out.extend_from_slice(b"\\r"),
            0x00..=0x1f => out.extend_from_slice(&[b'\\', b'u', b'0', b'0', HEX[(b >> 4) as usize], HEX[(b & 0xf) as usize]]),
            0x20..=0x7f => out.push(b),
            0x80..=0xff => { out.push(0xC0 | (b >> 6)); out.push(0x80 | (b & 0x3F)); }
        }
    }
    out.push(b'"');
}

#[inline(always)]
fn write_string_fast(vm: &Vm, ptr: HeapPtr32, out: &mut Vec<u8>, all_ascii: &mut bool) {
    let (raw, is_tb, _, _) = unsafe { string_parts(&vm.heap, ptr) };
    if !is_tb {
        if crate::simd::is_ascii_simd(raw) {
            write_escaped_ascii(out, raw);
        } else {
            *all_ascii = false;
            write_escaped_latin1(out, raw);
        }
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
            let mut scope = vm.root_scope();
            let h_arr = scope.root(val);
            ctx.visiting.push(h_arr.index());
            let res: Result<bool, Value> = (|| {
                out.push(b'[');
                let len = hdr.extra as usize;
                let ek = (hdr.meta >> 16) as u16;
                let (has_props, storage) = unsafe {
                    let ac = &*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const ArrayCell);
                    (!ac.props.is_null(), ac.storage)
                };
                let fast_double = if ek == 0 && !has_props && !storage.is_null() {
                    let base = scope.vm_ref().heap.cage_base();
                    let da_len = unsafe {
                        (*(base.add(storage.raw() as usize) as *const DoubleArrayCell)).len as usize
                    };
                    da_len >= len
                } else {
                    false
                };
                if fast_double {
                    let base = scope.vm_ref().heap.cage_base();
                    let data_ptr = unsafe { base.add(storage.raw() as usize + 16) as *const f64 };
                    for i in 0..len {
                        if i > 0 {
                            out.push(b',');
                        }
                        write_number_fast(out, unsafe { *data_ptr.add(i) });
                    }
                } else {
                    for i in 0..len {
                        if i > 0 {
                            out.push(b',');
                        }
                        let cur_arr_val = scope.get_local(h_arr).value();
                        let cur_arr = cur_arr_val.as_ptr().unwrap();
                        let cur_has_props = !unsafe {
                            (*(scope.vm_ref().heap.ptr_to_raw(cur_arr) as *const ArrayCell)).props
                        }
                        .is_null();
                        let elem = if !cur_has_props
                            && let Some(v) = read_own_dense_elem(scope.vm_ref(), cur_arr, i)
                        {
                            v
                        } else {
                            let a_i = scope.vm().roots.atoms.intern(&i.to_string());
                            crate::object::get_prop_result(scope.vm(), cur_arr_val, a_i, None)?
                        };
                        // Inline primitive elements without recursion
                        if let Some(n) = elem.as_f64() {
                            write_number_fast(out, n);
                            continue;
                        }
                        if elem.is_string() {
                            write_string_fast(
                                scope.vm_ref(),
                                elem.as_ptr().unwrap(),
                                out,
                                &mut ctx.all_ascii,
                            );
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
                        if !stringify_val_fast(scope.vm(), elem, KeyArg::Index(i), out, ctx)? {
                            out.extend_from_slice(b"null");
                        }
                    }
                }
                out.push(b']');
                Ok(true)
            })();
            ctx.visiting.pop();
            res
        }
        Some(CellKind::Object) => {
            if ctx
                .visiting
                .iter()
                .any(|&r| vm.root_at(r).as_ptr() == Some(ptr))
            {
                return Err(vm.make_type_error("Converting circular structure to JSON"));
            }
            let mut scope = vm.root_scope();
            let h_obj = scope.root(val);
            ctx.visiting.push(h_obj.index());
            let res: Result<bool, Value> = (|| {
                out.push(b'{');
                let shape_id = hdr.extra;
                let cached = ctx.get_or_build_shape(scope.vm_ref(), shape_id);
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
                            let cur_v = scope.get_local(h_obj).value();
                            let cur_p = cur_v.as_ptr().unwrap();
                            let live_shape = unsafe {
                                (*(scope.vm_ref().heap.ptr_to_raw(cur_p) as *const CellHeader))
                                    .extra
                            };
                            let v = if live_shape == shape_id {
                                read_data_slot_direct(scope.vm_ref(), cur_p, prop.slot)
                            } else {
                                crate::object::get_prop_result(scope.vm(), cur_v, prop.atom, None)?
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
                                write_string_fast(
                                    scope.vm_ref(),
                                    v.as_ptr().unwrap(),
                                    out,
                                    &mut ctx.all_ascii,
                                );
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
                            let wrote = stringify_val_fast(scope.vm(), v, KeyArg::Atom(prop.atom), out, ctx)?;
                            if wrote {
                                first = false;
                            } else {
                                out.truncate(prefix_len);
                            }
                        }
                    }
                    CachedShape::Uncacheable | CachedShape::Unknown => {
                        // Dictionary or accessor-bearing shape: preserve snapshot key order,
                        // read live values via descriptor/accessor dispatch (never stale!).
                        let mut keys: VmScratch<(u32, crate::shape::PropDesc)> = VmScratch::new();
                        let loop_res: Result<(), Value> = (|| {
                            let ordered = crate::descriptor::order_own_prop_keys(
                                &scope.vm_ref().roots.atoms,
                                scope.vm_ref().shapes.own_keys_in_order(shape_id),
                            );
                            for (a, d) in ordered {
                                if (d.attrs & PROP_ENUMERABLE) != 0
                                    && !scope.vm_ref().roots.atoms.is_hidden_atom(a)
                                {
                                    keys.try_push(&mut scope.vm().heap, (a, d))
                                        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
                                }
                            }
                            let mut first = true;
                            for &(atom, desc) in keys.as_slice() {
                                let cur_v = scope.get_local(h_obj).value();
                                let cur_p = cur_v.as_ptr().unwrap();
                                let live_shape = unsafe {
                                    (*(scope.vm_ref().heap.ptr_to_raw(cur_p) as *const CellHeader))
                                        .extra
                                };
                                let v = if live_shape == shape_id
                                    && (scope.vm_ref().shapes.shapes[shape_id as usize].flags
                                        & SHAPE_FLAG_DICT)
                                        == 0
                                {
                                    crate::descriptor::read_own_prop_value(
                                        scope.vm(),
                                        cur_v,
                                        cur_p,
                                        desc,
                                    )?
                                } else {
                                    crate::object::get_prop_result(scope.vm(), cur_v, atom, None)?
                                };
                                if v.is_undefined() || v.is_symbol() || v.is_host_cap() {
                                    continue;
                                }
                                let prefix_len = out.len();
                                if !first {
                                    out.push(b',');
                                }
                                write_escaped_atom(scope.vm_ref(), atom, out, &mut ctx.all_ascii);
                                out.push(b':');
                                if stringify_val_fast(scope.vm(), v, KeyArg::Atom(atom), out, ctx)? {
                                    first = false;
                                } else {
                                    out.truncate(prefix_len);
                                }
                            }
                            Ok(())
                        })();
                        keys.release(&mut scope.vm().heap);
                        loop_res?;
                    }
                }
                out.push(b'}');
                Ok(true)
            })();
            ctx.visiting.pop();
            res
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
            let mut scope = vm.root_scope();
            let h_p = scope.root(val);
            let p_live = scope.get_local(h_p).value();
            let is_arr = crate::es2024_wave2::is_array_es2024(scope.vm(), p_live)?;
            ctx.visiting.push(h_p.index());
            let res: Result<bool, Value> = (|| {
                if is_arr {
                    let p_v = scope.get_local(h_p).value();
                    let len = crate::array_generic::to_length(scope.vm(), p_v)?;
                    out.push(b'[');
                    for i in 0..len {
                        if i > 0 {
                            out.push(b',');
                        }
                        let a_i = scope.vm().roots.atoms.intern(&i.to_string());
                        let p_v = scope.get_local(h_p).value();
                        let elem = crate::object::get_prop_result(scope.vm(), p_v, a_i, None)?;
                        if !stringify_val_fast(scope.vm(), elem, KeyArg::Index(i as usize), out, ctx)?
                        {
                            out.extend_from_slice(b"null");
                        }
                    }
                    out.push(b']');
                    Ok(true)
                } else {
                    let p_v = scope.get_local(h_p).value();
                    let ka = crate::es2024_ops::builtin_object_keys_proxy(scope.vm(), p_v, 0)?;
                    let h_keys = scope.root(ka);
                    let klen = crate::array::array_len(scope.vm_ref(), scope.get_ptr(h_keys));
                    out.push(b'{');
                    let mut first = true;
                    for i in 0..klen {
                        let kv =
                            crate::array::array_get(scope.vm_ref(), scope.get_ptr(h_keys), i);
                        if !kv.is_string() {
                            continue;
                        }
                        let atom = {
                            let vm_m = scope.vm();
                            unsafe { vm_m.roots.atoms.intern_heap_string(&vm_m.heap, kv.as_ptr().unwrap()) }
                        };
                        let p_v = scope.get_local(h_p).value();
                        let v = crate::object::get_prop_result(scope.vm(), p_v, atom, None)?;
                        let prefix_len = out.len();
                        if !first {
                            out.push(b',');
                        }
                        write_escaped_atom(scope.vm_ref(), atom, out, &mut ctx.all_ascii);
                        out.push(b':');
                        if stringify_val_fast(scope.vm(), v, KeyArg::Atom(atom), out, ctx)? {
                            first = false;
                        } else {
                            out.truncate(prefix_len);
                        }
                    }
                    out.push(b'}');
                    Ok(true)
                }
            })();
            ctx.visiting.pop();
            res
        }
        _ => {
            out.extend_from_slice(b"{}");
            Ok(true)
        }
    }
}

#[inline(always)]
fn read_own_dense_elem(vm: &Vm, arr_ptr: HeapPtr32, idx: usize) -> Option<Value> {
    let base = vm.heap.cage_base();
    let arr = unsafe { &*(base.add(arr_ptr.raw() as usize) as *const ArrayCell) };
    if idx >= arr.header.extra as usize || arr.storage.is_null() {
        return None;
    }
    let ek = (arr.header.meta >> 16) as u16;
    let st_raw = unsafe { base.add(arr.storage.raw() as usize) };
    if ek == 0 {
        let da = unsafe { &*(st_raw as *const DoubleArrayCell) };
        if idx < da.len as usize {
            return Some(Value::from_f64(unsafe {
                *(st_raw.add(16 + idx * 8) as *const f64)
            }));
        }
    } else if ek == 1 || ek == 2 {
        let sva = unsafe { &*(st_raw as *const SmallValueArrayCell) };
        if idx < sva.len as usize {
            let sv = unsafe { *(st_raw.add(16 + idx * 4) as *const SmallValue) };
            if sv != SmallValue::EMPTY {
                return Some(vm.unpack_small_value(sv));
            }
        }
    }
    None
}

fn stringify_prop_general(
    vm: &mut Vm,
    r_holder: usize,
    key: KeyArg<'_>,
    raw_val: Value,
    ctx: &mut PrettyCtx<'_>,
    out: &mut Vec<u8>,
) -> Result<bool, Value> {
    if ctx.visiting_roots.len() > 512 {
        return Err(vm.make_range_error("JSON.stringify: maximum nesting depth exceeded"));
    }
    let mut val = apply_to_json(vm, raw_val, key, ctx.a_to_json)?;
    if let JsonReplacer::Fn(r_rep) = *ctx.rep {
        let mut scope = vm.root_scope();
        let h_val = scope.root(val);
        let key_s = match key {
            KeyArg::Str(s) => scope.vm().alloc_str(s),
            KeyArg::Atom(a) => scope.vm().get_atom_str_cell(a),
            KeyArg::Index(i) => {
                let mut tmp = Vec::with_capacity(20);
                write_i64(&mut tmp, i as i64);
                scope.vm().alloc_ascii_fast(&tmp)
            }
        }
        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
        let rep_fn = scope.vm_ref().root_at(r_rep);
        let holder_live = scope.vm_ref().root_at(r_holder);
        let val_live = scope.get_local(h_val).value();
        val = scope
            .vm()
            .call_value(rep_fn, holder_live, &[Value::from_string(key_s), val_live])?;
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
            if crate::simd::is_ascii_simd(raw) {
                write_escaped_ascii(out, raw);
            } else {
                write_escaped_latin1(out, raw);
            }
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
            let p = crate::coerce::to_primitive(vm, val, crate::coerce::PrimHint::String)?;
            if p.is_string() {
                let (raw, is_tb, _, _) = unsafe { string_parts(&vm.heap, p.as_ptr().unwrap()) };
                if !is_tb {
                    if crate::simd::is_ascii_simd(raw) { write_escaped_ascii(out, raw); } else { write_escaped_latin1(out, raw); }
                } else {
                    write_escaped_utf16(out, raw);
                }
            } else {
                let s = crate::coerce::to_string_val(vm, p)?;
                write_escaped_ascii(out, s.as_bytes());
            }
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
    let mut scope = vm.root_scope();
    let h_cur = scope.root(val);
    let cur_v = scope.get_local(h_cur).value();
    let is_arr = crate::es2024_wave2::is_array_es2024(scope.vm(), cur_v)?;
    let r_cur = h_cur.index();
    ctx.visiting_roots.push(r_cur);
    let stepback = ctx.indent.clone();
    if !ctx.gap.is_empty() {
        ctx.indent.push_str(&ctx.gap);
    }
    let mut keys: VmScratch<u32> = VmScratch::new();
    let res: Result<bool, Value> = (|| {
        if is_arr {
            let cur_live = scope.get_local(h_cur).value();
            let len = crate::array_generic::to_length(scope.vm(), cur_live)?;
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
                    let a_i = scope.vm().roots.atoms.intern(&k_str);
                    let cur_live = scope.get_local(h_cur).value();
                    let elem = crate::object::get_prop_result(scope.vm(), cur_live, a_i, None)?;
                    if !stringify_prop_general(scope.vm(), r_cur, KeyArg::Str(&k_str), elem, ctx, out)? {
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
            let cur_live = scope.get_local(h_cur).value();
            match ctx.rep {
                JsonReplacer::AllowList(list) => {
                    for &a in list.as_slice() {
                        keys.try_push(&mut scope.vm().heap, a)
                            .map_err(|_| scope.vm().make_range_error("out of memory"))?;
                    }
                }
                _ if crate::proxy::is_proxy(scope.vm_ref(), cur_live) => {
                    let ka =
                        crate::es2024_ops::builtin_object_keys_proxy(scope.vm(), cur_live, 0)?;
                    let h_ka = scope.root(ka);
                    let klen = crate::array::array_len(scope.vm_ref(), scope.get_ptr(h_ka));
                    for i in 0..klen {
                        let kv = crate::array::array_get(scope.vm_ref(), scope.get_ptr(h_ka), i);
                        if kv.is_string() {
                            let a = {
                                let v = scope.vm();
                                unsafe { v.roots.atoms.intern_heap_string(&v.heap, kv.as_ptr().unwrap()) }
                            };
                            keys.try_push(&mut scope.vm().heap, a)
                                .map_err(|_| scope.vm().make_range_error("out of memory"))?;
                        }
                    }
                }
                _ => {
                    let ptr_live = cur_live.as_ptr().unwrap();
                    let hdr_live = unsafe {
                        *(scope.vm_ref().heap.ptr_to_raw(ptr_live) as *const CellHeader)
                    };
                    if hdr_live.kind() == Some(CellKind::Object) {
                        let ordered = crate::descriptor::order_own_prop_keys(
                            &scope.vm_ref().roots.atoms,
                            scope.vm_ref().shapes.own_keys_in_order(hdr_live.extra),
                        );
                        for (a, d) in ordered {
                            if (d.attrs & PROP_ENUMERABLE) != 0
                                && !scope.vm_ref().roots.atoms.is_hidden_atom(a)
                            {
                                keys.try_push(&mut scope.vm().heap, a)
                                    .map_err(|_| scope.vm().make_range_error("out of memory"))?;
                            }
                        }
                    }
                }
            }
            let mut partial: Vec<Vec<u8>> = Vec::with_capacity(keys.len());
            for &atom in keys.as_slice() {
                let obj_live = scope.get_local(h_cur).value();
                let v = crate::object::get_prop_result(scope.vm(), obj_live, atom, None)?;
                let mut val_buf = Vec::new();
                if stringify_prop_general(scope.vm(), r_cur, KeyArg::Atom(atom), v, ctx, &mut val_buf)? {
                    let mut entry = Vec::with_capacity(val_buf.len() + 16);
                    let mut dummy_ascii = false;
                    write_escaped_atom(scope.vm_ref(), atom, &mut entry, &mut dummy_ascii);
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
        }
    })();
    keys.release(&mut scope.vm().heap);
    ctx.indent = stepback;
    ctx.visiting_roots.pop();
    res
}
