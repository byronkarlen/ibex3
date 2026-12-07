//! Fast ASCII-first `JSON.parse` built directly on `ibex-vm` heap objects.
//!
//! - Single-pass SIMD `scan_json_string_ascii` (NEON / SSE2 / AVX2 / SWAR) finding both
//!   special bytes (`< 0x20`, `"`, `\`) and non-ASCII (`>= 0x80`) in one memory pass.
//! - Per-parse 256-entry shape key-prediction table matching raw `"key":` bytes in one `memcmp`.
//! - Exact-capacity `temp_roots`-staged `parse_array` (zero array resizes or over-allocation).
//! - Serializer lives in `crate::json_stringify`.
//!
//! @ref LLP 0001#3-core-vm-architecture — fast JSON parser & serializer
//! @ref LLP 0008#12-targeted-rust-native-optimizations — direct-nursery Rust JSON fast paths

pub use crate::json_stringify::{json_stringify, json_stringify_full};

use crate::object::{
    alloc_array, alloc_object_with_proto, object_inline_slots_mut, put_own_prop_unchecked,
};
use crate::shape::{PROP_DEFAULT, PROP_ENUMERABLE};
use crate::vm::Vm;
use ibex_heap::{
    ArrayCell, CellHeader, CellKind, DoubleArrayCell, ElementsKind, ObjectCell, SmallValueArrayCell,
};
use ibex_value::{HeapPtr32, SmallValue, Value};

pub fn json_parse(vm: &mut Vm, input: &str) -> Result<Value, Value> {
    json_parse_bytes(vm, input.as_bytes())
}

/// Parse JSON from arbitrary UTF-16 code units (preserving unescaped lone surrogates per ES2024).
pub fn json_parse_utf16(vm: &mut Vm, units: &[u16]) -> Result<Value, Value> {
    let wtf8 = crate::string::encode_utf16_to_wtf8(units);
    json_parse_bytes_inner(vm, &wtf8, true)
}

/// Full ECMA-262 `JSON.parse(text, reviver?)` with optional bottom-up `reviver(key, value)`.
///
/// @ref LLP 0015#42-honest-crust-kernel-tcb--sound-short-borrow-locala-api-piloted-first — Local<'a> + VmScratch 3-file pilot (json)
pub fn json_parse_with_reviver(vm: &mut Vm, parsed: Value, reviver: Value) -> Result<Value, Value> {
    if !crate::proxy::is_callable(vm, reviver) {
        return Ok(parsed);
    }
    let mut scope = vm.root_scope();
    let h_parsed = scope.root(parsed);
    let h_rev = scope.root(reviver);
    let op = scope.vm_ref().roots.intrinsics.object_proto;
    let holder = alloc_object_with_proto(scope.vm(), op, 2)
        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
    let h_holder = scope.root(Value::from_object(holder));
    let a_empty = scope.vm().roots.atoms.intern("");
    let parsed_live = scope.get_local(h_parsed).value();
    let holder_ptr = scope.get_ptr(h_holder);
    put_own_prop_unchecked(scope.vm(), holder_ptr, a_empty, parsed_live)
        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
    internalize_json_property(&mut scope, h_rev, h_holder, a_empty, 0)
}

fn create_data_prop_best_effort(
    vm: &mut Vm,
    target: Value,
    key_atom: u32,
    val: Value,
) -> Result<(), Value> {
    let mut scope = vm.root_scope();
    let h_t = scope.root(target);
    let h_v = scope.root(val);
    let op = scope.vm_ref().roots.intrinsics.object_proto;
    let desc = alloc_object_with_proto(scope.vm(), op, 4)
        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
    let h_d = scope.root(Value::from_object(desc));
    let a_val = scope.vm().roots.atoms.intern("value");
    let a_w = scope.vm().roots.atoms.intern("writable");
    let a_e = scope.vm().roots.atoms.intern("enumerable");
    let a_c = scope.vm().roots.atoms.intern("configurable");
    let dp = scope.get_ptr(h_d);
    let vv = scope.get(h_v);
    let _ = put_own_prop_unchecked(scope.vm(), dp, a_val, vv);
    let dp = scope.get_ptr(h_d);
    let _ = put_own_prop_unchecked(scope.vm(), dp, a_w, Value::TRUE);
    let dp = scope.get_ptr(h_d);
    let _ = put_own_prop_unchecked(scope.vm(), dp, a_e, Value::TRUE);
    let dp = scope.get_ptr(h_d);
    let _ = put_own_prop_unchecked(scope.vm(), dp, a_c, Value::TRUE);
    let key_s = scope
        .vm()
        .get_atom_str_cell(key_atom)
        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
    let h_k = scope.root(Value::from_string(key_s));
    let tv = scope.get(h_t);
    let kv = scope.get(h_k);
    let dv = scope.get(h_d);
    if crate::proxy::is_proxy(scope.vm_ref(), tv) {
        let _ = crate::proxy::proxy_define_property(scope.vm(), tv.as_ptr().unwrap(), kv, dv)?;
        return Ok(());
    }
    let _ = crate::descriptor::builtin_define_property(scope.vm(), tv, kv, dv);
    scope.vm().state.exception = Value::UNDEFINED;
    scope.vm().roots.pending_exception = Value::UNDEFINED;
    Ok(())
}

fn delete_prop_best_effort(vm: &mut Vm, target: Value, atom: u32) -> Result<(), Value> {
    if crate::proxy::is_proxy(vm, target) {
        let _ = crate::proxy::proxy_delete(vm, target.as_ptr().unwrap(), atom)?;
        return Ok(());
    }
    crate::object::delete_prop_by_atom(vm, target, atom);
    Ok(())
}

fn internalize_json_property<'s>(
    parent: &mut crate::root::RootScope<'s>,
    h_rev: crate::root::Handle<'s>,
    h_holder: crate::root::Handle<'s>,
    name_atom: u32,
    depth: usize,
) -> Result<Value, Value> {
    if depth > 512 {
        return Err(parent
            .vm()
            .make_range_error("JSON.parse: maximum reviver depth exceeded"));
    }
    let holder = parent.get_local(h_holder).value();
    let val = crate::object::get_prop_result(parent.vm(), holder, name_atom, None)?;
    let mut scope = parent.sub_scope();
    let h_val = scope.root(val);
    if val.is_object() {
        let is_arr = crate::es2024_wave2::is_array_es2024(scope.vm(), val)?;
        if is_arr {
            let v_live = scope.get_local(h_val).value();
            let len = crate::array_generic::to_length(scope.vm(), v_live)?;
            for i in 0..len {
                let key_s = i.to_string();
                let k_atom = scope.vm().roots.atoms.intern(&key_s);
                let new_el =
                    internalize_json_property(&mut scope, h_rev, h_val, k_atom, depth + 1)?;
                let v_live = scope.get_local(h_val).value();
                if new_el.is_undefined() {
                    delete_prop_best_effort(scope.vm(), v_live, k_atom)?;
                } else {
                    create_data_prop_best_effort(scope.vm(), v_live, k_atom, new_el)?;
                }
            }
        } else {
            let v_live = scope.get_local(h_val).value();
            let mut keys: crate::root::VmScratch<u32> = crate::root::VmScratch::new();
            let collect_res: Result<(), Value> = (|| {
                if crate::proxy::is_proxy(scope.vm_ref(), v_live) {
                    let ka = crate::es2024_ops::builtin_object_keys_proxy(scope.vm(), v_live, 0)?;
                    let kp = ka.as_ptr().unwrap();
                    let klen = crate::array::array_len(scope.vm_ref(), kp);
                    for i in 0..klen {
                        let kv = crate::array::array_get(scope.vm_ref(), kp, i);
                        if kv.is_string() {
                            let a = {
                                let v = scope.vm();
                                unsafe { v.roots.atoms.intern_heap_string(&v.heap, kv.as_ptr().unwrap()) }
                            };
                            keys.try_push(&mut scope.vm().heap, a)
                                .map_err(|_| scope.vm().make_range_error("out of memory"))?;
                        }
                    }
                } else {
                    let ptr = v_live.as_ptr().unwrap();
                    let hdr = unsafe { *(scope.vm_ref().heap.ptr_to_raw(ptr) as *const CellHeader) };
                    if hdr.kind() == Some(CellKind::Object) {
                        let ordered = crate::descriptor::order_own_prop_keys(
                            &scope.vm_ref().roots.atoms,
                            scope.vm_ref().shapes.own_keys_in_order(hdr.extra),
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
                Ok(())
            })();
            if let Err(e) = collect_res {
                keys.release(&mut scope.vm().heap);
                return Err(e);
            }
            for k_atom in keys.into_iter_releasing(&mut scope.vm().heap) {
                let new_el =
                    internalize_json_property(&mut scope, h_rev, h_val, k_atom, depth + 1)?;
                let obj_live = scope.get_local(h_val).value();
                if new_el.is_undefined() {
                    delete_prop_best_effort(scope.vm(), obj_live, k_atom)?;
                } else {
                    create_data_prop_best_effort(scope.vm(), obj_live, k_atom, new_el)?;
                }
            }
        }
    }
    let key_ptr = scope
        .vm()
        .get_atom_str_cell(name_atom)
        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
    let rev_fn = scope.get_local(h_rev).value();
    let holder_live = scope.get_local(h_holder).value();
    let val_live = scope.get_local(h_val).value();
    scope.vm().call_value(
        rev_fn,
        holder_live,
        &[Value::from_string(key_ptr), val_live],
    )
}

/// @ref LLP 0007.011#21-jsonparse--jsonstringify-fast-paths-cratesibex-vmsrcjsonrs-json_stringifyrs-vmrs — compact stack-zeroed JSON parser caches
pub fn json_parse_bytes(vm: &mut Vm, bytes: &[u8]) -> Result<Value, Value> {
    json_parse_bytes_inner(vm, bytes, false)
}

fn json_parse_bytes_inner(vm: &mut Vm, bytes: &[u8], allow_wtf8: bool) -> Result<Value, Value> {
    let mut p = Parser {
        bytes,
        pos: 0,
        depth: 0,
        allow_wtf8,
        key_cache: [(0, 0, 0); 32],
        trans_cache: [(0, 0, 0, 0); 32],
        key_pred: [KeyPred::EMPTY; 64],
    };
    let val = p.parse_value(vm)?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(vm.make_error_with_proto(
            vm.roots.intrinsics.syntax_error_proto,
            "SyntaxError",
            "JSON.parse: unexpected trailing data",
        ));
    }
    Ok(val)
}

enum JsonDecodedStr {
    Utf8(String),
    Utf16(Vec<u16>),
}

impl JsonDecodedStr {
    #[inline]
    fn ensure_utf16(&mut self) -> &mut Vec<u16> {
        if let Self::Utf8(s) = self {
            *self = Self::Utf16(s.encode_utf16().collect());
        }
        match self {
            Self::Utf16(v) => v,
            Self::Utf8(_) => unreachable!(),
        }
    }
    #[inline]
    fn push_str(&mut self, s: &str) {
        match self {
            Self::Utf8(out) => out.push_str(s),
            Self::Utf16(out) => out.extend(s.encode_utf16()),
        }
    }
    #[inline]
    fn push_char(&mut self, c: char) {
        match self {
            Self::Utf8(out) => out.push(c),
            Self::Utf16(out) => {
                let mut buf = [0u16; 2];
                out.extend_from_slice(c.encode_utf16(&mut buf));
            }
        }
    }
    #[inline]
    fn push_u16(&mut self, u: u16) {
        self.ensure_utf16().push(u);
    }
    #[inline]
    fn push_u16_slice(&mut self, units: &[u16]) {
        self.ensure_utf16().extend_from_slice(units);
    }
}

#[derive(Copy, Clone)]
struct KeyPred {
    parent_shape: u32,
    raw_start: u32,
    next_shape: u32,
    raw_len: u16,
    slot: u16,
}

impl KeyPred {
    const EMPTY: Self = Self {
        parent_shape: 0,
        raw_start: 0,
        next_shape: 0,
        raw_len: 0,
        slot: 0,
    };
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
    allow_wtf8: bool,
    /// Open-addressed cache mapping `(start, len)` of a previously seen JSON key slice -> `atom_id`.
    key_cache: [(u32, u16, u32); 32],
    /// Open-addressed shape transition cache `(cur_shape, atom) -> (next_shape, slot)`.
    trans_cache: [(u32, u32, u32, u16); 32],
    /// Per-parse direct-mapped key predictor: `parent_shape -> expected raw "\"key\":" slice + (next_shape, slot)`.
    key_pred: [KeyPred; 64],
}

impl<'a> Parser<'a> {
    #[inline(always)]
    fn skip_ws(&mut self) {
        if self.pos < self.bytes.len() && self.bytes[self.pos] > b' ' {
            return;
        }
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\n' | b'\r' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn syntax_err(&self, vm: &mut Vm, msg: &str) -> Value {
        vm.make_error_with_proto(vm.roots.intrinsics.syntax_error_proto, "SyntaxError", msg)
    }

    fn parse_value(&mut self, vm: &mut Vm) -> Result<Value, Value> {
        self.skip_ws();
        if self.pos >= self.bytes.len() {
            return Err(self.syntax_err(vm, "JSON.parse: unexpected end of input"));
        }
        match self.bytes[self.pos] {
            b'{' => {
                if self.depth >= 512 {
                    return Err(vm.make_range_error("JSON.parse: maximum nesting depth exceeded"));
                }
                self.depth += 1;
                let r = self.parse_object(vm);
                self.depth -= 1;
                r
            }
            b'[' => {
                if self.depth >= 512 {
                    return Err(vm.make_range_error("JSON.parse: maximum nesting depth exceeded"));
                }
                self.depth += 1;
                let r = self.parse_array(vm);
                self.depth -= 1;
                r
            }
            b'"' => {
                let s = self.parse_string_val(vm)?;
                Ok(Value::from_string(s))
            }
            b't' => {
                if self.bytes[self.pos..].starts_with(b"true") {
                    self.pos += 4;
                    Ok(Value::TRUE)
                } else {
                    Err(self.syntax_err(vm, "JSON.parse: invalid token"))
                }
            }
            b'f' => {
                if self.bytes[self.pos..].starts_with(b"false") {
                    self.pos += 5;
                    Ok(Value::FALSE)
                } else {
                    Err(self.syntax_err(vm, "JSON.parse: invalid token"))
                }
            }
            b'n' => {
                if self.bytes[self.pos..].starts_with(b"null") {
                    self.pos += 4;
                    Ok(Value::NULL)
                } else {
                    Err(self.syntax_err(vm, "JSON.parse: invalid token"))
                }
            }
            b'-' | b'0'..=b'9' => self.parse_number(vm),
            _ => Err(self.syntax_err(vm, "JSON.parse: unexpected character")),
        }
    }

    fn parse_object(&mut self, vm: &mut Vm) -> Result<Value, Value> {
        self.pos += 1; // '{'
        let obj = alloc_object_nursery_json(vm, vm.roots.intrinsics.object_proto, 8)
            .map_err(|_| vm.make_range_error("out of memory"))?;
        let saved = vm.push_root(Value::from_object(obj));
        self.skip_ws();
        if self.pos < self.bytes.len() && self.bytes[self.pos] == b'}' {
            self.pos += 1;
            let res = vm.root_at(saved);
            vm.pop_roots(saved);
            return Ok(res);
        }
        let mut cur_shape = vm.shapes.root_shape_id();
        let mut fast_inline = true;
        loop {
            self.skip_ws();
            // Shape-guided key prediction: inline word-wise memcmp on raw `"key":` skips scanning, FNV, and trans_cache!
            // @ref LLP 0007.012#22-tight-jsonparse-hot-loop-cratesibex-vmsrcjsonrs — inline word-wise key compare & deferred shape write
            if fast_inline {
                let pred = self.key_pred[(cur_shape as usize) & 63];
                let plen = pred.raw_len as usize;
                let rstart = pred.raw_start as usize;
                if plen > 0
                    && pred.parent_shape == cur_shape
                    && self.pos + plen <= self.bytes.len()
                    && bytes_eq_short(
                        &self.bytes[self.pos..self.pos + plen],
                        &self.bytes[rstart..rstart + plen],
                    )
                {
                    self.pos += plen;
                    let val = match self.parse_value(vm) {
                        Ok(v) => v,
                        Err(e) => {
                            vm.pop_roots(saved);
                            return Err(e);
                        }
                    };
                    if store_inline_slot_deferred(vm, saved, pred.slot, val).is_err() {
                        vm.pop_roots(saved);
                        return Err(vm.make_range_error("out of memory"));
                    }
                    cur_shape = pred.next_shape;
                    self.skip_ws();
                    if self.pos < self.bytes.len() && self.bytes[self.pos] == b',' {
                        self.pos += 1;
                        continue;
                    }
                    if self.pos < self.bytes.len() && self.bytes[self.pos] == b'}' {
                        self.pos += 1;
                        break;
                    }
                    vm.pop_roots(saved);
                    return Err(self.syntax_err(vm, "JSON.parse: expected ',' or '}'"));
                }
            }

            if self.pos >= self.bytes.len() || self.bytes[self.pos] != b'"' {
                vm.pop_roots(saved);
                return Err(self.syntax_err(vm, "JSON.parse: expected string key"));
            }
            let key_raw_start = self.pos;
            let (atom, had_escape) = match self.parse_key_atom(vm) {
                Ok(a) => a,
                Err(e) => {
                    vm.pop_roots(saved);
                    return Err(e);
                }
            };
            self.skip_ws();
            if self.pos >= self.bytes.len() || self.bytes[self.pos] != b':' {
                vm.pop_roots(saved);
                return Err(self.syntax_err(vm, "JSON.parse: expected ':'"));
            }
            self.pos += 1;
            let key_raw_len = self.pos - key_raw_start;
            let val = match self.parse_value(vm) {
                Ok(v) => v,
                Err(e) => {
                    vm.pop_roots(saved);
                    return Err(e);
                }
            };
            if fast_inline {
                let tslot = ((cur_shape.wrapping_mul(31) ^ atom) as usize) & 31;
                let (cs, ca, ns, sl) = self.trans_cache[tslot];
                let hit = if cs == cur_shape && ca == atom && ns != 0 {
                    Some((ns, sl))
                } else if vm.shapes.lookup(cur_shape, atom).is_none() {
                    if let Some((next_shape, slot)) =
                        vm.shapes.transition_add(cur_shape, atom, PROP_DEFAULT)
                        && slot < 8
                    {
                        let slot = slot as u16;
                        self.trans_cache[tslot] = (cur_shape, atom, next_shape, slot);
                        Some((next_shape, slot))
                    } else {
                        None
                    }
                } else {
                    None
                };
                if let Some((next_shape, slot)) = hit {
                    if !had_escape && key_raw_len <= 64 && key_raw_start <= u32::MAX as usize {
                        self.key_pred[(cur_shape as usize) & 63] = KeyPred {
                            parent_shape: cur_shape,
                            raw_start: key_raw_start as u32,
                            next_shape,
                            raw_len: key_raw_len as u16,
                            slot,
                        };
                    }
                    if store_inline_slot_deferred(vm, saved, slot, val).is_err() {
                        vm.pop_roots(saved);
                        return Err(vm.make_range_error("out of memory"));
                    }
                    cur_shape = next_shape;
                } else {
                    fast_inline = false;
                    let cur_obj = vm.root_at(saved).as_ptr().unwrap();
                    unsafe {
                        (*(vm.heap.ptr_to_raw(cur_obj) as *mut ObjectCell)).header.extra =
                            cur_shape;
                    }
                    if put_own_prop_unchecked(vm, cur_obj, atom, val).is_err() {
                        vm.pop_roots(saved);
                        return Err(vm.make_range_error("out of memory"));
                    }
                }
            } else {
                let cur_obj = vm.root_at(saved).as_ptr().unwrap();
                if put_own_prop_unchecked(vm, cur_obj, atom, val).is_err() {
                    vm.pop_roots(saved);
                    return Err(vm.make_range_error("out of memory"));
                }
            }
            self.skip_ws();
            if self.pos < self.bytes.len() && self.bytes[self.pos] == b',' {
                self.pos += 1;
                continue;
            }
            if self.pos < self.bytes.len() && self.bytes[self.pos] == b'}' {
                self.pos += 1;
                break;
            }
            vm.pop_roots(saved);
            return Err(self.syntax_err(vm, "JSON.parse: expected ',' or '}'"));
        }
        let res = vm.root_at(saved);
        if fast_inline {
            let cur_obj = res.as_ptr().unwrap();
            unsafe {
                (*(vm.heap.ptr_to_raw(cur_obj) as *mut ObjectCell)).header.extra = cur_shape;
            }
        }
        vm.pop_roots(saved);
        Ok(res)
    }

    fn parse_array(&mut self, vm: &mut Vm) -> Result<Value, Value> {
        self.pos += 1; // '['
        self.skip_ws();
        if self.pos < self.bytes.len() && self.bytes[self.pos] == b']' {
            self.pos += 1;
            let arr = alloc_array(vm, 0, ElementsKind::PackedDouble)
                .map_err(|_| vm.make_range_error("out of memory"))?;
            return Ok(Value::from_object(arr));
        }
        // Stage parsed elements directly in `vm.roots.temp_roots` so every element stays
        // GC-rooted during recursive parsing, then allocate ONE exact-sized array at `]`.
        let elem_base = vm.roots.handles.len();
        let mut all_numbers = true;
        loop {
            let val = match self.parse_value(vm) {
                Ok(v) => v,
                Err(e) => {
                    vm.pop_roots(elem_base);
                    return Err(e);
                }
            };
            if !val.is_number() {
                all_numbers = false;
            }
            if (vm.roots.handles.len() - elem_base).saturating_mul(8) >= vm.heap.max_heap_bytes {
                vm.pop_roots(elem_base);
                return Err(vm.make_range_error("out of memory"));
            }
            vm.push_root(val);
            self.skip_ws();
            if self.pos < self.bytes.len() && self.bytes[self.pos] == b',' {
                self.pos += 1;
                continue;
            }
            if self.pos < self.bytes.len() && self.bytes[self.pos] == b']' {
                self.pos += 1;
                break;
            }
            vm.pop_roots(elem_base);
            return Err(self.syntax_err(vm, "JSON.parse: expected ',' or ']'"));
        }

        let count = vm.roots.handles.len() - elem_base;
        let kind = if all_numbers {
            ElementsKind::PackedDouble
        } else {
            ElementsKind::PackedValues
        };
        let arr = alloc_array(vm, count, kind).map_err(|_| {
            vm.pop_roots(elem_base);
            vm.make_range_error("out of memory")
        })?;
        let arr_root = vm.push_root(Value::from_object(arr));
        if all_numbers {
            let cur_arr = vm.root_at(arr_root).as_ptr().unwrap();
            unsafe {
                let base = vm.heap.cage_base();
                let ac = &mut *(base.add(cur_arr.raw() as usize) as *mut ArrayCell);
                ac.header.extra = count as u32;
                let storage = ac.storage;
                let da_raw = base.add(storage.raw() as usize);
                (*(da_raw as *mut DoubleArrayCell)).len = count as u32;
                let dst = da_raw.add(16) as *mut f64;
                for i in 0..count {
                    *dst.add(i) = vm.root_at(elem_base + i).as_f64_unchecked();
                }
            }
        } else {
            // Pack SmallValues one by one, publishing `ac.header.extra` and `sva.len` after each
            // slot so every initialized element is traced if a subsequent `pack_small_value` triggers GC.
            for i in 0..count {
                let v = vm.root_at(elem_base + i);
                let sv = match SmallValue::try_pack_inline(v) {
                    Ok(s) => s,
                    Err(_) => match vm.pack_small_value(v) {
                        Ok(s) => s,
                        Err(_) => {
                            vm.pop_roots(elem_base);
                            return Err(vm.make_range_error("out of memory"));
                        }
                    },
                };
                let cur_arr = vm.root_at(arr_root).as_ptr().unwrap();
                let storage = unsafe {
                    let base = vm.heap.cage_base();
                    let ac = &mut *(base.add(cur_arr.raw() as usize) as *mut ArrayCell);
                    let st = ac.storage;
                    let sva_raw = base.add(st.raw() as usize);
                    *(sva_raw.add(16 + i * 4) as *mut SmallValue) = sv;
                    let new_len = (i + 1) as u32;
                    (*(sva_raw as *mut SmallValueArrayCell)).len = new_len;
                    ac.header.extra = new_len;
                    st
                };
                if !vm.heap.is_nursery(storage) {
                    vm.heap.write_barrier_sv(storage, sv);
                }
            }
        }
        let res = vm.root_at(arr_root);
        vm.pop_roots(elem_base);
        Ok(res)
    }

    /// Fast path: open-addressed key-slice cache avoids HashMap lookups on repeated JSON keys!
    #[inline]
    fn parse_key_atom(&mut self, vm: &mut Vm) -> Result<(u32, bool), Value> {
        self.pos += 1; // opening '"'
        let start = self.pos;
        let mut h: u32 = 0x811c_9dc5;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                let slice = &self.bytes[start..self.pos];
                let len = slice.len();
                self.pos += 1;
                let slot = (h as usize) & 31;
                let (cs, cl, catom) = self.key_cache[slot];
                let cs = cs as usize;
                let cl = cl as usize;
                if cl == len && cl > 0 && bytes_eq_short(&self.bytes[cs..cs + cl], slice) {
                    return Ok((catom, false));
                }
                let atom = match core::str::from_utf8(slice) {
                    Ok(s) => vm.roots.atoms.intern(s),
                    Err(_) if self.allow_wtf8 => {
                        let units = crate::string::decode_wtf8_to_utf16(slice)
                            .ok_or_else(|| self.syntax_err(vm, "JSON.parse: invalid UTF-8 in key"))?;
                        vm.roots.atoms.intern_utf16(&units)
                    }
                    Err(_) => return Err(self.syntax_err(vm, "JSON.parse: invalid UTF-8 in key")),
                };
                if start <= u32::MAX as usize && len <= u16::MAX as usize {
                    self.key_cache[slot] = (start as u32, len as u16, atom);
                }
                return Ok((atom, false));
            }
            if b == b'\\' || b < 0x20 {
                self.pos = start - 1;
                let atom = match self.parse_escaped_string(vm)? {
                    JsonDecodedStr::Utf8(s) => vm.roots.atoms.intern(&s),
                    JsonDecodedStr::Utf16(u) => vm.roots.atoms.intern_utf16(&u),
                };
                return Ok((atom, true));
            }
            h ^= b as u32;
            h = h.wrapping_mul(0x0100_0193);
            self.pos += 1;
        }
        Err(self.syntax_err(vm, "JSON.parse: unterminated string"))
    }

    fn parse_string_val(&mut self, vm: &mut Vm) -> Result<HeapPtr32, Value> {
        self.pos += 1; // opening '"'
        let start = self.pos;
        let (rel, all_ascii) = scan_json_string_ascii(&self.bytes[start..]);
        let end = start + rel;
        if end >= self.bytes.len() {
            self.pos = self.bytes.len();
            return Err(self.syntax_err(vm, "JSON.parse: unterminated string"));
        }
        match self.bytes[end] {
            b'"' => {
                let slice = &self.bytes[start..end];
                self.pos = end + 1;
                if all_ascii {
                    alloc_ascii_nursery_json(vm, slice)
                        .map_err(|_| vm.make_range_error("out of memory"))
                } else {
                    match core::str::from_utf8(slice) {
                        Ok(s) => vm
                            .alloc_str(s)
                            .map_err(|_| vm.make_range_error("out of memory")),
                        Err(_) if self.allow_wtf8 => {
                            let units = crate::string::decode_wtf8_to_utf16(slice)
                                .ok_or_else(|| self.syntax_err(vm, "JSON.parse: invalid UTF-8"))?;
                            vm.alloc_utf16(&units)
                                .map_err(|_| vm.make_range_error("out of memory"))
                        }
                        Err(_) => Err(self.syntax_err(vm, "JSON.parse: invalid UTF-8")),
                    }
                }
            }
            b'\\' => {
                self.pos = start - 1;
                match self.parse_escaped_string(vm)? {
                    JsonDecodedStr::Utf8(s) => vm
                        .alloc_str(&s)
                        .map_err(|_| vm.make_range_error("out of memory")),
                    JsonDecodedStr::Utf16(u) => vm
                        .alloc_utf16(&u)
                        .map_err(|_| vm.make_range_error("out of memory")),
                }
            }
            _ => {
                self.pos = end;
                Err(self.syntax_err(vm, "JSON.parse: unescaped control character"))
            }
        }
    }

    fn parse_escaped_string(&mut self, vm: &mut Vm) -> Result<JsonDecodedStr, Value> {
        self.pos += 1; // opening '"'
        let mut out = JsonDecodedStr::Utf8(String::new());
        while self.pos < self.bytes.len() {
            let rel = crate::simd::find_json_special(&self.bytes[self.pos..]);
            if rel > 0 {
                let chunk = &self.bytes[self.pos..self.pos + rel];
                match core::str::from_utf8(chunk) {
                    Ok(s) => out.push_str(s),
                    Err(_) if self.allow_wtf8 => {
                        let units = crate::string::decode_wtf8_to_utf16(chunk)
                            .ok_or_else(|| self.syntax_err(vm, "JSON.parse: bad UTF-8"))?;
                        out.push_u16_slice(&units);
                    }
                    Err(_) => return Err(self.syntax_err(vm, "JSON.parse: bad UTF-8")),
                }
                self.pos += rel;
            }
            if self.pos >= self.bytes.len() {
                break;
            }
            let b = self.bytes[self.pos];
            self.pos += 1;
            if b == b'"' {
                return Ok(out);
            }
            if b == b'\\' {
                if self.pos >= self.bytes.len() {
                    return Err(self.syntax_err(vm, "JSON.parse: incomplete escape"));
                }
                let esc = self.bytes[self.pos];
                self.pos += 1;
                match esc {
                    b'"' => out.push_char('"'),
                    b'\\' => out.push_char('\\'),
                    b'/' => out.push_char('/'),
                    b'b' => out.push_char('\u{0008}'),
                    b'f' => out.push_char('\u{000c}'),
                    b'n' => out.push_char('\n'),
                    b'r' => out.push_char('\r'),
                    b't' => out.push_char('\t'),
                    b'u' => {
                        if self.pos + 4 > self.bytes.len() {
                            return Err(self.syntax_err(vm, "JSON.parse: bad \\u escape"));
                        }
                        let hex = core::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
                            .map_err(|_| self.syntax_err(vm, "JSON.parse: bad \\u escape"))?;
                        if !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                            return Err(self.syntax_err(vm, "JSON.parse: bad \\u hex"));
                        }
                        let code = u32::from_str_radix(hex, 16)
                            .map_err(|_| self.syntax_err(vm, "JSON.parse: bad \\u hex"))?;
                        self.pos += 4;
                        if (0xD800..=0xDBFF).contains(&code)
                            && self.pos + 6 <= self.bytes.len()
                            && self.bytes[self.pos] == b'\\'
                            && self.bytes[self.pos + 1] == b'u'
                        {
                            let lo_hex =
                                core::str::from_utf8(&self.bytes[self.pos + 2..self.pos + 6])
                                    .unwrap_or("");
                            if lo_hex.bytes().all(|b| b.is_ascii_hexdigit())
                                && let Ok(lo) = u32::from_str_radix(lo_hex, 16)
                                && (0xDC00..=0xDFFF).contains(&lo)
                            {
                                self.pos += 6;
                                let combined = 0x10000 + ((code - 0xD800) << 10) + (lo - 0xDC00);
                                if let Some(ch) = char::from_u32(combined) {
                                    out.push_char(ch);
                                }
                                continue;
                            }
                        }
                        if let Some(ch) = char::from_u32(code) {
                            out.push_char(ch);
                        } else {
                            out.push_u16(code as u16);
                        }
                    }
                    _ => return Err(self.syntax_err(vm, "JSON.parse: invalid escape")),
                }
            } else {
                return Err(self.syntax_err(vm, "JSON.parse: unescaped control character"));
            }
        }
        Err(self.syntax_err(vm, "JSON.parse: unterminated string"))
    }

    #[inline]
    fn parse_number(&mut self, vm: &mut Vm) -> Result<Value, Value> {
        const POW10: [f64; 23] = [
            1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15,
            1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22,
        ];
        let start = self.pos;
        let mut fast_ok = true;
        let mut neg = false;
        if self.bytes[self.pos] == b'-' {
            neg = true;
            self.pos += 1;
        }
        let digit_start = self.pos;
        let mut mant: u64 = 0;
        let mut sig_digits: usize = 0;
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
            let d = (self.bytes[self.pos] - b'0') as u64;
            if fast_ok && (mant != 0 || d != 0) {
                if sig_digits < 15 {
                    mant = mant * 10 + d;
                    sig_digits += 1;
                } else {
                    fast_ok = false;
                }
            }
            self.pos += 1;
        }
        if self.pos == digit_start {
            return Err(self.syntax_err(vm, "JSON.parse: invalid number"));
        }
        if self.bytes[digit_start] == b'0' && self.pos > digit_start + 1 {
            return Err(self.syntax_err(vm, "JSON.parse: leading zero not allowed"));
        }
        let mut frac_digits: usize = 0;
        if self.pos < self.bytes.len() && self.bytes[self.pos] == b'.' {
            self.pos += 1;
            let frac_start = self.pos;
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                let d = (self.bytes[self.pos] - b'0') as u64;
                if fast_ok && (mant != 0 || d != 0) {
                    if sig_digits < 15 {
                        mant = mant * 10 + d;
                        sig_digits += 1;
                    } else {
                        fast_ok = false;
                    }
                }
                self.pos += 1;
            }
            frac_digits = self.pos - frac_start;
            if frac_digits == 0 {
                return Err(self.syntax_err(vm, "JSON.parse: missing digits after decimal point"));
            }
            if frac_digits > 22 {
                fast_ok = false;
            }
        }
        if self.pos < self.bytes.len() && matches!(self.bytes[self.pos], b'e' | b'E') {
            fast_ok = false;
            self.pos += 1;
            if self.pos < self.bytes.len() && matches!(self.bytes[self.pos], b'+' | b'-') {
                self.pos += 1;
            }
            let exp_start = self.pos;
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
            if self.pos == exp_start {
                return Err(self.syntax_err(vm, "JSON.parse: missing exponent digits"));
            }
        }
        if fast_ok {
            let mut n = mant as f64;
            if frac_digits > 0 {
                n /= POW10[frac_digits];
            }
            if neg {
                n = -n;
            }
            return Ok(Value::from_f64(n));
        }
        let s = core::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| self.syntax_err(vm, "JSON.parse: invalid number"))?;
        let n: f64 = s
            .parse()
            .map_err(|_| self.syntax_err(vm, "JSON.parse: invalid number"))?;
        Ok(Value::from_f64(n))
    }
}

#[inline(always)]
fn bytes_eq_short(a: &[u8], b: &[u8]) -> bool {
    let len = a.len();
    if len != b.len() {
        return false;
    }
    let mut pa = a.as_ptr();
    let mut pb = b.as_ptr();
    let mut rem = len;
    unsafe {
        while rem >= 8 {
            if core::ptr::read_unaligned(pa as *const u64)
                != core::ptr::read_unaligned(pb as *const u64)
            {
                return false;
            }
            pa = pa.add(8);
            pb = pb.add(8);
            rem -= 8;
        }
        if rem >= 4 {
            if core::ptr::read_unaligned(pa as *const u32)
                != core::ptr::read_unaligned(pb as *const u32)
            {
                return false;
            }
            pa = pa.add(4);
            pb = pb.add(4);
            rem -= 4;
        }
        while rem > 0 {
            if *pa != *pb {
                return false;
            }
            pa = pa.add(1);
            pb = pb.add(1);
            rem -= 1;
        }
    }
    true
}

/// Fast nursery bump-allocation for ASCII JSON strings (`<= 1024` B) avoiding `Heap::alloc_gc` sync.
///
/// @ref LLP 0007.010#2-nursery-direct-jsonparse-native-getter-pics-and-zero-alloc-url_parser — nursery-direct JSON string & object alloc
#[inline(always)]
fn alloc_ascii_nursery_json(vm: &mut Vm, slice: &[u8]) -> Result<HeapPtr32, ibex_heap::OutOfMemory> {
    let len = slice.len();
    if len == 0 && !vm.roots.empty_str.is_null() {
        return Ok(vm.roots.empty_str);
    }
    if len == 1 && !vm.state.ascii_chars.is_null() {
        let b = slice[0];
        if b < 128 {
            let p = unsafe { *vm.state.ascii_chars.add(b as usize) };
            if !p.is_null() {
                return Ok(p);
            }
        }
    }
    if !vm.heap.gc_stress && !vm.heap.is_poisoned() && len <= 1024 {
        let sz = ibex_heap::string_inline_size(len) as u32;
        let off = vm.state.nursery_ptr;
        let next = off.wrapping_add(sz);
        if next <= vm.state.nursery_end {
            vm.state.nursery_ptr = next;
            vm.heap.nursery_ptr = next;
            unsafe {
                let raw = vm.state.cage_base.add(off as usize);
                let cell = raw as *mut ibex_heap::StringInlineCell;
                (*cell).header = ibex_heap::CellHeader::new(
                    ibex_heap::CellKind::StringInline,
                    0,
                    0,
                    len as u32,
                );
                (*cell).hash = 0;
                (*cell).byte_len = len as u32;
                let dst = raw.add(core::mem::size_of::<ibex_heap::StringInlineCell>());
                let src = slice.as_ptr();
                if len <= 32 {
                    let mut i = 0usize;
                    while i + 8 <= len {
                        core::ptr::write_unaligned(
                            dst.add(i) as *mut u64,
                            core::ptr::read_unaligned(src.add(i) as *const u64),
                        );
                        i += 8;
                    }
                    if i + 4 <= len {
                        core::ptr::write_unaligned(
                            dst.add(i) as *mut u32,
                            core::ptr::read_unaligned(src.add(i) as *const u32),
                        );
                        i += 4;
                    }
                    while i < len {
                        *dst.add(i) = *src.add(i);
                        i += 1;
                    }
                } else {
                    core::ptr::copy_nonoverlapping(src, dst, len);
                }
            }
            return Ok(HeapPtr32::new(off));
        }
    }
    vm.alloc_ascii_fast(slice)
}

/// Fast nursery bump-allocation for 8-slot JSON `ObjectCell`s avoiding `Heap::alloc_gc` sync.
#[inline(always)]
fn alloc_object_nursery_json(
    vm: &mut Vm,
    proto: HeapPtr32,
    inline_cap: u16,
) -> Result<HeapPtr32, ibex_heap::OutOfMemory> {
    if !vm.heap.gc_stress && !vm.heap.is_poisoned() {
        let sz = ibex_heap::object_size(inline_cap) as u32;
        let off = vm.state.nursery_ptr;
        let next = off.wrapping_add(sz);
        if next <= vm.state.nursery_end {
            vm.state.nursery_ptr = next;
            vm.heap.nursery_ptr = next;
            let root_shape = vm.shapes.root_shape_id();
            unsafe {
                let raw = vm.state.cage_base.add(off as usize);
                let obj = raw as *mut ObjectCell;
                (*obj).header = ibex_heap::CellHeader::new(
                    ibex_heap::CellKind::Object,
                    0,
                    inline_cap,
                    root_shape,
                );
                (*obj).overflow = HeapPtr32::NULL;
                (*obj).proto = proto;
                let slots = core::slice::from_raw_parts_mut(
                    raw.add(core::mem::size_of::<ObjectCell>()) as *mut SmallValue,
                    inline_cap as usize,
                );
                slots.fill(SmallValue::EMPTY);
            }
            return Ok(HeapPtr32::new(off));
        }
    }
    alloc_object_with_proto(vm, proto, inline_cap)
}

#[inline(always)]
fn store_inline_slot_deferred(
    vm: &mut Vm,
    obj_root: usize,
    slot: u16,
    val: Value,
) -> Result<(), ibex_heap::OutOfMemory> {
    let sv = match SmallValue::try_pack_inline(val) {
        Ok(s) => s,
        Err(_) => {
            let vroot = vm.push_root(val);
            let s = vm.pack_small_value(val);
            vm.pop_roots(vroot);
            s?
        }
    };
    let cur_obj = vm.root_at(obj_root).as_ptr().unwrap();
    unsafe {
        let slots = object_inline_slots_mut(vm.heap.cage_base(), cur_obj);
        slots[slot as usize] = sv;
    }
    if !vm.heap.is_nursery(cur_obj) {
        vm.heap.write_barrier_sv(cur_obj, sv);
    }
    Ok(())
}

/// Single-pass SIMD scan finding the first JSON special byte (`< 0x20`, `"`, `\`)
/// while simultaneously tracking whether all preceding bytes are 7-bit ASCII (`< 0x80`).
#[inline]
pub(crate) fn scan_json_string_ascii(bytes: &[u8]) -> (usize, bool) {
    #[cfg(target_arch = "x86_64")]
    {
        if bytes.len() >= 16 {
            return unsafe { scan_json_string_ascii_sse2(bytes) };
        }
    }
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        if bytes.len() >= 16 {
            return unsafe { scan_json_string_ascii_neon(bytes) };
        }
    }
    scan_json_string_ascii_scalar(bytes)
}

#[inline]
fn scan_json_string_ascii_scalar(bytes: &[u8]) -> (usize, bool) {
    let mut hi: u8 = 0;
    for (i, &b) in bytes.iter().enumerate() {
        if b < 0x20 || b == b'"' || b == b'\\' {
            return (i, (hi & 0x80) == 0);
        }
        hi |= b;
    }
    (bytes.len(), (hi & 0x80) == 0)
}

#[cfg(target_arch = "x86_64")]
#[inline]
unsafe fn scan_json_string_ascii_sse2(bytes: &[u8]) -> (usize, bool) {
    use core::arch::x86_64::*;
    let len = bytes.len();
    let ptr = bytes.as_ptr();
    unsafe {
        let v_quote = _mm_set1_epi8(b'"' as i8);
        let v_bslash = _mm_set1_epi8(b'\\' as i8);
        let v_1f = _mm_set1_epi8(0x1f);
        let v_zero = _mm_setzero_si128();
        let mut i = 0usize;
        let mut non_ascii = false;
        while i + 16 <= len {
            let v = _mm_loadu_si128(ptr.add(i) as *const __m128i);
            let lt20 = _mm_andnot_si128(
                _mm_cmpgt_epi8(v, v_1f),
                _mm_cmpgt_epi8(v, _mm_set1_epi8(-1)),
            );
            // Unsigned `< 0x20`: signed byte in `[0, 0x1f]`
            let _ = v_zero;
            let special = _mm_or_si128(
                lt20,
                _mm_or_si128(_mm_cmpeq_epi8(v, v_quote), _mm_cmpeq_epi8(v, v_bslash)),
            );
            let smask = _mm_movemask_epi8(special) as u32;
            let himask = _mm_movemask_epi8(v) as u32;
            if smask != 0 {
                let tz = smask.trailing_zeros();
                let before_mask = (1u32 << tz) - 1;
                return (i + tz as usize, !non_ascii && (himask & before_mask) == 0);
            }
            if himask != 0 {
                non_ascii = true;
            }
            i += 16;
        }
        let (tail_rel, tail_ascii) = scan_json_string_ascii_scalar(&bytes[i..]);
        (i + tail_rel, !non_ascii && tail_ascii)
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline]
unsafe fn scan_json_string_ascii_neon(bytes: &[u8]) -> (usize, bool) {
    use core::arch::aarch64::*;
    let len = bytes.len();
    let ptr = bytes.as_ptr();
    unsafe {
        let v20 = vdupq_n_u8(0x20);
        let vquote = vdupq_n_u8(b'"');
        let vbslash = vdupq_n_u8(b'\\');
        let mut hi_acc = vdupq_n_u8(0);
        let mut i = 0usize;
        while i + 16 <= len {
            let v = vld1q_u8(ptr.add(i));
            let any = vorrq_u8(
                vcltq_u8(v, v20),
                vorrq_u8(vceqq_u8(v, vquote), vceqq_u8(v, vbslash)),
            );
            if vmaxvq_u8(any) != 0 {
                let nibbles = vshrn_n_u16(vreinterpretq_u16_u8(any), 4);
                let bits = vget_lane_u64(vreinterpret_u64_u8(nibbles), 0);
                let tz = (bits.trailing_zeros() as usize) >> 2;
                let mut ascii = (vmaxvq_u8(hi_acc) & 0x80) == 0;
                if ascii {
                    for k in 0..tz {
                        if (*ptr.add(i + k) & 0x80) != 0 {
                            ascii = false;
                            break;
                        }
                    }
                }
                return (i + tz, ascii);
            }
            hi_acc = vorrq_u8(hi_acc, v);
            i += 16;
        }
        let ascii_prefix = (vmaxvq_u8(hi_acc) & 0x80) == 0;
        let (tail_rel, tail_ascii) = scan_json_string_ascii_scalar(&bytes[i..]);
        (i + tail_rel, ascii_prefix && tail_ascii)
    }
}

#[inline]
pub(crate) fn write_escaped_ascii(out: &mut Vec<u8>, bytes: &[u8]) {
    let first = crate::simd::find_json_special(bytes);
    if first == bytes.len() {
        out.reserve(bytes.len() + 2);
        out.push(b'"');
        out.extend_from_slice(bytes);
        out.push(b'"');
        return;
    }
    const HEX: &[u8; 16] = b"0123456789abcdef";
    out.reserve(bytes.len() + 4);
    out.push(b'"');
    let mut start = 0;
    let mut i = first;
    loop {
        if i > start {
            out.extend_from_slice(&bytes[start..i]);
        }
        if i >= bytes.len() {
            break;
        }
        let b = bytes[i];
        match b {
            b'"' => out.extend_from_slice(b"\\\""),
            b'\\' => out.extend_from_slice(b"\\\\"),
            b'\n' => out.extend_from_slice(b"\\n"),
            b'\r' => out.extend_from_slice(b"\\r"),
            b'\t' => out.extend_from_slice(b"\\t"),
            0x08 => out.extend_from_slice(b"\\b"),
            0x0c => out.extend_from_slice(b"\\f"),
            _ => out.extend_from_slice(&[
                b'\\',
                b'u',
                b'0',
                b'0',
                HEX[(b >> 4) as usize],
                HEX[(b & 0xf) as usize],
            ]),
        }
        start = i + 1;
        if start >= bytes.len() {
            break;
        }
        i = start + crate::simd::find_json_special(&bytes[start..]);
    }
    out.push(b'"');
}

const DIGIT_PAIRS: &[u8; 200] = b"00010203040506070809\
10111213141516171819\
20212223242526272829\
30313233343536373839\
40414243444546474849\
50515253545556575859\
60616263646566676869\
70717273747576777879\
80818283848586878889\
90919293949596979899";

#[inline]
pub(crate) fn write_i64(out: &mut Vec<u8>, n: i64) {
    if n == 0 {
        out.push(b'0');
        return;
    }
    let mut u: u64 = if n < 0 {
        out.push(b'-');
        n.wrapping_neg() as u64
    } else {
        n as u64
    };
    let mut tmp = [0u8; 20];
    let mut i = 20;
    while u >= 100 {
        let d = ((u % 100) * 2) as usize;
        u /= 100;
        i -= 2;
        tmp[i] = DIGIT_PAIRS[d];
        tmp[i + 1] = DIGIT_PAIRS[d + 1];
    }
    if u < 10 {
        i -= 1;
        tmp[i] = b'0' + u as u8;
    } else {
        let d = (u * 2) as usize;
        i -= 2;
        tmp[i] = DIGIT_PAIRS[d];
        tmp[i + 1] = DIGIT_PAIRS[d + 1];
    }
    out.extend_from_slice(&tmp[i..]);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vm::VmConfig;

    #[test]
    fn json_parse_number_fast_path_matches_ieee754_exact() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let cases = [
            "0",
            "-0",
            "0.0",
            "-0.0",
            "1",
            "-1",
            "42",
            "3.14159265358979",
            "-3.14159265358979",
            "3.141592653589793",
            "3.14159265358979323846",
            "0.1",
            "0.2",
            "0.3",
            "0.000000123456789",
            "0.0000000000000000000001",
            "0.00000000000000000000001",
            "999999999999999",
            "-999999999999999",
            "999999999999999.0",
            "9007199254740991",
            "9007199254740992",
            "123456789012345.6",
            "1.000000000000000",
            "1.0000000000000001",
            "123.456789",
            "-0.0001",
            "1e10",
            "-2.5e-7",
            "1.7976931348623157e308",
        ];
        for s in cases {
            let parsed = json_parse(&mut vm, s).unwrap().as_f64().unwrap();
            let expected = s.parse::<f64>().unwrap();
            assert_eq!(parsed.to_bits(), expected.to_bits(), "mismatch for {s}");
        }
    }

    #[test]
    fn json_simd_string_roundtrip_escapes_and_utf8() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let long_ascii = "abcdefghijklmnopqrstuvwxyz0123456789".repeat(4);
        let input = format!(
            r#"{{"long":"{long_ascii}","esc":"hello \"world\" \\ \n\t\r\b\f\u0001 end","utf8":"café 日本語 🚀 {long_ascii}"}}"#
        );
        let val = json_parse(&mut vm, &input).unwrap();
        let out = json_stringify(&mut vm, val).unwrap();
        let out_str = vm.format_value(out);
        let val2 = json_parse(&mut vm, &out_str).unwrap();
        let out2 = json_stringify(&mut vm, val2).unwrap();
        assert_eq!(out_str, vm.format_value(out2));
    }

    #[test]
    fn json_parse_rejects_invalid_utf8_in_key() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let bad_key = b"{\"\xff\xfe\":1}";
        assert!(json_parse_bytes(&mut vm, bad_key).is_err());
    }

    #[test]
    fn scan_json_string_ascii_matches_scalar_all_alignments() {
        let mut buf = [b'x'; 128];
        for align in [0usize, 1, 7, 15, 16] {
            for len in [0usize, 1, 15, 16, 17, 31, 32, 48, 65] {
                let s = &mut buf[align..align + len];
                s.fill(b'a');
                assert_eq!(scan_json_string_ascii(s), (len, true));
                if len > 0 {
                    // Non-ASCII before quote
                    s[len - 1] = b'"';
                    assert_eq!(scan_json_string_ascii(s), (len - 1, true));
                    if len >= 2 {
                        s[0] = 0xC3;
                        assert_eq!(scan_json_string_ascii(s), (len - 1, false));
                        s[0] = b'a';
                    }
                    // Non-ASCII AFTER quote must NOT mark prefix non-ASCII!
                    if len >= 4 {
                        s[len / 2] = b'"';
                        s[len - 1] = 0xFF;
                        assert_eq!(
                            scan_json_string_ascii(s),
                            scan_json_string_ascii_scalar(s),
                            "after-quote non-ascii align={align} len={len}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn json_parse_mixed_array_gc_stress_and_dict_roundtrip() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        // Regression for P0 #1: mixed array containing strings/objects + non-SMI boxed doubles
        // under IBEX_GC_STRESS=1 must trace every previously initialized slot cleanly.
        let mixed_in = r#"["alpha",1.5,{"k":"beta"},-0.5,1700000000123,"gamma",3.25,[1,2.5,"z"]]"#;
        let parsed = json_parse(&mut vm, mixed_in).unwrap();
        let out_s = json_stringify(&mut vm, parsed).unwrap();
        assert_eq!(
            vm.format_value(out_s),
            r#"["alpha",1.5,{"k":"beta"},-0.5,1700000000123,"gamma",3.25,[1,2.5,"z"]]"#
        );
        // Dictionary-mode object (>64 properties) + StringInline <= 4 KiB roundtrip
        let op = vm.roots.intrinsics.object_proto;
        let big = alloc_object_with_proto(&mut vm, op, 8).unwrap();
        let r_big = vm.push_root(Value::from_object(big));
        for i in 0..70 {
            let k = vm.roots.atoms.intern(&format!("k{i}"));
            let bp = vm.root_at(r_big).as_ptr().unwrap();
            put_own_prop_unchecked(&mut vm, bp, k, Value::from_f64(i as f64)).unwrap();
        }
        let big_val = vm.root_at(r_big);
        let s_big = json_stringify(&mut vm, big_val).unwrap();
        let big_out = vm.format_value(s_big);
        assert!(big_out.contains("\"k0\":0") && big_out.contains("\"k69\":69"));
        let small = json_parse(&mut vm, &big_out).unwrap();
        let small_s = json_stringify(&mut vm, small).unwrap();
        assert_eq!(big_out, vm.format_value(small_s));
        // Extreme i64::MIN boundary (-2^63) in write_number_fast must not panic
        let neg_pow63 = Value::from_f64(-9_223_372_036_854_775_808.0);
        let s_min = json_stringify(&mut vm, neg_pow63).unwrap();
        assert!(!vm.format_value(s_min).is_empty());
        vm.pop_roots(r_big);
    }

    #[test]
    fn wave9_stringify_shape_overflow_and_nursery_allocs_under_gc_stress() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        // >32 distinct shapes in one JSON.stringify exercises inline-to-overflow shape cache spill
        let mut items = String::from("[");
        for i in 0..40 {
            if i > 0 {
                items.push(',');
            }
            items.push_str(&format!(r#"{{"s{i}":{i},"v":"ok_{i}"}}"#));
        }
        items.push(']');
        let parsed = json_parse(&mut vm, &items).unwrap();
        let out = json_stringify(&mut vm, parsed).unwrap();
        assert_eq!(vm.format_value(out), items);

        // Exercise alloc_native_fn (empty + non-empty name), alloc_array, and settle_promise
        // under both normal nursery bump-alloc and gc_stress fallback + major GC.
        for stress in [false, true] {
            vm.heap.gc_stress = stress;
            let nf_empty = crate::pic_cache::alloc_native_fn(&mut vm, 0, "", 0).unwrap();
            let nf_named = crate::pic_cache::alloc_native_fn(&mut vm, 0, "cb", 0).unwrap();
            let arr = crate::array::alloc_array(&mut vm, 8, ElementsKind::PackedValues).unwrap();
            let p = crate::promise::alloc_promise(&mut vm).unwrap();
            let r = vm.push_root(Value::from_object(p));
            let _ = vm.push_root(Value::from_object(nf_empty));
            let _ = vm.push_root(Value::from_object(nf_named));
            let _ = vm.push_root(Value::from_object(arr));
            // Trigger both inline-packable (SMI) and boxed-double settlement paths
            let p_live = vm.root_at(r).as_ptr().unwrap();
            crate::promise::settle_promise(&mut vm, p_live, 1, Value::from_f64(42.5)).unwrap();
            let _ = vm.heap.collect_major(&mut vm.roots);
            vm.shapes.bump_proto_epoch();
            vm.sync_state_from_heap();
            vm.pop_roots(r);
        }
    }
}
