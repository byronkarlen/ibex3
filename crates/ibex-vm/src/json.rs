//! Fast ASCII-first `JSON.parse` and `JSON.stringify` built directly on `ibex-vm` heap objects.
//!
//! - `JSON.parse`: 64-entry open-addressed key-slice -> `atom` cache + direct inline-slot
//!   object construction with zero per-key `String` allocations.
//! - `JSON.stringify`: per-call `shape_id -> pre-escaped key bytes + slot` cache eliminating
//!   per-object `own_keys_in_order` allocations and redundant key escaping!
//!
//! @ref LLP 0001#3-core-vm-architecture — fast JSON parser & serializer

use crate::object::{
    alloc_array, alloc_object_with_proto, array_push, object_inline_slots_mut,
    put_own_prop_unchecked,
};
use crate::shape::{PROP_DEFAULT, PROP_ENUMERABLE};
use crate::string::{heap_string_to_rust, js_f64_to_string, string_parts};
use crate::vm::Vm;
use ibex_heap::{CellHeader, CellKind, ElementsKind, ObjectCell};
use ibex_value::{HeapPtr32, Value};

pub fn json_parse(vm: &mut Vm, input: &str) -> Result<Value, Value> {
    json_parse_bytes(vm, input.as_bytes())
}

/// Full ECMA-262 `JSON.parse(text, reviver?)` with optional bottom-up `reviver(key, value)`.
pub fn json_parse_with_reviver(
    vm: &mut Vm,
    parsed: Value,
    reviver: Value,
) -> Result<Value, Value> {
    if !crate::proxy::is_callable(vm, reviver) {
        return Ok(parsed);
    }
    let saved = vm.push_root(parsed);
    let r_rev = vm.push_root(reviver);
    let op = vm.roots.intrinsics.object_proto;
    let holder = alloc_object_with_proto(vm, op, 2).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("out of memory")
    })?;
    let r_holder = vm.push_root(Value::from_object(holder));
    let a_empty = vm.roots.atoms.intern("");
    let parsed_live = vm.root_at(saved);
    put_own_prop_unchecked(vm, vm.root_at(r_holder).as_ptr().unwrap(), a_empty, parsed_live)
        .map_err(|_| {
            vm.pop_roots(saved);
            vm.make_range_error("out of memory")
        })?;
    let res = internalize_json_property(vm, r_rev, r_holder, "", a_empty, 0);
    vm.pop_roots(saved);
    res
}

fn internalize_json_property(
    vm: &mut Vm,
    r_rev: usize,
    r_holder: usize,
    name: &str,
    name_atom: u32,
    depth: usize,
) -> Result<Value, Value> {
    if depth > 512 {
        return Err(vm.make_range_error("JSON.parse: maximum reviver depth exceeded"));
    }
    let holder = vm.root_at(r_holder);
    let val = if let Some(hp) = holder.as_ptr().filter(|_| holder.is_object())
        && unsafe { *(vm.heap.ptr_to_raw(hp) as *const CellHeader) }.kind() == Some(CellKind::Array)
        && let Ok(idx) = name.parse::<usize>()
    {
        crate::array::array_get(vm, hp, idx)
    } else {
        crate::object::get_prop_result(vm, holder, name_atom, None)?
    };
    let r_val = vm.push_root(val);
    if val.is_object() {
        let ptr = val.as_ptr().unwrap();
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::Array) => {
                let len = crate::array::array_len(vm, ptr);
                for i in 0..len {
                    let key_s = i.to_string();
                    let k_atom = vm.roots.atoms.intern(&key_s);
                    let new_el =
                        internalize_json_property(vm, r_rev, r_val, &key_s, k_atom, depth + 1)
                            .inspect_err(|_| vm.pop_roots(r_val))?;
                    let arr_ptr = vm.root_at(r_val).as_ptr().unwrap();
                    if new_el.is_undefined() {
                        crate::array::array_delete(vm, arr_ptr, i).map_err(|_| {
                            vm.pop_roots(r_val);
                            vm.make_range_error("out of memory")
                        })?;
                    } else {
                        crate::array::array_set(vm, arr_ptr, i, new_el).map_err(|_| {
                            vm.pop_roots(r_val);
                            vm.make_range_error("out of memory")
                        })?;
                    }
                }
            }
            Some(CellKind::Object) => {
                let keys: Vec<(u32, String)> = crate::descriptor::order_own_prop_keys(
                    &vm.roots.atoms,
                    vm.shapes.own_keys_in_order(hdr.extra),
                )
                .into_iter()
                .filter(|&(a, d)| {
                    (d.attrs & PROP_ENUMERABLE) != 0
                        && !crate::collections::is_hidden_prop_key(vm.roots.atoms.get_str(a))
                })
                .map(|(a, _)| (a, vm.roots.atoms.get_str(a).to_owned()))
                .collect();
                for (k_atom, k_str) in keys {
                    let new_el =
                        internalize_json_property(vm, r_rev, r_val, &k_str, k_atom, depth + 1)
                            .inspect_err(|_| vm.pop_roots(r_val))?;
                    let obj_live = vm.root_at(r_val);
                    if new_el.is_undefined() {
                        crate::object::delete_prop_by_atom(vm, obj_live, k_atom);
                    } else {
                        put_own_prop_unchecked(vm, obj_live.as_ptr().unwrap(), k_atom, new_el)
                            .map_err(|_| {
                                vm.pop_roots(r_val);
                                vm.make_range_error("out of memory")
                            })?;
                    }
                }
            }
            _ => {}
        }
    }
    let key_ptr = vm.alloc_str(name).map_err(|_| {
        vm.pop_roots(r_val);
        vm.make_range_error("out of memory")
    })?;
    let rev_fn = vm.root_at(r_rev);
    let holder_live = vm.root_at(r_holder);
    let val_live = vm.root_at(r_val);
    let out = vm.call_value(rev_fn, holder_live, &[Value::from_string(key_ptr), val_live]);
    vm.pop_roots(r_val);
    out
}

pub fn json_parse_bytes(vm: &mut Vm, bytes: &[u8]) -> Result<Value, Value> {
    let mut p = Parser {
        bytes,
        pos: 0,
        depth: 0,
        key_cache: [(0, 0, 0); 64],
        trans_cache: [(0, 0, 0, 0); 64],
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

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
    depth: usize,
    /// Open-addressed cache mapping `(start, len)` of a previously seen JSON key slice -> `atom_id`.
    key_cache: [(usize, usize, u32); 64],
    /// Open-addressed shape transition cache `(cur_shape, atom) -> (next_shape, slot)`.
    trans_cache: [(u32, u32, u32, u16); 64],
}

impl<'a> Parser<'a> {
    #[inline(always)]
    fn skip_ws(&mut self) {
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
        let obj = alloc_object_fast(vm, vm.roots.intrinsics.object_proto, 8)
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
            if self.pos >= self.bytes.len() || self.bytes[self.pos] != b'"' {
                vm.pop_roots(saved);
                return Err(self.syntax_err(vm, "JSON.parse: expected string key"));
            }
            let atom = match self.parse_key_atom(vm) {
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
            let val = match self.parse_value(vm) {
                Ok(v) => v,
                Err(e) => {
                    vm.pop_roots(saved);
                    return Err(e);
                }
            };
            if fast_inline {
                let tslot = ((cur_shape.wrapping_mul(31) ^ atom) as usize) & 63;
                let (cs, ca, ns, sl) = self.trans_cache[tslot];
                let hit = if cs == cur_shape && ca == atom && ns != 0 {
                    Some((ns, sl))
                } else if vm.shapes.lookup(cur_shape, atom).is_none() {
                    if let Some((next_shape, slot)) =
                        vm.shapes.transition_add(cur_shape, atom, PROP_DEFAULT)
                        && slot < 8
                    {
                        self.trans_cache[tslot] = (cur_shape, atom, next_shape, slot);
                        Some((next_shape, slot))
                    } else {
                        None
                    }
                } else {
                    None
                };
                if let Some((next_shape, slot)) = hit {
                    let sv = match ibex_value::SmallValue::try_pack_inline(val) {
                        Ok(s) => s,
                        Err(_) => {
                            let vroot = vm.push_root(val);
                            let s = match vm.pack_small_value(val) {
                                Ok(s) => s,
                                Err(_) => {
                                    vm.pop_roots(saved);
                                    return Err(vm.make_range_error("out of memory"));
                                }
                            };
                            vm.pop_roots(vroot);
                            s
                        }
                    };
                    let cur_obj = vm.root_at(saved).as_ptr().unwrap();
                    unsafe {
                        let raw = vm.heap.ptr_to_raw(cur_obj);
                        (*(raw as *mut ObjectCell)).header.extra = next_shape;
                        let slots = object_inline_slots_mut(vm.heap.cage_base(), cur_obj);
                        slots[slot as usize] = sv;
                    }
                    vm.heap.write_barrier_sv(cur_obj, sv);
                    cur_shape = next_shape;
                } else {
                    fast_inline = false;
                    let cur_obj = vm.root_at(saved).as_ptr().unwrap();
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
        let first_is_num = self.pos < self.bytes.len()
            && matches!(self.bytes[self.pos], b'-' | b'0'..=b'9');
        let init_kind = if first_is_num {
            ElementsKind::PackedDouble
        } else {
            ElementsKind::PackedValues
        };
        let arr = alloc_array(vm, 8, init_kind)
            .map_err(|_| vm.make_range_error("out of memory"))?;
        let saved = vm.push_root(Value::from_object(arr));
        loop {
            let val = match self.parse_value(vm) {
                Ok(v) => v,
                Err(e) => {
                    vm.pop_roots(saved);
                    return Err(e);
                }
            };
            let cur_arr = vm.root_at(saved).as_ptr().unwrap();
            if array_push(vm, cur_arr, val).is_err() {
                vm.pop_roots(saved);
                return Err(vm.make_range_error("out of memory"));
            }
            self.skip_ws();
            if self.pos < self.bytes.len() && self.bytes[self.pos] == b',' {
                self.pos += 1;
                continue;
            }
            if self.pos < self.bytes.len() && self.bytes[self.pos] == b']' {
                self.pos += 1;
                break;
            }
            vm.pop_roots(saved);
            return Err(self.syntax_err(vm, "JSON.parse: expected ',' or ']'"));
        }
        let res = vm.root_at(saved);
        vm.pop_roots(saved);
        Ok(res)
    }

    /// Fast path: open-addressed key-slice cache avoids HashMap lookups on repeated JSON keys!
    #[inline]
    fn parse_key_atom(&mut self, vm: &mut Vm) -> Result<u32, Value> {
        self.pos += 1; // opening '"'
        let start = self.pos;
        let mut h: u32 = 0x811c_9dc5;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                let slice = &self.bytes[start..self.pos];
                let len = slice.len();
                self.pos += 1;
                let slot = (h as usize) & 63;
                let (cs, cl, catom) = self.key_cache[slot];
                if cl == len && cl > 0 && &self.bytes[cs..cs + cl] == slice {
                    return Ok(catom);
                }
                let s = core::str::from_utf8(slice).unwrap_or("");
                let atom = vm.roots.atoms.intern(s);
                self.key_cache[slot] = (start, len, atom);
                return Ok(atom);
            }
            if b == b'\\' || b < 0x20 {
                self.pos = start - 1;
                let unescaped = self.parse_escaped_string(vm)?;
                return Ok(vm.roots.atoms.intern(&unescaped));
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
        let rel = crate::simd::find_json_special(&self.bytes[start..]);
        let end = start + rel;
        if end >= self.bytes.len() {
            self.pos = self.bytes.len();
            return Err(self.syntax_err(vm, "JSON.parse: unterminated string"));
        }
        match self.bytes[end] {
            b'"' => {
                let slice = &self.bytes[start..end];
                self.pos = end + 1;
                if crate::simd::is_ascii_simd(slice) {
                    vm.alloc_ascii_fast(slice)
                        .map_err(|_| vm.make_range_error("out of memory"))
                } else {
                    let s = core::str::from_utf8(slice)
                        .map_err(|_| self.syntax_err(vm, "JSON.parse: invalid UTF-8"))?;
                    vm.alloc_str(s)
                        .map_err(|_| vm.make_range_error("out of memory"))
                }
            }
            b'\\' => {
                self.pos = start - 1;
                let unescaped = self.parse_escaped_string(vm)?;
                vm.alloc_str(&unescaped)
                    .map_err(|_| vm.make_range_error("out of memory"))
            }
            _ => {
                self.pos = end;
                Err(self.syntax_err(vm, "JSON.parse: unescaped control character"))
            }
        }
    }

    fn parse_escaped_string(&mut self, vm: &mut Vm) -> Result<String, Value> {
        self.pos += 1; // opening '"'
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let rel = crate::simd::find_json_special(&self.bytes[self.pos..]);
            if rel > 0 {
                let chunk = &self.bytes[self.pos..self.pos + rel];
                let s = core::str::from_utf8(chunk)
                    .map_err(|_| self.syntax_err(vm, "JSON.parse: bad UTF-8"))?;
                out.push_str(s);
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
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000c}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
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
                            let lo_hex = core::str::from_utf8(&self.bytes[self.pos + 2..self.pos + 6]).unwrap_or("");
                            if lo_hex.bytes().all(|b| b.is_ascii_hexdigit())
                                && let Ok(lo) = u32::from_str_radix(lo_hex, 16)
                                && (0xDC00..=0xDFFF).contains(&lo)
                            {
                                self.pos += 6;
                                let combined = 0x10000 + ((code - 0xD800) << 10) + (lo - 0xDC00);
                                if let Some(ch) = char::from_u32(combined) {
                                    out.push(ch);
                                }
                                continue;
                            }
                        }
                        if let Some(ch) = char::from_u32(code) {
                            out.push(ch);
                        } else {
                            out.push('\u{FFFD}');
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
        /// Exact IEEE-754 binary64 powers of 10 (`10^0..=10^22` are all exactly representable).
        const POW10: [f64; 23] = [
            1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11,
            1e12, 1e13, 1e14, 1e15, 1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22,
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
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
        }
        if fast_ok {
            // Both `mant` (< 10^15 < 2^53) and `POW10[frac_digits]` (0..=22) are exact f64s,
            // so a single IEEE-754 division yields bit-exact round-to-nearest-even.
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
        let n = s
            .parse::<f64>()
            .map_err(|_| self.syntax_err(vm, "JSON.parse: invalid number"))?;
        Ok(Value::from_f64(n))
    }
}

type ShapeKeyCache = Vec<Option<Vec<(Vec<u8>, u16, u8)>>>;

pub fn json_stringify(vm: &mut Vm, val: Value) -> Result<Value, Value> {
    json_stringify_full(vm, val, Value::UNDEFINED, Value::UNDEFINED)
}

enum JsonReplacer {
    None,
    Fn(usize), // root index holding callable replacer
    AllowList(Vec<u32>),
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

    // Build gap string from `space`
    let space_live = vm.root_at(r_space);
    let gap = if let Some(n) = space_live.as_f64() {
        let count = if n.is_nan() || n <= 0.0 {
            0usize
        } else {
            (n.trunc() as usize).min(10)
        };
        " ".repeat(count)
    } else if space_live.is_string() {
        let s = unsafe { heap_string_to_rust(vm.heap.cage_base(), space_live.as_ptr().unwrap()) };
        let mut units: Vec<u16> = s.encode_utf16().take(10).collect();
        if units.len() > 10 {
            units.truncate(10);
        }
        String::from_utf16_lossy(&units)
    } else {
        String::new()
    };

    // Build replacer mode
    let rep_live = vm.root_at(r_rep);
    let rep_mode = if crate::proxy::is_callable(vm, rep_live) {
        JsonReplacer::Fn(r_rep)
    } else if rep_live.is_object()
        && unsafe { *(vm.heap.ptr_to_raw(rep_live.as_ptr().unwrap()) as *const CellHeader) }.kind()
            == Some(CellKind::Array)
    {
        let arr_ptr = rep_live.as_ptr().unwrap();
        let len = crate::array::array_len(vm, arr_ptr);
        let mut list: Vec<u32> = Vec::with_capacity(len);
        for i in 0..len {
            let item = crate::array::array_get(vm, vm.root_at(r_rep).as_ptr().unwrap(), i);
            let k_str = if item.is_string() {
                Some(unsafe { heap_string_to_rust(vm.heap.cage_base(), item.as_ptr().unwrap()) })
            } else {
                item.as_f64().map(js_f64_to_string)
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

    let use_fast = matches!(rep_mode, JsonReplacer::None) && gap.is_empty();
    let val_live = vm.root_at(saved);
    if use_fast {
        let a_to_json = vm.roots.atoms.intern("toJSON");
        let mut buf = Vec::with_capacity(65_536);
        let mut cache: ShapeKeyCache = vec![None; vm.shapes.shapes.len()];
        let mut visiting: Vec<usize> = Vec::with_capacity(16);
        let ok = stringify_val_fast(vm, val_live, "", a_to_json, &mut buf, &mut cache, &mut visiting)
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
    put_own_prop_unchecked(vm, vm.root_at(r_wrap).as_ptr().unwrap(), a_empty, v0).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("out of memory")
    })?;
    let mut ctx = PrettyCtx {
        rep: rep_mode,
        gap,
        indent: String::new(),
        a_to_json,
        visiting_roots: Vec::with_capacity(16),
    };
    let mut buf = Vec::with_capacity(256);
    let ok = stringify_prop_general(vm, r_wrap, "", v0, &mut ctx, &mut buf)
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

fn apply_to_json(vm: &mut Vm, val: Value, key: &str, a_to_json: u32) -> Result<Value, Value> {
    if !val.is_object() {
        return Ok(val);
    }
    let r_val = vm.push_root(val);
    let to_json = crate::object::get_prop_result(vm, val, a_to_json, None)
        .inspect_err(|_| vm.pop_roots(r_val))?;
    if crate::proxy::is_callable(vm, to_json) {
        let r_fn = vm.push_root(to_json);
        let key_s = vm.alloc_str(key).map_err(|_| {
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
    let mut val = apply_to_json(vm, raw_val, key, ctx.a_to_json)?;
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
        if n.is_finite() {
            let i = n as i64;
            if (i as f64) == n && i.abs() < 1_000_000_000_000_000 {
                write_i64(out, i);
            } else {
                out.extend_from_slice(js_f64_to_string(n).as_bytes());
            }
        } else {
            out.extend_from_slice(b"null");
        }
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
        let (raw, is_tb, _, _) = unsafe { string_parts(vm.heap.cage_base(), ptr) };
        if !is_tb {
            write_escaped_ascii(out, raw);
        } else {
            let s = unsafe { heap_string_to_rust(vm.heap.cage_base(), ptr) };
            write_escaped_ascii(out, s.as_bytes());
        }
        return Ok(true);
    }
    if val.is_bigint() {
        return Err(vm.make_type_error("Do not know how to serialize a BigInt"));
    }
    if !val.is_object() || crate::proxy::is_callable(vm, val) {
        return Ok(false);
    }
    let ptr = val.as_ptr().unwrap();
    for &vr in &ctx.visiting_roots {
        if vm.root_at(vr).as_ptr() == Some(ptr) {
            return Err(vm.make_type_error("Converting circular structure to JSON"));
        }
    }
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    let r_cur = vm.push_root(val);
    ctx.visiting_roots.push(r_cur);
    let stepback = ctx.indent.clone();
    if !ctx.gap.is_empty() {
        ctx.indent.push_str(&ctx.gap);
    }
    let res = match hdr.kind() {
        Some(CellKind::Array) => {
            let len = crate::array::array_len(vm, ptr);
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
                    let elem = crate::array::array_get(vm, vm.root_at(r_cur).as_ptr().unwrap(), i);
                    let k_str = i.to_string();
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
        }
        Some(CellKind::Object) => {
            let keys: Vec<(u32, String)> = match &ctx.rep {
                JsonReplacer::AllowList(list) => list
                    .iter()
                    .map(|&a| (a, vm.roots.atoms.get_str(a).to_owned()))
                    .collect(),
                _ => {
                    let shape_id = unsafe {
                        (*(vm.heap.ptr_to_raw(vm.root_at(r_cur).as_ptr().unwrap())
                            as *const ObjectCell))
                            .header
                            .extra
                    };
                    crate::descriptor::order_own_prop_keys(
                        &vm.roots.atoms,
                        vm.shapes.own_keys_in_order(shape_id),
                    )
                    .into_iter()
                    .filter(|&(a, d)| {
                        (d.attrs & PROP_ENUMERABLE) != 0
                            && !crate::collections::is_hidden_prop_key(vm.roots.atoms.get_str(a))
                    })
                    .map(|(a, _)| (a, vm.roots.atoms.get_str(a).to_owned()))
                    .collect()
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
        }
        _ => {
            out.extend_from_slice(b"{}");
            Ok(true)
        }
    };
    ctx.indent = stepback;
    ctx.visiting_roots.pop();
    vm.pop_roots(r_cur);
    res
}

fn stringify_val_fast(
    vm: &mut Vm,
    val: Value,
    key: &str,
    a_to_json: u32,
    out: &mut Vec<u8>,
    cache: &mut ShapeKeyCache,
    visiting: &mut Vec<usize>,
) -> Result<bool, Value> {
    let val = if val.is_object() {
        apply_to_json(vm, val, key, a_to_json)?
    } else {
        val
    };
    if visiting.len() > 512 {
        return Err(vm.make_range_error("JSON.stringify: maximum nesting depth exceeded"));
    }
    if let Some(n) = val.as_f64() {
        if n.is_finite() {
            let i = n as i64;
            if (i as f64) == n && i.abs() < 1_000_000_000_000_000 {
                write_i64(out, i);
            } else {
                out.extend_from_slice(js_f64_to_string(n).as_bytes());
            }
        } else {
            out.extend_from_slice(b"null");
        }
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
        let (raw, is_tb, _, _) = unsafe { string_parts(vm.heap.cage_base(), ptr) };
        if !is_tb {
            write_escaped_ascii(out, raw);
        } else {
            let s = unsafe { heap_string_to_rust(vm.heap.cage_base(), ptr) };
            write_escaped_ascii(out, s.as_bytes());
        }
        return Ok(true);
    }
    if val.is_bigint() {
        return Err(vm.make_type_error("Do not know how to serialize a BigInt"));
    }
    if val.is_undefined() || val.is_symbol() || val.is_host_cap() {
        return Ok(false);
    }
    if val.is_object() {
        let ptr = val.as_ptr().unwrap();
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::Array) => {
                if visiting.iter().any(|&r| vm.root_at(r).as_ptr() == Some(ptr)) {
                    return Err(vm.make_type_error("Converting circular structure to JSON"));
                }
                let arr_root = vm.push_root(val);
                visiting.push(arr_root);
                out.push(b'[');
                let len = hdr.extra as usize;
                let ek = (hdr.meta >> 16) as u16;
                if ek == 0 {
                    let cur_arr = vm.root_at(arr_root).as_ptr().unwrap();
                    let storage =
                        unsafe { (*(vm.heap.ptr_to_raw(cur_arr) as *const ibex_heap::ArrayCell)).storage };
                    let base = vm.heap.cage_base();
                    let da_len = unsafe {
                        (*(base.add(storage.raw() as usize) as *const ibex_heap::DoubleArrayCell))
                            .len as usize
                    };
                    let data_ptr = unsafe { base.add(storage.raw() as usize + 16) as *const f64 };
                    for i in 0..len {
                        if i > 0 {
                            out.push(b',');
                        }
                        if i < da_len {
                            let n = unsafe { *data_ptr.add(i) };
                            if n.is_finite() {
                                let iv = n as i64;
                                if (iv as f64) == n && iv.abs() < 1_000_000_000_000_000 {
                                    write_i64(out, iv);
                                } else {
                                    out.extend_from_slice(js_f64_to_string(n).as_bytes());
                                }
                            } else {
                                out.extend_from_slice(b"null");
                            }
                        } else {
                            out.extend_from_slice(b"null");
                        }
                    }
                } else {
                    for i in 0..len {
                        if i > 0 {
                            out.push(b',');
                        }
                        let cur_arr = vm.root_at(arr_root).as_ptr().unwrap();
                        let elem = crate::array::array_get(vm, cur_arr, i);
                        let res = stringify_val_fast(
                            vm,
                            elem,
                            &i.to_string(),
                            a_to_json,
                            out,
                            cache,
                            visiting,
                        );
                        match res {
                            Ok(true) => {}
                            Ok(false) => out.extend_from_slice(b"null"),
                            Err(e) => {
                                visiting.pop();
                                vm.pop_roots(arr_root);
                                return Err(e);
                            }
                        }
                    }
                }
                visiting.pop();
                vm.pop_roots(arr_root);
                out.push(b']');
                return Ok(true);
            }
            Some(CellKind::Object) => {
                if visiting.iter().any(|&r| vm.root_at(r).as_ptr() == Some(ptr)) {
                    return Err(vm.make_type_error("Converting circular structure to JSON"));
                }
                let obj_root = vm.push_root(val);
                visiting.push(obj_root);
                out.push(b'{');
                let shape_id = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ObjectCell)).header.extra };
                let sid = shape_id as usize;
                if sid >= cache.len() {
                    cache.resize_with(sid + 1, || None);
                }
                if cache[sid].is_none() {
                    let keys = crate::descriptor::order_own_prop_keys(
                        &vm.roots.atoms,
                        vm.shapes.own_keys_in_order(shape_id),
                    );
                    let mut entry = Vec::with_capacity(keys.len());
                    for (atom, desc) in keys {
                        if (desc.attrs & PROP_ENUMERABLE) == 0
                            || crate::collections::is_hidden_prop_key(vm.roots.atoms.get_str(atom))
                        {
                            continue;
                        }
                        let mut prefix = Vec::with_capacity(16);
                        write_escaped_ascii(&mut prefix, vm.roots.atoms.get_str(atom).as_bytes());
                        prefix.push(b':');
                        entry.push((prefix, desc.slot, desc.attrs));
                    }
                    cache[sid] = Some(entry);
                }
                let n = cache[sid].as_ref().unwrap().len();
                let mut first = true;
                for idx in 0..n {
                    let (slot, attrs) = {
                        let e = &cache[sid].as_ref().unwrap()[idx];
                        (e.1, e.2)
                    };
                    let cur_v = vm.root_at(obj_root);
                    let cur_p = cur_v.as_ptr().unwrap();
                    let v = match crate::descriptor::read_own_prop_value(
                        vm,
                        cur_v,
                        cur_p,
                        crate::shape::PropDesc { slot, attrs },
                    ) {
                        Ok(v) => v,
                        Err(e) => {
                            visiting.pop();
                            vm.pop_roots(obj_root);
                            return Err(e);
                        }
                    };
                    if v.is_undefined() || v.is_symbol() || v.is_host_cap() {
                        continue;
                    }
                    if crate::proxy::is_callable(vm, v) {
                        continue;
                    }
                    let prefix_len = out.len();
                    let key_bytes = cache[sid].as_ref().unwrap()[idx].0.clone();
                    let raw_key = core::str::from_utf8(&key_bytes[1..key_bytes.len().saturating_sub(2)])
                        .unwrap_or("");
                    if !first {
                        out.push(b',');
                    }
                    out.extend_from_slice(&key_bytes);
                    match stringify_val_fast(vm, v, raw_key, a_to_json, out, cache, visiting) {
                        Ok(true) => first = false,
                        Ok(false) => out.truncate(prefix_len),
                        Err(e) => {
                            visiting.pop();
                            vm.pop_roots(obj_root);
                            return Err(e);
                        }
                    }
                }
                visiting.pop();
                vm.pop_roots(obj_root);
                out.push(b'}');
                return Ok(true);
            }
            Some(CellKind::Closure | CellKind::NativeFn) => return Ok(false),
            Some(CellKind::Proxy) if crate::proxy::is_callable(vm, val) => return Ok(false),
            _ => {
                out.extend_from_slice(b"{}");
                return Ok(true);
            }
        }
    }
    Ok(false)
}

#[inline]
fn alloc_object_fast(
    vm: &mut Vm,
    proto: HeapPtr32,
    inline_cap: u16,
) -> Result<HeapPtr32, ibex_heap::OutOfMemory> {
    if !vm.heap.gc_stress {
        let sz = ibex_heap::object_size(inline_cap) as u32;
        let next = vm.state.nursery_ptr.wrapping_add(sz);
        if next <= vm.state.nursery_end {
            let off = vm.state.nursery_ptr;
            vm.state.nursery_ptr = next;
            vm.heap.nursery_ptr = next;
            let ptr = HeapPtr32::new(off);
            unsafe {
                let raw = vm.state.cage_base.add(off as usize);
                let obj = raw as *mut ObjectCell;
                (*obj).header = CellHeader::new(CellKind::Object, 0, inline_cap, 1);
                (*obj).overflow = HeapPtr32::NULL;
                (*obj).proto = proto;
                let slots = core::slice::from_raw_parts_mut(
                    raw.add(16) as *mut ibex_value::SmallValue,
                    inline_cap as usize,
                );
                slots.fill(ibex_value::SmallValue::EMPTY);
            }
            return Ok(ptr);
        }
    }
    alloc_object_with_proto(vm, proto, inline_cap)
}

#[inline]
fn write_escaped_ascii(out: &mut Vec<u8>, bytes: &[u8]) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    out.push(b'"');
    let mut start = 0;
    while start < bytes.len() {
        let rel = crate::simd::find_json_special(&bytes[start..]);
        let i = start + rel;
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
fn write_i64(out: &mut Vec<u8>, n: i64) {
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
            assert_eq!(
                parsed.to_bits(),
                expected.to_bits(),
                "mismatch for {s}: got {parsed} vs expected {expected}"
            );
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
}
