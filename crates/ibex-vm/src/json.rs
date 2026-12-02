//! Fast ASCII-first `JSON.parse` and `JSON.stringify` built directly on `ibex-vm` heap objects.
//!
//! @ref LLP 0001#3-core-vm-architecture — fast JSON parser & serializer

use crate::object::{
    alloc_array, alloc_object_with_proto, array_get, array_len, array_push, put_own_prop_unchecked,
    read_own_slot,
};
use crate::string::{heap_string_to_rust, js_f64_to_string, string_parts};
use crate::vm::Vm;
use ibex_heap::{CellHeader, CellKind, ElementsKind, ObjectCell};
use ibex_value::{HeapPtr32, Value};

pub fn json_parse(vm: &mut Vm, input: &str) -> Result<Value, Value> {
    let mut p = Parser {
        bytes: input.as_bytes(),
        pos: 0,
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
            b'{' => self.parse_object(vm),
            b'[' => self.parse_array(vm),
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
        let obj = alloc_object_with_proto(vm, vm.roots.intrinsics.object_proto, 8)
            .map_err(|_| vm.make_range_error("out of memory"))?;
        let saved = vm.push_root(Value::from_object(obj));
        self.skip_ws();
        if self.pos < self.bytes.len() && self.bytes[self.pos] == b'}' {
            self.pos += 1;
            let res = vm.root_at(saved);
            vm.pop_roots(saved);
            return Ok(res);
        }
        loop {
            self.skip_ws();
            if self.pos >= self.bytes.len() || self.bytes[self.pos] != b'"' {
                vm.pop_roots(saved);
                return Err(self.syntax_err(vm, "JSON.parse: expected string key"));
            }
            let atom = self.parse_key_atom(vm)?;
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
            let cur_obj = vm.root_at(saved).as_ptr().unwrap();
            if put_own_prop_unchecked(vm, cur_obj, atom, val).is_err() {
                vm.pop_roots(saved);
                return Err(vm.make_range_error("out of memory"));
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
        let arr = alloc_array(vm, 8, ElementsKind::PackedDouble)
            .map_err(|_| vm.make_range_error("out of memory"))?;
        let saved = vm.push_root(Value::from_object(arr));
        self.skip_ws();
        if self.pos < self.bytes.len() && self.bytes[self.pos] == b']' {
            self.pos += 1;
            let res = vm.root_at(saved);
            vm.pop_roots(saved);
            return Ok(res);
        }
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

    /// Fast path: scan unescaped ASCII string directly without intermediate Rust `String` allocation!
    fn parse_key_atom(&mut self, vm: &mut Vm) -> Result<u32, Value> {
        self.pos += 1; // opening '"'
        let start = self.pos;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                let slice = &self.bytes[start..self.pos];
                self.pos += 1;
                let s = core::str::from_utf8(slice).unwrap_or("");
                return Ok(vm.roots.atoms.intern(s));
            }
            if b == b'\\' || b < 0x20 {
                self.pos = start - 1;
                let unescaped = self.parse_escaped_string(vm)?;
                return Ok(vm.roots.atoms.intern(&unescaped));
            }
            self.pos += 1;
        }
        Err(self.syntax_err(vm, "JSON.parse: unterminated string"))
    }

    fn parse_string_val(&mut self, vm: &mut Vm) -> Result<HeapPtr32, Value> {
        self.pos += 1; // opening '"'
        let start = self.pos;
        let mut ascii = true;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                let slice = &self.bytes[start..self.pos];
                self.pos += 1;
                return if ascii {
                    vm.alloc_ascii(slice)
                        .map_err(|_| vm.make_range_error("out of memory"))
                } else {
                    let s = core::str::from_utf8(slice)
                        .map_err(|_| self.syntax_err(vm, "JSON.parse: invalid UTF-8"))?;
                    vm.alloc_str(s)
                        .map_err(|_| vm.make_range_error("out of memory"))
                };
            }
            if b == b'\\' {
                self.pos = start - 1;
                let unescaped = self.parse_escaped_string(vm)?;
                return vm
                    .alloc_str(&unescaped)
                    .map_err(|_| vm.make_range_error("out of memory"));
            }
            if b < 0x20 {
                return Err(self.syntax_err(vm, "JSON.parse: unescaped control character"));
            }
            if b >= 0x80 {
                ascii = false;
            }
            self.pos += 1;
        }
        Err(self.syntax_err(vm, "JSON.parse: unterminated string"))
    }

    fn parse_escaped_string(&mut self, vm: &mut Vm) -> Result<String, Value> {
        self.pos += 1; // opening '"'
        let mut out = String::new();
        while self.pos < self.bytes.len() {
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
                        let code = u32::from_str_radix(hex, 16)
                            .map_err(|_| self.syntax_err(vm, "JSON.parse: bad \\u hex"))?;
                        self.pos += 4;
                        if let Some(ch) = char::from_u32(code) {
                            out.push(ch);
                        }
                    }
                    _ => return Err(self.syntax_err(vm, "JSON.parse: invalid escape")),
                }
            } else if b < 0x80 {
                out.push(b as char);
            } else {
                // Multi-byte UTF-8 sequence
                let rest = &self.bytes[self.pos - 1..];
                let s = core::str::from_utf8(rest)
                    .map_err(|_| self.syntax_err(vm, "JSON.parse: bad UTF-8"))?;
                let ch = s.chars().next().unwrap();
                out.push(ch);
                self.pos += ch.len_utf8() - 1;
            }
        }
        Err(self.syntax_err(vm, "JSON.parse: unterminated string"))
    }

    fn parse_number(&mut self, vm: &mut Vm) -> Result<Value, Value> {
        let start = self.pos;
        let mut is_int = true;
        let mut neg = false;
        if self.bytes[self.pos] == b'-' {
            neg = true;
            self.pos += 1;
        }
        let digit_start = self.pos;
        let mut int_acc: i64 = 0;
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
            if is_int && (self.pos - digit_start) < 15 {
                int_acc = int_acc * 10 + ((self.bytes[self.pos] - b'0') as i64);
            } else {
                is_int = false;
            }
            self.pos += 1;
        }
        if self.pos == digit_start {
            return Err(self.syntax_err(vm, "JSON.parse: invalid number"));
        }
        if self.pos < self.bytes.len() && self.bytes[self.pos] == b'.' {
            is_int = false;
            self.pos += 1;
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
        }
        if self.pos < self.bytes.len() && matches!(self.bytes[self.pos], b'e' | b'E') {
            is_int = false;
            self.pos += 1;
            if self.pos < self.bytes.len() && matches!(self.bytes[self.pos], b'+' | b'-') {
                self.pos += 1;
            }
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
        }
        if is_int {
            let n = if neg {
                if int_acc == 0 {
                    -0.0f64
                } else {
                    (-int_acc) as f64
                }
            } else {
                int_acc as f64
            };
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

pub fn json_stringify(vm: &mut Vm, val: Value) -> Result<Value, Value> {
    let mut buf = Vec::with_capacity(256);
    if !stringify_val(vm, val, &mut buf, 0)? {
        return Ok(Value::UNDEFINED);
    }
    let ptr = if crate::string::is_all_ascii(&buf) {
        vm.alloc_ascii(&buf)
    } else {
        let s = String::from_utf8_lossy(&buf);
        vm.alloc_str(&s)
    }
    .map_err(|_| vm.make_range_error("out of memory"))?;
    Ok(Value::from_string(ptr))
}

fn stringify_val(vm: &mut Vm, val: Value, out: &mut Vec<u8>, depth: usize) -> Result<bool, Value> {
    if depth > 256 {
        return Err(vm.make_type_error("JSON.stringify: circular or deeply nested structure"));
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
    if val.is_undefined() || val.is_symbol() || val.is_host_cap() {
        return Ok(false);
    }
    if val.is_object() {
        let ptr = val.as_ptr().unwrap();
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::Array) => {
                out.push(b'[');
                let len = array_len(vm, ptr);
                for i in 0..len {
                    if i > 0 {
                        out.push(b',');
                    }
                    let elem = array_get(vm, ptr, i);
                    if !stringify_val(vm, elem, out, depth + 1)? {
                        out.extend_from_slice(b"null");
                    }
                }
                out.push(b']');
                return Ok(true);
            }
            Some(CellKind::Object) => {
                out.push(b'{');
                let shape_id = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ObjectCell)).header.extra };
                let keys = vm.shapes.own_keys_in_order(shape_id);
                let mut first = true;
                for (atom, desc) in keys {
                    if (desc.attrs & crate::shape::PROP_ENUMERABLE) == 0 {
                        continue;
                    }
                    let v = read_own_slot(vm, ptr, desc.slot);
                    if v.is_undefined() || v.is_symbol() {
                        continue;
                    }
                    if v.is_object() {
                        let kh = unsafe { *(vm.heap.ptr_to_raw(v.as_ptr().unwrap()) as *const CellHeader) };
                        if matches!(kh.kind(), Some(CellKind::Closure | CellKind::NativeFn)) {
                            continue;
                        }
                    }
                    if !first {
                        out.push(b',');
                    }
                    first = false;
                    let key_bytes = vm.roots.atoms.get_str(atom).as_bytes().to_vec();
                    write_escaped_ascii(out, &key_bytes);
                    out.push(b':');
                    stringify_val(vm, v, out, depth + 1)?;
                }
                out.push(b'}');
                return Ok(true);
            }
            Some(CellKind::Closure | CellKind::NativeFn) => return Ok(false),
            _ => {
                out.extend_from_slice(b"{}");
                return Ok(true);
            }
        }
    }
    Ok(false)
}

#[inline]
fn write_escaped_ascii(out: &mut Vec<u8>, bytes: &[u8]) {
    out.push(b'"');
    let mut start = 0;
    for (i, &b) in bytes.iter().enumerate() {
        let esc: Option<&[u8]> = match b {
            b'"' => Some(b"\\\""),
            b'\\' => Some(b"\\\\"),
            b'\n' => Some(b"\\n"),
            b'\r' => Some(b"\\r"),
            b'\t' => Some(b"\\t"),
            0x08 => Some(b"\\b"),
            0x0c => Some(b"\\f"),
            0..=0x1f => None,
            _ => continue,
        };
        if i > start {
            out.extend_from_slice(&bytes[start..i]);
        }
        if let Some(e) = esc {
            out.extend_from_slice(e);
        } else {
            let hex = format!("\\u{:04x}", b);
            out.extend_from_slice(hex.as_bytes());
        }
        start = i + 1;
    }
    if start < bytes.len() {
        out.extend_from_slice(&bytes[start..]);
    }
    out.push(b'"');
}

#[inline]
fn write_i64(out: &mut Vec<u8>, mut n: i64) {
    if n == 0 {
        out.push(b'0');
        return;
    }
    if n < 0 {
        out.push(b'-');
        n = -n;
    }
    let mut tmp = [0u8; 20];
    let mut i = 20;
    while n > 0 {
        i -= 1;
        tmp[i] = b'0' + (n % 10) as u8;
        n /= 10;
    }
    out.extend_from_slice(&tmp[i..]);
}
