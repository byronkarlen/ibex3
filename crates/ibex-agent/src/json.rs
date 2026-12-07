//! Zero-dependency RFC 8259 JSON parser/serializer, JS <-> `JsonValue` bridge,
//! JSON Schema validator, and JSON Schema -> TypeScript `.d.ts` printer (`LLP 0014.002`).
//!
//! @ref LLP 0014.002#22-toolregistry-standard-json-schema-effect-classes-taint-latch--task-budgets — JSON Schema validation & .d.ts printer

use ibex_heap::{ArrayCell, CellHeader, CellKind, DoubleArrayCell, ElementsKind, ObjectCell};
use ibex_seam::direct::{
    new_plain_array, new_plain_object, push_plain_array, set_plain_prop,
};
use ibex_seam::handle::{OpaqueHandleBrand, OpaqueHandleId, read_opaque_handle_js};
use ibex_value::Value;
use ibex_vm::Vm;
use ibex_vm::array::{array_get, array_len};
use ibex_vm::object::read_own_slot;
use ibex_vm::shape::{PROP_ACCESSOR, PROP_ENUMERABLE};
use ibex_vm::string::{heap_string_to_rust, string_parts};
use std::collections::{BTreeMap, HashSet};
use std::fmt::Write;

pub const MAX_JSON_DEPTH: usize = 64;
pub const MAX_JSON_NODES: usize = 65_536;
pub const MAX_JSON_BYTES: usize = 4 * 1024 * 1024;

struct ActiveStack {
    ptrs: [u32; MAX_JSON_DEPTH + 2],
    len: usize,
}

impl ActiveStack {
    #[inline]
    fn new() -> Self {
        Self {
            ptrs: [0; MAX_JSON_DEPTH + 2],
            len: 0,
        }
    }
    #[inline]
    fn push(&mut self, raw: u32) -> bool {
        if self.ptrs[..self.len].contains(&raw) {
            return false;
        }
        if self.len < self.ptrs.len() {
            self.ptrs[self.len] = raw;
            self.len += 1;
        }
        true
    }
    #[inline]
    fn pop(&mut self) {
        self.len = self.len.saturating_sub(1);
    }
}

struct JsonBudget {
    remaining_nodes: usize,
    remaining_bytes: usize,
}

impl JsonBudget {
    fn new() -> Self {
        Self {
            remaining_nodes: MAX_JSON_NODES,
            remaining_bytes: MAX_JSON_BYTES,
        }
    }

    fn charge_node(&mut self) -> Result<(), String> {
        if self.remaining_nodes == 0 {
            return Err(format!("JSON node count exceeded limit ({MAX_JSON_NODES})"));
        }
        self.remaining_nodes -= 1;
        Ok(())
    }

    fn charge_bytes(&mut self, n: usize) -> Result<(), String> {
        if n > self.remaining_bytes {
            return Err(format!(
                "JSON payload size exceeded limit ({MAX_JSON_BYTES} bytes)"
            ));
        }
        self.remaining_bytes -= n;
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum JsonValue {
    Null,
    Bool(bool),
    Number(f64),
    String(String),
    Array(Vec<JsonValue>),
    Object(BTreeMap<String, JsonValue>),
}

impl JsonValue {
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::String(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_f64(&self) -> Option<f64> {
        match self {
            Self::Number(n) => Some(*n),
            _ => None,
        }
    }

    pub fn as_u64(&self) -> Option<u64> {
        match self {
            // Strict `< 2^64` (exact in IEEE-754 f64) prevents `u64::MAX as f64` rounding to `2^64`.
            Self::Number(n)
                if *n >= 0.0 && n.fract() == 0.0 && *n < 18_446_744_073_709_551_616.0 =>
            {
                Some(*n as u64)
            }
            _ => None,
        }
    }

    pub fn as_i64(&self) -> Option<i64> {
        match self {
            // Strict `< 2^63` (exact in IEEE-754 f64) prevents `i64::MAX as f64` rounding to `2^63`.
            Self::Number(n)
                if n.fract() == 0.0
                    && *n >= (i64::MIN as f64)
                    && *n < 9_223_372_036_854_775_808.0 =>
            {
                Some(*n as i64)
            }
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&[JsonValue]> {
        match self {
            Self::Array(a) => Some(a),
            _ => None,
        }
    }

    pub fn as_object(&self) -> Option<&BTreeMap<String, JsonValue>> {
        match self {
            Self::Object(m) => Some(m),
            _ => None,
        }
    }

    pub fn get(&self, key: &str) -> Option<&JsonValue> {
        self.as_object().and_then(|m| m.get(key))
    }

    pub fn object(entries: impl IntoIterator<Item = (impl Into<String>, JsonValue)>) -> Self {
        let mut map = BTreeMap::new();
        for (k, v) in entries {
            map.insert(k.into(), v);
        }
        Self::Object(map)
    }

    /// Parse an RFC 8259 JSON string with byte, depth, and node caps (`MAX_JSON_BYTES`, `MAX_JSON_DEPTH`, `MAX_JSON_NODES`).
    pub fn parse(src: &str) -> Result<Self, String> {
        if src.len() > MAX_JSON_BYTES {
            return Err(format!(
                "JSON input size {} exceeds limit ({MAX_JSON_BYTES})",
                src.len()
            ));
        }
        let mut p = JsonParser {
            bytes: src.as_bytes(),
            pos: 0,
            remaining_nodes: MAX_JSON_NODES,
        };
        let val = p.parse_value(0)?;
        p.skip_ws();
        if p.pos != p.bytes.len() {
            return Err(format!("trailing bytes in JSON at offset {}", p.pos));
        }
        Ok(val)
    }

    /// Serialize to compact RFC 8259 JSON.
    pub fn to_json_string(&self) -> String {
        let mut out = String::with_capacity(64);
        self.write_json(&mut out);
        out
    }

    pub fn write_json(&self, out: &mut String) {
        match self {
            Self::Null => out.push_str("null"),
            Self::Bool(true) => out.push_str("true"),
            Self::Bool(false) => out.push_str("false"),
            Self::Number(n) => {
                if !n.is_finite() {
                    out.push_str("null");
                } else if *n == 0.0 {
                    out.push('0');
                } else if n.fract() == 0.0 && n.abs() < 9_007_199_254_740_992.0 {
                    push_i64_str(out, *n as i64);
                } else {
                    let _ = write!(out, "{n}");
                }
            }
            Self::String(s) => write_json_str(out, s),
            Self::Array(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    item.write_json(out);
                }
                out.push(']');
            }
            Self::Object(map) => {
                out.push('{');
                for (i, (k, v)) in map.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_json_str(out, k);
                    out.push(':');
                    v.write_json(out);
                }
                out.push('}');
            }
        }
    }
}

#[inline]
fn push_u64_str(out: &mut String, mut u: u64) {
    if u < 10 {
        out.push((b'0' + u as u8) as char);
        return;
    }
    let mut tmp = [0u8; 20];
    let mut i = 20usize;
    while u > 0 {
        i -= 1;
        tmp[i] = b'0' + (u % 10) as u8;
        u /= 10;
    }
    // SAFETY: `tmp[i..]` contains only ASCII digits.
    out.push_str(unsafe { core::str::from_utf8_unchecked(&tmp[i..]) });
}

#[inline]
fn push_i64_str(out: &mut String, n: i64) {
    if n < 0 {
        out.push('-');
        push_u64_str(out, n.wrapping_neg() as u64);
    } else {
        push_u64_str(out, n as u64);
    }
}

pub fn write_json_str(out: &mut String, s: &str) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    out.push('"');
    let bytes = s.as_bytes();
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b >= 0x20 && b != b'"' && b != b'\\' {
            i += 1;
            continue;
        }
        if i > start {
            out.push_str(&s[start..i]);
        }
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            0x08 => out.push_str("\\b"),
            0x0c => out.push_str("\\f"),
            _ => {
                let esc = [
                    b'\\',
                    b'u',
                    b'0',
                    b'0',
                    HEX[(b >> 4) as usize],
                    HEX[(b & 0x0f) as usize],
                ];
                out.push_str(unsafe { core::str::from_utf8_unchecked(&esc) });
            }
        }
        i += 1;
        start = i;
    }
    if start < bytes.len() {
        out.push_str(&s[start..]);
    }
    out.push('"');
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
    remaining_nodes: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len()
            && matches!(self.bytes[self.pos], b' ' | b'\t' | b'\r' | b'\n')
        {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_value(&mut self, depth: usize) -> Result<JsonValue, String> {
        if depth > MAX_JSON_DEPTH {
            return Err(format!("JSON nesting depth exceeded ({MAX_JSON_DEPTH})"));
        }
        if self.remaining_nodes == 0 {
            return Err(format!("JSON node count exceeded ({MAX_JSON_NODES})"));
        }
        self.remaining_nodes -= 1;
        self.skip_ws();
        match self.peek() {
            Some(b'n') => self.parse_lit(b"null", JsonValue::Null),
            Some(b't') => self.parse_lit(b"true", JsonValue::Bool(true)),
            Some(b'f') => self.parse_lit(b"false", JsonValue::Bool(false)),
            Some(b'"') => self.parse_string().map(JsonValue::String),
            Some(b'[') => self.parse_array(depth + 1),
            Some(b'{') => self.parse_object(depth + 1),
            Some(b'-' | b'0'..=b'9') => self.parse_number(),
            Some(ch) => Err(format!(
                "unexpected byte '{}' at JSON offset {}",
                ch as char, self.pos
            )),
            None => Err("unexpected end of JSON input".to_owned()),
        }
    }

    fn parse_lit(&mut self, lit: &[u8], val: JsonValue) -> Result<JsonValue, String> {
        if self.bytes[self.pos..].starts_with(lit) {
            self.pos += lit.len();
            Ok(val)
        } else {
            Err(format!("invalid JSON literal at offset {}", self.pos))
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        if self.peek() != Some(b'"') {
            return Err(format!("expected '\"' at offset {}", self.pos));
        }
        self.pos += 1;
        let fast_start = self.pos;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                let s = std::str::from_utf8(&self.bytes[fast_start..self.pos])
                    .map_err(|_| "invalid UTF-8 in JSON string".to_owned())?;
                self.pos += 1;
                return Ok(s.to_owned());
            }
            if b == b'\\' || b < 0x20 {
                break;
            }
            self.pos += 1;
        }
        let prefix = std::str::from_utf8(&self.bytes[fast_start..self.pos])
            .map_err(|_| "invalid UTF-8 in JSON string".to_owned())?;
        let mut out = String::with_capacity(prefix.len() + 16);
        out.push_str(prefix);
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = self
                    .peek()
                    .ok_or_else(|| "unterminated JSON string escape".to_owned())?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\x08'),
                    b'f' => out.push('\x0c'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let u1 = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&u1)
                            && self.bytes[self.pos..].starts_with(b"\\u")
                        {
                            self.pos += 2;
                            let u2 = self.parse_hex4()?;
                            if (0xDC00..=0xDFFF).contains(&u2) {
                                let cp = 0x10000
                                    + (((u1 as u32 - 0xD800) << 10) | (u2 as u32 - 0xDC00));
                                if let Some(ch) = char::from_u32(cp) {
                                    out.push(ch);
                                }
                            } else {
                                out.push(char::REPLACEMENT_CHARACTER);
                            }
                        } else if let Some(ch) = char::from_u32(u1 as u32) {
                            out.push(ch);
                        } else {
                            out.push(char::REPLACEMENT_CHARACTER);
                        }
                    }
                    other => {
                        return Err(format!(
                            "invalid JSON escape '\\{}' at offset {}",
                            other as char, self.pos
                        ));
                    }
                }
            } else if b < 0x20 {
                return Err(format!("unescaped control character in JSON string at {}", self.pos));
            } else {
                let start = self.pos;
                self.pos += 1;
                while self.pos < self.bytes.len()
                    && self.bytes[self.pos] >= 0x20
                    && self.bytes[self.pos] != b'"'
                    && self.bytes[self.pos] != b'\\'
                {
                    self.pos += 1;
                }
                let s = std::str::from_utf8(&self.bytes[start..self.pos])
                    .map_err(|_| "invalid UTF-8 in JSON string".to_owned())?;
                out.push_str(s);
            }
        }
        Err("unterminated JSON string".to_owned())
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        if self.pos + 4 > self.bytes.len() {
            return Err("truncated \\uXXXX escape".to_owned());
        }
        let s = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
            .map_err(|_| "invalid \\uXXXX escape".to_owned())?;
        self.pos += 4;
        u16::from_str_radix(s, 16).map_err(|_| format!("invalid hex escape '\\u{s}'"))
    }

    fn parse_number(&mut self) -> Result<JsonValue, String> {
        let start = self.pos;
        let neg = self.peek() == Some(b'-');
        if neg {
            self.pos += 1;
        }
        let d_start = self.pos;
        let mut acc: u64 = 0;
        let mut pure_int = true;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b.is_ascii_digit() {
                if pure_int {
                    if self.pos - d_start < 15 {
                        acc = acc * 10 + (b - b'0') as u64;
                    } else {
                        pure_int = false;
                    }
                }
                self.pos += 1;
            } else if matches!(b, b'.' | b'e' | b'E' | b'+' | b'-') {
                pure_int = false;
                self.pos += 1;
            } else {
                break;
            }
        }
        if pure_int && self.pos > d_start {
            let n = if neg { -(acc as f64) } else { acc as f64 };
            return Ok(JsonValue::Number(n));
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| "invalid number UTF-8".to_owned())?;
        let n = s
            .parse::<f64>()
            .map_err(|_| format!("invalid JSON number '{s}'"))?;
        if !n.is_finite() {
            return Err(format!("non-finite JSON number '{s}'"));
        }
        Ok(JsonValue::Number(n))
    }

    fn parse_array(&mut self, depth: usize) -> Result<JsonValue, String> {
        self.pos += 1; // '['
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonValue::Array(items));
        }
        loop {
            items.push(self.parse_value(depth)?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonValue::Array(items));
                }
                _ => return Err(format!("expected ',' or ']' at offset {}", self.pos)),
            }
        }
    }

    fn parse_object(&mut self, depth: usize) -> Result<JsonValue, String> {
        self.pos += 1; // '{'
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonValue::Object(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(format!("expected ':' at offset {}", self.pos));
            }
            self.pos += 1;
            let val = self.parse_value(depth)?;
            map.insert(key, val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonValue::Object(map));
                }
                _ => return Err(format!("expected ',' or '}}' at offset {}", self.pos)),
            }
        }
    }
}

/// Convert a [`JsonValue`] directly into a GC-managed JS [`Value`] (GC-rooted, depth-capped).
pub fn json_to_js(vm: &mut Vm, val: &JsonValue) -> Result<Value, String> {
    json_to_js_depth(vm, val, 0)
}

fn json_to_js_depth(vm: &mut Vm, val: &JsonValue, depth: usize) -> Result<Value, String> {
    if depth > MAX_JSON_DEPTH {
        return Err(format!("JSON depth exceeded ({MAX_JSON_DEPTH})"));
    }
    match val {
        JsonValue::Null => Ok(Value::NULL),
        JsonValue::Bool(b) => Ok(Value::from_bool(*b)),
        JsonValue::Number(n) => Ok(Value::from_f64(*n)),
        JsonValue::String(s) => {
            let p = if s.is_empty() {
                vm.get_empty_str()
            } else if s.is_ascii() {
                vm.alloc_ascii(s.as_bytes())
            } else {
                vm.alloc_str(s)
            }
            .map_err(|_| "out of memory".to_owned())?;
            Ok(Value::from_string(p))
        }
        JsonValue::Array(items) => {
            let arr =
                new_plain_array(vm, items.len().min(MAX_JSON_NODES)).map_err(|e| e.to_string())?;
            let r = vm.push_root(arr);
            for item in items {
                let elem = match json_to_js_depth(vm, item, depth + 1) {
                    Ok(v) => v,
                    Err(e) => {
                        vm.pop_roots(r);
                        return Err(e);
                    }
                };
                let live_arr = vm.root_at(r);
                if let Err(e) = push_plain_array(vm, live_arr, elem) {
                    vm.pop_roots(r);
                    return Err(e.to_string());
                }
            }
            let out = vm.root_at(r);
            vm.pop_roots(r);
            Ok(out)
        }
        JsonValue::Object(map) => {
            let obj = new_plain_object(vm, map.len().min(64) as u16).map_err(|e| e.to_string())?;
            let r = vm.push_root(obj);
            for (k, v) in map {
                let js_v = match json_to_js_depth(vm, v, depth + 1) {
                    Ok(v) => v,
                    Err(e) => {
                        vm.pop_roots(r);
                        return Err(e);
                    }
                };
                let live_obj = vm.root_at(r);
                if let Err(e) = set_plain_prop(vm, live_obj, k, js_v) {
                    vm.pop_roots(r);
                    return Err(e.to_string());
                }
            }
            let out = vm.root_at(r);
            vm.pop_roots(r);
            Ok(out)
        }
    }
}

/// Convert a JS [`Value`] inertly (never calling getters) into a [`JsonValue`] with cycle,
/// depth, node-count, and payload-byte caps (blocking sparse-array and DAG host-OOM attacks).
pub fn js_to_json(vm: &Vm, val: Value) -> Result<JsonValue, String> {
    if vm.heap.is_corrupt() {
        return Err("cannot read value from corrupt heap".to_owned());
    }
    let mut seen = ActiveStack::new();
    let mut budget = JsonBudget::new();
    let mut path = String::new();
    let mut dummy = Vec::new();
    js_to_json_inner_ext(
        vm,
        val,
        &mut path,
        0,
        &mut seen,
        &mut budget,
        None,
        None,
        &mut dummy,
    )
}

/// Convert a JS `Value` to [`JsonValue`] while extracting any authentic brand-verified
/// [`OpaqueHandleId`]s into a separate unforgeable out-of-band `(json_path, handle_id)` table.
/// Plain guest objects (even `{"$artifact": ...}`) can NEVER enter `out_artifacts`.
///
/// @ref LLP 0016.004#21-unforgeable-artifactref--brand-sentinel-recovery-cratesibex-seamsrchandlers-cratesibex-agentsrcartifactsrs — out-of-band artifact extraction
pub fn js_to_json_with_artifacts(
    vm: &Vm,
    val: Value,
    brand: Option<OpaqueHandleBrand>,
    expected_tag: Option<u16>,
) -> Result<(JsonValue, Vec<(String, OpaqueHandleId)>), String> {
    if vm.heap.is_corrupt() {
        return Err("cannot read value from corrupt heap".to_owned());
    }
    let mut seen = ActiveStack::new();
    let mut budget = JsonBudget::new();
    let mut path = if brand.is_some() {
        String::with_capacity(64)
    } else {
        String::new()
    };
    let mut artifacts = Vec::new();
    let json = js_to_json_inner_ext(
        vm,
        val,
        &mut path,
        0,
        &mut seen,
        &mut budget,
        brand,
        expected_tag,
        &mut artifacts,
    )?;
    Ok((json, artifacts))
}

/// Push RFC 6901 JSON Pointer segment (`~` -> `~0`, `/` -> `~1`) onto `out` without allocating.
#[inline]
fn push_json_pointer_segment(out: &mut String, seg: &str) {
    out.push('/');
    if !seg.as_bytes().iter().any(|&b| b == b'~' || b == b'/') {
        out.push_str(seg);
        return;
    }
    for ch in seg.chars() {
        match ch {
            '~' => out.push_str("~0"),
            '/' => out.push_str("~1"),
            c => out.push(c),
        }
    }
}

fn join_json_pointer(parent: &str, seg: &str) -> String {
    let mut out = String::with_capacity(parent.len() + 1 + seg.len());
    out.push_str(parent);
    push_json_pointer_segment(&mut out, seg);
    out
}

#[allow(clippy::too_many_arguments)]
fn js_to_json_inner_ext(
    vm: &Vm,
    val: Value,
    path: &mut String,
    depth: usize,
    seen: &mut ActiveStack,
    budget: &mut JsonBudget,
    brand: Option<OpaqueHandleBrand>,
    expected_tag: Option<u16>,
    out_artifacts: &mut Vec<(String, OpaqueHandleId)>,
) -> Result<JsonValue, String> {
    if depth > MAX_JSON_DEPTH {
        return Err(format!("object nesting depth exceeded ({MAX_JSON_DEPTH})"));
    }
    budget.charge_node()?;
    if val.is_undefined() || val.is_null() {
        return Ok(JsonValue::Null);
    }
    if let Some(b) = val.as_bool() {
        return Ok(JsonValue::Bool(b));
    }
    if let Some(n) = val.as_f64() {
        return Ok(if n.is_finite() {
            JsonValue::Number(n)
        } else {
            JsonValue::Null
        });
    }
    if val.is_string() {
        let ptr = val.as_ptr().unwrap();
        let (raw, is_tb, _, _) = unsafe { string_parts(&vm.heap, ptr) };
        let s = if !is_tb && raw.is_ascii() {
            budget.charge_bytes(raw.len())?;
            unsafe { core::str::from_utf8_unchecked(raw) }.to_owned()
        } else {
            let s = unsafe { heap_string_to_rust(&vm.heap, ptr) };
            budget.charge_bytes(s.len())?;
            s
        };
        return Ok(JsonValue::String(s));
    }
    let Some(ptr) = val.as_ptr().filter(|_| val.is_object()) else {
        return Err("unsupported non-JSON JS value".to_owned());
    };
    if let Some(b) = brand
        && let Ok(handle_id) = read_opaque_handle_js(vm, b, val, expected_tag)
    {
        out_artifacts.push((path.clone(), handle_id));
        return Ok(JsonValue::Object(BTreeMap::new()));
    }
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::Array) => {
            if !seen.push(ptr.raw()) {
                return Err("circular reference in Array".to_owned());
            }
            let len = array_len(vm, ptr);
            if len > budget.remaining_nodes {
                seen.pop();
                return Err(format!(
                    "Array length {len} exceeds JSON conversion node limit ({MAX_JSON_NODES})"
                ));
            }
            // Fast path: `PackedDouble` dense array contains only `f64`s (never opaque handles).
            let packed_f64 = unsafe {
                let ac = &*(vm.heap.ptr_to_raw(ptr) as *const ArrayCell);
                if ac.header.aux() == (ElementsKind::PackedDouble as u16)
                    && ac.props.is_null()
                    && !ac.storage.is_null()
                {
                    let st = vm.heap.ptr_to_raw(ac.storage);
                    let da = &*(st as *const DoubleArrayCell);
                    if (da.len as usize) >= len {
                        Some(core::slice::from_raw_parts(
                            st.add(core::mem::size_of::<DoubleArrayCell>()) as *const f64,
                            len,
                        ))
                    } else {
                        None
                    }
                } else {
                    None
                }
            };
            if let Some(slice) = packed_f64 {
                if depth + 1 > MAX_JSON_DEPTH {
                    seen.pop();
                    return Err(format!("object nesting depth exceeded ({MAX_JSON_DEPTH})"));
                }
                budget.remaining_nodes -= len;
                let mut items = Vec::with_capacity(len);
                for &n in slice {
                    items.push(if n.is_finite() {
                        JsonValue::Number(n)
                    } else {
                        JsonValue::Null
                    });
                }
                seen.pop();
                return Ok(JsonValue::Array(items));
            }
            let mut items = Vec::with_capacity(len);
            let track_path = brand.is_some();
            for i in 0..len {
                let elem = array_get(vm, ptr, i);
                let mark = path.len();
                if track_path {
                    path.push('/');
                    push_u64_str(path, i as u64);
                }
                let j = js_to_json_inner_ext(
                    vm,
                    elem,
                    path,
                    depth + 1,
                    seen,
                    budget,
                    brand,
                    expected_tag,
                    out_artifacts,
                );
                if track_path {
                    path.truncate(mark);
                }
                match j {
                    Ok(v) => items.push(v),
                    Err(e) => {
                        seen.pop();
                        return Err(e);
                    }
                }
            }
            seen.pop();
            Ok(JsonValue::Array(items))
        }
        Some(CellKind::Object) => {
            if !seen.push(ptr.raw()) {
                return Err("circular reference in Object".to_owned());
            }
            let sh = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ObjectCell)).header.extra };
            let prop_count = vm.shapes.get(sh).prop_count as usize;
            if prop_count > budget.remaining_nodes {
                seen.pop();
                return Err(format!(
                    "Object property count {prop_count} exceeds JSON conversion node limit ({MAX_JSON_NODES})"
                ));
            }
            let mut map = BTreeMap::new();
            let track_path = brand.is_some();
            for (atom, desc) in vm.shapes.own_keys_in_order(sh) {
                if (desc.attrs & PROP_ENUMERABLE) == 0 || (desc.attrs & PROP_ACCESSOR) != 0 {
                    continue;
                }
                if (atom as usize) >= vm.roots.atoms.cells.len() {
                    continue;
                }
                if vm.roots.atoms.is_hidden_atom(atom) {
                    continue;
                }
                let key = vm.roots.atoms.get_str(atom);
                let prop = read_own_slot(vm, ptr, desc.slot);
                if prop.is_undefined() {
                    continue;
                }
                if let Err(e) = budget.charge_bytes(key.len()) {
                    seen.pop();
                    return Err(e);
                }
                let mark = path.len();
                if track_path {
                    push_json_pointer_segment(path, key);
                }
                let res = js_to_json_inner_ext(
                    vm,
                    prop,
                    path,
                    depth + 1,
                    seen,
                    budget,
                    brand,
                    expected_tag,
                    out_artifacts,
                );
                if track_path {
                    path.truncate(mark);
                }
                match res {
                    Ok(v) => {
                        map.insert(key.to_owned(), v);
                    }
                    Err(e) => {
                        seen.pop();
                        return Err(e);
                    }
                }
            }
            seen.pop();
            Ok(JsonValue::Object(map))
        }
        _ => Err("non-plain JS value cannot be converted to JSON".to_owned()),
    }
}

/// Validate `value` against a standard JSON Schema subset (`type`, `properties`, `required`,
/// `items`, `enum`, `additionalProperties`, `minimum`, `maximum`, `minLength`, `maxLength`,
/// `x-ibex-artifact`).
pub fn validate_json_schema(schema: &JsonValue, value: &JsonValue) -> Result<(), String> {
    let empty = HashSet::new();
    validate_schema_at(schema, value, "$", 0, &empty, false)
}

/// Validate `value` with authentic out-of-band artifact paths (`x-ibex-artifact: true`) and
/// optional value redaction in error strings (used for `output_schema` validation).
pub fn validate_json_schema_with_artifacts(
    schema: &JsonValue,
    value: &JsonValue,
    artifact_paths: &HashSet<String>,
    redact_values: bool,
) -> Result<(), String> {
    validate_schema_at(schema, value, "", 0, artifact_paths, redact_values)
}

fn value_matches_type(ty: &str, value: &JsonValue) -> bool {
    match ty {
        "null" => matches!(value, JsonValue::Null),
        "boolean" => matches!(value, JsonValue::Bool(_)),
        "number" => matches!(value, JsonValue::Number(n) if n.is_finite()),
        "integer" => matches!(value, JsonValue::Number(n) if n.is_finite() && n.fract() == 0.0),
        "string" => matches!(value, JsonValue::String(_)),
        "array" => matches!(value, JsonValue::Array(_)),
        "object" => matches!(value, JsonValue::Object(_)),
        _ => false,
    }
}

fn validate_schema_at(
    schema: &JsonValue,
    value: &JsonValue,
    path: &str,
    depth: usize,
    artifact_paths: &HashSet<String>,
    redact_values: bool,
) -> Result<(), String> {
    if depth > MAX_JSON_DEPTH {
        return Err(format!("{path}: schema validation depth exceeded"));
    }
    match schema {
        JsonValue::Bool(true) => return Ok(()),
        JsonValue::Bool(false) => return Err(format!("{path}: value disallowed by false schema")),
        JsonValue::Object(_) => {}
        _ => return Err(format!("{path}: invalid JSON Schema node")),
    }
    let obj = schema.as_object().unwrap();
    if obj.get("x-ibex-artifact") == Some(&JsonValue::Bool(true)) {
        if artifact_paths.contains(path) {
            return Ok(());
        }
        return Err(format!("{path}: expected an authentic ArtifactRef handle"));
    }
    if let Some(ty) = obj.get("type") {
        let ok = match ty {
            JsonValue::String(t) => value_matches_type(t, value),
            JsonValue::Array(ts) => ts
                .iter()
                .filter_map(|v| v.as_str())
                .any(|t| value_matches_type(t, value)),
            _ => false,
        };
        if !ok {
            return Err(format!("{path}: expected JSON type {}", ty.to_json_string()));
        }
    }
    if let Some(JsonValue::Array(allowed)) = obj.get("enum")
        && !allowed.contains(value)
    {
        return if redact_values {
            Err(format!("{path}: value is not in allowed enum"))
        } else {
            Err(format!(
                "{path}: value {} is not in allowed enum",
                value.to_json_string()
            ))
        };
    }
    match value {
        JsonValue::String(s) => {
            let char_len = s.chars().count();
            if let Some(min) = obj.get("minLength").and_then(JsonValue::as_u64)
                && (char_len as u64) < min
            {
                return if redact_values {
                    Err(format!("{path}: string length violates minLength {min}"))
                } else {
                    Err(format!("{path}: string length {char_len} < minLength {min}"))
                };
            }
            if let Some(max) = obj.get("maxLength").and_then(JsonValue::as_u64)
                && (char_len as u64) > max
            {
                return if redact_values {
                    Err(format!("{path}: string length violates maxLength {max}"))
                } else {
                    Err(format!("{path}: string length {char_len} > maxLength {max}"))
                };
            }
        }
        JsonValue::Number(n) => {
            if let Some(min) = obj.get("minimum").and_then(JsonValue::as_f64)
                && *n < min
            {
                return if redact_values {
                    Err(format!("{path}: number < minimum {min}"))
                } else {
                    Err(format!("{path}: number {n} < minimum {min}"))
                };
            }
            if let Some(max) = obj.get("maximum").and_then(JsonValue::as_f64)
                && *n > max
            {
                return if redact_values {
                    Err(format!("{path}: number > maximum {max}"))
                } else {
                    Err(format!("{path}: number {n} > maximum {max}"))
                };
            }
        }
        JsonValue::Array(items) => {
            if let Some(item_schema) = obj.get("items") {
                for (i, item) in items.iter().enumerate() {
                    validate_schema_at(
                        item_schema,
                        item,
                        &format!("{path}/{i}"),
                        depth + 1,
                        artifact_paths,
                        redact_values,
                    )?;
                }
            }
        }
        JsonValue::Object(map) => {
            if let Some(JsonValue::Array(req)) = obj.get("required") {
                for r in req {
                    if let Some(key) = r.as_str()
                        && !map.contains_key(key)
                    {
                        return Err(format!("{path}: missing required property '{key}'"));
                    }
                }
            }
            let props = obj.get("properties").and_then(JsonValue::as_object);
            let addl = obj.get("additionalProperties");
            for (k, v) in map {
                if let Some(ps) = props.and_then(|p| p.get(k)) {
                    validate_schema_at(
                        ps,
                        v,
                        &join_json_pointer(path, k),
                        depth + 1,
                        artifact_paths,
                        redact_values,
                    )?;
                } else {
                    match addl {
                        None | Some(JsonValue::Bool(true)) => {}
                        Some(JsonValue::Bool(false)) => {
                            return if redact_values {
                                Err(format!("{path}: unexpected additional property"))
                            } else {
                                Err(format!("{path}: unexpected additional property '{k}'"))
                            };
                        }
                        Some(sub_schema) => {
                            validate_schema_at(
                                sub_schema,
                                v,
                                &join_json_pointer(path, k),
                                depth + 1,
                                artifact_paths,
                                redact_values,
                            )?;
                        }
                    }
                }
            }
        }
        _ => {}
    }
    Ok(())
}

/// Static abstract value used by `0016.003` pre-flight schema checking so compile-time checks
/// share the exact runtime schema rules with zero validator drift.
#[derive(Clone, Debug)]
pub enum PreflightValue {
    Known(JsonValue),
    Unknown,
    PartialObject {
        fields: BTreeMap<String, PreflightValue>,
        has_spread: bool,
    },
    PartialArray(Vec<PreflightValue>),
}

/// Three-valued static schema verdict (`LLP 0016.003 §2.2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SchemaCheckVerdict {
    Valid,
    Invalid(String),
    Unknown,
}

/// Evaluate `schema` over a static [`PreflightValue`] with sound three-valued semantics:
/// returns `Invalid` ONLY when every dynamic filling violates the schema.
pub fn validate_json_schema_tri(schema: &JsonValue, value: &PreflightValue) -> SchemaCheckVerdict {
    validate_tri_at(schema, value, "$", 0)
}

fn validate_tri_at(
    schema: &JsonValue,
    value: &PreflightValue,
    path: &str,
    depth: usize,
) -> SchemaCheckVerdict {
    if depth > MAX_JSON_DEPTH {
        return SchemaCheckVerdict::Unknown;
    }
    let Some(obj) = schema.as_object() else {
        return SchemaCheckVerdict::Valid;
    };
    if obj.contains_key("$ref")
        || obj.contains_key("$defs")
        || obj.contains_key("anyOf")
        || obj.contains_key("oneOf")
        || obj.contains_key("allOf")
        || obj.contains_key("not")
    {
        return SchemaCheckVerdict::Unknown;
    }
    if obj.get("x-ibex-artifact") == Some(&JsonValue::Bool(true)) {
        return match value {
            PreflightValue::Unknown => SchemaCheckVerdict::Unknown,
            PreflightValue::Known(
                JsonValue::Null
                | JsonValue::Bool(_)
                | JsonValue::Number(_)
                | JsonValue::String(_)
                | JsonValue::Array(_),
            ) => SchemaCheckVerdict::Invalid(format!("{path}: expected an ArtifactRef handle")),
            _ => SchemaCheckVerdict::Unknown,
        };
    }
    match value {
        PreflightValue::Unknown => SchemaCheckVerdict::Unknown,
        PreflightValue::Known(j) => match validate_json_schema(schema, j) {
            Ok(()) => SchemaCheckVerdict::Valid,
            Err(e) => SchemaCheckVerdict::Invalid(e.replacen('$', path, 1)),
        },
        PreflightValue::PartialArray(items) => {
            if let Some(ty) = obj.get("type") {
                let dummy = JsonValue::Array(Vec::new());
                let ok = match ty {
                    JsonValue::String(t) => value_matches_type(t, &dummy),
                    JsonValue::Array(ts) => ts
                        .iter()
                        .filter_map(JsonValue::as_str)
                        .any(|t| value_matches_type(t, &dummy)),
                    _ => true,
                };
                if !ok {
                    return SchemaCheckVerdict::Invalid(format!(
                        "{path}: expected JSON type {}",
                        ty.to_json_string()
                    ));
                }
            }
            let mut saw_unknown = false;
            if let Some(item_schema) = obj.get("items") {
                for (i, item) in items.iter().enumerate() {
                    match validate_tri_at(item_schema, item, &format!("{path}[{i}]"), depth + 1) {
                        SchemaCheckVerdict::Invalid(e) => return SchemaCheckVerdict::Invalid(e),
                        SchemaCheckVerdict::Unknown => saw_unknown = true,
                        SchemaCheckVerdict::Valid => {}
                    }
                }
            }
            if saw_unknown {
                SchemaCheckVerdict::Unknown
            } else {
                SchemaCheckVerdict::Valid
            }
        }
        PreflightValue::PartialObject { fields, has_spread } => {
            if let Some(ty) = obj.get("type") {
                let dummy = JsonValue::Object(BTreeMap::new());
                let ok = match ty {
                    JsonValue::String(t) => value_matches_type(t, &dummy),
                    JsonValue::Array(ts) => ts
                        .iter()
                        .filter_map(JsonValue::as_str)
                        .any(|t| value_matches_type(t, &dummy)),
                    _ => true,
                };
                if !ok {
                    return SchemaCheckVerdict::Invalid(format!(
                        "{path}: expected JSON type {}",
                        ty.to_json_string()
                    ));
                }
            }
            if !*has_spread
                && let Some(JsonValue::Array(req)) = obj.get("required")
            {
                for r in req {
                    if let Some(key) = r.as_str()
                        && !fields.contains_key(key)
                    {
                        return SchemaCheckVerdict::Invalid(format!(
                            "{path}: missing required property '{key}'"
                        ));
                    }
                }
            }
            let props = obj.get("properties").and_then(JsonValue::as_object);
            let forbid_extra = obj.get("additionalProperties") == Some(&JsonValue::Bool(false));
            let mut saw_unknown = *has_spread;
            for (k, v) in fields {
                if let Some(ps) = props.and_then(|p| p.get(k)) {
                    match validate_tri_at(ps, v, &format!("{path}.{k}"), depth + 1) {
                        SchemaCheckVerdict::Invalid(e) => return SchemaCheckVerdict::Invalid(e),
                        SchemaCheckVerdict::Unknown => saw_unknown = true,
                        SchemaCheckVerdict::Valid => {}
                    }
                } else if forbid_extra {
                    if matches!(v, PreflightValue::Unknown) {
                        // `undefined` runtime values are omitted by `js_to_json`; do not false-positive!
                        saw_unknown = true;
                    } else {
                        return SchemaCheckVerdict::Invalid(format!(
                            "{path}: unexpected additional property '{k}'"
                        ));
                    }
                }
            }
            if saw_unknown {
                SchemaCheckVerdict::Unknown
            } else {
                SchemaCheckVerdict::Valid
            }
        }
    }
}

/// Convert a JSON Schema object into a clean TypeScript type expression for `.d.ts` output.
pub fn schema_to_ts(schema: &JsonValue) -> String {
    schema_to_ts_depth(schema, 0)
}

fn schema_to_ts_depth(schema: &JsonValue, depth: usize) -> String {
    if depth > 8 {
        return "unknown".to_owned();
    }
    let Some(obj) = schema.as_object() else {
        return "unknown".to_owned();
    };
    if obj.get("x-ibex-artifact") == Some(&JsonValue::Bool(true)) {
        return "ArtifactRef".to_owned();
    }
    if let Some(JsonValue::Array(variants)) = obj.get("enum")
        && !variants.is_empty()
    {
        return variants
            .iter()
            .map(JsonValue::to_json_string)
            .collect::<Vec<_>>()
            .join(" | ");
    }
    if let Some(JsonValue::Array(types)) = obj.get("type") {
        let parts: Vec<String> = types
            .iter()
            .filter_map(|v| v.as_str())
            .map(|t| primitive_ts(t, obj, depth))
            .collect();
        if !parts.is_empty() {
            return parts.join(" | ");
        }
    }
    if let Some(ty) = obj.get("type").and_then(JsonValue::as_str) {
        return primitive_ts(ty, obj, depth);
    }
    if obj.contains_key("properties") {
        return primitive_ts("object", obj, depth);
    }
    "unknown".to_owned()
}

fn primitive_ts(ty: &str, obj: &BTreeMap<String, JsonValue>, depth: usize) -> String {
    match ty {
        "string" => "string".to_owned(),
        "number" | "integer" => "number".to_owned(),
        "boolean" => "boolean".to_owned(),
        "null" => "null".to_owned(),
        "array" => {
            let inner = obj
                .get("items")
                .map(|s| schema_to_ts_depth(s, depth + 1))
                .unwrap_or_else(|| "unknown".to_owned());
            if inner.contains(" | ") {
                format!("({inner})[]")
            } else {
                format!("{inner}[]")
            }
        }
        "object" => {
            let Some(props) = obj.get("properties").and_then(JsonValue::as_object) else {
                return "Record<string, unknown>".to_owned();
            };
            let required: HashSet<&str> = obj
                .get("required")
                .and_then(JsonValue::as_array)
                .map(|arr| arr.iter().filter_map(JsonValue::as_str).collect())
                .unwrap_or_default();
            if props.is_empty() {
                return "Record<string, unknown>".to_owned();
            }
            let fields: Vec<String> = props
                .iter()
                .map(|(k, s)| {
                    let opt = if required.contains(k.as_str()) { "" } else { "?" };
                    let ts = schema_to_ts_depth(s, depth + 1);
                    format!("{k}{opt}: {ts}")
                })
                .collect();
            format!("{{ {} }}", fields.join("; "))
        }
        _ => "unknown".to_owned(),
    }
}

const fn build_b64_dec_lut() -> [u8; 256] {
    let mut t = [0xFFu8; 256];
    let mut i = 0usize;
    while i < 26 { t[b'A' as usize + i] = i as u8; t[b'a' as usize + i] = (26 + i) as u8; i += 1; }
    let mut d = 0usize;
    while d < 10 { t[b'0' as usize + d] = (52 + d) as u8; d += 1; }
    t[b'+' as usize] = 62; t[b'/' as usize] = 63; t[b'=' as usize] = 0xFE;
    t[b' ' as usize] = 0xFD; t[b'\t' as usize] = 0xFD; t[b'\n' as usize] = 0xFD; t[b'\r' as usize] = 0xFD; t[0x0C] = 0xFD;
    t
}

static B64_DEC_LUT: [u8; 256] = build_b64_dec_lut();

/// Pure-Rust RFC 4648 base64 encoder (zero external crates).
pub fn base64_encode(input: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = Vec::with_capacity(input.len().div_ceil(3) * 4);
    let (chunks, rem) = input.as_chunks::<3>();
    for &[b0, b1, b2] in chunks {
        let t = ((b0 as usize) << 16) | ((b1 as usize) << 8) | (b2 as usize);
        out.extend_from_slice(&[
            TABLE[(t >> 18) & 0x3f],
            TABLE[(t >> 12) & 0x3f],
            TABLE[(t >> 6) & 0x3f],
            TABLE[t & 0x3f],
        ]);
    }
    match rem {
        [b0] => {
            let t = (*b0 as usize) << 16;
            out.extend_from_slice(&[TABLE[(t >> 18) & 0x3f], TABLE[(t >> 12) & 0x3f], b'=', b'=']);
        }
        [b0, b1] => {
            let t = ((*b0 as usize) << 16) | ((*b1 as usize) << 8);
            out.extend_from_slice(&[
                TABLE[(t >> 18) & 0x3f],
                TABLE[(t >> 12) & 0x3f],
                TABLE[(t >> 6) & 0x3f],
                b'=',
            ]);
        }
        _ => {}
    }
    // SAFETY: `TABLE` and `b'='` are pure ASCII.
    unsafe { String::from_utf8_unchecked(out) }
}

/// Pure-Rust RFC 4648 base64 decoder with bounded output size check (zero external crates).
pub fn base64_decode(input: &str, max_bytes: usize) -> Result<Vec<u8>, String> {
    let raw = input.as_bytes();
    if raw.is_empty() {
        return Ok(Vec::new());
    }
    // Fast path: input has no ASCII whitespace (common case for JSON/replay blobs).
    if raw.len().is_multiple_of(4) && !raw.iter().any(|&b| B64_DEC_LUT[b as usize] == 0xFD) {
        return decode_b64_clean(raw, max_bytes);
    }
    let mut filtered = Vec::with_capacity(raw.len());
    for &b in raw {
        if B64_DEC_LUT[b as usize] != 0xFD {
            filtered.push(b);
        }
    }
    decode_b64_clean(&filtered, max_bytes)
}

fn decode_b64_clean(bytes: &[u8], max_bytes: usize) -> Result<Vec<u8>, String> {
    if !bytes.len().is_multiple_of(4) {
        return Err("invalid base64 length".into());
    }
    if bytes.is_empty() {
        return Ok(Vec::new());
    }
    let n_chunks = bytes.len() / 4;
    let pad = if bytes[bytes.len() - 1] == b'=' {
        if bytes[bytes.len() - 2] == b'=' { 2 } else { 1 }
    } else {
        0
    };
    let out_len = n_chunks * 3 - pad;
    if out_len > max_bytes {
        return Err(format!("decoded payload exceeds limit ({max_bytes} bytes)"));
    }
    let mut out = Vec::with_capacity(out_len);
    let chunks = bytes.as_chunks::<4>().0;
    for &[c0, c1, c2, c3] in &chunks[..n_chunks - 1] {
        let a = B64_DEC_LUT[c0 as usize];
        let b = B64_DEC_LUT[c1 as usize];
        let c = B64_DEC_LUT[c2 as usize];
        let d = B64_DEC_LUT[c3 as usize];
        if ((a | b | c | d) & 0xC0) != 0 {
            if a == 0xFE || b == 0xFE || c == 0xFE || d == 0xFE {
                return Err("unexpected base64 padding".into());
            }
            return Err("invalid base64 char".into());
        }
        let t = ((a as u32) << 18) | ((b as u32) << 12) | ((c as u32) << 6) | (d as u32);
        out.extend_from_slice(&[((t >> 16) & 0xff) as u8, ((t >> 8) & 0xff) as u8, (t & 0xff) as u8]);
    }
    let [c0, c1, c2, c3] = chunks[n_chunks - 1];
    let a = B64_DEC_LUT[c0 as usize];
    let b = B64_DEC_LUT[c1 as usize];
    if a >= 64 || b >= 64 {
        return Err("invalid base64 char".into());
    }
    let c_pad = c2 == b'=';
    let d_pad = c3 == b'=';
    if c_pad && !d_pad {
        return Err("invalid base64 padding".into());
    }
    let c = if c_pad {
        0
    } else {
        let v = B64_DEC_LUT[c2 as usize];
        if v >= 64 {
            return Err("invalid base64 char".into());
        }
        v
    };
    let d = if d_pad {
        0
    } else {
        let v = B64_DEC_LUT[c3 as usize];
        if v >= 64 {
            return Err("invalid base64 char".into());
        }
        v
    };
    let t = ((a as u32) << 18) | ((b as u32) << 12) | ((c as u32) << 6) | (d as u32);
    out.push(((t >> 16) & 0xff) as u8);
    if !c_pad {
        out.push(((t >> 8) & 0xff) as u8);
    }
    if !d_pad {
        out.push((t & 0xff) as u8);
    }
    Ok(out)
}
