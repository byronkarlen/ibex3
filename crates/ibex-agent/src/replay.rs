//! Lossless, async-event-complete deterministic replay (`ReplayValue`, `ReplayEvent`,
//! `ReplayBundle`) for offline debugging, incident reproduction, and eval regressions.
//!
//! Preserves exact JS values (`undefined`, `null`, `bool`, raw IEEE-754 `f64` bits for
//! `-0`/`NaN`/`±Infinity`, arbitrary-precision `BigInt`, UTF-8 `String`, `Uint8Array` bytes,
//! `Array`, `Object`) and records every host input including exact async `Promise` settlement
//! order so `Promise.all` / `Promise.race` replay bit-identically.
//!
//! @ref LLP 0014.003#23-lossless-async-event-complete-replaybundle-cratesibex-agentsrcreplayrs — ReplayValue, ReplayEvent & ReplayBundle

use crate::json::{JsonValue, base64_decode, base64_encode, json_to_js};
use crate::tools::EffectClass;
use ibex_heap::{
    ArrayBufferCell, ArrayCell, BigIntCell, CellHeader, CellKind, DoubleArrayCell, ElementsKind,
    ObjectCell, TypedArrayCell,
};
use ibex_seam::direct::{
    alloc_uint8_array_from_bytes, new_plain_array, new_plain_object, push_plain_array,
    set_plain_prop,
};
use ibex_value::Value;
use ibex_vm::Vm;
use ibex_vm::array::{array_get, array_len};
use ibex_vm::bigint::{BigIntVal, alloc_bigint, bigint_to_string};
use ibex_vm::object::read_own_slot;
use ibex_vm::shape::{PROP_ACCESSOR, PROP_ENUMERABLE};
use ibex_vm::string::{heap_string_to_rust, string_parts};
use std::collections::BTreeMap;

pub const REPLAY_FORMAT_VERSION: u32 = 2;
const MAX_REPLAY_DEPTH: usize = 64;
const MAX_REPLAY_NODES: usize = 65_536;
const MAX_REPLAY_BYTES: usize = 4 * 1024 * 1024;
const MAX_REPLAY_BIGINT_LIMBS: usize = 256;
const MAX_REPLAY_BIGINT_DIGITS: usize = 2_500;
pub const MAX_REPLAY_HEAP_BYTES: usize = 256 * 1024 * 1024;
pub const MAX_REPLAY_FUEL_BUDGET: u64 = 50_000_000;

struct ReplayActiveStack {
    ptrs: [u32; MAX_REPLAY_DEPTH + 2],
    len: usize,
}

impl ReplayActiveStack {
    #[inline]
    fn new() -> Self {
        Self {
            ptrs: [0; MAX_REPLAY_DEPTH + 2],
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

struct ReplayBudget {
    remaining_nodes: usize,
    remaining_bytes: usize,
}

impl ReplayBudget {
    fn new() -> Self {
        Self {
            remaining_nodes: MAX_REPLAY_NODES,
            remaining_bytes: MAX_REPLAY_BYTES,
        }
    }

    fn charge_node(&mut self) -> Result<(), String> {
        if self.remaining_nodes == 0 {
            return Err(format!("ReplayValue node count exceeded ({MAX_REPLAY_NODES})"));
        }
        self.remaining_nodes -= 1;
        Ok(())
    }

    fn charge_bytes(&mut self, n: usize) -> Result<(), String> {
        if n > self.remaining_bytes {
            return Err(format!(
                "ReplayValue byte budget exceeded ({MAX_REPLAY_BYTES})"
            ));
        }
        self.remaining_bytes -= n;
        Ok(())
    }
}

/// Lossless JS value encoding for deterministic replay records.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReplayValue {
    Undefined,
    Null,
    Bool(bool),
    NumberBits(u64),
    BigInt(String),
    String(String),
    Bytes(Vec<u8>),
    Array(Vec<ReplayValue>),
    Object(Vec<(String, ReplayValue)>),
}

impl ReplayValue {
    pub fn from_json(j: &JsonValue) -> Self {
        match j {
            JsonValue::Null => Self::Null,
            JsonValue::Bool(b) => Self::Bool(*b),
            JsonValue::Number(n) => Self::NumberBits(n.to_bits()),
            JsonValue::String(s) => Self::String(s.clone()),
            JsonValue::Array(items) => {
                Self::Array(items.iter().map(Self::from_json).collect())
            }
            JsonValue::Object(map) => Self::Object(
                map.iter()
                    .map(|(k, v)| (k.clone(), Self::from_json(v)))
                    .collect(),
            ),
        }
    }

    pub fn from_js(vm: &Vm, val: Value) -> Result<Self, String> {
        if vm.heap.is_corrupt() {
            return Err("cannot capture ReplayValue from corrupt heap".into());
        }
        let mut seen = ReplayActiveStack::new();
        let mut budget = ReplayBudget::new();
        Self::from_js_inner(vm, val, 0, &mut seen, &mut budget)
    }

    fn from_js_inner(
        vm: &Vm,
        val: Value,
        depth: usize,
        seen: &mut ReplayActiveStack,
        budget: &mut ReplayBudget,
    ) -> Result<Self, String> {
        if depth > MAX_REPLAY_DEPTH {
            return Err("ReplayValue depth exceeded".into());
        }
        budget.charge_node()?;
        if val.is_undefined() {
            return Ok(Self::Undefined);
        }
        if val.is_null() {
            return Ok(Self::Null);
        }
        if let Some(b) = val.as_bool() {
            return Ok(Self::Bool(b));
        }
        if let Some(n) = val.as_f64() {
            return Ok(Self::NumberBits(n.to_bits()));
        }
        if val.is_bigint() {
            let ptr = val.as_ptr().unwrap();
            let bi_hdr = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const BigIntCell)).header };
            if bi_hdr.aux() == 1 && ((bi_hdr.extra & 0x7fff_ffff) as usize) > MAX_REPLAY_BIGINT_LIMBS
            {
                return Err(format!(
                    "BigInt exceeds ReplayValue limb limit ({MAX_REPLAY_BIGINT_LIMBS})"
                ));
            }
            let s = bigint_to_string(vm, ptr, 10);
            budget.charge_bytes(s.len())?;
            return Ok(Self::BigInt(s));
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
            return Ok(Self::String(s));
        }
        let Some(ptr) = val.as_ptr().filter(|_| val.is_object()) else {
            return Ok(Self::Undefined);
        };
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::TypedArray) => {
                let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
                if ibex_vm::typed_array::is_typed_array_detached(vm, ta) {
                    return Ok(Self::Bytes(Vec::new()));
                }
                let byte_len = ibex_vm::typed_array::typed_array_effective_byte_len(vm, ta);
                budget.charge_bytes(byte_len)?;
                if byte_len == 0 {
                    return Ok(Self::Bytes(Vec::new()));
                }
                let slice = unsafe {
                    vm.heap.ept.resolve_subslice(
                        ta.ept_handle,
                        ibex_heap::EPT_KIND_BUFFER,
                        ta.byte_offset as usize,
                        byte_len,
                    )
                }
                .unwrap_or(&[]);
                Ok(Self::Bytes(slice.to_vec()))
            }
            Some(CellKind::ArrayBuffer) => {
                let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
                let len = ab.header.extra as usize;
                if !vm.heap.ept.is_live(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER) || len == 0 {
                    return Ok(Self::Bytes(Vec::new()));
                }
                budget.charge_bytes(len)?;
                let slice = unsafe {
                    vm.heap
                        .ept
                        .resolve_subslice(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER, 0, len)
                }
                .unwrap_or(&[]);
                Ok(Self::Bytes(slice.to_vec()))
            }
            Some(CellKind::Array) => {
                if !seen.push(ptr.raw()) {
                    return Err("circular Array in ReplayValue".into());
                }
                let len = array_len(vm, ptr);
                if len > budget.remaining_nodes {
                    seen.pop();
                    return Err(format!(
                        "Array length {len} exceeds ReplayValue node budget ({MAX_REPLAY_NODES})"
                    ));
                }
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
                    if depth + 1 > MAX_REPLAY_DEPTH {
                        seen.pop();
                        return Err("ReplayValue depth exceeded".into());
                    }
                    budget.remaining_nodes -= len;
                    let mut items = Vec::with_capacity(len);
                    for &n in slice {
                        items.push(Self::NumberBits(n.to_bits()));
                    }
                    seen.pop();
                    return Ok(Self::Array(items));
                }
                let mut items = Vec::with_capacity(len);
                for i in 0..len {
                    let item =
                        Self::from_js_inner(vm, array_get(vm, ptr, i), depth + 1, seen, budget);
                    match item {
                        Ok(rv) => items.push(rv),
                        Err(e) => {
                            seen.pop();
                            return Err(e);
                        }
                    }
                }
                seen.pop();
                Ok(Self::Array(items))
            }
            Some(CellKind::Object) => {
                if !seen.push(ptr.raw()) {
                    return Err("circular Object in ReplayValue".into());
                }
                let sh = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ObjectCell)).header.extra };
                let prop_count = vm.shapes.get(sh).prop_count as usize;
                if prop_count > budget.remaining_nodes {
                    seen.pop();
                    return Err(format!(
                        "Object property count {prop_count} exceeds ReplayValue node budget ({MAX_REPLAY_NODES})"
                    ));
                }
                let mut entries = Vec::with_capacity(prop_count);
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
                    let k = vm.roots.atoms.get_str(atom);
                    if let Err(e) = budget.charge_bytes(k.len()) {
                        seen.pop();
                        return Err(e);
                    }
                    match Self::from_js_inner(
                        vm,
                        read_own_slot(vm, ptr, desc.slot),
                        depth + 1,
                        seen,
                        budget,
                    ) {
                        Ok(rv) => entries.push((k.to_owned(), rv)),
                        Err(e) => {
                            seen.pop();
                            return Err(e);
                        }
                    }
                }
                seen.pop();
                Ok(Self::Object(entries))
            }
            _ => {
                let s = ibex_vm::format_inspect(
                    vm,
                    val,
                    &ibex_vm::InspectFormatOptions::console(),
                );
                budget.charge_bytes(s.len())?;
                Ok(Self::String(s))
            }
        }
    }

    pub fn to_js(&self, vm: &mut Vm) -> Result<Value, String> {
        self.to_js_depth(vm, 0)
    }

    fn to_js_depth(&self, vm: &mut Vm, depth: usize) -> Result<Value, String> {
        if depth > MAX_REPLAY_DEPTH {
            return Err("ReplayValue depth exceeded".into());
        }
        match self {
            Self::Undefined => Ok(Value::UNDEFINED),
            Self::Null => Ok(Value::NULL),
            Self::Bool(b) => Ok(Value::from_bool(*b)),
            Self::NumberBits(bits) => Ok(Value::from_f64(f64::from_bits(*bits))),
            Self::BigInt(s) => {
                if s.len() > MAX_REPLAY_BIGINT_DIGITS {
                    return Err(format!(
                        "BigInt string exceeds ReplayValue digit limit ({MAX_REPLAY_BIGINT_DIGITS})"
                    ));
                }
                let bi = BigIntVal::parse_str(s)
                    .map_err(|e| format!("invalid BigInt in ReplayValue '{s}': {e}"))?;
                alloc_bigint(vm, &bi).map_err(|_| "out of memory".to_owned())
            }
            Self::String(s) => {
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
            Self::Bytes(bytes) => alloc_uint8_array_from_bytes(vm, bytes)
                .map(|(view, _)| view)
                .map_err(|e| e.to_string()),
            Self::Array(items) => {
                let arr = new_plain_array(vm, items.len().min(MAX_REPLAY_NODES))
                    .map_err(|e| e.to_string())?;
                let r = vm.push_root(arr);
                for item in items {
                    let elem = match item.to_js_depth(vm, depth + 1) {
                        Ok(v) => v,
                        Err(e) => {
                            vm.pop_roots(r);
                            return Err(e);
                        }
                    };
                    let live = vm.root_at(r);
                    if let Err(e) = push_plain_array(vm, live, elem) {
                        vm.pop_roots(r);
                        return Err(e.to_string());
                    }
                }
                let out = vm.root_at(r);
                vm.pop_roots(r);
                Ok(out)
            }
            Self::Object(entries) => {
                let obj = new_plain_object(vm, entries.len().min(64) as u16)
                    .map_err(|e| e.to_string())?;
                let r = vm.push_root(obj);
                for (k, v) in entries {
                    let js_v = match v.to_js_depth(vm, depth + 1) {
                        Ok(val) => val,
                        Err(e) => {
                            vm.pop_roots(r);
                            return Err(e);
                        }
                    };
                    let live = vm.root_at(r);
                    if let Err(e) = set_plain_prop(vm, live, k, js_v) {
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

    pub fn to_json_tagged(&self) -> JsonValue {
        match self {
            Self::Undefined => JsonValue::object([("t", JsonValue::String("u".into()))]),
            Self::Null => JsonValue::object([("t", JsonValue::String("n".into()))]),
            Self::Bool(b) => JsonValue::object([
                ("t", JsonValue::String("b".into())),
                ("v", JsonValue::Bool(*b)),
            ]),
            Self::NumberBits(bits) => JsonValue::object([
                ("t", JsonValue::String("f".into())),
                ("v", JsonValue::String(format!("{bits:016x}"))),
            ]),
            Self::BigInt(s) => JsonValue::object([
                ("t", JsonValue::String("bi".into())),
                ("v", JsonValue::String(s.clone())),
            ]),
            Self::String(s) => JsonValue::object([
                ("t", JsonValue::String("s".into())),
                ("v", JsonValue::String(s.clone())),
            ]),
            Self::Bytes(b) => JsonValue::object([
                ("t", JsonValue::String("by".into())),
                ("v", JsonValue::String(hex_encode(b))),
            ]),
            Self::Array(items) => JsonValue::object([
                ("t", JsonValue::String("a".into())),
                (
                    "v",
                    JsonValue::Array(items.iter().map(Self::to_json_tagged).collect()),
                ),
            ]),
            Self::Object(entries) => {
                let arr = entries
                    .iter()
                    .map(|(k, v)| {
                        JsonValue::Array(vec![JsonValue::String(k.clone()), v.to_json_tagged()])
                    })
                    .collect();
                JsonValue::object([
                    ("t", JsonValue::String("o".into())),
                    ("v", JsonValue::Array(arr)),
                ])
            }
        }
    }

    /// Recursively apply `redactor` to all string payloads inside this `ReplayValue`.
    pub fn redact_strings(&self, redactor: &dyn Fn(&str) -> String) -> Self {
        match self {
            Self::String(s) => Self::String(redactor(s)),
            Self::Array(items) => {
                Self::Array(items.iter().map(|i| i.redact_strings(redactor)).collect())
            }
            Self::Object(entries) => Self::Object(
                entries
                    .iter()
                    .map(|(k, v)| (k.clone(), v.redact_strings(redactor)))
                    .collect(),
            ),
            other => other.clone(),
        }
    }

    pub fn from_json_tagged(j: &JsonValue) -> Result<Self, String> {
        let mut budget = ReplayBudget::new();
        Self::from_json_tagged_inner(j, 0, &mut budget)
    }

    fn from_json_tagged_inner(
        j: &JsonValue,
        depth: usize,
        budget: &mut ReplayBudget,
    ) -> Result<Self, String> {
        if depth > MAX_REPLAY_DEPTH {
            return Err("ReplayValue JSON depth exceeded".into());
        }
        budget.charge_node()?;
        let tag = j
            .get("t")
            .and_then(JsonValue::as_str)
            .ok_or_else(|| "missing ReplayValue tag 't'".to_owned())?;
        match tag {
            "u" => Ok(Self::Undefined),
            "n" => Ok(Self::Null),
            "b" => Ok(Self::Bool(
                j.get("v")
                    .and_then(JsonValue::as_bool)
                    .ok_or("invalid bool ReplayValue")?,
            )),
            "f" => {
                let hex = j
                    .get("v")
                    .and_then(JsonValue::as_str)
                    .ok_or("invalid number bits ReplayValue")?;
                let bits = u64::from_str_radix(hex, 16)
                    .map_err(|_| format!("invalid f64 hex '{hex}'"))?;
                Ok(Self::NumberBits(bits))
            }
            "bi" => {
                let s = j
                    .get("v")
                    .and_then(JsonValue::as_str)
                    .ok_or("invalid BigInt ReplayValue")?;
                if s.len() > MAX_REPLAY_BIGINT_DIGITS {
                    return Err(format!(
                        "BigInt ReplayValue exceeds digit limit ({MAX_REPLAY_BIGINT_DIGITS})"
                    ));
                }
                budget.charge_bytes(s.len())?;
                Ok(Self::BigInt(s.to_owned()))
            }
            "s" => {
                let s = j
                    .get("v")
                    .and_then(JsonValue::as_str)
                    .ok_or("invalid String ReplayValue")?;
                budget.charge_bytes(s.len())?;
                Ok(Self::String(s.to_owned()))
            }
            "by" => {
                let hex = j
                    .get("v")
                    .and_then(JsonValue::as_str)
                    .ok_or("invalid Bytes ReplayValue")?;
                budget.charge_bytes(hex.len() / 2)?;
                Ok(Self::Bytes(hex_decode(hex)?))
            }
            "a" => {
                let arr = j
                    .get("v")
                    .and_then(JsonValue::as_array)
                    .ok_or("invalid Array ReplayValue")?;
                if arr.len() > budget.remaining_nodes {
                    return Err(format!(
                        "Array ReplayValue length exceeds node budget ({MAX_REPLAY_NODES})"
                    ));
                }
                let mut out = Vec::with_capacity(arr.len().min(1024));
                for item in arr {
                    out.push(Self::from_json_tagged_inner(item, depth + 1, budget)?);
                }
                Ok(Self::Array(out))
            }
            "o" => {
                let arr = j
                    .get("v")
                    .and_then(JsonValue::as_array)
                    .ok_or("invalid Object ReplayValue")?;
                if arr.len() > budget.remaining_nodes {
                    return Err(format!(
                        "Object ReplayValue length exceeds node budget ({MAX_REPLAY_NODES})"
                    ));
                }
                let mut out = Vec::with_capacity(arr.len().min(1024));
                for pair in arr {
                    let p = pair.as_array().ok_or("invalid Object entry pair")?;
                    if p.len() != 2 {
                        return Err("Object entry pair must have len 2".into());
                    }
                    let k = p[0].as_str().ok_or("Object key must be string")?;
                    budget.charge_bytes(k.len())?;
                    let v = Self::from_json_tagged_inner(&p[1], depth + 1, budget)?;
                    out.push((k.to_owned(), v));
                }
                Ok(Self::Object(out))
            }
            other => Err(format!("unknown ReplayValue tag '{other}'")),
        }
    }
}

/// Lossless typed tool outcome payload stored in causal replay journals and `EffectLedger`
/// receipts (`LLP 0016.002` & `LLP 0016.004`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReplayPayload {
    Value(ReplayValue),
    Bytes(Vec<u8>),
    Artifact {
        sha256: String,
        byte_len: usize,
        media_type: String,
        label: Option<String>,
        taint_mask: u64,
        guest_readable: bool,
    },
}

impl ReplayPayload {
    pub fn from_json(j: &JsonValue) -> Self {
        Self::Value(ReplayValue::from_json(j))
    }

    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::Value(rv) => JsonValue::object([
                ("kind", JsonValue::String("value".into())),
                ("v", rv.to_json_tagged()),
            ]),
            Self::Bytes(b) => JsonValue::object([
                ("kind", JsonValue::String("bytes".into())),
                ("b64", JsonValue::String(base64_encode(b))),
            ]),
            Self::Artifact {
                sha256,
                byte_len,
                media_type,
                label,
                taint_mask,
                guest_readable,
            } => {
                let mut map = BTreeMap::new();
                map.insert("kind".into(), JsonValue::String("artifact".into()));
                map.insert("sha256".into(), JsonValue::String(sha256.clone()));
                map.insert("byteLen".into(), JsonValue::Number(*byte_len as f64));
                map.insert("mediaType".into(), JsonValue::String(media_type.clone()));
                if let Some(lbl) = label {
                    map.insert("label".into(), JsonValue::String(lbl.clone()));
                }
                map.insert("taintMaskHex".into(), JsonValue::String(format!("0x{taint_mask:x}")));
                map.insert("guestReadable".into(), JsonValue::Bool(*guest_readable));
                JsonValue::Object(map)
            }
        }
    }

    pub fn from_json_tagged(j: &JsonValue) -> Result<Self, String> {
        let kind = j
            .get("kind")
            .and_then(JsonValue::as_str)
            .ok_or("missing ReplayPayload kind")?;
        match kind {
            "value" => Ok(Self::Value(ReplayValue::from_json_tagged(
                j.get("v").ok_or("missing ReplayPayload v")?,
            )?)),
            "bytes" => {
                let b64 = j
                    .get("b64")
                    .and_then(JsonValue::as_str)
                    .ok_or("missing ReplayPayload b64")?;
                Ok(Self::Bytes(base64_decode(b64, 16 * 1024 * 1024)?))
            }
            "artifact" => {
                let sha256 = j
                    .get("sha256")
                    .and_then(JsonValue::as_str)
                    .ok_or("missing artifact sha256")?
                    .to_owned();
                let byte_len = j
                    .get("byteLen")
                    .and_then(JsonValue::as_u64)
                    .unwrap_or(0) as usize;
                let media_type = j
                    .get("mediaType")
                    .and_then(JsonValue::as_str)
                    .unwrap_or("application/octet-stream")
                    .to_owned();
                let label = j
                    .get("label")
                    .and_then(JsonValue::as_str)
                    .map(ToOwned::to_owned);
                let taint_mask = parse_hex_u64(
                    j.get("taintMaskHex")
                        .and_then(JsonValue::as_str)
                        .unwrap_or("0x0"),
                )?;
                let guest_readable = j
                    .get("guestReadable")
                    .and_then(JsonValue::as_bool)
                    .unwrap_or(true);
                Ok(Self::Artifact {
                    sha256,
                    byte_len,
                    media_type,
                    label,
                    taint_mask,
                    guest_readable,
                })
            }
            other => Err(format!("unknown ReplayPayload kind '{other}'")),
        }
    }
}

/// Every non-deterministic host boundary event recorded in causal `(seq, at_tick)` order (`LLP 0016.002`).
///
/// @ref LLP 0016.002#22-causal-event-journal-replay-v2-cratesibex-agentsrcreplayrs-srcreplay_execrs — causal ReplayEvent v2
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReplayEvent {
    RngDraw {
        seq: u64,
        at_tick: u64,
        word: u64,
    },
    TimerFire {
        seq: u64,
        at_tick: u64,
        timer_id: u32,
        fired_at_ms: i64,
    },
    CapInvoke {
        seq: u64,
        at_tick: u64,
        call_seq: u64,
        tool: String,
        requested_args_sha256: String,
        effect_class: EffectClass,
        is_async: bool,
    },
    ApprovalDecision {
        seq: u64,
        at_tick: u64,
        call_seq: u64,
        approved: bool,
        requested_args_sha256: String,
        effective_args_sha256: String,
        reason: Option<String>,
    },
    SyncCapReturn {
        seq: u64,
        at_tick: u64,
        call_seq: u64,
        ok: bool,
        payload: ReplayPayload,
        error: Option<String>,
        cap_denied_reason: Option<String>,
        taint_bits: u64,
    },
    PromiseSettle {
        seq: u64,
        at_tick: u64,
        call_seq: u64,
        fulfilled: bool,
        payload: ReplayPayload,
        error: Option<String>,
        cap_denied_reason: Option<String>,
        taint_bits: u64,
    },
    StopAtFuel {
        seq: u64,
        at_tick: u64,
        fuel_spent: u64,
        reason: String,
    },
}

impl ReplayEvent {
    pub fn seq(&self) -> u64 {
        match self {
            Self::RngDraw { seq, .. }
            | Self::TimerFire { seq, .. }
            | Self::CapInvoke { seq, .. }
            | Self::ApprovalDecision { seq, .. }
            | Self::SyncCapReturn { seq, .. }
            | Self::PromiseSettle { seq, .. }
            | Self::StopAtFuel { seq, .. } => *seq,
        }
    }

    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::RngDraw { seq, at_tick, word } => JsonValue::object([
                ("kind", JsonValue::String("rng".into())),
                ("seq", JsonValue::Number(*seq as f64)),
                ("atTick", JsonValue::Number(*at_tick as f64)),
                ("word", JsonValue::String(format!("{word:016x}"))),
            ]),
            Self::TimerFire {
                seq,
                at_tick,
                timer_id,
                fired_at_ms,
            } => JsonValue::object([
                ("kind", JsonValue::String("timer".into())),
                ("seq", JsonValue::Number(*seq as f64)),
                ("atTick", JsonValue::Number(*at_tick as f64)),
                ("timerId", JsonValue::Number(*timer_id as f64)),
                ("firedAtMs", JsonValue::Number(*fired_at_ms as f64)),
            ]),
            Self::CapInvoke {
                seq,
                at_tick,
                call_seq,
                tool,
                requested_args_sha256,
                effect_class,
                is_async,
            } => JsonValue::object([
                ("kind", JsonValue::String("cap_invoke".into())),
                ("seq", JsonValue::Number(*seq as f64)),
                ("atTick", JsonValue::Number(*at_tick as f64)),
                ("callSeq", JsonValue::Number(*call_seq as f64)),
                ("tool", JsonValue::String(tool.clone())),
                (
                    "requestedArgsSha256",
                    JsonValue::String(requested_args_sha256.clone()),
                ),
                ("effectClass", JsonValue::String(effect_class.as_str().into())),
                ("isAsync", JsonValue::Bool(*is_async)),
            ]),
            Self::ApprovalDecision {
                seq,
                at_tick,
                call_seq,
                approved,
                requested_args_sha256,
                effective_args_sha256,
                reason,
            } => {
                let mut m = BTreeMap::new();
                m.insert("kind".into(), JsonValue::String("approval_decision".into()));
                m.insert("seq".into(), JsonValue::Number(*seq as f64));
                m.insert("atTick".into(), JsonValue::Number(*at_tick as f64));
                m.insert("callSeq".into(), JsonValue::Number(*call_seq as f64));
                m.insert("approved".into(), JsonValue::Bool(*approved));
                m.insert(
                    "requestedArgsSha256".into(),
                    JsonValue::String(requested_args_sha256.clone()),
                );
                m.insert(
                    "effectiveArgsSha256".into(),
                    JsonValue::String(effective_args_sha256.clone()),
                );
                if let Some(r) = reason {
                    m.insert("reason".into(), JsonValue::String(r.clone()));
                }
                JsonValue::Object(m)
            }
            Self::SyncCapReturn {
                seq,
                at_tick,
                call_seq,
                ok,
                payload,
                error,
                cap_denied_reason,
                taint_bits,
            } => {
                let mut m = BTreeMap::new();
                m.insert("kind".into(), JsonValue::String("sync_cap_return".into()));
                m.insert("seq".into(), JsonValue::Number(*seq as f64));
                m.insert("atTick".into(), JsonValue::Number(*at_tick as f64));
                m.insert("callSeq".into(), JsonValue::Number(*call_seq as f64));
                m.insert("ok".into(), JsonValue::Bool(*ok));
                m.insert("payload".into(), payload.to_json());
                if let Some(e) = error {
                    m.insert("error".into(), JsonValue::String(e.clone()));
                }
                if let Some(r) = cap_denied_reason {
                    m.insert("capDeniedReason".into(), JsonValue::String(r.clone()));
                }
                m.insert("taintBitsHex".into(), JsonValue::String(format!("0x{taint_bits:x}")));
                JsonValue::Object(m)
            }
            Self::PromiseSettle {
                seq,
                at_tick,
                call_seq,
                fulfilled,
                payload,
                error,
                cap_denied_reason,
                taint_bits,
            } => {
                let mut m = BTreeMap::new();
                m.insert("kind".into(), JsonValue::String("promise_settle".into()));
                m.insert("seq".into(), JsonValue::Number(*seq as f64));
                m.insert("atTick".into(), JsonValue::Number(*at_tick as f64));
                m.insert("callSeq".into(), JsonValue::Number(*call_seq as f64));
                m.insert("fulfilled".into(), JsonValue::Bool(*fulfilled));
                m.insert("payload".into(), payload.to_json());
                if let Some(e) = error {
                    m.insert("error".into(), JsonValue::String(e.clone()));
                }
                if let Some(r) = cap_denied_reason {
                    m.insert("capDeniedReason".into(), JsonValue::String(r.clone()));
                }
                m.insert("taintBitsHex".into(), JsonValue::String(format!("0x{taint_bits:x}")));
                JsonValue::Object(m)
            }
            Self::StopAtFuel {
                seq,
                at_tick,
                fuel_spent,
                reason,
            } => JsonValue::object([
                ("kind", JsonValue::String("stop".into())),
                ("seq", JsonValue::Number(*seq as f64)),
                ("atTick", JsonValue::Number(*at_tick as f64)),
                ("fuelSpent", JsonValue::Number(*fuel_spent as f64)),
                ("reason", JsonValue::String(reason.clone())),
            ]),
        }
    }

    pub fn from_json(j: &JsonValue) -> Result<Self, String> {
        let kind = j
            .get("kind")
            .and_then(JsonValue::as_str)
            .ok_or("missing ReplayEvent kind")?;
        let seq = j.get("seq").and_then(JsonValue::as_u64).unwrap_or(0);
        let at_tick = j.get("atTick").and_then(JsonValue::as_u64).unwrap_or(0);
        match kind {
            "rng" => {
                let hex = j
                    .get("word")
                    .and_then(JsonValue::as_str)
                    .ok_or("missing rng word")?;
                let word = u64::from_str_radix(hex, 16).map_err(|_| "invalid rng hex")?;
                Ok(Self::RngDraw { seq, at_tick, word })
            }
            "timer" => Ok(Self::TimerFire {
                seq,
                at_tick,
                timer_id: j
                    .get("timerId")
                    .and_then(JsonValue::as_u64)
                    .ok_or("missing timerId")? as u32,
                fired_at_ms: j
                    .get("firedAtMs")
                    .and_then(JsonValue::as_i64)
                    .ok_or("missing firedAtMs")?,
            }),
            "cap_invoke" => Ok(Self::CapInvoke {
                seq,
                at_tick,
                call_seq: j.get("callSeq").and_then(JsonValue::as_u64).unwrap_or(seq),
                tool: j
                    .get("tool")
                    .and_then(JsonValue::as_str)
                    .ok_or("missing tool")?
                    .to_owned(),
                requested_args_sha256: j
                    .get("requestedArgsSha256")
                    .and_then(JsonValue::as_str)
                    .ok_or("missing requestedArgsSha256")?
                    .to_owned(),
                effect_class: j
                    .get("effectClass")
                    .and_then(JsonValue::as_str)
                    .and_then(EffectClass::from_str_opt)
                    .unwrap_or(EffectClass::Read),
                is_async: j
                    .get("isAsync")
                    .and_then(JsonValue::as_bool)
                    .unwrap_or(false),
            }),
            "approval_decision" => Ok(Self::ApprovalDecision {
                seq,
                at_tick,
                call_seq: j
                    .get("callSeq")
                    .and_then(JsonValue::as_u64)
                    .ok_or("missing callSeq")?,
                approved: j
                    .get("approved")
                    .and_then(JsonValue::as_bool)
                    .ok_or("missing approved")?,
                requested_args_sha256: j
                    .get("requestedArgsSha256")
                    .and_then(JsonValue::as_str)
                    .ok_or("missing requestedArgsSha256")?
                    .to_owned(),
                effective_args_sha256: j
                    .get("effectiveArgsSha256")
                    .and_then(JsonValue::as_str)
                    .ok_or("missing effectiveArgsSha256")?
                    .to_owned(),
                reason: j
                    .get("reason")
                    .and_then(JsonValue::as_str)
                    .map(ToOwned::to_owned),
            }),
            "sync_cap_return" => Ok(Self::SyncCapReturn {
                seq,
                at_tick,
                call_seq: j.get("callSeq").and_then(JsonValue::as_u64).unwrap_or(seq),
                ok: j.get("ok").and_then(JsonValue::as_bool).ok_or("missing ok")?,
                payload: ReplayPayload::from_json_tagged(
                    j.get("payload").ok_or("missing payload")?,
                )?,
                error: j
                    .get("error")
                    .and_then(JsonValue::as_str)
                    .map(ToOwned::to_owned),
                cap_denied_reason: j
                    .get("capDeniedReason")
                    .and_then(JsonValue::as_str)
                    .map(ToOwned::to_owned),
                taint_bits: parse_hex_u64(
                    j.get("taintBitsHex")
                        .and_then(JsonValue::as_str)
                        .unwrap_or("0x0"),
                )?,
            }),
            "promise_settle" => Ok(Self::PromiseSettle {
                seq,
                at_tick,
                call_seq: j.get("callSeq").and_then(JsonValue::as_u64).unwrap_or(seq),
                fulfilled: j
                    .get("fulfilled")
                    .and_then(JsonValue::as_bool)
                    .ok_or("missing fulfilled")?,
                payload: ReplayPayload::from_json_tagged(
                    j.get("payload").ok_or("missing payload")?,
                )?,
                error: j
                    .get("error")
                    .and_then(JsonValue::as_str)
                    .map(ToOwned::to_owned),
                cap_denied_reason: j
                    .get("capDeniedReason")
                    .and_then(JsonValue::as_str)
                    .map(ToOwned::to_owned),
                taint_bits: parse_hex_u64(
                    j.get("taintBitsHex")
                        .and_then(JsonValue::as_str)
                        .unwrap_or("0x0"),
                )?,
            }),
            "stop" => Ok(Self::StopAtFuel {
                seq,
                at_tick,
                fuel_spent: j
                    .get("fuelSpent")
                    .and_then(JsonValue::as_u64)
                    .ok_or("missing fuelSpent")?,
                reason: j
                    .get("reason")
                    .and_then(JsonValue::as_str)
                    .ok_or("missing reason")?
                    .to_owned(),
            }),
            other => Err(format!("unknown ReplayEvent kind '{other}'")),
        }
    }
}

/// Shared monotonic event journal recorder used by `TurnDriver`, `ToolRegistry`, and `HostRng`.
#[derive(Default)]
pub struct ReplayJournal {
    pub next_seq: u64,
    pub current_tick: u64,
    pub events: Vec<ReplayEvent>,
    /// Content-addressed artifact bytes recorded for offline replay (`sha256 -> bytes`).
    pub artifacts: BTreeMap<String, Vec<u8>>,
}

impl ReplayJournal {
    pub fn new() -> Self {
        Self {
            next_seq: 1,
            current_tick: 0,
            events: Vec::new(),
            artifacts: BTreeMap::new(),
        }
    }

    pub fn alloc_seq(&mut self) -> (u64, u64) {
        let s = self.next_seq;
        self.next_seq += 1;
        (s, self.current_tick)
    }

    pub fn advance_tick(&mut self) -> u64 {
        self.current_tick += 1;
        self.current_tick
    }

    pub fn push(&mut self, ev: ReplayEvent) {
        self.events.push(ev);
    }

    pub fn store_artifact_bytes(&mut self, sha256: &str, bytes: &[u8]) {
        if !self.artifacts.contains_key(sha256) {
            self.artifacts.insert(sha256.to_owned(), bytes.to_vec());
        }
    }
}

pub use crate::replay_ledger::{
    DivergencePolicy, EffectLedger, EffectLedgerEntry, EffectReceiptStatus, EffectSink,
    ReplayDivergence, ResumeOptions, canonical_args_sha256, compute_idempotency_key,
    parse_hex_u64, sha256_hex,
};
use crate::replay_ledger::{hex_decode, hex_encode};

/// Complete portable v2 causal replay bundle for offline reproduction of a turn.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplayBundle {
    pub format_version: u32,
    pub engine_abi_tag: String,
    pub source_sha256: String,
    pub ibc_sha256: String,
    pub base_state_digest: String,
    pub source: String,
    pub filename: String,
    pub is_typescript: bool,
    pub stateful_session: bool,
    pub initial_now_ms: i64,
    pub tz_offset_minutes: i32,
    pub seed: u64,
    pub fuel_budget: u64,
    pub max_heap_bytes: usize,
    pub workspace_modules: BTreeMap<String, String>,
    pub artifacts: BTreeMap<String, Vec<u8>>,
    pub base_checkpoint_envelope: Option<Vec<u8>>,
    pub events: Vec<ReplayEvent>,
    pub final_result: Option<ReplayValue>,
    pub final_error: Option<String>,
    pub final_fuel_spent: u64,
    pub logs: Vec<String>,
    pub taint_mask: u64,
}

impl ReplayBundle {
    pub fn to_json_string(&self) -> String {
        let mut map = BTreeMap::new();
        map.insert("formatVersion".into(), JsonValue::Number(self.format_version as f64));
        map.insert("engineAbiTag".into(), JsonValue::String(self.engine_abi_tag.clone()));
        map.insert("sourceSha256".into(), JsonValue::String(self.source_sha256.clone()));
        map.insert("ibcSha256".into(), JsonValue::String(self.ibc_sha256.clone()));
        map.insert("baseStateDigest".into(), JsonValue::String(self.base_state_digest.clone()));
        map.insert("source".into(), JsonValue::String(self.source.clone()));
        map.insert("filename".into(), JsonValue::String(self.filename.clone()));
        map.insert("isTypescript".into(), JsonValue::Bool(self.is_typescript));
        map.insert("statefulSession".into(), JsonValue::Bool(self.stateful_session));
        map.insert("initialNowMs".into(), JsonValue::Number(self.initial_now_ms as f64));
        map.insert("tzOffsetMinutes".into(), JsonValue::Number(self.tz_offset_minutes as f64));
        map.insert("seedHex".into(), JsonValue::String(format!("{:016x}", self.seed)));
        map.insert("fuelBudget".into(), JsonValue::String(self.fuel_budget.to_string()));
        map.insert("maxHeapBytes".into(), JsonValue::Number(self.max_heap_bytes as f64));
        if !self.workspace_modules.is_empty() {
            let ws = self
                .workspace_modules
                .iter()
                .map(|(k, v)| (k.clone(), JsonValue::String(v.clone())))
                .collect();
            map.insert("workspaceModules".into(), JsonValue::Object(ws));
        }
        if !self.artifacts.is_empty() {
            let arts = self
                .artifacts
                .iter()
                .map(|(k, v)| (k.clone(), JsonValue::String(base64_encode(v))))
                .collect();
            map.insert("artifacts".into(), JsonValue::Object(arts));
        }
        if let Some(ref env) = self.base_checkpoint_envelope {
            map.insert("baseCheckpointB64".into(), JsonValue::String(base64_encode(env)));
        }
        map.insert(
            "events".into(),
            JsonValue::Array(self.events.iter().map(ReplayEvent::to_json).collect()),
        );
        map.insert(
            "finalResult".into(),
            match &self.final_result {
                Some(rv) => rv.to_json_tagged(),
                None => JsonValue::Null,
            },
        );
        map.insert(
            "finalError".into(),
            match &self.final_error {
                Some(s) => JsonValue::String(s.clone()),
                None => JsonValue::Null,
            },
        );
        map.insert("finalFuelSpent".into(), JsonValue::Number(self.final_fuel_spent as f64));
        map.insert(
            "logs".into(),
            JsonValue::Array(self.logs.iter().cloned().map(JsonValue::String).collect()),
        );
        map.insert(
            "taintMaskHex".into(),
            JsonValue::String(format!("0x{:x}", self.taint_mask)),
        );
        JsonValue::Object(map).to_json_string()
    }

    /// Produce a clearly marked **non-replayable** redacted audit JSON export when secret
    /// taint bits are active (`LLP 0016.004 §2.2`).
    pub fn to_redacted_audit_json(&self, placeholder: &str) -> String {
        let mut map = BTreeMap::new();
        map.insert("nonReplayableRedacted".into(), JsonValue::Bool(true));
        map.insert("formatVersion".into(), JsonValue::Number(self.format_version as f64));
        map.insert("sourceSha256".into(), JsonValue::String(self.source_sha256.clone()));
        map.insert("baseStateDigest".into(), JsonValue::String(self.base_state_digest.clone()));
        map.insert("eventCount".into(), JsonValue::Number(self.events.len() as f64));
        map.insert("finalResult".into(), JsonValue::String(placeholder.to_owned()));
        map.insert(
            "finalError".into(),
            if self.final_error.is_some() {
                JsonValue::String(placeholder.to_owned())
            } else {
                JsonValue::Null
            },
        );
        map.insert("finalFuelSpent".into(), JsonValue::Number(self.final_fuel_spent as f64));
        JsonValue::Object(map).to_json_string()
    }

    pub fn from_json_str(s: &str) -> Result<Self, String> {
        let j = JsonValue::parse(s)?;
        if j.get("nonReplayableRedacted").and_then(JsonValue::as_bool) == Some(true) {
            return Err("cannot replay a redacted audit-only bundle".into());
        }
        let format_version = j
            .get("formatVersion")
            .and_then(JsonValue::as_u64)
            .ok_or("missing formatVersion")? as u32;
        if format_version != REPLAY_FORMAT_VERSION {
            return Err(format!("unsupported ReplayBundle version {format_version}"));
        }
        let events_arr = j
            .get("events")
            .and_then(JsonValue::as_array)
            .ok_or("missing events array")?;
        let mut events = Vec::with_capacity(events_arr.len().min(1024));
        for ev in events_arr {
            events.push(ReplayEvent::from_json(ev)?);
        }
        let final_result = match j.get("finalResult") {
            Some(JsonValue::Null) | None => None,
            Some(v) => Some(ReplayValue::from_json_tagged(v)?),
        };
        let final_error = j
            .get("finalError")
            .and_then(JsonValue::as_str)
            .map(ToOwned::to_owned);
        let fuel_budget = match j.get("fuelBudget") {
            Some(JsonValue::String(s)) => s.parse::<u64>().map_err(|_| "invalid fuelBudget")?,
            Some(JsonValue::Number(n)) if n.is_finite() && *n >= 0.0 && *n <= (u64::MAX as f64) => {
                *n as u64
            }
            _ => return Err("missing or invalid fuelBudget".into()),
        };
        let max_heap_bytes = j
            .get("maxHeapBytes")
            .and_then(JsonValue::as_u64)
            .unwrap_or(32 * 1024 * 1024);
        if max_heap_bytes == 0 || (max_heap_bytes as usize) > MAX_REPLAY_HEAP_BYTES {
            return Err(format!(
                "ReplayBundle maxHeapBytes {max_heap_bytes} out of bounds (1..={MAX_REPLAY_HEAP_BYTES})"
            ));
        }
        let taint_mask = match j.get("taintMaskHex") {
            Some(JsonValue::String(s)) => {
                let raw = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")).unwrap_or(s);
                u64::from_str_radix(raw, 16).map_err(|_| "invalid taintMaskHex")?
            }
            None | Some(JsonValue::Null) => j
                .get("taintMask")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0),
            _ => return Err("invalid taintMaskHex".into()),
        };
        let seed = j
            .get("seedHex")
            .and_then(JsonValue::as_str)
            .map(|h| u64::from_str_radix(h, 16).map_err(|_| "invalid seedHex".to_owned()))
            .transpose()?
            .unwrap_or(0x9e37_79b9_7f4a_7c15);
        let mut workspace_modules = BTreeMap::new();
        if let Some(ws) = j.get("workspaceModules").and_then(JsonValue::as_object) {
            for (k, v) in ws {
                if let Some(src) = v.as_str() {
                    workspace_modules.insert(k.clone(), src.to_owned());
                }
            }
        }
        let mut artifacts = BTreeMap::new();
        if let Some(arts) = j.get("artifacts").and_then(JsonValue::as_object) {
            for (k, v) in arts {
                if let Some(b64) = v.as_str() {
                    artifacts.insert(k.clone(), base64_decode(b64, 32 * 1024 * 1024)?);
                }
            }
        }
        let base_checkpoint_envelope = j
            .get("baseCheckpointB64")
            .and_then(JsonValue::as_str)
            .map(|b64| base64_decode(b64, 64 * 1024 * 1024))
            .transpose()?;
        let logs = j
            .get("logs")
            .and_then(JsonValue::as_array)
            .map(|arr| {
                arr.iter()
                    .filter_map(JsonValue::as_str)
                    .map(ToOwned::to_owned)
                    .collect()
            })
            .unwrap_or_default();

        Ok(Self {
            format_version,
            engine_abi_tag: j
                .get("engineAbiTag")
                .and_then(JsonValue::as_str)
                .unwrap_or("")
                .to_owned(),
            source_sha256: j
                .get("sourceSha256")
                .and_then(JsonValue::as_str)
                .ok_or("missing sourceSha256")?
                .to_owned(),
            ibc_sha256: j
                .get("ibcSha256")
                .and_then(JsonValue::as_str)
                .unwrap_or("")
                .to_owned(),
            base_state_digest: j
                .get("baseStateDigest")
                .and_then(JsonValue::as_str)
                .unwrap_or("")
                .to_owned(),
            source: j
                .get("source")
                .and_then(JsonValue::as_str)
                .ok_or("missing source")?
                .to_owned(),
            filename: j
                .get("filename")
                .and_then(JsonValue::as_str)
                .unwrap_or("turn.ts")
                .to_owned(),
            is_typescript: j
                .get("isTypescript")
                .and_then(JsonValue::as_bool)
                .unwrap_or(true),
            stateful_session: j
                .get("statefulSession")
                .and_then(JsonValue::as_bool)
                .unwrap_or(true),
            initial_now_ms: j
                .get("initialNowMs")
                .and_then(JsonValue::as_i64)
                .unwrap_or(0),
            tz_offset_minutes: j
                .get("tzOffsetMinutes")
                .and_then(JsonValue::as_i64)
                .unwrap_or(0) as i32,
            seed,
            fuel_budget,
            max_heap_bytes: max_heap_bytes as usize,
            workspace_modules,
            artifacts,
            base_checkpoint_envelope,
            events,
            final_result,
            final_error,
            final_fuel_spent: j
                .get("finalFuelSpent")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0),
            logs,
            taint_mask,
        })
    }
}

/// Convert a `JsonValue` directly to `Value` (re-export convenience for replay helpers).
pub fn replay_json_to_js(vm: &mut Vm, j: &JsonValue) -> Result<Value, String> {
    json_to_js(vm, j)
}
