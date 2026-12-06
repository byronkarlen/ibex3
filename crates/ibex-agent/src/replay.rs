//! Lossless, async-event-complete deterministic replay (`ReplayValue`, `ReplayEvent`,
//! `ReplayBundle`) for offline debugging, incident reproduction, and eval regressions.
//!
//! Preserves exact JS values (`undefined`, `null`, `bool`, raw IEEE-754 `f64` bits for
//! `-0`/`NaN`/`±Infinity`, arbitrary-precision `BigInt`, UTF-8 `String`, `Uint8Array` bytes,
//! `Array`, `Object`) and records every host input including exact async `Promise` settlement
//! order so `Promise.all` / `Promise.race` replay bit-identically.
//!
//! @ref LLP 0014.003#23-lossless-async-event-complete-replaybundle-cratesibex-agentsrcreplayrs — ReplayValue, ReplayEvent & ReplayBundle

use crate::json::{JsonValue, json_to_js};
use ibex_heap::{ArrayBufferCell, BigIntCell, CellHeader, CellKind, ObjectCell, TypedArrayCell};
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
use ibex_vm::string::heap_string_to_rust;
use std::collections::{BTreeMap, HashSet};

pub const REPLAY_FORMAT_VERSION: u32 = 1;
const MAX_REPLAY_DEPTH: usize = 64;
const MAX_REPLAY_NODES: usize = 65_536;
const MAX_REPLAY_BYTES: usize = 4 * 1024 * 1024;
const MAX_REPLAY_BIGINT_LIMBS: usize = 256;
const MAX_REPLAY_BIGINT_DIGITS: usize = 2_500;
pub const MAX_REPLAY_HEAP_BYTES: usize = 256 * 1024 * 1024;
pub const MAX_REPLAY_FUEL_BUDGET: u64 = 50_000_000;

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
        let mut seen = HashSet::new();
        let mut budget = ReplayBudget::new();
        Self::from_js_inner(vm, val, 0, &mut seen, &mut budget)
    }

    fn from_js_inner(
        vm: &Vm,
        val: Value,
        depth: usize,
        seen: &mut HashSet<u32>,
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
            let s = unsafe { heap_string_to_rust(&vm.heap, val.as_ptr().unwrap()) };
            budget.charge_bytes(s.len())?;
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
                if !seen.insert(ptr.raw()) {
                    return Err("circular Array in ReplayValue".into());
                }
                let len = array_len(vm, ptr);
                if len > budget.remaining_nodes {
                    seen.remove(&ptr.raw());
                    return Err(format!(
                        "Array length {len} exceeds ReplayValue node budget ({MAX_REPLAY_NODES})"
                    ));
                }
                let mut items = Vec::with_capacity(len.min(1024));
                for i in 0..len {
                    let item =
                        Self::from_js_inner(vm, array_get(vm, ptr, i), depth + 1, seen, budget);
                    match item {
                        Ok(rv) => items.push(rv),
                        Err(e) => {
                            seen.remove(&ptr.raw());
                            return Err(e);
                        }
                    }
                }
                seen.remove(&ptr.raw());
                Ok(Self::Array(items))
            }
            Some(CellKind::Object) => {
                if !seen.insert(ptr.raw()) {
                    return Err("circular Object in ReplayValue".into());
                }
                let sh = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ObjectCell)).header.extra };
                let prop_count = vm.shapes.get(sh).prop_count as usize;
                if prop_count > budget.remaining_nodes {
                    seen.remove(&ptr.raw());
                    return Err(format!(
                        "Object property count {prop_count} exceeds ReplayValue node budget ({MAX_REPLAY_NODES})"
                    ));
                }
                let mut entries = Vec::new();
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
                        seen.remove(&ptr.raw());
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
                            seen.remove(&ptr.raw());
                            return Err(e);
                        }
                    }
                }
                seen.remove(&ptr.raw());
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
                let p = vm.alloc_str(s).map_err(|_| "out of memory".to_owned())?;
                Ok(Value::from_string(p))
            }
            Self::Bytes(bytes) => alloc_uint8_array_from_bytes(vm, bytes)
                .map(|(view, _)| view)
                .map_err(|e| e.to_string()),
            Self::Array(items) => {
                let arr = new_plain_array(vm, items.len().min(1024)).map_err(|e| e.to_string())?;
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

/// Every non-deterministic host boundary event recorded during a turn.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReplayEvent {
    ClockRead { now_ms: i64 },
    RngDraw { word: u64 },
    TimerFire { timer_id: u32, fired_at_ms: i64 },
    CapInvoke { seq: u64, tool: String, args: ReplayValue },
    SyncCapReturn { seq: u64, ok: bool, value: ReplayValue },
    PromiseSettle { seq: u64, fulfilled: bool, value: ReplayValue },
    StopAtFuel { fuel_spent: u64, reason: String },
}

impl ReplayEvent {
    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::ClockRead { now_ms } => JsonValue::object([
                ("kind", JsonValue::String("clock".into())),
                ("nowMs", JsonValue::Number(*now_ms as f64)),
            ]),
            Self::RngDraw { word } => JsonValue::object([
                ("kind", JsonValue::String("rng".into())),
                ("word", JsonValue::String(format!("{word:016x}"))),
            ]),
            Self::TimerFire {
                timer_id,
                fired_at_ms,
            } => JsonValue::object([
                ("kind", JsonValue::String("timer".into())),
                ("timerId", JsonValue::Number(*timer_id as f64)),
                ("firedAtMs", JsonValue::Number(*fired_at_ms as f64)),
            ]),
            Self::CapInvoke { seq, tool, args } => JsonValue::object([
                ("kind", JsonValue::String("cap_invoke".into())),
                ("seq", JsonValue::Number(*seq as f64)),
                ("tool", JsonValue::String(tool.clone())),
                ("args", args.to_json_tagged()),
            ]),
            Self::SyncCapReturn { seq, ok, value } => JsonValue::object([
                ("kind", JsonValue::String("sync_cap_return".into())),
                ("seq", JsonValue::Number(*seq as f64)),
                ("ok", JsonValue::Bool(*ok)),
                ("value", value.to_json_tagged()),
            ]),
            Self::PromiseSettle {
                seq,
                fulfilled,
                value,
            } => JsonValue::object([
                ("kind", JsonValue::String("promise_settle".into())),
                ("seq", JsonValue::Number(*seq as f64)),
                ("fulfilled", JsonValue::Bool(*fulfilled)),
                ("value", value.to_json_tagged()),
            ]),
            Self::StopAtFuel { fuel_spent, reason } => JsonValue::object([
                ("kind", JsonValue::String("stop".into())),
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
        match kind {
            "clock" => Ok(Self::ClockRead {
                now_ms: j
                    .get("nowMs")
                    .and_then(JsonValue::as_i64)
                    .ok_or("missing clock nowMs")?,
            }),
            "rng" => {
                let hex = j
                    .get("word")
                    .and_then(JsonValue::as_str)
                    .ok_or("missing rng word")?;
                let word = u64::from_str_radix(hex, 16).map_err(|_| "invalid rng hex")?;
                Ok(Self::RngDraw { word })
            }
            "timer" => Ok(Self::TimerFire {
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
                seq: j.get("seq").and_then(JsonValue::as_u64).ok_or("missing seq")?,
                tool: j
                    .get("tool")
                    .and_then(JsonValue::as_str)
                    .ok_or("missing tool")?
                    .to_owned(),
                args: ReplayValue::from_json_tagged(j.get("args").ok_or("missing args")?)?,
            }),
            "sync_cap_return" => Ok(Self::SyncCapReturn {
                seq: j.get("seq").and_then(JsonValue::as_u64).ok_or("missing seq")?,
                ok: j.get("ok").and_then(JsonValue::as_bool).ok_or("missing ok")?,
                value: ReplayValue::from_json_tagged(j.get("value").ok_or("missing value")?)?,
            }),
            "promise_settle" => Ok(Self::PromiseSettle {
                seq: j.get("seq").and_then(JsonValue::as_u64).ok_or("missing seq")?,
                fulfilled: j
                    .get("fulfilled")
                    .and_then(JsonValue::as_bool)
                    .ok_or("missing fulfilled")?,
                value: ReplayValue::from_json_tagged(j.get("value").ok_or("missing value")?)?,
            }),
            "stop" => Ok(Self::StopAtFuel {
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

/// Complete portable replay artifact for offline reproduction of a turn.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplayBundle {
    pub format_version: u32,
    pub source_sha256: String,
    pub source: String,
    pub filename: String,
    pub is_typescript: bool,
    pub initial_now_ms: i64,
    pub tz_offset_minutes: i32,
    pub fuel_budget: u64,
    pub max_heap_bytes: usize,
    pub events: Vec<ReplayEvent>,
    pub final_result: Option<ReplayValue>,
    pub final_error: Option<String>,
    pub final_fuel_spent: u64,
    pub taint_mask: u64,
}

impl ReplayBundle {
    pub fn to_json_string(&self) -> String {
        let mut map = BTreeMap::new();
        map.insert(
            "formatVersion".into(),
            JsonValue::Number(self.format_version as f64),
        );
        map.insert(
            "sourceSha256".into(),
            JsonValue::String(self.source_sha256.clone()),
        );
        map.insert("source".into(), JsonValue::String(self.source.clone()));
        map.insert("filename".into(), JsonValue::String(self.filename.clone()));
        map.insert(
            "isTypescript".into(),
            JsonValue::Bool(self.is_typescript),
        );
        map.insert(
            "initialNowMs".into(),
            JsonValue::Number(self.initial_now_ms as f64),
        );
        map.insert(
            "tzOffsetMinutes".into(),
            JsonValue::Number(self.tz_offset_minutes as f64),
        );
        map.insert(
            "fuelBudget".into(),
            JsonValue::String(self.fuel_budget.to_string()),
        );
        map.insert(
            "maxHeapBytes".into(),
            JsonValue::Number(self.max_heap_bytes as f64),
        );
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
        map.insert(
            "finalFuelSpent".into(),
            JsonValue::Number(self.final_fuel_spent as f64),
        );
        map.insert(
            "taintMaskHex".into(),
            JsonValue::String(format!("0x{:x}", self.taint_mask)),
        );
        JsonValue::Object(map).to_json_string()
    }

    pub fn from_json_str(s: &str) -> Result<Self, String> {
        let j = JsonValue::parse(s)?;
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
        Ok(Self {
            format_version,
            source_sha256: j
                .get("sourceSha256")
                .and_then(JsonValue::as_str)
                .ok_or("missing sourceSha256")?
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
            initial_now_ms: j
                .get("initialNowMs")
                .and_then(JsonValue::as_i64)
                .unwrap_or(0),
            tz_offset_minutes: j
                .get("tzOffsetMinutes")
                .and_then(JsonValue::as_i64)
                .unwrap_or(0) as i32,
            fuel_budget,
            max_heap_bytes: max_heap_bytes as usize,
            events,
            final_result,
            final_error,
            final_fuel_spent: j
                .get("finalFuelSpent")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0),
            taint_mask,
        })
    }
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    use sha2::{Digest, Sha256};
    let mut h = Sha256::new();
    h.update(bytes);
    hex_encode(&h.finalize())
}

fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0xf) as usize] as char);
    }
    out
}

fn hex_decode(s: &str) -> Result<Vec<u8>, String> {
    if !s.len().is_multiple_of(2) {
        return Err("odd hex length".into());
    }
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for i in (0..bytes.len()).step_by(2) {
        let hi = hex_nibble(bytes[i])?;
        let lo = hex_nibble(bytes[i + 1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn hex_nibble(b: u8) -> Result<u8, String> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(format!("invalid hex digit '{}'", b as char)),
    }
}

/// Convert a `JsonValue` directly to `Value` (re-export convenience for replay helpers).
pub fn replay_json_to_js(vm: &mut Vm, j: &JsonValue) -> Result<Value, String> {
    json_to_js(vm, j)
}
