//! Shared cycle-safe, side-effect-free, budget-bounded JavaScript value inspector and
//! `ShapeTable`-driven structural type summarizer.
//!
//! Used by `console.*`, `ibex3 --print-result` / `--json`, `ibex3-repl`, and `ibex-agent`.
//! Never invokes JS getters or custom `toString()` methods, so it is safe on untrusted objects
//! and after OOM/fuel/deadline stops (as long as the heap is not mid-GC corrupt).
//!
//! @ref LLP 0014.000#24-shared-cycle-safe-formatter-inspect_fmtrs-shapetable-type-sketches--complete-console — shared inspect formatter & shape sketches

use crate::array::{array_get, array_len};
use crate::object::read_own_slot;
use crate::promise::{PROMISE_FULFILLED, PROMISE_PENDING, PROMISE_REJECTED};
use crate::shape::{PROP_ACCESSOR, PROP_ENUMERABLE};
use crate::string::heap_string_to_rust;
use crate::vm::Vm;
use ibex_heap::{
    ArrayBufferCell, CellHeader, CellKind, ClosureCell, CollectionCell, NativeFnCell, ObjectCell,
    PromiseCell, RegExpCell, SmallValueArrayCell, TypedArrayCell,
};
use ibex_value::{HeapPtr32, SmallValue, Value};
use std::collections::{BTreeMap, HashSet};

/// Formatting limits and presentation options for [`format_inspect`].
#[derive(Clone, Debug)]
pub struct InspectFormatOptions {
    pub max_depth: usize,
    pub max_bytes: usize,
    pub max_array_items: usize,
    pub max_object_keys: usize,
    pub max_collection_items: usize,
    pub max_string_len: usize,
    pub color: bool,
    pub quote_top_level_strings: bool,
}

impl Default for InspectFormatOptions {
    fn default() -> Self {
        Self {
            max_depth: 4,
            max_bytes: 32 * 1024,
            max_array_items: 100,
            max_object_keys: 64,
            max_collection_items: 50,
            max_string_len: 4_096,
            color: false,
            quote_top_level_strings: true,
        }
    }
}

impl InspectFormatOptions {
    /// Preset for `console.log`/`info`/`warn`/`error`/`debug` (unquoted top-level strings).
    pub fn console() -> Self {
        Self {
            quote_top_level_strings: false,
            ..Self::default()
        }
    }

    /// Preset for interactive REPL output (optional ANSI colors, quoted strings).
    pub fn repl(color: bool) -> Self {
        Self {
            color,
            quote_top_level_strings: true,
            ..Self::default()
        }
    }
}

const RESET: &str = "\x1b[0m";
const DIM: &str = "\x1b[90m";
const BOLD: &str = "\x1b[1m";
const RED: &str = "\x1b[31m";
const GREEN: &str = "\x1b[32m";
const YELLOW: &str = "\x1b[33m";
const MAGENTA: &str = "\x1b[35m";
const CYAN: &str = "\x1b[36m";

/// Side-effect-free own/prototype data-property lookup (never invokes JS getters).
pub fn read_data_prop_inert(vm: &Vm, mut cur: Value, atom: u32) -> Option<Value> {
    if vm.heap.is_corrupt() {
        return None;
    }
    let mut hops = 0;
    while cur.is_object() && hops < 32 {
        hops += 1;
        let ptr = cur.as_ptr()?;
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        let obj_ptr = match hdr.kind() {
            Some(CellKind::Object) => Some(ptr),
            Some(CellKind::Array) => {
                let p = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayCell)).props };
                (!p.is_null()).then_some(p)
            }
            Some(CellKind::Closure) => {
                let p = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ClosureCell)).props };
                (!p.is_null()).then_some(p)
            }
            Some(CellKind::NativeFn) => {
                let p = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const NativeFnCell)).props };
                (!p.is_null()).then_some(p)
            }
            _ => None,
        };
        if let Some(op) = obj_ptr {
            let ohdr = unsafe { *(vm.heap.ptr_to_raw(op) as *const CellHeader) };
            if let Some(desc) = vm.shapes.lookup(ohdr.extra, atom) {
                if (desc.attrs & PROP_ACCESSOR) != 0 {
                    return None;
                }
                return Some(read_own_slot(vm, op, desc.slot));
            }
        }
        let proto = crate::es2024_ops::prototype_of(vm, cur);
        if proto.is_null() {
            break;
        }
        cur = Value::from_object(proto);
    }
    None
}

/// Format a single JS value with bounded depth, cycle detection, and hard output byte/node caps.
pub fn format_inspect(vm: &Vm, val: Value, opts: &InspectFormatOptions) -> String {
    if vm.heap.is_corrupt() {
        return "[unavailable: corrupt heap]".to_owned();
    }
    let byte_budget = if opts.max_bytes == 0 {
        usize::MAX
    } else {
        opts.max_bytes.saturating_mul(2).max(256)
    };
    let mut f = Inspector {
        vm,
        opts,
        seen: HashSet::new(),
        remaining_nodes: 2_048,
        remaining_bytes: byte_budget,
    };
    let rendered = f.format_val(val, 0, false);
    truncate_utf8_with_marker(rendered, opts.max_bytes)
}

/// Format multiple `console.*` arguments joined by spaces within `opts.max_bytes`.
pub fn format_console_args(vm: &Vm, args: &[Value], opts: &InspectFormatOptions) -> String {
    if vm.heap.is_corrupt() {
        return "[unavailable: corrupt heap]".to_owned();
    }
    let mut out = String::new();
    for (i, &arg) in args.iter().enumerate() {
        if i > 0 {
            out.push(' ');
        }
        let rem = opts.max_bytes.saturating_sub(out.len());
        if rem == 0 {
            out.push_str("... [truncated]");
            break;
        }
        let mut sub_opts = opts.clone();
        sub_opts.max_bytes = rem;
        let part = format_inspect(vm, arg, &sub_opts);
        out.push_str(&part);
    }
    truncate_utf8_with_marker(out, opts.max_bytes)
}

/// O(1)-per-shape structural type sketch for large arrays and objects using `ibex-vm`'s `ShapeTable`.
///
/// Example: `Array(14820) of { id: number, name: string } [sample: { id: 1, name: 'a' }]`.
pub fn summarize_value_shape(vm: &Vm, val: Value, max_bytes: usize) -> String {
    if vm.heap.is_corrupt() {
        return "[unavailable: corrupt heap]".to_owned();
    }
    if let Some(ptr) = val.as_ptr().filter(|_| val.is_object()) {
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        if hdr.kind() == Some(CellKind::Array) {
            let len = array_len(vm, ptr);
            if len > 8 {
                let sample_n = len.min(64);
                let mut shape_counts: BTreeMap<String, usize> = BTreeMap::new();
                for i in 0..sample_n {
                    let elem = array_get(vm, ptr, i);
                    let ty = quick_value_type_sketch(vm, elem, 0);
                    *shape_counts.entry(ty).or_insert(0) += 1;
                }
                let mut types: Vec<(String, usize)> = shape_counts.into_iter().collect();
                types.sort_by_key(|a| std::cmp::Reverse(a.1));
                let type_expr = types
                    .iter()
                    .take(3)
                    .map(|(t, _)| t.as_str())
                    .collect::<Vec<_>>()
                    .join(" | ");
                let mut sample_opts = InspectFormatOptions {
                    max_depth: 2,
                    max_bytes: max_bytes.min(1024),
                    max_array_items: 3,
                    max_object_keys: 12,
                    max_string_len: 128,
                    ..InspectFormatOptions::default()
                };
                sample_opts.max_bytes = max_bytes.saturating_sub(128).min(1024);
                let mut previews = Vec::new();
                for i in 0..len.min(2) {
                    previews.push(format_inspect(vm, array_get(vm, ptr, i), &sample_opts));
                }
                let summary = format!(
                    "Array({len}) of {type_expr} [sample: {}]",
                    previews.join(", ")
                );
                return truncate_utf8_with_marker(summary, max_bytes);
            }
        }
    }
    let opts = InspectFormatOptions {
        max_bytes,
        ..InspectFormatOptions::default()
    };
    format_inspect(vm, val, &opts)
}

fn quick_value_type_sketch(vm: &Vm, v: Value, depth: usize) -> String {
    if v.is_undefined() {
        return "undefined".into();
    }
    if v.is_null() {
        return "null".into();
    }
    if v.as_bool().is_some() {
        return "boolean".into();
    }
    if v.as_f64().is_some() {
        return "number".into();
    }
    if v.is_string() {
        return "string".into();
    }
    if v.is_bigint() {
        return "bigint".into();
    }
    if v.as_symbol().is_some() {
        return "symbol".into();
    }
    if v.as_host_cap().is_some() {
        return "HostCap".into();
    }
    let Some(ptr) = v.as_ptr().filter(|_| v.is_object()) else {
        return "unknown".into();
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::Array) => format!("Array({})", array_len(vm, ptr)),
        Some(CellKind::TypedArray) => typed_array_kind_name(hdr.aux()).into(),
        Some(CellKind::ArrayBuffer) => "ArrayBuffer".into(),
        Some(CellKind::Map) => "Map".into(),
        Some(CellKind::Set) => "Set".into(),
        Some(CellKind::Promise) => "Promise".into(),
        Some(CellKind::RegExp) => "RegExp".into(),
        Some(CellKind::Closure | CellKind::NativeFn) => "Function".into(),
        Some(CellKind::Object) => {
            if depth >= 1 {
                return "Object".into();
            }
            let keys = vm.shapes.own_keys_in_order(hdr.extra);
            let mut fields = Vec::new();
            for (atom, desc) in keys {
                if (desc.attrs & PROP_ENUMERABLE) == 0 || (atom as usize) >= vm.roots.atoms.cells.len() {
                    continue;
                }
                if vm.roots.atoms.is_hidden_atom(atom) {
                    continue;
                }
                let name = vm.roots.atoms.get_str(atom);
                if fields.len() >= 8 {
                    fields.push("...".to_owned());
                    break;
                }
                let fty = if (desc.attrs & PROP_ACCESSOR) != 0 {
                    "accessor".to_owned()
                } else {
                    quick_value_type_sketch(vm, read_own_slot(vm, ptr, desc.slot), depth + 1)
                };
                fields.push(format!("{name}: {fty}"));
            }
            if fields.is_empty() {
                "{}".into()
            } else {
                format!("{{ {} }}", fields.join(", "))
            }
        }
        _ => "object".into(),
    }
}

fn typed_array_kind_name(kind_raw: u16) -> &'static str {
    match kind_raw {
        0 => "Uint8Array",
        1 => "Int8Array",
        2 => "Uint8ClampedArray",
        3 => "Int16Array",
        4 => "Uint16Array",
        5 => "Int32Array",
        6 => "Uint32Array",
        7 => "Float32Array",
        8 => "Float64Array",
        9 => "BigInt64Array",
        10 => "BigUint64Array",
        _ => "TypedArray",
    }
}

fn truncate_utf8_with_marker(s: String, max_bytes: usize) -> String {
    if max_bytes == 0 || s.len() <= max_bytes {
        return s;
    }
    let marker = "... [truncated]";
    if max_bytes <= marker.len() {
        return marker[..max_bytes].to_owned();
    }
    let mut cut = max_bytes - marker.len();
    while cut > 0 && !s.is_char_boundary(cut) {
        cut -= 1;
    }
    let mut out = String::with_capacity(max_bytes);
    out.push_str(&s[..cut]);
    out.push_str(marker);
    out
}

struct Inspector<'a> {
    vm: &'a Vm,
    opts: &'a InspectFormatOptions,
    seen: HashSet<u32>,
    remaining_nodes: usize,
    remaining_bytes: usize,
}

impl Inspector<'_> {
    #[inline]
    fn charge_node(&mut self) -> bool {
        if self.remaining_nodes == 0 || self.remaining_bytes == 0 {
            return false;
        }
        self.remaining_nodes -= 1;
        true
    }

    #[inline]
    fn charge_bytes(&mut self, n: usize) {
        self.remaining_bytes = self.remaining_bytes.saturating_sub(n);
    }

    fn paint(&self, code: &str, text: &str) -> String {
        if self.opts.color {
            format!("{code}{text}{RESET}")
        } else {
            text.to_owned()
        }
    }

    fn format_val(&mut self, v: Value, depth: usize, in_container: bool) -> String {
        if !self.charge_node() {
            return self.paint(DIM, "...");
        }
        if v.is_undefined() {
            return self.paint(DIM, "undefined");
        }
        if v.is_null() {
            return self.paint(BOLD, "null");
        }
        if let Some(b) = v.as_bool() {
            return self.paint(YELLOW, if b { "true" } else { "false" });
        }
        if let Some(n) = v.as_f64() {
            let s = if n == 0.0 && n.is_sign_negative() {
                "-0".to_owned()
            } else {
                crate::string::js_f64_to_string(n)
            };
            return self.paint(YELLOW, &s);
        }
        if v.is_string() {
            let raw = unsafe { heap_string_to_rust(&self.vm.heap, v.as_ptr().unwrap()) };
            let clipped = if raw.len() > self.opts.max_string_len {
                let mut end = self.opts.max_string_len;
                while end > 0 && !raw.is_char_boundary(end) {
                    end -= 1;
                }
                format!("{}... ({} more chars)", &raw[..end], raw.len() - end)
            } else {
                raw
            };
            if !in_container && !self.opts.quote_top_level_strings {
                return clipped;
            }
            let quoted = quote_js_string(&clipped);
            return self.paint(GREEN, &quoted);
        }
        if v.is_bigint() {
            let s = format!("{}n", crate::bigint::bigint_to_string(self.vm, v.as_ptr().unwrap(), 10));
            return self.paint(YELLOW, &s);
        }
        if let Some(sym) = v.as_symbol() {
            let s = self.vm.symbols.format_symbol(sym);
            return self.paint(GREEN, &s);
        }
        if let Some(cap) = v.as_host_cap() {
            return self.paint(MAGENTA, &format!("[HostCap#{}]", cap.0));
        }
        let Some(ptr) = v.as_ptr().filter(|_| v.is_object()) else {
            return "undefined".to_owned();
        };

        let hdr = unsafe { *(self.vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::Closure) => self.format_closure(ptr),
            Some(CellKind::NativeFn) => self.format_native_fn(ptr),
            Some(CellKind::RegExp) => self.format_regexp(ptr),
            Some(CellKind::Promise) => self.format_promise(ptr, depth),
            Some(CellKind::Array) => self.format_array(ptr, depth),
            Some(CellKind::Map) => self.format_map(ptr, depth),
            Some(CellKind::Set) => self.format_set(ptr, depth),
            Some(CellKind::WeakMap) => self.paint(CYAN, "WeakMap { <items unknown> }"),
            Some(CellKind::WeakSet) => self.paint(CYAN, "WeakSet { <items unknown> }"),
            Some(CellKind::WeakRef) => self.paint(CYAN, "WeakRef {}"),
            Some(CellKind::TypedArray) => self.format_typed_array(ptr),
            Some(CellKind::ArrayBuffer) => self.format_array_buffer(ptr),
            Some(CellKind::Proxy) => self.paint(CYAN, "Proxy [ ... ]"),
            Some(CellKind::Object) => self.format_object(v, ptr, depth),
            _ => "[object Object]".to_owned(),
        }
    }

    fn closure_name(&self, ptr: HeapPtr32) -> String {
        let (fn_id, mod_id) = unsafe {
            let cl = &*(self.vm.heap.ptr_to_raw(ptr) as *const ClosureCell);
            (cl.header.extra as usize, cl.module_id as usize)
        };
        let Some(m) = self.vm.modules.get(mod_id) else {
            return String::new();
        };
        let Some(fm) = m.func_metas.get(fn_id) else {
            return String::new();
        };
        if let Some(&atom) = m.mod_str_atoms.get(fm.name_str as usize)
            && atom != u32::MAX
            && (atom as usize) < self.vm.roots.atoms.cells.len()
        {
            return self.vm.roots.atoms.get_str(atom).to_owned();
        }
        m.view().string_to_rust(fm.name_str).unwrap_or_default()
    }

    fn format_closure(&self, ptr: HeapPtr32) -> String {
        let name = self.closure_name(ptr);
        let label = if name.is_empty() || name.starts_with('<') {
            "[Function (anonymous)]".to_owned()
        } else {
            format!("[Function: {name}]")
        };
        self.paint(CYAN, &label)
    }

    fn format_native_fn(&self, ptr: HeapPtr32) -> String {
        let (name_ptr, extra) = unsafe {
            let nf = &*(self.vm.heap.ptr_to_raw(ptr) as *const NativeFnCell);
            (nf.name_str, nf.header.extra)
        };
        let name = if !name_ptr.is_null() {
            unsafe { heap_string_to_rust(&self.vm.heap, name_ptr) }
        } else {
            String::new()
        };
        if extra == crate::builtins::BuiltinId::InvokeHostCap as u32 {
            let label = if name.is_empty() {
                "[HostCap]".to_owned()
            } else {
                format!("[HostCap: {name}]")
            };
            return self.paint(MAGENTA, &label);
        }
        let label = if name.is_empty() {
            "[Function (native)]".to_owned()
        } else {
            format!("[Function: {name}]")
        };
        self.paint(CYAN, &label)
    }

    fn format_regexp(&self, ptr: HeapPtr32) -> String {
        let (src_ptr, flags) = unsafe {
            let c = &*(self.vm.heap.ptr_to_raw(ptr) as *const RegExpCell);
            (c.source, c.flags)
        };
        let s = unsafe { heap_string_to_rust(&self.vm.heap, src_ptr) };
        let rendered = format!("/{}/{}", s, crate::subsystems::flags_to_string(flags));
        self.paint(RED, &rendered)
    }

    fn format_promise(&mut self, ptr: HeapPtr32, depth: usize) -> String {
        if !self.seen.insert(ptr.raw()) {
            return self.paint(CYAN, "[Circular]");
        }
        let (state, result) = unsafe {
            let pr = &*(self.vm.heap.ptr_to_raw(ptr) as *const PromiseCell);
            (pr.header.aux(), self.vm.unpack_small_value(pr.result))
        };
        let out = match state {
            PROMISE_PENDING => format!("Promise {{ {} }}", self.paint(CYAN, "<pending>")),
            PROMISE_FULFILLED => {
                if depth >= self.opts.max_depth {
                    format!("Promise {{ {} }}", self.paint(CYAN, "[Object]"))
                } else {
                    let s = self.format_val(result, depth + 1, true);
                    format!("Promise {{ {s} }}")
                }
            }
            PROMISE_REJECTED => {
                if depth >= self.opts.max_depth {
                    format!(
                        "Promise {{ {} {} }}",
                        self.paint(RED, "<rejected>"),
                        self.paint(CYAN, "[Object]")
                    )
                } else {
                    let s = self.format_val(result, depth + 1, true);
                    format!("Promise {{ {} {s} }}", self.paint(RED, "<rejected>"))
                }
            }
            _ => "Promise {}".to_owned(),
        };
        self.seen.remove(&ptr.raw());
        out
    }

    fn format_array(&mut self, ptr: HeapPtr32, depth: usize) -> String {
        let len = array_len(self.vm, ptr);
        if len == 0 {
            return "[]".to_owned();
        }
        if depth >= self.opts.max_depth {
            return self.paint(CYAN, &format!("[Array({len})]"));
        }
        if !self.seen.insert(ptr.raw()) {
            return self.paint(CYAN, "[Circular]");
        }

        let show = len.min(self.opts.max_array_items);
        let mut items = Vec::with_capacity(show.min(64) + 1);
        for i in 0..show {
            if self.remaining_nodes == 0 || self.remaining_bytes == 0 {
                items.push(self.paint(DIM, &format!("... {} more items", len - i)));
                break;
            }
            let elem = array_get(self.vm, ptr, i);
            let s = self.format_val(elem, depth + 1, true);
            self.charge_bytes(s.len() + 2);
            items.push(s);
        }
        if len > show && self.remaining_nodes > 0 && self.remaining_bytes > 0 {
            items.push(self.paint(DIM, &format!("... {} more items", len - show)));
        }

        self.seen.remove(&ptr.raw());
        let joined = items.join(", ");
        if joined.len() <= 80 && !joined.contains('\n') {
            format!("[ {joined} ]")
        } else {
            let indent = "  ".repeat(depth + 1);
            let close_indent = "  ".repeat(depth);
            let lines = items
                .into_iter()
                .map(|s| format!("{indent}{s}"))
                .collect::<Vec<_>>()
                .join(",\n");
            format!("[\n{lines}\n{close_indent}]")
        }
    }

    fn format_map(&mut self, ptr: HeapPtr32, depth: usize) -> String {
        let (live_count, entries_ptr) = unsafe {
            let cell = &*(self.vm.heap.ptr_to_raw(ptr) as *const CollectionCell);
            (cell.header.extra as usize, cell.entries)
        };
        if live_count == 0 {
            return "Map(0) {}".to_owned();
        }
        if depth >= self.opts.max_depth {
            return self.paint(CYAN, &format!("Map({live_count}) {{ ... }}"));
        }
        if !self.seen.insert(ptr.raw()) {
            return self.paint(CYAN, "[Circular]");
        }
        let mut pairs = Vec::new();
        if !entries_ptr.is_null() {
            let (entry_len, raw_slots) = unsafe {
                let arr = &*(self.vm.heap.ptr_to_raw(entries_ptr) as *const SmallValueArrayCell);
                let base = (self.vm.heap.ptr_to_raw(entries_ptr) as *const u8)
                    .add(core::mem::size_of::<SmallValueArrayCell>())
                    as *const SmallValue;
                (arr.len as usize, core::slice::from_raw_parts(base, arr.len as usize))
            };
            let mut i = 0;
            while i + 1 < entry_len && pairs.len() < self.opts.max_collection_items {
                let k = self.vm.unpack_small_value(raw_slots[i]);
                let v = self.vm.unpack_small_value(raw_slots[i + 1]);
                i += 2;
                if k.is_empty() {
                    continue;
                }
                let ks = self.format_val(k, depth + 1, true);
                let vs = self.format_val(v, depth + 1, true);
                pairs.push(format!("{ks} => {vs}"));
            }
            if live_count > pairs.len() {
                pairs.push(self.paint(DIM, &format!("... {} more", live_count - pairs.len())));
            }
        }
        self.seen.remove(&ptr.raw());
        format!("Map({live_count}) {{ {} }}", pairs.join(", "))
    }

    fn format_set(&mut self, ptr: HeapPtr32, depth: usize) -> String {
        let (live_count, entries_ptr) = unsafe {
            let cell = &*(self.vm.heap.ptr_to_raw(ptr) as *const CollectionCell);
            (cell.header.extra as usize, cell.entries)
        };
        if live_count == 0 {
            return "Set(0) {}".to_owned();
        }
        if depth >= self.opts.max_depth {
            return self.paint(CYAN, &format!("Set({live_count}) {{ ... }}"));
        }
        if !self.seen.insert(ptr.raw()) {
            return self.paint(CYAN, "[Circular]");
        }
        let mut items = Vec::new();
        if !entries_ptr.is_null() {
            let (entry_len, raw_slots) = unsafe {
                let arr = &*(self.vm.heap.ptr_to_raw(entries_ptr) as *const SmallValueArrayCell);
                let base = (self.vm.heap.ptr_to_raw(entries_ptr) as *const u8)
                    .add(core::mem::size_of::<SmallValueArrayCell>())
                    as *const SmallValue;
                (arr.len as usize, core::slice::from_raw_parts(base, arr.len as usize))
            };
            for &sv in raw_slots.iter().take(entry_len) {
                let v = self.vm.unpack_small_value(sv);
                if v.is_empty() {
                    continue;
                }
                if items.len() >= self.opts.max_collection_items {
                    break;
                }
                items.push(self.format_val(v, depth + 1, true));
            }
            if live_count > items.len() {
                items.push(self.paint(DIM, &format!("... {} more", live_count - items.len())));
            }
        }
        self.seen.remove(&ptr.raw());
        format!("Set({live_count}) {{ {} }}", items.join(", "))
    }

    fn format_typed_array(&self, ptr: HeapPtr32) -> String {
        let ta = unsafe { &*(self.vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
        let kind_raw = ta.header.aux();
        let kind_name = typed_array_kind_name(kind_raw);
        let Some(ta_hooks) = self.vm.subsystems.typed_array else {
            return format!("{kind_name}(0) []");
        };
        if (ta_hooks.is_detached)(self.vm, ta) {
            return format!("{kind_name}(0) [ <detached> ]");
        }
        let elem_len = (ta_hooks.effective_len)(self.vm, ta);
        if elem_len == 0 {
            return format!("{kind_name}(0) []");
        }
        let show = elem_len.min(32);
        let mut items = Vec::with_capacity(show + 1);
        for i in 0..show {
            match kind_raw {
                9 => {
                    let v = (ta_hooks.resolve_bytes_ro)(self.vm, ta, i * 8, 8)
                        .map(|p| unsafe { core::ptr::read_unaligned(p as *const i64) })
                        .unwrap_or(0);
                    items.push(self.paint(YELLOW, &format!("{v}n")));
                }
                10 => {
                    let v = (ta_hooks.resolve_bytes_ro)(self.vm, ta, i * 8, 8)
                        .map(|p| unsafe { core::ptr::read_unaligned(p as *const u64) })
                        .unwrap_or(0);
                    items.push(self.paint(YELLOW, &format!("{v}n")));
                }
                _ => {
                    let n = (ta_hooks.get_f64)(self.vm, ptr, i);
                    items.push(self.paint(YELLOW, &crate::string::js_f64_to_string(n)));
                }
            }
        }
        if elem_len > show {
            items.push(self.paint(DIM, &format!("... {} more", elem_len - show)));
        }
        format!("{kind_name}({elem_len}) [ {} ]", items.join(", "))
    }

    fn format_array_buffer(&self, ptr: HeapPtr32) -> String {
        let byte_len = unsafe {
            (*(self.vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell))
                .header
                .extra
        };
        format!(
            "ArrayBuffer {{ {} }}",
            self.paint(DIM, &format!("byteLength: {byte_len}"))
        )
    }

    fn format_object(&mut self, v: Value, ptr: HeapPtr32, depth: usize) -> String {
        let (shape_id, proto) = unsafe {
            let obj = &*(self.vm.heap.ptr_to_raw(ptr) as *const ObjectCell);
            (obj.header.extra, obj.proto)
        };

        // Date objects (inertly read internal timestamp slot `\0@date_ms`).
        if !proto.is_null()
            && proto == self.vm.roots.intrinsics.date_proto
            && let Some(ms_atom) = self.vm.roots.atoms.lookup_internal("\0@date_ms")
            && let Some(ms_val) = read_data_prop_inert(self.vm, v, ms_atom)
            && let Some(ms) = ms_val.as_f64()
        {
            let text = self
                .vm
                .subsystems
                .date
                .and_then(|h| (h.format_iso)(ms))
                .unwrap_or_else(|| "Invalid Date".into());
            return self.paint(MAGENTA, &text);
        }

        // Error objects: prefer inert `.stack` when present.
        if self.is_error_proto_chain(proto)
            && let Some(stack_atom) = self.vm.roots.atoms.lookup("stack")
            && let Some(stack_val) = read_data_prop_inert(self.vm, v, stack_atom)
            && stack_val.is_string()
        {
            let s = unsafe {
                heap_string_to_rust(&self.vm.heap, stack_val.as_ptr().unwrap())
            };
            if !s.is_empty() {
                return s;
            }
        }

        if depth >= self.opts.max_depth {
            return self.paint(CYAN, "[Object]");
        }
        if !self.seen.insert(ptr.raw()) {
            return self.paint(CYAN, "[Circular]");
        }

        let tag = self.object_tag_prefix(proto);
        let keys_desc = self.vm.shapes.own_keys_in_order(shape_id);
        let mut props = Vec::new();
        let mut total_enum = 0usize;
        for (atom, desc) in keys_desc {
            if (desc.attrs & PROP_ENUMERABLE) == 0 {
                continue;
            }
            if (atom as usize) >= self.vm.roots.atoms.cells.len() {
                continue;
            }
            if self.vm.roots.atoms.is_hidden_atom(atom) {
                continue;
            }
            let key_name = self.vm.roots.atoms.get_str(atom).to_owned();
            total_enum += 1;
            if props.len() >= self.opts.max_object_keys
                || self.remaining_nodes == 0
                || self.remaining_bytes == 0
            {
                continue;
            }
            let formatted_key = format_prop_key(&key_name);
            let formatted_val = if (desc.attrs & PROP_ACCESSOR) != 0 {
                let raw = read_own_slot(self.vm, ptr, desc.slot);
                let (getter, setter) = crate::descriptor::read_accessor_pair(self.vm, raw);
                match (!getter.is_undefined(), !setter.is_undefined()) {
                    (true, true) => self.paint(CYAN, "[Getter/Setter]"),
                    (true, false) => self.paint(CYAN, "[Getter]"),
                    (false, true) => self.paint(CYAN, "[Setter]"),
                    (false, false) => self.paint(DIM, "undefined"),
                }
            } else {
                let val = read_own_slot(self.vm, ptr, desc.slot);
                self.format_val(val, depth + 1, true)
            };
            self.charge_bytes(formatted_key.len() + formatted_val.len() + 4);
            props.push(format!("{formatted_key}: {formatted_val}"));
        }
        if total_enum > props.len() {
            props.push(self.paint(
                DIM,
                &format!("... {} more properties", total_enum - props.len()),
            ));
        }

        self.seen.remove(&ptr.raw());
        if props.is_empty() {
            if tag.is_empty() {
                "{}".to_owned()
            } else {
                format!("{tag} {{}}")
            }
        } else {
            let joined = props.join(", ");
            if joined.len() <= 80 && !joined.contains('\n') {
                if tag.is_empty() {
                    format!("{{ {joined} }}")
                } else {
                    format!("{tag} {{ {joined} }}")
                }
            } else {
                let indent = "  ".repeat(depth + 1);
                let close_indent = "  ".repeat(depth);
                let lines = props
                    .into_iter()
                    .map(|p| format!("{indent}{p}"))
                    .collect::<Vec<_>>()
                    .join(",\n");
                if tag.is_empty() {
                    format!("{{\n{lines}\n{close_indent}}}")
                } else {
                    format!("{tag} {{\n{lines}\n{close_indent}}}")
                }
            }
        }
    }

    fn is_error_proto_chain(&self, mut proto: HeapPtr32) -> bool {
        let error_proto = self.vm.roots.intrinsics.error_proto;
        let mut hops = 0;
        while !proto.is_null() && hops < 16 {
            if proto == error_proto {
                return true;
            }
            hops += 1;
            proto = crate::es2024_ops::prototype_of(self.vm, Value::from_object(proto));
        }
        false
    }

    fn object_tag_prefix(&self, proto: HeapPtr32) -> String {
        if proto.is_null() {
            return "[Object: null prototype]".to_owned();
        }
        if proto == self.vm.roots.intrinsics.object_proto {
            return String::new();
        }
        if let Some(ctor_atom) = self.vm.roots.atoms.lookup("constructor")
            && let Some(ctor) = read_data_prop_inert(self.vm, Value::from_object(proto), ctor_atom)
            && ctor.is_object()
        {
            let cptr = ctor.as_ptr().unwrap();
            let chdr = unsafe { *(self.vm.heap.ptr_to_raw(cptr) as *const CellHeader) };
            let name = match chdr.kind() {
                Some(CellKind::Closure) => self.closure_name(cptr),
                Some(CellKind::NativeFn) => {
                    let np = unsafe {
                        (*(self.vm.heap.ptr_to_raw(cptr) as *const NativeFnCell)).name_str
                    };
                    if !np.is_null() {
                        unsafe { heap_string_to_rust(&self.vm.heap, np) }
                    } else {
                        String::new()
                    }
                }
                _ => String::new(),
            };
            if !name.is_empty() && name != "Object" && !name.starts_with('<') {
                return name;
            }
        }
        String::new()
    }
}

fn format_prop_key(key: &str) -> String {
    if is_valid_js_ident(key) {
        key.to_owned()
    } else {
        quote_js_string(key)
    }
}

fn is_valid_js_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == '_' || first == '$') {
        return false;
    }
    chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$')
}

pub fn quote_js_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('\'');
    for ch in s.chars() {
        match ch {
            '\'' => out.push_str("\\'"),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\x{:02x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('\'');
    out
}
