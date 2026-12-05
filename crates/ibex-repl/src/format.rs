//! Cycle-safe, side-effect-free, ANSI-colorized JavaScript value pretty-printer for the REPL.

use std::collections::HashSet;

use ibex_heap::{
    ArrayBufferCell, CellHeader, CellKind, ClosureCell, CollectionCell, NativeFnCell, ObjectCell,
    RegExpCell, SmallValueArrayCell, TypedArrayCell,
};
use ibex_value::{HeapPtr32, SmallValue, Value};
use ibex_vm::array::{array_get, array_len};
use ibex_vm::object::read_own_slot;
use ibex_vm::shape::{PROP_ACCESSOR, PROP_ENUMERABLE};
use ibex_vm::string::heap_string_to_rust;
use ibex_vm::Vm;

use crate::runtime::{PromiseState, inspect_promise};

const MAX_DEPTH: usize = 4;
const MAX_ARRAY_ITEMS: usize = 100;
const MAX_OBJECT_KEYS: usize = 64;
const MAX_COLLECTION_ITEMS: usize = 50;

const RESET: &str = "\x1b[0m";
const DIM: &str = "\x1b[90m";
const BOLD: &str = "\x1b[1m";
const RED: &str = "\x1b[31m";
const GREEN: &str = "\x1b[32m";
const YELLOW: &str = "\x1b[33m";
const MAGENTA: &str = "\x1b[35m";
const CYAN: &str = "\x1b[36m";

struct Formatter<'a> {
    vm: &'a mut Vm,
    color: bool,
    seen: HashSet<u32>,
}

/// Format a JS `Value` for REPL display (Node/Bun-inspired, side-effect-free, cycle-safe).
pub fn format_repl_value(vm: &mut Vm, val: Value, color: bool) -> String {
    let mut f = Formatter {
        vm,
        color,
        seen: HashSet::new(),
    };
    f.format_val(val, 0, false)
}

/// Format a thrown JS exception or Promise rejection for REPL output.
pub fn format_repl_error(vm: &mut Vm, exc: Value, color: bool) -> String {
    if exc.is_object()
        && let Some(atom) = vm.roots.atoms.lookup("stack")
        && let Some(stack_val) = read_data_prop_on_chain(vm, exc, atom)
        && stack_val.is_string()
    {
        let s = unsafe { heap_string_to_rust(vm.heap.cage_base(), stack_val.as_ptr().unwrap()) };
        if !s.is_empty() {
            return if color {
                format!("{RED}{s}{RESET}")
            } else {
                s
            };
        }
    }
    let rendered = format_repl_value(vm, exc, color);
    if color {
        format!("{RED}{rendered}{RESET}")
    } else {
        rendered
    }
}

/// Side-effect-free data-property lookup along the prototype chain (never invokes getters).
pub(crate) fn read_data_prop_on_chain(vm: &Vm, mut cur: Value, atom: u32) -> Option<Value> {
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
        let proto = ibex_vm::es2024_ops::prototype_of(vm, cur);
        if proto.is_null() {
            break;
        }
        cur = Value::from_object(proto);
    }
    None
}

impl<'a> Formatter<'a> {
    fn paint(&self, code: &str, text: &str) -> String {
        if self.color {
            format!("{code}{text}{RESET}")
        } else {
            text.to_string()
        }
    }

    fn format_val(&mut self, v: Value, depth: usize, in_container: bool) -> String {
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
                "-0".to_string()
            } else {
                ibex_vm::string::js_f64_to_string(n)
            };
            return self.paint(YELLOW, &s);
        }
        if v.is_string() {
            let raw = unsafe { heap_string_to_rust(self.vm.heap.cage_base(), v.as_ptr().unwrap()) };
            let quoted = quote_js_string(&raw);
            return self.paint(GREEN, &quoted);
        }
        if v.is_bigint() {
            let s = format!("{}n", ibex_vm::bigint::bigint_to_string(self.vm, v.as_ptr().unwrap(), 10));
            return self.paint(YELLOW, &s);
        }
        if let Some(sym) = v.as_symbol() {
            let s = self.vm.symbols.format_symbol(sym);
            return self.paint(GREEN, &s);
        }
        if let Some(cap) = v.as_host_cap() {
            return self.paint(MAGENTA, &format!("[HostCap#{}]", cap.0));
        }
        if !v.is_object() {
            return self.vm.format_value(v);
        }

        let ptr = v.as_ptr().unwrap();
        let hdr = unsafe { *(self.vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::Closure) => self.format_closure(ptr),
            Some(CellKind::NativeFn) => self.format_native_fn(ptr),
            Some(CellKind::RegExp) => self.format_regexp(ptr),
            Some(CellKind::Promise) => self.format_promise(v, ptr, depth),
            Some(CellKind::Array) => self.format_array(ptr, depth),
            Some(CellKind::Map) => self.format_map(ptr, depth),
            Some(CellKind::Set) => self.format_set(ptr, depth),
            Some(CellKind::WeakMap) => self.paint(CYAN, "WeakMap { <items unknown> }"),
            Some(CellKind::WeakSet) => self.paint(CYAN, "WeakSet { <items unknown> }"),
            Some(CellKind::WeakRef) => self.paint(CYAN, "WeakRef {}"),
            Some(CellKind::TypedArray) => self.format_typed_array(ptr),
            Some(CellKind::ArrayBuffer) => self.format_array_buffer(ptr),
            Some(CellKind::Proxy) => self.paint(CYAN, "Proxy [ ... ]"),
            Some(CellKind::Object) => self.format_object(v, ptr, depth, in_container),
            _ => self.vm.format_value(v),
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
            return self.vm.roots.atoms.get_str(atom).to_string();
        }
        if let Ok(view) = ibex_bc::verify_module_header(&m.bytes)
            && let Some(entry) = view.string_entry(fm.name_str)
            && !entry.is_two_byte
            && let Ok(s) = std::str::from_utf8(entry.raw)
        {
            return s.to_string();
        }
        String::new()
    }

    fn format_closure(&self, ptr: HeapPtr32) -> String {
        let name = self.closure_name(ptr);
        let label = if name.is_empty() || name.starts_with('<') {
            "[Function (anonymous)]".to_string()
        } else {
            format!("[Function: {name}]")
        };
        self.paint(CYAN, &label)
    }

    fn format_native_fn(&self, ptr: HeapPtr32) -> String {
        let name_ptr = unsafe { (*(self.vm.heap.ptr_to_raw(ptr) as *const NativeFnCell)).name_str };
        let name = if !name_ptr.is_null() {
            unsafe { heap_string_to_rust(self.vm.heap.cage_base(), name_ptr) }
        } else {
            String::new()
        };
        let label = if name.is_empty() {
            "[Function (native)]".to_string()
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
        let s = unsafe { heap_string_to_rust(self.vm.heap.cage_base(), src_ptr) };
        let rendered = format!("/{}/{}", s, ibex_vm::regexp::flags_to_string(flags));
        self.paint(RED, &rendered)
    }

    fn format_promise(&mut self, v: Value, ptr: HeapPtr32, depth: usize) -> String {
        if !self.seen.insert(ptr.raw()) {
            return self.paint(CYAN, "[Circular]");
        }
        let out = match inspect_promise(self.vm, v) {
            Some(PromiseState::Pending) => {
                format!("Promise {{ {} }}", self.paint(CYAN, "<pending>"))
            }
            Some(PromiseState::Fulfilled(inner)) => {
                if depth >= MAX_DEPTH {
                    format!("Promise {{ {} }}", self.paint(CYAN, "[Object]"))
                } else {
                    let s = self.format_val(inner, depth + 1, true);
                    format!("Promise {{ {s} }}")
                }
            }
            Some(PromiseState::Rejected(reason)) => {
                let s = self.format_val(reason, depth + 1, true);
                format!("Promise {{ {} {s} }}", self.paint(RED, "<rejected>"))
            }
            None => "Promise {}".to_string(),
        };
        self.seen.remove(&ptr.raw());
        out
    }

    fn format_array(&mut self, ptr: HeapPtr32, depth: usize) -> String {
        let len = array_len(self.vm, ptr);
        if len == 0 {
            return "[]".to_string();
        }
        if depth >= MAX_DEPTH {
            return self.paint(CYAN, &format!("[Array({len})]"));
        }
        if !self.seen.insert(ptr.raw()) {
            return self.paint(CYAN, "[Circular]");
        }

        let show = len.min(MAX_ARRAY_ITEMS);
        let mut items = Vec::with_capacity(show + 1);
        for i in 0..show {
            let elem = array_get(self.vm, ptr, i);
            items.push(self.format_val(elem, depth + 1, true));
        }
        if len > show {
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
            return "Map(0) {}".to_string();
        }
        if depth >= MAX_DEPTH {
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
            while i + 1 < entry_len && pairs.len() < MAX_COLLECTION_ITEMS {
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
            return "Set(0) {}".to_string();
        }
        if depth >= MAX_DEPTH {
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
                if items.len() >= MAX_COLLECTION_ITEMS {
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
        let (kind_raw, elem_len) = unsafe {
            let ta = &*(self.vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell);
            (ta.header.aux(), ta.header.extra as usize)
        };
        let kind_name = match kind_raw {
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
        };
        if elem_len == 0 {
            return format!("{kind_name}(0) []");
        }
        let show = elem_len.min(32);
        let mut items = Vec::with_capacity(show + 1);
        for i in 0..show {
            let v = ibex_vm::typed_array::typed_array_get(self.vm, ptr, i);
            if let Some(n) = v.as_f64() {
                items.push(self.paint(YELLOW, &ibex_vm::string::js_f64_to_string(n)));
            } else if v.is_bigint() {
                let s = format!(
                    "{}n",
                    ibex_vm::bigint::bigint_to_string(self.vm, v.as_ptr().unwrap(), 10)
                );
                items.push(self.paint(YELLOW, &s));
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

    fn format_object(&mut self, v: Value, ptr: HeapPtr32, depth: usize, _in_container: bool) -> String {
        let (shape_id, proto) = unsafe {
            let obj = &*(self.vm.heap.ptr_to_raw(ptr) as *const ObjectCell);
            (obj.header.extra, obj.proto)
        };

        // Special formatting for Date objects.
        if proto == self.vm.roots.intrinsics.date_proto {
            let s = self.vm.format_value(v);
            return self.paint(MAGENTA, &s);
        }

        // Special formatting for Error objects.
        if self.is_error_proto_chain(proto)
            && let Some(stack_atom) = self.vm.roots.atoms.lookup("stack")
            && let Some(stack_val) = read_data_prop_on_chain(self.vm, v, stack_atom)
            && stack_val.is_string()
        {
            let s = unsafe {
                heap_string_to_rust(self.vm.heap.cage_base(), stack_val.as_ptr().unwrap())
            };
            if !s.is_empty() {
                return s;
            }
        }

        if depth >= MAX_DEPTH {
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
            total_enum += 1;
            if props.len() >= MAX_OBJECT_KEYS {
                continue;
            }
            if (atom as usize) >= self.vm.roots.atoms.cells.len() {
                continue;
            }
            let key_name = self.vm.roots.atoms.get_str(atom).to_string();
            if ibex_vm::collections::is_hidden_prop_key(&key_name) {
                continue;
            }
            let formatted_key = format_prop_key(&key_name);
            let formatted_val = if (desc.attrs & PROP_ACCESSOR) != 0 {
                let raw = read_own_slot(self.vm, ptr, desc.slot);
                let (getter, setter) = ibex_vm::descriptor::read_accessor_pair(self.vm, raw);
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
                "{}".to_string()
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
            proto = ibex_vm::es2024_ops::prototype_of(self.vm, Value::from_object(proto));
        }
        false
    }

    fn object_tag_prefix(&self, proto: HeapPtr32) -> String {
        if proto.is_null() {
            return "[Object: null prototype]".to_string();
        }
        if proto == self.vm.roots.intrinsics.object_proto {
            return String::new();
        }
        if let Some(ctor_atom) = self.vm.roots.atoms.lookup("constructor")
            && let Some(ctor) = read_data_prop_on_chain(self.vm, Value::from_object(proto), ctor_atom)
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
                        unsafe { heap_string_to_rust(self.vm.heap.cage_base(), np) }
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
        key.to_string()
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

fn quote_js_string(s: &str) -> String {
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
