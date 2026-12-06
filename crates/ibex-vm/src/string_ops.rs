//! Zero-copy / low-allocation `String.prototype` builtins and string concatenation
//! operating directly on `ibex-vm`'s native 1-byte Latin-1 and 2-byte UTF-16 string cells.

use crate::string::{fnv1a_bytes, heap_string_to_rust, string_parts};
use crate::vm::{Vm, VmError};
use ibex_heap::{
    CellHeader, CellKind, EPT_KIND_STRING, FLAG_EXTERNAL, FLAG_TWO_BYTE, LARGE_PAYLOAD_THRESHOLD,
    OutOfMemory, StringExternalCell, StringInlineCell, StringSliceCell, string_inline_size,
};
use ibex_value::{HeapPtr32, Value};

const FORMAT_MAX_NODES: usize = 4_096;
const FORMAT_MAX_DEPTH: usize = 32;
const FORMAT_MAX_ELEMENTS: usize = 65_536;
const FORMAT_MAX_BYTES: usize = 64 * 1024 * 1024;

struct FormatBound {
    nodes: usize,
    depth: usize,
    elements: usize,
    bytes: usize,
}

impl FormatBound {
    fn new(max_heap_bytes: usize) -> Self {
        Self {
            nodes: FORMAT_MAX_NODES,
            depth: 0,
            elements: FORMAT_MAX_ELEMENTS,
            bytes: FORMAT_MAX_BYTES.min(max_heap_bytes),
        }
    }

    fn push(&mut self, out: &mut String, text: &str) -> bool {
        if text.len() > self.bytes {
            self.bytes = 0;
            return false;
        }
        self.bytes -= text.len();
        out.push_str(text);
        true
    }
}

impl Vm {
    #[inline]
    pub fn get_empty_str(&mut self) -> Result<HeapPtr32, OutOfMemory> {
        if !self.roots.empty_str.is_null() {
            return Ok(self.roots.empty_str);
        }
        let p = self.alloc_ascii(b"")?;
        self.roots.empty_str = p;
        Ok(p)
    }

    #[inline]
    pub fn get_ascii_char_str(&mut self, b: u8) -> Result<HeapPtr32, OutOfMemory> {
        let idx = (b & 0x7f) as usize;
        let cached = self.roots.ascii_chars[idx];
        if !cached.is_null() {
            return Ok(cached);
        }
        let p = self.alloc_ascii(&[b & 0x7f])?;
        self.roots.ascii_chars[idx] = p;
        Ok(p)
    }

    /// Format any JS `Value` to a string, as coercion (`toString`) needs it: a primitive's text
    /// exactly, and an array's or object's within `FormatBound`.
    pub fn format_value(&mut self, v: Value) -> String {
        if !v.is_object() {
            return self.format_primitive(v);
        }
        self.format_bounded(v, true)
    }

    /// Format a value for a report (`print`, a diagnostic): every value, a primitive included,
    /// within `FormatBound`.
    pub fn format_diagnostic(&mut self, v: Value) -> String {
        self.format_bounded(v, true)
    }

    /// The line `print` and `console` emit: each argument formatted as `format_diagnostic`
    /// does and joined by spaces, all within one `FormatBound`.
    pub fn format_diagnostic_line(&mut self, args: &[Value]) -> String {
        let mut out = String::new();
        let mut bound = FormatBound::new(self.heap.max_heap_bytes);
        let r_args = self.roots.handles.len();
        self.roots.handles.extend_from_slice(args);
        for i in 0..args.len() {
            let mark = out.len();
            let v = self.root_at(r_args + i);
            if !((i == 0 || bound.push(&mut out, " "))
                && self.format_value_in(v, true, &mut bound, &mut out))
            {
                out.truncate(mark);
                break;
            }
        }
        self.pop_roots(r_args);
        out
    }

    /// Format a value for a report without running guest code: no `toString` is called, and
    /// `name` and `message` are read only where they are data properties.
    pub fn format_value_inert(&mut self, v: Value) -> String {
        self.format_bounded(v, false)
    }

    /// Format a thrown value for a report. Outside a running frame a custom `toString` runs only
    /// while fuel remains and the deadline has not passed.
    pub fn format_thrown(&mut self, exc: Value) -> String {
        if self.roots.active_frames > 0 || self.available_fuel() > 0 {
            self.format_diagnostic(exc)
        } else {
            self.format_value_inert(exc)
        }
    }

    /// Give a `VmError::Thrown` from `enter_closure_inner` the text of `pending_exception`,
    /// for a caller that reports the thrown value rather than catching it.
    pub(crate) fn report_thrown(&mut self, err: VmError) -> VmError {
        match err {
            VmError::Thrown(_) => {
                let exc = self.roots.pending_exception;
                VmError::Thrown(self.format_thrown(exc))
            }
            other => other,
        }
    }

    fn format_bounded(&mut self, v: Value, guest: bool) -> String {
        let mut out = String::new();
        let mut bound = FormatBound::new(self.heap.max_heap_bytes);
        self.format_value_in(v, guest, &mut bound, &mut out);
        out
    }

    fn format_value_in(
        &mut self,
        v: Value,
        guest: bool,
        bound: &mut FormatBound,
        out: &mut String,
    ) -> bool {
        if !v.is_object() {
            if let Some(p) = v.as_ptr().filter(|_| v.is_string())
                && unsafe { crate::string::string_parts(&self.heap, p).2 } as usize
                    > bound.bytes
            {
                bound.bytes = 0;
                return false;
            }
            let text = self.format_primitive(v);
            return bound.push(out, &text);
        }
        let ptr = v.as_ptr().unwrap();
        let hdr = unsafe { *(self.heap.ptr_to_raw(ptr) as *const CellHeader) };
        let kind = hdr.kind();
        if kind == Some(CellKind::RegExp) {
            let (src_ptr, flags) = unsafe {
                let c = &*(self.heap.ptr_to_raw(ptr) as *const ibex_heap::RegExpCell);
                (c.source, c.flags)
            };
            let s = unsafe { heap_string_to_rust(&self.heap, src_ptr) };
            let text = format!("/{}/{}", s, crate::regexp::flags_to_string(flags));
            return bound.push(out, &text);
        }
        if kind != Some(CellKind::Object) && kind != Some(CellKind::Array) {
            return bound.push(out, "[object Object]");
        }
        if bound.nodes == 0 || bound.depth == FORMAT_MAX_DEPTH {
            return true;
        }
        bound.nodes -= 1;
        bound.depth += 1;
        let fits = if kind == Some(CellKind::Array) {
            self.format_array(v, hdr.extra as usize, guest, bound, out)
        } else {
            self.format_object(v, guest, bound, out)
        };
        bound.depth -= 1;
        fits
    }

    pub(crate) fn format_primitive(&mut self, v: Value) -> String {
        if let Some(n) = v.as_f64() {
            return crate::string::js_f64_to_string(n);
        }
        if v.is_undefined() {
            return "undefined".into();
        }
        if v.is_null() {
            return "null".into();
        }
        if let Some(b) = v.as_bool() {
            return if b { "true" } else { "false" }.into();
        }
        if v.is_string() {
            return unsafe { heap_string_to_rust(&self.heap, v.as_ptr().unwrap()) };
        }
        if v.is_bigint() {
            return crate::bigint::bigint_to_string(self, v.as_ptr().unwrap(), 10);
        }
        if let Some(sym) = v.as_symbol() {
            return self.symbols.format_symbol(sym);
        }
        if let Some(cap) = v.as_host_cap() {
            return format!("[HostCap#{}]", cap.0);
        }
        "undefined".into()
    }

    fn format_array(
        &mut self,
        v: Value,
        len: usize,
        guest: bool,
        bound: &mut FormatBound,
        out: &mut String,
    ) -> bool {
        let r_a = self.push_root(v);
        let mut fits = true;
        for i in 0..len {
            if bound.elements == 0 {
                break;
            }
            bound.elements -= 1;
            let mark = out.len();
            let a_live = self.root_at(r_a).as_ptr().unwrap();
            let elem = crate::object::array_get(self, a_live, i);
            let empty = elem.is_undefined() || elem.is_null();
            fits = (i == 0 || bound.push(out, ","))
                && (empty || self.format_value_in(elem, guest, bound, out));
            if !fits {
                out.truncate(mark);
                break;
            }
        }
        self.pop_roots(r_a);
        fits
    }

    fn format_object(
        &mut self,
        v: Value,
        guest: bool,
        bound: &mut FormatBound,
        out: &mut String,
    ) -> bool {
        let r_v = self.push_root(v);
        if guest && let Some(text) = self.format_with_to_string(r_v) {
            self.pop_roots(r_v);
            return bound.push(out, &text);
        }
        let v_live = self.root_at(r_v);
        let name = self.format_prop(v_live, self.wk.name, guest);
        let r_n = self.push_root(name);
        let v_live = self.root_at(r_v);
        let msg = self.format_prop(v_live, self.wk.message, guest);
        let name_live = self.root_at(r_n);
        self.pop_roots(r_v);
        if !name_live.is_string() {
            return bound.push(out, "[object Object]");
        }
        let ns = unsafe { heap_string_to_rust(&self.heap, name_live.as_ptr().unwrap()) };
        if msg.is_undefined() {
            let text = if ns.is_empty() {
                "[object Object]"
            } else {
                &ns
            };
            return bound.push(out, text);
        }
        let sep = if ns.is_empty() { "" } else { ": " };
        if !bound.push(out, &ns) {
            return false;
        }
        let sep_mark = out.len();
        if !bound.push(out, sep) {
            return false;
        }
        let msg_mark = out.len();
        let fits = self.format_value_in(msg, guest, bound, out);
        if out.len() == msg_mark {
            out.truncate(sep_mark);
            if fits {
                bound.bytes += sep.len();
            }
        }
        fits
    }

    fn format_may_run_guest(&self) -> bool {
        !self.memory_exhausted() && !self.budget_exhausted()
    }

    fn format_with_to_string(&mut self, r_v: usize) -> Option<String> {
        if !self.format_may_run_guest() {
            return None;
        }
        let ts_atom = self.roots.atoms.intern("toString");
        let v_live = self.root_at(r_v);
        let ts_fn = crate::object::get_prop_by_atom(self, v_live, ts_atom);
        let ts_ptr = ts_fn.as_ptr().filter(|_| ts_fn.is_object())?;
        let ts_hdr = unsafe { *(self.heap.ptr_to_raw(ts_ptr) as *const CellHeader) };
        let is_custom = match ts_hdr.kind() {
            Some(CellKind::Closure) => true,
            Some(CellKind::NativeFn) => {
                let bid = unsafe {
                    (*(self.heap.ptr_to_raw(ts_ptr) as *const ibex_heap::NativeFnCell))
                        .header
                        .extra
                };
                bid != crate::builtins::BuiltinId::ObjectProtoToString as u32
            }
            _ => false,
        };
        if !is_custom || !self.format_may_run_guest() {
            return None;
        }
        let v_live = self.root_at(r_v);
        let res = self.call_value(ts_fn, v_live, &[]).ok()?;
        res.is_string()
            .then(|| unsafe { heap_string_to_rust(&self.heap, res.as_ptr().unwrap()) })
    }

    fn format_prop(&mut self, obj: Value, atom: u32, guest: bool) -> Value {
        if guest && self.format_may_run_guest() {
            return crate::object::get_prop_by_atom(self, obj, atom);
        }
        let mut cur = obj.as_ptr().unwrap_or(HeapPtr32::NULL);
        for _ in 0..64 {
            if cur.is_null() {
                break;
            }
            let raw = self.heap.ptr_to_raw(cur);
            let hdr = unsafe { *(raw as *const CellHeader) };
            if hdr.kind() != Some(CellKind::Object) {
                break;
            }
            if let Some(desc) = self.shapes.lookup(hdr.extra, atom) {
                if desc.attrs & crate::shape::PROP_ACCESSOR != 0 {
                    break;
                }
                return crate::object::read_own_slot(self, cur, desc.slot);
            }
            cur = unsafe { (*(raw as *const ibex_heap::ObjectCell)).proto };
        }
        Value::UNDEFINED
    }
}

/// Read a single UTF-16 code unit from a heap string at `idx` (`None` if out of bounds).
///
/// # Safety
/// `ptr` must point to a valid string cell inside `heap`.
#[inline(always)]
pub unsafe fn heap_string_unit_at(heap: &ibex_heap::Heap, ptr: HeapPtr32, idx: usize) -> Option<u16> {
    let (raw, is_two_byte, utf16_len, _) = unsafe { string_parts(heap, ptr) };
    if idx >= utf16_len as usize {
        return None;
    }
    if !is_two_byte {
        Some(raw[idx] as u16)
    } else {
        let off = idx * 2;
        Some(u16::from_le_bytes([raw[off], raw[off + 1]]))
    }
}

/// Return a single-code-unit JS string at `idx` (`None` if out of bounds), using the
/// zero-allocation 128-entry ASCII singleton cache for `u < 128`.
pub fn string_get_index(
    vm: &mut Vm,
    ptr: HeapPtr32,
    idx: usize,
) -> Result<Option<Value>, OutOfMemory> {
    let Some(cu) = (unsafe { heap_string_unit_at(&vm.heap, ptr, idx) }) else {
        return Ok(None);
    };
    if cu < 128 {
        let p = vm.get_ascii_char_str(cu as u8)?;
        return Ok(Some(Value::from_string(p)));
    }
    if cu <= 0xFF {
        let p = vm.alloc_ascii(&[cu as u8])?;
        return Ok(Some(Value::from_string(p)));
    }
    let bytes = cu.to_le_bytes();
    let sz = string_inline_size(2);
    let p = vm.alloc_gc(sz)?;
    unsafe {
        let raw = vm.heap.ptr_to_raw(p);
        let cell = raw as *mut StringInlineCell;
        (*cell).header = CellHeader::new(CellKind::StringInline, FLAG_TWO_BYTE, 0, 1);
        (*cell).hash = fnv1a_bytes(&bytes);
        (*cell).byte_len = 2;
        core::ptr::copy_nonoverlapping(
            bytes.as_ptr(),
            raw.add(core::mem::size_of::<StringInlineCell>()),
            2,
        );
    }
    Ok(Some(Value::from_string(p)))
}

/// Fast `String.prototype.charCodeAt(index)` operating directly on heap string cells.
pub fn string_char_code_at(vm: &mut Vm, this_val: Value, arg0: Value) -> Result<Value, Value> {
    crate::string_es2024::require_coercible_str(vm, this_val, "charCodeAt")?;
    if this_val.is_string() && (arg0.is_undefined() || arg0.is_number()) {
        let pos = if arg0.is_undefined() {
            0.0
        } else {
            let n = arg0.as_f64_unchecked();
            if n.is_nan() || n == 0.0 {
                0.0
            } else {
                n.trunc()
            }
        };
        if !pos.is_finite() || pos < 0.0 {
            return Ok(Value::NAN);
        }
        let ptr = this_val.as_ptr().unwrap();
        let (_, _, utf16_len, _) = unsafe { string_parts(&vm.heap, ptr) };
        if pos >= utf16_len as f64 {
            return Ok(Value::NAN);
        }
        return match unsafe { heap_string_unit_at(&vm.heap, ptr, pos as usize) } {
            Some(u) => Ok(Value::from_f64(u as f64)),
            None => Ok(Value::NAN),
        };
    }
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_arg = scope.root(arg0);
    let tv = scope.get(h_this);
    let su = crate::string_es2024::value_to_utf16_units(scope.vm(), tv)?;
    let a0 = scope.get(h_arg);
    let pos = crate::string_es2024::to_integer_or_inf(scope.vm(), a0)?;
    if !pos.is_finite() || pos < 0.0 || pos >= su.len() as f64 {
        return Ok(Value::NAN);
    }
    Ok(Value::from_f64(su[pos as usize] as f64))
}

/// Fast `String.prototype.charAt(index)` operating directly on heap string cells.
pub fn string_char_at(vm: &mut Vm, this_val: Value, arg0: Value) -> Result<Value, Value> {
    crate::string_es2024::require_coercible_str(vm, this_val, "charAt")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_arg = scope.root(arg0);
    let s_live = if this_val.is_string() {
        this_val
    } else {
        let tv = scope.get(h_this);
        let s = crate::coerce::to_string_val(scope.vm(), tv)?;
        let p = scope
            .vm()
            .alloc_str(&s)
            .map_err(|_| scope.vm().make_range_error("oom"))?;
        Value::from_string(p)
    };
    let h_s = scope.root(s_live);
    let a0 = scope.get(h_arg);
    let pos = crate::string_es2024::to_integer_or_inf(scope.vm(), a0)?;
    let s_ptr = scope.get_ptr(h_s);
    let (_, _, utf16_len, _) = unsafe { string_parts(&scope.vm_ref().heap, s_ptr) };
    if !pos.is_finite() || pos < 0.0 || pos >= utf16_len as f64 {
        let p = scope
            .vm()
            .get_empty_str()
            .map_err(|_| scope.vm().make_range_error("oom"))?;
        return Ok(Value::from_string(p));
    }
    match string_get_index(scope.vm(), s_ptr, pos as usize) {
        Ok(Some(v)) => Ok(v),
        Ok(None) => {
            let p = scope
                .vm()
                .get_empty_str()
                .map_err(|_| scope.vm().make_range_error("oom"))?;
            Ok(Value::from_string(p))
        }
        Err(_) => Err(scope.vm().make_range_error("oom")),
    }
}

/// Annex B `String.prototype.substr(start, length)`.
pub fn string_substr(
    vm: &mut Vm,
    this_val: Value,
    arg0: Value,
    arg1: Value,
) -> Result<Value, Value> {
    crate::string_es2024::require_coercible_str(vm, this_val, "substr")?;
    let mut scope = vm.root_scope();
    let h_a0 = scope.root(arg0);
    let h_a1 = scope.root(arg1);
    let s_val = if this_val.is_string() {
        this_val
    } else {
        let u = crate::string_es2024::value_to_utf16_units(scope.vm(), this_val)?;
        let sp = crate::string_es2024::alloc_utf16_units(scope.vm(), &u)?;
        Value::from_string(sp)
    };
    let h_s = scope.root(s_val);
    let ptr0 = scope.get_ptr(h_s);
    let (_, _, utf16_len, _) = unsafe { string_parts(&scope.vm_ref().heap, ptr0) };
    let size = utf16_len as f64;
    let a0 = scope.get(h_a0);
    let n0 = crate::coerce::to_number(scope.vm(), a0)?;
    let mut int_start = if n0.is_nan() || n0 == 0.0 { 0.0 } else if n0.is_infinite() { n0 } else { n0.trunc() };
    let a1 = scope.get(h_a1);
    let int_len = if a1.is_undefined() {
        size
    } else {
        let n1 = crate::coerce::to_number(scope.vm(), a1)?;
        if n1.is_nan() || n1 == 0.0 { 0.0 } else if n1.is_infinite() { n1 } else { n1.trunc() }
    };
    if int_start == f64::INFINITY || int_len <= 0.0 {
        let p = scope.vm().get_empty_str().map_err(|_| scope.vm().make_range_error("oom"))?;
        return Ok(Value::from_string(p));
    }
    if int_start == f64::NEG_INFINITY {
        int_start = 0.0;
    } else if int_start < 0.0 {
        int_start = (size + int_start).max(0.0);
    }
    if int_start >= size {
        let p = scope.vm().get_empty_str().map_err(|_| scope.vm().make_range_error("oom"))?;
        return Ok(Value::from_string(p));
    }
    let end = if int_len == f64::INFINITY { size } else { (int_start + int_len).min(size) };
    let s_live = scope.get(h_s);
    string_slice(scope.vm(), s_live, Value::from_f64(int_start), Value::from_f64(end), true)
}

/// Fast `String.prototype.slice` & `String.prototype.substring` directly on heap string cells.
pub fn string_slice(
    vm: &mut Vm,
    this_val: Value,
    arg0: Value,
    arg1: Value,
    is_slice: bool,
) -> Result<Value, Value> {
    crate::string_es2024::require_coercible_str(
        vm,
        this_val,
        if is_slice { "slice" } else { "substring" },
    )?;
    let mut scope = vm.root_scope();
    let h_a0 = scope.root(arg0);
    let h_a1 = scope.root(arg1);
    let s_val = if this_val.is_string() {
        this_val
    } else {
        let u = crate::string_es2024::value_to_utf16_units(scope.vm(), this_val)?;
        let sp = crate::string_es2024::alloc_utf16_units(scope.vm(), &u)?;
        Value::from_string(sp)
    };
    let h_s = scope.root(s_val);
    let ptr0 = scope.get_ptr(h_s);
    let (_, _, utf16_len, _) = unsafe { string_parts(&scope.vm_ref().heap, ptr0) };
    let len = utf16_len as i64;
    let a0 = scope.get(h_a0);
    let a1 = scope.get(h_a1);
    let (mut a, b) = compute_slice_bounds_fallible(scope.vm(), a0, a1, len, is_slice)?;
    if a > b {
        a = b;
    }
    let start = a as usize;
    let end = b as usize;
    let sub_len = end - start;
    if sub_len == 0 {
        let p = scope
            .vm()
            .get_empty_str()
            .map_err(|_| scope.vm().make_range_error("oom"))?;
        return Ok(Value::from_string(p));
    }
    let s_live = scope.get(h_s);
    let ptr = s_live.as_ptr().unwrap();
    if start == 0 && end == utf16_len as usize {
        return Ok(s_live);
    }
    if sub_len == 1 {
        return match string_get_index(scope.vm(), ptr, start) {
            Ok(Some(v)) => Ok(v),
            Ok(None) => {
                let p = scope
                    .vm()
                    .get_empty_str()
                    .map_err(|_| scope.vm().make_range_error("oom"))?;
                Ok(Value::from_string(p))
            }
            Err(_) => Err(scope.vm().make_range_error("oom")),
        };
    }
    let (_, is_two_byte, _, _) = unsafe { string_parts(&scope.vm_ref().heap, ptr) };
    // Zero-copy `StringSlice` fast path for slices >= 64 bytes: O(1) 24-byte cell with
    // flattened root parent (depth <= 1), zero memcpy, and zero hashing.
    let src_byte_len = if is_two_byte { sub_len * 2 } else { sub_len };
    if src_byte_len >= 64 {
        let dst_ptr = scope
            .vm()
            .alloc_gc(core::mem::size_of::<StringSliceCell>())
            .map_err(|_| scope.vm().make_range_error("oom"))?;
        let src_ptr = scope.get_ptr(h_s);
        let (root_parent, base_off) = unsafe {
            let sp = scope.vm_ref().heap.ptr_to_raw(src_ptr);
            let shdr = *(sp as *const CellHeader);
            if shdr.kind() == Some(CellKind::StringSlice) {
                let sc = &*(sp as *const StringSliceCell);
                (sc.parent, sc.byte_offset)
            } else {
                (src_ptr, 0)
            }
        };
        let new_off = base_off + (if is_two_byte { start * 2 } else { start }) as u32;
        unsafe {
            let cell = scope.vm_ref().heap.ptr_to_raw(dst_ptr) as *mut StringSliceCell;
            (*cell).header = CellHeader::new(
                CellKind::StringSlice,
                if is_two_byte { FLAG_TWO_BYTE } else { 0 },
                0,
                sub_len as u32,
            );
            (*cell).hash = 0;
            (*cell).byte_offset = new_off;
            (*cell).byte_len = src_byte_len as u32;
            (*cell).parent = root_parent;
        }
        scope.vm().heap.write_barrier_ptr(dst_ptr, root_parent);
        return Ok(Value::from_string(dst_ptr));
    }
    let out_two_byte = if is_two_byte {
        let (raw, _, _, _) = unsafe { string_parts(&scope.vm_ref().heap, ptr) };
        let sub = &raw[start * 2..end * 2];
        sub.as_chunks::<2>().0.iter().any(|c| c[1] != 0)
    } else {
        false
    };
    let byte_len = if out_two_byte { sub_len * 2 } else { sub_len };
    if byte_len <= LARGE_PAYLOAD_THRESHOLD.saturating_sub(32) {
        let sz = string_inline_size(byte_len);
        let dst_ptr = scope
            .vm()
            .alloc_gc(sz)
            .map_err(|_| scope.vm().make_range_error("oom"))?;
        let src_ptr = scope.get_ptr(h_s);
        let (src_raw, _, _, _) = unsafe { string_parts(&scope.vm_ref().heap, src_ptr) };
        unsafe {
            let raw = scope.vm_ref().heap.ptr_to_raw(dst_ptr);
            let cell = raw as *mut StringInlineCell;
            (*cell).header = CellHeader::new(
                CellKind::StringInline,
                if out_two_byte { FLAG_TWO_BYTE } else { 0 },
                0,
                sub_len as u32,
            );
            (*cell).byte_len = byte_len as u32;
            let dst_slice = core::slice::from_raw_parts_mut(
                raw.add(core::mem::size_of::<StringInlineCell>()),
                byte_len,
            );
            if is_two_byte && !out_two_byte {
                let src_sub = &src_raw[start * 2..end * 2];
                for (d, c) in dst_slice.iter_mut().zip(src_sub.as_chunks::<2>().0) {
                    *d = c[0];
                }
            } else if is_two_byte {
                dst_slice.copy_from_slice(&src_raw[start * 2..end * 2]);
            } else {
                dst_slice.copy_from_slice(&src_raw[start..end]);
            }
            (*cell).hash = if byte_len <= (if out_two_byte { 256 } else { 128 }) {
                fnv1a_bytes(dst_slice)
            } else {
                0
            };
        }
        Ok(Value::from_string(dst_ptr))
    } else {
        let src_ptr = scope.get_ptr(h_s);
        let owned = {
            let (src_raw, _, _, _) =
                unsafe { string_parts(&scope.vm_ref().heap, src_ptr) };
            if is_two_byte {
                src_raw[start * 2..end * 2].to_vec()
            } else {
                src_raw[start..end].to_vec()
            }
        };
        let p = if is_two_byte {
            scope.vm().alloc_utf16_raw(owned)
        } else {
            scope.vm().alloc_ascii_owned(owned)
        }
        .map_err(|_| scope.vm().make_range_error("oom"))?;
        Ok(Value::from_string(p))
    }
}

#[inline]
fn clamp_slice_bound(n: f64, len: i64, is_slice: bool) -> i64 {
    if n.is_infinite() {
        return if n.is_sign_negative() { 0 } else { len };
    }
    if is_slice {
        if n < 0.0 {
            let adj = (len as f64) + n;
            if adj <= 0.0 { 0 } else { adj as i64 }
        } else if n >= len as f64 {
            len
        } else {
            n as i64
        }
    } else if n <= 0.0 {
        0
    } else if n >= len as f64 {
        len
    } else {
        n as i64
    }
}

fn compute_slice_bounds_fallible(
    vm: &mut Vm,
    arg0: Value,
    arg1: Value,
    len: i64,
    is_slice: bool,
) -> Result<(i64, i64), Value> {
    let mut scope = vm.root_scope();
    let h_a1 = scope.root(arg1);
    let s0 = if arg0.is_undefined() {
        0
    } else {
        let n = crate::string_es2024::to_integer_or_inf(scope.vm(), arg0)?;
        clamp_slice_bound(n, len, is_slice)
    };
    let a1 = scope.get(h_a1);
    let e0 = if a1.is_undefined() {
        len
    } else {
        let n = crate::string_es2024::to_integer_or_inf(scope.vm(), a1)?;
        clamp_slice_bound(n, len, is_slice)
    };
    if !is_slice && s0 > e0 {
        Ok((e0, s0))
    } else {
        Ok((s0, e0))
    }
}

/// Compare `hay[start..start+nlen]` against `needle` across any 1-byte / 2-byte combination.
#[inline]
fn match_sub_units(
    rh: &[u8],
    tb_h: bool,
    start: usize,
    rn: &[u8],
    tb_n: bool,
    nlen: usize,
) -> bool {
    match (tb_h, tb_n) {
        (false, false) => &rh[start..start + nlen] == rn,
        (true, true) => &rh[start * 2..(start + nlen) * 2] == rn,
        (true, false) => crate::simd::equal_u8_u16_le_simd(rn, &rh[start * 2..(start + nlen) * 2]),
        (false, true) => crate::simd::equal_u8_u16_le_simd(&rh[start..start + nlen], rn),
    }
}

/// Fast zero-allocation `String.prototype.startsWith(needle, position)`.
pub fn string_starts_with(
    vm: &mut Vm,
    this_val: Value,
    arg0: Value,
    arg1: Value,
) -> Result<Value, Value> {
    crate::string_es2024::require_coercible_str(vm, this_val, "startsWith")?;
    if this_val.is_string() && arg0.is_string() && (arg1.is_undefined() || arg1.is_number()) {
        let pos = if arg1.is_undefined() {
            0usize
        } else {
            let n = arg1.as_f64_unchecked();
            if n.is_nan() || n <= 0.0 {
                0
            } else if n >= usize::MAX as f64 {
                usize::MAX
            } else {
                n.trunc() as usize
            }
        };
        let (rh, tb_h, hlen_u32, _) = unsafe { string_parts(&vm.heap, this_val.as_ptr().unwrap()) };
        let (rn, tb_n, nlen_u32, _) = unsafe { string_parts(&vm.heap, arg0.as_ptr().unwrap()) };
        let hlen = hlen_u32 as usize;
        let nlen = nlen_u32 as usize;
        let start = pos.min(hlen);
        if nlen > hlen - start {
            return Ok(Value::FALSE);
        }
        return Ok(Value::from_bool(match_sub_units(
            rh, tb_h, start, rn, tb_n, nlen,
        )));
    }
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_a0 = scope.root(arg0);
    let h_a1 = scope.root(arg1);
    let tv = scope.get(h_this);
    let su = crate::string_es2024::value_to_utf16_units(scope.vm(), tv)?;
    let a0 = scope.get(h_a0);
    if crate::string_es2024::is_regexp_es2024(scope.vm(), a0)? {
        return Err(scope.vm().make_type_error(
            "First argument to String.prototype.startsWith must not be a RegExp",
        ));
    }
    let a0 = scope.get(h_a0);
    let nu = crate::string_es2024::value_to_utf16_units(scope.vm(), a0)?;
    let a1 = scope.get(h_a1);
    let pos_f = crate::string_es2024::to_integer_or_inf(scope.vm(), a1)?;
    let start = if pos_f <= 0.0 {
        0usize
    } else if pos_f >= su.len() as f64 {
        su.len()
    } else {
        pos_f as usize
    };
    Ok(Value::from_bool(su[start..].starts_with(&nu)))
}

/// Fast zero-allocation `String.prototype.endsWith(needle, endPosition)`.
pub fn string_ends_with(
    vm: &mut Vm,
    this_val: Value,
    arg0: Value,
    arg1: Value,
) -> Result<Value, Value> {
    crate::string_es2024::require_coercible_str(vm, this_val, "endsWith")?;
    if this_val.is_string() && arg0.is_string() && (arg1.is_undefined() || arg1.is_number()) {
        let end_pos = if arg1.is_undefined() {
            usize::MAX
        } else {
            let n = arg1.as_f64_unchecked();
            if n.is_nan() || n <= 0.0 {
                0
            } else if n >= usize::MAX as f64 {
                usize::MAX
            } else {
                n.trunc() as usize
            }
        };
        let (rh, tb_h, hlen_u32, _) = unsafe { string_parts(&vm.heap, this_val.as_ptr().unwrap()) };
        let (rn, tb_n, nlen_u32, _) = unsafe { string_parts(&vm.heap, arg0.as_ptr().unwrap()) };
        let hlen = hlen_u32 as usize;
        let nlen = nlen_u32 as usize;
        let end = end_pos.min(hlen);
        if nlen > end {
            return Ok(Value::FALSE);
        }
        return Ok(Value::from_bool(match_sub_units(
            rh,
            tb_h,
            end - nlen,
            rn,
            tb_n,
            nlen,
        )));
    }
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_a0 = scope.root(arg0);
    let h_a1 = scope.root(arg1);
    let tv = scope.get(h_this);
    let su = crate::string_es2024::value_to_utf16_units(scope.vm(), tv)?;
    let a0 = scope.get(h_a0);
    if crate::string_es2024::is_regexp_es2024(scope.vm(), a0)? {
        return Err(scope
            .vm()
            .make_type_error("First argument to String.prototype.endsWith must not be a RegExp"));
    }
    let a0 = scope.get(h_a0);
    let nu = crate::string_es2024::value_to_utf16_units(scope.vm(), a0)?;
    let a1 = scope.get(h_a1);
    let end = if a1.is_undefined() {
        su.len()
    } else {
        let pos_f = crate::string_es2024::to_integer_or_inf(scope.vm(), a1)?;
        if pos_f <= 0.0 {
            0usize
        } else if pos_f >= su.len() as f64 {
            su.len()
        } else {
            pos_f as usize
        }
    };
    Ok(Value::from_bool(su[..end].ends_with(&nu)))
}

/// True for BMP UTF-16 code units >= 0x80 that are guaranteed case-invariant under Unicode
/// `toLowerCase()` and `toUpperCase()` (general punctuation like `—` U+2014, box drawing,
/// arrows, CJK ideographs; excludes surrogates and circled/Roman cased symbols).
#[inline(always)]
fn is_non_cased_u16(u: u16) -> bool {
    (0x2000..=0x20FF).contains(&u)
        || (0x2190..=0x24B5).contains(&u)
        || (0x24EA..=0x2BFF).contains(&u)
        || (0x3000..=0x9FFF).contains(&u)
}

/// Fast `String.prototype.toLowerCase()` with zero-alloc unchanged return and direct nursery write.
pub fn string_to_lower(vm: &mut Vm, this_val: Value) -> Result<Value, Value> {
    crate::string_es2024::require_coercible_str(vm, this_val, "toLowerCase")?;
    if this_val.is_string() {
        let ptr = this_val.as_ptr().unwrap();
        let (raw, is_two_byte, utf16_len, _) = unsafe { string_parts(&vm.heap, ptr) };
        if !is_two_byte {
            let mut has_upper = false;
            let mut has_non_ascii = false;
            for &b in raw {
                if b >= 0x80 {
                    has_non_ascii = true;
                    break;
                }
                if b.is_ascii_uppercase() {
                    has_upper = true;
                }
            }
            if !has_non_ascii {
                if !has_upper {
                    return Ok(this_val);
                }
                let len = raw.len();
                if len <= LARGE_PAYLOAD_THRESHOLD.saturating_sub(32) {
                    let saved = vm.push_root(this_val);
                    let dst_ptr = vm.alloc_gc(string_inline_size(len)).map_err(|_| {
                        vm.pop_roots(saved);
                        vm.make_range_error("oom")
                    })?;
                    let src_ptr = vm.root_at(saved).as_ptr().unwrap();
                    vm.pop_roots(saved);
                    let (src_raw, _, _, _) = unsafe { string_parts(&vm.heap, src_ptr) };
                    unsafe {
                        let dst_raw = vm.heap.ptr_to_raw(dst_ptr);
                        let cell = dst_raw as *mut StringInlineCell;
                        (*cell).header = CellHeader::new(CellKind::StringInline, 0, 0, len as u32);
                        (*cell).byte_len = len as u32;
                        let out = core::slice::from_raw_parts_mut(
                            dst_raw.add(core::mem::size_of::<StringInlineCell>()),
                            len,
                        );
                        for (d, &s) in out.iter_mut().zip(src_raw.iter()) {
                            *d = s.to_ascii_lowercase();
                        }
                        (*cell).hash = if len <= 128 { fnv1a_bytes(out) } else { 0 };
                    }
                    return Ok(Value::from_string(dst_ptr));
                }
            }
        } else {
            let unit_len = utf16_len as usize;
            let mut has_upper = false;
            let mut needs_unicode = false;
            for i in 0..unit_len {
                let u = u16::from_le_bytes([raw[i * 2], raw[i * 2 + 1]]);
                if u < 0x80 {
                    if (0x41..=0x5A).contains(&u) {
                        has_upper = true;
                    }
                } else if !is_non_cased_u16(u) {
                    needs_unicode = true;
                    break;
                }
            }
            if !needs_unicode {
                if !has_upper {
                    return Ok(this_val);
                }
                let byte_len = unit_len * 2;
                if byte_len <= LARGE_PAYLOAD_THRESHOLD.saturating_sub(32) {
                    let saved = vm.push_root(this_val);
                    let dst_ptr = vm.alloc_gc(string_inline_size(byte_len)).map_err(|_| {
                        vm.pop_roots(saved);
                        vm.make_range_error("oom")
                    })?;
                    let src_ptr = vm.root_at(saved).as_ptr().unwrap();
                    vm.pop_roots(saved);
                    let (src_raw, _, _, _) = unsafe { string_parts(&vm.heap, src_ptr) };
                    unsafe {
                        let dst_raw = vm.heap.ptr_to_raw(dst_ptr);
                        let cell = dst_raw as *mut StringInlineCell;
                        (*cell).header = CellHeader::new(
                            CellKind::StringInline,
                            FLAG_TWO_BYTE,
                            0,
                            unit_len as u32,
                        );
                        (*cell).byte_len = byte_len as u32;
                        let out = core::slice::from_raw_parts_mut(
                            dst_raw.add(core::mem::size_of::<StringInlineCell>()),
                            byte_len,
                        );
                        for i in 0..unit_len {
                            let lo = src_raw[i * 2];
                            let hi = src_raw[i * 2 + 1];
                            out[i * 2] = if hi == 0 && lo.is_ascii_uppercase() {
                                lo + 32
                            } else {
                                lo
                            };
                            out[i * 2 + 1] = hi;
                        }
                        (*cell).hash = if byte_len <= 256 { fnv1a_bytes(out) } else { 0 };
                    }
                    return Ok(Value::from_string(dst_ptr));
                }
            }
        }
    }
    let s = crate::coerce::to_string_val(vm, this_val)?.to_lowercase();
    let sp = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
    Ok(Value::from_string(sp))
}

/// Fast `String.prototype.toUpperCase()` with zero-alloc unchanged return and direct nursery write.
pub fn string_to_upper(vm: &mut Vm, this_val: Value) -> Result<Value, Value> {
    crate::string_es2024::require_coercible_str(vm, this_val, "toUpperCase")?;
    if this_val.is_string() {
        let ptr = this_val.as_ptr().unwrap();
        let (raw, is_two_byte, _, _) = unsafe { string_parts(&vm.heap, ptr) };
        if !is_two_byte {
            let mut has_lower = false;
            let mut has_non_ascii = false;
            for &b in raw {
                if b >= 0x80 {
                    has_non_ascii = true;
                    break;
                }
                if b.is_ascii_lowercase() {
                    has_lower = true;
                }
            }
            if !has_non_ascii {
                if !has_lower {
                    return Ok(this_val);
                }
                let len = raw.len();
                if len <= LARGE_PAYLOAD_THRESHOLD.saturating_sub(32) {
                    let saved = vm.push_root(this_val);
                    let dst_ptr = vm.alloc_gc(string_inline_size(len)).map_err(|_| {
                        vm.pop_roots(saved);
                        vm.make_range_error("oom")
                    })?;
                    let src_ptr = vm.root_at(saved).as_ptr().unwrap();
                    vm.pop_roots(saved);
                    let (src_raw, _, _, _) = unsafe { string_parts(&vm.heap, src_ptr) };
                    unsafe {
                        let dst_raw = vm.heap.ptr_to_raw(dst_ptr);
                        let cell = dst_raw as *mut StringInlineCell;
                        (*cell).header = CellHeader::new(CellKind::StringInline, 0, 0, len as u32);
                        (*cell).byte_len = len as u32;
                        let out = core::slice::from_raw_parts_mut(
                            dst_raw.add(core::mem::size_of::<StringInlineCell>()),
                            len,
                        );
                        for (d, &s) in out.iter_mut().zip(src_raw.iter()) {
                            *d = s.to_ascii_uppercase();
                        }
                        (*cell).hash = if len <= 128 { fnv1a_bytes(out) } else { 0 };
                    }
                    return Ok(Value::from_string(dst_ptr));
                }
            }
        }
    }
    let s = crate::coerce::to_string_val(vm, this_val)?.to_uppercase();
    let sp = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
    Ok(Value::from_string(sp))
}

#[inline(always)]
fn is_latin1_ws(b: u8) -> bool {
    matches!(b, 0x09..=0x0D | 0x20 | 0xA0)
}

/// Fast `String.prototype.trim()` with zero-alloc unchanged return for 1-byte strings.
pub fn string_trim(vm: &mut Vm, this_val: Value) -> Result<Value, Value> {
    crate::string_es2024::require_coercible_str(vm, this_val, "trim")?;
    if this_val.is_string() {
        let ptr = this_val.as_ptr().unwrap();
        let (raw, is_two_byte, _, _) = unsafe { string_parts(&vm.heap, ptr) };
        if !is_two_byte {
            let mut start = 0usize;
            let mut end = raw.len();
            while start < end && is_latin1_ws(raw[start]) {
                start += 1;
            }
            while end > start && is_latin1_ws(raw[end - 1]) {
                end -= 1;
            }
            if start == 0 && end == raw.len() {
                return Ok(this_val);
            }
            if start == end {
                let p = vm.get_empty_str().map_err(|_| vm.make_range_error("oom"))?;
                return Ok(Value::from_string(p));
            }
            let saved = vm.push_root(this_val);
            let sub_len = end - start;
            if sub_len <= LARGE_PAYLOAD_THRESHOLD.saturating_sub(32) {
                let dst_ptr = vm.alloc_gc(string_inline_size(sub_len)).map_err(|_| {
                    vm.pop_roots(saved);
                    vm.make_range_error("oom")
                })?;
                let src_ptr = vm.root_at(saved).as_ptr().unwrap();
                vm.pop_roots(saved);
                let (src_raw, _, _, _) = unsafe { string_parts(&vm.heap, src_ptr) };
                let slice = &src_raw[start..end];
                let hash = if sub_len <= 128 {
                    fnv1a_bytes(slice)
                } else {
                    0
                };
                unsafe {
                    let dst_raw = vm.heap.ptr_to_raw(dst_ptr);
                    let cell = dst_raw as *mut StringInlineCell;
                    (*cell).header = CellHeader::new(CellKind::StringInline, 0, 0, sub_len as u32);
                    (*cell).hash = hash;
                    (*cell).byte_len = sub_len as u32;
                    core::ptr::copy_nonoverlapping(
                        slice.as_ptr(),
                        dst_raw.add(core::mem::size_of::<StringInlineCell>()),
                        sub_len,
                    );
                }
                return Ok(Value::from_string(dst_ptr));
            }
            vm.pop_roots(saved);
        } else {
            let len = raw.len() / 2;
            let mut start = 0usize;
            let mut end = len;
            let u_at = |i: usize| u16::from_le_bytes([raw[i * 2], raw[i * 2 + 1]]);
            while start < end && char::from_u32(u_at(start) as u32).is_some_and(crate::string_es2024::is_js_ws) {
                start += 1;
            }
            while end > start && char::from_u32(u_at(end - 1) as u32).is_some_and(crate::string_es2024::is_js_ws) {
                end -= 1;
            }
            if start == 0 && end == len {
                return Ok(this_val);
            }
            if start == end {
                let p = vm.get_empty_str().map_err(|_| vm.make_range_error("oom"))?;
                return Ok(Value::from_string(p));
            }
            return string_slice(vm, this_val, Value::from_f64(start as f64), Value::from_f64(end as f64), true);
        }
    }
    let s = crate::coerce::to_string_val(vm, this_val)?;
    let trimmed = s.trim_matches(crate::string_es2024::is_js_ws);
    let sp = vm
        .alloc_str(trimmed)
        .map_err(|_| vm.make_range_error("oom"))?;
    Ok(Value::from_string(sp))
}

/// Direct heap-to-heap string concatenation for any combination of 1-byte and 2-byte strings
/// (zero intermediate Rust `String` / UTF-8 roundtrip!).
pub fn string_concat_values(vm: &mut Vm, a: Value, b: Value) -> Result<Value, OutOfMemory> {
    crate::pic_cache::flush_str_append_tip(vm);
    let (_, tb_a, len_a, _) = unsafe { string_parts(&vm.heap, a.as_ptr().unwrap()) };
    let (_, tb_b, len_b, _) = unsafe { string_parts(&vm.heap, b.as_ptr().unwrap()) };
    if len_a == 0 {
        return Ok(b);
    }
    if len_b == 0 {
        return Ok(a);
    }
    let total_units = (len_a as usize).saturating_add(len_b as usize);
    let out_two_byte = tb_a || tb_b;
    let total_bytes = if out_two_byte {
        total_units.saturating_mul(2)
    } else {
        total_units
    };
    if total_units > (i32::MAX as usize) / 2 || total_bytes > (i32::MAX as usize) {
        vm.heap.latch_oom();
        return Err(OutOfMemory);
    }

    // Fast path 1: O(1) amortized in-place tail append when `a` is the unique tip of a
    // geometrically grown `StringExternalCell` with matching encoding and spare capacity.
    {
        let a_ptr = a.as_ptr().unwrap();
        let a_raw = vm.heap.ptr_to_raw(a_ptr);
        let a_hdr = unsafe { *(a_raw as *const CellHeader) };
        let a_flags = a_hdr.flags();
        if a_hdr.kind() == Some(CellKind::StringExternal)
            && tb_a == out_two_byte
            && (a_flags & (FLAG_EXTERNAL | ibex_heap::FLAG_COW | ibex_heap::FLAG_HOST_ARENA))
                == FLAG_EXTERNAL
        {
            let (ext_id, byte_len_a) = unsafe {
                let c = &*(a_raw as *const StringExternalCell);
                (c.ext_id, c.byte_len as usize)
            };
            let b_bytes_needed = total_bytes - byte_len_a;
            // Detect whether `b` (or its StringSlice parent) aliases `ext_id` BEFORE taking
            // `&mut self.externals[ext_id]` so self-concat (`s + s` / `s + s.slice(...)`) uses
            // a single raw-pointer provenance with zero `&[u8]` vs `*mut u8` aliasing UB.
            let b_ptr = b.as_ptr().unwrap();
            let b_same_ext_off: Option<(usize, usize)> = unsafe {
                let b_raw = vm.heap.ptr_to_raw(b_ptr);
                let b_hdr = *(b_raw as *const CellHeader);
                match b_hdr.kind() {
                    Some(CellKind::StringExternal) => {
                        let bc = &*(b_raw as *const StringExternalCell);
                        ((b_hdr.flags() & FLAG_EXTERNAL) != 0 && bc.ext_id == ext_id)
                            .then_some((0, bc.byte_len as usize))
                    }
                    Some(CellKind::StringSlice) => {
                        let sc = &*(b_raw as *const ibex_heap::StringSliceCell);
                        if !sc.parent.is_null() {
                            let p_raw = vm.heap.ptr_to_raw(sc.parent);
                            let p_hdr = *(p_raw as *const CellHeader);
                            if p_hdr.kind() == Some(CellKind::StringExternal)
                                && (p_hdr.flags() & FLAG_EXTERNAL) != 0
                            {
                                let pc = &*(p_raw as *const StringExternalCell);
                                (pc.ext_id == ext_id)
                                    .then_some((sc.byte_offset as usize, sc.byte_len as usize))
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            };
            if let Some((base_ptr, tail_dst)) =
                vm.heap
                    .try_append_external_tail_parts(ext_id, byte_len_a, b_bytes_needed)
            {
                if let Some((b_off, b_blen)) = b_same_ext_off {
                    unsafe {
                        let src_ptr = base_ptr.add(b_off);
                        write_append_raw(tail_dst, src_ptr, b_blen, tb_b, out_two_byte);
                    }
                } else {
                    let (rb, tb_b_now, _, _) = unsafe { string_parts(&vm.heap, b_ptr) };
                    unsafe {
                        write_concat_bytes(tail_dst, &[], out_two_byte, rb, tb_b_now, out_two_byte);
                    }
                }
                let cell_sz = (core::mem::size_of::<StringExternalCell>() + 7) & !7;
                let ptr = if vm.state.gc_stress == 0
                    && !vm.heap.is_poisoned()
                    && vm.state.nursery_ptr.saturating_add(cell_sz as u32) <= vm.state.nursery_end
                {
                    let off = vm.state.nursery_ptr;
                    let next = off + cell_sz as u32;
                    vm.state.nursery_ptr = next;
                    vm.heap.nursery_ptr = next;
                    HeapPtr32::new(off)
                } else {
                    let saved = vm.push_root(a);
                    vm.push_root(b);
                    let res = vm.alloc_gc(cell_sz);
                    vm.pop_roots(saved);
                    res?
                };
                let ept_handle = vm.heap.ept.gc_entry_handle(ext_id);
                unsafe {
                    let cell = vm.heap.cage_base().add(ptr.raw() as usize) as *mut StringExternalCell;
                    let flags = if out_two_byte {
                        FLAG_TWO_BYTE | FLAG_EXTERNAL
                    } else {
                        FLAG_EXTERNAL
                    };
                    (*cell).header =
                        CellHeader::new(CellKind::StringExternal, flags, 0, total_units as u32);
                    (*cell).hash = 0;
                    (*cell).ext_id = ext_id;
                    (*cell).ept_handle = ept_handle;
                    (*cell).ept_pad = 0;
                    (*cell).byte_len = total_bytes as u32;
                    (*cell).pad = 0;
                }
                if let Some((base, cap)) = vm.heap.external_mut_ptr_and_cap(ext_id) {
                    crate::pic_cache::arm_str_append_tip(vm, ext_id, ept_handle, base, total_bytes, cap);
                }
                return Ok(Value::from_string(ptr));
            }
        }
    }

    let saved = vm.push_root(a);
    vm.push_root(b);

    let promote_ext = total_bytes > LARGE_PAYLOAD_THRESHOLD.saturating_sub(32)
        || (len_a >= 512 && total_bytes >= 1024 && tb_a == out_two_byte);
    if !promote_ext {
        let dst_ptr = match vm.alloc_gc(string_inline_size(total_bytes)) {
            Ok(p) => p,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        let a_ptr = vm.root_at(saved).as_ptr().unwrap();
        let b_ptr = vm.root_at(saved + 1).as_ptr().unwrap();
        vm.pop_roots(saved);
        let (ra, tb_a, _, _) = unsafe { string_parts(&vm.heap, a_ptr) };
        let (rb, tb_b, _, _) = unsafe { string_parts(&vm.heap, b_ptr) };
        unsafe {
            let dst_raw = vm.heap.ptr_to_raw(dst_ptr);
            let cell = dst_raw as *mut StringInlineCell;
            (*cell).header = CellHeader::new(
                CellKind::StringInline,
                if out_two_byte { FLAG_TWO_BYTE } else { 0 },
                0,
                total_units as u32,
            );
            (*cell).hash = 0;
            (*cell).byte_len = total_bytes as u32;
            let out = dst_raw.add(core::mem::size_of::<StringInlineCell>());
            write_concat_bytes(out, ra, tb_a, rb, tb_b, out_two_byte);
        }
        return Ok(Value::from_string(dst_ptr));
    }

    // Geometrically grown appendable external buffer (2x capacity when well within heap cap).
    let target_cap = total_bytes
        .saturating_mul(2)
        .checked_next_power_of_two()
        .unwrap_or(total_bytes)
        .max(4096);
    let cap = if vm.heap.charged_bytes().saturating_add(target_cap) <= vm.heap.max_heap_bytes / 2 {
        target_cap
    } else {
        total_bytes
    };
    if vm.heap.is_poisoned() || cap > vm.heap.max_heap_bytes {
        vm.pop_roots(saved);
        vm.heap.latch_oom();
        return Err(OutOfMemory);
    }
    let mut owned = Vec::new();
    if owned.try_reserve_exact(cap).is_err() {
        vm.pop_roots(saved);
        vm.heap.latch_oom();
        return Err(OutOfMemory);
    }
    owned.resize(cap, 0u8);
    {
        let a_ptr = vm.root_at(saved).as_ptr().unwrap();
        let b_ptr = vm.root_at(saved + 1).as_ptr().unwrap();
        let (ra, tb_a, _, _) = unsafe { string_parts(&vm.heap, a_ptr) };
        let (rb, tb_b, _, _) = unsafe { string_parts(&vm.heap, b_ptr) };
        unsafe {
            write_concat_bytes(owned.as_mut_ptr(), ra, tb_a, rb, tb_b, out_two_byte);
        }
    }
    vm.pop_roots(saved);
    // Allocate and root `StringExternalCell` BEFORE `alloc_external_gc` so a major GC inside
    // `alloc_gc` can never sweep an unrooted `ext_id`.
    let cell_ptr = vm.alloc_gc(core::mem::size_of::<StringExternalCell>())?;
    unsafe {
        *(vm.heap.ptr_to_raw(cell_ptr) as *mut StringExternalCell) = StringExternalCell {
            header: CellHeader::new(CellKind::StringExternal, 0, 0, 0),
            hash: 0,
            ext_id: 0,
            ept_handle: 0,
            ept_pad: 0,
            byte_len: 0,
            pad: 0,
        };
    }
    let mut scope = vm.root_scope();
    let h_cell = scope.root(Value::from_string(cell_ptr));
    let (ext_id, ept_handle) =
        scope.vm().alloc_external_gc(owned.into_boxed_slice(), EPT_KIND_STRING)?;
    scope.vm().heap.set_external_used(ext_id, total_bytes);
    let ptr = scope.get_ptr(h_cell);
    unsafe {
        let cell = scope.vm_ref().heap.ptr_to_raw(ptr) as *mut StringExternalCell;
        let flags = if out_two_byte {
            FLAG_TWO_BYTE | FLAG_EXTERNAL
        } else {
            FLAG_EXTERNAL
        };
        (*cell).header = CellHeader::new(CellKind::StringExternal, flags, 0, total_units as u32);
        (*cell).ext_id = ext_id;
        (*cell).ept_handle = ept_handle;
        (*cell).byte_len = total_bytes as u32;
    }
    if let Some((base, cap)) = scope.vm().heap.external_mut_ptr_and_cap(ext_id) {
        crate::pic_cache::arm_str_append_tip(scope.vm(), ext_id, ept_handle, base, total_bytes, cap);
    }
    Ok(Value::from_string(ptr))
}

#[inline]
unsafe fn write_append_raw(
    out: *mut u8,
    src: *const u8,
    src_len: usize,
    src_two_byte: bool,
    out_two_byte: bool,
) {
    if !out_two_byte || src_two_byte {
        unsafe { core::ptr::copy_nonoverlapping(src, out, src_len) };
    } else {
        for i in 0..src_len {
            unsafe {
                *out.add(i * 2) = *src.add(i);
                *out.add(i * 2 + 1) = 0;
            }
        }
    }
}

#[inline]
unsafe fn write_concat_bytes(
    out: *mut u8,
    ra: &[u8],
    tb_a: bool,
    rb: &[u8],
    tb_b: bool,
    out_two_byte: bool,
) {
    if !out_two_byte {
        unsafe {
            core::ptr::copy_nonoverlapping(ra.as_ptr(), out, ra.len());
            core::ptr::copy_nonoverlapping(rb.as_ptr(), out.add(ra.len()), rb.len());
        }
        return;
    }
    let off_b = if tb_a {
        unsafe {
            core::ptr::copy_nonoverlapping(ra.as_ptr(), out, ra.len());
        }
        ra.len()
    } else {
        for (i, &b) in ra.iter().enumerate() {
            unsafe {
                *out.add(i * 2) = b;
                *out.add(i * 2 + 1) = 0;
            }
        }
        ra.len() * 2
    };
    let out_b = unsafe { out.add(off_b) };
    if tb_b {
        unsafe {
            core::ptr::copy_nonoverlapping(rb.as_ptr(), out_b, rb.len());
        }
    } else {
        for (i, &b) in rb.iter().enumerate() {
            unsafe {
                *out_b.add(i * 2) = b;
                *out_b.add(i * 2 + 1) = 0;
            }
        }
    }
}

#[allow(dead_code)]
fn _keep_import(_: unsafe fn(*const u8, HeapPtr32) -> String) {
    let _ = heap_string_to_rust;
}
