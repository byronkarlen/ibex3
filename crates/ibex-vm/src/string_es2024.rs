//! Spec-compliant ES2024 `String` and `String.prototype` methods with fast paths for
//! primitive string receivers.

use crate::coerce::{to_number, to_string_val};
use crate::collections::{SYM_MATCH, SYM_REPLACE};
use crate::object::{get_prop_result, to_int32};
use crate::string::value_to_bool;
use crate::vm::Vm;
use ibex_heap::{CellHeader, CellKind};
use ibex_value::Value;

/// Exact ES2024 `WhiteSpace | LineTerminator` predicate (differs from Rust `char::is_whitespace`,
/// e.g. U+FEFF BOM IS JS whitespace while U+0085 NEL is NOT).
#[inline]
pub fn is_js_ws(c: char) -> bool {
    matches!(
        c,
        '\u{0009}'
            | '\u{000A}'
            | '\u{000B}'
            | '\u{000C}'
            | '\u{000D}'
            | '\u{0020}'
            | '\u{00A0}'
            | '\u{1680}'
            | '\u{2000}'
            ..='\u{200A}'
                | '\u{2028}'
                | '\u{2029}'
                | '\u{202F}'
                | '\u{205F}'
                | '\u{3000}'
                | '\u{FEFF}'
    )
}

#[inline]
pub fn require_coercible_str(vm: &mut Vm, this_val: Value, method: &str) -> Result<(), Value> {
    if this_val.is_null() || this_val.is_undefined() {
        return Err(vm.make_type_error(&format!(
            "String.prototype.{method} called on null or undefined"
        )));
    }
    Ok(())
}

#[inline]
pub fn to_integer_or_inf(vm: &mut Vm, v: Value) -> Result<f64, Value> {
    if v.is_undefined() {
        return Ok(0.0);
    }
    let n = to_number(vm, v)?;
    if n.is_nan() || n == 0.0 {
        Ok(0.0)
    } else if n.is_infinite() {
        Ok(n)
    } else {
        Ok(n.trunc())
    }
}

/// ES2024 §7.2.8 `IsRegExp(argument)`: checks `argument[Symbol.match]`, falling back to `[[RegExpMatcher]]`.
pub fn is_regexp_es2024(vm: &mut Vm, val: Value) -> Result<bool, Value> {
    if !val.is_object() {
        return Ok(false);
    }
    let mut scope = vm.root_scope();
    let h_v = scope.root(val);
    let a_match = scope.vm().roots.atoms.intern_symbol(SYM_MATCH);
    let matcher = get_prop_result(scope.vm(), val, a_match, None)?;
    if !matcher.is_undefined() {
        return Ok(unsafe { value_to_bool(scope.vm_ref().heap.cage_base(), matcher) });
    }
    let v = scope.get(h_v);
    let ptr = v.as_ptr().unwrap();
    let hdr = unsafe { *(scope.vm_ref().heap.ptr_to_raw(ptr) as *const CellHeader) };
    Ok(hdr.kind() == Some(CellKind::RegExp))
}

/// ES2024 §22.1.1.1 `String(value)` (non-constructor call allows Symbol -> `SymbolDescriptiveString`).
pub fn builtin_string_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    if args.is_empty() {
        let p = vm.get_empty_str().map_err(|_| vm.make_range_error("oom"))?;
        return Ok(Value::from_string(p));
    }
    let arg0 = args[0];
    if let Some(sym) = arg0.as_symbol() {
        let s = vm.symbols.format_symbol(sym);
        let sp = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
        return Ok(Value::from_string(sp));
    }
    // A string, given or returned by `ToPrimitive`, is the result itself, not a copy.
    let prim = crate::coerce::to_primitive(vm, arg0, crate::coerce::PrimHint::String)?;
    if prim.is_string() {
        return Ok(prim);
    }
    let s = to_string_val(vm, prim)?;
    let sp = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
    Ok(Value::from_string(sp))
}

/// ES2024 §22.1.2.1 `String.fromCharCode(...codeUnits)` with fallible `ToUint16`.
pub fn builtin_string_from_char_code(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_args = scope.root_slice(args);
    let mut units = Vec::with_capacity(args.len());
    for i in 0..scope.slice_len(h_args) {
        let v = scope.slice_get(h_args, i);
        let n = to_number(scope.vm(), v)?;
        units.push(to_int32(n) as u16);
    }
    let sp = alloc_utf16_units(scope.vm(), &units)?;
    Ok(Value::from_string(sp))
}

/// Allocate a JS string from arbitrary UTF-16 code units (preserving lone surrogates!).
pub fn alloc_utf16_units(vm: &mut Vm, units: &[u16]) -> Result<ibex_value::HeapPtr32, Value> {
    if units.is_empty() {
        return vm.get_empty_str().map_err(|_| vm.make_range_error("oom"));
    }
    if units.iter().all(|&u| u <= 0xFF) {
        let bytes: Vec<u8> = units.iter().map(|&u| u as u8).collect();
        return vm
            .alloc_ascii_owned(bytes)
            .map_err(|_| vm.make_range_error("oom"));
    }
    let mut raw = Vec::with_capacity(units.len() * 2);
    for &u in units {
        raw.extend_from_slice(&u.to_le_bytes());
    }
    vm.alloc_utf16_raw(raw)
        .map_err(|_| vm.make_range_error("oom"))
}

/// Extract UTF-16 code units from a JS string value (preserving lone surrogates!).
pub fn value_to_utf16_units(vm: &mut Vm, v: Value) -> Result<Vec<u16>, Value> {
    if v.is_string() {
        let ptr = v.as_ptr().unwrap();
        let (raw, is_two_byte, utf16_len, _) =
            unsafe { crate::string::string_parts(&vm.heap, ptr) };
        let len = utf16_len as usize;
        let mut out = Vec::with_capacity(len);
        if is_two_byte {
            for i in 0..len {
                out.push(u16::from_le_bytes([raw[i * 2], raw[i * 2 + 1]]));
            }
        } else {
            for &b in raw {
                out.push(b as u16);
            }
        }
        return Ok(out);
    }
    let s = to_string_val(vm, v)?;
    Ok(s.encode_utf16().collect())
}

/// ES2024 §22.1.2.2 `String.fromCodePoint(...codePoints)` with fallible `ToNumber`.
pub fn builtin_string_from_code_point(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_args = scope.root_slice(args);
    let mut units = Vec::with_capacity(args.len());
    for i in 0..scope.slice_len(h_args) {
        let v = scope.slice_get(h_args, i);
        let n = to_number(scope.vm(), v)?;
        if !n.is_finite() || n.fract() != 0.0 || !(0.0..=0x10_FFFF as f64).contains(&n) {
            return Err(scope.vm().make_range_error("Invalid code point"));
        }
        let cp = n as u32;
        if cp <= 0xFFFF {
            units.push(cp as u16);
        } else {
            let v = cp - 0x10000;
            units.push((0xD800 + (v >> 10)) as u16);
            units.push((0xDC00 + (v & 0x3FF)) as u16);
        }
    }
    let sp = alloc_utf16_units(scope.vm(), &units)?;
    Ok(Value::from_string(sp))
}

/// ES2024 §22.1.3.9 `String.prototype.indexOf(searchString [, position])`.
pub fn builtin_string_index_of(
    vm: &mut Vm,
    this_val: Value,
    arg0: Value,
    arg1: Value,
) -> Result<Value, Value> {
    require_coercible_str(vm, this_val, "indexOf")?;
    // Fast path: both strings and numeric/undefined position
    if this_val.is_string() && arg0.is_string() && (arg1.is_undefined() || arg1.is_number()) {
        let from = if arg1.is_undefined() {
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
        let idx = unsafe {
            crate::string::heap_string_index_of(
                &vm.heap,
                this_val.as_ptr().unwrap(),
                arg0.as_ptr().unwrap(),
                from,
            )
        };
        return Ok(Value::from_f64(idx.map(|i| i as f64).unwrap_or(-1.0)));
    }
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_a0 = scope.root(arg0);
    let h_a1 = scope.root(arg1);
    let tv = scope.get(h_this);
    let su = value_to_utf16_units(scope.vm(), tv)?;
    let a0 = scope.get(h_a0);
    let nu = value_to_utf16_units(scope.vm(), a0)?;
    let a1 = scope.get(h_a1);
    let pos_f = to_integer_or_inf(scope.vm(), a1)?;
    let from = if pos_f <= 0.0 {
        0usize
    } else if pos_f >= su.len() as f64 {
        su.len()
    } else {
        pos_f as usize
    };
    let idx = crate::string::find_u16_index_of(&su, &nu, from);
    Ok(Value::from_f64(idx.map(|i| i as f64).unwrap_or(-1.0)))
}

/// ES2024 §22.1.3.8 `String.prototype.includes(searchString [, position])`.
pub fn builtin_string_includes(
    vm: &mut Vm,
    this_val: Value,
    arg0: Value,
    arg1: Value,
) -> Result<Value, Value> {
    require_coercible_str(vm, this_val, "includes")?;
    if this_val.is_string() && arg0.is_string() && (arg1.is_undefined() || arg1.is_number()) {
        let from = if arg1.is_undefined() {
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
        let hit = unsafe {
            crate::string::heap_string_index_of(
                &vm.heap,
                this_val.as_ptr().unwrap(),
                arg0.as_ptr().unwrap(),
                from,
            )
        }
        .is_some();
        return Ok(Value::from_bool(hit));
    }
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_a0 = scope.root(arg0);
    let h_a1 = scope.root(arg1);
    let tv = scope.get(h_this);
    let su = value_to_utf16_units(scope.vm(), tv)?;
    let a0 = scope.get(h_a0);
    if is_regexp_es2024(scope.vm(), a0)? {
        return Err(scope
            .vm()
            .make_type_error("First argument to String.prototype.includes must not be a RegExp"));
    }
    let a0 = scope.get(h_a0);
    let nu = value_to_utf16_units(scope.vm(), a0)?;
    let a1 = scope.get(h_a1);
    let pos_f = to_integer_or_inf(scope.vm(), a1)?;
    let from = if pos_f <= 0.0 {
        0usize
    } else if pos_f >= su.len() as f64 {
        su.len()
    } else {
        pos_f as usize
    };
    Ok(Value::from_bool(
        crate::string::find_u16_index_of(&su, &nu, from).is_some(),
    ))
}

/// ES2024 §22.1.3.11 `String.prototype.lastIndexOf(searchString [, position])`.
pub fn builtin_string_last_index_of(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    require_coercible_str(vm, this_val, "lastIndexOf")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_a0 = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_a1 = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let tv = scope.get(h_this);
    let su = value_to_utf16_units(scope.vm(), tv)?;
    let a0 = scope.get(h_a0);
    let nu = value_to_utf16_units(scope.vm(), a0)?;
    let a1 = scope.get(h_a1);
    let max_start = if a1.is_undefined() {
        su.len()
    } else {
        let num = to_number(scope.vm(), a1)?;
        if num.is_nan() {
            su.len()
        } else {
            let p = num.trunc();
            if p <= 0.0 {
                0
            } else if p >= su.len() as f64 {
                su.len()
            } else {
                p as usize
            }
        }
    };
    if nu.len() > su.len() {
        return Ok(Value::from_f64(-1.0));
    }
    let start = max_start.min(su.len() - nu.len());
    for i in (0..=start).rev() {
        if su[i..i + nu.len()] == nu[..] {
            return Ok(Value::from_f64(i as f64));
        }
    }
    Ok(Value::from_f64(-1.0))
}

/// ES2024 §22.1.3.17 `String.prototype.repeat(count)`.
pub fn builtin_string_repeat(vm: &mut Vm, this_val: Value, arg0: Value) -> Result<Value, Value> {
    require_coercible_str(vm, this_val, "repeat")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_a0 = scope.root(arg0);
    let tv = scope.get(h_this);
    let su = value_to_utf16_units(scope.vm(), tv)?;
    let a0 = scope.get(h_a0);
    let n = to_integer_or_inf(scope.vm(), a0)?;
    if n < 0.0 || n.is_infinite() {
        return Err(scope.vm().make_range_error("Invalid count value"));
    }
    let count = n as usize;
    if count == 0 || su.is_empty() {
        let p = scope
            .vm()
            .get_empty_str()
            .map_err(|_| scope.vm().make_range_error("oom"))?;
        return Ok(Value::from_string(p));
    }
    let total = su
        .len()
        .checked_mul(count)
        .filter(|&t| t <= 16 * 1024 * 1024)
        .ok_or_else(|| scope.vm().make_range_error("Invalid string length"))?;
    let mut out = Vec::with_capacity(total);
    for _ in 0..count {
        out.extend_from_slice(&su);
    }
    let sp = alloc_utf16_units(scope.vm(), &out)?;
    Ok(Value::from_string(sp))
}

/// ES2024 §22.1.3.15/16 `String.prototype.padStart` / `padEnd` (UTF-16 code unit length).
pub fn builtin_string_pad(
    vm: &mut Vm,
    is_start: bool,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    require_coercible_str(vm, this_val, if is_start { "padStart" } else { "padEnd" })?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_len = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_fill = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let tv = scope.get(h_this);
    let su = value_to_utf16_units(scope.vm(), tv)?;
    let len_arg = scope.get(h_len);
    let max_f = to_integer_or_inf(scope.vm(), len_arg)?;
    let target_len = if max_f <= 0.0 {
        0usize
    } else if max_f >= (crate::array_generic::MAX_SAFE_INT as f64) {
        crate::array_generic::MAX_SAFE_INT as usize
    } else {
        max_f as usize
    };
    let fill_arg = scope.get(h_fill);
    let fill_u: Vec<u16> = if fill_arg.is_undefined() {
        vec![b' ' as u16]
    } else {
        value_to_utf16_units(scope.vm(), fill_arg)?
    };
    if target_len <= su.len() || fill_u.is_empty() {
        let sp = alloc_utf16_units(scope.vm(), &su)?;
        return Ok(Value::from_string(sp));
    }
    let need = target_len - su.len();
    if target_len > 16 * 1024 * 1024 {
        return Err(scope.vm().make_range_error("Invalid string length"));
    }
    let mut out = Vec::with_capacity(target_len);
    if is_start {
        for i in 0..need {
            out.push(fill_u[i % fill_u.len()]);
        }
        out.extend_from_slice(&su);
    } else {
        out.extend_from_slice(&su);
        for i in 0..need {
            out.push(fill_u[i % fill_u.len()]);
        }
    }
    let sp = alloc_utf16_units(scope.vm(), &out)?;
    Ok(Value::from_string(sp))
}

/// ES2024 `trimStart` (`dir = 1`) / `trimEnd` (`dir = 2`) using exact ES2024 whitespace.
pub fn builtin_string_trim_end_or_start(
    vm: &mut Vm,
    is_start: bool,
    this_val: Value,
) -> Result<Value, Value> {
    require_coercible_str(vm, this_val, if is_start { "trimStart" } else { "trimEnd" })?;
    let s = to_string_val(vm, this_val)?;
    let trimmed = if is_start {
        s.trim_start_matches(is_js_ws)
    } else {
        s.trim_end_matches(is_js_ws)
    };
    let p = vm
        .alloc_str(trimmed)
        .map_err(|_| vm.make_range_error("oom"))?;
    Ok(Value::from_string(p))
}

/// ES2024 §22.1.3.1 `String.prototype.at(index)`.
pub fn builtin_string_at(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    require_coercible_str(vm, this_val, "at")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_a0 = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let tv = scope.get(h_this);
    let su = value_to_utf16_units(scope.vm(), tv)?;
    let a0 = scope.get(h_a0);
    let rel = to_integer_or_inf(scope.vm(), a0)?;
    let k = if rel >= 0.0 {
        rel
    } else {
        (su.len() as f64) + rel
    };
    if k < 0.0 || k >= su.len() as f64 {
        return Ok(Value::UNDEFINED);
    }
    let sp = alloc_utf16_units(scope.vm(), &[su[k as usize]])?;
    Ok(Value::from_string(sp))
}

/// ES2024 §22.1.3.5 `String.prototype.concat(...args)`.
pub fn builtin_string_concat(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    require_coercible_str(vm, this_val, "concat")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_args = scope.root_slice(args);
    let tv = scope.get(h_this);
    let mut out = value_to_utf16_units(scope.vm(), tv)?;
    for i in 0..scope.slice_len(h_args) {
        let a = scope.slice_get(h_args, i);
        let u = value_to_utf16_units(scope.vm(), a)?;
        out.extend_from_slice(&u);
    }
    let sp = alloc_utf16_units(scope.vm(), &out)?;
    Ok(Value::from_string(sp))
}

/// ES2024 §22.1.3.4 `String.prototype.codePointAt(pos)`.
pub fn builtin_string_code_point_at(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    require_coercible_str(vm, this_val, "codePointAt")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_a0 = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let tv = scope.get(h_this);
    let su = value_to_utf16_units(scope.vm(), tv)?;
    let a0 = scope.get(h_a0);
    let pos_f = to_integer_or_inf(scope.vm(), a0)?;
    if pos_f < 0.0 || pos_f >= su.len() as f64 {
        return Ok(Value::UNDEFINED);
    }
    let idx = pos_f as usize;
    let first = su[idx];
    if (0xD800..=0xDBFF).contains(&first)
        && idx + 1 < su.len()
        && (0xDC00..=0xDFFF).contains(&su[idx + 1])
    {
        let second = su[idx + 1];
        let cp = ((first as u32 - 0xD800) << 10) + (second as u32 - 0xDC00) + 0x10000;
        return Ok(Value::from_f64(cp as f64));
    }
    Ok(Value::from_f64(first as f64))
}

/// Apply ES2024 `GetSubstitution` for string-search `replace`/`replaceAll` (no captures).
fn get_string_substitution(matched: &[u16], full: &[u16], pos: usize, repl: &[u16]) -> Vec<u16> {
    let mut out = Vec::with_capacity(repl.len());
    let mut i = 0;
    while i < repl.len() {
        if repl[i] == b'$' as u16 && i + 1 < repl.len() {
            match repl[i + 1] {
                x if x == b'$' as u16 => {
                    out.push(b'$' as u16);
                    i += 2;
                    continue;
                }
                x if x == b'&' as u16 => {
                    out.extend_from_slice(matched);
                    i += 2;
                    continue;
                }
                x if x == b'`' as u16 => {
                    out.extend_from_slice(&full[..pos]);
                    i += 2;
                    continue;
                }
                x if x == b'\'' as u16 => {
                    let tail = (pos + matched.len()).min(full.len());
                    out.extend_from_slice(&full[tail..]);
                    i += 2;
                    continue;
                }
                _ => {}
            }
        }
        out.push(repl[i]);
        i += 1;
    }
    out
}

/// ES2024 §22.1.3.18 `String.prototype.replace(searchValue, replaceValue)`.
pub fn builtin_string_replace(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    require_coercible_str(vm, this_val, "replace")?;
    let search = args.first().copied().unwrap_or(Value::UNDEFINED);
    let repl = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_search = scope.root(search);
    let h_repl = scope.root(repl);

    // Step 2: If searchValue is an Object, dispatch Symbol.replace.
    if search.is_object() {
        let a_sym = scope.vm().roots.atoms.intern_symbol(SYM_REPLACE);
        let replacer = get_prop_result(scope.vm(), search, a_sym, None)?;
        if !replacer.is_undefined() && !replacer.is_null() {
            if !crate::proxy::is_callable(scope.vm_ref(), replacer) {
                return Err(scope.vm().make_type_error("Symbol.replace is not callable"));
            }
            let s_live = scope.get(h_search);
            let t_live = scope.get(h_this);
            let r_live = scope.get(h_repl);
            if !scope.vm_ref().has_profiler()
                && scope.vm_ref().state.fuel_remaining_u64 == u64::MAX
                && let Some(rp) = replacer.as_ptr()
                && replacer.is_object()
            {
                let rh = unsafe { *(scope.vm_ref().heap.ptr_to_raw(rp) as *const ibex_heap::CellHeader) };
                if rh.kind() == Some(ibex_heap::CellKind::NativeFn)
                    && rh.extra == crate::builtins::BuiltinId::RegExpSymbolReplace as u32
                {
                    return crate::regexp_es2024::builtin_regexp_symbol_replace(
                        scope.vm(),
                        s_live,
                        t_live,
                        r_live,
                    );
                }
            }
            return scope.vm().call_value(replacer, s_live, &[t_live, r_live]);
        }
        let s_live = scope.get(h_search);
        if crate::regexp_js::is_regexp(scope.vm_ref(), s_live) {
            let t_live = scope.get(h_this);
            let r_live = scope.get(h_repl);
            return crate::regexp_js::string_replace_regexp(
                scope.vm(),
                t_live,
                s_live,
                r_live,
                false,
            );
        }
    }

    let tv = scope.get(h_this);
    let su = value_to_utf16_units(scope.vm(), tv)?;
    let sv = scope.get(h_search);
    let pat_u = value_to_utf16_units(scope.vm(), sv)?;
    let rv = scope.get(h_repl);
    let fn_repl = crate::proxy::is_callable(scope.vm_ref(), rv);
    let rep_u = if fn_repl {
        Vec::new()
    } else {
        value_to_utf16_units(scope.vm(), rv)?
    };
    let Some(pos) = crate::string::find_u16_index_of(&su, &pat_u, 0) else {
        let sp = alloc_utf16_units(scope.vm(), &su)?;
        return Ok(Value::from_string(sp));
    };
    let replacement = if fn_repl {
        let matched_sp = alloc_utf16_units(scope.vm(), &pat_u)?;
        let h_m = scope.root(Value::from_string(matched_sp));
        let full_sp = alloc_utf16_units(scope.vm(), &su)?;
        let m_v = scope.get(h_m);
        let r_fn = scope.get(h_repl);
        let res = scope.vm().call_value(
            r_fn,
            Value::UNDEFINED,
            &[
                m_v,
                Value::from_f64(pos as f64),
                Value::from_string(full_sp),
            ],
        )?;
        value_to_utf16_units(scope.vm(), res)?
    } else {
        get_string_substitution(&pat_u, &su, pos, &rep_u)
    };
    let mut out = Vec::with_capacity(su.len() - pat_u.len() + replacement.len());
    out.extend_from_slice(&su[..pos]);
    out.extend_from_slice(&replacement);
    out.extend_from_slice(&su[pos + pat_u.len()..]);
    let sp = alloc_utf16_units(scope.vm(), &out)?;
    Ok(Value::from_string(sp))
}

/// ES2024 §22.1.3.19 `String.prototype.replaceAll(searchValue, replaceValue)`.
pub fn builtin_string_replace_all(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    require_coercible_str(vm, this_val, "replaceAll")?;
    let search = args.first().copied().unwrap_or(Value::UNDEFINED);
    let repl = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_search = scope.root(search);
    let h_repl = scope.root(repl);

    if search.is_object() {
        let is_re = is_regexp_es2024(scope.vm(), search)?;
        if is_re {
            let s_live = scope.get(h_search);
            let a_flags = scope.vm().roots.atoms.intern("flags");
            let flags_v = get_prop_result(scope.vm(), s_live, a_flags, None)?;
            if flags_v.is_null() || flags_v.is_undefined() {
                return Err(scope.vm().make_type_error(
                    "String.prototype.replaceAll called with a non-global RegExp",
                ));
            }
            let flags_s = to_string_val(scope.vm(), flags_v)?;
            if !flags_s.contains('g') {
                return Err(scope.vm().make_type_error(
                    "String.prototype.replaceAll called with a non-global RegExp",
                ));
            }
        }
        let s_live = scope.get(h_search);
        let a_sym = scope.vm().roots.atoms.intern_symbol(SYM_REPLACE);
        let replacer = get_prop_result(scope.vm(), s_live, a_sym, None)?;
        if !replacer.is_undefined() && !replacer.is_null() {
            if !crate::proxy::is_callable(scope.vm_ref(), replacer) {
                return Err(scope.vm().make_type_error("Symbol.replace is not callable"));
            }
            let s_live = scope.get(h_search);
            let t_live = scope.get(h_this);
            let r_live = scope.get(h_repl);
            if !scope.vm_ref().has_profiler()
                && scope.vm_ref().state.fuel_remaining_u64 == u64::MAX
                && let Some(rp) = replacer.as_ptr()
                && replacer.is_object()
            {
                let rh = unsafe { *(scope.vm_ref().heap.ptr_to_raw(rp) as *const ibex_heap::CellHeader) };
                if rh.kind() == Some(ibex_heap::CellKind::NativeFn)
                    && rh.extra == crate::builtins::BuiltinId::RegExpSymbolReplace as u32
                {
                    return crate::regexp_es2024::builtin_regexp_symbol_replace(
                        scope.vm(),
                        s_live,
                        t_live,
                        r_live,
                    );
                }
            }
            return scope.vm().call_value(replacer, s_live, &[t_live, r_live]);
        }
        let s_live = scope.get(h_search);
        if crate::regexp_js::is_regexp(scope.vm_ref(), s_live) {
            let t_live = scope.get(h_this);
            let r_live = scope.get(h_repl);
            return crate::regexp_js::string_replace_regexp(
                scope.vm(),
                t_live,
                s_live,
                r_live,
                true,
            );
        }
    }

    let tv = scope.get(h_this);
    let su = value_to_utf16_units(scope.vm(), tv)?;
    let sv = scope.get(h_search);
    let pat_u = value_to_utf16_units(scope.vm(), sv)?;
    let rv = scope.get(h_repl);
    let fn_repl = crate::proxy::is_callable(scope.vm_ref(), rv);
    let rep_u = if fn_repl {
        Vec::new()
    } else {
        value_to_utf16_units(scope.vm(), rv)?
    };
    let mut positions = Vec::new();
    let advance = pat_u.len().max(1);
    let mut cur = 0usize;
    while cur <= su.len() {
        let Some(p) = crate::string::find_u16_index_of(&su, &pat_u, cur) else {
            break;
        };
        positions.push(p);
        if pat_u.is_empty() && p == su.len() {
            break;
        }
        cur = p + advance;
    }
    if positions.is_empty() {
        let sp = alloc_utf16_units(scope.vm(), &su)?;
        return Ok(Value::from_string(sp));
    }
    let full_v = if fn_repl {
        let sp = alloc_utf16_units(scope.vm(), &su)?;
        Some(scope.root(Value::from_string(sp)))
    } else {
        None
    };
    let matched_v = if fn_repl {
        let sp = alloc_utf16_units(scope.vm(), &pat_u)?;
        Some(scope.root(Value::from_string(sp)))
    } else {
        None
    };
    let mut out = Vec::with_capacity(su.len());
    let mut end_of_last = 0usize;
    for pos in positions {
        out.extend_from_slice(&su[end_of_last..pos]);
        let replacement = if fn_repl {
            let r_fn = scope.get(h_repl);
            let mv = scope.get(matched_v.unwrap());
            let fv = scope.get(full_v.unwrap());
            let res = scope.vm().call_value(
                r_fn,
                Value::UNDEFINED,
                &[mv, Value::from_f64(pos as f64), fv],
            )?;
            value_to_utf16_units(scope.vm(), res)?
        } else {
            get_string_substitution(&pat_u, &su, pos, &rep_u)
        };
        out.extend_from_slice(&replacement);
        end_of_last = pos + pat_u.len();
    }
    out.extend_from_slice(&su[end_of_last..]);
    let sp = alloc_utf16_units(scope.vm(), &out)?;
    Ok(Value::from_string(sp))
}

/// ES2024 §22.1.3.32 `String.prototype[Symbol.iterator]()`.
pub fn builtin_string_iterator(vm: &mut Vm, this_val: Value) -> Result<Value, Value> {
    require_coercible_str(vm, this_val, "[Symbol.iterator]")?;
    let sp = if this_val.is_string() {
        this_val
    } else {
        let s = to_string_val(vm, this_val)?;
        Value::from_string(vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?)
    };
    crate::iter_ops::make_iterator_obj(vm, crate::vm::IterKind::StringChars, sp)
        .map_err(|_| vm.make_range_error("Out of memory"))
}
