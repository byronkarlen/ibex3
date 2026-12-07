//! ECMAScript primitive coercion (`ToPrimitive`, `ToNumber`, `ToNumeric`, `ToString`),
//! BigInt/Number arithmetic dispatch, relational comparisons, and abstract equality (`==`).

use crate::bigint::{BigIntVal, alloc_bigint, read_bigint};
use crate::collections::SYM_TO_PRIMITIVE;
use crate::object::{get_prop_result, js_strict_eq, to_int32};
use crate::proxy::is_callable;
use crate::string::{heap_string_to_rust, heap_strings_cmp, js_str_to_f64};
use crate::vm::Vm;
use ibex_value::Value;
use std::cmp::Ordering;

pub const BINOP_ADD_N: u32 = 0;
pub const BINOP_SUB: u32 = 1;
pub const BINOP_MUL: u32 = 2;
pub const BINOP_DIV: u32 = 3;
pub const BINOP_MOD: u32 = 4;
pub const BINOP_BIT_AND: u32 = 5;
pub const BINOP_BIT_OR: u32 = 6;
pub const BINOP_BIT_XOR: u32 = 7;
pub const BINOP_SHL: u32 = 8;
pub const BINOP_SHR: u32 = 9;
pub const BINOP_USHR: u32 = 10;

pub const UNOP_NEG: u32 = 0;
pub const UNOP_BIT_NOT: u32 = 1;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum PrimHint {
    Default,
    Number,
    String,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum RelOp {
    Lt,
    Le,
    Gt,
    Ge,
}

pub enum NumericVal {
    Number(f64),
    BigInt(BigIntVal),
}

/// ECMA-262 `ToPrimitive(input, preferredType)`.
pub fn to_primitive(vm: &mut Vm, val: Value, hint: PrimHint) -> Result<Value, Value> {
    if !val.is_object() {
        return Ok(val);
    }
    let saved = vm.push_root(val);
    let sym_atom = vm.roots.atoms.intern_symbol(SYM_TO_PRIMITIVE);
    let exotic = match get_prop_result(vm, vm.root_at(saved), sym_atom, None) {
        Ok(v) => v,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    if !exotic.is_undefined() && !exotic.is_null() {
        if !is_callable(vm, exotic) {
            vm.pop_roots(saved);
            return Err(vm.make_type_error("@@toPrimitive is not a function"));
        }
        let ex_root = vm.push_root(exotic);
        let hint_str = match hint {
            PrimHint::Default => "default",
            PrimHint::Number => "number",
            PrimHint::String => "string",
        };
        let hint_ptr = match vm.alloc_str(hint_str) {
            Ok(p) => p,
            Err(_) => {
                vm.pop_roots(saved);
                return Err(vm.make_range_error("Out of memory"));
            }
        };
        let res = vm.call_value(
            vm.root_at(ex_root),
            vm.root_at(saved),
            &[Value::from_string(hint_ptr)],
        );
        vm.pop_roots(saved);
        let res = res?;
        if !res.is_object() {
            return Ok(res);
        }
        return Err(vm.make_type_error("Cannot convert object to primitive value"));
    }

    // OrdinaryToPrimitive: Default behaves like Number (Date uses String only if custom @@toPrimitive).
    let order = match hint {
        PrimHint::String => [vm.wk.to_string, vm.wk.value_of],
        PrimHint::Default | PrimHint::Number => [vm.wk.value_of, vm.wk.to_string],
    };
    for method_atom in order {
        let method = match get_prop_result(vm, vm.root_at(saved), method_atom, None) {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        if is_callable(vm, method) {
            let res = match vm.call_value(method, vm.root_at(saved), &[]) {
                Ok(v) => v,
                Err(e) => {
                    vm.pop_roots(saved);
                    return Err(e);
                }
            };
            if !res.is_object() {
                vm.pop_roots(saved);
                return Ok(res);
            }
        }
    }
    vm.pop_roots(saved);
    Err(vm.make_type_error("Cannot convert object to primitive value"))
}

/// ECMA-262 `ToNumber(argument)`.
pub fn to_number(vm: &mut Vm, val: Value) -> Result<f64, Value> {
    if let Some(n) = val.as_f64() {
        return Ok(n);
    }
    if val.is_undefined() {
        return Ok(f64::NAN);
    }
    if val.is_null() {
        return Ok(0.0);
    }
    if let Some(b) = val.as_bool() {
        return Ok(if b { 1.0 } else { 0.0 });
    }
    if val.is_string() {
        let s = unsafe { heap_string_to_rust(&vm.heap, val.as_ptr().unwrap()) };
        return Ok(js_str_to_f64(&s));
    }
    if val.is_symbol() {
        return Err(vm.make_type_error("Cannot convert a Symbol value to a number"));
    }
    if val.is_bigint() {
        return Err(vm.make_type_error("Cannot convert a BigInt value to a number"));
    }
    if val.is_object() {
        let prim = to_primitive(vm, val, PrimHint::Number)?;
        return to_number(vm, prim);
    }
    Ok(f64::NAN)
}

/// ECMA-262 `ToNumeric(value)`.
pub fn to_numeric(vm: &mut Vm, val: Value) -> Result<NumericVal, Value> {
    let prim = to_primitive(vm, val, PrimHint::Number)?;
    if prim.is_bigint() {
        Ok(NumericVal::BigInt(read_bigint(vm, prim.as_ptr().unwrap())))
    } else {
        Ok(NumericVal::Number(to_number(vm, prim)?))
    }
}

/// ECMA-262 `ToString(argument)`.
pub fn to_string_val(vm: &mut Vm, val: Value) -> Result<String, Value> {
    if val.is_symbol() {
        return Err(vm.make_type_error("Cannot convert a Symbol value to a string"));
    }
    if val.is_object() {
        let prim = to_primitive(vm, val, PrimHint::String)?;
        return to_string_val(vm, prim);
    }
    Ok(vm.format_value(val))
}

/// ECMA-262 `StringToBigInt(str)` (rejects numeric separators `_` and signed radix prefixes).
pub fn parse_js_string_to_bigint(raw: &str) -> Option<BigIntVal> {
    let s = raw.trim_matches(|c: char| c.is_whitespace() || c == '\u{FEFF}');
    if s.is_empty() {
        return Some(BigIntVal::zero());
    }
    if s.contains('_') {
        return None;
    }
    if let Some(rest) = s.strip_prefix('-').or_else(|| s.strip_prefix('+'))
        && (rest.starts_with("0x")
            || rest.starts_with("0X")
            || rest.starts_with("0o")
            || rest.starts_with("0O")
            || rest.starts_with("0b")
            || rest.starts_with("0B"))
    {
        return None;
    }
    BigIntVal::parse_str(s).ok()
}

/// ECMA-262 `ApplyStringOrNumericBinaryOperator(lval, '+', rval)`.
pub fn js_add(vm: &mut Vm, a: Value, b: Value) -> Result<Value, Value> {
    if a.is_string() && b.is_string() {
        return crate::string_ops::string_concat_values(vm, a, b)
            .map_err(|_| vm.make_range_error("Out of memory"));
    }
    let saved = vm.push_root(a);
    vm.push_root(b);
    let pa = match to_primitive(vm, vm.root_at(saved), PrimHint::Default) {
        Ok(v) => v,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    let pa_root = vm.push_root(pa);
    let pb = match to_primitive(vm, vm.root_at(saved + 1), PrimHint::Default) {
        Ok(v) => v,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    let pb_root = vm.push_root(pb);
    let pa_live = vm.root_at(pa_root);
    let pb_live = vm.root_at(pb_root);

    if pa_live.is_string() || pb_live.is_string() {
        if pa_live.is_string() && pb_live.is_string() {
            vm.pop_roots(saved);
            return crate::string_ops::string_concat_values(vm, pa_live, pb_live)
                .map_err(|_| vm.make_range_error("Out of memory"));
        }
        if let Some(res) = try_concat_str_i32_fast(vm, pa_live, pb_live) {
            vm.pop_roots(saved);
            return res.map_err(|_| vm.make_range_error("Out of memory"));
        }
        let sa = match to_string_val(vm, pa_live) {
            Ok(s) => s,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        let sb = match to_string_val(vm, vm.root_at(pb_root)) {
            Ok(s) => s,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        vm.pop_roots(saved);
        let mut combined = String::with_capacity(sa.len() + sb.len());
        combined.push_str(&sa);
        combined.push_str(&sb);
        let ptr = vm
            .alloc_str(&combined)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        return Ok(Value::from_string(ptr));
    }

    let na = match to_numeric(vm, pa_live) {
        Ok(v) => v,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    let nb = match to_numeric(vm, vm.root_at(pb_root)) {
        Ok(v) => v,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    vm.pop_roots(saved);
    match (na, nb) {
        (NumericVal::Number(x), NumericVal::Number(y)) => Ok(Value::from_f64(x + y)),
        (NumericVal::BigInt(x), NumericVal::BigInt(y)) => {
            alloc_bigint(vm, &x.add(&y)).map_err(|_| vm.make_range_error("Out of memory"))
        }
        _ => Err(vm.make_type_error("Cannot mix BigInt and other types, use explicit conversions")),
    }
}

/// Dispatch all numeric binary operators (`-`, `*`, `/`, `%`, `&`, `|`, `^`, `<<`, `>>`, `>>>`, `AddN`)
/// with full `ToNumeric` (`ToPrimitive`) and BigInt semantics.
pub fn js_num_binop(vm: &mut Vm, op: u32, a: Value, b: Value) -> Result<Value, Value> {
    let saved = vm.push_root(a);
    vm.push_root(b);
    let na = match to_numeric(vm, vm.root_at(saved)) {
        Ok(v) => v,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    let nb = match to_numeric(vm, vm.root_at(saved + 1)) {
        Ok(v) => v,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    vm.pop_roots(saved);

    match (na, nb) {
        (NumericVal::Number(x), NumericVal::Number(y)) => {
            let res = match op {
                BINOP_ADD_N => x + y,
                BINOP_SUB => x - y,
                BINOP_MUL => x * y,
                BINOP_DIV => x / y,
                BINOP_MOD => x % y,
                BINOP_BIT_AND => (to_int32(x) & to_int32(y)) as f64,
                BINOP_BIT_OR => (to_int32(x) | to_int32(y)) as f64,
                BINOP_BIT_XOR => (to_int32(x) ^ to_int32(y)) as f64,
                BINOP_SHL => ((to_int32(x) as u32) << ((to_int32(y) as u32) & 31)) as i32 as f64,
                BINOP_SHR => (to_int32(x) >> ((to_int32(y) as u32) & 31)) as f64,
                BINOP_USHR => ((to_int32(x) as u32) >> ((to_int32(y) as u32) & 31)) as f64,
                _ => f64::NAN,
            };
            Ok(Value::from_f64(res))
        }
        (NumericVal::BigInt(x), NumericVal::BigInt(y)) => {
            let bi = match op {
                BINOP_ADD_N => x.add(&y),
                BINOP_SUB => x.sub(&y),
                BINOP_MUL => x.mul(&y),
                BINOP_DIV => x.div_rem(&y).map_err(|e| vm.make_range_error(e))?.0,
                BINOP_MOD => x.div_rem(&y).map_err(|e| vm.make_range_error(e))?.1,
                BINOP_BIT_AND => x.bit_and(&y),
                BINOP_BIT_OR => x.bit_or(&y),
                BINOP_BIT_XOR => x.bit_xor(&y),
                BINOP_SHL => x.shl_bigint(&y).map_err(|e| vm.make_range_error(e))?,
                BINOP_SHR => x.shr_bigint(&y).map_err(|e| vm.make_range_error(e))?,
                BINOP_USHR => {
                    return Err(
                        vm.make_type_error("BigInts have no unsigned right shift, use >> instead")
                    );
                }
                _ => return Err(vm.make_type_error("Unsupported BigInt operator")),
            };
            alloc_bigint(vm, &bi).map_err(|_| vm.make_range_error("Out of memory"))
        }
        _ => Err(vm.make_type_error("Cannot mix BigInt and other types, use explicit conversions")),
    }
}

/// Dispatch unary `-` and `~` with full `ToNumeric` (`ToPrimitive`) and BigInt semantics.
pub fn js_num_unop(vm: &mut Vm, op: u32, a: Value) -> Result<Value, Value> {
    match to_numeric(vm, a)? {
        NumericVal::Number(x) => Ok(Value::from_f64(match op {
            UNOP_NEG => -x,
            UNOP_BIT_NOT => (!to_int32(x)) as f64,
            _ => f64::NAN,
        })),
        NumericVal::BigInt(x) => {
            let bi = match op {
                UNOP_NEG => x.negate(),
                UNOP_BIT_NOT => x.bit_not(),
                _ => return Err(vm.make_type_error("Unsupported BigInt operator")),
            };
            alloc_bigint(vm, &bi).map_err(|_| vm.make_range_error("Out of memory"))
        }
    }
}

#[inline]
fn apply_rel_ord(ord: Option<Ordering>, op: RelOp) -> bool {
    matches!(
        (ord, op),
        (Some(Ordering::Less), RelOp::Lt | RelOp::Le)
            | (Some(Ordering::Equal), RelOp::Le | RelOp::Ge)
            | (Some(Ordering::Greater), RelOp::Gt | RelOp::Ge)
    )
}

/// ECMA-262 relational comparisons (`<`, `<=`, `>`, `>=`) with left-to-right `ToPrimitive(Number)`,
/// exact mixed `BigInt`/Number comparison around `2^53`, and `BigInt`/String parsing.
pub fn js_relational_cmp(vm: &mut Vm, a: Value, b: Value, op: RelOp) -> Result<bool, Value> {
    let saved = vm.push_root(a);
    vm.push_root(b);
    let pa = match to_primitive(vm, vm.root_at(saved), PrimHint::Number) {
        Ok(v) => v,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    let pa_root = vm.push_root(pa);
    let pb = match to_primitive(vm, vm.root_at(saved + 1), PrimHint::Number) {
        Ok(v) => v,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    let pb_root = vm.push_root(pb);
    let pa_live = vm.root_at(pa_root);
    let pb_live = vm.root_at(pb_root);

    if pa_live.is_string() && pb_live.is_string() {
        let ord = unsafe {
            heap_strings_cmp(
                &vm.heap,
                pa_live.as_ptr().unwrap(),
                pb_live.as_ptr().unwrap(),
            )
        };
        vm.pop_roots(saved);
        return Ok(apply_rel_ord(Some(ord), op));
    }
    if pa_live.is_bigint() && pb_live.is_string() {
        let ba = read_bigint(vm, pa_live.as_ptr().unwrap());
        let sb = unsafe { heap_string_to_rust(&vm.heap, pb_live.as_ptr().unwrap()) };
        vm.pop_roots(saved);
        return Ok(parse_js_string_to_bigint(&sb).is_some_and(|bb| apply_rel_ord(Some(ba.cmp(&bb)), op)));
    }
    if pa_live.is_string() && pb_live.is_bigint() {
        let sa = unsafe { heap_string_to_rust(&vm.heap, pa_live.as_ptr().unwrap()) };
        let bb = read_bigint(vm, pb_live.as_ptr().unwrap());
        vm.pop_roots(saved);
        return Ok(parse_js_string_to_bigint(&sa).is_some_and(|ba| apply_rel_ord(Some(ba.cmp(&bb)), op)));
    }

    let na = match to_numeric(vm, pa_live) {
        Ok(v) => v,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    let nb = match to_numeric(vm, vm.root_at(pb_root)) {
        Ok(v) => v,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    vm.pop_roots(saved);

    Ok(match (na, nb) {
        (NumericVal::Number(x), NumericVal::Number(y)) => match op {
            RelOp::Lt => x < y,
            RelOp::Le => x <= y,
            RelOp::Gt => x > y,
            RelOp::Ge => x >= y,
        },
        (NumericVal::BigInt(x), NumericVal::BigInt(y)) => apply_rel_ord(Some(x.cmp(&y)), op),
        (NumericVal::BigInt(x), NumericVal::Number(y)) => apply_rel_ord(x.cmp_f64(y), op),
        (NumericVal::Number(x), NumericVal::BigInt(y)) => {
            apply_rel_ord(y.cmp_f64(x).map(Ordering::reverse), op)
        }
    })
}

/// ECMA-262 `IsLooselyEqual(x, y)` with `ToPrimitive`, exact mixed `BigInt`/Number, and `BigInt`/String.
pub fn js_abstract_eq_eval(vm: &mut Vm, mut a: Value, mut b: Value) -> Result<bool, Value> {
    for _ in 0..8 {
        if (a.is_null() && b.is_undefined()) || (a.is_undefined() && b.is_null()) {
            return Ok(true);
        }
        if a.is_number() && b.is_number() {
            return Ok(a.as_f64_unchecked() == b.as_f64_unchecked());
        }
        if a.is_string() && b.is_string() {
            return Ok(js_strict_eq(vm, a, b));
        }
        if a.is_bigint() && b.is_bigint() {
            return Ok(js_strict_eq(vm, a, b));
        }
        if a.is_bool() && b.is_bool() {
            return Ok(a.raw() == b.raw());
        }
        if a.is_symbol() && b.is_symbol() {
            return Ok(a.raw() == b.raw());
        }
        if a.is_object() && b.is_object() {
            return Ok(a.raw() == b.raw());
        }
        if a.raw() == b.raw() {
            return Ok(true);
        }
        if a.is_number() && b.is_string() {
            let nb = to_number(vm, b)?;
            return Ok(a.as_f64_unchecked() == nb);
        }
        if a.is_string() && b.is_number() {
            let na = to_number(vm, a)?;
            return Ok(na == b.as_f64_unchecked());
        }
        if a.is_bigint() && b.is_string() {
            let ba = read_bigint(vm, a.as_ptr().unwrap());
            let sb = unsafe { heap_string_to_rust(&vm.heap, b.as_ptr().unwrap()) };
            return Ok(parse_js_string_to_bigint(&sb).is_some_and(|bb| ba == bb));
        }
        if a.is_string() && b.is_bigint() {
            let sa = unsafe { heap_string_to_rust(&vm.heap, a.as_ptr().unwrap()) };
            let bb = read_bigint(vm, b.as_ptr().unwrap());
            return Ok(parse_js_string_to_bigint(&sa).is_some_and(|ba| ba == bb));
        }
        if let Some(ab) = a.as_bool() {
            a = Value::from_f64(if ab { 1.0 } else { 0.0 });
            continue;
        }
        if let Some(bb) = b.as_bool() {
            b = Value::from_f64(if bb { 1.0 } else { 0.0 });
            continue;
        }
        if a.is_object() && (b.is_string() || b.is_number() || b.is_bigint() || b.is_symbol()) {
            let saved = vm.push_root(b);
            let pa = to_primitive(vm, a, PrimHint::Default);
            b = vm.root_at(saved);
            vm.pop_roots(saved);
            a = pa?;
            continue;
        }
        if b.is_object() && (a.is_string() || a.is_number() || a.is_bigint() || a.is_symbol()) {
            let saved = vm.push_root(a);
            let pb = to_primitive(vm, b, PrimHint::Default);
            a = vm.root_at(saved);
            vm.pop_roots(saved);
            b = pb?;
            continue;
        }
        if a.is_bigint() && b.is_number() {
            let ba = read_bigint(vm, a.as_ptr().unwrap());
            return Ok(ba.cmp_f64(b.as_f64_unchecked()) == Some(Ordering::Equal));
        }
        if a.is_number() && b.is_bigint() {
            let bb = read_bigint(vm, b.as_ptr().unwrap());
            return Ok(bb.cmp_f64(a.as_f64_unchecked()) == Some(Ordering::Equal));
        }
        return Ok(false);
    }
    Ok(false)
}

#[inline]
fn format_i32_stack(n: i32, buf: &mut [u8; 16]) -> &[u8] {
    if n == 0 {
        buf[15] = b'0';
        return &buf[15..16];
    }
    let neg = n < 0;
    let mut u = n.unsigned_abs();
    let mut i = 16usize;
    while u > 0 {
        i -= 1;
        buf[i] = b'0' + (u % 10) as u8;
        u /= 10;
    }
    if neg {
        i -= 1;
        buf[i] = b'-';
    }
    &buf[i..16]
}

/// Zero-malloc fast path for `str + i32` and `i32 + str` when the string is 1-byte and fits inline.
fn try_concat_str_i32_fast(
    vm: &mut Vm,
    a: Value,
    b: Value,
) -> Option<Result<Value, ibex_heap::OutOfMemory>> {
    let (str_v, num_d, str_first) = if a.is_string() && b.is_number() {
        (a, b.as_f64_unchecked(), true)
    } else if a.is_number() && b.is_string() {
        (b, a.as_f64_unchecked(), false)
    } else {
        return None;
    };
    if !(num_d.is_finite()
        && num_d >= (i32::MIN as f64)
        && num_d <= (i32::MAX as f64)
        && (num_d as i32) as f64 == num_d)
    {
        return None;
    }
    let sp = str_v.as_ptr()?;
    let (s_len, tb) = unsafe {
        let (r, tb, _, _) = crate::string::string_parts(&vm.heap, sp);
        (r.len(), tb)
    };
    if tb {
        return None;
    }
    let mut nbuf = [0u8; 16];
    let nbytes = format_i32_stack(num_d as i32, &mut nbuf);
    let total = s_len.checked_add(nbytes.len())?;
    if total > ibex_heap::LARGE_PAYLOAD_THRESHOLD.saturating_sub(32) {
        return None;
    }
    let r = vm.push_root(str_v);
    let out_ptr = match vm.alloc_gc(ibex_heap::string_inline_size(total)) {
        Ok(p) => p,
        Err(e) => {
            vm.pop_roots(r);
            return Some(Err(e));
        }
    };
    let s_live = vm.root_at(r).as_ptr().unwrap();
    vm.pop_roots(r);
    unsafe {
        let (s_raw, _, _, _) = crate::string::string_parts(&vm.heap, s_live);
        let dst = vm.heap.ptr_to_raw(out_ptr);
        let cell = dst as *mut ibex_heap::StringInlineCell;
        (*cell).header = ibex_heap::CellHeader::new(ibex_heap::CellKind::StringInline, 0, 0, total as u32);
        (*cell).hash = 0;
        (*cell).byte_len = total as u32;
        let payload = dst.add(core::mem::size_of::<ibex_heap::StringInlineCell>());
        if str_first {
            core::ptr::copy_nonoverlapping(s_raw.as_ptr(), payload, s_len);
            core::ptr::copy_nonoverlapping(nbytes.as_ptr(), payload.add(s_len), nbytes.len());
        } else {
            core::ptr::copy_nonoverlapping(nbytes.as_ptr(), payload, nbytes.len());
            core::ptr::copy_nonoverlapping(s_raw.as_ptr(), payload.add(nbytes.len()), s_len);
        }
    }
    Some(Ok(Value::from_string(out_ptr)))
}
