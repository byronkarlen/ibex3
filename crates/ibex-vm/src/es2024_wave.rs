//! ES2024 Test262 burndown wave builtins: `Object.prototype.{isPrototypeOf,toLocaleString}`,
//! `Math.*` hyperbolic/fround/expm1/log1p, `Number.prototype.{toExponential,toPrecision}`,
//! spec `parseFloat`, `BigInt.{asIntN,asUintN}` & prototype methods, `Reflect.*` traps,
//! `String.{raw,prototype.isWellFormed,prototype.toWellFormed}`, `Map.groupBy`,
//! `AggregateError`, and `Symbol.prototype.{valueOf,description}`.

use crate::array::{alloc_array, array_push};
use crate::bigint::{BigIntVal, alloc_bigint, read_bigint};
use crate::builtins::BuiltinId;
use crate::coerce::{PrimHint, to_number, to_primitive, to_string_val};
use crate::collections::{collect_iterable, map_get, map_set};
use crate::descriptor::{is_object_extensible, prevent_extensions};
use crate::es2024_ops::{to_object, unbox_primitive};
use crate::object::{
    alloc_object_with_proto, get_prop_by_atom, get_prop_result, prototype_of,
    put_own_prop_unchecked, set_prototype_of,
};
use crate::proxy::is_callable;
use crate::string::{js_f64_to_string, string_parts};
use crate::vm::Vm;
use ibex_heap::{CellHeader, CellKind, ElementsKind};
use ibex_value::{HeapPtr32, Value};

pub(crate) fn dispatch_wave(
    vm: &mut Vm,
    id: BuiltinId,
    this: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let arg0 = args.first().copied().unwrap_or(Value::UNDEFINED);
    let arg1 = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let arg2 = args.get(2).copied().unwrap_or(Value::UNDEFINED);
    match id {
        BuiltinId::ObjectProtoIsPrototypeOf => builtin_is_prototype_of(vm, this, arg0),
        BuiltinId::ObjectProtoToLocaleString => {
            crate::object_es2024::builtin_object_proto_to_locale_string(vm, this)
        }
        BuiltinId::MathAcosh => Ok(Value::from_f64(to_number(vm, arg0)?.acosh())),
        BuiltinId::MathAsinh => Ok(Value::from_f64(to_number(vm, arg0)?.asinh())),
        BuiltinId::MathAtanh => Ok(Value::from_f64(to_number(vm, arg0)?.atanh())),
        BuiltinId::MathCosh => Ok(Value::from_f64(to_number(vm, arg0)?.cosh())),
        BuiltinId::MathExpm1 => Ok(Value::from_f64(to_number(vm, arg0)?.exp_m1())),
        BuiltinId::MathFround => Ok(Value::from_f64((to_number(vm, arg0)? as f32) as f64)),
        BuiltinId::MathLog1p => Ok(Value::from_f64(to_number(vm, arg0)?.ln_1p())),
        BuiltinId::MathSinh => Ok(Value::from_f64(to_number(vm, arg0)?.sinh())),
        BuiltinId::MathTanh => Ok(Value::from_f64(to_number(vm, arg0)?.tanh())),
        BuiltinId::NumberToExponential => builtin_number_to_exponential(vm, this, arg0),
        BuiltinId::NumberToPrecision => builtin_number_to_precision(vm, this, arg0),
        BuiltinId::BigIntAsIntN => builtin_bigint_as_n(vm, arg0, arg1, true),
        BuiltinId::BigIntAsUintN => builtin_bigint_as_n(vm, arg0, arg1, false),
        BuiltinId::BigIntValueOf => builtin_bigint_value_of(vm, this),
        BuiltinId::BigIntToLocaleString => builtin_bigint_to_string(vm, this, Value::UNDEFINED),
        BuiltinId::ReflectDefineProperty => builtin_reflect_define_property(vm, arg0, arg1, arg2),
        BuiltinId::ReflectGetOwnPropertyDescriptor => {
            builtin_reflect_get_own_prop_desc(vm, arg0, arg1)
        }
        BuiltinId::ReflectIsExtensible => builtin_reflect_is_extensible(vm, arg0),
        BuiltinId::ReflectPreventExtensions => builtin_reflect_prevent_extensions(vm, arg0),
        BuiltinId::ReflectSetPrototypeOf => builtin_reflect_set_proto(vm, arg0, arg1),
        BuiltinId::StringRaw => builtin_string_raw(vm, args),
        BuiltinId::StringIsWellFormed => builtin_string_well_formed(vm, this, false),
        BuiltinId::StringToWellFormed => builtin_string_well_formed(vm, this, true),
        BuiltinId::MapGroupBy | BuiltinId::MapSizeGetter | BuiltinId::SetSizeGetter => {
            let Some(h) = vm.subsystems.collections else {
                return Err(vm.make_type_error("Collections subsystem not linked"));
            };
            (h.call_builtin)(vm, id, this, args, 0)
        }
        BuiltinId::AggregateErrorCtor => builtin_aggregate_error(vm, args),
        BuiltinId::SymbolValueOf => builtin_symbol_value_of(vm, this),
        BuiltinId::SymbolDescriptionGetter => builtin_symbol_description(vm, this),
        BuiltinId::ArrayBufferByteLengthGetter => {
            let Some(h) = vm.subsystems.typed_array else {
                return Err(vm.make_type_error("TypedArray subsystem not linked"));
            };
            (h.call_builtin)(vm, id, this, args, 0)
        }
        BuiltinId::RegExpSourceGetter
        | BuiltinId::RegExpGlobalGetter
        | BuiltinId::RegExpIgnoreCaseGetter
        | BuiltinId::RegExpMultilineGetter
        | BuiltinId::RegExpDotAllGetter
        | BuiltinId::RegExpStickyGetter
        | BuiltinId::RegExpUnicodeGetter
        | BuiltinId::RegExpHasIndicesGetter => {
            let Some(h) = vm.subsystems.regexp else {
                return Err(vm.make_type_error("RegExp subsystem not linked"));
            };
            (h.call_builtin)(vm, id, this, args, 0)
        }
        BuiltinId::DateToPrimitive => {
            let Some(h) = vm.subsystems.date else {
                return Err(vm.make_type_error("Date subsystem not linked"));
            };
            (h.call_builtin)(vm, id, this, args)
        }
        BuiltinId::FunctionHasInstance => builtin_function_has_instance(vm, this, arg0),
        BuiltinId::AsyncIteratorReturnThis => Ok(this),
        BuiltinId::GeneratorProtoMethod => {
            Err(vm.make_type_error("Method called on incompatible receiver"))
        }
        BuiltinId::AsyncGeneratorProtoMethod => {
            let err = vm.make_type_error("Method called on incompatible receiver");
            match vm.subsystems.promise {
                Some(h) => (h.make_rejected)(vm, err),
                None => Err(err),
            }
        }
        BuiltinId::ToPropertyKey => {
            if !arg0.is_object() {
                return Ok(arg0);
            }
            let prim = to_primitive(vm, arg0, PrimHint::String)?;
            if prim.is_symbol() || prim.is_string() {
                return Ok(prim);
            }
            let s = to_string_val(vm, prim)?;
            let ptr = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
            Ok(Value::from_string(ptr))
        }
        BuiltinId::BigIntStep => {
            let delta = arg1.as_f64().unwrap_or(1.0) as i64;
            let prim = if arg0.is_object() {
                to_primitive(vm, arg0, PrimHint::Number)?
            } else {
                arg0
            };
            if let Some(p) = prim.as_ptr().filter(|_| prim.is_bigint()) {
                let mut v = read_bigint(vm, p);
                v = v.add(&BigIntVal::from_i64(delta));
                let out = alloc_bigint(vm, &v).map_err(|_| vm.make_range_error("oom"))?;
                Ok(out)
            } else {
                let n = to_number(vm, prim)?;
                Ok(Value::from_f64(n + delta as f64))
            }
        }
        BuiltinId::ForInKeys => crate::es2024_wave2::builtin_for_in_keys(vm, arg0),
        _ => Ok(Value::UNDEFINED),
    }
}

/// ES2024 §20.1.3.3 `Object.prototype.isPrototypeOf(V)`
fn builtin_is_prototype_of(vm: &mut Vm, this: Value, v: Value) -> Result<Value, Value> {
    if !v.is_object() {
        return Ok(Value::FALSE);
    }
    let r_v = vm.push_root(v);
    let o = match to_object(vm, this) {
        Ok(o) => o,
        Err(e) => {
            vm.pop_roots(r_v);
            return Err(e);
        }
    };
    let r_o = vm.push_root(o);
    let mut cur = vm.root_at(r_v);
    for _ in 0..1024 {
        let next = if crate::proxy::is_proxy(vm, cur) {
            let p = cur.as_ptr().unwrap();
            crate::proxy::proxy_get_proto(vm, p).inspect_err(|_| vm.pop_roots(r_v))?
        } else {
            let p = prototype_of(vm, cur);
            if p.is_null() { Value::NULL } else { Value::from_object(p) }
        };
        if next.is_null() || !next.is_object() {
            vm.pop_roots(r_v);
            return Ok(Value::FALSE);
        }
        if next.as_ptr() == vm.root_at(r_o).as_ptr() {
            vm.pop_roots(r_v);
            return Ok(Value::TRUE);
        }
        cur = next;
    }
    vm.pop_roots(r_v);
    Ok(Value::FALSE)
}

/// ES2024 §19.2.4 `parseFloat(string)`
pub(crate) fn builtin_parse_float(vm: &mut Vm, arg0: Value) -> Result<Value, Value> {
    let s = to_string_val(vm, arg0)?;
    let trimmed = trim_js_whitespace_start(&s);
    if trimmed.is_empty() {
        return Ok(Value::NAN);
    }
    let bytes = trimmed.as_bytes();
    let mut i = 0usize;
    let neg = if bytes[0] == b'-' {
        i = 1;
        true
    } else if bytes[0] == b'+' {
        i = 1;
        false
    } else {
        false
    };
    if trimmed[i..].starts_with("Infinity") {
        return Ok(Value::from_f64(if neg { f64::NEG_INFINITY } else { f64::INFINITY }));
    }
    let start_num = i;
    let mut has_digits = false;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        has_digits = true;
        i += 1;
    }
    if i < bytes.len() && bytes[i] == b'.' {
        i += 1;
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            has_digits = true;
            i += 1;
        }
    }
    if !has_digits {
        return Ok(Value::NAN);
    }
    let mut end = i;
    if i < bytes.len() && (bytes[i] == b'e' || bytes[i] == b'E') {
        let mut j = i + 1;
        if j < bytes.len() && (bytes[j] == b'+' || bytes[j] == b'-') {
            j += 1;
        }
        let exp_start = j;
        while j < bytes.len() && bytes[j].is_ascii_digit() {
            j += 1;
        }
        if j > exp_start {
            end = j;
        }
    }
    let num_slice = &trimmed[start_num..end];
    let parsed = num_slice.parse::<f64>().unwrap_or(f64::NAN);
    Ok(Value::from_f64(if neg { -parsed } else { parsed }))
}

#[inline]
fn is_js_ws(c: char) -> bool {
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
            | '\u{2000}'..='\u{200A}'
            | '\u{2028}'
            | '\u{2029}'
            | '\u{202F}'
            | '\u{205F}'
            | '\u{3000}'
            | '\u{FEFF}'
    )
}

fn trim_js_whitespace_start(s: &str) -> &str {
    s.trim_start_matches(is_js_ws)
}

fn unbox_number(vm: &mut Vm, this: Value, method: &str) -> Result<f64, Value> {
    let unboxed = unbox_primitive(vm, this).unwrap_or(this);
    unboxed
        .as_f64()
        .ok_or_else(|| vm.make_type_error(&format!("{method} requires a Number")))
}

fn to_integer_or_infinity(vm: &mut Vm, v: Value) -> Result<f64, Value> {
    let n = to_number(vm, v)?;
    if n.is_nan() || n == 0.0 {
        Ok(0.0)
    } else if !n.is_finite() {
        Ok(n)
    } else {
        Ok(n.trunc())
    }
}

/// ES2024 §21.1.3.2 `Number.prototype.toExponential(fractionDigits)`
fn builtin_number_to_exponential(vm: &mut Vm, this: Value, arg0: Value) -> Result<Value, Value> {
    let x = unbox_number(vm, this, "Number.prototype.toExponential")?;
    let f_val = if arg0.is_undefined() {
        None
    } else {
        Some(to_integer_or_infinity(vm, arg0)?)
    };
    if !x.is_finite() {
        let s = js_f64_to_string(x);
        let p = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
        return Ok(Value::from_string(p));
    }
    let out = match f_val {
        Some(f) => {
            if !(0.0..=100.0).contains(&f) {
                return Err(vm.make_range_error("toExponential() argument must be between 0 and 100"));
            }
            format_exponential_fixed(x, f as usize)
        }
        None => format_exponential_auto(x),
    };
    let p = vm.alloc_str(&out).map_err(|_| vm.make_range_error("oom"))?;
    Ok(Value::from_string(p))
}

fn format_exponential_fixed(x: f64, digits: usize) -> String {
    let sign = if x < 0.0 { "-" } else { "" };
    let ax = x.abs();
    if ax == 0.0 {
        return if digits == 0 {
            "0e+0".to_string()
        } else {
            format!("0.{}e+0", "0".repeat(digits))
        };
    }
    let raw = format!("{ax:.105e}");
    let (mant, exp_str) = raw.split_once('e').unwrap_or((&raw, "0"));
    let mut exp: i32 = exp_str.parse().unwrap_or(0);
    let mut digs: Vec<u8> = mant.bytes().filter(|&b| b != b'.').collect();
    let keep = digits + 1;
    if digs.len() > keep {
        // ES2024 round-half-away-from-zero (ties go up).
        let round_up = digs[keep] >= b'5';
        digs.truncate(keep);
        if round_up {
            let mut carry = true;
            for d in digs.iter_mut().rev() {
                if *d < b'9' {
                    *d += 1;
                    carry = false;
                    break;
                }
                *d = b'0';
            }
            if carry {
                digs.insert(0, b'1');
                digs.pop();
                exp += 1;
            }
        }
    } else {
        while digs.len() < keep {
            digs.push(b'0');
        }
    }
    let mut out = String::with_capacity(keep + 10);
    out.push_str(sign);
    out.push(digs[0] as char);
    if digits > 0 {
        out.push('.');
        for &d in &digs[1..] {
            out.push(d as char);
        }
    }
    if exp >= 0 {
        out.push_str(&format!("e+{exp}"));
    } else {
        out.push_str(&format!("e{exp}"));
    }
    out
}

fn format_exponential_auto(x: f64) -> String {
    if x == 0.0 {
        return "0e+0".to_string();
    }
    let sign = if x < 0.0 { "-" } else { "" };
    let ax = x.abs();
    let raw = format!("{ax:e}");
    let (mant, exp_str) = raw.split_once('e').unwrap_or((&raw, "0"));
    let exp: i32 = exp_str.parse().unwrap_or(0);
    if exp >= 0 {
        format!("{sign}{mant}e+{exp}")
    } else {
        format!("{sign}{mant}e{exp}")
    }
}

/// ES2024 §21.1.3.5 `Number.prototype.toPrecision(precision)`
fn builtin_number_to_precision(vm: &mut Vm, this: Value, arg0: Value) -> Result<Value, Value> {
    let x = unbox_number(vm, this, "Number.prototype.toPrecision")?;
    if arg0.is_undefined() {
        let s = js_f64_to_string(x);
        let p = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
        return Ok(Value::from_string(p));
    }
    let p_num = to_integer_or_infinity(vm, arg0)?;
    if !x.is_finite() {
        let s = js_f64_to_string(x);
        let p = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
        return Ok(Value::from_string(p));
    }
    if !(1.0..=100.0).contains(&p_num) {
        return Err(vm.make_range_error("toPrecision() argument must be between 1 and 100"));
    }
    let prec = p_num as usize;
    let out = if x == 0.0 {
        if prec == 1 {
            "0".to_string()
        } else {
            format!("0.{}", "0".repeat(prec - 1))
        }
    } else {
        let sign = if x < 0.0 { "-" } else { "" };
        let ax = x.abs();
        let frac = prec - 1;
        let raw = format!("{ax:.frac$e}");
        let (mant, exp_str) = raw.split_once('e').unwrap_or((&raw, "0"));
        let exp: i32 = exp_str.parse().unwrap_or(0);
        if exp < -6 || exp >= prec as i32 {
            if exp >= 0 {
                format!("{sign}{mant}e+{exp}")
            } else {
                format!("{sign}{mant}e{exp}")
            }
        } else {
            let digits: String = mant.chars().filter(|&c| c != '.').collect();
            if exp >= 0 {
                let int_len = (exp + 1) as usize;
                if int_len >= digits.len() {
                    format!("{sign}{digits}{}", "0".repeat(int_len - digits.len()))
                } else {
                    format!("{sign}{}.{}", &digits[..int_len], &digits[int_len..])
                }
            } else {
                let zeros = (-exp - 1) as usize;
                format!("{sign}0.{}{digits}", "0".repeat(zeros))
            }
        }
    };
    let p = vm.alloc_str(&out).map_err(|_| vm.make_range_error("oom"))?;
    Ok(Value::from_string(p))
}

fn to_index(vm: &mut Vm, v: Value) -> Result<u64, Value> {
    if v.is_undefined() {
        return Ok(0);
    }
    let n = to_integer_or_infinity(vm, v)?;
    if n < 0.0 || n > 9_007_199_254_740_991.0 {
        return Err(vm.make_range_error("Index out of range"));
    }
    Ok(n as u64)
}

fn to_bigint_val(vm: &mut Vm, v: Value) -> Result<BigIntVal, Value> {
    let prim = if v.is_object() {
        to_primitive(vm, v, PrimHint::Number)?
    } else {
        v
    };
    if prim.is_bigint() {
        return Ok(read_bigint(vm, prim.as_ptr().unwrap()));
    }
    if let Some(b) = prim.as_bool() {
        return Ok(BigIntVal::from_i64(if b { 1 } else { 0 }));
    }
    if prim.is_string() {
        let s = unsafe { crate::string::heap_string_to_rust(&vm.heap, prim.as_ptr().unwrap()) };
        return crate::coerce::parse_js_string_to_bigint(&s)
            .ok_or_else(|| vm.make_syntax_error("Cannot convert string to a BigInt"));
    }
    Err(vm.make_type_error("Cannot convert value to a BigInt"))
}

/// ES2024 §21.2.2.1 `BigInt.asIntN` / §21.2.2.2 `BigInt.asUintN`
fn builtin_bigint_as_n(
    vm: &mut Vm,
    bits_val: Value,
    bigint_val: Value,
    signed: bool,
) -> Result<Value, Value> {
    let r_bi = vm.push_root(bigint_val);
    let bits = match to_index(vm, bits_val) {
        Ok(b) => b,
        Err(e) => {
            vm.pop_roots(r_bi);
            return Err(e);
        }
    };
    let bi_arg = vm.root_at(r_bi);
    vm.pop_roots(r_bi);
    let x = to_bigint_val(vm, bi_arg)?;
    if bits == 0 || x.is_zero() {
        return alloc_bigint(vm, &BigIntVal::zero()).map_err(|_| vm.make_range_error("oom"));
    }
    let mag_bits = (x.limbs.len() as u64) * 32;
    if !signed {
        if !x.neg && bits >= mag_bits {
            return alloc_bigint(vm, &x).map_err(|_| vm.make_range_error("oom"));
        }
        if bits > 1_048_576 {
            return Err(vm.make_range_error("BigInt maximum size exceeded"));
        }
        let one = BigIntVal::from_i64(1);
        let modulus = one.shl(bits as i64).map_err(|e| vm.make_range_error(e))?;
        let mask = modulus.sub(&one);
        let res = x.bit_and(&mask);
        return alloc_bigint(vm, &res).map_err(|_| vm.make_range_error("oom"));
    }
    // Signed `asIntN(bits, x)`:
    if bits > mag_bits + 1 {
        return alloc_bigint(vm, &x).map_err(|_| vm.make_range_error("oom"));
    }
    if bits > 1_048_576 {
        return Err(vm.make_range_error("BigInt maximum size exceeded"));
    }
    let one = BigIntVal::from_i64(1);
    let modulus = one.shl(bits as i64).map_err(|e| vm.make_range_error(e))?;
    let mask = modulus.sub(&one);
    let mod_val = x.bit_and(&mask);
    let half = one.shl((bits - 1) as i64).map_err(|e| vm.make_range_error(e))?;
    let ge_half = mod_val.limbs.len() > half.limbs.len()
        || (mod_val.limbs.len() == half.limbs.len()
            && mod_val
                .limbs
                .iter()
                .rev()
                .zip(half.limbs.iter().rev())
                .find(|(a, b)| a != b)
                .is_none_or(|(a, b)| a > b));
    let res = if ge_half { mod_val.sub(&modulus) } else { mod_val };
    alloc_bigint(vm, &res).map_err(|_| vm.make_range_error("oom"))
}

pub(crate) fn builtin_bigint_to_string(
    vm: &mut Vm,
    this: Value,
    arg0: Value,
) -> Result<Value, Value> {
    let unboxed = unbox_primitive(vm, this).unwrap_or(this);
    if !unboxed.is_bigint() {
        return Err(vm.make_type_error("BigInt.prototype.toString requires a BigInt"));
    }
    let r_u = vm.push_root(unboxed);
    let radix_f = if arg0.is_undefined() {
        10.0
    } else {
        match to_integer_or_infinity(vm, arg0) {
            Ok(n) => n,
            Err(e) => {
                vm.pop_roots(r_u);
                return Err(e);
            }
        }
    };
    let u_live = vm.root_at(r_u);
    vm.pop_roots(r_u);
    if !(2.0..=36.0).contains(&radix_f) {
        return Err(vm.make_range_error("toString() radix must be between 2 and 36"));
    }
    let s = crate::bigint::bigint_to_string(vm, u_live.as_ptr().unwrap(), radix_f as u32);
    let p = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
    Ok(Value::from_string(p))
}

fn builtin_bigint_value_of(vm: &mut Vm, this: Value) -> Result<Value, Value> {
    let unboxed = unbox_primitive(vm, this).unwrap_or(this);
    if !unboxed.is_bigint() {
        return Err(vm.make_type_error("BigInt.prototype.valueOf requires a BigInt"));
    }
    Ok(unboxed)
}

fn builtin_symbol_value_of(vm: &mut Vm, this: Value) -> Result<Value, Value> {
    let unboxed = unbox_primitive(vm, this).unwrap_or(this);
    if unboxed.as_symbol().is_none() {
        return Err(vm.make_type_error("Symbol.prototype.valueOf requires a Symbol"));
    }
    Ok(unboxed)
}

fn builtin_symbol_description(vm: &mut Vm, this: Value) -> Result<Value, Value> {
    let unboxed = unbox_primitive(vm, this).unwrap_or(this);
    let Some(sym) = unboxed.as_symbol() else {
        return Err(vm.make_type_error("Symbol.prototype.description requires a Symbol"));
    };
    match vm.symbols.description(sym) {
        Some(d) => {
            let owned = d.to_string();
            let p = vm.alloc_str(&owned).map_err(|_| vm.make_range_error("oom"))?;
            Ok(Value::from_string(p))
        }
        None => Ok(Value::UNDEFINED),
    }
}

fn builtin_reflect_define_property(
    vm: &mut Vm,
    target: Value,
    key: Value,
    desc: Value,
) -> Result<Value, Value> {
    if !target.is_object() {
        return Err(vm.make_type_error("Reflect.defineProperty called on non-object"));
    }
    let r_t = vm.push_root(target);
    let r_d = vm.push_root(desc);
    let key_atom = crate::es2024_wave2::to_property_key_atom(vm, key).inspect_err(|_| vm.pop_roots(r_t))?;
    if !vm.root_at(r_d).is_object() {
        vm.pop_roots(r_t);
        return Err(vm.make_type_error("Property description must be an object"));
    }
    // Validate descriptor BEFORE catching target-rejection errors (abrupt desc errors MUST throw!).
    let _ = crate::descriptor::parse_descriptor(vm, r_d).inspect_err(|_| vm.pop_roots(r_t))?;
    let k_val = if let Some(sid) = vm.roots.atoms.symbol_for_atom(key_atom) {
        Value::from_symbol(sid)
    } else {
        let key_s = vm.roots.atoms.get_str(key_atom).to_string();
        let p = vm.alloc_str(&key_s).map_err(|_| {
            vm.pop_roots(r_t);
            vm.make_range_error("oom")
        })?;
        Value::from_string(p)
    };
    let t_live = vm.root_at(r_t);
    let d_live = vm.root_at(r_d);
    vm.pop_roots(r_t);
    if crate::proxy::is_proxy(vm, t_live) {
        return Ok(Value::from_bool(crate::proxy::proxy_define_property(
            vm,
            t_live.as_ptr().unwrap(),
            k_val,
            d_live,
        )?));
    }
    match crate::descriptor::builtin_define_property(vm, t_live, k_val, d_live) {
        Ok(_) => Ok(Value::TRUE),
        Err(_) => {
            vm.state.exception = Value::UNDEFINED;
            vm.roots.pending_exception = Value::UNDEFINED;
            Ok(Value::FALSE)
        }
    }
}

fn builtin_reflect_get_own_prop_desc(
    vm: &mut Vm,
    target: Value,
    key: Value,
) -> Result<Value, Value> {
    if !target.is_object() {
        return Err(vm.make_type_error("Reflect.getOwnPropertyDescriptor called on non-object"));
    }
    crate::descriptor::builtin_get_own_property_descriptor(vm, target, key)
}

fn builtin_reflect_is_extensible(vm: &mut Vm, target: Value) -> Result<Value, Value> {
    if !target.is_object() {
        return Err(vm.make_type_error("Reflect.isExtensible called on non-object"));
    }
    if crate::proxy::is_proxy(vm, target) {
        return Ok(Value::from_bool(crate::proxy::proxy_is_extensible(
            vm,
            target.as_ptr().unwrap(),
        )?));
    }
    Ok(Value::from_bool(is_object_extensible(vm, target.as_ptr().unwrap())))
}

fn builtin_reflect_prevent_extensions(vm: &mut Vm, target: Value) -> Result<Value, Value> {
    if !target.is_object() {
        return Err(vm.make_type_error("Reflect.preventExtensions called on non-object"));
    }
    if crate::proxy::is_proxy(vm, target) {
        return Ok(Value::from_bool(crate::proxy::proxy_prevent_extensions(
            vm,
            target.as_ptr().unwrap(),
        )?));
    }
    prevent_extensions(vm, target.as_ptr().unwrap());
    Ok(Value::TRUE)
}

fn builtin_reflect_set_proto(vm: &mut Vm, target: Value, proto: Value) -> Result<Value, Value> {
    if !target.is_object() {
        return Err(vm.make_type_error("Reflect.setPrototypeOf called on non-object"));
    }
    if !proto.is_null() && !proto.is_object() {
        return Err(vm.make_type_error("Object prototype may only be an Object or null"));
    }
    if crate::proxy::is_proxy(vm, target) {
        return Ok(Value::from_bool(crate::proxy::proxy_set_proto(
            vm,
            target.as_ptr().unwrap(),
            proto,
        )?));
    }
    let target_ptr = target.as_ptr().unwrap();
    let proto_ptr = if proto.is_null() {
        HeapPtr32::NULL
    } else {
        proto.as_ptr().unwrap()
    };
    Ok(Value::from_bool(set_prototype_of(vm, target_ptr, proto_ptr).is_ok()))
}

/// ES2024 §22.1.2.4 `String.raw(template, ...substitutions)`
fn builtin_string_raw(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let tmpl = args.first().copied().unwrap_or(Value::UNDEFINED);
    let cooked = to_object(vm, tmpl)?;
    let r_c = vm.push_root(cooked);
    let a_raw = vm.roots.atoms.intern("raw");
    let raw_v = match get_prop_result(vm, vm.root_at(r_c), a_raw, None) {
        Ok(v) => v,
        Err(e) => {
            vm.pop_roots(r_c);
            return Err(e);
        }
    };
    let raw = match to_object(vm, raw_v) {
        Ok(o) => o,
        Err(e) => {
            vm.pop_roots(r_c);
            return Err(e);
        }
    };
    let r_raw = vm.push_root(raw);
    let len_v = match get_prop_result(vm, vm.root_at(r_raw), vm.wk.length, None) {
        Ok(v) => v,
        Err(e) => {
            vm.pop_roots(r_c);
            return Err(e);
        }
    };
    let n = match to_integer_or_infinity(vm, len_v) {
        Ok(n) => n,
        Err(e) => {
            vm.pop_roots(r_c);
            return Err(e);
        }
    };
    if n <= 0.0 {
        vm.pop_roots(r_c);
        let p = vm.get_empty_str().map_err(|_| vm.make_range_error("oom"))?;
        return Ok(Value::from_string(p));
    }
    let lit_segs = (n.min(1_000_000.0)) as usize;
    let subs_base = r_raw + 1;
    for &a in args.iter().skip(1) {
        vm.push_root(a);
    }
    let num_subs = args.len().saturating_sub(1);
    let mut out = String::new();
    for i in 0..lit_segs {
        let a_i = vm.roots.atoms.intern(&i.to_string());
        let seg_v = match get_prop_result(vm, vm.root_at(r_raw), a_i, None) {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(r_c);
                return Err(e);
            }
        };
        let seg_s = match to_string_val(vm, seg_v) {
            Ok(s) => s,
            Err(e) => {
                vm.pop_roots(r_c);
                return Err(e);
            }
        };
        out.push_str(&seg_s);
        if i + 1 < lit_segs && i < num_subs {
            let sub_v = vm.root_at(subs_base + i);
            let sub_s = match to_string_val(vm, sub_v) {
                Ok(s) => s,
                Err(e) => {
                    vm.pop_roots(r_c);
                    return Err(e);
                }
            };
            out.push_str(&sub_s);
        }
    }
    vm.pop_roots(r_c);
    let p = vm.alloc_str(&out).map_err(|_| vm.make_range_error("oom"))?;
    Ok(Value::from_string(p))
}

/// ES2024 §22.1.3.9 `String.prototype.isWellFormed` / §22.1.3.30 `String.prototype.toWellFormed`
fn builtin_string_well_formed(vm: &mut Vm, this: Value, to_well: bool) -> Result<Value, Value> {
    if this.is_null() || this.is_undefined() {
        return Err(vm.make_type_error("String.prototype method called on null or undefined"));
    }
    let str_val = if this.is_string() {
        this
    } else {
        let s = to_string_val(vm, this)?;
        let p = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
        Value::from_string(p)
    };
    let ptr = str_val.as_ptr().unwrap();
    let (raw, is_two_byte, utf16_len, _) = unsafe { string_parts(&vm.heap, ptr) };
    if !is_two_byte {
        return Ok(if to_well { str_val } else { Value::TRUE });
    }
    let units: Vec<u16> = raw
        .as_chunks::<2>()
        .0
        .iter()
        .map(|&c| u16::from_le_bytes(c))
        .collect();
    let len = utf16_len as usize;
    let mut well = true;
    let mut fixed = if to_well { Vec::with_capacity(len) } else { Vec::new() };
    let mut i = 0;
    while i < len {
        let u = units[i];
        if (0xD800..=0xDBFF).contains(&u) {
            if i + 1 < len && (0xDC00..=0xDFFF).contains(&units[i + 1]) {
                if to_well {
                    fixed.push(u);
                    fixed.push(units[i + 1]);
                }
                i += 2;
                continue;
            }
            well = false;
            if !to_well {
                return Ok(Value::FALSE);
            }
            fixed.push(0xFFFD);
            i += 1;
        } else if (0xDC00..=0xDFFF).contains(&u) {
            well = false;
            if !to_well {
                return Ok(Value::FALSE);
            }
            fixed.push(0xFFFD);
            i += 1;
        } else {
            if to_well {
                fixed.push(u);
            }
            i += 1;
        }
    }
    if !to_well {
        return Ok(Value::from_bool(well));
    }
    if well {
        return Ok(str_val);
    }
    let p = vm.alloc_utf16(&fixed).map_err(|_| vm.make_range_error("oom"))?;
    Ok(Value::from_string(p))
}

/// ES2024 §24.1.2.1 `Map.groupBy(items, callbackfn)`
pub(crate) fn builtin_map_group_by(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let items_val = args.first().copied().unwrap_or(Value::UNDEFINED);
    let cb = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    if !is_callable(vm, cb) {
        return Err(vm.make_type_error("Map.groupBy callback must be callable"));
    }
    let r_cb = vm.push_root(cb);
    let items = match collect_iterable(vm, items_val) {
        Ok(v) => v,
        Err(e) => {
            vm.pop_roots(r_cb);
            return Err(e);
        }
    };
    let items_base = vm.roots.handles.len();
    for &it in &items {
        vm.push_root(it);
    }
    let map = crate::collections::builtin_map_ctor(vm, &[]).inspect_err(|_| {
        vm.pop_roots(r_cb);
    })?;
    let r_map = vm.push_root(map);
    for i in 0..items.len() {
        let cb_live = vm.root_at(r_cb);
        let elem = vm.root_at(items_base + i);
        let mut key = match vm.call_value(cb_live, Value::UNDEFINED, &[elem, Value::from_f64(i as f64)]) {
            Ok(k) => k,
            Err(e) => {
                vm.pop_roots(r_cb);
                return Err(e);
            }
        };
        if key.as_f64() == Some(0.0) {
            key = Value::from_f64(0.0); // normalize -0 to +0
        }
        let r_k = vm.push_root(key);
        let m_ptr = vm.root_at(r_map).as_ptr().unwrap();
        let existing = map_get(vm, m_ptr, vm.root_at(r_k));
        let arr_ptr = if let Some(v) = existing && v.is_object() {
            v.as_ptr().unwrap()
        } else {
            let arr = alloc_array(vm, 4, ElementsKind::PackedValues).map_err(|_| {
                vm.pop_roots(r_cb);
                vm.make_range_error("oom")
            })?;
            let r_a = vm.push_root(Value::from_object(arr));
            let m_now = vm.root_at(r_map).as_ptr().unwrap();
            let _ = map_set(vm, m_now, vm.root_at(r_k), vm.root_at(r_a), false);
            let p = vm.root_at(r_a).as_ptr().unwrap();
            vm.pop_roots(r_a);
            p
        };
        let elem_live = vm.root_at(items_base + i);
        array_push(vm, arr_ptr, elem_live).map_err(|_| {
            vm.pop_roots(r_cb);
            vm.make_range_error("oom")
        })?;
        vm.pop_roots(r_k);
    }
    let out = vm.root_at(r_map);
    vm.pop_roots(r_cb);
    Ok(out)
}

/// ES2024 §20.5.7.1 `AggregateError(errors, message, options)`
fn builtin_aggregate_error(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let errors_val = args.first().copied().unwrap_or(Value::UNDEFINED);
    let msg_val = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let opts_val = args.get(2).copied().unwrap_or(Value::UNDEFINED);

    let r_errs = vm.push_root(errors_val);
    let r_msg = vm.push_root(msg_val);
    let r_opts = vm.push_root(opts_val);

    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let a_ae = vm.roots.atoms.intern("AggregateError");
    let ae_ctor = get_prop_by_atom(vm, g, a_ae);
    let proto = if ae_ctor.is_object() {
        let pv = get_prop_by_atom(vm, ae_ctor, vm.wk.prototype);
        pv.as_ptr()
            .filter(|_| pv.is_object())
            .unwrap_or(vm.roots.intrinsics.error_proto)
    } else {
        vm.roots.intrinsics.error_proto
    };
    let obj = alloc_object_with_proto(vm, proto, 4).map_err(|_| {
        vm.pop_roots(r_errs);
        vm.make_range_error("oom")
    })?;
    let r_obj = vm.push_root(Value::from_object(obj));
    let a_err = vm.roots.atoms.intern_internal("\0@error");
    let _ = put_own_prop_unchecked(vm, vm.root_at(r_obj).as_ptr().unwrap(), a_err, Value::TRUE);

    let mv = vm.root_at(r_msg);
    if !mv.is_undefined() {
        let ms = match to_string_val(vm, mv) {
            Ok(s) => s,
            Err(e) => {
                vm.pop_roots(r_errs);
                return Err(e);
            }
        };
        let sp = vm.alloc_str(&ms).map_err(|_| {
            vm.pop_roots(r_errs);
            vm.make_range_error("oom")
        })?;
        def_non_enum_data(vm, vm.root_at(r_obj), "message", Value::from_string(sp))
            .inspect_err(|_| vm.pop_roots(r_errs))?;
    }
    let ov = vm.root_at(r_opts);
    if ov.is_object() {
        let a_cause = vm.roots.atoms.intern("cause");
        if crate::object_es2024::has_prop_result(vm, ov, a_cause)
            .inspect_err(|_| vm.pop_roots(r_errs))?
        {
            let cv = get_prop_result(vm, ov, a_cause, None).inspect_err(|_| {
                vm.pop_roots(r_errs);
            })?;
            def_non_enum_data(vm, vm.root_at(r_obj), "cause", cv)
                .inspect_err(|_| vm.pop_roots(r_errs))?;
        }
    }
    let items = match collect_iterable(vm, vm.root_at(r_errs)) {
        Ok(v) => v,
        Err(e) => {
            vm.pop_roots(r_errs);
            return Err(e);
        }
    };
    let arr = alloc_array(vm, items.len().max(2), ElementsKind::PackedValues).map_err(|_| {
        vm.pop_roots(r_errs);
        vm.make_range_error("oom")
    })?;
    let r_arr = vm.push_root(Value::from_object(arr));
    for item in items {
        array_push(vm, vm.root_at(r_arr).as_ptr().unwrap(), item).map_err(|_| {
            vm.pop_roots(r_errs);
            vm.make_range_error("oom")
        })?;
    }
    def_non_enum_data(vm, vm.root_at(r_obj), "errors", vm.root_at(r_arr))
        .inspect_err(|_| vm.pop_roots(r_errs))?;
    let out = vm.root_at(r_obj);
    vm.pop_roots(r_errs);
    Ok(out)
}

fn def_non_enum_data(vm: &mut Vm, target: Value, name: &str, val: Value) -> Result<(), Value> {
    let saved = vm.push_root(target);
    let r_val = vm.push_root(val);
    let op = vm.roots.intrinsics.object_proto;
    let desc = alloc_object_with_proto(vm, op, 4).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("oom")
    })?;
    let r_d = vm.push_root(Value::from_object(desc));
    let a_v = vm.roots.atoms.intern("value");
    let a_w = vm.roots.atoms.intern("writable");
    let a_e = vm.roots.atoms.intern("enumerable");
    let a_c = vm.roots.atoms.intern("configurable");
    let _ = put_own_prop_unchecked(vm, vm.root_at(r_d).as_ptr().unwrap(), a_v, vm.root_at(r_val));
    let _ = put_own_prop_unchecked(vm, vm.root_at(r_d).as_ptr().unwrap(), a_w, Value::TRUE);
    let _ = put_own_prop_unchecked(vm, vm.root_at(r_d).as_ptr().unwrap(), a_e, Value::FALSE);
    let _ = put_own_prop_unchecked(vm, vm.root_at(r_d).as_ptr().unwrap(), a_c, Value::TRUE);
    let k_ptr = vm.alloc_str(name).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("oom")
    })?;
    let res = crate::descriptor::builtin_define_property(
        vm,
        vm.root_at(saved),
        Value::from_string(k_ptr),
        vm.root_at(r_d),
    );
    vm.pop_roots(saved);
    res.map(|_| ())
}

pub(crate) fn builtin_ab_byte_length_getter(vm: &mut Vm, this: Value) -> Result<Value, Value> {
    if !this.is_object() {
        return Err(vm.make_type_error("ArrayBuffer.prototype.byteLength requires an ArrayBuffer"));
    }
    let ptr = this.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::ArrayBuffer)
        || (hdr.flags() & ibex_heap::FLAG_AB_SHARED) != 0
    {
        return Err(vm.make_type_error("ArrayBuffer.prototype.byteLength requires an ArrayBuffer"));
    }
    let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayBufferCell) };
    if !vm.heap.ept.is_live(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER) && hdr.extra > 0 {
        return Ok(Value::from_f64(0.0));
    }
    Ok(Value::from_f64(hdr.extra as f64))
}

pub(crate) fn builtin_collection_size_getter(vm: &mut Vm, this: Value, want: CellKind) -> Result<Value, Value> {
    if !this.is_object() {
        return Err(vm.make_type_error("Method size called on incompatible receiver"));
    }
    let ptr = this.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(want) {
        return Err(vm.make_type_error("Method size called on incompatible receiver"));
    }
    Ok(Value::from_f64(hdr.extra as f64))
}

pub(crate) fn builtin_regexp_source_getter(vm: &mut Vm, this: Value) -> Result<Value, Value> {
    if !this.is_object() {
        return Err(vm.make_type_error("RegExp.prototype.source requires a RegExp"));
    }
    let ptr = this.as_ptr().unwrap();
    if ptr == vm.roots.intrinsics.regexp_proto {
        let p = vm.alloc_ascii(b"(?:)").map_err(|_| vm.make_range_error("oom"))?;
        return Ok(Value::from_string(p));
    }
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::RegExp) {
        return Err(vm.make_type_error("RegExp.prototype.source requires a RegExp"));
    }
    let src_ptr = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::RegExpCell)).source };
    let s = unsafe { crate::string::heap_string_to_rust(&vm.heap, src_ptr) };
    let out = if s.is_empty() { "(?:)".to_string() } else { s };
    let p = vm.alloc_str(&out).map_err(|_| vm.make_range_error("oom"))?;
    Ok(Value::from_string(p))
}

pub(crate) fn builtin_regexp_flag_getter(vm: &mut Vm, this: Value, flag_bit: u32) -> Result<Value, Value> {
    if !this.is_object() {
        return Err(vm.make_type_error("RegExp.prototype flag getter requires a RegExp"));
    }
    let ptr = this.as_ptr().unwrap();
    if ptr == vm.roots.intrinsics.regexp_proto {
        return Ok(Value::UNDEFINED);
    }
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::RegExp) {
        return Err(vm.make_type_error("RegExp.prototype flag getter requires a RegExp"));
    }
    let flags = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::RegExpCell)).flags };
    Ok(Value::from_bool((flags & flag_bit) != 0))
}

/// ES2024 §20.5.1 `Error(message[, options])` & `NativeError(message[, options])`.
pub(crate) fn builtin_error_ctor(
    vm: &mut Vm,
    id: BuiltinId,
    args: &[Value],
) -> Result<Value, Value> {
    let arg0 = args.first().copied().unwrap_or(Value::UNDEFINED);
    let arg1 = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let (proto, name) = match id {
        BuiltinId::TypeErrorCtor => (vm.roots.intrinsics.type_error_proto, "TypeError"),
        BuiltinId::RangeErrorCtor => (vm.roots.intrinsics.range_error_proto, "RangeError"),
        BuiltinId::ReferenceErrorCtor => (vm.roots.intrinsics.reference_error_proto, "ReferenceError"),
        BuiltinId::SyntaxErrorCtor => (vm.roots.intrinsics.syntax_error_proto, "SyntaxError"),
        BuiltinId::EvalErrorCtor | BuiltinId::URIErrorCtor => {
            let err_name = if id == BuiltinId::EvalErrorCtor { "EvalError" } else { "URIError" };
            let g = Value::from_object(vm.roots.intrinsics.global_obj);
            let a_ctor = vm.roots.atoms.intern(err_name);
            let ctor_v = get_prop_by_atom(vm, g, a_ctor);
            let p = if ctor_v.is_object() {
                let pv = get_prop_by_atom(vm, ctor_v, vm.wk.prototype);
                pv.as_ptr()
                    .filter(|_| pv.is_object())
                    .unwrap_or(vm.roots.intrinsics.error_proto)
            } else {
                vm.roots.intrinsics.error_proto
            };
            (p, err_name)
        }
        _ => (vm.roots.intrinsics.error_proto, "Error"),
    };
    let r_proto = vm.push_root(Value::from_object(proto));
    let r_opts = vm.push_root(arg1);
    let msg_opt = if arg0.is_undefined() {
        None
    } else {
        Some(to_string_val(vm, arg0).inspect_err(|_| vm.pop_roots(r_proto))?)
    };
    let proto_live = vm.root_at(r_proto).as_ptr().unwrap();
    let obj = alloc_object_with_proto(vm, proto_live, 4).map_err(|_| {
        vm.pop_roots(r_proto);
        vm.make_range_error("oom")
    })?;
    let r_obj = vm.push_root(Value::from_object(obj));
    let a_err = vm.roots.atoms.intern_internal("\0@error");
    let _ = put_own_prop_unchecked(vm, vm.root_at(r_obj).as_ptr().unwrap(), a_err, Value::TRUE);
    if let Some(ref m) = msg_opt {
        let ms = vm.alloc_str(m).map_err(|_| {
            vm.pop_roots(r_proto);
            vm.make_range_error("oom")
        })?;
        def_non_enum_data(vm, vm.root_at(r_obj), "message", Value::from_string(ms))
            .inspect_err(|_| vm.pop_roots(r_proto))?;
    }
    let stack_str =
        crate::stack_trace::format_stack_trace(vm, name, msg_opt.as_deref().unwrap_or(""), None);
    let ss = vm.alloc_str(&stack_str).map_err(|_| {
        vm.pop_roots(r_proto);
        vm.make_range_error("oom")
    })?;
    def_non_enum_data(vm, vm.root_at(r_obj), "stack", Value::from_string(ss))
        .inspect_err(|_| vm.pop_roots(r_proto))?;
    // ES2022 InstallErrorCause(O, options)
    let opts_v = vm.root_at(r_opts);
    if opts_v.is_object() {
        let a_cause = vm.roots.atoms.intern("cause");
        if crate::object_es2024::has_prop_result(vm, opts_v, a_cause)
            .inspect_err(|_| vm.pop_roots(r_proto))?
        {
            let opts_v = vm.root_at(r_opts);
            let cv = get_prop_result(vm, opts_v, a_cause, None)
                .inspect_err(|_| vm.pop_roots(r_proto))?;
            def_non_enum_data(vm, vm.root_at(r_obj), "cause", cv)
                .inspect_err(|_| vm.pop_roots(r_proto))?;
        }
    }
    let out = vm.root_at(r_obj);
    vm.pop_roots(r_proto);
    Ok(out)
}

/// ES2024 §21.4.4.45 `Date.prototype[Symbol.toPrimitive](hint)`
pub(crate) fn builtin_date_to_primitive(vm: &mut Vm, this: Value, hint: Value) -> Result<Value, Value> {
    if !this.is_object() {
        return Err(vm.make_type_error("Date.prototype[Symbol.toPrimitive] called on non-object"));
    }
    if !hint.is_string() {
        return Err(vm.make_type_error("Invalid hint for Date.prototype[Symbol.toPrimitive]"));
    }
    let s = unsafe { crate::string::heap_string_to_rust(&vm.heap, hint.as_ptr().unwrap()) };
    let order = match s.as_str() {
        "string" | "default" => [vm.wk.to_string, vm.wk.value_of],
        "number" => [vm.wk.value_of, vm.wk.to_string],
        _ => return Err(vm.make_type_error("Invalid hint for Date.prototype[Symbol.toPrimitive]")),
    };
    let saved = vm.push_root(this);
    for method_atom in order {
        let method = get_prop_result(vm, vm.root_at(saved), method_atom, None)
            .inspect_err(|_| vm.pop_roots(saved))?;
        if is_callable(vm, method) {
            let res = vm
                .call_value(method, vm.root_at(saved), &[])
                .inspect_err(|_| vm.pop_roots(saved))?;
            if !res.is_object() {
                vm.pop_roots(saved);
                return Ok(res);
            }
        }
    }
    vm.pop_roots(saved);
    Err(vm.make_type_error("Cannot convert Date to primitive value"))
}

/// ES2024 §20.2.3.4 `Function.prototype[Symbol.hasInstance](V)`
fn builtin_function_has_instance(vm: &mut Vm, this: Value, v: Value) -> Result<Value, Value> {
    if !is_callable(vm, this) || !v.is_object() {
        return Ok(Value::FALSE);
    }
    let mut ctor = this;
    // Unwrap BoundFunction target chain per OrdinaryHasInstance step 2.
    for _ in 0..64 {
        let Some(ptr) = ctor.as_ptr() else { break };
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        if hdr.kind() != Some(CellKind::NativeFn) {
            break;
        }
        let (extra, cap) = unsafe {
            let nf = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::NativeFnCell);
            (nf.header.extra, nf.bound_cap)
        };
        if BuiltinId::from_u32(extra) != BuiltinId::BoundCallback {
            break;
        }
        if let Some(crate::callbacks::BoundCallback::BoundFn { target, .. }) =
            vm.roots.bound_callbacks.get(cap as usize)
        {
            ctor = *target;
        } else {
            break;
        }
    }
    let r_v = vm.push_root(v);
    let p_val = get_prop_result(vm, ctor, vm.wk.prototype, None).inspect_err(|_| vm.pop_roots(r_v))?;
    if !p_val.is_object() {
        vm.pop_roots(r_v);
        return Err(vm.make_type_error("Function has non-object prototype in instanceof check"));
    }
    let r_target = vm.push_root(p_val);
    let mut cur = vm.root_at(r_v);
    for _ in 0..4096 {
        let next = if crate::proxy::is_proxy(vm, cur) {
            let p = cur.as_ptr().unwrap();
            crate::proxy::proxy_get_proto(vm, p).inspect_err(|_| vm.pop_roots(r_v))?
        } else {
            let p = prototype_of(vm, cur);
            if p.is_null() { Value::NULL } else { Value::from_object(p) }
        };
        if next.is_null() || !next.is_object() {
            vm.pop_roots(r_v);
            return Ok(Value::FALSE);
        }
        if next == vm.root_at(r_target) {
            vm.pop_roots(r_v);
            return Ok(Value::TRUE);
        }
        cur = next;
    }
    vm.pop_roots(r_v);
    Ok(Value::FALSE)
}

pub(crate) fn def_attrs_oom(
    vm: &mut Vm,
    target: HeapPtr32,
    name: &str,
    val: Value,
    w: bool,
    e: bool,
    c: bool,
) -> Result<(), ibex_heap::OutOfMemory> {
    let saved = vm.push_root(Value::from_object(target));
    let r_val = vm.push_root(val);
    let op = vm.roots.intrinsics.object_proto;
    let desc = alloc_object_with_proto(vm, op, 4)?;
    let r_d = vm.push_root(Value::from_object(desc));
    let a_v = vm.roots.atoms.intern("value");
    let a_w = vm.roots.atoms.intern("writable");
    let a_e = vm.roots.atoms.intern("enumerable");
    let a_c = vm.roots.atoms.intern("configurable");
    put_own_prop_unchecked(vm, vm.root_at(r_d).as_ptr().unwrap(), a_v, vm.root_at(r_val))?;
    put_own_prop_unchecked(vm, vm.root_at(r_d).as_ptr().unwrap(), a_w, Value::from_bool(w))?;
    put_own_prop_unchecked(vm, vm.root_at(r_d).as_ptr().unwrap(), a_e, Value::from_bool(e))?;
    put_own_prop_unchecked(vm, vm.root_at(r_d).as_ptr().unwrap(), a_c, Value::from_bool(c))?;
    let key_v = if let Some(sym) = crate::collections::parse_symbol_prop_key(name) {
        Value::from_symbol(sym)
    } else {
        Value::from_string(vm.alloc_ascii(name.as_bytes())?)
    };
    let _ = crate::descriptor::builtin_define_property(
        vm,
        vm.root_at(saved),
        key_v,
        vm.root_at(r_d),
    );
    vm.pop_roots(saved);
    Ok(())
}

/// Wire ES2024 Wave C intrinsics (`Date.prototype[Symbol.toPrimitive]`,
/// `Function.prototype[Symbol.hasInstance]`, `Array.prototype[Symbol.unscopables]`,
/// `%AsyncIteratorPrototype%`, `%AsyncGeneratorPrototype%`, `%AsyncGeneratorFunction%.prototype`,
/// `%AsyncFunction%.prototype`, and standard `[Symbol.toStringTag]` properties).
pub(crate) fn init_wave_intrinsics(vm: &mut Vm) -> Result<(), ibex_heap::OutOfMemory> {
    let sym_toprim_k = crate::collections::symbol_to_prop_key(crate::collections::SYM_TO_PRIMITIVE);
    let sym_has_inst_k = crate::collections::symbol_to_prop_key(crate::collections::SYM_HAS_INSTANCE);
    let sym_tag_k = crate::collections::symbol_to_prop_key(crate::collections::SYM_TO_STRING_TAG);
    let sym_async_iter_k =
        crate::collections::symbol_to_prop_key(crate::collections::SYM_ASYNC_ITERATOR);
    let sym_unscopables_k =
        crate::collections::symbol_to_prop_key(crate::collections::SYM_UNSCOPABLES);

    // Date.prototype[Symbol.toPrimitive] is installed by init_date_subsys when Date is linked.
    let _ = sym_toprim_k;

    // Function.prototype[Symbol.hasInstance] (writable: false, enumerable: false, configurable: false)
    let fn_hi = crate::object::alloc_native_fn(
        vm,
        BuiltinId::FunctionHasInstance as u32,
        "[Symbol.hasInstance]",
        0,
    )?;
    let fp = vm.roots.intrinsics.function_proto;
    def_attrs_oom(vm, fp, &sym_has_inst_k, Value::from_object(fn_hi), false, false, false)?;

    // Array.prototype[Symbol.unscopables]
    let unsc = alloc_object_with_proto(vm, HeapPtr32::NULL, 16)?;
    let r_unsc = vm.push_root(Value::from_object(unsc));
    for key in [
        "at",
        "copyWithin",
        "entries",
        "fill",
        "find",
        "findIndex",
        "findLast",
        "findLastIndex",
        "flat",
        "flatMap",
        "includes",
        "keys",
        "toReversed",
        "toSorted",
        "toSpliced",
        "values",
    ] {
        let a = vm.roots.atoms.intern(key);
        put_own_prop_unchecked(vm, vm.root_at(r_unsc).as_ptr().unwrap(), a, Value::TRUE)?;
    }
    let ap = vm.roots.intrinsics.array_proto;
    let unsc_v = vm.root_at(r_unsc);
    def_attrs_oom(vm, ap, &sym_unscopables_k, unsc_v, false, false, true)?;
    vm.pop_roots(r_unsc);

    // %AsyncIteratorPrototype%, %AsyncGeneratorPrototype%, %AsyncGeneratorFunction%.prototype, %AsyncFunction%.prototype
    let op = vm.roots.intrinsics.object_proto;
    let async_iter_proto = alloc_object_with_proto(vm, op, 2)?;
    let r_aip = vm.push_root(Value::from_object(async_iter_proto));
    let fn_ai = crate::object::alloc_native_fn(
        vm,
        BuiltinId::AsyncIteratorReturnThis as u32,
        "[Symbol.asyncIterator]",
        0,
    )?;
    def_attrs_oom(
        vm,
        vm.root_at(r_aip).as_ptr().unwrap(),
        &sym_async_iter_k,
        Value::from_object(fn_ai),
        true,
        false,
        true,
    )?;
    let async_gen_proto = alloc_object_with_proto(vm, vm.root_at(r_aip).as_ptr().unwrap(), 8)?;
    let r_agp = vm.push_root(Value::from_object(async_gen_proto));
    for m in ["next", "return", "throw"] {
        let f = crate::object::alloc_native_fn(vm, BuiltinId::AsyncGeneratorProtoMethod as u32, m, 0)?;
        def_attrs_oom(vm, vm.root_at(r_agp).as_ptr().unwrap(), m, Value::from_object(f), true, false, true)?;
    }
    let ag_tag = vm.alloc_ascii(b"AsyncGenerator")?;
    def_attrs_oom(
        vm,
        vm.root_at(r_agp).as_ptr().unwrap(),
        &sym_tag_k,
        Value::from_string(ag_tag),
        false,
        false,
        true,
    )?;
    let fp = vm.roots.intrinsics.function_proto;
    let async_gen_fn_proto = alloc_object_with_proto(vm, fp, 4)?;
    let r_agfp = vm.push_root(Value::from_object(async_gen_fn_proto));
    let agp_v = vm.root_at(r_agp);
    def_attrs_oom(vm, vm.root_at(r_agfp).as_ptr().unwrap(), "prototype", agp_v, false, false, true)?;
    let agfp_v = vm.root_at(r_agfp);
    def_attrs_oom(vm, vm.root_at(r_agp).as_ptr().unwrap(), "constructor", agfp_v, false, false, true)?;
    let agfp_tag = vm.alloc_ascii(b"AsyncGeneratorFunction")?;
    def_attrs_oom(vm, vm.root_at(r_agfp).as_ptr().unwrap(), &sym_tag_k, Value::from_string(agfp_tag), false, false, true)?;
    let agf_ctor = crate::object::alloc_native_fn(vm, BuiltinId::FunctionCtor as u32, "AsyncGeneratorFunction", 0)?;
    let r_agfc = vm.push_root(Value::from_object(agf_ctor));
    def_attrs_oom(vm, vm.root_at(r_agfc).as_ptr().unwrap(), "prototype", vm.root_at(r_agfp), false, false, false)?;
    def_attrs_oom(vm, vm.root_at(r_agfp).as_ptr().unwrap(), "constructor", vm.root_at(r_agfc), false, false, true)?;
    let a_agfp = vm.roots.atoms.intern_internal(crate::es2024_ops::ASYNC_GEN_FN_PROTO_KEY);
    let fp = vm.roots.intrinsics.function_proto;
    put_own_prop_unchecked(vm, fp, a_agfp, vm.root_at(r_agfp))?;

    let fp = vm.roots.intrinsics.function_proto;
    let async_fn_proto = alloc_object_with_proto(vm, fp, 4)?;
    let r_afp = vm.push_root(Value::from_object(async_fn_proto));
    let afp_tag = vm.alloc_ascii(b"AsyncFunction")?;
    def_attrs_oom(vm, vm.root_at(r_afp).as_ptr().unwrap(), &sym_tag_k, Value::from_string(afp_tag), false, false, true)?;
    let af_ctor = crate::object::alloc_native_fn(vm, BuiltinId::FunctionCtor as u32, "AsyncFunction", 0)?;
    let r_afc = vm.push_root(Value::from_object(af_ctor));
    def_attrs_oom(vm, vm.root_at(r_afc).as_ptr().unwrap(), "prototype", vm.root_at(r_afp), false, false, false)?;
    def_attrs_oom(vm, vm.root_at(r_afp).as_ptr().unwrap(), "constructor", vm.root_at(r_afc), false, false, true)?;
    let a_afp = vm.roots.atoms.intern_internal(crate::es2024_ops::ASYNC_FN_PROTO_KEY);
    let fp = vm.roots.intrinsics.function_proto;
    put_own_prop_unchecked(vm, fp, a_afp, vm.root_at(r_afp))?;
    vm.pop_roots(r_aip);

    // Standard [Symbol.toStringTag] values ({ writable: false, enumerable: false, configurable: true })
    for i in 0..10usize {
        let (target, tag) = match i {
            0 => (vm.roots.intrinsics.math_obj, "Math"),
            1 => (vm.roots.intrinsics.promise_proto, "Promise"),
            2 => (vm.roots.intrinsics.map_proto, "Map"),
            3 => (vm.roots.intrinsics.set_proto, "Set"),
            4 => (vm.roots.intrinsics.weakmap_proto, "WeakMap"),
            5 => (vm.roots.intrinsics.weakset_proto, "WeakSet"),
            6 => (vm.roots.intrinsics.array_buffer_proto, "ArrayBuffer"),
            7 => (vm.roots.intrinsics.symbol_proto, "Symbol"),
            8 => (vm.roots.intrinsics.bigint_proto, "BigInt"),
            _ => (vm.roots.intrinsics.weakref_proto, "WeakRef"),
        };
        if target.is_null() {
            continue;
        }
        let r_t = vm.push_root(Value::from_object(target));
        let tag_s = vm.alloc_ascii(tag.as_bytes())?;
        def_attrs_oom(vm, vm.root_at(r_t).as_ptr().unwrap(), &sym_tag_k, Value::from_string(tag_s), false, false, true)?;
        vm.pop_roots(r_t);
    }
    // Reflect[Symbol.toStringTag] = "Reflect" & DataView.prototype[Symbol.toStringTag] = "DataView"
    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let a_reflect = vm.roots.atoms.intern("Reflect");
    let refl_v = get_prop_by_atom(vm, g, a_reflect);
    if refl_v.is_object() {
        let r_t = vm.push_root(refl_v);
        let tag_s = vm.alloc_ascii(b"Reflect")?;
        def_attrs_oom(vm, vm.root_at(r_t).as_ptr().unwrap(), &sym_tag_k, Value::from_string(tag_s), false, false, true)?;
        vm.pop_roots(r_t);
    }
    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let a_dv = vm.roots.atoms.intern("DataView");
    let dv_v = get_prop_by_atom(vm, g, a_dv);
    if dv_v.is_object() {
        let dvp_v = get_prop_by_atom(vm, dv_v, vm.wk.prototype);
        if dvp_v.is_object() {
            let r_t = vm.push_root(dvp_v);
            let tag_s = vm.alloc_ascii(b"DataView")?;
            def_attrs_oom(vm, vm.root_at(r_t).as_ptr().unwrap(), &sym_tag_k, Value::from_string(tag_s), false, false, true)?;
            vm.pop_roots(r_t);
        }
    }
    // ES2024 primitive wrapper prototypes carry default [[NumberData]]/[[BooleanData]]/[[StringData]]
    let a_pv = vm.roots.atoms.intern_internal(crate::es2024_ops::PRIM_VALUE_KEY);
    let np = vm.roots.intrinsics.number_proto;
    put_own_prop_unchecked(vm, np, a_pv, Value::from_f64(0.0))?;
    let bp = vm.roots.intrinsics.boolean_proto;
    put_own_prop_unchecked(vm, bp, a_pv, Value::FALSE)?;
    let empty_s = vm.get_empty_str()?;
    let sp = vm.roots.intrinsics.string_proto;
    put_own_prop_unchecked(vm, sp, a_pv, Value::from_string(empty_s))?;
    Ok(())
}

#[allow(dead_code)]
fn _keep_imports(_: CellHeader, _: CellKind, _: fn(&mut Vm, HeapPtr32, u32, Value) -> Result<(), ibex_heap::OutOfMemory>) {
    let _ = put_own_prop_unchecked;
}
