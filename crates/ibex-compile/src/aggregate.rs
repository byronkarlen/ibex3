//! Literal packing and constructor/prototype assembly.

use std::collections::HashSet;

use ibex_bc::{LiteralConst, Opcode};
use oxc_ast::ast::*;

use crate::{
    CompileError, Result,
    lower::{Key, Lower},
    resumable::{array_suspends, object_suspends},
};

pub(crate) fn is_anon_fn_or_class(expr: &Expression<'_>) -> bool {
    match expr {
        Expression::ParenthesizedExpression(p) => is_anon_fn_or_class(&p.expression),
        Expression::ArrowFunctionExpression(_) => true,
        Expression::FunctionExpression(f) => f.id.is_none(),
        Expression::ClassExpression(c) => c.id.is_none(),
        _ => false,
    }
}

fn js_f64_to_string(n: f64) -> String {
    if n.is_nan() {
        return "NaN".to_owned();
    }
    if n == 0.0 {
        return "0".to_owned();
    }
    if n.is_infinite() {
        return if n.is_sign_positive() {
            "Infinity".to_owned()
        } else {
            "-Infinity".to_owned()
        };
    }
    let i = n as i64;
    if (i as f64) == n && i.unsigned_abs() < 1_000_000_000_000_000 {
        return i.to_string();
    }
    let neg = n.is_sign_negative();
    let abs = n.abs();
    let sci = format!("{abs:e}");
    let (mantissa, exp_str) = sci.split_once('e').expect("scientific format contains 'e'");
    let exp: i32 = exp_str.parse().expect("valid exponent");
    let mut digits = String::with_capacity(24);
    for b in mantissa.bytes() {
        if b != b'.' {
            digits.push(b as char);
        }
    }
    let k = digits.len() as i32;
    let dec_exp = exp + 1;
    let mut out = String::with_capacity(32);
    if neg {
        out.push('-');
    }
    if k <= dec_exp && dec_exp <= 21 {
        out.push_str(&digits);
        for _ in 0..(dec_exp - k) {
            out.push('0');
        }
    } else if dec_exp > 0 && dec_exp <= 21 {
        let split = dec_exp as usize;
        out.push_str(&digits[..split]);
        out.push('.');
        out.push_str(&digits[split..]);
    } else if dec_exp > -6 && dec_exp <= 0 {
        out.push_str("0.");
        for _ in 0..(-dec_exp) {
            out.push('0');
        }
        out.push_str(&digits);
    } else {
        out.push_str(&digits[..1]);
        if k > 1 {
            out.push('.');
            out.push_str(&digits[1..]);
        }
        out.push('e');
        out.push(if exp >= 0 { '+' } else { '-' });
        out.push_str(&exp.unsigned_abs().to_string());
    }
    out
}

pub(crate) fn static_key(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        PropertyKey::StringLiteral(s) => core::str::from_utf8(s.value.as_bytes())
            .ok()
            .map(str::to_owned),
        PropertyKey::NumericLiteral(n) => Some(js_f64_to_string(n.value)),
        _ => None,
    }
}

impl<'a> Lower<'_, '_, 'a> {
    pub fn property_key(&mut self, key: &PropertyKey<'a>) -> Result<Key> {
        if let Some(name) = static_key(key) {
            Ok(Key::Id(self.atom(&name)?))
        } else if let Some(expression) = key.as_expression() {
            Ok(Key::Register(self.expr(expression)?))
        } else {
            Err(CompileError::new("private property keys are unsupported"))
        }
    }

    pub fn object(&mut self, object: &ObjectExpression<'a>, dst: u8) -> Result<()> {
        if self.is_resumable() && object_suspends(object) {
            return self.resumable_object(object, dst);
        }
        let mut keys = HashSet::new();
        let pack = object.properties.len() <= 64
            && object.properties.iter().all(|property| {
                let ObjectPropertyKind::ObjectProperty(p) = property else {
                    return false;
                };
                p.kind == PropertyKind::Init
                    && static_key(&p.key).is_some_and(|key| key != "__proto__" && keys.insert(key))
            });
        if pack {
            let mut entries = Vec::new();
            let mut dynamic = Vec::new();
            for (index, property) in object.properties.iter().enumerate() {
                let ObjectPropertyKind::ObjectProperty(p) = property else {
                    unreachable!()
                };
                let key = self.module.intern_string(&static_key(&p.key).unwrap());
                let value = self.literal(&p.value).unwrap_or_else(|| {
                    dynamic.push((index as u8, &p.value));
                    LiteralConst::Undefined
                });
                entries.push((key, value));
            }
            self.pools.object()?;
            let template = self.module.add_obj_template(entries);
            self.emit_u16(Opcode::NewObjectWithBuffer, dst, template);
            for (slot, expression) in dynamic {
                let mark = self.mark();
                let value = self.expr(expression)?;
                self.emit(Opcode::PutOwnBySlot, &[dst, slot, value]);
                self.release(mark);
            }
        } else {
            self.emit(
                Opcode::NewObject,
                &[dst, object.properties.len().min(255) as u8],
            );
            for property in &object.properties {
                let mark = self.mark();
                match property {
                    ObjectPropertyKind::ObjectProperty(p) => {
                        let key = self.property_key(&p.key)?;
                        if p.computed
                            && let Key::Register(reg) = key
                        {
                            // ES2024: ToPropertyKey(computedKey) BEFORE evaluating value!
                            self.call_builtin(reg, 549, &[reg])?;
                        }
                        let value = self.expr(&p.value)?;
                        if p.computed
                            && let Key::Register(kreg) = key
                            && (p.kind != PropertyKind::Init
                                || p.method
                                || is_anon_fn_or_class(&p.value))
                        {
                            let pre = self.alloc()?;
                            match p.kind {
                                PropertyKind::Get => self.string(pre, "get"),
                                PropertyKind::Set => self.string(pre, "set"),
                                PropertyKind::Init => self.string(pre, ""),
                            }
                            let ign = self.alloc()?;
                            self.call_builtin(ign, 563, &[value, kreg, pre])?;
                        }
                        if p.kind != PropertyKind::Init {
                            self.define_accessor(dst, key, value, p.kind == PropertyKind::Get)?;
                        } else if !p.computed
                            && !p.method
                            && !p.shorthand
                            && static_key(&p.key).as_deref() == Some("__proto__")
                        {
                            let set_proto = self.ir.label();
                            let skip_proto = self.ir.label();
                            let null_r = self.alloc()?;
                            self.emit(Opcode::LoadNull, &[null_r]);
                            self.ir
                                .branch(Opcode::JStrictEq, &[value, null_r], set_proto);
                            self.branch_is_object_or_fn(value, set_proto)?;
                            self.ir.jump(skip_proto);
                            self.ir.bind(set_proto);
                            let ignored = self.alloc()?;
                            self.call_builtin(
                                ignored,
                                crate::class::BUILTIN_OBJECT_SET_PROTO,
                                &[dst, value],
                            )?;
                            self.ir.bind(skip_proto);
                        } else {
                            let key_reg = match key {
                                Key::Register(reg) => reg,
                                Key::Id(atom) => {
                                    let reg = self.alloc()?;
                                    let [a, b] = atom.to_le_bytes();
                                    self.emit(Opcode::LoadStr, &[reg, a, b, 0, 0]);
                                    reg
                                }
                            };
                            let ignored = self.alloc()?;
                            self.call_builtin(ignored, 571, &[dst, key_reg, value])?;
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(p) => {
                        let value = self.expr(&p.argument)?;
                        let ignored = self.alloc()?;
                        self.call_builtin(
                            ignored,
                            crate::class::BUILTIN_COPY_DATA_PROPERTIES,
                            &[dst, value],
                        )?;
                    }
                }
                self.release(mark);
            }
        }
        if self.analysis.obj_home_spans.contains(&object.span.start) {
            self.store_synth(crate::scope::SynthId::HomeObject(object.span.start), dst)?;
        }
        Ok(())
    }

    pub(crate) fn define_accessor(
        &mut self,
        dst: u8,
        key: Key,
        value: u8,
        get: bool,
    ) -> Result<()> {
        let object = self.alloc()?;
        self.get_global(object, "Object")?;
        let define = self.alloc()?;
        self.get_id(define, object, "defineProperty")?;
        let key = match key {
            Key::Register(reg) => reg,
            Key::Id(atom) => {
                let reg = self.alloc()?;
                let [a, b] = atom.to_le_bytes();
                self.emit(Opcode::LoadStr, &[reg, a, b, 0, 0]);
                reg
            }
        };
        let descriptor = self.alloc()?;
        self.emit(Opcode::NewObject, &[descriptor, 3]);
        self.put_id(descriptor, if get { "get" } else { "set" }, value)?;
        let flag = self.alloc()?;
        self.emit(Opcode::LoadTrue, &[flag]);
        self.put_id(descriptor, "enumerable", flag)?;
        self.put_id(descriptor, "configurable", flag)?;
        let ignored = self.alloc()?;
        self.call_registers(ignored, define, Some(object), &[dst, key, descriptor])?;
        Ok(())
    }

    pub fn array(&mut self, array: &ArrayExpression<'a>, dst: u8) -> Result<()> {
        if self.is_resumable() && array_suspends(array) {
            return self.resumable_array(array, dst);
        }
        let values = array
            .elements
            .iter()
            .map(|e| e.as_expression().and_then(|e| self.literal(e)))
            .collect::<Option<Vec<_>>>();
        if let Some(values) = values {
            self.pools.array()?;
            let template = self.module.add_arr_template(values);
            self.emit_u16(Opcode::NewArrayWithBuffer, dst, template);
            return Ok(());
        }
        let holes = array
            .elements
            .iter()
            .any(|e| matches!(e, ArrayExpressionElement::Elision(_)));
        let spread = array
            .elements
            .iter()
            .any(|e| matches!(e, ArrayExpressionElement::SpreadElement(_)));
        if !holes && !spread && array.elements.len() >= 2 && array.elements.len() <= 16 {
            let mut const_count = 0usize;
            let mut all_const_nums = true;
            let mut parsed = Vec::with_capacity(array.elements.len());
            for elem in &array.elements {
                let expr = elem.to_expression();
                if let Some(lit) = self.literal(expr) {
                    const_count += 1;
                    if !matches!(lit, LiteralConst::F64(_)) {
                        all_const_nums = false;
                    }
                    parsed.push(Ok(lit));
                } else {
                    parsed.push(Err(expr));
                }
            }
            if const_count >= 2 && all_const_nums {
                let template_vals: Vec<LiteralConst> = parsed
                    .iter()
                    .map(|entry| match entry {
                        Ok(lit) => *lit,
                        Err(_) => LiteralConst::F64(0.0),
                    })
                    .collect();
                self.pools.array()?;
                let template = self.module.add_arr_template(template_vals);
                self.emit_u16(Opcode::NewArrayWithBuffer, dst, template);
                for (index, entry) in parsed.into_iter().enumerate() {
                    if let Err(expr) = entry {
                        let mark = self.mark();
                        let value = self.expr(expr)?;
                        let key = self.alloc()?;
                        self.number(key, index as f64)?;
                        self.emit(Opcode::PutByVal, &[dst, key, value]);
                        self.release(mark);
                    }
                }
                return Ok(());
            }
        }
        let capacity = u16::try_from(array.elements.len())
            .map_err(|_| CompileError::new("dynamic array literal exceeds 65535 elements"))?;
        self.emit_u16(Opcode::NewArray, dst, capacity);
        if spread {
            for element in &array.elements {
                let mark = self.mark();
                match element {
                    ArrayExpressionElement::Elision(_) => {
                        let length = self.alloc()?;
                        self.emit(Opcode::GetLength, &[length, dst]);
                        self.emit(Opcode::AddI8N, &[length, length, 1]);
                        self.put_id(dst, "length", length)?;
                    }
                    ArrayExpressionElement::SpreadElement(e) => {
                        let value = self.expr(&e.argument)?;
                        self.append_iterable(dst, value)?;
                    }
                    e => {
                        let value = self.expr(e.to_expression())?;
                        self.emit(Opcode::ArrayPush, &[dst, value]);
                    }
                }
                self.release(mark);
            }
            return Ok(());
        }
        for (index, element) in array.elements.iter().enumerate() {
            let mark = self.mark();
            match element {
                ArrayExpressionElement::Elision(_) => {}
                ArrayExpressionElement::SpreadElement(_) => unreachable!(),
                expression => {
                    let value = self.expr(expression.to_expression())?;
                    if holes {
                        let key = self.alloc()?;
                        self.number(key, index as f64)?;
                        self.emit(Opcode::PutByVal, &[dst, key, value]);
                    } else {
                        self.emit(Opcode::ArrayPush, &[dst, value]);
                    }
                }
            }
            self.release(mark);
        }
        if holes {
            let mark = self.mark();
            let length = self.alloc()?;
            self.number(length, array.elements.len() as f64)?;
            self.put_id(dst, "length", length)?;
            self.release(mark);
        }
        Ok(())
    }
}
