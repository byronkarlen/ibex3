//! Literal packing and constructor/prototype assembly.

use std::collections::HashSet;

use ibex_bc::{LiteralConst, Opcode};
use oxc_ast::ast::*;

use crate::{
    CompileError, Result,
    lower::{Key, Lower},
};

pub(crate) fn static_key(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        PropertyKey::StaticStringLiteral(s) => Some(s.value.display().to_string()),
        PropertyKey::StaticNumericLiteral(n) => Some(n.value.to_string()),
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
        let mut keys = HashSet::new();
        let pack = object.properties.len() <= 64
            && object.properties.iter().all(|property| {
                let ObjectPropertyKind::ObjectProperty(p) = property else {
                    return false;
                };
                static_key(&p.key).is_some_and(|key| key != "__proto__" && keys.insert(key))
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
                        let value = self.expr(&p.value)?;
                        if static_key(&p.key).as_deref() == Some("__proto__") && !p.shorthand {
                            let object_builtin = self.alloc()?;
                            self.get_global(object_builtin, "Object")?;
                            let setter = self.alloc()?;
                            self.get_id(setter, object_builtin, "setPrototypeOf")?;
                            let ignored = self.alloc()?;
                            self.call_registers(
                                ignored,
                                setter,
                                Some(object_builtin),
                                &[dst, value],
                            )?;
                        } else {
                            self.put_key(dst, &key, value)?;
                        }
                    }
                    ObjectPropertyKind::MethodProperty(p) => {
                        let key = self.property_key(&p.key)?;
                        let value = self.alloc()?;
                        self.closure(
                            value,
                            self.analysis.function_ids[&p.value.scope_id.get().unwrap()],
                        )?;
                        if p.kind == ObjectMethodKind::Method {
                            self.put_key(dst, &key, value)?;
                        } else {
                            self.define_accessor(dst, key, value, p.kind == ObjectMethodKind::Get)?;
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(p) => {
                        let value = self.expr(&p.argument)?;
                        let object = self.alloc()?;
                        self.get_global(object, "Object")?;
                        let assign = self.alloc()?;
                        self.get_id(assign, object, "assign")?;
                        let ignored = self.alloc()?;
                        self.call_registers(ignored, assign, Some(object), &[dst, value])?;
                    }
                }
                self.release(mark);
            }
        }
        Ok(())
    }

    fn define_accessor(&mut self, dst: u8, key: Key, value: u8, get: bool) -> Result<()> {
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

    pub fn class(&mut self, class: &Class<'a>, dst: u8) -> Result<()> {
        if !class.decorators.is_empty() {
            return Err(CompileError::new("class decorators are unsupported"));
        }
        if class.heritage.is_some() {
            return Err(CompileError::new(
                "class inheritance requires super/new.target lowering",
            ));
        }
        let id = self.analysis.constructors[&class.span.start];
        self.closure(dst, id)?;
        if let Some(binding) = &class.id {
            self.init_binding(binding.symbol_id.get(), binding.name.as_str(), dst)?;
        }
        let prototype = self.alloc()?;
        self.emit(Opcode::NewObject, &[prototype, 4]);
        self.put_id(dst, "prototype", prototype)?;
        self.put_id(prototype, "constructor", dst)?;
        let mark = self.mark();
        for element in &class.body.body {
            match element {
                ClassElement::MethodDefinition(method)
                    if method.kind == MethodDefinitionKind::Constructor => {}
                ClassElement::MethodDefinition(method) => {
                    if method.kind != MethodDefinitionKind::Method {
                        return Err(CompileError::new("class accessors are unsupported"));
                    }
                    let key = self.property_key(&method.key)?;
                    let closure = self.alloc()?;
                    self.closure(
                        closure,
                        self.analysis.function_ids[&method.value.scope_id.get().unwrap()],
                    )?;
                    self.put_key(if method.r#static { dst } else { prototype }, &key, closure)?;
                }
                ClassElement::PropertyDefinition(field) if field.r#static => {
                    let key = self.property_key(&field.key)?;
                    let value = self.alloc()?;
                    if let Some(init) = &field.value {
                        self.expr_into(init, value)?;
                    } else {
                        self.emit(Opcode::LoadUndef, &[value]);
                    }
                    self.put_key(dst, &key, value)?;
                }
                ClassElement::TSIndexSignature(_) => {}
                _ => {
                    return Err(CompileError::new(
                        "instance fields and class static blocks are unsupported",
                    ));
                }
            }
            self.release(mark);
        }
        Ok(())
    }
}
