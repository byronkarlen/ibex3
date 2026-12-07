//! Direct AST-to-IR lowering for the React 18/19 Automatic JSX runtime
//! (`JsxRuntime::Automatic { import_source }` -> `jsx` / `jsxs` / `Fragment` from
//! `<import_source>/jsx-runtime` with exact original `.tsx` source spans).
//!
//! @ref LLP 0006.003#3-automatic-jsx-runtime-jsx-automatic — automatic JSX AST lowering

use std::collections::HashSet;

use ibex_bc::Opcode;
use oxc_ast::ast::*;

use crate::{
    Result,
    class::BUILTIN_OBJECT_ASSIGN,
    lower::Lower,
    resumable::{jsx_children_suspend, jsx_element_suspends},
    scope::SynthId,
    ts::{clean_jsx_text_pub, decode_html_entities},
};

impl<'a> Lower<'_, '_, 'a> {
    /// Load `jsx`, `jsxs`, or `Fragment` from the module's injected `<import_source>/jsx-runtime` namespace.
    fn load_jsx_runtime_export(&mut self, dst: u8, rt_mod: usize, name: &str) -> Result<()> {
        let mark = self.mark();
        let mods = self.synth_reg(SynthId::ModulesArray)?;
        let idx = self.alloc()?;
        self.number(idx, rt_mod as f64)?;
        let ns = self.alloc()?;
        self.emit(Opcode::GetByVal, &[ns, mods, idx]);
        self.get_id(dst, ns, name)?;
        self.release(mark);
        Ok(())
    }

    /// Lower `<Tag key={k} a={1}>{c1}{c2}</Tag>` to `jsx(Tag, props, k)` / `jsxs(Tag, props, k)`.
    pub(crate) fn jsx_element_automatic(
        &mut self,
        el: &JSXElement<'a>,
        rt_mod: usize,
        dst: u8,
    ) -> Result<()> {
        let suspends = self.is_resumable() && jsx_element_suspends(el);
        let mark = self.mark();

        // Count meaningful static children to decide `jsx` (0 or 1 child) vs `jsxs` (>=2 or spread).
        let (use_jsxs, has_children) = classify_auto_children(&el.children);
        let fn_name = if use_jsxs { "jsxs" } else { "jsx" };

        if suspends {
            let sm = self.spill_mark();
            let callee = self.alloc()?;
            self.load_jsx_runtime_export(callee, rt_mod, fn_name)?;
            let callee_slot = self.spill(callee)?;
            let tag = self.alloc()?;
            self.jsx_element_name_pub(&el.opening_element.name, tag)?;
            let tag_slot = self.spill(tag)?;

            let props = self.alloc()?;
            self.emit(
                Opcode::NewObject,
                &[props, (el.opening_element.attributes.len() + 1).min(255) as u8],
            );
            let props_slot = self.spill(props)?;
            let mut key_slot: Option<u32> = None;
            self.release(mark);

            for attr in &el.opening_element.attributes {
                match attr {
                    JSXAttributeItem::Attribute(a) => {
                        let name = jsx_attr_name(&a.name);
                        let val = self.alloc()?;
                        self.jsx_attr_value_pub(&a.value, val)?;
                        if name == "key" {
                            key_slot = Some(self.spill(val)?);
                        } else {
                            let p = self.alloc()?;
                            self.load_spill(p, props_slot)?;
                            self.put_id(p, &name, val)?;
                        }
                    }
                    JSXAttributeItem::SpreadAttribute(s) => {
                        let val = self.expr(&s.argument)?;
                        let p = self.alloc()?;
                        self.load_spill(p, props_slot)?;
                        let ign = self.alloc()?;
                        self.call_builtin(ign, BUILTIN_OBJECT_ASSIGN, &[p, val])?;
                    }
                }
                self.release(mark);
            }

            if has_children {
                self.attach_auto_children_resumable(props_slot, &el.children, use_jsxs)?;
            }

            let callee = self.alloc()?;
            self.load_spill(callee, callee_slot)?;
            let tag = self.alloc()?;
            self.load_spill(tag, tag_slot)?;
            let props = self.alloc()?;
            self.load_spill(props, props_slot)?;
            if let Some(ks) = key_slot {
                let key = self.alloc()?;
                self.load_spill(key, ks)?;
                self.call_registers(dst, callee, None, &[tag, props, key])?;
            } else {
                self.call_registers(dst, callee, None, &[tag, props])?;
            }
            self.release(mark);
            self.release_spill(sm);
            return Ok(());
        }

        let callee = self.alloc()?;
        self.load_jsx_runtime_export(callee, rt_mod, fn_name)?;
        let tag = self.alloc()?;
        self.jsx_element_name_pub(&el.opening_element.name, tag)?;
        let props = self.alloc()?;
        self.emit(
            Opcode::NewObject,
            &[props, (el.opening_element.attributes.len() + 1).min(255) as u8],
        );

        let mut key_reg: Option<u8> = None;
        for attr in &el.opening_element.attributes {
            let am = self.mark();
            match attr {
                JSXAttributeItem::Attribute(a) => {
                    let name = jsx_attr_name(&a.name);
                    if name == "key" {
                        let k = if let Some(existing) = key_reg {
                            existing
                        } else {
                            let r = self.alloc()?;
                            key_reg = Some(r);
                            r
                        };
                        self.jsx_attr_value_pub(&a.value, k)?;
                        continue;
                    }
                    let val = self.alloc()?;
                    self.jsx_attr_value_pub(&a.value, val)?;
                    self.put_id(props, &name, val)?;
                }
                JSXAttributeItem::SpreadAttribute(s) => {
                    let val = self.expr(&s.argument)?;
                    let ign = self.alloc()?;
                    self.call_builtin(ign, BUILTIN_OBJECT_ASSIGN, &[props, val])?;
                }
            }
            self.release(am);
        }

        if has_children {
            self.attach_auto_children_sync(props, &el.children, use_jsxs)?;
        }

        if let Some(k) = key_reg {
            self.call_registers(dst, callee, None, &[tag, props, k])?;
        } else {
            self.call_registers(dst, callee, None, &[tag, props])?;
        }
        self.release(mark);
        Ok(())
    }

    /// Lower `<>...</>` to `jsx(Fragment, props)` / `jsxs(Fragment, props)`.
    pub(crate) fn jsx_fragment_automatic(
        &mut self,
        frag: &JSXFragment<'a>,
        rt_mod: usize,
        dst: u8,
    ) -> Result<()> {
        let suspends = self.is_resumable() && jsx_children_suspend(&frag.children);
        let mark = self.mark();
        let (use_jsxs, has_children) = classify_auto_children(&frag.children);
        let fn_name = if use_jsxs { "jsxs" } else { "jsx" };

        if suspends {
            let sm = self.spill_mark();
            let callee = self.alloc()?;
            self.load_jsx_runtime_export(callee, rt_mod, fn_name)?;
            let callee_slot = self.spill(callee)?;
            let tag = self.alloc()?;
            self.load_jsx_runtime_export(tag, rt_mod, "Fragment")?;
            let tag_slot = self.spill(tag)?;
            let props = self.alloc()?;
            self.emit(Opcode::NewObject, &[props, 1]);
            let props_slot = self.spill(props)?;
            self.release(mark);

            if has_children {
                self.attach_auto_children_resumable(props_slot, &frag.children, use_jsxs)?;
            }

            let callee = self.alloc()?;
            self.load_spill(callee, callee_slot)?;
            let tag = self.alloc()?;
            self.load_spill(tag, tag_slot)?;
            let props = self.alloc()?;
            self.load_spill(props, props_slot)?;
            self.call_registers(dst, callee, None, &[tag, props])?;
            self.release(mark);
            self.release_spill(sm);
            return Ok(());
        }

        let callee = self.alloc()?;
        self.load_jsx_runtime_export(callee, rt_mod, fn_name)?;
        let tag = self.alloc()?;
        self.load_jsx_runtime_export(tag, rt_mod, "Fragment")?;
        let props = self.alloc()?;
        self.emit(Opcode::NewObject, &[props, 1]);
        if has_children {
            self.attach_auto_children_sync(props, &frag.children, use_jsxs)?;
        }
        self.call_registers(dst, callee, None, &[tag, props])?;
        self.release(mark);
        Ok(())
    }

    fn attach_auto_children_sync(
        &mut self,
        props: u8,
        children: &[JSXChild<'a>],
        use_jsxs: bool,
    ) -> Result<()> {
        let mark = self.mark();
        if !use_jsxs {
            for child in children {
                if let Some(reg) = self.eval_auto_child(child)? {
                    self.put_id(props, "children", reg)?;
                    break;
                }
            }
        } else {
            let arr = self.alloc()?;
            self.emit_u16(Opcode::NewArray, arr, children.len().min(u16::MAX as usize) as u16);
            let cm = self.mark();
            for child in children {
                match child {
                    JSXChild::Spread(s) => {
                        let v = self.expr(&s.expression)?;
                        self.append_iterable(arr, v)?;
                    }
                    other => {
                        if let Some(reg) = self.eval_auto_child(other)? {
                            self.emit(Opcode::ArrayPush, &[arr, reg]);
                        }
                    }
                }
                self.release(cm);
            }
            self.put_id(props, "children", arr)?;
        }
        self.release(mark);
        Ok(())
    }

    fn attach_auto_children_resumable(
        &mut self,
        props_slot: u32,
        children: &[JSXChild<'a>],
        use_jsxs: bool,
    ) -> Result<()> {
        let sm = self.spill_mark();
        let mark = self.mark();
        if !use_jsxs {
            for child in children {
                if let Some(reg) = self.eval_auto_child(child)? {
                    let p = self.alloc()?;
                    self.load_spill(p, props_slot)?;
                    self.put_id(p, "children", reg)?;
                    break;
                }
                self.release(mark);
            }
        } else {
            let arr = self.alloc()?;
            self.emit_u16(Opcode::NewArray, arr, children.len().min(u16::MAX as usize) as u16);
            let arr_slot = self.spill(arr)?;
            self.release(mark);
            for child in children {
                match child {
                    JSXChild::Spread(s) => {
                        let v = self.expr(&s.expression)?;
                        let a = self.alloc()?;
                        self.load_spill(a, arr_slot)?;
                        self.append_iterable(a, v)?;
                    }
                    other => {
                        if let Some(reg) = self.eval_auto_child(other)? {
                            let a = self.alloc()?;
                            self.load_spill(a, arr_slot)?;
                            self.emit(Opcode::ArrayPush, &[a, reg]);
                        }
                    }
                }
                self.release(mark);
            }
            let p = self.alloc()?;
            self.load_spill(p, props_slot)?;
            let a = self.alloc()?;
            self.load_spill(a, arr_slot)?;
            self.put_id(p, "children", a)?;
        }
        self.release(mark);
        self.release_spill(sm);
        Ok(())
    }

    fn eval_auto_child(&mut self, child: &JSXChild<'a>) -> Result<Option<u8>> {
        match child {
            JSXChild::Text(t) => {
                if let Some(cleaned) = clean_jsx_text_pub(t.value.as_str()) {
                    let reg = self.alloc()?;
                    self.string(reg, &cleaned);
                    Ok(Some(reg))
                } else {
                    Ok(None)
                }
            }
            JSXChild::ExpressionContainer(c) => {
                if matches!(c.expression, JSXExpression::EmptyExpression(_)) {
                    Ok(None)
                } else {
                    Ok(Some(self.expr(c.expression.to_expression())?))
                }
            }
            JSXChild::Element(e) => {
                let reg = self.alloc()?;
                self.jsx_element(e, reg)?;
                Ok(Some(reg))
            }
            JSXChild::Fragment(f) => {
                let reg = self.alloc()?;
                self.jsx_fragment(f, reg)?;
                Ok(Some(reg))
            }
            JSXChild::Spread(_) => Ok(None),
        }
    }

    /// Evaluate a classic-runtime JSX props object (or `null`) into `props`,
    /// packing spread-free attributes via `NewObjectWithBuffer` + `PutOwnBySlot`.
    pub(crate) fn jsx_props_into(
        &mut self,
        attributes: &[JSXAttributeItem<'a>],
        props: u8,
    ) -> Result<()> {
        if attributes.is_empty() {
            self.emit(Opcode::LoadNull, &[props]);
            return Ok(());
        }
        let mut seen_keys = HashSet::new();
        let can_pack = attributes.len() <= 64
            && attributes.iter().all(|attr| {
                let JSXAttributeItem::Attribute(a) = attr else {
                    return false;
                };
                let name = jsx_attr_name(&a.name);
                name != "__proto__" && seen_keys.insert(name)
            });
        if can_pack {
            let mut entries = Vec::with_capacity(attributes.len());
            let mut dynamic: Vec<(u8, &Option<JSXAttributeValue<'a>>)> = Vec::new();
            for (slot, attr) in attributes.iter().enumerate() {
                let JSXAttributeItem::Attribute(a) = attr else {
                    unreachable!()
                };
                let name = jsx_attr_name(&a.name);
                let key_id = self.module.intern_string(&name);
                let lit = match &a.value {
                    None => Some(ibex_bc::LiteralConst::Bool(true)),
                    Some(JSXAttributeValue::StringLiteral(s)) => {
                        let decoded = decode_html_entities(&s.value.display().to_string());
                        Some(ibex_bc::LiteralConst::Str(
                            self.module.intern_string(&decoded),
                        ))
                    }
                    Some(JSXAttributeValue::ExpressionContainer(c)) => match &c.expression {
                        JSXExpression::EmptyExpression(_) => {
                            Some(ibex_bc::LiteralConst::Undefined)
                        }
                        other => self.literal(other.to_expression()),
                    },
                    _ => None,
                };
                let val = lit.unwrap_or_else(|| {
                    dynamic.push((slot as u8, &a.value));
                    ibex_bc::LiteralConst::Undefined
                });
                entries.push((key_id, val));
            }
            self.pools.object()?;
            let tid = self.module.add_obj_template(entries);
            self.emit_u16(Opcode::NewObjectWithBuffer, props, tid);
            let am = self.mark();
            for (slot, attr_val) in dynamic {
                let val = self.alloc()?;
                self.jsx_attr_value_pub(attr_val, val)?;
                self.emit(Opcode::PutOwnBySlot, &[props, slot, val]);
                self.release(am);
            }
            return Ok(());
        }
        self.emit(Opcode::NewObject, &[props, attributes.len().min(255) as u8]);
        let am = self.mark();
        for attr in attributes {
            match attr {
                JSXAttributeItem::Attribute(a) => {
                    let name = jsx_attr_name(&a.name);
                    let val = self.alloc()?;
                    self.jsx_attr_value_pub(&a.value, val)?;
                    self.put_id(props, &name, val)?;
                }
                JSXAttributeItem::SpreadAttribute(s) => {
                    let val = self.expr(&s.argument)?;
                    let ign = self.alloc()?;
                    self.call_builtin(ign, BUILTIN_OBJECT_ASSIGN, &[props, val])?;
                }
            }
            self.release(am);
        }
        Ok(())
    }

    pub(crate) fn jsx_call_window(
        &mut self,
        span_start: u32,
        children: &[JSXChild<'a>],
        dst: u8,
        tag_into: &mut dyn FnMut(&mut Self, u8, u8) -> Result<()>,
        attributes: &[JSXAttributeItem<'a>],
    ) -> Result<bool> {
        if children.iter().any(|c| matches!(c, JSXChild::Spread(_))) {
            return Ok(false);
        }
        let child_count = children
            .iter()
            .filter(|c| match c {
                JSXChild::Text(t) => clean_jsx_text_pub(t.value.as_str()).is_some(),
                JSXChild::ExpressionContainer(c) => {
                    !matches!(c.expression, JSXExpression::EmptyExpression(_))
                }
                _ => true,
            })
            .count();
        let argc = 2 + child_count;
        if argc > 200 || self.next_reg as usize + argc + 2 > 240 {
            return Ok(false);
        }
        let mark = self.mark();
        let base = self.alloc_n(argc + 2)?;
        self.load_jsx_react(base + 1, span_start)?;
        self.get_id(base, base + 1, "createElement")?;
        tag_into(self, base + 2, base + 1)?;
        self.jsx_props_into(attributes, base + 3)?;
        let mut slot = base + 4;
        for child in children {
            match child {
                JSXChild::Text(t) => {
                    if let Some(cleaned) = clean_jsx_text_pub(t.value.as_str()) {
                        self.string(slot, &cleaned);
                        slot += 1;
                    }
                }
                JSXChild::ExpressionContainer(c) => {
                    if !matches!(c.expression, JSXExpression::EmptyExpression(_)) {
                        self.expr_into(c.expression.to_expression(), slot)?;
                        slot += 1;
                    }
                }
                JSXChild::Element(e) => {
                    self.jsx_element(e, slot)?;
                    slot += 1;
                }
                JSXChild::Fragment(f) => {
                    self.jsx_fragment(f, slot)?;
                    slot += 1;
                }
                JSXChild::Spread(_) => unreachable!(),
            }
        }
        self.emit(Opcode::Call, &[dst, base, argc as u8]);
        self.release(mark);
        Ok(true)
    }
}

fn jsx_attr_name(name: &JSXAttributeName<'_>) -> String {
    match name {
        JSXAttributeName::Identifier(id) => id.name.to_string(),
        JSXAttributeName::NamespacedName(n) => format!("{}:{}", n.namespace.name, n.name.name),
    }
}

/// Returns `(use_jsxs, has_children)` for React automatic JSX semantics.
fn classify_auto_children(children: &[JSXChild<'_>]) -> (bool, bool) {
    let mut count = 0usize;
    let mut has_spread = false;
    for child in children {
        match child {
            JSXChild::Text(t) => {
                if clean_jsx_text_pub(t.value.as_str()).is_some() {
                    count += 1;
                }
            }
            JSXChild::ExpressionContainer(c) => {
                if !matches!(c.expression, JSXExpression::EmptyExpression(_)) {
                    count += 1;
                }
            }
            JSXChild::Element(_) | JSXChild::Fragment(_) => count += 1,
            JSXChild::Spread(_) => {
                has_spread = true;
                count += 1;
            }
        }
    }
    (has_spread || count >= 2, count > 0)
}
