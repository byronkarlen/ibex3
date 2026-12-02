//! Direct AST/IR lowering for TypeScript constructs (`enum`, `namespace`, type wrappers),
//! classic JSX (`React.createElement`), and ES2020 optional chaining (`ChainExpression`).
//!
//! Replaces `syntax::normalize`'s Oxc `Transformer` + `Codegen` round-trip so every file
//! is parsed once and keeps 100% original byte offsets in `LineIndex`.
//!
//! @ref LLP 0005.003#step-0--delete-syntaxnormalize-codegen-round-trip--add-per-function-file-attribution — direct TS/JSX/optional-chain lowering without Codegen

use ibex_bc::Opcode;
use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::{
    CompileError, Result,
    ir::Label,
    lower::Lower,
    opt,
};

/// Unwrap TypeScript type-assertion/instantiation wrappers around an expression
/// (without unwrapping parentheses, which can affect call receiver / chain boundaries).
pub(crate) fn unwrap_ts<'a, 'b>(mut expr: &'b Expression<'a>) -> &'b Expression<'a> {
    loop {
        match expr {
            Expression::TSAsExpression(e) => expr = &e.expression,
            Expression::TSSatisfiesExpression(e) => expr = &e.expression,
            Expression::TSTypeAssertion(e) => expr = &e.expression,
            Expression::TSNonNullExpression(e) => expr = &e.expression,
            Expression::TSInstantiationExpression(e) => expr = &e.expression,
            _ => return expr,
        }
    }
}

/// Unwrap both parentheses and TypeScript type wrappers.
pub(crate) fn unwrap_parens_and_ts<'a, 'b>(mut expr: &'b Expression<'a>) -> &'b Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(e) => expr = &e.expression,
            Expression::TSAsExpression(e) => expr = &e.expression,
            Expression::TSSatisfiesExpression(e) => expr = &e.expression,
            Expression::TSTypeAssertion(e) => expr = &e.expression,
            Expression::TSNonNullExpression(e) => expr = &e.expression,
            Expression::TSInstantiationExpression(e) => expr = &e.expression,
            _ => return expr,
        }
    }
}

impl<'a> Lower<'_, '_, 'a> {
    /// Lower a `TSEnumDeclaration` (`enum` or `const enum`) directly to an object
    /// with forward and numeric reverse mappings.
    pub(crate) fn ts_enum(&mut self, decl: &TSEnumDeclaration<'a>) -> Result<()> {
        if decl.declare {
            return Ok(());
        }
        let mark = self.mark();
        let obj = self.alloc()?;
        self.emit(Opcode::NewObject, &[obj, decl.body.members.len().min(255) as u8]);
        self.init_binding(decl.id.symbol_id.get(), decl.id.name.as_str(), obj)?;

        let mut next_num: Option<f64> = Some(0.0);
        let member_mark = self.mark();
        for member in &decl.body.members {
            let member_name = match &member.id {
                TSEnumMemberName::Identifier(id) => id.name.to_string(),
                TSEnumMemberName::String(s) | TSEnumMemberName::ComputedString(s) => {
                    s.value.display().to_string()
                }
                TSEnumMemberName::ComputedTemplateString(t) => t
                    .quasis
                    .first()
                    .and_then(|q| q.value.cooked.map(|s| s.display().to_string()))
                    .unwrap_or_default(),
            };
            let val = self.alloc()?;
            let is_numeric;
            if let Some(init) = &member.initializer {
                if let Some(n) = opt::numeric_constant(init) {
                    self.number(val, n)?;
                    next_num = Some(n + 1.0);
                    is_numeric = true;
                } else {
                    self.expr_into(init, val)?;
                    next_num = None;
                    is_numeric = false;
                }
            } else {
                let n = next_num.ok_or_else(|| {
                    CompileError::new(format!("enum member {member_name:?} must have initializer"))
                })?;
                self.number(val, n)?;
                next_num = Some(n + 1.0);
                is_numeric = true;
            }
            self.put_id(obj, &member_name, val)?;
            if is_numeric {
                let name_reg = self.alloc()?;
                self.string(name_reg, &member_name);
                self.emit(Opcode::PutByVal, &[obj, val, name_reg]);
            }
            self.release(member_mark);
        }
        self.release(mark);
        Ok(())
    }

    /// Lower a `TSNamespaceDeclaration` (`namespace Foo { export ... }`) directly to IR.
    pub(crate) fn ts_namespace(&mut self, decl: &TSNamespaceDeclaration<'a>) -> Result<()> {
        if decl.declare {
            return Ok(());
        }
        let mark = self.mark();
        let ns_obj = self.alloc()?;
        self.emit(Opcode::NewObject, &[ns_obj, 4]);
        self.init_binding(decl.id.symbol_id.get(), decl.id.name.as_str(), ns_obj)?;
        if let Some(scope) = decl.scope_id.get() {
            self.enter_scope(scope)?;
        }
        self.lower_ts_namespace_body(&decl.body, ns_obj)?;
        self.release(mark);
        Ok(())
    }

    fn lower_ts_namespace_body(
        &mut self,
        body: &TSNamespaceDeclarationBody<'a>,
        ns_obj: u8,
    ) -> Result<()> {
        match body {
            TSNamespaceDeclarationBody::TSNamespaceDeclaration(inner) => {
                let mark = self.mark();
                let child = self.alloc()?;
                self.emit(Opcode::NewObject, &[child, 4]);
                self.put_id(ns_obj, inner.id.name.as_str(), child)?;
                if let Some(scope) = inner.scope_id.get() {
                    self.enter_scope(scope)?;
                }
                self.lower_ts_namespace_body(&inner.body, child)?;
                self.release(mark);
            }
            TSNamespaceDeclarationBody::TSModuleBlock(block) => {
                let mark = self.mark();
                // Hoist function declarations first (including `export function`).
                for stmt in &block.body {
                    let hoisted = match stmt {
                        Statement::FunctionDeclaration(f) if f.body.is_some() => {
                            Some((f.as_ref(), false))
                        }
                        Statement::ExportDeclaration(e) => match &e.declaration {
                            Declaration::FunctionDeclaration(f) if f.body.is_some() => {
                                Some((f.as_ref(), true))
                            }
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some((f, exported)) = hoisted {
                        let val = self.alloc()?;
                        self.closure(
                            val,
                            self.analysis.function_ids[&f.scope_id.get().unwrap()],
                        )?;
                        if let Some(binding) = &f.id {
                            self.init_binding(
                                binding.symbol_id.get(),
                                binding.name.as_str(),
                                val,
                            )?;
                            if exported {
                                self.put_id(ns_obj, binding.name.as_str(), val)?;
                            }
                        }
                        self.release(mark);
                    }
                }
                // Lower remaining statements and attach exported bindings to `ns_obj`.
                for stmt in &block.body {
                    match stmt {
                        Statement::FunctionDeclaration(_) => {}
                        Statement::ExportDeclaration(e) => {
                            if matches!(
                                &e.declaration,
                                Declaration::FunctionDeclaration(f) if f.body.is_some()
                            ) {
                                continue;
                            }
                            self.stmt(stmt)?;
                            self.attach_namespace_exports(&e.declaration, ns_obj)?;
                        }
                        _ => self.stmt(stmt)?,
                    }
                    self.release(mark);
                }
            }
        }
        Ok(())
    }

    fn attach_namespace_exports(
        &mut self,
        decl: &Declaration<'a>,
        ns_obj: u8,
    ) -> Result<()> {
        let mark = self.mark();
        match decl {
            Declaration::VariableDeclaration(d) if !d.declare => {
                for item in &d.declarations {
                    self.attach_pattern_exports(&item.id, ns_obj)?;
                }
            }
            Declaration::ClassDeclaration(c) if !c.declare => {
                if let Some(id) = &c.id {
                    let val = self.alloc()?;
                    self.load_binding(val, id.symbol_id.get(), id.name.as_str())?;
                    self.put_id(ns_obj, id.name.as_str(), val)?;
                }
            }
            Declaration::TSEnumDeclaration(e) if !e.declare => {
                let val = self.alloc()?;
                self.load_binding(val, e.id.symbol_id.get(), e.id.name.as_str())?;
                self.put_id(ns_obj, e.id.name.as_str(), val)?;
            }
            Declaration::TSNamespaceDeclaration(m) if !m.declare => {
                let val = self.alloc()?;
                self.load_binding(val, m.id.symbol_id.get(), m.id.name.as_str())?;
                self.put_id(ns_obj, m.id.name.as_str(), val)?;
            }
            _ => {}
        }
        self.release(mark);
        Ok(())
    }

    fn attach_pattern_exports(
        &mut self,
        pattern: &BindingPattern<'a>,
        ns_obj: u8,
    ) -> Result<()> {
        match pattern {
            BindingPattern::BindingIdentifier(id) => {
                let val = self.alloc()?;
                self.load_binding(val, id.symbol_id.get(), id.name.as_str())?;
                self.put_id(ns_obj, id.name.as_str(), val)?;
            }
            BindingPattern::AssignmentPattern(p) => {
                self.attach_pattern_exports(&p.left, ns_obj)?;
            }
            BindingPattern::ArrayPattern(p) => {
                for el in p.elements.iter().flatten() {
                    self.attach_pattern_exports(el, ns_obj)?;
                }
                if let Some(rest) = &p.rest {
                    self.attach_pattern_exports(&rest.argument, ns_obj)?;
                }
            }
            BindingPattern::ObjectPattern(p) => {
                for prop in &p.properties {
                    self.attach_pattern_exports(&prop.value, ns_obj)?;
                }
                if let Some(rest) = &p.rest {
                    self.attach_pattern_exports(&rest.argument, ns_obj)?;
                }
            }
        }
        Ok(())
    }

    /// Lower a `ChainExpression` (`a?.b.c(n++)`, `a?.[k]?.()`, `a?.m()`) with a single
    /// outer short-circuit boundary and exact receiver preservation.
    pub(crate) fn chain(&mut self, element: &ChainElement<'a>, dst: u8) -> Result<()> {
        let skip = self.ir.label();
        let end = self.ir.label();
        self.chain_element(element, dst, skip)?;
        self.ir.jump(end);
        self.ir.bind(skip);
        self.emit(Opcode::LoadUndef, &[dst]);
        self.ir.bind(end);
        Ok(())
    }

    /// Lower `delete a?.b.c` — returns `true` if short-circuited on a nullish base.
    pub(crate) fn delete_chain(&mut self, element: &ChainElement<'a>, dst: u8) -> Result<()> {
        let skip = self.ir.label();
        let end = self.ir.label();
        let mark = self.mark();
        match element {
            ChainElement::StaticMemberExpression(m) => {
                let obj = self.alloc()?;
                self.chain_expr(&m.object, obj, skip)?;
                if m.optional {
                    self.branch_nullish(obj, skip)?;
                }
                let [a, b] = self.atom(m.property.name.as_str())?.to_le_bytes();
                self.emit(Opcode::DeleteById, &[dst, obj, a, b]);
            }
            ChainElement::ComputedMemberExpression(m) => {
                let obj = self.alloc()?;
                self.chain_expr(&m.object, obj, skip)?;
                if m.optional {
                    self.branch_nullish(obj, skip)?;
                }
                let key = self.expr(&m.expression)?;
                self.emit(Opcode::DeleteByVal, &[dst, obj, key]);
            }
            _ => {
                self.chain_element(element, dst, skip)?;
                self.emit(Opcode::LoadTrue, &[dst]);
            }
        }
        self.ir.jump(end);
        self.ir.bind(skip);
        self.emit(Opcode::LoadTrue, &[dst]);
        self.ir.bind(end);
        self.release(mark);
        Ok(())
    }

    fn chain_element(&mut self, element: &ChainElement<'a>, dst: u8, skip: Label) -> Result<()> {
        let prev_span = self.ir.set_span(Some(element.span().start));
        let res = match element {
            ChainElement::CallExpression(c) => self.chain_call(c, dst, skip),
            ChainElement::StaticMemberExpression(m) => {
                let mark = self.mark();
                let obj = self.alloc()?;
                self.chain_expr(&m.object, obj, skip)?;
                if m.optional {
                    self.branch_nullish(obj, skip)?;
                }
                self.get_id(dst, obj, m.property.name.as_str())?;
                self.release(mark);
                Ok(())
            }
            ChainElement::ComputedMemberExpression(m) => {
                let mark = self.mark();
                let obj = self.alloc()?;
                self.chain_expr(&m.object, obj, skip)?;
                if m.optional {
                    self.branch_nullish(obj, skip)?;
                }
                let key = self.expr(&m.expression)?;
                self.emit(Opcode::GetByVal, &[dst, obj, key]);
                self.release(mark);
                Ok(())
            }
            ChainElement::PrivateFieldExpression(m) => {
                let mark = self.mark();
                let obj = self.alloc()?;
                self.chain_expr(&m.object, obj, skip)?;
                if m.optional {
                    self.branch_nullish(obj, skip)?;
                }
                let (class_id, priv_idx) = self.analysis.private_refs[&m.span.start];
                self.emit_private_get(dst, obj, class_id, priv_idx)?;
                self.release(mark);
                Ok(())
            }
            ChainElement::TSNonNullExpression(e) => self.chain_expr(&e.expression, dst, skip),
        };
        self.ir.set_span(prev_span);
        res
    }

    fn chain_expr(&mut self, expr: &Expression<'a>, dst: u8, skip: Label) -> Result<()> {
        match unwrap_ts(expr) {
            Expression::StaticMemberExpression(m) => {
                let mark = self.mark();
                let obj = self.alloc()?;
                self.chain_expr(&m.object, obj, skip)?;
                if m.optional {
                    self.branch_nullish(obj, skip)?;
                }
                self.get_id(dst, obj, m.property.name.as_str())?;
                self.release(mark);
                Ok(())
            }
            Expression::ComputedMemberExpression(m) => {
                let mark = self.mark();
                let obj = self.alloc()?;
                self.chain_expr(&m.object, obj, skip)?;
                if m.optional {
                    self.branch_nullish(obj, skip)?;
                }
                let key = self.expr(&m.expression)?;
                self.emit(Opcode::GetByVal, &[dst, obj, key]);
                self.release(mark);
                Ok(())
            }
            Expression::PrivateFieldExpression(m) => {
                let mark = self.mark();
                let obj = self.alloc()?;
                self.chain_expr(&m.object, obj, skip)?;
                if m.optional {
                    self.branch_nullish(obj, skip)?;
                }
                let (class_id, priv_idx) = self.analysis.private_refs[&m.span.start];
                self.emit_private_get(dst, obj, class_id, priv_idx)?;
                self.release(mark);
                Ok(())
            }
            Expression::CallExpression(c) => self.chain_call(c, dst, skip),
            other => self.expr_into(other, dst),
        }
    }

    fn chain_call(&mut self, c: &CallExpression<'a>, dst: u8, skip: Label) -> Result<()> {
        let mark = self.mark();
        let has_spread = c.arguments.iter().any(|a| a.as_expression().is_none());
        let base = if has_spread {
            self.alloc_n(2)?
        } else {
            self.alloc_n(c.arguments.len() + 2)?
        };
        match unwrap_ts(&c.callee) {
            Expression::StaticMemberExpression(m) => {
                self.chain_expr(&m.object, base + 1, skip)?;
                if m.optional {
                    self.branch_nullish(base + 1, skip)?;
                }
                self.get_id(base, base + 1, m.property.name.as_str())?;
            }
            Expression::ComputedMemberExpression(m) => {
                self.chain_expr(&m.object, base + 1, skip)?;
                if m.optional {
                    self.branch_nullish(base + 1, skip)?;
                }
                let key = self.expr(&m.expression)?;
                self.emit(Opcode::GetByVal, &[base, base + 1, key]);
            }
            Expression::PrivateFieldExpression(m) => {
                self.chain_expr(&m.object, base + 1, skip)?;
                if m.optional {
                    self.branch_nullish(base + 1, skip)?;
                }
                let (class_id, priv_idx) = self.analysis.private_refs[&m.span.start];
                self.emit_private_get(base, base + 1, class_id, priv_idx)?;
            }
            other => {
                self.chain_expr(other, base, skip)?;
                self.emit(Opcode::LoadUndef, &[base + 1]);
            }
        }
        if c.optional {
            self.branch_nullish(base, skip)?;
        }
        if has_spread {
            let arr = self.alloc()?;
            self.emit_u16(Opcode::NewArray, arr, 0);
            for arg in &c.arguments {
                match arg {
                    Argument::SpreadElement(s) => {
                        let v = self.expr(&s.argument)?;
                        self.append_iterable(arr, v)?;
                    }
                    other => {
                        let v = self.expr(other.to_expression())?;
                        self.emit(Opcode::ArrayPush, &[arr, v]);
                    }
                }
            }
            if self.analysis.uses_arguments {
                self.emit_tracked_spread_call(dst, base, base + 1, arr, false)?;
            } else {
                let apply = self.alloc()?;
                self.get_id(apply, base, "apply")?;
                self.call_registers(dst, apply, Some(base), &[base + 1, arr])?;
            }
        } else {
            for (index, argument) in c.arguments.iter().enumerate() {
                self.expr_into(argument.to_expression(), base + 2 + index as u8)?;
            }
            if self.analysis.uses_arguments {
                self.emit_tracked_call_window(dst, base, c.arguments.len(), false)?;
            } else {
                self.emit(Opcode::Call, &[dst, base, c.arguments.len() as u8]);
            }
        }
        self.release(mark);
        Ok(())
    }

    /// Lower a classic JSX element (`<Tag ...>...</Tag>`) directly to `React.createElement(...)`.
    pub(crate) fn jsx_element(&mut self, el: &JSXElement<'a>, dst: u8) -> Result<()> {
        let mark = self.mark();
        let react = self.alloc()?;
        self.get_global(react, "React")?;
        let create = self.alloc()?;
        self.get_id(create, react, "createElement")?;

        let tag = self.alloc()?;
        self.jsx_element_name(&el.opening_element.name, tag)?;

        let props = self.alloc()?;
        if el.opening_element.attributes.is_empty() {
            self.emit(Opcode::LoadNull, &[props]);
        } else {
            self.emit(
                Opcode::NewObject,
                &[props, el.opening_element.attributes.len().min(255) as u8],
            );
            let am = self.mark();
            for attr in &el.opening_element.attributes {
                match attr {
                    JSXAttributeItem::Attribute(a) => {
                        let name = match &a.name {
                            JSXAttributeName::Identifier(id) => id.name.to_string(),
                            JSXAttributeName::NamespacedName(n) => {
                                format!("{}:{}", n.namespace.name, n.name.name)
                            }
                        };
                        let val = self.alloc()?;
                        match &a.value {
                            None => self.emit(Opcode::LoadTrue, &[val]),
                            Some(JSXAttributeValue::StringLiteral(s)) => {
                                self.string(val, &s.value.display().to_string());
                            }
                            Some(JSXAttributeValue::ExpressionContainer(c)) => match &c.expression {
                                JSXExpression::EmptyExpression(_) => {
                                    self.emit(Opcode::LoadUndef, &[val]);
                                }
                                other => self.expr_into(other.to_expression(), val)?,
                            },
                            Some(JSXAttributeValue::Element(e)) => self.jsx_element(e, val)?,
                            Some(JSXAttributeValue::Fragment(f)) => self.jsx_fragment(f, val)?,
                        }
                        self.put_id(props, &name, val)?;
                    }
                    JSXAttributeItem::SpreadAttribute(s) => {
                        let val = self.expr(&s.argument)?;
                        let obj = self.alloc()?;
                        self.get_global(obj, "Object")?;
                        let assign = self.alloc()?;
                        self.get_id(assign, obj, "assign")?;
                        let ign = self.alloc()?;
                        self.call_registers(ign, assign, Some(obj), &[props, val])?;
                    }
                }
                self.release(am);
            }
        }

        let mut args = vec![tag, props];
        self.jsx_children(&el.children, &mut args)?;
        self.call_registers(dst, create, Some(react), &args)?;
        self.release(mark);
        Ok(())
    }

    /// Lower a JSX fragment (`<>...</>`) directly to `React.createElement(React.Fragment, null, ...)`.
    pub(crate) fn jsx_fragment(&mut self, frag: &JSXFragment<'a>, dst: u8) -> Result<()> {
        let mark = self.mark();
        let react = self.alloc()?;
        self.get_global(react, "React")?;
        let create = self.alloc()?;
        self.get_id(create, react, "createElement")?;
        let tag = self.alloc()?;
        self.get_id(tag, react, "Fragment")?;
        let props = self.alloc()?;
        self.emit(Opcode::LoadNull, &[props]);
        let mut args = vec![tag, props];
        self.jsx_children(&frag.children, &mut args)?;
        self.call_registers(dst, create, Some(react), &args)?;
        self.release(mark);
        Ok(())
    }

    fn jsx_element_name(&mut self, name: &JSXElementName<'a>, dst: u8) -> Result<()> {
        match name {
            JSXElementName::Identifier(id) => self.string(dst, id.name.as_str()),
            JSXElementName::IdentifierReference(id) => {
                self.load_binding(dst, self.analysis.symbol(id), id.name.as_str())?;
            }
            JSXElementName::NamespacedName(n) => {
                self.string(dst, &format!("{}:{}", n.namespace.name, n.name.name));
            }
            JSXElementName::MemberExpression(m) => {
                let obj = self.alloc()?;
                self.jsx_member_object(&m.object, obj)?;
                self.get_id(dst, obj, m.property.name.as_str())?;
            }
            JSXElementName::ThisExpression(_) => self.load_this(dst)?,
        }
        Ok(())
    }

    fn jsx_member_object(&mut self, obj: &JSXMemberExpressionObject<'a>, dst: u8) -> Result<()> {
        match obj {
            JSXMemberExpressionObject::IdentifierReference(id) => {
                self.load_binding(dst, self.analysis.symbol(id), id.name.as_str())?;
            }
            JSXMemberExpressionObject::MemberExpression(m) => {
                let inner = self.alloc()?;
                self.jsx_member_object(&m.object, inner)?;
                self.get_id(dst, inner, m.property.name.as_str())?;
            }
            JSXMemberExpressionObject::ThisExpression(_) => self.load_this(dst)?,
        }
        Ok(())
    }

    fn jsx_children(&mut self, children: &[JSXChild<'a>], args: &mut Vec<u8>) -> Result<()> {
        for child in children {
            match child {
                JSXChild::Text(t) => {
                    let trimmed = t.value.as_str().trim();
                    if !trimmed.is_empty() {
                        let reg = self.alloc()?;
                        self.string(reg, trimmed);
                        args.push(reg);
                    }
                }
                JSXChild::ExpressionContainer(c) => {
                    if !matches!(c.expression, JSXExpression::EmptyExpression(_)) {
                        args.push(self.expr(c.expression.to_expression())?);
                    }
                }
                JSXChild::Element(e) => {
                    let reg = self.alloc()?;
                    self.jsx_element(e, reg)?;
                    args.push(reg);
                }
                JSXChild::Fragment(f) => {
                    let reg = self.alloc()?;
                    self.jsx_fragment(f, reg)?;
                    args.push(reg);
                }
                JSXChild::Spread(s) => {
                    args.push(self.expr(&s.expression)?);
                }
            }
        }
        Ok(())
    }
}
