//! Direct AST/IR lowering for TypeScript constructs (`enum`, `namespace`, type wrappers),
//! classic JSX (`React.createElement`), and ES2020 optional chaining (`ChainExpression`).
//!
//! Replaces `syntax::normalize`'s Oxc `Transformer` + `Codegen` round-trip so every file
//! is parsed once and keeps 100% original byte offsets in `LineIndex`.
//!
//! @ref LLP 0005.003#step-0--delete-syntaxnormalize-codegen-round-trip--add-per-function-file-attribution — direct TS/JSX/optional-chain lowering without Codegen

use std::collections::{HashMap, HashSet};

use ibex_bc::Opcode;
use oxc_ast::ast::*;
use oxc_semantic::SymbolId;
use oxc_span::GetSpan;

use crate::{
    CompileError, Result,
    ir::Label,
    lower::Lower,
    opt,
    resumable::{args_suspend, expr_suspends, jsx_children_suspend, jsx_element_suspends},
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

/// Evaluate compile-time constant numeric enum initializers (including references to
/// previously defined numeric members of the same enum, e.g. `AB = A | B`).
fn eval_enum_const(
    expr: &Expression<'_>,
    enum_name: &str,
    consts: &HashMap<String, f64>,
) -> Option<f64> {
    let expr = unwrap_parens_and_ts(expr);
    if let Some(n) = opt::numeric_constant(expr, false) {
        return Some(n);
    }
    match expr {
        Expression::Identifier(id) => consts.get(id.name.as_str()).copied(),
        Expression::StaticMemberExpression(m) => {
            if let Expression::Identifier(obj) = unwrap_parens_and_ts(&m.object)
                && obj.name == enum_name
            {
                consts.get(m.property.name.as_str()).copied()
            } else {
                None
            }
        }
        Expression::UnaryExpression(u) => {
            let v = eval_enum_const(&u.argument, enum_name, consts)?;
            match u.operator.as_str() {
                "+" => Some(v),
                "-" => Some(-v),
                "~" => Some(!(v as i32) as f64),
                _ => None,
            }
        }
        Expression::BinaryExpression(b) => {
            let l = eval_enum_const(&b.left, enum_name, consts)?;
            let r = eval_enum_const(&b.right, enum_name, consts)?;
            match b.operator.as_str() {
                "+" => Some(l + r),
                "-" => Some(l - r),
                "*" => Some(l * r),
                "/" => Some(l / r),
                "%" => Some(l % r),
                "**" => Some(l.powf(r)),
                "|" => Some(((l as i32) | (r as i32)) as f64),
                "&" => Some(((l as i32) & (r as i32)) as f64),
                "^" => Some(((l as i32) ^ (r as i32)) as f64),
                "<<" => Some(((l as i32).wrapping_shl(r as u32)) as f64),
                ">>" => Some(((l as i32).wrapping_shr(r as u32)) as f64),
                ">>>" => Some(((l as i32 as u32).wrapping_shr(r as u32)) as f64),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Collapse JSXText whitespace per the React/JSX spec (preserving inline spaces on a single
/// line while trimming leading/trailing horizontal whitespace across multi-line boundaries)
/// and decode HTML character references.
pub(crate) fn clean_jsx_text_pub(raw: &str) -> Option<String> {
    clean_jsx_text(raw)
}

fn clean_jsx_text(raw: &str) -> Option<String> {
    let decoded = decode_html_entities(raw);
    if !decoded.contains('\n') && !decoded.contains('\r') {
        return (!decoded.is_empty()).then_some(decoded);
    }
    let lines: Vec<&str> = decoded
        .split('\n')
        .map(|l| l.strip_suffix('\r').unwrap_or(l))
        .collect();
    let mut last_non_empty = 0usize;
    for (i, line) in lines.iter().enumerate() {
        if line.bytes().any(|b| !matches!(b, b' ' | b'\t')) {
            last_non_empty = i;
        }
    }
    let mut out = String::new();
    for (i, &line) in lines.iter().enumerate() {
        let is_first = i == 0;
        let is_last = i + 1 == lines.len();
        let is_last_non_empty = i == last_non_empty;
        let mut s = line.replace('\t', " ");
        if !is_first {
            s = s.trim_start_matches(' ').to_string();
        }
        if !is_last {
            s = s.trim_end_matches(' ').to_string();
        }
        if !s.is_empty() {
            if !out.is_empty() {
                out.push(' ');
            }
            out.push_str(&s);
            if is_last_non_empty && is_last {
                break;
            }
        }
    }
    (!out.is_empty()).then_some(out)
}

fn decode_html_entities(s: &str) -> String {
    if !s.contains('&') {
        return s.to_string();
    }
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'&'
            && let Some(rel) = bytes[i + 1..].iter().position(|&b| b == b';')
        {
            let end = i + 1 + rel;
            let entity = &s[i + 1..end];
            let decoded = match entity {
                "amp" => Some('&'),
                "lt" => Some('<'),
                "gt" => Some('>'),
                "quot" => Some('"'),
                "apos" => Some('\''),
                "nbsp" => Some('\u{00A0}'),
                _ if entity.starts_with("#x") || entity.starts_with("#X") => {
                    u32::from_str_radix(&entity[2..], 16)
                        .ok()
                        .and_then(char::from_u32)
                }
                _ if entity.starts_with('#') => entity[1..]
                    .parse::<u32>()
                    .ok()
                    .and_then(char::from_u32),
                _ => None,
            };
            if let Some(ch) = decoded {
                out.push(ch);
                i = end + 1;
                continue;
            }
        }
        let ch = s[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

impl<'a> Lower<'_, '_, 'a> {
    /// Load an existing binding (if truthy) or allocate a fresh object and initialize it.
    /// Supports TypeScript declaration merging (`E = E || {}` / `NS = NS || {}`).
    fn load_or_create_merged_object(
        &mut self,
        symbol: Option<SymbolId>,
        name: &str,
        dst: u8,
        hint: u8,
    ) -> Result<()> {
        let mark = self.mark();
        if let Some(sym) = symbol
            && self.analysis.owners.contains_key(&sym)
        {
            if let Some(slot) = self.frame_spill.binding_slot(sym) {
                let boxed = self.is_array_boxed(sym);
                if self.analysis.resumable_boxed_lets.contains(&sym) {
                    let reg = self.alloc()?;
                    self.read_frame_spill(reg, slot)?;
                    self.load_boxed_let(dst, sym, reg)?;
                } else if self.analysis.is_cell(sym) {
                    let cell = self.alloc()?;
                    self.read_frame_spill(cell, slot)?;
                    self.emit_cell_load(dst, cell, boxed)?;
                } else {
                    self.read_frame_spill(dst, slot)?;
                }
            } else {
                let reg = self.cell(sym)?;
                let boxed = self.is_array_boxed(sym);
                if self.analysis.resumable_boxed_lets.contains(&sym) {
                    self.load_boxed_let(dst, sym, reg)?;
                } else if self.analysis.is_cell(sym) {
                    self.emit_cell_load(dst, reg, boxed)?;
                } else {
                    self.mov(dst, reg);
                }
            }
        } else {
            // Read global property safely without throwing ReferenceError if undeclared.
            let g = self.alloc()?;
            self.emit(Opcode::LoadGlobal, &[g]);
            self.get_id(dst, g, name)?;
        }
        let have_obj = self.ir.label();
        self.ir.branch(Opcode::JTrue, &[dst], have_obj);
        self.emit(Opcode::NewObject, &[dst, hint]);
        self.ir.bind(have_obj);
        self.init_binding(symbol, name, dst)?;
        self.release(mark);
        Ok(())
    }

    /// Lower a `TSEnumDeclaration` (`enum` or `const enum`) directly to an object
    /// with declaration merging, sibling member scoping, and forward + numeric reverse mappings.
    pub(crate) fn ts_enum(&mut self, decl: &TSEnumDeclaration<'a>) -> Result<()> {
        if decl.declare {
            return Ok(());
        }
        let mark = self.mark();
        let obj = self.alloc()?;
        self.load_or_create_merged_object(
            decl.id.symbol_id.get(),
            decl.id.name.as_str(),
            obj,
            decl.body.members.len().min(255) as u8,
        )?;

        let prev_enum = self.active_enum.replace((obj, HashSet::new()));
        let mut const_nums = HashMap::<String, f64>::new();
        let mut next_num: Option<f64> = Some(0.0);
        let member_mark = self.mark();
        let res = (|| -> Result<()> {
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
                let known_numeric;
                if let Some(init) = &member.initializer {
                    if let Some(n) = eval_enum_const(init, decl.id.name.as_str(), &const_nums) {
                        self.number(val, n)?;
                        const_nums.insert(member_name.clone(), n);
                        next_num = Some(n + 1.0);
                        known_numeric = Some(true);
                    } else if matches!(unwrap_parens_and_ts(init), Expression::StringLiteral(_)) {
                        self.expr_into(init, val)?;
                        next_num = None;
                        known_numeric = Some(false);
                    } else {
                        self.expr_into(init, val)?;
                        next_num = None;
                        known_numeric = None;
                    }
                } else {
                    let n = next_num.ok_or_else(|| {
                        CompileError::new(format!(
                            "enum member {member_name:?} must have initializer"
                        ))
                    })?;
                    self.number(val, n)?;
                    const_nums.insert(member_name.clone(), n);
                    next_num = Some(n + 1.0);
                    known_numeric = Some(true);
                }
                self.put_id(obj, &member_name, val)?;
                match known_numeric {
                    Some(true) => {
                        let name_reg = self.alloc()?;
                        self.string(name_reg, &member_name);
                        self.emit(Opcode::PutByVal, &[obj, val, name_reg]);
                    }
                    Some(false) => {}
                    None => {
                        // Runtime reverse mapping for computed numeric members (`typeof v === "number"`).
                        let ty = self.alloc()?;
                        let num_str = self.alloc()?;
                        let skip_rev = self.ir.label();
                        self.emit(Opcode::TypeOf, &[ty, val]);
                        self.string(num_str, "number");
                        self.ir.branch(Opcode::JStrictNeq, &[ty, num_str], skip_rev);
                        let name_reg = self.alloc()?;
                        self.string(name_reg, &member_name);
                        self.emit(Opcode::PutByVal, &[obj, val, name_reg]);
                        self.ir.bind(skip_rev);
                    }
                }
                if let Some((_, members)) = &mut self.active_enum {
                    members.insert(member_name);
                }
                self.release(member_mark);
            }
            Ok(())
        })();
        self.active_enum = prev_enum;
        self.release(mark);
        res
    }

    /// Lower a `TSNamespaceDeclaration` (`namespace Foo { export ... }`) directly to IR,
    /// supporting declaration merging and nested `namespace A.B { ... }`.
    pub(crate) fn ts_namespace(&mut self, decl: &TSNamespaceDeclaration<'a>) -> Result<()> {
        self.ts_namespace_in(decl, None)
    }

    fn ts_namespace_in(
        &mut self,
        decl: &TSNamespaceDeclaration<'a>,
        parent_ns: Option<u8>,
    ) -> Result<()> {
        if decl.declare {
            return Ok(());
        }
        let mark = self.mark();
        let ns_obj = self.alloc()?;
        if let Some(parent) = parent_ns {
            self.get_id(ns_obj, parent, decl.id.name.as_str())?;
            let have_child = self.ir.label();
            self.ir.branch(Opcode::JTrue, &[ns_obj], have_child);
            self.emit(Opcode::NewObject, &[ns_obj, 4]);
            self.put_id(parent, decl.id.name.as_str(), ns_obj)?;
            self.ir.bind(have_child);
            self.init_binding(decl.id.symbol_id.get(), decl.id.name.as_str(), ns_obj)?;
        } else {
            self.load_or_create_merged_object(
                decl.id.symbol_id.get(),
                decl.id.name.as_str(),
                ns_obj,
                4,
            )?;
        }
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
                self.ts_namespace_in(inner, Some(ns_obj))?;
            }
            TSNamespaceDeclarationBody::TSModuleBlock(block) => {
                let shadow_mark = self.push_local_type_shadows(&block.body);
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
                        Statement::ExportDeclaration(e) => match &e.declaration {
                            Declaration::FunctionDeclaration(f) if f.body.is_some() => continue,
                            Declaration::TSNamespaceDeclaration(m) => {
                                self.ts_namespace_in(m, Some(ns_obj))?;
                            }
                            _ => {
                                self.stmt(stmt)?;
                                self.attach_namespace_exports(&e.declaration, ns_obj)?;
                            }
                        },
                        _ => self.stmt(stmt)?,
                    }
                    self.release(mark);
                }
                self.pop_type_shadows(shadow_mark);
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

    /// Evaluate a `ChainElement` as a call callee, returning `(callee_fn, receiver)` so
    /// parenthesized optional member calls like `(a?.b)()` preserve `this = a`.
    pub(crate) fn chain_with_receiver(&mut self, element: &ChainElement<'a>) -> Result<(u8, u8)> {
        let fn_reg = self.alloc()?;
        let recv_reg = self.alloc()?;
        let skip = self.ir.label();
        let end = self.ir.label();
        match element {
            ChainElement::StaticMemberExpression(m) => {
                self.chain_expr(&m.object, recv_reg, skip)?;
                if m.optional {
                    self.branch_nullish(recv_reg, skip)?;
                }
                self.get_id(fn_reg, recv_reg, m.property.name.as_str())?;
            }
            ChainElement::ComputedMemberExpression(m) => {
                self.chain_expr(&m.object, recv_reg, skip)?;
                if m.optional {
                    self.branch_nullish(recv_reg, skip)?;
                }
                if self.is_resumable() && expr_suspends(&m.expression) {
                    let sm = self.spill_mark();
                    let recv_slot = self.spill(recv_reg)?;
                    let mark = self.mark();
                    let key = self.expr(&m.expression)?;
                    self.load_spill(recv_reg, recv_slot)?;
                    self.emit(Opcode::GetByVal, &[fn_reg, recv_reg, key]);
                    self.release(mark);
                    self.release_spill(sm);
                } else {
                    let mark = self.mark();
                    let key = self.expr(&m.expression)?;
                    self.emit(Opcode::GetByVal, &[fn_reg, recv_reg, key]);
                    self.release(mark);
                }
            }
            ChainElement::PrivateFieldExpression(m) => {
                self.chain_expr(&m.object, recv_reg, skip)?;
                if m.optional {
                    self.branch_nullish(recv_reg, skip)?;
                }
                let (class_id, priv_idx) = self.analysis.private_refs[&m.span.start];
                self.emit_private_get(fn_reg, recv_reg, class_id, priv_idx)?;
            }
            ChainElement::TSNonNullExpression(e) => {
                match unwrap_ts(&e.expression) {
                    Expression::StaticMemberExpression(m) => {
                        self.chain_expr(&m.object, recv_reg, skip)?;
                        if m.optional {
                            self.branch_nullish(recv_reg, skip)?;
                        }
                        self.get_id(fn_reg, recv_reg, m.property.name.as_str())?;
                        self.emit_outer_ts_wrappers(&e.expression, fn_reg)?;
                    }
                    Expression::ComputedMemberExpression(m) => {
                        self.chain_expr(&m.object, recv_reg, skip)?;
                        if m.optional {
                            self.branch_nullish(recv_reg, skip)?;
                        }
                        let mark = self.mark();
                        let key = self.expr(&m.expression)?;
                        self.emit(Opcode::GetByVal, &[fn_reg, recv_reg, key]);
                        self.release(mark);
                        self.emit_outer_ts_wrappers(&e.expression, fn_reg)?;
                    }
                    Expression::PrivateFieldExpression(m) => {
                        self.chain_expr(&m.object, recv_reg, skip)?;
                        if m.optional {
                            self.branch_nullish(recv_reg, skip)?;
                        }
                        let (class_id, priv_idx) = self.analysis.private_refs[&m.span.start];
                        self.emit_private_get(fn_reg, recv_reg, class_id, priv_idx)?;
                        self.emit_outer_ts_wrappers(&e.expression, fn_reg)?;
                    }
                    _ => {
                        self.chain_expr(&e.expression, fn_reg, skip)?;
                        self.emit(Opcode::LoadUndef, &[recv_reg]);
                    }
                }
                self.emit_non_null_guard(fn_reg, e.span.start)?;
            }
            _ => {
                self.chain_element(element, fn_reg, skip)?;
                self.emit(Opcode::LoadUndef, &[recv_reg]);
            }
        }
        self.ir.jump(end);
        self.ir.bind(skip);
        self.emit(Opcode::LoadUndef, &[fn_reg]);
        self.emit(Opcode::LoadUndef, &[recv_reg]);
        self.ir.bind(end);
        Ok((fn_reg, recv_reg))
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
                self.check_strict_delete(dst)?;
            }
            ChainElement::ComputedMemberExpression(m) => {
                let obj = self.alloc()?;
                self.chain_expr(&m.object, obj, skip)?;
                if m.optional {
                    self.branch_nullish(obj, skip)?;
                }
                if self.is_resumable() && expr_suspends(&m.expression) {
                    let sm = self.spill_mark();
                    let obj_slot = self.spill(obj)?;
                    let key = self.expr(&m.expression)?;
                    let obj2 = self.alloc()?;
                    self.load_spill(obj2, obj_slot)?;
                    self.emit(Opcode::DeleteByVal, &[dst, obj2, key]);
                    self.release_spill(sm);
                } else {
                    let key = self.expr(&m.expression)?;
                    self.emit(Opcode::DeleteByVal, &[dst, obj, key]);
                }
                self.check_strict_delete(dst)?;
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
                if self.is_resumable() && expr_suspends(&m.expression) {
                    let sm = self.spill_mark();
                    let obj_slot = self.spill(obj)?;
                    let key = self.expr(&m.expression)?;
                    let obj2 = self.alloc()?;
                    self.load_spill(obj2, obj_slot)?;
                    self.emit(Opcode::GetByVal, &[dst, obj2, key]);
                    self.release_spill(sm);
                } else {
                    let key = self.expr(&m.expression)?;
                    self.emit(Opcode::GetByVal, &[dst, obj, key]);
                }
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
            ChainElement::TSNonNullExpression(e) => {
                self.chain_expr(&e.expression, dst, skip)?;
                self.emit_non_null_guard(dst, e.span.start)
            }
        };
        self.ir.set_span(prev_span);
        res
    }

    fn chain_expr(&mut self, expr: &Expression<'a>, dst: u8, skip: Label) -> Result<()> {
        let orig_expr = expr;
        match unwrap_ts(expr) {
            Expression::StaticMemberExpression(m) => {
                if matches!(unwrap_parens_and_ts(&m.object), Expression::Super(_)) {
                    let mark = self.mark();
                    let (target, recv, key) = self.eval_super_ref(
                        None,
                        Some(m.property.name.as_str()),
                        "super property outside class method",
                    )?;
                    self.emit_super_get_ref(dst, target, recv, &key)?;
                    self.release(mark);
                    return self.emit_outer_ts_wrappers(orig_expr, dst);
                }
                let mark = self.mark();
                let obj = self.alloc()?;
                self.chain_expr(&m.object, obj, skip)?;
                if m.optional {
                    self.branch_nullish(obj, skip)?;
                }
                self.get_id(dst, obj, m.property.name.as_str())?;
                self.release(mark);
                self.emit_outer_ts_wrappers(orig_expr, dst)
            }
            Expression::ComputedMemberExpression(m) => {
                if matches!(unwrap_parens_and_ts(&m.object), Expression::Super(_)) {
                    let mark = self.mark();
                    let (target, recv, key) = self.eval_super_ref(
                        Some(&m.expression),
                        None,
                        "super property outside class method",
                    )?;
                    self.emit_super_get_ref(dst, target, recv, &key)?;
                    self.release(mark);
                    return self.emit_outer_ts_wrappers(orig_expr, dst);
                }
                let mark = self.mark();
                let obj = self.alloc()?;
                self.chain_expr(&m.object, obj, skip)?;
                if m.optional {
                    self.branch_nullish(obj, skip)?;
                }
                if self.is_resumable() && expr_suspends(&m.expression) {
                    let sm = self.spill_mark();
                    let obj_slot = self.spill(obj)?;
                    let key = self.expr(&m.expression)?;
                    let obj2 = self.alloc()?;
                    self.load_spill(obj2, obj_slot)?;
                    self.emit(Opcode::GetByVal, &[dst, obj2, key]);
                    self.release_spill(sm);
                } else {
                    let key = self.expr(&m.expression)?;
                    self.emit(Opcode::GetByVal, &[dst, obj, key]);
                }
                self.release(mark);
                self.emit_outer_ts_wrappers(orig_expr, dst)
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
                self.emit_outer_ts_wrappers(orig_expr, dst)
            }
            Expression::CallExpression(c) => {
                self.chain_call(c, dst, skip)?;
                self.emit_outer_ts_wrappers(orig_expr, dst)
            }
            other => {
                self.expr_into(other, dst)?;
                self.emit_outer_ts_wrappers(orig_expr, dst)
            }
        }
    }

    fn chain_call(&mut self, c: &CallExpression<'a>, dst: u8, skip: Label) -> Result<()> {
        if !c.optional && matches!(unwrap_parens_and_ts(&c.callee), Expression::Super(_)) {
            return self.emit_super_call(&c.arguments, dst);
        }
        let has_spread = c.arguments.iter().any(|a| a.as_expression().is_none());
        if self.is_resumable() && (expr_suspends(&c.callee) || args_suspend(&c.arguments)) {
            let sm = self.spill_mark();
            let mark = self.mark();
            let callee_slot;
            let recv_slot;
            match unwrap_parens_and_ts(&c.callee) {
                Expression::StaticMemberExpression(m) => {
                    let obj = self.alloc()?;
                    self.chain_expr(&m.object, obj, skip)?;
                    if m.optional {
                        self.branch_nullish(obj, skip)?;
                    }
                    recv_slot = self.spill(obj)?;
                    let fn_reg = self.alloc()?;
                    self.get_id(fn_reg, obj, m.property.name.as_str())?;
                    self.emit_outer_ts_wrappers_parens(&c.callee, fn_reg)?;
                    callee_slot = self.spill(fn_reg)?;
                }
                Expression::ComputedMemberExpression(m) => {
                    let obj = self.alloc()?;
                    self.chain_expr(&m.object, obj, skip)?;
                    if m.optional {
                        self.branch_nullish(obj, skip)?;
                    }
                    recv_slot = self.spill(obj)?;
                    let key = self.expr(&m.expression)?;
                    let obj2 = self.alloc()?;
                    self.load_spill(obj2, recv_slot)?;
                    let fn_reg = self.alloc()?;
                    self.emit(Opcode::GetByVal, &[fn_reg, obj2, key]);
                    self.emit_outer_ts_wrappers_parens(&c.callee, fn_reg)?;
                    callee_slot = self.spill(fn_reg)?;
                }
                Expression::PrivateFieldExpression(m) => {
                    let obj = self.alloc()?;
                    self.chain_expr(&m.object, obj, skip)?;
                    if m.optional {
                        self.branch_nullish(obj, skip)?;
                    }
                    recv_slot = self.spill(obj)?;
                    let fn_reg = self.alloc()?;
                    let (class_id, priv_idx) = self.analysis.private_refs[&m.span.start];
                    self.emit_private_get(fn_reg, obj, class_id, priv_idx)?;
                    self.emit_outer_ts_wrappers_parens(&c.callee, fn_reg)?;
                    callee_slot = self.spill(fn_reg)?;
                }
                Expression::ChainExpression(ch) => {
                    let (fn_reg, recv_reg) = self.chain_with_receiver(&ch.expression)?;
                    self.emit_outer_ts_wrappers_parens(&c.callee, fn_reg)?;
                    callee_slot = self.spill(fn_reg)?;
                    recv_slot = self.spill(recv_reg)?;
                }
                other => {
                    let fn_reg = self.alloc()?;
                    self.chain_expr(other, fn_reg, skip)?;
                    self.emit_outer_ts_wrappers_parens(&c.callee, fn_reg)?;
                    callee_slot = self.spill(fn_reg)?;
                    let u = self.alloc()?;
                    self.emit(Opcode::LoadUndef, &[u]);
                    recv_slot = self.spill(u)?;
                }
            }
            self.release(mark);
            if c.optional {
                let fn_reg = self.alloc()?;
                self.load_spill(fn_reg, callee_slot)?;
                self.branch_nullish(fn_reg, skip)?;
                self.release(mark);
            }
            self.resumable_finish_call(callee_slot, recv_slot, &c.arguments, dst, false, has_spread)?;
            self.release_spill(sm);
            return Ok(());
        }

        let mark = self.mark();
        let base = if has_spread {
            self.alloc_n(2)?
        } else {
            self.alloc_n(c.arguments.len() + 2)?
        };
        match unwrap_parens_and_ts(&c.callee) {
            Expression::StaticMemberExpression(m) => {
                if matches!(unwrap_parens_and_ts(&m.object), Expression::Super(_)) {
                    let m2 = self.mark();
                    let (target, recv, key) = self.eval_super_ref(
                        None,
                        Some(m.property.name.as_str()),
                        "super property outside class method",
                    )?;
                    self.mov(base + 1, recv);
                    self.emit_super_get_ref(base, target, recv, &key)?;
                    self.release(m2);
                } else {
                    self.chain_expr(&m.object, base + 1, skip)?;
                    if m.optional {
                        self.branch_nullish(base + 1, skip)?;
                    }
                    self.get_id(base, base + 1, m.property.name.as_str())?;
                }
            }
            Expression::ComputedMemberExpression(m) => {
                if matches!(unwrap_parens_and_ts(&m.object), Expression::Super(_)) {
                    let m2 = self.mark();
                    let (target, recv, key) = self.eval_super_ref(
                        Some(&m.expression),
                        None,
                        "super property outside class method",
                    )?;
                    self.mov(base + 1, recv);
                    self.emit_super_get_ref(base, target, recv, &key)?;
                    self.release(m2);
                } else {
                    self.chain_expr(&m.object, base + 1, skip)?;
                    if m.optional {
                        self.branch_nullish(base + 1, skip)?;
                    }
                    let key = self.expr(&m.expression)?;
                    self.emit(Opcode::GetByVal, &[base, base + 1, key]);
                }
            }
            Expression::PrivateFieldExpression(m) => {
                self.chain_expr(&m.object, base + 1, skip)?;
                if m.optional {
                    self.branch_nullish(base + 1, skip)?;
                }
                let (class_id, priv_idx) = self.analysis.private_refs[&m.span.start];
                self.emit_private_get(base, base + 1, class_id, priv_idx)?;
            }
            Expression::ChainExpression(ch) => {
                let (fn_reg, recv_reg) = self.chain_with_receiver(&ch.expression)?;
                self.mov(base, fn_reg);
                self.mov(base + 1, recv_reg);
            }
            other => {
                self.chain_expr(other, base, skip)?;
                self.emit(Opcode::LoadUndef, &[base + 1]);
            }
        }
        self.emit_outer_ts_wrappers_parens(&c.callee, base)?;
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
            let apply = self.alloc()?;
            self.get_id(apply, base, "apply")?;
            self.call_registers(dst, apply, Some(base), &[base + 1, arr])?;
        } else {
            for (index, argument) in c.arguments.iter().enumerate() {
                self.expr_into(argument.to_expression(), base + 2 + index as u8)?;
            }
            self.emit(Opcode::Call, &[dst, base, c.arguments.len() as u8]);
        }
        self.release(mark);
        Ok(())
    }

    fn load_jsx_react(&mut self, dst: u8, span_start: u32) -> Result<()> {
        if let Some(&sym) = self.analysis.jsx_react_symbols.get(&span_start) {
            self.load_binding(dst, Some(sym), "React")
        } else {
            self.get_global(dst, "React")
        }
    }

    /// Lower a JSX element (`<Tag ...>...</Tag>`), dispatching to Automatic or Classic runtime.
    pub(crate) fn jsx_element(&mut self, el: &JSXElement<'a>, dst: u8) -> Result<()> {
        if let Some(rt_mod) = self.analysis.jsx_runtime_mod {
            return self.jsx_element_automatic(el, rt_mod, dst);
        }
        let suspends = self.is_resumable() && jsx_element_suspends(el);
        let sm = self.spill_mark();
        let mark = self.mark();
        let react = self.alloc()?;
        self.load_jsx_react(react, el.span.start)?;
        let create = self.alloc()?;
        self.get_id(create, react, "createElement")?;
        let tag = self.alloc()?;
        self.jsx_element_name(&el.opening_element.name, tag)?;

        if suspends {
            let react_slot = self.spill(react)?;
            let create_slot = self.spill(create)?;
            let tag_slot = self.spill(tag)?;
            let props_slot = if el.opening_element.attributes.is_empty() {
                let p = self.alloc()?;
                self.emit(Opcode::LoadNull, &[p]);
                self.spill(p)?
            } else {
                let p = self.alloc()?;
                self.emit(
                    Opcode::NewObject,
                    &[p, el.opening_element.attributes.len().min(255) as u8],
                );
                let ps = self.spill(p)?;
                self.release(mark);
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
                            self.jsx_attr_value(&a.value, val)?;
                            let p_reg = self.alloc()?;
                            self.load_spill(p_reg, ps)?;
                            self.put_id(p_reg, &name, val)?;
                        }
                        JSXAttributeItem::SpreadAttribute(s) => {
                            let val = self.expr(&s.argument)?;
                            let p_reg = self.alloc()?;
                            self.load_spill(p_reg, ps)?;
                            let obj = self.alloc()?;
                            self.get_global(obj, "Object")?;
                            let assign = self.alloc()?;
                            self.get_id(assign, obj, "assign")?;
                            let ign = self.alloc()?;
                            self.call_registers(ign, assign, Some(obj), &[p_reg, val])?;
                        }
                    }
                    self.release(mark);
                }
                ps
            };
            self.jsx_finish_resumable(react_slot, create_slot, tag_slot, props_slot, &el.children, dst)?;
            self.release(mark);
            self.release_spill(sm);
            return Ok(());
        }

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
                        self.jsx_attr_value(&a.value, val)?;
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
        self.jsx_finish_sync(react, create, tag, props, &el.children, dst)?;
        self.release(mark);
        Ok(())
    }

    /// Lower a JSX fragment (`<>...</>`), dispatching to Automatic or Classic runtime.
    pub(crate) fn jsx_fragment(&mut self, frag: &JSXFragment<'a>, dst: u8) -> Result<()> {
        if let Some(rt_mod) = self.analysis.jsx_runtime_mod {
            return self.jsx_fragment_automatic(frag, rt_mod, dst);
        }
        let suspends = self.is_resumable() && jsx_children_suspend(&frag.children);
        let sm = self.spill_mark();
        let mark = self.mark();
        let react = self.alloc()?;
        self.load_jsx_react(react, frag.span.start)?;
        let create = self.alloc()?;
        self.get_id(create, react, "createElement")?;
        let tag = self.alloc()?;
        self.get_id(tag, react, "Fragment")?;
        let props = self.alloc()?;
        self.emit(Opcode::LoadNull, &[props]);
        if suspends {
            let react_slot = self.spill(react)?;
            let create_slot = self.spill(create)?;
            let tag_slot = self.spill(tag)?;
            let props_slot = self.spill(props)?;
            self.release(mark);
            self.jsx_finish_resumable(
                react_slot,
                create_slot,
                tag_slot,
                props_slot,
                &frag.children,
                dst,
            )?;
            self.release_spill(sm);
        } else {
            self.jsx_finish_sync(react, create, tag, props, &frag.children, dst)?;
        }
        self.release(mark);
        Ok(())
    }

    pub(crate) fn jsx_attr_value_pub(
        &mut self,
        value: &Option<JSXAttributeValue<'a>>,
        dst: u8,
    ) -> Result<()> {
        self.jsx_attr_value(value, dst)
    }

    fn jsx_attr_value(&mut self, value: &Option<JSXAttributeValue<'a>>, dst: u8) -> Result<()> {
        match value {
            None => self.emit(Opcode::LoadTrue, &[dst]),
            Some(JSXAttributeValue::StringLiteral(s)) => {
                let decoded = decode_html_entities(&s.value.display().to_string());
                self.string(dst, &decoded);
            }
            Some(JSXAttributeValue::ExpressionContainer(c)) => match &c.expression {
                JSXExpression::EmptyExpression(_) => self.emit(Opcode::LoadUndef, &[dst]),
                other => self.expr_into(other.to_expression(), dst)?,
            },
            Some(JSXAttributeValue::Element(e)) => self.jsx_element(e, dst)?,
            Some(JSXAttributeValue::Fragment(f)) => self.jsx_fragment(f, dst)?,
        }
        Ok(())
    }

    fn jsx_finish_sync(
        &mut self,
        react: u8,
        create: u8,
        tag: u8,
        props: u8,
        children: &[JSXChild<'a>],
        dst: u8,
    ) -> Result<()> {
        let has_spread = children.iter().any(|c| matches!(c, JSXChild::Spread(_)));
        if has_spread {
            let arr = self.alloc()?;
            self.emit_u16(Opcode::NewArray, arr, 0);
            self.emit(Opcode::ArrayPush, &[arr, tag]);
            self.emit(Opcode::ArrayPush, &[arr, props]);
            let cm = self.mark();
            for child in children {
                match child {
                    JSXChild::Text(t) => {
                        if let Some(cleaned) = clean_jsx_text(t.value.as_str()) {
                            let reg = self.alloc()?;
                            self.string(reg, &cleaned);
                            self.emit(Opcode::ArrayPush, &[arr, reg]);
                        }
                    }
                    JSXChild::ExpressionContainer(c) => {
                        if !matches!(c.expression, JSXExpression::EmptyExpression(_)) {
                            let reg = self.expr(c.expression.to_expression())?;
                            self.emit(Opcode::ArrayPush, &[arr, reg]);
                        }
                    }
                    JSXChild::Element(e) => {
                        let reg = self.alloc()?;
                        self.jsx_element(e, reg)?;
                        self.emit(Opcode::ArrayPush, &[arr, reg]);
                    }
                    JSXChild::Fragment(f) => {
                        let reg = self.alloc()?;
                        self.jsx_fragment(f, reg)?;
                        self.emit(Opcode::ArrayPush, &[arr, reg]);
                    }
                    JSXChild::Spread(s) => {
                        let reg = self.expr(&s.expression)?;
                        self.append_iterable(arr, reg)?;
                    }
                }
                self.release(cm);
            }
            let apply = self.alloc()?;
            self.get_id(apply, create, "apply")?;
            self.call_registers(dst, apply, Some(create), &[react, arr])?;
        } else {
            let mut args = vec![tag, props];
            for child in children {
                match child {
                    JSXChild::Text(t) => {
                        if let Some(cleaned) = clean_jsx_text(t.value.as_str()) {
                            let reg = self.alloc()?;
                            self.string(reg, &cleaned);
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
                    JSXChild::Spread(_) => unreachable!(),
                }
            }
            self.call_registers(dst, create, Some(react), &args)?;
        }
        Ok(())
    }

    fn jsx_finish_resumable(
        &mut self,
        react_slot: u32,
        create_slot: u32,
        tag_slot: u32,
        props_slot: u32,
        children: &[JSXChild<'a>],
        dst: u8,
    ) -> Result<()> {
        let sm = self.spill_mark();
        let mark = self.mark();
        let arr = self.alloc()?;
        self.emit_u16(Opcode::NewArray, arr, 0);
        let tag = self.alloc()?;
        self.load_spill(tag, tag_slot)?;
        self.emit(Opcode::ArrayPush, &[arr, tag]);
        let props = self.alloc()?;
        self.load_spill(props, props_slot)?;
        self.emit(Opcode::ArrayPush, &[arr, props]);
        let arr_slot = self.spill(arr)?;
        self.release(mark);
        for child in children {
            match child {
                JSXChild::Text(t) => {
                    if let Some(cleaned) = clean_jsx_text(t.value.as_str()) {
                        let reg = self.alloc()?;
                        self.string(reg, &cleaned);
                        let a = self.alloc()?;
                        self.load_spill(a, arr_slot)?;
                        self.emit(Opcode::ArrayPush, &[a, reg]);
                    }
                }
                JSXChild::ExpressionContainer(c) => {
                    if !matches!(c.expression, JSXExpression::EmptyExpression(_)) {
                        let reg = self.expr(c.expression.to_expression())?;
                        let a = self.alloc()?;
                        self.load_spill(a, arr_slot)?;
                        self.emit(Opcode::ArrayPush, &[a, reg]);
                    }
                }
                JSXChild::Element(e) => {
                    let reg = self.alloc()?;
                    self.jsx_element(e, reg)?;
                    let a = self.alloc()?;
                    self.load_spill(a, arr_slot)?;
                    self.emit(Opcode::ArrayPush, &[a, reg]);
                }
                JSXChild::Fragment(f) => {
                    let reg = self.alloc()?;
                    self.jsx_fragment(f, reg)?;
                    let a = self.alloc()?;
                    self.load_spill(a, arr_slot)?;
                    self.emit(Opcode::ArrayPush, &[a, reg]);
                }
                JSXChild::Spread(s) => {
                    let reg = self.expr(&s.expression)?;
                    let a = self.alloc()?;
                    self.load_spill(a, arr_slot)?;
                    self.append_iterable(a, reg)?;
                }
            }
            self.release(mark);
        }
        let react = self.alloc()?;
        self.load_spill(react, react_slot)?;
        let create = self.alloc()?;
        self.load_spill(create, create_slot)?;
        let args_arr = self.alloc()?;
        self.load_spill(args_arr, arr_slot)?;
        let apply = self.alloc()?;
        self.get_id(apply, create, "apply")?;
        self.call_registers(dst, apply, Some(create), &[react, args_arr])?;
        self.release(mark);
        self.release_spill(sm);
        Ok(())
    }

    pub(crate) fn jsx_element_name_pub(
        &mut self,
        name: &JSXElementName<'a>,
        dst: u8,
    ) -> Result<()> {
        self.jsx_element_name(name, dst)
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
}
