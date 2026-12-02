//! AOT lowering of structured synchronous generators to closure-backed state machines.
//! No generator opcode or runtime parser is required. Unsupported suspension forms fail.

use std::collections::HashMap;

use oxc_allocator::Allocator;
use oxc_ast::{AstKind, ast::*};
use oxc_parser::Parser;
use oxc_semantic::{Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, SourceType, Span};

use crate::{CompileError, Result};

pub(crate) fn lower(source: &str, source_type: SourceType) -> Result<String> {
    let helper_prefix = crate::syntax::prefix(source, "gen");
    let mut source = source.to_string();
    let mut used = false;
    // Each pass consumes the innermost generators, so nested functions keep their scopes.
    for _ in 0..64 {
        let allocator = Allocator::default();
        let parsed = Parser::new(&allocator, &source, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            return Err(CompileError::new(
                parsed
                    .diagnostics
                    .iter()
                    .map(|d| {
                        d.clone()
                            .render_with_source_code(source.as_str())
                            .to_string()
                    })
                    .collect::<Vec<_>>()
                    .join("\n"),
            ));
        }
        let built = SemanticBuilder::new()
            .with_build_nodes(true)
            .with_check_syntax_error(true)
            .build(&parsed.program);
        if !built.diagnostics.is_empty() {
            return Err(CompileError::new(
                built
                    .diagnostics
                    .into_iter()
                    .map(|d| d.render_with_source_code(source.as_str()).to_string())
                    .collect::<Vec<_>>()
                    .join("\n"),
            ));
        }
        let functions = built
            .semantic
            .nodes()
            .iter()
            .filter_map(|node| match node.kind() {
                AstKind::Function(function) if function.generator => Some(function),
                _ => None,
            })
            .collect::<Vec<_>>();
        if functions.is_empty() {
            if used {
                source.push_str(&format!(
                    "\nfunction {helper_prefix}busy(){{throw new TypeError(\"Generator is already running\");}}"
                ));
            }
            return Ok(source);
        }
        used = true;
        let mut replacements = Vec::new();
        for &function in &functions {
            if functions.iter().any(|other| {
                other.span.start > function.span.start && other.span.end < function.span.end
            }) {
                continue;
            }
            if function.r#async {
                return Err(CompileError::new("async generators are unsupported"));
            }
            let machine = Machine::new(&source, function, &built.semantic, &helper_prefix)?;
            replacements.push((function.span, machine.build(function)?));
        }
        replacements.sort_by_key(|(span, _)| std::cmp::Reverse(span.start));
        for (span, replacement) in replacements {
            source.replace_range(span.start as usize..span.end as usize, &replacement);
        }
    }
    Err(CompileError::new("generator nesting exceeds 64 levels"))
}

pub(super) struct Machine<'a> {
    pub(super) source: &'a str,
    pub(super) prefix: String,
    pub(super) edits: Vec<(Span, String)>,
    pub(super) locals: Vec<String>,
    pub(super) hoisted: Vec<String>,
    pub(super) states: Vec<String>,
    pub(super) yields: Vec<Span>,
    pub(super) enhanced: bool,
    pub(super) handlers: Vec<Option<usize>>,
    pub(super) handler: Option<usize>,
    pub(super) finalizers: Vec<(&'a BlockStatement<'a>, Option<usize>)>,
    pub(super) returns: Vec<(usize, usize)>,
    pub(super) uses_this: bool,
    pub(super) uses_arguments: bool,
    pub(super) helper_prefix: String,
}

impl<'a> Machine<'a> {
    fn new(
        source: &'a str,
        function: &Function<'a>,
        semantic: &Semantic<'a>,
        helper_prefix: &str,
    ) -> Result<Self> {
        let mut prefix = format!("__ibex_gen_{}_", function.span.start);
        while source.contains(&prefix) {
            prefix.push('_');
        }
        let scope = function.scope_id.get().unwrap();
        let scoping = semantic.scoping();
        let mut names: HashMap<SymbolId, String> = HashMap::new();
        let mut locals = Vec::new();
        for symbol in scoping.symbol_ids() {
            if scoping
                .scope_ancestors(scoping.symbol_scope_id(symbol))
                .find(|&s| scoping.scope_flags(s).is_function())
                != Some(scope)
            {
                continue;
            }
            if scoping.symbol_scope_id(symbol) != scope
                && scoping.symbol_flags(symbol).is_block_scoped()
                && scoping.get_resolved_references(symbol).any(|r| {
                    scoping
                        .scope_ancestors(r.scope_id())
                        .find(|&s| scoping.scope_flags(s).is_function())
                        != Some(scope)
                })
            {
                return Err(CompileError::new(
                    "captured generator block bindings need per-iteration environments",
                ));
            }
            let name = format!("{prefix}local_{}", scoping.symbol_span(symbol).start);
            if !(scoping.symbol_span(symbol).start >= function.params.span.start
                && scoping.symbol_span(symbol).end <= function.params.span.end)
                && !scoping.symbol_flags(symbol).is_function()
            {
                locals.push(name.clone());
            }
            names.insert(symbol, name);
        }
        let mut edits = Vec::new();
        let mut yields = Vec::new();
        let mut uses_this = false;
        let mut uses_arguments = false;
        for node in semantic.nodes().iter() {
            match node.kind() {
                AstKind::IdentifierReference(id) => {
                    let sym = id
                        .reference_id
                        .get()
                        .and_then(|r| scoping.get_reference(r).symbol_id());
                    if let Some(name) = sym.and_then(|s| names.get(&s)) {
                        let name = if matches!(semantic.nodes().parent_kind(node.id()), AstKind::ObjectProperty(p) if p.shorthand)
                        {
                            format!("{}: {name}", id.name)
                        } else {
                            name.clone()
                        };
                        edits.push((id.span, name));
                    } else if sym.is_none()
                        && id.name == "arguments"
                        && scoping.scope_ancestors(node.scope_id()).find(|&s| {
                            scoping.scope_flags(s).is_function() && !scoping.scope_flags(s).is_arrow()
                        }) == Some(scope)
                    {
                        uses_arguments = true;
                        let name = if matches!(semantic.nodes().parent_kind(node.id()), AstKind::ObjectProperty(p) if p.shorthand)
                        {
                            format!("arguments: {prefix}arguments")
                        } else {
                            format!("{prefix}arguments")
                        };
                        edits.push((id.span, name));
                    }
                }
                AstKind::BindingIdentifier(id) => {
                    if let Some(name) = id.symbol_id.get().and_then(|s| names.get(&s)) {
                        let name = if matches!(semantic.nodes().parent_kind(node.id()), AstKind::BindingProperty(p) if p.shorthand)
                        {
                            format!("{}: {name}", id.name)
                        } else {
                            name.clone()
                        };
                        edits.push((id.span, name));
                    }
                }
                AstKind::YieldExpression(e)
                    if e.span.start >= function.span.start && e.span.end <= function.span.end =>
                {
                    yields.push(e.span)
                }
                AstKind::ThisExpression(e)
                    if scoping.scope_ancestors(node.scope_id()).find(|&s| {
                        scoping.scope_flags(s).is_function() && !scoping.scope_flags(s).is_arrow()
                    }) == Some(scope) =>
                {
                    uses_this = true;
                    edits.push((e.span, format!("{prefix}this")))
                }
                _ => {}
            }
        }
        edits.sort_by_key(|(span, _)| span.start);
        edits.dedup_by_key(|(span, _)| *span);
        Ok(Self {
            source,
            prefix,
            edits,
            locals,
            hoisted: Vec::new(),
            states: Vec::new(),
            yields,
            enhanced: source.contains("__ibex_async_")
                || semantic.nodes().iter().any(|n| {
                    let s = n.kind().span();
                    s.start >= function.span.start
                        && s.end <= function.span.end
                        && (matches!(n.kind(), AstKind::TryStatement(_))
                            || matches!(n.kind(), AstKind::YieldExpression(_))
                                && !matches!(
                                    semantic.nodes().parent_kind(n.id()),
                                    AstKind::ExpressionStatement(_)
                                        | AstKind::VariableDeclarator(_)
                                        | AstKind::AssignmentExpression(_)
                                        | AstKind::ReturnStatement(_)
                                ))
                }),
            handlers: Vec::new(),
            handler: None,
            finalizers: Vec::new(),
            returns: Vec::new(),
            uses_this,
            uses_arguments,
            helper_prefix: helper_prefix.to_string(),
        })
    }

    pub(super) fn text(&self, span: Span) -> String {
        let mut output = String::new();
        let mut cursor = span.start as usize;
        for (edit, replacement) in &self.edits {
            if edit.start >= span.start && edit.end <= span.end {
                output.push_str(&self.source[cursor..edit.start as usize]);
                output.push_str(replacement);
                cursor = edit.end as usize;
            }
        }
        output.push_str(&self.source[cursor..span.end as usize]);
        output
    }

    pub(super) fn expression(&self, expression: &Expression<'_>) -> Result<String> {
        let span = expression.span();
        if matches!(expression, Expression::Identifier(_))
            && let Some((_, text)) = self.edits.iter().find(|(s, _)| *s == span)
        {
            return Ok(text
                .split_once(": ")
                .map_or(text.as_str(), |(_, name)| name)
                .into());
        }
        if self
            .yields
            .iter()
            .any(|y| y.start >= span.start && y.end <= span.end)
        {
            return Err(CompileError::new(
                "yield must be a statement or the direct initializer/assignment/return value",
            ));
        }
        Ok(self.text(span))
    }

    pub(super) fn reserve(&mut self) -> usize {
        let id = self.states.len();
        self.states.push(String::new());
        self.handlers.push(self.handler);
        id
    }
    pub(super) fn state(&mut self, code: String) -> usize {
        let id = self.reserve();
        self.states[id] = code;
        id
    }
    pub(super) fn goto(&self, target: usize) -> String {
        format!("{}state={target};continue;", self.prefix)
    }
    pub(super) fn step(&mut self, code: String, next: usize) -> usize {
        self.state(format!("{code};{}", self.goto(next)))
    }

    fn build(mut self, function: &'a Function<'a>) -> Result<String> {
        if self.enhanced {
            return self.build_enhanced(function);
        }
        let finish = self.state(format!("{}state=-1;continue;", self.prefix));
        let first = self.sequence(
            &function.body.as_ref().unwrap().statements,
            finish,
            None,
            None,
        )?;
        self.compact_states(first);
        let params = self.text(function.params.span);
        let params = if params.starts_with('(') {
            params
        } else {
            format!("({params})")
        };
        let name = function
            .id
            .as_ref()
            .map(|id| self.text(id.span))
            .unwrap_or_default();
        let locals = if self.locals.is_empty() {
            String::new()
        } else {
            format!("let {};", self.locals.join(","))
        };
        let cases = self
            .states
            .iter()
            .enumerate()
            .filter(|(_, body)| !body.is_empty())
            .map(|(id, body)| format!("case {id}:{{{body}}}"))
            .collect::<String>();
        let p = &self.prefix;
        self.hoisted.reverse();
        let hoisted = self.hoisted.join("\n");
        let this_bind = if self.uses_this {
            format!("const {p}this = this;")
        } else {
            String::new()
        };
        let args_bind = if self.uses_arguments {
            format!("const {p}arguments = arguments;")
        } else {
            String::new()
        };
        let busy = format!("{}busy", self.helper_prefix);
        let result = format!(
            r#"function {name}{params} {{
                {locals}
                {hoisted}
                {this_bind}
                {args_bind}
                let {p}state = {first}, {p}running = false;
                const {p}iterator = {{
                    next: function({p}input) {{
                        if ({p}running) {busy}();
                        {p}running = true;
                        try {{
                            while (true) {{
                                switch ({p}state) {{
                                    {cases}
                                    default: return {{value: void 0, done: true}};
                                }}
                            }}
                        }} catch ({p}error) {{
                            {p}state = -1;
                            throw {p}error;
                        }} finally {{
                            {p}running = false;
                        }}
                    }},
                    return: function({p}value) {{
                        if ({p}running) {busy}();
                        {p}state = -1;
                        return {{value: {p}value, done: true}};
                    }},
                    throw: function({p}error) {{
                        if ({p}running) {busy}();
                        {p}state = -1;
                        throw {p}error;
                    }}
                }};
                {p}iterator[Symbol.iterator] = function() {{ return this; }};
                return {p}iterator;
            }}"#
        );
        Ok(result)
    }

    // @ref LLP 0003#3-compiler-lowering-for-full-es2024--typescript-ibex-compile — avoid dispatch between straight-line generator steps
    fn compact_states(&mut self, entry: usize) {
        let assignment = format!("{}state=", self.prefix);
        for _ in 0..self.states.len() {
            let mut incoming = vec![0usize; self.states.len()];
            incoming[entry] += 1;
            for body in &self.states {
                for (offset, _) in body.match_indices(&assignment) {
                    let tail = &body[offset + assignment.len()..];
                    let digits = tail.bytes().take_while(u8::is_ascii_digit).count();
                    if let Ok(target) = tail[..digits].parse::<usize>() {
                        incoming[target] += 1;
                    }
                }
            }
            let mut merged = false;
            for (target, &count) in incoming.iter().enumerate() {
                if self.states[target].is_empty() {
                    continue;
                }
                if count == 0 {
                    self.states[target].clear();
                    merged = true;
                    break;
                }
                if count != 1 {
                    continue;
                }
                let edge = self.goto(target);
                let Some(from) = self.states.iter().position(|body| body.contains(&edge)) else {
                    continue;
                };
                if from == target {
                    continue;
                }
                // Suspension edges end in return, so only a continue edge can
                // disappear. Enhanced machines keep their exception-region states.
                let body = self.states[target].clone();
                self.states[from] = self.states[from].replace(&edge, &body);
                self.states[target].clear();
                merged = true;
                break;
            }
            if !merged {
                break;
            }
        }
    }

    fn sequence(
        &mut self,
        statements: &[Statement<'a>],
        mut next: usize,
        break_to: Option<usize>,
        continue_to: Option<usize>,
    ) -> Result<usize> {
        for statement in statements.iter().rev() {
            next = self.statement(statement, next, break_to, continue_to)?;
        }
        Ok(next)
    }

    fn suspension(
        &mut self,
        yield_expression: &YieldExpression<'a>,
        resume: usize,
    ) -> Result<usize> {
        if yield_expression.delegate {
            return Err(CompileError::new("yield* is unsupported"));
        }
        let value = yield_expression
            .argument
            .as_ref()
            .map(|e| self.expression(e))
            .transpose()?
            .unwrap_or_else(|| "void 0".into());
        Ok(self.state(format!(
            "{}state={resume};return {{value:({value}),done:false}};",
            self.prefix
        )))
    }

    fn declarations(
        &mut self,
        declaration: &VariableDeclaration<'a>,
        mut next: usize,
    ) -> Result<usize> {
        for d in declaration.declarations.iter().rev() {
            let Some(init) = &d.init else { continue };
            let target = self.text(d.id.span());
            if let Expression::YieldExpression(y) = init.without_parentheses() {
                let resume = self.step(format!("({target}={}input)", self.prefix), next);
                next = self.suspension(y, resume)?;
            } else {
                next = self.step(format!("({target}=({}))", self.expression(init)?), next);
            }
        }
        Ok(next)
    }

    fn statement(
        &mut self,
        statement: &Statement<'a>,
        next: usize,
        break_to: Option<usize>,
        continue_to: Option<usize>,
    ) -> Result<usize> {
        match statement {
            Statement::BlockStatement(b) => self.sequence(&b.body, next, break_to, continue_to),
            Statement::EmptyStatement(_) => Ok(next),
            Statement::VariableDeclaration(d) => self.declarations(d, next),
            Statement::ExpressionStatement(e) => match e.expression.without_parentheses() {
                Expression::YieldExpression(y) => self.suspension(y, next),
                Expression::AssignmentExpression(a) if a.operator.as_str() == "=" => {
                    if let Expression::YieldExpression(y) = a.right.without_parentheses() {
                        if !matches!(&a.left, AssignmentTarget::AssignmentTargetIdentifier(_)) {
                            return Err(CompileError::new(
                                "a suspended assignment needs a local identifier target",
                            ));
                        }
                        let resume = self.step(
                            format!("({}={}input)", self.text(a.left.span()), self.prefix),
                            next,
                        );
                        self.suspension(y, resume)
                    } else {
                        Ok(self.step(self.expression(&e.expression)?, next))
                    }
                }
                _ => Ok(self.step(self.expression(&e.expression)?, next)),
            },
            Statement::ReturnStatement(r) => {
                if let Some(expression) = &r.argument
                    && let Expression::YieldExpression(y) = expression.without_parentheses()
                {
                    let resume = self.state(format!(
                        "{}state=-1;return {{value:{}input,done:true}};",
                        self.prefix, self.prefix
                    ));
                    return self.suspension(y, resume);
                }
                let value = r
                    .argument
                    .as_ref()
                    .map(|e| self.expression(e))
                    .transpose()?
                    .unwrap_or_else(|| "void 0".into());
                Ok(self.state(format!(
                    "{}state=-1;return {{value:({value}),done:true}};",
                    self.prefix
                )))
            }
            Statement::IfStatement(e) => {
                let yes = self.statement(&e.consequent, next, break_to, continue_to)?;
                let no = if let Some(alternate) = &e.alternate {
                    self.statement(alternate, next, break_to, continue_to)?
                } else {
                    next
                };
                Ok(self.state(format!(
                    "if({}){{{}}}else{{{}}}",
                    self.expression(&e.test)?,
                    self.goto(yes),
                    self.goto(no)
                )))
            }
            Statement::ForStatement(f) => {
                let test = self.reserve();
                let update = if let Some(update) = &f.update {
                    self.step(self.expression(update)?, test)
                } else {
                    test
                };
                let body = self.statement(&f.body, update, Some(next), Some(update))?;
                let condition = f
                    .test
                    .as_ref()
                    .map(|e| self.expression(e))
                    .transpose()?
                    .unwrap_or_else(|| "true".into());
                self.states[test] = format!(
                    "if({condition}){{{}}}else{{{}}}",
                    self.goto(body),
                    self.goto(next)
                );
                if let Some(init) = &f.init {
                    match init {
                        ForStatementInit::VariableDeclaration(d) => self.declarations(d, test),
                        expression => {
                            Ok(self.step(self.expression(expression.to_expression())?, test))
                        }
                    }
                } else {
                    Ok(test)
                }
            }
            Statement::WhileStatement(w) => {
                let test = self.reserve();
                let body = self.statement(&w.body, test, Some(next), Some(test))?;
                self.states[test] = format!(
                    "if({}){{{}}}else{{{}}}",
                    self.expression(&w.test)?,
                    self.goto(body),
                    self.goto(next)
                );
                Ok(test)
            }
            Statement::DoWhileStatement(w) => {
                let test = self.reserve();
                let body = self.statement(&w.body, test, Some(next), Some(test))?;
                self.states[test] = format!(
                    "if({}){{{}}}else{{{}}}",
                    self.expression(&w.test)?,
                    self.goto(body),
                    self.goto(next)
                );
                Ok(body)
            }
            Statement::BreakStatement(b) if b.label.is_none() => {
                break_to.ok_or_else(|| CompileError::new("generator break has no loop"))
            }
            Statement::ContinueStatement(c) if c.label.is_none() => {
                continue_to.ok_or_else(|| CompileError::new("generator continue has no loop"))
            }
            Statement::FunctionDeclaration(f) if !f.generator => {
                self.hoisted.push(self.text(f.span));
                Ok(next)
            }
            Statement::ThrowStatement(t) => {
                Ok(self.state(format!("throw ({});", self.expression(&t.argument)?)))
            }
            _ => Err(CompileError::new(
                "unsupported generator control flow (try, switch, labels, or delegated suspension)",
            )),
        }
    }
}
