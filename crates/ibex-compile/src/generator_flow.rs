//! Resumable exception regions and completion routing across finally blocks.

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::{CompileError, Result, generator::Machine};

type Target = Option<(usize, usize)>;

impl<'a> Machine<'a> {
    pub(super) fn build_enhanced(mut self, function: &'a Function<'a>) -> Result<String> {
        let p = self.prefix.clone();
        let finish = self.state(format!("{p}state=-1;return {{value:void 0,done:true}};"));
        let first = self.flow_sequence(
            &function.body.as_ref().unwrap().statements,
            finish,
            None,
            None,
        )?;
        let name = function
            .id
            .as_ref()
            .map(|id| self.text(id.span))
            .unwrap_or_default();
        let params = self.text(function.params.span);
        let params = if params.starts_with('(') {
            params
        } else {
            format!("({params})")
        };
        let locals = if self.locals.is_empty() {
            String::new()
        } else {
            format!("let {};", self.locals.join(","))
        };
        let cases = self
            .states
            .iter()
            .enumerate()
            .map(|(i, s)| format!("case {i}:{{{s}}}"))
            .collect::<String>();
        let handlers = self
            .handlers
            .iter()
            .enumerate()
            .filter_map(|(i, h)| h.map(|h| format!("case {i}:{p}state={h};continue;")))
            .collect::<String>();
        let returns = self
            .returns
            .iter()
            .map(|(i, r)| format!("case {i}:{p}state={r};break;"))
            .collect::<String>();
        let hoisted = self.hoisted.join("\n");
        let this_bind = if self.uses_this {
            format!("const {p}this=this;")
        } else {
            String::new()
        };
        let args_bind = if self.uses_arguments {
            format!("const {p}arguments=arguments;")
        } else {
            String::new()
        };
        Ok(format!(
            r#"function {name}{params} {{
            {locals}{hoisted}
            {this_bind}{args_bind}
            let {p}state={first}, {p}running=false, {p}started=false, {p}exception;
            function {p}next({p}input,{p}mode) {{
                if({p}running) throw new TypeError("Generator is already running");
                {p}running=true;
                try {{
                    if(!{p}started&&{p}mode===1){{{p}state=-1;throw {p}input;}}
                    {p}started=true;
                    while(true) {{
                        try {{
                            if({p}mode===1) {{ {p}mode=0;throw {p}input; }}
                            if({p}mode===2) {{
                                {p}mode=0;
                                switch({p}state) {{ {returns} default:{p}state=-1;return {{value:{p}input,done:true}}; }}
                            }}
                            switch({p}state) {{ {cases} default:return {{value:void 0,done:true}}; }}
                        }} catch({p}error) {{
                            {p}exception={p}error;
                            switch({p}state) {{ {handlers} default:{p}state=-1;throw {p}error; }}
                        }}
                    }}
                }} finally {{ {p}running=false; }}
            }}
            return {{next:function(value){{return {p}next(value,0);}},
                throw:function(error){{return {p}next(error,1);}},
                return:function(value){{return {p}next(value,2);}},
                [Symbol.iterator]:function(){{return this;}}
            }};
        }}"#
        ))
    }

    pub(super) fn unwind(&mut self, mut next: usize, depth: usize) -> Result<usize> {
        let saved = self.finalizers.clone();
        let handler = self.handler;
        for i in depth..saved.len() {
            self.finalizers = saved[..i].to_vec();
            self.handler = saved[i].1;
            next = self.flow_sequence(&saved[i].0.body, next, None, None)?;
        }
        self.finalizers = saved;
        self.handler = handler;
        Ok(next)
    }

    fn flow_sequence(
        &mut self,
        body: &'a [Statement<'a>],
        mut next: usize,
        break_to: Target,
        continue_to: Target,
    ) -> Result<usize> {
        for s in body.iter().rev() {
            next = self.flow(s, next, break_to, continue_to)?;
        }
        Ok(next)
    }

    fn flow_declarations(&mut self, d: &VariableDeclaration<'a>, mut next: usize) -> Result<usize> {
        for d in d.declarations.iter().rev() {
            if let Some(init) = &d.init {
                let value = self.temp();
                let bind = self.step(format!("({}=({value}))", self.text(d.id.span())), next);
                next = self.eval(init, &value, bind)?;
            }
        }
        Ok(next)
    }

    fn flow(
        &mut self,
        statement: &'a Statement<'a>,
        next: usize,
        break_to: Target,
        continue_to: Target,
    ) -> Result<usize> {
        match statement {
            Statement::BlockStatement(b) => {
                self.flow_sequence(&b.body, next, break_to, continue_to)
            }
            Statement::EmptyStatement(_) => Ok(next),
            Statement::VariableDeclaration(d) => self.flow_declarations(d, next),
            Statement::ExpressionStatement(e) => {
                let temp = self.temp();
                self.eval(&e.expression, &temp, next)
            }
            Statement::ReturnStatement(r) => {
                let value = self.temp();
                let finish = self.state(format!(
                    "{}state=-1;return {{value:{value},done:true}};",
                    self.prefix
                ));
                let finish = self.unwind(finish, 0)?;
                if let Some(e) = &r.argument {
                    self.eval(e, &value, finish)
                } else {
                    Ok(self.step(format!("{value}=void 0"), finish))
                }
            }
            Statement::ThrowStatement(t) => {
                let value = self.temp();
                let throw = self.state(format!("throw {value};"));
                self.eval(&t.argument, &value, throw)
            }
            Statement::IfStatement(i) => {
                let yes = self.flow(&i.consequent, next, break_to, continue_to)?;
                let no = i
                    .alternate
                    .as_ref()
                    .map(|s| self.flow(s, next, break_to, continue_to))
                    .transpose()?
                    .unwrap_or(next);
                let test = self.temp();
                let branch = self.state(format!(
                    "if({test}){{{}}}else{{{}}}",
                    self.goto(yes),
                    self.goto(no)
                ));
                self.eval(&i.test, &test, branch)
            }
            Statement::WhileStatement(w) => self.flow_loop(&w.test, &w.body, next, false),
            Statement::DoWhileStatement(w) => self.flow_loop(&w.test, &w.body, next, true),
            Statement::ForStatement(f) => {
                let test = self.reserve();
                let depth = self.finalizers.len();
                let update = if let Some(e) = &f.update {
                    let t = self.temp();
                    self.eval(e, &t, test)?
                } else {
                    test
                };
                let body =
                    self.flow(&f.body, update, Some((next, depth)), Some((update, depth)))?;
                let test_start = if let Some(e) = &f.test {
                    let value = self.temp();
                    let branch = self.state(format!(
                        "if({value}){{{}}}else{{{}}}",
                        self.goto(body),
                        self.goto(next)
                    ));
                    self.eval(e, &value, branch)?
                } else {
                    body
                };
                self.states[test] = self.goto(test_start);
                match &f.init {
                    Some(ForStatementInit::VariableDeclaration(d)) => {
                        self.flow_declarations(d, test)
                    }
                    Some(e) => {
                        let value = self.temp();
                        self.eval(e.to_expression(), &value, test)
                    }
                    None => Ok(test),
                }
            }
            Statement::BreakStatement(b) if b.label.is_none() => {
                let (t, d) =
                    break_to.ok_or_else(|| CompileError::new("generator break has no target"))?;
                self.unwind(t, d)
            }
            Statement::ContinueStatement(c) if c.label.is_none() => {
                let (t, d) = continue_to
                    .ok_or_else(|| CompileError::new("generator continue has no target"))?;
                self.unwind(t, d)
            }
            Statement::TryStatement(t) => {
                let outer = self.handler;
                let normal = if let Some(f) = &t.finalizer {
                    self.flow_sequence(&f.body, next, break_to, continue_to)?
                } else {
                    next
                };
                let exceptional = if let Some(f) = &t.finalizer {
                    let saved = self.temp();
                    let rethrow = self.state(format!("throw {saved};"));
                    let cleanup = self.flow_sequence(&f.body, rethrow, break_to, continue_to)?;
                    Some(self.step(format!("{saved}={}exception", self.prefix), cleanup))
                } else {
                    outer
                };
                if let Some(f) = &t.finalizer {
                    self.finalizers.push((f, outer));
                }
                self.handler = exceptional;
                let caught = if let Some(h) = &t.handler {
                    let body = self.flow_sequence(&h.body.body, normal, break_to, continue_to)?;
                    Some(if let Some(p) = &h.param {
                        self.step(
                            format!("({}={}exception)", self.text(p.pattern.span()), self.prefix),
                            body,
                        )
                    } else {
                        body
                    })
                } else {
                    exceptional
                };
                self.handler = caught;
                let body = self.flow_sequence(&t.block.body, normal, break_to, continue_to)?;
                self.handler = outer;
                if t.finalizer.is_some() {
                    self.finalizers.pop();
                }
                Ok(body)
            }
            Statement::FunctionDeclaration(f) => {
                self.hoisted.push(self.text(f.span));
                Ok(next)
            }
            _ => Err(CompileError::new(format!(
                "unsupported resumable control flow at byte {}",
                statement.span().start
            ))),
        }
    }

    fn flow_loop(
        &mut self,
        test: &Expression<'a>,
        body: &'a Statement<'a>,
        next: usize,
        first: bool,
    ) -> Result<usize> {
        let top = self.reserve();
        let depth = self.finalizers.len();
        let body = self.flow(body, top, Some((next, depth)), Some((top, depth)))?;
        let value = self.temp();
        let branch = self.state(format!(
            "if({value}){{{}}}else{{{}}}",
            self.goto(body),
            self.goto(next)
        ));
        let start = self.eval(test, &value, branch)?;
        self.states[top] = self.goto(start);
        Ok(if first { body } else { top })
    }
}
