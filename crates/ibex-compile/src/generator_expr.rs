//! Evaluation-order preserving expression suspension for generators and awaits.

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::{CompileError, Result, generator::Machine, syntax};

impl<'a> Machine<'a> {
    pub(super) fn temp(&mut self) -> String {
        let name = format!("{}temp_{}", self.prefix, self.locals.len());
        self.locals.push(name.clone());
        name
    }

    pub(super) fn suspends(&self, expression: &Expression<'_>) -> bool {
        let span = expression.span();
        self.yields
            .iter()
            .any(|s| s.start >= span.start && s.end <= span.end)
    }

    pub(super) fn eval(&mut self, e: &Expression<'a>, dst: &str, next: usize) -> Result<usize> {
        if !self.suspends(e) {
            let text = self.expression(e)?;
            return Ok(self.step(format!("{dst}=({text})"), next));
        }
        match e.without_parentheses() {
            Expression::YieldExpression(y) => {
                if y.delegate {
                    return Err(CompileError::new("yield* is unsupported"));
                }
                let resume = self.step(format!("{dst}={}input", self.prefix), next);
                let returned = self.temp();
                let finish = self.state(format!(
                    "{}state=-1;return {{value:{returned},done:true}};",
                    self.prefix
                ));
                let cleanup = self.unwind(finish, 0)?;
                let return_to = self.step(format!("{returned}={}input", self.prefix), cleanup);
                self.returns.push((resume, return_to));
                if let Some(value) = &y.argument {
                    let value_reg = self.temp();
                    let suspend = self.state(format!(
                        "{}state={resume};return {{value:{value_reg},done:false}};",
                        self.prefix
                    ));
                    self.eval(value, &value_reg, suspend)
                } else {
                    Ok(self.state(format!(
                        "{}state={resume};return {{value:void 0,done:false}};",
                        self.prefix
                    )))
                }
            }
            Expression::LogicalExpression(l) => {
                let right = self.eval(&l.right, dst, next)?;
                let condition = match l.operator.as_str() {
                    "&&" => dst.to_string(),
                    "||" => format!("!{dst}"),
                    _ => format!("{dst}===null||{dst}===void 0"),
                };
                let branch = self.state(format!(
                    "if({condition}){{{}}}else{{{}}}",
                    self.goto(right),
                    self.goto(next)
                ));
                self.eval(&l.left, dst, branch)
            }
            Expression::ConditionalExpression(c) => {
                let yes = self.eval(&c.consequent, dst, next)?;
                let no = self.eval(&c.alternate, dst, next)?;
                let test = self.temp();
                let branch = self.state(format!(
                    "if({test}){{{}}}else{{{}}}",
                    self.goto(yes),
                    self.goto(no)
                ));
                self.eval(&c.test, &test, branch)
            }
            Expression::CallExpression(c) => {
                self.eval_call(&c.callee, &c.arguments, dst, next, false)
            }
            Expression::NewExpression(c) => {
                self.eval_call(&c.callee, &c.arguments, dst, next, true)
            }
            Expression::AssignmentExpression(a) => {
                let value = self.temp();
                let mut reference_parts = Vec::new();
                let place = match &a.left {
                    AssignmentTarget::StaticMemberExpression(m) => {
                        let object = self.temp();
                        reference_parts.push((&m.object, object.clone()));
                        format!("{object}.{}", m.property.name)
                    }
                    AssignmentTarget::ComputedMemberExpression(m) => {
                        let object = self.temp();
                        let key = self.temp();
                        reference_parts.push((&m.object, object.clone()));
                        reference_parts.push((&m.expression, key.clone()));
                        format!("{object}[{key}]")
                    }
                    _ => self.text(a.left.span()),
                };
                if let Some(op) = a.operator.to_logical_operator() {
                    let store = self.step(format!("{dst}=({place}={value})"), next);
                    let right = self.eval(&a.right, &value, store)?;
                    let condition = match op.as_str() {
                        "&&" => dst.to_string(),
                        "||" => format!("!{dst}"),
                        _ => format!("{dst}===null||{dst}===void 0"),
                    };
                    let branch = self.state(format!(
                        "if({condition}){{{}}}else{{{}}}",
                        self.goto(right),
                        self.goto(next)
                    ));
                    let mut start = self.step(format!("{dst}={place}"), branch);
                    for (expression, temp) in reference_parts.into_iter().rev() {
                        start = self.eval(expression, &temp, start)?;
                    }
                    return Ok(start);
                }
                let mut next = if a.operator.as_str() == "=" {
                    self.step(format!("{dst}=({place}={value})"), next)
                } else {
                    let old = self.temp();
                    let op = a.operator.to_binary_operator().ok_or_else(|| {
                        CompileError::new("suspended logical assignment requires a conditional RHS")
                    })?;
                    let store = self.step(
                        format!("{dst}=({place}={old} {} {value})", op.as_str()),
                        next,
                    );
                    let right = self.eval(&a.right, &value, store)?;
                    let load = self.step(format!("{old}={place}"), right);
                    let mut start = load;
                    for (expression, temp) in reference_parts.into_iter().rev() {
                        start = self.eval(expression, &temp, start)?;
                    }
                    return Ok(start);
                };
                next = self.eval(&a.right, &value, next)?;
                for (expression, temp) in reference_parts.into_iter().rev() {
                    next = self.eval(expression, &temp, next)?;
                }
                Ok(next)
            }
            Expression::SequenceExpression(s) => {
                let mut start = next;
                for e in s.expressions.iter().rev() {
                    start = self.eval(e, dst, start)?;
                }
                Ok(start)
            }
            _ => {
                let children: Vec<&Expression<'a>> = match e.without_parentheses() {
                    Expression::BinaryExpression(e) => vec![&e.left, &e.right],
                    Expression::UnaryExpression(e) => vec![&e.argument],
                    Expression::StaticMemberExpression(e) => vec![&e.object],
                    Expression::ComputedMemberExpression(e) => vec![&e.object, &e.expression],
                    Expression::ArrayExpression(e) => e
                        .elements
                        .iter()
                        .filter_map(|e| match e {
                            ArrayExpressionElement::SpreadElement(e) => Some(&e.argument),
                            _ => e.as_expression(),
                        })
                        .collect(),
                    Expression::ObjectExpression(e) => {
                        let mut children = Vec::new();
                        for p in &e.properties {
                            match p {
                                ObjectPropertyKind::ObjectProperty(p) => {
                                    if let Some(key) = p.key.as_expression() {
                                        children.push(key);
                                    }
                                    children.push(&p.value);
                                }
                                ObjectPropertyKind::SpreadProperty(p) => children.push(&p.argument),
                                _ => {}
                            }
                        }
                        children
                    }
                    Expression::TemplateLiteral(t) => t.expressions.iter().collect(),
                    _ => return Err(CompileError::new("unsupported suspended expression")),
                };
                let temps = children.iter().map(|_| self.temp()).collect::<Vec<_>>();
                let edits = children
                    .iter()
                    .zip(&temps)
                    .map(|(child, t)| {
                        let text =
                            if let Expression::ObjectExpression(object) = e.without_parentheses() {
                                object
                                    .properties
                                    .iter()
                                    .find_map(|p| match p {
                                        ObjectPropertyKind::ObjectProperty(p)
                                            if p.shorthand && p.value.span() == child.span() =>
                                        {
                                            Some(format!(
                                                "{}:{t}",
                                                syntax::text(self.source, p.key.span())
                                            ))
                                        }
                                        _ => None,
                                    })
                                    .unwrap_or_else(|| t.clone())
                            } else {
                                t.clone()
                            };
                        (child.span(), text)
                    })
                    .collect::<Vec<_>>();
                // Apply the original binding renames and child substitutions in a
                // single edit pass; the outer child edit owns its entire range.
                let mut all = self
                    .edits
                    .iter()
                    .filter(|(s, _)| {
                        !children
                            .iter()
                            .any(|e| e.span().start <= s.start && e.span().end >= s.end)
                    })
                    .cloned()
                    .collect::<Vec<_>>();
                all.extend(edits);
                let text = syntax::edit(self.source, e.span(), &all);
                let mut start = self.step(format!("{dst}=({text})"), next);
                for (child, t) in children.into_iter().zip(&temps).rev() {
                    let materialize = match e.without_parentheses() {
                        Expression::ArrayExpression(array) if array.elements.iter().any(|e|matches!(e,ArrayExpressionElement::SpreadElement(s) if s.argument.span()==child.span()))=>Some(format!("{t}=[...{t}]")),
                        Expression::ObjectExpression(object) if object.properties.iter().any(|p|matches!(p,ObjectPropertyKind::SpreadProperty(s) if s.argument.span()==child.span()))=>Some(format!("{t}={{...{t}}}")),
                        Expression::ObjectExpression(object) if object.properties.iter().any(|p|matches!(p,ObjectPropertyKind::ObjectProperty(p) if p.key.as_expression().is_some_and(|k|k.span()==child.span())))=>Some(format!("{t}=Reflect.ownKeys({{[{t}]:0}})[0]")),
                        Expression::TemplateLiteral(_)=>Some(format!("{t}=`${{{t}}}`")),
                        _=>None,
                    };
                    if let Some(code) = materialize {
                        start = self.step(code, start);
                    }
                    start = self.eval(child, t, start)?;
                }
                Ok(start)
            }
        }
    }

    fn eval_call(
        &mut self,
        callee: &Expression<'a>,
        args: &[Argument<'a>],
        dst: &str,
        next: usize,
        construct: bool,
    ) -> Result<usize> {
        let function = self.temp();
        let receiver = self.temp();
        let temps = args.iter().map(|_| self.temp()).collect::<Vec<_>>();
        let arguments = args
            .iter()
            .zip(&temps)
            .map(|(a, t)| {
                if matches!(a, Argument::SpreadElement(_)) {
                    format!("...{t}")
                } else {
                    t.clone()
                }
            })
            .collect::<Vec<_>>()
            .join(",");
        let tail = if arguments.is_empty() {
            String::new()
        } else {
            format!(",{arguments}")
        };
        let call = if construct {
            format!("new {function}({arguments})")
        } else {
            format!("{function}.call({receiver}{tail})")
        };
        let mut start = self.step(format!("{dst}=({call})"), next);
        for (a, t) in args.iter().zip(&temps).rev() {
            let e = match a {
                Argument::SpreadElement(s) => &s.argument,
                a => a.to_expression(),
            };
            if matches!(a, Argument::SpreadElement(_)) {
                start = self.step(format!("{t}=[...{t}]"), start);
            }
            start = self.eval(e, t, start)?;
        }
        if !construct {
            match callee.without_parentheses() {
                Expression::StaticMemberExpression(m) => {
                    start = self.step(format!("{function}={receiver}.{}", m.property.name), start);
                    return self.eval(&m.object, &receiver, start);
                }
                Expression::ComputedMemberExpression(m) => {
                    let key = self.temp();
                    start = self.step(format!("{function}={receiver}[{key}]"), start);
                    start = self.eval(&m.expression, &key, start)?;
                    return self.eval(&m.object, &receiver, start);
                }
                _ => {}
            }
        }
        start = self.step(format!("{receiver}=void 0"), start);
        self.eval(callee, &function, start)
    }
}
