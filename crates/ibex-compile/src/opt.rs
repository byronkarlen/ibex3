//! Conservative number facts: every initializer and every write must preserve Number.

use std::collections::{HashMap, HashSet};

use ibex_bc::Opcode;
use oxc_ast::{AstKind, ast::*};
use oxc_semantic::{AstNodes, SymbolId};
use oxc_span::GetSpan;

use crate::scope::Analysis;

pub(crate) fn number_locals(analysis: &Analysis<'_>, nodes: &AstNodes<'_>) -> HashSet<SymbolId> {
    let mut initializers = HashMap::new();
    for node in nodes.iter() {
        if let AstKind::VariableDeclarator(d) = node.kind()
            && let BindingPattern::BindingIdentifier(id) = &d.id
            && let (Some(symbol), Some(init)) = (id.symbol_id.get(), &d.init)
            && analysis.owners.contains_key(&symbol)
            && !analysis.captured.contains(&symbol)
        {
            let declaration = nodes.parent_node(node.id());
            if matches!(declaration.kind(), AstKind::VariableDeclaration(d) if d.kind == VariableDeclarationKind::Var)
                && !matches!(
                    nodes.parent_kind(declaration.id()),
                    AstKind::FunctionBody(_) | AstKind::Program(_)
                )
            {
                continue;
            }
            if analysis
                .scoping
                .get_resolved_references(symbol)
                .any(|reference| nodes.kind(reference.node_id()).span().start < init.span().end)
            {
                continue;
            }
            initializers.insert(symbol, init);
        }
    }
    let mut numbers = HashSet::new();
    loop {
        let before = numbers.len();
        for (&symbol, init) in &initializers {
            if is_number(init, analysis, &numbers) {
                numbers.insert(symbol);
            }
        }
        if numbers.len() == before {
            break;
        }
    }
    loop {
        let mut invalid = HashSet::new();
        for node in nodes.iter() {
            match node.kind() {
                AstKind::VariableDeclarator(d) => {
                    if let BindingPattern::BindingIdentifier(id) = &d.id
                        && let Some(symbol) = id.symbol_id.get()
                        && !d
                            .init
                            .as_ref()
                            .is_some_and(|e| is_number(e, analysis, &numbers))
                    {
                        invalid.insert(symbol);
                    }
                }
                AstKind::AssignmentExpression(e) => {
                    if let AssignmentTarget::AssignmentTargetIdentifier(id) = &e.left
                        && let Some(symbol) = analysis.symbol(id)
                    {
                        let op = e.operator.as_str();
                        let safe = match op {
                            "=" => is_number(&e.right, analysis, &numbers),
                            "+=" | "&&=" | "||=" | "??=" => {
                                numbers.contains(&symbol) && is_number(&e.right, analysis, &numbers)
                            }
                            _ => numbers.contains(&symbol),
                        };
                        if !safe {
                            invalid.insert(symbol);
                        }
                    }
                }
                AstKind::IdentifierReference(id) => {
                    // Destructuring and for-in writes are not number-preserving.
                    if let Some(reference) = id.reference_id.get()
                        && analysis.scoping.get_reference(reference).is_write()
                        && !matches!(
                            nodes.parent_kind(node.id()),
                            AstKind::UpdateExpression(_) | AstKind::AssignmentExpression(_)
                        )
                        && let Some(symbol) = analysis.symbol(id)
                    {
                        invalid.insert(symbol);
                    }
                }
                _ => {}
            }
        }
        for (&symbol, init) in &initializers {
            if !is_number(init, analysis, &numbers) {
                invalid.insert(symbol);
            }
        }
        let before = numbers.len();
        numbers.retain(|symbol| !invalid.contains(symbol));
        if before == numbers.len() {
            break;
        }
    }
    numbers
}

pub(crate) fn is_number(
    e: &Expression<'_>,
    analysis: &Analysis<'_>,
    numbers: &HashSet<SymbolId>,
) -> bool {
    match e {
        Expression::NumericLiteral(_) => true,
        Expression::Identifier(id) => analysis.symbol(id).is_some_and(|s| numbers.contains(&s)),
        Expression::ParenthesizedExpression(e) => is_number(&e.expression, analysis, numbers),
        Expression::UnaryExpression(e) => matches!(e.operator.as_str(), "+" | "-" | "~"),
        Expression::BinaryExpression(e) => match e.operator.as_str() {
            "+" => is_number(&e.left, analysis, numbers) && is_number(&e.right, analysis, numbers),
            "-" | "*" | "/" | "%" | "**" | "&" | "|" | "^" | "<<" | ">>" | ">>>" => true,
            _ => false,
        },
        Expression::ConditionalExpression(e) => {
            is_number(&e.consequent, analysis, numbers)
                && is_number(&e.alternate, analysis, numbers)
        }
        _ => false,
    }
}

pub(crate) fn numeric_constant(e: &Expression<'_>) -> Option<f64> {
    match e {
        Expression::NumericLiteral(n) => Some(n.value),
        Expression::ParenthesizedExpression(e) => numeric_constant(&e.expression),
        Expression::UnaryExpression(e) => {
            let n = numeric_constant(&e.argument)?;
            match e.operator.as_str() {
                "-" => Some(-n),
                "+" => Some(n),
                "~" => Some((!to_i32(n)) as f64),
                _ => None,
            }
        }
        Expression::BinaryExpression(e) => {
            let (a, b) = (numeric_constant(&e.left)?, numeric_constant(&e.right)?);
            Some(match e.operator.as_str() {
                "+" => a + b,
                "-" => a - b,
                "*" => a * b,
                "/" => a / b,
                "%" => a % b,
                "**" => a.powf(b),
                "&" => (to_i32(a) & to_i32(b)) as f64,
                "|" => (to_i32(a) | to_i32(b)) as f64,
                "^" => (to_i32(a) ^ to_i32(b)) as f64,
                "<<" => to_i32(a).wrapping_shl(to_i32(b) as u32 & 31) as f64,
                ">>" => (to_i32(a) >> (to_i32(b) as u32 & 31)) as f64,
                ">>>" => ((to_i32(a) as u32) >> (to_i32(b) as u32 & 31)) as f64,
                _ => return None,
            })
        }
        _ => None,
    }
}

fn to_i32(n: f64) -> i32 {
    if !n.is_finite() || n == 0.0 {
        return 0;
    }
    n.trunc().rem_euclid(4294967296.0) as u32 as i32
}

pub(crate) fn binary_opcode(op: &str, numeric: bool) -> Option<Opcode> {
    use Opcode::*;
    Some(match op {
        "+" => {
            if numeric {
                AddN
            } else {
                Add
            }
        }
        "-" => {
            if numeric {
                SubN
            } else {
                Sub
            }
        }
        "*" => {
            if numeric {
                MulN
            } else {
                Mul
            }
        }
        "/" => {
            if numeric {
                DivN
            } else {
                Div
            }
        }
        "%" => Mod,
        "&" => BitAnd,
        "|" => BitOr,
        "^" => BitXor,
        "<<" => Shl,
        ">>" => Shr,
        ">>>" => UShr,
        "==" => Eq,
        "!=" => Neq,
        "===" => StrictEq,
        "!==" => StrictNeq,
        "<" => Lt,
        "<=" => Le,
        ">" => Gt,
        ">=" => Ge,
        "instanceof" => InstanceOf,
        "in" => In,
        _ => return None,
    })
}
