//! C11 runtime contract lowering (`requires`, `ensures`, `invariant`, `assert`, `decreases`, `old`).
//!
//! Split from `emit_c_expr.rs` to keep every file well under the 1,500-line cap.
//!
//! @ref LLP 0017.005#3-executable-contracts — C11 contract emission

use std::fmt::Write as _;

use crate::emit_c::{FnCEmitter, c_type};
use crate::ir::*;

impl<'a> FnCEmitter<'a> {
    pub(crate) fn emit_fn_contract_entry(&mut self) {
        // Soundness: `Boundary` checks ONLY exported `requires(...)`; `old(...)` and `ensures(...)`
        // execute ONLY in `ContractMode::Check` (and AFTER leading `requires(...)`)!
        if self.opts.contracts != ContractMode::Check {
            return;
        }
        let mut olds: Vec<(usize, &Expr)> = Vec::new();
        collect_old_exprs_stmts(&self.func.body, &mut olds);
        for (key, inner) in olds {
            if expr_uses_non_param_local(inner, self.func) {
                continue;
            }
            let val = self.eval_expr(inner);
            let snap = self.fresh("old");
            let ty = c_type(&self.module.types, inner.ty);
            self.write_indent();
            let _ = writeln!(self.out, "const {ty} {snap} = {val};");
            self.old_snapshots.push((key, snap));
        }
    }

    pub(crate) fn emit_fn_contract_ensures(&mut self, result_var: Option<&str>) {
        if self.opts.contracts != ContractMode::Check {
            return;
        }
        let prev_res = self.cur_result_var.take();
        self.cur_result_var = result_var.map(str::to_owned);
        for s in &self.func.body {
            if let Stmt::Contract {
                kind: ContractKind::Ensures,
                cond,
                label,
                ..
            } = s
            {
                let c = self.eval_expr(cond);
                let msg = contract_c_msg("ensures failed", label.as_deref());
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "if (IBX_UNLIKELY(!({c}))) IBX_RET_TRAP(IBX_TRAP_CONTRACT, \"{msg}\");"
                );
            }
        }
        self.cur_result_var = prev_res;
    }

    pub(crate) fn emit_return_with_contracts(&mut self, value: Option<&Expr>) {
        if let Some(v) = value {
            let r_val = self.eval_expr(v);
            let rtmp = self.fresh("ret");
            let rty = c_type(&self.module.types, self.func.ret_ty);
            self.write_indent();
            let _ = writeln!(self.out, "{rty} {rtmp} = {r_val};");
            self.emit_fn_contract_ensures(Some(&rtmp));
            self.write_indent();
            let _ = writeln!(self.out, "*ibx_out = {rtmp};");
        } else {
            self.emit_fn_contract_ensures(None);
        }
        self.write_indent();
        self.out.push_str("return IBX_OK;\n");
    }

    pub(crate) fn emit_contract_stmt(
        &mut self,
        kind: ContractKind,
        cond: &Expr,
        label: Option<&str>,
    ) {
        match self.opts.contracts {
            ContractMode::Erase => return,
            ContractMode::Boundary => {
                if !self.func.exported || kind != ContractKind::Requires {
                    return;
                }
            }
            ContractMode::Check => {
                if kind == ContractKind::Ensures {
                    // Checked at every `return` / fallthrough.
                    return;
                }
            }
        }
        if kind == ContractKind::Decreases {
            let mv = self.eval_expr(cond);
            let mtmp = self.fresh("dec");
            self.write_indent();
            let _ = writeln!(self.out, "int64_t {mtmp} = (int64_t)({mv});");
            self.write_indent();
            let _ = writeln!(
                self.out,
                "if (IBX_UNLIKELY({mtmp} < 0)) IBX_RET_TRAP(IBX_TRAP_CONTRACT, \"decreases measure negative\");"
            );
            if let Some((has, prev)) = self.while_measures.last().cloned() {
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "if (IBX_UNLIKELY({has} && {mtmp} >= {prev})) IBX_RET_TRAP(IBX_TRAP_CONTRACT, \"decreases measure did not decrease\");"
                );
                self.write_indent();
                let _ = writeln!(self.out, "{prev} = {mtmp}; {has} = 1u;");
            }
            return;
        }
        let c = self.eval_expr(cond);
        let pfx = match kind {
            ContractKind::Requires => "requires failed",
            ContractKind::Invariant => "invariant failed",
            ContractKind::Assert => "assert failed",
            ContractKind::Ensures => "ensures failed",
            ContractKind::Decreases => "decreases failed",
        };
        let msg = contract_c_msg(pfx, label);
        self.write_indent();
        let _ = writeln!(
            self.out,
            "if (IBX_UNLIKELY(!({c}))) IBX_RET_TRAP(IBX_TRAP_CONTRACT, \"{msg}\");"
        );
    }
}

fn expr_uses_non_param_local(e: &Expr, func: &Function) -> bool {
    match &e.kind {
        ExprKind::Local(l) => !func.locals[l.0 as usize].is_param,
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::IndexGet {
            buf: left,
            index: right,
            ..
        }
        | ExprKind::SlabAtField {
            slab: left,
            index: right,
            ..
        }
        | ExprKind::SlabRowRev {
            slab: left,
            index: right,
            ..
        }
        | ExprKind::BinaryRead {
            buf: left,
            offset: right,
            ..
        } => expr_uses_non_param_local(left, func) || expr_uses_non_param_local(right, func),
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::Old(arg) => expr_uses_non_param_local(arg, func),
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_uses_non_param_local(cond, func)
                || expr_uses_non_param_local(then_expr, func)
                || expr_uses_non_param_local(else_expr, func)
        }
        ExprKind::StrSlice { base, start, end } => {
            expr_uses_non_param_local(base, func)
                || expr_uses_non_param_local(start, func)
                || expr_uses_non_param_local(end, func)
        }
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            args.iter().any(|a| expr_uses_non_param_local(a, func))
        }
        _ => false,
    }
}

fn contract_c_msg(pfx: &str, label: Option<&str>) -> String {
    let raw = match label {
        Some(l) if !l.is_empty() => format!("{pfx}: {l}"),
        _ => pfx.to_owned(),
    };
    raw.chars()
        .map(|ch| match ch {
            '"' | '\\' | '\n' | '\r' => ' ',
            c if c.is_ascii_graphic() || c == ' ' => c,
            _ => ' ',
        })
        .collect()
}

fn collect_old_exprs_stmts<'a>(stmts: &'a [Stmt], out: &mut Vec<(usize, &'a Expr)>) {
    for s in stmts {
        match s {
            Stmt::Contract {
                kind: ContractKind::Ensures | ContractKind::Invariant,
                cond,
                ..
            } => collect_old_exprs(cond, out),
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_old_exprs_stmts(then_body, out);
                collect_old_exprs_stmts(else_body, out);
            }
            Stmt::While { body, .. } => collect_old_exprs_stmts(body, out),
            Stmt::ForCounted(cf) => collect_old_exprs_stmts(&cf.body, out),
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    collect_old_exprs_stmts(&a.body, out);
                }
                collect_old_exprs_stmts(default_body, out);
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    collect_old_exprs_stmts(b, out);
                }
                collect_old_exprs_stmts(default_body, out);
            }
            _ => {}
        }
    }
}

fn collect_old_exprs<'a>(e: &'a Expr, out: &mut Vec<(usize, &'a Expr)>) {
    match &e.kind {
        ExprKind::Old(inner) => {
            out.push((std::ptr::from_ref(e) as usize, inner));
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IndexGet {
            buf: left,
            index: right,
            ..
        }
        | ExprKind::SlabAtField {
            slab: left,
            index: right,
            ..
        }
        | ExprKind::SlabRowRev {
            slab: left,
            index: right,
            ..
        }
        | ExprKind::BinaryRead {
            buf: left,
            offset: right,
            ..
        } => {
            collect_old_exprs(left, out);
            collect_old_exprs(right, out);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg } => collect_old_exprs(arg, out),
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_old_exprs(cond, out);
            collect_old_exprs(then_expr, out);
            collect_old_exprs(else_expr, out);
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            collect_old_exprs(lo, out);
            collect_old_exprs(hi, out);
            collect_old_exprs(body, out);
        }
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. } => {
            for a in args {
                collect_old_exprs(a, out);
            }
        }
        _ => {}
    }
}
