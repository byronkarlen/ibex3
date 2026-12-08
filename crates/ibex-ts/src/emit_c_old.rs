//! C11 deep `old(buf)` / `old(buf[i])` leak-free snapshot lowering (`LLP 0020.007 §3.1`)
//! and v0.10.0 C11 expression emitters (`clamp`, `checkedBrand`, `ValueArray.pop/clear`).
//!
//! @ref LLP 0020.007#31-unified-deep-oldbuf--oldbufi-snapshots-in---contractscheck

use std::collections::BTreeSet;
use std::fmt::Write as _;

use crate::emit_c::{FnCEmitter, c_fn_symbol, c_type};
use crate::emit_c_contracts::{c_pod_struct_name, c_pod_union_name, expr_uses_non_param_local};
use crate::ir::*;
use crate::trap::IBX_MAX_RECURSION_DEPTH;
use crate::types::{SimdKind, Ty, TypeArena, ValueElem};
use crate::verify_dbm::{I32_MAX_128, I32_MIN_128, I53_MAX_128, I53_MIN_128, U32_MAX_128};

/// Unified entry-snapshot targets referenced by `old(...)` in `Ensures` or `Invariant` contracts.
/// Shared by both C11 and JS emitters so deep snapshot coverage is 100% identical across targets.
#[derive(Clone, Debug, Default)]
pub(crate) struct OldSnapTargets {
    pub buf_params: Vec<LocalId>,
    pub val_params: Vec<LocalId>,
}

impl OldSnapTargets {
    pub(crate) fn is_empty(&self) -> bool {
        self.buf_params.is_empty() && self.val_params.is_empty()
    }
}

/// Collect all parameter buffers and quantifier-referenced scalar/struct params used inside `old(...)`.
pub(crate) fn collect_old_snapshot_targets(func: &Function) -> OldSnapTargets {
    let mut bufs = BTreeSet::new();
    let mut vals = BTreeSet::new();
    collect_targets_stmts(&func.body, func, &mut bufs, &mut vals);
    OldSnapTargets {
        buf_params: bufs.into_iter().collect(),
        val_params: vals.into_iter().collect(),
    }
}

pub(crate) fn module_uses_old_buf_snaps(module: &Module) -> bool {
    module
        .functions
        .iter()
        .any(|f| !collect_old_snapshot_targets(f).buf_params.is_empty())
}

fn collect_targets_stmts(
    stmts: &[Stmt],
    func: &Function,
    bufs: &mut BTreeSet<LocalId>,
    vals: &mut BTreeSet<LocalId>,
) {
    for s in stmts {
        match s {
            Stmt::Contract {
                kind: ContractKind::Ensures | ContractKind::Invariant,
                cond,
                ..
            } => collect_targets_expr(cond, func, false, false, bufs, vals),
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_targets_stmts(then_body, func, bufs, vals);
                collect_targets_stmts(else_body, func, bufs, vals);
            }
            Stmt::While { body, .. } => collect_targets_stmts(body, func, bufs, vals),
            Stmt::ForCounted(cf) => collect_targets_stmts(&cf.body, func, bufs, vals),
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    collect_targets_stmts(&a.body, func, bufs, vals);
                }
                collect_targets_stmts(default_body, func, bufs, vals);
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    collect_targets_stmts(b, func, bufs, vals);
                }
                collect_targets_stmts(default_body, func, bufs, vals);
            }
            _ => {}
        }
    }
}

fn collect_targets_expr(
    e: &Expr,
    func: &Function,
    in_old: bool,
    capture_vals: bool,
    bufs: &mut BTreeSet<LocalId>,
    vals: &mut BTreeSet<LocalId>,
) {
    match &e.kind {
        ExprKind::Old(inner) => {
            let needs_val_snaps = expr_uses_non_param_local(inner, func);
            collect_targets_expr(inner, func, true, capture_vals || needs_val_snaps, bufs, vals);
        }
        ExprKind::Local(l) if in_old => {
            let decl = &func.locals[l.0 as usize];
            if decl.is_param {
                if matches!(
                    decl.ty,
                    Ty::TypedArray(_) | Ty::BytesView | Ty::StrSlice | Ty::ValueArray(_)
                ) {
                    bufs.insert(*l);
                } else if capture_vals {
                    vals.insert(*l);
                }
            }
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right } => {
            collect_targets_expr(left, func, in_old, capture_vals, bufs, vals);
            collect_targets_expr(right, func, in_old, capture_vals, bufs, vals);
        }
        ExprKind::BufFormatWrite {
            buf, offset, value, ..
        }
        | ExprKind::ParseF64 {
            buf,
            start: offset,
            end: value,
            ..
        } => {
            collect_targets_expr(buf, func, in_old, capture_vals, bufs, vals);
            collect_targets_expr(offset, func, in_old, capture_vals, bufs, vals);
            collect_targets_expr(value, func, in_old, capture_vals, bufs, vals);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::RangedCheck { expr: arg, .. } => {
            collect_targets_expr(arg, func, in_old, capture_vals, bufs, vals);
        }
        ExprKind::Ternary { cond, then_expr, else_expr }
        | ExprKind::StrSlice { base: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::Subarray { base: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::Clamp { val: cond, lo: then_expr, hi: else_expr, .. } => {
            collect_targets_expr(cond, func, in_old, capture_vals, bufs, vals);
            collect_targets_expr(then_expr, func, in_old, capture_vals, bufs, vals);
            collect_targets_expr(else_expr, func, in_old, capture_vals, bufs, vals);
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            collect_targets_expr(lo, func, in_old, capture_vals, bufs, vals);
            collect_targets_expr(hi, func, in_old, capture_vals, bufs, vals);
            collect_targets_expr(body, func, in_old, capture_vals, bufs, vals);
        }
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            for a in args {
                collect_targets_expr(a, func, in_old, capture_vals, bufs, vals);
            }
        }
        _ => {}
    }
}

fn buf_elem_c_type(module: &Module, ty: Ty, prefix: &str) -> (&'static str, String) {
    match ty {
        Ty::TypedArray(k) => ("", k.c_elem().to_owned()),
        Ty::BytesView | Ty::StrSlice => ("const ", "uint8_t".to_owned()),
        Ty::ValueArray(ValueElem::Struct(sid)) => {
            ("", c_pod_struct_name(&module.types.struct_def(sid).name, prefix))
        }
        Ty::ValueArray(ValueElem::Union(uid)) => {
            ("", c_pod_union_name(&module.types.union_def(uid).name, prefix))
        }
        _ => ("", "uint8_t".to_owned()),
    }
}

impl<'a> FnCEmitter<'a> {
    /// Emit leak-free C11 wrapper + inner body for `ContractMode::Check` functions whose `old(...)`
    /// references buffer parameters or quantifier-bound scalar parameters (LLP 0020.007 §3.1).
    pub(crate) fn emit_impl_fn_with_old_snaps(
        &mut self,
        targets: &OldSnapTargets,
        owned_vas: &[LocalId],
        va_temps: &[(usize, Ty)],
        req_prefix: usize,
    ) {
        let is_rec = self.is_fn_recursive(self.func.id);
        let pfx = &self.opts.symbol_prefix;
        let nf_tag = if self.fueled_impl { "" } else { "nf_" };
        let chk_name = format!("ibx_chkbody_{nf_tag}{}", c_fn_symbol(self.func, pfx));

        // 1. Emit inner `static uint32_t ibx_chkbody_{name}(..., old_snaps..., owned_vas...)` first.
        let _ = write!(self.out, "static uint32_t {chk_name}(");
        let mut first = true;
        for &pid in &self.func.params {
            if !first {
                self.out.push_str(", ");
            }
            first = false;
            let p = &self.func.locals[pid.0 as usize];
            if matches!(p.ty, Ty::ValueArray(_)) {
                let _ = write!(self.out, "{} *l_{}", c_type(&self.module.types, p.ty, pfx), pid.0);
            } else {
                let _ = write!(self.out, "{} l_{}", c_type(&self.module.types, p.ty, pfx), pid.0);
            }
        }
        if self.func.ret_ty != Ty::Void {
            if !first {
                self.out.push_str(", ");
            }
            first = false;
            let _ = write!(self.out, "{} *ibx_out", c_type(&self.module.types, self.func.ret_ty, pfx));
        }
        if is_rec {
            if !first {
                self.out.push_str(", ");
            }
            first = false;
            self.out.push_str("uint32_t ibx_depth");
        }
        if !first {
            self.out.push_str(", ");
        }
        if self.fueled_impl {
            self.out.push_str("IbxBudget *ibx_budget, const char **ibx_msg");
        } else {
            self.out.push_str("const char **ibx_msg");
        }
        for &pid in &targets.buf_params {
            let p = &self.func.locals[pid.0 as usize];
            let _ = write!(self.out, ", {} ibx_old_p_{}", c_type(&self.module.types, p.ty, pfx), pid.0);
        }
        for &pid in &targets.val_params {
            let p = &self.func.locals[pid.0 as usize];
            let _ = write!(self.out, ", {} ibx_old_p_{}", c_type(&self.module.types, p.ty, pfx), pid.0);
        }
        for &vid in owned_vas {
            let v = &self.func.locals[vid.0 as usize];
            let _ = write!(self.out, ", {} *l_{}", c_type(&self.module.types, v.ty, pfx), vid.0);
        }
        for (ti, (_, tty)) in va_temps.iter().enumerate() {
            let _ = write!(
                self.out,
                ", {} *ibx_vatmp_{ti}",
                c_type(&self.module.types, *tty, pfx)
            );
        }
        self.out.push_str(") {\n");
        if self.fueled_impl {
            self.out.push_str("    (void)ibx_budget;\n");
        }
        self.out.push_str("    (void)ibx_msg;\n");
        if is_rec {
            self.out.push_str("    (void)ibx_depth;\n");
        }
        for &pid in &self.func.params {
            let _ = writeln!(self.out, "    (void)l_{};", pid.0);
        }
        for &vid in owned_vas {
            let _ = writeln!(self.out, "    (void)l_{};", vid.0);
        }
        for ti in 0..va_temps.len() {
            let _ = writeln!(self.out, "    (void)ibx_vatmp_{ti};");
        }
        self.old_param_snaps.clear();
        for &pid in targets.buf_params.iter().chain(targets.val_params.iter()) {
            self.old_param_snaps.push((pid, format!("ibx_old_p_{}", pid.0)));
        }
        self.owned_va_ptrs = owned_vas.to_vec();
        self.va_temp_slots = va_temps.to_vec();
        self.emit_fn_contract_entry();
        self.emit_stmts(&self.func.body[req_prefix..]);
        if !matches!(self.func.body.last(), Some(Stmt::Return { .. })) {
            self.emit_fn_contract_ensures(None);
            self.out.push_str("    return IBX_OK;\n");
        }
        self.out.push_str("}\n\n");
        self.old_param_snaps.clear();
        self.old_snapshots.clear();
        self.owned_va_ptrs.clear();
        self.va_temp_slots.clear();

        let has_req_prefix = self.func.body[..req_prefix]
            .iter()
            .any(|s| matches!(s, Stmt::Contract { kind: ContractKind::Requires, .. }));
        let req_fn_name = format!("ibx_chkreq_{nf_tag}{}", c_fn_symbol(self.func, pfx));
        if has_req_prefix && !va_temps.is_empty() {
            let _ = write!(self.out, "static uint32_t {req_fn_name}(");
            let mut rfirst = true;
            for &pid in &self.func.params {
                if !rfirst {
                    self.out.push_str(", ");
                }
                rfirst = false;
                let p = &self.func.locals[pid.0 as usize];
                if matches!(p.ty, Ty::ValueArray(_)) {
                    let _ = write!(self.out, "{} *l_{}", c_type(&self.module.types, p.ty, pfx), pid.0);
                } else {
                    let _ = write!(self.out, "{} l_{}", c_type(&self.module.types, p.ty, pfx), pid.0);
                }
            }
            if is_rec {
                if !rfirst {
                    self.out.push_str(", ");
                }
                rfirst = false;
                self.out.push_str("uint32_t ibx_depth");
            }
            if !rfirst {
                self.out.push_str(", ");
            }
            if self.fueled_impl {
                self.out.push_str("IbxBudget *ibx_budget, const char **ibx_msg");
            } else {
                self.out.push_str("const char **ibx_msg");
            }
            for (ti, (_, tty)) in va_temps.iter().enumerate() {
                let _ = write!(
                    self.out,
                    ", {} *ibx_vatmp_{ti}",
                    c_type(&self.module.types, *tty, pfx)
                );
            }
            if self.fueled_impl {
                self.out.push_str(") {\n    (void)ibx_budget;\n    (void)ibx_msg;\n");
            } else {
                self.out.push_str(") {\n    (void)ibx_msg;\n");
            }
            if is_rec {
                self.out.push_str("    (void)ibx_depth;\n");
            }
            for &pid in &self.func.params {
                let _ = writeln!(self.out, "    (void)l_{};", pid.0);
            }
            for ti in 0..va_temps.len() {
                let _ = writeln!(self.out, "    (void)ibx_vatmp_{ti};");
            }
            self.va_temp_slots = va_temps.to_vec();
            for stmt in &self.func.body[..req_prefix] {
                if let Stmt::Contract {
                    kind: ContractKind::Requires,
                    cond,
                    label,
                    ..
                } = stmt
                {
                    self.emit_contract_stmt(ContractKind::Requires, cond, label.as_deref());
                }
            }
            self.va_temp_slots.clear();
            self.out.push_str("    return IBX_OK;\n}\n\n");
        }

        // 2. Emit outer `ibx_impl_{name}` performing guards + leading `requires` + deep snapshots + cleanup.
        crate::emit_c::emit_impl_signature(self.module, self.func, pfx, is_rec, self.fueled_impl, self.out);
        self.out.push_str(" {\n");
        if self.fueled_impl {
            self.out.push_str("    (void)ibx_budget;\n");
        }
        self.out.push_str("    (void)ibx_msg;\n");
        for &pid in &self.func.params {
            let _ = writeln!(self.out, "    (void)l_{};", pid.0);
        }
        if is_rec {
            let _ = writeln!(
                self.out,
                "    if (ibx_depth >= {IBX_MAX_RECURSION_DEPTH}u) IBX_RET_TRAP(IBX_TRAP_STACK, \"stack depth exceeded\");"
            );
        }
        for &(a, b) in &self.func.entry_exclusivity_pairs {
            self.emit_impl_disjoint_guard(a, b);
        }
        for (ti, (_, tty)) in va_temps.iter().enumerate() {
            let _ = writeln!(
                self.out,
                "    {} ibx_vatmp_{ti} = {{ NULL, 0u, 0u }};",
                c_type(&self.module.types, *tty, pfx)
            );
        }
        if has_req_prefix && !va_temps.is_empty() {
            let _ = write!(self.out, "    uint32_t ibx_req_rc = {req_fn_name}(");
            let mut rfirst = true;
            for &pid in &self.func.params {
                if !rfirst {
                    self.out.push_str(", ");
                }
                rfirst = false;
                let _ = write!(self.out, "l_{}", pid.0);
            }
            if is_rec {
                if !rfirst {
                    self.out.push_str(", ");
                }
                rfirst = false;
                self.out.push_str("ibx_depth");
            }
            if !rfirst {
                self.out.push_str(", ");
            }
            if self.fueled_impl {
                self.out.push_str("ibx_budget, ibx_msg");
            } else {
                self.out.push_str("ibx_msg");
            }
            for ti in 0..va_temps.len() {
                let _ = write!(self.out, ", &ibx_vatmp_{ti}");
            }
            self.out.push_str(");\n    if (IBX_UNLIKELY(ibx_req_rc != IBX_OK)) {\n");
            for ti in 0..va_temps.len() {
                let _ = writeln!(self.out, "        if (ibx_vatmp_{ti}.ptr) free(ibx_vatmp_{ti}.ptr);");
            }
            self.out.push_str("        return ibx_req_rc;\n    }\n");
        } else {
            for stmt in &self.func.body[..req_prefix] {
                if let Stmt::Contract {
                    kind: ContractKind::Requires,
                    cond,
                    label,
                    ..
                } = stmt
                {
                    self.emit_contract_stmt(ContractKind::Requires, cond, label.as_deref());
                }
            }
        }
        let mut heap_vars: Vec<String> = Vec::with_capacity(targets.buf_params.len());
        let mut snap_args: Vec<String> = Vec::new();
        for (idx, &pid) in targets.buf_params.iter().enumerate() {
            let p = &self.func.locals[pid.0 as usize];
            let (const_qual, elem_ty) = buf_elem_c_type(self.module, p.ty, pfx);
            let bty = c_type(&self.module.types, p.ty, pfx);
            let stk = format!("ibx_ostk_{idx}");
            let heap = format!("ibx_oheap_{idx}");
            let ptr = format!("ibx_optr_{idx}");
            let snap = format!("ibx_obuf_{idx}");
            let src = if matches!(p.ty, Ty::ValueArray(_)) {
                format!("(*l_{})", pid.0)
            } else {
                format!("l_{}", pid.0)
            };
            if !is_rec {
                let _ = writeln!(self.out, "    {elem_ty} {stk}[64];");
            }
            let _ = writeln!(self.out, "    {elem_ty} *{heap} = NULL;");
            let _ = writeln!(self.out, "    {elem_ty} *{ptr} = NULL;");
            let _ = writeln!(self.out, "    if ({src}.len > 0u) {{");
            if !is_rec {
                let _ = writeln!(self.out, "        if ({src}.len <= 64u) {{");
                let _ = writeln!(self.out, "            {ptr} = {stk};");
                let _ = writeln!(self.out, "        }} else {{");
            }
            let _ = writeln!(
                self.out,
                "            if ((uint64_t){src}.len > (uint64_t)SIZE_MAX / sizeof({elem_ty})) {{"
            );
            for prev in &heap_vars {
                let _ = writeln!(self.out, "                if ({prev}) free({prev});");
            }
            for ti in 0..va_temps.len() {
                let _ = writeln!(self.out, "                if (ibx_vatmp_{ti}.ptr) free(ibx_vatmp_{ti}.ptr);");
            }
            let _ = writeln!(self.out, "                IBX_RET_TRAP(IBX_TRAP_ALLOC, \"old() snapshot oom\");");
            let _ = writeln!(self.out, "            }}");
            let _ = writeln!(
                self.out,
                "            {heap} = ({elem_ty} *)malloc((size_t){src}.len * sizeof({elem_ty}));"
            );
            let _ = writeln!(self.out, "            if (!{heap}) {{");
            for prev in &heap_vars {
                let _ = writeln!(self.out, "                if ({prev}) free({prev});");
            }
            for ti in 0..va_temps.len() {
                let _ = writeln!(self.out, "                if (ibx_vatmp_{ti}.ptr) free(ibx_vatmp_{ti}.ptr);");
            }
            let _ = writeln!(self.out, "                IBX_RET_TRAP(IBX_TRAP_ALLOC, \"old() snapshot oom\");");
            let _ = writeln!(self.out, "            }}");
            let _ = writeln!(self.out, "            {ptr} = {heap};");
            if !is_rec {
                let _ = writeln!(self.out, "        }}");
            }
            let _ = writeln!(
                self.out,
                "        memcpy({ptr}, {src}.ptr, (size_t){src}.len * sizeof({elem_ty}));"
            );
            let _ = writeln!(self.out, "    }}");
            if matches!(p.ty, Ty::ValueArray(_)) {
                let _ = writeln!(self.out, "    const {bty} {snap} = {{ {ptr}, {src}.len, {src}.len }};");
            } else {
                let _ = writeln!(
                    self.out,
                    "    const {bty} {snap} = {{ ({const_qual}{elem_ty} *){ptr}, {src}.len }};"
                );
            }
            heap_vars.push(heap);
            snap_args.push(snap);
        }
        for &pid in &targets.val_params {
            snap_args.push(format!("l_{}", pid.0));
        }
        for &vid in owned_vas {
            let v = &self.func.locals[vid.0 as usize];
            let _ = writeln!(self.out, "    {} l_{} = {{ NULL, 0u, 0u }};", c_type(&self.module.types, v.ty, pfx), vid.0);
            snap_args.push(format!("&l_{}", vid.0));
        }
        for (ti, _) in va_temps.iter().enumerate() {
            snap_args.push(format!("&ibx_vatmp_{ti}"));
        }

        let _ = write!(self.out, "    uint32_t ibx_body_rc = {chk_name}(");
        let mut first = true;
        for &pid in &self.func.params {
            if !first {
                self.out.push_str(", ");
            }
            first = false;
            let _ = write!(self.out, "l_{}", pid.0);
        }
        if self.func.ret_ty != Ty::Void {
            if !first {
                self.out.push_str(", ");
            }
            first = false;
            self.out.push_str("ibx_out");
        }
        if is_rec {
            if !first {
                self.out.push_str(", ");
            }
            first = false;
            self.out.push_str("ibx_depth");
        }
        if !first {
            self.out.push_str(", ");
        }
        if self.fueled_impl {
            self.out.push_str("ibx_budget, ibx_msg");
        } else {
            self.out.push_str("ibx_msg");
        }
        for sa in &snap_args {
            let _ = write!(self.out, ", {sa}");
        }
        self.out.push_str(");\n");
        for hv in &heap_vars {
            let _ = writeln!(self.out, "    if ({hv}) free({hv});");
        }
        for &vid in owned_vas {
            let _ = writeln!(self.out, "    if (l_{0}.ptr) free(l_{0}.ptr);", vid.0);
        }
        for ti in 0..va_temps.len() {
            let _ = writeln!(self.out, "    if (ibx_vatmp_{ti}.ptr) free(ibx_vatmp_{ti}.ptr);");
        }
        self.out.push_str("    return ibx_body_rc;\n}\n\n");
    }

    pub(crate) fn emit_assign_owned_va(&mut self, local: LocalId, expr: &Expr) {
        if let ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } = &expr.kind
        {
            let c = self.eval_expr(cond);
            self.write_indent();
            let _ = writeln!(self.out, "if ({c}) {{");
            self.indent += 1;
            self.emit_assign_owned_va(local, then_expr);
            self.indent -= 1;
            self.write_indent();
            self.out.push_str("} else {\n");
            self.indent += 1;
            self.emit_assign_owned_va(local, else_expr);
            self.indent -= 1;
            self.write_indent();
            self.out.push_str("}\n");
            return;
        }
        let rhs = self.eval_expr(expr);
        self.write_indent();
        let _ = writeln!(
            self.out,
            "if ((*l_{0}).ptr) {{ free((*l_{0}).ptr); (*l_{0}).ptr = NULL; }}",
            local.0
        );
        self.write_indent();
        let _ = writeln!(self.out, "(*l_{}) = {rhs};", local.0);
    }

    pub(crate) fn maybe_stash_va_temp(&mut self, e: &Expr, res: String) -> String {
        let addr = std::ptr::from_ref(e) as usize;
        if let Some(slot) = self.va_temp_slots.iter().position(|(a, _)| *a == addr) {
            self.write_indent();
            let _ = writeln!(
                self.out,
                "if (ibx_vatmp_{slot}->ptr) {{ free(ibx_vatmp_{slot}->ptr); ibx_vatmp_{slot}->ptr = NULL; }}"
            );
            self.write_indent();
            let _ = writeln!(self.out, "(*ibx_vatmp_{slot}) = {res};");
            format!("(*ibx_vatmp_{slot})")
        } else {
            res
        }
    }

    /// Lower `ExprKind::Clamp { val, lo, hi, unchecked }` to strict ISO C11 (LLP 0020.007 §2.3).
    pub(crate) fn eval_clamp_expr(
        &mut self,
        ty: Ty,
        val: &Expr,
        lo: &Expr,
        hi: &Expr,
        unchecked: bool,
    ) -> String {
        let v_raw = self.eval_expr_for_lhs(val, &[lo, hi]);
        let l_raw = self.eval_expr_for_lhs(lo, &[hi]);
        let h_raw = self.eval_expr(hi);
        let v = self.emit_narrow_spec_i128(val, &v_raw);
        let l = self.emit_narrow_spec_i128(lo, &l_raw);
        let h = self.emit_narrow_spec_i128(hi, &h_raw);
        let cty = c_type(&self.module.types, ty, &self.opts.symbol_prefix);
        let tv = self.fresh("clv");
        let tl = self.fresh("cll");
        let th = self.fresh("clh");
        self.write_indent();
        let _ = writeln!(self.out, "{cty} {tv} = {v}; {cty} {tl} = {l}; {cty} {th} = {h};");
        if !unchecked {
            self.write_indent();
            if ty == Ty::F64 {
                let _ = writeln!(
                    self.out,
                    "if (IBX_UNLIKELY(!({tl} <= {th}))) IBX_RET_TRAP(IBX_TRAP_CONTRACT, \"clamp: invalid bounds\");"
                );
            } else {
                let _ = writeln!(
                    self.out,
                    "if (IBX_UNLIKELY({tl} > {th})) IBX_RET_TRAP(IBX_TRAP_CONTRACT, \"clamp: lo > hi\");"
                );
            }
        }
        format!("({tv} < {tl} ? {tl} : ({tv} > {th} ? {th} : {tv}))")
    }

    /// Lower `ExprKind::RangedCheck` — emits zero code for static `brand` or discharged `checkedBrand`,
    /// and an unconditional O(1) bounds trap in EVERY `ContractMode` when `runtime_checked && !unchecked`.
    pub(crate) fn eval_ranged_check_expr(
        &mut self,
        ty: Ty,
        expr: &Expr,
        lo: i128,
        hi: i128,
        runtime_checked: bool,
        unchecked: bool,
    ) -> String {
        let v = self.eval_expr(expr);
        if !runtime_checked || unchecked {
            return v;
        }
        let v_narrow = self.emit_narrow_spec_i128(expr, &v);
        let cty = c_type(&self.module.types, ty, &self.opts.symbol_prefix);
        let tmp = self.fresh("rchk");
        self.write_indent();
        let _ = writeln!(self.out, "{cty} {tmp} = {v_narrow};");
        let (tlo, thi, cast_lo, cast_hi) = match ty {
            Ty::I32 => (
                I32_MIN_128,
                I32_MAX_128,
                format!("(int32_t)({lo}LL)"),
                format!("(int32_t)({hi}LL)"),
            ),
            Ty::U32 => (
                0,
                U32_MAX_128,
                format!("(uint32_t)({lo}ULL)"),
                format!("(uint32_t)({hi}ULL)"),
            ),
            Ty::I53 => (
                I53_MIN_128,
                I53_MAX_128,
                format!("INT64_C({lo})"),
                format!("INT64_C({hi})"),
            ),
            _ => {
                self.write_indent();
                self.out.push_str(
                    "IBX_RET_TRAP(IBX_TRAP_CONTRACT, \"invalid ranged brand type\");\n",
                );
                return tmp;
            }
        };
        let mut conds = Vec::with_capacity(2);
        if lo > tlo {
            conds.push(format!("{tmp} < {cast_lo}"));
        }
        if hi < thi {
            conds.push(format!("{tmp} > {cast_hi}"));
        }
        if !conds.is_empty() {
            self.write_indent();
            let _ = writeln!(
                self.out,
                "if (IBX_UNLIKELY({})) IBX_RET_TRAP(IBX_TRAP_CONTRACT, \"ranged brand out of bounds\");",
                conds.join(" || ")
            );
        }
        tmp
    }

    /// Lower `ValueArray.pop()` to bounds-checked C11 decrement + element return.
    pub(crate) fn eval_va_pop_expr(&mut self, arr: &Expr) -> String {
        let av = self.eval_expr(arr);
        let Ty::ValueArray(elem) = arr.ty else {
            return "0".to_owned();
        };
        let ety = c_type(&self.module.types, elem.ty(), &self.opts.symbol_prefix);
        let res = self.fresh("pop");
        self.write_indent();
        let _ = writeln!(
            self.out,
            "if (IBX_UNLIKELY(({av}).len == 0u)) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"ValueArray pop on empty\");"
        );
        self.write_indent();
        let _ = writeln!(self.out, "{ety} {res} = ({av}).ptr[--(({av}).len)];");
        res
    }

    /// Lower `ValueArray.clear()` to O(1) zero-allocation C11 length reset.
    pub(crate) fn eval_va_clear_expr(&mut self, arr: &Expr) -> String {
        let av = self.eval_expr(arr);
        self.write_indent();
        let _ = writeln!(self.out, "({av}).len = 0u;");
        "0".to_owned()
    }
}

pub(crate) fn stmts_may_trap_or_break(
    stmts: &[Stmt],
    contracts_active: bool,
    allow_unchecked: bool,
) -> bool {
    use crate::emit_c_expr::expr_may_trap_or_call;
    for s in stmts {
        match s {
            Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Return { .. }
            | Stmt::Fail { .. }
            | Stmt::Print { .. }
            | Stmt::BinaryWrite { .. }
            | Stmt::Sha256CompressBlock { .. } => {
                return true;
            }
            Stmt::SimdStore {
                buf,
                index,
                value,
                unchecked,
                ..
            } => {
                if !(allow_unchecked && *unchecked)
                    || expr_may_trap_or_call(buf, allow_unchecked)
                    || expr_may_trap_or_call(index, allow_unchecked)
                    || expr_may_trap_or_call(value, allow_unchecked)
                {
                    return true;
                }
            }
            Stmt::Contract { .. } => {
                if contracts_active {
                    return true;
                }
            }
            Stmt::Let { init, .. } => {
                if expr_may_trap_or_call(init, allow_unchecked) {
                    return true;
                }
            }
            Stmt::Assign { value, .. } => {
                if expr_may_trap_or_call(value, allow_unchecked) {
                    return true;
                }
            }
            Stmt::IndexAssign {
                buf,
                index,
                value,
                unchecked,
                ..
            } => {
                if !(allow_unchecked && *unchecked)
                    || expr_may_trap_or_call(buf, allow_unchecked)
                    || expr_may_trap_or_call(index, allow_unchecked)
                    || expr_may_trap_or_call(value, allow_unchecked)
                {
                    return true;
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if expr_may_trap_or_call(cond, allow_unchecked)
                    || stmts_may_trap_or_break(then_body, contracts_active, allow_unchecked)
                    || stmts_may_trap_or_break(else_body, contracts_active, allow_unchecked)
                {
                    return true;
                }
            }
            Stmt::While { .. } | Stmt::ForCounted(_) | Stmt::SwitchUnion { .. } | Stmt::SwitchInt { .. } => {
                return true;
            }
            Stmt::ExprStmt { expr, .. } => {
                if expr_may_trap_or_call(expr, allow_unchecked) {
                    return true;
                }
            }
        }
    }
    false
}

fn ty_contains_float(types: &TypeArena, ty: Ty) -> bool {
    match ty {
        Ty::F64 | Ty::Simd(SimdKind::F32x4) => true,
        Ty::Struct(sid) => types
            .struct_def(sid)
            .fields
            .iter()
            .any(|f| ty_contains_float(types, f.ty)),
        Ty::Union(uid) => types
            .union_def(uid)
            .arms
            .iter()
            .any(|a| ty_contains_float(types, Ty::Struct(a.struct_id))),
        Ty::FixedArray(fid, _) => ty_contains_float(types, types.fixed_array_def(fid).elem),
        _ => false,
    }
}

fn collect_declared_locals(stmts: &[Stmt], out: &mut std::collections::BTreeSet<LocalId>) {
    for s in stmts {
        match s {
            Stmt::Let { local, .. } => {
                out.insert(*local);
            }
            Stmt::If { then_body, else_body, .. } => {
                collect_declared_locals(then_body, out);
                collect_declared_locals(else_body, out);
            }
            Stmt::While { body, .. } => collect_declared_locals(body, out),
            Stmt::ForCounted(cf) => {
                out.insert(cf.iv);
                collect_declared_locals(&cf.body, out);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    collect_declared_locals(&a.body, out);
                }
                collect_declared_locals(default_body, out);
            }
            Stmt::SwitchInt { arms, default_body, .. } => {
                for (_, b) in arms {
                    collect_declared_locals(b, out);
                }
                collect_declared_locals(default_body, out);
            }
            _ => {}
        }
    }
}

fn has_outer_float_assign(
    types: &TypeArena,
    func: &Function,
    stmts: &[Stmt],
    inner_locals: &std::collections::BTreeSet<LocalId>,
) -> bool {
    for s in stmts {
        match s {
            Stmt::Assign { local, .. } => {
                if !inner_locals.contains(local)
                    && ty_contains_float(types, func.locals[local.0 as usize].ty)
                {
                    return true;
                }
            }
            Stmt::If { then_body, else_body, .. } => {
                if has_outer_float_assign(types, func, then_body, inner_locals)
                    || has_outer_float_assign(types, func, else_body, inner_locals)
                {
                    return true;
                }
            }
            Stmt::While { body, .. } => {
                if has_outer_float_assign(types, func, body, inner_locals) {
                    return true;
                }
            }
            Stmt::ForCounted(cf) => {
                if has_outer_float_assign(types, func, &cf.body, inner_locals) {
                    return true;
                }
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                if arms
                    .iter()
                    .any(|a| has_outer_float_assign(types, func, &a.body, inner_locals))
                    || has_outer_float_assign(types, func, default_body, inner_locals)
                {
                    return true;
                }
            }
            Stmt::SwitchInt { arms, default_body, .. } => {
                if arms
                    .iter()
                    .any(|(_, b)| has_outer_float_assign(types, func, b, inner_locals))
                    || has_outer_float_assign(types, func, default_body, inner_locals)
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// True if `stmts` assigns to any floating-point (or float-containing) local declared outside the
/// loop body. Used to block `#pragma clang loop vectorize(enable)` from reordering FP reductions
/// (`LLP 0020.025 §3.2`).
///
/// @ref LLP 0020.025#3-pillar-2--dedicated-unfueled-c11-call-graph-sound-binaryreadbinarywrite-hoisting--fp-reduction-vectorize-guard — block FP reduction reordering
pub(crate) fn stmts_carry_float_acc(module: &Module, func: &Function, stmts: &[Stmt]) -> bool {
    let mut inner = std::collections::BTreeSet::new();
    collect_declared_locals(stmts, &mut inner);
    has_outer_float_assign(&module.types, func, stmts, &inner)
}

pub(crate) fn count_body_ops(stmts: &[Stmt]) -> u64 {
    let mut n = 0u64;
    for s in stmts {
        n = n.saturating_add(1);
        if let Stmt::If {
            then_body,
            else_body,
            ..
        } = s
        {
            n = n.saturating_add(count_body_ops(then_body).max(count_body_ops(else_body)));
        }
    }
    n.max(1)
}

pub(crate) fn impl_buf_ptr_bytes(ty: Ty, expr: &str) -> (String, String) {
    match ty {
        Ty::TypedArray(k) => (
            format!("{expr}.ptr"),
            format!("(uint64_t){expr}.len * {}u", k.elem_size()),
        ),
        Ty::BytesView | Ty::StrSlice => (format!("{expr}.ptr"), format!("(uint64_t){expr}.len")),
        Ty::SlabView(_) => (
            format!("{expr}.rows"),
            format!("(uint64_t){expr}.len * (uint64_t){expr}.stride"),
        ),
        _ => (format!("{expr}.ptr"), "0u".to_owned()),
    }
}

/// Collect every `NewValueArray` or `ValueArray`-returning `Call` expression not owned directly
/// by `Stmt::Let`/`Stmt::Assign` so the C11 wrapper hoists, reuses, and frees it on all exits
/// (including mid-body traps and trapping `ensures` on `return mk();`).
pub(crate) fn collect_unnamed_va_temps(func: &Function) -> Vec<(usize, Ty)> {
    let mut out = Vec::new();
    collect_va_temps_stmts(&func.body, &mut out);
    out
}

fn collect_va_temps_stmts(stmts: &[Stmt], out: &mut Vec<(usize, Ty)>) {
    for s in stmts {
        match s {
            Stmt::Let { init, .. } => collect_va_temps_expr(init, true, out),
            Stmt::Assign { value, .. } => collect_va_temps_expr(value, true, out),
            Stmt::IndexAssign { index, value, .. } => {
                collect_va_temps_expr(index, false, out);
                collect_va_temps_expr(value, false, out);
            }
            Stmt::BinaryWrite { offset, value, .. }
            | Stmt::SimdStore { index: offset, value, .. }
            | Stmt::Sha256CompressBlock { src: value, offset, .. } => {
                collect_va_temps_expr(offset, false, out);
                collect_va_temps_expr(value, false, out);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_va_temps_expr(cond, false, out);
                collect_va_temps_stmts(then_body, out);
                collect_va_temps_stmts(else_body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_va_temps_expr(cond, false, out);
                collect_va_temps_stmts(body, out);
            }
            Stmt::ForCounted(fc) => {
                collect_va_temps_expr(&fc.init, false, out);
                collect_va_temps_expr(&fc.limit, false, out);
                collect_va_temps_stmts(&fc.body, out);
            }
            Stmt::SwitchUnion {
                arms,
                default_body,
                ..
            } => {
                for a in arms {
                    collect_va_temps_stmts(&a.body, out);
                }
                collect_va_temps_stmts(default_body, out);
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                collect_va_temps_expr(scrutinee, false, out);
                for (_, b) in arms {
                    collect_va_temps_stmts(b, out);
                }
                collect_va_temps_stmts(default_body, out);
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    collect_va_temps_expr(v, false, out);
                }
            }
            Stmt::ExprStmt { expr, .. }
            | Stmt::Fail { code: expr, .. }
            | Stmt::Contract { cond: expr, .. } => collect_va_temps_expr(expr, false, out),
            Stmt::Print { args, .. } => {
                for a in args {
                    collect_va_temps_expr(a, false, out);
                }
            }
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
}

fn collect_va_temps_expr(e: &Expr, owned_by_binding: bool, out: &mut Vec<(usize, Ty)>) {
    let is_va_alloc = matches!(e.ty, Ty::ValueArray(_))
        && matches!(e.kind, ExprKind::NewValueArray { .. } | ExprKind::Call { .. });
    if is_va_alloc && !owned_by_binding {
        let addr = std::ptr::from_ref(e) as usize;
        if !out.iter().any(|(a, _)| *a == addr) {
            out.push((addr, e.ty));
        }
    }
    match &e.kind {
        ExprKind::LitF64(_)
        | ExprKind::LitI32(_)
        | ExprKind::LitU32(_)
        | ExprKind::LitI53(_)
        | ExprKind::LitI64(_)
        | ExprKind::LitU64(_)
        | ExprKind::LitBool(_)
        | ExprKind::BytesLit(_)
        | ExprKind::ConstTable(_)
        | ExprKind::ComptimeTable { .. }
        | ExprKind::Local(_)
        | ExprKind::Global(_)
        | ExprKind::FnRef(_) | ExprKind::Closure { .. }
        | ExprKind::ResultVal => {}
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray { initial_cap: arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. }
        | ExprKind::Old(arg)
        | ExprKind::RangedCheck { expr: arg, .. } => collect_va_temps_expr(arg, false, out),
        ExprKind::FixedArrayWith {
            base, index, value, ..
        } => {
            collect_va_temps_expr(base, false, out);
            collect_va_temps_expr(index, false, out);
            collect_va_temps_expr(value, false, out);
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
        | ExprKind::Wrap64Bin { left, right, .. }
        | ExprKind::SimdLoad {
            buf: left,
            index: right,
            ..
        }
        | ExprKind::BinaryRead {
            buf: left,
            offset: right,
            ..
        }
        | ExprKind::ValueArrayPush {
            arr: left,
            value: right,
        } => {
            collect_va_temps_expr(left, false, out);
            collect_va_temps_expr(right, false, out);
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_va_temps_expr(cond, false, out);
            collect_va_temps_expr(then_expr, owned_by_binding, out);
            collect_va_temps_expr(else_expr, owned_by_binding, out);
        }
        ExprKind::Clamp {
            val: cond,
            lo: then_expr,
            hi: else_expr,
            ..
        }
        | ExprKind::StrSlice {
            base: cond,
            start: then_expr,
            end: else_expr,
            ..
        }
        | ExprKind::Subarray {
            base: cond,
            start: then_expr,
            end: else_expr,
            ..
        }
        | ExprKind::BufFormatWrite {
            buf: cond,
            offset: then_expr,
            value: else_expr,
            ..
        }
        | ExprKind::ParseF64 {
            buf: cond,
            start: then_expr,
            end: else_expr,
            ..
        } => {
            collect_va_temps_expr(cond, false, out);
            collect_va_temps_expr(then_expr, false, out);
            collect_va_temps_expr(else_expr, false, out);
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            collect_va_temps_expr(lo, false, out);
            collect_va_temps_expr(hi, false, out);
            collect_va_temps_expr(body, false, out);
        }
        ExprKind::Bit64Un { arg, .. } => collect_va_temps_expr(arg, false, out),
        ExprKind::Call { args, .. }
        | ExprKind::CallParam { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::SimdOp { args, .. } => {
            for a in args {
                collect_va_temps_expr(a, false, out);
            }
        }
        ExprKind::StructLit { fields, .. }
        | ExprKind::UnionLit { fields, .. }
        | ExprKind::FixedArrayLit { elems: fields, .. } => {
            for f in fields {
                collect_va_temps_expr(f, false, out);
            }
        }
    }
}
