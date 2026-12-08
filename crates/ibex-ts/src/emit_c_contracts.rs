//! C11 runtime contract lowering (`requires`, `ensures`, `invariant`, `assert`, `decreases`, `old`).
//!
//! Split from `emit_c_expr.rs` to keep every file well under the 1,500-line cap.
//!
//! @ref LLP 0020.005#43-executable-valid-ts-specifications--explicit-3-outcome-semantics — C11 contract emission

use std::fmt::Write as _;

use crate::emit_c::{FnCEmitter, c_type};
use crate::ir::*;
use crate::types::Ty;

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
            if inner.ty.is_buffer() || expr_uses_non_param_local(inner, self.func) {
                continue;
            }
            let val = self.eval_expr(inner);
            let snap = self.fresh("old");
            let ty = if crate::emit_c_expr::is_spec_i128(inner) {
                "IbxI128".to_owned()
            } else {
                c_type(&self.module.types, inner.ty, &self.opts.symbol_prefix)
            };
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
            if matches!(v.ty, Ty::ValueArray(_))
                && let ExprKind::Ternary {
                    cond,
                    then_expr,
                    else_expr,
                } = &v.kind
            {
                let c = self.eval_expr(cond);
                self.write_indent();
                let _ = writeln!(self.out, "if ({c}) {{");
                self.indent += 1;
                self.emit_return_with_contracts(Some(then_expr));
                self.indent -= 1;
                self.write_indent();
                self.out.push_str("} else {\n");
                self.indent += 1;
                self.emit_return_with_contracts(Some(else_expr));
                self.indent -= 1;
                self.write_indent();
                self.out.push_str("}\n");
                return;
            }
            let r_val = self.eval_expr(v);
            let rtmp = self.fresh("ret");
            let rty = c_type(&self.module.types, self.func.ret_ty, &self.opts.symbol_prefix);
            self.write_indent();
            let _ = writeln!(self.out, "{rty} {rtmp} = {r_val};");
            self.emit_fn_contract_ensures(Some(&rtmp));
            self.write_indent();
            let _ = writeln!(self.out, "*ibx_out = {rtmp};");
            if let ExprKind::Local(l) = v.kind
                && self.owned_va_ptrs.contains(&l)
            {
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "(*l_{0}).ptr = NULL; (*l_{0}).len = 0u; (*l_{0}).cap = 0u;",
                    l.0
                );
            } else if let Some(slot) = self
                .va_temp_slots
                .iter()
                .position(|(addr, _)| *addr == std::ptr::from_ref(v) as usize)
            {
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "(*ibx_vatmp_{slot}).ptr = NULL; (*ibx_vatmp_{slot}).len = 0u; (*ibx_vatmp_{slot}).cap = 0u;"
                );
            }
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
            let m128 = crate::emit_c_expr::i128_spec_str(cond, &mv);
            self.write_indent();
            let _ = writeln!(self.out, "IbxI128 {mtmp} = {m128};");
            self.write_indent();
            let _ = writeln!(
                self.out,
                "if (IBX_UNLIKELY(ibx_i128_cmp({mtmp}, ibx_i128_i64(0)) < 0)) IBX_RET_TRAP(IBX_TRAP_CONTRACT, \"decreases measure negative\");"
            );
            if let Some((has, prev)) = self.while_measures.last().cloned() {
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "if (IBX_UNLIKELY({has} && ibx_i128_cmp({mtmp}, {prev}) >= 0)) IBX_RET_TRAP(IBX_TRAP_CONTRACT, \"decreases measure did not decrease\");"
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

pub(crate) fn expr_uses_non_param_local(e: &Expr, func: &Function) -> bool {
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
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::Old(arg)
        | ExprKind::RangedCheck { expr: arg, .. } => expr_uses_non_param_local(arg, func),
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        }
        | ExprKind::Clamp {
            val: cond,
            lo: then_expr,
            hi: else_expr,
            ..
        } => {
            expr_uses_non_param_local(cond, func)
                || expr_uses_non_param_local(then_expr, func)
                || expr_uses_non_param_local(else_expr, func)
        }
        ExprKind::StrSlice { base, start, end, .. }
        | ExprKind::Subarray {
            base, start, end, ..
        } => {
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
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::RangedCheck { expr: arg, .. } => collect_old_exprs(arg, out),
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        }
        | ExprKind::Clamp {
            val: cond,
            lo: then_expr,
            hi: else_expr,
            ..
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

pub(crate) fn emit_globals(module: &Module, prefix: &str, out: &mut String) {
    if module.globals.is_empty() {
        return;
    }
    for g in &module.globals {
        match &g.init.kind {
            ExprKind::ConstTable(data) => {
                let kind = data.ta_kind();
                let len = match data {
                    ConstTableData::F64(v) => v.len(),
                    ConstTableData::F32(v) => v.len(),
                    ConstTableData::I32(v) => v.len(),
                    ConstTableData::U32(v) => v.len(),
                    ConstTableData::U8(v) => v.len(),
                };
                let _ = write!(out, "static const {} g_{}_data[] = {{ ", kind.c_elem(), g.name);
                write_const_table_elems(data, out);
                let _ = writeln!(out, " }};");
                let _ = writeln!(
                    out,
                    "IBX_CONST {} g_{} = {{ ({} *)g_{}_data, {}u }};",
                    kind.c_arr_type(),
                    g.name,
                    kind.c_elem(),
                    g.name,
                    len
                );
            }
            ExprKind::BytesLit(bytes) => {
                let _ = write!(out, "IBX_CONST IbxBytesView g_{} = {{ (const uint8_t *)", g.name);
                write_c_byte_string(bytes, out);
                let _ = writeln!(out, ", {}u }};", bytes.len());
            }
            ExprKind::LitI32(v) if g.is_const => {
                if *v == i32::MIN {
                    let _ = writeln!(out, "IBX_CONST int32_t g_{} = (-2147483647 - 1);", g.name);
                } else {
                    let _ = writeln!(out, "IBX_CONST int32_t g_{} = {v};", g.name);
                }
            }
            ExprKind::LitU32(v) if g.is_const => {
                let _ = writeln!(out, "IBX_CONST uint32_t g_{} = {v}u;", g.name);
            }
            ExprKind::LitI53(v) if g.is_const => {
                let _ = writeln!(out, "IBX_CONST int64_t g_{} = INT64_C({v});", g.name);
            }
            ExprKind::LitF64(v) if g.is_const && v.is_finite() => {
                let s = format!("{v:?}");
                if s.contains('.') || s.contains('e') || s.contains('E') {
                    let _ = writeln!(out, "IBX_CONST double g_{} = {s};", g.name);
                } else {
                    let _ = writeln!(out, "IBX_CONST double g_{} = {s}.0;", g.name);
                }
            }
            ExprKind::LitBool(b) if g.is_const => {
                let _ = writeln!(
                    out,
                    "IBX_CONST uint8_t g_{} = {}u;",
                    g.name,
                    if *b { 1 } else { 0 }
                );
            }
            _ => {
                let _ = writeln!(out, "static {} g_{};", c_type(&module.types, g.ty, prefix), g.name);
            }
        }
    }
    out.push('\n');
}

/// Normalize default prefixes (`""` and `"ibx_"`) identically to `c_fn_symbol`.
fn c_type_tag(prefix: &str) -> Option<&str> {
    if prefix.is_empty() || prefix == "ibx_" {
        None
    } else {
        let trimmed = prefix.trim_end_matches('_');
        if trimmed.is_empty() {
            None
        } else {
            Some(trimmed)
        }
    }
}

pub(crate) fn c_pod_struct_name(name: &str, prefix: &str) -> String {
    match c_type_tag(prefix) {
        None => format!("IbxS_{name}"),
        Some(tag) => format!("IbxS_{tag}__{name}"),
    }
}

pub(crate) fn c_pod_struct_guard(name: &str, prefix: &str) -> String {
    match c_type_tag(prefix) {
        None => format!("IBX_S_{name}_DEFINED"),
        Some(tag) => format!("IBX_S_{tag}__{name}_DEFINED"),
    }
}

pub(crate) fn c_pod_union_name(name: &str, prefix: &str) -> String {
    match c_type_tag(prefix) {
        None => format!("IbxU_{name}"),
        Some(tag) => format!("IbxU_{tag}__{name}"),
    }
}

pub(crate) fn c_fixed_array_name(id: crate::types::FixedArrayId, prefix: &str) -> String {
    match c_type_tag(prefix) {
        None => format!("IbxFA_{}", id.0),
        Some(tag) => format!("IbxFA_{tag}__{}", id.0),
    }
}

pub(crate) fn c_pod_va_name(name: &str, prefix: &str) -> String {
    match c_type_tag(prefix) {
        None => format!("IbxVA_{name}"),
        Some(tag) => format!("IbxVA_{tag}__{name}"),
    }
}

pub(crate) fn c_pod_va_u_name(name: &str, prefix: &str) -> String {
    match c_type_tag(prefix) {
        None => format!("IbxVA_U_{name}"),
        Some(tag) => format!("IbxVA_U_{tag}__{name}"),
    }
}

pub(crate) fn c_va_new_fn(name: &str, prefix: &str) -> String {
    match c_type_tag(prefix) {
        None => format!("ibx_new_va_{name}"),
        Some(tag) => format!("ibx_new_va_{tag}__{name}"),
    }
}

pub(crate) fn c_va_push_fn(name: &str, prefix: &str) -> String {
    match c_type_tag(prefix) {
        None => format!("ibx_push_va_{name}"),
        Some(tag) => format!("ibx_push_va_{tag}__{name}"),
    }
}

pub(crate) fn c_va_u_new_fn(name: &str, prefix: &str) -> String {
    match c_type_tag(prefix) {
        None => format!("ibx_new_va_u_{name}"),
        Some(tag) => format!("ibx_new_va_u_{tag}__{name}"),
    }
}

pub(crate) fn c_va_u_push_fn(name: &str, prefix: &str) -> String {
    match c_type_tag(prefix) {
        None => format!("ibx_push_va_u_{name}"),
        Some(tag) => format!("ibx_push_va_u_{tag}__{name}"),
    }
}

pub(crate) fn c_pod_union_guard(name: &str, prefix: &str) -> String {
    match c_type_tag(prefix) {
        None => format!("IBX_U_{name}_DEFINED"),
        Some(tag) => format!("IBX_U_{tag}__{name}_DEFINED"),
    }
}

pub(crate) fn c_pod_va_guard(name: &str, prefix: &str) -> String {
    match c_type_tag(prefix) {
        None => format!("IBX_VA_{name}_DEFINED"),
        Some(tag) => format!("IBX_VA_{tag}__{name}_DEFINED"),
    }
}

pub(crate) fn c_pod_va_u_guard(name: &str, prefix: &str) -> String {
    match c_type_tag(prefix) {
        None => format!("IBX_VA_U_{name}_DEFINED"),
        Some(tag) => format!("IBX_VA_U_{tag}__{name}_DEFINED"),
    }
}

/// Emit ISO C11 `_Static_assert` + C++17 `static_assert` layout & field-type fingerprint for an
/// exported flat POD struct (`LLP 0020.007 §3.2`) so cross-header collisions fail compilation hard in both C11 and C++17.
pub(crate) fn emit_c_pod_static_assert(
    s: &crate::types::StructDef,
    prefix: &str,
    out: &mut String,
) {
    if s.fields.is_empty() || !s.fields.iter().all(|f| f.ty.is_scalar()) {
        return;
    }
    let cname = c_pod_struct_name(&s.name, prefix);
    let mut layout_checks = vec![format!("sizeof({cname}) == {}u", s.c_size)];
    let mut c_type_checks = Vec::with_capacity(s.fields.len());
    let mut cpp_type_checks = Vec::with_capacity(s.fields.len());
    for f in &s.fields {
        layout_checks.push(format!("offsetof({cname}, f_{}) == {}u", f.name, f.c_offset));
        let cty = crate::emit_c_rt::c_scalar_ty(f.ty);
        c_type_checks.push(format!("_Generic((({cname} *)0)->f_{}, {cty}: 1, default: 0)", f.name));
        cpp_type_checks.push(format!("std::is_same<decltype((({cname} *)0)->f_{}), {cty}>::value", f.name));
    }
    let layout_cond = layout_checks.join(" && ");
    let _ = writeln!(
        out,
        "#ifdef __cplusplus\nstatic_assert({layout_cond}, \"ibex-ts POD layout mismatch\");\nstatic_assert({}, \"ibex-ts POD field type mismatch\");\n#else\n_Static_assert({layout_cond}, \"ibex-ts POD layout mismatch\");\n_Static_assert({}, \"ibex-ts POD field type mismatch\");\n#endif",
        cpp_type_checks.join(" && "),
        c_type_checks.join(" && ")
    );
}

pub(crate) fn emit_type_defs(
    module: &Module,
    prefix: &str,
    uses_alloc: bool,
    out: &mut String,
) {
    let mut emitted_s = vec![false; module.types.structs.len()];
    let mut emitted_u = vec![false; module.types.unions.len()];
    let mut emitted_fa = vec![false; module.types.fixed_arrays.len()];
    let total = emitted_s.len() + emitted_u.len() + emitted_fa.len();
    for _ in 0..=total {
        let mut progress = false;
        for (idx, fa) in module.types.fixed_arrays.iter().enumerate() {
            if emitted_fa[idx] {
                continue;
            }
            let ready = match fa.elem {
                Ty::Struct(d) => emitted_s[d.0 as usize],
                Ty::Union(d) => emitted_u[d.0 as usize],
                Ty::FixedArray(d, _) => emitted_fa[d.0 as usize],
                _ => true,
            };
            if ready {
                let cname = c_fixed_array_name(fa.id, prefix);
                let elem_c = c_type(&module.types, fa.elem, prefix);
                let _ = writeln!(out, "typedef struct {{ {elem_c} v[{}]; }} {cname};\n", fa.len);
                emitted_fa[idx] = true;
                progress = true;
            }
        }
        for (idx, s) in module.types.structs.iter().enumerate() {
            if emitted_s[idx] {
                continue;
            }
            let ready = s.fields.iter().all(|f| match f.ty {
                Ty::Struct(d) => emitted_s[d.0 as usize],
                Ty::Union(d) => emitted_u[d.0 as usize],
                Ty::FixedArray(d, _) => emitted_fa[d.0 as usize],
                _ => true,
            });
            if ready {
                let cname = c_pod_struct_name(&s.name, prefix);
                let guard = c_pod_struct_guard(&s.name, prefix);
                let _ = writeln!(out, "#ifndef {guard}\n#define {guard}");
                let _ = writeln!(out, "typedef struct {{");
                if s.fields.is_empty() {
                    let _ = writeln!(out, "    uint8_t dummy;");
                }
                for f in &s.fields {
                    let _ = writeln!(
                        out,
                        "    {} f_{};",
                        c_type(&module.types, f.ty, prefix),
                        f.name
                    );
                }
                let _ = writeln!(out, "}} {cname};\n#endif");
                emit_c_pod_static_assert(s, prefix, out);
                out.push('\n');
                emitted_s[idx] = true;
                progress = true;
            }
        }
        for (idx, u) in module.types.unions.iter().enumerate() {
            if emitted_u[idx] {
                continue;
            }
            let ready = u.arms.iter().all(|a| emitted_s[a.struct_id.0 as usize]);
            if ready {
                let uname = c_pod_union_name(&u.name, prefix);
                let uguard = c_pod_union_guard(&u.name, prefix);
                let _ = writeln!(out, "#ifndef {uguard}\n#define {uguard}");
                let _ = writeln!(out, "typedef struct {{");
                let _ = writeln!(out, "    int32_t kind;");
                let _ = writeln!(out, "    union {{");
                let mut arm_checks = vec![format!("offsetof({uname}, kind) == 0u")];
                for a in &u.arms {
                    let arm_s = module.types.struct_def(a.struct_id);
                    let arm_cname = c_pod_struct_name(&arm_s.name, prefix);
                    let _ = writeln!(out, "        {arm_cname} arm_{};", a.tag);
                    arm_checks.push(format!("sizeof((({uname} *)0)->u.arm_{}) == sizeof({arm_cname})", a.tag));
                }
                let _ = writeln!(out, "    }} u;");
                let _ = writeln!(out, "}} {uname};\n#endif");
                let cond = arm_checks.join(" && ");
                let _ = writeln!(
                    out,
                    "#ifdef __cplusplus\nstatic_assert({cond}, \"ibex-ts union layout mismatch\");\n#else\n_Static_assert({cond}, \"ibex-ts union layout mismatch\");\n#endif\n"
                );
                emitted_u[idx] = true;
                progress = true;
            }
        }
        if !progress {
            break;
        }
    }

    if !uses_alloc {
        return;
    }
    for s in &module.types.structs {
        let sc = c_pod_struct_name(&s.name, prefix);
        let va = c_pod_va_name(&s.name, prefix);
        let vguard = c_pod_va_guard(&s.name, prefix);
        let new_fn = c_va_new_fn(&s.name, prefix);
        let push_fn = c_va_push_fn(&s.name, prefix);
        let _ = writeln!(out, "#ifndef {vguard}\n#define {vguard}");
        let _ = writeln!(
            out,
            "typedef struct {{ {sc} *ptr; uint32_t len; uint32_t cap; }} {va};"
        );
        let _ = writeln!(
            out,
            "IBX_INLINE uint32_t {new_fn}(int32_t cap, {va} *out, const char **ibx_msg) {{\n    if (cap < 0) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"negative ValueArray cap\");\n    uint32_t c = cap > 0 ? (uint32_t)cap : 0u;\n    if ((uint64_t)c > (uint64_t)SIZE_MAX / sizeof({sc})) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n    {sc} *p = c ? ({sc} *)malloc((size_t)c * sizeof({sc})) : NULL;\n    if (c && !p) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n    *out = ({va}){{ p, 0u, c }};\n    return IBX_OK;\n}}"
        );
        let _ = writeln!(
            out,
            "IBX_INLINE uint32_t {push_fn}({va} *a, {sc} v, int32_t *out, const char **ibx_msg) {{\n    if (a->len >= 0x7fffffffu) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n    if (a->len >= a->cap) {{\n        if (a->cap > 0x7fffffffu) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n        uint32_t nc = a->cap ? a->cap * 2u : 16u;\n        if ((uint64_t)nc > (uint64_t)SIZE_MAX / sizeof({sc})) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n        {sc} *np = ({sc} *)realloc(a->ptr, (size_t)nc * sizeof({sc}));\n        if (!np) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n        a->ptr = np;\n        a->cap = nc;\n    }}\n    a->ptr[a->len++] = v;\n    *out = (int32_t)a->len;\n    return IBX_OK;\n}}\n#endif"
        );
        let _ = writeln!(
            out,
            "#ifdef __cplusplus\nstatic_assert(sizeof({va}) == sizeof({sc} *) + 2u * sizeof(uint32_t) && offsetof({va}, ptr) == 0u && offsetof({va}, len) == sizeof({sc} *) && offsetof({va}, cap) == sizeof({sc} *) + sizeof(uint32_t) && std::is_same<decltype((({va} *)0)->ptr), {sc} *>::value, \"ibex-ts ValueArray layout mismatch\");\n#else\n_Static_assert(sizeof({va}) == sizeof({sc} *) + 2u * sizeof(uint32_t) && offsetof({va}, ptr) == 0u && offsetof({va}, len) == sizeof({sc} *) && offsetof({va}, cap) == sizeof({sc} *) + sizeof(uint32_t) && _Generic((({va} *)0)->ptr, {sc} *: 1, default: 0), \"ibex-ts ValueArray layout mismatch\");\n#endif\n"
        );
    }
    for u in &module.types.unions {
        let uc = c_pod_union_name(&u.name, prefix);
        let va = c_pod_va_u_name(&u.name, prefix);
        let vguard = c_pod_va_u_guard(&u.name, prefix);
        let new_fn = c_va_u_new_fn(&u.name, prefix);
        let push_fn = c_va_u_push_fn(&u.name, prefix);
        let _ = writeln!(out, "#ifndef {vguard}\n#define {vguard}");
        let _ = writeln!(
            out,
            "typedef struct {{ {uc} *ptr; uint32_t len; uint32_t cap; }} {va};"
        );
        let _ = writeln!(
            out,
            "IBX_INLINE uint32_t {new_fn}(int32_t cap, {va} *out, const char **ibx_msg) {{\n    if (cap < 0) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"negative ValueArray cap\");\n    uint32_t c = cap > 0 ? (uint32_t)cap : 0u;\n    if ((uint64_t)c > (uint64_t)SIZE_MAX / sizeof({uc})) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n    {uc} *p = c ? ({uc} *)malloc((size_t)c * sizeof({uc})) : NULL;\n    if (c && !p) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n    *out = ({va}){{ p, 0u, c }};\n    return IBX_OK;\n}}"
        );
        let _ = writeln!(
            out,
            "IBX_INLINE uint32_t {push_fn}({va} *a, {uc} v, int32_t *out, const char **ibx_msg) {{\n    if (a->len >= 0x7fffffffu) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n    if (a->len >= a->cap) {{\n        if (a->cap > 0x7fffffffu) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n        uint32_t nc = a->cap ? a->cap * 2u : 16u;\n        if ((uint64_t)nc > (uint64_t)SIZE_MAX / sizeof({uc})) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n        {uc} *np = ({uc} *)realloc(a->ptr, (size_t)nc * sizeof({uc}));\n        if (!np) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n        a->ptr = np;\n        a->cap = nc;\n    }}\n    a->ptr[a->len++] = v;\n    *out = (int32_t)a->len;\n    return IBX_OK;\n}}\n#endif"
        );
        let _ = writeln!(
            out,
            "#ifdef __cplusplus\nstatic_assert(sizeof({va}) == sizeof({uc} *) + 2u * sizeof(uint32_t) && offsetof({va}, ptr) == 0u && offsetof({va}, len) == sizeof({uc} *) && offsetof({va}, cap) == sizeof({uc} *) + sizeof(uint32_t) && std::is_same<decltype((({va} *)0)->ptr), {uc} *>::value, \"ibex-ts ValueArray layout mismatch\");\n#else\n_Static_assert(sizeof({va}) == sizeof({uc} *) + 2u * sizeof(uint32_t) && offsetof({va}, ptr) == 0u && offsetof({va}, len) == sizeof({uc} *) && offsetof({va}, cap) == sizeof({uc} *) + sizeof(uint32_t) && _Generic((({va} *)0)->ptr, {uc} *: 1, default: 0), \"ibex-ts ValueArray layout mismatch\");\n#endif\n"
        );
    }
}

pub(crate) fn write_c_byte_string(bytes: &[u8], out: &mut String) {
    out.push('"');
    for &b in bytes {
        let _ = write!(out, "\\x{b:02x}");
    }
    out.push('"');
}

pub(crate) fn write_const_table_elems(data: &ConstTableData, out: &mut String) {
    match data {
        ConstTableData::F64(vals) => {
            if vals.is_empty() {
                out.push_str("0.0");
                return;
            }
            for (i, v) in vals.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                if v.is_nan() {
                    out.push_str("((double)NAN)");
                } else if v.is_infinite() {
                    out.push_str(if *v < 0.0 { "(-((double)INFINITY))" } else { "((double)INFINITY)" });
                } else {
                    let s = format!("{v:?}");
                    if s.contains('.') || s.contains('e') || s.contains('E') {
                        out.push_str(&s);
                    } else {
                        let _ = write!(out, "{s}.0");
                    }
                }
            }
        }
        ConstTableData::F32(vals) => {
            if vals.is_empty() {
                out.push_str("0.0f");
                return;
            }
            for (i, v) in vals.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let d = *v as f64;
                if d.is_nan() {
                    out.push_str("NAN");
                } else if d.is_infinite() {
                    out.push_str(if d < 0.0 { "(-INFINITY)" } else { "INFINITY" });
                } else {
                    let s = format!("{d:?}");
                    if s.contains('.') || s.contains('e') || s.contains('E') {
                        let _ = write!(out, "(float){s}");
                    } else {
                        let _ = write!(out, "(float){s}.0");
                    }
                }
            }
        }
        ConstTableData::I32(vals) => {
            if vals.is_empty() {
                out.push('0');
                return;
            }
            for (i, v) in vals.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                if *v == i32::MIN {
                    out.push_str("(-2147483647 - 1)");
                } else {
                    let _ = write!(out, "{v}");
                }
            }
        }
        ConstTableData::U32(vals) => {
            if vals.is_empty() {
                out.push_str("0u");
                return;
            }
            for (i, v) in vals.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "{v}u");
            }
        }
        ConstTableData::U8(vals) => {
            if vals.is_empty() {
                out.push_str("0u");
                return;
            }
            for (i, v) in vals.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "{v}u");
            }
        }
    }
}
