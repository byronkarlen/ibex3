//! DBM variable mapping (`FnVarMap::build`), union/field assignment helpers, and `old()` collectors
//! (split from `verify_t1_loops.rs`).

use std::collections::{BTreeMap, BTreeSet};

use crate::ir::*;
use crate::types::Ty;
use crate::verify_dbm::{Dbm, I32_MAX_128, MAX_DBM_VARS};
use crate::verify_summary::collect_fn_thresholds;
use crate::verify_t1::{FnVarMap, LinVal};
use crate::verify_t1_eval::*;

/// Compute concrete `[min, max]` element-range bounds for every sealed integer `ConstTable` global.
/// @ref LLP 0020.019#a-sealed-consttable-invariants--concrete-min-max-range-facts
pub(crate) fn compute_sealed_global_elem_ranges(
    module: &Module,
    sealed_const_tables: &BTreeSet<GlobalId>,
) -> BTreeMap<GlobalId, (i128, i128)> {
    let mut out = BTreeMap::new();
    for g in &module.globals {
        if !sealed_const_tables.contains(&g.id) {
            continue;
        }
        let bounds = match &g.init.kind {
            ExprKind::ConstTable(ConstTableData::I32(vals)) if !vals.is_empty() => {
                let mut lo = i32::MAX;
                let mut hi = i32::MIN;
                for &v in vals {
                    lo = lo.min(v);
                    hi = hi.max(v);
                }
                Some((lo as i128, hi as i128))
            }
            ExprKind::ConstTable(ConstTableData::U32(vals)) if !vals.is_empty() => {
                let mut lo = u32::MAX;
                let mut hi = u32::MIN;
                for &v in vals {
                    lo = lo.min(v);
                    hi = hi.max(v);
                }
                Some((lo as i128, hi as i128))
            }
            ExprKind::ConstTable(ConstTableData::U8(vals)) if !vals.is_empty() => {
                let mut lo = u8::MAX;
                let mut hi = u8::MIN;
                for &v in vals {
                    lo = lo.min(v);
                    hi = hi.max(v);
                }
                Some((lo as i128, hi as i128))
            }
            _ => None,
        };
        if let Some(b) = bounds {
            out.insert(g.id, b);
        }
    }
    out
}

impl FnVarMap {
    pub(crate) fn build(
        module: &Module,
        func: &Function,
        sealed_const_tables: &BTreeSet<GlobalId>,
    ) -> Option<Self> {
        let mut names = vec!["0".to_owned()];
        let mut local_var = BTreeMap::new();
        let mut len_var = BTreeMap::new();
        let mut old_local_var = BTreeMap::new();
        let mut for_lim_var = BTreeMap::new();
        let mut struct_field_var = BTreeMap::new();
        let mut union_tag_var = BTreeMap::new();
        let mut union_field_var = BTreeMap::new();
        let mut local_struct_id = BTreeMap::new();
        let mut struct_field_ranges = BTreeMap::new();
        for s in &module.types.structs {
            for (fi, f) in s.fields.iter().enumerate() {
                if let Some(r) = f.range {
                    struct_field_ranges.insert((s.id, fi), r);
                }
            }
        }
        let mut global_ranges = BTreeMap::new();
        for g in &module.globals {
            if g.is_const
                && let Some(r) = g.range
            {
                global_ranges.insert(g.id, r);
            }
        }

        let mut param_va_len_vars = Vec::new();
        for (idx, l) in func.locals.iter().enumerate() {
            let lid = LocalId(idx as u32);
            if l.ty.is_int() {
                if names.len() >= MAX_DBM_VARS {
                    return None;
                }
                local_var.insert(lid, names.len());
                names.push(l.name.clone());
            } else if l.ty.is_buffer() {
                if names.len() >= MAX_DBM_VARS {
                    return None;
                }
                let lv = names.len();
                len_var.insert(BufRef::Local(lid), lv);
                names.push(format!("{}.length", l.name));
                if l.is_param && matches!(l.ty, Ty::ValueArray(_)) {
                    param_va_len_vars.push(lv);
                }
            } else if let Ty::Struct(sid) = l.ty {
                local_struct_id.insert(lid, sid);
                let sdef = module.types.struct_def(sid);
                for (fi, f) in sdef.fields.iter().enumerate() {
                    if f.ty.is_int() && names.len() + 2 < MAX_DBM_VARS {
                        struct_field_var.insert((lid, fi), names.len());
                        names.push(format!("{}.{}", l.name, f.name));
                    }
                }
            } else if let Ty::Union(uid) = l.ty {
                let udef = module.types.union_def(uid);
                if names.len() + 2 < MAX_DBM_VARS {
                    union_tag_var.insert(lid, names.len());
                    names.push(format!("{}.kind", l.name));
                    for arm in &udef.arms {
                        let sdef = module.types.struct_def(arm.struct_id);
                        let arm_lbl = arm.tag_str.as_deref().unwrap_or("arm");
                        for (fi, f) in sdef.fields.iter().enumerate() {
                            if f.sym != udef.tag_field
                                && f.ty.is_int()
                                && names.len() + 2 < MAX_DBM_VARS
                            {
                                union_field_var.insert((lid, arm.tag, fi), names.len());
                                names.push(format!("{}.{arm_lbl}.{}", l.name, f.name));
                            }
                        }
                    }
                }
            }
        }
        let mut global_va_len_vars = Vec::new();
        for (gi, g) in module.globals.iter().enumerate() {
            if g.ty.is_buffer() && names.len() < MAX_DBM_VARS {
                let v = names.len();
                len_var.insert(BufRef::Global(GlobalId(gi as u32)), v);
                names.push(format!("{}.length", g.name));
                if matches!(g.ty, Ty::ValueArray(_)) {
                    global_va_len_vars.push(v);
                }
            }
        }
        let mut old_locals = BTreeSet::new();
        collect_old_local_ids(&func.body, &mut old_locals);
        let mut assigned_locals = BTreeSet::new();
        collect_assigned_locals(&func.body, &mut assigned_locals);
        for &pid in &func.params {
            if assigned_locals.contains(&pid) && func.locals[pid.0 as usize].ty.is_int() {
                old_locals.insert(pid);
            }
        }
        for lid in old_locals {
            if local_var.contains_key(&lid) && names.len() < MAX_DBM_VARS {
                old_local_var.insert(lid, names.len());
                names.push(format!("old({})", func.locals[lid.0 as usize].name));
            }
        }
        let mut for_spans = Vec::new();
        collect_counted_for_spans(&func.body, &mut for_spans);
        for sp in for_spans {
            if !for_lim_var.contains_key(&sp) && names.len() < MAX_DBM_VARS {
                for_lim_var.insert(sp, names.len());
                names.push(format!("__for_lim_{sp}"));
            }
        }
        let result_var = if func.ret_ty.is_int() && names.len() < MAX_DBM_VARS {
            let rv = names.len();
            names.push("result".to_owned());
            Some(rv)
        } else {
            None
        };
        let mut result_field_vars = BTreeMap::new();
        if let Ty::Struct(sid) = func.ret_ty {
            let sdef = module.types.struct_def(sid);
            for (fi, f) in sdef.fields.iter().enumerate() {
                if f.ty.is_int() && names.len() < MAX_DBM_VARS {
                    let v = names.len();
                    result_field_vars.insert(fi, v);
                    names.push(format!("result.{}", f.name));
                }
            }
        }

        let mut thresholds = collect_fn_thresholds(func);
        for &(lo, hi) in struct_field_ranges.values() {
            if !thresholds.contains(&lo) {
                thresholds.push(lo);
            }
            if !thresholds.contains(&hi) {
                thresholds.push(hi);
            }
        }
        let global_elem_ranges = compute_sealed_global_elem_ranges(module, sealed_const_tables);
        for &(lo, hi) in global_elem_ranges.values() {
            if !thresholds.contains(&lo) {
                thresholds.push(lo);
            }
            if !thresholds.contains(&hi) {
                thresholds.push(hi);
            }
        }
        thresholds.sort_unstable();

        Some(Self {
            local_var,
            len_var,
            old_local_var,
            for_lim_var,
            struct_field_var,
            union_tag_var,
            union_field_var,
            struct_field_ranges,
            global_ranges,
            global_va_len_vars,
            param_va_len_vars,
            local_struct_id,
            result_var,
            result_field_vars,
            elem_ranges: BTreeMap::new(),
            global_elem_ranges,
            names,
            thresholds,
        })
    }
}

/// Bind `vmap.result_field_vars` from a returned `StructLit` or `Ty::Struct` local (`LLP 0020.009 M1.2`).
pub(crate) fn apply_struct_return_fields(state: &mut Dbm, ret_expr: &Expr, vmap: &FnVarMap) {
    if state.is_bottom() || vmap.result_field_vars.is_empty() {
        return;
    }
    match &ret_expr.kind {
        ExprKind::StructLit {
            struct_id, fields, ..
        } => {
            let mut updates = Vec::with_capacity(vmap.result_field_vars.len());
            for (&fi, &rv) in &vmap.result_field_vars {
                let lin = fields.get(fi).and_then(|fe| eval_lin_expr(fe, state, vmap));
                let mut iv = fields.get(fi).and_then(|fe| eval_interval(fe, state, vmap));
                if let Some((rlo, rhi)) = vmap.struct_field_ranges.get(&(*struct_id, fi)) {
                    iv = Some(match iv {
                        Some((a, b)) => (a.max(*rlo), b.min(*rhi)),
                        None => (*rlo, *rhi),
                    });
                }
                updates.push((rv, lin, iv));
            }
            apply_parallel_field_updates(state, &updates);
        }
        ExprKind::Local(src_l) => {
            let sid = vmap.local_struct_id.get(src_l).copied();
            let mut updates = Vec::with_capacity(vmap.result_field_vars.len());
            for (&fi, &rv) in &vmap.result_field_vars {
                let lin = vmap
                    .struct_field_var
                    .get(&(*src_l, fi))
                    .map(|&sv| LinVal { var: sv, off: 0 });
                let iv = sid.and_then(|s| vmap.struct_field_ranges.get(&(s, fi)).copied());
                updates.push((rv, lin, iv));
            }
            apply_parallel_field_updates(state, &updates);
        }
        _ => {
            let sid = match ret_expr.ty {
                Ty::Struct(s) => Some(s),
                _ => None,
            };
            for (&fi, &rv) in &vmap.result_field_vars {
                state.forget(rv);
                if let Some(s) = sid
                    && let Some(&(rlo, rhi)) = vmap.struct_field_ranges.get(&(s, fi))
                {
                    state.add_range(rv, rlo, rhi);
                }
            }
        }
    }
}

pub(crate) fn forget_local_dbm(d: &mut Dbm, l: LocalId, vmap: &FnVarMap) {
    if let Some(&v) = vmap.local_var.get(&l) {
        d.forget(v);
    }
    if let Some(&lv) = vmap.len_var.get(&BufRef::Local(l)) {
        d.assign_interval(lv, Some(0), Some(I32_MAX_128));
    }
    for (&(sl, _), &fv) in &vmap.struct_field_var {
        if sl == l {
            d.forget(fv);
        }
    }
    if let Some(&tv) = vmap.union_tag_var.get(&l) {
        d.forget(tv);
    }
    for (&(ul, _, _), &fv) in &vmap.union_field_var {
        if ul == l {
            d.forget(fv);
        }
    }
}

pub(crate) fn collect_local_dbm_vars(l: LocalId, vmap: &FnVarMap, out: &mut BTreeSet<usize>) {
    if let Some(&v) = vmap.local_var.get(&l) {
        out.insert(v);
    }
    if let Some(&lv) = vmap.len_var.get(&BufRef::Local(l)) {
        out.insert(lv);
    }
    for (&(sl, _), &fv) in &vmap.struct_field_var {
        if sl == l {
            out.insert(fv);
        }
    }
    if let Some(&tv) = vmap.union_tag_var.get(&l) {
        out.insert(tv);
    }
    for (&(ul, _, _), &fv) in &vmap.union_field_var {
        if ul == l {
            out.insert(fv);
        }
    }
}

fn arm_feasible(st: &Dbm, tag_v: usize, arm_tag: i32) -> bool {
    let (lo, hi) = st.bounds(tag_v);
    let t = arm_tag as i128;
    lo.is_none_or(|l| l <= t) && hi.is_none_or(|h| t <= h)
}

/// Sound DBM join that preserves per-arm unary bounds `[lo, hi]` for union arms feasible on only one side.
/// Because each preserved field variable is isolated to `(0, fv)` and `(fv, 0)` with `lo <= hi`,
/// Floyd-Warshall closure can never introduce spurious constraints between any other variables.
pub(crate) fn join_preserving_union_arms(a: &Dbm, b: &Dbm, vmap: &FnVarMap) -> Dbm {
    if a.is_bottom() {
        return b.clone();
    }
    if b.is_bottom() {
        return a.clone();
    }
    let mut j = a.join(b);
    if vmap.union_field_var.is_empty() {
        return j;
    }
    for (&(lid, arm_tag, _), &fv) in &vmap.union_field_var {
        let Some(&tag_v) = vmap.union_tag_var.get(&lid) else {
            continue;
        };
        let a_ok = arm_feasible(a, tag_v, arm_tag);
        let b_ok = arm_feasible(b, tag_v, arm_tag);
        let side = if a_ok && !b_ok {
            Some(a)
        } else if b_ok && !a_ok {
            Some(b)
        } else {
            None
        };
        if let Some(src) = side {
            let (lo, hi) = src.bounds(fv);
            if (lo.is_some() || hi.is_some()) && lo.zip(hi).is_none_or(|(l, h)| l <= h) {
                j.forget(fv);
                j.assign_interval(fv, lo, hi);
            }
        }
    }
    j
}

/// Apply union local assignment `dst = rhs` (supporting `UnionLit`, `Ternary`, and `Local` copy).
pub(crate) fn apply_union_assign(state: &mut Dbm, dst: LocalId, rhs: &Expr, vmap: &FnVarMap) {
    if state.is_bottom() {
        return;
    }
    let Some(&tag_v) = vmap.union_tag_var.get(&dst) else {
        return;
    };
    match &rhs.kind {
        ExprKind::UnionLit {
            arm_tag, fields, ..
        } => {
            let active_vars: Vec<(usize, usize)> = vmap
                .union_field_var
                .iter()
                .filter_map(|(&(l, t, fi), &v)| (l == dst && t == *arm_tag).then_some((fi, v)))
                .collect();
            let any_havoc = fields.iter().any(crate::verify_v010::expr_has_va_havoc);
            let mut cur_s = state.clone();
            let mut updates = Vec::with_capacity(active_vars.len());
            for (fi, fe) in fields.iter().enumerate() {
                if let Some(&(_, fv)) = active_vars.iter().find(|&&(f, _)| f == fi) {
                    updates.push((
                        fv,
                        if any_havoc { None } else { eval_lin_expr(fe, &cur_s, vmap) },
                        eval_interval(fe, &cur_s, vmap),
                    ));
                }
                crate::verify_v010::havoc_push_effects(&mut cur_s, fe, vmap);
            }
            if any_havoc {
                *state = cur_s;
            }
            state.assign_const(tag_v, *arm_tag as i128);
            for (&(l, t, _), &fv) in &vmap.union_field_var {
                if l == dst && t != *arm_tag {
                    state.forget(fv);
                }
            }
            apply_parallel_field_updates(state, &updates);
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            let mut s_t = crate::verify_v010::refine_cond_after_havoc(state, cond, true, vmap);
            let mut s_f = crate::verify_v010::refine_cond_after_havoc(state, cond, false, vmap);
            apply_union_assign(&mut s_t, dst, then_expr, vmap);
            crate::verify_v010::havoc_push_effects(&mut s_t, then_expr, vmap);
            apply_union_assign(&mut s_f, dst, else_expr, vmap);
            crate::verify_v010::havoc_push_effects(&mut s_f, else_expr, vmap);
            *state = join_preserving_union_arms(&s_t, &s_f, vmap);
        }
        ExprKind::Local(src) if *src != dst => {
            if let Some(&stag) = vmap.union_tag_var.get(src) {
                state.assign_var_plus_const(tag_v, stag, 0);
            } else {
                state.forget(tag_v);
            }
            let dst_fields: Vec<(i32, usize, usize)> = vmap
                .union_field_var
                .iter()
                .filter_map(|(&(l, t, fi), &v)| (l == dst).then_some((t, fi, v)))
                .collect();
            for (t, fi, fv) in dst_fields {
                if let Some(&sfv) = vmap.union_field_var.get(&(*src, t, fi)) {
                    state.assign_var_plus_const(fv, sfv, 0);
                } else {
                    state.forget(fv);
                }
            }
        }
        _ => {
            state.forget(tag_v);
            for (&(l, _, _), &fv) in &vmap.union_field_var {
                if l == dst {
                    state.forget(fv);
                }
            }
        }
    }
}

pub(crate) type FieldUpdate = (usize, Option<LinVal>, Option<(i128, i128)>);

/// Apply parallel field updates (`p = { x: p.y, y: p.x }`) soundly without sequential overwrite.
pub(crate) fn apply_parallel_field_updates(state: &mut Dbm, updates: &[FieldUpdate]) {
    let targets: BTreeSet<usize> = updates.iter().map(|&(fv, _, _)| fv).collect();
    let has_conflict = updates
        .iter()
        .any(|&(fv, lin, _)| lin.is_some_and(|lv| lv.var != 0 && lv.var != fv && targets.contains(&lv.var)));
    if !has_conflict {
        for &(fv, lin, iv) in updates {
            if let Some(lv) = lin {
                if lv.var == 0 {
                    state.assign_const(fv, lv.off);
                } else if lv.var != fv {
                    state.assign_var_plus_const(fv, lv.var, lv.off);
                } else if lv.off != 0 {
                    state.assign_var_plus_const(fv, fv, lv.off);
                }
            } else if let Some((lo, hi)) = iv {
                state.assign_interval(fv, Some(lo), Some(hi));
            } else {
                state.forget(fv);
            }
        }
        return;
    }
    let old = state.clone();
    let n = state.len();
    for &fv in &targets {
        state.forget(fv);
    }
    for &(fv, lin, iv) in updates {
        if let Some(lv) = lin {
            if lv.var == 0 {
                state.assign_const(fv, lv.off);
            } else if !targets.contains(&lv.var) {
                state.assign_var_plus_const(fv, lv.var, lv.off);
            } else {
                let (lo, hi) = old.bounds(lv.var);
                state.assign_interval(
                    fv,
                    lo.map(|l| l + lv.off),
                    hi.map(|h| h + lv.off),
                );
                for k in 0..n {
                    if k == 0 || targets.contains(&k) {
                        continue;
                    }
                    if let Some(c) = old.diff_upper(lv.var, k) {
                        state.add_diff(fv, k, c + lv.off);
                    }
                    if let Some(c) = old.diff_upper(k, lv.var) {
                        state.add_diff(k, fv, c - lv.off);
                    }
                }
            }
        } else if let Some((lo, hi)) = iv {
            state.assign_interval(fv, Some(lo), Some(hi));
        }
    }
}

pub(crate) fn collect_old_local_ids(stmts: &[Stmt], out: &mut BTreeSet<LocalId>) {
    for s in stmts {
        match s {
            Stmt::Contract { cond, .. } => collect_old_local_ids_expr(cond, out),
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_old_local_ids(then_body, out);
                collect_old_local_ids(else_body, out);
            }
            Stmt::While { body, .. } => collect_old_local_ids(body, out),
            Stmt::ForCounted(cf) => collect_old_local_ids(&cf.body, out),
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    collect_old_local_ids(&a.body, out);
                }
                collect_old_local_ids(default_body, out);
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    collect_old_local_ids(b, out);
                }
                collect_old_local_ids(default_body, out);
            }
            _ => {}
        }
    }
}

fn collect_old_local_ids_expr(e: &Expr, out: &mut BTreeSet<LocalId>) {
    match &e.kind {
        ExprKind::Old(inner) => {
            if let ExprKind::Local(l) = inner.kind {
                out.insert(l);
            }
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. } => {
            collect_old_local_ids_expr(left, out);
            collect_old_local_ids_expr(right, out);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::RangedCheck { expr: arg, .. } => {
            collect_old_local_ids_expr(arg, out);
        }
        ExprKind::Clamp { val, lo, hi, .. } => {
            collect_old_local_ids_expr(val, out);
            collect_old_local_ids_expr(lo, out);
            collect_old_local_ids_expr(hi, out);
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            collect_old_local_ids_expr(lo, out);
            collect_old_local_ids_expr(hi, out);
            collect_old_local_ids_expr(body, out);
        }
        _ => {}
    }
}

pub(crate) fn body_has_opaque_branch(stmts: &[Stmt]) -> bool {
    fn is_dbm_const(e: &Expr) -> bool {
        matches!(
            e.kind,
            ExprKind::LitI32(_) | ExprKind::LitU32(_) | ExprKind::LitI53(_)
        )
    }
    fn is_dbm_atom(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::LitI32(_)
            | ExprKind::LitU32(_)
            | ExprKind::LitI53(_)
            | ExprKind::Local(_)
            | ExprKind::LengthGet { .. } => true,
            ExprKind::Bin { op: BinOp::Add, left, right }
            | ExprKind::I53Bin { op: BinOp::Add, left, right, .. } => {
                (is_dbm_atom(left) && is_dbm_const(right))
                    || (is_dbm_const(left) && is_dbm_atom(right))
            }
            ExprKind::Bin { op: BinOp::Sub, left, right }
            | ExprKind::I53Bin { op: BinOp::Sub, left, right, .. } => {
                is_dbm_atom(left) && is_dbm_const(right)
            }
            ExprKind::Bin { op: BinOp::BitOr, left, right }
                if matches!(right.kind, ExprKind::LitI32(0)) && left.ty.is_int() =>
            {
                is_dbm_atom(left)
            }
            ExprKind::Cast { arg, .. } if arg.ty == e.ty => is_dbm_atom(arg),
            ExprKind::RangedCheck { expr: arg, .. } => is_dbm_atom(arg),
            _ => false,
        }
    }
    fn is_dbm_exact_cond(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::LitBool(_) => true,
            ExprKind::Bin { op: BinOp::And | BinOp::Or, left, right } => {
                is_dbm_exact_cond(left) && is_dbm_exact_cond(right)
            }
            ExprKind::Un { op: UnOp::Not | UnOp::Likely | UnOp::Unlikely, arg } => is_dbm_exact_cond(arg),
            ExprKind::Bin {
                op: BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge,
                left,
                right,
            } => is_dbm_atom(left) && is_dbm_atom(right),
            _ => false,
        }
    }
    fn expr_is_opaque_assign(e: &Expr) -> bool {
        if e.ty.is_int() {
            !is_dbm_atom(e)
        } else if e.ty == Ty::Bool {
            !is_dbm_exact_cond(e)
        } else {
            false
        }
    }
    for s in stmts {
        let hit = match s {
            Stmt::If { cond, then_body, else_body, .. } => {
                !is_dbm_exact_cond(cond)
                    || body_has_opaque_branch(then_body)
                    || body_has_opaque_branch(else_body)
            }
            Stmt::Let { init, .. } | Stmt::Assign { value: init, .. } => expr_is_opaque_assign(init),
            Stmt::While { body, .. } => body_has_opaque_branch(body),
            Stmt::ForCounted(cf) => body_has_opaque_branch(&cf.body),
            Stmt::SwitchUnion { arms, default_body, .. } => {
                arms.iter().any(|a| body_has_opaque_branch(&a.body))
                    || body_has_opaque_branch(default_body)
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                !is_dbm_atom(scrutinee)
                    || arms.iter().any(|(_, b)| body_has_opaque_branch(b))
                    || body_has_opaque_branch(default_body)
            }
            _ => false,
        };
        if hit {
            return true;
        }
    }
    false
}

pub(crate) fn has_any_while(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match s {
            Stmt::While { .. } => return true,
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                if has_any_while(then_body) || has_any_while(else_body) {
                    return true;
                }
            }
            Stmt::ForCounted(cf) => {
                if has_any_while(&cf.body) {
                    return true;
                }
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                if arms.iter().any(|a| has_any_while(&a.body)) || has_any_while(default_body) {
                    return true;
                }
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } if arms.iter().any(|(_, b)| has_any_while(b)) || has_any_while(default_body) => {
                return true;
            }
            _ => {}
        }
    }
    false
}
