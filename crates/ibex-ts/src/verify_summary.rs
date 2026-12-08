//! Bottom-up acyclic modular call summaries, `BinaryRead`/`BinaryWrite` DBM discharge,
//! program-constant widening thresholds, and `@ibx:require(trap-atomic)` verification (v0.5.2).

use std::collections::{BTreeMap, BTreeSet};

use crate::diag::DiagBag;
use crate::ir::*;
use crate::types::Ty;
use crate::verify_dbm::{
    Dbm, I32_MAX_128, I32_MIN_128, I53_MAX_128, I53_MIN_128, SUMMARY_UNBOUNDED, U32_MAX_128,
};
use crate::verify_t1::{FnVarMap, LinVal, sim_step_stmt, sim_step_stmts};
use crate::verify_t1_eval::{
    eval_i53_bin_range, eval_interval, eval_lin_expr, is_cond_proved, refine_cond,
};

/// Verified relational summary of one function over its parameters, buffer lengths, and return value.
#[derive(Clone, Debug, Default)]
pub struct FnSummary {
    pub fn_name: String,
    pub formal_params: Vec<LocalId>,
    /// Leading `requires(...)` clauses that callers must discharge.
    pub requires_clauses: Vec<(Expr, Option<String>)>,
    /// Declared `Ranged<Lo, Hi>` refinement bounds per formal parameter.
    pub param_ranges: Vec<Option<(i128, i128)>>,
    /// Declared `Ranged<Lo, Hi>` refinement bounds on return value.
    pub ret_range: Option<(i128, i128)>,
    /// Proved scalar return interval `(lo, hi)`.
    pub ret_bounds: Option<(i128, i128)>,
    /// Proved relational return bounds `(param_idx, lo_off, hi_off)` meaning
    /// `param + lo_off <= result <= param + hi_off`.
    pub ret_rel_params: Vec<(usize, i128, i128)>,
    /// Proved relational return bounds against buffer parameter lengths:
    /// `param_buf.length + lo_off <= result <= param_buf.length + hi_off`.
    pub ret_rel_lens: Vec<(usize, i128, i128)>,
    /// Per-field proved scalar return intervals for struct-returning functions (`LLP 0020.009 M1.2`).
    pub ret_field_bounds: BTreeMap<usize, (i128, i128)>,
    /// Per-field proved relational return bounds against integer parameters (`field_idx -> [(param_idx, lo_off, hi_off)]`).
    pub ret_field_rel_params: BTreeMap<usize, Vec<(usize, i128, i128)>>,
    /// Per-field proved relational return bounds against buffer parameter lengths (`field_idx -> [(param_idx, lo_off, hi_off)]`).
    pub ret_field_rel_lens: BTreeMap<usize, Vec<(usize, i128, i128)>>,
    /// Inferred range-precise write footprint summaries (e.g. `writes(out, 0..n)`).
    pub written_ranges: Vec<String>,
    /// Number of call sites observed for this callee.
    pub call_count: usize,
    /// `true` iff every observed call site in the module statically proved every `requires` clause
    /// unconditionally (safe even under `ContractMode::Erase`).
    pub all_callers_proved_requires: bool,
    /// `true` iff every observed call site in the module statically proved every `requires` clause
    /// assuming callers' own `requires` hold (fail-closed mirror for `ContractMode::Boundary`).
    /// @ref LLP 0020.025#2-pillar-1--sound-transitive-boundary-verified-callee-elision — boundary callee proof flag
    pub all_callers_proved_requires_boundary: bool,
}

/// Compute a bottom-up topological order (callees before callers) over `module.functions`.
/// Cyclic/recursive functions are appended deterministically so summaries remain sound.
pub(crate) fn topo_order_functions(module: &Module) -> Vec<usize> {
    let nf = module.functions.len();
    let mut deps: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); nf];
    for (i, f) in module.functions.iter().enumerate() {
        collect_direct_callees_stmts(&f.body, &mut deps[i]);
        deps[i].remove(&i);
    }
    let mut visited = vec![0u8; nf]; // 0 = unvisited, 1 = visiting, 2 = done
    let mut order = Vec::with_capacity(nf);
    fn dfs(u: usize, deps: &[BTreeSet<usize>], visited: &mut [u8], order: &mut Vec<usize>) {
        visited[u] = 1;
        for &v in &deps[u] {
            if visited[v] == 0 {
                dfs(v, deps, visited, order);
            }
        }
        visited[u] = 2;
        order.push(u);
    }
    for i in 0..nf {
        if visited[i] == 0 {
            dfs(i, &deps, &mut visited, &mut order);
        }
    }
    order
}

pub(crate) fn collect_direct_callees_stmts(stmts: &[Stmt], out: &mut BTreeSet<usize>) {
    for s in stmts {
        match s {
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => collect_direct_callees_expr(init, out),
            Stmt::IndexAssign {
                buf, index, value, ..
            } => {
                collect_direct_callees_expr(buf, out);
                collect_direct_callees_expr(index, out);
                collect_direct_callees_expr(value, out);
            }
            Stmt::BinaryWrite { buf, offset, value, .. }
            | Stmt::SimdStore { buf, index: offset, value, .. }
            | Stmt::Sha256CompressBlock { state: buf, src: value, offset, .. } => {
                collect_direct_callees_expr(buf, out);
                collect_direct_callees_expr(offset, out);
                collect_direct_callees_expr(value, out);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_direct_callees_expr(cond, out);
                collect_direct_callees_stmts(then_body, out);
                collect_direct_callees_stmts(else_body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_direct_callees_expr(cond, out);
                collect_direct_callees_stmts(body, out);
            }
            Stmt::ForCounted(cf) => {
                collect_direct_callees_expr(&cf.init, out);
                collect_direct_callees_expr(&cf.limit, out);
                collect_direct_callees_stmts(&cf.body, out);
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    collect_direct_callees_stmts(&a.body, out);
                }
                collect_direct_callees_stmts(default_body, out);
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                collect_direct_callees_expr(scrutinee, out);
                for (_, b) in arms {
                    collect_direct_callees_stmts(b, out);
                }
                collect_direct_callees_stmts(default_body, out);
            }
            Stmt::Return { value: Some(v), .. } | Stmt::Fail { code: v, .. } => {
                collect_direct_callees_expr(v, out)
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    collect_direct_callees_expr(a, out);
                }
            }
            Stmt::Contract { cond, .. } => collect_direct_callees_expr(cond, out),
            Stmt::Return { value: None, .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. } => {}
        }
    }
}

pub(crate) fn collect_direct_callees_expr(e: &Expr, out: &mut BTreeSet<usize>) {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            out.insert(callee.0 as usize);
            for a in args {
                collect_direct_callees_expr(a, out);
            }
        }
        ExprKind::FnRef(callee) => {
            out.insert(callee.0 as usize);
        }
        ExprKind::Closure { fn_id, captures } => {
            out.insert(fn_id.0 as usize);
            for c in captures {
                collect_direct_callees_expr(c, out);
            }
        }
        ExprKind::ComptimeTable { fill_fn, .. } => {
            out.insert(fill_fn.0 as usize);
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. }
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
        }
        | ExprKind::SimdLoad {
            buf: left,
            index: right,
            ..
        }
        | ExprKind::ValueArrayPush {
            arr: left,
            value: right,
        } => {
            collect_direct_callees_expr(left, out);
            collect_direct_callees_expr(right, out);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Bit64Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. }
        | ExprKind::NewValueArray {
            initial_cap: arg, ..
        }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::Old(arg)
        | ExprKind::RangedCheck { expr: arg, .. } => collect_direct_callees_expr(arg, out),
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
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
        }
        | ExprKind::FixedArrayWith {
            base: cond,
            index: then_expr,
            value: else_expr,
            ..
        }
        | ExprKind::Quantifier {
            lo: cond,
            hi: then_expr,
            body: else_expr,
            ..
        } => {
            collect_direct_callees_expr(cond, out);
            collect_direct_callees_expr(then_expr, out);
            collect_direct_callees_expr(else_expr, out);
        }
        ExprKind::StrSlice { base, start, end, .. }
        | ExprKind::Subarray {
            base, start, end, ..
        }
        | ExprKind::Clamp {
            val: base,
            lo: start,
            hi: end,
            ..
        } => {
            collect_direct_callees_expr(base, out);
            collect_direct_callees_expr(start, out);
            collect_direct_callees_expr(end, out);
        }
        ExprKind::Math { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::SimdOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::FixedArrayLit { elems: args, .. }
        | ExprKind::CallParam { args, .. } => {
            for a in args {
                collect_direct_callees_expr(a, out);
            }
        }
        ExprKind::LitF64(_)
        | ExprKind::LitI32(_)
        | ExprKind::LitU32(_)
        | ExprKind::LitI53(_)
        | ExprKind::LitI64(_)
        | ExprKind::LitU64(_)
        | ExprKind::LitBool(_)
        | ExprKind::Local(_)
        | ExprKind::Global(_)
        | ExprKind::BytesLit(_)
        | ExprKind::ConstTable(_)
        | ExprKind::ResultVal => {}
    }
}

/// Taint every callee called inside any `Stmt::Contract` expression (which executes before
/// preconditions hold under `ContractMode::Boundary`) or via `FnRef`/`Closure`/`ComptimeTable`.
fn taint_contract_and_indirect_callees_stmts(stmts: &[Stmt], summaries: &mut [FnSummary]) {
    for s in stmts {
        match s {
            Stmt::Contract { cond, .. } => {
                crate::verify_v010::taint_callees_in_expr(cond, summaries);
            }
            Stmt::If { then_body, else_body, .. } => {
                taint_contract_and_indirect_callees_stmts(then_body, summaries);
                taint_contract_and_indirect_callees_stmts(else_body, summaries);
            }
            Stmt::While { body, .. } => {
                taint_contract_and_indirect_callees_stmts(body, summaries);
            }
            Stmt::ForCounted(cf) => {
                taint_contract_and_indirect_callees_stmts(&cf.body, summaries);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    taint_contract_and_indirect_callees_stmts(&a.body, summaries);
                }
                taint_contract_and_indirect_callees_stmts(default_body, summaries);
            }
            Stmt::SwitchInt { arms, default_body, .. } => {
                for (_, b) in arms {
                    taint_contract_and_indirect_callees_stmts(b, summaries);
                }
                taint_contract_and_indirect_callees_stmts(default_body, summaries);
            }
            Stmt::Let { .. }
            | Stmt::Assign { .. }
            | Stmt::IndexAssign { .. }
            | Stmt::BinaryWrite { .. }
            | Stmt::SimdStore { .. }
            | Stmt::Sha256CompressBlock { .. }
            | Stmt::Return { .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::ExprStmt { .. }
            | Stmt::Print { .. }
            | Stmt::Fail { .. } => {}
        }
    }
}

fn taint_fn_refs_expr(e: &Expr, summaries: &mut [FnSummary]) {
    match &e.kind {
        ExprKind::FnRef(id) => {
            if let Some(s) = summaries.get_mut(id.0 as usize) {
                s.all_callers_proved_requires = false;
                s.all_callers_proved_requires_boundary = false;
            }
        }
        ExprKind::Closure { fn_id, captures } => {
            if let Some(s) = summaries.get_mut(fn_id.0 as usize) {
                s.all_callers_proved_requires = false;
                s.all_callers_proved_requires_boundary = false;
            }
            for c in captures {
                taint_fn_refs_expr(c, summaries);
            }
        }
        ExprKind::ComptimeTable { fill_fn, .. } => {
            if let Some(s) = summaries.get_mut(fill_fn.0 as usize) {
                s.all_callers_proved_requires = false;
                s.all_callers_proved_requires_boundary = false;
            }
        }
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::SimdOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::FixedArrayLit { elems: args, .. }
        | ExprKind::CallParam { args, .. } => {
            for a in args {
                taint_fn_refs_expr(a, summaries);
            }
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. }
        | ExprKind::SimdLoad { buf: left, index: right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right } => {
            taint_fn_refs_expr(left, summaries);
            taint_fn_refs_expr(right, summaries);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Bit64Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. }
        | ExprKind::NewValueArray { initial_cap: arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::Old(arg)
        | ExprKind::RangedCheck { expr: arg, .. } => taint_fn_refs_expr(arg, summaries),
        ExprKind::Ternary { cond: a, then_expr: b, else_expr: c }
        | ExprKind::BufFormatWrite { buf: a, offset: b, value: c, .. }
        | ExprKind::ParseF64 { buf: a, start: b, end: c, .. }
        | ExprKind::FixedArrayWith { base: a, index: b, value: c, .. }
        | ExprKind::Quantifier { lo: a, hi: b, body: c, .. }
        | ExprKind::StrSlice { base: a, start: b, end: c, .. }
        | ExprKind::Subarray { base: a, start: b, end: c, .. }
        | ExprKind::Clamp { val: a, lo: b, hi: c, .. } => {
            taint_fn_refs_expr(a, summaries);
            taint_fn_refs_expr(b, summaries);
            taint_fn_refs_expr(c, summaries);
        }
        ExprKind::LitF64(_)
        | ExprKind::LitI32(_)
        | ExprKind::LitU32(_)
        | ExprKind::LitI53(_)
        | ExprKind::LitI64(_)
        | ExprKind::LitU64(_)
        | ExprKind::LitBool(_)
        | ExprKind::Local(_)
        | ExprKind::Global(_)
        | ExprKind::BytesLit(_)
        | ExprKind::ConstTable(_)
        | ExprKind::ResultVal => {}
    }
}

fn taint_fn_refs_stmts(stmts: &[Stmt], summaries: &mut [FnSummary]) {
    for s in stmts {
        match s {
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. }
            | Stmt::Contract { cond: init, .. }
            | Stmt::Fail { code: init, .. } => taint_fn_refs_expr(init, summaries),
            Stmt::Return { value: Some(v), .. } => taint_fn_refs_expr(v, summaries),
            Stmt::IndexAssign { buf, index, value, .. }
            | Stmt::BinaryWrite { buf, offset: index, value, .. }
            | Stmt::SimdStore { buf, index, value, .. }
            | Stmt::Sha256CompressBlock { state: buf, src: index, offset: value, .. } => {
                taint_fn_refs_expr(buf, summaries);
                taint_fn_refs_expr(index, summaries);
                taint_fn_refs_expr(value, summaries);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                taint_fn_refs_expr(cond, summaries);
                taint_fn_refs_stmts(then_body, summaries);
                taint_fn_refs_stmts(else_body, summaries);
            }
            Stmt::While { cond, body, .. } => {
                taint_fn_refs_expr(cond, summaries);
                taint_fn_refs_stmts(body, summaries);
            }
            Stmt::ForCounted(cf) => {
                taint_fn_refs_expr(&cf.init, summaries);
                taint_fn_refs_expr(&cf.limit, summaries);
                taint_fn_refs_stmts(&cf.body, summaries);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    taint_fn_refs_stmts(&a.body, summaries);
                }
                taint_fn_refs_stmts(default_body, summaries);
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                taint_fn_refs_expr(scrutinee, summaries);
                for (_, b) in arms {
                    taint_fn_refs_stmts(b, summaries);
                }
                taint_fn_refs_stmts(default_body, summaries);
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    taint_fn_refs_expr(a, summaries);
                }
            }
            Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
}

/// Compute `unchecked_ok_under_boundary` via reachability-intersected monotone removal
/// over the exhaustive call graph (`LLP 0020.025 §2`).
///
/// @ref LLP 0020.025#2-pillar-1--sound-transitive-boundary-verified-callee-elision — reachability-intersected boundary closure
pub(crate) fn compute_boundary_unchecked_closure(
    module: &mut Module,
    fn_summaries: &mut [FnSummary],
    fn_had_error: &[bool],
    vmap_overflow: &[bool],
) {
    let nf = module.functions.len();
    for g in &module.globals {
        crate::verify_v010::taint_callees_in_expr(&g.init, fn_summaries);
    }
    for f in &module.functions {
        taint_contract_and_indirect_callees_stmts(&f.body, fn_summaries);
        taint_fn_refs_stmts(&f.body, fn_summaries);
    }

    let mut callees: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); nf];
    let mut callers: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); nf];
    for (i, f) in module.functions.iter().enumerate() {
        collect_direct_callees_stmts(&f.body, &mut callees[i]);
        for &c in &callees[i] {
            if c < nf {
                callers[c].insert(i);
            }
        }
    }

    let is_unexported_entry_with_req = |f: &Function| -> bool {
        !f.exported
            && matches!(f.name.as_str(), "main" | "benchMain")
            && f.unchecked_depends_on_requires
    };

    let mut trusted_roots = vec![false; nf];
    let mut cand = vec![false; nf];
    for (i, f) in module.functions.iter().enumerate() {
        if fn_had_error[i] || vmap_overflow[i] || is_unexported_entry_with_req(f) {
            continue;
        }
        if f.exported || !f.unchecked_depends_on_requires {
            trusted_roots[i] = true;
        } else if fn_summaries[i].call_count > 0 && fn_summaries[i].all_callers_proved_requires_boundary {
            cand[i] = true;
        }
    }

    // Greatest fixed point via monotone removal: every caller of a surviving candidate
    // must be in `trusted_roots ∪ cand`.
    loop {
        let mut changed = false;
        for g in 0..nf {
            if !cand[g] {
                continue;
            }
            if callers[g].iter().any(|&c| !trusted_roots[c] && !cand[c]) {
                cand[g] = false;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // Intersect with forward reachability from `trusted_roots` so uncalled recursive cycles stay `false`.
    let mut reachable = trusted_roots.clone();
    let mut queue: Vec<usize> = (0..nf).filter(|&i| trusted_roots[i]).collect();
    while let Some(u) = queue.pop() {
        for &v in &callees[u] {
            if v < nf && cand[v] && !reachable[v] {
                reachable[v] = true;
                queue.push(v);
            }
        }
    }

    for i in 0..nf {
        module.functions[i].unchecked_ok_under_boundary = cand[i] && reachable[i];
    }
}

pub(crate) type ExitReturnState = (Dbm, Option<LinVal>, Option<(i128, i128)>);

/// Project all reachable return states of `func` into a reusable relational `FnSummary`.
pub(crate) fn extract_fn_summary(
    func: &Function,
    exits: &[ExitReturnState],
    vmap: &FnVarMap,
    requires_clauses: Vec<(Expr, Option<String>)>,
    written_ranges: Vec<String>,
) -> FnSummary {
    let param_ranges = func
        .params
        .iter()
        .map(|&pid| func.locals[pid.0 as usize].range)
        .collect();
    let mut sum = FnSummary {
        fn_name: func.name.clone(),
        formal_params: func.params.clone(),
        requires_clauses,
        param_ranges,
        ret_range: func.ret_range,
        ret_bounds: None,
        ret_rel_params: Vec::new(),
        ret_rel_lens: Vec::new(),
        ret_field_bounds: BTreeMap::new(),
        ret_field_rel_params: BTreeMap::new(),
        ret_field_rel_lens: BTreeMap::new(),
        written_ranges,
        call_count: 0,
        all_callers_proved_requires: true,
        all_callers_proved_requires_boundary: true,
    };
    if exits.is_empty() {
        return sum;
    }
    if matches!(func.ret_ty, Ty::Struct(_)) {
        if !vmap.result_field_vars.is_empty() {
            let mut assigned = BTreeSet::new();
            crate::verify_t1_eval::collect_assigned_locals(&func.body, &mut assigned);
            for (&fi, &rv) in &vmap.result_field_vars {
                // 1. Scalar interval join across all non-bottom return paths.
                let mut acc_lo: Option<i128> = None;
                let mut acc_hi: Option<i128> = None;
                let mut all_ok = true;
                for (dbm, _, _) in exits {
                    if dbm.is_bottom() {
                        continue;
                    }
                    if let (Some(l), Some(h)) = dbm.bounds(rv) {
                        acc_lo = Some(acc_lo.map_or(l, |c| c.min(l)));
                        acc_hi = Some(acc_hi.map_or(h, |c| c.max(h)));
                    } else {
                        all_ok = false;
                        break;
                    }
                }
                if all_ok && let (Some(lo), Some(hi)) = (acc_lo, acc_hi) {
                    sum.ret_field_bounds.insert(fi, (lo, hi));
                }
                // 2. Relational bounds against integer params and buffer lengths.
                let mut f_rel_params = Vec::new();
                let mut f_rel_lens = Vec::new();
                for (pi, &pid) in func.params.iter().enumerate() {
                    let decl = &func.locals[pid.0 as usize];
                    if decl.ty.is_int() {
                        let pv = if assigned.contains(&pid) {
                            vmap.old_local_var.get(&pid).copied()
                        } else {
                            vmap.local_var.get(&pid).copied()
                        };
                        if let Some(pvar) = pv
                            && let Some((lo_off, hi_off)) = join_var_minus_var(exits, rv, pvar)
                        {
                            f_rel_params.push((pi, lo_off, hi_off));
                        }
                    } else if decl.ty.is_buffer()
                        && !assigned.contains(&pid)
                        && let Some(&lvar) = vmap.len_var.get(&BufRef::Local(pid))
                        && let Some((lo_off, hi_off)) = join_var_minus_var(exits, rv, lvar)
                    {
                        f_rel_lens.push((pi, lo_off, hi_off));
                    }
                }
                if !f_rel_params.is_empty() {
                    sum.ret_field_rel_params.insert(fi, f_rel_params);
                }
                if !f_rel_lens.is_empty() {
                    sum.ret_field_rel_lens.insert(fi, f_rel_lens);
                }
            }
        }
        return sum;
    }
    if !func.ret_ty.is_int() {
        return sum;
    }

    // 1. Scalar interval join across all return paths.
    let mut acc_lo: Option<i128> = None;
    let mut acc_hi: Option<i128> = None;
    let mut all_have_iv = true;
    for (dbm, lin, iv) in exits {
        if dbm.is_bottom() {
            continue;
        }
        let path_iv = iv.or_else(|| {
            lin.and_then(|lv| {
                let (l, h) = dbm.bounds(lv.var);
                Some((l? + lv.off, h? + lv.off))
            })
        });
        if let Some((l, h)) = path_iv {
            acc_lo = Some(acc_lo.map_or(l, |cur| cur.min(l)));
            acc_hi = Some(acc_hi.map_or(h, |cur| cur.max(h)));
        } else {
            all_have_iv = false;
            break;
        }
    }
    if all_have_iv
        && let (Some(lo), Some(hi)) = (acc_lo, acc_hi)
    {
        sum.ret_bounds = Some((lo, hi));
    }
    if let Some((rlo, rhi)) = func.ret_range {
        sum.ret_bounds = Some(match sum.ret_bounds {
            Some((lo, hi)) => (lo.max(rlo), hi.min(rhi)),
            None => (rlo, rhi),
        });
    }

    // 2. Relational bounds against each integer parameter (via `old(p)` if mutated, else `p`)
    //    and each buffer parameter's length!
    let mut assigned = BTreeSet::new();
    crate::verify_t1_eval::collect_assigned_locals(&func.body, &mut assigned);
    for (pi, &pid) in func.params.iter().enumerate() {
        let decl = &func.locals[pid.0 as usize];
        if decl.ty.is_int() {
            let pv = if assigned.contains(&pid) {
                vmap.old_local_var.get(&pid).copied()
            } else {
                vmap.local_var.get(&pid).copied()
            };
            if let Some(pvar) = pv
                && let Some((lo_off, hi_off)) = join_ret_minus_var(exits, pvar)
            {
                sum.ret_rel_params.push((pi, lo_off, hi_off));
            }
        } else if decl.ty.is_buffer()
            && !assigned.contains(&pid)
            && let Some(&lvar) = vmap.len_var.get(&BufRef::Local(pid))
            && let Some((lo_off, hi_off)) = join_ret_minus_var(exits, lvar)
        {
            sum.ret_rel_lens.push((pi, lo_off, hi_off));
        }
    }

    sum
}

/// Join `lo_off <= (var_a - target_var) <= hi_off` across all non-bottom return paths.
fn join_var_minus_var(
    exits: &[ExitReturnState],
    var_a: usize,
    target_var: usize,
) -> Option<(i128, i128)> {
    let mut min_lo: Option<i128> = None;
    let mut max_hi: Option<i128> = None;
    let mut seen = false;
    for (dbm, _, _) in exits {
        if dbm.is_bottom() {
            continue;
        }
        let hi = dbm.diff_upper(var_a, target_var)?;
        let lo = dbm
            .diff_upper(target_var, var_a)
            .and_then(|c| c.checked_neg())
            .unwrap_or(-SUMMARY_UNBOUNDED);
        min_lo = Some(min_lo.map_or(lo, |cur| cur.min(lo)));
        max_hi = Some(max_hi.map_or(hi, |cur| cur.max(hi)));
        seen = true;
    }
    if seen {
        Some((
            min_lo.unwrap_or(-SUMMARY_UNBOUNDED),
            max_hi.unwrap_or(SUMMARY_UNBOUNDED),
        ))
    } else {
        None
    }
}

/// Join `lo_off <= (ret - target_var) <= hi_off` across all non-bottom return paths.
fn join_ret_minus_var(exits: &[ExitReturnState], target_var: usize) -> Option<(i128, i128)> {
    let mut min_lo: Option<i128> = None;
    let mut max_hi: Option<i128> = None;
    let mut seen = false;
    for (dbm, lin, _) in exits {
        if dbm.is_bottom() {
            continue;
        }
        let lv = (*lin)?;
        // `ret - target = (lv.var - target) + lv.off`
        let hi = dbm.diff_upper(lv.var, target_var)?.checked_add(lv.off)?;
        let lo = dbm
            .diff_upper(target_var, lv.var)
            .and_then(|c| c.checked_neg())
            .and_then(|neg| neg.checked_add(lv.off));
        let lo_val = lo.unwrap_or(-SUMMARY_UNBOUNDED);
        min_lo = Some(min_lo.map_or(lo_val, |cur| cur.min(lo_val)));
        max_hi = Some(max_hi.map_or(hi, |cur| cur.max(hi)));
        seen = true;
    }
    if seen {
        Some((
            min_lo.unwrap_or(-SUMMARY_UNBOUNDED),
            max_hi.unwrap_or(SUMMARY_UNBOUNDED),
        ))
    } else {
        None
    }
}

/// Check every `requires(...)` clause of `callee_summary` at a caller call site.
/// Returns `Vec<(proved, label)>`.
pub(crate) fn check_call_requires(
    caller_state: &Dbm,
    summary: &FnSummary,
    args: &[Expr],
    caller_vmap: &FnVarMap,
) -> Vec<(bool, String)> {
    let args_have_havoc = args.len() > 1
        && args.iter().any(crate::verify_v010::expr_has_va_havoc);
    let mut out = Vec::with_capacity(summary.requires_clauses.len());
    for (req_expr, req_label) in &summary.requires_clauses {
        let ok = !args_have_havoc
            && crate::verify_forall::check_call_requires_clause_with_const_tables(
                caller_state,
                req_expr,
                &summary.formal_params,
                args,
                caller_vmap,
            );
        let lbl = req_label
            .clone()
            .unwrap_or_else(|| format!("callee `{}` requires", summary.fn_name));
        out.push((ok, lbl));
    }
    out
}

/// Instantiate a callee's proved return summary into `state` for `dst = callee(args...)`!
pub(crate) fn apply_call_return_summary(
    state: &mut Dbm,
    dv: usize,
    summary: &FnSummary,
    args: &[Expr],
    vmap: &FnVarMap,
) {
    if state.is_bottom() {
        return;
    }
    if !summary.requires_clauses.is_empty()
        && !check_call_requires(state, summary, args, vmap)
            .iter()
            .all(|(ok, _)| *ok)
    {
        state.forget(dv);
        return;
    }
    // Pre-compute argument linear terms BEFORE forgetting `dv` (in case `dst` appears in `args`!).
    // Soundness: skip relational links to `ValueArray` lengths or across havoc-containing args so
    // `idAndWipe(a.length, a)` cannot bind `result == post_clear(a.length)`!
    let skip_va_rel = args.iter().any(|a| {
        matches!(a.ty, Ty::ValueArray(_)) || crate::verify_v010::expr_has_va_havoc(a)
    });
    let mut rel_constraints: Vec<(usize, i128, i128)> = Vec::new();
    for &(pi, lo_off, hi_off) in &summary.ret_rel_params {
        if !skip_va_rel
            && let Some(arg) = args.get(pi)
            && let Some(lv) = eval_lin_expr(arg, state, vmap)
            && lv.var != dv
            && !vmap.global_va_len_vars.contains(&lv.var)
            && !vmap.param_va_len_vars.contains(&lv.var)
        {
            rel_constraints.push((lv.var, lo_off + lv.off, hi_off + lv.off));
        }
    }
    for &(pi, lo_off, hi_off) in &summary.ret_rel_lens {
        if !skip_va_rel && let Some(arg) = args.get(pi) && !matches!(arg.ty, Ty::ValueArray(_)) {
            let bref = match arg.kind {
                ExprKind::Local(l) => Some(BufRef::Local(l)),
                ExprKind::Global(g) => Some(BufRef::Global(g)),
                _ => None,
            };
            if let Some(br) = bref
                && let Some(&lvar) = vmap.len_var.get(&br)
                && lvar != dv
                && !vmap.global_va_len_vars.contains(&lvar)
                && !vmap.param_va_len_vars.contains(&lvar)
            {
                rel_constraints.push((lvar, lo_off, hi_off));
            }
        }
    }

    state.forget(dv);
    if let Some((lo, hi)) = summary.ret_bounds {
        state.add_range(dv, lo, hi);
    }
    if let Some((lo, hi)) = summary.ret_range {
        state.add_range(dv, lo, hi);
    }
    for (var, lo_off, hi_off) in rel_constraints {
        if hi_off < SUMMARY_UNBOUNDED / 2 {
            // `dv - var <= hi_off`
            state.add_diff(dv, var, hi_off);
        }
        if lo_off > -SUMMARY_UNBOUNDED / 2 {
            // `var - dv <= -lo_off`
            state.add_diff(var, dv, -lo_off);
        }
    }
}

/// Instantiate a struct-returning callee's proved per-field summary into `state` for
/// `dst_local = callee(args...)` (`LLP 0020.009 M1.2`).
pub(crate) fn apply_call_return_struct_summary(
    state: &mut Dbm,
    dst_local: LocalId,
    summary: &FnSummary,
    args: &[Expr],
    vmap: &FnVarMap,
) {
    if state.is_bottom() {
        return;
    }
    let dst_fields: Vec<(usize, usize)> = vmap
        .struct_field_var
        .iter()
        .filter_map(|(&(l, fi), &fv)| (l == dst_local).then_some((fi, fv)))
        .collect();
    if dst_fields.is_empty() {
        return;
    }
    let sid = vmap.local_struct_id.get(&dst_local).copied();
    let dst_fv_set: BTreeSet<usize> = dst_fields.iter().map(|&(_, fv)| fv).collect();

    if !summary.requires_clauses.is_empty()
        && !check_call_requires(state, summary, args, vmap)
            .iter()
            .all(|(ok, _)| *ok)
    {
        for (fi, fv) in dst_fields {
            state.forget(fv);
            if let Some(s) = sid
                && let Some(&(rlo, rhi)) = vmap.struct_field_ranges.get(&(s, fi))
            {
                state.add_range(fv, rlo, rhi);
            }
        }
        return;
    }

    let skip_va_rel = args.iter().any(|a| {
        matches!(a.ty, Ty::ValueArray(_)) || crate::verify_v010::expr_has_va_havoc(a)
    });
    // Pre-compute all relational links BEFORE forgetting any destination field var (in case `dst_local` appears in `args`).
    let mut pending_rels: Vec<(usize, usize, i128, i128)> = Vec::new();
    for &(fi, fv) in &dst_fields {
        if let Some(rels) = summary.ret_field_rel_params.get(&fi) {
            for &(pi, lo_off, hi_off) in rels {
                if !skip_va_rel
                    && let Some(arg) = args.get(pi)
                    && let Some(lv) = eval_lin_expr(arg, state, vmap)
                    && !dst_fv_set.contains(&lv.var)
                    && !vmap.global_va_len_vars.contains(&lv.var)
                    && !vmap.param_va_len_vars.contains(&lv.var)
                {
                    pending_rels.push((fv, lv.var, lo_off + lv.off, hi_off + lv.off));
                }
            }
        }
        if let Some(lrels) = summary.ret_field_rel_lens.get(&fi) {
            for &(pi, lo_off, hi_off) in lrels {
                if !skip_va_rel
                    && let Some(arg) = args.get(pi)
                    && !matches!(arg.ty, Ty::ValueArray(_))
                {
                    let bref = match arg.kind {
                        ExprKind::Local(l) => Some(BufRef::Local(l)),
                        ExprKind::Global(g) => Some(BufRef::Global(g)),
                        _ => None,
                    };
                    if let Some(br) = bref
                        && let Some(&lvar) = vmap.len_var.get(&br)
                        && !dst_fv_set.contains(&lvar)
                        && !vmap.global_va_len_vars.contains(&lvar)
                        && !vmap.param_va_len_vars.contains(&lvar)
                    {
                        pending_rels.push((fv, lvar, lo_off, hi_off));
                    }
                }
            }
        }
    }

    for &(fi, fv) in &dst_fields {
        state.forget(fv);
        if let Some(&(lo, hi)) = summary.ret_field_bounds.get(&fi) {
            state.add_range(fv, lo, hi);
        }
        if let Some(s) = sid
            && let Some(&(rlo, rhi)) = vmap.struct_field_ranges.get(&(s, fi))
        {
            state.add_range(fv, rlo, rhi);
        }
    }
    for (fv, var, lo_off, hi_off) in pending_rels {
        if hi_off < SUMMARY_UNBOUNDED / 2 {
            state.add_diff(fv, var, hi_off);
        }
        if lo_off > -SUMMARY_UNBOUNDED / 2 {
            state.add_diff(var, fv, -lo_off);
        }
    }
}

/// Prove `0 <= offset && offset + width <= buf.length` for `BinaryRead` / `BinaryWrite` in DBM!
pub(crate) fn prove_binary_access(
    state: &Dbm,
    buf: &Expr,
    offset: &Expr,
    width: u32,
    vmap: &FnVarMap,
) -> Option<String> {
    if state.is_bottom() {
        return Some("unreachable".to_owned());
    }
    let bref = match buf.kind {
        ExprKind::Local(l) => BufRef::Local(l),
        ExprKind::Global(g) => BufRef::Global(g),
        _ => return None,
    };
    let &len_v = vmap.len_var.get(&bref)?;
    let w = width as i128;
    // Lower bound: `offset >= 0`.
    let (o_lo, o_hi) = eval_interval(offset, state, vmap)?;
    if o_lo < 0 {
        return None;
    }
    // Upper bound 1: relational `offset - len <= -width` (`offset + width <= len`).
    if let Some(ol) = eval_lin_expr(offset, state, vmap)
        && let Some(d) = state.diff_upper(ol.var, len_v)
        && d + ol.off + w <= 0
    {
        return Some(format!(
            "bin-dbm:0<={}+{} && {}+{}+{w}<={}",
            vmap.names[ol.var], ol.off, vmap.names[ol.var], ol.off, vmap.names[len_v]
        ));
    }
    // Upper bound 2: constant offset against concrete buffer length lower bound.
    if let (Some(len_lo), _) = state.bounds(len_v)
        && o_hi + w <= len_lo
    {
        return Some(format!("bin-const:0<={o_lo}..{o_hi}+{w}<={len_lo}"));
    }
    None
}

/// Prove `0 <= start <= end <= buf.length` for zero-copy `.subarray(start, end)` in DBM!
pub(crate) fn prove_subarray_bounds(
    state: &Dbm,
    base: &Expr,
    start: &Expr,
    end: &Expr,
    vmap: &FnVarMap,
) -> Option<String> {
    if state.is_bottom() {
        return Some("unreachable".to_owned());
    }
    let bref = match base.kind {
        ExprKind::Local(l) => BufRef::Local(l),
        ExprKind::Global(g) => BufRef::Global(g),
        _ => return None,
    };
    let &len_v = vmap.len_var.get(&bref)?;
    let (s_lo, s_hi) = eval_interval(start, state, vmap)?;
    let (e_lo, e_hi) = eval_interval(end, state, vmap)?;
    if s_lo < 0 {
        return None;
    }
    // Check `start <= end`
    let s_le_e = s_hi <= e_lo
        || matches!(
            (eval_lin_expr(start, state, vmap), eval_lin_expr(end, state, vmap)),
            (Some(sl), Some(el)) if state.diff_upper(sl.var, el.var).is_some_and(|d| d + sl.off - el.off <= 0)
        );
    if !s_le_e {
        return None;
    }
    // Check `end <= base.length`
    let e_le_len = matches!(state.bounds(len_v).0, Some(len_lo) if e_hi <= len_lo)
        || eval_lin_expr(end, state, vmap)
            .is_some_and(|el| state.diff_upper(el.var, len_v).is_some_and(|d| d + el.off <= 0));
    if !e_le_len {
        return None;
    }
    Some(format!("subarray-dbm:0<=start<=end<={}", vmap.names[len_v]))
}

/// Bind `Len(dst) = end - start` in DBM when assigning `dst = buf.subarray(start, end)`.
pub(crate) fn apply_subarray_len(
    state: &mut Dbm,
    lv: usize,
    start: &Expr,
    end: &Expr,
    vmap: &FnVarMap,
) {
    let s_lin = eval_lin_expr(start, state, vmap);
    let e_lin = eval_lin_expr(end, state, vmap);
    if let (Some(sl), Some(el)) = (s_lin, e_lin)
        && sl.var == 0
    {
        state.assign_var_plus_const(lv, el.var, el.off - sl.off);
        state.add_range(lv, 0, I32_MAX_128);
        return;
    }
    if let Some((lo, hi)) = eval_i53_bin_range(BinOp::Sub, end, start, state, vmap) {
        state.assign_interval(lv, Some(lo.max(0)), Some(hi.min(I32_MAX_128)));
        // Also record `lv <= end` when `start >= 0`!
        if let Some(el) = e_lin
            && eval_interval(start, state, vmap).is_some_and(|(slo, _)| slo >= 0)
        {
            state.add_diff(lv, el.var, el.off);
        }
        return;
    }
    state.assign_interval(lv, Some(0), Some(I32_MAX_128));
}

/// Collect bounded integer literals from `func` to enrich DBM widening thresholds
/// (reduces widening loss on fixed codec strides/headers like `4`, `8`, `16`, `64` without slowing convergence!).
pub(crate) fn collect_fn_thresholds(func: &Function) -> Vec<i128> {
    let mut set = BTreeSet::new();
    for v in [
        I53_MIN_128,
        I32_MIN_128,
        -2,
        -1,
        0,
        1,
        2,
        4,
        8,
        16,
        64,
        I32_MAX_128,
        U32_MAX_128,
        I53_MAX_128,
    ] {
        set.insert(v);
    }
    let mut lits = BTreeSet::new();
    collect_small_lits_stmts(&func.body, &mut lits);
    for v in lits.into_iter().take(12) {
        set.insert(v);
    }
    for l in &func.locals {
        if let Some((lo, hi)) = l.range {
            set.insert(lo);
            set.insert(hi);
        }
    }
    if let Some((lo, hi)) = func.ret_range {
        set.insert(lo);
        set.insert(hi);
    }
    set.into_iter().collect()
}

fn collect_small_lits_stmts(stmts: &[Stmt], out: &mut BTreeSet<i128>) {
    for s in stmts {
        match s {
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => collect_small_lits_expr(init, out),
            Stmt::IndexAssign {
                index, value, ..
            } => {
                collect_small_lits_expr(index, out);
                collect_small_lits_expr(value, out);
            }
            Stmt::BinaryWrite { offset, value, .. }
            | Stmt::SimdStore { index: offset, value, .. }
            | Stmt::Sha256CompressBlock { src: value, offset, .. } => {
                collect_small_lits_expr(offset, out);
                collect_small_lits_expr(value, out);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_small_lits_expr(cond, out);
                collect_small_lits_stmts(then_body, out);
                collect_small_lits_stmts(else_body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_small_lits_expr(cond, out);
                collect_small_lits_stmts(body, out);
            }
            Stmt::ForCounted(cf) => {
                collect_small_lits_expr(&cf.init, out);
                collect_small_lits_expr(&cf.limit, out);
                collect_small_lits_stmts(&cf.body, out);
            }
            Stmt::Contract { cond, .. } => collect_small_lits_expr(cond, out),
            Stmt::Return { value: Some(v), .. } => collect_small_lits_expr(v, out),
            _ => {}
        }
    }
}

fn collect_small_lits_expr(e: &Expr, out: &mut BTreeSet<i128>) {
    match &e.kind {
        ExprKind::LitI32(v) if (-64..=4096).contains(v) => {
            out.insert(*v as i128);
        }
        ExprKind::LitU32(v) if *v <= 4096 => {
            out.insert(*v as i128);
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. } => {
            collect_small_lits_expr(left, out);
            collect_small_lits_expr(right, out);
        }
        ExprKind::Un { arg, .. } | ExprKind::Cast { arg, .. } => {
            collect_small_lits_expr(arg, out);
        }
        ExprKind::RangedCheck { expr, lo, hi, .. } => {
            out.insert(*lo);
            out.insert(*hi);
            collect_small_lits_expr(expr, out);
        }
        ExprKind::Clamp { val, lo, hi, .. } => {
            collect_small_lits_expr(val, out);
            collect_small_lits_expr(lo, out);
            collect_small_lits_expr(hi, out);
        }
        _ => {}
    }
}

pub(crate) use crate::verify_trap::{
    check_trap_atomic_fn, compute_fn_may_trap, compute_fn_violates_trap_atomic,
};

/// Extract leading `invariant(...)` predicates at the top of a loop body.
pub(crate) fn leading_loop_invariants(body: &[Stmt]) -> Vec<Expr> {
    let mut out = Vec::new();
    for s in body {
        match s {
            Stmt::Contract {
                kind: ContractKind::Invariant,
                cond,
                ..
            } => out.push(cond.clone()),
            Stmt::Contract {
                kind: ContractKind::Decreases,
                ..
            } => {}
            _ => break,
        }
    }
    out
}

/// Strengthen a loop-head invariant using user-written `invariant(...)` predicates!
/// Checks initiation (`entry` satisfies all user invariants) AND preservation
/// (`step(cand)` satisfies `cand`), adopting the strengthened DBM only when truly inductive.
pub(crate) fn try_strengthen_with_user_invariants<F>(
    entry: &Dbm,
    inferred: &Dbm,
    user_invs: &[Expr],
    vmap: &FnVarMap,
    step_fn: &mut F,
) -> Option<Dbm>
where
    F: FnMut(&Dbm) -> Dbm,
{
    if user_invs.is_empty() || entry.is_bottom() {
        return None;
    }
    // 1. Initiation: every user invariant must hold at loop entry!
    if !user_invs.iter().all(|c| is_cond_proved(entry, c, vmap)) {
        return None;
    }
    // 2. Refine the inferred loop invariant with all user invariants.
    let mut cand = inferred.clone();
    for c in user_invs {
        cand = refine_cond(&cand, c, true, vmap);
    }
    if cand.is_bottom() || !entry.le(&cand) {
        return None;
    }
    // 3. Preservation: one iteration from `cand` must stay inside `cand` AND preserve every user invariant!
    let post = step_fn(&cand);
    if post.le(&cand) && user_invs.iter().all(|c| is_cond_proved(&post, c, vmap)) {
        Some(cand)
    } else {
        None
    }
}

/// Prove `decreases(measure)` on a `while` loop:
/// 1. Under `body_in`, `measure >= 0`,
/// 2. After executing one body iteration from a symbolic snapshot `m0 = measure`, `measure' < m0`
///    on EVERY backedge (including `continue` edges without executing the loop suffix!).
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_while_decreases(
    body_in: &Dbm,
    cond: &Expr,
    measure: &Expr,
    body: &mut [Stmt],
    vmap: &FnVarMap,
    diags: &mut DiagBag,
    summaries: &mut [FnSummary],
) -> bool {
    let Some((m_lo, _)) = eval_interval(measure, body_in, vmap) else {
        return false;
    };
    if m_lo < 0 {
        return false;
    }
    if let ExprKind::Bin {
        op: BinOp::Sub,
        left,
        right,
    }
    | ExprKind::I53Bin {
        op: BinOp::Sub,
        left,
        right,
        ..
    } = &measure.kind
        && let (Some(la), Some(lb)) = (
            eval_lin_expr(left, body_in, vmap),
            eval_lin_expr(right, body_in, vmap),
        )
    {
        return prove_diff_measure_decreases(body_in, cond, la, lb, body, vmap, diags, summaries);
    }
    if let Some(lx) = eval_lin_expr(measure, body_in, vmap)
        && lx.var != 0
    {
        return prove_diff_measure_decreases(
            body_in,
            cond,
            lx,
            LinVal { var: 0, off: 0 },
            body,
            vmap,
            diags,
            summaries,
        );
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn prove_diff_measure_decreases(
    body_in: &Dbm,
    cond: &Expr,
    a: LinVal,
    b: LinVal,
    body: &mut [Stmt],
    vmap: &FnVarMap,
    diags: &mut DiagBag,
    summaries: &mut [FnSummary],
) -> bool {
    let orig_n = body_in.len();
    let a0 = orig_n;
    let b0 = orig_n + 1;
    let ext_n = orig_n + 2;
    let mut ext = Dbm::top(ext_n);
    for i in 0..orig_n {
        for j in 0..orig_n {
            if let Some(c) = body_in.get(i, j) {
                ext.add_diff(i, j, c);
            }
        }
    }
    ext.add_eq_offset(a0, a.var, a.off);
    ext.add_eq_offset(b0, b.var, b.off);

    let mut ext_names = vmap.names.clone();
    ext_names.push("__a0".to_owned());
    ext_names.push("__b0".to_owned());
    let ext_vmap = FnVarMap {
        local_var: vmap.local_var.clone(),
        len_var: vmap.len_var.clone(),
        old_local_var: vmap.old_local_var.clone(),
        for_lim_var: vmap.for_lim_var.clone(),
        struct_field_var: vmap.struct_field_var.clone(),
        union_tag_var: vmap.union_tag_var.clone(),
        union_field_var: vmap.union_field_var.clone(),
        struct_field_ranges: vmap.struct_field_ranges.clone(),
        global_ranges: vmap.global_ranges.clone(),
        global_va_len_vars: vmap.global_va_len_vars.clone(),
        param_va_len_vars: vmap.param_va_len_vars.clone(),
        local_struct_id: vmap.local_struct_id.clone(),
        result_var: vmap.result_var,
        result_field_vars: vmap.result_field_vars.clone(),
        elem_ranges: vmap.elem_ranges.clone(),
        global_elem_ranges: vmap.global_elem_ranges.clone(),
        names: ext_names,
        thresholds: vmap.thresholds.clone(),
    };

    let check_exit = |st: &Dbm| -> bool {
        if st.is_bottom() {
            return true;
        }
        let da = st.diff_upper(a.var, a0).map(|c| c + a.off);
        let db = st.diff_upper(b0, b.var).map(|c| c - b.off);
        matches!((da, db), (Some(xa), Some(xb)) if xa + xb <= -1)
    };

    let mut path_states = vec![ext];
    let mut backedges = Vec::new();
    for s in body.iter_mut() {
        let mut next_paths = Vec::new();
        for st in path_states {
            if st.is_bottom() {
                continue;
            }
            if let Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } = s
            {
                let st_t = refine_cond(&st, cond, true, &ext_vmap);
                let st_f = refine_cond(&st, cond, false, &ext_vmap);
                for (branch, b_st) in [(then_body, st_t), (else_body, st_f)] {
                    if b_st.is_bottom() {
                        continue;
                    }
                    let (norm, cont) = sim_step_stmts(branch, b_st, &ext_vmap, diags, summaries);
                    if !cont.is_bottom() {
                        backedges.push(cont);
                    }
                    if !norm.is_bottom() {
                        next_paths.push(norm);
                    }
                }
            } else {
                let (norm, cont) = sim_step_stmt(s, st, &ext_vmap, diags, summaries);
                if !cont.is_bottom() {
                    backedges.push(cont);
                }
                if !norm.is_bottom() {
                    next_paths.push(norm);
                }
            }
        }
        path_states = next_paths;
        if path_states.len() + backedges.len() > 24 {
            return false;
        }
    }
    backedges.extend(path_states);
    !backedges.is_empty()
        && backedges.iter().all(|be| {
            let mut after_cond = be.clone();
            crate::verify_v010::havoc_push_effects(&mut after_cond, cond, &ext_vmap);
            check_exit(&after_cond)
        })
}
