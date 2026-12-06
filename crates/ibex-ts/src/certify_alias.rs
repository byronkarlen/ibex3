//! Interprocedural buffer exclusivity propagation, local writable aliasing checks,
//! and transitive effect (`bit-exact`, `pure`, `no-mutable-global`) analysis (`LLP 0017.005` G6).

use std::collections::{BTreeMap, BTreeSet};

use crate::diag::DiagBag;
use crate::ir::*;
use crate::types::{FnId, Ty};

/// Origin of a buffer binding for interprocedural exclusivity propagation (`LLP 0017.005` G6).
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) enum BufRoot {
    Param(LocalId),
    Fresh(LocalId),
    ConstGlobal(GlobalId),
    MutGlobal(GlobalId),
    ConstTable,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub(crate) enum SlicePt {
    Const(i64),
    Local(LocalId),
}

fn slice_pt_of(e: &Expr) -> Option<SlicePt> {
    match e.kind {
        ExprKind::LitI32(v) => Some(SlicePt::Const(v as i64)),
        ExprKind::LitU32(v) => Some(SlicePt::Const(v as i64)),
        ExprKind::LitI53(v) => Some(SlicePt::Const(v)),
        ExprKind::Local(l) => Some(SlicePt::Local(l)),
        _ => None,
    }
}

/// Sound provenance set for a buffer expression across assignments, ternaries, and views.
#[derive(Clone, Debug, Default)]
pub(crate) struct RootSet {
    pub roots: BTreeSet<BufRoot>,
    pub unknown: bool,
    pub readonly: bool,
    pub subview: Option<(Option<SlicePt>, Option<SlicePt>)>,
}

impl RootSet {
    fn single(root: BufRoot, readonly: bool) -> Self {
        let mut roots = BTreeSet::new();
        roots.insert(root);
        Self {
            roots,
            unknown: false,
            readonly,
            subview: None,
        }
    }

    fn unknown_ro(readonly: bool) -> Self {
        Self {
            roots: BTreeSet::new(),
            unknown: true,
            readonly,
            subview: None,
        }
    }

    fn union_with(&mut self, other: &Self) {
        let was_empty = self.roots.is_empty() && !self.unknown;
        self.roots.extend(other.roots.iter().copied());
        self.unknown |= other.unknown;
        self.readonly |= other.readonly;
        if was_empty {
            self.subview = other.subview;
        } else if self.subview != other.subview {
            self.subview = None;
        }
    }

    fn unique_root(&self) -> Option<BufRoot> {
        if !self.unknown && self.roots.len() == 1 {
            self.roots.iter().next().copied()
        } else {
            None
        }
    }

    fn subviews_disjoint(&self, other: &Self) -> bool {
        let (Some((lo1, hi1)), Some((lo2, hi2))) = (self.subview, other.subview) else {
            return false;
        };
        if hi1.is_some() && hi1 == lo2 {
            return true;
        }
        if hi2.is_some() && hi2 == lo1 {
            return true;
        }
        matches!((hi1, lo2), (Some(SlicePt::Const(h)), Some(SlicePt::Const(l))) if h <= l)
            || matches!((hi2, lo1), (Some(SlicePt::Const(h)), Some(SlicePt::Const(l))) if h <= l)
    }

    fn may_alias(&self, other: &Self) -> bool {
        if self.unknown || other.unknown {
            return true;
        }
        if self.unique_root().is_some()
            && self.unique_root() == other.unique_root()
            && self.subviews_disjoint(other)
        {
            return false;
        }
        self.roots.iter().any(|r| other.roots.contains(r))
    }
}

#[derive(Clone, Debug)]
pub(crate) struct CallSiteArgs {
    pub callee: FnId,
    pub span: u32,
    pub args: Vec<(RootSet, u32)>,
}

pub(crate) struct ModuleAliasEffects {
    pub entry_exclusivity: Vec<Vec<(LocalId, LocalId)>>,
    pub guaranteed_disjoint: Vec<Vec<(LocalId, LocalId)>>,
    pub non_bit_exact: Vec<bool>,
    pub impure: Vec<bool>,
    pub fn_roots: Vec<BTreeMap<LocalId, BufRoot>>,
}

/// Compute interprocedural written-param propagation, local alias diagnostics (`IBX2010`, `IBX1040`),
/// caller-proven `guaranteed_disjoint_pairs`, and transitive `bit-exact`/`pure` properties.
pub(crate) fn analyze_module_aliasing_and_effects(
    module: &Module,
    direct_calls: &[Vec<FnId>],
    written_params: &mut [Vec<bool>],
    param_forwards: &mut [Vec<(usize, FnId, usize)>],
    diags: &mut DiagBag,
) -> ModuleAliasEffects {
    let nf = module.functions.len();
    let mut call_sites: Vec<Vec<CallSiteArgs>> = vec![Vec::new(); nf];
    let mut fn_roots: Vec<BTreeMap<LocalId, BufRoot>> = Vec::with_capacity(nf);
    let mut non_bit_exact = vec![false; nf];
    let mut impure = vec![false; nf];
    let mut spec_calls: Vec<Vec<(FnId, u32)>> = vec![Vec::new(); nf];

    for (i, f) in module.functions.iter().enumerate() {
        let mut alias_writes = Vec::new();
        let mut wrote_global_or_unknown = false;
        let root_sets = scan_fn_lineage_and_calls(
            module,
            f,
            &mut written_params[i],
            &mut param_forwards[i],
            &mut call_sites[i],
            &mut alias_writes,
            &mut wrote_global_or_unknown,
        );
        if wrote_global_or_unknown {
            impure[i] = true;
        }
        let mut uniq = BTreeMap::new();
        for (lid, rs) in root_sets {
            if let Some(r) = rs.unique_root() {
                uniq.insert(lid, r);
            }
        }
        fn_roots.push(uniq);
        for (span, code) in alias_writes {
            if code == "IBX1040" {
                diags.error(
                    "IBX1040",
                    span,
                    "Cannot mutate readonly constant table or `In<T>` buffer",
                    "Readonly buffers are placed in `.rodata` or passed as `const` pointers.",
                    "Write to a mutable `Out<T>` / `InOut<T>` parameter instead.",
                );
            } else {
                diags.error(
                    "IBX2010",
                    span,
                    "Writable local alias of buffer violates single-owner exclusivity",
                    "Creating a local alias (`const b = a; b[i] = ...`) or conditional buffer alias breaks disjoint-buffer verification.",
                    "Mutate the owning buffer parameter directly instead of aliasing it.",
                );
            }
        }
        scan_fn_direct_effects(module, &f.body, &mut non_bit_exact[i], &mut impure[i]);
        collect_spec_calls_stmts(&f.body, &mut spec_calls[i]);
        check_out_param_reads(f, &fn_roots[i], diags);
    }

    // Re-run fixed-point for `written_params`, `non_bit_exact`, and `impure`.
    for (i, wp) in written_params.iter().enumerate() {
        if wp.iter().any(|&w| w) {
            impure[i] = true;
        }
    }
    loop {
        let mut changed = false;
        for i in 0..nf {
            for &(p_idx, callee, callee_p_idx) in &param_forwards[i] {
                if callee_p_idx < written_params[callee.0 as usize].len()
                    && written_params[callee.0 as usize][callee_p_idx]
                    && !written_params[i][p_idx]
                {
                    written_params[i][p_idx] = true;
                    impure[i] = true;
                    changed = true;
                }
            }
            for &callee in &direct_calls[i] {
                let ci = callee.0 as usize;
                if non_bit_exact[ci] && !non_bit_exact[i] {
                    non_bit_exact[i] = true;
                    changed = true;
                }
                if impure[ci] && !impure[i] {
                    impure[i] = true;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Reject impure function calls inside specification contracts (`IBX1042`).
    for calls in &spec_calls {
        for &(callee, span) in calls {
            let ci = callee.0 as usize;
            if impure[ci] {
                diags.error(
                    "IBX1042",
                    span,
                    format!(
                        "Specification contract cannot call impure function `{}`",
                        module.functions[ci].name
                    ),
                    "Contract predicates (`requires`/`ensures`/`invariant`/`assert`) must be side-effect-free.",
                    "Call only pure functions (no buffer writes, mutable globals, or logging) inside contracts.",
                );
            }
        }
    }

    // Validate all call sites for readonly-to-mutating (`IBX1040`) and same-root mutating alias (`IBX2010`).
    let mut sites_by_callee: Vec<Vec<(usize, &CallSiteArgs)>> = vec![Vec::new(); nf];
    for (caller_idx, sites) in call_sites.iter().enumerate() {
        for site in sites {
            let ci = site.callee.0 as usize;
            sites_by_callee[ci].push((caller_idx, site));
            for (k, (rs, arg_span)) in site.args.iter().enumerate() {
                let callee_writes = written_params[ci].get(k).copied().unwrap_or(false);
                if callee_writes && rs.readonly {
                    diags.error(
                        "IBX1040",
                        *arg_span,
                        format!(
                            "Cannot pass readonly buffer to mutating parameter {} of `{}`",
                            k + 1,
                            module.functions[ci].name
                        ),
                        "Parameter is mutated inside the callee; passing `In<T>` / `Readonly` / `constTable` (even via a local alias) violates immutability.",
                        "Pass a writable buffer or change the parameter mode to `InOut<T>` / `Out<T>`.",
                    );
                }
            }
            // Internal (non-exported) callees rely on caller exclusivity rather than runtime entry guards.
            if !module.functions[ci].exported {
                for a in 0..site.args.len() {
                    let ra = &site.args[a].0;
                    if ra.roots.is_empty() && !ra.unknown {
                        continue;
                    }
                    let wa = written_params[ci].get(a).copied().unwrap_or(false);
                    for b in (a + 1)..site.args.len() {
                        let rb = &site.args[b].0;
                        if rb.roots.is_empty() && !rb.unknown {
                            continue;
                        }
                        let wb = written_params[ci].get(b).copied().unwrap_or(false);
                        if (wa || wb) && ra.may_alias(rb) {
                            diags.error(
                                "IBX2010",
                                site.span,
                                format!(
                                    "Aliased mutable buffer passed to `{}` (arguments {} and {} may share backing storage)",
                                    module.functions[ci].name,
                                    a + 1,
                                    b + 1
                                ),
                                "Ibex TS enforces Rust-style `&mut` exclusivity across internal call arguments (LLP 0017.005 G6).",
                                "Pass distinct non-overlapping buffers for mutating call arguments.",
                            );
                        }
                    }
                }
            }
        }
    }

    // Compute entry-checked exclusivity pairs on exported functions.
    let mut entry_exclusivity: Vec<Vec<(LocalId, LocalId)>> = vec![Vec::new(); nf];
    let mut disjoint_sets: Vec<BTreeSet<(LocalId, LocalId)>> = vec![BTreeSet::new(); nf];
    for (i, func) in module.functions.iter().enumerate() {
        if !func.exported {
            continue;
        }
        let buf_params: Vec<(usize, LocalId, Ty)> = func
            .params
            .iter()
            .enumerate()
            .filter_map(|(idx, &lid)| {
                let ty = func.locals[lid.0 as usize].ty;
                ty.is_buffer().then_some((idx, lid, ty))
            })
            .collect();
        for &(m_idx, m_lid, m_ty) in &buf_params {
            if matches!(m_ty, Ty::TypedArray(_)) && written_params[i][m_idx] {
                for &(_, o_lid, _) in &buf_params {
                    if o_lid == m_lid {
                        continue;
                    }
                    let pair = if m_lid < o_lid {
                        (m_lid, o_lid)
                    } else {
                        (o_lid, m_lid)
                    };
                    if !entry_exclusivity[i].contains(&pair) {
                        entry_exclusivity[i].push(pair);
                        disjoint_sets[i].insert(pair);
                    }
                }
            }
        }
    }

    // Monotone interprocedural propagation of caller-proven disjoint pairs to internal callees (G6).
    loop {
        let mut changed = false;
        for ci in 0..nf {
            let func = &module.functions[ci];
            if func.exported || sites_by_callee[ci].is_empty() {
                continue;
            }
            let buf_params: Vec<(usize, LocalId)> = func
                .params
                .iter()
                .enumerate()
                .filter_map(|(idx, &lid)| func.locals[lid.0 as usize].ty.is_buffer().then_some((idx, lid)))
                .collect();
            for x in 0..buf_params.len() {
                let (ia, la) = buf_params[x];
                for &(ib, lb) in buf_params.iter().skip(x + 1) {
                    let pair = if la < lb { (la, lb) } else { (lb, la) };
                    if disjoint_sets[ci].contains(&pair) {
                        continue;
                    }
                    let all_sites_disjoint = sites_by_callee[ci].iter().all(|&(caller_idx, site)| {
                        let Some((ra, _)) = site.args.get(ia) else {
                            return false;
                        };
                        let Some((rb, _)) = site.args.get(ib) else {
                            return false;
                        };
                        root_sets_disjoint_in_caller(ra, rb, &disjoint_sets[caller_idx])
                    });
                    if all_sites_disjoint {
                        disjoint_sets[ci].insert(pair);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    let guaranteed_disjoint = disjoint_sets
        .into_iter()
        .map(|s| s.into_iter().collect())
        .collect();

    ModuleAliasEffects {
        entry_exclusivity,
        guaranteed_disjoint,
        non_bit_exact,
        impure,
        fn_roots,
    }
}

/// True if two buffer roots inside `caller` are provably disjoint in host memory.
/// Note: `ConstGlobal` vs `Param` is NOT assumed disjoint because a JS host could pass a
/// view of an exported global back in; only `Fresh`, `ConstTable` literal, or caller-proven
/// disjoint `Param` pairs are guaranteed disjoint.
pub(crate) fn roots_disjoint_in_caller(
    ra: Option<BufRoot>,
    rb: Option<BufRoot>,
    caller_disjoint: &BTreeSet<(LocalId, LocalId)>,
) -> bool {
    let (Some(a), Some(b)) = (ra, rb) else {
        return false;
    };
    match (a, b) {
        (BufRoot::Param(pa), BufRoot::Param(pb)) if pa != pb => {
            let p = if pa < pb { (pa, pb) } else { (pb, pa) };
            caller_disjoint.contains(&p)
        }
        (BufRoot::Fresh(fa), BufRoot::Fresh(fb)) => fa != fb,
        (
            BufRoot::Fresh(_),
            BufRoot::Param(_) | BufRoot::ConstGlobal(_) | BufRoot::MutGlobal(_) | BufRoot::ConstTable,
        )
        | (
            BufRoot::Param(_) | BufRoot::ConstGlobal(_) | BufRoot::MutGlobal(_) | BufRoot::ConstTable,
            BufRoot::Fresh(_),
        ) => true,
        (BufRoot::ConstTable, BufRoot::Param(_) | BufRoot::MutGlobal(_))
        | (BufRoot::Param(_) | BufRoot::MutGlobal(_), BufRoot::ConstTable) => true,
        (BufRoot::ConstGlobal(ga), BufRoot::ConstGlobal(gb)) => ga != gb,
        _ => false,
    }
}

fn root_sets_disjoint_in_caller(
    ra: &RootSet,
    rb: &RootSet,
    caller_disjoint: &BTreeSet<(LocalId, LocalId)>,
) -> bool {
    if ra.unknown || rb.unknown || ra.roots.is_empty() || rb.roots.is_empty() {
        return false;
    }
    if ra.unique_root().is_some()
        && ra.unique_root() == rb.unique_root()
        && ra.subviews_disjoint(rb)
    {
        return true;
    }
    for &a in &ra.roots {
        for &b in &rb.roots {
            if !roots_disjoint_in_caller(Some(a), Some(b), caller_disjoint) {
                return false;
            }
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn scan_fn_lineage_and_calls(
    module: &Module,
    func: &Function,
    written_params: &mut [bool],
    param_forwards: &mut Vec<(usize, FnId, usize)>,
    call_sites: &mut Vec<CallSiteArgs>,
    alias_write_spans: &mut Vec<(u32, &'static str)>,
    wrote_global_or_unknown: &mut bool,
) -> BTreeMap<LocalId, RootSet> {
    let mut roots: BTreeMap<LocalId, RootSet> = BTreeMap::new();
    for &pid in &func.params {
        let decl = &func.locals[pid.0 as usize];
        if decl.ty.is_buffer() {
            roots.insert(pid, RootSet::single(BufRoot::Param(pid), decl.is_readonly));
        }
    }
    // Iterate root collection to fixed point over loops/reassignments so `let p = a; p = b;` captures `{a, b}`!
    for _ in 0..4 {
        let before = roots.len();
        let before_count: usize = roots
            .values()
            .map(|rs| rs.roots.len() + usize::from(rs.unknown) + usize::from(rs.readonly))
            .sum();
        collect_roots_stmts(module, func, &func.body, &mut roots);
        let after_count: usize = roots
            .values()
            .map(|rs| rs.roots.len() + usize::from(rs.unknown) + usize::from(rs.readonly))
            .sum();
        if roots.len() == before && after_count == before_count {
            break;
        }
    }
    scan_calls_and_writes_stmts(
        module,
        func,
        &func.body,
        &roots,
        written_params,
        param_forwards,
        call_sites,
        alias_write_spans,
        wrote_global_or_unknown,
    );
    roots
}

fn expr_buf_roots(e: &Expr, func: &Function, roots: &BTreeMap<LocalId, RootSet>, module: &Module) -> RootSet {
    if !e.ty.is_buffer() {
        return RootSet::default();
    }
    match &e.kind {
        ExprKind::Local(l) => {
            let decl_ro = func.locals[l.0 as usize].is_readonly;
            if let Some(rs) = roots.get(l) {
                let mut out = rs.clone();
                out.readonly |= decl_ro;
                out
            } else {
                RootSet::unknown_ro(decl_ro)
            }
        }
        ExprKind::Global(g) => {
            let gd = &module.globals[g.0 as usize];
            if gd.is_const {
                RootSet::single(BufRoot::ConstGlobal(*g), true)
            } else {
                RootSet::single(BufRoot::MutGlobal(*g), gd.is_readonly)
            }
        }
        ExprKind::ConstTable(_) | ExprKind::BytesLit(_) => {
            RootSet::single(BufRoot::ConstTable, true)
        }
        ExprKind::OpenSlab { bytes, .. } => expr_buf_roots(bytes, func, roots, module),
        ExprKind::StrSlice { base, .. } => expr_buf_roots(base, func, roots, module),
        ExprKind::Subarray {
            base, start, end, ..
        } => {
            let mut rs = expr_buf_roots(base, func, roots, module);
            if rs.unique_root().is_some() && rs.subview.is_none() {
                rs.subview = Some((slice_pt_of(start), slice_pt_of(end)));
            } else {
                rs.subview = Some((None, None));
            }
            rs
        }
        ExprKind::SlabAtField { slab, .. } => expr_buf_roots(slab, func, roots, module),
        ExprKind::Ternary {
            then_expr,
            else_expr,
            ..
        } => {
            let mut out = expr_buf_roots(then_expr, func, roots, module);
            let rhs = expr_buf_roots(else_expr, func, roots, module);
            out.union_with(&rhs);
            out
        }
        _ => RootSet::unknown_ro(false),
    }
}

fn collect_roots_stmts(
    module: &Module,
    func: &Function,
    stmts: &[Stmt],
    roots: &mut BTreeMap<LocalId, RootSet>,
) {
    for s in stmts {
        match s {
            Stmt::Let { local, init, .. } => {
                let decl = &func.locals[local.0 as usize];
                if decl.ty.is_buffer() {
                    let mut rs = if matches!(
                        init.kind,
                        ExprKind::NewTypedArray { .. } | ExprKind::NewValueArray { .. }
                    ) {
                        RootSet::single(BufRoot::Fresh(*local), decl.is_readonly)
                    } else if matches!(init.kind, ExprKind::ConstTable(_) | ExprKind::BytesLit(_)) {
                        RootSet::single(BufRoot::ConstTable, true)
                    } else {
                        expr_buf_roots(init, func, roots, module)
                    };
                    rs.readonly |= decl.is_readonly;
                    roots.entry(*local).or_default().union_with(&rs);
                }
            }
            Stmt::Assign { local, value, .. } => {
                let decl = &func.locals[local.0 as usize];
                if decl.ty.is_buffer() {
                    let mut rs = if matches!(
                        value.kind,
                        ExprKind::NewTypedArray { .. } | ExprKind::NewValueArray { .. }
                    ) {
                        RootSet::single(BufRoot::Fresh(*local), decl.is_readonly)
                    } else {
                        expr_buf_roots(value, func, roots, module)
                    };
                    rs.readonly |= decl.is_readonly;
                    roots.entry(*local).or_default().union_with(&rs);
                }
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_roots_stmts(module, func, then_body, roots);
                collect_roots_stmts(module, func, else_body, roots);
            }
            Stmt::While { body, .. } => collect_roots_stmts(module, func, body, roots),
            Stmt::ForCounted(cf) => collect_roots_stmts(module, func, &cf.body, roots),
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    collect_roots_stmts(module, func, &a.body, roots);
                }
                collect_roots_stmts(module, func, default_body, roots);
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    collect_roots_stmts(module, func, b, roots);
                }
                collect_roots_stmts(module, func, default_body, roots);
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_calls_and_writes_stmts(
    module: &Module,
    func: &Function,
    stmts: &[Stmt],
    roots: &BTreeMap<LocalId, RootSet>,
    written_params: &mut [bool],
    param_forwards: &mut Vec<(usize, FnId, usize)>,
    call_sites: &mut Vec<CallSiteArgs>,
    alias_write_spans: &mut Vec<(u32, &'static str)>,
    wrote_global_or_unknown: &mut bool,
) {
    for s in stmts {
        match s {
            Stmt::IndexAssign {
                buf,
                index,
                value,
                span,
                ..
            } => {
                check_buf_write_root(
                    buf,
                    *span,
                    func,
                    module,
                    roots,
                    written_params,
                    alias_write_spans,
                    wrote_global_or_unknown,
                );
                scan_calls_expr(module, func, buf, roots, param_forwards, call_sites);
                scan_calls_expr(module, func, index, roots, param_forwards, call_sites);
                scan_calls_expr(module, func, value, roots, param_forwards, call_sites);
            }
            Stmt::BinaryWrite {
                buf,
                offset,
                value,
                span,
                ..
            } => {
                check_buf_write_root(
                    buf,
                    *span,
                    func,
                    module,
                    roots,
                    written_params,
                    alias_write_spans,
                    wrote_global_or_unknown,
                );
                scan_calls_expr(module, func, buf, roots, param_forwards, call_sites);
                scan_calls_expr(module, func, offset, roots, param_forwards, call_sites);
                scan_calls_expr(module, func, value, roots, param_forwards, call_sites);
            }
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => {
                scan_calls_expr(module, func, init, roots, param_forwards, call_sites);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                scan_calls_expr(module, func, cond, roots, param_forwards, call_sites);
                scan_calls_and_writes_stmts(
                    module,
                    func,
                    then_body,
                    roots,
                    written_params,
                    param_forwards,
                    call_sites,
                    alias_write_spans,
                    wrote_global_or_unknown,
                );
                scan_calls_and_writes_stmts(
                    module,
                    func,
                    else_body,
                    roots,
                    written_params,
                    param_forwards,
                    call_sites,
                    alias_write_spans,
                    wrote_global_or_unknown,
                );
            }
            Stmt::While { cond, body, .. } => {
                scan_calls_expr(module, func, cond, roots, param_forwards, call_sites);
                scan_calls_and_writes_stmts(
                    module,
                    func,
                    body,
                    roots,
                    written_params,
                    param_forwards,
                    call_sites,
                    alias_write_spans,
                    wrote_global_or_unknown,
                );
            }
            Stmt::ForCounted(cf) => {
                scan_calls_expr(module, func, &cf.init, roots, param_forwards, call_sites);
                scan_calls_expr(module, func, &cf.limit, roots, param_forwards, call_sites);
                scan_calls_and_writes_stmts(
                    module,
                    func,
                    &cf.body,
                    roots,
                    written_params,
                    param_forwards,
                    call_sites,
                    alias_write_spans,
                    wrote_global_or_unknown,
                );
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    scan_calls_and_writes_stmts(
                        module,
                        func,
                        &a.body,
                        roots,
                        written_params,
                        param_forwards,
                        call_sites,
                        alias_write_spans,
                        wrote_global_or_unknown,
                    );
                }
                scan_calls_and_writes_stmts(
                    module,
                    func,
                    default_body,
                    roots,
                    written_params,
                    param_forwards,
                    call_sites,
                    alias_write_spans,
                    wrote_global_or_unknown,
                );
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                scan_calls_expr(module, func, scrutinee, roots, param_forwards, call_sites);
                for (_, b) in arms {
                    scan_calls_and_writes_stmts(
                        module,
                        func,
                        b,
                        roots,
                        written_params,
                        param_forwards,
                        call_sites,
                        alias_write_spans,
                        wrote_global_or_unknown,
                    );
                }
                scan_calls_and_writes_stmts(
                    module,
                    func,
                    default_body,
                    roots,
                    written_params,
                    param_forwards,
                    call_sites,
                    alias_write_spans,
                    wrote_global_or_unknown,
                );
            }
            Stmt::Return { value: Some(v), .. } => {
                scan_calls_expr(module, func, v, roots, param_forwards, call_sites);
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    scan_calls_expr(module, func, a, roots, param_forwards, call_sites);
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_buf_write_root(
    buf: &Expr,
    span: u32,
    func: &Function,
    module: &Module,
    roots: &BTreeMap<LocalId, RootSet>,
    written_params: &mut [bool],
    alias_write_spans: &mut Vec<(u32, &'static str)>,
    wrote_global_or_unknown: &mut bool,
) {
    let rs = expr_buf_roots(buf, func, roots, module);
    if rs.readonly {
        alias_write_spans.push((span, "IBX1040"));
    }
    let direct_local = match buf.kind {
        ExprKind::Local(l) => Some(l),
        _ => None,
    };
    let mut aliased = rs.unknown || rs.roots.len() > 1;
    if rs.unknown {
        *wrote_global_or_unknown = true;
    }
    let is_single_subview = rs.subview.is_some() && !rs.unknown && rs.roots.len() == 1;
    for &root in &rs.roots {
        match root {
            BufRoot::Param(p) => {
                if let Some(p_idx) = func.params.iter().position(|&x| x == p) {
                    written_params[p_idx] = true;
                }
                if direct_local != Some(p) && !is_single_subview {
                    aliased = true;
                }
            }
            BufRoot::Fresh(orig) => {
                if direct_local != Some(orig) && !is_single_subview {
                    aliased = true;
                }
            }
            BufRoot::ConstGlobal(_) | BufRoot::ConstTable => {
                if !rs.readonly {
                    alias_write_spans.push((span, "IBX1040"));
                }
            }
            BufRoot::MutGlobal(_) => {
                *wrote_global_or_unknown = true;
                if !matches!(buf.kind, ExprKind::Global(_)) {
                    aliased = true;
                }
            }
        }
    }
    if aliased && !rs.readonly {
        alias_write_spans.push((span, "IBX2010"));
    }
}

fn scan_calls_expr(
    module: &Module,
    func: &Function,
    e: &Expr,
    roots: &BTreeMap<LocalId, RootSet>,
    param_forwards: &mut Vec<(usize, FnId, usize)>,
    call_sites: &mut Vec<CallSiteArgs>,
) {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            let mut site_args = Vec::with_capacity(args.len());
            for (arg_idx, a) in args.iter().enumerate() {
                let rs = expr_buf_roots(a, func, roots, module);
                for &r in &rs.roots {
                    if let BufRoot::Param(p) = r
                        && let Some(p_idx) = func.params.iter().position(|&x| x == p)
                    {
                        param_forwards.push((p_idx, *callee, arg_idx));
                    }
                }
                site_args.push((rs, a.span));
                scan_calls_expr(module, func, a, roots, param_forwards, call_sites);
            }
            call_sites.push(CallSiteArgs {
                callee: *callee,
                span: e.span,
                args: site_args,
            });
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
        }
        | ExprKind::ValueArrayPush {
            arr: left,
            value: right,
        } => {
            scan_calls_expr(module, func, left, roots, param_forwards, call_sites);
            scan_calls_expr(module, func, right, roots, param_forwards, call_sites);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray {
            initial_cap: arg, ..
        } => scan_calls_expr(module, func, arg, roots, param_forwards, call_sites),
        ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            for a in args {
                scan_calls_expr(module, func, a, roots, param_forwards, call_sites);
            }
        }
        ExprKind::StrSlice { base, start, end }
        | ExprKind::Subarray {
            base, start, end, ..
        } => {
            scan_calls_expr(module, func, base, roots, param_forwards, call_sites);
            scan_calls_expr(module, func, start, roots, param_forwards, call_sites);
            scan_calls_expr(module, func, end, roots, param_forwards, call_sites);
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            scan_calls_expr(module, func, cond, roots, param_forwards, call_sites);
            scan_calls_expr(module, func, then_expr, roots, param_forwards, call_sites);
            scan_calls_expr(module, func, else_expr, roots, param_forwards, call_sites);
        }
        _ => {}
    }
}

fn collect_spec_calls_stmts(stmts: &[Stmt], out: &mut Vec<(FnId, u32)>) {
    for s in stmts {
        match s {
            Stmt::Contract { cond, .. } => collect_spec_calls_expr(cond, out),
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_spec_calls_stmts(then_body, out);
                collect_spec_calls_stmts(else_body, out);
            }
            Stmt::While { body, .. } => collect_spec_calls_stmts(body, out),
            Stmt::ForCounted(cf) => collect_spec_calls_stmts(&cf.body, out),
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    collect_spec_calls_stmts(&a.body, out);
                }
                collect_spec_calls_stmts(default_body, out);
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    collect_spec_calls_stmts(b, out);
                }
                collect_spec_calls_stmts(default_body, out);
            }
            _ => {}
        }
    }
}

fn collect_spec_calls_expr(e: &Expr, out: &mut Vec<(FnId, u32)>) {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            out.push((*callee, e.span));
            for a in args {
                collect_spec_calls_expr(a, out);
            }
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
            collect_spec_calls_expr(left, out);
            collect_spec_calls_expr(right, out);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::Old(arg) => collect_spec_calls_expr(arg, out),
        ExprKind::Quantifier { lo, hi, body, .. } => {
            collect_spec_calls_expr(lo, out);
            collect_spec_calls_expr(hi, out);
            collect_spec_calls_expr(body, out);
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_spec_calls_expr(cond, out);
            collect_spec_calls_expr(then_expr, out);
            collect_spec_calls_expr(else_expr, out);
        }
        ExprKind::StrSlice { base, start, end }
        | ExprKind::Subarray {
            base, start, end, ..
        } => {
            collect_spec_calls_expr(base, out);
            collect_spec_calls_expr(start, out);
            collect_spec_calls_expr(end, out);
        }
        ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            for a in args {
                collect_spec_calls_expr(a, out);
            }
        }
        _ => {}
    }
}

fn scan_fn_direct_effects(
    module: &Module,
    stmts: &[Stmt],
    has_non_bit_exact: &mut bool,
    has_impure_io_or_global: &mut bool,
) {
    for s in stmts {
        match s {
            Stmt::Print { args, .. } => {
                *has_impure_io_or_global = true;
                for a in args {
                    scan_expr_effects(module, a, has_non_bit_exact, has_impure_io_or_global);
                }
            }
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => {
                scan_expr_effects(module, init, has_non_bit_exact, has_impure_io_or_global);
            }
            Stmt::IndexAssign {
                buf, index, value, ..
            } => {
                if matches!(buf.kind, ExprKind::Global(_)) {
                    *has_impure_io_or_global = true;
                }
                scan_expr_effects(module, buf, has_non_bit_exact, has_impure_io_or_global);
                scan_expr_effects(module, index, has_non_bit_exact, has_impure_io_or_global);
                scan_expr_effects(module, value, has_non_bit_exact, has_impure_io_or_global);
            }
            Stmt::BinaryWrite {
                buf, offset, value, ..
            } => {
                if matches!(buf.kind, ExprKind::Global(_)) {
                    *has_impure_io_or_global = true;
                }
                scan_expr_effects(module, buf, has_non_bit_exact, has_impure_io_or_global);
                scan_expr_effects(module, offset, has_non_bit_exact, has_impure_io_or_global);
                scan_expr_effects(module, value, has_non_bit_exact, has_impure_io_or_global);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                scan_expr_effects(module, cond, has_non_bit_exact, has_impure_io_or_global);
                scan_fn_direct_effects(module, then_body, has_non_bit_exact, has_impure_io_or_global);
                scan_fn_direct_effects(module, else_body, has_non_bit_exact, has_impure_io_or_global);
            }
            Stmt::While { cond, body, .. } => {
                scan_expr_effects(module, cond, has_non_bit_exact, has_impure_io_or_global);
                scan_fn_direct_effects(module, body, has_non_bit_exact, has_impure_io_or_global);
            }
            Stmt::ForCounted(cf) => {
                scan_expr_effects(module, &cf.init, has_non_bit_exact, has_impure_io_or_global);
                scan_expr_effects(module, &cf.limit, has_non_bit_exact, has_impure_io_or_global);
                scan_fn_direct_effects(module, &cf.body, has_non_bit_exact, has_impure_io_or_global);
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    scan_fn_direct_effects(module, &a.body, has_non_bit_exact, has_impure_io_or_global);
                }
                scan_fn_direct_effects(module, default_body, has_non_bit_exact, has_impure_io_or_global);
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                scan_expr_effects(module, scrutinee, has_non_bit_exact, has_impure_io_or_global);
                for (_, b) in arms {
                    scan_fn_direct_effects(module, b, has_non_bit_exact, has_impure_io_or_global);
                }
                scan_fn_direct_effects(module, default_body, has_non_bit_exact, has_impure_io_or_global);
            }
            Stmt::Return { value: Some(v), .. } => {
                scan_expr_effects(module, v, has_non_bit_exact, has_impure_io_or_global);
            }
            _ => {}
        }
    }
}

fn scan_expr_effects(
    module: &Module,
    e: &Expr,
    has_non_bit_exact: &mut bool,
    has_impure_io_or_global: &mut bool,
) {
    match &e.kind {
        ExprKind::Global(g) => {
            if !module.globals[g.0 as usize].is_const {
                *has_impure_io_or_global = true;
            }
        }
        ExprKind::Math { op, args } => {
            if matches!(
                op,
                MathOp::Sin | MathOp::Cos | MathOp::Tan | MathOp::Exp | MathOp::Log | MathOp::Pow
            ) {
                *has_non_bit_exact = true;
            }
            for a in args {
                scan_expr_effects(module, a, has_non_bit_exact, has_impure_io_or_global);
            }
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
        }
        | ExprKind::ValueArrayPush {
            arr: left,
            value: right,
        } => {
            scan_expr_effects(module, left, has_non_bit_exact, has_impure_io_or_global);
            scan_expr_effects(module, right, has_non_bit_exact, has_impure_io_or_global);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray {
            initial_cap: arg, ..
        } => scan_expr_effects(module, arg, has_non_bit_exact, has_impure_io_or_global),
        ExprKind::Call { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            for a in args {
                scan_expr_effects(module, a, has_non_bit_exact, has_impure_io_or_global);
            }
        }
        ExprKind::StrSlice { base, start, end }
        | ExprKind::Subarray {
            base, start, end, ..
        } => {
            scan_expr_effects(module, base, has_non_bit_exact, has_impure_io_or_global);
            scan_expr_effects(module, start, has_non_bit_exact, has_impure_io_or_global);
            scan_expr_effects(module, end, has_non_bit_exact, has_impure_io_or_global);
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            scan_expr_effects(module, cond, has_non_bit_exact, has_impure_io_or_global);
            scan_expr_effects(module, then_expr, has_non_bit_exact, has_impure_io_or_global);
            scan_expr_effects(module, else_expr, has_non_bit_exact, has_impure_io_or_global);
        }
        _ => {}
    }
}

/// Static compile-time check (`IBX1044`): `Out<T>` buffers are write-before-read; reading elements
/// from an `Out<T>` parameter before any write to that parameter can observe uninitialized memory.
fn check_out_param_reads(func: &Function, roots: &BTreeMap<LocalId, BufRoot>, diags: &mut DiagBag) {
    let mut out_params: BTreeSet<LocalId> = BTreeSet::new();
    for &pid in &func.params {
        let decl = &func.locals[pid.0 as usize];
        if decl.ty.is_buffer() && decl.param_mode == crate::types::ParamMode::Out {
            out_params.insert(pid);
        }
    }
    if out_params.is_empty() {
        return;
    }
    let mut written: BTreeSet<LocalId> = BTreeSet::new();
    check_out_stmts(&func.body, &out_params, roots, &mut written, diags, func);
}

fn buf_out_param_root(
    e: &Expr,
    out_params: &BTreeSet<LocalId>,
    roots: &BTreeMap<LocalId, BufRoot>,
) -> Option<LocalId> {
    if let ExprKind::Local(l) = e.kind {
        if out_params.contains(&l) {
            return Some(l);
        }
        if let Some(BufRoot::Param(p)) = roots.get(&l)
            && out_params.contains(p)
        {
            return Some(*p);
        }
    }
    None
}

fn check_out_expr(
    e: &Expr,
    out_params: &BTreeSet<LocalId>,
    roots: &BTreeMap<LocalId, BufRoot>,
    written: &BTreeSet<LocalId>,
    diags: &mut DiagBag,
    func: &Function,
) {
    match &e.kind {
        ExprKind::IndexGet { buf, index, .. } | ExprKind::BinaryRead { buf, offset: index, .. } => {
            if let Some(p) = buf_out_param_root(buf, out_params, roots)
                && !written.contains(&p)
            {
                let pname = &func.locals[p.0 as usize].name;
                diags.error(
                    "IBX1044",
                    e.span,
                    format!("Cannot read from write-only `Out<T>` parameter `{pname}` before writing to it"),
                    "`Out<T>` parameters may contain uninitialized caller memory on entry.",
                    format!("Write to `{pname}` before reading it, or declare `{pname}: InOut<...>` if pre-existing contents are read."),
                );
            }
            check_out_expr(buf, out_params, roots, written, diags, func);
            check_out_expr(index, out_params, roots, written, diags, func);
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right } => {
            check_out_expr(left, out_params, roots, written, diags, func);
            check_out_expr(right, out_params, roots, written, diags, func);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray { initial_cap: arg, .. } => {
            check_out_expr(arg, out_params, roots, written, diags, func);
        }
        ExprKind::StrSlice { base, start, end }
        | ExprKind::Subarray {
            base, start, end, ..
        } => {
            check_out_expr(base, out_params, roots, written, diags, func);
            check_out_expr(start, out_params, roots, written, diags, func);
            check_out_expr(end, out_params, roots, written, diags, func);
        }
        ExprKind::Ternary { cond, then_expr, else_expr } => {
            check_out_expr(cond, out_params, roots, written, diags, func);
            check_out_expr(then_expr, out_params, roots, written, diags, func);
            check_out_expr(else_expr, out_params, roots, written, diags, func);
        }
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            for a in args {
                check_out_expr(a, out_params, roots, written, diags, func);
            }
        }
        _ => {}
    }
}

fn check_out_stmts(
    stmts: &[Stmt],
    out_params: &BTreeSet<LocalId>,
    roots: &BTreeMap<LocalId, BufRoot>,
    written: &mut BTreeSet<LocalId>,
    diags: &mut DiagBag,
    func: &Function,
) {
    for s in stmts {
        match s {
            Stmt::Contract { .. } => {}
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => {
                check_out_expr(init, out_params, roots, written, diags, func);
            }
            Stmt::IndexAssign { buf, index, value, .. }
            | Stmt::BinaryWrite { buf, offset: index, value, .. } => {
                check_out_expr(index, out_params, roots, written, diags, func);
                check_out_expr(value, out_params, roots, written, diags, func);
                if let Some(p) = buf_out_param_root(buf, out_params, roots) {
                    written.insert(p);
                }
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                check_out_expr(cond, out_params, roots, written, diags, func);
                let mut wt = written.clone();
                let mut we = written.clone();
                check_out_stmts(then_body, out_params, roots, &mut wt, diags, func);
                check_out_stmts(else_body, out_params, roots, &mut we, diags, func);
                *written = wt.intersection(&we).copied().collect();
            }
            Stmt::While { cond, body, .. } => {
                check_out_expr(cond, out_params, roots, written, diags, func);
                let mut wb = written.clone();
                check_out_stmts(body, out_params, roots, &mut wb, diags, func);
            }
            Stmt::ForCounted(cf) => {
                check_out_expr(&cf.init, out_params, roots, written, diags, func);
                check_out_expr(&cf.limit, out_params, roots, written, diags, func);
                let mut wb = written.clone();
                check_out_stmts(&cf.body, out_params, roots, &mut wb, diags, func);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    let mut wb = written.clone();
                    check_out_stmts(&a.body, out_params, roots, &mut wb, diags, func);
                }
                let mut wd = written.clone();
                check_out_stmts(default_body, out_params, roots, &mut wd, diags, func);
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                check_out_expr(scrutinee, out_params, roots, written, diags, func);
                for (_, b) in arms {
                    let mut wb = written.clone();
                    check_out_stmts(b, out_params, roots, &mut wb, diags, func);
                }
                let mut wd = written.clone();
                check_out_stmts(default_body, out_params, roots, &mut wd, diags, func);
            }
            Stmt::Return { value: Some(v), .. } => {
                check_out_expr(v, out_params, roots, written, diags, func);
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    check_out_expr(a, out_params, roots, written, diags, func);
                }
            }
            _ => {}
        }
    }
}
