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

fn slice_pt_of(e: &Expr, mutated: &BTreeSet<LocalId>) -> Option<SlicePt> {
    match e.kind {
        ExprKind::LitI32(v) => Some(SlicePt::Const(v as i64)),
        ExprKind::LitU32(v) => Some(SlicePt::Const(v as i64)),
        ExprKind::LitI53(v) => Some(SlicePt::Const(v)),
        ExprKind::Local(l) if !mutated.contains(&l) => Some(SlicePt::Local(l)),
        _ => None,
    }
}

fn collect_mutated_and_subview_locals(
    stmts: &[Stmt],
    in_loop: bool,
    mutated: &mut BTreeSet<LocalId>,
    subview_defs: &mut BTreeSet<LocalId>,
) {
    for s in stmts {
        match s {
            Stmt::Let { local, init, .. } => {
                if in_loop {
                    mutated.insert(*local);
                } else if matches!(init.kind, ExprKind::Subarray { .. }) {
                    subview_defs.insert(*local);
                }
            }
            Stmt::Assign { local, .. } => {
                mutated.insert(*local);
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_mutated_and_subview_locals(then_body, in_loop, mutated, subview_defs);
                collect_mutated_and_subview_locals(else_body, in_loop, mutated, subview_defs);
            }
            Stmt::While { body, .. } => {
                collect_mutated_and_subview_locals(body, true, mutated, subview_defs);
            }
            Stmt::ForCounted(cf) => {
                mutated.insert(cf.iv);
                collect_mutated_and_subview_locals(&cf.body, true, mutated, subview_defs);
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    collect_mutated_and_subview_locals(&a.body, in_loop, mutated, subview_defs);
                }
                collect_mutated_and_subview_locals(default_body, in_loop, mutated, subview_defs);
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    collect_mutated_and_subview_locals(b, in_loop, mutated, subview_defs);
                }
                collect_mutated_and_subview_locals(default_body, in_loop, mutated, subview_defs);
            }
            _ => {}
        }
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Default)]
pub(crate) enum SubviewState {
    #[default]
    Whole,
    Known(Option<SlicePt>, Option<SlicePt>),
    Unknown,
}

impl SubviewState {
    fn rank(self) -> usize {
        match self {
            Self::Whole => 0,
            Self::Known(..) => 1,
            Self::Unknown => 2,
        }
    }
}

/// Sound provenance set for a buffer expression across assignments, ternaries, and views.
#[derive(Clone, Debug, Default)]
pub(crate) struct RootSet {
    pub roots: BTreeSet<BufRoot>,
    pub unknown: bool,
    pub readonly: bool,
    pub subview: SubviewState,
}

impl RootSet {
    fn single(root: BufRoot, readonly: bool) -> Self {
        let mut roots = BTreeSet::new();
        roots.insert(root);
        Self {
            roots,
            unknown: false,
            readonly,
            subview: SubviewState::Whole,
        }
    }

    fn unknown_ro(readonly: bool) -> Self {
        Self {
            roots: BTreeSet::new(),
            unknown: true,
            readonly,
            subview: SubviewState::Unknown,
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
            self.subview = SubviewState::Unknown;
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
        let (SubviewState::Known(lo1, hi1), SubviewState::Known(lo2, hi2)) =
            (self.subview, other.subview)
        else {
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
        // A mutable global `let G` may be passed into an internal function's parameter `p`,
        // whereas a readonly `const T` cannot be passed to a written parameter (rejected by IBX1040).
        let has_param_a = self.roots.iter().any(|r| matches!(r, BufRoot::Param(_)));
        let has_param_b = other.roots.iter().any(|r| matches!(r, BufRoot::Param(_)));
        let has_mglob_a = self.roots.iter().any(|r| matches!(r, BufRoot::MutGlobal(_)));
        let has_mglob_b = other.roots.iter().any(|r| matches!(r, BufRoot::MutGlobal(_)));
        if (has_param_a && has_mglob_b) || (has_param_b && has_mglob_a) {
            return true;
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
        for (&lid, rs) in &root_sets {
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
        check_out_param_reads(module, f, &root_sets, diags);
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
                        let ty_a = module.functions[ci].params.get(a).map(|p| module.functions[ci].locals[p.0 as usize].ty);
                        let ty_b = module.functions[ci].params.get(b).map(|p| module.functions[ci].locals[p.0 as usize].ty);
                        let types_compat = match (ty_a, ty_b) {
                            (Some(ta), Some(tb)) => crate::certify_scan::buffers_may_alias(ta, tb),
                            _ => true,
                        };
                        if (wa || wb) && types_compat && ra.may_alias(rb) {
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
    let mut mutated = BTreeSet::new();
    let mut subview_defs = BTreeSet::new();
    collect_mutated_and_subview_locals(&func.body, false, &mut mutated, &mut subview_defs);
    subview_defs.retain(|l| !mutated.contains(l));

    let mut roots: BTreeMap<LocalId, RootSet> = BTreeMap::new();
    for &pid in &func.params {
        let decl = &func.locals[pid.0 as usize];
        if decl.ty.is_buffer() {
            roots.insert(pid, RootSet::single(BufRoot::Param(pid), decl.is_readonly));
        }
    }
    // Iterate root collection to fixed point over loops/reassignments; fail closed to `unknown` if not converged!
    let max_iters = func.locals.len() + 2;
    let mut converged = false;
    let root_score = |m: &BTreeMap<LocalId, RootSet>| -> usize {
        m.values()
            .map(|rs| rs.roots.len() + usize::from(rs.unknown) + usize::from(rs.readonly) + rs.subview.rank())
            .sum()
    };
    for _ in 0..max_iters {
        let before = (roots.len(), root_score(&roots));
        collect_roots_stmts(module, func, &func.body, &mutated, &mut roots);
        if (roots.len(), root_score(&roots)) == before {
            converged = true;
            break;
        }
    }
    if !converged {
        for (l, rs) in roots.iter_mut() {
            if !func.locals[l.0 as usize].is_param {
                rs.unknown = true;
                rs.subview = SubviewState::Unknown;
            }
        }
    }
    let mut written_targets: Vec<(Option<LocalId>, RootSet, u32)> = Vec::new();
    let mut sctx = AliasScanCtx {
        module,
        func,
        roots: &roots,
        mutated: &mutated,
        subview_defs: &subview_defs,
        written_params,
        param_forwards,
        call_sites,
        alias_write_spans,
        wrote_global_or_unknown,
        written_targets: &mut written_targets,
    };
    sctx.scan_stmts(&func.body);
    // Reject writes to distinct locals/subviews in the same function that may alias each other!
    for a in 0..written_targets.len() {
        for b in (a + 1)..written_targets.len() {
            let (la, ref rsa, _) = written_targets[a];
            let (lb, ref rsb, spb) = written_targets[b];
            if la != lb && !rsa.readonly && !rsb.readonly && rsa.may_alias(rsb) {
                alias_write_spans.push((spb, "IBX2010"));
            }
        }
    }
    roots
}

fn expr_buf_roots(
    e: &Expr,
    func: &Function,
    roots: &BTreeMap<LocalId, RootSet>,
    mutated: &BTreeSet<LocalId>,
    module: &Module,
) -> RootSet {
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
        ExprKind::OpenSlab { bytes, .. } => expr_buf_roots(bytes, func, roots, mutated, module),
        ExprKind::StrSlice { base, .. } => expr_buf_roots(base, func, roots, mutated, module),
        ExprKind::Subarray {
            base, start, end, ..
        } => {
            let mut rs = expr_buf_roots(base, func, roots, mutated, module);
            if rs.unique_root().is_some() && rs.subview == SubviewState::Whole {
                rs.subview = SubviewState::Known(slice_pt_of(start, mutated), slice_pt_of(end, mutated));
            } else {
                rs.subview = SubviewState::Unknown;
            }
            rs
        }
        ExprKind::SlabAtField { slab, .. } => expr_buf_roots(slab, func, roots, mutated, module),
        ExprKind::Ternary {
            then_expr,
            else_expr,
            ..
        } => {
            let mut out = expr_buf_roots(then_expr, func, roots, mutated, module);
            let rhs = expr_buf_roots(else_expr, func, roots, mutated, module);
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
    mutated: &BTreeSet<LocalId>,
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
                        expr_buf_roots(init, func, roots, mutated, module)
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
                        expr_buf_roots(value, func, roots, mutated, module)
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
                collect_roots_stmts(module, func, then_body, mutated, roots);
                collect_roots_stmts(module, func, else_body, mutated, roots);
            }
            Stmt::While { body, .. } => collect_roots_stmts(module, func, body, mutated, roots),
            Stmt::ForCounted(cf) => collect_roots_stmts(module, func, &cf.body, mutated, roots),
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    collect_roots_stmts(module, func, &a.body, mutated, roots);
                }
                collect_roots_stmts(module, func, default_body, mutated, roots);
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    collect_roots_stmts(module, func, b, mutated, roots);
                }
                collect_roots_stmts(module, func, default_body, mutated, roots);
            }
            _ => {}
        }
    }
}

struct AliasScanCtx<'a> {
    module: &'a Module,
    func: &'a Function,
    roots: &'a BTreeMap<LocalId, RootSet>,
    mutated: &'a BTreeSet<LocalId>,
    subview_defs: &'a BTreeSet<LocalId>,
    written_params: &'a mut [bool],
    param_forwards: &'a mut Vec<(usize, FnId, usize)>,
    call_sites: &'a mut Vec<CallSiteArgs>,
    alias_write_spans: &'a mut Vec<(u32, &'static str)>,
    wrote_global_or_unknown: &'a mut bool,
    written_targets: &'a mut Vec<(Option<LocalId>, RootSet, u32)>,
}

impl<'a> AliasScanCtx<'a> {
    fn scan_stmts(&mut self, stmts: &[Stmt]) {
        for s in stmts {
            match s {
                Stmt::IndexAssign { buf, index, value, span, .. } => {
                    self.check_write(buf, *span);
                    self.scan_expr(buf);
                    self.scan_expr(index);
                    self.scan_expr(value);
                }
                Stmt::BinaryWrite { buf, offset, value, span, .. } => {
                    self.check_write(buf, *span);
                    self.scan_expr(buf);
                    self.scan_expr(offset);
                    self.scan_expr(value);
                }
                Stmt::Let { init, .. }
                | Stmt::Assign { value: init, .. }
                | Stmt::ExprStmt { expr: init, .. } => self.scan_expr(init),
                Stmt::If { cond, then_body, else_body, .. } => {
                    self.scan_expr(cond);
                    self.scan_stmts(then_body);
                    self.scan_stmts(else_body);
                }
                Stmt::While { cond, body, .. } => {
                    self.scan_expr(cond);
                    self.scan_stmts(body);
                }
                Stmt::ForCounted(cf) => {
                    self.scan_expr(&cf.init);
                    self.scan_expr(&cf.limit);
                    self.scan_stmts(&cf.body);
                }
                Stmt::SwitchUnion { arms, default_body, .. } => {
                    for a in arms {
                        self.scan_stmts(&a.body);
                    }
                    self.scan_stmts(default_body);
                }
                Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                    self.scan_expr(scrutinee);
                    for (_, b) in arms {
                        self.scan_stmts(b);
                    }
                    self.scan_stmts(default_body);
                }
                Stmt::Return { value: Some(v), .. } | Stmt::Fail { code: v, .. } => self.scan_expr(v),
                Stmt::Print { args, .. } => {
                    for a in args {
                        self.scan_expr(a);
                    }
                }
                Stmt::Return { value: None, .. }
                | Stmt::Break { .. }
                | Stmt::Continue { .. }
                | Stmt::Contract { .. } => {}
            }
        }
    }

    fn check_write(&mut self, buf: &Expr, span: u32) {
        let rs = expr_buf_roots(buf, self.func, self.roots, self.mutated, self.module);
        if rs.readonly {
            self.alias_write_spans.push((span, "IBX1040"));
        }
        let direct_local = match buf.kind {
            ExprKind::Local(l) => Some(l),
            _ => None,
        };
        let mut aliased = rs.unknown || rs.roots.len() > 1;
        if rs.unknown {
            *self.wrote_global_or_unknown = true;
        }
        let is_single_subview = matches!(rs.subview, SubviewState::Known(..))
            && !rs.unknown
            && rs.roots.len() == 1
            && direct_local.is_some_and(|l| self.subview_defs.contains(&l));
        for &root in &rs.roots {
            match root {
                BufRoot::Param(p) => {
                    if let Some(p_idx) = self.func.params.iter().position(|&x| x == p) {
                        self.written_params[p_idx] = true;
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
                        self.alias_write_spans.push((span, "IBX1040"));
                    }
                }
                BufRoot::MutGlobal(_) => {
                    *self.wrote_global_or_unknown = true;
                    if !matches!(buf.kind, ExprKind::Global(_)) {
                        aliased = true;
                    }
                }
            }
        }
        if aliased && !rs.readonly {
            self.alias_write_spans.push((span, "IBX2010"));
        }
        self.written_targets.push((direct_local, rs, span));
    }

    fn scan_expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Call { callee, args } => {
                let mut site_args = Vec::with_capacity(args.len());
                for (arg_idx, a) in args.iter().enumerate() {
                    let rs = expr_buf_roots(a, self.func, self.roots, self.mutated, self.module);
                    for &r in &rs.roots {
                        if let BufRoot::Param(p) = r
                            && let Some(p_idx) = self.func.params.iter().position(|&x| x == p)
                        {
                            self.param_forwards.push((p_idx, *callee, arg_idx));
                        }
                    }
                    site_args.push((rs, a.span));
                    self.scan_expr(a);
                }
                self.call_sites.push(CallSiteArgs {
                    callee: *callee,
                    span: e.span,
                    args: site_args,
                });
            }
            ExprKind::ValueArrayPush { arr, value } => {
                self.check_write(arr, e.span);
                self.scan_expr(arr);
                self.scan_expr(value);
            }
            ExprKind::ValueArrayPop { arr } | ExprKind::ValueArrayClear { arr } => {
                self.check_write(arr, e.span);
                self.scan_expr(arr);
            }
            ExprKind::Bin { left, right, .. }
            | ExprKind::IntDiv { left, right, .. }
            | ExprKind::I53Bin { left, right, .. }
            | ExprKind::IndexGet { buf: left, index: right, .. }
            | ExprKind::SlabAtField { slab: left, index: right, .. }
            | ExprKind::SlabRowRev { slab: left, index: right, .. }
            | ExprKind::BinaryRead { buf: left, offset: right, .. } => {
                self.scan_expr(left);
                self.scan_expr(right);
            }
            ExprKind::Un { arg, .. }
            | ExprKind::Cast { arg, .. }
            | ExprKind::FieldGet { base: arg, .. }
            | ExprKind::UnionTag { base: arg, .. }
            | ExprKind::UnionFieldGet { base: arg, .. }
            | ExprKind::LengthGet { buf: arg }
            | ExprKind::OpenSlab { bytes: arg, .. }
            | ExprKind::NewTypedArray { len: arg, .. }
            | ExprKind::NewValueArray { initial_cap: arg, .. }
            | ExprKind::RangedCheck { expr: arg, .. } => self.scan_expr(arg),
            ExprKind::Math { args, .. }
            | ExprKind::StrOp { args, .. }
            | ExprKind::StructLit { fields: args, .. }
            | ExprKind::UnionLit { fields: args, .. } => {
                for a in args {
                    self.scan_expr(a);
                }
            }
            ExprKind::StrSlice { base, start, end }
            | ExprKind::Subarray { base, start, end, .. }
            | ExprKind::Clamp { val: base, lo: start, hi: end, .. } => {
                self.scan_expr(base);
                self.scan_expr(start);
                self.scan_expr(end);
            }
            ExprKind::Ternary { cond, then_expr, else_expr } => {
                self.scan_expr(cond);
                self.scan_expr(then_expr);
                self.scan_expr(else_expr);
            }
            _ => {}
        }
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
        | ExprKind::Old(arg)
        | ExprKind::RangedCheck { expr: arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg } => collect_spec_calls_expr(arg, out),
        ExprKind::Clamp { val, lo, hi, .. } => {
            collect_spec_calls_expr(val, out);
            collect_spec_calls_expr(lo, out);
            collect_spec_calls_expr(hi, out);
        }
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
            Stmt::Return { value: Some(v), .. } | Stmt::Fail { code: v, .. } => {
                scan_expr_effects(module, v, has_non_bit_exact, has_impure_io_or_global);
            }
            Stmt::Return { value: None, .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Contract { .. } => {}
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
        }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::RangedCheck { expr: arg, .. } => {
            scan_expr_effects(module, arg, has_non_bit_exact, has_impure_io_or_global)
        }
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
        }
        | ExprKind::Clamp {
            val: base,
            lo: start,
            hi: end,
            ..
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

/// Static compile-time check (`IBX1044`): `Out<T>` buffers are strictly write-only; reading
/// elements or forwarding to any non-`Out<T>` callee parameter is rejected statically.
fn check_out_param_reads(
    module: &Module,
    func: &Function,
    roots: &BTreeMap<LocalId, RootSet>,
    diags: &mut DiagBag,
) {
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
    check_out_stmts(module, &func.body, &out_params, roots, diags, func);
}

fn expr_out_param_root(
    e: &Expr,
    out_params: &BTreeSet<LocalId>,
    roots: &BTreeMap<LocalId, RootSet>,
) -> Option<LocalId> {
    match &e.kind {
        ExprKind::Local(l) => {
            if out_params.contains(l) {
                return Some(*l);
            }
            if let Some(rs) = roots.get(l) {
                for r in &rs.roots {
                    if let BufRoot::Param(p) = r
                        && out_params.contains(p)
                    {
                        return Some(*p);
                    }
                }
            }
            None
        }
        ExprKind::Subarray { base, .. } | ExprKind::StrSlice { base, .. } => {
            expr_out_param_root(base, out_params, roots)
        }
        ExprKind::Ternary {
            then_expr,
            else_expr,
            ..
        } => expr_out_param_root(then_expr, out_params, roots)
            .or_else(|| expr_out_param_root(else_expr, out_params, roots)),
        _ => None,
    }
}

fn emit_out_read_error(diags: &mut DiagBag, func: &Function, p: LocalId, span: u32, detail: &str) {
    let pname = &func.locals[p.0 as usize].name;
    diags.error(
        "IBX1044",
        span,
        format!("Cannot {detail} write-only `Out<T>` parameter `{pname}`"),
        "`Out<T>` parameters are strictly write-only and may contain uninitialized caller memory.",
        format!("Write only to `{pname}` (or pass it to an `Out<T>` callee parameter), or declare `{pname}: InOut<...>` if contents are read."),
    );
}

fn check_out_expr(
    module: &Module,
    e: &Expr,
    out_params: &BTreeSet<LocalId>,
    roots: &BTreeMap<LocalId, RootSet>,
    diags: &mut DiagBag,
    func: &Function,
) {
    match &e.kind {
        ExprKind::IndexGet { buf, index, .. } | ExprKind::BinaryRead { buf, offset: index, .. } => {
            if let Some(p) = expr_out_param_root(buf, out_params, roots) {
                emit_out_read_error(diags, func, p, e.span, "read from");
            }
            check_out_expr(module, buf, out_params, roots, diags, func);
            check_out_expr(module, index, out_params, roots, diags, func);
        }
        ExprKind::OpenSlab { bytes: arg, .. } => {
            if let Some(p) = expr_out_param_root(arg, out_params, roots) {
                emit_out_read_error(diags, func, p, e.span, "read slab from");
            }
            check_out_expr(module, arg, out_params, roots, diags, func);
        }
        ExprKind::StrSlice { base, start, end } => {
            if let Some(p) = expr_out_param_root(base, out_params, roots) {
                emit_out_read_error(diags, func, p, e.span, "slice-read from");
            }
            check_out_expr(module, base, out_params, roots, diags, func);
            check_out_expr(module, start, out_params, roots, diags, func);
            check_out_expr(module, end, out_params, roots, diags, func);
        }
        ExprKind::StrOp { args, .. } => {
            for a in args {
                if let Some(p) = expr_out_param_root(a, out_params, roots) {
                    emit_out_read_error(diags, func, p, a.span, "read bytes from");
                }
                check_out_expr(module, a, out_params, roots, diags, func);
            }
        }
        ExprKind::Call { callee, args } => {
            let cf = &module.functions[callee.0 as usize];
            for (idx, a) in args.iter().enumerate() {
                if let Some(p) = expr_out_param_root(a, out_params, roots) {
                    let callee_is_out = cf
                        .params
                        .get(idx)
                        .is_some_and(|&pid| cf.locals[pid.0 as usize].param_mode == crate::types::ParamMode::Out);
                    if !callee_is_out {
                        emit_out_read_error(
                            diags,
                            func,
                            p,
                            a.span,
                            &format!("pass to non-`Out<T>` parameter of `{}` from", cf.name),
                        );
                    }
                }
                check_out_expr(module, a, out_params, roots, diags, func);
            }
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right } => {
            check_out_expr(module, left, out_params, roots, diags, func);
            check_out_expr(module, right, out_params, roots, diags, func);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray { initial_cap: arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::RangedCheck { expr: arg, .. } => {
            check_out_expr(module, arg, out_params, roots, diags, func);
        }
        ExprKind::Subarray { base, start, end, .. }
        | ExprKind::Clamp { val: base, lo: start, hi: end, .. } => {
            check_out_expr(module, base, out_params, roots, diags, func);
            check_out_expr(module, start, out_params, roots, diags, func);
            check_out_expr(module, end, out_params, roots, diags, func);
        }
        ExprKind::Ternary { cond, then_expr, else_expr } => {
            check_out_expr(module, cond, out_params, roots, diags, func);
            check_out_expr(module, then_expr, out_params, roots, diags, func);
            check_out_expr(module, else_expr, out_params, roots, diags, func);
        }
        ExprKind::Math { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            for a in args {
                check_out_expr(module, a, out_params, roots, diags, func);
            }
        }
        _ => {}
    }
}

fn check_out_stmts(
    module: &Module,
    stmts: &[Stmt],
    out_params: &BTreeSet<LocalId>,
    roots: &BTreeMap<LocalId, RootSet>,
    diags: &mut DiagBag,
    func: &Function,
) {
    for s in stmts {
        match s {
            Stmt::Contract { cond, .. } => {
                check_out_expr(module, cond, out_params, roots, diags, func);
            }
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => {
                check_out_expr(module, init, out_params, roots, diags, func);
            }
            Stmt::IndexAssign { buf, index, value, .. }
            | Stmt::BinaryWrite { buf, offset: index, value, .. } => {
                if !matches!(buf.kind, ExprKind::Local(_)) {
                    check_out_expr(module, buf, out_params, roots, diags, func);
                }
                check_out_expr(module, index, out_params, roots, diags, func);
                check_out_expr(module, value, out_params, roots, diags, func);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                check_out_expr(module, cond, out_params, roots, diags, func);
                check_out_stmts(module, then_body, out_params, roots, diags, func);
                check_out_stmts(module, else_body, out_params, roots, diags, func);
            }
            Stmt::While { cond, body, .. } => {
                check_out_expr(module, cond, out_params, roots, diags, func);
                check_out_stmts(module, body, out_params, roots, diags, func);
            }
            Stmt::ForCounted(cf) => {
                check_out_expr(module, &cf.init, out_params, roots, diags, func);
                check_out_expr(module, &cf.limit, out_params, roots, diags, func);
                check_out_stmts(module, &cf.body, out_params, roots, diags, func);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    check_out_stmts(module, &a.body, out_params, roots, diags, func);
                }
                check_out_stmts(module, default_body, out_params, roots, diags, func);
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                check_out_expr(module, scrutinee, out_params, roots, diags, func);
                for (_, b) in arms {
                    check_out_stmts(module, b, out_params, roots, diags, func);
                }
                check_out_stmts(module, default_body, out_params, roots, diags, func);
            }
            Stmt::Return { value: Some(v), .. } | Stmt::Fail { code: v, .. } => {
                check_out_expr(module, v, out_params, roots, diags, func);
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    check_out_expr(module, a, out_params, roots, diags, func);
                }
            }
            Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
}
