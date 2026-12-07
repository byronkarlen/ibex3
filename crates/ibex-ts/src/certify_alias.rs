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

    fn may_alias_with(&self, other: &Self, param_may_alias_mglob: bool) -> bool {
        if self.unknown || other.unknown {
            return true;
        }
        if self.unique_root().is_some()
            && self.unique_root() == other.unique_root()
            && self.subviews_disjoint(other)
        {
            return false;
        }
        // A mutable global `let G` may alias a parameter `p` when the function can receive a
        // mutable global in its parameters (directly, transitively, or as an uncalled helper).
        if param_may_alias_mglob {
            let has_param_a = self.roots.iter().any(|r| matches!(r, BufRoot::Param(_)));
            let has_param_b = other.roots.iter().any(|r| matches!(r, BufRoot::Param(_)));
            let has_mglob_a = self.roots.iter().any(|r| matches!(r, BufRoot::MutGlobal(_)));
            let has_mglob_b = other.roots.iter().any(|r| matches!(r, BufRoot::MutGlobal(_)));
            if (has_param_a && has_mglob_b) || (has_param_b && has_mglob_a) {
                return true;
            }
        }
        self.roots.iter().any(|r| other.roots.contains(r))
    }
}

fn global_init_roots(e: &Expr, gd: &GlobalDecl, prev: &[RootSet]) -> RootSet {
    let decl_ro = gd.is_const || gd.is_readonly;
    match &e.kind {
        ExprKind::ConstTable(_) | ExprKind::BytesLit(_) => {
            RootSet::single(if gd.is_const { BufRoot::ConstGlobal(gd.id) } else { BufRoot::ConstTable }, true)
        }
        ExprKind::NewTypedArray { .. } | ExprKind::NewValueArray { .. } => RootSet::single(
            if gd.is_const { BufRoot::ConstGlobal(gd.id) } else { BufRoot::MutGlobal(gd.id) },
            decl_ro,
        ),
        ExprKind::Global(g) => {
            let mut rs = prev
                .get(g.0 as usize)
                .cloned()
                .unwrap_or_else(|| RootSet::unknown_ro(decl_ro));
            rs.readonly |= decl_ro;
            rs
        }
        ExprKind::Subarray { base, start, end, .. } => {
            let mut rs = global_init_roots(base, gd, prev);
            if rs.unique_root().is_some() && rs.subview == SubviewState::Whole {
                let empty = BTreeSet::new();
                rs.subview = SubviewState::Known(slice_pt_of(start, &empty), slice_pt_of(end, &empty));
            } else {
                rs.subview = SubviewState::Unknown;
            }
            rs.readonly |= decl_ro;
            rs
        }
        ExprKind::OpenSlab { bytes: base, .. }
        | ExprKind::StrSlice { base, .. }
        | ExprKind::SlabAtField { slab: base, .. } => {
            let mut rs = global_init_roots(base, gd, prev);
            rs.readonly |= decl_ro;
            rs
        }
        ExprKind::Ternary { then_expr, else_expr, .. } => {
            let mut out = global_init_roots(then_expr, gd, prev);
            let rhs = global_init_roots(else_expr, gd, prev);
            out.union_with(&rhs);
            out.readonly |= decl_ro;
            out
        }
        _ => RootSet::unknown_ro(decl_ro),
    }
}

fn compute_global_roots(module: &Module) -> Vec<RootSet> {
    let mut out = Vec::with_capacity(module.globals.len());
    for gd in &module.globals {
        let rs = if gd.ty.is_buffer() {
            global_init_roots(&gd.init, gd, &out)
        } else {
            RootSet::default()
        };
        out.push(rs);
    }
    out
}

type WrittenTarget = (Option<BufRef>, Ty, RootSet, u32);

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
    pub wrote_global: Vec<bool>,
    pub fn_roots: Vec<BTreeMap<LocalId, BufRoot>>,
    pub global_roots: Vec<Option<BufRoot>>,
    pub unproved_export_alias_spans: Vec<BTreeSet<u32>>,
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
    let global_root_sets = compute_global_roots(module);
    let mut call_sites: Vec<Vec<CallSiteArgs>> = vec![Vec::new(); nf];
    let mut fn_roots: Vec<BTreeMap<LocalId, BufRoot>> = Vec::with_capacity(nf);
    let mut fn_written_targets: Vec<Vec<WrittenTarget>> = Vec::with_capacity(nf);
    let mut non_bit_exact = vec![false; nf];
    let mut impure = vec![false; nf];
    let mut wrote_global = vec![false; nf];
    let mut written_mglobals: Vec<BTreeSet<GlobalId>> = vec![BTreeSet::new(); nf];
    let mut spec_calls: Vec<Vec<(FnId, u32)>> = vec![Vec::new(); nf];

    for (i, f) in module.functions.iter().enumerate() {
        let mut alias_writes = Vec::new();
        let mut wrote_global_or_unknown = false;
        let mut written_targets = Vec::new();
        let root_sets = scan_fn_lineage_and_calls(
            f,
            &global_root_sets,
            &mut written_params[i],
            &mut param_forwards[i],
            &mut call_sites[i],
            &mut alias_writes,
            &mut wrote_global_or_unknown,
            &mut written_mglobals[i],
            &mut written_targets,
        );
        if wrote_global_or_unknown {
            impure[i] = true;
            wrote_global[i] = true;
        }
        fn_written_targets.push(written_targets);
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
        crate::certify_scan::check_out_param_reads(module, f, &root_sets, diags);
    }

    // Re-run fixed-point for `written_params`, `non_bit_exact`, `impure`, `wrote_global`, and `written_mglobals`.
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
                if wrote_global[ci] && !wrote_global[i] {
                    wrote_global[i] = true;
                    changed = true;
                }
                let cmg: Vec<GlobalId> = written_mglobals[ci].iter().copied().collect();
                for g in cmg {
                    if written_mglobals[i].insert(g) {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Collect incoming call sites and compute which functions can receive a mutable global via params.
    let mut sites_by_callee: Vec<Vec<(usize, &CallSiteArgs)>> = vec![Vec::new(); nf];
    for (caller_idx, sites) in call_sites.iter().enumerate() {
        for site in sites {
            sites_by_callee[site.callee.0 as usize].push((caller_idx, site));
        }
    }
    let mut may_recv_mglob: Vec<bool> = (0..nf)
        .map(|i| !module.functions[i].exported && sites_by_callee[i].is_empty())
        .collect();
    loop {
        let mut changed = false;
        for (caller_idx, sites) in call_sites.iter().enumerate() {
            for site in sites {
                let ci = site.callee.0 as usize;
                if may_recv_mglob[ci] {
                    continue;
                }
                let passes_mglob = site.args.iter().any(|(rs, _)| {
                    rs.unknown
                        || rs.roots.iter().any(|r| match r {
                            BufRoot::MutGlobal(_) => true,
                            BufRoot::Param(_) => may_recv_mglob[caller_idx],
                            _ => false,
                        })
                });
                if passes_mglob {
                    may_recv_mglob[ci] = true;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Reject writes to distinct bindings/subviews in the same function that may alias each other.
    for (i, targets) in fn_written_targets.iter().enumerate() {
        for a in 0..targets.len() {
            for b in (a + 1)..targets.len() {
                let (la, ta, ref rsa, _) = targets[a];
                let (lb, tb, ref rsb, spb) = targets[b];
                if la != lb
                    && !rsa.readonly
                    && !rsb.readonly
                    && crate::certify_scan::buffers_may_alias(ta, tb)
                    && rsa.may_alias_with(rsb, may_recv_mglob[i])
                {
                    diags.error(
                        "IBX2010",
                        spb,
                        "Writable local alias of buffer violates single-owner exclusivity",
                        "Two distinct buffer bindings mutated in the same function may share backing storage.",
                        "Mutate a single owning buffer binding or disjoint non-overlapping subarrays.",
                    );
                }
            }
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
    for (caller_idx, sites) in call_sites.iter().enumerate() {
        for site in sites {
            let ci = site.callee.0 as usize;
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
                    let ty_a = module.functions[ci].params.get(a).map(|p| module.functions[ci].locals[p.0 as usize].ty);
                    // Passing a mutable global to a mutating parameter of a callee that also writes that global aliases!
                    let aliases_written_mglob = wa
                        && !written_mglobals[ci].is_empty()
                        && (ra.unknown
                            || ra.roots.iter().any(|r| {
                                matches!(r, BufRoot::MutGlobal(g) if written_mglobals[ci].contains(g)
                                    && ty_a.is_none_or(|ta| crate::certify_scan::buffers_may_alias(ta, module.globals[g.0 as usize].ty)))
                            }));
                    if aliases_written_mglob {
                        diags.error(
                            "IBX2010",
                            site.span,
                            format!(
                                "Aliased mutable global passed to `{}` (argument {} aliases a global mutated by the callee)",
                                module.functions[ci].name,
                                a + 1
                            ),
                            "Passing a mutable global buffer into a callee that also mutates it directly violates `&mut` exclusivity.",
                            "Mutate the global directly or pass a disjoint buffer instead.",
                        );
                    }
                    for b in (a + 1)..site.args.len() {
                        let rb = &site.args[b].0;
                        if rb.roots.is_empty() && !rb.unknown {
                            continue;
                        }
                        let wb = written_params[ci].get(b).copied().unwrap_or(false);
                        let ty_b = module.functions[ci].params.get(b).map(|p| module.functions[ci].locals[p.0 as usize].ty);
                        let types_compat = match (ty_a, ty_b) {
                            (Some(ta), Some(tb)) => crate::certify_scan::buffers_may_alias(ta, tb),
                            _ => true,
                        };
                        if (wa || wb) && types_compat && ra.may_alias_with(rb, may_recv_mglob[caller_idx]) {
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

    // Record call sites to exported callees whose runtime `entry_exclusivity_pairs` cannot be
    // proven disjoint from caller roots (may trap with `IBX_TRAP_ALIAS` -> fails `no-trap`/`trap-atomic`).
    let mut unproved_export_alias_spans: Vec<BTreeSet<u32>> = vec![BTreeSet::new(); nf];
    for (caller_idx, sites) in call_sites.iter().enumerate() {
        for site in sites {
            let ci = site.callee.0 as usize;
            if entry_exclusivity[ci].is_empty() {
                continue;
            }
            let callee_fn = &module.functions[ci];
            let may_trap_alias = entry_exclusivity[ci].iter().any(|&(pa, pb)| {
                let ia = callee_fn.params.iter().position(|&p| p == pa);
                let ib = callee_fn.params.iter().position(|&p| p == pb);
                match (ia.and_then(|k| site.args.get(k)), ib.and_then(|k| site.args.get(k))) {
                    (Some((ra, _)), Some((rb, _))) => {
                        !root_sets_disjoint_in_caller(ra, rb, &disjoint_sets[caller_idx])
                    }
                    _ => true,
                }
            });
            if may_trap_alias {
                unproved_export_alias_spans[caller_idx].insert(site.span);
            }
        }
    }

    let guaranteed_disjoint = disjoint_sets
        .into_iter()
        .map(|s| s.into_iter().collect())
        .collect();
    let global_roots = global_root_sets.iter().map(RootSet::unique_root).collect();

    ModuleAliasEffects {
        entry_exclusivity,
        guaranteed_disjoint,
        non_bit_exact,
        impure,
        wrote_global,
        fn_roots,
        global_roots,
        unproved_export_alias_spans,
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
    func: &Function,
    global_roots: &[RootSet],
    written_params: &mut [bool],
    param_forwards: &mut Vec<(usize, FnId, usize)>,
    call_sites: &mut Vec<CallSiteArgs>,
    alias_write_spans: &mut Vec<(u32, &'static str)>,
    wrote_global_or_unknown: &mut bool,
    written_mglobals: &mut BTreeSet<GlobalId>,
    written_targets: &mut Vec<WrittenTarget>,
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
        collect_roots_stmts(func, global_roots, &func.body, &mutated, &mut roots);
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
    let mut sctx = AliasScanCtx {
        func,
        global_roots,
        roots: &roots,
        mutated: &mutated,
        subview_defs: &subview_defs,
        written_params,
        param_forwards,
        call_sites,
        alias_write_spans,
        wrote_global_or_unknown,
        written_mglobals,
        written_targets,
    };
    sctx.scan_stmts(&func.body);
    roots
}

fn expr_buf_roots(
    e: &Expr,
    func: &Function,
    global_roots: &[RootSet],
    roots: &BTreeMap<LocalId, RootSet>,
    mutated: &BTreeSet<LocalId>,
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
        ExprKind::Global(g) => global_roots
            .get(g.0 as usize)
            .cloned()
            .unwrap_or_else(|| RootSet::unknown_ro(true)),
        ExprKind::ConstTable(_) | ExprKind::BytesLit(_) => {
            RootSet::single(BufRoot::ConstTable, true)
        }
        ExprKind::OpenSlab { bytes, .. } => expr_buf_roots(bytes, func, global_roots, roots, mutated),
        ExprKind::StrSlice { base, .. } => expr_buf_roots(base, func, global_roots, roots, mutated),
        ExprKind::Subarray {
            base, start, end, ..
        } => {
            let mut rs = expr_buf_roots(base, func, global_roots, roots, mutated);
            if rs.unique_root().is_some() && rs.subview == SubviewState::Whole {
                rs.subview = SubviewState::Known(slice_pt_of(start, mutated), slice_pt_of(end, mutated));
            } else {
                rs.subview = SubviewState::Unknown;
            }
            rs
        }
        ExprKind::SlabAtField { slab, .. } => expr_buf_roots(slab, func, global_roots, roots, mutated),
        ExprKind::Ternary {
            then_expr,
            else_expr,
            ..
        } => {
            let mut out = expr_buf_roots(then_expr, func, global_roots, roots, mutated);
            let rhs = expr_buf_roots(else_expr, func, global_roots, roots, mutated);
            out.union_with(&rhs);
            out
        }
        _ => RootSet::unknown_ro(false),
    }
}

fn collect_roots_stmts(
    func: &Function,
    global_roots: &[RootSet],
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
                        expr_buf_roots(init, func, global_roots, roots, mutated)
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
                        expr_buf_roots(value, func, global_roots, roots, mutated)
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
                collect_roots_stmts(func, global_roots, then_body, mutated, roots);
                collect_roots_stmts(func, global_roots, else_body, mutated, roots);
            }
            Stmt::While { body, .. } => collect_roots_stmts(func, global_roots, body, mutated, roots),
            Stmt::ForCounted(cf) => collect_roots_stmts(func, global_roots, &cf.body, mutated, roots),
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    collect_roots_stmts(func, global_roots, &a.body, mutated, roots);
                }
                collect_roots_stmts(func, global_roots, default_body, mutated, roots);
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    collect_roots_stmts(func, global_roots, b, mutated, roots);
                }
                collect_roots_stmts(func, global_roots, default_body, mutated, roots);
            }
            _ => {}
        }
    }
}

struct AliasScanCtx<'a> {
    func: &'a Function,
    global_roots: &'a [RootSet],
    roots: &'a BTreeMap<LocalId, RootSet>,
    mutated: &'a BTreeSet<LocalId>,
    subview_defs: &'a BTreeSet<LocalId>,
    written_params: &'a mut [bool],
    param_forwards: &'a mut Vec<(usize, FnId, usize)>,
    call_sites: &'a mut Vec<CallSiteArgs>,
    alias_write_spans: &'a mut Vec<(u32, &'static str)>,
    wrote_global_or_unknown: &'a mut bool,
    written_mglobals: &'a mut BTreeSet<GlobalId>,
    written_targets: &'a mut Vec<WrittenTarget>,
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
        let rs = expr_buf_roots(buf, self.func, self.global_roots, self.roots, self.mutated);
        if rs.readonly {
            self.alias_write_spans.push((span, "IBX1040"));
        }
        let direct_local = match buf.kind {
            ExprKind::Local(l) => Some(l),
            _ => None,
        };
        let direct_ref = match buf.kind {
            ExprKind::Local(l) => Some(BufRef::Local(l)),
            ExprKind::Global(g) => Some(BufRef::Global(g)),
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
                BufRoot::MutGlobal(g) => {
                    *self.wrote_global_or_unknown = true;
                    self.written_mglobals.insert(g);
                    if !matches!(buf.kind, ExprKind::Global(bg) if bg == g) {
                        aliased = true;
                    }
                }
            }
        }
        if aliased && !rs.readonly {
            self.alias_write_spans.push((span, "IBX2010"));
        }
        self.written_targets.push((direct_ref, buf.ty, rs, span));
    }

    fn scan_expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Call { callee, args } => {
                let mut site_args = Vec::with_capacity(args.len());
                for (arg_idx, a) in args.iter().enumerate() {
                    let rs = expr_buf_roots(a, self.func, self.global_roots, self.roots, self.mutated);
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
