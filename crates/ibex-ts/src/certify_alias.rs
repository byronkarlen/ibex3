//! Interprocedural buffer exclusivity propagation, local writable aliasing checks,
//! and transitive effect (`bit-exact`, `pure`, `no-mutable-global`) analysis (`LLP 0020.005` G6).

use std::collections::{BTreeMap, BTreeSet};

use crate::diag::DiagBag;
use crate::ir::*;
use crate::certify_effects::{AliasScanCtx, collect_spec_calls_stmts};
use crate::types::{FnId, Ty};

/// Owning parent root of a straight-line typed `BumpArena` slice (`LLP 0020.021 §3.3`).
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) enum ArenaParent {
    Param(LocalId),
    Fresh(LocalId),
}

impl ArenaParent {
    pub(crate) const fn as_root(self) -> BufRoot {
        match self {
            Self::Param(p) => BufRoot::Param(p),
            Self::Fresh(f) => BufRoot::Fresh(f),
        }
    }
}

/// Origin of a buffer binding for interprocedural exclusivity propagation (`LLP 0020.005` G6).
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) enum BufRoot {
    Param(LocalId),
    Fresh(LocalId),
    ConstGlobal(GlobalId),
    MutGlobal(GlobalId),
    ConstTable,
    /// Straight-line slice carved from a typed `BumpArena` (disjoint across distinct `site`s
    /// on the same `parent`, inheriting `parent`'s exclusivity against all other buffers).
    ArenaSlice {
        parent: ArenaParent,
        slice_lid: LocalId,
        site: u32,
    },
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub(crate) enum SlicePt {
    Const(i64),
    Local(LocalId),
}

pub(crate) fn slice_pt_of(e: &Expr, mutated: &BTreeSet<LocalId>) -> Option<SlicePt> {
    match e.kind {
        ExprKind::LitI32(v) => Some(SlicePt::Const(v as i64)),
        ExprKind::LitU32(v) => Some(SlicePt::Const(v as i64)),
        ExprKind::LitI53(v) => Some(SlicePt::Const(v)),
        ExprKind::Local(l) if !mutated.contains(&l) => Some(SlicePt::Local(l)),
        _ => None,
    }
}

pub(crate) fn collect_mutated_and_subview_locals(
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
    pub(crate) fn single(root: BufRoot, readonly: bool) -> Self {
        let mut roots = BTreeSet::new();
        roots.insert(root);
        Self {
            roots,
            unknown: false,
            readonly,
            subview: SubviewState::Whole,
        }
    }

    pub(crate) fn unknown_ro(readonly: bool) -> Self {
        Self {
            roots: BTreeSet::new(),
            unknown: true,
            readonly,
            subview: SubviewState::Unknown,
        }
    }

    pub(crate) fn union_with(&mut self, other: &Self) {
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

    pub(crate) fn unique_root(&self) -> Option<BufRoot> {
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

    pub(crate) fn may_alias_with(&self, other: &Self, param_may_alias_mglob: bool) -> bool {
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
            let has_param_a = self.roots.iter().any(|r| {
                matches!(r, BufRoot::Param(_) | BufRoot::ArenaSlice { parent: ArenaParent::Param(_), .. })
            });
            let has_param_b = other.roots.iter().any(|r| {
                matches!(r, BufRoot::Param(_) | BufRoot::ArenaSlice { parent: ArenaParent::Param(_), .. })
            });
            let has_mglob_a = self.roots.iter().any(|r| matches!(r, BufRoot::MutGlobal(_)));
            let has_mglob_b = other.roots.iter().any(|r| matches!(r, BufRoot::MutGlobal(_)));
            if (has_param_a && has_mglob_b) || (has_param_b && has_mglob_a) {
                return true;
            }
        }
        self.roots.iter().any(|&a| {
            other.roots.iter().any(|&b| match (a, b) {
                (
                    BufRoot::ArenaSlice { parent: pa, site: sa, .. },
                    BufRoot::ArenaSlice { parent: pb, site: sb, .. },
                ) => pa == pb && sa == sb,
                (BufRoot::ArenaSlice { parent: pa, .. }, other_r)
                | (other_r, BufRoot::ArenaSlice { parent: pa, .. }) => pa.as_root() == other_r,
                _ => a == b,
            })
        })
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

pub(crate) fn compute_global_roots(module: &Module) -> Vec<RootSet> {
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

#[derive(Clone, Debug, Default)]
pub(crate) struct FnRetSummary {
    fixed: RootSet,
    pub(crate) ret_params: BTreeSet<usize>,
    pub(crate) ret_fresh: bool,
}

impl FnRetSummary {
    fn score(&self) -> usize {
        self.fixed.roots.len()
            + usize::from(self.fixed.unknown)
            + usize::from(self.fixed.readonly)
            + self.fixed.subview.rank()
            + self.ret_params.len()
            + usize::from(self.ret_fresh)
    }
}

fn collect_ret_roots_stmts(
    stmts: &[Stmt],
    func: &Function,
    global_roots: &[RootSet],
    roots: &BTreeMap<LocalId, RootSet>,
    mutated: &BTreeSet<LocalId>,
    ret_summaries: &[FnRetSummary],
    out: &mut FnRetSummary,
) {
    for s in stmts {
        match s {
            Stmt::Return { value: Some(v), .. } if v.ty.is_buffer() => {
                let rs = expr_buf_roots(v, func, global_roots, roots, mutated, ret_summaries);
                out.fixed.readonly |= rs.readonly;
                out.fixed.unknown |= rs.unknown;
                if rs.subview != SubviewState::Whole {
                    out.fixed.subview = SubviewState::Unknown;
                }
                for &r in &rs.roots {
                    match r {
                        BufRoot::Param(p)
                        | BufRoot::ArenaSlice { parent: ArenaParent::Param(p), .. } => {
                            if let Some(p_idx) = func.params.iter().position(|&x| x == p) {
                                out.ret_params.insert(p_idx);
                                if func.locals[p.0 as usize].is_readonly {
                                    out.fixed.readonly = true;
                                }
                            } else {
                                out.fixed.unknown = true;
                                out.fixed.readonly = true;
                            }
                        }
                        BufRoot::Fresh(_)
                        | BufRoot::ArenaSlice { parent: ArenaParent::Fresh(_), .. } => out.ret_fresh = true,
                        BufRoot::ConstGlobal(_) | BufRoot::ConstTable => {
                            out.fixed.roots.insert(r);
                            out.fixed.readonly = true;
                        }
                        BufRoot::MutGlobal(_) => {
                            out.fixed.roots.insert(r);
                        }
                    }
                }
            }
            Stmt::If { then_body, else_body, .. } => {
                collect_ret_roots_stmts(then_body, func, global_roots, roots, mutated, ret_summaries, out);
                collect_ret_roots_stmts(else_body, func, global_roots, roots, mutated, ret_summaries, out);
            }
            Stmt::While { body, .. } => {
                collect_ret_roots_stmts(body, func, global_roots, roots, mutated, ret_summaries, out);
            }
            Stmt::ForCounted(cf) => {
                collect_ret_roots_stmts(&cf.body, func, global_roots, roots, mutated, ret_summaries, out);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    collect_ret_roots_stmts(&a.body, func, global_roots, roots, mutated, ret_summaries, out);
                }
                collect_ret_roots_stmts(default_body, func, global_roots, roots, mutated, ret_summaries, out);
            }
            Stmt::SwitchInt { arms, default_body, .. } => {
                for (_, b) in arms {
                    collect_ret_roots_stmts(b, func, global_roots, roots, mutated, ret_summaries, out);
                }
                collect_ret_roots_stmts(default_body, func, global_roots, roots, mutated, ret_summaries, out);
            }
            _ => {}
        }
    }
}

pub(crate) fn compute_fn_ret_summaries(module: &Module, global_roots: &[RootSet]) -> Vec<FnRetSummary> {
    let nf = module.functions.len();
    let mut sums = vec![FnRetSummary::default(); nf];
    let has_buf_ret = module.functions.iter().any(|f| f.ret_ty.is_buffer());
    if !has_buf_ret {
        return sums;
    }
    let mut converged = false;
    for _ in 0..(nf + 3) {
        let before: usize = sums.iter().map(FnRetSummary::score).sum();
        for (i, func) in module.functions.iter().enumerate() {
            if !func.ret_ty.is_buffer() {
                continue;
            }
            let mut mutated = BTreeSet::new();
            let mut subview_defs = BTreeSet::new();
            collect_mutated_and_subview_locals(&func.body, false, &mut mutated, &mut subview_defs);
            let roots = compute_fn_local_roots(func, global_roots, &mutated, &sums);
            let mut cur = sums[i].clone();
            collect_ret_roots_stmts(&func.body, func, global_roots, &roots, &mutated, &sums, &mut cur);
            sums[i] = cur;
        }
        let after: usize = sums.iter().map(FnRetSummary::score).sum();
        if after == before {
            converged = true;
            break;
        }
    }
    if !converged {
        for (i, func) in module.functions.iter().enumerate() {
            if func.ret_ty.is_buffer() {
                sums[i].fixed = RootSet::unknown_ro(true);
            }
        }
    }
    sums
}

pub(crate) type WrittenTarget = (Option<BufRef>, Ty, RootSet, u32);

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
    pub has_io: Vec<bool>,
    pub wrote_global: Vec<bool>,
    pub fn_roots: Vec<BTreeMap<LocalId, BufRoot>>,
    pub global_roots: Vec<Option<BufRoot>>,
    pub unproved_export_alias_spans: Vec<BTreeSet<u32>>,
    /// Immutable integer `ConstTable` globals provably sealed (non-exported, never passed to any
    /// mutating parameter in functions or global initializers, never escaped via return/export).
    /// @ref LLP 0020.019#a-sealed-consttable-invariants--concrete-min-max-range-facts
    pub sealed_const_tables: BTreeSet<GlobalId>,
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
    let ret_summaries = compute_fn_ret_summaries(module, &global_root_sets);
    let mut call_sites: Vec<Vec<CallSiteArgs>> = vec![Vec::new(); nf];
    let mut fn_roots: Vec<BTreeMap<LocalId, BufRoot>> = Vec::with_capacity(nf);
    let mut fn_written_targets: Vec<Vec<WrittenTarget>> = Vec::with_capacity(nf);
    let mut non_bit_exact = vec![false; nf];
    let mut intrinsic_impure = vec![false; nf];
    let mut has_io = vec![false; nf];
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
            &ret_summaries,
            &mut written_params[i],
            &mut param_forwards[i],
            &mut call_sites[i],
            &mut alias_writes,
            &mut wrote_global_or_unknown,
            &mut written_mglobals[i],
            &mut written_targets,
        );
        if wrote_global_or_unknown {
            intrinsic_impure[i] = true;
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
        crate::verify_trap::scan_fn_direct_effects(
            module,
            &f.body,
            &mut non_bit_exact[i],
            &mut intrinsic_impure[i],
            &mut has_io[i],
        );
        collect_spec_calls_stmts(&f.body, &mut spec_calls[i]);
        crate::certify_scan::check_out_param_reads(module, f, &root_sets, diags);
    }

    // Re-run fixed-point for `written_params`, `non_bit_exact`, parameter-relative `intrinsic_impure`,
    // `wrote_global`, and `written_mglobals` (`LLP 0020.014 §3.2(4)`).
    loop {
        let mut changed = false;
        for i in 0..nf {
            for &(p_idx, callee, callee_p_idx) in &param_forwards[i] {
                if callee_p_idx < written_params[callee.0 as usize].len()
                    && written_params[callee.0 as usize][callee_p_idx]
                    && !written_params[i][p_idx]
                {
                    written_params[i][p_idx] = true;
                    changed = true;
                }
            }
            for site in &call_sites[i] {
                let ci = site.callee.0 as usize;
                for (k, (rs, _)) in site.args.iter().enumerate() {
                    if !written_params[ci].get(k).copied().unwrap_or(false) {
                        continue;
                    }
                    let writes_global_or_unk = rs.unknown
                        || rs.roots.iter().any(|r| matches!(r, BufRoot::MutGlobal(_)));
                    if writes_global_or_unk {
                        if !intrinsic_impure[i] {
                            intrinsic_impure[i] = true;
                            changed = true;
                        }
                        if !wrote_global[i] {
                            wrote_global[i] = true;
                            changed = true;
                        }
                    }
                    for &r in &rs.roots {
                        if let BufRoot::MutGlobal(g) = r
                            && written_mglobals[i].insert(g)
                        {
                            changed = true;
                        }
                    }
                }
            }
            for &callee in &direct_calls[i] {
                let ci = callee.0 as usize;
                if non_bit_exact[ci] && !non_bit_exact[i] {
                    non_bit_exact[i] = true;
                    changed = true;
                }
                if intrinsic_impure[ci] && !intrinsic_impure[i] {
                    intrinsic_impure[i] = true;
                    changed = true;
                }
                if has_io[ci] && !has_io[i] {
                    has_io[i] = true;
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
    let impure: Vec<bool> = (0..nf)
        .map(|i| intrinsic_impure[i] || written_params[i].iter().any(|&w| w))
        .collect();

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
                            BufRoot::Param(_)
                            | BufRoot::ArenaSlice { parent: ArenaParent::Param(_), .. } => {
                                may_recv_mglob[caller_idx]
                            }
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
                                "Ibex TS enforces Rust-style `&mut` exclusivity across internal call arguments (LLP 0020.005 G6).",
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

    // Validate top-level global initializer call sites for readonly-to-mutating (`IBX1040`, LLP 0020.019 §3.1A).
    let mut global_call_sites: Vec<CallSiteArgs> = Vec::new();
    for g in &module.globals {
        collect_global_init_calls(&g.init, g, &global_root_sets, &mut global_call_sites);
    }
    for site in &global_call_sites {
        let ci = site.callee.0 as usize;
        for (k, (rs, arg_span)) in site.args.iter().enumerate() {
            let callee_writes = written_params[ci].get(k).copied().unwrap_or(false);
            if callee_writes && rs.readonly {
                diags.error(
                    "IBX1040",
                    *arg_span,
                    format!(
                        "Cannot pass readonly buffer to mutating parameter {} of `{}` in global initializer",
                        k + 1,
                        module.functions[ci].name
                    ),
                    "Parameter is mutated inside the callee; passing a `constTable` / readonly buffer in a top-level initializer violates immutability.",
                    "Pass a writable buffer or remove mutation of this constant table.",
                );
            }
        }
    }

    // Compute sealed immutable integer `ConstTable` globals (`LLP 0020.019 §3.1A`).
    let mut unsealed_globals: BTreeSet<GlobalId> = BTreeSet::new();
    for g in &module.globals {
        if g.exported {
            unsealed_globals.insert(g.id);
            for r in &global_root_sets[g.id.0 as usize].roots {
                if let BufRoot::ConstGlobal(cg) = *r {
                    unsealed_globals.insert(cg);
                }
            }
        }
    }
    for ret in &ret_summaries {
        for r in &ret.fixed.roots {
            if let BufRoot::ConstGlobal(cg) = *r {
                unsealed_globals.insert(cg);
            }
        }
    }
    for site in call_sites.iter().flatten().chain(global_call_sites.iter()) {
        let ci = site.callee.0 as usize;
        for (k, (rs, _)) in site.args.iter().enumerate() {
            if written_params[ci].get(k).copied().unwrap_or(false) {
                if rs.unknown {
                    for g in &module.globals {
                        unsealed_globals.insert(g.id);
                    }
                } else {
                    for r in &rs.roots {
                        if let BufRoot::ConstGlobal(cg) = *r {
                            unsealed_globals.insert(cg);
                        }
                    }
                }
            }
        }
    }
    let mut sealed_const_tables = BTreeSet::new();
    for g in &module.globals {
        let is_nonempty_int_table = match &g.init.kind {
            ExprKind::ConstTable(ConstTableData::I32(v)) => !v.is_empty(),
            ExprKind::ConstTable(ConstTableData::U32(v)) => !v.is_empty(),
            ExprKind::ConstTable(ConstTableData::U8(v)) => !v.is_empty(),
            _ => false,
        };
        if g.is_const && !g.exported && !unsealed_globals.contains(&g.id) && is_nonempty_int_table {
            sealed_const_tables.insert(g.id);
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
        has_io,
        wrote_global,
        fn_roots,
        global_roots,
        unproved_export_alias_spans,
        sealed_const_tables,
    }
}

fn collect_global_init_calls(
    e: &Expr,
    gd: &GlobalDecl,
    global_roots: &[RootSet],
    out: &mut Vec<CallSiteArgs>,
) {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            let mut arg_roots = Vec::with_capacity(args.len());
            for a in args {
                collect_global_init_calls(a, gd, global_roots, out);
                let rs = if a.ty.is_buffer() {
                    global_init_roots(a, gd, global_roots)
                } else {
                    RootSet::default()
                };
                arg_roots.push((rs, a.span));
            }
            out.push(CallSiteArgs {
                callee: *callee,
                span: e.span,
                args: arg_roots,
            });
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. } => {
            collect_global_init_calls(left, gd, global_roots, out);
            collect_global_init_calls(right, gd, global_roots, out);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::Bit64Un { arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::NewValueArray { initial_cap: arg, .. }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::RangedCheck { expr: arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. }
        | ExprKind::Old(arg) => collect_global_init_calls(arg, gd, global_roots, out),
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_global_init_calls(cond, gd, global_roots, out);
            collect_global_init_calls(then_expr, gd, global_roots, out);
            collect_global_init_calls(else_expr, gd, global_roots, out);
        }
        ExprKind::IndexGet { buf, index, .. }
        | ExprKind::SlabAtField { slab: buf, index, .. }
        | ExprKind::SlabRowRev { slab: buf, index, .. }
        | ExprKind::BinaryRead { buf, offset: index, .. }
        | ExprKind::SimdLoad { buf, index, .. }
        | ExprKind::ValueArrayPush { arr: buf, value: index } => {
            collect_global_init_calls(buf, gd, global_roots, out);
            collect_global_init_calls(index, gd, global_roots, out);
        }
        ExprKind::Subarray { base, start, end, .. }
        | ExprKind::StrSlice { base, start, end, .. }
        | ExprKind::ParseF64 { buf: base, start, end, .. } => {
            collect_global_init_calls(base, gd, global_roots, out);
            collect_global_init_calls(start, gd, global_roots, out);
            collect_global_init_calls(end, gd, global_roots, out);
        }
        ExprKind::BufFormatWrite { buf, offset, value, .. }
        | ExprKind::FixedArrayWith { base: buf, index: offset, value, .. } => {
            collect_global_init_calls(buf, gd, global_roots, out);
            collect_global_init_calls(offset, gd, global_roots, out);
            collect_global_init_calls(value, gd, global_roots, out);
        }
        ExprKind::Clamp { val, lo, hi, .. } => {
            collect_global_init_calls(val, gd, global_roots, out);
            collect_global_init_calls(lo, gd, global_roots, out);
            collect_global_init_calls(hi, gd, global_roots, out);
        }
        ExprKind::StructLit { fields, .. }
        | ExprKind::UnionLit { fields, .. }
        | ExprKind::FixedArrayLit { elems: fields, .. }
        | ExprKind::Math { args: fields, .. }
        | ExprKind::FloatBits { args: fields, .. }
        | ExprKind::SimdOp { args: fields, .. }
        | ExprKind::StrOp { args: fields, .. }
        | ExprKind::Closure { captures: fields, .. }
        | ExprKind::CallParam { args: fields, .. } => {
            for a in fields {
                collect_global_init_calls(a, gd, global_roots, out);
            }
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            collect_global_init_calls(lo, gd, global_roots, out);
            collect_global_init_calls(hi, gd, global_roots, out);
            collect_global_init_calls(body, gd, global_roots, out);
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
        | ExprKind::FnRef(_)
        | ExprKind::BytesLit(_)
        | ExprKind::ConstTable(_)
        | ExprKind::ComptimeTable { .. }
        | ExprKind::ResultVal => {}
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
        (
            BufRoot::ArenaSlice { parent: pa, site: sa, .. },
            BufRoot::ArenaSlice { parent: pb, site: sb, .. },
        ) => {
            if pa == pb {
                sa != sb
            } else {
                roots_disjoint_in_caller(Some(pa.as_root()), Some(pb.as_root()), caller_disjoint)
            }
        }
        (BufRoot::ArenaSlice { parent: pa, .. }, other) => {
            roots_disjoint_in_caller(Some(pa.as_root()), Some(other), caller_disjoint)
        }
        (other, BufRoot::ArenaSlice { parent: pb, .. }) => {
            roots_disjoint_in_caller(Some(other), Some(pb.as_root()), caller_disjoint)
        }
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

pub(crate) fn compute_fn_local_roots(
    func: &Function,
    global_roots: &[RootSet],
    mutated: &BTreeSet<LocalId>,
    ret_summaries: &[FnRetSummary],
) -> BTreeMap<LocalId, RootSet> {
    let mut roots: BTreeMap<LocalId, RootSet> = BTreeMap::new();
    for &pid in &func.params {
        let decl = &func.locals[pid.0 as usize];
        if decl.ty.is_buffer() {
            roots.insert(pid, RootSet::single(BufRoot::Param(pid), decl.is_readonly));
        }
    }
    let max_iters = func.locals.len() + 2;
    let mut converged = false;
    let root_score = |m: &BTreeMap<LocalId, RootSet>| -> usize {
        m.values()
            .map(|rs| rs.roots.len() + usize::from(rs.unknown) + usize::from(rs.readonly) + rs.subview.rank())
            .sum()
    };
    for _ in 0..max_iters {
        let before = (roots.len(), root_score(&roots));
        collect_roots_stmts(func, global_roots, ret_summaries, &func.body, mutated, &mut roots);
        if (roots.len(), root_score(&roots)) == before {
            converged = true;
            break;
        }
    }
    if !converged {
        for (l, rs) in roots.iter_mut() {
            if !func.locals[l.0 as usize].is_param {
                rs.unknown = true;
                rs.readonly = true;
                rs.subview = SubviewState::Unknown;
            }
        }
    }
    roots
}

#[allow(clippy::too_many_arguments)]
fn scan_fn_lineage_and_calls(
    func: &Function,
    global_roots: &[RootSet],
    ret_summaries: &[FnRetSummary],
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

    let roots = compute_fn_local_roots(func, global_roots, &mutated, ret_summaries);
    let mut sctx = AliasScanCtx {
        func,
        global_roots,
        ret_summaries,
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

pub(crate) fn expr_buf_roots(
    e: &Expr,
    func: &Function,
    global_roots: &[RootSet],
    roots: &BTreeMap<LocalId, RootSet>,
    mutated: &BTreeSet<LocalId>,
    ret_summaries: &[FnRetSummary],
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
                RootSet::unknown_ro(true)
            }
        }
        ExprKind::Global(g) => global_roots
            .get(g.0 as usize)
            .cloned()
            .unwrap_or_else(|| RootSet::unknown_ro(true)),
        ExprKind::ConstTable(_) | ExprKind::BytesLit(_) => {
            RootSet::single(BufRoot::ConstTable, true)
        }
        ExprKind::NewTypedArray { .. } | ExprKind::NewValueArray { .. } => {
            RootSet::single(BufRoot::Fresh(LocalId(0x8000_0000 | e.span)), false)
        }
        ExprKind::Call { callee, args } => {
            let Some(sum) = ret_summaries.get(callee.0 as usize) else {
                return RootSet::unknown_ro(true);
            };
            let mut out = sum.fixed.clone();
            out.subview = SubviewState::Unknown;
            if sum.ret_fresh {
                out.union_with(&RootSet::single(
                    BufRoot::Fresh(LocalId(0x8000_0000 | e.span)),
                    false,
                ));
            }
            for &p_idx in &sum.ret_params {
                if let Some(arg) = args.get(p_idx) {
                    let ars = expr_buf_roots(arg, func, global_roots, roots, mutated, ret_summaries);
                    out.union_with(&ars);
                } else {
                    out.unknown = true;
                    out.readonly = true;
                }
            }
            if out.roots.is_empty() && !out.unknown {
                return RootSet::unknown_ro(true);
            }
            out
        }
        ExprKind::OpenSlab { bytes, .. } => {
            expr_buf_roots(bytes, func, global_roots, roots, mutated, ret_summaries)
        }
        ExprKind::StrSlice { base, .. } => {
            expr_buf_roots(base, func, global_roots, roots, mutated, ret_summaries)
        }
        ExprKind::Subarray {
            base, start, end, ..
        } => {
            let mut rs = expr_buf_roots(base, func, global_roots, roots, mutated, ret_summaries);
            if rs.unique_root().is_some() && rs.subview == SubviewState::Whole {
                rs.subview = SubviewState::Known(slice_pt_of(start, mutated), slice_pt_of(end, mutated));
            } else {
                rs.subview = SubviewState::Unknown;
            }
            rs
        }
        ExprKind::SlabAtField { slab, .. } => {
            expr_buf_roots(slab, func, global_roots, roots, mutated, ret_summaries)
        }
        ExprKind::Ternary {
            then_expr,
            else_expr,
            ..
        } => {
            let mut out = expr_buf_roots(then_expr, func, global_roots, roots, mutated, ret_summaries);
            let rhs = expr_buf_roots(else_expr, func, global_roots, roots, mutated, ret_summaries);
            out.union_with(&rhs);
            out
        }
        // Fail closed on any unknown buffer-producing expression (e.g. callback call): both unknown and readonly!
        _ => RootSet::unknown_ro(true),
    }
}

fn collect_roots_stmts(
    func: &Function,
    global_roots: &[RootSet],
    ret_summaries: &[FnRetSummary],
    stmts: &[Stmt],
    mutated: &BTreeSet<LocalId>,
    roots: &mut BTreeMap<LocalId, RootSet>,
) {
    for s in stmts {
        match s {
            Stmt::Let { local, init, .. } => {
                let decl = &func.locals[local.0 as usize];
                if decl.ty.is_buffer() {
                    let mut rs = if let Some((parent_lid, site)) = decl.arena_origin {
                        let parent_rs = roots.get(&parent_lid).cloned().unwrap_or_else(|| RootSet::unknown_ro(true));
                        match parent_rs.unique_root() {
                            Some(BufRoot::Param(p)) => RootSet::single(
                                BufRoot::ArenaSlice {
                                    parent: ArenaParent::Param(p),
                                    slice_lid: *local,
                                    site,
                                },
                                parent_rs.readonly,
                            ),
                            Some(BufRoot::Fresh(f)) => RootSet::single(
                                BufRoot::ArenaSlice {
                                    parent: ArenaParent::Fresh(f),
                                    slice_lid: *local,
                                    site,
                                },
                                parent_rs.readonly,
                            ),
                            _ => RootSet::unknown_ro(parent_rs.readonly),
                        }
                    } else if matches!(
                        init.kind,
                        ExprKind::NewTypedArray { .. } | ExprKind::NewValueArray { .. }
                    ) {
                        RootSet::single(BufRoot::Fresh(*local), decl.is_readonly)
                    } else if matches!(init.kind, ExprKind::ConstTable(_) | ExprKind::BytesLit(_)) {
                        RootSet::single(BufRoot::ConstTable, true)
                    } else {
                        expr_buf_roots(init, func, global_roots, roots, mutated, ret_summaries)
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
                        expr_buf_roots(value, func, global_roots, roots, mutated, ret_summaries)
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
                collect_roots_stmts(func, global_roots, ret_summaries, then_body, mutated, roots);
                collect_roots_stmts(func, global_roots, ret_summaries, else_body, mutated, roots);
            }
            Stmt::While { body, .. } => {
                collect_roots_stmts(func, global_roots, ret_summaries, body, mutated, roots)
            }
            Stmt::ForCounted(cf) => {
                collect_roots_stmts(func, global_roots, ret_summaries, &cf.body, mutated, roots)
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    collect_roots_stmts(func, global_roots, ret_summaries, &a.body, mutated, roots);
                }
                collect_roots_stmts(func, global_roots, ret_summaries, default_body, mutated, roots);
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    collect_roots_stmts(func, global_roots, ret_summaries, b, mutated, roots);
                }
                collect_roots_stmts(func, global_roots, ret_summaries, default_body, mutated, roots);
            }
            _ => {}
        }
    }
}

