//! Pure-Rust Tier 1 Relational Verifier (`LLP 0017.005` Milestone 2).
//!
//! Zero external dependencies, `<20 ms`/module, backed by an independent read-only loop witness
//! checker (`verify_loop_inductive`) so every discharged bounds check, `i53` overflow check,
//! checked division/modulo check, and linear contract carries an independently checked proof.

use std::collections::{BTreeMap, BTreeSet};

use crate::certify_scan::has_any_checked_indexing_stmts;
use crate::diag::DiagBag;
use crate::ir::*;
use crate::trap::sha256_hex;
use crate::types::Ty;
use crate::verify_t1_eval::*;
use crate::verify_dbm::{
    Dbm, I32_MAX_128, I32_MIN_128, I53_MAX_128, I53_MIN_128, MAX_DBM_VARS, U32_MAX_128,
};

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum ObligationStatus {
    Proved,
    Refuted,
    Residual,
}

impl ObligationStatus {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Proved => "proved",
            Self::Refuted => "refuted",
            Self::Residual => "residual",
        }
    }
}

#[derive(Clone, Debug)]
pub struct ObligationRecord {
    pub id: String,
    pub fn_name: String,
    pub kind: &'static str,
    pub line: u32,
    pub col: u32,
    pub status: ObligationStatus,
    pub tier: &'static str,
    pub witness_hash: String,
    pub label: String,
}

#[derive(Clone, Debug)]
pub struct LoopWitness {
    pub fn_name: String,
    pub line: u32,
    pub col: u32,
    pub invariants: Vec<String>,
    pub checked: bool,
    pub decreases_proved: bool,
}

#[derive(Clone, Debug, Default)]
pub struct VerifyT1Summary {
    pub obligations: Vec<ObligationRecord>,
    pub loop_witnesses: Vec<LoopWitness>,
    pub vacuity_checked: bool,
    pub fn_unproved_while: Vec<bool>,
}

/// Linear term `var + offset` (or constant `V0 + offset`) recognized over `TypedIR`.
#[derive(Copy, Clone, Debug)]
pub(crate) struct LinVal {

    pub(crate) var: usize, // `0` represents constant zero anchor `V0`
    pub(crate) off: i128,
}

type ReturnState = (Dbm, Option<LinVal>, Option<(i128, i128)>);

#[derive(Clone, Debug)]
struct FlowOut {
    normal: Dbm,
    breaks: Dbm,
    continues: Dbm,
    returns: Vec<ReturnState>,
}

impl FlowOut {
    fn normal(d: Dbm) -> Self {
        let n = d.len();
        Self {
            normal: d,
            breaks: Dbm::bottom(n),
            continues: Dbm::bottom(n),
            returns: Vec::new(),
        }
    }
}

pub(crate) struct FnVarMap {
    pub(crate) local_var: BTreeMap<LocalId, usize>,
    pub(crate) len_var: BTreeMap<BufRef, usize>,
    /// Optional snapshot variable for `old(local)` / `old(buf.length)`.
    pub(crate) old_local_var: BTreeMap<LocalId, usize>,
    /// Immutable entry-snapshot DBM variable for each counted `for` loop's `limit` expression.
    pub(crate) for_lim_var: BTreeMap<u32, usize>,
    pub(crate) names: Vec<String>,
    pub(crate) thresholds: Vec<i128>,
}

impl FnVarMap {
    fn build(module: &Module, func: &Function) -> Option<Self> {
        let mut names = vec!["0".to_owned()];
        let mut local_var = BTreeMap::new();
        let mut len_var = BTreeMap::new();
        let mut old_local_var = BTreeMap::new();
        let mut for_lim_var = BTreeMap::new();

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
                len_var.insert(BufRef::Local(lid), names.len());
                names.push(format!("{}.length", l.name));
            }
        }
        // Track global buffer lengths referenced in the function (const tables / bytes).
        for (gi, g) in module.globals.iter().enumerate() {
            if g.ty.is_buffer() && names.len() < MAX_DBM_VARS {
                len_var.insert(BufRef::Global(GlobalId(gi as u32)), names.len());
                names.push(format!("{}.length", g.name));
            }
        }
        // Allocate `old(x)` snapshot slots for scalar integer params referenced inside `old(...)`.
        let mut old_locals = BTreeSet::new();
        collect_old_local_ids(&func.body, &mut old_locals);
        for lid in old_locals {
            if local_var.contains_key(&lid) && names.len() < MAX_DBM_VARS {
                old_local_var.insert(lid, names.len());
                names.push(format!("old({})", func.locals[lid.0 as usize].name));
            }
        }
        // Allocate immutable limit snapshot slots for every counted `for` loop.
        let mut for_spans = Vec::new();
        collect_counted_for_spans(&func.body, &mut for_spans);
        for sp in for_spans {
            if !for_lim_var.contains_key(&sp) && names.len() < MAX_DBM_VARS {
                for_lim_var.insert(sp, names.len());
                names.push(format!("__for_lim_{sp}"));
            }
        }

        let mut th = vec![
            I53_MIN_128,
            I32_MIN_128,
            -2,
            -1,
            0,
            1,
            2,
            I32_MAX_128,
            U32_MAX_128,
            I53_MAX_128,
        ];
        th.sort_unstable();
        th.dedup();

        Some(Self {
            local_var,
            len_var,
            old_local_var,
            for_lim_var,
            names,
            thresholds: th,
        })
    }

    fn n(&self) -> usize {
        self.names.len()
    }
}

/// Run Tier 1 relational verification across the whole module, discharging proven bounds/overflow/div
/// checks directly on `TypedIR` and collecting obligation records + checked loop witnesses.
pub fn verify_module_t1(module: &mut Module, diags: &mut DiagBag) -> VerifyT1Summary {
    let mut summary = VerifyT1Summary {
        obligations: Vec::new(),
        loop_witnesses: Vec::new(),
        vacuity_checked: true,
        fn_unproved_while: vec![false; module.functions.len()],
    };

    // Snapshot immutable global const table lengths.
    let global_const_lens: Vec<Option<i128>> = module
        .globals
        .iter()
        .map(|g| match &g.init.kind {
            ExprKind::ConstTable(d) => Some(match d {
                ConstTableData::F64(v) => v.len() as i128,
                ConstTableData::F32(v) => v.len() as i128,
                ConstTableData::I32(v) => v.len() as i128,
                ConstTableData::U32(v) => v.len() as i128,
                ConstTableData::U8(v) => v.len() as i128,
            }),
            ExprKind::BytesLit(b) => Some(b.len() as i128),
            _ => None,
        })
        .collect();

    for fi in 0..module.functions.len() {
        let Some(vmap) = FnVarMap::build(module, &module.functions[fi]) else {
            // Too many variables for O(N^3) DBM — sound conservative skip.
            summary.fn_unproved_while[fi] = has_any_while(&module.functions[fi].body);
            continue;
        };
        let fn_name = module.functions[fi].name.clone();
        let entry = build_entry_dbm(&module.functions[fi], &vmap, &global_const_lens);

        // Step 1: <1 ms vacuity check on leading `requires(...)` preconditions (LLP 0017.005 §5.3).
        let mut after_req = entry.clone();
        let mut vacuous = false;
        let mut req_idx = 0usize;
        for s in &module.functions[fi].body {
            match s {
                Stmt::Contract {
                    kind: ContractKind::Requires,
                    cond,
                    span,
                    label,
                } => {
                    req_idx += 1;
                    after_req = refine_cond(&after_req, cond, true, &vmap);
                    if after_req.is_bottom() {
                        vacuous = true;
                        let (line, col) = diags.line_col(*span);
                        diags.error(
                            "IBX3003",
                            *span,
                            format!(
                                "Vacuous/contradictory `requires` precondition in `{fn_name}` (always false)"
                            ),
                            "Contradictory preconditions make every downstream assertion vacuously true and indicate a spec bug.",
                            "Relax or fix the conflicting `requires(...)` clauses.",
                        );
                        summary.obligations.push(ObligationRecord {
                            id: format!("{fn_name}:vacuity:{req_idx}"),
                            fn_name: fn_name.clone(),
                            kind: "vacuity",
                            line,
                            col,
                            status: ObligationStatus::Refuted,
                            tier: "T1",
                            witness_hash: sha256_hex(b"vacuous-requires"),
                            label: label
                                .clone()
                                .unwrap_or_else(|| "requires satisfiability".to_owned()),
                        });
                        break;
                    }
                }
                Stmt::Contract {
                    kind: ContractKind::Ensures,
                    ..
                } => {}
                _ => break,
            }
        }
        if vacuous {
            continue;
        }
        // Soundness: record when Tier 1 assumed `requires(...)` so `--contracts=erase` NEVER
        // trusts unchecked elimination that depended on an erased precondition!
        module.functions[fi].unchecked_depends_on_requires = req_idx > 0;

        // Collect top-level `ensures` predicates to check against every `return` state.
        let ensures_list: Vec<(Expr, u32, Option<String>)> = module.functions[fi]
            .body
            .iter()
            .filter_map(|s| match s {
                Stmt::Contract {
                    kind: ContractKind::Ensures,
                    cond,
                    span,
                    label,
                } => Some((cond.clone(), *span, label.clone())),
                _ => None,
            })
            .collect();

        let mut verifier = FnVerifier {
            fn_name: &fn_name,
            vmap: &vmap,
            diags,
            obligations: &mut summary.obligations,
            loop_witnesses: &mut summary.loop_witnesses,
            unproved_while: &mut summary.fn_unproved_while[fi],
            ob_seq: 0,
            discharge: true,
        };

        let out = verifier.exec_stmts(&mut module.functions[fi].body, after_req);

        // Verify top-level `ensures(...)` on all reachable return paths (including implicit void exit).
        if !ensures_list.is_empty() {
            let mut all_exits = out.returns;
            if !out.normal.is_bottom() {
                all_exits.push((out.normal, None, None));
            }
            for (e_cond, e_span, e_label) in &ensures_list {
                let (line, col) = verifier.diags.line_col(*e_span);
                let all_proved = !all_exits.is_empty()
                    && all_exits.iter().all(|(ret_dbm, ret_lin, ret_iv)| {
                        check_ensures_cond(ret_dbm, e_cond, *ret_lin, *ret_iv, verifier.vmap)
                    });
                verifier.push_obligation(
                    "ensures",
                    line,
                    col,
                    if all_proved {
                        ObligationStatus::Proved
                    } else {
                        ObligationStatus::Residual
                    },
                    e_label.as_deref().unwrap_or("postcondition"),
                    if all_proved { "dbm-ensures" } else { "" },
                );
            }
        }
    }

    summary
}

fn build_entry_dbm(func: &Function, vmap: &FnVarMap, global_const_lens: &[Option<i128>]) -> Dbm {
    let mut d = Dbm::top(vmap.n());
    for &pid in &func.params {
        let ty = func.locals[pid.0 as usize].ty;
        if let Some(&v) = vmap.local_var.get(&pid) {
            match ty {
                Ty::I32 => d.add_range(v, I32_MIN_128, I32_MAX_128),
                Ty::U32 => d.add_range(v, 0, U32_MAX_128),
                Ty::I53 => d.add_range(v, I53_MIN_128, I53_MAX_128),
                _ => {}
            }
            if let Some(&ov) = vmap.old_local_var.get(&pid) {
                d.add_eq_offset(ov, v, 0);
            }
        } else if let Some(&lv) = vmap.len_var.get(&BufRef::Local(pid)) {
            // Exact-i32 ABI length invariant (`ibx_check_buf` & `extract_ta_raw` cap len <= 2^31 - 1).
            d.add_range(lv, 0, I32_MAX_128);
        }
    }
    for (&bref, &lv) in &vmap.len_var {
        if let BufRef::Global(gid) = bref {
            if let Some(exact_len) = global_const_lens.get(gid.0 as usize).copied().flatten() {
                d.add_range(lv, exact_len, exact_len);
            } else {
                d.add_range(lv, 0, I32_MAX_128);
            }
        }
    }
    d
}

struct FnVerifier<'a> {
    fn_name: &'a str,
    vmap: &'a FnVarMap,
    diags: &'a mut DiagBag,
    obligations: &'a mut Vec<ObligationRecord>,
    loop_witnesses: &'a mut Vec<LoopWitness>,
    unproved_while: &'a mut bool,
    ob_seq: u32,
    /// `true` during final verification/discharge pass; `false` during fixpoint/witness checking!
    discharge: bool,
}

impl<'a> FnVerifier<'a> {
    fn push_obligation(
        &mut self,
        kind: &'static str,
        line: u32,
        col: u32,
        status: ObligationStatus,
        label: &str,
        witness_seed: &str,
    ) {
        if !self.discharge {
            return;
        }
        self.ob_seq += 1;
        let hash = if witness_seed.is_empty() {
            String::new()
        } else {
            sha256_hex(witness_seed.as_bytes())
        };
        self.obligations.push(ObligationRecord {
            id: format!("{}:{kind}:{}", self.fn_name, self.ob_seq),
            fn_name: self.fn_name.to_owned(),
            kind,
            line,
            col,
            status,
            tier: "T1",
            witness_hash: hash,
            label: label.to_owned(),
        });
    }

    fn exec_stmts(&mut self, stmts: &mut [Stmt], mut state: Dbm) -> FlowOut {
        let n = self.vmap.n();
        let mut breaks = Dbm::bottom(n);
        let mut continues = Dbm::bottom(n);
        let mut returns = Vec::new();

        for s in stmts {
            if state.is_bottom() {
                break;
            }
            let out = self.exec_stmt(s, state);
            state = out.normal;
            breaks = breaks.join(&out.breaks);
            continues = continues.join(&out.continues);
            returns.extend(out.returns);
        }

        FlowOut {
            normal: state,
            breaks,
            continues,
            returns,
        }
    }

    fn exec_stmt(&mut self, stmt: &mut Stmt, mut state: Dbm) -> FlowOut {
        let n = self.vmap.n();
        match stmt {
            Stmt::Let { local, init, .. } => {
                self.check_expr(init, &state);
                havoc_push_effects(&mut state, init, self.vmap);
                apply_assign(&mut state, *local, init, self.vmap);
                FlowOut::normal(state)
            }
            Stmt::Assign { local, value, .. } => {
                self.check_expr(value, &state);
                havoc_push_effects(&mut state, value, self.vmap);
                apply_assign(&mut state, *local, value, self.vmap);
                FlowOut::normal(state)
            }
            Stmt::IndexAssign {
                buf,
                index,
                value,
                unchecked,
                span,
            } => {
                self.check_expr(buf, &state);
                self.check_expr(index, &state);
                self.check_expr(value, &state);
                if !*unchecked && self.discharge {
                    if let Some(reason) = prove_buf_index(&state, buf, index, self.vmap) {
                        *unchecked = true;
                        let (line, col) = self.diags.line_col(*span);
                        self.push_obligation("bounds", line, col, ObligationStatus::Proved, "index write", &reason);
                    } else {
                        let (line, col) = self.diags.line_col(*span);
                        self.push_obligation("bounds", line, col, ObligationStatus::Residual, "index write", "");
                    }
                }
                havoc_push_effects(&mut state, buf, self.vmap);
                havoc_push_effects(&mut state, index, self.vmap);
                havoc_push_effects(&mut state, value, self.vmap);
                FlowOut::normal(state)
            }
            Stmt::BinaryWrite {
                buf, offset, value, ..
            } => {
                self.check_expr(buf, &state);
                self.check_expr(offset, &state);
                self.check_expr(value, &state);
                havoc_push_effects(&mut state, buf, self.vmap);
                havoc_push_effects(&mut state, offset, self.vmap);
                havoc_push_effects(&mut state, value, self.vmap);
                FlowOut::normal(state)
            }
            Stmt::ExprStmt { expr, .. } => {
                self.check_expr(expr, &state);
                havoc_push_effects(&mut state, expr, self.vmap);
                FlowOut::normal(state)
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    self.check_expr(a, &state);
                }
                FlowOut::normal(state)
            }
            Stmt::Return { value, .. } => {
                let (ret_lin, ret_iv) = if let Some(v) = value {
                    self.check_expr(v, &state);
                    (
                        eval_lin_expr(v, &state, self.vmap),
                        eval_interval(v, &state, self.vmap),
                    )
                } else {
                    (None, None)
                };
                FlowOut {
                    normal: Dbm::bottom(n),
                    breaks: Dbm::bottom(n),
                    continues: Dbm::bottom(n),
                    returns: vec![(state, ret_lin, ret_iv)],
                }
            }
            Stmt::Break { .. } => FlowOut {
                normal: Dbm::bottom(n),
                breaks: state,
                continues: Dbm::bottom(n),
                returns: Vec::new(),
            },
            Stmt::Continue { .. } => FlowOut {
                normal: Dbm::bottom(n),
                breaks: Dbm::bottom(n),
                continues: state,
                returns: Vec::new(),
            },
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                self.check_expr(cond, &state);
                let s_then = refine_cond(&state, cond, true, self.vmap);
                let s_else = refine_cond(&state, cond, false, self.vmap);
                let o_then = self.exec_stmts(then_body, s_then);
                let o_else = self.exec_stmts(else_body, s_else);
                let mut returns = o_then.returns;
                returns.extend(o_else.returns);
                FlowOut {
                    normal: o_then.normal.join(&o_else.normal),
                    breaks: o_then.breaks.join(&o_else.breaks),
                    continues: o_then.continues.join(&o_else.continues),
                    returns,
                }
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                let mut normal = Dbm::bottom(n);
                let breaks = Dbm::bottom(n);
                let mut continues = Dbm::bottom(n);
                let mut returns = Vec::new();
                for a in arms {
                    let o = self.exec_stmts(&mut a.body, state.clone());
                    // `break` inside switch exits switch to normal flow.
                    normal = normal.join(&o.normal).join(&o.breaks);
                    continues = continues.join(&o.continues);
                    returns.extend(o.returns);
                }
                if !default_body.is_empty() {
                    let o = self.exec_stmts(default_body, state);
                    normal = normal.join(&o.normal).join(&o.breaks);
                    continues = continues.join(&o.continues);
                    returns.extend(o.returns);
                }
                FlowOut {
                    normal,
                    breaks,
                    continues,
                    returns,
                }
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                self.check_expr(scrutinee, &state);
                let s_lin = eval_lin_expr(scrutinee, &state, self.vmap);
                let mut normal = Dbm::bottom(n);
                let mut continues = Dbm::bottom(n);
                let mut returns = Vec::new();
                for (tag, body) in arms {
                    let mut arm_s = state.clone();
                    if let Some(lv) = s_lin
                        && lv.var != 0
                    {
                        let target = (*tag as i128) - lv.off;
                        arm_s.add_range(lv.var, target, target);
                    }
                    let o = self.exec_stmts(body, arm_s);
                    normal = normal.join(&o.normal).join(&o.breaks);
                    continues = continues.join(&o.continues);
                    returns.extend(o.returns);
                }
                let o_def = if default_body.is_empty() {
                    FlowOut::normal(state)
                } else {
                    self.exec_stmts(default_body, state)
                };
                normal = normal.join(&o_def.normal).join(&o_def.breaks);
                continues = continues.join(&o_def.continues);
                returns.extend(o_def.returns);
                FlowOut {
                    normal,
                    breaks: Dbm::bottom(n),
                    continues,
                    returns,
                }
            }
            Stmt::ForCounted(cf) => self.exec_counted_for(cf, state),
            Stmt::While {
                cond, body, span, ..
            } => self.exec_while(cond, body, *span, state),
            Stmt::Contract {
                kind,
                cond,
                label,
                span,
            } => {
                match kind {
                    ContractKind::Requires => {
                        // Already assumed at entry (and vacuity-checked).
                    }
                    ContractKind::Ensures => {
                        // Checked at every `return` / function exit.
                    }
                    ContractKind::Assert | ContractKind::Invariant => {
                        let (line, col) = self.diags.line_col(*span);
                        let proved = is_cond_proved(&state, cond, self.vmap);
                        let status = if proved {
                            ObligationStatus::Proved
                        } else if refine_cond(&state, cond, true, self.vmap).is_bottom() {
                            ObligationStatus::Refuted
                        } else {
                            ObligationStatus::Residual
                        };
                        let kind_s = if *kind == ContractKind::Invariant {
                            "invariant"
                        } else {
                            "assert"
                        };
                        let seed = if proved {
                            format!("dbm-{kind_s}-{line}:{col}")
                        } else {
                            String::new()
                        };
                        self.push_obligation(
                            kind_s,
                            line,
                            col,
                            status,
                            label.as_deref().unwrap_or(kind_s),
                            &seed,
                        );
                        // After a checked assertion/invariant, sound to refine with `cond` only if proved!
                        if proved {
                            state = refine_cond(&state, cond, true, self.vmap);
                        }
                    }
                    ContractKind::Decreases => {
                        // Checked at enclosing `while` loop level.
                    }
                }
                FlowOut::normal(state)
            }
        }
    }

    fn exec_counted_for(&mut self, cf: &mut CountedFor, mut entry: Dbm) -> FlowOut {
        self.check_expr(&mut cf.init, &entry);
        self.check_expr(&mut cf.limit, &entry);
        havoc_push_effects(&mut entry, &cf.init, self.vmap);
        havoc_push_effects(&mut entry, &cf.limit, self.vmap);
        apply_assign(&mut entry, cf.iv, &cf.init, self.vmap);

        let raw_lim_lin = eval_lin_expr(&cf.limit, &entry, self.vmap);
        let lim_iv = eval_interval(&cf.limit, &entry, self.vmap);

        // Snapshot `cf.limit` into an immutable entry DBM variable matching C/JS `const lim = ...;`!
        // Prevents mutating a local mentioned in `cf.limit` inside the loop body from corrupting
        // the loop condition or collapsing `exit_normal` to `⊥`.
        let lim_lin = if let Some(&snap_v) = self.vmap.for_lim_var.get(&cf.span) {
            if let Some(rl) = raw_lim_lin {
                if rl.var == 0 {
                    entry.assign_const(snap_v, rl.off);
                } else {
                    entry.assign_var_plus_const(snap_v, rl.var, rl.off);
                }
                Some(LinVal { var: snap_v, off: 0 })
            } else if let Some((lo, hi)) = lim_iv {
                entry.assign_interval(snap_v, Some(lo), Some(hi));
                Some(LinVal { var: snap_v, off: 0 })
            } else {
                None
            }
        } else {
            raw_lim_lin
        };

        let assume_for_cond = |st: &Dbm, want_true: bool| -> Dbm {
            let Some(&iv_v) = self.vmap.local_var.get(&cf.iv) else {
                return st.clone();
            };
            let mut d = st.clone();
            let op = if cf.step > 0 {
                if cf.inclusive {
                    if want_true { BinOp::Le } else { BinOp::Gt }
                } else if want_true {
                    BinOp::Lt
                } else {
                    BinOp::Ge
                }
            } else if cf.inclusive {
                if want_true { BinOp::Ge } else { BinOp::Lt }
            } else if want_true {
                BinOp::Gt
            } else {
                BinOp::Le
            };
            let lhs = LinVal { var: iv_v, off: 0 };
            if let Some(rhs) = lim_lin {
                add_lin_cmp(&mut d, op, lhs, rhs);
            } else if let Some((lo, hi)) = lim_iv {
                match op {
                    BinOp::Lt => d.add_upper(iv_v, hi - 1),
                    BinOp::Le => d.add_upper(iv_v, hi),
                    BinOp::Gt => d.add_lower(iv_v, lo + 1),
                    BinOp::Ge => d.add_lower(iv_v, lo),
                    _ => {}
                }
            }
            d
        };

        let step_body_once = |body: &mut [Stmt], st: &Dbm, vmap: &FnVarMap, diags: &mut DiagBag| -> FlowOut {
            let mut dummy_obs = Vec::new();
            let mut dummy_wit = Vec::new();
            let mut dummy_unp = false;
            let mut sim = FnVerifier {
                fn_name: "",
                vmap,
                diags,
                obligations: &mut dummy_obs,
                loop_witnesses: &mut dummy_wit,
                unproved_while: &mut dummy_unp,
                ob_seq: 0,
                discharge: false,
            };
            let b_in = assume_for_cond(st, true);
            let mut out = sim.exec_stmts(body, b_in);
            let mut back = out.normal.join(&out.continues);
            if let Some(&iv_v) = vmap.local_var.get(&cf.iv) {
                back.assign_var_plus_const(iv_v, iv_v, cf.step as i128);
            }
            out.normal = back;
            out
        };

        // 1. Fixpoint inference (Miné 2006: keep `inv` unclosed across widenings so ascending
        // chains terminate, stepping on `inv.closed()`, then close once widening finishes).
        let mut inv = entry.clone();
        for iter in 0..20 {
            let inv_c = inv.closed();
            let out = step_body_once(&mut cf.body, &inv_c, self.vmap, self.diags);
            let next = entry.join(&out.normal);
            if next.le(&inv) {
                break;
            }
            inv = if iter < 2 {
                next
            } else if iter < 12 {
                inv.widen(&next, &self.vmap.thresholds)
            } else {
                inv.widen(&next, &[])
            };
        }
        inv.close_canonical();
        // Narrowing (2 passes) while keeping inductiveness.
        for _ in 0..2 {
            let out = step_body_once(&mut cf.body, &inv, self.vmap, self.diags);
            let cand = entry.join(&out.normal);
            if cand.le(&inv) {
                let verify = step_body_once(&mut cf.body, &cand, self.vmap, self.diags);
                if entry.le(&cand) && verify.normal.le(&cand) {
                    inv = cand;
                }
            }
        }

        // 2. Independent read-only witness check: initiation (`entry ⊑ inv`) & preservation (`step(inv) ⊑ inv`).
        let check_out = step_body_once(&mut cf.body, &inv, self.vmap, self.diags);
        let inductive = entry.le(&inv) && check_out.normal.le(&inv);
        let safe_inv = if inductive {
            inv
        } else {
            let mut fallback = entry.clone();
            let mut modified = BTreeSet::new();
            modified.insert(cf.iv);
            collect_assigned_locals(&cf.body, &mut modified);
            for l in modified {
                if let Some(&v) = self.vmap.local_var.get(&l) {
                    fallback.forget(v);
                }
                if let Some(&lv) = self.vmap.len_var.get(&BufRef::Local(l)) {
                    fallback.assign_interval(lv, Some(0), Some(I32_MAX_128));
                }
            }
            fallback
        };

        // 3. Final verification & obligation discharge pass over body under `safe_inv ∧ cond`.
        let prev_unp = *self.unproved_while;
        *self.unproved_while = false;
        let body_in = assume_for_cond(&safe_inv, true);
        let body_out = self.exec_stmts(&mut cf.body, body_in);
        let inner_unproved = *self.unproved_while;
        *self.unproved_while = prev_unp || inner_unproved;
        if self.discharge {
            let (line, col) = self.diags.line_col(cf.span);
            let inv_strs = safe_inv.format_invariants(&self.vmap.names);
            self.loop_witnesses.push(LoopWitness {
                fn_name: self.fn_name.to_owned(),
                line,
                col,
                invariants: inv_strs,
                checked: inductive,
                decreases_proved: !inner_unproved,
            });
            cf.cert.bounds_eliminated = !has_any_checked_indexing_stmts(&cf.body);
            // Eliminate redundant hoisted pre-loop bounds guards when DBM already proves them at loop entry!
            if cf.cert.hoisted_guard_proved.len() < cf.cert.hoisted_bufs.len() {
                cf.cert
                    .hoisted_guard_proved
                    .resize(cf.cert.hoisted_bufs.len(), false);
            }
            let init_lin = eval_lin_expr(&cf.init, &entry, self.vmap);
            let init_iv = eval_interval(&cf.init, &entry, self.vmap);
            for (idx, &bref) in cf.cert.hoisted_bufs.iter().enumerate() {
                let Some(&len_v) = self.vmap.len_var.get(&bref) else {
                    continue;
                };
                let max_off = cf.cert.hoisted_max_off.get(idx).copied().unwrap_or(0) as i128;
                let proved = if cf.step > 0 {
                    let extra = max_off + i128::from(cf.inclusive);
                    let nonneg = matches!(lim_iv, Some((lo, _)) if lo >= 0);
                    let fits_len = lim_lin.is_some_and(|ll| {
                        entry
                            .diff_upper(ll.var, len_v)
                            .is_some_and(|d| d + ll.off + extra <= 0)
                    });
                    nonneg && fits_len
                } else {
                    let extra = 1 + max_off;
                    let nonneg = matches!(init_iv, Some((lo, _)) if lo >= 0);
                    let fits_len = init_lin.is_some_and(|il| {
                        entry
                            .diff_upper(il.var, len_v)
                            .is_some_and(|d| d + il.off + extra <= 0)
                    });
                    nonneg && fits_len
                };
                if proved {
                    cf.cert.hoisted_guard_proved[idx] = true;
                }
            }
        }
        let exit_normal = assume_for_cond(&safe_inv, false).join(&body_out.breaks);
        FlowOut {
            normal: exit_normal,
            breaks: Dbm::bottom(self.vmap.n()),
            continues: Dbm::bottom(self.vmap.n()),
            returns: body_out.returns,
        }
    }

    fn exec_while(&mut self, cond: &mut Expr, body: &mut [Stmt], span: u32, entry: Dbm) -> FlowOut {
        let step_once = |body: &mut [Stmt], cond: &Expr, st: &Dbm, vmap: &FnVarMap, diags: &mut DiagBag| -> FlowOut {
            let mut dummy_obs = Vec::new();
            let mut dummy_wit = Vec::new();
            let mut dummy_unp = false;
            let mut sim = FnVerifier {
                fn_name: "",
                vmap,
                diags,
                obligations: &mut dummy_obs,
                loop_witnesses: &mut dummy_wit,
                unproved_while: &mut dummy_unp,
                ob_seq: 0,
                discharge: false,
            };
            let b_in = refine_cond(st, cond, true, vmap);
            let mut out = sim.exec_stmts(body, b_in);
            out.normal = out.normal.join(&out.continues);
            out
        };

        let mut inv = entry.clone();
        for iter in 0..20 {
            let inv_c = inv.closed();
            let out = step_once(body, cond, &inv_c, self.vmap, self.diags);
            let next = entry.join(&out.normal);
            if next.le(&inv) {
                break;
            }
            inv = if iter < 2 {
                next
            } else if iter < 12 {
                inv.widen(&next, &self.vmap.thresholds)
            } else {
                inv.widen(&next, &[])
            };
        }
        inv.close_canonical();
        for _ in 0..2 {
            let out = step_once(body, cond, &inv, self.vmap, self.diags);
            let cand = entry.join(&out.normal);
            if cand.le(&inv) {
                let verify = step_once(body, cond, &cand, self.vmap, self.diags);
                if entry.le(&cand) && verify.normal.le(&cand) {
                    inv = cand;
                }
            }
        }

        // Independent witness check!
        let check_out = step_once(body, cond, &inv, self.vmap, self.diags);
        let inductive = entry.le(&inv) && check_out.normal.le(&inv);
        let safe_inv = if inductive {
            inv
        } else {
            let mut fallback = entry.clone();
            let mut modified = BTreeSet::new();
            collect_assigned_locals(body, &mut modified);
            for l in modified {
                if let Some(&v) = self.vmap.local_var.get(&l) {
                    fallback.forget(v);
                }
                if let Some(&lv) = self.vmap.len_var.get(&BufRef::Local(l)) {
                    fallback.assign_interval(lv, Some(0), Some(I32_MAX_128));
                }
            }
            fallback
        };

        // Check `decreases(measure)` termination obligation on `while` loop if present!
        let mut decreases_proved = false;
        let dec_exprs: Vec<(Expr, u32)> = body
            .iter()
            .filter_map(|s| match s {
                Stmt::Contract {
                    kind: ContractKind::Decreases,
                    cond: m,
                    span: ms,
                    ..
                } => Some((m.clone(), *ms)),
                _ => None,
            })
            .collect();
        if self.discharge {
            let body_in = refine_cond(&safe_inv, cond, true, self.vmap);
            for (m_expr, m_span) in &dec_exprs {
                let proved = prove_while_decreases(&body_in, m_expr, body, self.vmap, self.diags);
                let (line, col) = self.diags.line_col(*m_span);
                self.push_obligation(
                    "decreases",
                    line,
                    col,
                    if proved {
                        ObligationStatus::Proved
                    } else {
                        ObligationStatus::Residual
                    },
                    "while termination measure",
                    if proved { "dbm-decreases" } else { "" },
                );
                if proved {
                    decreases_proved = true;
                }
            }
            if !decreases_proved {
                *self.unproved_while = true;
            }
            let (line, col) = self.diags.line_col(span);
            self.loop_witnesses.push(LoopWitness {
                fn_name: self.fn_name.to_owned(),
                line,
                col,
                invariants: safe_inv.format_invariants(&self.vmap.names),
                checked: inductive,
                decreases_proved,
            });
        }

        // Check loop condition under `safe_inv`, and loop body under `safe_inv ∧ cond`.
        self.check_expr(cond, &safe_inv);
        let body_in = refine_cond(&safe_inv, cond, true, self.vmap);
        let body_out = self.exec_stmts(body, body_in);
        let exit_normal = refine_cond(&safe_inv, cond, false, self.vmap).join(&body_out.breaks);
        FlowOut {
            normal: exit_normal,
            breaks: Dbm::bottom(self.vmap.n()),
            continues: Dbm::bottom(self.vmap.n()),
            returns: body_out.returns,
        }
    }

    /// Discharge obligations inside expressions with short-circuit branch refinement!
    fn check_expr(&mut self, e: &mut Expr, state: &Dbm) {
        if state.is_bottom() {
            return;
        }
        let span = e.span;
        match &mut e.kind {
            ExprKind::Bin {
                op: BinOp::And,
                left,
                right,
            } => {
                self.check_expr(left, state);
                let s_rhs = refine_cond(state, left, true, self.vmap);
                self.check_expr(right, &s_rhs);
            }
            ExprKind::Bin {
                op: BinOp::Or,
                left,
                right,
            } => {
                self.check_expr(left, state);
                let s_rhs = refine_cond(state, left, false, self.vmap);
                self.check_expr(right, &s_rhs);
            }
            ExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                self.check_expr(cond, state);
                let s_t = refine_cond(state, cond, true, self.vmap);
                let s_f = refine_cond(state, cond, false, self.vmap);
                self.check_expr(then_expr, &s_t);
                self.check_expr(else_expr, &s_f);
            }
            ExprKind::IndexGet {
                buf,
                index,
                unchecked,
            } => {
                self.check_expr(buf, state);
                self.check_expr(index, state);
                if !*unchecked && self.discharge {
                    if let Some(reason) = prove_buf_index(state, buf, index, self.vmap) {
                        *unchecked = true;
                        let (line, col) = self.diags.line_col(span);
                        self.push_obligation("bounds", line, col, ObligationStatus::Proved, "index read", &reason);
                    } else {
                        let (line, col) = self.diags.line_col(span);
                        self.push_obligation("bounds", line, col, ObligationStatus::Residual, "index read", "");
                    }
                }
            }
            ExprKind::SlabAtField {
                slab,
                index,
                unchecked,
                ..
            }
            | ExprKind::SlabRowRev {
                slab,
                index,
                unchecked,
            } => {
                self.check_expr(slab, state);
                self.check_expr(index, state);
                if !*unchecked && self.discharge {
                    if let Some(reason) = prove_buf_index(state, slab, index, self.vmap) {
                        *unchecked = true;
                        let (line, col) = self.diags.line_col(span);
                        self.push_obligation("bounds", line, col, ObligationStatus::Proved, "slab read", &reason);
                    } else {
                        let (line, col) = self.diags.line_col(span);
                        self.push_obligation("bounds", line, col, ObligationStatus::Residual, "slab read", "");
                    }
                }
            }
            ExprKind::I53Bin {
                op,
                left,
                right,
                unchecked,
            } => {
                self.check_expr(left, state);
                self.check_expr(right, state);
                if !*unchecked && self.discharge {
                    if let Some((lo, hi)) = eval_i53_bin_range(*op, left, right, state, self.vmap)
                        && lo >= I53_MIN_128
                        && hi <= I53_MAX_128
                    {
                        *unchecked = true;
                        let (line, col) = self.diags.line_col(span);
                        self.push_obligation(
                            "i53-overflow",
                            line,
                            col,
                            ObligationStatus::Proved,
                            "i53 exact arithmetic",
                            &format!("i53:[{lo},{hi}]"),
                        );
                    } else {
                        let (line, col) = self.diags.line_col(span);
                        self.push_obligation(
                            "i53-overflow",
                            line,
                            col,
                            ObligationStatus::Residual,
                            "i53 exact arithmetic",
                            "",
                        );
                    }
                }
            }
            ExprKind::IntDiv {
                op,
                left,
                right,
                unchecked,
            } => {
                self.check_expr(left, state);
                self.check_expr(right, state);
                if matches!(op, IntDivOp::CheckedIdiv | IntDivOp::CheckedImod)
                    && !*unchecked
                    && self.discharge
                {
                    let l_iv = eval_interval(left, state, self.vmap);
                    let r_iv = eval_interval(right, state, self.vmap);
                    let nonzero = matches!(r_iv, Some((rl, rh)) if rl > 0 || rh < 0);
                    let no_min_ovf = matches!(r_iv, Some((rl, rh)) if rl > -1 || rh < -1)
                        || matches!(l_iv, Some((ll, _)) if ll > I32_MIN_128);
                    let (line, col) = self.diags.line_col(span);
                    if nonzero && no_min_ovf {
                        *unchecked = true;
                        self.push_obligation(
                            "div-zero",
                            line,
                            col,
                            ObligationStatus::Proved,
                            "checked division",
                            &format!("div:{l_iv:?}/{r_iv:?}"),
                        );
                    } else {
                        self.push_obligation(
                            "div-zero",
                            line,
                            col,
                            ObligationStatus::Residual,
                            "checked division",
                            "",
                        );
                    }
                }
            }
            ExprKind::Bin { left, right, .. }
            | ExprKind::BinaryRead {
                buf: left,
                offset: right,
                ..
            }
            | ExprKind::ValueArrayPush {
                arr: left,
                value: right,
            } => {
                self.check_expr(left, state);
                self.check_expr(right, state);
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
            | ExprKind::Old(arg) => self.check_expr(arg, state),
            ExprKind::Call { args, .. }
            | ExprKind::Math { args, .. }
            | ExprKind::StrOp { args, .. }
            | ExprKind::StructLit { fields: args, .. }
            | ExprKind::UnionLit { fields: args, .. } => {
                for a in args {
                    self.check_expr(a, state);
                }
            }
            ExprKind::StrSlice { base, start, end } => {
                self.check_expr(base, state);
                self.check_expr(start, state);
                self.check_expr(end, state);
            }
            ExprKind::Quantifier { lo, hi, body, .. } => {
                self.check_expr(lo, state);
                self.check_expr(hi, state);
                self.check_expr(body, state);
            }
            _ => {}
        }
    }
}


/// Prove `decreases(measure)` on a `while` loop:
/// 1. Under `body_in`, `measure >= 0`,
/// 2. After executing one body iteration from a symbolic snapshot `m0 = measure`, `measure' < m0`!
fn prove_while_decreases(
    body_in: &Dbm,
    measure: &Expr,
    body: &mut [Stmt],
    vmap: &FnVarMap,
    diags: &mut DiagBag,
) -> bool {
    let Some((m_lo, _)) = eval_interval(measure, body_in, vmap) else {
        return false;
    };
    if m_lo < 0 {
        return false;
    }
    // Common case 1: `measure = a - b` (e.g. `hi - lo` or `buf.length - pos`).
    // Track before/after bounds on `a` and `b` across one body iteration.
    if let ExprKind::Bin {
        op: BinOp::Sub,
        left,
        right,
    } = &measure.kind
        && let (Some(la), Some(lb)) = (
            eval_lin_expr(left, body_in, vmap),
            eval_lin_expr(right, body_in, vmap),
        )
    {
        return prove_diff_measure_decreases(body_in, la, lb, body, vmap, diags);
    }
    // Common case 2: `measure = x` (monotone decreasing variable `x' < x`).
    if let Some(lx) = eval_lin_expr(measure, body_in, vmap)
        && lx.var != 0
    {
        return prove_diff_measure_decreases(
            body_in,
            lx,
            LinVal { var: 0, off: 0 },
            body,
            vmap,
            diags,
        );
    }
    false
}

/// Prove `(a' - b') < (a - b)` across every branch of `body` (handles binary search `if { lo = mid + 1 } else { hi = mid }`!).
fn prove_diff_measure_decreases(
    body_in: &Dbm,
    a: LinVal,
    b: LinVal,
    body: &mut [Stmt],
    vmap: &FnVarMap,
    diags: &mut DiagBag,
) -> bool {
    // Extend DBM with two fresh ghost snapshot variables `a0 = a`, `b0 = b`!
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
        names: ext_names,
        thresholds: vmap.thresholds.clone(),
    };

    // Evaluate all paths through `body` WITHOUT joining the two arms of a top-level `if` when
    // one arm shrinks `a` and the other grows `b` (binary search!).
    let check_exit = |st: &Dbm| -> bool {
        if st.is_bottom() {
            return true;
        }
        // `(a' - a0) + (b0 - b') <= -1`!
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
                    let mut dummy_obs = Vec::new();
                    let mut dummy_wit = Vec::new();
                    let mut dummy_unp = false;
                    let mut sim = FnVerifier {
                        fn_name: "",
                        vmap: &ext_vmap,
                        diags,
                        obligations: &mut dummy_obs,
                        loop_witnesses: &mut dummy_wit,
                        unproved_while: &mut dummy_unp,
                        ob_seq: 0,
                        discharge: false,
                    };
                    let o = sim.exec_stmts(branch, b_st);
                    // Soundness: `continue` jumps straight to the backedge — NEVER execute the
                    // rest of the loop body on `o.continues`!
                    if !o.continues.is_bottom() {
                        backedges.push(o.continues);
                    }
                    if !o.normal.is_bottom() {
                        next_paths.push(o.normal);
                    }
                }
            } else {
                let mut dummy_obs = Vec::new();
                let mut dummy_wit = Vec::new();
                let mut dummy_unp = false;
                let mut sim = FnVerifier {
                    fn_name: "",
                    vmap: &ext_vmap,
                    diags,
                    obligations: &mut dummy_obs,
                    loop_witnesses: &mut dummy_wit,
                    unproved_while: &mut dummy_unp,
                    ob_seq: 0,
                    discharge: false,
                };
                let o = sim.exec_stmt(s, st);
                if !o.continues.is_bottom() {
                    backedges.push(o.continues);
                }
                if !o.normal.is_bottom() {
                    next_paths.push(o.normal);
                }
            }
        }
        path_states = next_paths;
        if path_states.len() + backedges.len() > 24 {
            return false;
        }
    }
    backedges.extend(path_states);
    !backedges.is_empty() && backedges.iter().all(check_exit)
}

