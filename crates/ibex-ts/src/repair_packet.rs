//! Structured AI-agent repair packets, stable obligation IDs, DBM vertex CTIs,
//! 1-round template Houdini invariant suggestions, and `facts --at <line>` inspection (v0.5.2).

use std::fmt::Write as _;

use crate::diag::push_json_str;
use crate::trap::sha256_hex;
use crate::types::Ty;
use crate::verify_dbm::Dbm;
use crate::verify_t1::FnVarMap;

/// Stable semantic obligation ID independent of line numbers (`OB-<8 hex chars>`).
pub fn stable_obligation_id(fn_name: &str, kind: &str, label: &str, goal: &str) -> String {
    let raw = format!("{fn_name}|{kind}|{label}|{goal}");
    let h = sha256_hex(raw.as_bytes());
    format!("OB-{}", &h[..8])
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum RepairClass {
    ReachableCounterexample,
    InvariantTooStrong,
    InvariantTooWeak,
    DomainLimit,
    NoCounterexampleFound,
}

impl RepairClass {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ReachableCounterexample => "reachable_counterexample",
            Self::InvariantTooStrong => "invariant_too_strong",
            Self::InvariantTooWeak => "invariant_too_weak",
            Self::DomainLimit => "domain_limit",
            Self::NoCounterexampleFound => "no_counterexample_found",
        }
    }
}

#[derive(Clone, Debug)]
pub struct RepairPatch {
    pub edit_class: &'static str, // "add_invariant" | "add_guard" | "strengthen_requires"
    pub patch: String,
    pub rationale: String,
}

#[derive(Clone, Debug)]
pub struct RepairPacket {
    pub obligation_id: String,
    pub fn_name: String,
    pub kind: &'static str,
    pub line: u32,
    pub col: u32,
    pub goal: String,
    pub classification: RepairClass,
    pub known_facts: Vec<String>,
    pub missing_bridge: String,
    pub vertex: Vec<(String, i128)>,
    pub suggested_patches: Vec<RepairPatch>,
}

/// Abstract DBM state snapshot at a source line for `ibex3c --ibx --facts-at <line>`.
#[derive(Clone, Debug)]
pub struct LineFacts {
    pub fn_name: String,
    pub line: u32,
    pub facts: Vec<String>,
}

/// Build a structured `RepairPacket` for a residual obligation directly from the closed DBM
/// (extracting a concrete counterexample vertex with ZERO SMT!).
#[allow(clippy::too_many_arguments)]
pub(crate) fn build_repair_packet(
    fn_name: &str,
    ret_ty: Ty,
    ret_range: Option<(i128, i128)>,
    kind: &'static str,
    line: u32,
    col: u32,
    label: &str,
    goal: &str,
    state: &Dbm,
    counter_dbm: Option<&Dbm>,
    vmap: &FnVarMap,
    is_domain_limit: bool,
    missing_bridge: String,
    houdini_invs: Vec<String>,
) -> RepairPacket {
    let obligation_id = stable_obligation_id(fn_name, kind, label, goal);
    let known_facts = state
        .format_invariants(&vmap.names)
        .into_iter()
        .filter(|s| !s.contains("__for_lim_"))
        .take(8)
        .collect();

    let mut vertex = Vec::new();
    let sample_dbm = counter_dbm.unwrap_or(state);
    if let Some(vals) = sample_dbm.extract_vertex() {
        for (i, &val) in vals.iter().enumerate().skip(1) {
            if let Some(name) = vmap.names.get(i)
                && !name.starts_with("__for_lim_")
            {
                vertex.push((name.clone(), val));
            }
            if vertex.len() >= 10 {
                break;
            }
        }
    }

    let classification = if is_domain_limit {
        RepairClass::DomainLimit
    } else if !vertex.is_empty() && counter_dbm.is_some() {
        RepairClass::InvariantTooWeak
    } else {
        RepairClass::NoCounterexampleFound
    };

    let mut suggested_patches = Vec::new();
    for inv in houdini_invs {
        suggested_patches.push(RepairPatch {
            edit_class: "add_invariant",
            patch: format!("invariant({inv});"),
            rationale: "Inductive zone candidate verified by 1-round template Houdini.".to_owned(),
        });
    }
    if !is_domain_limit && !missing_bridge.is_empty() {
        let early_ret: String = match (ret_ty, ret_range) {
            (Ty::I32, Some((lo, _))) => format!("return {lo};"),
            (Ty::U32, Some((lo, _))) => format!("return u32({lo});"),
            (Ty::I53, Some((lo, _))) => format!("return i53({lo});"),
            (Ty::Void, _) => "return;".to_owned(),
            (Ty::Bool, _) => "return false;".to_owned(),
            (Ty::I32, _) => "return -1;".to_owned(),
            (Ty::U32, _) => "return u32(0);".to_owned(),
            (Ty::I53, _) => "return i53(-1);".to_owned(),
            (Ty::F64, _) => "return -1.0;".to_owned(),
            (Ty::Struct(_) | Ty::Union(_), _) => "fail(1, \"precondition failed\");".to_owned(),
            _ => "return;".to_owned(),
        };
        suggested_patches.push(RepairPatch {
            edit_class: "add_guard",
            patch: format!("if (!({missing_bridge})) {early_ret}"),
            rationale: "Runtime guard directly closes the missing relational fact.".to_owned(),
        });
        suggested_patches.push(RepairPatch {
            edit_class: "strengthen_requires",
            patch: format!("requires({missing_bridge});"),
            rationale: "Precondition closes the obligation (WARNING: strengthens API contract).".to_owned(),
        });
    }

    RepairPacket {
        obligation_id,
        fn_name: fn_name.to_owned(),
        kind,
        line,
        col,
        goal: goal.to_owned(),
        classification,
        known_facts,
        missing_bridge,
        vertex,
        suggested_patches,
    }
}

/// Format repair packets as compact machine-readable JSON for AI coding agents (`--explain`).
pub fn format_repair_packets_json(packets: &[RepairPacket]) -> String {
    let mut out = String::from("{\"repairPackets\":[");
    for (i, p) in packets.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str("{\"id\":");
        push_json_str(&mut out, &p.obligation_id);
        out.push_str(",\"fn\":");
        push_json_str(&mut out, &p.fn_name);
        out.push_str(",\"kind\":");
        push_json_str(&mut out, p.kind);
        let _ = write!(out, ",\"line\":{},\"col\":{},\"goal\":", p.line, p.col);
        push_json_str(&mut out, &p.goal);
        out.push_str(",\"status\":");
        push_json_str(&mut out, p.classification.as_str());
        out.push_str(",\"missingBridge\":");
        push_json_str(&mut out, &p.missing_bridge);
        out.push_str(",\"knownFacts\":[");
        for (j, f) in p.known_facts.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            push_json_str(&mut out, f);
        }
        out.push_str("],\"vertex\":{");
        for (j, (k, v)) in p.vertex.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            push_json_str(&mut out, k);
            let _ = write!(out, ":{v}");
        }
        out.push_str("},\"suggestedPatches\":[");
        for (j, sp) in p.suggested_patches.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            out.push_str("{\"editClass\":");
            push_json_str(&mut out, sp.edit_class);
            out.push_str(",\"patch\":");
            push_json_str(&mut out, &sp.patch);
            out.push_str(",\"rationale\":");
            push_json_str(&mut out, &sp.rationale);
            out.push('}');
        }
        out.push_str("]}");
    }
    out.push_str("]}");
    out
}

/// Format verified facts at a given source line (`--facts-at <line>`).
pub fn format_facts_at_line(snapshots: &[LineFacts], target_line: u32) -> String {
    let mut best: Option<&LineFacts> = None;
    for s in snapshots {
        if s.line == target_line {
            best = Some(s);
            break;
        }
        if s.line <= target_line && best.is_none_or(|b| s.line >= b.line) {
            best = Some(s);
        }
    }
    let Some(snap) = best else {
        return format!("No verified DBM facts recorded near line {target_line}.\n");
    };
    let mut out = format!(
        "ibex-ts facts @ line {} (fn `{}`):\n",
        snap.line, snap.fn_name
    );
    if snap.facts.is_empty() {
        out.push_str("  (top — no tight scalar/relational bounds)\n");
    } else {
        for f in &snap.facts {
            let _ = writeln!(out, "  • {f}");
        }
    }
    out
}

/// 1-round Template Houdini: given an entry state and a loop-step closure, test simple candidate
/// zone atoms (`0 <= v`, `v <= len`, `v <= param`) and return the maximal inductive subset!
pub(crate) fn run_template_houdini<F>(
    entry: &Dbm,
    vmap: &FnVarMap,
    step_fn: &mut F,
) -> Vec<String>
where
    F: FnMut(&Dbm) -> Dbm,
{
    if entry.is_bottom() {
        return Vec::new();
    }
    // Candidate atomic constraints: (lhs_var, rhs_var, bound_c, display_text) meaning `x_lhs - x_rhs <= c`.
    let mut cands: Vec<(usize, usize, i128, String)> = Vec::new();
    for (&_lid, &v) in &vmap.local_var {
        let name = &vmap.names[v];
        // `0 <= v` (`V0 - v <= 0`)
        if entry.diff_upper(0, v).is_some_and(|c| c <= 0) {
            cands.push((0, v, 0, format!("{name} >= 0")));
        }
        for &lv in vmap.len_var.values() {
            let lname = &vmap.names[lv];
            if entry.diff_upper(v, lv).is_some_and(|c| c <= 0) {
                cands.push((v, lv, 0, format!("{name} <= {lname}")));
            }
        }
    }
    cands.truncate(24);
    if cands.is_empty() {
        return Vec::new();
    }

    // Eliminate non-inductive candidates iteratively (standard Houdini loop, <= 8 rounds).
    let mut active: Vec<bool> = vec![true; cands.len()];
    for _ in 0..8 {
        let mut assume = Dbm::top(entry.len());
        for (i, &(a, b, c, _)) in cands.iter().enumerate() {
            if active[i] {
                assume.add_diff(a, b, c);
            }
        }
        if assume.is_bottom() {
            return Vec::new();
        }
        let post = step_fn(&assume);
        let mut dropped = false;
        for (i, &(a, b, c, _)) in cands.iter().enumerate() {
            if active[i] && !post.diff_upper(a, b).is_some_and(|d| d <= c) {
                active[i] = false;
                dropped = true;
            }
        }
        if !dropped {
            break;
        }
    }

    cands
        .into_iter()
        .enumerate()
        .filter_map(|(i, (_, _, _, text))| active[i].then_some(text))
        .take(4)
        .collect()
}
