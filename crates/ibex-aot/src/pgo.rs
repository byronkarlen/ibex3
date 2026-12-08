//! `.folded` PGO fuel-profile parsing with native-leaf skipping, caller/callee
//! edge weight propagation, and PGO `Tier::Full` promotion (`LLP 0021.003`).
//!
//! @ref LLP 0021.003#2-settled-design-post-5-seat-panel — .folded parser, edge propagation & PGO Tier::Full promotion

use crate::analyze::FuncAnalysis;
use crate::select::{ProfileFrameKey, SelectionManifest};
use std::collections::BTreeMap;

/// Parse a structured JS `.folded` frame `"fn_name (url:line:col)"` or `"fn_name (url)"`.
/// Returns `None` for `(root)`, `[native]...`, and bare native builtin names emitted by
/// `ibex-inspect/src/profiler.rs` (such as `"Object.keys"`, `"RegExp.prototype.test"`, `"call"`).
fn parse_js_folded_frame(frame: &str) -> Option<ProfileFrameKey> {
    if frame.is_empty()
        || frame == "(root)"
        || frame == "(runtime)"
        || frame.starts_with("[native]")
    {
        return None;
    }
    let (name_part, loc_rest) = frame.rsplit_once(" (")?;
    let loc = loc_rest.strip_suffix(')')?;
    if loc == "[native]" || loc.is_empty() {
        return None;
    }
    let name = name_part.trim().to_owned();
    let mut rev = loc.rsplitn(3, ':');
    let (url, line_number) = match (rev.next(), rev.next(), rev.next()) {
        (Some(_col), Some(line_s), Some(u)) if line_s.parse::<i64>().is_ok() => {
            let l1 = line_s.parse::<i64>().unwrap_or(0);
            let u_clean = if u == "<anonymous>" { "" } else { u };
            (u_clean.to_owned(), if l1 > 0 { l1 - 1 } else { -1 })
        }
        _ => (loc.to_owned(), -1),
    };
    Some(ProfileFrameKey {
        name,
        url,
        line_number,
    })
}

/// Parse a deterministic collapsed flamegraph `.folded` fuel profile (`stack_a;stack_b weight`).
///
/// Key properties (`LLP 0021.003`):
/// 1. Positively identifies JS frames (`"name (loc)"`), skipping bare native leaves
///    (`"Object.keys"`, `"RegExp.prototype.test"`, `"call"`, etc.) so fuel rolls back to
///    the enclosing JS caller instead of being discarded or creating unmatched selectors.
/// 2. Falls back to the innermost non-`(root)` non-`[native]` bare name ONLY when a stack
///    contains zero structured JS frames (preserves synthetic unit-test `.folded` manifests).
/// 3. Propagates decayed caller/callee edge weight (`w / 4` to direct JS caller, `w / 16`
///    to grandparent) so hot caller/callee pairs co-pack as AOT->AOT without stranding loops
///    across the interpreter seam.
pub(crate) fn parse_folded_profile(text: &str) -> Result<SelectionManifest, String> {
    let mut weights: BTreeMap<String, u64> = BTreeMap::new();
    let mut profile_weights: BTreeMap<ProfileFrameKey, u64> = BTreeMap::new();
    let mut call_edges: BTreeMap<(ProfileFrameKey, ProfileFrameKey), u64> = BTreeMap::new();
    let mut parsed_any = false;

    for raw_line in text.lines() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let Some((stack, w_str)) = line.rsplit_once(' ') else {
            return Err(format!(
                "invalid .folded profile line (missing weight): {line}"
            ));
        };
        let w: u64 = w_str
            .trim()
            .parse()
            .map_err(|_| format!("invalid .folded weight \"{w_str}\""))?;
        if w == 0 {
            continue;
        }
        parsed_any = true;

        let js_frames: Vec<ProfileFrameKey> = stack
            .split(';')
            .map(str::trim)
            .filter_map(parse_js_folded_frame)
            .collect();

        if let Some(leaf) = js_frames.last() {
            *profile_weights.entry(leaf.clone()).or_insert(0) += w;
            // Record ONLY the immediate (direct_caller -> leaf) JS edge so tight hot caller/callee
            // pairs co-pack AOT->AOT without inflating recursive outer dispatch wrappers.
            if js_frames.len() >= 2 {
                let caller = &js_frames[js_frames.len() - 2];
                if caller != leaf {
                    *call_edges
                        .entry((caller.clone(), leaf.clone()))
                        .or_insert(0) += w;
                }
            }
        } else {
            // Synthetic `.folded` stacks without `(file:line:col)` locations.
            let bare_leaf = stack.rsplit(';').map(str::trim).find(|f| {
                !f.is_empty()
                    && *f != "(root)"
                    && *f != "(runtime)"
                    && !f.starts_with("[native]")
            });
            if let Some(frame) = bare_leaf {
                *weights.entry(frame.to_owned()).or_insert(0) += w;
            }
        }
    }
    if !parsed_any {
        return Err("empty .folded fuel profile".to_owned());
    }
    Ok(SelectionManifest {
        weights,
        profile_weights,
        call_edges,
    })
}

/// Propagate 12.5% of immediate hot JS `(caller -> leaf)` edge weights to non-entry callers/callees
/// so hot call clusters co-pack as AOT->AOT with minimal interpreter seam crossings (`LLP 0021.003`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn apply_call_edge_bonuses(
    manifest: &SelectionManifest,
    fn_names: &[String],
    fn_lines: &[std::collections::BTreeSet<i64>],
    source_file: Option<&str>,
    entry_func: u32,
    eligible: &[bool],
    weights: &mut [u64],
    candidate_mask: &mut [bool],
) {
    if manifest.call_edges.is_empty() {
        return;
    }
    let resolve_key = |key: &ProfileFrameKey| -> Option<usize> {
        let mut best: Option<(u8, usize)> = None;
        for (id, name) in fn_names.iter().enumerate() {
            if !eligible[id] || id as u32 == entry_func {
                continue;
            }
            if !key.url.is_empty()
                && let Some(sf) = source_file
                && !(sf == key.url || sf.ends_with(&key.url) || key.url.ends_with(sf))
            {
                continue;
            }
            let is_anon =
                name.is_empty() || name == "<arrow>" || name == "<anonymous>";
            let line_hit = key.line_number >= 0 && fn_lines[id].contains(&key.line_number);
            let name_hit = !is_anon && !key.name.is_empty() && name == &key.name;
            let score = match (name_hit, line_hit) {
                (true, true) => 3,
                (false, true) if key.name.is_empty() || key.name.starts_with('<') => 2,
                (true, false) if key.line_number < 0 => 1,
                _ => 0,
            };
            if score > 0 && best.is_none_or(|(bs, _)| score > bs) {
                best = Some((score, id));
            }
        }
        best.map(|(_, id)| id)
    };

    for ((caller_k, callee_k), &edge_w) in &manifest.call_edges {
        let bonus = edge_w >> 3;
        if bonus == 0 {
            continue;
        }
        let caller_id = resolve_key(caller_k);
        let callee_id = resolve_key(callee_k);
        if let (Some(cr), Some(ce)) = (caller_id, callee_id)
            && cr != ce
        {
            weights[cr] = weights[cr].saturating_add(bonus);
            candidate_mask[cr] = true;
            // Also gently reinforce direct callees of hot callers so they stay AOT->AOT.
            let callee_bonus = edge_w >> 4;
            if callee_bonus > 0 {
                weights[ce] = weights[ce].saturating_add(callee_bonus);
                candidate_mask[ce] = true;
            }
        }
    }
}

/// Promote the hottest PGO-selected functions directly to true `Tier::Full` (`frame_backed = false`,
/// inline helpers, inline 4-way PICs) while respecting the 48-reg / 2048-byte / 64-label caps.
///
/// The selective AOT planner subsequently measures the exact `.o` `.text` size and packs strictly
/// within `--aot-text-budget-kb`.
pub(crate) fn compute_hot_full_mask(
    analyses: &[Option<FuncAnalysis>],
    weights: &[u64],
    candidate_mask: &[bool],
    has_feedback: bool,
) -> Option<Vec<bool>> {
    let nf = analyses.len();
    let total_weight: u64 = (0..nf)
        .filter(|&i| candidate_mask[i])
        .map(|i| weights[i])
        .sum();
    if total_weight == 0 {
        return None;
    }

    let max_regs = 32;
    let max_code = 512;
    let max_labels = 24;
    let max_promoted = if has_feedback { 12 } else { 8 };
    let max_bc_budget = if has_feedback { 3072 } else { 2048 };

    let mut eligible: Vec<(u64, usize)> = Vec::new();
    for id in 0..nf {
        if !candidate_mask[id] || weights[id] == 0 {
            continue;
        }
        let Some(fa) = analyses[id].as_ref() else {
            continue;
        };
        if (fa.meta.num_regs as usize) <= max_regs
            && fa.meta.code_len <= max_code
            && fa.label_pcs.len() <= max_labels
        {
            eligible.push((weights[id], id));
        }
    }
    if eligible.is_empty() {
        return None;
    }
    eligible.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

    let target_weight = (total_weight.saturating_mul(80)) / 100;
    let mut mask = vec![false; nf];
    let mut acc = 0u64;
    let mut promoted_new = 0usize;
    let mut promoted_bc_bytes = 0usize;
    for (rank, (w, id)) in eligible.into_iter().enumerate() {
        if rank >= max_promoted || (rank > 0 && acc >= target_weight) {
            break;
        }
        let bc_len = analyses[id].as_ref().map_or(0usize, |fa| fa.meta.code_len as usize);
        let already_full = analyses[id]
            .as_ref()
            .is_some_and(crate::emit::is_full_tier);
        if !already_full && promoted_bc_bytes + bc_len > max_bc_budget {
            continue;
        }
        mask[id] = true;
        acc = acc.saturating_add(w);
        if !already_full {
            promoted_new += 1;
            promoted_bc_bytes += bc_len;
        }
    }
    (promoted_new > 0).then_some(mask)
}
