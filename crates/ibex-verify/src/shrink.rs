//! Generic bounded delta-debugging (`ddmin`) shrinker over discrete sequences and
//! `ReplayValue` counterexamples (`LLP 0018.000 §2.4`).
//!
//! @ref LLP 0018.000#24-finding-verifyreport-json-ddmin-shrinker--ibex3-verify-cli — bounded ddmin shrinker

use crate::verify_rt::ReplayValue;

/// Shrink a failing vector `items` using classic bounded `ddmin` (at most `max_trials` predicate
/// calls). `fails` returns `true` if the candidate slice still reproduces the failure.
pub fn ddmin_slice<T: Clone>(
    items: &[T],
    max_trials: usize,
    mut fails: impl FnMut(&[T]) -> bool,
) -> Vec<T> {
    let mut cur = items.to_vec();
    if cur.len() <= 1 || max_trials == 0 {
        return cur;
    }
    let mut trials = 0usize;
    let mut n = 2usize;
    while cur.len() >= 2 && trials < max_trials {
        let chunk_len = cur.len().div_ceil(n);
        let mut reduced = false;

        // 1. Try single chunks first (rapidly halves large inputs!).
        let mut start = 0;
        while start < cur.len() && trials < max_trials {
            let end = (start + chunk_len).min(cur.len());
            let subset = &cur[start..end];
            if subset.len() < cur.len() {
                trials += 1;
                if fails(subset) {
                    cur = subset.to_vec();
                    n = 2;
                    reduced = true;
                    break;
                }
            }
            start = end;
        }
        if reduced {
            continue;
        }

        // 2. Try complements (removing one chunk at a time).
        start = 0;
        while start < cur.len() && trials < max_trials {
            let end = (start + chunk_len).min(cur.len());
            let mut complement = Vec::with_capacity(cur.len() - (end - start));
            complement.extend_from_slice(&cur[..start]);
            complement.extend_from_slice(&cur[end..]);
            if !complement.is_empty() && complement.len() < cur.len() {
                trials += 1;
                if fails(&complement) {
                    cur = complement;
                    n = n.saturating_sub(1).max(2);
                    reduced = true;
                    break;
                }
            }
            start = end;
        }
        if reduced {
            continue;
        }

        if n >= cur.len() {
            break;
        }
        n = (n * 2).min(cur.len());
    }
    // Final check: does the empty slice already fail?
    if !cur.is_empty() && trials < max_trials && fails(&[]) {
        return Vec::new();
    }
    cur
}

/// Shrink a failing [`ReplayValue`] structurally (numbers toward 0, strings toward `""`, arrays
/// via `ddmin_slice`, object fields recursively) within `max_trials`.
pub fn shrink_replay_value(
    initial: &ReplayValue,
    max_trials: usize,
    mut fails: impl FnMut(&ReplayValue) -> bool,
) -> ReplayValue {
    let mut budget = max_trials;
    shrink_rv_inner(initial, &mut budget, &mut fails)
}

fn shrink_rv_inner(
    cur: &ReplayValue,
    budget: &mut usize,
    fails: &mut dyn FnMut(&ReplayValue) -> bool,
) -> ReplayValue {
    if *budget == 0 {
        return cur.clone();
    }
    match cur {
        ReplayValue::NumberBits(bits) => {
            let n = f64::from_bits(*bits);
            if !n.is_finite() || n == 0.0 {
                return cur.clone();
            }
            let mut best = n;
            for cand in [0.0, 1.0, -1.0, n.trunc()] {
                if *budget == 0 {
                    break;
                }
                if cand.to_bits() == best.to_bits() {
                    continue;
                }
                *budget -= 1;
                let rv = ReplayValue::NumberBits(cand.to_bits());
                if fails(&rv) {
                    best = cand;
                    if best == 0.0 {
                        return rv;
                    }
                }
            }
            // Binary search toward 0 for integer/finite numbers.
            for _ in 0..16 {
                if *budget == 0 || best.abs() <= 1.0 {
                    break;
                }
                let half = (best / 2.0).trunc();
                if half.to_bits() == best.to_bits() {
                    break;
                }
                *budget -= 1;
                let rv = ReplayValue::NumberBits(half.to_bits());
                if fails(&rv) {
                    best = half;
                } else {
                    break;
                }
            }
            ReplayValue::NumberBits(best.to_bits())
        }
        ReplayValue::String(s) => {
            if s.is_empty() {
                return cur.clone();
            }
            *budget -= 1;
            let empty = ReplayValue::String(String::new());
            if fails(&empty) {
                return empty;
            }
            let chars: Vec<char> = s.chars().collect();
            let sub_budget = (*budget).min(64);
            let mut used = 0usize;
            let shrunk = ddmin_slice(&chars, sub_budget, |slice| {
                used += 1;
                let cand: String = slice.iter().collect();
                fails(&ReplayValue::String(cand))
            });
            *budget = budget.saturating_sub(used);
            ReplayValue::String(shrunk.into_iter().collect())
        }
        ReplayValue::Array(items) => {
            let sub_budget = (*budget).min(64);
            let mut used = 0usize;
            let mut cur_items = ddmin_slice(items, sub_budget, |slice| {
                used += 1;
                fails(&ReplayValue::Array(slice.to_vec()))
            });
            *budget = budget.saturating_sub(used);
            for i in 0..cur_items.len() {
                if *budget == 0 {
                    break;
                }
                let orig = cur_items[i].clone();
                let prefix = cur_items[..i].to_vec();
                let suffix = cur_items[i + 1..].to_vec();
                let mut elem_check = |cand: &ReplayValue| {
                    let mut arr = Vec::with_capacity(prefix.len() + 1 + suffix.len());
                    arr.extend_from_slice(&prefix);
                    arr.push(cand.clone());
                    arr.extend_from_slice(&suffix);
                    fails(&ReplayValue::Array(arr))
                };
                cur_items[i] = shrink_rv_inner(&orig, budget, &mut elem_check);
            }
            ReplayValue::Array(cur_items)
        }
        ReplayValue::Object(entries) => {
            let mut cur_entries = entries.clone();
            for i in 0..cur_entries.len() {
                if *budget == 0 {
                    break;
                }
                let key = cur_entries[i].0.clone();
                let orig = cur_entries[i].1.clone();
                let prefix = cur_entries[..i].to_vec();
                let suffix = cur_entries[i + 1..].to_vec();
                let mut field_check = |cand: &ReplayValue| {
                    let mut obj = Vec::with_capacity(prefix.len() + 1 + suffix.len());
                    obj.extend_from_slice(&prefix);
                    obj.push((key.clone(), cand.clone()));
                    obj.extend_from_slice(&suffix);
                    fails(&ReplayValue::Object(obj))
                };
                cur_entries[i].1 = shrink_rv_inner(&orig, budget, &mut field_check);
            }
            ReplayValue::Object(cur_entries)
        }
        _ => cur.clone(),
    }
}
