//! Bounded pre-compiled ASCII DFA for linear-time RegExp execution (`LLP 0023`).
//!
//! Compiles pure-regular patterns (no captures > 1, no backreferences, no lookarounds,
//! no word boundaries, non-multiline, `!(unicode && icase)`) into a compact immutable
//! 64-state ASCII DFA (`trans: Box<[[u8; 128]]>`).
//!
//! Soundness invariants:
//! - Guaranteed O(N) linear time (bounded state count <= 64; unanchored `find_next` bails to
//!   BitState/NFA if a single failed start probe scans > 16 bytes, preventing O(N^2) DoS).
//! - Preserves JS leftmost-first semantics: `exact_end` is true ONLY when the DFA's longest
//!   match end is provably identical to ECMA-262 leftmost-first (`anchored_end`, prefix-free
//!   accepting states, or pure greedy chains without user alternations). For non-`/g`,
//!   non-`/y` `test`, boolean match existence is always exact even when `exact_end == false`.
//! - Bails cleanly (`None`) to BitState/NFA upon encountering any non-ASCII byte `>= 128`
//!   whenever `bail_non_ascii` is true.
//! - Charges deterministic fuel via `steps_left` identical across interpreter and AOT.

use crate::regexp::{
    CompiledRegExp, FLAG_I, FLAG_M, FLAG_S, FLAG_U, Op, RegExpError, is_digit, is_space, is_word,
};
use std::collections::HashMap;

const MAX_NFA_NODES: usize = 64;
const MAX_DFA_STATES: usize = 64;
const DEAD: u8 = 0xFF;

#[derive(Clone)]
enum NfaNode {
    Match,
    EndAnchor(usize),
    Eps(usize),
    Eps2(usize, usize),
    Mask([u64; 2], usize),
}

#[derive(Clone, Debug)]
pub(crate) struct AsciiDfa {
    trans: Box<[[u8; 128]]>,
    /// Bit `s` is set iff state `s` accepts at any input position.
    accept: u64,
    /// Bit `s` is set iff state `s` accepts only at end-of-input (`pos == len`).
    accept_eof: u64,
    /// Start-byte bitmask for fast unanchored skipping (`trans[0][b] != DEAD`).
    first_mask: [u64; 2],
    pub(crate) anchored_start: bool,
    pub(crate) exact_end: bool,
    pub(crate) bail_non_ascii: bool,
}

impl AsciiDfa {
    #[inline]
    pub(crate) fn tracked_bytes(&self) -> usize {
        self.trans.len() * 128
    }

    #[inline(always)]
    fn is_accept(&self, st: u8) -> bool {
        st < 64 && ((self.accept >> st) & 1) != 0
    }

    #[inline(always)]
    fn is_accept_eof(&self, st: u8) -> bool {
        st < 64 && ((self.accept_eof >> st) & 1) != 0
    }

    #[inline(always)]
    fn first_allows(&self, b: u8) -> bool {
        ((self.first_mask[(b >> 6) as usize] >> (b & 63)) & 1) != 0
    }

    /// Attempt to match starting strictly at `start_pos`.
    /// Returns:
    /// - `None` if a non-ASCII byte requires fallback to NFA/BitState,
    /// - `Some(Err(BudgetExceeded))` on fuel exhaustion,
    /// - `Some(Ok(Some(end)))` on match (when `need_exact_end`, caller must ensure `self.exact_end`),
    /// - `Some(Ok(None))` on proven no-match at `start_pos`.
    #[inline]
    fn run_at(
        &self,
        hay: &[u8],
        start_pos: usize,
        stop_on_first_accept: bool,
        steps_left: &mut usize,
    ) -> Option<Result<Option<usize>, RegExpError>> {
        let len = hay.len();
        let mut st: u8 = 0;
        let mut last_acc: Option<usize> = if self.is_accept(0) || (start_pos == len && self.is_accept_eof(0)) {
            if stop_on_first_accept {
                return Some(Ok(Some(start_pos)));
            }
            Some(start_pos)
        } else {
            None
        };
        let mut p = start_pos;
        while p < len {
            let b = hay[p];
            if b >= 128 {
                if self.bail_non_ascii {
                    return None;
                }
                break;
            }
            let next = unsafe { *self.trans.get_unchecked(st as usize).get_unchecked(b as usize) };
            if next == DEAD {
                break;
            }
            st = next;
            p += 1;
            if self.is_accept(st) {
                if stop_on_first_accept {
                    let cost = ((p - start_pos) >> 3).max(1);
                    if *steps_left < cost {
                        *steps_left = 0;
                        return Some(Err(RegExpError::BudgetExceeded));
                    }
                    *steps_left -= cost;
                    return Some(Ok(Some(p)));
                }
                last_acc = Some(p);
            }
        }
        if p == len && self.is_accept_eof(st) {
            last_acc = Some(len);
        }
        let cost = ((p - start_pos) >> 3).max(1);
        if *steps_left < cost {
            *steps_left = 0;
            return Some(Err(RegExpError::BudgetExceeded));
        }
        *steps_left -= cost;
        Some(Ok(last_acc))
    }

    /// Fast `test` / `exec` span finder on Latin-1 input.
    /// When `need_exact_span` is true (used by `exec`, `/g`/`/y` `test`, `replace`), requires
    /// `self.exact_end` whenever a match could occur.
    pub(crate) fn find_latin1(
        &self,
        hay: &[u8],
        start_pos: usize,
        sticky: bool,
        need_exact_span: bool,
        steps_left: &mut usize,
    ) -> Option<Result<Option<(usize, usize)>, RegExpError>> {
        if need_exact_span && !self.exact_end {
            return None;
        }
        let len = hay.len();
        if start_pos > len {
            return Some(Ok(None));
        }
        if sticky || self.anchored_start {
            if self.anchored_start && start_pos != 0 {
                return Some(Ok(None));
            }
            return match self.run_at(hay, start_pos, !need_exact_span, steps_left)? {
                Ok(Some(end)) => Some(Ok(Some((start_pos, end)))),
                Ok(None) => Some(Ok(None)),
                Err(e) => Some(Err(e)),
            };
        }
        let nullable = self.is_accept(0);
        let mut pos = start_pos;
        let mut failed_probe_budget = 64usize;
        while pos <= len {
            if !nullable && pos < len {
                let b = hay[pos];
                if b >= 128 {
                    if self.bail_non_ascii {
                        return None;
                    }
                    pos += 1;
                    continue;
                }
                if !self.first_allows(b) {
                    pos += 1;
                    continue;
                }
            }
            let before_steps = *steps_left;
            match self.run_at(hay, pos, !need_exact_span, steps_left)? {
                Ok(Some(end)) => {
                    let scan_cost = (pos - start_pos) >> 4;
                    if scan_cost > 0 {
                        if *steps_left < scan_cost {
                            *steps_left = 0;
                            return Some(Err(RegExpError::BudgetExceeded));
                        }
                        *steps_left -= scan_cost;
                    }
                    return Some(Ok(Some((pos, end))));
                }
                Ok(None) => {
                    let spent = before_steps.saturating_sub(*steps_left);
                    if spent > 2 {
                        if failed_probe_budget <= spent {
                            return None; // avoid O(N^2) on repeated long failed prefixes; BitState is O(N)
                        }
                        failed_probe_budget -= spent;
                    }
                }
                Err(e) => return Some(Err(e)),
            }
            pos += 1;
        }
        let tail_cost = ((len - start_pos) >> 4).max(1);
        if *steps_left < tail_cost {
            *steps_left = 0;
            return Some(Err(RegExpError::BudgetExceeded));
        }
        *steps_left -= tail_cost;
        Some(Ok(None))
    }
}

#[inline]
fn set_bit(m: &mut [u64; 2], b: u8) {
    m[(b >> 6) as usize] |= 1u64 << (b & 63);
}

#[inline]
fn ascii_mask_for_dot(dot_all: bool) -> [u64; 2] {
    let mut m = [u64::MAX, u64::MAX];
    if !dot_all {
        m[0] &= !((1u64 << b'\n') | (1u64 << b'\r'));
    }
    m
}

#[inline]
fn ascii_mask_for_pred<F: Fn(u16) -> bool>(f: F, neg: bool) -> [u64; 2] {
    let mut m = [0u64; 2];
    for b in 0..128u8 {
        let hit = f(b as u16);
        if if neg { !hit } else { hit } {
            set_bit(&mut m, b);
        }
    }
    m
}

/// Build a bounded pre-compiled 64-state ASCII DFA for `c`, or `None` if unsupported or > 64 states.
pub(crate) fn build_ascii_dfa(c: &CompiledRegExp) -> Option<AsciiDfa> {
    let icase = (c.flags & FLAG_I) != 0;
    let multiline = (c.flags & FLAG_M) != 0;
    let dot_all = (c.flags & FLAG_S) != 0;
    let unicode = (c.flags & FLAG_U) != 0;
    if c.num_captures > 1 || multiline || (unicode && icase) || c.ops.is_empty() || c.ops.len() > 56 {
        return None;
    }

    let mut nodes: Vec<NfaNode> = Vec::with_capacity(c.ops.len() + 8);
    let mut op_to_node: Vec<usize> = vec![usize::MAX; c.ops.len()];
    let mut anchored_start = false;
    let mut bail_non_ascii = unicode;
    let mut saw_user_split = false;

    // Pass 1: allocate primary node per op (and check eligibility).
    for (pc, op) in c.ops.iter().enumerate() {
        if nodes.len() >= MAX_NFA_NODES {
            return None;
        }
        match op {
            Op::AnchorStart => {
                // Allow leading `^` only at pc 0 or right after `Save(0)`.
                if pc == 0 || (pc == 1 && matches!(c.ops[0], Op::Save(0))) {
                    anchored_start = true;
                    op_to_node[pc] = nodes.len();
                    nodes.push(NfaNode::Eps(usize::MAX));
                } else {
                    return None;
                }
            }
            Op::AnchorEnd => {
                op_to_node[pc] = nodes.len();
                nodes.push(NfaNode::EndAnchor(usize::MAX));
            }
            Op::Save(_) => {
                op_to_node[pc] = nodes.len();
                nodes.push(NfaNode::Eps(usize::MAX));
            }
            Op::Match => {
                op_to_node[pc] = nodes.len();
                nodes.push(NfaNode::Match);
            }
            Op::Jump(_) => {
                op_to_node[pc] = nodes.len();
                nodes.push(NfaNode::Eps(usize::MAX));
            }
            Op::Split(a, b) => {
                // Only greedy single-atom optional `Split(pc+1, pc+2)` where `pc+2` is
                // `Save(1)`/`Match`/`AnchorEnd` is trivially exact-end; any general `Split`
                // marks `saw_user_split = true`.
                let is_tail_greedy_opt = *a == pc + 1
                    && *b == pc + 2
                    && matches!(
                        c.ops.get(pc + 1),
                        Some(Op::Lit(_) | Op::Class(_) | Op::Dot | Op::Digit(_) | Op::Word(_) | Op::Space(_))
                    )
                    && matches!(c.ops.get(*b), Some(Op::Save(1) | Op::Match | Op::AnchorEnd));
                if !is_tail_greedy_opt {
                    saw_user_split = true;
                }
                op_to_node[pc] = nodes.len();
                nodes.push(NfaNode::Eps2(usize::MAX, usize::MAX));
            }
            Op::Lit(u) => {
                if *u >= 128 {
                    return None;
                }
                let mut m = [0u64; 2];
                let b = *u as u8;
                set_bit(&mut m, b);
                if icase {
                    if b.is_ascii_lowercase() {
                        set_bit(&mut m, b - 32);
                    } else if b.is_ascii_uppercase() {
                        set_bit(&mut m, b + 32);
                    }
                }
                op_to_node[pc] = nodes.len();
                nodes.push(NfaNode::Mask(m, usize::MAX));
            }
            Op::LitBytes(bs) => {
                if bs.is_empty() || nodes.len() + bs.len() > MAX_NFA_NODES {
                    return None;
                }
                let first = nodes.len();
                op_to_node[pc] = first;
                for (i, &b) in bs.iter().enumerate() {
                    if b >= 128 {
                        return None;
                    }
                    let mut m = [0u64; 2];
                    set_bit(&mut m, b);
                    if icase {
                        if b.is_ascii_lowercase() {
                            set_bit(&mut m, b - 32);
                        } else if b.is_ascii_uppercase() {
                            set_bit(&mut m, b + 32);
                        }
                    }
                    let next = if i + 1 < bs.len() { first + i + 1 } else { usize::MAX };
                    nodes.push(NfaNode::Mask(m, next));
                }
            }
            Op::Dot => {
                bail_non_ascii = true;
                op_to_node[pc] = nodes.len();
                nodes.push(NfaNode::Mask(ascii_mask_for_dot(dot_all), usize::MAX));
            }
            Op::Digit(neg) => {
                if *neg {
                    bail_non_ascii = true;
                }
                op_to_node[pc] = nodes.len();
                nodes.push(NfaNode::Mask(ascii_mask_for_pred(is_digit, *neg), usize::MAX));
            }
            Op::Word(neg) => {
                if *neg {
                    bail_non_ascii = true;
                }
                op_to_node[pc] = nodes.len();
                nodes.push(NfaNode::Mask(ascii_mask_for_pred(is_word, *neg), usize::MAX));
            }
            Op::Space(neg) => {
                bail_non_ascii = true;
                op_to_node[pc] = nodes.len();
                nodes.push(NfaNode::Mask(ascii_mask_for_pred(is_space, *neg), usize::MAX));
            }
            Op::Class(cid) => {
                let cls = &c.classes[*cid as usize];
                if cls.negated
                    || !cls.ranges.is_empty()
                    || !cls.astral_ranges.is_empty()
                    || !cls.unicode_props.is_empty()
                    || cls.specials != 0
                {
                    bail_non_ascii = true;
                }
                let mut m = [0u64; 2];
                for b in 0..128u8 {
                    if cls.matches(b as u16, icase) {
                        set_bit(&mut m, b);
                    }
                }
                op_to_node[pc] = nodes.len();
                nodes.push(NfaNode::Mask(m, usize::MAX));
            }
            Op::GreedyClass(cid, min)
            | Op::PossessiveClass(cid, min) => {
                if *min > 4 || nodes.len() + min + 2 > MAX_NFA_NODES {
                    return None;
                }
                let cls = &c.classes[*cid as usize];
                if cls.negated
                    || !cls.ranges.is_empty()
                    || !cls.astral_ranges.is_empty()
                    || !cls.unicode_props.is_empty()
                    || cls.specials != 0
                {
                    bail_non_ascii = true;
                }
                let mut m = [0u64; 2];
                for b in 0..128u8 {
                    if cls.matches(b as u16, icase) {
                        set_bit(&mut m, b);
                    }
                }
                op_to_node[pc] = push_greedy_mask(&mut nodes, m, *min);
            }
            Op::GreedyDot(min) | Op::PossessiveDot(min) => {
                if *min > 4 || nodes.len() + min + 2 > MAX_NFA_NODES {
                    return None;
                }
                bail_non_ascii = true;
                op_to_node[pc] = push_greedy_mask(&mut nodes, ascii_mask_for_dot(dot_all), *min);
            }
            Op::GreedyDigit(neg, min) => {
                if *min > 4 || nodes.len() + min + 2 > MAX_NFA_NODES {
                    return None;
                }
                if *neg {
                    bail_non_ascii = true;
                }
                op_to_node[pc] = push_greedy_mask(&mut nodes, ascii_mask_for_pred(is_digit, *neg), *min);
            }
            Op::GreedyWord(neg, min) => {
                if *min > 4 || nodes.len() + min + 2 > MAX_NFA_NODES {
                    return None;
                }
                if *neg {
                    bail_non_ascii = true;
                }
                op_to_node[pc] = push_greedy_mask(&mut nodes, ascii_mask_for_pred(is_word, *neg), *min);
            }
            Op::GreedySpace(neg, min) => {
                if *min > 4 || nodes.len() + min + 2 > MAX_NFA_NODES {
                    return None;
                }
                bail_non_ascii = true;
                op_to_node[pc] = push_greedy_mask(&mut nodes, ascii_mask_for_pred(is_space, *neg), *min);
            }
            _ => return None,
        }
    }
    if nodes.len() > MAX_NFA_NODES {
        return None;
    }

    // Pass 2: patch fallthrough & jump/split targets.
    for (pc, op) in c.ops.iter().enumerate() {
        let next_node = if pc + 1 < c.ops.len() {
            op_to_node[pc + 1]
        } else {
            usize::MAX
        };
        let nid = op_to_node[pc];
        match op {
            Op::Jump(t) => {
                let tn = *op_to_node.get(*t)?;
                nodes[nid] = NfaNode::Eps(tn);
            }
            Op::Split(a, b) => {
                let na = *op_to_node.get(*a)?;
                let nb = *op_to_node.get(*b)?;
                nodes[nid] = NfaNode::Eps2(na, nb);
            }
            Op::LitBytes(bs) => {
                let last = nid + bs.len() - 1;
                if let NfaNode::Mask(_, ref mut dst) = nodes[last] {
                    *dst = next_node;
                }
            }
            Op::GreedyClass(_, min)
            | Op::PossessiveClass(_, min)
            | Op::GreedyDot(min)
            | Op::PossessiveDot(min)
            | Op::GreedyDigit(_, min)
            | Op::GreedyWord(_, min)
            | Op::GreedySpace(_, min) => {
                let split_id = nid + *min;
                if let NfaNode::Eps2(_, ref mut out_dst) = nodes[split_id] {
                    *out_dst = next_node;
                }
            }
            Op::Match => {}
            _ => match nodes[nid] {
                NfaNode::Eps(ref mut d)
                | NfaNode::EndAnchor(ref mut d)
                | NfaNode::Mask(_, ref mut d) => *d = next_node,
                _ => {}
            },
        }
    }

    // Helper: epsilon closure over 64-bit NFA state sets, separating normal vs EOF-anchored match.
    let eps_closure = |mut set: u64| -> (u64, bool, bool) {
        let mut work = set;
        let mut is_acc = false;
        let mut eof_seeds = 0u64;
        while work != 0 {
            let i = work.trailing_zeros() as usize;
            work &= work - 1;
            match nodes[i] {
                NfaNode::Match => is_acc = true,
                NfaNode::EndAnchor(d) => {
                    if d < nodes.len() {
                        eof_seeds |= 1u64 << d;
                    }
                }
                NfaNode::Eps(d) => {
                    if d < nodes.len() && ((set >> d) & 1) == 0 {
                        set |= 1u64 << d;
                        work |= 1u64 << d;
                    }
                }
                NfaNode::Eps2(a, b) => {
                    if a < nodes.len() && ((set >> a) & 1) == 0 {
                        set |= 1u64 << a;
                        work |= 1u64 << a;
                    }
                    if b < nodes.len() && ((set >> b) & 1) == 0 {
                        set |= 1u64 << b;
                        work |= 1u64 << b;
                    }
                }
                NfaNode::Mask(_, _) => {}
            }
        }
        let mut is_eof_acc = false;
        let mut eof_seen = eof_seeds;
        let mut eof_work = eof_seeds;
        while eof_work != 0 {
            let i = eof_work.trailing_zeros() as usize;
            eof_work &= eof_work - 1;
            match nodes[i] {
                NfaNode::Match => {
                    is_eof_acc = true;
                    break;
                }
                NfaNode::Eps(d) | NfaNode::EndAnchor(d) => {
                    if d < nodes.len() && ((eof_seen >> d) & 1) == 0 {
                        eof_seen |= 1u64 << d;
                        eof_work |= 1u64 << d;
                    }
                }
                NfaNode::Eps2(a, b) => {
                    if a < nodes.len() && ((eof_seen >> a) & 1) == 0 {
                        eof_seen |= 1u64 << a;
                        eof_work |= 1u64 << a;
                    }
                    if b < nodes.len() && ((eof_seen >> b) & 1) == 0 {
                        eof_seen |= 1u64 << b;
                        eof_work |= 1u64 << b;
                    }
                }
                NfaNode::Mask(_, _) => {}
            }
        }
        // Keep only Mask-consuming nodes in the canonical DFA state key (shrinks state count!).
        let mut key = 0u64;
        let mut s = set;
        while s != 0 {
            let i = s.trailing_zeros() as usize;
            s &= s - 1;
            if matches!(nodes[i], NfaNode::Mask(_, _)) {
                key |= 1u64 << i;
            }
        }
        (key, is_acc, is_eof_acc)
    };

    // Subset construction up to MAX_DFA_STATES (64).
    let (start_key, start_acc, start_eof) = eps_closure(1u64 << op_to_node[0]);
    let mut state_map: HashMap<(u64, bool, bool), u8> = HashMap::new();
    let mut state_keys: Vec<(u64, bool, bool)> = Vec::new();
    let mut trans: Vec<[u8; 128]> = Vec::new();
    let mut accept = 0u64;
    let mut accept_eof = 0u64;

    state_map.insert((start_key, start_acc, start_eof), 0);
    state_keys.push((start_key, start_acc, start_eof));
    trans.push([DEAD; 128]);
    if start_acc {
        accept |= 1;
    }
    if start_eof {
        accept_eof |= 1;
    }

    let mut q = 0usize;
    while q < state_keys.len() {
        let (mask_nodes, _, _) = state_keys[q];
        let mut row = [DEAD; 128];
        if mask_nodes != 0 {
            for (b, slot) in row.iter_mut().enumerate() {
                let word = b >> 6;
                let bit = 1u64 << (b & 63);
                let mut next_raw = 0u64;
                let mut m = mask_nodes;
                while m != 0 {
                    let i = m.trailing_zeros() as usize;
                    m &= m - 1;
                    if let NfaNode::Mask(ref bm, dst) = nodes[i]
                        && (bm[word] & bit) != 0
                        && dst < nodes.len()
                    {
                        next_raw |= 1u64 << dst;
                    }
                }
                if next_raw == 0 {
                    continue;
                }
                let next_tuple = eps_closure(next_raw);
                let next_id = if let Some(&id) = state_map.get(&next_tuple) {
                    id
                } else {
                    if state_keys.len() >= MAX_DFA_STATES {
                        return None;
                    }
                    let id = state_keys.len() as u8;
                    state_map.insert(next_tuple, id);
                    state_keys.push(next_tuple);
                    trans.push([DEAD; 128]);
                    if next_tuple.1 {
                        accept |= 1u64 << id;
                    }
                    if next_tuple.2 {
                        accept_eof |= 1u64 << id;
                    }
                    id
                };
                *slot = next_id;
            }
        }
        trans[q] = row;
        q += 1;
    }

    let mut first_mask = [0u64; 2];
    for b in 0..128u8 {
        if trans[0][b as usize] != DEAD {
            set_bit(&mut first_mask, b);
        }
    }

    let only_eof_accept = accept == 0 && accept_eof != 0;
    let is_prefix_free = (0..trans.len()).all(|s| {
        ((accept >> s) & 1) == 0 || trans[s].iter().all(|&t| t == DEAD)
    });
    let exact_end = only_eof_accept || is_prefix_free || !saw_user_split;

    Some(AsciiDfa {
        trans: trans.into_boxed_slice(),
        accept,
        accept_eof,
        first_mask,
        anchored_start,
        exact_end,
        bail_non_ascii,
    })
}

fn push_greedy_mask(nodes: &mut Vec<NfaNode>, mask: [u64; 2], min: usize) -> usize {
    let first = nodes.len();
    for i in 0..min {
        nodes.push(NfaNode::Mask(mask, first + i + 1));
    }
    let split_id = nodes.len();
    let loop_body = split_id + 1;
    nodes.push(NfaNode::Eps2(loop_body, usize::MAX));
    nodes.push(NfaNode::Mask(mask, split_id));
    first
}

/// Try `CompiledRegExp::dfa` on `RegExpInput::Latin1` for `exec_at_budgeted_with_scratch`.
#[inline]
pub(crate) fn try_dfa_exec_latin1(
    c: &CompiledRegExp,
    input: crate::regexp::RegExpInput<'_>,
    start_index: usize,
    step_budget: usize,
) -> Option<(Result<Option<crate::regexp::RegExpMatch>, RegExpError>, usize)> {
    let dfa = c.dfa.as_ref()?;
    let crate::regexp::RegExpInput::Latin1(hay) = input else {
        return None;
    };
    let sticky = (c.flags & crate::regexp::FLAG_Y) != 0;
    let mut steps_left = step_budget;
    let res = dfa.find_latin1(hay, start_index, sticky, true, &mut steps_left)?;
    let used = step_budget.saturating_sub(steps_left);
    let out = res.map(|opt| {
        opt.map(|(start, end)| crate::regexp::RegExpMatch {
            start,
            end,
            captures: crate::regexp::CaptureSlots::from_single(Some((start, end)), false),
        })
    });
    Some((out, used))
}

/// Try `CompiledRegExp::dfa` on `RegExpInput::Latin1` for `test_at_budgeted_with_scratch`.
#[inline]
pub(crate) fn try_dfa_test_latin1(
    c: &CompiledRegExp,
    input: crate::regexp::RegExpInput<'_>,
    start_index: usize,
    step_budget: usize,
) -> Option<(Result<Option<usize>, RegExpError>, usize)> {
    let dfa = c.dfa.as_ref()?;
    let crate::regexp::RegExpInput::Latin1(hay) = input else {
        return None;
    };
    let global = (c.flags & crate::regexp::FLAG_G) != 0;
    let sticky = (c.flags & crate::regexp::FLAG_Y) != 0;
    let need_exact = global || sticky;
    let mut steps_left = step_budget;
    let res = dfa.find_latin1(hay, start_index, sticky, need_exact, &mut steps_left)?;
    let used = step_budget.saturating_sub(steps_left);
    Some((res.map(|opt| opt.map(|(_, end)| end)), used))
}

/// Try `CompiledRegExp::dfa` on `RegExpInput::Latin1` for `exec_all_flat_budgeted_with_scratch`.
#[inline]
pub(crate) fn try_dfa_exec_all_latin1(
    c: &CompiledRegExp,
    input: crate::regexp::RegExpInput<'_>,
    global: bool,
    step_budget: usize,
) -> Option<(Result<crate::regexp_exec::FlatMatches, RegExpError>, usize)> {
    let dfa = c.dfa.as_ref()?;
    if !dfa.exact_end || c.num_captures != 1 || (c.flags & crate::regexp::FLAG_Y) != 0 {
        return None;
    }
    let crate::regexp::RegExpInput::Latin1(hay) = input else {
        return None;
    };
    let fast_cost = hay.len().max(1);
    if step_budget < fast_cost {
        return None;
    }
    let mut steps_left = step_budget;
    let mut caps = Vec::with_capacity(if global { 16 } else { 2 });
    let mut pos = 0usize;
    while pos <= hay.len() {
        let hit = match dfa.find_latin1(hay, pos, false, true, &mut steps_left)? {
            Ok(Some(span)) => span,
            Ok(None) => break,
            Err(e) => return Some((Err(e), step_budget.saturating_sub(steps_left))),
        };
        caps.push(hit.0);
        caps.push(hit.1);
        if !global {
            break;
        }
        pos = if hit.0 == hit.1 { hit.1 + 1 } else { hit.1 };
    }
    let used = step_budget.saturating_sub(steps_left).max(1);
    Some((
        Ok(crate::regexp_exec::FlatMatches {
            num_captures: 1,
            caps,
        }),
        used,
    ))
}

/// One-pass Latin-1 `String.prototype.split(regexp, limit)` / `RegExp.prototype[Symbol.split]`
/// using `FastMatcher` or `AsciiDfa` without per-token NFA dispatch or `RegExpMatch` allocations.
pub(crate) fn try_fast_split_latin1(
    vm: &mut crate::vm::Vm,
    s_root: usize,
    arr_root: usize,
    compiled: &CompiledRegExp,
    limit: usize,
) -> Result<bool, ibex_value::Value> {
    if compiled.num_captures != 1 {
        return Ok(false);
    }
    let use_fast = matches!(
        compiled.fast_matcher,
        crate::regexp_fast::FastMatcher::ClassRun { .. }
            | crate::regexp_fast::FastMatcher::SingleClass { .. }
            | crate::regexp_fast::FastMatcher::Literal {
                anchored_start: false,
                anchored_end: false,
                ..
            }
            | crate::regexp_fast::FastMatcher::AsciiLiteralAlt { .. }
    );
    let use_dfa = !use_fast
        && compiled
            .dfa
            .as_ref()
            .is_some_and(|d| d.exact_end && !d.anchored_start);
    if !use_fast && !use_dfa {
        return Ok(false);
    }
    let s_ptr = vm.root_at(s_root).as_ptr().unwrap();
    let avail_fuel = vm.available_fuel();
    let split_flags = compiled.flags & !crate::regexp::FLAG_Y;
    let (spans, scan_len) = {
        let (raw, tb, _, _) = unsafe { crate::string::string_parts(&vm.heap, s_ptr) };
        if tb || raw.is_empty() {
            return Ok(false);
        }
        let est_charge = ((raw.len() >> 3).max(1)) as u64;
        if avail_fuel != u64::MAX && avail_fuel < est_charge {
            return Ok(false);
        }
        let input = crate::regexp::RegExpInput::Latin1(raw);
        let mut out: Vec<(usize, usize)> = Vec::new();
        let mut last_end = 0usize;
        let mut pos = 0usize;
        let mut steps_left = if avail_fuel == u64::MAX {
            crate::regexp::MAX_BACKTRACK_STEPS
        } else {
            avail_fuel.min(crate::regexp::MAX_BACKTRACK_STEPS as u64) as usize
        };
        while pos < raw.len() && out.len() < limit {
            let m_opt = if use_fast {
                let Ok(Some(hit)) = compiled
                    .fast_matcher
                    .try_exec(input, pos, split_flags, &mut steps_left)
                else {
                    return Ok(false);
                };
                hit
            } else {
                let Some(dfa) = compiled.dfa.as_ref() else {
                    return Ok(false);
                };
                let Some(Ok(hit)) = dfa.find_latin1(raw, pos, false, true, &mut steps_left) else {
                    return Ok(false);
                };
                hit
            };
            let Some((ms, me)) = m_opt else {
                break;
            };
            if ms >= raw.len() {
                break;
            }
            if ms == me {
                // Zero-width match: defer to general ES2024 loop for exact empty-match advancing.
                return Ok(false);
            }
            out.push((last_end, ms));
            last_end = me;
            pos = me;
        }
        if out.len() < limit {
            out.push((last_end, raw.len()));
        }
        (out, raw.len())
    };
    let charge = ((scan_len >> 3).max(1)) as u64;
    if vm.charge_runtime_fuel(charge).is_err() {
        if vm.nested_rust_depth > 0 {
            vm.overdraw_exceeded = true;
        }
        vm.mark_budget_exceeded();
        return Err(vm.make_range_error("execution budget exceeded"));
    }
    if spans.len() > 4 {
        let arr = crate::object::alloc_array(vm, spans.len(), ibex_heap::ElementsKind::PackedValues)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        vm.set_root(arr_root, ibex_value::Value::from_object(arr));
    }
    for (ps, pe) in spans {
        let s_live = vm.root_at(s_root).as_ptr().unwrap();
        let part = crate::regexp_js::slice_heap_string(vm, s_live, ps, pe)?;
        let a_live = vm.root_at(arr_root).as_ptr().unwrap();
        crate::array::array_push(vm, a_live, part)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::regexp::{FLAG_G, FLAG_Y, RegExpInput, compile_regexp, parse_flags};

    #[test]
    fn ascii_dfa_matches_nfa_differentially_on_real_app_patterns() {
        let cases: &[(&str, &str, bool)] = &[
            (r#"[\t\n\f\r ]*["']"#, "y", true),
            (r#".[\r\n"'(/\\]"#, "", true),
            (r"^[$_a-zA-Z][$_a-zA-Z0-9]*$", "", true),
            (r"[^\s;]$", "", true),
            (r"\r\n?", "g", true),
            (r"\r?\n", "g", true),
            (r"a|ab", "", false),
        ];
        let inputs = [
            "",
            "hello_123",
            "123bad",
            "   \"quoted\"",
            "  'ok'",
            "abc\r\ndef\nghi\rjkl",
            "x;",
            "x ",
            "xy",
            "ab",
            "foo(bar",
            "a\nb",
            "héllo",
        ];
        for &(pat, fl, expect_exact) in cases {
            let flags = parse_flags(fl).unwrap();
            let re = compile_regexp(pat, flags).unwrap();
            let dfa = build_ascii_dfa(&re).unwrap_or_else(|| panic!("expected DFA for /{pat}/{fl}"));
            assert_eq!(dfa.exact_end, expect_exact, "exact_end for /{pat}/{fl}");
            let sticky = (flags & FLAG_Y) != 0;
            for &s in &inputs {
                if !s.is_ascii() {
                    continue;
                }
                let hay = s.as_bytes();
                let mut steps = 100_000usize;
                if expect_exact {
                    let got = dfa.find_latin1(hay, 0, sticky, true, &mut steps).unwrap().unwrap();
                    let nfa = re.exec_at(RegExpInput::Latin1(hay), 0).unwrap().map(|m| (m.start, m.end));
                    assert_eq!(got, nfa, "span mismatch for /{pat}/{fl} on {:?}", s);
                } else if (flags & (FLAG_G | FLAG_Y)) == 0 {
                    let got = dfa.find_latin1(hay, 0, false, false, &mut steps).unwrap().unwrap().is_some();
                    let nfa = re.exec_at(RegExpInput::Latin1(hay), 0).unwrap().is_some();
                    assert_eq!(got, nfa, "test mismatch for /{pat}/{fl} on {:?}", s);
                }
            }
        }
    }
}
