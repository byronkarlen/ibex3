//! Lazy-engaged selective-memoized `BitState` bounded backtracker (`LLP 0019.004`).
//!
//! Preserves 100% exact ES2024 leftmost-first alternation, greedy/lazy priority, and capture
//! semantics while eliminating exponential catastrophic backtracking (`/(a+)+b/`, `/(a|aa)+b/`,
//! `/\w+\w+\w+b/`) in $O(m \cdot n)$ time and `<= 256 KiB` bounded scratch space.
//!
//! @ref LLP 0019.004#2-settled-design-post-5-seat-panel — lazy persistent BitState safety & engine

use crate::regexp::Op;
use crate::regexp_parse::Ast;

pub(crate) const NO_MEMO: u16 = u16::MAX;
pub(crate) const MAX_BITSTATE_BYTES: usize = 256 * 1024;
pub(crate) const MAX_BITSTATE_BITS: usize = MAX_BITSTATE_BYTES * 8;

/// Static conservative nullability check: returns `true` iff `ast` might match 0 code units.
/// Non-nullable quantifier bodies (`!can_match_empty(inner)`) never match empty, so omitting
/// `MarkProgress`/`CheckProgress` is 100% ES2024-equivalent and enables `BitState` memoization.
pub(crate) fn can_match_empty(ast: &Ast) -> bool {
    match ast {
        Ast::Empty
        | Ast::AnchorStart
        | Ast::AnchorEnd
        | Ast::WordBoundary(_)
        | Ast::Lookaround { .. }
        | Ast::Backref(_)
        | Ast::NamedBackref(_) => true,
        Ast::Lit(_)
        | Ast::Dot
        | Ast::Class(_)
        | Ast::Digit(_)
        | Ast::Word(_)
        | Ast::Space(_) => false,
        Ast::Group { inner, .. } => can_match_empty(inner),
        Ast::Seq(items) => items.iter().all(can_match_empty),
        Ast::Alt(branches) => branches.iter().any(can_match_empty),
        Ast::Repeat { inner, min, .. } => *min == 0 || can_match_empty(inner),
    }
}

/// Selective memoization plan attached to `CompiledRegExp` when every opcode in `ops` is in
/// the strict `(pc, pos)`-pure allow-list (no backrefs, lookarounds, progress checks, or counters).
#[derive(Clone, Debug)]
pub(crate) struct BitStatePlan {
    pub(crate) num_memo_ids: usize,
    /// Dense memo ID per PC (`NO_MEMO` for non-branching PCs).
    pub(crate) memo_ids: Vec<u16>,
}

impl BitStatePlan {
    pub(crate) fn compile(ops: &[Op]) -> Option<Self> {
        let mut is_memo_pc = vec![false; ops.len()];
        for (pc, op) in ops.iter().enumerate() {
            let allowed = matches!(
                op,
                Op::Match
                    | Op::Lit(_)
                    | Op::LitBytes(_)
                    | Op::Dot
                    | Op::Class(_)
                    | Op::Digit(_)
                    | Op::Word(_)
                    | Op::Space(_)
                    | Op::AnchorStart
                    | Op::AnchorEnd
                    | Op::WordBoundary(_)
                    | Op::Save(_)
                    | Op::ClearCaptures(_, _)
                    | Op::Jump(_)
                    | Op::Split(_, _)
                    | Op::GreedyClass(_, _)
                    | Op::GreedyDot(_)
                    | Op::GreedyDigit(_, _)
                    | Op::GreedyWord(_, _)
                    | Op::GreedySpace(_, _)
                    | Op::PossessiveClass(_, _)
                    | Op::PossessiveDot(_)
            );
            if !allowed {
                return None;
            }
            match op {
                Op::Split(_, _) => is_memo_pc[pc] = true,
                Op::GreedyClass(_, _)
                | Op::GreedyDot(_)
                | Op::GreedyDigit(_, _)
                | Op::GreedyWord(_, _)
                | Op::GreedySpace(_, _) => {
                    is_memo_pc[pc] = true;
                    if pc + 1 < ops.len() {
                        is_memo_pc[pc + 1] = true;
                    }
                }
                _ => {}
            }
        }
        let mut memo_ids = vec![NO_MEMO; ops.len()];
        let mut next_id = 0usize;
        for (pc, &mark) in is_memo_pc.iter().enumerate() {
            if mark {
                if next_id >= NO_MEMO as usize {
                    return None;
                }
                memo_ids[pc] = next_id as u16;
                next_id += 1;
            }
        }
        if next_id == 0 {
            return None;
        }
        Some(Self {
            num_memo_ids: next_id,
            memo_ids,
        })
    }
}

/// Reusable lazy-engaged `BitState` scratch buffer stored inside `ExecScratch`.
/// Normal fast regexes never engage (`active == false`), paying zero allocation or memset cost.
#[derive(Default)]
pub(crate) struct BitStateScratch {
    visited: Vec<u64>,
    stride: usize,
    steps_since_reset: usize,
    engage_threshold: usize,
    pub(crate) active: bool,
    disabled_for_search: bool,
}

impl BitStateScratch {
    #[inline(always)]
    pub(crate) fn reset_for_search(&mut self, input_len: usize) {
        self.active = false;
        self.disabled_for_search = false;
        self.steps_since_reset = 0;
        self.engage_threshold = 4usize.saturating_mul(input_len.saturating_add(16));
    }

    #[inline(always)]
    pub(crate) fn tick_and_check(&mut self, plan: &BitStatePlan, pc: usize, sp: usize, input_len: usize) -> bool {
        if !self.active {
            if self.disabled_for_search {
                return false;
            }
            self.steps_since_reset += 1;
            if self.steps_since_reset < self.engage_threshold {
                return false;
            }
            let stride = input_len + 1;
            let Some(total_bits) = plan.num_memo_ids.checked_mul(stride) else {
                self.disabled_for_search = true;
                return false;
            };
            if total_bits == 0 || total_bits > MAX_BITSTATE_BITS {
                self.disabled_for_search = true;
                return false;
            }
            let words = total_bits.div_ceil(64);
            if self.visited.len() < words {
                self.visited.resize(words, 0);
            }
            self.visited[..words].fill(0);
            self.stride = stride;
            self.active = true;
        }
        let mid = plan.memo_ids[pc];
        if mid == NO_MEMO {
            return false;
        }
        let bit = (mid as usize) * self.stride + sp;
        let word = bit >> 6;
        let mask = 1u64 << (bit & 63);
        let prev = self.visited[word];
        if (prev & mask) != 0 {
            return true;
        }
        self.visited[word] = prev | mask;
        false
    }
}

/// Build the 24-byte C/Rust shared `RegExpFastEntry` summary for a compiled RegExp (`LLP 0021.001` / `LLP 0022`).
///
/// Kinds:
/// - `1`: unanchored single-character ASCII class bitmap (`mask_lo`/`mask_hi`, `aux = non_ascii_bail`)
/// - `2`: anchored non-multiline start-byte reject (`mask_lo`/`mask_hi`)
/// - `3`: unanchored single ASCII literal byte (`aux = byte`)
/// - `4`: unanchored pure ASCII literal substring of length `2..=16` (`mask_lo|mask_hi = bytes`, `aux = len`)
/// - `5`: anchored full-string `^[ascii_class]+$` / `*$` (`mask_lo`/`mask_hi`, `aux = bail | (allow_empty << 1)`)
/// - `6`: unanchored greedy 1+ run `[ascii_class]+` (`mask_lo`/`mask_hi`, `aux = non_ascii_bail`)
///
/// @ref LLP 0021.001#2-settled-design-post-5-seat-panel — RegExpFastEntry kinds 1..6
pub(crate) fn build_regexp_fast_entry(c: &crate::regexp::CompiledRegExp) -> crate::abi::RegExpFastEntry {
    use crate::abi::RegExpFastEntry;
    use crate::regexp::{FLAG_I, FLAG_M, FLAG_U, is_digit, is_space, is_word};
    let icase = (c.flags & FLAG_I) != 0;
    let multiline = (c.flags & FLAG_M) != 0;
    let unicode = (c.flags & FLAG_U) != 0;
    if unicode && icase {
        return RegExpFastEntry::default();
    }
    let set_bit = |m: &mut [u64; 2], b: u8| {
        m[(b >> 6) as usize] |= 1u64 << (b & 63);
    };
    let flip_case = |b: u8| -> u8 {
        if b.is_ascii_lowercase() {
            b - 32
        } else if b.is_ascii_uppercase() {
            b + 32
        } else {
            b
        }
    };
    let class_ascii_mask = |cls: &crate::regexp::CharClass| -> ([u64; 2], u32) {
        let mut m = [0u64; 2];
        for b in 0..128u8 {
            if cls.matches(b as u16, icase) {
                set_bit(&mut m, b);
            }
        }
        let bail = (unicode
            || cls.negated
            || !cls.ranges.is_empty()
            || !cls.astral_ranges.is_empty()
            || !cls.unicode_props.is_empty()
            || cls.specials != 0) as u32;
        (m, bail)
    };
    let builtin_class_mask = |which: u8, neg: bool| -> ([u64; 2], u32) {
        let mut m = [0u64; 2];
        for b in 0..128u8 {
            let hit = match which {
                0 => is_digit(b as u16),
                1 => is_word(b as u16),
                _ => is_space(b as u16),
            };
            if if neg { !hit } else { hit } {
                set_bit(&mut m, b);
            }
        }
        let bail = (unicode || neg || which == 2) as u32;
        (m, bail)
    };
    if c.ops.len() == 4
        && matches!(c.ops[0], Op::Save(0))
        && matches!(c.ops[2], Op::Save(1))
        && matches!(c.ops[3], Op::Match)
    {
        match c.ops[1] {
            Op::Lit(u) if u < 128 && !icase => {
                return RegExpFastEntry { mask_lo: 0, mask_hi: 0, kind: 3, aux: u as u32 };
            }
            Op::Lit(u) if u < 128 => {
                let mut m = [0u64; 2];
                set_bit(&mut m, u as u8);
                set_bit(&mut m, flip_case(u as u8));
                return RegExpFastEntry { mask_lo: m[0], mask_hi: m[1], kind: 1, aux: 0 };
            }
            Op::Class(cid) => {
                let (m, bail) = class_ascii_mask(&c.classes[cid as usize]);
                return RegExpFastEntry { mask_lo: m[0], mask_hi: m[1], kind: 1, aux: bail };
            }
            Op::Digit(neg) => {
                let (m, bail) = builtin_class_mask(0, neg);
                return RegExpFastEntry { mask_lo: m[0], mask_hi: m[1], kind: 1, aux: bail };
            }
            Op::Word(neg) => {
                let (m, bail) = builtin_class_mask(1, neg);
                return RegExpFastEntry { mask_lo: m[0], mask_hi: m[1], kind: 1, aux: bail };
            }
            Op::Space(neg) => {
                let (m, bail) = builtin_class_mask(2, neg);
                return RegExpFastEntry { mask_lo: m[0], mask_hi: m[1], kind: 1, aux: bail };
            }
            Op::GreedyClass(cid, 1) | Op::PossessiveClass(cid, 1) => {
                let (m, bail) = class_ascii_mask(&c.classes[cid as usize]);
                return RegExpFastEntry { mask_lo: m[0], mask_hi: m[1], kind: 6, aux: bail };
            }
            Op::GreedyDigit(neg, 1) => {
                let (m, bail) = builtin_class_mask(0, neg);
                return RegExpFastEntry { mask_lo: m[0], mask_hi: m[1], kind: 6, aux: bail };
            }
            Op::GreedyWord(neg, 1) => {
                let (m, bail) = builtin_class_mask(1, neg);
                return RegExpFastEntry { mask_lo: m[0], mask_hi: m[1], kind: 6, aux: bail };
            }
            Op::GreedySpace(neg, 1) => {
                let (m, bail) = builtin_class_mask(2, neg);
                return RegExpFastEntry { mask_lo: m[0], mask_hi: m[1], kind: 6, aux: bail };
            }
            _ => {}
        }
    }
    if !icase
        && c.num_captures == 1
        && c.ops.len() >= 4
        && matches!(c.ops.first(), Some(Op::Save(0)))
        && matches!(c.ops.get(c.ops.len() - 2), Some(Op::Save(1)))
        && matches!(c.ops.last(), Some(Op::Match))
    {
        let mut buf = [0u8; 16];
        let mut len = 0usize;
        let mut all_lit = true;
        for op in &c.ops[1..c.ops.len() - 2] {
            match op {
                Op::Lit(u) if *u < 128 && len < 16 => {
                    buf[len] = *u as u8;
                    len += 1;
                }
                Op::LitBytes(bs) if len + bs.len() <= 16 && bs.iter().all(|&b| b < 128) => {
                    buf[len..len + bs.len()].copy_from_slice(bs);
                    len += bs.len();
                }
                _ => {
                    all_lit = false;
                    break;
                }
            }
        }
        if all_lit && (2..=16).contains(&len) {
            let mask_lo = u64::from_le_bytes(buf[0..8].try_into().unwrap());
            let mask_hi = u64::from_le_bytes(buf[8..16].try_into().unwrap());
            return RegExpFastEntry { mask_lo, mask_hi, kind: 4, aux: len as u32 };
        }
    }
    if !multiline
        && c.num_captures == 1
        && c.ops.len() == 6
        && matches!(c.ops[0], Op::Save(0))
        && matches!(c.ops[1], Op::AnchorStart)
        && matches!(c.ops[3], Op::AnchorEnd)
        && matches!(c.ops[4], Op::Save(1))
        && matches!(c.ops[5], Op::Match)
    {
        let extracted = match c.ops[2] {
            Op::GreedyClass(cid, min) | Op::PossessiveClass(cid, min) if min <= 1 => {
                let (m, bail) = class_ascii_mask(&c.classes[cid as usize]);
                Some((m, bail, min == 0))
            }
            Op::GreedyDigit(neg, min) if min <= 1 => {
                let (m, bail) = builtin_class_mask(0, neg);
                Some((m, bail, min == 0))
            }
            Op::GreedyWord(neg, min) if min <= 1 => {
                let (m, bail) = builtin_class_mask(1, neg);
                Some((m, bail, min == 0))
            }
            Op::GreedySpace(neg, min) if min <= 1 => {
                let (m, bail) = builtin_class_mask(2, neg);
                Some((m, bail, min == 0))
            }
            _ => None,
        };
        if let Some((m, bail, allow_empty)) = extracted {
            let aux = bail | ((allow_empty as u32) << 1);
            return RegExpFastEntry { mask_lo: m[0], mask_hi: m[1], kind: 5, aux };
        }
    }
    // Kind 7: `[ascii_class]|c1(?=c2)` (e.g. PostCSS `RE_WORD_END`).
    if !icase
        && c.num_captures == 1
        && c.ops.len() == 8
        && matches!(c.ops[0], Op::Save(0))
        && matches!(c.ops[1], Op::Split(2, 4))
        && matches!(c.ops[3], Op::Jump(6))
        && matches!(c.ops[6], Op::Save(1))
        && matches!(c.ops[7], Op::Match)
        && let (Op::Class(cid), Op::Lit(c1), Op::Lookaround(sub_id, true, false)) =
            (&c.ops[2], &c.ops[4], &c.ops[5])
        && *c1 < 128
        && let Some(sub) = c.sub_progs.get(*sub_id as usize)
        && sub.ops.len() == 2
        && let (Op::Lit(c2), Op::Match) = (&sub.ops[0], &sub.ops[1])
        && *c2 < 128
    {
        let (m, bail) = class_ascii_mask(&c.classes[*cid as usize]);
        let aux = (*c1 as u32) | ((*c2 as u32) << 8) | (bail << 16);
        return RegExpFastEntry { mask_lo: m[0], mask_hi: m[1], kind: 7, aux };
    }
    if c.anchored_start && !multiline && c.has_first_ascii_mask {
        return RegExpFastEntry {
            mask_lo: c.first_ascii_mask[0],
            mask_hi: c.first_ascii_mask[1],
            kind: 2,
            aux: 0,
        };
    }
    RegExpFastEntry::default()
}

/// Core Latin-1 `RegExpFastEntry` matcher (`kind ∈ {1, 3, 4, 5, 6}`), shared between `exec_at`,
/// `test_at`, `replace`, and `split`. Returns `None` on non-ASCII bailout or unsupported kind.
#[inline]
pub(crate) fn match_fast_entry_latin1(
    fe: crate::abi::RegExpFastEntry,
    hay: &[u8],
    start_index: usize,
    sticky: bool,
) -> Option<Option<(usize, usize)>> {
    if start_index > hay.len() {
        return Some(None);
    }
    match fe.kind {
        1 => {
            let (m0, m1, bail) = (fe.mask_lo, fe.mask_hi, fe.aux != 0);
            if sticky {
                if start_index == hay.len() {
                    return Some(None);
                }
                let ch = hay[start_index];
                if ch >= 128 {
                    return if bail { None } else { Some(None) };
                }
                let m = if ch < 64 { m0 } else { m1 };
                return Some(if ((m >> (ch & 63)) & 1) != 0 {
                    Some((start_index, start_index + 1))
                } else {
                    None
                });
            }
            for (rel, &ch) in hay[start_index..].iter().enumerate() {
                if ch >= 128 {
                    if bail {
                        return None;
                    }
                    continue;
                }
                let m = if ch < 64 { m0 } else { m1 };
                if ((m >> (ch & 63)) & 1) != 0 {
                    let i = start_index + rel;
                    return Some(Some((i, i + 1)));
                }
            }
            Some(None)
        }
        3 => {
            let needle = fe.aux as u8;
            if sticky {
                return Some(if start_index < hay.len() && hay[start_index] == needle {
                    Some((start_index, start_index + 1))
                } else {
                    None
                });
            }
            Some(
                crate::simd::find_byte_simd(&hay[start_index..], needle)
                    .map(|off| (start_index + off, start_index + off + 1)),
            )
        }
        4 => {
            let mut lit = [0u8; 16];
            lit[0..8].copy_from_slice(&fe.mask_lo.to_le_bytes());
            lit[8..16].copy_from_slice(&fe.mask_hi.to_le_bytes());
            let n = fe.aux as usize;
            if !(2..=16).contains(&n) || start_index + n > hay.len() {
                return Some(None);
            }
            let needle = &lit[..n];
            if sticky {
                return Some(if &hay[start_index..start_index + n] == needle {
                    Some((start_index, start_index + n))
                } else {
                    None
                });
            }
            let mut pos = start_index;
            let limit = hay.len() - n;
            while pos <= limit {
                let Some(off) = crate::simd::find_byte_simd(&hay[pos..=limit], needle[0]) else {
                    return Some(None);
                };
                let idx = pos + off;
                if hay[idx + 1..idx + n] == needle[1..] {
                    return Some(Some((idx, idx + n)));
                }
                pos = idx + 1;
            }
            Some(None)
        }
        5 => {
            if sticky || start_index != 0 {
                return None;
            }
            let bail = (fe.aux & 1) != 0;
            let allow_empty = (fe.aux & 2) != 0;
            if hay.is_empty() {
                return Some(if allow_empty { Some((0, 0)) } else { None });
            }
            let (m0, m1) = (fe.mask_lo, fe.mask_hi);
            for &ch in hay {
                if ch >= 128 {
                    return if bail { None } else { Some(None) };
                }
                let m = if ch < 64 { m0 } else { m1 };
                if ((m >> (ch & 63)) & 1) == 0 {
                    return Some(None);
                }
            }
            Some(Some((0, hay.len())))
        }
        6 => {
            let (m0, m1, bail) = (fe.mask_lo, fe.mask_hi, fe.aux != 0);
            let ms = if sticky {
                if start_index == hay.len() {
                    return Some(None);
                }
                let ch = hay[start_index];
                if ch >= 128 {
                    return if bail { None } else { Some(None) };
                }
                let m = if ch < 64 { m0 } else { m1 };
                if ((m >> (ch & 63)) & 1) == 0 {
                    return Some(None);
                }
                start_index
            } else {
                let mut found = None;
                for (rel, &ch) in hay[start_index..].iter().enumerate() {
                    if ch >= 128 {
                        if bail {
                            return None;
                        }
                        continue;
                    }
                    let m = if ch < 64 { m0 } else { m1 };
                    if ((m >> (ch & 63)) & 1) != 0 {
                        found = Some(start_index + rel);
                        break;
                    }
                }
                let Some(s) = found else {
                    return Some(None);
                };
                s
            };
            let mut me = ms + 1;
            while me < hay.len() {
                let ch = hay[me];
                if ch >= 128 {
                    if bail {
                        return None;
                    }
                    break;
                }
                let m = if ch < 64 { m0 } else { m1 };
                if ((m >> (ch & 63)) & 1) == 0 {
                    break;
                }
                me += 1;
            }
            Some(Some((ms, me)))
        }
        7 => {
            let (m0, m1) = (fe.mask_lo, fe.mask_hi);
            let c1 = (fe.aux & 0xff) as u8;
            let c2 = ((fe.aux >> 8) & 0xff) as u8;
            let bail = ((fe.aux >> 16) & 1) != 0;
            if sticky {
                if start_index >= hay.len() {
                    return Some(None);
                }
                let ch = hay[start_index];
                if ch >= 128 {
                    return if bail { None } else { Some(None) };
                }
                if ((((if ch < 64 { m0 } else { m1 }) >> (ch & 63)) & 1) != 0)
                    || (ch == c1 && start_index + 1 < hay.len() && hay[start_index + 1] == c2)
                {
                    return Some(Some((start_index, start_index + 1)));
                }
                return Some(None);
            }
            for i in start_index..hay.len() {
                let ch = hay[i];
                if ch >= 128 {
                    if bail {
                        return None;
                    }
                    continue;
                }
                if ((((if ch < 64 { m0 } else { m1 }) >> (ch & 63)) & 1) != 0)
                    || (ch == c1 && i + 1 < hay.len() && hay[i + 1] == c2)
                {
                    return Some(Some((i, i + 1)));
                }
            }
            Some(None)
        }
        _ => None,
    }
}

/// Rust-side mirror of C `RegExpFastEntry` kinds `1, 3, 4, 5, 6, 7`, returning
/// `Some(match_span)` so Rust charges the exact same `steps_used = 1` as C.
#[inline]
pub(crate) fn try_fast_entry_latin1(
    c: &crate::regexp::CompiledRegExp,
    input: crate::regexp::RegExpInput<'_>,
    start_index: usize,
) -> Option<Option<(usize, usize)>> {
    use crate::regexp::{FLAG_G, FLAG_Y, RegExpInput};
    let fe = c.fast_entry;
    if fe.kind == 0 || fe.kind == 2 {
        return None;
    }
    let global = (c.flags & FLAG_G) != 0;
    let sticky = (c.flags & FLAG_Y) != 0;
    if global && sticky {
        return None;
    }
    let RegExpInput::Latin1(hay) = input else {
        return None;
    };
    if fe.kind == 5 && (global || sticky || start_index != 0) {
        return None;
    }
    if hay.len() > 4096 {
        // Mirror C's bounded 256-byte stateful scan window for large source strings (> 4096 B).
        if !(global || sticky) || matches!(fe.kind, 4 | 5) {
            return None;
        }
        let end_lim = start_index.saturating_add(256).min(hay.len());
        if fe.kind == 7 {
            let look_lim = end_lim.saturating_add(1).min(hay.len());
            let hit = match_fast_entry_latin1(fe, &hay[..look_lim], start_index, sticky)?;
            return match hit {
                Some((ms, me)) if ms < end_lim => Some(Some((ms, me))),
                _ if end_lim == hay.len() => Some(None),
                _ => None,
            };
        }
        let slice = &hay[..end_lim];
        let hit = match_fast_entry_latin1(fe, slice, start_index, sticky)?;
        if let Some((_, me)) = hit {
            if fe.kind == 6 && me == end_lim && end_lim < hay.len() {
                return None;
            }
            return Some(hit);
        }
        return if end_lim == hay.len() { Some(None) } else { None };
    }
    match_fast_entry_latin1(fe, hay, start_index, sticky)
}

#[cfg(test)]
mod tests {
    use crate::regexp::{FLAG_G, FLAG_I, FLAG_M, FLAG_U, RegExpInput, compile_regexp};

    #[test]
    fn bitstate_prevents_catastrophic_backtracking_in_linear_time() {
        // Headline nested quantifiers: previously hit MAX_BACKTRACK_STEPS (1,000,000) -> BudgetExceeded!
        let input60 = "a".repeat(60);
        for pat in [r"(a+)+b", r"(a|aa)+b", r"^(a+)+b$", r"\w+\w+\w+b", r"([a-z]+)+$"] {
            let re = compile_regexp(pat, 0).unwrap();
            assert!(re.bitstate.is_some(), "expected BitState plan for {pat}");
            let hay = if pat.ends_with('$') { format!("{input60}!") } else { input60.clone() };
            let (res, steps) = re.exec_at_budgeted(RegExpInput::Latin1(hay.as_bytes()), 0, 100_000);
            assert!(res.unwrap().is_none(), "expected null match for {pat}");
            assert!(steps < 50_000, "expected linear steps for {pat}, got {steps}");
            // UTF-16 parity
            let utf16: Vec<u8> = hay.encode_utf16().flat_map(|u| u.to_le_bytes()).collect();
            let (res_u, steps_u) = re.exec_at_budgeted(RegExpInput::Utf16(&utf16), 0, 100_000);
            assert!(res_u.unwrap().is_none(), "expected UTF-16 null for {pat}");
            assert!(steps_u < 50_000, "expected linear UTF-16 steps for {pat}, got {steps_u}");
        }
    }

    #[test]
    fn bitstate_excludes_bounded_counters_and_nullable_loops_correctly() {
        // Panel 5/5 unanimous counterexample: bounded quantifier {3} MUST NOT be pruned!
        let re = compile_regexp(r"^(?:a|aa){3}$", 0).unwrap();
        assert!(re.bitstate.is_none(), "bounded counter op must be excluded from BitState");
        let m = re.exec_at(RegExpInput::Latin1(b"aaaaaa"), 0).unwrap().unwrap();
        assert_eq!((m.start, m.end), (0, 6));

        let re2 = compile_regexp(r"(?:a|aa){3}b", 0).unwrap();
        assert!(re2.bitstate.is_none());
        let m2 = re2.exec_at(RegExpInput::Latin1(b"aaaaaab"), 0).unwrap().unwrap();
        assert_eq!((m2.start, m2.end), (0, 7));

        // Nullable loop keeps MarkProgress/CheckProgress -> excluded from BitState, matches cleanly!
        let re_null = compile_regexp(r"(a*)*b", 0).unwrap();
        assert!(re_null.bitstate.is_none());
        let mn = re_null.exec_at(RegExpInput::Latin1(b"aaab"), 0).unwrap().unwrap();
        assert_eq!((mn.start, mn.end), (0, 4));
    }

    #[test]
    fn bitstate_preserves_exact_leftmost_first_captures_and_global_matches() {
        let re = compile_regexp(r"(a+|aa)+b", FLAG_G).unwrap();
        assert!(re.bitstate.is_some());
        let hay = b"aaaaaab_aaab_aaaaaaaaaa";
        let flat = re.exec_all_flat(RegExpInput::Latin1(hay), true).unwrap();
        assert_eq!(flat.len(), 2);
        assert_eq!(flat.match_span(0), (0, 7));
        assert_eq!(flat.capture(0, 1), Some((0, 6)));
        assert_eq!(flat.match_span(1), (8, 12));
        assert_eq!(flat.capture(1, 1), Some((8, 11)));

        // Case-insensitive + multiline + unicode sanity
        let re_ci = compile_regexp(r"(ab|a)+c", FLAG_I | FLAG_M | FLAG_U).unwrap();
        assert!(re_ci.bitstate.is_some());
        let m = re_ci.exec_at(RegExpInput::Latin1(b"aBaBc"), 0).unwrap().unwrap();
        assert_eq!((m.start, m.end), (0, 5));
        assert_eq!(m.captures[1], Some((2, 4)));
    }
}
