//! Unified UTF-16 & Latin-1 streaming fast RegExp replacement and generalized `SegmentPlan`
//! scanner (`LLP 0018.003` — Option C1).
//!
//! Speeds up BOTH the `.ibc` interpreter and `ibex3-aot` with zero per-module `.text` bloat by:
//! 1. Hooking `RegExp.prototype[Symbol.replace]` (when `RegExp` & prototype are unmodified) to
//!    eliminate per-match JS Match Array allocations, `RootHandle` accumulation, and `Vec<u16>`
//!    copies.
//! 2. Pre-parsing static replacement templates (`$1`, `$2`, `$&`, `` $` ``, `$'`, `$$`, `$<name>`)
//!    once per `replace()` call into `ParsedReplacement`.
//! 3. Scanning both Latin-1 and UTF-16 inputs in a single streaming pass using SIMD-accelerated
//!    `SegmentPlan` verification for provably disjoint literal/negated-class chains and exact
//!    ES2024 `\s+(.+)$` handling (falling back cleanly to `exec_at_budgeted` on line-crossing
//!    whitespace or general NFA patterns).
//!
//! @ref LLP 0018.003#22-unified-utf-16--latin-1-streaming-fast-regexp-cratesibex-vmsrcregexp_fastrs--option-c1-only — unified UTF-16/Latin-1 streaming RegExp

use crate::builtins::BuiltinId;
use crate::object::{read_own_slot, value_to_number};
use crate::regexp::{
    CharClass, CompiledRegExp, FLAG_G, FLAG_I, FLAG_M, FLAG_S, FLAG_U, FLAG_Y, MAX_BACKTRACK_STEPS,
    Op, RegExpError, RegExpInput, is_line_term, is_space,
};
use crate::regexp_exec::{ExecScratch, UNSET};
use crate::regexp_js::set_regexp_last_index;
use crate::shape::PROP_ACCESSOR;
use crate::string::string_parts;
use crate::vm::Vm;
use ibex_heap::{CellHeader, CellKind, ObjectCell, RegExpCell};
use ibex_value::{HeapPtr32, Value};

/// Maximum output code units allowed for streaming fast replace before falling back / throwing.
const MAX_FAST_REPLACE_UNITS: usize = 1 << 28;

#[derive(Clone, Debug)]
pub(crate) enum FastSeg {
    /// Exact non-empty ASCII literal sequence.
    Lit(Vec<u8>),
    /// `[^stop]+` where `stop < 128` AND the immediately following segment is `Lit` starting with `stop`.
    /// Provably disjoint -> zero backtracking possible.
    NegBytePlus { stop: u8, cap: Option<usize> },
    /// General negated ASCII character class `+` where the immediately following segment is `Lit`
    /// starting with a byte excluded by `stop_mask`.
    NegAsciiMaskPlus { stop_mask: [u64; 2], cap: Option<usize> },
    /// Exact ES2024 `\s+(.+)$` (or unanchored `\s+(.+)` at end of pattern):
    /// Handles horizontal whitespace in linear SIMD time, backtracks 1 unit at EOF if needed,
    /// and delegates line-crossing candidates (`"## \nbar"`) cleanly to `exec_at_budgeted`.
    SpacePlusDotPlusToEnd { cap: Option<usize>, anchor_end: bool },
}

/// Compiled linear fast-match plan attached to `CompiledRegExp` at compile time.
#[derive(Clone, Debug)]
pub(crate) struct SegmentPlan {
    pub(crate) anchor_start_line: bool,
    pub(crate) anchor_start_only: bool,
    pub(crate) anchor_end: bool,
    pub(crate) prefix: Vec<u8>,
    pub(crate) segs: Vec<FastSeg>,
}

#[inline(always)]
fn mask_has(mask: &[u64; 2], b: u8) -> bool {
    b < 128 && (mask[(b >> 6) as usize] & (1u64 << (b & 63))) != 0
}

/// Attempt to compile a `CompiledRegExp`'s op list into a sound `SegmentPlan`.
pub(crate) fn compile_segment_plan(
    ops: &[Op],
    classes: &[CharClass],
    flags: u32,
    num_captures: usize,
) -> Option<SegmentPlan> {
    // Only non-ignoreCase, non-unicode, non-dotAll patterns with <= 16 captures.
    if (flags & (FLAG_I | FLAG_U | FLAG_S)) != 0 || num_captures == 0 || num_captures > 16 {
        return None;
    }
    if ops.len() < 4
        || !matches!(ops.first(), Some(Op::Save(0)))
        || !matches!(ops.get(ops.len() - 2), Some(Op::Save(1)))
        || !matches!(ops.last(), Some(Op::Match))
    {
        return None;
    }
    let body = &ops[1..ops.len() - 2];
    if body.is_empty() {
        return None;
    }

    let multiline = (flags & FLAG_M) != 0;
    let mut i = 0usize;
    let mut anchor_start_line = false;
    let mut anchor_start_only = false;
    if matches!(body.first(), Some(Op::AnchorStart)) {
        if multiline {
            anchor_start_line = true;
        } else {
            anchor_start_only = true;
        }
        i += 1;
    }

    let mut raw_segs: Vec<FastSeg> = Vec::new();
    let mut trailing_anchor_end = false;
    let mut seen_caps = 0u32;

    while i < body.len() {
        // Optional trailing `$` at very end.
        if matches!(body[i], Op::AnchorEnd) {
            if i + 1 == body.len() {
                trailing_anchor_end = true;
                break;
            }
            return None;
        }

        // Literal ASCII run (coalesce consecutive Lit / LitBytes).
        if matches!(body[i], Op::Lit(u) if u < 128) || matches!(body[i], Op::LitBytes(_)) {
            let mut lit = Vec::new();
            while i < body.len() {
                match &body[i] {
                    Op::Lit(u) if *u < 128 => {
                        lit.push(*u as u8);
                        i += 1;
                    }
                    Op::LitBytes(bs) => {
                        lit.extend_from_slice(bs);
                        i += 1;
                    }
                    _ => break,
                }
            }
            if !lit.is_empty() {
                raw_segs.push(FastSeg::Lit(lit));
                continue;
            }
        }

        // `\s+(.+)$` / `\s+(.+)` at end of body.
        if matches!(body[i], Op::GreedySpace(false, 1)) {
            let mut j = i + 1;
            let mut cap: Option<usize> = None;
            if let Some(Op::Save(s)) = body.get(j)
                && (*s & 1) == 0
                && *s >= 2
            {
                let g = (*s / 2) as usize;
                if g >= num_captures || (seen_caps & (1u32 << g)) != 0 {
                    return None;
                }
                cap = Some(g);
                j += 1;
            }
            if !matches!(body.get(j), Some(Op::GreedyDot(1) | Op::PossessiveDot(1))) {
                return None;
            }
            j += 1;
            if let Some(g) = cap {
                if !matches!(body.get(j), Some(Op::Save(e)) if *e as usize == g * 2 + 1) {
                    return None;
                }
                seen_caps |= 1u32 << g;
                j += 1;
            }
            let mut ae = false;
            if matches!(body.get(j), Some(Op::AnchorEnd)) {
                ae = true;
                j += 1;
            }
            if j != body.len() {
                return None;
            }
            raw_segs.push(FastSeg::SpacePlusDotPlusToEnd { cap, anchor_end: ae });
            break;
        }

        // Optional capture group wrapping a single negated-ASCII class `+`.
        let mut cap: Option<usize> = None;
        let saved_i = i;
        if let Some(Op::Save(s)) = body.get(i)
            && (*s & 1) == 0
            && *s >= 2
        {
            let g = (*s / 2) as usize;
            if g >= num_captures || (seen_caps & (1u32 << g)) != 0 {
                return None;
            }
            cap = Some(g);
            i += 1;
        }

        let Some(Op::GreedyClass(cid, 1) | Op::PossessiveClass(cid, 1)) = body.get(i) else {
            return None;
        };
        let cc = classes.get(*cid as usize)?;
        if !cc.negated
            || !cc.ranges.is_empty()
            || !cc.astral_ranges.is_empty()
            || !cc.unicode_props.is_empty()
            || cc.specials != 0
        {
            return None;
        }
        i += 1;
        if let Some(g) = cap {
            if !matches!(body.get(i), Some(Op::Save(e)) if *e as usize == g * 2 + 1) {
                let _ = saved_i;
                return None;
            }
            seen_caps |= 1u32 << g;
            i += 1;
        }

        let pop = cc.ascii_bits[0].count_ones() + cc.ascii_bits[1].count_ones();
        if pop == 0 {
            return None;
        }
        if pop == 1 {
            let stop = if cc.ascii_bits[0] != 0 {
                cc.ascii_bits[0].trailing_zeros() as u8
            } else {
                64 + cc.ascii_bits[1].trailing_zeros() as u8
            };
            raw_segs.push(FastSeg::NegBytePlus { stop, cap });
        } else {
            raw_segs.push(FastSeg::NegAsciiMaskPlus {
                stop_mask: cc.ascii_bits,
                cap,
            });
        }
    }

    // Leading segment MUST be a non-empty ASCII literal prefix for SIMD candidate scanning.
    let prefix = match raw_segs.first() {
        Some(FastSeg::Lit(p)) if !p.is_empty() => p.clone(),
        _ => return None,
    };
    let segs: Vec<FastSeg> = raw_segs.into_iter().skip(1).collect();

    // Verify strict disjointness: every NegBytePlus / NegAsciiMaskPlus MUST be followed
    // directly by a Lit whose first byte is in its stop set (so zero backtracking is possible!).
    for idx in 0..segs.len() {
        match &segs[idx] {
            FastSeg::NegBytePlus { stop, .. } => match segs.get(idx + 1) {
                Some(FastSeg::Lit(next_lit)) if !next_lit.is_empty() && next_lit[0] == *stop => {}
                _ => return None,
            },
            FastSeg::NegAsciiMaskPlus { stop_mask, .. } => match segs.get(idx + 1) {
                Some(FastSeg::Lit(next_lit))
                    if !next_lit.is_empty() && mask_has(stop_mask, next_lit[0]) => {}
                _ => return None,
            },
            FastSeg::SpacePlusDotPlusToEnd { .. } => {
                if idx + 1 != segs.len() {
                    return None;
                }
            }
            FastSeg::Lit(_) => {}
        }
    }

    // All capture groups 1..num_captures must be populated by the plan (none silently unset).
    for g in 1..num_captures {
        if (seen_caps & (1u32 << g)) == 0 {
            return None;
        }
    }

    Some(SegmentPlan {
        anchor_start_line,
        anchor_start_only,
        anchor_end: trailing_anchor_end,
        prefix,
        segs,
    })
}

enum VerifyOutcome {
    Match(usize),
    Fail,
    FallbackToNfa,
}

#[inline(always)]
fn read_u16_le(bytes: &[u8], unit_idx: usize) -> u16 {
    let off = unit_idx * 2;
    u16::from_le_bytes([bytes[off], bytes[off + 1]])
}

#[inline]
fn find_ascii_byte(input: RegExpInput<'_>, start: usize, needle: u8) -> Option<usize> {
    match input {
        RegExpInput::Latin1(b) => {
            crate::simd::find_byte_simd(&b[start..], needle).map(|rel| start + rel)
        }
        RegExpInput::Utf16(b) => {
            let len = b.len() / 2;
            crate::simd::find_u16_le_bytes_simd(&b[start * 2..len * 2], needle as u16)
                .map(|rel| start + rel)
        }
    }
}

#[inline]
fn find_line_term(input: RegExpInput<'_>, start: usize) -> Option<usize> {
    match input {
        RegExpInput::Latin1(b) => {
            crate::simd::find_byte2_simd(&b[start..], b'\n', b'\r').map(|rel| start + rel)
        }
        RegExpInput::Utf16(b) => {
            let len = b.len() / 2;
            crate::simd::find_u16_line_term_le_bytes_simd(&b[start * 2..len * 2])
                .map(|rel| start + rel)
        }
    }
}

#[inline]
fn matches_ascii_at(input: RegExpInput<'_>, pos: usize, lit: &[u8]) -> bool {
    let len = input.len();
    if pos + lit.len() > len {
        return false;
    }
    match input {
        RegExpInput::Latin1(b) => &b[pos..pos + lit.len()] == lit,
        RegExpInput::Utf16(b) => {
            for (k, &ch) in lit.iter().enumerate() {
                if read_u16_le(b, pos + k) != ch as u16 {
                    return false;
                }
            }
            true
        }
    }
}

impl SegmentPlan {
    #[inline]
    fn verify_at(
        &self,
        input: RegExpInput<'_>,
        pos: usize,
        multiline: bool,
        caps: &mut [usize],
    ) -> VerifyOutcome {
        let len = input.len();
        let mut q = pos + self.prefix.len();
        for seg in &self.segs {
            match seg {
                FastSeg::Lit(lit) => {
                    if !matches_ascii_at(input, q, lit) {
                        return VerifyOutcome::Fail;
                    }
                    q += lit.len();
                }
                FastSeg::NegBytePlus { stop, cap } => {
                    let Some(hit) = find_ascii_byte(input, q, *stop) else {
                        return VerifyOutcome::Fail;
                    };
                    if hit == q {
                        return VerifyOutcome::Fail;
                    }
                    if let Some(g) = *cap {
                        caps[g * 2] = q;
                        caps[g * 2 + 1] = hit;
                    }
                    q = hit;
                }
                FastSeg::NegAsciiMaskPlus { stop_mask, cap } => {
                    let start = q;
                    match input {
                        RegExpInput::Latin1(b) => {
                            while q < len && !mask_has(stop_mask, b[q]) {
                                q += 1;
                            }
                        }
                        RegExpInput::Utf16(b) => {
                            while q < len {
                                let u = read_u16_le(b, q);
                                if u < 128 && mask_has(stop_mask, u as u8) {
                                    break;
                                }
                                q += 1;
                            }
                        }
                    }
                    if q == start {
                        return VerifyOutcome::Fail;
                    }
                    if let Some(g) = *cap {
                        caps[g * 2] = start;
                        caps[g * 2 + 1] = q;
                    }
                }
                FastSeg::SpacePlusDotPlusToEnd { cap, anchor_end } => {
                    let sp_start = q;
                    while q < len {
                        let u = input.unit(q);
                        if is_line_term(u) {
                            // Line terminator inside/at boundary of `\s+`: delegate to exact NFA
                            // for cross-line backtracking (`"## \nbar"` or `"##   \n"`).
                            return VerifyOutcome::FallbackToNfa;
                        }
                        if !is_space(u) {
                            break;
                        }
                        q += 1;
                    }
                    if q == sp_start {
                        return VerifyOutcome::Fail;
                    }
                    if q == len {
                        // Reached EOF while consuming horizontal spaces: backtrack 1 space if >= 2.
                        if q - sp_start < 2 {
                            return VerifyOutcome::Fail;
                        }
                        if let Some(g) = *cap {
                            caps[g * 2] = q - 1;
                            caps[g * 2 + 1] = q;
                        }
                        return VerifyOutcome::Match(q);
                    }
                    // `input.unit(q)` is guaranteed non-space and non-line-terminator:
                    // scan `.+` straight to next line terminator or EOF via SIMD!
                    let dot_end = find_line_term(input, q).unwrap_or(len);
                    debug_assert!(dot_end > q);
                    if *anchor_end && !multiline && dot_end != len {
                        return VerifyOutcome::Fail;
                    }
                    if let Some(g) = *cap {
                        caps[g * 2] = q;
                        caps[g * 2 + 1] = dot_end;
                    }
                    return VerifyOutcome::Match(dot_end);
                }
            }
        }
        if self.anchor_end {
            let at_end = q == len || (multiline && is_line_term(input.unit(q)));
            if !at_end {
                return VerifyOutcome::Fail;
            }
        }
        VerifyOutcome::Match(q)
    }

    /// Find the next match at or after `start_pos` using SIMD candidate scanning + deterministic
    /// position-based fuel accounting. Returns `Ok(Some((start, end)))` on match (populating
    /// `caps[0..num_captures*2]`), `Ok(None)` when no more matches exist, or `Err` on budget exceed.
    #[allow(clippy::too_many_arguments)]
    fn find_next(
        &self,
        compiled: &CompiledRegExp,
        input: RegExpInput<'_>,
        start_pos: usize,
        sticky: bool,
        caps: &mut [usize],
        scratch: &mut ExecScratch,
        steps_left: &mut usize,
    ) -> Result<Option<(usize, usize)>, RegExpError> {
        let len = input.len();
        let multiline = (compiled.flags & FLAG_M) != 0;
        if start_pos > len {
            return Ok(None);
        }

        if sticky || self.anchor_start_only {
            if self.anchor_start_only && start_pos != 0 {
                return Ok(None);
            }
            if self.anchor_start_line && start_pos > 0 && !is_line_term(input.unit(start_pos - 1)) {
                return Ok(None);
            }
            charge_det(steps_left, 2)?;
            if !matches_ascii_at(input, start_pos, &self.prefix) {
                return Ok(None);
            }
            match self.verify_at(input, start_pos, multiline, caps) {
                VerifyOutcome::Match(end) => {
                    caps[0] = start_pos;
                    caps[1] = end;
                    return Ok(Some((start_pos, end)));
                }
                VerifyOutcome::Fail => return Ok(None),
                VerifyOutcome::FallbackToNfa => {
                    return fallback_nfa_single(compiled, input, start_pos, true, caps, scratch, steps_left);
                }
            }
        }

        let mut pos = start_pos;
        if self.anchor_start_line {
            // Jump between line starts via SIMD `find_line_term`.
            if pos > 0 && !is_line_term(input.unit(pos - 1)) {
                let Some(lt) = find_line_term(input, pos) else {
                    charge_det(steps_left, ((len - pos) >> 3).max(1))?;
                    return Ok(None);
                };
                charge_det(steps_left, ((lt + 1 - pos) >> 3).max(1))?;
                pos = lt + 1;
            }
            while pos <= len {
                charge_det(steps_left, 1)?;
                if matches_ascii_at(input, pos, &self.prefix) {
                    match self.verify_at(input, pos, multiline, caps) {
                        VerifyOutcome::Match(end) => {
                            charge_det(steps_left, ((end - pos) >> 3).max(1))?;
                            caps[0] = pos;
                            caps[1] = end;
                            return Ok(Some((pos, end)));
                        }
                        VerifyOutcome::Fail => {}
                        VerifyOutcome::FallbackToNfa => {
                            if let Some(m) = fallback_nfa_single(
                                compiled, input, pos, true, caps, scratch, steps_left,
                            )? {
                                return Ok(Some(m));
                            }
                        }
                    }
                }
                if pos >= len {
                    break;
                }
                let Some(lt) = find_line_term(input, pos) else {
                    charge_det(steps_left, ((len - pos) >> 3).max(1))?;
                    break;
                };
                charge_det(steps_left, ((lt + 1 - pos) >> 3).max(1))?;
                pos = lt + 1;
            }
            return Ok(None);
        }

        // Unanchored search: SIMD scan for `prefix[0]`, advance failed candidates by `+1` code unit!
        let b0 = self.prefix[0];
        let p_len = self.prefix.len();
        while pos + p_len <= len {
            let Some(cand) = find_ascii_byte(input, pos, b0) else {
                charge_det(steps_left, ((len - pos) >> 3).max(1))?;
                return Ok(None);
            };
            charge_det(steps_left, ((cand - pos) >> 3).max(1))?;
            if cand + p_len > len {
                return Ok(None);
            }
            if p_len == 1 || matches_ascii_at(input, cand + 1, &self.prefix[1..]) {
                match self.verify_at(input, cand, multiline, caps) {
                    VerifyOutcome::Match(end) => {
                        charge_det(steps_left, ((end - cand) >> 3).max(1))?;
                        caps[0] = cand;
                        caps[1] = end;
                        return Ok(Some((cand, end)));
                    }
                    VerifyOutcome::Fail => {}
                    VerifyOutcome::FallbackToNfa => {
                        if let Some(m) = fallback_nfa_single(
                            compiled, input, cand, true, caps, scratch, steps_left,
                        )? {
                            return Ok(Some(m));
                        }
                    }
                }
            }
            // Always advance by +1 code unit (never prefix.len()) to preserve overlapping prefixes!
            pos = cand + 1;
        }
        Ok(None)
    }
}

#[inline(always)]
fn charge_det(steps_left: &mut usize, cost: usize) -> Result<(), RegExpError> {
    if cost > *steps_left {
        *steps_left = 0;
        return Err(RegExpError::BudgetExceeded);
    }
    *steps_left -= cost;
    Ok(())
}

/// Run the full ES2024 NFA at `pos` (optionally sticky-at-`pos` by copying flags if needed).
fn fallback_nfa_single(
    compiled: &CompiledRegExp,
    input: RegExpInput<'_>,
    pos: usize,
    force_sticky: bool,
    caps: &mut [usize],
    scratch: &mut ExecScratch,
    steps_left: &mut usize,
) -> Result<Option<(usize, usize)>, RegExpError> {
    let (res, used) = if force_sticky && (compiled.flags & FLAG_Y) == 0 {
        // Temporary sticky execution at exact `pos`:
        let mut sticky_re = compiled.clone();
        sticky_re.flags |= FLAG_Y;
        sticky_re.exec_at_budgeted_with_scratch(input, pos, *steps_left, scratch)
    } else {
        compiled.exec_at_budgeted_with_scratch(input, pos, *steps_left, scratch)
    };
    *steps_left = steps_left.saturating_sub(used);
    match res? {
        Some(m) => {
            caps.fill(UNSET);
            for (g, c) in m.captures.iter().enumerate() {
                if let Some((s, e)) = *c {
                    caps[g * 2] = s;
                    caps[g * 2 + 1] = e;
                }
            }
            Ok(Some((m.start, m.end)))
        }
        None => Ok(None),
    }
}

// ---------------------------------------------------------------------------
// Pre-parsed replacement template (`ParsedReplacement`)
// ---------------------------------------------------------------------------

#[derive(Copy, Clone, Debug)]
enum ReplSeg {
    /// Byte slice in `lit_bytes` (1-byte Latin-1 if `!out_two_byte`, 2-byte UTF-16 LE if `out_two_byte`).
    Lit(usize, usize),
    WholeMatch,
    Before,
    After,
    Group(usize),
}

struct ParsedReplacement {
    segs: Vec<ReplSeg>,
    lit_bytes: Vec<u8>,
}

impl ParsedReplacement {
    /// Parse ES2024 replacement string `repl_units` ONCE into pre-encoded segments matching
    /// `out_two_byte` (1-byte Latin-1 vs 2-byte UTF-16 LE). Returns `None` if named groups have
    /// duplicate names (caller falls back to slow path).
    fn parse(
        repl_units: &[u16],
        compiled: &CompiledRegExp,
        out_two_byte: bool,
    ) -> Option<Self> {
        let num_caps = compiled.num_captures;
        let has_named = !compiled.named_groups.is_empty();
        // Guard against duplicate named groups if any.
        if has_named {
            for a in 0..compiled.named_groups.len() {
                for b in (a + 1)..compiled.named_groups.len() {
                    if compiled.named_groups[a].0 == compiled.named_groups[b].0 {
                        return None;
                    }
                }
            }
        }

        let mut segs: Vec<ReplSeg> = Vec::with_capacity(4);
        let mut lit_bytes: Vec<u8> =
            Vec::with_capacity(if out_two_byte { repl_units.len() * 2 } else { repl_units.len() });

        let push_lit_slice = |segs: &mut Vec<ReplSeg>, lit_bytes: &mut Vec<u8>, units: &[u16]| {
            if units.is_empty() {
                return;
            }
            let start = lit_bytes.len();
            if out_two_byte {
                for &u in units {
                    lit_bytes.extend_from_slice(&u.to_le_bytes());
                }
            } else {
                for &u in units {
                    lit_bytes.push(u as u8);
                }
            }
            let end = lit_bytes.len();
            if let Some(ReplSeg::Lit(_, prev_end)) = segs.last_mut()
                && *prev_end == start
            {
                *prev_end = end;
            } else {
                segs.push(ReplSeg::Lit(start, end));
            }
        };

        let mut i = 0usize;
        let mut lit_start = 0usize;
        let n = repl_units.len();
        while i < n {
            if repl_units[i] == b'$' as u16 && i + 1 < n {
                let nxt = repl_units[i + 1];
                if nxt == b'$' as u16 {
                    push_lit_slice(&mut segs, &mut lit_bytes, &repl_units[lit_start..i + 1]);
                    i += 2;
                    lit_start = i;
                    continue;
                }
                if nxt == b'&' as u16 {
                    push_lit_slice(&mut segs, &mut lit_bytes, &repl_units[lit_start..i]);
                    segs.push(ReplSeg::WholeMatch);
                    i += 2;
                    lit_start = i;
                    continue;
                }
                if nxt == b'`' as u16 {
                    push_lit_slice(&mut segs, &mut lit_bytes, &repl_units[lit_start..i]);
                    segs.push(ReplSeg::Before);
                    i += 2;
                    lit_start = i;
                    continue;
                }
                if nxt == b'\'' as u16 {
                    push_lit_slice(&mut segs, &mut lit_bytes, &repl_units[lit_start..i]);
                    segs.push(ReplSeg::After);
                    i += 2;
                    lit_start = i;
                    continue;
                }
                if nxt >= b'0' as u16 && nxt <= b'9' as u16 {
                    let d1 = (nxt - b'0' as u16) as usize;
                    if i + 2 < n {
                        let n2 = repl_units[i + 2];
                        if n2 >= b'0' as u16 && n2 <= b'9' as u16 {
                            let val2 = d1 * 10 + (n2 - b'0' as u16) as usize;
                            if val2 >= 1 && val2 < num_caps {
                                push_lit_slice(&mut segs, &mut lit_bytes, &repl_units[lit_start..i]);
                                segs.push(ReplSeg::Group(val2));
                                i += 3;
                                lit_start = i;
                                continue;
                            }
                        }
                    }
                    if d1 >= 1 && d1 < num_caps {
                        push_lit_slice(&mut segs, &mut lit_bytes, &repl_units[lit_start..i]);
                        segs.push(ReplSeg::Group(d1));
                        i += 2;
                        lit_start = i;
                        continue;
                    }
                }
                if nxt == b'<' as u16
                    && has_named
                    && let Some(close) = repl_units[i + 2..].iter().position(|&c| c == b'>' as u16)
                {
                    push_lit_slice(&mut segs, &mut lit_bytes, &repl_units[lit_start..i]);
                    let name = String::from_utf16_lossy(&repl_units[i + 2..i + 2 + close]);
                    if let Some((_, gidx)) = compiled.named_groups.iter().find(|(nm, _)| nm == &name)
                    {
                        segs.push(ReplSeg::Group(*gidx));
                    }
                    i = i + 2 + close + 1;
                    lit_start = i;
                    continue;
                }
            }
            i += 1;
        }
        push_lit_slice(&mut segs, &mut lit_bytes, &repl_units[lit_start..n]);
        Some(Self { segs, lit_bytes })
    }

    #[inline(always)]
    fn expand_into(
        &self,
        input: RegExpInput<'_>,
        ms: usize,
        me: usize,
        caps: &[usize],
        out_two_byte: bool,
        out: &mut Vec<u8>,
    ) {
        let len = input.len();
        for &seg in &self.segs {
            match seg {
                ReplSeg::Lit(s, e) => out.extend_from_slice(&self.lit_bytes[s..e]),
                ReplSeg::WholeMatch => push_input_slice(input, ms, me, out_two_byte, out),
                ReplSeg::Before => push_input_slice(input, 0, ms, out_two_byte, out),
                ReplSeg::After => push_input_slice(input, me, len, out_two_byte, out),
                ReplSeg::Group(g) => {
                    let s = caps[g * 2];
                    let e = caps[g * 2 + 1];
                    if s != UNSET && e != UNSET {
                        push_input_slice(input, s, e, out_two_byte, out);
                    }
                }
            }
        }
    }
}

#[inline(always)]
fn push_input_slice(
    input: RegExpInput<'_>,
    start: usize,
    end: usize,
    out_two_byte: bool,
    out: &mut Vec<u8>,
) {
    if start >= end {
        return;
    }
    match (input, out_two_byte) {
        (RegExpInput::Latin1(b), false) => out.extend_from_slice(&b[start..end]),
        (RegExpInput::Utf16(b), true) => out.extend_from_slice(&b[start * 2..end * 2]),
        (RegExpInput::Latin1(b), true) => {
            out.reserve((end - start) * 2);
            for &ch in &b[start..end] {
                out.push(ch);
                out.push(0);
            }
        }
        (RegExpInput::Utf16(_), false) => unreachable!("UTF-16 input always outputs UTF-16"),
    }
}

// ---------------------------------------------------------------------------
// Sound `RegExp.prototype` + `RegExpCell` pristine verification
// ---------------------------------------------------------------------------

/// Return `Some(re_ptr)` iff `rx` is a plain, non-frozen `RegExpCell` with `props.is_null()`,
/// `proto == vm.roots.intrinsics.regexp_proto`, numeric `lastIndex` (side-effect-free `ToLength`),
/// AND `RegExp.prototype` has unmodified native `exec`, `flags`, and flag-getter descriptors.
pub(crate) fn is_plain_fast_regexp_for_replace(vm: &Vm, rx: Value) -> Option<HeapPtr32> {
    if !rx.is_object() {
        return None;
    }
    let ptr = rx.as_ptr()?;
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    if hdr.kind() != Some(CellKind::RegExp) || hdr.is_frozen_cell() {
        return None;
    }
    let (proto, props, last_index_sv) = unsafe {
        let c = &*(raw as *const RegExpCell);
        (c.proto, c.props, c.last_index)
    };
    let rp = vm.roots.intrinsics.regexp_proto;
    if proto != rp || !props.is_null() {
        return None;
    }
    // Ensure `ToLength(rx.lastIndex)` cannot trigger user `valueOf()` / throw on Symbol/BigInt.
    if !vm.unpack_small_value(last_index_sv).is_number() {
        return None;
    }
    if !regexp_proto_is_pristine_for_replace(vm, rp) {
        return None;
    }
    Some(ptr)
}

#[inline]
fn check_own_native_fn(vm: &Vm, obj: HeapPtr32, shape: u32, name: &str, expected: BuiltinId) -> bool {
    let Some(&atom) = vm.roots.atoms.by_name.get(name) else {
        return false;
    };
    let Some(desc) = vm.shapes.lookup(shape, atom) else {
        return false;
    };
    if (desc.attrs & PROP_ACCESSOR) != 0 {
        return false;
    }
    let v = read_own_slot(vm, obj, desc.slot);
    let Some(fp) = v.as_ptr() else {
        return false;
    };
    if !v.is_object() {
        return false;
    }
    let fh = unsafe { *(vm.heap.ptr_to_raw(fp) as *const CellHeader) };
    fh.kind() == Some(CellKind::NativeFn) && fh.extra == expected as u32
}

#[inline]
fn check_own_native_getter(
    vm: &Vm,
    obj: HeapPtr32,
    shape: u32,
    name: &str,
    expected: BuiltinId,
) -> bool {
    let Some(&atom) = vm.roots.atoms.by_name.get(name) else {
        return false;
    };
    let Some(desc) = vm.shapes.lookup(shape, atom) else {
        return false;
    };
    if (desc.attrs & PROP_ACCESSOR) == 0 {
        return false;
    }
    let v = read_own_slot(vm, obj, desc.slot);
    let (g, _) = crate::descriptor::read_accessor_pair(vm, v);
    let Some(gp) = g.as_ptr() else {
        return false;
    };
    if !g.is_object() {
        return false;
    }
    let gh = unsafe { *(vm.heap.ptr_to_raw(gp) as *const CellHeader) };
    gh.kind() == Some(CellKind::NativeFn) && gh.extra == expected as u32
}

fn regexp_proto_is_pristine_for_replace(vm: &Vm, rp: HeapPtr32) -> bool {
    let rp_raw = vm.heap.ptr_to_raw(rp);
    let rp_hdr = unsafe { *(rp_raw as *const CellHeader) };
    if rp_hdr.kind() != Some(CellKind::Object) {
        return false;
    }
    let rp_proto = unsafe { (*(rp_raw as *const ObjectCell)).proto };
    let op = vm.roots.intrinsics.object_proto;
    if rp_proto != op {
        return false;
    }
    let op_raw = vm.heap.ptr_to_raw(op);
    let op_hdr = unsafe { *(op_raw as *const CellHeader) };
    if op_hdr.kind() != Some(CellKind::Object) {
        return false;
    }
    if !unsafe { (*(op_raw as *const ObjectCell)).proto }.is_null() {
        return false;
    }
    let shape = rp_hdr.extra;
    if !check_own_native_fn(vm, rp, shape, "exec", BuiltinId::RegExpExec) {
        return false;
    }
    if !check_own_native_getter(vm, rp, shape, "flags", BuiltinId::RegExpFlagsGetter) {
        return false;
    }
    for (name, bid) in [
        ("hasIndices", BuiltinId::RegExpHasIndicesGetter),
        ("global", BuiltinId::RegExpGlobalGetter),
        ("ignoreCase", BuiltinId::RegExpIgnoreCaseGetter),
        ("multiline", BuiltinId::RegExpMultilineGetter),
        ("dotAll", BuiltinId::RegExpDotAllGetter),
        ("unicode", BuiltinId::RegExpUnicodeGetter),
        ("sticky", BuiltinId::RegExpStickyGetter),
    ] {
        if !check_own_native_getter(vm, rp, shape, name, bid) {
            return false;
        }
    }
    // `unicodeSets` is not installed by default; ensure nobody patched it onto RegExp.prototype or Object.prototype.
    if let Some(&a_us) = vm.roots.atoms.by_name.get("unicodeSets")
        && (vm.shapes.lookup(shape, a_us).is_some() || vm.shapes.lookup(op_hdr.extra, a_us).is_some())
    {
        return false;
    }
    true
}

/// Pristine check for `RegExp.prototype[Symbol.split]` fast path (extends `replace` check with
/// `RegExp.prototype.constructor === %RegExp%` and unmodified `RegExp[Symbol.species]`).
pub(crate) fn is_plain_fast_regexp_for_split(vm: &mut Vm, rx: Value) -> Option<HeapPtr32> {
    let re_ptr = is_plain_fast_regexp_for_replace(vm, rx)?;
    let rp = vm.roots.intrinsics.regexp_proto;
    let rctor = vm.roots.intrinsics.regexp_ctor;
    if rp.is_null() || rctor.is_null() {
        return None;
    }
    let rp_sh = unsafe { (*(vm.heap.ptr_to_raw(rp) as *const CellHeader)).extra };
    let cd = vm.shapes.lookup(rp_sh, vm.wk.constructor)?;
    if (cd.attrs & PROP_ACCESSOR) != 0
        || crate::object::read_own_slot(vm, rp, cd.slot) != Value::from_object(rctor)
    {
        return None;
    }
    let ctor_props = unsafe { (*(vm.heap.ptr_to_raw(rctor) as *const ibex_heap::NativeFnCell)).props };
    if !ctor_props.is_null()
        && let Some(&a_spec) = vm.roots.atoms.by_symbol.get(&crate::collections::SYM_SPECIES)
    {
        let cpsh = unsafe { (*(vm.heap.ptr_to_raw(ctor_props) as *const ObjectCell)).header.extra };
        if let Some(sd) = vm.shapes.lookup(cpsh, a_spec) {
            if (sd.attrs & PROP_ACCESSOR) == 0 {
                return None;
            }
            let sv = crate::object::read_own_slot(vm, ctor_props, sd.slot);
            let (getter, _) = crate::descriptor::read_accessor_pair(vm, sv);
            if !getter.is_object() {
                return None;
            }
            let gh = unsafe { *(vm.heap.ptr_to_raw(getter.as_ptr().unwrap()) as *const CellHeader) };
            if gh.kind() != Some(CellKind::NativeFn)
                || gh.extra != BuiltinId::ReturnThisSpecies as u32
            {
                return None;
            }
        }
    }
    Some(re_ptr)
}

/// Fast single-pass streaming entry for `RegExp.prototype[Symbol.replace]` and
/// `String.prototype.replace(re, replStr)`.
///
/// Returns:
/// - `Ok(Some(val))` when handled completely by the streaming fast path,
/// - `Ok(None)` when the caller should run the full generic ES2024 slow path (e.g., callback
///   replacer, monkey-patched `RegExp.prototype`, `/gy` combo, or non-plain RegExp),
/// - `Err(exc)` on JS exception / budget exhaustion / OOM.
pub(crate) fn try_fast_regexp_replace(
    vm: &mut Vm,
    rx: Value,
    arg_s: Value,
    arg_repl: Value,
) -> Result<Option<Value>, Value> {
    // Require primitive strings (zero user `toString()` side effects before/during fast path)
    // and non-callable replacer. Non-string inputs fall cleanly through to ES2024 slow path.
    if !arg_s.is_string() || !arg_repl.is_string() {
        return Ok(None);
    }
    let Some(re_ptr) = is_plain_fast_regexp_for_replace(vm, rx) else {
        return Ok(None);
    };

    let mut scope = vm.root_scope();
    let h_rx = scope.root(rx);
    let h_s = scope.root(arg_s);
    let h_repl_str = scope.root(arg_repl);

    let compiled_id = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(re_ptr) as *const RegExpCell)).header.extra };
    let compiled = scope.vm_ref().regexps.get(compiled_id).unwrap().clone();
    let global = (compiled.flags & FLAG_G) != 0;
    let sticky = (compiled.flags & FLAG_Y) != 0;
    let full_unicode = (compiled.flags & FLAG_U) != 0;
    if global && sticky {
        return Ok(None);
    }

    // Extract replacement units + check Latin-1 compatibility without mutating the heap.
    let (repl_units, repl_is_latin1) = {
        let rp = scope.get(h_repl_str).as_ptr().unwrap();
        let (rraw, rtb, _, _) = unsafe { string_parts(&scope.vm_ref().heap, rp) };
        if !rtb {
            let units: Vec<u16> = rraw.iter().map(|&b| b as u16).collect();
            (units, true)
        } else {
            let mut units = Vec::with_capacity(rraw.len() / 2);
            let mut l1 = true;
            for &ch in rraw.as_chunks::<2>().0 {
                let u = u16::from_le_bytes(ch);
                if u > 0xFF {
                    l1 = false;
                }
                units.push(u);
            }
            (units, l1)
        }
    };

    let s_ptr = scope.get(h_s).as_ptr().unwrap();
    let in_two_byte = unsafe { string_parts(&scope.vm_ref().heap, s_ptr).1 };
    let out_two_byte = in_two_byte || !repl_is_latin1;

    let Some(parsed_repl) = ParsedReplacement::parse(&repl_units, &compiled, out_two_byte) else {
        return Ok(None);
    };

    let start_pos = if !global && sticky {
        let li_sv = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(re_ptr) as *const RegExpCell)).last_index };
        let li_v = scope.vm_ref().unpack_small_value(li_sv);
        let n = value_to_number(scope.vm_ref(), li_v);
        if n.is_nan() || n <= 0.0 {
            0usize
        } else if n.is_infinite() {
            usize::MAX
        } else {
            n.trunc().min(usize::MAX as f64) as usize
        }
    } else {
        0usize
    };

    let avail = scope.vm_ref().available_fuel();
    let host_bounded = avail != u64::MAX && avail <= MAX_BACKTRACK_STEPS as u64;
    let step_budget = if avail == u64::MAX {
        MAX_BACKTRACK_STEPS
    } else {
        avail.min(MAX_BACKTRACK_STEPS as u64) as usize
    };
    let mut scratch = scope.vm().regexp_scratch.take().unwrap_or_default();

    let (scan_res, steps_used, matched_any, sticky_end) = {
        let (raw, tb, _, _) = unsafe { string_parts(&scope.vm_ref().heap, s_ptr) };
        let input = if tb {
            RegExpInput::Utf16(raw)
        } else {
            RegExpInput::Latin1(raw)
        };
        let len = input.len();
        let mut steps_left = step_budget;
        let mut caps = vec![UNSET; compiled.num_captures * 2];
        let mut out: Vec<u8> = Vec::new();
        let mut last_end = 0usize;
        let mut any = false;
        let mut final_sticky_end = 0usize;
        let mut pos = start_pos;
        let mut err: Option<RegExpError> = None;

        loop {
            let next_m = if let Some(ref plan) = compiled.segment_plan {
                plan.find_next(&compiled, input, pos, sticky, &mut caps, &mut scratch, &mut steps_left)
            } else if let Some(fast_m) = crate::regexp_dfa::find_next_fast_latin1(
                &compiled, input, pos, sticky, &mut caps, &mut steps_left,
            ) {
                fast_m
            } else {
                fallback_nfa_single(&compiled, input, pos, sticky, &mut caps, &mut scratch, &mut steps_left)
            };
            match next_m {
                Err(e) => {
                    err = Some(e);
                    break;
                }
                Ok(None) => break,
                Ok(Some((ms, me))) => {
                    if !any {
                        let cap_bytes = if out_two_byte {
                            len.saturating_mul(2).saturating_add(len / 4)
                        } else {
                            len.saturating_add(len / 4)
                        };
                        out.reserve(cap_bytes.min(1 << 24));
                        any = true;
                    }
                    push_input_slice(input, last_end, ms, out_two_byte, &mut out);
                    parsed_repl.expand_into(input, ms, me, &caps, out_two_byte, &mut out);
                    last_end = me;
                    final_sticky_end = me;
                    let out_units = if out_two_byte { out.len() / 2 } else { out.len() };
                    if out_units > MAX_FAST_REPLACE_UNITS {
                        err = Some(RegExpError::BudgetExceeded);
                        break;
                    }
                    if !global {
                        break;
                    }
                    pos = if ms == me {
                        input.advance_index(me, full_unicode)
                    } else {
                        me
                    };
                    if pos > len {
                        break;
                    }
                }
            }
        }
        if err.is_none() && any {
            push_input_slice(input, last_end, len, out_two_byte, &mut out);
        }
        let used = step_budget.saturating_sub(steps_left);
        (err.map(Err).unwrap_or(Ok(out)), used, any, final_sticky_end)
    };
    scope.vm().regexp_scratch = Some(scratch);

    // Update `lastIndex` per ES2024 §22.2.6.10.
    if global {
        let re_live = scope.get(h_rx).as_ptr().unwrap();
        set_regexp_last_index(scope.vm(), re_live, Value::from_f64(0.0))
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    } else if sticky {
        let re_live = scope.get(h_rx).as_ptr().unwrap();
        let new_li = if matched_any { sticky_end } else { 0 };
        set_regexp_last_index(scope.vm(), re_live, Value::from_f64(new_li as f64))
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    }

    let host_exhausted = matches!(scan_res, Err(RegExpError::BudgetExceeded)) && host_bounded;
    let charge = if host_exhausted {
        (steps_used as u64).saturating_add(1)
    } else {
        steps_used as u64
    };
    if scope.vm().charge_runtime_fuel(charge).is_err() || host_exhausted {
        if host_exhausted && scope.vm_ref().nested_rust_depth > 0 {
            scope.vm().overdraw_exceeded = true;
        }
        scope.vm().mark_budget_exceeded();
        return Err(scope.vm().make_range_error("execution budget exceeded"));
    }

    let out_buf = match scan_res {
        Ok(b) => b,
        Err(RegExpError::Syntax(s)) => return Err(scope.vm().make_syntax_error(&s)),
        Err(RegExpError::BudgetExceeded | RegExpError::StackOverflow) => {
            return Err(scope.vm().make_range_error("RegExp execution budget exceeded"));
        }
    };

    if !matched_any {
        return Ok(Some(scope.get(h_s)));
    }
    let out_ptr = if out_two_byte {
        scope.vm().alloc_utf16_raw(out_buf)
    } else {
        scope.vm().alloc_ascii_fast(&out_buf)
    }
    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    Ok(Some(Value::from_string(out_ptr)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi::VM_FLAG_MATH_PRISTINE_LOCKED;
    use crate::regexp::{compile_regexp, parse_flags};
    use crate::vm::VmConfig;

    fn run_js_str(src: &str, lockdown: bool) -> String {
        let cfg = VmConfig {
            lockdown,
            ..Default::default()
        };
        let mut vm = Vm::new(cfg).unwrap();
        let wrapped = format!("globalThis.__out = (() => {{ {src} }})();");
        let ibc =
            ibex_compile::compile_source(&wrapped, &ibex_compile::CompileOptions::default())
                .unwrap();
        vm.run_module(ibc).unwrap();
        let a = vm.roots.atoms.intern("__out");
        let g = Value::from_object(vm.roots.intrinsics.global_obj);
        let val = crate::object::get_prop_by_atom(&mut vm, g, a);
        vm.format_value(val)
    }

    #[test]
    fn segment_plan_compiled_and_differential_against_nfa() {
        let patterns: &[(&str, &str)] = &[
            (r"^##\s+(.+)$", "gm"),
            (r"\*\*([^*]+)\*\*", "g"),
            (r"\*([^*]+)\*", "g"),
            (r"`([^`]+)`", "g"),
            (r"\[([^\]]+)\]\(([^)]+)\)", "g"),
            (r#""([^"]+)""#, "g"),
        ];
        let inputs: &[&str] = &[
            "## Section 0 — Overview\nThis has **bold_0** and *italic_0* and `code_0` plus [link](https://expo.dev/0).\n",
            "##  ",
            "##   ",
            "##   \n",
            "##  \nfoo",
            "## \nbar\n##\t\r\nbaz",
            "## \u{00A0} \n## \u{2028}after",
            "***a** and **a*b** and ****x**",
            "😀 **émoji—bold** and *it* `c` [t](u) \"quoted\"",
            "no matches here at all",
            "",
        ];
        for &(pat, fl) in patterns {
            let flags = parse_flags(fl).unwrap();
            let re = compile_regexp(pat, flags).unwrap();
            assert!(
                re.segment_plan.is_some(),
                "expected SegmentPlan for /{pat}/{fl}"
            );
            let plan = re.segment_plan.as_ref().unwrap();
            for &s in inputs {
                // Test BOTH Latin-1 (when applicable) and UTF-16 encodings!
                let u16s: Vec<u16> = s.encode_utf16().collect();
                let u16_bytes: Vec<u8> = u16s.iter().flat_map(|u| u.to_le_bytes()).collect();
                let mut encodings: Vec<RegExpInput<'_>> = vec![RegExpInput::Utf16(&u16_bytes)];
                let l1: Option<Vec<u8>> = if u16s.iter().all(|&u| u <= 0xFF) {
                    Some(u16s.iter().map(|&u| u as u8).collect())
                } else {
                    None
                };
                if let Some(ref b) = l1 {
                    encodings.push(RegExpInput::Latin1(b));
                }
                for inp in encodings {
                    let mut fast_matches = Vec::new();
                    let mut nfa_matches = Vec::new();
                    let mut scratch = ExecScratch::default();
                    let mut caps = vec![UNSET; re.num_captures * 2];
                    let mut steps = MAX_BACKTRACK_STEPS;
                    let mut pos = 0usize;
                    while let Some((ms, me)) = plan
                        .find_next(&re, inp, pos, false, &mut caps, &mut scratch, &mut steps)
                        .unwrap()
                    {
                        fast_matches.push((ms, me, caps.clone()));
                        pos = if ms == me { me + 1 } else { me };
                        if pos > inp.len() {
                            break;
                        }
                    }
                    let mut npos = 0usize;
                    while let Some(m) = re.exec_at(inp, npos).unwrap() {
                        let mut nc = vec![UNSET; re.num_captures * 2];
                        for (g, c) in m.captures.iter().enumerate() {
                            if let Some((a, b)) = *c {
                                nc[g * 2] = a;
                                nc[g * 2 + 1] = b;
                            }
                        }
                        nfa_matches.push((m.start, m.end, nc));
                        npos = if m.start == m.end { m.end + 1 } else { m.end };
                        if npos > inp.len() {
                            break;
                        }
                    }
                    assert_eq!(
                        fast_matches, nfa_matches,
                        "mismatch for /{pat}/{fl} on {:?}",
                        s
                    );
                }
            }
        }
    }

    #[test]
    fn fast_replace_es2024_edge_cases_and_monkey_patch_bailout() {
        // Heading backtracking + UTF-16 widening + overlapping prefix + $10/$01/$$/$&/$`/$'.
        assert_eq!(
            run_js_str(r###"return "##   \n".replace(/^##\s+(.+)$/gm, "[$1]");"###, true),
            "[ ]\n"
        );
        assert_eq!(
            run_js_str(r###"return "##  \nfoo".replace(/^##\s+(.+)$/gm, "[$1]");"###, true),
            "[foo]"
        );
        assert_eq!(
            run_js_str(r###"return "##   \n##  \nfoo\n## ok".replace(/^##\s+(.+)$/gm, "[$1]");"###, true),
            "[##  ]\nfoo\n[ok]"
        );
        assert_eq!(
            run_js_str(r#"return "***a** **a*b**".replace(/\*\*([^*]+)\*\*/g, "<$1>");"#, true),
            "*<a> **a*b**"
        );
        assert_eq!(
            run_js_str(r#"return "foo".replace(/o/g, "—");"#, true),
            "f——"
        );
        assert_eq!(
            run_js_str(r#"return "ab".replace(/(a)/g, "$10|$0|$00|$$|$&|$`|$'");"#, true),
            "a0|$0|$00|$|a||bb"
        );
        // Monkey-patched RegExp.prototype.exec under --no-lockdown must NOT be bypassed!
        assert_eq!(
            run_js_str(
                r#"
                let calls = 0;
                const orig = RegExp.prototype.exec;
                RegExp.prototype.exec = function(s) { calls++; return orig.call(this, s); };
                const out = "**hi**".replace(/\*\*([^*]+)\*\*/g, "<b>$1</b>");
                return out + ":" + calls;
                "#,
                false
            ),
            "<b>hi</b>:2"
        );
    }

    #[test]
    fn math_pristine_lockdown_and_host_shim_safety() {
        let vm = Vm::new(VmConfig::default()).unwrap();
        assert!(vm.verify_math_pristine());
        assert_ne!(vm.state.vm_fast_flags & VM_FLAG_MATH_PRISTINE_LOCKED, 0);

        // Unlocked VM must NOT set VM_FLAG_MATH_PRISTINE_LOCKED.
        let cfg = VmConfig {
            lockdown: false,
            ..Default::default()
        };
        let mut vm2 = Vm::new(cfg).unwrap();
        assert_eq!(vm2.state.vm_fast_flags & VM_FLAG_MATH_PRISTINE_LOCKED, 0);

        // Host shimming Math.sqrt BEFORE lockdown_intrinsics() must keep VM_FLAG_MATH_PRISTINE_LOCKED = 0!
        let ibc = ibex_compile::compile_source(
            "Math.sqrt = (x) => x + 100;",
            &ibex_compile::CompileOptions::default(),
        )
        .unwrap();
        vm2.run_module(ibc).unwrap();
        vm2.lockdown_intrinsics();
        assert!(!vm2.verify_math_pristine());
        assert_eq!(vm2.state.vm_fast_flags & VM_FLAG_MATH_PRISTINE_LOCKED, 0);
    }
}
