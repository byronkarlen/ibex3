//! Execution engine for pure-Rust UTF-16 / Latin-1 ES2024 `RegExp` VM.
//!
//! Separated from `regexp.rs` to keep source files well within caps while adding:
//! - Fast multiline `^` line-start and literal-prefix prefilters for BOTH Latin-1 and UTF-16.
//! - Zero-backtrack `PossessiveClass` / `PossessiveDot` opcodes.
//! - Zero-per-match-allocation `exec_all_flat` global matcher reusing a single `ExecScratch`.
//!
//! @ref LLP 0003#2-pure-rust-regexp-engine-cratesibex-vmsrcregexprs — RegExp execution engine

use crate::regexp::{
    CaptureSlots, CompiledRegExp, FLAG_I, FLAG_M, FLAG_S, FLAG_U, FLAG_Y, MAX_BACKTRACK_STEPS,
    MAX_BT_STACK, Op, RegExpError, RegExpInput, RegExpMatch, is_digit, is_digit_cp, is_line_term,
    is_line_term_cp, is_space, is_space_cp, is_word, is_word_cp, units_eq,
};

pub(crate) const UNSET: usize = usize::MAX;

/// Flat zero-allocation match table produced by `CompiledRegExp::exec_all_flat`.
/// Each match occupies `stride = num_captures * 2` entries in `caps`:
/// `caps[m * stride + g * 2]` = start (or `UNSET`), `caps[m * stride + g * 2 + 1]` = end (or `UNSET`).
pub struct FlatMatches {
    pub num_captures: usize,
    pub caps: Vec<usize>,
}

impl FlatMatches {
    #[inline(always)]
    pub fn len(&self) -> usize {
        if self.num_captures == 0 {
            0
        } else {
            self.caps.len() / (self.num_captures * 2)
        }
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.caps.is_empty()
    }

    #[inline(always)]
    pub fn match_span(&self, match_idx: usize) -> (usize, usize) {
        let base = match_idx * self.num_captures * 2;
        (self.caps[base], self.caps[base + 1])
    }

    #[inline(always)]
    pub fn capture(&self, match_idx: usize, group: usize) -> Option<(usize, usize)> {
        if group >= self.num_captures {
            return None;
        }
        let base = match_idx * self.num_captures * 2 + group * 2;
        let s = self.caps[base];
        let e = self.caps[base + 1];
        if s != UNSET && e != UNSET {
            Some((s, e))
        } else {
            None
        }
    }
}

#[derive(Copy, Clone)]
enum BtEntry {
    Branch {
        pc: usize,
        sp: usize,
        caps_off: usize,
        prog_off: usize,
    },
    Range {
        pc: usize,
        sp_cur: usize,
        sp_min: usize,
        caps_off: usize,
        prog_off: usize,
    },
}

#[derive(Default)]
pub(crate) struct ExecScratch {
    pub(crate) caps: Vec<usize>,
    pub(crate) prog: Vec<usize>,
    bt: Vec<BtEntry>,
    bt_caps: Vec<usize>,
    bt_prog: Vec<usize>,
    sub_pool: Option<Box<ExecScratch>>,
}

impl ExecScratch {
    pub(crate) fn new(num_cap_slots: usize, num_prog_slots: usize) -> Self {
        Self {
            caps: vec![UNSET; num_cap_slots],
            prog: vec![UNSET; num_prog_slots],
            bt: Vec::with_capacity(32),
            bt_caps: Vec::with_capacity(num_cap_slots * 8),
            bt_prog: Vec::with_capacity(num_prog_slots * 8),
            sub_pool: None,
        }
    }

    #[inline]
    pub(crate) fn reset_for_reuse(&mut self) {
        self.caps.clear();
        self.prog.clear();
        self.bt.clear();
        self.bt_caps.clear();
        self.bt_prog.clear();
        self.sub_pool = None;
        if self.bt.capacity() > 4096 {
            self.bt.shrink_to(256);
        }
        if self.bt_caps.capacity() > 4096 {
            self.bt_caps.shrink_to(256);
        }
        if self.bt_prog.capacity() > 4096 {
            self.bt_prog.shrink_to(256);
        }
    }

    #[inline(always)]
    pub(crate) fn prepare(&mut self, num_cap_slots: usize, num_prog_slots: usize) {
        self.caps.clear();
        self.caps.resize(num_cap_slots, UNSET);
        self.prog.clear();
        self.prog.resize(num_prog_slots, UNSET);
        self.bt.clear();
        self.bt_caps.clear();
        self.bt_prog.clear();
    }

    #[inline(always)]
    pub(crate) fn reset(&mut self) {
        self.caps.fill(UNSET);
        if !self.prog.is_empty() {
            self.prog.fill(UNSET);
        }
        self.bt.clear();
        self.bt_caps.clear();
        self.bt_prog.clear();
    }
}

#[inline(always)]
fn read_u16_le(bytes: &[u8], unit_idx: usize) -> u16 {
    let off = unit_idx * 2;
    u16::from_le_bytes([bytes[off], bytes[off + 1]])
}

#[inline]
fn find_line_term_latin1(bytes: &[u8], start: usize) -> Option<usize> {
    crate::simd::find_byte2_simd(&bytes[start..], b'\n', b'\r').map(|rel| start + rel)
}

#[inline]
fn find_line_term_utf16(bytes: &[u8], start_unit: usize, len_units: usize) -> Option<usize> {
    crate::simd::find_u16_line_term_le_bytes_simd(&bytes[start_unit * 2..len_units * 2])
        .map(|rel| start_unit + rel)
}

#[inline]
fn find_ascii_unit_utf16(bytes: &[u8], start_unit: usize, len_units: usize, needle: u8) -> Option<usize> {
    crate::simd::find_u16_le_bytes_simd(&bytes[start_unit * 2..len_units * 2], needle as u16)
        .map(|rel| start_unit + rel)
}

#[inline]
fn utf16_matches_ascii(bytes: &[u8], unit_pos: usize, ascii: &[u8]) -> bool {
    for (k, &b) in ascii.iter().enumerate() {
        if read_u16_le(bytes, unit_pos + k) != b as u16 {
            return false;
        }
    }
    true
}

impl CompiledRegExp {
    /// Execute this RegExp starting at code-unit offset `start_index` with the default step cap.
    /// When `sticky` (`/y` flag) is true, matches ONLY at `start_index`.
    pub fn exec_at(
        &self,
        input: RegExpInput<'_>,
        start_index: usize,
    ) -> Result<Option<RegExpMatch>, RegExpError> {
        self.exec_at_budgeted(input, start_index, MAX_BACKTRACK_STEPS).0
    }

    /// Fast path for trivial 1-atom non-Unicode regexes (`/\w/`, `/\s/`, `/\d/`, `/[^...]/`),
    /// strictly bounded by `steps_left` (1 step per 16 scanned code units, min 1).
    #[inline]
    fn try_fast_single_atom(
        &self,
        input: RegExpInput<'_>,
        start_index: usize,
        steps_left: &mut usize,
    ) -> Result<Option<Option<(usize, usize)>>, RegExpError> {
        if self.ops.len() != 4 || self.num_captures != 1 {
            return Ok(None);
        }
        if (self.flags & FLAG_U) != 0
            && (!matches!(input, RegExpInput::Latin1(_)) || (self.flags & FLAG_I) != 0)
        {
            return Ok(None);
        }
        if !matches!(
            (&self.ops[0], &self.ops[2], &self.ops[3]),
            (Op::Save(0), Op::Save(1), Op::Match)
        ) || !matches!(
            &self.ops[1],
            Op::Word(_) | Op::Space(_) | Op::Digit(_) | Op::Class(_) | Op::Lit(_)
        ) {
            return Ok(None);
        }
        if *steps_left == 0 {
            return Err(RegExpError::BudgetExceeded);
        }
        let len = input.len();
        if start_index >= len {
            *steps_left -= 1;
            return Ok(Some(None));
        }
        let sticky = (self.flags & FLAG_Y) != 0;
        let icase = (self.flags & FLAG_I) != 0;
        let unicode = (self.flags & FLAG_U) != 0;
        let end_scan = if sticky { start_index + 1 } else { len };
        let scan_limit = end_scan.min(start_index.saturating_add((*steps_left).saturating_mul(16)));
        fn scan_single_atom(
            input: RegExpInput<'_>,
            start: usize,
            limit: usize,
            mut pred: impl FnMut(u16) -> bool,
        ) -> Option<usize> {
            match input {
                RegExpInput::Latin1(b) => {
                    for (i, &ch) in b[start..limit].iter().enumerate() {
                        if pred(ch as u16) {
                            return Some(start + i);
                        }
                    }
                }
                RegExpInput::Utf16(b) => {
                    for p in start..limit {
                        if pred(read_u16_le(b, p)) {
                            return Some(p);
                        }
                    }
                }
            }
            None
        }
        let found = match &self.ops[1] {
            Op::Word(neg) => scan_single_atom(input, start_index, scan_limit, |u| is_word(u) != *neg),
            Op::Space(neg) => scan_single_atom(input, start_index, scan_limit, |u| is_space(u) != *neg),
            Op::Digit(neg) => scan_single_atom(input, start_index, scan_limit, |u| is_digit(u) != *neg),
            Op::Class(cid) => {
                let cls = &self.classes[*cid as usize];
                scan_single_atom(input, start_index, scan_limit, |u| cls.matches(u, icase))
            }
            Op::Lit(lit) => {
                scan_single_atom(input, start_index, scan_limit, |u| units_eq(u, *lit, icase, unicode))
            }
            _ => unreachable!(),
        };
        if let Some(p) = found {
            let scanned = (p - start_index) + 1;
            charge_steps(steps_left, (scanned / 16).max(1))?;
            return Ok(Some(Some((p, p + 1))));
        }
        let scanned = scan_limit - start_index;
        charge_steps(steps_left, scanned.div_ceil(16).max(1))?;
        if scan_limit < end_scan {
            *steps_left = 0;
            return Err(RegExpError::BudgetExceeded);
        }
        Ok(Some(None))
    }

    #[inline]
    fn try_fast_prefix_budgeted(
        &self,
        input: RegExpInput<'_>,
        start_index: usize,
        steps_left: &mut usize,
    ) -> Result<Option<Option<(usize, usize)>>, RegExpError> {
        if *steps_left > 0
            && let Some(fast) = self
                .fast_matcher
                .try_exec(input, start_index, self.flags, steps_left)?
        {
            return Ok(Some(fast));
        }
        if let Some(fast) = self.try_fast_single_atom(input, start_index, steps_left)? {
            return Ok(Some(fast));
        }
        if self.has_first_ascii_mask && ((self.flags & FLAG_Y) != 0 || self.anchored_start) {
            if (self.anchored_start && start_index > 0) || start_index >= input.len() {
                return Ok(Some(None));
            }
            let u = input.unit(start_index);
            if u < 128 && !self.first_ascii_allows(u as u8) {
                return Ok(Some(None));
            }
        }
        Ok(None)
    }

    /// Execute this RegExp with an explicit deterministic `step_budget`, returning both the
    /// match result and the exact number of steps consumed (even on early stop or error).
    pub fn exec_at_budgeted(
        &self,
        input: RegExpInput<'_>,
        start_index: usize,
        step_budget: usize,
    ) -> (Result<Option<RegExpMatch>, RegExpError>, usize) {
        let mut scratch = ExecScratch::new(self.num_captures * 2, self.num_progress_slots);
        self.exec_at_budgeted_with_scratch(input, start_index, step_budget, &mut scratch)
    }

    pub(crate) fn exec_at_budgeted_with_scratch(
        &self,
        input: RegExpInput<'_>,
        start_index: usize,
        step_budget: usize,
        scratch: &mut ExecScratch,
    ) -> (Result<Option<RegExpMatch>, RegExpError>, usize) {
        let mut steps_left = step_budget;
        match self.try_fast_prefix_budgeted(input, start_index, &mut steps_left) {
            Ok(Some(fast)) => {
                let cap1 = self.fast_matcher.is_cap1_whole_match();
                let captures = CaptureSlots::from_single(fast, cap1);
                return (
                    Ok(fast.map(|(start, end)| RegExpMatch { start, end, captures })),
                    step_budget.saturating_sub(steps_left).max(1),
                );
            }
            Err(e) => return (Err(e), step_budget.saturating_sub(steps_left)),
            Ok(None) => {}
        }
        if let Some(r) = crate::regexp_dfa::try_dfa_exec_latin1(self, input, start_index, step_budget) { return r; }
        scratch.prepare(self.num_captures * 2, self.num_progress_slots);
        let res = match self.exec_next_into(input, start_index, scratch, &mut steps_left) {
            Ok(true) => {
                let start = scratch.caps[0];
                let end = scratch.caps[1];
                let captures = CaptureSlots::from_iter_exact((0..self.num_captures).map(|i| {
                    let (s, e) = (scratch.caps[i * 2], scratch.caps[i * 2 + 1]);
                    if s != UNSET && e != UNSET { Some((s, e)) } else { None }
                }));
                Ok(Some(RegExpMatch { start, end, captures }))
            }
            Ok(false) => Ok(None),
            Err(e) => Err(e),
        };
        (res, step_budget.saturating_sub(steps_left))
    }

    /// Zero-allocation test returning `Some(match_end)` on match (for `RegExp.prototype.test`).
    pub(crate) fn test_at_budgeted_with_scratch(
        &self,
        input: RegExpInput<'_>,
        start_index: usize,
        step_budget: usize,
        scratch: &mut ExecScratch,
    ) -> (Result<Option<usize>, RegExpError>, usize) {
        let mut steps_left = step_budget;
        match self.try_fast_prefix_budgeted(input, start_index, &mut steps_left) {
            Ok(Some(fast)) => {
                return (
                    Ok(fast.map(|(_, end)| end)),
                    step_budget.saturating_sub(steps_left).max(1),
                );
            }
            Err(e) => return (Err(e), step_budget.saturating_sub(steps_left)),
            Ok(None) => {}
        }
        if let Some(r) = crate::regexp_dfa::try_dfa_test_latin1(self, input, start_index, step_budget) { return r; }
        scratch.prepare(self.num_captures * 2, self.num_progress_slots);
        let res = match self.exec_next_into(input, start_index, scratch, &mut steps_left) {
            Ok(true) => Ok(Some(scratch.caps[1])),
            Ok(false) => Ok(None),
            Err(e) => Err(e),
        };
        (res, step_budget.saturating_sub(steps_left))
    }

    /// Find all matches (or just the first if `!global`) into a flat capture buffer,
    /// reusing a single `ExecScratch` with zero per-match heap allocations!
    pub fn exec_all_flat(
        &self,
        input: RegExpInput<'_>,
        global: bool,
    ) -> Result<FlatMatches, RegExpError> {
        self.exec_all_flat_budgeted(input, global, MAX_BACKTRACK_STEPS).0
    }

    /// Find all matches under a single shared `step_budget` across the entire scan,
    /// returning `(result, steps_spent)` even when matching stops early.
    pub fn exec_all_flat_budgeted(
        &self,
        input: RegExpInput<'_>,
        global: bool,
        step_budget: usize,
    ) -> (Result<FlatMatches, RegExpError>, usize) {
        let mut scratch = ExecScratch::new(self.num_captures * 2, self.num_progress_slots);
        self.exec_all_flat_budgeted_with_scratch(input, global, step_budget, &mut scratch)
    }

    pub(crate) fn exec_all_flat_budgeted_with_scratch(
        &self,
        input: RegExpInput<'_>,
        global: bool,
        step_budget: usize,
        scratch: &mut ExecScratch,
    ) -> (Result<FlatMatches, RegExpError>, usize) {
        let fast_cost = input.len().max(1);
        if step_budget >= fast_cost
            && let Some(fm) = self.fast_matcher.try_exec_all_latin1(input, global, self.flags, self.num_captures)
        {
            return (Ok(fm), fast_cost);
        }
        if let Some(r) = crate::regexp_dfa::try_dfa_exec_all_latin1(self, input, global, step_budget) { return r; }
        let len = input.len();
        let unicode = (self.flags & FLAG_U) != 0;
        let stride = self.num_captures * 2;
        scratch.prepare(stride, self.num_progress_slots);
        let mut out_caps = Vec::with_capacity(if global { stride * 8 } else { stride });
        let mut pos = 0usize;
        let mut steps_left = step_budget;

        while pos <= len {
            match self.exec_next_into(input, pos, scratch, &mut steps_left) {
                Ok(true) => {}
                Ok(false) => break,
                Err(e) => return (Err(e), step_budget.saturating_sub(steps_left)),
            }
            let m_start = scratch.caps[0];
            let m_end = scratch.caps[1];
            out_caps.extend_from_slice(&scratch.caps);
            if !global {
                break;
            }
            if m_start == m_end {
                pos = input.advance_index(m_end, unicode);
            } else {
                pos = m_end;
            }
        }
        (
            Ok(FlatMatches {
                num_captures: self.num_captures,
                caps: out_caps,
            }),
            step_budget.saturating_sub(steps_left),
        )
    }

    /// Search for the next match at or after `start_index`, writing captures into `scratch.caps`.
    fn exec_next_into(
        &self,
        input: RegExpInput<'_>,
        start_index: usize,
        scratch: &mut ExecScratch,
        steps_left: &mut usize,
    ) -> Result<bool, RegExpError> {
        if *steps_left == 0 {
            return Err(RegExpError::BudgetExceeded);
        }
        *steps_left -= 1;
        let len = input.len();
        if start_index > len {
            return Ok(false);
        }
        let unicode = (self.flags & FLAG_U) != 0;
        let sticky = (self.flags & FLAG_Y) != 0;
        let max_start = if sticky || self.anchored_start {
            if self.anchored_start && start_index > 0 {
                return Ok(false);
            }
            start_index
        } else {
            len
        };

        let mut pos = start_index;

        // Fast multiline `^` line-start scanner on BOTH Latin-1 and UTF-16 inputs!
        if !sticky && self.multiline_anchored_start {
            let plen = self.literal_prefix.len();
            match input {
                RegExpInput::Latin1(bytes) => {
                    if pos > 0 && bytes[pos - 1] != b'\n' && bytes[pos - 1] != b'\r' {
                        if let Some(lt) = find_line_term_latin1(bytes, pos) {
                            pos = lt + 1;
                        } else {
                            return Ok(false);
                        }
                    }
                    while pos <= len {
                        if *steps_left == 0 {
                            return Err(RegExpError::BudgetExceeded);
                        }
                        *steps_left -= 1;
                        let prefix_ok = plen == 0
                            || (pos + plen <= len && bytes[pos..pos + plen] == self.literal_prefix[..]);
                        if prefix_ok && self.try_at(input, pos, scratch, steps_left)? {
                            return Ok(true);
                        }
                        if pos >= len {
                            break;
                        }
                        if let Some(lt) = find_line_term_latin1(bytes, pos) {
                            pos = lt + 1;
                        } else {
                            break;
                        }
                    }
                    return Ok(false);
                }
                RegExpInput::Utf16(bytes) => {
                    if pos > 0 && !is_line_term(read_u16_le(bytes, pos - 1)) {
                        if let Some(lt) = find_line_term_utf16(bytes, pos, len) {
                            pos = lt + 1;
                        } else {
                            return Ok(false);
                        }
                    }
                    while pos <= len {
                        if *steps_left == 0 {
                            return Err(RegExpError::BudgetExceeded);
                        }
                        *steps_left -= 1;
                        let prefix_ok = plen == 0
                            || (pos + plen <= len && utf16_matches_ascii(bytes, pos, &self.literal_prefix));
                        if prefix_ok && self.try_at(input, pos, scratch, steps_left)? {
                            return Ok(true);
                        }
                        if pos >= len {
                            break;
                        }
                        if let Some(lt) = find_line_term_utf16(bytes, pos, len) {
                            pos = lt + 1;
                        } else {
                            break;
                        }
                    }
                    return Ok(false);
                }
            }
        }

        // Fast literal-prefix scanner on BOTH Latin-1 and UTF-16 inputs!
        if !sticky && !self.anchored_start && !self.literal_prefix.is_empty() {
            let first = self.literal_prefix[0];
            let plen = self.literal_prefix.len();
            match input {
                RegExpInput::Latin1(bytes) => {
                    while pos + plen <= len {
                        if *steps_left == 0 {
                            return Err(RegExpError::BudgetExceeded);
                        }
                        *steps_left -= 1;
                        let Some(rel) = crate::simd::find_byte_simd(&bytes[pos..], first) else {
                            return Ok(false);
                        };
                        pos += rel;
                        if pos + plen > len {
                            return Ok(false);
                        }
                        if (plen == 1 || bytes[pos..pos + plen] == self.literal_prefix[..])
                            && self.try_at(input, pos, scratch, steps_left)?
                        {
                            return Ok(true);
                        }
                        pos += 1;
                    }
                    return Ok(false);
                }
                RegExpInput::Utf16(bytes) => {
                    while pos + plen <= len {
                        if *steps_left == 0 {
                            return Err(RegExpError::BudgetExceeded);
                        }
                        *steps_left -= 1;
                        let Some(hit) = find_ascii_unit_utf16(bytes, pos, len, first) else {
                            return Ok(false);
                        };
                        pos = hit;
                        if pos + plen > len {
                            return Ok(false);
                        }
                        if (plen == 1 || utf16_matches_ascii(bytes, pos, &self.literal_prefix))
                            && self.try_at(input, pos, scratch, steps_left)?
                        {
                            return Ok(true);
                        }
                        pos += 1;
                    }
                    return Ok(false);
                }
            }
        }

        let fbm = if matches!(input, RegExpInput::Latin1(_)) { self.fast_matcher.latin1_first_byte_mask() } else { None };
        while pos <= max_start {
            if let (Some((mask, bail)), RegExpInput::Latin1(bytes)) = (fbm, input) {
                if pos >= len { break; }
                let b = bytes[pos];
                if !if b < 128 { ((mask[(b >> 6) as usize] >> (b & 63)) & 1) != 0 } else { bail } {
                    if pos == max_start { break; }
                    pos += 1; continue;
                }
            } else if self.has_first_ascii_mask {
                if pos >= len {
                    break;
                }
                let u = input.unit(pos);
                if u < 128 && !self.first_ascii_allows(u as u8) {
                    if pos == max_start {
                        break;
                    }
                    pos += 1;
                    continue;
                }
            }
            if self.try_at(input, pos, scratch, steps_left)? {
                return Ok(true);
            }
            if pos == max_start {
                break;
            }
            pos = input.advance_index(pos, unicode);
        }
        Ok(false)
    }

    #[inline]
    fn try_at(
        &self,
        input: RegExpInput<'_>,
        start_sp: usize,
        scratch: &mut ExecScratch,
        steps_left: &mut usize,
    ) -> Result<bool, RegExpError> {
        scratch.reset();
        if self.exec_ops(&self.ops, input, start_sp, false, scratch, steps_left)? {
            if scratch.caps[0] == UNSET {
                scratch.caps[0] = start_sp;
            }
            if scratch.caps[1] == UNSET {
                scratch.caps[1] = start_sp;
            }
            Ok(true)
        } else {
            Ok(false)
        }
    }

    #[inline]
    fn scan_class_run(&self, cid: u16, input: RegExpInput<'_>, start: usize, icase: bool) -> usize {
        let cc = &self.classes[cid as usize];
        let len = input.len();
        let mut sp = start;
        match input {
            RegExpInput::Latin1(b) if !icase && cc.specials == 0 && cc.unicode_props.is_empty() => {
                let bits = cc.ascii_bits;
                let neg = cc.negated;
                let has_ranges = !cc.ranges.is_empty();
                while sp < len {
                    let ch = b[sp];
                    let mut hit = if ch < 128 {
                        ((bits[(ch >> 6) as usize] >> (ch & 63)) & 1) != 0
                    } else if has_ranges {
                        cc.matches_non_ascii(ch as u16, false)
                    } else {
                        false
                    };
                    if neg {
                        hit = !hit;
                    }
                    if !hit {
                        break;
                    }
                    sp += 1;
                }
            }
            RegExpInput::Utf16(b) if !icase && cc.specials == 0 && cc.unicode_props.is_empty() => {
                let bits = cc.ascii_bits;
                let neg = cc.negated;
                let has_ranges = !cc.ranges.is_empty();
                while sp < len {
                    let u = read_u16_le(b, sp);
                    let mut hit = if u < 128 {
                        let ch = u as u8;
                        ((bits[(ch >> 6) as usize] >> (ch & 63)) & 1) != 0
                    } else if has_ranges {
                        cc.matches_non_ascii(u, false)
                    } else {
                        false
                    };
                    if neg {
                        hit = !hit;
                    }
                    if !hit {
                        break;
                    }
                    sp += 1;
                }
            }
            _ => {
                while sp < len && cc.matches(input.unit(sp), icase) {
                    sp += 1;
                }
            }
        }
        sp
    }

    #[inline]
    fn scan_dot_run(&self, input: RegExpInput<'_>, start: usize, dot_all: bool) -> usize {
        let len = input.len();
        if dot_all {
            return len;
        }
        match input {
            RegExpInput::Latin1(b) => find_line_term_latin1(b, start).unwrap_or(len),
            RegExpInput::Utf16(b) => find_line_term_utf16(b, start, len).unwrap_or(len),
        }
    }

    /// Unicode-aware code-point scan returning `(end_sp, cp_count, min_sp)`.
    #[inline]
    fn scan_unicode_run<F: Fn(u32) -> bool>(
        input: RegExpInput<'_>,
        start: usize,
        min: usize,
        pred: F,
    ) -> (usize, usize, usize) {
        let len = input.len();
        let mut sp = start;
        let mut count = 0usize;
        let mut min_sp = start;
        while sp < len {
            let (cp, w) = input.decode_forward(sp, true);
            if !pred(cp) {
                break;
            }
            sp += w;
            count += 1;
            if count == min {
                min_sp = sp;
            }
        }
        (sp, count, min_sp)
    }

    fn exec_ops(
        &self,
        ops: &[Op],
        input: RegExpInput<'_>,
        start_sp: usize,
        reverse: bool,
        scratch: &mut ExecScratch,
        steps_left: &mut usize,
    ) -> Result<bool, RegExpError> {
        let len = input.len();
        let icase = (self.flags & FLAG_I) != 0;
        let multiline = (self.flags & FLAG_M) != 0;
        let dot_all = (self.flags & FLAG_S) != 0;
        let unicode = (self.flags & FLAG_U) != 0;
        let unicode_utf16 = unicode && matches!(input, RegExpInput::Utf16(_));

        let mut pc = 0usize;
        let mut sp = start_sp;
        let cap_len = scratch.caps.len();
        let prog_len = scratch.prog.len();

        loop {
            if *steps_left == 0 {
                return Err(RegExpError::BudgetExceeded);
            }
            *steps_left -= 1;

            let matched = match &ops[pc] {
                Op::Match => return Ok(true),
                Op::Lit(u) => {
                    if !reverse {
                        if sp < len && units_eq(input.unit(sp), *u, icase, unicode) {
                            sp += 1;
                            pc += 1;
                            true
                        } else {
                            false
                        }
                    } else if sp > 0 && units_eq(input.unit(sp - 1), *u, icase, unicode) {
                        sp -= 1;
                        pc += 1;
                        true
                    } else {
                        false
                    }
                }
                Op::LitBytes(lit) => {
                    let n = lit.len();
                    if sp + n <= len {
                        let ok = match input {
                            RegExpInput::Latin1(b) => &b[sp..sp + n] == lit.as_slice(),
                            RegExpInput::Utf16(b) => utf16_matches_ascii(b, sp, lit),
                        };
                        if ok {
                            sp += n;
                            pc += 1;
                            true
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                }
                Op::Dot => {
                    if !unicode_utf16 {
                        if !reverse {
                            if sp < len && (dot_all || !is_line_term(input.unit(sp))) {
                                sp += 1;
                                pc += 1;
                                true
                            } else {
                                false
                            }
                        } else if sp > 0 && (dot_all || !is_line_term(input.unit(sp - 1))) {
                            sp -= 1;
                            pc += 1;
                            true
                        } else {
                            false
                        }
                    } else if !reverse {
                        if sp < len {
                            let (cp, w) = input.decode_forward(sp, true);
                            if dot_all || !is_line_term_cp(cp) {
                                sp += w;
                                pc += 1;
                                true
                            } else {
                                false
                            }
                        } else {
                            false
                        }
                    } else if sp > 0 {
                        let (cp, w) = input.decode_backward(sp, true);
                        if dot_all || !is_line_term_cp(cp) {
                            sp -= w;
                            pc += 1;
                            true
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                }
                Op::Class(cid) => {
                    let cc = &self.classes[*cid as usize];
                    if !unicode_utf16 {
                        if !reverse {
                            if sp < len && cc.matches(input.unit(sp), icase) {
                                sp += 1;
                                pc += 1;
                                true
                            } else {
                                false
                            }
                        } else if sp > 0 && cc.matches(input.unit(sp - 1), icase) {
                            sp -= 1;
                            pc += 1;
                            true
                        } else {
                            false
                        }
                    } else if !reverse {
                        if sp < len {
                            let (cp, w) = input.decode_forward(sp, true);
                            if cc.matches_cp(cp, icase) {
                                sp += w;
                                pc += 1;
                                true
                            } else {
                                false
                            }
                        } else {
                            false
                        }
                    } else if sp > 0 {
                        let (cp, w) = input.decode_backward(sp, true);
                        if cc.matches_cp(cp, icase) {
                            sp -= w;
                            pc += 1;
                            true
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                }
                Op::PossessiveClass(cid, min) => {
                    let start = sp;
                    let count = if !unicode_utf16 {
                        sp = self.scan_class_run(*cid, input, start, icase);
                        sp - start
                    } else {
                        let cc = &self.classes[*cid as usize];
                        let (end_sp, cnt, _) =
                            Self::scan_unicode_run(input, start, *min, |cp| cc.matches_cp(cp, icase));
                        sp = end_sp;
                        cnt
                    };
                    charge_steps(steps_left, count)?;
                    if count < *min {
                        false
                    } else {
                        pc += 1;
                        true
                    }
                }
                Op::PossessiveDot(min) => {
                    let start = sp;
                    let count = if !unicode_utf16 {
                        sp = self.scan_dot_run(input, start, dot_all);
                        sp - start
                    } else {
                        let (end_sp, cnt, _) = Self::scan_unicode_run(input, start, *min, |cp| {
                            dot_all || !is_line_term_cp(cp)
                        });
                        sp = end_sp;
                        cnt
                    };
                    charge_steps(steps_left, count)?;
                    if count < *min {
                        false
                    } else {
                        pc += 1;
                        true
                    }
                }
                Op::GreedyClass(cid, min) => {
                    let start = sp;
                    let (count, min_sp) = if !unicode_utf16 {
                        sp = self.scan_class_run(*cid, input, start, icase);
                        (sp - start, start + *min)
                    } else {
                        let cc = &self.classes[*cid as usize];
                        let (end_sp, cnt, msp) =
                            Self::scan_unicode_run(input, start, *min, |cp| cc.matches_cp(cp, icase));
                        sp = end_sp;
                        (cnt, msp)
                    };
                    charge_steps(steps_left, count)?;
                    if count < *min {
                        false
                    } else {
                        if count > *min {
                            let prev = if unicode_utf16 {
                                sp - input.decode_backward(sp, true).1
                            } else {
                                sp - 1
                            };
                            push_range(scratch, pc + 1, prev, min_sp)?;
                        }
                        pc += 1;
                        true
                    }
                }
                Op::GreedyDot(min) => {
                    let start = sp;
                    let (count, min_sp) = if !unicode_utf16 {
                        sp = self.scan_dot_run(input, start, dot_all);
                        (sp - start, start + *min)
                    } else {
                        let (end_sp, cnt, msp) = Self::scan_unicode_run(input, start, *min, |cp| {
                            dot_all || !is_line_term_cp(cp)
                        });
                        sp = end_sp;
                        (cnt, msp)
                    };
                    charge_steps(steps_left, count)?;
                    if count < *min {
                        false
                    } else {
                        if count > *min {
                            let prev = if unicode_utf16 {
                                sp - input.decode_backward(sp, true).1
                            } else {
                                sp - 1
                            };
                            push_range(scratch, pc + 1, prev, min_sp)?;
                        }
                        pc += 1;
                        true
                    }
                }
                Op::GreedyDigit(neg, min) => {
                    let start = sp;
                    let (count, min_sp) = if !unicode_utf16 {
                        while sp < len && (is_digit(input.unit(sp)) != *neg) {
                            sp += 1;
                        }
                        (sp - start, start + *min)
                    } else {
                        let (end_sp, cnt, msp) = Self::scan_unicode_run(input, start, *min, |cp| {
                            is_digit_cp(cp) != *neg
                        });
                        sp = end_sp;
                        (cnt, msp)
                    };
                    charge_steps(steps_left, count)?;
                    if count < *min {
                        false
                    } else {
                        if count > *min {
                            let prev = if unicode_utf16 {
                                sp - input.decode_backward(sp, true).1
                            } else {
                                sp - 1
                            };
                            push_range(scratch, pc + 1, prev, min_sp)?;
                        }
                        pc += 1;
                        true
                    }
                }
                Op::GreedyWord(neg, min) => {
                    let start = sp;
                    let (count, min_sp) = if !unicode_utf16 {
                        while sp < len && (is_word(input.unit(sp)) != *neg) {
                            sp += 1;
                        }
                        (sp - start, start + *min)
                    } else {
                        let (end_sp, cnt, msp) = Self::scan_unicode_run(input, start, *min, |cp| {
                            is_word_cp(cp) != *neg
                        });
                        sp = end_sp;
                        (cnt, msp)
                    };
                    charge_steps(steps_left, count)?;
                    if count < *min {
                        false
                    } else {
                        if count > *min {
                            let prev = if unicode_utf16 {
                                sp - input.decode_backward(sp, true).1
                            } else {
                                sp - 1
                            };
                            push_range(scratch, pc + 1, prev, min_sp)?;
                        }
                        pc += 1;
                        true
                    }
                }
                Op::GreedySpace(neg, min) => {
                    let start = sp;
                    let (count, min_sp) = if !unicode_utf16 {
                        while sp < len && (is_space(input.unit(sp)) != *neg) {
                            sp += 1;
                        }
                        (sp - start, start + *min)
                    } else {
                        let (end_sp, cnt, msp) = Self::scan_unicode_run(input, start, *min, |cp| {
                            is_space_cp(cp) != *neg
                        });
                        sp = end_sp;
                        (cnt, msp)
                    };
                    charge_steps(steps_left, count)?;
                    if count < *min {
                        false
                    } else {
                        if count > *min {
                            let prev = if unicode_utf16 {
                                sp - input.decode_backward(sp, true).1
                            } else {
                                sp - 1
                            };
                            push_range(scratch, pc + 1, prev, min_sp)?;
                        }
                        pc += 1;
                        true
                    }
                }
                Op::Digit(neg) => {
                    if !unicode_utf16 {
                        if !reverse {
                            if sp < len && (is_digit(input.unit(sp)) != *neg) {
                                sp += 1;
                                pc += 1;
                                true
                            } else {
                                false
                            }
                        } else if sp > 0 && (is_digit(input.unit(sp - 1)) != *neg) {
                            sp -= 1;
                            pc += 1;
                            true
                        } else {
                            false
                        }
                    } else if !reverse {
                        if sp < len {
                            let (cp, w) = input.decode_forward(sp, true);
                            if is_digit_cp(cp) != *neg {
                                sp += w;
                                pc += 1;
                                true
                            } else {
                                false
                            }
                        } else {
                            false
                        }
                    } else if sp > 0 {
                        let (cp, w) = input.decode_backward(sp, true);
                        if is_digit_cp(cp) != *neg {
                            sp -= w;
                            pc += 1;
                            true
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                }
                Op::Word(neg) => {
                    if !unicode_utf16 {
                        if !reverse {
                            if sp < len && (is_word(input.unit(sp)) != *neg) {
                                sp += 1;
                                pc += 1;
                                true
                            } else {
                                false
                            }
                        } else if sp > 0 && (is_word(input.unit(sp - 1)) != *neg) {
                            sp -= 1;
                            pc += 1;
                            true
                        } else {
                            false
                        }
                    } else if !reverse {
                        if sp < len {
                            let (cp, w) = input.decode_forward(sp, true);
                            if is_word_cp(cp) != *neg {
                                sp += w;
                                pc += 1;
                                true
                            } else {
                                false
                            }
                        } else {
                            false
                        }
                    } else if sp > 0 {
                        let (cp, w) = input.decode_backward(sp, true);
                        if is_word_cp(cp) != *neg {
                            sp -= w;
                            pc += 1;
                            true
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                }
                Op::Space(neg) => {
                    if !unicode_utf16 {
                        if !reverse {
                            if sp < len && (is_space(input.unit(sp)) != *neg) {
                                sp += 1;
                                pc += 1;
                                true
                            } else {
                                false
                            }
                        } else if sp > 0 && (is_space(input.unit(sp - 1)) != *neg) {
                            sp -= 1;
                            pc += 1;
                            true
                        } else {
                            false
                        }
                    } else if !reverse {
                        if sp < len {
                            let (cp, w) = input.decode_forward(sp, true);
                            if is_space_cp(cp) != *neg {
                                sp += w;
                                pc += 1;
                                true
                            } else {
                                false
                            }
                        } else {
                            false
                        }
                    } else if sp > 0 {
                        let (cp, w) = input.decode_backward(sp, true);
                        if is_space_cp(cp) != *neg {
                            sp -= w;
                            pc += 1;
                            true
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                }
                Op::AnchorStart => {
                    let ok = sp == 0 || (multiline && is_line_term(input.unit(sp - 1)));
                    if ok {
                        pc += 1;
                    }
                    ok
                }
                Op::AnchorEnd => {
                    let ok = sp == len || (multiline && is_line_term(input.unit(sp)));
                    if ok {
                        pc += 1;
                    }
                    ok
                }
                Op::WordBoundary(neg) => {
                    let left_w = sp > 0 && is_word(input.unit(sp - 1));
                    let right_w = sp < len && is_word(input.unit(sp));
                    let ok = (left_w != right_w) != *neg;
                    if ok {
                        pc += 1;
                    }
                    ok
                }
                Op::Backref(idx) => {
                    let gi = *idx as usize;
                    if gi >= self.num_captures {
                        pc += 1;
                        true
                    } else {
                        let s = scratch.caps[gi * 2];
                        let e = scratch.caps[gi * 2 + 1];
                        if s == UNSET || e == UNSET {
                            pc += 1;
                            true
                        } else {
                            let clen = e - s;
                            charge_steps(steps_left, clen)?;
                            if !reverse {
                                if sp + clen <= len
                                    && (0..clen).all(|k| {
                                        units_eq(input.unit(sp + k), input.unit(s + k), icase, unicode)
                                    })
                                {
                                    sp += clen;
                                    pc += 1;
                                    true
                                } else {
                                    false
                                }
                            } else if sp >= clen
                                && (0..clen).all(|k| {
                                    units_eq(input.unit(sp - clen + k), input.unit(s + k), icase, unicode)
                                })
                            {
                                sp -= clen;
                                pc += 1;
                                true
                            } else {
                                false
                            }
                        }
                    }
                }
                Op::Save(slot) => {
                    scratch.caps[*slot as usize] = sp;
                    pc += 1;
                    true
                }
                Op::ClearCaptures(lo, hi) => {
                    for g in (*lo as usize)..=(*hi as usize) {
                        scratch.caps[g * 2] = UNSET;
                        scratch.caps[g * 2 + 1] = UNSET;
                    }
                    pc += 1;
                    true
                }
                Op::Jump(target) => {
                    pc = *target;
                    true
                }
                Op::Split(first, second) => {
                    if scratch.bt.len() >= MAX_BT_STACK {
                        return Err(RegExpError::StackOverflow);
                    }
                    let caps_off = scratch.bt_caps.len();
                    let prog_off = scratch.bt_prog.len();
                    scratch.bt_caps.extend_from_slice(&scratch.caps);
                    scratch.bt_prog.extend_from_slice(&scratch.prog);
                    scratch.bt.push(BtEntry::Branch {
                        pc: *second,
                        sp,
                        caps_off,
                        prog_off,
                    });
                    pc = *first;
                    true
                }
                Op::MarkProgress(slot) => {
                    scratch.prog[*slot as usize] = sp;
                    pc += 1;
                    true
                }
                Op::CheckProgress(slot) => {
                    if scratch.prog[*slot as usize] == sp {
                        false
                    } else {
                        pc += 1;
                        true
                    }
                }
                Op::SetCounter(slot, val) => {
                    scratch.prog[*slot as usize] = *val;
                    pc += 1;
                    true
                }
                Op::DecCounter(slot) => {
                    scratch.prog[*slot as usize] -= 1;
                    pc += 1;
                    true
                }
                Op::DecAndJnz(slot, target) => {
                    let v = scratch.prog[*slot as usize] - 1;
                    scratch.prog[*slot as usize] = v;
                    pc = if v > 0 { *target } else { pc + 1 };
                    true
                }
                Op::JZero(slot, target) => {
                    pc = if scratch.prog[*slot as usize] == 0 { *target } else { pc + 1 };
                    true
                }
                Op::Lookaround(sub_id, positive, behind) => {
                    let sub = &self.sub_progs[*sub_id as usize];
                    if !*behind && !unicode_utf16 && sub.ops.len() == 2 && matches!(sub.ops[1], Op::Match) {
                        let quick = match sub.ops[0] {
                            Op::Lit(u) => Some(sp < len && units_eq(input.unit(sp), u, icase, unicode)),
                            Op::Class(cid) => Some(sp < len && self.classes[cid as usize].matches(input.unit(sp), icase)),
                            _ => None,
                        };
                        if let Some(hit) = quick {
                            if *steps_left == 0 { return Err(RegExpError::BudgetExceeded); }
                            *steps_left -= 1;
                            if hit == *positive { pc += 1; true } else { false }
                        } else {
                            let mut sub_s = scratch.sub_pool.take().unwrap_or_default();
                            sub_s.prepare(cap_len, prog_len);
                            sub_s.caps.copy_from_slice(&scratch.caps);
                            let res = self.exec_ops(&sub.ops, input, sp, false, &mut sub_s, steps_left);
                            let hit = match res {
                                Ok(h) => { if h && *positive { scratch.caps.copy_from_slice(&sub_s.caps); } scratch.sub_pool = Some(sub_s); h }
                                Err(e) => { scratch.sub_pool = Some(sub_s); return Err(e); }
                            };
                            if hit == *positive { pc += 1; true } else { false }
                        }
                    } else {
                        let mut sub_s = scratch.sub_pool.take().unwrap_or_default();
                        sub_s.prepare(cap_len, prog_len);
                        sub_s.caps.copy_from_slice(&scratch.caps);
                        let res = self.exec_ops(&sub.ops, input, sp, *behind, &mut sub_s, steps_left);
                        let hit = match res {
                            Ok(h) => { if h && *positive { scratch.caps.copy_from_slice(&sub_s.caps); } scratch.sub_pool = Some(sub_s); h }
                            Err(e) => { scratch.sub_pool = Some(sub_s); return Err(e); }
                        };
                        if hit == *positive { pc += 1; true } else { false }
                    }
                }
            };

            if !matched {
                if let Some(entry) = scratch.bt.pop() {
                    match entry {
                        BtEntry::Branch {
                            pc: bpc,
                            sp: bsp,
                            caps_off,
                            prog_off,
                        } => {
                            pc = bpc;
                            sp = bsp;
                            scratch
                                .caps
                                .copy_from_slice(&scratch.bt_caps[caps_off..caps_off + cap_len]);
                            scratch
                                .prog
                                .copy_from_slice(&scratch.bt_prog[prog_off..prog_off + prog_len]);
                            scratch.bt_caps.truncate(caps_off);
                            scratch.bt_prog.truncate(prog_off);
                        }
                        BtEntry::Range {
                            pc: bpc,
                            sp_cur,
                            sp_min,
                            caps_off,
                            prog_off,
                        } => {
                            pc = bpc;
                            sp = sp_cur;
                            scratch
                                .caps
                                .copy_from_slice(&scratch.bt_caps[caps_off..caps_off + cap_len]);
                            scratch
                                .prog
                                .copy_from_slice(&scratch.bt_prog[prog_off..prog_off + prog_len]);
                            if sp_cur > sp_min {
                                let next_sp = if unicode_utf16 {
                                    sp_cur - input.decode_backward(sp_cur, true).1
                                } else {
                                    sp_cur - 1
                                };
                                scratch.bt.push(BtEntry::Range {
                                    pc: bpc,
                                    sp_cur: next_sp,
                                    sp_min,
                                    caps_off,
                                    prog_off,
                                });
                            } else {
                                scratch.bt_caps.truncate(caps_off);
                                scratch.bt_prog.truncate(prog_off);
                            }
                        }
                    }
                } else {
                    return Ok(false);
                }
            }
        }
    }
}

#[inline(always)]
fn charge_steps(steps_left: &mut usize, units: usize) -> Result<(), RegExpError> {
    if units > *steps_left {
        *steps_left = 0;
        return Err(RegExpError::BudgetExceeded);
    }
    *steps_left -= units;
    Ok(())
}

#[inline(always)]
fn push_range(
    scratch: &mut ExecScratch,
    pc: usize,
    sp_cur: usize,
    sp_min: usize,
) -> Result<(), RegExpError> {
    if scratch.bt.len() >= MAX_BT_STACK {
        return Err(RegExpError::StackOverflow);
    }
    let caps_off = scratch.bt_caps.len();
    let prog_off = scratch.bt_prog.len();
    scratch.bt_caps.extend_from_slice(&scratch.caps);
    scratch.bt_prog.extend_from_slice(&scratch.prog);
    scratch.bt.push(BtEntry::Range {
        pc,
        sp_cur,
        sp_min,
        caps_off,
        prog_off,
    });
    Ok(())
}
