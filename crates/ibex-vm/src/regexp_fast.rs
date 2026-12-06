//! Compile-time RegExp AST analysis and zero-backtrack ASCII fast matchers.
//!
//! Populates both:
//! - `RegExpFastEntry` (24-byte C/Rust table for `RegExp.prototype.test`/`exec` and
//!   `RegExpLitTest` when fuel is unlimited), and
//! - `FastMatcher` (attached to `CompiledRegExp` for fast `exec`/`test`/`replace`/`split`
//!   even with `/g`, `/y`, `/u`, or bounded fuel).

use crate::abi::RegExpFastEntry;
use crate::regexp::{
    CompiledRegExp, FLAG_I, FLAG_M, FLAG_U, FLAG_Y, Op, RegExpError, RegExpInput, ascii_flip_case,
    is_digit, is_space, is_word, set_mask_bit,
};
use crate::regexp_exec::FlatMatches;
use crate::regexp_parse::Ast;

#[inline]
fn charge_fast_steps(steps_left: &mut usize, cost: usize) -> Result<(), RegExpError> {
    let c = cost.max(1);
    if *steps_left < c {
        *steps_left = 0;
        return Err(RegExpError::BudgetExceeded);
    }
    *steps_left -= c;
    Ok(())
}

/// One literal branch inside [`FastMatcher::AsciiLiteralAlt`].
#[derive(Clone, Debug)]
pub(crate) struct AsciiAltBranch {
    pub(crate) bytes: Box<[u8]>,
    pub(crate) wb_start: bool,
    pub(crate) wb_end: bool,
}

/// Compile-time classified zero-backtrack fast matcher attached to `CompiledRegExp`.
#[derive(Clone, Debug, Default)]
pub(crate) enum FastMatcher {
    #[default]
    None,
    /// Single-capture non-multiline anchored ASCII class run (`^<atom>*`, `^<atom>+`, `^<atom>*$`, `^<atom>+$`).
    AnchoredClassRun {
        ascii_mask: [u64; 2],
        min_len: usize,
        end_anchor: bool,
        non_ascii_bail: bool,
    },
    /// Single-capture unanchored single ASCII character class (`<atom>`).
    SingleClass {
        ascii_mask: [u64; 2],
        non_ascii_bail: bool,
    },
    /// Single-capture unanchored greedy ASCII class run (`<atom>+`).
    ClassRun {
        ascii_mask: [u64; 2],
        non_ascii_bail: bool,
    },
    /// Sticky (`/y`) 2-branch ASCII literal alternation with optional outer capture (`(a|b)/y`).
    StickyAlt2Lit {
        a: Box<[u8]>,
        b: Box<[u8]>,
        has_cap1: bool,
    },
    /// Single-capture case-sensitive non-multiline ASCII literal (`lit`, `^lit`, `lit$`, `^lit$`).
    Literal {
        bytes: Box<[u8]>,
        anchored_start: bool,
        anchored_end: bool,
    },
    /// Single-capture non-multiline ASCII literal alternation (case-sensitive or `/i`, optional
    /// per-branch `\b` word boundaries) — accelerates WAF/bot/keyword patterns without NFA dispatch.
    ///
    /// @ref LLP 0007.005#2-regexp-fastmatcherasciiliteralalt-cratesibex-vmsrcregexp_fastrs — zero-NFA ASCII literal alternation
    AsciiLiteralAlt {
        first_mask: [u64; 2],
        branches: Box<[AsciiAltBranch]>,
        icase: bool,
    },
    /// Single-capture case-sensitive non-multiline anchored ASCII literal set (`^(?:a|b|...)$`).
    AnchoredLiteralSet {
        min_len: usize,
        max_len: usize,
        len_mask: u64,
        first_mask: [u64; 2],
        lits: Box<[Box<[u8]>]>,
    },
    /// Necessary-condition ASCII byte that every match must consume at or after `start_index`.
    RequiredByte(u8),
    /// Necessary-condition Latin-1 first-byte ASCII mask for unanchored complex alternations.
    FirstByteMask {
        ascii_mask: [u64; 2],
        non_ascii_bail: bool,
    },
}

#[inline(always)]
fn mask_has(mask: &[u64; 2], b: u8) -> bool {
    let m = if b < 64 { mask[0] } else { mask[1] };
    ((m >> (b & 63)) & 1) != 0
}

impl FastMatcher {
    #[inline(always)]
    pub(crate) fn is_cap1_whole_match(&self) -> bool {
        matches!(self, Self::StickyAlt2Lit { has_cap1: true, .. })
    }

    #[inline(always)]
    pub(crate) fn latin1_first_byte_mask(&self) -> Option<([u64; 2], bool)> {
        match *self {
            Self::FirstByteMask {
                ascii_mask,
                non_ascii_bail,
            } => Some((ascii_mask, non_ascii_bail)),
            _ => None,
        }
    }

    /// Fast zero-NFA global/non-global scan into `FlatMatches` for Latin-1 inputs.
    pub(crate) fn try_exec_all_latin1(
        &self,
        input: RegExpInput<'_>,
        global: bool,
        flags: u32,
        num_captures: usize,
    ) -> Option<FlatMatches> {
        let RegExpInput::Latin1(bytes) = input else {
            return None;
        };
        let sticky = (flags & FLAG_Y) != 0;
        if sticky {
            return None;
        }
        let len = bytes.len();
        match self {
            Self::SingleClass {
                ascii_mask,
                non_ascii_bail,
            } => {
                let mut caps = Vec::with_capacity(if global { 16 } else { 2 });
                for (i, &b) in bytes.iter().enumerate() {
                    if b < 128 {
                        if mask_has(ascii_mask, b) {
                            caps.push(i);
                            caps.push(i + 1);
                            if !global {
                                break;
                            }
                        }
                    } else if *non_ascii_bail {
                        return None;
                    }
                }
                Some(FlatMatches {
                    num_captures: 1,
                    caps,
                })
            }
            Self::ClassRun {
                ascii_mask,
                non_ascii_bail,
            } => {
                let mut caps = Vec::with_capacity(if global { 16 } else { 2 });
                let mut p = 0usize;
                while p < len {
                    let b = bytes[p];
                    if b < 128 {
                        if mask_has(ascii_mask, b) {
                            let s = p;
                            p += 1;
                            while p < len {
                                let b2 = bytes[p];
                                if b2 < 128 {
                                    if mask_has(ascii_mask, b2) {
                                        p += 1;
                                    } else {
                                        break;
                                    }
                                } else if *non_ascii_bail {
                                    return None;
                                } else {
                                    break;
                                }
                            }
                            caps.push(s);
                            caps.push(p);
                            if !global {
                                break;
                            }
                        } else {
                            p += 1;
                        }
                    } else if *non_ascii_bail {
                        return None;
                    } else {
                        p += 1;
                    }
                }
                Some(FlatMatches {
                    num_captures: 1,
                    caps,
                })
            }
            Self::AnchoredClassRun { .. } | Self::AnchoredLiteralSet { .. } if !global => {
                let mut dummy = usize::MAX / 64;
                let m = self.try_exec(input, 0, flags, &mut dummy).ok()??;
                let mut caps = Vec::with_capacity(2);
                if let Some((s, e)) = m {
                    caps.push(s);
                    caps.push(e);
                }
                Some(FlatMatches {
                    num_captures: 1,
                    caps,
                })
            }
            Self::Literal {
                bytes: pat,
                anchored_start: false,
                anchored_end: false,
            } if !pat.is_empty() => {
                let plen = pat.len();
                let mut caps = Vec::with_capacity(if global { 16 } else { 2 });
                let mut pos = 0usize;
                let first = pat[0];
                while pos + plen <= len {
                    let Some(rel) = crate::simd::find_byte_simd(&bytes[pos..], first) else {
                        break;
                    };
                    let idx = pos + rel;
                    if idx + plen > len {
                        break;
                    }
                    if plen == 1 || &bytes[idx..idx + plen] == pat.as_ref() {
                        caps.push(idx);
                        caps.push(idx + plen);
                        if !global {
                            break;
                        }
                        pos = idx + plen;
                    } else {
                        pos = idx + 1;
                    }
                }
                Some(FlatMatches {
                    num_captures: 1,
                    caps,
                })
            }
            Self::RequiredByte(req) => {
                if crate::simd::find_byte_simd(bytes, *req).is_none() {
                    Some(FlatMatches {
                        num_captures,
                        caps: Vec::new(),
                    })
                } else {
                    None
                }
            }
            Self::FirstByteMask {
                ascii_mask,
                non_ascii_bail,
            } => {
                for &b in bytes {
                    if b < 128 {
                        if mask_has(ascii_mask, b) {
                            return None;
                        }
                    } else if *non_ascii_bail {
                        return None;
                    }
                }
                Some(FlatMatches {
                    num_captures,
                    caps: Vec::new(),
                })
            }
            _ => None,
        }
    }

    /// Attempt a zero-backtrack Latin-1 fast match while strictly charging `steps_left`.
    ///
    /// Returns:
    /// - `Err(RegExpError::BudgetExceeded)` if the scan exhausts `steps_left`,
    /// - `Ok(None)` if the general NFA must run (with scanned steps already charged to `steps_left`),
    /// - `Ok(Some(None))` if guaranteed no match,
    /// - `Ok(Some(Some((start, end))))` if guaranteed exact match with `num_captures == 1`.
    #[inline]
    pub(crate) fn try_exec(
        &self,
        input: RegExpInput<'_>,
        start_index: usize,
        flags: u32,
        steps_left: &mut usize,
    ) -> Result<Option<Option<(usize, usize)>>, RegExpError> {
        let RegExpInput::Latin1(bytes) = input else {
            return Ok(None);
        };
        let len = bytes.len();
        if start_index > len {
            charge_fast_steps(steps_left, 1)?;
            return Ok(Some(None));
        }
        let sticky = (flags & FLAG_Y) != 0;
        match self {
            Self::None => Ok(None),
            Self::AnchoredClassRun {
                ascii_mask,
                min_len,
                end_anchor,
                non_ascii_bail,
            } => {
                if start_index > 0 {
                    charge_fast_steps(steps_left, 1)?;
                    return Ok(Some(None));
                }
                let m0 = ascii_mask[0];
                let m1 = ascii_mask[1];
                let mut p = 0usize;
                let max_scan = (*steps_left).saturating_mul(32);
                while p < len {
                    if p > max_scan {
                        *steps_left = 0;
                        return Err(RegExpError::BudgetExceeded);
                    }
                    let b = bytes[p];
                    if b < 128 {
                        let m = if b < 64 { m0 } else { m1 };
                        if ((m >> (b & 63)) & 1) != 0 {
                            p += 1;
                        } else {
                            break;
                        }
                    } else if *non_ascii_bail {
                        charge_fast_steps(steps_left, (p / 32).max(1))?;
                        return Ok(None);
                    } else {
                        break;
                    }
                }
                charge_fast_steps(steps_left, (p / 32).max(1))?;
                if *end_anchor {
                    if p == len && p >= *min_len {
                        Ok(Some(Some((0, p))))
                    } else {
                        Ok(Some(None))
                    }
                } else if p >= *min_len {
                    Ok(Some(Some((0, p))))
                } else {
                    Ok(Some(None))
                }
            }
            Self::AsciiLiteralAlt {
                first_mask,
                branches,
                icase,
            } => {
                let m0 = first_mask[0];
                let m1 = first_mask[1];
                let max_pos = if sticky {
                    start_index.min(len)
                } else {
                    len
                };
                let max_scan = (*steps_left).saturating_mul(32);
                let mut pos = start_index;
                while pos < len && pos <= max_pos {
                    let scanned = pos - start_index;
                    if scanned > max_scan {
                        *steps_left = 0;
                        return Err(RegExpError::BudgetExceeded);
                    }
                    let b = bytes[pos];
                    if b < 128 && (((if b < 64 { m0 } else { m1 }) >> (b & 63)) & 1) != 0 {
                        let b_cmp = if *icase { b.to_ascii_lowercase() } else { b };
                        for br in branches.iter() {
                            let blen = br.bytes.len();
                            if br.bytes[0] != b_cmp || pos + blen > len {
                                continue;
                            }
                            if br.wb_start {
                                let prev_w = pos > 0 && is_word(bytes[pos - 1] as u16);
                                let cur_w = is_word(b as u16);
                                if prev_w == cur_w {
                                    continue;
                                }
                            }
                            let end = pos + blen;
                            if br.wb_end {
                                let last_w = is_word(bytes[end - 1] as u16);
                                let next_w = end < len && is_word(bytes[end] as u16);
                                if last_w == next_w {
                                    continue;
                                }
                            }
                            let tail_ok = if *icase {
                                bytes[pos + 1..end].eq_ignore_ascii_case(&br.bytes[1..])
                            } else {
                                bytes[pos + 1..end] == br.bytes[1..]
                            };
                            if tail_ok {
                                charge_fast_steps(steps_left, (scanned / 32).max(1))?;
                                return Ok(Some(Some((pos, end))));
                            }
                        }
                    }
                    if sticky {
                        break;
                    }
                    pos += 1;
                }
                charge_fast_steps(steps_left, ((len - start_index) / 32).max(1))?;
                Ok(Some(None))
            }
            Self::Literal {
                bytes: pat,
                anchored_start,
                anchored_end,
            } => {
                let plen = pat.len();
                if *anchored_start {
                    if start_index > 0 {
                        charge_fast_steps(steps_left, 1)?;
                        return Ok(Some(None));
                    }
                    if *anchored_end {
                        if len != plen {
                            charge_fast_steps(steps_left, 1)?;
                            return Ok(Some(None));
                        }
                        charge_fast_steps(steps_left, (plen / 32).max(1))?;
                        return Ok(Some((bytes == pat.as_ref()).then_some((0, plen))));
                    }
                    if len < plen {
                        charge_fast_steps(steps_left, 1)?;
                        return Ok(Some(None));
                    }
                    charge_fast_steps(steps_left, (plen / 32).max(1))?;
                    return Ok(Some(bytes.starts_with(pat).then_some((0, plen))));
                }
                if *anchored_end {
                    let Some(pos) = len.checked_sub(plen) else {
                        charge_fast_steps(steps_left, 1)?;
                        return Ok(Some(None));
                    };
                    if pos < start_index || (sticky && pos != start_index) {
                        charge_fast_steps(steps_left, 1)?;
                        return Ok(Some(None));
                    }
                    charge_fast_steps(steps_left, (plen / 32).max(1))?;
                    return Ok(Some((&bytes[pos..] == pat.as_ref()).then_some((pos, len))));
                }
                if sticky {
                    if start_index + plen > len {
                        charge_fast_steps(steps_left, 1)?;
                        return Ok(Some(None));
                    }
                    charge_fast_steps(steps_left, (plen / 32).max(1))?;
                    return Ok(Some(
                        (&bytes[start_index..start_index + plen] == pat.as_ref())
                            .then_some((start_index, start_index + plen)),
                    ));
                }
                if plen == 1 {
                    let needle = pat[0];
                    let rem = &bytes[start_index..];
                    let max_scan = (*steps_left).saturating_mul(32);
                    let search_len = rem.len().min(max_scan);
                    if let Some(off) = rem[..search_len].iter().position(|&b| b == needle) {
                        charge_fast_steps(steps_left, ((off + 1) / 32).max(1))?;
                        return Ok(Some(Some((start_index + off, start_index + off + 1))));
                    }
                    if search_len < rem.len() {
                        *steps_left = 0;
                        return Err(RegExpError::BudgetExceeded);
                    }
                    charge_fast_steps(steps_left, (rem.len() / 32).max(1))?;
                    return Ok(Some(None));
                }
                if start_index + plen > len {
                    charge_fast_steps(steps_left, 1)?;
                    return Ok(Some(None));
                }
                let first = pat[0];
                let mut pos = start_index;
                let limit = len - plen;
                let cmp_cost = (plen / 16).max(1);
                while pos <= limit {
                    let max_scan = (*steps_left).saturating_mul(32);
                    let window_end = (pos.saturating_add(max_scan)).min(limit);
                    let Some(rel) = bytes[pos..=window_end].iter().position(|&b| b == first) else {
                        if window_end < limit {
                            *steps_left = 0;
                            return Err(RegExpError::BudgetExceeded);
                        }
                        charge_fast_steps(steps_left, ((limit - pos + 1) / 32).max(1))?;
                        return Ok(Some(None));
                    };
                    let idx = pos + rel;
                    charge_fast_steps(steps_left, (rel / 32).saturating_add(cmp_cost))?;
                    if &bytes[idx..idx + plen] == pat.as_ref() {
                        return Ok(Some(Some((idx, idx + plen))));
                    }
                    pos = idx + 1;
                }
                Ok(Some(None))
            }
            Self::SingleClass {
                ascii_mask,
                non_ascii_bail,
            } => {
                if start_index >= len {
                    charge_fast_steps(steps_left, 1)?;
                    return Ok(Some(None));
                }
                let end_scan = if sticky { start_index + 1 } else { len };
                let max_scan = (*steps_left).saturating_mul(32);
                let lim = end_scan.min(start_index.saturating_add(max_scan));
                for (i, &b) in bytes[start_index..lim].iter().enumerate() {
                    if b < 128 {
                        if mask_has(ascii_mask, b) {
                            charge_fast_steps(steps_left, ((i + 1) / 32).max(1))?;
                            let p = start_index + i;
                            return Ok(Some(Some((p, p + 1))));
                        }
                    } else if *non_ascii_bail {
                        charge_fast_steps(steps_left, ((i + 1) / 32).max(1))?;
                        return Ok(None);
                    }
                }
                if lim < end_scan {
                    *steps_left = 0;
                    return Err(RegExpError::BudgetExceeded);
                }
                charge_fast_steps(steps_left, ((end_scan - start_index) / 32).max(1))?;
                Ok(Some(None))
            }
            Self::ClassRun {
                ascii_mask,
                non_ascii_bail,
            } => {
                if start_index >= len {
                    charge_fast_steps(steps_left, 1)?;
                    return Ok(Some(None));
                }
                let end_scan = if sticky { start_index + 1 } else { len };
                let max_scan = (*steps_left).saturating_mul(32);
                let mut p = start_index;
                while p < end_scan {
                    if p - start_index > max_scan {
                        *steps_left = 0;
                        return Err(RegExpError::BudgetExceeded);
                    }
                    let b = bytes[p];
                    if b < 128 {
                        if mask_has(ascii_mask, b) {
                            let s = p;
                            p += 1;
                            while p < len {
                                if p - start_index > max_scan {
                                    *steps_left = 0;
                                    return Err(RegExpError::BudgetExceeded);
                                }
                                let b2 = bytes[p];
                                if b2 < 128 {
                                    if mask_has(ascii_mask, b2) {
                                        p += 1;
                                    } else {
                                        break;
                                    }
                                } else if *non_ascii_bail {
                                    charge_fast_steps(steps_left, ((p - start_index) / 32).max(1))?;
                                    return Ok(None);
                                } else {
                                    break;
                                }
                            }
                            charge_fast_steps(steps_left, ((p - start_index) / 32).max(1))?;
                            return Ok(Some(Some((s, p))));
                        }
                    } else if *non_ascii_bail {
                        charge_fast_steps(steps_left, ((p - start_index) / 32).max(1))?;
                        return Ok(None);
                    }
                    p += 1;
                }
                charge_fast_steps(steps_left, ((p - start_index) / 32).max(1))?;
                Ok(Some(None))
            }
            Self::StickyAlt2Lit { a, b, .. } => {
                if !sticky {
                    return Ok(None);
                }
                charge_fast_steps(steps_left, 1)?;
                if start_index + a.len() <= len
                    && &bytes[start_index..start_index + a.len()] == a.as_ref()
                {
                    return Ok(Some(Some((start_index, start_index + a.len()))));
                }
                if start_index + b.len() <= len
                    && &bytes[start_index..start_index + b.len()] == b.as_ref()
                {
                    return Ok(Some(Some((start_index, start_index + b.len()))));
                }
                Ok(Some(None))
            }
            Self::AnchoredLiteralSet {
                min_len,
                max_len,
                len_mask,
                first_mask,
                lits,
            } => {
                charge_fast_steps(steps_left, 1)?;
                if start_index != 0 || len < *min_len || len > *max_len {
                    return Ok(Some(None));
                }
                if len < 64 && ((*len_mask >> len) & 1) == 0 {
                    return Ok(Some(None));
                }
                let b0 = bytes[0];
                if b0 >= 128 || !mask_has(first_mask, b0) {
                    return Ok(Some(None));
                }
                let found = lits
                    .binary_search_by(|cand| (cand.len(), cand.as_ref()).cmp(&(len, bytes)))
                    .is_ok();
                Ok(Some(found.then_some((0, len))))
            }
            Self::RequiredByte(req) => {
                let rem = &bytes[start_index..];
                let max_scan = (*steps_left).saturating_mul(32);
                let search_len = rem.len().min(max_scan);
                if let Some(off) = crate::simd::find_byte_simd(&rem[..search_len], *req) {
                    charge_fast_steps(steps_left, ((off + 1) / 32).max(1))?;
                    Ok(None)
                } else if search_len < rem.len() {
                    *steps_left = 0;
                    Err(RegExpError::BudgetExceeded)
                } else {
                    charge_fast_steps(steps_left, (rem.len() / 32).max(1))?;
                    Ok(Some(None))
                }
            }
            Self::FirstByteMask {
                ascii_mask,
                non_ascii_bail,
            } => {
                if sticky {
                    if start_index >= len {
                        charge_fast_steps(steps_left, 1)?;
                        return Ok(Some(None));
                    }
                    let b = bytes[start_index];
                    if b < 128 && !mask_has(ascii_mask, b) {
                        charge_fast_steps(steps_left, 1)?;
                        return Ok(Some(None));
                    }
                    return Ok(None);
                }
                let rem = &bytes[start_index..];
                let max_scan = (*steps_left).saturating_mul(32);
                let lim = rem.len().min(max_scan);
                for (i, &b) in rem[..lim].iter().enumerate() {
                    if b < 128 {
                        if mask_has(ascii_mask, b) {
                            charge_fast_steps(steps_left, ((i + 1) / 32).max(1))?;
                            return Ok(None);
                        }
                    } else if *non_ascii_bail {
                        charge_fast_steps(steps_left, ((i + 1) / 32).max(1))?;
                        return Ok(None);
                    }
                }
                if lim < rem.len() {
                    *steps_left = 0;
                    return Err(RegExpError::BudgetExceeded);
                }
                charge_fast_steps(steps_left, (rem.len() / 32).max(1))?;
                Ok(Some(None))
            }
        }
    }
}

/// Analyze a parsed RegExp AST once at compile time to build `FastMatcher` + optional required byte.
pub(crate) fn analyze_fast_matcher(
    ast: &Ast,
    flags: u32,
    num_captures: usize,
    literal_prefix: &[u8],
) -> (FastMatcher, Option<u8>) {
    let icase = (flags & FLAG_I) != 0;
    let multiline = (flags & FLAG_M) != 0;
    let unicode = (flags & FLAG_U) != 0;

    let req_byte = if !icase {
        let bits = extract_required_ascii_bits(ast);
        pick_best_required_byte(bits).or_else(|| literal_prefix.first().copied())
    } else {
        None
    };

    if !icase
        && (flags & FLAG_Y) != 0
        && num_captures <= 2
        && let Some((a, b, has_cap1)) = extract_alt2_literals(ast)
        && ((has_cap1 && num_captures == 2) || (!has_cap1 && num_captures == 1))
    {
        return (FastMatcher::StickyAlt2Lit { a, b, has_cap1 }, req_byte);
    }

    if num_captures == 1 && !multiline {
        if !icase
            && let Some((bytes, anchored_start, anchored_end)) = extract_exact_literal(ast)
        {
            return (
                FastMatcher::Literal {
                    bytes,
                    anchored_start,
                    anchored_end,
                },
                req_byte,
            );
        }
        if !icase
            && let Some(matcher) = extract_anchored_literal_set(ast)
        {
            return (matcher, req_byte);
        }
        if (!unicode || !icase)
            && let Some((ascii_mask, non_ascii_bail)) = extract_single_class(ast, icase)
        {
            return (
                FastMatcher::SingleClass {
                    ascii_mask,
                    non_ascii_bail,
                },
                req_byte,
            );
        }
        if (!unicode || !icase)
            && let Some((ascii_mask, non_ascii_bail)) = extract_unanchored_class_run(ast, icase)
        {
            return (
                FastMatcher::ClassRun {
                    ascii_mask,
                    non_ascii_bail,
                },
                req_byte,
            );
        }
        if (!unicode || !icase)
            && let Some((ascii_mask, min_len, end_anchor, non_ascii_bail)) =
                extract_anchored_class_run(ast, icase)
        {
            return (
                FastMatcher::AnchoredClassRun {
                    ascii_mask,
                    min_len,
                    end_anchor,
                    non_ascii_bail,
                },
                req_byte,
            );
        }
        if (!unicode || !icase)
            && let Some((first_mask, branches)) = extract_ascii_literal_alt(ast, icase)
        {
            return (
                FastMatcher::AsciiLiteralAlt {
                    first_mask,
                    branches,
                    icase,
                },
                req_byte,
            );
        }
    }

    if let Some(b) = req_byte {
        return (FastMatcher::RequiredByte(b), Some(b));
    }
    if (!unicode || !icase)
        && !multiline
        && let Some((ascii_mask, non_ascii_bail)) = extract_latin1_first_byte_mask(ast, icase)
    {
        return (
            FastMatcher::FirstByteMask {
                ascii_mask,
                non_ascii_bail,
            },
            None,
        );
    }
    (FastMatcher::None, None)
}

/// Build the 24-byte `RegExpFastEntry` used by C (`dispatch_native.c`) and `RegExpLitTest`.
///
/// Kinds:
/// - `1`: unanchored single-char ASCII class scan (`test` only; `aux` = non-ASCII bail flag)
/// - `2`: anchored non-multiline first-byte reject (`test` & `exec`)
/// - `3`: unanchored single ASCII literal `memchr` (`test` only; `aux` = byte)
/// - `4`: anchored whole-string ASCII class run `^<cls>*$`/`^<cls>+$` (`test` only;
///   `aux` bit 0 = `min_len`, bit 1 = non-ASCII bail flag)
/// - `5`: unanchored required ASCII byte reject `memchr` (`test` & `exec`; `aux` = byte)
pub(crate) fn build_regexp_fast_entry(c: &CompiledRegExp) -> RegExpFastEntry {
    let icase = (c.flags & FLAG_I) != 0;
    let multiline = (c.flags & FLAG_M) != 0;
    let unicode = (c.flags & FLAG_U) != 0;

    // Kind 3 / Kind 1: unanchored single-character op `[Save(0), op, Save(1), Match]`.
    if (!unicode || !icase)
        && c.ops.len() == 4
        && matches!(c.ops[0], Op::Save(0))
        && matches!(c.ops[2], Op::Save(1))
        && matches!(c.ops[3], Op::Match)
    {
        match c.ops[1] {
            Op::Lit(u) if u < 128 && !icase => {
                return RegExpFastEntry {
                    mask_lo: 0,
                    mask_hi: 0,
                    kind: 3,
                    aux: u as u32,
                };
            }
            Op::Lit(u) if u < 128 => {
                let mut m = [0u64; 2];
                set_mask_bit(&mut m, u as u8);
                set_mask_bit(&mut m, ascii_flip_case(u as u8));
                return RegExpFastEntry {
                    mask_lo: m[0],
                    mask_hi: m[1],
                    kind: 1,
                    aux: 0,
                };
            }
            Op::Class(cid) => {
                let cls = &c.classes[cid as usize];
                if cls.unicode_props.is_empty() {
                    let mut m = [0u64; 2];
                    for b in 0..128u8 {
                        if cls.matches(b as u16, icase) {
                            set_mask_bit(&mut m, b);
                        }
                    }
                    let non_ascii_bail = if cls.negated
                        || cls.specials != 0
                        || !cls.ranges.is_empty()
                        || !cls.astral_ranges.is_empty()
                    {
                        1
                    } else {
                        0
                    };
                    return RegExpFastEntry {
                        mask_lo: m[0],
                        mask_hi: m[1],
                        kind: 1,
                        aux: non_ascii_bail,
                    };
                }
            }
            Op::Digit(neg) | Op::Word(neg) | Op::Space(neg) => {
                let mut m = [0u64; 2];
                for b in 0..128u8 {
                    let hit = match c.ops[1] {
                        Op::Digit(n) => is_digit(b as u16) != n,
                        Op::Word(n) => is_word(b as u16) != n,
                        Op::Space(n) => is_space(b as u16) != n,
                        _ => false,
                    };
                    if hit {
                        set_mask_bit(&mut m, b);
                    }
                }
                let non_ascii_bail = if neg || matches!(c.ops[1], Op::Space(_)) {
                    1
                } else {
                    0
                };
                return RegExpFastEntry {
                    mask_lo: m[0],
                    mask_hi: m[1],
                    kind: 1,
                    aux: non_ascii_bail,
                };
            }
            _ => {}
        }
    }

    // Kind 4: anchored whole-string ASCII class run (`^<cls>*$` / `^<cls>+$`), even with `/u`.
    if let FastMatcher::AnchoredClassRun {
        ascii_mask,
        min_len,
        end_anchor: true,
        non_ascii_bail,
    } = &c.fast_matcher
        && *min_len <= 1
    {
        return RegExpFastEntry {
            mask_lo: ascii_mask[0],
            mask_hi: ascii_mask[1],
            kind: 4,
            aux: (*min_len as u32) | ((*non_ascii_bail as u32) << 1),
        };
    }

    // Kind 2 (with length bounds in `aux`): anchored ASCII literal set (`^(?:lit1|lit2|...)$`).
    if let FastMatcher::AnchoredLiteralSet {
        min_len,
        max_len,
        first_mask,
        ..
    } = &c.fast_matcher
        && !multiline
        && *min_len >= 1
        && *max_len <= 255
    {
        return RegExpFastEntry {
            mask_lo: first_mask[0],
            mask_hi: first_mask[1],
            kind: 2,
            aux: (*min_len as u32) | ((*max_len as u32) << 8),
        };
    }

    // Kind 2: anchored non-multiline start-byte reject (`^...` rules like marked/js-yaml).
    if c.anchored_start && !multiline && c.has_first_ascii_mask {
        return RegExpFastEntry {
            mask_lo: c.first_ascii_mask[0],
            mask_hi: c.first_ascii_mask[1],
            kind: 2,
            aux: 0,
        };
    }

    // Kind 5: unanchored required ASCII byte reject via `memchr` (`/[ \t]\n|\n[ \t]/`, `/&#...;/`).
    if let Some(req) = c.required_ascii_byte {
        return RegExpFastEntry {
            mask_lo: 0,
            mask_hi: 0,
            kind: 5,
            aux: req as u32,
        };
    }

    if let FastMatcher::ClassRun { ascii_mask, non_ascii_bail } = &c.fast_matcher {
        return RegExpFastEntry { mask_lo: ascii_mask[0], mask_hi: ascii_mask[1], kind: 7, aux: u32::from(*non_ascii_bail) };
    }

    // Kind 6: unanchored Latin-1 first-byte mask reject (`js-yaml` control/surrogate, `marked` HTML escape, WAF/bot keyword alternations).
    if let FastMatcher::FirstByteMask {
        ascii_mask,
        non_ascii_bail,
    } = &c.fast_matcher
    {
        return RegExpFastEntry {
            mask_lo: ascii_mask[0],
            mask_hi: ascii_mask[1],
            kind: 6,
            aux: u32::from(*non_ascii_bail),
        };
    }
    if let FastMatcher::AsciiLiteralAlt { first_mask, .. } = &c.fast_matcher {
        return RegExpFastEntry {
            mask_lo: first_mask[0],
            mask_hi: first_mask[1],
            kind: 6,
            aux: 0,
        };
    }

    RegExpFastEntry::default()
}

fn flatten_seq<'a>(ast: &'a Ast, out: &mut Vec<&'a Ast>) {
    match ast {
        Ast::Seq(items) => {
            for item in items {
                flatten_seq(item, out);
            }
        }
        Ast::Group { index: None, inner } => flatten_seq(inner, out),
        Ast::Empty => {}
        other => out.push(other),
    }
}

fn extract_ascii_literal_alt(ast: &Ast, icase: bool) -> Option<([u64; 2], Box<[AsciiAltBranch]>)> {
    fn collect(
        ast: &Ast,
        icase: bool,
        wb_start: bool,
        wb_end: bool,
        out: &mut Vec<AsciiAltBranch>,
    ) -> bool {
        if out.len() > 16 {
            return false;
        }
        match ast {
            Ast::Group { index: None, inner } => collect(inner, icase, wb_start, wb_end, out),
            Ast::Alt(alts) if !alts.is_empty() => {
                for a in alts {
                    if !collect(a, icase, wb_start, wb_end, out) {
                        return false;
                    }
                }
                true
            }
            _ => {
                let mut seq = Vec::new();
                flatten_seq(ast, &mut seq);
                let mut slice = seq.as_slice();
                let mut ws = wb_start;
                let mut we = wb_end;
                while matches!(slice.first(), Some(Ast::WordBoundary(false))) {
                    ws = true;
                    slice = &slice[1..];
                }
                while matches!(slice.last(), Some(Ast::WordBoundary(false))) {
                    we = true;
                    slice = &slice[..slice.len() - 1];
                }
                if slice.is_empty() {
                    return false;
                }
                if slice.len() == 1
                    && matches!(slice[0], Ast::Alt(_) | Ast::Group { index: None, .. })
                {
                    return collect(slice[0], icase, ws, we, out);
                }
                if slice.len() > 64 {
                    return false;
                }
                let mut bytes = Vec::with_capacity(slice.len());
                for node in slice {
                    match node {
                        Ast::Lit(u) if *u < 128 => {
                            let b = *u as u8;
                            bytes.push(if icase { b.to_ascii_lowercase() } else { b });
                        }
                        _ => return false,
                    }
                }
                out.push(AsciiAltBranch {
                    bytes: bytes.into_boxed_slice(),
                    wb_start: ws,
                    wb_end: we,
                });
                out.len() <= 16
            }
        }
    }

    let mut branches = Vec::new();
    if !collect(ast, icase, false, false, &mut branches) || branches.len() < 2 {
        return None;
    }
    let mut first_mask = [0u64; 2];
    for br in &branches {
        let b = br.bytes[0];
        set_mask_bit(&mut first_mask, b);
        if icase {
            set_mask_bit(&mut first_mask, ascii_flip_case(b));
        }
    }
    Some((first_mask, branches.into_boxed_slice()))
}

fn extract_exact_literal(ast: &Ast) -> Option<(Box<[u8]>, bool, bool)> {
    let mut seq = Vec::new();
    flatten_seq(ast, &mut seq);
    let mut slice = seq.as_slice();
    let mut anchored_start = false;
    let mut anchored_end = false;
    while matches!(slice.first(), Some(Ast::AnchorStart)) {
        anchored_start = true;
        slice = &slice[1..];
    }
    while matches!(slice.last(), Some(Ast::AnchorEnd)) {
        anchored_end = true;
        slice = &slice[..slice.len() - 1];
    }
    if slice.is_empty() {
        return None;
    }
    let mut bytes = Vec::with_capacity(slice.len());
    for node in slice {
        match node {
            Ast::Lit(u) if *u < 128 => bytes.push(*u as u8),
            _ => return None,
        }
    }
    Some((bytes.into_boxed_slice(), anchored_start, anchored_end))
}

fn extract_anchored_literal_set(ast: &Ast) -> Option<FastMatcher> {
    let mut seq = Vec::new();
    flatten_seq(ast, &mut seq);
    let mut slice = seq.as_slice();
    if !matches!(slice.first(), Some(Ast::AnchorStart)) || !matches!(slice.last(), Some(Ast::AnchorEnd)) { return None; }
    while matches!(slice.first(), Some(Ast::AnchorStart)) { slice = &slice[1..]; }
    while matches!(slice.last(), Some(Ast::AnchorEnd)) { slice = &slice[..slice.len() - 1]; }
    let [Ast::Alt(branches)] = slice else { return None; };
    if !(2..=64).contains(&branches.len()) { return None; }
    let (mut lits, mut min_len, mut max_len, mut len_mask, mut first_mask) = (Vec::with_capacity(branches.len()), usize::MAX, 0usize, 0u64, [0u64; 2]);
    for br in branches {
        let (bytes, a_s, a_e) = extract_exact_literal(br)?;
        if a_s || a_e || bytes.is_empty() { return None; }
        let l = bytes.len();
        min_len = min_len.min(l); max_len = max_len.max(l);
        if l < 64 { len_mask |= 1u64 << l; }
        set_mask_bit(&mut first_mask, bytes[0]);
        lits.push(bytes);
    }
    lits.sort_by(|a, b| (a.len(), a.as_ref()).cmp(&(b.len(), b.as_ref())));
    lits.dedup();
    Some(FastMatcher::AnchoredLiteralSet { min_len, max_len, len_mask, first_mask, lits: lits.into_boxed_slice() })
}

fn extract_atom_ascii_mask(ast: &Ast, icase: bool) -> Option<([u64; 2], bool)> {
    match ast {
        Ast::Group { index: None, inner } => extract_atom_ascii_mask(inner, icase),
        Ast::Lit(u) => {
            if *u < 128 {
                let mut m = [0u64; 2];
                set_mask_bit(&mut m, *u as u8);
                if icase {
                    set_mask_bit(&mut m, ascii_flip_case(*u as u8));
                }
                Some((m, false))
            } else {
                Some(([0, 0], true))
            }
        }
        Ast::Digit(neg) => {
            let mut m = [0u64; 2];
            for b in 0..128u8 {
                if is_digit(b as u16) != *neg {
                    set_mask_bit(&mut m, b);
                }
            }
            Some((m, *neg))
        }
        Ast::Word(neg) => {
            let mut m = [0u64; 2];
            for b in 0..128u8 {
                if is_word(b as u16) != *neg {
                    set_mask_bit(&mut m, b);
                }
            }
            Some((m, *neg))
        }
        Ast::Space(neg) => {
            let mut m = [0u64; 2];
            for b in 0..128u8 {
                if is_space(b as u16) != *neg {
                    set_mask_bit(&mut m, b);
                }
            }
            Some((m, true))
        }
        Ast::Class(cls) => {
            if !cls.unicode_props.is_empty() {
                return None;
            }
            let mut m = [0u64; 2];
            for b in 0..128u8 {
                if cls.matches(b as u16, icase) {
                    set_mask_bit(&mut m, b);
                }
            }
            let bail = cls.negated
                || cls.specials != 0
                || !cls.ranges.is_empty()
                || !cls.astral_ranges.is_empty();
            Some((m, bail))
        }
        Ast::Seq(items) => {
            let mut flat = Vec::new();
            for item in items {
                flatten_seq(item, &mut flat);
            }
            if flat.len() == 1 {
                return extract_atom_ascii_mask(flat[0], icase);
            }
            if flat.len() == 2
                && let Ast::Lookaround {
                    inner: neg,
                    positive: false,
                    behind: false,
                } = flat[0]
            {
                let (nm, nb) = extract_atom_ascii_mask(neg, icase)?;
                let (am, ab) = extract_atom_ascii_mask(flat[1], icase)?;
                return Some(([am[0] & !nm[0], am[1] & !nm[1]], ab || nb));
            }
            None
        }
        Ast::Alt(branches) if !branches.is_empty() => {
            let mut m = [0u64; 2];
            let mut bail = false;
            for br in branches {
                let (bm, bb) = extract_atom_ascii_mask(br, icase)?;
                m[0] |= bm[0];
                m[1] |= bm[1];
                bail |= bb;
            }
            Some((m, bail))
        }
        _ => None,
    }
}

fn extract_single_class(ast: &Ast, icase: bool) -> Option<([u64; 2], bool)> {
    let mut seq = Vec::new();
    flatten_seq(ast, &mut seq);
    if seq.len() != 1 {
        return None;
    }
    extract_atom_ascii_mask(seq[0], icase)
}

fn extract_unanchored_class_run(ast: &Ast, icase: bool) -> Option<([u64; 2], bool)> {
    let mut seq = Vec::new();
    flatten_seq(ast, &mut seq);
    if seq.len() != 1 {
        return None;
    }
    let Ast::Repeat {
        inner,
        min: 1,
        max: None,
        greedy: true,
    } = seq[0]
    else {
        return None;
    };
    extract_atom_ascii_mask(inner, icase)
}

type Alt2Lits = (Box<[u8]>, Box<[u8]>, bool);

fn extract_alt2_literals(ast: &Ast) -> Option<Alt2Lits> {
    let (inner, has_cap1) = match ast {
        Ast::Group { index: Some(1), inner } => (inner.as_ref(), true),
        Ast::Group { index: None, inner } => (inner.as_ref(), false),
        other => (other, false),
    };
    let Ast::Alt(branches) = inner else {
        return None;
    };
    if branches.len() != 2 {
        return None;
    }
    let (a, as0, ae0) = extract_exact_literal(&branches[0])?;
    let (b, as1, ae1) = extract_exact_literal(&branches[1])?;
    if as0 || ae0 || as1 || ae1 {
        return None;
    }
    Some((a, b, has_cap1))
}

fn is_latin1_unsatisfiable(ast: &Ast, icase: bool) -> bool {
    if icase {
        return false;
    }
    match ast {
        Ast::Lit(u) => *u >= 0x100,
        Ast::Class(cls) => {
            !cls.negated
                && cls.ascii_bits == [0, 0]
                && cls.specials == 0
                && cls.unicode_props.is_empty()
                && cls.ranges.iter().all(|&(lo, _)| lo >= 0x100)
        }
        Ast::Group { inner, .. } => is_latin1_unsatisfiable(inner, icase),
        Ast::Repeat { inner, min, .. } => *min >= 1 && is_latin1_unsatisfiable(inner, icase),
        Ast::Seq(items) => items.iter().any(|it| is_latin1_unsatisfiable(it, icase)),
        Ast::Alt(branches) => {
            !branches.is_empty() && branches.iter().all(|b| is_latin1_unsatisfiable(b, icase))
        }
        _ => false,
    }
}

fn extract_latin1_first_byte_mask(ast: &Ast, icase: bool) -> Option<([u64; 2], bool)> {
    fn inner(ast: &Ast, icase: bool) -> Option<([u64; 2], bool)> {
        if is_latin1_unsatisfiable(ast, icase) {
            return Some(([0, 0], false));
        }
        match ast {
            Ast::Group { inner: g, .. } => inner(g, icase),
            Ast::Repeat {
                inner: r, min, ..
            } if *min >= 1 => inner(r, icase),
            Ast::Seq(items) => {
                for item in items {
                    match item {
                        Ast::AnchorStart | Ast::WordBoundary(_) | Ast::Lookaround { .. } => continue,
                        Ast::Empty => continue,
                        other => return inner(other, icase),
                    }
                }
                None
            }
            Ast::Alt(branches) if !branches.is_empty() => {
                let mut m = [0u64; 2];
                let mut bail = false;
                for br in branches {
                    let (bm, bb) = inner(br, icase)?;
                    m[0] |= bm[0];
                    m[1] |= bm[1];
                    bail |= bb;
                }
                Some((m, bail))
            }
            other => extract_atom_ascii_mask(other, icase),
        }
    }
    let (mask, bail) = inner(ast, icase)?;
    let pop = mask[0].count_ones() + mask[1].count_ones();
    if pop > 96 {
        return None;
    }
    Some((mask, bail))
}

fn extract_anchored_class_run(ast: &Ast, icase: bool) -> Option<([u64; 2], usize, bool, bool)> {
    let mut seq = Vec::new();
    flatten_seq(ast, &mut seq);
    let mut slice = seq.as_slice();
    if !matches!(slice.first(), Some(Ast::AnchorStart)) {
        return None;
    }
    while matches!(slice.first(), Some(Ast::AnchorStart)) {
        slice = &slice[1..];
    }
    let mut end_anchor = false;
    while matches!(slice.last(), Some(Ast::AnchorEnd)) {
        end_anchor = true;
        slice = &slice[..slice.len() - 1];
    }
    if slice.len() != 1 {
        return None;
    }
    let Ast::Repeat {
        inner,
        min,
        max: None,
        greedy: true,
    } = slice[0]
    else {
        return None;
    };
    let (mask, bail) = extract_atom_ascii_mask(inner, icase)?;
    Some((mask, *min, end_anchor, bail))
}

fn extract_required_ascii_bits(ast: &Ast) -> [u64; 2] {
    match ast {
        Ast::Lit(u) if *u < 128 => {
            let mut m = [0u64; 2];
            set_mask_bit(&mut m, *u as u8);
            m
        }
        Ast::Group { inner, .. } => extract_required_ascii_bits(inner),
        Ast::Repeat { inner, min, .. } if *min >= 1 => extract_required_ascii_bits(inner),
        Ast::Seq(items) => {
            let mut m = [0u64; 2];
            for item in items {
                let cm = extract_required_ascii_bits(item);
                m[0] |= cm[0];
                m[1] |= cm[1];
            }
            m
        }
        Ast::Alt(branches) if !branches.is_empty() => {
            let mut m = [u64::MAX, u64::MAX];
            for br in branches {
                let cm = extract_required_ascii_bits(br);
                m[0] &= cm[0];
                m[1] &= cm[1];
                if m == [0, 0] {
                    break;
                }
            }
            m
        }
        _ => [0, 0],
    }
}

fn pick_best_required_byte(bits: [u64; 2]) -> Option<u8> {
    if bits == [0, 0] {
        return None;
    }
    // Prefer rare control/punctuation delimiters that reject most strings immediately.
    const PREFERRED: &[u8] = b"\n\r\t&#<>\\|%~`;:={}[]@$^?!";
    for &b in PREFERRED {
        if ((bits[(b >> 6) as usize] >> (b & 63)) & 1) != 0 {
            return Some(b);
        }
    }
    if bits[0] != 0 {
        return Some(bits[0].trailing_zeros() as u8);
    }
    Some(64 + bits[1].trailing_zeros() as u8)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::regexp::{FLAG_I, FLAG_U, FLAG_Y, compile_regexp};

    #[test]
    fn ascii_literal_alt_matches_word_boundaries_priority_sticky_unicode_and_budget() {
        let sqli = compile_regexp(r"(?:'|--|;|\b(?:union|select|drop|insert)\b)", FLAG_I).unwrap();
        assert!(matches!(sqli.fast_matcher, FastMatcher::AsciiLiteralAlt { icase: true, .. }));
        assert_eq!(build_regexp_fast_entry(&sqli).kind, 6);

        let bot = compile_regexp(r"(?:curl|python-requests|scrapy|bot)", FLAG_I).unwrap();
        assert!(matches!(bot.fast_matcher, FastMatcher::AsciiLiteralAlt { icase: true, .. }));
        assert_eq!(build_regexp_fast_entry(&bot).kind, 6);

        // Clean paths and word-boundary non-matches must return None.
        for s in [
            "/api/v1/items/42",
            "/selection/reunion/dropout/reinsert",
            "my_select/select1/union_all",
            "Mozilla/5.0 (Macintosh; Intel Mac OS X)",
        ] {
            if s.starts_with("Mozilla") {
                assert!(bot.exec_at(RegExpInput::Latin1(s.as_bytes()), 0).unwrap().is_none(), "{s}");
            } else {
                assert!(sqli.exec_at(RegExpInput::Latin1(s.as_bytes()), 0).unwrap().is_none(), "{s}");
            }
        }

        // Matches with exact span verification (including /i, punctuation, \b start/end, Latin-1).
        for (s, expected) in [
            ("/items?q=1'OR", (10, 11)),
            ("/items?q=a--b", (10, 12)),
            ("/items;ls", (6, 7)),
            ("/q=UNION/all", (3, 8)),
            ("select", (0, 6)),
            ("foo-Drop-bar", (4, 8)),
            ("caf\u{00e9} INSERT", (5, 11)),
        ] {
            let bytes: Vec<u8> = s.chars().map(|c| c as u8).collect();
            let m = sqli.exec_at(RegExpInput::Latin1(&bytes), 0).unwrap().unwrap();
            assert_eq!((m.start, m.end), expected, "sqli on {s:?}");
        }
        let m_bot = bot.exec_at(RegExpInput::Latin1(b"My-Python-Requests/2.31"), 0).unwrap().unwrap();
        assert_eq!((m_bot.start, m_bot.end), (3, 18));

        // UTF-16 input falls back cleanly to NFA and matches identically.
        let utf16_bytes: Vec<u8> = "日本語 union"
            .encode_utf16()
            .flat_map(|u| u.to_le_bytes())
            .collect();
        let m_u16 = sqli.exec_at(RegExpInput::Utf16(&utf16_bytes), 0).unwrap().unwrap();
        assert_eq!((m_u16.start, m_u16.end), (4, 9));

        // Leftmost-first alternation priority preserved at identical start position.
        let ab_first = compile_regexp(r"(?:ab|a)", 0).unwrap();
        let a_first = compile_regexp(r"(?:a|ab)", 0).unwrap();
        assert!(matches!(ab_first.fast_matcher, FastMatcher::AsciiLiteralAlt { .. }));
        assert!(matches!(a_first.fast_matcher, FastMatcher::AsciiLiteralAlt { .. }));
        let m1 = ab_first.exec_at(RegExpInput::Latin1(b"ab"), 0).unwrap().unwrap();
        let m2 = a_first.exec_at(RegExpInput::Latin1(b"ab"), 0).unwrap().unwrap();
        assert_eq!((m1.start, m1.end), (0, 2));
        assert_eq!((m2.start, m2.end), (0, 1));

        // Sticky (/y) with >=3 branches exercises AsciiLiteralAlt sticky matching.
        let sticky = compile_regexp(r"(?:foo|bar|baz)", FLAG_Y).unwrap();
        assert!(matches!(sticky.fast_matcher, FastMatcher::AsciiLiteralAlt { .. }));
        assert!(sticky.exec_at(RegExpInput::Latin1(b"xxbar"), 0).unwrap().is_none());
        let ms = sticky.exec_at(RegExpInput::Latin1(b"xxbar"), 2).unwrap().unwrap();
        assert_eq!((ms.start, ms.end), (2, 5));

        // /iu is excluded from AsciiLiteralAlt to preserve Unicode case-folding semantics.
        let iu = compile_regexp(r"(?:kelvin|longs)", FLAG_I | FLAG_U).unwrap();
        assert!(!matches!(iu.fast_matcher, FastMatcher::AsciiLiteralAlt { .. }));

        // Budget enforcement on long scan.
        let hay = vec![b'z'; 4096];
        let mut tiny_steps = 4usize;
        let res = bot.fast_matcher.try_exec(RegExpInput::Latin1(&hay), 0, FLAG_I, &mut tiny_steps);
        assert!(matches!(res, Err(RegExpError::BudgetExceeded)));
    }
}
