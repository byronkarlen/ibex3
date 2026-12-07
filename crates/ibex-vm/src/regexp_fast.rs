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

#[path = "regexp_fast_analyze.rs"]
mod analyze;
pub(crate) use analyze::{analyze_fast_matcher, build_regexp_fast_entry};
