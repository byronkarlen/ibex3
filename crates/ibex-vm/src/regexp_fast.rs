//! Compile-time RegExp AST analysis and zero-backtrack ASCII fast matchers.
//!
//! Populates both:
//! - `RegExpFastEntry` (24-byte C/Rust table for `RegExp.prototype.test`/`exec` and
//!   `RegExpLitTest` when fuel is unlimited), and
//! - `FastMatcher` (attached to `CompiledRegExp` for fast `exec`/`test`/`replace`/`split`
//!   even with `/g`, `/y`, `/u`, or bounded fuel).

use crate::abi::RegExpFastEntry;
use crate::regexp::{
    CompiledRegExp, FLAG_I, FLAG_M, FLAG_U, FLAG_Y, Op, RegExpInput, ascii_flip_case, is_digit,
    is_space, is_word, set_mask_bit,
};
use crate::regexp_parse::Ast;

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
    /// Single-capture case-sensitive non-multiline ASCII literal (`lit`, `^lit`, `lit$`, `^lit$`).
    Literal {
        bytes: Box<[u8]>,
        anchored_start: bool,
        anchored_end: bool,
    },
    /// Necessary-condition ASCII byte that every match must consume at or after `start_index`.
    RequiredByte(u8),
}

impl FastMatcher {
    /// Attempt a zero-backtrack Latin-1 fast match.
    ///
    /// Returns:
    /// - `None` if the general NFA must run (e.g. UTF-16, non-ASCII bail, or `RequiredByte` present),
    /// - `Some(None)` if guaranteed no match,
    /// - `Some(Some((start, end)))` if guaranteed exact match with `num_captures == 1`.
    #[inline]
    pub(crate) fn try_exec(
        &self,
        input: RegExpInput<'_>,
        start_index: usize,
        flags: u32,
    ) -> Option<Option<(usize, usize)>> {
        let RegExpInput::Latin1(bytes) = input else {
            return None;
        };
        let len = bytes.len();
        if start_index > len {
            return Some(None);
        }
        let sticky = (flags & FLAG_Y) != 0;
        match self {
            Self::None => None,
            Self::AnchoredClassRun {
                ascii_mask,
                min_len,
                end_anchor,
                non_ascii_bail,
            } => {
                if start_index > 0 {
                    return Some(None);
                }
                let m0 = ascii_mask[0];
                let m1 = ascii_mask[1];
                let mut p = 0usize;
                while p < len {
                    let b = bytes[p];
                    if b < 128 {
                        let m = if b < 64 { m0 } else { m1 };
                        if ((m >> (b & 63)) & 1) != 0 {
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
                if *end_anchor {
                    if p == len && p >= *min_len {
                        Some(Some((0, p)))
                    } else {
                        Some(None)
                    }
                } else if p >= *min_len {
                    Some(Some((0, p)))
                } else {
                    Some(None)
                }
            }
            Self::Literal {
                bytes: pat,
                anchored_start,
                anchored_end,
            } => {
                let plen = pat.len();
                if *anchored_start {
                    if start_index > 0 {
                        return Some(None);
                    }
                    if *anchored_end {
                        return Some((bytes == pat.as_ref()).then_some((0, plen)));
                    }
                    return Some(bytes.starts_with(pat).then_some((0, plen)));
                }
                if *anchored_end {
                    let Some(pos) = len.checked_sub(plen) else {
                        return Some(None);
                    };
                    if pos < start_index || (sticky && pos != start_index) {
                        return Some(None);
                    }
                    return Some((&bytes[pos..] == pat.as_ref()).then_some((pos, len)));
                }
                if sticky {
                    return Some(
                        (start_index + plen <= len
                            && &bytes[start_index..start_index + plen] == pat.as_ref())
                        .then_some((start_index, start_index + plen)),
                    );
                }
                if plen == 1 {
                    let needle = pat[0];
                    return Some(
                        bytes[start_index..]
                            .iter()
                            .position(|&b| b == needle)
                            .map(|off| (start_index + off, start_index + off + 1)),
                    );
                }
                if start_index + plen > len {
                    return Some(None);
                }
                let first = pat[0];
                let mut pos = start_index;
                let limit = len - plen;
                while pos <= limit {
                    let Some(rel) = bytes[pos..=limit].iter().position(|&b| b == first) else {
                        return Some(None);
                    };
                    let idx = pos + rel;
                    if &bytes[idx..idx + plen] == pat.as_ref() {
                        return Some(Some((idx, idx + plen)));
                    }
                    pos = idx + 1;
                }
                Some(None)
            }
            Self::RequiredByte(req) => {
                if !bytes[start_index..].contains(req) {
                    Some(None)
                } else {
                    None
                }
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
    }

    if let Some(b) = req_byte {
        return (FastMatcher::RequiredByte(b), Some(b));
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
