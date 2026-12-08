//! Pure-Rust UTF-16 / Latin-1 ES2024 `RegExp` compiler and backtracking NFA VM.
//!
//! Operates directly on `ibex-vm`'s native 1-byte Latin-1 and 2-byte UTF-16 string
//! buffers without UTF-8 conversion, with a literal-prefix fast prefilter, bounded
//! backtrack stack, step budget, lookahead/lookbehind, named capture groups, and
//! full `gimsuy` flag semantics.
//!
//! @ref LLP 0003#2-pure-rust-regexp-engine-cratesibex-vmsrcregexprs — UTF-16/Latin-1 RegExp VM

use crate::regexp_unicode::UnicodeProperty;
use std::collections::HashMap;
use std::sync::Arc;

pub const FLAG_G: u32 = 1 << 0;
pub const FLAG_I: u32 = 1 << 1;
pub const FLAG_M: u32 = 1 << 2;
pub const FLAG_S: u32 = 1 << 3;
pub const FLAG_U: u32 = 1 << 4;
pub const FLAG_Y: u32 = 1 << 5;
pub const FLAG_D: u32 = 1 << 6;

pub(crate) const MAX_BACKTRACK_STEPS: usize = 4_000_000;
pub(crate) const MAX_BT_STACK: usize = 65_536;
pub(crate) const MAX_CAPTURES: usize = 512;

/// Parse JS RegExp flag characters into a bitmask; rejects duplicates or unknown flags.
pub fn parse_flags(flags: &str) -> Result<u32, String> {
    let mut mask = 0u32;
    for ch in flags.chars() {
        let bit = match ch {
            'g' => FLAG_G,
            'i' => FLAG_I,
            'm' => FLAG_M,
            's' => FLAG_S,
            'u' => FLAG_U,
            'y' => FLAG_Y,
            'd' => FLAG_D,
            _ => return Err(format!("Invalid RegExp flag '{ch}'")),
        };
        if (mask & bit) != 0 {
            return Err(format!("Duplicate RegExp flag '{ch}'"));
        }
        mask |= bit;
    }
    Ok(mask)
}

/// Canonical alphabetically sorted JS flag string (`dgimsuy`).
pub fn flags_to_string(flags: u32) -> String {
    let mut out = String::with_capacity(7);
    if (flags & FLAG_D) != 0 {
        out.push('d');
    }
    if (flags & FLAG_G) != 0 {
        out.push('g');
    }
    if (flags & FLAG_I) != 0 {
        out.push('i');
    }
    if (flags & FLAG_M) != 0 {
        out.push('m');
    }
    if (flags & FLAG_S) != 0 {
        out.push('s');
    }
    if (flags & FLAG_U) != 0 {
        out.push('u');
    }
    if (flags & FLAG_Y) != 0 {
        out.push('y');
    }
    out
}

/// Native code-unit input view (zero-copy over heap string bytes).
#[derive(Copy, Clone)]
pub enum RegExpInput<'a> {
    Latin1(&'a [u8]),
    Utf16(&'a [u8]),
}

impl<'a> RegExpInput<'a> {
    #[inline(always)]
    pub fn len(&self) -> usize {
        match self {
            Self::Latin1(b) => b.len(),
            Self::Utf16(b) => b.len() / 2,
        }
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline(always)]
    pub fn unit(&self, idx: usize) -> u16 {
        match self {
            Self::Latin1(b) => b[idx] as u16,
            Self::Utf16(b) => u16::from_le_bytes([b[idx * 2], b[idx * 2 + 1]]),
        }
    }

    /// Advance a code-unit index by 1 code unit (or 2 if `unicode` and at a surrogate pair).
    #[inline]
    pub fn advance_index(&self, idx: usize, unicode: bool) -> usize {
        if !unicode || idx + 1 >= self.len() {
            return idx + 1;
        }
        let u0 = self.unit(idx);
        let u1 = self.unit(idx + 1);
        if (0xD800..=0xDBFF).contains(&u0) && (0xDC00..=0xDFFF).contains(&u1) {
            idx + 2
        } else {
            idx + 1
        }
    }

    /// Decode one code unit (non-Unicode) or one Unicode code point (Unicode mode) at `sp`.
    /// Returns `(code_point, utf16_width)` where `utf16_width` is `1` or `2`.
    #[inline(always)]
    pub fn decode_forward(&self, sp: usize, unicode: bool) -> (u32, usize) {
        let u0 = self.unit(sp);
        if unicode && (0xD800..=0xDBFF).contains(&u0) && sp + 1 < self.len() {
            let u1 = self.unit(sp + 1);
            if (0xDC00..=0xDFFF).contains(&u1) {
                let cp = 0x10000 + (((u0 as u32 - 0xD800) << 10) | (u1 as u32 - 0xDC00));
                return (cp, 2);
            }
        }
        (u0 as u32, 1)
    }

    /// Decode one code unit or Unicode code point immediately preceding `sp` (`sp > 0`).
    /// Returns `(code_point, utf16_width)` where `utf16_width` is `1` or `2`.
    #[inline(always)]
    pub fn decode_backward(&self, sp: usize, unicode: bool) -> (u32, usize) {
        let u1 = self.unit(sp - 1);
        if unicode && (0xDC00..=0xDFFF).contains(&u1) && sp >= 2 {
            let u0 = self.unit(sp - 2);
            if (0xD800..=0xDBFF).contains(&u0) {
                let cp = 0x10000 + (((u0 as u32 - 0xD800) << 10) | (u1 as u32 - 0xDC00));
                return (cp, 2);
            }
        }
        (u1 as u32, 1)
    }
}

#[derive(Clone, Debug)]
pub struct CharClass {
    pub negated: bool,
    pub ascii_bits: [u64; 2], // Fast 128-bit ASCII lookup table!
    pub ranges: Vec<(u16, u16)>,
    pub astral_ranges: Vec<(u32, u32)>,
    pub specials: u8, // bit0=\d, bit1=\D, bit2=\w, bit3=\W, bit4=\s, bit5=\S
    pub unicode_props: Vec<(UnicodeProperty, bool)>,
}

impl CharClass {
    pub(crate) fn new(negated: bool) -> Self {
        Self {
            negated,
            ascii_bits: [0, 0],
            ranges: Vec::new(),
            astral_ranges: Vec::new(),
            specials: 0,
            unicode_props: Vec::new(),
        }
    }

    pub(crate) fn add_cp(&mut self, cp: u32, icase: bool) {
        if cp <= 0xFFFF {
            self.add_unit(cp as u16, icase);
        } else {
            self.astral_ranges.push((cp, cp));
        }
    }

    pub(crate) fn add_cp_range(&mut self, lo: u32, hi: u32, icase: bool) {
        if hi <= 0xFFFF {
            self.add_range(lo as u16, hi as u16, icase);
        } else if lo > 0xFFFF {
            self.astral_ranges.push((lo, hi));
        } else {
            self.add_range(lo as u16, 0xFFFF, icase);
            self.astral_ranges.push((0x10000, hi));
        }
    }

    pub(crate) fn add_unit(&mut self, u: u16, icase: bool) {
        if u < 128 {
            self.set_ascii(u as u8);
            if icase {
                let fold = ascii_flip_case(u as u8);
                if fold != u as u8 {
                    self.set_ascii(fold);
                }
            }
        } else {
            self.ranges.push((u, u));
        }
    }

    pub(crate) fn add_range(&mut self, lo: u16, hi: u16, icase: bool) {
        if hi < 128 {
            for c in lo..=hi {
                self.add_unit(c, icase);
            }
        } else {
            self.ranges.push((lo, hi));
            if lo < 128 {
                let end = hi.min(127);
                for c in lo..=end {
                    self.add_unit(c, icase);
                }
            }
        }
    }

    #[inline]
    fn set_ascii(&mut self, b: u8) {
        self.ascii_bits[(b >> 6) as usize] |= 1u64 << (b & 63);
    }

    #[inline]
    pub(crate) fn matches_non_ascii(&self, u: u16, icase: bool) -> bool {
        self.matches_non_ascii_mode(u, icase, false)
    }

    #[inline]
    fn matches_non_ascii_mode(&self, u: u16, icase: bool, unicode: bool) -> bool {
        let cu = if icase { fold_unit(u, unicode) } else { u };
        self.ranges.iter().any(|&(lo, hi)| {
            if icase {
                (u >= lo && u <= hi)
                    || (lo == hi && cu == fold_unit(lo, unicode))
                    || (lo < hi && cu >= fold_unit(lo, unicode) && cu <= fold_unit(hi, unicode))
            } else {
                u >= lo && u <= hi
            }
        })
    }

    #[inline]
    pub(crate) fn matches(&self, u: u16, icase: bool) -> bool {
        self.matches_mode(u, icase, false)
    }

    #[inline]
    fn matches_mode(&self, u: u16, icase: bool, unicode: bool) -> bool {
        let mut hit = if u < 128 {
            let b = u as u8;
            let direct = ((self.ascii_bits[(b >> 6) as usize] >> (b & 63)) & 1) != 0;
            direct || (unicode && icase && self.matches_non_ascii_mode(u, true, true))
        } else {
            let direct = self.matches_non_ascii_mode(u, icase, unicode);
            if !direct && unicode && icase {
                let fu = fold_unit(u, true);
                if fu < 128 {
                    let b = fu as u8;
                    ((self.ascii_bits[(b >> 6) as usize] >> (b & 63)) & 1) != 0
                } else {
                    false
                }
            } else {
                direct
            }
        };
        if !hit && self.specials != 0 {
            let s = self.specials;
            hit = ((s & 1) != 0 && is_digit(u))
                || ((s & 2) != 0 && !is_digit(u))
                || ((s & 4) != 0 && is_word(u))
                || ((s & 8) != 0 && !is_word(u))
                || ((s & 16) != 0 && is_space(u))
                || ((s & 32) != 0 && !is_space(u));
        }
        if !hit && !self.unicode_props.is_empty() {
            hit = self.matches_unicode_props(u as u32, icase);
        }
        if self.negated { !hit } else { hit }
    }

    #[inline]
    fn matches_unicode_props(&self, cp: u32, icase: bool) -> bool {
        self.unicode_props
            .iter()
            .any(|&(prop, neg)| prop.matches_with_case(cp, neg, icase))
    }

    /// Match a decoded Unicode code point (BMP or supplementary `> 0xFFFF`).
    #[inline]
    pub(crate) fn matches_cp(&self, cp: u32, icase: bool) -> bool {
        if cp <= 0xFFFF {
            return self.matches_mode(cp as u16, icase, true);
        }
        // Supplementary code points are never ASCII, never in BMP ranges, and never \d/\w/\s,
        // so only \D (bit 1), \W (bit 3), \S (bit 5) or Unicode properties match before negation.
        let mut hit = (self.specials & (2 | 8 | 32)) != 0;
        if !hit && !self.astral_ranges.is_empty() {
            hit = self.astral_ranges.iter().any(|&(lo, hi)| cp >= lo && cp <= hi);
        }
        if !hit && !self.unicode_props.is_empty() {
            hit = self.matches_unicode_props(cp, icase);
        }
        if self.negated { !hit } else { hit }
    }
}

#[derive(Clone, Debug)]
pub(crate) enum Op {
    Match,
    Lit(u16),
    LitBytes(Vec<u8>), // fast multi-byte ASCII literal run
    Dot,
    Class(u16),
    Digit(bool),
    Word(bool),
    Space(bool),
    AnchorStart,
    AnchorEnd,
    WordBoundary(bool),
    Backref(u16),
    Save(u16),
    ClearCaptures(u16, u16),
    Jump(usize),
    /// Try `first`, backtrack to `second`.
    Split(usize, usize),
    /// Check progress slot `slot` to prevent zero-width infinite loops.
    MarkProgress(u16),
    CheckProgress(u16),
    /// Bounded repetition counter ops stored in `scratch.prog[slot]` (backtrack-safe).
    SetCounter(u16, usize),
    DecCounter(u16),
    DecAndJnz(u16, usize),
    JZero(u16, usize),
    /// Lookahead/lookbehind sub-program `(sub_idx, positive, behind)`.
    Lookaround(u16, bool, bool),
    /// Fast greedy single-atom repeats (forward only): tight loop + single lazy range BT entry!
    GreedyClass(u16, usize),
    GreedyDot(usize),
    GreedyDigit(bool, usize),
    GreedyWord(bool, usize),
    GreedySpace(bool, usize),
    /// Zero-backtrack possessive variants when next op is provably disjoint or end-of-line/match.
    PossessiveClass(u16, usize),
    PossessiveDot(usize),
}

#[derive(Clone, Debug)]
pub struct CompiledRegExp {
    pub source: String,
    pub flags: u32,
    pub num_captures: usize, // includes group 0
    pub named_groups: Vec<(String, usize)>,
    pub(crate) ops: Vec<Op>,
    pub(crate) classes: Vec<CharClass>,
    pub(crate) sub_progs: Vec<SubProg>,
    pub(crate) num_progress_slots: usize,
    pub(crate) anchored_start: bool,
    pub(crate) multiline_anchored_start: bool,
    pub(crate) literal_prefix: Vec<u8>, // case-sensitive ASCII prefix for fast scanning
    pub(crate) first_ascii_mask: [u64; 2],
    pub(crate) has_first_ascii_mask: bool,
    pub(crate) fast_matcher: crate::regexp_fast::FastMatcher,
    pub(crate) required_ascii_byte: Option<u8>,
    pub(crate) dfa: Option<crate::regexp_dfa::AsciiDfa>,
}

impl CompiledRegExp {
    #[inline(always)]
    pub(crate) fn first_ascii_allows(&self, b: u8) -> bool {
        (self.first_ascii_mask[(b >> 6) as usize] & (1u64 << (b & 63))) != 0
    }
}

#[derive(Clone, Debug)]
pub(crate) struct SubProg {
    pub(crate) ops: Vec<Op>,
}

#[derive(Clone, Debug)]
#[allow(clippy::large_enum_variant)]
pub enum CaptureSlots {
    Inline { data: [Option<(usize, usize)>; 12], len: u8 },
    Heap(Vec<Option<(usize, usize)>>),
}

impl CaptureSlots {
    #[inline(always)]
    pub fn from_single(span: Option<(usize, usize)>, cap1: bool) -> Self {
        let mut data = [None; 12];
        data[0] = span;
        if cap1 { data[1] = span; }
        Self::Inline { data, len: if cap1 { 2 } else { 1 } }
    }
    #[inline(always)]
    pub fn from_iter_exact<I: ExactSizeIterator<Item = Option<(usize, usize)>>>(it: I) -> Self {
        if it.len() <= 12 {
            let mut data = [None; 12];
            let mut len = 0u8;
            for v in it { data[len as usize] = v; len += 1; }
            Self::Inline { data, len }
        } else {
            Self::Heap(it.collect())
        }
    }
}

impl core::ops::Deref for CaptureSlots {
    type Target = [Option<(usize, usize)>];
    #[inline(always)]
    fn deref(&self) -> &Self::Target {
        match self {
            Self::Inline { data, len } => &data[..*len as usize],
            Self::Heap(v) => v,
        }
    }
}

#[derive(Clone, Debug)]
pub struct RegExpMatch {
    pub start: usize,
    pub end: usize,
    pub captures: CaptureSlots,
}

#[derive(Debug, Clone)]
pub enum RegExpError {
    Syntax(String),
    BudgetExceeded,
    StackOverflow,
}

/// Cache of compiled RegExp programs owned by a `Vm`.
#[derive(Clone, Default)]
pub struct RegExpCache {
    pub programs: Vec<Arc<CompiledRegExp>>,
    pub fast_table: Vec<crate::abi::RegExpFastEntry>,
    pub packed_lits: Vec<Arc<[u8]>>,
    pub by_key: HashMap<(String, u32), u32>,
    /// Fast FNV-1a bucket index `(hash, flags) -> program ids` avoiding `String` alloc on cache hit.
    pub by_hash: crate::shape::FxHashMap<(u64, u32), Vec<u32>>,
    /// O(1) running host-heap byte footprint of all compiled `CompiledRegExp` entries (`T2` aux budget).
    pub tracked_bytes: usize,
}

#[inline]
fn fnv1a_str(s: &str) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in s.as_bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

impl RegExpCache {
    pub fn compile_or_get(&mut self, source: &str, flags: u32) -> Result<(u32, Arc<CompiledRegExp>), String> {
        let h = fnv1a_str(source);
        if let Some(bucket) = self.by_hash.get(&(h, flags)) {
            for &id in bucket {
                let p = &self.programs[id as usize];
                if p.flags == flags && p.source == source {
                    return Ok((id, p.clone()));
                }
            }
        }
        let compiled = Arc::new(compile_regexp(source, flags)?);
        let prog_bytes = compiled
            .source
            .capacity()
            .saturating_mul(2)
            .saturating_add(
                compiled
                    .ops
                    .capacity()
                    .saturating_mul(core::mem::size_of::<Op>()),
            )
            .saturating_add(compiled.classes.capacity().saturating_mul(64))
            .saturating_add(compiled.sub_progs.capacity().saturating_mul(48))
            .saturating_add(compiled.named_groups.capacity().saturating_mul(32))
            .saturating_add(compiled.literal_prefix.capacity())
            .saturating_add(compiled.dfa.as_ref().map_or(0, |d| d.tracked_bytes()))
            .saturating_add(128);
        let id = self.programs.len() as u32;
        self.fast_table
            .push(crate::fast_paths_w21::build_regexp_fast_entry_w21(&compiled, &mut self.packed_lits));
        self.programs.push(compiled.clone());
        self.tracked_bytes = self.tracked_bytes.saturating_add(prog_bytes);
        self.by_key.insert((source.to_string(), flags), id);
        self.by_hash.entry((h, flags)).or_default().push(id);
        Ok((id, compiled))
    }

    pub fn get(&self, id: u32) -> Option<&Arc<CompiledRegExp>> {
        self.programs.get(id as usize)
    }
}

#[inline(always)]
pub(crate) fn ascii_flip_case(b: u8) -> u8 {
    if b.is_ascii_uppercase() {
        b + 32
    } else if b.is_ascii_lowercase() {
        b - 32
    } else {
        b
    }
}

#[inline(always)]
fn fold_unit(u: u16, unicode: bool) -> u16 {
    if (b'A' as u16..=b'Z' as u16).contains(&u) {
        u + 32
    } else if u >= 128 {
        if unicode {
            match u {
                0x017F => return b's' as u16,
                0x212A => return b'k' as u16,
                0x1FD3 => return 0x0390,
                0x1FE3 => return 0x03B0,
                0xFB06 => return 0xFB05,
                _ => {}
            }
        }
        let Some(c) = char::from_u32(u as u32) else {
            return u;
        };
        let mut it = c.to_lowercase();
        let (Some(c1), None) = (it.next(), it.next()) else {
            return u;
        };
        let folded = c1 as u32;
        if folded > 0xFFFF {
            return u;
        }
        // ES2024 §22.2.2.8.2: non-Unicode Canonicalize never folds non-ASCII (>= 128) to ASCII (< 128).
        if !unicode && folded < 128 {
            return u;
        }
        folded as u16
    } else {
        u
    }
}

#[inline(always)]
pub(crate) fn units_eq(a: u16, b: u16, icase: bool, unicode: bool) -> bool {
    a == b || (icase && fold_unit(a, unicode) == fold_unit(b, unicode))
}

#[inline(always)]
pub(crate) fn is_line_term(u: u16) -> bool {
    matches!(u, 0x000A | 0x000D | 0x2028 | 0x2029)
}

#[inline(always)]
pub(crate) fn is_line_term_cp(cp: u32) -> bool {
    cp <= 0xFFFF && is_line_term(cp as u16)
}

#[inline(always)]
pub(crate) fn is_digit(u: u16) -> bool {
    (b'0' as u16..=b'9' as u16).contains(&u)
}

#[inline(always)]
pub(crate) fn is_digit_cp(cp: u32) -> bool {
    cp <= 0xFFFF && is_digit(cp as u16)
}

#[inline(always)]
pub(crate) fn is_word(u: u16) -> bool {
    (b'a' as u16..=b'z' as u16).contains(&u)
        || (b'A' as u16..=b'Z' as u16).contains(&u)
        || (b'0' as u16..=b'9' as u16).contains(&u)
        || u == b'_' as u16
}

#[inline(always)]
pub(crate) fn is_word_cp(cp: u32) -> bool {
    cp <= 0xFFFF && is_word(cp as u16)
}

#[inline(always)]
pub(crate) fn is_space(u: u16) -> bool {
    matches!(
        u,
        0x0009..=0x000D
            | 0x0020
            | 0x00A0
            | 0x1680
            | 0x2000..=0x200A
            | 0x2028
            | 0x2029
            | 0x202F
            | 0x205F
            | 0x3000
            | 0xFEFF
    )
}

#[inline(always)]
pub(crate) fn is_space_cp(cp: u32) -> bool {
    cp <= 0xFFFF && is_space(cp as u16)
}

// =============================================================================
// Recursive-descent ES2024 RegExp parser -> AST -> Bytecode compiler
// =============================================================================

use crate::regexp_parse::{Ast, Parser};

struct Compiler {
    flags: u32,
    classes: Vec<CharClass>,
    sub_progs: Vec<SubProg>,
    named_groups: Vec<(String, usize)>,
    num_progress_slots: usize,
    error: Option<String>,
}

impl Compiler {
    fn emit(&mut self, ops: &mut Vec<Op>, ast: &Ast, reverse: bool) {
        match ast {
            Ast::Empty => {}
            Ast::Lit(u) => ops.push(Op::Lit(*u)),
            Ast::Dot => ops.push(Op::Dot),
            Ast::Class(cc) => {
                let id = self.classes.len() as u16;
                self.classes.push(cc.clone());
                ops.push(Op::Class(id));
            }
            Ast::Digit(neg) => ops.push(Op::Digit(*neg)),
            Ast::Word(neg) => ops.push(Op::Word(*neg)),
            Ast::Space(neg) => ops.push(Op::Space(*neg)),
            Ast::AnchorStart => ops.push(Op::AnchorStart),
            Ast::AnchorEnd => ops.push(Op::AnchorEnd),
            Ast::WordBoundary(neg) => ops.push(Op::WordBoundary(*neg)),
            Ast::Backref(n) => ops.push(Op::Backref(*n as u16)),
            Ast::NamedBackref(name) => {
                if let Some(&(_, idx)) = self.named_groups.iter().find(|(n, _)| n == name) {
                    ops.push(Op::Backref(idx as u16));
                }
            }
            Ast::Seq(items) => {
                if reverse {
                    for it in items.iter().rev() {
                        self.emit(ops, it, true);
                    }
                } else {
                    // Coalesce consecutive case-sensitive ASCII literals into LitBytes!
                    let mut i = 0;
                    let icase = (self.flags & FLAG_I) != 0;
                    while i < items.len() {
                        if !icase
                            && let Ast::Lit(u) = items[i]
                            && u < 128
                        {
                            let mut run = vec![u as u8];
                            while i + 1 < items.len()
                                && let Ast::Lit(u2) = items[i + 1]
                                && u2 < 128
                            {
                                run.push(u2 as u8);
                                i += 1;
                            }
                            if run.len() >= 2 {
                                ops.push(Op::LitBytes(run));
                            } else {
                                ops.push(Op::Lit(u));
                            }
                        } else {
                            self.emit(ops, &items[i], false);
                        }
                        i += 1;
                    }
                }
            }
            Ast::Alt(alts) => {
                let mut jump_patches = Vec::with_capacity(alts.len());
                for (i, alt) in alts.iter().enumerate() {
                    let is_last = i + 1 == alts.len();
                    let split_idx = if !is_last {
                        let idx = ops.len();
                        ops.push(Op::Split(idx + 1, 0));
                        Some(idx)
                    } else {
                        None
                    };
                    self.emit(ops, alt, reverse);
                    if !is_last {
                        jump_patches.push(ops.len());
                        ops.push(Op::Jump(0));
                    }
                    if let Some(s) = split_idx {
                        let next_alt = ops.len();
                        ops[s] = Op::Split(s + 1, next_alt);
                    }
                }
                let end = ops.len();
                for j in jump_patches {
                    ops[j] = Op::Jump(end);
                }
            }
            Ast::Group { index, inner } => {
                if let Some(idx) = *index {
                    let (open, close) = if reverse {
                        ((idx * 2 + 1) as u16, (idx * 2) as u16)
                    } else {
                        ((idx * 2) as u16, (idx * 2 + 1) as u16)
                    };
                    ops.push(Op::Save(open));
                    self.emit(ops, inner, reverse);
                    ops.push(Op::Save(close));
                } else {
                    self.emit(ops, inner, reverse);
                }
            }
            Ast::Repeat {
                inner,
                min,
                max,
                greedy,
            } => {
                // Fast greedy single-atom unbounded repeat (`+` or `*`) in forward direction!
                if !reverse && *greedy && max.is_none() {
                    match inner.as_ref() {
                        Ast::Class(cc) => {
                            let id = self.classes.len() as u16;
                            self.classes.push(cc.clone());
                            ops.push(Op::GreedyClass(id, *min));
                            return;
                        }
                        Ast::Dot => {
                            ops.push(Op::GreedyDot(*min));
                            return;
                        }
                        Ast::Digit(neg) => {
                            ops.push(Op::GreedyDigit(*neg, *min));
                            return;
                        }
                        Ast::Word(neg) => {
                            ops.push(Op::GreedyWord(*neg, *min));
                            return;
                        }
                        Ast::Space(neg) => {
                            ops.push(Op::GreedySpace(*neg, *min));
                            return;
                        }
                        _ => {}
                    }
                }
                let cap_range = capture_range(inner);
                let min_count = *min;
                if min_count == 1 {
                    if let Some((lo, hi)) = cap_range {
                        ops.push(Op::ClearCaptures(lo, hi));
                    }
                    self.emit(ops, inner, reverse);
                } else if min_count >= 2 {
                    if self.num_progress_slots >= u16::MAX as usize {
                        self.error = Some("RegExp progress/counter slot limit exceeded".into());
                        return;
                    }
                    let cslot = self.num_progress_slots as u16;
                    self.num_progress_slots += 1;
                    ops.push(Op::SetCounter(cslot, min_count));
                    let loop_top = ops.len();
                    if let Some((lo, hi)) = cap_range {
                        ops.push(Op::ClearCaptures(lo, hi));
                    }
                    self.emit(ops, inner, reverse);
                    ops.push(Op::DecAndJnz(cslot, loop_top));
                }
                match *max {
                    Some(mx) if mx <= min_count => {}
                    Some(mx) => {
                        let extra = mx - min_count;
                        if extra == 1 {
                            let single_consuming = matches!(
                                inner.as_ref(),
                                Ast::Lit(_) | Ast::Class(_) | Ast::Dot | Ast::Digit(_) | Ast::Word(_) | Ast::Space(_)
                            );
                            if single_consuming && cap_range.is_none() {
                                let split_idx = ops.len();
                                ops.push(Op::Split(0, 0));
                                let body_start = ops.len();
                                self.emit(ops, inner, reverse);
                                let after = ops.len();
                                ops[split_idx] = if *greedy {
                                    Op::Split(body_start, after)
                                } else {
                                    Op::Split(after, body_start)
                                };
                            } else {
                                if self.num_progress_slots >= u16::MAX as usize {
                                    self.error = Some("RegExp progress/counter slot limit exceeded".into());
                                    return;
                                }
                                let slot = self.num_progress_slots as u16;
                                self.num_progress_slots += 1;
                                let split_idx = ops.len();
                                ops.push(Op::Split(0, 0));
                                let body_start = ops.len();
                                ops.push(Op::MarkProgress(slot));
                                if let Some((lo, hi)) = cap_range {
                                    ops.push(Op::ClearCaptures(lo, hi));
                                }
                                self.emit(ops, inner, reverse);
                                ops.push(Op::CheckProgress(slot));
                                let after = ops.len();
                                ops[split_idx] = if *greedy {
                                    Op::Split(body_start, after)
                                } else {
                                    Op::Split(after, body_start)
                                };
                            }
                        } else {
                            if self.num_progress_slots + 2 > u16::MAX as usize {
                                self.error = Some("RegExp progress/counter slot limit exceeded".into());
                                return;
                            }
                            let cslot = self.num_progress_slots as u16;
                            let pslot = (self.num_progress_slots + 1) as u16;
                            self.num_progress_slots += 2;
                            ops.push(Op::SetCounter(cslot, extra));
                            let opt_head = ops.len();
                            ops.push(Op::Jump(0));
                            let split_idx = ops.len();
                            ops.push(Op::Split(0, 0));
                            let body_start = ops.len();
                            ops.push(Op::DecCounter(cslot));
                            ops.push(Op::MarkProgress(pslot));
                            if let Some((lo, hi)) = cap_range {
                                ops.push(Op::ClearCaptures(lo, hi));
                            }
                            self.emit(ops, inner, reverse);
                            ops.push(Op::CheckProgress(pslot));
                            ops.push(Op::Jump(opt_head));
                            let after = ops.len();
                            ops[opt_head] = Op::JZero(cslot, after);
                            ops[split_idx] = if *greedy {
                                Op::Split(body_start, after)
                            } else {
                                Op::Split(after, body_start)
                            };
                        }
                    }
                    None => {
                        let slot = self.num_progress_slots as u16;
                        self.num_progress_slots += 1;
                        let loop_head = ops.len();
                        ops.push(Op::Split(0, 0));
                        let body_start = ops.len();
                        ops.push(Op::MarkProgress(slot));
                        if let Some((lo, hi)) = cap_range {
                            ops.push(Op::ClearCaptures(lo, hi));
                        }
                        self.emit(ops, inner, reverse);
                        ops.push(Op::CheckProgress(slot));
                        ops.push(Op::Jump(loop_head));
                        let after = ops.len();
                        ops[loop_head] = if *greedy {
                            Op::Split(body_start, after)
                        } else {
                            Op::Split(after, body_start)
                        };
                    }
                }
            }
            Ast::Lookaround {
                inner,
                positive,
                behind,
            } => {
                let mut sub_ops = Vec::new();
                self.emit(&mut sub_ops, inner, *behind);
                sub_ops.push(Op::Match);
                let sub_id = self.sub_progs.len() as u16;
                self.sub_progs.push(SubProg { ops: sub_ops });
                ops.push(Op::Lookaround(sub_id, *positive, *behind));
            }
        }
    }
}

fn validate_unicode_backrefs(ast: &Ast, num_captures: usize) -> Result<(), String> {
    match ast {
        Ast::Backref(n) if *n >= num_captures => {
            Err("Invalid decimal escape in Unicode RegExp".into())
        }
        Ast::Seq(xs) | Ast::Alt(xs) => {
            for x in xs {
                validate_unicode_backrefs(x, num_captures)?;
            }
            Ok(())
        }
        Ast::Group { inner, .. } | Ast::Repeat { inner, .. } | Ast::Lookaround { inner, .. } => {
            validate_unicode_backrefs(inner, num_captures)
        }
        _ => Ok(()),
    }
}

fn capture_range(ast: &Ast) -> Option<(u16, u16)> {
    fn visit(a: &Ast, lo: &mut usize, hi: &mut usize) {
        match a {
            Ast::Group { index, inner } => {
                if let Some(idx) = *index {
                    *lo = (*lo).min(idx);
                    *hi = (*hi).max(idx);
                }
                visit(inner, lo, hi);
            }
            Ast::Seq(xs) | Ast::Alt(xs) => {
                for x in xs {
                    visit(x, lo, hi);
                }
            }
            Ast::Repeat { inner, .. } | Ast::Lookaround { inner, .. } => visit(inner, lo, hi),
            _ => {}
        }
    }
    let mut lo = usize::MAX;
    let mut hi = 0usize;
    visit(ast, &mut lo, &mut hi);
    if lo <= hi && lo != usize::MAX {
        Some((lo as u16, hi as u16))
    } else {
        None
    }
}

/// Extract a guaranteed literal ASCII prefix from `ast`.
/// Returns `true` iff the entire `ast` was consumed as literals (safe to continue appending).
fn extract_literal_prefix(ast: &Ast, icase: bool, out: &mut Vec<u8>) -> bool {
    if icase || out.len() >= 16 {
        return false;
    }
    match ast {
        Ast::Empty => true,
        Ast::AnchorStart => out.is_empty(),
        Ast::Lit(u) if *u < 128 => {
            out.push(*u as u8);
            true
        }
        Ast::Group { inner, .. } => extract_literal_prefix(inner, icase, out),
        Ast::Seq(items) => {
            for it in items {
                if !extract_literal_prefix(it, icase, out) {
                    return false;
                }
                if out.len() >= 16 {
                    return false;
                }
            }
            true
        }
        _ => false,
    }
}

fn is_anchored_start(ast: &Ast, multiline: bool) -> bool {
    if multiline {
        return false;
    }
    match ast {
        Ast::AnchorStart => true,
        Ast::Seq(items) => items.first().is_some_and(|x| is_anchored_start(x, false)),
        Ast::Alt(branches) => !branches.is_empty() && branches.iter().all(|b| is_anchored_start(b, false)),
        Ast::Group { inner, .. } => is_anchored_start(inner, false),
        _ => false,
    }
}

pub(crate) fn set_mask_bit(m: &mut [u64; 2], b: u8) {
    m[(b >> 6) as usize] |= 1u64 << (b & 63);
}

/// Conservative 128-bit ASCII start-byte mask + nullability flag: returns `Some((mask, nullable))`
/// where every non-empty match prefix MUST start with an ASCII byte in `mask` (if `< 128`).
fn extract_first_ascii_mask(ast: &Ast, icase: bool, unicode: bool) -> Option<([u64; 2], bool)> {
    if icase && unicode { return None; }
    match ast {
        Ast::Empty | Ast::AnchorStart | Ast::AnchorEnd | Ast::WordBoundary(_) | Ast::Lookaround { .. } => {
            Some(([0, 0], true))
        }
        Ast::Lit(u) => {
            if *u < 128 {
                let mut m = [0u64; 2];
                set_mask_bit(&mut m, *u as u8);
                if icase { set_mask_bit(&mut m, ascii_flip_case(*u as u8)); }
                Some((m, false))
            } else {
                Some(([0, 0], false))
            }
        }
        Ast::Digit(false) => {
            let mut m = [0u64; 2];
            for b in b'0'..=b'9' { set_mask_bit(&mut m, b); }
            Some((m, false))
        }
        Ast::Word(false) => {
            let mut m = [0u64; 2];
            for b in 0..128u8 { if is_word(b as u16) { set_mask_bit(&mut m, b); } }
            Some((m, false))
        }
        Ast::Space(false) => {
            let mut m = [0u64; 2];
            for b in 0..128u8 { if is_space(b as u16) { set_mask_bit(&mut m, b); } }
            Some((m, false))
        }
        Ast::Class(cc) => {
            let mut m = [0u64; 2];
            for b in 0..128u8 { if cc.matches(b as u16, icase) { set_mask_bit(&mut m, b); } }
            Some((m, false))
        }
        Ast::Group { inner, .. } => extract_first_ascii_mask(inner, icase, unicode),
        Ast::Repeat { inner, min: 0, .. } => Some((extract_first_ascii_mask(inner, icase, unicode)?.0, true)),
        Ast::Repeat { inner, .. } => extract_first_ascii_mask(inner, icase, unicode),
        Ast::Seq(items) => {
            let mut acc = [0u64; 2];
            for it in items {
                let (m, nullable) = extract_first_ascii_mask(it, icase, unicode)?;
                acc[0] |= m[0]; acc[1] |= m[1];
                if !nullable { return Some((acc, false)); }
            }
            Some((acc, true))
        }
        Ast::Alt(alts) if !alts.is_empty() => {
            let mut acc = [0u64; 2];
            let mut any_null = false;
            for a in alts {
                let (m, nullable) = extract_first_ascii_mask(a, icase, unicode)?;
                acc[0] |= m[0]; acc[1] |= m[1];
                any_null |= nullable;
            }
            Some((acc, any_null))
        }
        _ => None,
    }
}

/// Compile a JS RegExp pattern and flag bitmask into a `CompiledRegExp`.
pub fn compile_regexp(source: &str, flags: u32) -> Result<CompiledRegExp, String> {
    let mut parser = Parser::new(source, flags);
    let ast = parser.parse_disjunction()?;
    if parser.pos != parser.units.len() {
        return Err("Unmatched ')' in RegExp".into());
    }
    if (flags & FLAG_U) != 0 {
        validate_unicode_backrefs(&ast, parser.num_captures)?;
    }
    let has_start_anchor = is_anchored_start(&ast, false);
    let multiline = (flags & FLAG_M) != 0;
    let anchored_start = has_start_anchor && !multiline;
    let multiline_anchored_start = has_start_anchor && multiline;
    let mut literal_prefix = Vec::new();
    extract_literal_prefix(&ast, (flags & FLAG_I) != 0, &mut literal_prefix);
    let (first_ascii_mask, has_first_ascii_mask) =
        match extract_first_ascii_mask(&ast, (flags & FLAG_I) != 0, (flags & FLAG_U) != 0) {
            Some((m, false)) if m != [u64::MAX, u64::MAX] => (m, true),
            _ => ([u64::MAX, u64::MAX], false),
        };

    let mut compiler = Compiler {
        flags,
        classes: Vec::new(),
        sub_progs: Vec::new(),
        named_groups: parser.named_groups.clone(),
        num_progress_slots: 0,
        error: None,
    };
    let mut ops = Vec::new();
    ops.push(Op::Save(0));
    compiler.emit(&mut ops, &ast, false);
    if let Some(err) = compiler.error {
        return Err(err);
    }
    ops.push(Op::Save(1));
    ops.push(Op::Match);
    optimize_possessive(&mut ops, &compiler.classes, flags);

    let (fast_matcher, required_ascii_byte) = crate::regexp_fast::analyze_fast_matcher(
        &ast,
        flags,
        parser.num_captures,
        &literal_prefix,
    );

    let mut compiled = CompiledRegExp {
        source: source.to_string(),
        flags,
        num_captures: parser.num_captures,
        named_groups: parser.named_groups,
        ops,
        classes: compiler.classes,
        sub_progs: compiler.sub_progs,
        num_progress_slots: compiler.num_progress_slots,
        anchored_start,
        multiline_anchored_start,
        literal_prefix,
        first_ascii_mask,
        has_first_ascii_mask,
        fast_matcher,
        required_ascii_byte,
        dfa: None,
    };
    compiled.dfa = crate::regexp_dfa::build_ascii_dfa(&compiled);
    Ok(compiled)
}

/// Promote `GreedyClass` / `GreedyDot` to zero-backtrack `Possessive*` whenever the
/// next non-`Save` opcode is provably disjoint (so backtracking can never succeed!).
fn optimize_possessive(ops: &mut [Op], classes: &[CharClass], flags: u32) {
    let icase = (flags & FLAG_I) != 0;
    let dot_all = (flags & FLAG_S) != 0;
    for i in 0..ops.len() {
        let mut j = i + 1;
        while j < ops.len() && matches!(ops[j], Op::Save(_)) {
            j += 1;
        }
        if j >= ops.len() {
            continue;
        }
        match ops[i] {
            Op::GreedyClass(cid, min) => {
                let cc = &classes[cid as usize];
                let disjoint = match &ops[j] {
                    Op::Match => true,
                    Op::Lit(u) => !cc.matches(*u, icase),
                    Op::LitBytes(b) => !b.is_empty() && !cc.matches(b[0] as u16, icase),
                    _ => false,
                };
                if disjoint {
                    ops[i] = Op::PossessiveClass(cid, min);
                }
            }
            Op::GreedyDot(min) => {
                let disjoint = match &ops[j] {
                    Op::Match => true,
                    Op::AnchorEnd => !dot_all,
                    Op::Lit(u) if !dot_all && is_line_term(*u) => true,
                    _ => false,
                };
                if disjoint {
                    ops[i] = Op::PossessiveDot(min);
                }
            }
            _ => {}
        }
    }
}

#[cfg(test)]
#[path = "regexp_tests.rs"]
mod tests;
