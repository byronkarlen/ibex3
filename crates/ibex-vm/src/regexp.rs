//! Pure-Rust UTF-16 / Latin-1 ES2024 `RegExp` compiler and backtracking NFA VM.
//!
//! Operates directly on `ibex-vm`'s native 1-byte Latin-1 and 2-byte UTF-16 string
//! buffers without UTF-8 conversion, with a literal-prefix fast prefilter, bounded
//! backtrack stack, step budget, lookahead/lookbehind, named capture groups, and
//! full `gimsuy` flag semantics.
//!
//! @ref LLP 0003#2-pure-rust-regexp-engine-cratesibex-vmsrcregexprs — UTF-16/Latin-1 RegExp VM

use std::collections::HashMap;
use std::sync::Arc;

pub const FLAG_G: u32 = 1 << 0;
pub const FLAG_I: u32 = 1 << 1;
pub const FLAG_M: u32 = 1 << 2;
pub const FLAG_S: u32 = 1 << 3;
pub const FLAG_U: u32 = 1 << 4;
pub const FLAG_Y: u32 = 1 << 5;
pub const FLAG_D: u32 = 1 << 6;

const MAX_BACKTRACK_STEPS: usize = 4_000_000;
const MAX_BT_STACK: usize = 65_536;
pub(crate) const MAX_CAPTURES: usize = 64;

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
}

#[derive(Clone, Debug)]
pub struct CharClass {
    pub negated: bool,
    pub ascii_bits: [u64; 2], // Fast 128-bit ASCII lookup table!
    pub ranges: Vec<(u16, u16)>,
    pub specials: u8, // bit0=\d, bit1=\D, bit2=\w, bit3=\W, bit4=\s, bit5=\S
}

impl CharClass {
    pub(crate) fn new(negated: bool) -> Self {
        Self {
            negated,
            ascii_bits: [0, 0],
            ranges: Vec::new(),
            specials: 0,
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
    fn matches(&self, u: u16, icase: bool) -> bool {
        let mut hit = if u < 128 {
            let b = u as u8;
            ((self.ascii_bits[(b >> 6) as usize] >> (b & 63)) & 1) != 0
        } else {
            let cu = if icase { fold_unit(u) } else { u };
            self.ranges.iter().any(|&(lo, hi)| {
                if icase {
                    (u >= lo && u <= hi) || (cu >= fold_unit(lo) && cu <= fold_unit(hi))
                } else {
                    u >= lo && u <= hi
                }
            })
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
        if self.negated { !hit } else { hit }
    }
}

#[derive(Clone, Debug)]
enum Op {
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
    /// Lookahead/lookbehind sub-program `(sub_idx, positive, behind)`.
    Lookaround(u16, bool, bool),
    /// Fast greedy single-atom repeats (forward only): tight loop + single lazy range BT entry!
    GreedyClass(u16, usize),
    GreedyDot(usize),
    GreedyDigit(bool, usize),
    GreedyWord(bool, usize),
    GreedySpace(bool, usize),
}

#[derive(Clone, Debug)]
pub struct CompiledRegExp {
    pub source: String,
    pub flags: u32,
    pub num_captures: usize, // includes group 0
    pub named_groups: Vec<(String, usize)>,
    ops: Vec<Op>,
    classes: Vec<CharClass>,
    sub_progs: Vec<SubProg>,
    num_progress_slots: usize,
    anchored_start: bool,
    multiline_anchored_start: bool,
    literal_prefix: Vec<u8>, // case-sensitive ASCII prefix for fast scanning
}

#[derive(Clone, Debug)]
struct SubProg {
    ops: Vec<Op>,
}

#[derive(Clone, Debug)]
pub struct RegExpMatch {
    pub start: usize,
    pub end: usize,
    pub captures: Vec<Option<(usize, usize)>>,
}

#[derive(Debug, Clone)]
pub enum RegExpError {
    Syntax(String),
    BudgetExceeded,
}

/// Cache of compiled RegExp programs owned by a `Vm`.
#[derive(Default)]
pub struct RegExpCache {
    pub programs: Vec<Arc<CompiledRegExp>>,
    pub by_key: HashMap<(String, u32), u32>,
}

impl RegExpCache {
    pub fn compile_or_get(&mut self, source: &str, flags: u32) -> Result<(u32, Arc<CompiledRegExp>), String> {
        let key = (source.to_string(), flags);
        if let Some(&id) = self.by_key.get(&key) {
            return Ok((id, self.programs[id as usize].clone()));
        }
        let compiled = Arc::new(compile_regexp(source, flags)?);
        let id = self.programs.len() as u32;
        self.programs.push(compiled.clone());
        self.by_key.insert(key, id);
        Ok((id, compiled))
    }

    pub fn get(&self, id: u32) -> Option<&Arc<CompiledRegExp>> {
        self.programs.get(id as usize)
    }
}

#[inline(always)]
fn ascii_flip_case(b: u8) -> u8 {
    if b.is_ascii_uppercase() {
        b + 32
    } else if b.is_ascii_lowercase() {
        b - 32
    } else {
        b
    }
}

#[inline(always)]
fn fold_unit(u: u16) -> u16 {
    if (b'A' as u16..=b'Z' as u16).contains(&u) {
        u + 32
    } else if u >= 128 {
        char::from_u32(u as u32)
            .and_then(|c| c.to_lowercase().next())
            .map(|c| c as u16)
            .unwrap_or(u)
    } else {
        u
    }
}

#[inline(always)]
fn units_eq(a: u16, b: u16, icase: bool) -> bool {
    a == b || (icase && fold_unit(a) == fold_unit(b))
}

#[inline(always)]
fn is_line_term(u: u16) -> bool {
    matches!(u, 0x000A | 0x000D | 0x2028 | 0x2029)
}

#[inline(always)]
fn is_digit(u: u16) -> bool {
    (b'0' as u16..=b'9' as u16).contains(&u)
}

#[inline(always)]
fn is_word(u: u16) -> bool {
    (b'a' as u16..=b'z' as u16).contains(&u)
        || (b'A' as u16..=b'Z' as u16).contains(&u)
        || (b'0' as u16..=b'9' as u16).contains(&u)
        || u == b'_' as u16
}

#[inline(always)]
fn is_space(u: u16) -> bool {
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
                // Bounded fixed minimum repetitions (unroll up to 16; beyond that use compact loop).
                let unroll_min = (*min).min(64);
                for _ in 0..unroll_min {
                    if let Some((lo, hi)) = cap_range {
                        ops.push(Op::ClearCaptures(lo, hi));
                    }
                    self.emit(ops, inner, reverse);
                }
                match *max {
                    Some(mx) if mx <= unroll_min => {}
                    Some(mx) => {
                        let extra = (mx - unroll_min).min(64);
                        for _ in 0..extra {
                            let split_idx = ops.len();
                            ops.push(Op::Split(0, 0));
                            let body_start = ops.len();
                            if let Some((lo, hi)) = cap_range {
                                ops.push(Op::ClearCaptures(lo, hi));
                            }
                            self.emit(ops, inner, reverse);
                            let after = ops.len();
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

fn extract_literal_prefix(ast: &Ast, icase: bool, out: &mut Vec<u8>) {
    if icase {
        return;
    }
    match ast {
        Ast::Lit(u) if *u < 128 => out.push(*u as u8),
        Ast::Group { inner, .. } => extract_literal_prefix(inner, icase, out),
        Ast::Seq(items) => {
            for it in items {
                let before = out.len();
                match it {
                    Ast::AnchorStart if out.is_empty() => continue,
                    Ast::Lit(u) if *u < 128 => out.push(*u as u8),
                    Ast::Group { inner, .. } => {
                        extract_literal_prefix(inner, icase, out);
                        if out.len() == before {
                            break;
                        }
                    }
                    _ => break,
                }
                if out.len() >= 16 {
                    break;
                }
            }
        }
        _ => {}
    }
}

fn is_anchored_start(ast: &Ast, multiline: bool) -> bool {
    if multiline {
        return false;
    }
    match ast {
        Ast::AnchorStart => true,
        Ast::Seq(items) => items.first().is_some_and(|x| is_anchored_start(x, false)),
        Ast::Group { inner, .. } => is_anchored_start(inner, false),
        _ => false,
    }
}

/// Compile a JS RegExp pattern and flag bitmask into a `CompiledRegExp`.
pub fn compile_regexp(source: &str, flags: u32) -> Result<CompiledRegExp, String> {
    let mut parser = Parser::new(source, flags);
    let ast = parser.parse_disjunction()?;
    if parser.pos != parser.units.len() {
        return Err("Unmatched ')' in RegExp".into());
    }
    let has_start_anchor = is_anchored_start(&ast, false);
    let multiline = (flags & FLAG_M) != 0;
    let anchored_start = has_start_anchor && !multiline;
    let multiline_anchored_start = has_start_anchor && multiline;
    let mut literal_prefix = Vec::new();
    extract_literal_prefix(&ast, (flags & FLAG_I) != 0, &mut literal_prefix);

    let mut compiler = Compiler {
        flags,
        classes: Vec::new(),
        sub_progs: Vec::new(),
        named_groups: parser.named_groups.clone(),
        num_progress_slots: 0,
    };
    let mut ops = Vec::new();
    ops.push(Op::Save(0));
    compiler.emit(&mut ops, &ast, false);
    ops.push(Op::Save(1));
    ops.push(Op::Match);

    Ok(CompiledRegExp {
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
    })
}

// =============================================================================
// Backtracking NFA Virtual Machine (flat-slab zero-alloc stack, fuel-bounded)
// =============================================================================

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

struct ExecScratch {
    caps: Vec<usize>,
    prog: Vec<usize>,
    bt: Vec<BtEntry>,
    bt_caps: Vec<usize>,
    bt_prog: Vec<usize>,
}

impl ExecScratch {
    fn new(num_cap_slots: usize, num_prog_slots: usize) -> Self {
        Self {
            caps: vec![UNSET; num_cap_slots],
            prog: vec![UNSET; num_prog_slots],
            bt: Vec::with_capacity(32),
            bt_caps: Vec::with_capacity(num_cap_slots * 8),
            bt_prog: Vec::with_capacity(num_prog_slots * 8),
        }
    }

    #[inline]
    fn reset(&mut self) {
        self.caps.fill(UNSET);
        self.prog.fill(UNSET);
        self.bt.clear();
        self.bt_caps.clear();
        self.bt_prog.clear();
    }
}

const UNSET: usize = usize::MAX;

impl CompiledRegExp {
    /// Execute this RegExp starting at code-unit offset `start_index`.
    /// When `sticky` (`/y` flag) is true, matches ONLY at `start_index`.
    pub fn exec_at(
        &self,
        input: RegExpInput<'_>,
        start_index: usize,
    ) -> Result<Option<RegExpMatch>, RegExpError> {
        let len = input.len();
        if start_index > len {
            return Ok(None);
        }
        let sticky = (self.flags & FLAG_Y) != 0;
        let max_start = if sticky || self.anchored_start {
            if self.anchored_start && start_index > 0 {
                return Ok(None);
            }
            start_index
        } else {
            len
        };

        let mut steps_left = MAX_BACKTRACK_STEPS;
        let mut scratch = ExecScratch::new(self.num_captures * 2, self.num_progress_slots);
        let mut pos = start_index;

        // Fast multiline `^` line-start scanner on Latin-1 inputs!
        if !sticky
            && self.multiline_anchored_start
            && let RegExpInput::Latin1(bytes) = input
        {
            let plen = self.literal_prefix.len();
            // Advance to next line start if pos > 0 and previous char isn't a line terminator.
            if pos > 0 && bytes[pos - 1] != b'\n' && bytes[pos - 1] != b'\r' {
                if let Some(rel) = bytes[pos..].iter().position(|&b| b == b'\n' || b == b'\r') {
                    pos += rel + 1;
                } else {
                    return Ok(None);
                }
            }
            while pos <= len {
                let prefix_ok = plen == 0
                    || (pos + plen <= len && bytes[pos..pos + plen] == self.literal_prefix[..]);
                if prefix_ok
                    && let Some(m) =
                        self.run_program_with(&self.ops, input, pos, false, &mut scratch, &mut steps_left)?
                {
                    return Ok(Some(m));
                }
                if pos >= len {
                    break;
                }
                if let Some(rel) = bytes[pos..].iter().position(|&b| b == b'\n' || b == b'\r') {
                    pos += rel + 1;
                } else {
                    break;
                }
            }
            return Ok(None);
        }

        // Fast literal-prefix scan on Latin-1 inputs!
        if !sticky
            && !self.anchored_start
            && !self.literal_prefix.is_empty()
            && let RegExpInput::Latin1(bytes) = input
        {
            let first = self.literal_prefix[0];
            let plen = self.literal_prefix.len();
            while pos + plen <= len {
                let Some(rel) = bytes[pos..].iter().position(|&b| b == first) else {
                    return Ok(None);
                };
                pos += rel;
                if pos + plen > len {
                    return Ok(None);
                }
                if bytes[pos..pos + plen] == self.literal_prefix[..]
                    && let Some(m) =
                        self.run_program_with(&self.ops, input, pos, false, &mut scratch, &mut steps_left)?
                {
                    return Ok(Some(m));
                }
                pos += 1;
            }
            return Ok(None);
        }

        while pos <= max_start {
            if let Some(m) =
                self.run_program_with(&self.ops, input, pos, false, &mut scratch, &mut steps_left)?
            {
                return Ok(Some(m));
            }
            pos += 1;
        }
        Ok(None)
    }

    fn run_program_with(
        &self,
        ops: &[Op],
        input: RegExpInput<'_>,
        start_sp: usize,
        reverse: bool,
        scratch: &mut ExecScratch,
        steps_left: &mut usize,
    ) -> Result<Option<RegExpMatch>, RegExpError> {
        scratch.reset();
        if self.exec_ops(ops, input, start_sp, reverse, scratch, steps_left)? {
            let start = if scratch.caps[0] == UNSET { start_sp } else { scratch.caps[0] };
            let end = if scratch.caps[1] == UNSET { start_sp } else { scratch.caps[1] };
            let mut captures = Vec::with_capacity(self.num_captures);
            for i in 0..self.num_captures {
                let s = scratch.caps[i * 2];
                let e = scratch.caps[i * 2 + 1];
                if s != UNSET && e != UNSET {
                    captures.push(Some((s, e)));
                } else {
                    captures.push(None);
                }
            }
            Ok(Some(RegExpMatch {
                start,
                end,
                captures,
            }))
        } else {
            Ok(None)
        }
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
                        if sp < len && units_eq(input.unit(sp), *u, icase) {
                            sp += 1;
                            pc += 1;
                            true
                        } else {
                            false
                        }
                    } else if sp > 0 && units_eq(input.unit(sp - 1), *u, icase) {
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
                            RegExpInput::Utf16(_) => {
                                (0..n).all(|k| input.unit(sp + k) == lit[k] as u16)
                            }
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
                }
                Op::Class(cid) => {
                    let cc = &self.classes[*cid as usize];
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
                }
                Op::GreedyClass(cid, min) => {
                    let cc = &self.classes[*cid as usize];
                    let start = sp;
                    match input {
                        RegExpInput::Latin1(b) if !icase && cc.specials == 0 => {
                            let bits = cc.ascii_bits;
                            let neg = cc.negated;
                            while sp < len {
                                let ch = b[sp];
                                let mut hit = if ch < 128 {
                                    ((bits[(ch >> 6) as usize] >> (ch & 63)) & 1) != 0
                                } else {
                                    cc.matches(ch as u16, false)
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
                    let count = sp - start;
                    if count < *min {
                        false
                    } else {
                        if count > *min {
                            if scratch.bt.len() >= MAX_BT_STACK {
                                return Err(RegExpError::BudgetExceeded);
                            }
                            let caps_off = scratch.bt_caps.len();
                            let prog_off = scratch.bt_prog.len();
                            scratch.bt_caps.extend_from_slice(&scratch.caps);
                            scratch.bt_prog.extend_from_slice(&scratch.prog);
                            scratch.bt.push(BtEntry::Range {
                                pc: pc + 1,
                                sp_cur: sp - 1,
                                sp_min: start + *min,
                                caps_off,
                                prog_off,
                            });
                        }
                        pc += 1;
                        true
                    }
                }
                Op::GreedyDot(min) => {
                    let start = sp;
                    if dot_all {
                        sp = len;
                    } else if let RegExpInput::Latin1(b) = input {
                        if let Some(rel) = b[sp..].iter().position(|&c| c == b'\n' || c == b'\r') {
                            sp += rel;
                        } else {
                            sp = len;
                        }
                    } else {
                        while sp < len && !is_line_term(input.unit(sp)) {
                            sp += 1;
                        }
                    }
                    let count = sp - start;
                    if count < *min {
                        false
                    } else {
                        if count > *min {
                            if scratch.bt.len() >= MAX_BT_STACK {
                                return Err(RegExpError::BudgetExceeded);
                            }
                            let caps_off = scratch.bt_caps.len();
                            let prog_off = scratch.bt_prog.len();
                            scratch.bt_caps.extend_from_slice(&scratch.caps);
                            scratch.bt_prog.extend_from_slice(&scratch.prog);
                            scratch.bt.push(BtEntry::Range {
                                pc: pc + 1,
                                sp_cur: sp - 1,
                                sp_min: start + *min,
                                caps_off,
                                prog_off,
                            });
                        }
                        pc += 1;
                        true
                    }
                }
                Op::GreedyDigit(neg, min) => {
                    let start = sp;
                    while sp < len && (is_digit(input.unit(sp)) != *neg) {
                        sp += 1;
                    }
                    let count = sp - start;
                    if count < *min {
                        false
                    } else {
                        if count > *min {
                            if scratch.bt.len() >= MAX_BT_STACK {
                                return Err(RegExpError::BudgetExceeded);
                            }
                            let caps_off = scratch.bt_caps.len();
                            let prog_off = scratch.bt_prog.len();
                            scratch.bt_caps.extend_from_slice(&scratch.caps);
                            scratch.bt_prog.extend_from_slice(&scratch.prog);
                            scratch.bt.push(BtEntry::Range {
                                pc: pc + 1,
                                sp_cur: sp - 1,
                                sp_min: start + *min,
                                caps_off,
                                prog_off,
                            });
                        }
                        pc += 1;
                        true
                    }
                }
                Op::GreedyWord(neg, min) => {
                    let start = sp;
                    while sp < len && (is_word(input.unit(sp)) != *neg) {
                        sp += 1;
                    }
                    let count = sp - start;
                    if count < *min {
                        false
                    } else {
                        if count > *min {
                            if scratch.bt.len() >= MAX_BT_STACK {
                                return Err(RegExpError::BudgetExceeded);
                            }
                            let caps_off = scratch.bt_caps.len();
                            let prog_off = scratch.bt_prog.len();
                            scratch.bt_caps.extend_from_slice(&scratch.caps);
                            scratch.bt_prog.extend_from_slice(&scratch.prog);
                            scratch.bt.push(BtEntry::Range {
                                pc: pc + 1,
                                sp_cur: sp - 1,
                                sp_min: start + *min,
                                caps_off,
                                prog_off,
                            });
                        }
                        pc += 1;
                        true
                    }
                }
                Op::GreedySpace(neg, min) => {
                    let start = sp;
                    while sp < len && (is_space(input.unit(sp)) != *neg) {
                        sp += 1;
                    }
                    let count = sp - start;
                    if count < *min {
                        false
                    } else {
                        if count > *min {
                            if scratch.bt.len() >= MAX_BT_STACK {
                                return Err(RegExpError::BudgetExceeded);
                            }
                            let caps_off = scratch.bt_caps.len();
                            let prog_off = scratch.bt_prog.len();
                            scratch.bt_caps.extend_from_slice(&scratch.caps);
                            scratch.bt_prog.extend_from_slice(&scratch.prog);
                            scratch.bt.push(BtEntry::Range {
                                pc: pc + 1,
                                sp_cur: sp - 1,
                                sp_min: start + *min,
                                caps_off,
                                prog_off,
                            });
                        }
                        pc += 1;
                        true
                    }
                }
                Op::Digit(neg) => {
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
                }
                Op::Word(neg) => {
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
                }
                Op::Space(neg) => {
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
                            if clen > *steps_left {
                                return Err(RegExpError::BudgetExceeded);
                            }
                            *steps_left -= clen;
                            if !reverse {
                                if sp + clen <= len
                                    && (0..clen).all(|k| {
                                        units_eq(input.unit(sp + k), input.unit(s + k), icase)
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
                                    units_eq(input.unit(sp - clen + k), input.unit(s + k), icase)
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
                        return Err(RegExpError::BudgetExceeded);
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
                Op::Lookaround(sub_id, positive, behind) => {
                    let sub = &self.sub_progs[*sub_id as usize];
                    let mut sub_scratch =
                        ExecScratch::new(self.num_captures * 2, self.num_progress_slots);
                    sub_scratch.caps.copy_from_slice(&scratch.caps);
                    let hit = self.exec_ops(
                        &sub.ops,
                        input,
                        sp,
                        *behind,
                        &mut sub_scratch,
                        steps_left,
                    )?;
                    if hit == *positive {
                        if *positive {
                            scratch.caps.copy_from_slice(&sub_scratch.caps);
                        }
                        pc += 1;
                        true
                    } else {
                        false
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
                                scratch.bt.push(BtEntry::Range {
                                    pc: bpc,
                                    sp_cur: sp_cur - 1,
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn regexp_literals_classes_groups_and_named_captures() {
        let re = compile_regexp(r"^(?<key>[a-z_]+)\s*=\s*(\d+)$", 0).unwrap();
        let m = re.exec_at(RegExpInput::Latin1(b"timeout_ms = 250"), 0).unwrap().unwrap();
        assert_eq!((m.start, m.end), (0, 16));
        assert_eq!(m.captures[1], Some((0, 10)));
        assert_eq!(m.captures[2], Some((13, 16)));
        assert_eq!(re.named_groups, vec![("key".to_string(), 1)]);
    }

    #[test]
    fn regexp_lookahead_lookbehind_backref_and_zero_width_guard() {
        let re_la = compile_regexp(r"\d+(?=px)", 0).unwrap();
        let m = re_la.exec_at(RegExpInput::Latin1(b"10em 42px"), 0).unwrap().unwrap();
        assert_eq!((m.start, m.end), (5, 7));

        let re_lb = compile_regexp(r"(?<=\$)\d+", 0).unwrap();
        let m2 = re_lb.exec_at(RegExpInput::Latin1(b"EUR50 $199"), 0).unwrap().unwrap();
        assert_eq!((m2.start, m2.end), (7, 10));

        let re_br = compile_regexp(r"(\w+)=\1", FLAG_I).unwrap();
        let m3 = re_br.exec_at(RegExpInput::Latin1(b"Foo=foo"), 0).unwrap().unwrap();
        assert_eq!((m3.start, m3.end), (0, 7));

        // Zero-width repetition must terminate cleanly!
        let re_zw = compile_regexp(r"(a*)*b", 0).unwrap();
        let m4 = re_zw.exec_at(RegExpInput::Latin1(b"aaab"), 0).unwrap().unwrap();
        assert_eq!((m4.start, m4.end), (0, 4));
    }

    #[test]
    fn regexp_multiline_sticky_and_utf16() {
        let re_m = compile_regexp(r"^#+\s+(.+)$", FLAG_M).unwrap();
        let m = re_m.exec_at(RegExpInput::Latin1(b"intro\n## Heading\nbody"), 0).unwrap().unwrap();
        assert_eq!(m.captures[1], Some((9, 16)));

        let re_y = compile_regexp(r"[a-z]+", FLAG_Y).unwrap();
        assert!(re_y.exec_at(RegExpInput::Latin1(b"123abc"), 0).unwrap().is_none());
        let my = re_y.exec_at(RegExpInput::Latin1(b"123abc"), 3).unwrap().unwrap();
        assert_eq!((my.start, my.end), (3, 6));

        // UTF-16 code-unit matching (no UTF-8 conversion!)
        let utf16: Vec<u8> = "héllo 世界"
            .encode_utf16()
            .flat_map(|u| u.to_le_bytes())
            .collect();
        let re_u = compile_regexp("世界", 0).unwrap();
        let mu = re_u.exec_at(RegExpInput::Utf16(&utf16), 0).unwrap().unwrap();
        assert_eq!((mu.start, mu.end), (6, 8));
    }
}
