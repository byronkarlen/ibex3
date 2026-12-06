//! Recursive-descent ES2024 RegExp parser and AST.

use crate::regexp::{CharClass, FLAG_I, FLAG_U, MAX_CAPTURES};
use crate::regexp_unicode::UnicodeProperty;

#[derive(Clone, Debug)]
pub(crate) enum Ast {
    Empty,
    Seq(Vec<Ast>),
    Alt(Vec<Ast>),
    Lit(u16),
    Dot,
    Class(CharClass),
    Digit(bool),
    Word(bool),
    Space(bool),
    AnchorStart,
    AnchorEnd,
    WordBoundary(bool),
    Backref(usize),
    NamedBackref(String),
    Group {
        index: Option<usize>,
        inner: Box<Ast>,
    },
    Repeat {
        inner: Box<Ast>,
        min: usize,
        max: Option<usize>,
        greedy: bool,
    },
    Lookaround {
        inner: Box<Ast>,
        positive: bool,
        behind: bool,
    },
}

pub(crate) struct Parser {
    pub(crate) units: Vec<u16>,
    pub(crate) pos: usize,
    flags: u32,
    pub(crate) num_captures: usize, // starts at 1 (group 0 is whole match)
    pub(crate) named_groups: Vec<(String, usize)>,
}

impl Parser {
    pub(crate) fn new(source: &str, flags: u32) -> Self {
        Self {
            units: source.encode_utf16().collect(),
            pos: 0,
            flags,
            num_captures: 1,
            named_groups: Vec::new(),
        }
    }

    fn peek(&self) -> Option<u16> {
        self.units.get(self.pos).copied()
    }

    fn bump(&mut self) -> Option<u16> {
        let u = self.units.get(self.pos).copied()?;
        self.pos += 1;
        Some(u)
    }

    fn icase(&self) -> bool {
        (self.flags & FLAG_I) != 0
    }

    fn unicode(&self) -> bool {
        (self.flags & FLAG_U) != 0
    }

    fn parse_unicode_property(&mut self, negated: bool) -> Result<(UnicodeProperty, bool), String> {
        if !self.unicode() {
            return Err("Unicode property escapes require the 'u' flag in RegExp".into());
        }
        if self.bump() != Some(b'{' as u16) {
            return Err("Invalid Unicode property escape in RegExp: expected '{'".into());
        }
        let mut spec = String::new();
        while let Some(u) = self.bump() {
            if u == b'}' as u16 {
                if spec.is_empty() {
                    return Err("Empty Unicode property escape in RegExp".into());
                }
                let prop = UnicodeProperty::parse(&spec)?;
                return Ok((prop, negated));
            }
            if u > 0x7F {
                return Err("Invalid character in Unicode property escape".into());
            }
            spec.push(u as u8 as char);
        }
        Err("Unterminated Unicode property escape in RegExp".into())
    }

    pub(crate) fn parse_disjunction(&mut self) -> Result<Ast, String> {
        let mut alts = vec![self.parse_alternative()?];
        while self.peek() == Some(b'|' as u16) {
            self.pos += 1;
            alts.push(self.parse_alternative()?);
        }
        if alts.len() == 1 {
            Ok(alts.pop().unwrap())
        } else {
            Ok(Ast::Alt(alts))
        }
    }

    fn parse_alternative(&mut self) -> Result<Ast, String> {
        let mut seq = Vec::new();
        while let Some(u) = self.peek() {
            if u == b'|' as u16 || u == b')' as u16 {
                break;
            }
            let atom = self.parse_term()?;
            seq.push(atom);
        }
        match seq.len() {
            0 => Ok(Ast::Empty),
            1 => Ok(seq.pop().unwrap()),
            _ => Ok(Ast::Seq(seq)),
        }
    }

    fn parse_term(&mut self) -> Result<Ast, String> {
        let atom = match self.peek().unwrap() {
            0x5E => {
                self.pos += 1;
                return Ok(Ast::AnchorStart);
            }
            0x24 => {
                self.pos += 1;
                return Ok(Ast::AnchorEnd);
            }
            0x2E => {
                self.pos += 1;
                Ast::Dot
            }
            0x28 => self.parse_group()?,
            0x5B => self.parse_class()?,
            0x5C => self.parse_escape(false)?,
            0x2A | 0x2B | 0x3F => {
                return Err("Nothing to repeat in RegExp".into());
            }
            0x7B => {
                if self.try_parse_quantifier()?.is_some() {
                    return Err("Nothing to repeat in RegExp".into());
                }
                if self.unicode() {
                    return Err("Lone quantifier bracket in Unicode RegExp".into());
                }
                Ast::Lit(self.bump().unwrap())
            }
            0x5D | 0x7D if self.unicode() => {
                return Err("Lone bracket in Unicode RegExp".into());
            }
            _ => {
                let u = self.bump().unwrap();
                if self.unicode()
                    && (0xD800..=0xDBFF).contains(&u)
                    && let Some(lo) = self.peek().filter(|&x| (0xDC00..=0xDFFF).contains(&x))
                {
                    self.pos += 1;
                    let cp = 0x10000 + (((u as u32 - 0xD800) << 10) | (lo as u32 - 0xDC00));
                    let mut cc = CharClass::new(false);
                    cc.add_cp(cp, self.icase());
                    Ast::Class(cc)
                } else {
                    Ast::Lit(u)
                }
            }
        };
        if matches!(atom, Ast::WordBoundary(_) | Ast::Lookaround { behind: true, .. })
            || (self.unicode() && matches!(atom, Ast::Lookaround { .. }))
        {
            return Ok(atom);
        }
        if let Some((min, max, greedy)) = self.try_parse_quantifier()? {
            Ok(Ast::Repeat {
                inner: Box::new(atom),
                min,
                max,
                greedy,
            })
        } else {
            Ok(atom)
        }
    }

    fn parse_group(&mut self) -> Result<Ast, String> {
        self.pos += 1; // '('
        if self.peek() == Some(b'?' as u16) {
            self.pos += 1;
            match self.peek() {
                Some(c) if c == b':' as u16 => {
                    self.pos += 1;
                    let inner = self.parse_disjunction()?;
                    self.expect(b')')?;
                    return Ok(Ast::Group {
                        index: None,
                        inner: Box::new(inner),
                    });
                }
                Some(c) if c == b'=' as u16 || c == b'!' as u16 => {
                    let positive = c == b'=' as u16;
                    self.pos += 1;
                    let inner = self.parse_disjunction()?;
                    self.expect(b')')?;
                    return Ok(Ast::Lookaround {
                        inner: Box::new(inner),
                        positive,
                        behind: false,
                    });
                }
                Some(c) if c == b'<' as u16 => {
                    self.pos += 1;
                    match self.peek() {
                        Some(c2) if c2 == b'=' as u16 || c2 == b'!' as u16 => {
                            let positive = c2 == b'=' as u16;
                            self.pos += 1;
                            let inner = self.parse_disjunction()?;
                            self.expect(b')')?;
                            return Ok(Ast::Lookaround {
                                inner: Box::new(inner),
                                positive,
                                behind: true,
                            });
                        }
                        _ => {
                            let name = self.parse_group_name()?;
                            if self.num_captures >= MAX_CAPTURES {
                                return Err("Too many RegExp capture groups".into());
                            }
                            let idx = self.num_captures;
                            self.num_captures += 1;
                            self.named_groups.push((name, idx));
                            let inner = self.parse_disjunction()?;
                            self.expect(b')')?;
                            return Ok(Ast::Group {
                                index: Some(idx),
                                inner: Box::new(inner),
                            });
                        }
                    }
                }
                _ => return Err("Invalid RegExp group specifier".into()),
            }
        }
        if self.num_captures >= MAX_CAPTURES {
            return Err("Too many RegExp capture groups".into());
        }
        let idx = self.num_captures;
        self.num_captures += 1;
        let inner = self.parse_disjunction()?;
        self.expect(b')')?;
        Ok(Ast::Group {
            index: Some(idx),
            inner: Box::new(inner),
        })
    }

    fn parse_group_name(&mut self) -> Result<String, String> {
        let mut units = Vec::new();
        while let Some(u) = self.bump() {
            if u == b'>' as u16 {
                if units.is_empty() {
                    return Err("Empty RegExp group name".into());
                }
                return String::from_utf16(&units)
                    .map_err(|_| "Invalid surrogate in RegExp group name".into());
            }
            if u == b'\\' as u16 && self.peek() == Some(b'u' as u16) {
                self.pos += 1;
                let cp = self.decode_char_escape(b'u' as u16, false)?;
                if let Some(ch) = char::from_u32(cp) {
                    let mut buf = [0u16; 2];
                    units.extend_from_slice(ch.encode_utf16(&mut buf));
                } else {
                    return Err("Invalid Unicode escape in RegExp group name".into());
                }
            } else {
                units.push(u);
            }
        }
        Err("Unterminated RegExp group name".into())
    }

    fn expect(&mut self, ch: u8) -> Result<(), String> {
        if self.bump() == Some(ch as u16) {
            Ok(())
        } else {
            Err(format!("Expected '{}' in RegExp", ch as char))
        }
    }

    fn parse_class(&mut self) -> Result<Ast, String> {
        self.pos += 1; // '['
        let negated = if self.peek() == Some(b'^' as u16) {
            self.pos += 1;
            true
        } else {
            false
        };
        let icase = self.icase();
        let unicode = self.unicode();
        let mut cc = CharClass::new(negated);
        let mut pending: Option<u32> = None;
        let mut pending_class_escape = false;

        while let Some(u) = self.peek() {
            if u == b']' as u16 {
                self.pos += 1;
                if let Some(p) = pending {
                    cc.add_cp(p, icase);
                }
                return Ok(Ast::Class(cc));
            }
            if u == b'-' as u16
                && self.units.get(self.pos + 1).copied() != Some(b']' as u16)
            {
                if pending_class_escape {
                    if unicode {
                        return Err("Invalid character class range in RegExp".into());
                    }
                    self.pos += 1; // literal '-' in non-unicode mode
                    cc.add_unit(b'-' as u16, icase);
                    pending_class_escape = false;
                    continue;
                }
                if let Some(lo) = pending.take() {
                    self.pos += 1; // '-'
                    if let Some(hi) = self.parse_class_atom(&mut cc, icase)? {
                        if lo > hi {
                            return Err("Range out of order in RegExp character class".into());
                        }
                        cc.add_cp_range(lo, hi, icase);
                    } else {
                        if unicode {
                            return Err("Invalid character class range in RegExp".into());
                        }
                        cc.add_cp(lo, icase);
                        cc.add_unit(b'-' as u16, icase);
                    }
                    pending_class_escape = false;
                    continue;
                }
            }
            if let Some(p) = pending.take() {
                cc.add_cp(p, icase);
            }
            pending = self.parse_class_atom(&mut cc, icase)?;
            pending_class_escape = pending.is_none();
        }
        Err("Unterminated RegExp character class".into())
    }

    fn parse_class_atom(&mut self, cc: &mut CharClass, _icase: bool) -> Result<Option<u32>, String> {
        let u = self.bump().ok_or_else(|| "Unexpected end of character class".to_string())?;
        if u != b'\\' as u16 {
            if self.unicode() && (0xD800..=0xDBFF).contains(&u)
                && let Some(lo) = self.peek().filter(|&x| (0xDC00..=0xDFFF).contains(&x))
            {
                self.pos += 1;
                let cp = 0x10000 + (((u as u32 - 0xD800) << 10) | (lo as u32 - 0xDC00));
                return Ok(Some(cp));
            }
            return Ok(Some(u as u32));
        }
        let esc = self.bump().ok_or_else(|| "Trailing backslash in RegExp".to_string())?;
        match esc {
            c if c == b'd' as u16 => {
                cc.specials |= 1;
                Ok(None)
            }
            c if c == b'D' as u16 => {
                cc.specials |= 2;
                Ok(None)
            }
            c if c == b'w' as u16 => {
                cc.specials |= 4;
                Ok(None)
            }
            c if c == b'W' as u16 => {
                cc.specials |= 8;
                Ok(None)
            }
            c if c == b's' as u16 => {
                cc.specials |= 16;
                Ok(None)
            }
            c if c == b'S' as u16 => {
                cc.specials |= 32;
                Ok(None)
            }
            c if c == b'p' as u16 || c == b'P' as u16 => {
                if self.unicode() || self.peek() == Some(b'{' as u16) {
                    let (prop, neg) = self.parse_unicode_property(c == b'P' as u16)?;
                    cc.unicode_props.push((prop, neg));
                    Ok(None)
                } else {
                    Ok(Some(c as u32))
                }
            }
            c if c == b'b' as u16 => Ok(Some(0x0008)),
            _ => Ok(Some(self.decode_char_escape(esc, true)?)),
        }
    }

    fn parse_escape(&mut self, _in_class: bool) -> Result<Ast, String> {
        self.pos += 1; // '\\'
        let esc = self.bump().ok_or_else(|| "Trailing backslash in RegExp".to_string())?;
        match esc {
            c if c == b'd' as u16 => Ok(Ast::Digit(false)),
            c if c == b'D' as u16 => Ok(Ast::Digit(true)),
            c if c == b'w' as u16 => Ok(Ast::Word(false)),
            c if c == b'W' as u16 => Ok(Ast::Word(true)),
            c if c == b's' as u16 => Ok(Ast::Space(false)),
            c if c == b'S' as u16 => Ok(Ast::Space(true)),
            c if c == b'b' as u16 => Ok(Ast::WordBoundary(false)),
            c if c == b'B' as u16 => Ok(Ast::WordBoundary(true)),
            c if c == b'p' as u16 || c == b'P' as u16 => {
                if self.unicode() || self.peek() == Some(b'{' as u16) {
                    let (prop, neg) = self.parse_unicode_property(c == b'P' as u16)?;
                    let mut cc = CharClass::new(false);
                    cc.unicode_props.push((prop, neg));
                    Ok(Ast::Class(cc))
                } else {
                    Ok(Ast::Lit(c))
                }
            }
            c if c == b'k' as u16 && self.peek() == Some(b'<' as u16) => {
                self.pos += 1;
                let name = self.parse_group_name()?;
                Ok(Ast::NamedBackref(name))
            }
            c if (b'1' as u16..=b'9' as u16).contains(&c) => {
                let mut n = (c - b'0' as u16) as usize;
                while let Some(d) = self.peek() {
                    if (b'0' as u16..=b'9' as u16).contains(&d) {
                        self.pos += 1;
                        n = n.saturating_mul(10).saturating_add((d - b'0' as u16) as usize);
                    } else {
                        break;
                    }
                }
                Ok(Ast::Backref(n))
            }
            _ => {
                let cp = self.decode_char_escape(esc, false)?;
                if cp <= 0xFFFF {
                    Ok(Ast::Lit(cp as u16))
                } else {
                    let mut cc = CharClass::new(false);
                    cc.add_cp(cp, self.icase());
                    Ok(Ast::Class(cc))
                }
            }
        }
    }

    fn decode_char_escape(&mut self, esc: u16, in_class: bool) -> Result<u32, String> {
        match esc {
            c if c == b'n' as u16 => Ok(0x000A),
            c if c == b'r' as u16 => Ok(0x000D),
            c if c == b't' as u16 => Ok(0x0009),
            c if c == b'f' as u16 => Ok(0x000C),
            c if c == b'v' as u16 => Ok(0x000B),
            c if c == b'0' as u16 => {
                if self.unicode()
                    && self.peek().is_some_and(|d| (b'0' as u16..=b'9' as u16).contains(&d))
                {
                    return Err("Invalid octal escape in Unicode RegExp".into());
                }
                Ok(0x0000)
            }
            c if c == b'c' as u16 => {
                if let Some(ch) = self.peek()
                    && ((b'a' as u16..=b'z' as u16).contains(&ch)
                        || (b'A' as u16..=b'Z' as u16).contains(&ch))
                {
                    self.pos += 1;
                    Ok((ch % 32) as u32)
                } else if self.unicode() {
                    Err("Invalid control escape in Unicode RegExp".into())
                } else {
                    Ok(b'c' as u32)
                }
            }
            c if c == b'x' as u16 => {
                if let Some(v) = self.read_hex(2) {
                    Ok(v)
                } else if self.unicode() {
                    Err("Invalid hex escape in Unicode RegExp".into())
                } else {
                    Ok(b'x' as u32)
                }
            }
            c if c == b'u' as u16 => {
                if self.peek() == Some(b'{' as u16) {
                    let save = self.pos;
                    self.pos += 1;
                    let mut v = 0u32;
                    let mut count = 0;
                    while let Some(d) = self.peek().and_then(hex_digit) {
                        self.pos += 1;
                        v = (v << 4) | d;
                        count += 1;
                        if v > 0x10FFFF {
                            break;
                        }
                    }
                    if count > 0 && self.peek() == Some(b'}' as u16) && v <= 0x10FFFF {
                        self.pos += 1;
                        return Ok(v);
                    }
                    if self.unicode() {
                        return Err("Invalid Unicode escape in RegExp".into());
                    }
                    self.pos = save;
                }
                if let Some(v) = self.read_hex(4) {
                    // ES2024 §22.2.1 RegExpUnicodeEscapeSequence :: u LeadSurrogate \u TrailSurrogate
                    if self.unicode()
                        && (0xD800..=0xDBFF).contains(&v)
                        && self.pos + 6 <= self.units.len()
                        && self.units[self.pos] == b'\\' as u16
                        && self.units[self.pos + 1] == b'u' as u16
                    {
                        let save = self.pos;
                        self.pos += 2;
                        if let Some(lo) = self.read_hex(4)
                            && (0xDC00..=0xDFFF).contains(&lo)
                        {
                            return Ok(0x10000 + (((v - 0xD800) << 10) | (lo - 0xDC00)));
                        }
                        self.pos = save;
                    }
                    Ok(v)
                } else if self.unicode() {
                    Err("Invalid Unicode escape in RegExp".into())
                } else {
                    Ok(b'u' as u32)
                }
            }
            other => {
                if self.unicode()
                    && !is_unicode_syntax_char(other)
                    && !(in_class && other == b'-' as u16)
                {
                    return Err("Invalid escape in Unicode RegExp".into());
                }
                Ok(other as u32)
            }
        }
    }

    fn read_hex(&mut self, n: usize) -> Option<u32> {
        if self.pos + n > self.units.len() {
            return None;
        }
        let mut v = 0u32;
        for i in 0..n {
            let d = hex_digit(self.units[self.pos + i])?;
            v = (v << 4) | d;
        }
        self.pos += n;
        Some(v)
    }

    fn try_parse_quantifier(&mut self) -> Result<Option<(usize, Option<usize>, bool)>, String> {
        let Some(next) = self.peek() else {
            return Ok(None);
        };
        let (min, max) = match next {
            c if c == b'*' as u16 => {
                self.pos += 1;
                (0, None)
            }
            c if c == b'+' as u16 => {
                self.pos += 1;
                (1, None)
            }
            c if c == b'?' as u16 => {
                self.pos += 1;
                (0, Some(1))
            }
            c if c == b'{' as u16 => {
                let save = self.pos;
                self.pos += 1;
                let min = match self.read_dec() {
                    Some(v) => v,
                    None => {
                        self.pos = save;
                        return if self.unicode() {
                            Err("Incomplete quantifier in Unicode RegExp".into())
                        } else {
                            Ok(None)
                        };
                    }
                };
                let max = if self.peek() == Some(b',' as u16) {
                    self.pos += 1;
                    if self.peek() == Some(b'}' as u16) {
                        None
                    } else {
                        match self.read_dec() {
                            Some(v) => Some(v),
                            None => {
                                self.pos = save;
                                return if self.unicode() {
                                    Err("Incomplete quantifier in Unicode RegExp".into())
                                } else {
                                    Ok(None)
                                };
                            }
                        }
                    }
                } else {
                    Some(min)
                };
                if self.peek() != Some(b'}' as u16) {
                    self.pos = save;
                    return if self.unicode() {
                        Err("Incomplete quantifier in Unicode RegExp".into())
                    } else {
                        Ok(None)
                    };
                }
                self.pos += 1;
                if let Some(mx) = max
                    && mx < min
                {
                    return Err("Numbers out of order in {} quantifier".into());
                }
                (min, max)
            }
            _ => return Ok(None),
        };
        let greedy = if self.peek() == Some(b'?' as u16) {
            self.pos += 1;
            false
        } else {
            true
        };
        Ok(Some((min, max, greedy)))
    }

    fn read_dec(&mut self) -> Option<usize> {
        let start = self.pos;
        let mut v = 0usize;
        while let Some(u) = self.peek() {
            if (b'0' as u16..=b'9' as u16).contains(&u) {
                self.pos += 1;
                v = v.saturating_mul(10).saturating_add((u - b'0' as u16) as usize);
            } else {
                break;
            }
        }
        if self.pos == start { None } else { Some(v) }
    }
}

#[inline]
fn is_unicode_syntax_char(u: u16) -> bool {
    matches!(
        u,
        0x5E | 0x24 | 0x5C | 0x2E | 0x2A | 0x2B | 0x3F | 0x28 | 0x29 | 0x5B | 0x5D | 0x7B | 0x7D | 0x7C | 0x2F
    )
}

#[inline]
fn hex_digit(u: u16) -> Option<u32> {
    match u {
        c if (b'0' as u16..=b'9' as u16).contains(&c) => Some((c - b'0' as u16) as u32),
        c if (b'a' as u16..=b'f' as u16).contains(&c) => Some((c - b'a' as u16 + 10) as u32),
        c if (b'A' as u16..=b'F' as u16).contains(&c) => Some((c - b'A' as u16 + 10) as u32),
        _ => None,
    }
}
