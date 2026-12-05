//! ES2024 compile-time RegExp literal early-error validation.
//!
//! Validates flags, quantifiers (including lookbehind quantifiers and out-of-order `{m,n}`),
//! capturing group names (duplicates & ES2024 `RegExpIdentifierStart`/`Part`), `\k<name>`
//! references, `\p{...}`/`\P{...}` Unicode property escapes, `/u` identity/octal/decimal
//! escapes, and character class ranges.

use std::collections::HashSet;

use crate::{CompileError, Result};

pub(crate) fn validate_regexp_literal(pattern: &str, flags: &str) -> Result<()> {
    let mut seen_flags = 0u16;
    for b in flags.bytes() {
        let bit = match b {
            b'd' => 1,
            b'g' => 2,
            b'i' => 4,
            b'm' => 8,
            b's' => 16,
            b'u' => 32,
            b'v' => 64,
            b'y' => 128,
            _ => {
                return Err(CompileError::new(format!(
                    "Invalid RegExp flag '{}'",
                    b as char
                )));
            }
        };
        if (seen_flags & bit) != 0 {
            return Err(CompileError::new(format!(
                "Duplicate RegExp flag '{}'",
                b as char
            )));
        }
        seen_flags |= bit;
    }
    if (seen_flags & 32) != 0 && (seen_flags & 64) != 0 {
        return Err(CompileError::new(
            "Invalid RegExp flags: cannot combine 'u' and 'v'",
        ));
    }
    let unicode = (seen_flags & (32 | 64)) != 0;
    let v_mode = (seen_flags & 64) != 0;
    let mut v = Validator::new(pattern, unicode, v_mode);
    v.parse_disjunction(false)?;
    if v.pos != v.bytes.len() {
        return Err(CompileError::new("Unexpected token in RegExp literal"));
    }
    if unicode {
        for r in &v.decimal_refs {
            if *r > v.num_captures {
                return Err(CompileError::new("Invalid decimal escape in RegExp literal"));
            }
        }
    }
    if unicode || !v.group_names.is_empty() {
        for name in &v.named_refs {
            if !v.group_names.contains(name) {
                return Err(CompileError::new(format!(
                    "Unknown named capture reference `\\k<{name}>`"
                )));
            }
        }
    }
    Ok(())
}

struct Validator<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    unicode: bool,
    v_mode: bool,
    num_captures: u32,
    group_names: HashSet<String>,
    decimal_refs: Vec<u32>,
    named_refs: Vec<String>,
}

impl<'a> Validator<'a> {
    fn new(src: &'a str, unicode: bool, v_mode: bool) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            pos: 0,
            unicode,
            v_mode,
            num_captures: 0,
            group_names: HashSet::new(),
            decimal_refs: Vec::new(),
            named_refs: Vec::new(),
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_disjunction(&mut self, in_group: bool) -> Result<()> {
        loop {
            self.parse_alternative(in_group)?;
            if self.peek() == Some(b'|') {
                self.pos += 1;
            } else {
                break;
            }
        }
        Ok(())
    }

    fn parse_alternative(&mut self, in_group: bool) -> Result<()> {
        while let Some(b) = self.peek() {
            if b == b'|' {
                break;
            }
            if b == b')' {
                if in_group {
                    break;
                }
                return Err(CompileError::new("Unmatched ')' in RegExp literal"));
            }
            let quantifiable = self.parse_term()?;
            if self.try_parse_quantifier(quantifiable)? {
                // Quantifier consumed; a second consecutive quantifier is invalid.
                if matches!(self.peek(), Some(b'*' | b'+' | b'?')) {
                    return Err(CompileError::new("Nothing to repeat in RegExp literal"));
                }
                if self.peek() == Some(b'{') && self.looks_like_quantifier() {
                    return Err(CompileError::new("Nothing to repeat in RegExp literal"));
                }
            }
        }
        Ok(())
    }

    /// Returns whether the parsed term may be followed by a quantifier.
    fn parse_term(&mut self) -> Result<bool> {
        let b = self.peek().unwrap();
        match b {
            b'^' | b'$' => {
                self.pos += 1;
                Ok(false)
            }
            b'.' => {
                self.pos += 1;
                Ok(true)
            }
            b'*' | b'+' | b'?' => Err(CompileError::new("Nothing to repeat in RegExp literal")),
            b'{' => {
                if self.try_parse_braced_quantifier_head()?.is_some() {
                    return Err(CompileError::new("Nothing to repeat in RegExp literal"));
                }
                if self.unicode {
                    return Err(CompileError::new("Lone '{' in Unicode RegExp literal"));
                }
                self.pos += 1;
                Ok(true)
            }
            b'}' | b']' => {
                if self.unicode {
                    return Err(CompileError::new("Lone bracket in Unicode RegExp literal"));
                }
                self.pos += 1;
                Ok(true)
            }
            b'[' => {
                self.parse_char_class()?;
                Ok(true)
            }
            b'(' => self.parse_group(),
            b'\\' => self.parse_escape(),
            _ => {
                let ch_len = self.src[self.pos..].chars().next().map_or(1, char::len_utf8);
                self.pos += ch_len;
                Ok(true)
            }
        }
    }

    fn parse_group(&mut self) -> Result<bool> {
        self.pos += 1; // '('
        let mut quantifiable = true;
        if self.peek() == Some(b'?') {
            self.pos += 1;
            match self.peek() {
                Some(b':') => {
                    self.pos += 1;
                }
                Some(b'=' | b'!') => {
                    self.pos += 1;
                    // Lookahead assertion: never quantifiable in /u; Annex B allows in non-/u.
                    quantifiable = !self.unicode;
                }
                Some(b'<') => {
                    self.pos += 1;
                    match self.peek() {
                        Some(b'=' | b'!') => {
                            self.pos += 1;
                            // Lookbehind assertion is NEVER quantifiable in ES2024.
                            quantifiable = false;
                        }
                        _ => {
                            let name = self.parse_group_name()?;
                            if !self.group_names.insert(name.clone()) {
                                return Err(CompileError::new(format!(
                                    "Duplicate capture group name `{name}`"
                                )));
                            }
                            self.num_captures += 1;
                        }
                    }
                }
                _ => {
                    return Err(CompileError::new("Invalid group in RegExp literal"));
                }
            }
        } else {
            self.num_captures += 1;
        }
        self.parse_disjunction(true)?;
        if self.peek() != Some(b')') {
            return Err(CompileError::new("Unterminated group in RegExp literal"));
        }
        self.pos += 1;
        Ok(quantifiable)
    }

    fn parse_group_name(&mut self) -> Result<String> {
        let mut name = String::new();
        let mut first = true;
        while let Some(b) = self.peek() {
            if b == b'>' {
                self.pos += 1;
                if name.is_empty() {
                    return Err(CompileError::new("Empty capture group name"));
                }
                return Ok(name);
            }
            let cp = if b == b'\\' {
                self.pos += 1;
                if self.peek() != Some(b'u') {
                    return Err(CompileError::new("Invalid escape in RegExp group name"));
                }
                self.pos += 1;
                self.parse_unicode_escape_codepoint(true)?
            } else {
                let ch = self.src[self.pos..].chars().next().ok_or_else(|| {
                    CompileError::new("Unterminated capture group name")
                })?;
                self.pos += ch.len_utf8();
                ch as u32
            };
            let ok = if first {
                is_id_start(cp)
            } else {
                is_id_continue(cp)
            };
            if !ok {
                return Err(CompileError::new("Invalid character in RegExp group name"));
            }
            first = false;
            if let Some(ch) = char::from_u32(cp) {
                name.push(ch);
            } else {
                return Err(CompileError::new("Invalid surrogate in RegExp group name"));
            }
        }
        Err(CompileError::new("Unterminated capture group name"))
    }

    fn parse_escape(&mut self) -> Result<bool> {
        self.pos += 1; // '\\'
        let Some(esc) = self.peek() else {
            return Err(CompileError::new("Trailing backslash in RegExp literal"));
        };
        match esc {
            b'b' | b'B' => {
                self.pos += 1;
                Ok(false)
            }
            b'd' | b'D' | b'w' | b'W' | b's' | b'S' | b'f' | b'n' | b'r' | b't' | b'v' => {
                self.pos += 1;
                Ok(true)
            }
            b'p' | b'P' => {
                self.pos += 1;
                if self.unicode {
                    self.parse_unicode_property()?;
                }
                Ok(true)
            }
            b'k' => {
                self.pos += 1;
                if self.peek() == Some(b'<') {
                    self.pos += 1;
                    let name = self.parse_group_name()?;
                    self.named_refs.push(name);
                } else if self.unicode {
                    return Err(CompileError::new("Invalid \\k escape in Unicode RegExp"));
                }
                Ok(true)
            }
            b'u' => {
                self.pos += 1;
                let _ = self.parse_unicode_escape_codepoint(self.unicode)?;
                Ok(true)
            }
            b'x' => {
                self.pos += 1;
                if self.parse_hex_digits(2).is_none() && self.unicode {
                    return Err(CompileError::new("Invalid \\x escape in Unicode RegExp"));
                }
                Ok(true)
            }
            b'c' => {
                self.pos += 1;
                if self.peek().is_some_and(|c| c.is_ascii_alphabetic()) {
                    self.pos += 1;
                } else if self.unicode {
                    return Err(CompileError::new("Invalid \\c escape in Unicode RegExp"));
                }
                Ok(true)
            }
            b'0' => {
                self.pos += 1;
                if self.unicode && self.peek().is_some_and(|c| c.is_ascii_digit()) {
                    return Err(CompileError::new("Invalid legacy octal escape in Unicode RegExp"));
                }
                Ok(true)
            }
            b'1'..=b'9' => {
                let start = self.pos;
                let mut n: u32 = 0;
                while let Some(d) = self.peek().filter(|c| c.is_ascii_digit()) {
                    n = n.saturating_mul(10).saturating_add((d - b'0') as u32);
                    self.pos += 1;
                }
                if start < self.pos {
                    self.decimal_refs.push(n);
                }
                Ok(true)
            }
            _ => {
                if self.unicode && !is_syntax_char(esc) && esc != b'/' {
                    return Err(CompileError::new(format!(
                        "Invalid identity escape '\\{}' in Unicode RegExp",
                        esc as char
                    )));
                }
                let ch_len = self.src[self.pos..].chars().next().map_or(1, char::len_utf8);
                self.pos += ch_len;
                Ok(true)
            }
        }
    }

    fn parse_char_class(&mut self) -> Result<()> {
        self.pos += 1; // '['
        if self.peek() == Some(b'^') {
            self.pos += 1;
        }
        let mut prev: Option<ClassAtom> = None;
        while let Some(b) = self.peek() {
            if b == b']' {
                self.pos += 1;
                return Ok(());
            }
            if b == b'-'
                && let Some(lo) = prev.take()
                && self.bytes.get(self.pos + 1).copied() != Some(b']')
            {
                self.pos += 1; // '-'
                let hi = self.parse_class_atom()?;
                match (lo, hi) {
                    (ClassAtom::Cp(a), ClassAtom::Cp(b)) => {
                        if a > b {
                            return Err(CompileError::new(
                                "Range out of order in RegExp character class",
                            ));
                        }
                    }
                    _ => {
                        if self.unicode {
                            return Err(CompileError::new(
                                "Invalid character class range in Unicode RegExp",
                            ));
                        }
                    }
                }
                continue;
            }
            prev = Some(self.parse_class_atom()?);
        }
        Err(CompileError::new("Unterminated character class in RegExp literal"))
    }

    fn parse_class_atom(&mut self) -> Result<ClassAtom> {
        let Some(b) = self.peek() else {
            return Err(CompileError::new("Unterminated character class"));
        };
        if b != b'\\' {
            let ch = self.src[self.pos..].chars().next().unwrap();
            self.pos += ch.len_utf8();
            return Ok(ClassAtom::Cp(ch as u32));
        }
        self.pos += 1; // '\\'
        let Some(esc) = self.peek() else {
            return Err(CompileError::new("Trailing backslash in character class"));
        };
        match esc {
            b'd' | b'D' | b'w' | b'W' | b's' | b'S' => {
                self.pos += 1;
                Ok(ClassAtom::ClassEscape)
            }
            b'p' | b'P' => {
                self.pos += 1;
                if self.unicode {
                    self.parse_unicode_property()?;
                    Ok(ClassAtom::ClassEscape)
                } else {
                    Ok(ClassAtom::Cp(esc as u32))
                }
            }
            b'b' => {
                self.pos += 1;
                Ok(ClassAtom::Cp(0x08))
            }
            b'f' => {
                self.pos += 1;
                Ok(ClassAtom::Cp(0x0C))
            }
            b'n' => {
                self.pos += 1;
                Ok(ClassAtom::Cp(0x0A))
            }
            b'r' => {
                self.pos += 1;
                Ok(ClassAtom::Cp(0x0D))
            }
            b't' => {
                self.pos += 1;
                Ok(ClassAtom::Cp(0x09))
            }
            b'v' => {
                self.pos += 1;
                Ok(ClassAtom::Cp(0x0B))
            }
            b'u' => {
                self.pos += 1;
                let cp = self.parse_unicode_escape_codepoint(self.unicode)?;
                Ok(ClassAtom::Cp(cp))
            }
            b'x' => {
                self.pos += 1;
                if let Some(v) = self.parse_hex_digits(2) {
                    Ok(ClassAtom::Cp(v))
                } else if self.unicode {
                    Err(CompileError::new("Invalid \\x escape in Unicode RegExp class"))
                } else {
                    Ok(ClassAtom::Cp(b'x' as u32))
                }
            }
            b'c' => {
                self.pos += 1;
                if let Some(c) = self.peek().filter(|c| c.is_ascii_alphabetic()) {
                    self.pos += 1;
                    Ok(ClassAtom::Cp((c % 32) as u32))
                } else if self.unicode {
                    Err(CompileError::new("Invalid \\c escape in Unicode RegExp class"))
                } else {
                    Ok(ClassAtom::Cp(b'\\' as u32))
                }
            }
            b'0' => {
                self.pos += 1;
                if self.unicode && self.peek().is_some_and(|c| c.is_ascii_digit()) {
                    return Err(CompileError::new("Invalid octal escape in Unicode RegExp class"));
                }
                Ok(ClassAtom::Cp(0))
            }
            b'1'..=b'9' => {
                if self.unicode {
                    return Err(CompileError::new("Invalid decimal escape in Unicode RegExp class"));
                }
                self.pos += 1;
                Ok(ClassAtom::Cp((esc - b'0') as u32))
            }
            _ => {
                if self.unicode && !is_syntax_char(esc) && esc != b'/' && esc != b'-' {
                    return Err(CompileError::new(format!(
                        "Invalid class escape '\\{}' in Unicode RegExp",
                        esc as char
                    )));
                }
                let ch = self.src[self.pos..].chars().next().unwrap();
                self.pos += ch.len_utf8();
                Ok(ClassAtom::Cp(ch as u32))
            }
        }
    }

    fn parse_unicode_property(&mut self) -> Result<()> {
        if self.peek() != Some(b'{') {
            return Err(CompileError::new("Invalid Unicode property escape in RegExp"));
        }
        self.pos += 1;
        let start = self.pos;
        let Some(rel_end) = self.bytes[start..].iter().position(|&c| c == b'}') else {
            return Err(CompileError::new("Unterminated Unicode property escape in RegExp"));
        };
        let expr = &self.src[start..start + rel_end];
        if !is_valid_unicode_property_expr(expr, self.v_mode) {
            return Err(CompileError::new(format!(
                "Invalid Unicode property escape `\\p{{{expr}}}`"
            )));
        }
        self.pos = start + rel_end + 1;
        Ok(())
    }

    fn parse_unicode_escape_codepoint(&mut self, strict: bool) -> Result<u32> {
        if self.peek() == Some(b'{') && strict {
            self.pos += 1;
            let mut val: u32 = 0;
            let mut digits = 0usize;
            while let Some(b) = self.peek() {
                if b == b'}' {
                    self.pos += 1;
                    if digits == 0 || val > 0x10_FFFF {
                        return Err(CompileError::new("Invalid \\u{...} escape in RegExp"));
                    }
                    return Ok(val);
                }
                let Some(d) = hex_val(b) else {
                    return Err(CompileError::new("Invalid hex digit in \\u{...} escape"));
                };
                digits += 1;
                val = val.saturating_mul(16).saturating_add(d);
                self.pos += 1;
            }
            return Err(CompileError::new("Unterminated \\u{...} escape in RegExp"));
        }
        if let Some(hi) = self.parse_hex_digits(4) {
            // Combine surrogate pair `\uD800\uDC00` in Unicode mode / group names.
            if strict
                && (0xD800..=0xDBFF).contains(&hi)
                && self.bytes.get(self.pos) == Some(&b'\\')
                && self.bytes.get(self.pos + 1) == Some(&b'u')
            {
                let saved = self.pos;
                self.pos += 2;
                if let Some(lo) = self.parse_hex_digits(4)
                    && (0xDC00..=0xDFFF).contains(&lo)
                {
                    return Ok(0x10000 + (((hi - 0xD800) << 10) | (lo - 0xDC00)));
                }
                self.pos = saved;
            }
            Ok(hi)
        } else if strict {
            Err(CompileError::new("Invalid \\u escape in RegExp"))
        } else {
            Ok(b'u' as u32)
        }
    }

    fn parse_hex_digits(&mut self, count: usize) -> Option<u32> {
        if self.pos + count > self.bytes.len() {
            return None;
        }
        let mut val = 0u32;
        for i in 0..count {
            val = (val << 4) | hex_val(self.bytes[self.pos + i])?;
        }
        self.pos += count;
        Some(val)
    }

    fn looks_like_quantifier(&self) -> bool {
        let mut p = self.pos + 1;
        let d_start = p;
        while p < self.bytes.len() && self.bytes[p].is_ascii_digit() {
            p += 1;
        }
        if p == d_start {
            return false;
        }
        if p < self.bytes.len() && self.bytes[p] == b',' {
            p += 1;
            while p < self.bytes.len() && self.bytes[p].is_ascii_digit() {
                p += 1;
            }
        }
        p < self.bytes.len() && self.bytes[p] == b'}'
    }

    fn try_parse_braced_quantifier_head(&mut self) -> Result<Option<(u64, Option<u64>)>> {
        if self.peek() != Some(b'{') {
            return Ok(None);
        }
        let saved = self.pos;
        self.pos += 1;
        let d1_start = self.pos;
        let mut lo: u64 = 0;
        while let Some(d) = self.peek().filter(|c| c.is_ascii_digit()) {
            lo = lo.saturating_mul(10).saturating_add((d - b'0') as u64);
            self.pos += 1;
        }
        if self.pos == d1_start {
            self.pos = saved;
            return Ok(None);
        }
        let hi = if self.peek() == Some(b',') {
            self.pos += 1;
            let d2_start = self.pos;
            let mut h: u64 = 0;
            while let Some(d) = self.peek().filter(|c| c.is_ascii_digit()) {
                h = h.saturating_mul(10).saturating_add((d - b'0') as u64);
                self.pos += 1;
            }
            if self.pos == d2_start { None } else { Some(h) }
        } else {
            Some(lo)
        };
        if self.peek() != Some(b'}') {
            self.pos = saved;
            return Ok(None);
        }
        self.pos += 1;
        if let Some(h) = hi
            && lo > h
        {
            return Err(CompileError::new("Quantifier numbers out of order in RegExp"));
        }
        Ok(Some((lo, hi)))
    }

    fn try_parse_quantifier(&mut self, quantifiable: bool) -> Result<bool> {
        let matched = match self.peek() {
            Some(b'*' | b'+' | b'?') => {
                self.pos += 1;
                true
            }
            Some(b'{') => self.try_parse_braced_quantifier_head()?.is_some(),
            _ => false,
        };
        if !matched {
            return Ok(false);
        }
        if !quantifiable {
            return Err(CompileError::new("Nothing to repeat in RegExp literal"));
        }
        if self.peek() == Some(b'?') {
            self.pos += 1;
        }
        Ok(true)
    }
}

enum ClassAtom {
    Cp(u32),
    ClassEscape,
}

fn hex_val(b: u8) -> Option<u32> {
    match b {
        b'0'..=b'9' => Some((b - b'0') as u32),
        b'a'..=b'f' => Some((b - b'a' + 10) as u32),
        b'A'..=b'F' => Some((b - b'A' + 10) as u32),
        _ => None,
    }
}

fn is_syntax_char(b: u8) -> bool {
    matches!(
        b,
        b'^' | b'$' | b'\\' | b'.' | b'*' | b'+' | b'?' | b'(' | b')' | b'[' | b']' | b'{' | b'}' | b'|'
    )
}

fn is_id_start(cp: u32) -> bool {
    if cp == b'$' as u32 || cp == b'_' as u32 {
        return true;
    }
    let Some(ch) = char::from_u32(cp) else {
        return false;
    };
    if ch.is_ascii() {
        return ch.is_ascii_alphabetic();
    }
    // Non-ASCII letters (Unicode ID_Start approximation + exact rejects for punctuation/space/digits)
    ch.is_alphabetic()
}

fn is_id_continue(cp: u32) -> bool {
    if is_id_start(cp) || cp == 0x200C || cp == 0x200D {
        return true;
    }
    let Some(ch) = char::from_u32(cp) else {
        return false;
    };
    if ch.is_ascii() {
        return ch.is_ascii_alphanumeric();
    }
    ch.is_alphanumeric()
}

fn is_valid_unicode_property_expr(expr: &str, v_mode: bool) -> bool {
    if expr.is_empty() {
        return false;
    }
    if let Some((name, value)) = expr.split_once('=') {
        if value.is_empty() {
            return false;
        }
        return matches!(
            name,
            "General_Category" | "gc" | "Script" | "sc" | "Script_Extensions" | "scx"
        );
    }
    if expr.starts_with("In") {
        return false;
    }
    match expr {
        "ASCII" | "ASCII_Hex_Digit" | "AHex" | "Alphabetic" | "Alpha" | "Any" | "Assigned"
        | "Bidi_Control" | "Bidi_C" | "Bidi_Mirrored" | "Bidi_M" | "Case_Ignorable" | "CI"
        | "Cased" | "Changes_When_Casefolded" | "CWCF" | "Changes_When_Casemapped" | "CWCM"
        | "Changes_When_Lowercased" | "CWL" | "Changes_When_NFKC_Casefolded" | "CWKCF"
        | "Changes_When_Titlecased" | "CWT" | "Changes_When_Uppercased" | "CWU" | "Dash"
        | "Default_Ignorable_Code_Point" | "DI" | "Deprecated" | "Dep" | "Diacritic" | "Dia"
        | "Emoji" | "Emoji_Component" | "EComp" | "Emoji_Modifier" | "EMod"
        | "Emoji_Modifier_Base" | "EBase" | "Emoji_Presentation" | "EPres"
        | "Extended_Pictographic" | "ExtPict" | "Extender" | "Ext" | "Grapheme_Base" | "Gr_Base"
        | "Grapheme_Extend" | "Gr_Ext" | "Hex_Digit" | "Hex" | "IDS_Binary_Operator" | "IDSB"
        | "IDS_Trinary_Operator" | "IDST" | "ID_Continue" | "IDC" | "ID_Start" | "IDS"
        | "Ideographic" | "Ideo" | "Join_Control" | "Join_C" | "Logical_Order_Exception" | "LOE"
        | "Lowercase" | "Lower" | "Math" | "Noncharacter_Code_Point" | "NChar"
        | "Pattern_Syntax" | "Pat_Syn" | "Pattern_White_Space" | "Pat_WS" | "Quotation_Mark"
        | "QMark" | "Radical" | "Regional_Indicator" | "RI" | "Sentence_Terminal" | "STerm"
        | "Soft_Dotted" | "SD" | "Terminal_Punctuation" | "Term" | "Unified_Ideograph" | "UIdeo"
        | "Uppercase" | "Upper" | "Variation_Selector" | "VS" | "White_Space" | "WSpace"
        | "space" | "XID_Continue" | "XIDC" | "XID_Start" | "XIDS"
        | "L" | "LC" | "Lu" | "Ll" | "Lt" | "Lm" | "Lo" | "M" | "Mn" | "Mc" | "Me"
        | "N" | "Nd" | "Nl" | "No" | "P" | "Pc" | "Pd" | "Ps" | "Pe" | "Pi" | "Pf" | "Po"
        | "S" | "Sm" | "Sc" | "Sk" | "So" | "Z" | "Zs" | "Zl" | "Zp"
        | "C" | "Cc" | "Cf" | "Cs" | "Co" | "Cn"
        | "Letter" | "Cased_Letter" | "Uppercase_Letter" | "Lowercase_Letter"
        | "Titlecase_Letter" | "Modifier_Letter" | "Other_Letter" | "Mark" | "Nonspacing_Mark"
        | "Spacing_Mark" | "Enclosing_Mark" | "Number" | "Decimal_Number" | "Letter_Number"
        | "Other_Number" | "Punctuation" | "Connector_Punctuation" | "Dash_Punctuation"
        | "Open_Punctuation" | "Close_Punctuation" | "Initial_Punctuation" | "Final_Punctuation"
        | "Other_Punctuation" | "Symbol" | "Math_Symbol" | "Currency_Symbol" | "Modifier_Symbol"
        | "Other_Symbol" | "Separator" | "Space_Separator" | "Line_Separator"
        | "Paragraph_Separator" | "Other" | "Control" | "Format" | "Surrogate" | "Private_Use"
        | "Unassigned" => true,
        "Basic_Emoji"
        | "Emoji_Keycap_Sequence"
        | "RGI_Emoji_Modifier_Sequence"
        | "RGI_Emoji_Flag_Sequence"
        | "RGI_Emoji_Tag_Sequence"
        | "RGI_Emoji_ZWJ_Sequence"
        | "RGI_Emoji" => v_mode,
        _ => false,
    }
}
