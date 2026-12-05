//! Zero-dependency ECMA-426 / Source Map v3 VLQ decoder and coordinate mapper.
//!
//! Remaps generated `(line, col)` locations in pre-bundled JS/TS inputs back to their
//! original `(source_file, line, col)` coordinates at `.ibc` compile time so `Error.prototype.stack`,
//! AOT native binaries, and profiler frames report original authored locations with zero runtime cost.

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Segment {
    gen_col: u32,
    src_idx: u32,
    orig_line: u32,
    orig_col: u32,
}

/// Parsed Source Map v3 table supporting O(log N) generated-to-original coordinate lookup.
#[derive(Clone, Debug)]
pub(crate) struct SourceMapV3 {
    sources: Vec<String>,
    lines: Vec<Vec<Segment>>,
}

impl SourceMapV3 {
    /// Parse a Source Map v3 JSON payload. Returns `None` on malformed or unsupported versions.
    pub fn parse(json: &str) -> Option<Self> {
        let mut version: Option<u32> = None;
        let mut source_root: Option<String> = None;
        let mut raw_sources: Option<Vec<String>> = None;
        let mut mappings: Option<String> = None;

        let bytes = json.as_bytes();
        let mut i = skip_ws(bytes, 0);
        if bytes.get(i) != Some(&b'{') {
            return None;
        }
        i += 1;
        loop {
            i = skip_ws(bytes, i);
            match bytes.get(i) {
                Some(&b'}') => break,
                Some(&b',') => {
                    i += 1;
                    continue;
                }
                Some(&b'"') => {}
                _ => return None,
            }
            let (key, next_i) = parse_json_string(bytes, i)?;
            i = skip_ws(bytes, next_i);
            if bytes.get(i) != Some(&b':') {
                return None;
            }
            i = skip_ws(bytes, i + 1);
            match key.as_str() {
                "version" => {
                    let (n, ni) = parse_json_u32(bytes, i)?;
                    version = Some(n);
                    i = ni;
                }
                "sourceRoot" => {
                    if bytes.get(i) == Some(&b'"') {
                        let (s, ni) = parse_json_string(bytes, i)?;
                        source_root = Some(s);
                        i = ni;
                    } else {
                        i = skip_json_value(bytes, i)?;
                    }
                }
                "sources" => {
                    let (arr, ni) = parse_json_string_array(bytes, i)?;
                    raw_sources = Some(arr);
                    i = ni;
                }
                "mappings" => {
                    let (s, ni) = parse_json_string(bytes, i)?;
                    mappings = Some(s);
                    i = ni;
                }
                _ => {
                    i = skip_json_value(bytes, i)?;
                }
            }
        }

        if version != Some(3) {
            return None;
        }
        let raw_sources = raw_sources?;
        let mappings = mappings?;
        let root = source_root.unwrap_or_default();
        let sources: Vec<String> = raw_sources
            .into_iter()
            .map(|s| {
                if root.is_empty() || s.starts_with('/') || s.contains("://") {
                    s
                } else if root.ends_with('/') {
                    format!("{root}{s}")
                } else {
                    format!("{root}/{s}")
                }
            })
            .collect();

        let lines = decode_vlq_mappings(&mappings, sources.len())?;
        Some(Self { sources, lines })
    }

    /// Detect and decode an inline `//# sourceMappingURL=data:application/json;...;base64,...`
    /// comment near the end of `source`.
    pub fn from_source_inline(source: &str) -> Option<Self> {
        let url = Self::external_url(source)?;
        let rest = url.strip_prefix("data:")?;
        let (meta, payload) = rest.split_once(',')?;
        let meta_lower = meta.to_ascii_lowercase();
        if !meta_lower.contains("application/json") {
            return None;
        }
        let json = if meta_lower.contains(";base64") {
            let decoded = decode_base64(payload)?;
            String::from_utf8(decoded).ok()?
        } else {
            percent_decode(payload)?
        };
        Self::parse(&json)
    }

    /// Extract the last `//# sourceMappingURL=...` or `//@ sourceMappingURL=...` directive.
    pub fn external_url(source: &str) -> Option<&str> {
        for line in source.lines().rev().take(16) {
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            let directive = trimmed
                .strip_prefix("//#")
                .or_else(|| trimmed.strip_prefix("//@"))
                .or_else(|| {
                    trimmed
                        .strip_prefix("/*#")
                        .and_then(|s| s.strip_suffix("*/"))
                })
                .or_else(|| {
                    trimmed
                        .strip_prefix("/*@")
                        .and_then(|s| s.strip_suffix("*/"))
                });
            if let Some(d) = directive
                && let Some(url) = d.trim().strip_prefix("sourceMappingURL=")
            {
                let u = url.trim();
                if !u.is_empty() {
                    return Some(u);
                }
            }
        }
        None
    }

    /// Map a 1-based generated `(line, col)` to 1-based original `(source_file, line, col)`.
    pub fn lookup(&self, gen_line_1: u32, gen_col_1: u32) -> Option<(&str, u32, u32)> {
        let line_idx = gen_line_1.checked_sub(1)? as usize;
        let gen_col_0 = gen_col_1.saturating_sub(1);
        let segs = self.lines.get(line_idx)?;
        if segs.is_empty() {
            return None;
        }
        let pos = segs.partition_point(|s| s.gen_col <= gen_col_0);
        let seg = if pos == 0 { &segs[0] } else { &segs[pos - 1] };
        let src = self.sources.get(seg.src_idx as usize)?.as_str();
        Some((src, seg.orig_line + 1, seg.orig_col + 1))
    }
}

fn decode_vlq_mappings(mappings: &str, num_sources: usize) -> Option<Vec<Vec<Segment>>> {
    let mut lines: Vec<Vec<Segment>> = Vec::new();
    let mut cur_line: Vec<Segment> = Vec::new();
    let mut gen_col: i64 = 0;
    let mut src_idx: i64 = 0;
    let mut orig_line: i64 = 0;
    let mut orig_col: i64 = 0;
    let mut name_idx: i64 = 0;

    let bytes = mappings.as_bytes();
    let mut pos = 0usize;
    while pos < bytes.len() {
        match bytes[pos] {
            b';' => {
                cur_line.sort_by_key(|s| s.gen_col);
                lines.push(std::mem::take(&mut cur_line));
                gen_col = 0;
                pos += 1;
            }
            b',' => {
                pos += 1;
            }
            _ => {
                let (d_gen_col, next) = decode_vlq_field(bytes, pos)?;
                pos = next;
                gen_col += d_gen_col;
                if pos < bytes.len() && bytes[pos] != b',' && bytes[pos] != b';' {
                    let (d_src, next) = decode_vlq_field(bytes, pos)?;
                    pos = next;
                    let (d_orig_line, next) = decode_vlq_field(bytes, pos)?;
                    pos = next;
                    let (d_orig_col, next) = decode_vlq_field(bytes, pos)?;
                    pos = next;
                    src_idx += d_src;
                    orig_line += d_orig_line;
                    orig_col += d_orig_col;
                    if pos < bytes.len() && bytes[pos] != b',' && bytes[pos] != b';' {
                        let (d_name, next) = decode_vlq_field(bytes, pos)?;
                        pos = next;
                        name_idx += d_name;
                    }
                    if gen_col >= 0
                        && src_idx >= 0
                        && (src_idx as usize) < num_sources
                        && orig_line >= 0
                        && orig_col >= 0
                    {
                        cur_line.push(Segment {
                            gen_col: gen_col as u32,
                            src_idx: src_idx as u32,
                            orig_line: orig_line as u32,
                            orig_col: orig_col as u32,
                        });
                    }
                }
            }
        }
    }
    let _ = name_idx;
    cur_line.sort_by_key(|s| s.gen_col);
    lines.push(cur_line);
    Some(lines)
}

fn b64_digit(b: u8) -> Option<u8> {
    match b {
        b'A'..=b'Z' => Some(b - b'A'),
        b'a'..=b'z' => Some(b - b'a' + 26),
        b'0'..=b'9' => Some(b - b'0' + 52),
        b'+' | b'-' => Some(62),
        b'/' | b'_' => Some(63),
        _ => None,
    }
}

fn decode_vlq_field(bytes: &[u8], mut pos: usize) -> Option<(i64, usize)> {
    let mut result: u64 = 0;
    let mut shift: u32 = 0;
    loop {
        let &b = bytes.get(pos)?;
        pos += 1;
        let digit = b64_digit(b)? as u64;
        if shift >= 60 {
            return None;
        }
        result |= (digit & 0x1f) << shift;
        shift += 5;
        if (digit & 0x20) == 0 {
            break;
        }
    }
    let neg = (result & 1) != 0;
    let mag = (result >> 1) as i64;
    Some((if neg { -mag } else { mag }, pos))
}

fn decode_base64(input: &str) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(input.len() * 3 / 4);
    let mut buf: u32 = 0;
    let mut bits: u32 = 0;
    for &b in input.as_bytes() {
        if b.is_ascii_whitespace() || b == b'=' {
            continue;
        }
        let d = b64_digit(b)? as u32;
        buf = (buf << 6) | d;
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            out.push(((buf >> bits) & 0xff) as u8);
        }
    }
    Some(out)
}

fn percent_decode(input: &str) -> Option<String> {
    let bytes = input.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 2 < bytes.len() {
            let hi = hex_val(bytes[i + 1])?;
            let lo = hex_val(bytes[i + 2])?;
            out.push((hi << 4) | lo);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(out).ok()
}

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn skip_ws(b: &[u8], mut i: usize) -> usize {
    while i < b.len() && matches!(b[i], b' ' | b'\t' | b'\r' | b'\n') {
        i += 1;
    }
    i
}

fn parse_json_string(b: &[u8], mut i: usize) -> Option<(String, usize)> {
    if b.get(i) != Some(&b'"') {
        return None;
    }
    i += 1;
    let mut out = String::new();
    while i < b.len() {
        match b[i] {
            b'"' => return Some((out, i + 1)),
            b'\\' => {
                i += 1;
                let esc = *b.get(i)?;
                i += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000c}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let slice = b.get(i..i + 4)?;
                        let hex = core::str::from_utf8(slice).ok()?;
                        let code = u32::from_str_radix(hex, 16).ok()?;
                        if let Some(ch) = char::from_u32(code) {
                            out.push(ch);
                        }
                        i += 4;
                    }
                    _ => return None,
                }
            }
            _ => {
                let start = i;
                while i < b.len() && b[i] != b'"' && b[i] != b'\\' {
                    i += 1;
                }
                out.push_str(core::str::from_utf8(&b[start..i]).ok()?);
            }
        }
    }
    None
}

fn parse_json_u32(b: &[u8], mut i: usize) -> Option<(u32, usize)> {
    let start = i;
    while i < b.len() && b[i].is_ascii_digit() {
        i += 1;
    }
    if i == start {
        return None;
    }
    let val = core::str::from_utf8(&b[start..i])
        .ok()?
        .parse::<u32>()
        .ok()?;
    Some((val, i))
}

fn parse_json_string_array(b: &[u8], mut i: usize) -> Option<(Vec<String>, usize)> {
    if b.get(i) != Some(&b'[') {
        return None;
    }
    i += 1;
    let mut out = Vec::new();
    loop {
        i = skip_ws(b, i);
        match b.get(i) {
            Some(&b']') => return Some((out, i + 1)),
            Some(&b',') => {
                i += 1;
            }
            Some(&b'"') => {
                let (s, ni) = parse_json_string(b, i)?;
                out.push(s);
                i = ni;
            }
            Some(&b'n') => {
                // `null` source entry in Source Map v3
                if b.get(i..i + 4) != Some(b"null") {
                    return None;
                }
                out.push(String::new());
                i += 4;
            }
            _ => return None,
        }
    }
}

fn skip_json_value(b: &[u8], i: usize) -> Option<usize> {
    let i = skip_ws(b, i);
    match *b.get(i)? {
        b'"' => parse_json_string(b, i).map(|(_, ni)| ni),
        b'[' => {
            let mut p = i + 1;
            loop {
                p = skip_ws(b, p);
                match b.get(p) {
                    Some(&b']') => return Some(p + 1),
                    Some(&b',') => p += 1,
                    _ => p = skip_json_value(b, p)?,
                }
            }
        }
        b'{' => {
            let mut p = i + 1;
            loop {
                p = skip_ws(b, p);
                match b.get(p) {
                    Some(&b'}') => return Some(p + 1),
                    Some(&b',') => p += 1,
                    Some(&b'"') => {
                        let (_, ni) = parse_json_string(b, p)?;
                        p = skip_ws(b, ni);
                        if b.get(p) != Some(&b':') {
                            return None;
                        }
                        p = skip_json_value(b, p + 1)?;
                    }
                    _ => return None,
                }
            }
        }
        _ => {
            let mut p = i;
            while p < b.len() && !matches!(b[p], b',' | b']' | b'}' | b' ' | b'\t' | b'\r' | b'\n')
            {
                p += 1;
            }
            (p > i).then_some(p)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vlq_decodes_multi_source_and_source_root() {
        // Line 1: gen_col=0 -> src 0 (a.ts) line 10 col 4; gen_col=20 -> src 1 (b.ts) line 5 col 2
        // Line 2: gen_col=2 -> src 1 (b.ts) line 7 col 0
        // VLQ: 0=A, 10=U (20), 4=I (8) -> AAU I = "AAUI"
        // Delta to (20, 1, 5, 2): dcol=+20 (40 -> oB), dsrc=+1 (2 -> C), dline=-5 (11 -> L), dcol=-2 (5 -> F) -> "oBCLF"
        // Line 2: (2, 1, 7, 0): col=2 (4->E), dsrc=0 (A), dline=+2 (4->E), dcol=-2 (5->F) -> "EAEF"
        let json = r#"{"version":3,"sourceRoot":"src","sources":["a.ts","b.ts"],"names":[],"mappings":"AAUI,oBCLF;EAEF"}"#;
        let sm = SourceMapV3::parse(json).expect("valid source map");
        assert_eq!(sm.lookup(1, 1), Some(("src/a.ts", 11, 5)));
        assert_eq!(sm.lookup(1, 15), Some(("src/a.ts", 11, 5)));
        assert_eq!(sm.lookup(1, 21), Some(("src/b.ts", 6, 3)));
        assert_eq!(sm.lookup(2, 3), Some(("src/b.ts", 8, 1)));
    }

    #[test]
    fn malformed_source_maps_return_none_without_panicking() {
        for bad in [
            "",
            "{}",
            r#"{"version":2,"sources":[],"mappings":""}"#,
            r#"{"version":3,"sources":["a.ts"],"mappings":"gggggggggggggggg"}"#,
            r#"{"version":3,"sources":["a.ts"],"mappings":"!!!"}"#,
            r#"{"version":3,"sources":"not-array","mappings":"AAAA"}"#,
        ] {
            assert!(SourceMapV3::parse(bad).is_none());
        }
    }
}
