//! Pure-Rust WHATWG URL parser, relative resolver, serializer, and
//! `application/x-www-form-urlencoded` codec (zero external crates).
//!
//! @ref LLP 0006.002#1-ota-safe-modular-linking-only-pay-for-what-you-use — pure-Rust WHATWG URL parser

use std::borrow::Cow;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParsedUrl {
    pub scheme: String,
    pub username: String,
    pub password: String,
    pub host: Option<String>,
    pub port: Option<u16>,
    pub path: Vec<String>,
    pub opaque_path: Option<String>,
    pub query: Option<String>,
    pub fragment: Option<String>,
}

pub fn is_special_scheme(scheme: &str) -> bool {
    matches!(scheme, "http" | "https" | "ws" | "wss" | "ftp" | "file")
}

pub fn default_port(scheme: &str) -> Option<u16> {
    match scheme {
        "http" | "ws" => Some(80),
        "https" | "wss" => Some(443),
        "ftp" => Some(21),
        _ => None,
    }
}

fn is_c0_or_space(c: char) -> bool {
    (c as u32) <= 0x20
}

fn strip_tab_newline(s: &str) -> Cow<'_, str> {
    let trimmed = s.trim_matches(is_c0_or_space);
    if !trimmed.bytes().any(|b| matches!(b, b'\t' | b'\n' | b'\r')) {
        return Cow::Borrowed(trimmed);
    }
    Cow::Owned(
        trimmed
            .chars()
            .filter(|&c| !matches!(c, '\t' | '\n' | '\r'))
            .collect(),
    )
}

fn pct_encode_byte(out: &mut String, b: u8) {
    const HEX: &[u8; 16] = b"0123456789ABCDEF";
    out.push('%');
    out.push(HEX[(b >> 4) as usize] as char);
    out.push(HEX[(b & 0x0F) as usize] as char);
}

fn percent_encode_str(s: &str, encode_pred: fn(u8) -> bool) -> String {
    if !s.bytes().any(encode_pred) {
        return s.to_owned();
    }
    let mut out = String::with_capacity(s.len() + 8);
    for &b in s.as_bytes() {
        if encode_pred(b) {
            pct_encode_byte(&mut out, b);
        } else {
            out.push(b as char);
        }
    }
    out
}

fn encode_c0(b: u8) -> bool {
    b <= 0x1F || b > 0x7E
}

fn encode_fragment(b: u8) -> bool {
    encode_c0(b) || matches!(b, b' ' | b'"' | b'<' | b'>' | b'`')
}

fn encode_query(b: u8) -> bool {
    encode_c0(b) || matches!(b, b' ' | b'"' | b'#' | b'<' | b'>')
}

fn encode_special_query(b: u8) -> bool {
    encode_query(b) || b == b'\''
}

fn encode_path(b: u8) -> bool {
    encode_fragment(b) || matches!(b, b'#' | b'?' | b'{' | b'}')
}

fn encode_userinfo(b: u8) -> bool {
    encode_path(b)
        || matches!(
            b,
            b'/' | b':' | b';' | b'=' | b'@' | b'[' | b'\\' | b']' | b'^' | b'|'
        )
}

fn is_valid_scheme(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !first.is_ascii_alphabetic() {
        return false;
    }
    chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '+' | '-' | '.'))
}

fn split_scheme(s: &str) -> Option<(String, &str)> {
    let colon = s.find(':')?;
    let cand = &s[..colon];
    if is_valid_scheme(cand) {
        Some((cand.to_ascii_lowercase(), &s[colon + 1..]))
    } else {
        None
    }
}

fn parse_host(raw: &str, special: bool) -> Result<String, &'static str> {
    if raw.is_empty() {
        return if special {
            Err("empty host for special scheme")
        } else {
            Ok(String::new())
        };
    }
    if raw.starts_with('[') {
        if !raw.ends_with(']') {
            return Err("unclosed IPv6 host");
        }
        let inner = &raw[1..raw.len() - 1];
        let ip: std::net::Ipv6Addr = inner.parse().map_err(|_| "invalid IPv6 address")?;
        return Ok(format!("[{ip}]"));
    }
    if !special {
        for &b in raw.as_bytes() {
            if matches!(b, 0x00 | b'\t' | b'\n' | b'\r' | b' ' | b'#' | b'/' | b':' | b'<' | b'>' | b'?' | b'@' | b'[' | b'\\' | b']' | b'^' | b'|') {
                return Err("forbidden host code point");
            }
        }
        return Ok(percent_encode_str(raw, encode_c0));
    }
    let decoded: Cow<'_, str> = if raw.as_bytes().contains(&b'%') {
        Cow::Owned(percent_decode_lossy(raw))
    } else {
        Cow::Borrowed(raw)
    };
    let mut has_upper = false;
    for &b in decoded.as_bytes() {
        if matches!(
            b,
            0x00..=0x20 | b'#' | b'/' | b':' | b'<' | b'>' | b'?' | b'@' | b'[' | b'\\' | b']' | b'^' | b'|' | b'%'
        ) {
            return Err("forbidden domain code point");
        }
        if b.is_ascii_uppercase() {
            has_upper = true;
        }
    }
    let lower: Cow<'_, str> = if has_upper {
        Cow::Owned(decoded.to_ascii_lowercase())
    } else {
        decoded
    };
    if let Some(ipv4) = try_parse_ipv4(&lower)? {
        return Ok(ipv4.to_string());
    }
    Ok(lower.into_owned())
}

fn try_parse_ipv4(s: &str) -> Result<Option<std::net::Ipv4Addr>, &'static str> {
    let trimmed = s.strip_suffix('.').unwrap_or(s);
    if trimmed.is_empty() {
        return Ok(None);
    }
    let last_label = trimmed.rsplit('.').next().unwrap_or("");
    if last_label.is_empty() || !last_label.as_bytes()[0].is_ascii_digit() {
        return Ok(None);
    }
    let mut parts: Vec<&str> = s.split('.').collect();
    if parts.last() == Some(&"") {
        parts.pop();
    }
    if parts.is_empty() || parts.len() > 4 {
        return Ok(None);
    }
    let mut nums: Vec<u64> = Vec::with_capacity(parts.len());
    for (i, &p) in parts.iter().enumerate() {
        if p.is_empty() {
            return Ok(None);
        }
        let parsed = if let Some(hex) = p.strip_prefix("0x").or_else(|| p.strip_prefix("0X")) {
            if hex.is_empty() {
                Some(0)
            } else {
                u64::from_str_radix(hex, 16).ok()
            }
        } else if p.len() > 1 && p.starts_with('0') {
            if p.bytes().all(|b| (b'0'..=b'7').contains(&b)) {
                u64::from_str_radix(&p[1..], 8).ok()
            } else {
                None
            }
        } else if p.bytes().all(|b| b.is_ascii_digit()) {
            p.parse::<u64>().ok()
        } else {
            None
        };
        match parsed {
            Some(n) => nums.push(n),
            None => {
                // Only treat as IPv4 failure if the last label was numeric-looking
                if i == parts.len() - 1 {
                    return Ok(None);
                }
                return Ok(None);
            }
        }
    }
    let last = *nums.last().unwrap();
    let max_last = 1u64 << (8 * (5 - nums.len()));
    if last >= max_last {
        return Err("IPv4 address out of range");
    }
    for &n in &nums[..nums.len() - 1] {
        if n > 255 {
            return Err("IPv4 octet out of range");
        }
    }
    let mut ipv4 = last;
    for (i, &n) in nums[..nums.len() - 1].iter().enumerate() {
        ipv4 += n << (8 * (3 - i));
    }
    Ok(Some(std::net::Ipv4Addr::from(ipv4 as u32)))
}

type AuthorityParts = (String, String, Option<String>, Option<u16>);

fn parse_authority(auth: &str, scheme: &str, special: bool) -> Result<AuthorityParts, &'static str> {
    let (userinfo, hostport) = match auth.rfind('@') {
        Some(idx) => (&auth[..idx], &auth[idx + 1..]),
        None => ("", auth),
    };
    let (username, password) = if userinfo.is_empty() {
        (String::new(), String::new())
    } else if let Some(colon) = userinfo.find(':') {
        (
            percent_encode_str(&userinfo[..colon], encode_userinfo),
            percent_encode_str(&userinfo[colon + 1..], encode_userinfo),
        )
    } else {
        (percent_encode_str(userinfo, encode_userinfo), String::new())
    };

    let (host_raw, port_raw) = if hostport.starts_with('[') {
        if let Some(end) = hostport.find(']') {
            let after = &hostport[end + 1..];
            if after.is_empty() {
                (hostport, None)
            } else if let Some(p) = after.strip_prefix(':') {
                (&hostport[..=end], Some(p))
            } else {
                return Err("invalid characters after IPv6 literal");
            }
        } else {
            return Err("unclosed IPv6 literal");
        }
    } else if let Some(colon) = hostport.rfind(':') {
        (&hostport[..colon], Some(&hostport[colon + 1..]))
    } else {
        (hostport, None)
    };

    let host = if scheme == "file" && host_raw.is_empty() {
        Some(String::new())
    } else {
        Some(parse_host(host_raw, special)?)
    };

    let port = match port_raw {
        None | Some("") => None,
        Some(p) => {
            if !p.bytes().all(|b| b.is_ascii_digit()) {
                return Err("invalid port");
            }
            let n: u16 = p.parse().map_err(|_| "port out of range")?;
            if default_port(scheme) == Some(n) {
                None
            } else {
                Some(n)
            }
        }
    };

    if scheme == "file" && (!username.is_empty() || !password.is_empty() || port.is_some()) {
        return Err("file URL cannot have credentials or port");
    }

    Ok((username, password, host, port))
}

fn is_single_dot(seg: &str) -> bool {
    seg == "." || seg.eq_ignore_ascii_case("%2e")
}

fn is_double_dot(seg: &str) -> bool {
    seg == ".."
        || seg.eq_ignore_ascii_case(".%2e")
        || seg.eq_ignore_ascii_case("%2e.")
        || seg.eq_ignore_ascii_case("%2e%2e")
}

fn push_path_segments(segments: &mut Vec<String>, raw_path: &str, special: bool) {
    let bytes = raw_path.as_bytes();
    let mut start = 0usize;
    let mut i = 0usize;
    let flush = |segs: &mut Vec<String>, s: &str, is_end: bool| {
        if is_double_dot(s) {
            segs.pop();
            if is_end {
                segs.push(String::new());
            }
        } else if is_single_dot(s) {
            if is_end {
                segs.push(String::new());
            }
        } else {
            segs.push(percent_encode_str(s, encode_path));
        }
    };
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'/' || (special && b == b'\\') {
            flush(segments, &raw_path[start..i], false);
            start = i + 1;
        }
        i += 1;
    }
    flush(segments, &raw_path[start..], true);
}

fn split_query_and_fragment(s: &str) -> (&str, Option<&str>, Option<&str>) {
    let (before_hash, frag) = match s.find('#') {
        Some(i) => (&s[..i], Some(&s[i + 1..])),
        None => (s, None),
    };
    let (before_q, query) = match before_hash.find('?') {
        Some(i) => (&before_hash[..i], Some(&before_hash[i + 1..])),
        None => (before_hash, None),
    };
    (before_q, query, frag)
}

impl ParsedUrl {
    pub fn parse(input: &str, base: Option<&ParsedUrl>) -> Result<Self, &'static str> {
        let cleaned = strip_tab_newline(input);
        if let Some((scheme, rest)) = split_scheme(&cleaned) {
            let special = is_special_scheme(&scheme);
            let (before_qf, query_raw, frag_raw) = split_query_and_fragment(rest);
            let query = query_raw.map(|q| {
                percent_encode_str(q, if special { encode_special_query } else { encode_query })
            });
            let fragment = frag_raw.map(|f| percent_encode_str(f, encode_fragment));

            if scheme == "file" {
                let norm = before_qf.replace('\\', "/");
                let after = norm.strip_prefix("//").unwrap_or(&norm);
                let (host, path_str) = if norm.starts_with("//") {
                    if let Some(slash) = after.find('/') {
                        let h = &after[..slash];
                        let host = if h.is_empty() || h.eq_ignore_ascii_case("localhost") {
                            String::new()
                        } else {
                            parse_host(h, true)?
                        };
                        (Some(host), &after[slash + 1..])
                    } else if after.is_empty() || after.eq_ignore_ascii_case("localhost") {
                        (Some(String::new()), "")
                    } else {
                        (Some(parse_host(after, true)?), "")
                    }
                } else {
                    (Some(String::new()), after.trim_start_matches('/'))
                };
                let mut path = Vec::new();
                push_path_segments(&mut path, path_str, true);
                return Ok(Self {
                    scheme,
                    username: String::new(),
                    password: String::new(),
                    host,
                    port: None,
                    path,
                    opaque_path: None,
                    query,
                    fragment,
                });
            }

            if special {
                // Special schemes treat leading / and \ after `scheme:` as authority delimiter
                let after_slashes = before_qf.trim_start_matches(['/', '\\']);
                let (auth, path_raw) = match after_slashes.find(['/', '\\']) {
                    Some(i) => (&after_slashes[..i], &after_slashes[i + 1..]),
                    None => (after_slashes, ""),
                };
                let (username, password, host, port) = parse_authority(auth, &scheme, true)?;
                let mut path = Vec::new();
                push_path_segments(&mut path, path_raw, true);
                return Ok(Self {
                    scheme,
                    username,
                    password,
                    host,
                    port,
                    path,
                    opaque_path: None,
                    query,
                    fragment,
                });
            }

            // Non-special scheme
            if let Some(after) = before_qf.strip_prefix("//") {
                let (auth, path_raw) = match after.find('/') {
                    Some(i) => (&after[..i], Some(&after[i + 1..])),
                    None => (after, None),
                };
                let (username, password, host, port) = parse_authority(auth, &scheme, false)?;
                let mut path = Vec::new();
                if let Some(pr) = path_raw {
                    push_path_segments(&mut path, pr, false);
                }
                return Ok(Self {
                    scheme,
                    username,
                    password,
                    host,
                    port,
                    path,
                    opaque_path: None,
                    query,
                    fragment,
                });
            }

            return Ok(Self {
                scheme,
                username: String::new(),
                password: String::new(),
                host: None,
                port: None,
                path: Vec::new(),
                opaque_path: Some(percent_encode_str(before_qf, encode_c0)),
                query,
                fragment,
            });
        }

        // Relative URL requires a base URL
        let Some(base) = base else {
            return Err("Invalid URL");
        };
        if base.opaque_path.is_some() {
            if cleaned.is_empty() {
                let mut out = base.clone();
                out.fragment = None;
                return Ok(out);
            }
            if let Some(frag) = cleaned.strip_prefix('#') {
                let mut out = base.clone();
                out.fragment = Some(percent_encode_str(frag, encode_fragment));
                return Ok(out);
            }
            return Err("Cannot resolve relative URL against opaque base");
        }

        let special = is_special_scheme(&base.scheme);
        let (before_qf, query_raw, frag_raw) = split_query_and_fragment(&cleaned);
        let q_enc = |q: &str| {
            percent_encode_str(q, if special { encode_special_query } else { encode_query })
        };
        let f_enc = |f: &str| percent_encode_str(f, encode_fragment);

        if cleaned.is_empty() {
            let mut out = base.clone();
            out.fragment = None;
            return Ok(out);
        }
        if cleaned.starts_with('#') {
            let mut out = base.clone();
            out.fragment = frag_raw.map(f_enc);
            return Ok(out);
        }
        if cleaned.starts_with('?') {
            let mut out = base.clone();
            out.query = query_raw.map(q_enc);
            out.fragment = frag_raw.map(f_enc);
            return Ok(out);
        }

        // Scheme-relative (`//host/path` or `\\host\path` for special)
        let is_scheme_rel = before_qf.starts_with("//")
            || (special
                && before_qf.len() >= 2
                && matches!(before_qf.as_bytes()[0], b'/' | b'\\')
                && matches!(before_qf.as_bytes()[1], b'/' | b'\\'));
        if is_scheme_rel {
            let after = &before_qf[2..];
            let (auth, path_raw) = if special {
                match after.find(['/', '\\']) {
                    Some(i) => (&after[..i], &after[i + 1..]),
                    None => (after, ""),
                }
            } else {
                match after.find('/') {
                    Some(i) => (&after[..i], &after[i + 1..]),
                    None => (after, ""),
                }
            };
            let (username, password, host, port) = parse_authority(auth, &base.scheme, special)?;
            let mut path = Vec::new();
            push_path_segments(&mut path, path_raw, special);
            return Ok(Self {
                scheme: base.scheme.clone(),
                username,
                password,
                host,
                port,
                path,
                opaque_path: None,
                query: query_raw.map(q_enc),
                fragment: frag_raw.map(f_enc),
            });
        }

        // Root-relative (`/path`) or path-relative (`sub/path`)
        let mut out = base.clone();
        out.query = query_raw.map(q_enc);
        out.fragment = frag_raw.map(f_enc);
        let starts_slash = before_qf.starts_with('/') || (special && before_qf.starts_with('\\'));
        if starts_slash {
            out.path.clear();
            push_path_segments(&mut out.path, &before_qf[1..], special);
        } else {
            out.path.pop();
            push_path_segments(&mut out.path, before_qf, special);
        }
        Ok(out)
    }

    pub fn protocol(&self) -> String {
        format!("{}:", self.scheme)
    }

    pub fn hostname(&self) -> String {
        self.host.clone().unwrap_or_default()
    }

    pub fn port_str(&self) -> String {
        self.port.map(|p| p.to_string()).unwrap_or_default()
    }

    pub fn host_str(&self) -> String {
        match (&self.host, self.port) {
            (Some(h), Some(p)) => format!("{h}:{p}"),
            (Some(h), None) => h.clone(),
            (None, _) => String::new(),
        }
    }

    pub fn origin(&self) -> String {
        match self.scheme.as_str() {
            "http" | "https" | "ws" | "wss" | "ftp" => {
                format!("{}://{}", self.scheme, self.host_str())
            }
            "blob" => {
                if let Some(ref op) = self.opaque_path
                    && let Ok(inner) = Self::parse(op, None)
                {
                    return inner.origin();
                }
                "null".to_owned()
            }
            _ => "null".to_owned(),
        }
    }

    pub fn pathname(&self) -> String {
        if let Some(ref op) = self.opaque_path {
            return op.clone();
        }
        if self.path.is_empty() {
            if is_special_scheme(&self.scheme) {
                "/".to_owned()
            } else {
                String::new()
            }
        } else {
            format!("/{}", self.path.join("/"))
        }
    }

    pub fn search(&self) -> String {
        match &self.query {
            Some(q) if !q.is_empty() => format!("?{q}"),
            _ => String::new(),
        }
    }

    pub fn hash(&self) -> String {
        match &self.fragment {
            Some(f) if !f.is_empty() => format!("#{f}"),
            _ => String::new(),
        }
    }

    pub fn href(&self) -> String {
        use core::fmt::Write;
        let path_len: usize = if let Some(ref op) = self.opaque_path {
            op.len()
        } else if self.path.is_empty() {
            usize::from(is_special_scheme(&self.scheme))
        } else {
            self.path.iter().map(|s| s.len() + 1).sum()
        };
        let cap = self.scheme.len()
            + 3
            + self.username.len()
            + self.password.len()
            + self.host.as_ref().map_or(0, String::len)
            + 8
            + path_len
            + self.query.as_ref().map_or(0, |q| q.len() + 1)
            + self.fragment.as_ref().map_or(0, |f| f.len() + 1);
        let mut out = String::with_capacity(cap);
        out.push_str(&self.scheme);
        out.push(':');
        if let Some(ref h) = self.host {
            out.push_str("//");
            if !self.username.is_empty() || !self.password.is_empty() {
                out.push_str(&self.username);
                if !self.password.is_empty() {
                    out.push(':');
                    out.push_str(&self.password);
                }
                out.push('@');
            }
            out.push_str(h);
            if let Some(p) = self.port {
                let _ = write!(out, ":{p}");
            }
        }
        if let Some(ref op) = self.opaque_path {
            out.push_str(op);
        } else if self.path.is_empty() {
            if is_special_scheme(&self.scheme) {
                out.push('/');
            }
        } else {
            for seg in &self.path {
                out.push('/');
                out.push_str(seg);
            }
        }
        if let Some(ref q) = self.query {
            out.push('?');
            out.push_str(q);
        }
        if let Some(ref f) = self.fragment {
            out.push('#');
            out.push_str(f);
        }
        out
    }

    pub fn set_protocol(&mut self, val: &str) {
        let cleaned = strip_tab_newline(val);
        let raw = cleaned.split(':').next().unwrap_or("");
        if !is_valid_scheme(raw) {
            return;
        }
        let next = raw.to_ascii_lowercase();
        if is_special_scheme(&self.scheme) != is_special_scheme(&next) {
            return;
        }
        if (next == "file" && (!self.username.is_empty() || !self.password.is_empty() || self.port.is_some()))
            || (self.scheme == "file" && self.host.as_deref() == Some(""))
        {
            return;
        }
        self.scheme = next;
        if default_port(&self.scheme) == self.port {
            self.port = None;
        }
    }

    pub fn set_username(&mut self, val: &str) {
        if self.host.is_none() || self.scheme == "file" || self.host.as_deref() == Some("") {
            return;
        }
        self.username = percent_encode_str(val, encode_userinfo);
    }

    pub fn set_password(&mut self, val: &str) {
        if self.host.is_none() || self.scheme == "file" || self.host.as_deref() == Some("") {
            return;
        }
        self.password = percent_encode_str(val, encode_userinfo);
    }

    pub fn set_host(&mut self, val: &str) {
        if self.opaque_path.is_some() {
            return;
        }
        let cleaned = strip_tab_newline(val);
        let special = is_special_scheme(&self.scheme);
        let (h_raw, p_raw) = if cleaned.starts_with('[') {
            match cleaned.find(']') {
                Some(end) => {
                    let after = &cleaned[end + 1..];
                    if after.is_empty() {
                        (cleaned.as_ref(), None)
                    } else if let Some(p) = after.strip_prefix(':') {
                        (&cleaned[..=end], Some(p))
                    } else {
                        return;
                    }
                }
                None => return,
            }
        } else if let Some(c) = cleaned.rfind(':') {
            (&cleaned[..c], Some(&cleaned[c + 1..]))
        } else {
            (cleaned.as_ref(), None)
        };
        if let Ok(h) = parse_host(h_raw, special) {
            if special && h.is_empty() && self.scheme != "file" {
                return;
            }
            if let Some(ps) = p_raw {
                if ps.is_empty() {
                    self.port = None;
                } else if ps.bytes().all(|b| b.is_ascii_digit())
                    && let Ok(n) = ps.parse::<u16>()
                {
                    self.port = if default_port(&self.scheme) == Some(n) {
                        None
                    } else {
                        Some(n)
                    };
                } else {
                    return;
                }
            }
            self.host = Some(h);
        }
    }

    pub fn set_hostname(&mut self, val: &str) {
        if self.opaque_path.is_some() {
            return;
        }
        let cleaned = strip_tab_newline(val);
        let special = is_special_scheme(&self.scheme);
        if let Ok(h) = parse_host(&cleaned, special) {
            if special && h.is_empty() && self.scheme != "file" {
                return;
            }
            self.host = Some(h);
        }
    }

    pub fn set_port(&mut self, val: &str) {
        if self.host.is_none() || self.host.as_deref() == Some("") || self.scheme == "file" {
            return;
        }
        let cleaned = strip_tab_newline(val);
        if cleaned.is_empty() {
            self.port = None;
            return;
        }
        let digits: String = cleaned.chars().take_while(|c| c.is_ascii_digit()).collect();
        if digits.is_empty() {
            return;
        }
        if let Ok(n) = digits.parse::<u16>() {
            self.port = if default_port(&self.scheme) == Some(n) {
                None
            } else {
                Some(n)
            };
        }
    }

    pub fn set_pathname(&mut self, val: &str) {
        if self.opaque_path.is_some() {
            return;
        }
        let cleaned = strip_tab_newline(val);
        let special = is_special_scheme(&self.scheme);
        self.path.clear();
        let trimmed = cleaned.strip_prefix('/').unwrap_or(&cleaned);
        push_path_segments(&mut self.path, trimmed, special);
    }

    pub fn set_search(&mut self, val: &str) {
        let cleaned = strip_tab_newline(val);
        if cleaned.is_empty() {
            self.query = None;
            return;
        }
        let raw = cleaned.strip_prefix('?').unwrap_or(&cleaned);
        let special = is_special_scheme(&self.scheme);
        self.query = Some(percent_encode_str(
            raw,
            if special { encode_special_query } else { encode_query },
        ));
    }

    pub fn set_hash(&mut self, val: &str) {
        let cleaned = strip_tab_newline(val);
        if cleaned.is_empty() {
            self.fragment = None;
            return;
        }
        let raw = cleaned.strip_prefix('#').unwrap_or(&cleaned);
        self.fragment = Some(percent_encode_str(raw, encode_fragment));
    }
}

fn percent_decode_lossy(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut raw = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%'
            && i + 2 < bytes.len()
            && let (Some(h1), Some(h2)) = (
                (bytes[i + 1] as char).to_digit(16),
                (bytes[i + 2] as char).to_digit(16),
            )
        {
            raw.push(((h1 << 4) | h2) as u8);
            i += 3;
            continue;
        }
        raw.push(bytes[i]);
        i += 1;
    }
    String::from_utf8_lossy(&raw).into_owned()
}

/// Decode a single `application/x-www-form-urlencoded` component (`+` -> space, `%XX` -> UTF-8).
pub fn decode_urlencoded_component(s: &str) -> Cow<'_, str> {
    let bytes = s.as_bytes();
    if !bytes.iter().any(|&b| b == b'+' || b == b'%') {
        return Cow::Borrowed(s);
    }
    let mut raw = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'+' {
            raw.push(b' ');
            i += 1;
        } else if b == b'%'
            && i + 2 < bytes.len()
            && let (Some(h1), Some(h2)) = (
                (bytes[i + 1] as char).to_digit(16),
                (bytes[i + 2] as char).to_digit(16),
            )
        {
            raw.push(((h1 << 4) | h2) as u8);
            i += 3;
        } else {
            raw.push(b);
            i += 1;
        }
    }
    Cow::Owned(String::from_utf8_lossy(&raw).into_owned())
}

/// Decode an `application/x-www-form-urlencoded` string (`+` -> space, `%XX` -> UTF-8).
pub fn parse_urlencoded(input: &str) -> Vec<(String, String)> {
    let s = input.strip_prefix('?').unwrap_or(input);
    if s.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    for part in s.split('&') {
        if part.is_empty() {
            continue;
        }
        let (k_raw, v_raw) = match part.find('=') {
            Some(i) => (&part[..i], &part[i + 1..]),
            None => (part, ""),
        };
        out.push((
            decode_urlencoded_component(k_raw).into_owned(),
            decode_urlencoded_component(v_raw).into_owned(),
        ));
    }
    out
}

/// Encode a single component per WHATWG `application/x-www-form-urlencoded` directly into `out`.
pub fn form_urlencode_into(out: &mut String, s: &str) {
    for &b in s.as_bytes() {
        if b == b' ' {
            out.push('+');
        } else if b.is_ascii_alphanumeric() || matches!(b, b'*' | b'-' | b'.' | b'_') {
            out.push(b as char);
        } else {
            pct_encode_byte(out, b);
        }
    }
}

/// Encode a single component per WHATWG `application/x-www-form-urlencoded`, borrowing when already safe.
pub fn form_urlencode_cow(s: &str) -> Cow<'_, str> {
    if s.bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'*' | b'-' | b'.' | b'_'))
    {
        return Cow::Borrowed(s);
    }
    let mut out = String::with_capacity(s.len() + 8);
    form_urlencode_into(&mut out, s);
    Cow::Owned(out)
}

/// Canonicalize a raw query string into `application/x-www-form-urlencoded` in a single pass.
pub fn canonicalize_urlencoded(input: &str) -> String {
    let s = input.strip_prefix('?').unwrap_or(input);
    if s.is_empty() {
        return String::new();
    }
    let mut out = String::with_capacity(s.len() + 8);
    let mut first = true;
    for part in s.split('&') {
        if part.is_empty() {
            continue;
        }
        if !first {
            out.push('&');
        }
        first = false;
        let (k_raw, v_raw) = match part.find('=') {
            Some(i) => (&part[..i], &part[i + 1..]),
            None => (part, ""),
        };
        let k = decode_urlencoded_component(k_raw);
        let v = decode_urlencoded_component(v_raw);
        form_urlencode_into(&mut out, &k);
        out.push('=');
        form_urlencode_into(&mut out, &v);
    }
    out
}

/// Serialize `URLSearchParams` pairs to `application/x-www-form-urlencoded`.
pub fn serialize_urlencoded(pairs: &[(String, String)]) -> String {
    let cap: usize = pairs.iter().map(|(k, v)| k.len() + v.len() + 2).sum();
    let mut out = String::with_capacity(cap);
    for (i, (k, v)) in pairs.iter().enumerate() {
        if i > 0 {
            out.push('&');
        }
        form_urlencode_into(&mut out, k);
        out.push('=');
        form_urlencode_into(&mut out, v);
    }
    out
}
