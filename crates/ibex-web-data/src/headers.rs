//! WHATWG Fetch §2.2 & RFC 9110 `Headers` container and borrowed-slice validators.
//!
//! @ref LLP 0010#layer-1-shared-pure-rust-web-data-core-cratesibex-web-data — Headers, HeaderGuard, and RFC 9110 header validators

use std::collections::BTreeMap;

use crate::error::WebDataError;
use crate::is_http_token;

/// Guard controlling which mutations are permitted on a [`Headers`] list
/// per WHATWG Fetch §2.2.2.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum HeaderGuard {
    #[default]
    None,
    Immutable,
    Request,
    RequestNoCors,
    Response,
}

/// Returns `true` iff every character in `s` fits in a WebIDL `ByteString` (`<= 0xFF`).
#[inline]
pub fn is_byte_string(s: &str) -> bool {
    s.chars().all(|c| (c as u32) <= 0xFF)
}

/// Validates an HTTP header name per WHATWG Fetch §2.2 / RFC 9110 `token` (`1*tchar`)
/// and returns its ASCII-lowercased form.
pub fn validate_header_name(name: &str) -> Result<String, WebDataError> {
    if !is_http_token(name) {
        return Err(WebDataError::InvalidHeaderName(name.to_owned()));
    }
    Ok(name.to_ascii_lowercase())
}

/// Normalizes and validates an HTTP header value per WHATWG Fetch §2.2.
///
/// 1. Rejects strings containing any character `> 0xFF` (non-`ByteString`).
/// 2. Trims leading and trailing HTTP whitespace (`0x09`, `0x0A`, `0x0D`, `0x20`).
/// 3. Rejects any remaining `0x00` (NUL), `0x0A` (LF), or `0x0D` (CR).
pub fn normalize_header_value(value: &str) -> Result<String, WebDataError> {
    if !is_byte_string(value) {
        return Err(WebDataError::InvalidHeaderValue(
            "value contains character outside ByteString range (> 0xFF)".to_owned(),
        ));
    }
    let trimmed = value.trim_matches(|c| matches!(c, '\t' | '\n' | '\r' | ' '));
    if trimmed.bytes().any(|b| matches!(b, 0x00 | 0x0A | 0x0D)) {
        return Err(WebDataError::InvalidHeaderValue(
            "value contains NUL or interior CR/LF byte".to_owned(),
        ));
    }
    Ok(trimmed.to_owned())
}

/// Returns `true` if `(name, value)` is a forbidden request-header per WHATWG Fetch §2.2.
///
/// `name` is matched ASCII case-insensitively.
pub fn is_forbidden_request_header(name: &str, value: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    if matches!(
        lower.as_str(),
        "accept-charset"
            | "accept-encoding"
            | "access-control-request-headers"
            | "access-control-request-method"
            | "connection"
            | "content-length"
            | "cookie"
            | "cookie2"
            | "date"
            | "dnt"
            | "expect"
            | "host"
            | "keep-alive"
            | "origin"
            | "referer"
            | "set-cookie"
            | "te"
            | "trailer"
            | "transfer-encoding"
            | "upgrade"
            | "via"
    ) {
        return true;
    }
    if lower.starts_with("proxy-") || lower.starts_with("sec-") {
        return true;
    }
    if matches!(
        lower.as_str(),
        "x-http-method" | "x-http-method-override" | "x-method-override"
    ) {
        for part in value.split(',') {
            let trimmed = part.trim_matches(|c| matches!(c, '\t' | '\n' | '\r' | ' '));
            if trimmed.eq_ignore_ascii_case("CONNECT")
                || trimmed.eq_ignore_ascii_case("TRACE")
                || trimmed.eq_ignore_ascii_case("TRACK")
            {
                return true;
            }
        }
    }
    false
}

/// Returns `true` if `name` is a forbidden response-header name (`set-cookie` or `set-cookie2`).
pub fn is_forbidden_response_header_name(name: &str) -> bool {
    name.eq_ignore_ascii_case("set-cookie") || name.eq_ignore_ascii_case("set-cookie2")
}

fn is_cors_unsafe_request_header_byte(b: u8) -> bool {
    (b < 0x20 && b != 0x09)
        || b == 0x7F
        || matches!(
            b,
            b'"' | b'(' | b')' | b':' | b'<' | b'>' | b'?' | b'@' | b'[' | b'\\' | b']' | b'{' | b'}'
        )
}

fn is_no_cors_safelisted_name(lower_name: &str) -> bool {
    matches!(
        lower_name,
        "accept" | "accept-language" | "content-language" | "content-type"
    )
}

/// Returns `true` if `(name, value)` is a no-CORS-safelisted request-header per WHATWG Fetch §2.2.
pub fn is_no_cors_safelisted_request_header(name: &str, value: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    if !is_no_cors_safelisted_name(&lower) {
        return false;
    }
    // Check ByteString byte length <= 128 (each char <= 0xFF corresponds to 1 byte in Fetch)
    if value.chars().count() > 128 {
        return false;
    }
    match lower.as_str() {
        "accept" => value.chars().all(|c| {
            let cp = c as u32;
            cp <= 0xFF && !is_cors_unsafe_request_header_byte(cp as u8)
        }),
        "accept-language" | "content-language" => value.bytes().all(|b| {
            b.is_ascii_alphanumeric()
                || matches!(b, b' ' | b'*' | b',' | b'-' | b'.' | b';' | b'=')
        }),
        "content-type" => {
            if value.chars().any(|c| {
                let cp = c as u32;
                cp > 0xFF || is_cors_unsafe_request_header_byte(cp as u8)
            }) {
                return false;
            }
            let essence = value
                .split(';')
                .next()
                .unwrap_or("")
                .trim_matches(|c| matches!(c, '\t' | '\n' | '\r' | ' '))
                .to_ascii_lowercase();
            matches!(
                essence.as_str(),
                "application/x-www-form-urlencoded" | "multipart/form-data" | "text/plain"
            )
        }
        _ => false,
    }
}

/// WHATWG Fetch `Headers` list with guard enforcement and `set-cookie` preservation.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Headers {
    entries: Vec<(String, String)>,
    guard: HeaderGuard,
}

impl Headers {
    /// Creates an empty [`Headers`] with [`HeaderGuard::None`].
    #[inline]
    pub fn new() -> Self {
        Self {
            entries: Vec::new(),
            guard: HeaderGuard::None,
        }
    }

    /// Creates an empty [`Headers`] with the specified [`HeaderGuard`].
    #[inline]
    pub fn with_guard(guard: HeaderGuard) -> Self {
        Self {
            entries: Vec::new(),
            guard,
        }
    }

    /// Returns the current [`HeaderGuard`].
    #[inline]
    pub fn guard(&self) -> HeaderGuard {
        self.guard
    }

    /// Updates the [`HeaderGuard`] (e.g., locking down a response's headers to [`HeaderGuard::Immutable`]).
    #[inline]
    pub fn set_guard(&mut self, guard: HeaderGuard) {
        self.guard = guard;
    }

    /// Appends a `(name, value)` header entry per WHATWG Fetch §2.2.2.
    pub fn append(&mut self, name: &str, value: &str) -> Result<(), WebDataError> {
        let norm_name = validate_header_name(name)?;
        let norm_value = normalize_header_value(value)?;

        match self.guard {
            HeaderGuard::Immutable => return Err(WebDataError::ImmutableHeaders),
            HeaderGuard::Request => {
                if is_forbidden_request_header(&norm_name, &norm_value) {
                    return Ok(());
                }
            }
            HeaderGuard::RequestNoCors => {
                let combined = match self.get_normalized(&norm_name) {
                    Some(existing) => format!("{existing}, {norm_value}"),
                    None => norm_value.clone(),
                };
                if !is_no_cors_safelisted_request_header(&norm_name, &combined) {
                    return Ok(());
                }
            }
            HeaderGuard::Response => {
                if is_forbidden_response_header_name(&norm_name) {
                    return Ok(());
                }
            }
            HeaderGuard::None => {}
        }

        self.entries.push((norm_name, norm_value));
        Ok(())
    }

    /// Sets a `(name, value)` header entry, replacing the first matching entry in-place
    /// and removing any subsequent duplicates per WHATWG Fetch §2.2.2.
    pub fn set(&mut self, name: &str, value: &str) -> Result<(), WebDataError> {
        let norm_name = validate_header_name(name)?;
        let norm_value = normalize_header_value(value)?;

        match self.guard {
            HeaderGuard::Immutable => return Err(WebDataError::ImmutableHeaders),
            HeaderGuard::Request => {
                if is_forbidden_request_header(&norm_name, &norm_value) {
                    return Ok(());
                }
            }
            HeaderGuard::RequestNoCors => {
                if !is_no_cors_safelisted_request_header(&norm_name, &norm_value) {
                    return Ok(());
                }
            }
            HeaderGuard::Response => {
                if is_forbidden_response_header_name(&norm_name) {
                    return Ok(());
                }
            }
            HeaderGuard::None => {}
        }

        let mut replaced = false;
        let mut i = 0;
        while i < self.entries.len() {
            if self.entries[i].0 == norm_name {
                if !replaced {
                    self.entries[i].1 = norm_value.clone();
                    replaced = true;
                    i += 1;
                } else {
                    self.entries.remove(i);
                }
            } else {
                i += 1;
            }
        }
        if !replaced {
            self.entries.push((norm_name, norm_value));
        }
        Ok(())
    }

    /// Deletes all entries matching `name` per WHATWG Fetch §2.2.2.
    pub fn delete(&mut self, name: &str) -> Result<(), WebDataError> {
        let norm_name = validate_header_name(name)?;

        match self.guard {
            HeaderGuard::Immutable => return Err(WebDataError::ImmutableHeaders),
            HeaderGuard::Request => {
                if is_forbidden_request_header(&norm_name, "") {
                    return Ok(());
                }
            }
            HeaderGuard::RequestNoCors => {
                if !is_no_cors_safelisted_name(&norm_name) && norm_name != "range" {
                    return Ok(());
                }
            }
            HeaderGuard::Response => {
                if is_forbidden_response_header_name(&norm_name) {
                    return Ok(());
                }
            }
            HeaderGuard::None => {}
        }

        self.entries.retain(|(k, _)| k != &norm_name);
        Ok(())
    }

    /// Returns the combined value (joined by `", "`) for all entries matching `name`, or `None`.
    pub fn get(&self, name: &str) -> Result<Option<String>, WebDataError> {
        let norm_name = validate_header_name(name)?;
        Ok(self.get_normalized(&norm_name))
    }

    fn get_normalized(&self, norm_name: &str) -> Option<String> {
        let mut iter = self
            .entries
            .iter()
            .filter(|(k, _)| k == norm_name)
            .map(|(_, v)| v.as_str());
        let first = iter.next()?;
        let mut out = first.to_owned();
        for next in iter {
            out.push_str(", ");
            out.push_str(next);
        }
        Some(out)
    }

    /// Returns all raw, uncombined `set-cookie` values in insertion order.
    pub fn get_set_cookie(&self) -> Vec<String> {
        self.entries
            .iter()
            .filter(|(k, _)| k == "set-cookie")
            .map(|(_, v)| v.clone())
            .collect()
    }

    /// Returns `true` if at least one entry matches `name`.
    pub fn has(&self, name: &str) -> Result<bool, WebDataError> {
        let norm_name = validate_header_name(name)?;
        Ok(self.entries.iter().any(|(k, _)| k == &norm_name))
    }

    /// Returns entries sorted lexicographically by ASCII-lowercased header name per
    /// WHATWG Fetch §2.2.2: `set-cookie` entries are emitted individually in insertion
    /// order; all other duplicate header names are combined with `", "`.
    pub fn iter_sorted(&self) -> Vec<(String, String)> {
        let mut grouped: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for (k, v) in &self.entries {
            grouped.entry(k.as_str()).or_default().push(v.as_str());
        }
        let mut out = Vec::with_capacity(self.entries.len());
        for (name, values) in grouped {
            if name == "set-cookie" {
                for v in values {
                    out.push((name.to_owned(), v.to_owned()));
                }
            } else {
                out.push((name.to_owned(), values.join(", ")));
            }
        }
        out
    }

    /// Returns the raw stored `(lowercase_name, normalized_value)` entries in insertion order.
    #[inline]
    pub fn raw_entries(&self) -> &[(String, String)] {
        &self.entries
    }

    /// Returns `true` if there are no header entries.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Returns the number of raw header entries.
    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::error::WebErrorKind;

    #[test]
    fn byte_string_validation() {
        assert!(is_byte_string(""));
        assert!(is_byte_string("hello world"));
        assert!(is_byte_string("\u{0000}\u{007F}\u{0080}\u{00FF}"));
        assert!(!is_byte_string("\u{0100}"));
        assert!(!is_byte_string("café ☕"));
    }

    #[test]
    fn header_name_validation_rfc9110() {
        assert_eq!(validate_header_name("Content-Type").unwrap(), "content-type");
        assert_eq!(
            validate_header_name("!#$%&'*+-.^_`|~09AZaz").unwrap(),
            "!#$%&'*+-.^_`|~09azaz"
        );

        // Empty and delimiters / whitespace / non-ASCII must fail
        for bad in [
            "",
            " ",
            "Content Type",
            "Content-Type:",
            "X-Test\t",
            "X-Test\r",
            "X-Test\n",
            "X-Test\0",
            "X(Test)",
            "X/Test",
            "X=Test",
            "X\"Test\"",
            "X[Test]",
            "X{Test}",
            "X@Test",
            "X,Test",
            "X;Test",
            "X<Test>",
            "X?Test",
            "X\\Test",
            "X-caf\u{00E9}",
            "X-\u{0100}",
        ] {
            let err = validate_header_name(bad).unwrap_err();
            assert_eq!(err.kind(), WebErrorKind::TypeError, "name={bad:?}");
        }
    }

    #[test]
    fn header_value_normalization_and_validation() {
        assert_eq!(normalize_header_value("").unwrap(), "");
        assert_eq!(normalize_header_value("   \t\r\n  ").unwrap(), "");
        assert_eq!(normalize_header_value(" \t hello \r\n ").unwrap(), "hello");
        assert_eq!(normalize_header_value("\r\nfoo\r\n").unwrap(), "foo");
        assert_eq!(normalize_header_value("a\tb").unwrap(), "a\tb");
        // Non-HTTP whitespace like VT (0x0B), FF (0x0C), NBSP (0xA0) are NOT trimmed
        assert_eq!(normalize_header_value("\x0Bfoo\x0C").unwrap(), "\x0Bfoo\x0C");
        assert_eq!(
            normalize_header_value("\u{00A0}foo\u{00FF}").unwrap(),
            "\u{00A0}foo\u{00FF}"
        );

        // Interior CR/LF, NUL, and non-ByteString must fail
        for bad in [
            "a\nb",
            "a\rb",
            "a\r\nb",
            "a\0b",
            "\0",
            "\0foo",
            "foo\0",
            " \0 ",
            "hello\u{0100}",
            "🚀",
        ] {
            let err = normalize_header_value(bad).unwrap_err();
            assert_eq!(err.kind(), WebErrorKind::TypeError, "value={bad:?}");
        }
    }

    #[test]
    fn headers_crud_and_set_cookie_sorting() {
        let mut h = Headers::new();
        assert!(h.is_empty());
        assert_eq!(h.len(), 0);

        h.append("X-Z", " 1 ").unwrap();
        h.append("Set-Cookie", "a=1; Path=/").unwrap();
        h.append("X-A", "first").unwrap();
        h.append("SET-COOKIE", "b=2; HttpOnly").unwrap();
        h.append("x-a", "second").unwrap();

        assert_eq!(h.len(), 5);
        assert!(!h.is_empty());
        assert!(h.has("X-A").unwrap());
        assert!(!h.has("X-Missing").unwrap());
        assert_eq!(h.get("x-a").unwrap().as_deref(), Some("first, second"));
        assert_eq!(
            h.get("set-cookie").unwrap().as_deref(),
            Some("a=1; Path=/, b=2; HttpOnly")
        );
        assert_eq!(
            h.get_set_cookie(),
            vec!["a=1; Path=/".to_owned(), "b=2; HttpOnly".to_owned()]
        );

        // iter_sorted: sorted by lowercase name, set-cookie uncombined in insertion order,
        // other duplicates combined with ", "
        assert_eq!(
            h.iter_sorted(),
            vec![
                ("set-cookie".to_owned(), "a=1; Path=/".to_owned()),
                ("set-cookie".to_owned(), "b=2; HttpOnly".to_owned()),
                ("x-a".to_owned(), "first, second".to_owned()),
                ("x-z".to_owned(), "1".to_owned()),
            ]
        );

        // set replaces first occurrence in-place and removes duplicates
        h.set("X-A", "only").unwrap();
        assert_eq!(h.get("x-a").unwrap().as_deref(), Some("only"));
        assert_eq!(h.raw_entries()[2], ("x-a".to_owned(), "only".to_owned()));
        assert_eq!(h.len(), 4);

        // delete removes all occurrences
        h.delete("set-cookie").unwrap();
        assert!(!h.has("set-cookie").unwrap());
        assert!(h.get_set_cookie().is_empty());
        assert_eq!(h.len(), 2);
    }

    #[test]
    fn guard_immutable_rejects_mutations_after_syntax_check() {
        let mut h = Headers::new();
        h.append("X-Ok", "1").unwrap();
        h.set_guard(HeaderGuard::Immutable);
        assert_eq!(h.guard(), HeaderGuard::Immutable);

        assert_eq!(h.append("X-New", "2"), Err(WebDataError::ImmutableHeaders));
        assert_eq!(h.set("X-Ok", "2"), Err(WebDataError::ImmutableHeaders));
        assert_eq!(h.delete("X-Ok"), Err(WebDataError::ImmutableHeaders));
        // Syntax error still reported before guard check
        assert!(matches!(
            h.append("Bad Name", "1"),
            Err(WebDataError::InvalidHeaderName(_))
        ));
        // Reads still succeed
        assert_eq!(h.get("X-Ok").unwrap().as_deref(), Some("1"));
    }

    #[test]
    fn guard_request_response_and_no_cors() {
        let mut req = Headers::with_guard(HeaderGuard::Request);
        req.append("Host", "evil.com").unwrap();
        req.append("Sec-Fetch-Site", "same-origin").unwrap();
        req.append("Proxy-Authorization", "Basic abc").unwrap();
        req.append("X-HTTP-Method-Override", "GET, TRACE").unwrap();
        req.append("X-Custom", "ok").unwrap();
        assert!(!req.has("host").unwrap());
        assert!(!req.has("sec-fetch-site").unwrap());
        assert!(!req.has("proxy-authorization").unwrap());
        assert!(!req.has("x-http-method-override").unwrap());
        assert_eq!(req.get("x-custom").unwrap().as_deref(), Some("ok"));

        let mut res = Headers::with_guard(HeaderGuard::Response);
        res.append("Set-Cookie", "a=1").unwrap();
        res.append("Set-Cookie2", "b=2").unwrap();
        res.append("Content-Type", "text/plain").unwrap();
        assert!(!res.has("set-cookie").unwrap());
        assert!(!res.has("set-cookie2").unwrap());
        assert_eq!(res.get("content-type").unwrap().as_deref(), Some("text/plain"));

        let mut nc = Headers::with_guard(HeaderGuard::RequestNoCors);
        nc.append("Content-Type", "text/plain").unwrap();
        nc.append("Content-Type", "application/json").unwrap();
        nc.set("Content-Type", "application/json").unwrap();
        nc.append("X-Forbidden", "1").unwrap();
        assert_eq!(nc.get("content-type").unwrap().as_deref(), Some("text/plain"));
        assert!(!nc.has("x-forbidden").unwrap());

        nc.set("Content-Type", "text/plain; charset=utf-8").unwrap();
        assert_eq!(
            nc.get("content-type").unwrap().as_deref(),
            Some("text/plain; charset=utf-8")
        );
        // delete("range") is permitted on request-no-cors, while other non-safelisted names are not
        nc.set_guard(HeaderGuard::None);
        nc.set("Range", "bytes=0-10").unwrap();
        nc.set("X-Keep", "yes").unwrap();
        nc.set_guard(HeaderGuard::RequestNoCors);
        nc.delete("Range").unwrap();
        nc.delete("X-Keep").unwrap();
        assert!(!nc.has("range").unwrap());
        assert_eq!(nc.get("x-keep").unwrap().as_deref(), Some("yes"));
    }
}
