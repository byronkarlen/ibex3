//! WHATWG WebSockets & RFC 6455 URL, close-frame, subprotocol validators, and [`WsMessage`].
//!
//! @ref LLP 0010#layer-1-shared-pure-rust-web-data-core-cratesibex-web-data — WebSocket URL normalization, close code/reason/protocol validators, and WsMessage

use std::collections::HashSet;

use crate::error::WebDataError;
use crate::is_http_token;
use crate::shared_bytes::SharedBytes;

/// Parses and normalizes a WebSocket URL per WHATWG WebSockets §9.3.
///
/// - Normalizes `http:` -> `ws:` and `https:` -> `wss:`, accepts `ws:` / `wss:` (ASCII case-insensitive).
/// - Rejects any other scheme with [`WebDataError::SyntaxError`].
/// - Rejects any URL containing a `#fragment` (even an empty `#`) with [`WebDataError::SyntaxError`].
/// - Validates authority (non-empty host, valid optional `u16` port), lowercases scheme & ASCII host,
///   strips default ports (`:80` for `ws`, `:443` for `wss`), and ensures a leading `/` path.
pub fn parse_ws_url(raw: &str) -> Result<String, WebDataError> {
    // Strip leading/trailing C0 controls & space (0x00..=0x20) and remove ASCII tab/CR/LF per WHATWG URL.
    let trimmed = raw.trim_matches(|c: char| (c as u32) <= 0x20);
    let cleaned: String = trimmed
        .chars()
        .filter(|&c| !matches!(c, '\t' | '\n' | '\r'))
        .collect();

    if cleaned.contains('#') {
        return Err(WebDataError::SyntaxError(
            "WebSocket URL must not contain a fragment ('#')".to_owned(),
        ));
    }

    let Some((raw_scheme, after_colon)) = cleaned.split_once(':') else {
        return Err(WebDataError::SyntaxError(format!(
            "Invalid WebSocket URL (missing scheme): {raw:?}"
        )));
    };

    let (scheme, default_port): (&str, u16) = if raw_scheme.eq_ignore_ascii_case("ws")
        || raw_scheme.eq_ignore_ascii_case("http")
    {
        ("ws", 80)
    } else if raw_scheme.eq_ignore_ascii_case("wss") || raw_scheme.eq_ignore_ascii_case("https") {
        ("wss", 443)
    } else {
        return Err(WebDataError::SyntaxError(format!(
            "Unsupported WebSocket URL scheme: {raw_scheme:?}"
        )));
    };

    let Some(after_slashes) = after_colon.strip_prefix("//") else {
        return Err(WebDataError::SyntaxError(format!(
            "WebSocket URL missing '//' authority delimiter: {raw:?}"
        )));
    };

    // Split authority from path/query at first '/', '\', or '?' (WHATWG special URL rule)
    let auth_end = after_slashes
        .find(['/', '\\', '?'])
        .unwrap_or(after_slashes.len());
    let authority = &after_slashes[..auth_end];
    let raw_pq = &after_slashes[auth_end..];
    // Normalize '\' to '/' in path segment (before '?') per WHATWG special URL rules
    let path_and_query: String = match raw_pq.find('?') {
        Some(q) => format!("{}{}", raw_pq[..q].replace('\\', "/"), &raw_pq[q..]),
        None => raw_pq.replace('\\', "/"),
    };
    let path_and_query = path_and_query.as_str();

    if authority.is_empty() {
        return Err(WebDataError::SyntaxError(
            "WebSocket URL has empty host".to_owned(),
        ));
    }

    // Separate optional userinfo@host[:port]
    let (userinfo, hostport) = match authority.rsplit_once('@') {
        Some((u, hp)) => (Some(u), hp),
        None => (None, authority),
    };

    let (host, port_opt) = parse_host_and_port(hostport)?;
    if host.is_empty() {
        return Err(WebDataError::SyntaxError(
            "WebSocket URL has empty host".to_owned(),
        ));
    }

    let mut out = String::with_capacity(cleaned.len() + 2);
    out.push_str(scheme);
    out.push_str("://");
    if let Some(u) = userinfo {
        out.push_str(u);
        out.push('@');
    }
    out.push_str(&host.to_ascii_lowercase());
    if let Some(port) = port_opt
        && port != default_port
    {
        out.push(':');
        out.push_str(&port.to_string());
    }

    if path_and_query.is_empty() {
        out.push('/');
    } else if path_and_query.starts_with('?') {
        out.push('/');
        out.push_str(path_and_query);
    } else {
        out.push_str(path_and_query);
    }

    Ok(out)
}

fn parse_host_and_port(hostport: &str) -> Result<(&str, Option<u16>), WebDataError> {
    if hostport.starts_with('[') {
        let Some(close_bracket) = hostport.find(']') else {
            return Err(WebDataError::SyntaxError(
                "WebSocket URL has unterminated IPv6 literal".to_owned(),
            ));
        };
        let host = &hostport[..=close_bracket];
        if host.len() <= 2 {
            return Err(WebDataError::SyntaxError(
                "WebSocket URL has empty IPv6 host".to_owned(),
            ));
        }
        let rest = &hostport[close_bracket + 1..];
        if rest.is_empty() {
            return Ok((host, None));
        }
        let Some(port_str) = rest.strip_prefix(':') else {
            return Err(WebDataError::SyntaxError(
                "WebSocket URL has unexpected characters after IPv6 literal".to_owned(),
            ));
        };
        return Ok((host, parse_optional_port(port_str)?));
    }

    if let Some((host, port_str)) = hostport.rsplit_once(':') {
        if host.contains(':') {
            return Err(WebDataError::SyntaxError(
                "WebSocket URL has unbracketed IPv6 host or multiple colons".to_owned(),
            ));
        }
        if host.contains([' ', '\t', '\r', '\n']) {
            return Err(WebDataError::SyntaxError(
                "WebSocket URL host contains whitespace".to_owned(),
            ));
        }
        return Ok((host, parse_optional_port(port_str)?));
    }

    if hostport.contains([' ', '\t', '\r', '\n']) {
        return Err(WebDataError::SyntaxError(
            "WebSocket URL host contains whitespace".to_owned(),
        ));
    }
    Ok((hostport, None))
}

fn parse_optional_port(port_str: &str) -> Result<Option<u16>, WebDataError> {
    if port_str.is_empty() {
        return Ok(None);
    }
    if !port_str.bytes().all(|b| b.is_ascii_digit()) {
        return Err(WebDataError::SyntaxError(format!(
            "Invalid WebSocket URL port: {port_str:?}"
        )));
    }
    let port: u16 = port_str.parse().map_err(|_| {
        WebDataError::SyntaxError(format!("WebSocket URL port out of range: {port_str:?}"))
    })?;
    Ok(Some(port))
}

/// Validates a WebSocket close code per WHATWG WebSockets §9.3 (`WebSocket.prototype.close`).
///
/// Permits `1000` (Normal Closure) or `3000..=4999`; rejects all others with
/// [`WebDataError::InvalidAccessError`].
#[inline]
pub fn validate_ws_close_code(code: u16) -> Result<(), WebDataError> {
    if code == 1000 || (3000..=4999).contains(&code) {
        Ok(())
    } else {
        Err(WebDataError::InvalidAccessError(format!(
            "Invalid WebSocket close code {code}: must be 1000 or in 3000..=4999"
        )))
    }
}

/// Validates a WebSocket close reason per WHATWG WebSockets §9.3.
///
/// Rejects reasons longer than 123 UTF-8 bytes with [`WebDataError::SyntaxError`].
#[inline]
pub fn validate_ws_close_reason(reason: &str) -> Result<(), WebDataError> {
    if reason.len() > 123 {
        Err(WebDataError::SyntaxError(format!(
            "WebSocket close reason is {} UTF-8 bytes (max 123)",
            reason.len()
        )))
    } else {
        Ok(())
    }
}

/// Validates a list of WebSocket subprotocols per WHATWG WebSockets §9.3 & RFC 6455 §4.1.
///
/// Every protocol must be a valid non-empty RFC 9110 `token` (`1*tchar`), and no protocol
/// may appear more than once (ASCII case-insensitively). Rejects violations with
/// [`WebDataError::SyntaxError`].
pub fn validate_ws_protocols(protocols: &[String]) -> Result<(), WebDataError> {
    let mut seen: HashSet<String> = HashSet::with_capacity(protocols.len());
    for proto in protocols {
        if !is_http_token(proto) {
            return Err(WebDataError::SyntaxError(format!(
                "Invalid WebSocket subprotocol token: {proto:?}"
            )));
        }
        let lower = proto.to_ascii_lowercase();
        if !seen.insert(lower) {
            return Err(WebDataError::SyntaxError(format!(
                "Duplicate WebSocket subprotocol: {proto:?}"
            )));
        }
    }
    Ok(())
}

/// A WebSocket application message (UTF-8 text or binary [`SharedBytes`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WsMessage {
    Text(String),
    Binary(SharedBytes),
}

impl WsMessage {
    /// Creates a UTF-8 text message.
    #[inline]
    pub fn text(s: impl Into<String>) -> Self {
        Self::Text(s.into())
    }

    /// Creates a binary message.
    #[inline]
    pub fn binary(bytes: impl Into<SharedBytes>) -> Self {
        Self::Binary(bytes.into())
    }

    /// Returns the text payload if this is [`WsMessage::Text`].
    #[inline]
    pub fn as_text(&self) -> Option<&str> {
        match self {
            Self::Text(s) => Some(s.as_str()),
            Self::Binary(_) => None,
        }
    }

    /// Returns the binary payload if this is [`WsMessage::Binary`].
    #[inline]
    pub fn as_binary(&self) -> Option<&SharedBytes> {
        match self {
            Self::Binary(b) => Some(b),
            Self::Text(_) => None,
        }
    }

    /// Returns the byte length of the message payload.
    #[inline]
    pub fn byte_len(&self) -> usize {
        match self {
            Self::Text(s) => s.len(),
            Self::Binary(b) => b.len(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::error::WebErrorKind;

    #[test]
    fn ws_url_normalization_and_validation() {
        assert_eq!(
            parse_ws_url("ws://example.com/chat").unwrap(),
            "ws://example.com/chat"
        );
        assert_eq!(
            parse_ws_url("wss://example.com/chat").unwrap(),
            "wss://example.com/chat"
        );
        assert_eq!(
            parse_ws_url("http://example.com/chat").unwrap(),
            "ws://example.com/chat"
        );
        assert_eq!(
            parse_ws_url("https://example.com/chat").unwrap(),
            "wss://example.com/chat"
        );
        assert_eq!(
            parse_ws_url("HTTP://EXAMPLE.COM:80/chat").unwrap(),
            "ws://example.com/chat"
        );
        assert_eq!(
            parse_ws_url("HTTPS://Example.Com:443").unwrap(),
            "wss://example.com/"
        );
        assert_eq!(
            parse_ws_url("ws://localhost:8080?a=1").unwrap(),
            "ws://localhost:8080/?a=1"
        );
        assert_eq!(
            parse_ws_url("ws://[::1]:9000/ws").unwrap(),
            "ws://[::1]:9000/ws"
        );
        assert_eq!(
            parse_ws_url("  ws://user:pass@example.com/ws  ").unwrap(),
            "ws://user:pass@example.com/ws"
        );

        // Fragments (even empty '#'), unsupported schemes, missing hosts, bad ports must fail
        for bad in [
            "ws://example.com/chat#frag",
            "ws://example.com/chat#",
            "ftp://example.com/chat",
            "file:///etc/passwd",
            "javascript:alert(1)",
            "not-a-url",
            "ws://",
            "ws:///path",
            "ws://:8080/path",
            "ws://example.com:99999/ws",
            "ws://example.com:abc/ws",
            "ws://[::1/ws",
            "ws://[]/ws",
        ] {
            let err = parse_ws_url(bad).unwrap_err();
            assert_eq!(err.kind(), WebErrorKind::SyntaxError, "url={bad:?}");
        }
    }

    #[test]
    fn ws_close_code_validation() {
        for ok in [1000, 3000, 3001, 4000, 4999] {
            assert!(validate_ws_close_code(ok).is_ok(), "code={ok}");
        }
        for bad in [0, 999, 1001, 1002, 1005, 1006, 1015, 2999, 5000, 65535] {
            let err = validate_ws_close_code(bad).unwrap_err();
            assert_eq!(err.kind(), WebErrorKind::InvalidAccessError, "code={bad}");
        }
    }

    #[test]
    fn ws_close_reason_validation() {
        assert!(validate_ws_close_reason("").is_ok());
        assert!(validate_ws_close_reason(&"a".repeat(123)).is_ok());
        let err = validate_ws_close_reason(&"a".repeat(124)).unwrap_err();
        assert_eq!(err.kind(), WebErrorKind::SyntaxError);

        // Multi-byte UTF-8: 41 * 3 = 123 bytes OK; 42 * 3 = 126 bytes rejected
        assert!(validate_ws_close_reason(&"あ".repeat(41)).is_ok());
        assert_eq!(
            validate_ws_close_reason(&"あ".repeat(42))
                .unwrap_err()
                .kind(),
            WebErrorKind::SyntaxError
        );
        // 30 * 4 = 120 bytes OK; 31 * 4 = 124 bytes rejected
        assert!(validate_ws_close_reason(&"🦀".repeat(30)).is_ok());
        assert_eq!(
            validate_ws_close_reason(&"🦀".repeat(31))
                .unwrap_err()
                .kind(),
            WebErrorKind::SyntaxError
        );
    }

    #[test]
    fn ws_protocols_validation() {
        assert!(validate_ws_protocols(&[]).is_ok());
        assert!(
            validate_ws_protocols(&["chat".to_owned(), "superchat".to_owned(), "v1.0".to_owned()])
                .is_ok()
        );

        // Duplicates (exact and ASCII case-insensitive) rejected
        for dup in [
            vec!["chat".to_owned(), "chat".to_owned()],
            vec!["chat".to_owned(), "CHAT".to_owned()],
        ] {
            let err = validate_ws_protocols(&dup).unwrap_err();
            assert_eq!(err.kind(), WebErrorKind::SyntaxError);
        }

        // Invalid tokens rejected
        for bad in ["", "bad proto", "a,b", "a/b", "a:b", "café", "a\r\nb"] {
            let err = validate_ws_protocols(&[bad.to_owned()]).unwrap_err();
            assert_eq!(err.kind(), WebErrorKind::SyntaxError, "proto={bad:?}");
        }
    }

    #[test]
    fn ws_message_helpers() {
        let t = WsMessage::text("hello");
        assert_eq!(t.as_text(), Some("hello"));
        assert!(t.as_binary().is_none());
        assert_eq!(t.byte_len(), 5);

        let b = WsMessage::binary(vec![1u8, 2, 3]);
        assert!(b.as_text().is_none());
        assert_eq!(b.as_binary().unwrap().as_slice(), &[1, 2, 3]);
        assert_eq!(b.byte_len(), 3);
    }
}
