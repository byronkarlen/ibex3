//! Shared pure-Rust Web platform data structures, borrowed-slice validators, and codecs.
//!
//! Zero dependencies on `ibex-vm`, `ibex-heap`, `ibex-compile`, TLS, HTTP, or `std::fs`
//! (pure Rust `std` only). Usable directly by Rust applications, Exact3 Contract, and
//! `ibex-web-core` without pulling in VM or networking stacks.
//!
//! @ref LLP 0010#layer-1-shared-pure-rust-web-data-core-cratesibex-web-data — Layer 1 shared pure-Rust Web data core crate

pub mod error;
pub mod shared_bytes;

#[cfg(feature = "headers")]
pub mod headers;

#[cfg(feature = "blob")]
pub mod blob;

#[cfg(feature = "form-data")]
pub mod form_data;

#[cfg(feature = "http-types")]
pub mod http;

#[cfg(feature = "ws-types")]
pub mod ws;

pub use error::{WebDataError, WebErrorKind};
pub use shared_bytes::SharedBytes;

#[cfg(feature = "headers")]
pub use headers::{
    HeaderGuard, Headers, is_byte_string, is_forbidden_request_header,
    is_forbidden_response_header_name, is_no_cors_safelisted_request_header,
    normalize_header_value, validate_header_name,
};

#[cfg(feature = "blob")]
pub use blob::{Blob, BlobPart, File, normalize_line_endings, normalize_mime_type};

#[cfg(feature = "form-data")]
pub use form_data::{
    FormData, FormValue, decode_multipart, decode_multipart_shared, decode_urlencoded,
};

#[cfg(feature = "http-types")]
pub use http::{
    HttpMethod, HttpRequest, HttpResponse, RedirectMode, is_null_body_status, is_ok_status,
    is_redirect_status, validate_status, validate_status_text,
};

#[cfg(feature = "ws-types")]
pub use ws::{
    WsMessage, parse_ws_url, validate_ws_close_code, validate_ws_close_reason,
    validate_ws_protocols,
};

/// RFC 9110 §5.6.2 `tchar` (HTTP token byte).
///
/// `tchar = "!" / "#" / "$" / "%" / "&" / "'" / "*" / "+" / "-" / "." /
///          "^" / "_" / "`" / "|" / "~" / DIGIT / ALPHA`
#[cfg(any(feature = "headers", feature = "http-types", feature = "ws-types"))]
#[inline]
pub fn is_tchar(b: u8) -> bool {
    matches!(
        b,
        b'!' | b'#'
            | b'$'
            | b'%'
            | b'&'
            | b'\''
            | b'*'
            | b'+'
            | b'-'
            | b'.'
            | b'^'
            | b'_'
            | b'`'
            | b'|'
            | b'~'
            | b'0'..=b'9'
            | b'A'..=b'Z'
            | b'a'..=b'z'
    )
}

/// Returns `true` iff `s` is a non-empty RFC 9110 `token` (`1*tchar`).
#[cfg(any(feature = "headers", feature = "http-types", feature = "ws-types"))]
#[inline]
pub(crate) fn is_http_token(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(is_tchar)
}
