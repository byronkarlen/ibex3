//! Structured error types shared across `ibex-web-data` validators and codecs.
//!
//! @ref LLP 0010#layer-1-shared-pure-rust-web-data-core-cratesibex-web-data — shared WebDataError mapping cleanly to WebIDL / DOMException kinds

use std::fmt;

/// WebIDL / DOMException error category corresponding to a [`WebDataError`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum WebErrorKind {
    TypeError,
    RangeError,
    SyntaxError,
    InvalidAccessError,
}

/// Validation, guard, or codec error returned by `ibex-web-data`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WebDataError {
    /// Invalid HTTP header name (empty, non-ByteString, or non-`tchar`).
    InvalidHeaderName(String),
    /// Invalid HTTP header value (non-ByteString or interior NUL/CR/LF).
    InvalidHeaderValue(String),
    /// Attempted to mutate a [`Headers`](crate::Headers) with `HeaderGuard::Immutable`.
    ImmutableHeaders,
    /// Malformed `multipart/form-data` Content-Type or body.
    InvalidMultipart(String),
    /// Invalid HTTP method token.
    InvalidMethod(String),
    /// Forbidden HTTP method (`CONNECT`, `TRACE`, or `TRACK`).
    ForbiddenMethod(String),
    /// HTTP response status outside `200..=599`.
    InvalidStatus(u16),
    /// Invalid HTTP status reason phrase.
    InvalidStatusText(String),
    /// Request method (`GET` or `HEAD`) cannot carry a body.
    BodyNotAllowed(String),
    /// Null-body HTTP status (`101`, `103`, `204`, `205`, `304`) cannot carry a body.
    NullBodyStatus(u16),
    /// Invalid redirect mode string.
    InvalidRedirectMode(String),
    /// Invalid or empty HTTP URL.
    InvalidUrl(String),
    /// DOMException `SyntaxError` (e.g., invalid WebSocket URL, close reason > 123 bytes, invalid/duplicate subprotocols).
    SyntaxError(String),
    /// DOMException `InvalidAccessError` (e.g., invalid WebSocket close code).
    InvalidAccessError(String),
}

impl WebDataError {
    /// Returns the WebIDL / DOMException error kind for JS bindings.
    pub fn kind(&self) -> WebErrorKind {
        match self {
            Self::InvalidHeaderName(_)
            | Self::InvalidHeaderValue(_)
            | Self::ImmutableHeaders
            | Self::InvalidMultipart(_)
            | Self::InvalidMethod(_)
            | Self::ForbiddenMethod(_)
            | Self::InvalidStatusText(_)
            | Self::BodyNotAllowed(_)
            | Self::NullBodyStatus(_)
            | Self::InvalidRedirectMode(_)
            | Self::InvalidUrl(_) => WebErrorKind::TypeError,
            Self::InvalidStatus(_) => WebErrorKind::RangeError,
            Self::SyntaxError(_) => WebErrorKind::SyntaxError,
            Self::InvalidAccessError(_) => WebErrorKind::InvalidAccessError,
        }
    }
}

impl fmt::Display for WebDataError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidHeaderName(name) => write!(f, "Invalid header name: {name:?}"),
            Self::InvalidHeaderValue(msg) => write!(f, "Invalid header value: {msg}"),
            Self::ImmutableHeaders => write!(f, "Headers are immutable"),
            Self::InvalidMultipart(msg) => write!(f, "Invalid multipart/form-data: {msg}"),
            Self::InvalidMethod(m) => write!(f, "Invalid HTTP method: {m:?}"),
            Self::ForbiddenMethod(m) => write!(f, "Forbidden HTTP method: {m:?}"),
            Self::InvalidStatus(s) => {
                write!(f, "Invalid HTTP status {s}: must be in range 200..=599")
            }
            Self::InvalidStatusText(msg) => write!(f, "Invalid HTTP status text: {msg}"),
            Self::BodyNotAllowed(m) => write!(f, "Request with {m} method cannot have a body"),
            Self::NullBodyStatus(s) => {
                write!(f, "Response with null-body status {s} cannot have a body")
            }
            Self::InvalidRedirectMode(m) => write!(f, "Invalid redirect mode: {m:?}"),
            Self::InvalidUrl(msg) => write!(f, "Invalid URL: {msg}"),
            Self::SyntaxError(msg) => write!(f, "{msg}"),
            Self::InvalidAccessError(msg) => write!(f, "{msg}"),
        }
    }
}

impl std::error::Error for WebDataError {}
