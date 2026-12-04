//! WHATWG Fetch §2.2 & §5 HTTP methods, status/statusText validators, and
//! [`HttpRequest`] / [`HttpResponse`] structs.
//!
//! @ref LLP 0010#layer-1-shared-pure-rust-web-data-core-cratesibex-web-data — HttpMethod, RedirectMode, status validators, HttpRequest, and HttpResponse

use std::fmt;
use std::str::FromStr;

use crate::blob::Blob;
use crate::error::WebDataError;
use crate::form_data::FormData;
use crate::headers::{Headers, is_byte_string};
use crate::is_http_token;
use crate::shared_bytes::SharedBytes;

/// Validated HTTP request method per WHATWG Fetch §2.2.1.
///
/// Standard Fetch methods (`DELETE`, `GET`, `HEAD`, `OPTIONS`, `POST`, `PUT`) are
/// normalized to ASCII uppercase; custom token methods (such as `patch` or `PROPFIND`)
/// preserve their original casing; forbidden methods (`CONNECT`, `TRACE`, `TRACK`) are rejected.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct HttpMethod(String);

impl HttpMethod {
    /// Parses and normalizes an HTTP method string per WHATWG Fetch §2.2.1.
    pub fn parse(raw: &str) -> Result<HttpMethod, WebDataError> {
        if !is_http_token(raw) {
            return Err(WebDataError::InvalidMethod(raw.to_owned()));
        }
        if raw.eq_ignore_ascii_case("CONNECT")
            || raw.eq_ignore_ascii_case("TRACE")
            || raw.eq_ignore_ascii_case("TRACK")
        {
            return Err(WebDataError::ForbiddenMethod(raw.to_owned()));
        }
        let normalized = if raw.eq_ignore_ascii_case("DELETE") {
            "DELETE".to_owned()
        } else if raw.eq_ignore_ascii_case("GET") {
            "GET".to_owned()
        } else if raw.eq_ignore_ascii_case("HEAD") {
            "HEAD".to_owned()
        } else if raw.eq_ignore_ascii_case("OPTIONS") {
            "OPTIONS".to_owned()
        } else if raw.eq_ignore_ascii_case("POST") {
            "POST".to_owned()
        } else if raw.eq_ignore_ascii_case("PUT") {
            "PUT".to_owned()
        } else {
            raw.to_owned()
        };
        Ok(Self(normalized))
    }

    #[inline]
    pub fn get() -> Self {
        Self("GET".to_owned())
    }

    #[inline]
    pub fn head() -> Self {
        Self("HEAD".to_owned())
    }

    #[inline]
    pub fn post() -> Self {
        Self("POST".to_owned())
    }

    #[inline]
    pub fn put() -> Self {
        Self("PUT".to_owned())
    }

    #[inline]
    pub fn delete() -> Self {
        Self("DELETE".to_owned())
    }

    #[inline]
    pub fn options() -> Self {
        Self("OPTIONS".to_owned())
    }

    #[inline]
    pub fn patch() -> Self {
        Self("PATCH".to_owned())
    }

    /// Returns the method token string.
    #[inline]
    pub fn as_str(&self) -> &str {
        &self.0
    }

    /// Returns `false` for `GET` and `HEAD`, `true` for all other methods per Fetch §5.4.
    #[inline]
    pub fn allows_request_body(&self) -> bool {
        !matches!(self.0.as_str(), "GET" | "HEAD")
    }
}

impl Default for HttpMethod {
    #[inline]
    fn default() -> Self {
        Self::get()
    }
}

impl AsRef<str> for HttpMethod {
    #[inline]
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl fmt::Display for HttpMethod {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl FromStr for HttpMethod {
    type Err = WebDataError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse(s)
    }
}

/// WHATWG Fetch redirect handling mode.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum RedirectMode {
    #[default]
    Follow,
    Error,
    Manual,
}

impl RedirectMode {
    /// Parses `"follow"`, `"error"`, or `"manual"`.
    pub fn parse(s: &str) -> Result<Self, WebDataError> {
        match s {
            "follow" => Ok(Self::Follow),
            "error" => Ok(Self::Error),
            "manual" => Ok(Self::Manual),
            _ => Err(WebDataError::InvalidRedirectMode(s.to_owned())),
        }
    }

    /// Returns the Fetch string representation (`"follow"`, `"error"`, or `"manual"`).
    #[inline]
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Follow => "follow",
            Self::Error => "error",
            Self::Manual => "manual",
        }
    }
}

/// Validates a `Response` constructor status code per WHATWG Fetch §5.5 (`200..=599`).
#[inline]
pub fn validate_status(status: u16) -> Result<u16, WebDataError> {
    if (200..=599).contains(&status) {
        Ok(status)
    } else {
        Err(WebDataError::InvalidStatus(status))
    }
}

/// Returns `true` if `status` is a Fetch null-body status (`101`, `103`, `204`, `205`, `304`).
#[inline]
pub fn is_null_body_status(status: u16) -> bool {
    matches!(status, 101 | 103 | 204 | 205 | 304)
}

/// Returns `true` if `status` is a Fetch redirect status (`301`, `302`, `303`, `307`, `308`).
#[inline]
pub fn is_redirect_status(status: u16) -> bool {
    matches!(status, 301 | 302 | 303 | 307 | 308)
}

/// Returns `true` if `status` is an ok status (`200..=299`).
#[inline]
pub fn is_ok_status(status: u16) -> bool {
    (200..=299).contains(&status)
}

/// Validates an HTTP reason phrase (`statusText`) per WHATWG Fetch §2.2.4 / RFC 9110:
/// must be a `ByteString` containing only `\t` (`0x09`), `0x20..=0x7E`, or `0x80..=0xFF`.
pub fn validate_status_text(s: &str) -> Result<String, WebDataError> {
    if !is_byte_string(s) {
        return Err(WebDataError::InvalidStatusText(
            "statusText contains character outside ByteString range (> 0xFF)".to_owned(),
        ));
    }
    let valid = s.chars().all(|c| {
        let cp = c as u32;
        cp == 0x09 || (0x20..=0x7E).contains(&cp) || (0x80..=0xFF).contains(&cp)
    });
    if !valid {
        return Err(WebDataError::InvalidStatusText(
            "statusText contains disallowed control character".to_owned(),
        ));
    }
    Ok(s.to_owned())
}

/// Pure-Rust HTTP request representation shared across Rust apps, Exact3 Contract, and JS `fetch()`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HttpRequest {
    pub method: HttpMethod,
    pub url: String,
    pub headers: Headers,
    pub body: Option<SharedBytes>,
    pub redirect: RedirectMode,
}

impl HttpRequest {
    /// Creates a `GET` request for `url`.
    pub fn get(url: impl Into<String>) -> Self {
        Self::request(HttpMethod::get(), url)
    }

    /// Creates a `POST` request for `url`.
    pub fn post(url: impl Into<String>) -> Self {
        Self::request(HttpMethod::post(), url)
    }

    /// Creates a request with an explicit [`HttpMethod`] and `url`.
    pub fn request(method: HttpMethod, url: impl Into<String>) -> Self {
        Self {
            method,
            url: url.into(),
            headers: Headers::new(),
            body: None,
            redirect: RedirectMode::Follow,
        }
    }

    /// Appends a validated header to this request.
    pub fn with_header(mut self, name: &str, value: &str) -> Result<Self, WebDataError> {
        self.headers.append(name, value)?;
        Ok(self)
    }

    /// Sets (replacing existing) a validated header on this request.
    pub fn with_set_header(mut self, name: &str, value: &str) -> Result<Self, WebDataError> {
        self.headers.set(name, value)?;
        Ok(self)
    }

    /// Sets the [`RedirectMode`] for this request.
    pub fn with_redirect(mut self, redirect: RedirectMode) -> Self {
        self.redirect = redirect;
        self
    }

    /// Sets a UTF-8 text body and defaults `content-type` to `text/plain;charset=UTF-8`
    /// if no `content-type` header is already set.
    pub fn with_text_body(mut self, text: impl AsRef<str>) -> Self {
        let s = text.as_ref();
        self.body = Some(SharedBytes::from_slice(s.as_bytes()));
        if !self.headers.has("content-type").unwrap_or(false) {
            let _ = self.headers.set("content-type", "text/plain;charset=UTF-8");
        }
        self
    }

    /// Sets a raw binary body without modifying headers.
    pub fn with_bytes_body(mut self, bytes: impl Into<SharedBytes>) -> Self {
        self.body = Some(bytes.into());
        self
    }

    /// Sets the body zero-copy from a [`Blob`] and sets `content-type` from the blob
    /// if non-empty and not already present.
    pub fn with_blob_body(mut self, blob: &Blob) -> Self {
        self.body = Some(blob.bytes().clone());
        if !blob.content_type().is_empty() && !self.headers.has("content-type").unwrap_or(false) {
            let _ = self.headers.set("content-type", blob.content_type());
        }
        self
    }

    /// Encodes `form` as `multipart/form-data` with `boundary`, setting the body and
    /// `content-type` (if not already present).
    pub fn with_form_data(mut self, form: &FormData, boundary: &str) -> Self {
        let (ct, bytes) = form.encode_multipart(boundary);
        self.body = Some(bytes);
        if !self.headers.has("content-type").unwrap_or(false) {
            let _ = self.headers.set("content-type", &ct);
        }
        self
    }

    /// Encodes `form` as `application/x-www-form-urlencoded`, setting the body and
    /// `content-type` (if not already present).
    pub fn with_urlencoded_form(mut self, form: &FormData) -> Self {
        let encoded = form.encode_urlencoded();
        self.body = Some(SharedBytes::from(encoded));
        if !self.headers.has("content-type").unwrap_or(false) {
            let _ = self
                .headers
                .set("content-type", "application/x-www-form-urlencoded;charset=UTF-8");
        }
        self
    }

    /// Validates invariants on this request (non-empty URL, no body on `GET`/`HEAD`).
    pub fn validate(&self) -> Result<(), WebDataError> {
        if self.url.trim().is_empty() {
            return Err(WebDataError::InvalidUrl("URL must not be empty".to_owned()));
        }
        if self.body.is_some() && !self.method.allows_request_body() {
            return Err(WebDataError::BodyNotAllowed(
                self.method.as_str().to_owned(),
            ));
        }
        Ok(())
    }
}

/// Pure-Rust HTTP response representation distinguishing a null body (`None`)
/// from a 0-byte body (`Some(SharedBytes::empty())`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HttpResponse {
    pub status: u16,
    pub status_text: String,
    pub url: String,
    pub redirected: bool,
    pub headers: Headers,
    pub body: Option<SharedBytes>,
}

impl HttpResponse {
    /// Creates and validates an [`HttpResponse`] per WHATWG Fetch §5.5.
    pub fn new(
        status: u16,
        status_text: &str,
        headers: Headers,
        body: Option<SharedBytes>,
    ) -> Result<Self, WebDataError> {
        validate_status(status)?;
        let status_text = validate_status_text(status_text)?;
        if is_null_body_status(status) && body.is_some() {
            return Err(WebDataError::NullBodyStatus(status));
        }
        Ok(Self {
            status,
            status_text,
            url: String::new(),
            redirected: false,
            headers,
            body,
        })
    }

    /// Returns `true` if `status` is in `200..=299`.
    #[inline]
    pub fn ok(&self) -> bool {
        is_ok_status(self.status)
    }

    /// Validates status, statusText, and null-body status invariants.
    pub fn validate(&self) -> Result<(), WebDataError> {
        validate_status(self.status)?;
        validate_status_text(&self.status_text)?;
        if is_null_body_status(self.status) && self.body.is_some() {
            return Err(WebDataError::NullBodyStatus(self.status));
        }
        Ok(())
    }

    /// Decodes the response body as UTF-8 (stripping leading UTF-8 BOM, U+FFFD lossy),
    /// returning `""` for a null body.
    pub fn text_utf8(&self) -> String {
        match &self.body {
            None => String::new(),
            Some(bytes) => {
                let slice = bytes.as_slice();
                let stripped = slice.strip_prefix(&[0xEF, 0xBB, 0xBF]).unwrap_or(slice);
                String::from_utf8_lossy(stripped).into_owned()
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::error::WebErrorKind;

    #[test]
    fn http_method_normalization_and_forbidden_checks() {
        // Standard Fetch methods normalize to ASCII uppercase
        for (raw, expected) in [
            ("get", "GET"),
            ("GeT", "GET"),
            ("post", "POST"),
            ("put", "PUT"),
            ("delete", "DELETE"),
            ("head", "HEAD"),
            ("options", "OPTIONS"),
        ] {
            assert_eq!(HttpMethod::parse(raw).unwrap().as_str(), expected);
        }

        // Custom tokens preserve exact case per Fetch §2.2.1
        assert_eq!(HttpMethod::parse("patch").unwrap().as_str(), "patch");
        assert_eq!(HttpMethod::parse("PATCH").unwrap().as_str(), "PATCH");
        assert_eq!(HttpMethod::parse("Purge").unwrap().as_str(), "Purge");

        // Forbidden methods rejected case-insensitively
        for forbidden in ["CONNECT", "connect", "TRACE", "trace", "TRACK", "Track"] {
            let err = HttpMethod::parse(forbidden).unwrap_err();
            assert!(matches!(err, WebDataError::ForbiddenMethod(_)));
            assert_eq!(err.kind(), WebErrorKind::TypeError);
        }

        // Invalid tokens rejected
        for invalid in ["", "GET ", "G ET", "G/ET", "GET\r\n", "héllo"] {
            let err = HttpMethod::parse(invalid).unwrap_err();
            assert!(matches!(err, WebDataError::InvalidMethod(_)));
            assert_eq!(err.kind(), WebErrorKind::TypeError);
        }

        assert!(!HttpMethod::get().allows_request_body());
        assert!(!HttpMethod::head().allows_request_body());
        assert!(HttpMethod::post().allows_request_body());
        assert!(HttpMethod::put().allows_request_body());
        assert!(HttpMethod::delete().allows_request_body());
        assert!(HttpMethod::patch().allows_request_body());
    }

    #[test]
    fn status_and_status_text_validation() {
        assert_eq!(validate_status(200).unwrap(), 200);
        assert_eq!(validate_status(599).unwrap(), 599);
        for bad in [0, 100, 101, 199, 600, 999] {
            let err = validate_status(bad).unwrap_err();
            assert_eq!(err.kind(), WebErrorKind::RangeError);
        }

        for s in [101, 103, 204, 205, 304] {
            assert!(is_null_body_status(s));
        }
        assert!(!is_null_body_status(200));
        assert!(!is_null_body_status(201));

        for s in [301, 302, 303, 307, 308] {
            assert!(is_redirect_status(s));
        }
        assert!(!is_redirect_status(304));
        assert!(!is_redirect_status(200));

        // statusText allows HTAB, 0x20..=0x7E, 0x80..=0xFF
        assert_eq!(validate_status_text("").unwrap(), "");
        assert_eq!(validate_status_text("OK\tFine\u{00FF}").unwrap(), "OK\tFine\u{00FF}");
        for bad in ["OK\r\n", "OK\n", "OK\r", "OK\0", "OK\x1F", "OK\x7F", "OK\u{0100}"] {
            let err = validate_status_text(bad).unwrap_err();
            assert_eq!(err.kind(), WebErrorKind::TypeError, "statusText={bad:?}");
        }
    }

    #[test]
    fn http_request_builders_and_validation() {
        let req = HttpRequest::get("https://example.com/api")
            .with_header("Accept", "application/json")
            .unwrap()
            .with_redirect(RedirectMode::Manual);
        assert!(req.validate().is_ok());
        assert_eq!(req.redirect, RedirectMode::Manual);
        assert_eq!(
            req.headers.get("accept").unwrap().as_deref(),
            Some("application/json")
        );

        // GET with body fails validate()
        let bad_get = HttpRequest::get("https://example.com/").with_text_body("nope");
        assert!(matches!(
            bad_get.validate(),
            Err(WebDataError::BodyNotAllowed(_))
        ));

        // Empty URL fails validate()
        let bad_url = HttpRequest::get("   ");
        assert!(matches!(bad_url.validate(), Err(WebDataError::InvalidUrl(_))));

        // POST with Blob preserves zero-copy bytes and MIME type
        let blob = Blob::new(SharedBytes::from_static(b"{\"a\":1}"), "application/json");
        let post = HttpRequest::post("https://example.com/items").with_blob_body(&blob);
        assert!(post.validate().is_ok());
        assert_eq!(
            post.headers.get("content-type").unwrap().as_deref(),
            Some("application/json")
        );
        assert_eq!(
            post.body.as_ref().unwrap().as_slice().as_ptr(),
            blob.bytes().as_slice().as_ptr()
        );

        // POST with FormData encodes multipart and sets Content-Type
        let mut fd = FormData::new();
        fd.append_text("k", "v");
        let post_fd = HttpRequest::post("https://example.com/form").with_form_data(&fd, "b1");
        assert!(post_fd.validate().is_ok());
        assert_eq!(
            post_fd.headers.get("content-type").unwrap().as_deref(),
            Some("multipart/form-data; boundary=b1")
        );
    }

    #[test]
    fn http_response_null_vs_empty_body() {
        // 204 with null body is valid
        let r204 = HttpResponse::new(204, "No Content", Headers::new(), None).unwrap();
        assert!(r204.ok());
        assert!(r204.body.is_none());
        assert_eq!(r204.text_utf8(), "");

        // 204 with 0-byte Some(empty) body MUST be rejected!
        let err = HttpResponse::new(204, "", Headers::new(), Some(SharedBytes::empty())).unwrap_err();
        assert_eq!(err, WebDataError::NullBodyStatus(204));

        // 200 with 0-byte Some(empty) body is valid and distinct from None
        let r200_empty =
            HttpResponse::new(200, "OK", Headers::new(), Some(SharedBytes::empty())).unwrap();
        assert!(r200_empty.body.is_some());
        assert!(r200_empty.body.as_ref().unwrap().is_empty());
    }
}
