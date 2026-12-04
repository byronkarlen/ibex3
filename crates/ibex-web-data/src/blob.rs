//! WHATWG File API §3 (`Blob` and `File`) data types and helpers.
//!
//! @ref LLP 0010#layer-1-shared-pure-rust-web-data-core-cratesibex-web-data — Blob, File, MIME sanitization, line-ending normalization, and O(1) slicing

use crate::shared_bytes::SharedBytes;

/// Sanitizes a MIME type string per WHATWG File API §3.1.
///
/// If ANY character is outside `U+0020..=U+007E`, returns `""`.
/// Otherwise returns the ASCII-lowercased string.
pub fn normalize_mime_type(raw: &str) -> String {
    if raw.chars().any(|c| !matches!(c as u32, 0x20..=0x7E)) {
        return String::new();
    }
    raw.to_ascii_lowercase()
}

/// Normalizes line endings in a string part per WHATWG File API §3.1 (`endings`).
///
/// - `native = false` (`"transparent"`): returns `s` unchanged.
/// - `native = true` (`"native"` on POSIX): converts `\r\n` and lone `\r` to `\n`.
pub fn normalize_line_endings(s: &str, native: bool) -> String {
    if !native {
        return s.to_owned();
    }
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'\r' {
            out.push(b'\n');
            if i + 1 < bytes.len() && bytes[i + 1] == b'\n' {
                i += 2;
            } else {
                i += 1;
            }
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    // Safe: `s` was valid UTF-8 and we only replaced ASCII CR (0x0D) / CRLF (0x0D 0x0A) with LF (0x0A).
    String::from_utf8(out).expect("UTF-8 validity preserved after ASCII CR/LF normalization")
}

/// Input part accepted by [`Blob::from_parts`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BlobPart<'a> {
    Bytes(&'a [u8]),
    Shared(SharedBytes),
    Str(&'a str),
    Blob(&'a Blob),
}

/// Immutable binary large object backed by [`SharedBytes`] for O(1) zero-copy slicing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Blob {
    bytes: SharedBytes,
    content_type: String,
}

impl Blob {
    /// Creates a [`Blob`] from [`SharedBytes`] and a raw MIME type (sanitized per File API §3.1).
    pub fn new(bytes: SharedBytes, content_type: &str) -> Self {
        Self {
            bytes,
            content_type: normalize_mime_type(content_type),
        }
    }

    /// Creates a [`Blob`] by concatenating `parts`, applying `native_endings` to string parts only.
    pub fn from_parts(parts: &[BlobPart<'_>], content_type: &str, native_endings: bool) -> Self {
        let ct = normalize_mime_type(content_type);

        // Fast zero-copy path for a single shared or blob part.
        if let [single] = parts {
            match single {
                BlobPart::Shared(sb) => {
                    return Self {
                        bytes: sb.clone(),
                        content_type: ct,
                    };
                }
                BlobPart::Blob(b) => {
                    return Self {
                        bytes: b.bytes.clone(),
                        content_type: ct,
                    };
                }
                _ => {}
            }
        }

        let cap: usize = parts
            .iter()
            .map(|p| match p {
                BlobPart::Bytes(b) => b.len(),
                BlobPart::Shared(sb) => sb.len(),
                BlobPart::Str(s) => s.len(),
                BlobPart::Blob(b) => b.size(),
            })
            .sum();

        let mut buf = Vec::with_capacity(cap);
        for part in parts {
            match part {
                BlobPart::Bytes(b) => buf.extend_from_slice(b),
                BlobPart::Shared(sb) => buf.extend_from_slice(sb.as_slice()),
                BlobPart::Str(s) => {
                    if native_endings {
                        let norm = normalize_line_endings(s, true);
                        buf.extend_from_slice(norm.as_bytes());
                    } else {
                        buf.extend_from_slice(s.as_bytes());
                    }
                }
                BlobPart::Blob(b) => buf.extend_from_slice(b.bytes.as_slice()),
            }
        }

        Self {
            bytes: SharedBytes::from_vec(buf),
            content_type: ct,
        }
    }

    /// Returns a reference to the underlying immutable [`SharedBytes`].
    #[inline]
    pub fn bytes(&self) -> &SharedBytes {
        &self.bytes
    }

    /// Returns the byte length of this blob.
    #[inline]
    pub fn size(&self) -> usize {
        self.bytes.len()
    }

    /// Returns the sanitized ASCII-lowercased MIME type (or `""`).
    #[inline]
    pub fn content_type(&self) -> &str {
        &self.content_type
    }

    /// Returns a zero-copy sub-blob per WHATWG File API §3.2 (`Blob.prototype.slice`).
    ///
    /// Negative indices count from `self.size()`, out-of-range indices clamp to `0..=size`,
    /// `start >= end` yields an empty blob, and omitted `content_type` yields `""`.
    pub fn slice(
        &self,
        start: Option<i64>,
        end: Option<i64>,
        content_type: Option<&str>,
    ) -> Blob {
        let size = self.size() as i128;

        let relative_start = match start {
            None => 0i128,
            Some(s) if s < 0 => (size + i128::from(s)).max(0),
            Some(s) => i128::from(s).min(size),
        };

        let relative_end = match end {
            None => size,
            Some(e) if e < 0 => (size + i128::from(e)).max(0),
            Some(e) => i128::from(e).min(size),
        };

        let span = (relative_end - relative_start).max(0);
        let start_u = relative_start as usize;
        let end_u = (relative_start + span) as usize;

        let sliced_bytes = self.bytes.slice(start_u, end_u);
        let ct = content_type.map(normalize_mime_type).unwrap_or_default();

        Blob {
            bytes: sliced_bytes,
            content_type: ct,
        }
    }

    /// Decodes the blob bytes as UTF-8 per WHATWG Encoding `UTF-8 decode`:
    /// strips a leading UTF-8 BOM (`0xEF 0xBB 0xBF`) if present and replaces invalid
    /// sequences with `U+FFFD`.
    pub fn text_utf8(&self) -> String {
        let slice = self.bytes.as_slice();
        let stripped = slice.strip_prefix(&[0xEF, 0xBB, 0xBF]).unwrap_or(slice);
        String::from_utf8_lossy(stripped).into_owned()
    }
}

/// WHATWG File API `File` (a named [`Blob`] with a `last_modified_ms` timestamp).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct File {
    blob: Blob,
    name: String,
    last_modified_ms: i64,
}

impl File {
    /// Creates a new [`File`] wrapping `blob` with `name` and `last_modified_ms`.
    pub fn new(blob: Blob, name: impl Into<String>, last_modified_ms: i64) -> Self {
        Self {
            blob,
            name: name.into(),
            last_modified_ms,
        }
    }

    /// Returns a reference to the underlying [`Blob`].
    #[inline]
    pub fn blob(&self) -> &Blob {
        &self.blob
    }

    /// Consumes this [`File`] and returns the underlying [`Blob`].
    #[inline]
    pub fn into_blob(self) -> Blob {
        self.blob
    }

    /// Returns a reference to the underlying [`SharedBytes`].
    #[inline]
    pub fn bytes(&self) -> &SharedBytes {
        self.blob.bytes()
    }

    /// Returns the file's name.
    #[inline]
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the file's last-modified timestamp in milliseconds since the Unix epoch.
    #[inline]
    pub fn last_modified_ms(&self) -> i64 {
        self.last_modified_ms
    }

    /// Returns the byte length of the file.
    #[inline]
    pub fn size(&self) -> usize {
        self.blob.size()
    }

    /// Returns the sanitized MIME type of the file.
    #[inline]
    pub fn content_type(&self) -> &str {
        self.blob.content_type()
    }

    /// Returns a zero-copy sliced [`Blob`].
    #[inline]
    pub fn slice(
        &self,
        start: Option<i64>,
        end: Option<i64>,
        content_type: Option<&str>,
    ) -> Blob {
        self.blob.slice(start, end, content_type)
    }

    /// Decodes the file bytes as UTF-8 with BOM stripping and U+FFFD replacement.
    #[inline]
    pub fn text_utf8(&self) -> String {
        self.blob.text_utf8()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mime_type_normalization() {
        assert_eq!(normalize_mime_type(""), "");
        assert_eq!(normalize_mime_type("TEXT/PLAIN"), "text/plain");
        assert_eq!(
            normalize_mime_type("Text/Plain; Charset=UTF-8"),
            "text/plain; charset=utf-8"
        );
        // Boundary characters 0x20 and 0x7E are allowed
        assert_eq!(normalize_mime_type(" ~"), " ~");
        // Anything < 0x20 or > 0x7E clears to ""
        assert_eq!(normalize_mime_type("text/plain\t"), "");
        assert_eq!(normalize_mime_type("text/plain\r\n"), "");
        assert_eq!(normalize_mime_type("text/plain\0"), "");
        assert_eq!(normalize_mime_type("text/plain\x7F"), "");
        assert_eq!(normalize_mime_type("text/plain\u{0080}"), "");
        assert_eq!(normalize_mime_type("text/café"), "");
    }

    #[test]
    fn line_ending_normalization() {
        let s = "a\r\nb\rc\nd\r\r\n";
        assert_eq!(normalize_line_endings(s, false), s);
        assert_eq!(normalize_line_endings(s, true), "a\nb\nc\nd\n\n");
        // Multi-byte UTF-8 preserved
        assert_eq!(normalize_line_endings("日本語\r\n🦀\r", true), "日本語\n🦀\n");
    }

    #[test]
    fn blob_from_parts_endings_only_affect_strings() {
        let raw_crlf = b"bin\r\n";
        let inner_blob = Blob::new(SharedBytes::from_static(b"blob\r\n"), "application/octet-stream");
        let combined = Blob::from_parts(
            &[
                BlobPart::Str("str\r\n"),
                BlobPart::Bytes(raw_crlf),
                BlobPart::Blob(&inner_blob),
            ],
            "TEXT/PLAIN",
            true,
        );
        assert_eq!(combined.content_type(), "text/plain");
        assert_eq!(combined.bytes().as_slice(), b"str\nbin\r\nblob\r\n");

        // Single SharedBytes part is zero-copy
        let sb = SharedBytes::from_static(b"zero-copy");
        let b = Blob::from_parts(&[BlobPart::Shared(sb.clone())], "", false);
        assert_eq!(b.bytes().as_slice().as_ptr(), sb.as_slice().as_ptr());
    }

    #[test]
    fn blob_slice_whatwg_clamping_and_zero_copy() {
        let b = Blob::new(SharedBytes::from_static(b"0123456789"), "text/plain");

        // Default full slice clears content_type to ""
        let full = b.slice(None, None, None);
        assert_eq!(full.bytes().as_slice(), b"0123456789");
        assert_eq!(full.content_type(), "");
        assert_eq!(full.bytes().as_slice().as_ptr(), b.bytes().as_slice().as_ptr());

        // Positive bounds
        let s1 = b.slice(Some(2), Some(5), Some("TEXT/HTML"));
        assert_eq!(s1.bytes().as_slice(), b"234");
        assert_eq!(s1.content_type(), "text/html");
        assert_eq!(s1.bytes().as_slice().as_ptr(), unsafe {
            b.bytes().as_slice().as_ptr().add(2)
        });

        // Negative bounds
        assert_eq!(b.slice(Some(-3), None, None).bytes().as_slice(), b"789");
        assert_eq!(b.slice(Some(-4), Some(-1), None).bytes().as_slice(), b"678");
        assert_eq!(b.slice(Some(-100), Some(3), None).bytes().as_slice(), b"012");
        assert_eq!(
            b.slice(Some(i64::MIN), Some(2), None).bytes().as_slice(),
            b"01"
        );

        // Out-of-bounds / inverted ranges yield empty blob
        assert_eq!(b.slice(Some(5), Some(5), None).size(), 0);
        assert_eq!(b.slice(Some(7), Some(3), None).size(), 0);
        assert_eq!(b.slice(Some(100), Some(200), None).size(), 0);
        assert_eq!(b.slice(Some(-1), Some(-5), None).size(), 0);
        assert_eq!(b.slice(Some(0), Some(i64::MAX), None).bytes().as_slice(), b"0123456789");

        // Invalid MIME in slice clears to ""
        assert_eq!(b.slice(Some(0), Some(1), Some("bad\x00type")).content_type(), "");
    }

    #[test]
    fn blob_text_utf8_bom_and_replacement() {
        // BOM stripped
        let with_bom = Blob::new(SharedBytes::from_static(&[0xEF, 0xBB, 0xBF, b'h', b'i']), "");
        assert_eq!(with_bom.text_utf8(), "hi");

        // Invalid UTF-8 replaced with U+FFFD
        let bad = Blob::new(SharedBytes::from_static(&[b'a', 0xFF, b'b']), "");
        assert_eq!(bad.text_utf8(), "a\u{FFFD}b");
    }

    #[test]
    fn file_metadata_and_slicing() {
        let blob = Blob::new(SharedBytes::from_static(b"abcdef"), "APPLICATION/JSON");
        let f = File::new(blob, "data.json", 1_700_000_000_000);
        assert_eq!(f.name(), "data.json");
        assert_eq!(f.last_modified_ms(), 1_700_000_000_000);
        assert_eq!(f.size(), 6);
        assert_eq!(f.content_type(), "application/json");
        assert_eq!(f.text_utf8(), "abcdef");
        let sliced = f.slice(Some(1), Some(4), Some("text/plain"));
        assert_eq!(sliced.bytes().as_slice(), b"bcd");
        assert_eq!(sliced.content_type(), "text/plain");
    }
}
