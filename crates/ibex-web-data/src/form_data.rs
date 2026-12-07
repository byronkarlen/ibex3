//! WHATWG XHR §5 `FormData`, RFC 7578 + Fetch §5.3 `multipart/form-data`, and
//! WHATWG URL §5 `application/x-www-form-urlencoded` codecs.
//!
//! @ref LLP 0010#layer-1-shared-pure-rust-web-data-core-cratesibex-web-data — FormData, FormValue, multipart and urlencoded codecs

use crate::blob::{Blob, File};
use crate::error::WebDataError;
use crate::shared_bytes::SharedBytes;

/// A single entry value stored in [`FormData`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FormValue {
    Text(String),
    File(File),
}

/// Ordered list of `(name, FormValue)` pairs per WHATWG XHR §5 / Fetch §5.3.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FormData {
    entries: Vec<(String, FormValue)>,
}

impl FormData {
    /// Creates an empty [`FormData`].
    #[inline]
    pub fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    /// Appends a text entry.
    pub fn append_text(&mut self, name: impl Into<String>, value: impl Into<String>) {
        self.entries.push((name.into(), FormValue::Text(value.into())));
    }

    /// Appends a [`File`] entry.
    pub fn append_file(&mut self, name: impl Into<String>, file: File) {
        self.entries.push((name.into(), FormValue::File(file)));
    }

    /// Appends a [`Blob`] wrapped as a [`File`], defaulting `filename` to `"blob"` per WHATWG XHR §5.
    pub fn append_blob(
        &mut self,
        name: impl Into<String>,
        blob: Blob,
        filename: Option<&str>,
        now_ms: i64,
    ) {
        let file = File::new(blob, filename.unwrap_or("blob"), now_ms);
        self.append_file(name, file);
    }

    /// Sets a text entry: replaces the first matching entry in-place and removes any
    /// subsequent duplicates, or appends if not present (per WHATWG XHR §5).
    pub fn set_text(&mut self, name: impl Into<String>, value: impl Into<String>) {
        self.set_value(name.into(), FormValue::Text(value.into()));
    }

    /// Sets a [`File`] entry: replaces the first matching entry in-place and removes any
    /// subsequent duplicates, or appends if not present.
    pub fn set_file(&mut self, name: impl Into<String>, file: File) {
        self.set_value(name.into(), FormValue::File(file));
    }

    /// Sets a [`Blob`] entry wrapped as a [`File`] (default filename `"blob"`).
    pub fn set_blob(
        &mut self,
        name: impl Into<String>,
        blob: Blob,
        filename: Option<&str>,
        now_ms: i64,
    ) {
        let file = File::new(blob, filename.unwrap_or("blob"), now_ms);
        self.set_file(name, file);
    }

    fn set_value(&mut self, name: String, value: FormValue) {
        let mut replaced = false;
        let mut i = 0;
        while i < self.entries.len() {
            if self.entries[i].0 == name {
                if !replaced {
                    self.entries[i].1 = value.clone();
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
            self.entries.push((name, value));
        }
    }

    /// Deletes all entries whose name equals `name`.
    pub fn delete(&mut self, name: &str) {
        self.entries.retain(|(k, _)| k != name);
    }

    /// Returns the first entry value matching `name`, or `None`.
    pub fn get(&self, name: &str) -> Option<&FormValue> {
        self.entries
            .iter()
            .find(|(k, _)| k == name)
            .map(|(_, v)| v)
    }

    /// Returns all entry values matching `name` in insertion order.
    pub fn get_all(&self, name: &str) -> Vec<&FormValue> {
        self.entries
            .iter()
            .filter(|(k, _)| k == name)
            .map(|(_, v)| v)
            .collect()
    }

    /// Returns `true` if at least one entry has the given `name`.
    pub fn has(&self, name: &str) -> bool {
        self.entries.iter().any(|(k, _)| k == name)
    }

    /// Returns all `(name, FormValue)` entries in insertion order.
    #[inline]
    pub fn entries(&self) -> &[(String, FormValue)] {
        &self.entries
    }

    /// Returns the number of entries.
    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` if there are no entries.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Encodes this [`FormData`] as `multipart/form-data` per RFC 7578 + WHATWG Fetch §5.3.
    ///
    /// Returns `(content_type_header_value, body_bytes)`.
    pub fn encode_multipart(&self, boundary: &str) -> (String, SharedBytes) {
        let content_type = format!("multipart/form-data; boundary={boundary}");
        let b_len = boundary.len();
        let mut cap = b_len + 6;
        for (name, value) in &self.entries {
            cap += b_len + name.len() + 64;
            match value {
                FormValue::Text(text) => cap += text.len() + 8,
                FormValue::File(file) => {
                    cap += file.name().len() + file.content_type().len().max(24) + file.bytes().len() + 48;
                }
            }
        }
        let mut out = Vec::with_capacity(cap);

        for (name, value) in &self.entries {
            out.extend_from_slice(b"--");
            out.extend_from_slice(boundary.as_bytes());
            out.extend_from_slice(b"\r\n");

            let norm_name = normalize_crlf(name);
            let esc_name = escape_multipart_param(&norm_name);

            match value {
                FormValue::Text(text) => {
                    let norm_text = normalize_crlf(text);
                    out.extend_from_slice(b"Content-Disposition: form-data; name=\"");
                    out.extend_from_slice(esc_name.as_bytes());
                    out.extend_from_slice(b"\"\r\n\r\n");
                    out.extend_from_slice(norm_text.as_bytes());
                    out.extend_from_slice(b"\r\n");
                }
                FormValue::File(file) => {
                    let esc_filename = escape_multipart_param(file.name());
                    let ct = if file.content_type().is_empty() {
                        "application/octet-stream"
                    } else {
                        file.content_type()
                    };
                    out.extend_from_slice(b"Content-Disposition: form-data; name=\"");
                    out.extend_from_slice(esc_name.as_bytes());
                    out.extend_from_slice(b"\"; filename=\"");
                    out.extend_from_slice(esc_filename.as_bytes());
                    out.extend_from_slice(b"\"\r\nContent-Type: ");
                    out.extend_from_slice(ct.as_bytes());
                    out.extend_from_slice(b"\r\n\r\n");
                    out.extend_from_slice(file.bytes().as_slice());
                    out.extend_from_slice(b"\r\n");
                }
            }
        }

        out.extend_from_slice(b"--");
        out.extend_from_slice(boundary.as_bytes());
        out.extend_from_slice(b"--\r\n");

        (content_type, SharedBytes::from_vec(out))
    }

    /// Encodes this [`FormData`] as `application/x-www-form-urlencoded` per WHATWG URL §5.2.
    pub fn encode_urlencoded(&self) -> String {
        let cap: usize = self
            .entries
            .iter()
            .map(|(n, v)| {
                n.len()
                    + 2
                    + match v {
                        FormValue::Text(s) => s.len(),
                        FormValue::File(f) => f.name().len(),
                    }
            })
            .sum();
        let mut out = String::with_capacity(cap);
        for (i, (name, value)) in self.entries.iter().enumerate() {
            if i > 0 {
                out.push('&');
            }
            urlencoded_serialize_str(name, &mut out);
            out.push('=');
            match value {
                FormValue::Text(s) => urlencoded_serialize_str(s, &mut out),
                FormValue::File(f) => urlencoded_serialize_str(f.name(), &mut out),
            }
        }
        out
    }
}

/// Decodes a `multipart/form-data` payload per RFC 7578 + WHATWG Fetch §5.3.
pub fn decode_multipart(
    content_type: &str,
    body: &[u8],
    now_ms: i64,
) -> Result<FormData, WebDataError> {
    let boundary = extract_multipart_boundary(content_type)?;
    let mut delim = Vec::with_capacity(2 + boundary.len());
    delim.extend_from_slice(b"--");
    delim.extend_from_slice(boundary.as_bytes());

    // Locate the first boundary: either at byte 0 or after a preamble newline.
    let mut pos = if body.starts_with(&delim) && is_valid_boundary_suffix(&body[delim.len()..]) {
        delim.len()
    } else if let Some((_nl_pos, nl_len)) = find_next_boundary(body, 0, &delim) {
        _nl_pos + nl_len + delim.len()
    } else {
        return Err(WebDataError::InvalidMultipart(
            "opening boundary not found in body".to_owned(),
        ));
    };

    let mut form = FormData::new();

    loop {
        let rest = &body[pos..];
        if rest.starts_with(b"--") {
            return Ok(form);
        }

        // Skip optional linear whitespace (SP / HTAB) after boundary token
        let mut cur = pos;
        while cur < body.len() && matches!(body[cur], b' ' | b'\t') {
            cur += 1;
        }
        if body[cur..].starts_with(b"\r\n") {
            cur += 2;
        } else if body[cur..].starts_with(b"\n") {
            cur += 1;
        } else {
            return Err(WebDataError::InvalidMultipart(
                "expected newline or closing '--' after boundary".to_owned(),
            ));
        }

        // Split part headers from part body
        let (headers_slice, body_start) = find_header_body_split(body, cur).ok_or_else(|| {
            WebDataError::InvalidMultipart("missing header/body separator in part".to_owned())
        })?;

        let (name, filename, part_ct) = parse_part_headers(headers_slice)?;

        // Find the terminating boundary for this part
        let (next_nl_pos, next_nl_len) =
            find_next_boundary(body, body_start, &delim).ok_or_else(|| {
                WebDataError::InvalidMultipart("missing closing boundary in body".to_owned())
            })?;

        let part_bytes = &body[body_start..next_nl_pos];
        if let Some(fname) = filename {
            let ct = part_ct.as_deref().unwrap_or("application/octet-stream");
            let blob = Blob::new(SharedBytes::from_slice(part_bytes), ct);
            form.append_file(name, File::new(blob, fname, now_ms));
        } else {
            let text = String::from_utf8_lossy(part_bytes).into_owned();
            form.append_text(name, text);
        }

        pos = next_nl_pos + next_nl_len + delim.len();
    }
}

/// Decodes an `application/x-www-form-urlencoded` byte sequence into [`FormData`]
/// per WHATWG URL §5.1.
pub fn decode_urlencoded(bytes: &[u8]) -> FormData {
    let mut form = FormData::new();
    for seq in bytes.split(|&b| b == b'&') {
        if seq.is_empty() {
            continue;
        }
        let (raw_name, raw_val) = match seq.iter().position(|&b| b == b'=') {
            Some(eq) => (&seq[..eq], &seq[eq + 1..]),
            None => (seq, &[][..]),
        };
        let name = urlencoded_decode_bytes(raw_name);
        let val = urlencoded_decode_bytes(raw_val);
        form.append_text(name, val);
    }
    form
}

fn normalize_crlf(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'\r' {
            out.extend_from_slice(b"\r\n");
            if i + 1 < bytes.len() && bytes[i + 1] == b'\n' {
                i += 2;
            } else {
                i += 1;
            }
        } else if bytes[i] == b'\n' {
            out.extend_from_slice(b"\r\n");
            i += 1;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(out).expect("UTF-8 validity preserved after ASCII CR/LF normalization")
}

fn escape_multipart_param(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '\r' => out.push_str("%0D"),
            '\n' => out.push_str("%0A"),
            '"' => out.push_str("%22"),
            other => out.push(other),
        }
    }
    out
}

fn unescape_multipart_param(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 2 < bytes.len() {
            let h1 = bytes[i + 1].to_ascii_uppercase();
            let h2 = bytes[i + 2].to_ascii_uppercase();
            match (h1, h2) {
                (b'0', b'D') => {
                    out.push(b'\r');
                    i += 3;
                    continue;
                }
                (b'0', b'A') => {
                    out.push(b'\n');
                    i += 3;
                    continue;
                }
                (b'2', b'2') => {
                    out.push(b'"');
                    i += 3;
                    continue;
                }
                _ => {}
            }
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

fn extract_multipart_boundary(content_type: &str) -> Result<String, WebDataError> {
    let (essence, rest) = match content_type.split_once(';') {
        Some((e, r)) => (e, r),
        None => {
            return Err(WebDataError::InvalidMultipart(
                "missing boundary parameter in Content-Type".to_owned(),
            ));
        }
    };
    let essence_trimmed = essence.trim_matches(|c| matches!(c, '\t' | '\n' | '\r' | ' '));
    if !essence_trimmed.eq_ignore_ascii_case("multipart/form-data") {
        return Err(WebDataError::InvalidMultipart(format!(
            "expected multipart/form-data, got {essence_trimmed:?}"
        )));
    }
    for (k, v) in parse_header_params(rest) {
        if k.eq_ignore_ascii_case("boundary") {
            let trimmed = v.trim_end_matches([' ', '\t']);
            if trimmed.is_empty() {
                return Err(WebDataError::InvalidMultipart(
                    "empty boundary parameter".to_owned(),
                ));
            }
            return Ok(trimmed.to_owned());
        }
    }
    Err(WebDataError::InvalidMultipart(
        "missing boundary parameter in Content-Type".to_owned(),
    ))
}

fn parse_header_params(input: &str) -> Vec<(String, String)> {
    let bytes = input.as_bytes();
    let mut params = Vec::new();
    let mut i = 0;

    while i < bytes.len() {
        // Skip whitespace and leading semicolons
        while i < bytes.len() && matches!(bytes[i], b' ' | b'\t' | b'\r' | b'\n' | b';') {
            i += 1;
        }
        if i >= bytes.len() {
            break;
        }
        // Read parameter name up to '=' or ';'
        let name_start = i;
        while i < bytes.len() && bytes[i] != b'=' && bytes[i] != b';' {
            i += 1;
        }
        let name = input[name_start..i].trim();
        if i >= bytes.len() || bytes[i] == b';' {
            i += 1;
            continue;
        }
        // Skip '=' and optional whitespace
        i += 1;
        while i < bytes.len() && matches!(bytes[i], b' ' | b'\t') {
            i += 1;
        }
        let value = if i < bytes.len() && bytes[i] == b'"' {
            i += 1; // skip opening quote
            let mut val = String::new();
            while i < bytes.len() && bytes[i] != b'"' {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 1;
                }
                let ch = input[i..].chars().next().unwrap();
                val.push(ch);
                i += ch.len_utf8();
            }
            if i < bytes.len() && bytes[i] == b'"' {
                i += 1; // skip closing quote
            }
            // Advance to next ';' if any trailing chars exist
            while i < bytes.len() && bytes[i] != b';' {
                i += 1;
            }
            val
        } else {
            let val_start = i;
            while i < bytes.len() && bytes[i] != b';' {
                i += 1;
            }
            input[val_start..i].trim().to_owned()
        };
        if !name.is_empty() {
            params.push((name.to_owned(), value));
        }
    }
    params
}

fn is_valid_boundary_suffix(after_delim: &[u8]) -> bool {
    after_delim.is_empty()
        || after_delim.starts_with(b"--")
        || after_delim.starts_with(b"\r\n")
        || after_delim.starts_with(b"\n")
        || after_delim.starts_with(b" ")
        || after_delim.starts_with(b"\t")
}

fn find_next_boundary(body: &[u8], start: usize, delim: &[u8]) -> Option<(usize, usize)> {
    let mut i = start;
    while i < body.len() {
        if body[i] == b'\r' && i + 1 < body.len() && body[i + 1] == b'\n' {
            let after_nl = i + 2;
            if body[after_nl..].starts_with(delim)
                && is_valid_boundary_suffix(&body[after_nl + delim.len()..])
            {
                return Some((i, 2));
            }
        } else if body[i] == b'\n' {
            let after_nl = i + 1;
            if body[after_nl..].starts_with(delim)
                && is_valid_boundary_suffix(&body[after_nl + delim.len()..])
            {
                return Some((i, 1));
            }
        }
        i += 1;
    }
    None
}

fn find_header_body_split(body: &[u8], start: usize) -> Option<(&[u8], usize)> {
    // Empty headers case (immediately CRLF or LF)
    if body[start..].starts_with(b"\r\n") {
        return Some((&[], start + 2));
    }
    if body[start..].starts_with(b"\n") {
        return Some((&[], start + 1));
    }
    let mut i = start;
    while i < body.len() {
        if body[i..].starts_with(b"\r\n\r\n") {
            return Some((&body[start..i], i + 4));
        }
        if body[i..].starts_with(b"\n\n") {
            return Some((&body[start..i], i + 2));
        }
        i += 1;
    }
    None
}

fn parse_part_headers(
    headers_bytes: &[u8],
) -> Result<(String, Option<String>, Option<String>), WebDataError> {
    let headers_str = String::from_utf8_lossy(headers_bytes);
    let mut name: Option<String> = None;
    let mut filename: Option<String> = None;
    let mut content_type: Option<String> = None;
    let mut has_form_data_disposition = false;

    for raw_line in headers_str.split('\n') {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        if line.is_empty() {
            continue;
        }
        let Some((hname, hval)) = line.split_once(':') else {
            continue;
        };
        let hname_trimmed = hname.trim();
        let hval_trimmed = hval.trim();

        if hname_trimmed.eq_ignore_ascii_case("content-disposition") {
            let (disp_type, rest) = match hval_trimmed.split_once(';') {
                Some((d, r)) => (d.trim(), r),
                None => (hval_trimmed, ""),
            };
            if disp_type.eq_ignore_ascii_case("form-data") {
                has_form_data_disposition = true;
                for (k, v) in parse_header_params(rest) {
                    if k.eq_ignore_ascii_case("name") {
                        name = Some(unescape_multipart_param(&v));
                    } else if k.eq_ignore_ascii_case("filename") {
                        filename = Some(unescape_multipart_param(&v));
                    }
                }
            }
        } else if hname_trimmed.eq_ignore_ascii_case("content-type") {
            content_type = Some(hval_trimmed.to_owned());
        }
    }

    if !has_form_data_disposition {
        return Err(WebDataError::InvalidMultipart(
            "part missing Content-Disposition: form-data".to_owned(),
        ));
    }
    let name = name.ok_or_else(|| {
        WebDataError::InvalidMultipart("part missing Content-Disposition name parameter".to_owned())
    })?;
    Ok((name, filename, content_type))
}

fn urlencoded_serialize_str(s: &str, out: &mut String) {
    const HEX: &[u8; 16] = b"0123456789ABCDEF";
    for &b in s.as_bytes() {
        match b {
            b' ' => out.push('+'),
            b'*' | b'-' | b'.' | b'0'..=b'9' | b'A'..=b'Z' | b'_' | b'a'..=b'z' => {
                out.push(b as char);
            }
            _ => {
                out.push('%');
                out.push(HEX[(b >> 4) as usize] as char);
                out.push(HEX[(b & 0x0F) as usize] as char);
            }
        }
    }
}

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'A'..=b'F' => Some(b - b'A' + 10),
        b'a'..=b'f' => Some(b - b'a' + 10),
        _ => None,
    }
}

fn urlencoded_decode_bytes(raw: &[u8]) -> String {
    let mut out = Vec::with_capacity(raw.len());
    let mut i = 0;
    while i < raw.len() {
        match raw[i] {
            b'+' => {
                out.push(b' ');
                i += 1;
            }
            b'%' if i + 2 < raw.len() => {
                if let (Some(hi), Some(lo)) = (hex_val(raw[i + 1]), hex_val(raw[i + 2])) {
                    out.push((hi << 4) | lo);
                    i += 3;
                } else {
                    out.push(b'%');
                    i += 1;
                }
            }
            b => {
                out.push(b);
                i += 1;
            }
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn form_data_crud_and_in_place_set() {
        let mut fd = FormData::new();
        assert!(fd.is_empty());

        fd.append_text("a", "1");
        fd.append_text("b", "2");
        fd.append_text("a", "3");
        fd.append_blob(
            "file",
            Blob::new(SharedBytes::from_static(b"xyz"), "text/plain"),
            None,
            1234,
        );

        assert_eq!(fd.len(), 4);
        assert!(fd.has("a"));
        assert!(!fd.has("missing"));
        assert_eq!(fd.get("a"), Some(&FormValue::Text("1".to_owned())));
        assert_eq!(
            fd.get_all("a"),
            vec![
                &FormValue::Text("1".to_owned()),
                &FormValue::Text("3".to_owned()),
            ]
        );

        // Blob without explicit filename defaults to "blob"
        match fd.get("file").unwrap() {
            FormValue::File(f) => {
                assert_eq!(f.name(), "blob");
                assert_eq!(f.last_modified_ms(), 1234);
                assert_eq!(f.content_type(), "text/plain");
            }
            _ => panic!("expected file"),
        }

        // set replaces FIRST matching entry in-place and removes subsequent duplicates
        fd.set_text("a", "99");
        assert_eq!(fd.len(), 3);
        assert_eq!(fd.entries()[0], ("a".to_owned(), FormValue::Text("99".to_owned())));
        assert_eq!(fd.entries()[1], ("b".to_owned(), FormValue::Text("2".to_owned())));
        assert_eq!(fd.get_all("a").len(), 1);

        // delete removes all matching entries
        fd.delete("b");
        assert!(!fd.has("b"));
        assert_eq!(fd.len(), 2);
    }

    #[test]
    fn multipart_encode_and_decode_roundtrip_with_escaping() {
        let mut fd = FormData::new();
        fd.append_text("a\"b\nc\rd\r\ne", "v1\nv2\rv3\r\nv4");
        fd.append_file(
            "upload",
            File::new(
                Blob::new(SharedBytes::from_static(b"hi\n\x00\xFF"), "text/plain"),
                "x\"y\nz.txt",
                42,
            ),
        );
        fd.append_file(
            "bin",
            File::new(Blob::new(SharedBytes::from_static(b"\x01\x02"), ""), "raw.bin", 42),
        );

        let (ct, body) = fd.encode_multipart("----ibexBoundary123");
        assert_eq!(ct, "multipart/form-data; boundary=----ibexBoundary123");
        let raw_str = String::from_utf8_lossy(body.as_slice());
        assert!(raw_str.contains("name=\"a%22b%0D%0Ac%0D%0Ad%0D%0Ae\""));
        assert!(raw_str.contains("v1\r\nv2\r\nv3\r\nv4"));
        assert!(raw_str.contains("filename=\"x%22y%0Az.txt\""));
        assert!(raw_str.contains("Content-Type: application/octet-stream"));

        let decoded = decode_multipart(&ct, body.as_slice(), 999).unwrap();
        assert_eq!(decoded.len(), 3);
        assert_eq!(
            decoded.entries()[0],
            (
                "a\"b\r\nc\r\nd\r\ne".to_owned(),
                FormValue::Text("v1\r\nv2\r\nv3\r\nv4".to_owned())
            )
        );
        match &decoded.entries()[1] {
            (k, FormValue::File(f)) => {
                assert_eq!(k, "upload");
                assert_eq!(f.name(), "x\"y\nz.txt");
                assert_eq!(f.content_type(), "text/plain");
                assert_eq!(f.bytes().as_slice(), b"hi\n\x00\xFF");
                assert_eq!(f.last_modified_ms(), 999);
            }
            other => panic!("unexpected entry: {other:?}"),
        }
        match &decoded.entries()[2] {
            (k, FormValue::File(f)) => {
                assert_eq!(k, "bin");
                assert_eq!(f.name(), "raw.bin");
                assert_eq!(f.content_type(), "application/octet-stream");
                assert_eq!(f.bytes().as_slice(), b"\x01\x02");
            }
            other => panic!("unexpected entry: {other:?}"),
        }
    }

    #[test]
    fn multipart_decode_quoted_boundary_and_errors() {
        let ct = "multipart/form-data; charset=utf-8; boundary=\"my;bound\"";
        let body = b"--my;bound\r\nContent-Disposition: form-data; name=\"k\"\r\n\r\nval\r\n--my;bound--\r\n";
        let decoded = decode_multipart(ct, body, 0).unwrap();
        assert_eq!(decoded.get("k"), Some(&FormValue::Text("val".to_owned())));

        // Empty multipart
        let (ect, ebody) = FormData::new().encode_multipart("empty");
        let empty = decode_multipart(&ect, ebody.as_slice(), 0).unwrap();
        assert!(empty.is_empty());

        // Error cases
        assert!(decode_multipart("text/plain; boundary=abc", b"", 0).is_err());
        assert!(decode_multipart("multipart/form-data", b"", 0).is_err());
        assert!(decode_multipart("multipart/form-data; boundary=", b"", 0).is_err());
        assert!(decode_multipart("multipart/form-data; boundary=abc", b"no boundary", 0).is_err());
        // Unterminated part
        assert!(
            decode_multipart(
                "multipart/form-data; boundary=abc",
                b"--abc\r\nContent-Disposition: form-data; name=\"k\"\r\n\r\nval",
                0
            )
            .is_err()
        );
    }

    #[test]
    fn urlencoded_encode_and_decode_wpt() {
        let mut fd = FormData::new();
        fd.append_text("a b", "c+d&e=f");
        fd.append_text("special", "*-._~!'()");
        fd.append_text("utf8", "café 🦀");
        fd.append_file(
            "f",
            File::new(Blob::new(SharedBytes::from_static(b"data"), ""), "pic 1.png", 0),
        );

        let encoded = fd.encode_urlencoded();
        assert_eq!(
            encoded,
            "a+b=c%2Bd%26e%3Df&special=*-._%7E%21%27%28%29&utf8=caf%C3%A9+%F0%9F%A6%80&f=pic+1.png"
        );

        let decoded = decode_urlencoded(encoded.as_bytes());
        assert_eq!(decoded.get("a b"), Some(&FormValue::Text("c+d&e=f".to_owned())));
        assert_eq!(
            decoded.get("special"),
            Some(&FormValue::Text("*-._~!'()".to_owned()))
        );
        assert_eq!(decoded.get("utf8"), Some(&FormValue::Text("café 🦀".to_owned())));
        assert_eq!(decoded.get("f"), Some(&FormValue::Text("pic 1.png".to_owned())));

        // Empty segments, missing '=', invalid '%', and '+' -> space
        let edge = decode_urlencoded(b"&&foo&bar=baz+qux&pct=%ZZ%2&");
        assert_eq!(edge.len(), 3);
        assert_eq!(edge.get("foo"), Some(&FormValue::Text(String::new())));
        assert_eq!(edge.get("bar"), Some(&FormValue::Text("baz qux".to_owned())));
        assert_eq!(edge.get("pct"), Some(&FormValue::Text("%ZZ%2".to_owned())));
    }

    #[test]
    fn multipart_escaped_multibyte_utf8_filename_does_not_panic() {
        let body = b"--b\r\nContent-Disposition: form-data; name=\"f\"; filename=\"a\\\xc3\xa9b\"\r\n\r\nhi\r\n--b--\r\n";
        let fd = decode_multipart("multipart/form-data; boundary=\"b\"", body, 0).unwrap();
        match fd.get("f") {
            Some(FormValue::File(f)) => assert_eq!(f.name(), "a\u{00e9}b"),
            other => panic!("expected file, got {other:?}"),
        }
    }
}
