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
            out.extend_from_slice(b"\r\nContent-Disposition: form-data; name=\"");
            push_escaped_multipart_param(&mut out, name, true);

            match value {
                FormValue::Text(text) => {
                    out.extend_from_slice(b"\"\r\n\r\n");
                    push_normalized_crlf(&mut out, text);
                    out.extend_from_slice(b"\r\n");
                }
                FormValue::File(file) => {
                    let ct = if file.content_type().is_empty() {
                        "application/octet-stream"
                    } else {
                        file.content_type()
                    };
                    out.extend_from_slice(b"\"; filename=\"");
                    push_escaped_multipart_param(&mut out, file.name(), false);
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
        let mut out = Vec::with_capacity(cap);
        for (i, (name, value)) in self.entries.iter().enumerate() {
            if i > 0 {
                out.push(b'&');
            }
            urlencoded_serialize_bytes(name.as_bytes(), &mut out);
            out.push(b'=');
            match value {
                FormValue::Text(s) => urlencoded_serialize_bytes(s.as_bytes(), &mut out),
                FormValue::File(f) => urlencoded_serialize_bytes(f.name().as_bytes(), &mut out),
            }
        }
        // SAFETY: `urlencoded_serialize_bytes` emits only pure ASCII bytes.
        unsafe { String::from_utf8_unchecked(out) }
    }
}

/// Decodes a `multipart/form-data` payload per RFC 7578 + WHATWG Fetch §5.3.
pub fn decode_multipart(
    content_type: &str,
    body: &[u8],
    now_ms: i64,
) -> Result<FormData, WebDataError> {
    decode_multipart_impl(content_type, body, None, now_ms)
}

/// Zero-copy `SharedBytes` variant of [`decode_multipart`]: file parts share slices of `body`
/// without copying their payload bytes.
pub fn decode_multipart_shared(
    content_type: &str,
    body: &SharedBytes,
    now_ms: i64,
) -> Result<FormData, WebDataError> {
    decode_multipart_impl(content_type, body.as_slice(), Some(body), now_ms)
}

fn decode_multipart_impl(
    content_type: &str,
    body: &[u8],
    shared: Option<&SharedBytes>,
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

        if let Some(fname) = filename {
            let ct = part_ct.as_deref().unwrap_or("application/octet-stream");
            let file_bytes = match shared {
                Some(sb) => sb.slice(body_start, next_nl_pos),
                None => SharedBytes::from_slice(&body[body_start..next_nl_pos]),
            };
            let blob = Blob::new(file_bytes, ct);
            form.append_file(name, File::new(blob, fname, now_ms));
        } else {
            let part_bytes = &body[body_start..next_nl_pos];
            let text = match core::str::from_utf8(part_bytes) {
                Ok(s) => s.to_owned(),
                Err(_) => String::from_utf8_lossy(part_bytes).into_owned(),
            };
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

fn push_normalized_crlf(out: &mut Vec<u8>, s: &str) {
    let bytes = s.as_bytes();
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b != b'\r' && b != b'\n' {
            i += 1;
            continue;
        }
        if i > start {
            out.extend_from_slice(&bytes[start..i]);
        }
        out.extend_from_slice(b"\r\n");
        if b == b'\r' && i + 1 < bytes.len() && bytes[i + 1] == b'\n' {
            i += 2;
        } else {
            i += 1;
        }
        start = i;
    }
    if start < bytes.len() {
        out.extend_from_slice(&bytes[start..]);
    }
}

fn push_escaped_multipart_param(out: &mut Vec<u8>, s: &str, normalize_newlines: bool) {
    let bytes = s.as_bytes();
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b != b'\r' && b != b'\n' && b != b'"' {
            i += 1;
            continue;
        }
        if i > start {
            out.extend_from_slice(&bytes[start..i]);
        }
        match b {
            b'"' => {
                out.extend_from_slice(b"%22");
                i += 1;
            }
            b'\r' => {
                if normalize_newlines {
                    out.extend_from_slice(b"%0D%0A");
                    if i + 1 < bytes.len() && bytes[i + 1] == b'\n' {
                        i += 2;
                    } else {
                        i += 1;
                    }
                } else {
                    out.extend_from_slice(b"%0D");
                    i += 1;
                }
            }
            _ => {
                if normalize_newlines {
                    out.extend_from_slice(b"%0D%0A");
                } else {
                    out.extend_from_slice(b"%0A");
                }
                i += 1;
            }
        }
        start = i;
    }
    if start < bytes.len() {
        out.extend_from_slice(&bytes[start..]);
    }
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

#[inline]
fn find_byte_fast(haystack: &[u8], needle: u8) -> Option<usize> {
    let len = haystack.len();
    let mut i = 0usize;
    #[cfg(target_arch = "aarch64")]
    unsafe {
        use core::arch::aarch64::{vceqq_u8, vdupq_n_u8, vld1q_u8, vmaxvq_u8};
        let vn = vdupq_n_u8(needle);
        while i + 16 <= len {
            let chunk = vld1q_u8(haystack.as_ptr().add(i));
            if vmaxvq_u8(vceqq_u8(chunk, vn)) != 0 {
                for j in 0..16 {
                    if haystack[i + j] == needle {
                        return Some(i + j);
                    }
                }
            }
            i += 16;
        }
    }
    #[cfg(target_arch = "x86_64")]
    unsafe {
        use core::arch::x86_64::{__m128i, _mm_cmpeq_epi8, _mm_loadu_si128, _mm_movemask_epi8, _mm_set1_epi8};
        let vn = _mm_set1_epi8(needle as i8);
        while i + 16 <= len {
            let chunk = _mm_loadu_si128(haystack.as_ptr().add(i) as *const __m128i);
            let mask = _mm_movemask_epi8(_mm_cmpeq_epi8(chunk, vn)) as u32;
            if mask != 0 {
                return Some(i + mask.trailing_zeros() as usize);
            }
            i += 16;
        }
    }
    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        const LO: u64 = 0x0101_0101_0101_0101;
        const HI: u64 = 0x8080_8080_8080_8080;
        let rep = (needle as u64).wrapping_mul(LO);
        while i + 8 <= len {
            let w = u64::from_ne_bytes(haystack[i..i + 8].try_into().unwrap());
            let x = w ^ rep;
            if x.wrapping_sub(LO) & !x & HI != 0 {
                for j in 0..8 {
                    if haystack[i + j] == needle {
                        return Some(i + j);
                    }
                }
            }
            i += 8;
        }
    }
    while i < len {
        if haystack[i] == needle {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn find_next_boundary(body: &[u8], start: usize, delim: &[u8]) -> Option<(usize, usize)> {
    let mut i = start;
    while i < body.len() {
        let rel = find_byte_fast(&body[i..], b'\n')?;
        let lf = i + rel;
        let after_nl = lf + 1;
        if body[after_nl..].starts_with(delim)
            && is_valid_boundary_suffix(&body[after_nl + delim.len()..])
        {
            if lf > start && body[lf - 1] == b'\r' {
                return Some((lf - 1, 2));
            }
            return Some((lf, 1));
        }
        i = after_nl;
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
        let rel = find_byte_fast(&body[i..], b'\n')?;
        let lf = i + rel;
        if lf + 1 < body.len() && body[lf + 1] == b'\n' {
            return Some((&body[start..lf], lf + 2));
        }
        if lf > start
            && body[lf - 1] == b'\r'
            && lf + 2 < body.len()
            && body[lf + 1] == b'\r'
            && body[lf + 2] == b'\n'
        {
            return Some((&body[start..lf - 1], lf + 3));
        }
        i = lf + 1;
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

const fn build_urlenc_safe_lut() -> [bool; 256] {
    let mut t = [false; 256];
    let mut b = 0usize;
    while b < 128 {
        let c = b as u8;
        t[b] = c.is_ascii_alphanumeric() || matches!(c, b'*' | b'-' | b'.' | b'_');
        b += 1;
    }
    t
}

const fn build_hex_dec_lut() -> [u8; 256] {
    let mut t = [0xFFu8; 256];
    let mut i = 0usize;
    while i < 10 {
        t[b'0' as usize + i] = i as u8;
        i += 1;
    }
    let mut j = 0usize;
    while j < 6 {
        t[b'A' as usize + j] = (10 + j) as u8;
        t[b'a' as usize + j] = (10 + j) as u8;
        j += 1;
    }
    t
}

static URLENC_SAFE: [bool; 256] = build_urlenc_safe_lut();
static URLENC_HEX_DEC: [u8; 256] = build_hex_dec_lut();

fn urlencoded_serialize_bytes(bytes: &[u8], out: &mut Vec<u8>) {
    const HEX: &[u8; 16] = b"0123456789ABCDEF";
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if URLENC_SAFE[b as usize] {
            i += 1;
            continue;
        }
        if i > start {
            out.extend_from_slice(&bytes[start..i]);
        }
        if b == b' ' {
            out.push(b'+');
        } else {
            out.extend_from_slice(&[b'%', HEX[(b >> 4) as usize], HEX[(b & 0x0F) as usize]]);
        }
        i += 1;
        start = i;
    }
    if start < bytes.len() {
        out.extend_from_slice(&bytes[start..]);
    }
}

fn urlencoded_decode_bytes(raw: &[u8]) -> String {
    // Fast path: no '+' or '%' -> avoid intermediate Vec entirely.
    let first_special = raw.iter().position(|&b| b == b'+' || b == b'%');
    let Some(first) = first_special else {
        return match core::str::from_utf8(raw) {
            Ok(s) => s.to_owned(),
            Err(_) => String::from_utf8_lossy(raw).into_owned(),
        };
    };
    let mut stack = [0u8; 256];
    if raw.len() <= stack.len() {
        stack[..first].copy_from_slice(&raw[..first]);
        let mut pos = first;
        let mut i = first;
        while i < raw.len() {
            match raw[i] {
                b'+' => {
                    stack[pos] = b' ';
                    pos += 1;
                    i += 1;
                }
                b'%' if i + 2 < raw.len() => {
                    let hi = URLENC_HEX_DEC[raw[i + 1] as usize];
                    let lo = URLENC_HEX_DEC[raw[i + 2] as usize];
                    if (hi | lo) != 0xFF {
                        stack[pos] = (hi << 4) | lo;
                        pos += 1;
                        i += 3;
                    } else {
                        stack[pos] = b'%';
                        pos += 1;
                        i += 1;
                    }
                }
                b => {
                    stack[pos] = b;
                    pos += 1;
                    i += 1;
                }
            }
        }
        return match core::str::from_utf8(&stack[..pos]) {
            Ok(s) => s.to_owned(),
            Err(_) => String::from_utf8_lossy(&stack[..pos]).into_owned(),
        };
    }
    let mut out = Vec::with_capacity(raw.len());
    out.extend_from_slice(&raw[..first]);
    let mut i = first;
    while i < raw.len() {
        match raw[i] {
            b'+' => {
                out.push(b' ');
                i += 1;
            }
            b'%' if i + 2 < raw.len() => {
                let hi = URLENC_HEX_DEC[raw[i + 1] as usize];
                let lo = URLENC_HEX_DEC[raw[i + 2] as usize];
                if (hi | lo) != 0xFF {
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
    match String::from_utf8(out) {
        Ok(s) => s,
        Err(e) => String::from_utf8_lossy(e.as_bytes()).into_owned(),
    }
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

    #[test]
    fn wave5_decode_multipart_shared_zero_copy_and_long_urlencoded() {
        let mut fd = FormData::new();
        fd.append_text("line\r\n\"quote\"", "a\rb\nc\r\nd");
        let payload = SharedBytes::from_vec((0..8192).map(|i| (i % 251) as u8).collect());
        fd.append_file(
            "bin",
            File::new(Blob::new(payload.clone(), "application/octet-stream"), "f\"1\n.bin", 77),
        );
        let (ct, encoded) = fd.encode_multipart("----Wave5Boundary");
        let dec = decode_multipart_shared(&ct, &encoded, 77).unwrap();
        assert_eq!(dec.len(), 2);
        assert_eq!(
            dec.get("line\r\n\"quote\""),
            Some(&FormValue::Text("a\r\nb\r\nc\r\nd".to_owned()))
        );
        match dec.get("bin") {
            Some(FormValue::File(f)) => {
                assert_eq!(f.name(), "f\"1\n.bin");
                assert_eq!(f.bytes().as_slice(), payload.as_slice());
                // Zero-copy slice points directly inside `encoded`'s backing buffer!
                let base = encoded.as_slice().as_ptr() as usize;
                let end = base + encoded.len();
                let ptr = f.bytes().as_slice().as_ptr() as usize;
                assert!(ptr >= base && ptr < end, "file bytes must be zero-copy sliced");
            }
            other => panic!("expected file, got {other:?}"),
        }

        // Long (>256-byte) urlencoded value exercises Vec fallback + clean-ASCII fast path
        let mut long_fd = FormData::new();
        let long_val = "hello world! ".repeat(40);
        long_fd.append_text("clean_key", "clean_value_123");
        long_fd.append_text("long_key", long_val.clone());
        let enc = long_fd.encode_urlencoded();
        let dec_u = decode_urlencoded(enc.as_bytes());
        assert_eq!(dec_u.get("clean_key"), Some(&FormValue::Text("clean_value_123".to_owned())));
        assert_eq!(dec_u.get("long_key"), Some(&FormValue::Text(long_val)));
    }
}
