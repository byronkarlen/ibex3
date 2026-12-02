//! Zero-dependency RFC 8259 streaming JSON string writer.

use std::io::{self, Write};

/// Write `s` as a quoted, RFC 8259-escaped JSON string directly to `w`.
pub(crate) fn write_json_str(w: &mut impl Write, s: &str) -> io::Result<()> {
    w.write_all(b"\"")?;
    let mut start = 0usize;
    let bytes = s.as_bytes();
    for (i, &b) in bytes.iter().enumerate() {
        let esc: Option<&[u8]> = match b {
            b'"' => Some(b"\\\""),
            b'\\' => Some(b"\\\\"),
            0x08 => Some(b"\\b"),
            0x0c => Some(b"\\f"),
            b'\n' => Some(b"\\n"),
            b'\r' => Some(b"\\r"),
            b'\t' => Some(b"\\t"),
            0x00..=0x1f => None,
            _ => continue,
        };
        if i > start {
            w.write_all(&bytes[start..i])?;
        }
        if let Some(e) = esc {
            w.write_all(e)?;
        } else {
            write!(w, "\\u{:04x}", b)?;
        }
        start = i + 1;
    }
    if start < bytes.len() {
        w.write_all(&bytes[start..])?;
    }
    w.write_all(b"\"")
}
