//! Compact binary codecs for IBC v2 string pool and literal templates:
//! - 4-byte packed string directory + overflow + substring/overlap/lex-sorted string storage
//! - Deduplicated keyset + compact tagged SLP literal templates (object & array)

use std::collections::HashMap;

use crate::format::{IbcHeader, LiteralConst, PoolString, StringEntry, rd_u16, rd_u32};
use crate::verify::VerifyError;

const SMALL_STR_MAX_LEN: usize = 254;
const SMALL_STR_OVERFLOW_LEN: u32 = 255;
const SMALL_STR_MAX_OFF: usize = (1 << 23) - 1;
pub(crate) const WIDE_OFFS_BIT: u32 = 1 << 31;

// =============================================================================
// Varint helpers (ULEB128 + zigzag SLEB128)
// =============================================================================

#[inline]
pub(crate) fn encode_uleb(mut v: u32, out: &mut Vec<u8>) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
            out.push(b);
        } else {
            out.push(b);
            break;
        }
    }
}

#[inline]
pub(crate) fn decode_uleb(bytes: &[u8], pos: &mut usize) -> Option<u32> {
    let mut result: u32 = 0;
    let mut shift: u32 = 0;
    loop {
        let b = *bytes.get(*pos)?;
        *pos += 1;
        if shift >= 32 || (shift == 28 && (b & 0x70) != 0) {
            return None;
        }
        result |= ((b & 0x7f) as u32) << shift;
        if (b & 0x80) == 0 {
            return Some(result);
        }
        shift += 7;
    }
}

#[inline]
pub(crate) fn encode_sleb(v: i32, out: &mut Vec<u8>) {
    let zz = ((v << 1) ^ (v >> 31)) as u32;
    encode_uleb(zz, out);
}

#[inline]
pub(crate) fn decode_sleb(bytes: &[u8], pos: &mut usize) -> Option<i32> {
    let zz = decode_uleb(bytes, pos)?;
    Some(((zz >> 1) as i32) ^ (-((zz & 1) as i32)))
}

// =============================================================================
// 1. Compact string table + substring/overlap + lex-locality packing
// =============================================================================

/// Pack strings into `[overflow_count: u32, data_len: u32, SmallEntry[N], Overflow[M], data]`.
pub(crate) fn encode_strings(strings: &[PoolString], out: &mut Vec<u8>) {
    if strings.is_empty() {
        return;
    }
    let n = strings.len();
    let mut placements: Vec<(usize, usize, bool)> = vec![(0, 0, false); n];
    let mut data = Vec::<u8>::new();

    let mut ascii_ids: Vec<usize> = Vec::new();
    let mut utf16_ids: Vec<usize> = Vec::new();
    for (i, ps) in strings.iter().enumerate() {
        match ps {
            PoolString::Ascii(s) if s.is_empty() => placements[i] = (0, 0, false),
            PoolString::Ascii(_) => ascii_ids.push(i),
            PoolString::Utf16(u) if u.is_empty() => placements[i] = (0, 0, true),
            PoolString::Utf16(_) => utf16_ids.push(i),
        }
    }

    let get_ascii = |id: usize| -> &[u8] {
        match &strings[id] {
            PoolString::Ascii(s) => s.as_bytes(),
            PoolString::Utf16(_) => unreachable!(),
        }
    };

    if ascii_ids.len() <= 16_384 {
        pack_ascii_optimized(&mut ascii_ids, get_ascii, &mut placements, &mut data);
    } else {
        ascii_ids.sort_by(|&a, &b| get_ascii(a).cmp(get_ascii(b)).then_with(|| a.cmp(&b)));
        for &id in &ascii_ids {
            let b = get_ascii(id);
            let off = data.len();
            data.extend_from_slice(b);
            placements[id] = (off, b.len(), false);
        }
    }

    if !utf16_ids.is_empty() {
        if !data.len().is_multiple_of(2) {
            data.push(0);
        }
        utf16_ids.sort_by(|&a, &b| {
            let la = match &strings[a] {
                PoolString::Utf16(u) => u.len(),
                _ => 0,
            };
            let lb = match &strings[b] {
                PoolString::Utf16(u) => u.len(),
                _ => 0,
            };
            lb.cmp(&la).then_with(|| a.cmp(&b))
        });
        let utf16_start = data.len();
        let mut raw_u16: Vec<u8> = Vec::new();
        for &id in &utf16_ids {
            let PoolString::Utf16(units) = &strings[id] else {
                unreachable!()
            };
            let mut bytes = Vec::with_capacity(units.len() * 2);
            for &u in units {
                bytes.extend_from_slice(&u.to_le_bytes());
            }
            let found = if raw_u16.len() <= 65_536 {
                find_aligned2_subslice(&raw_u16, &bytes)
            } else {
                None
            };
            if let Some(pos) = found {
                placements[id] = (utf16_start + pos, bytes.len(), true);
            } else {
                let pos = raw_u16.len();
                raw_u16.extend_from_slice(&bytes);
                placements[id] = (utf16_start + pos, bytes.len(), true);
            }
        }
        data.extend_from_slice(&raw_u16);
    }

    let mut small_entries: Vec<u32> = Vec::with_capacity(n);
    let mut overflow_entries: Vec<(u32, u32)> = Vec::new();
    for &(off, len, is_two_byte) in &placements {
        let flag = is_two_byte as u32;
        if len <= SMALL_STR_MAX_LEN && off <= SMALL_STR_MAX_OFF {
            let entry = flag | ((off as u32) << 1) | ((len as u32) << 24);
            small_entries.push(entry);
        } else {
            let ov_idx = overflow_entries.len() as u32;
            overflow_entries.push((off as u32, len as u32));
            let entry = flag | (ov_idx << 1) | (SMALL_STR_OVERFLOW_LEN << 24);
            small_entries.push(entry);
        }
    }

    out.extend_from_slice(&(overflow_entries.len() as u32).to_le_bytes());
    out.extend_from_slice(&(data.len() as u32).to_le_bytes());
    for e in small_entries {
        out.extend_from_slice(&e.to_le_bytes());
    }
    for (off, len) in overflow_entries {
        out.extend_from_slice(&off.to_le_bytes());
        out.extend_from_slice(&len.to_le_bytes());
    }
    out.extend_from_slice(&data);
}

fn find_aligned2_subslice(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() {
        return Some(0);
    }
    if needle.len() > haystack.len() {
        return None;
    }
    let last = haystack.len() - needle.len();
    let mut i = 0usize;
    while i <= last {
        if &haystack[i..i + needle.len()] == needle {
            return Some(i);
        }
        i += 2;
    }
    None
}

/// Exact substring deduplication + greedy suffix-prefix overlap chaining + lex-sorted chain layout.
fn pack_ascii_optimized<'a>(
    ascii_ids: &mut [usize],
    get_ascii: impl Fn(usize) -> &'a [u8],
    placements: &mut [(usize, usize, bool)],
    data: &mut Vec<u8>,
) {
    ascii_ids.sort_by(|&a, &b| {
        get_ascii(b)
            .len()
            .cmp(&get_ascii(a).len())
            .then_with(|| a.cmp(&b))
    });

    let mut kept: Vec<usize> = Vec::with_capacity(ascii_ids.len());
    let mut embedded: Vec<(usize, usize, usize)> = Vec::new();
    let mut trigrams: HashMap<[u8; 3], Vec<(u32, u32)>> = HashMap::new();
    let mut bigrams: HashMap<[u8; 2], (u32, u32)> = HashMap::new();
    let mut unigrams: [Option<(u32, u32)>; 256] = [None; 256];

    for &id in ascii_ids.iter() {
        let s = get_ascii(id);
        let mut found: Option<(usize, usize)> = None;
        if s.len() == 1 {
            if let Some((ki, off)) = unigrams[s[0] as usize] {
                found = Some((ki as usize, off as usize));
            }
        } else if s.len() == 2 {
            if let Some(&(ki, off)) = bigrams.get(&[s[0], s[1]]) {
                found = Some((ki as usize, off as usize));
            }
        } else if s.len() <= 24 * 1024
            && let Some(cands) = trigrams.get(&[s[0], s[1], s[2]])
        {
            for &(ki, off) in cands {
                let parent = get_ascii(kept[ki as usize]);
                let off = off as usize;
                if off + s.len() <= parent.len() && &parent[off..off + s.len()] == s {
                    found = Some((ki as usize, off));
                    break;
                }
            }
        }

        if let Some((ki, off)) = found {
            embedded.push((id, ki, off));
        } else {
            let ki = kept.len() as u32;
            kept.push(id);
            if s.len() <= 24 * 1024 {
                for (pos, &b) in s.iter().enumerate() {
                    if unigrams[b as usize].is_none() {
                        unigrams[b as usize] = Some((ki, pos as u32));
                    }
                    if pos + 2 <= s.len() {
                        bigrams
                            .entry([s[pos], s[pos + 1]])
                            .or_insert((ki, pos as u32));
                    }
                    if pos + 3 <= s.len() {
                        let list = trigrams
                            .entry([s[pos], s[pos + 1], s[pos + 2]])
                            .or_default();
                        if list.len() < 16 {
                            list.push((ki, pos as u32));
                        }
                    }
                }
            }
        }
    }

    let m = kept.len();
    const MAX_OV: usize = 24;
    let mut prefix_map: HashMap<&'a [u8], Vec<usize>> = HashMap::new();
    for (ki, &id) in kept.iter().enumerate() {
        let s = get_ascii(id);
        let lim = (s.len().saturating_sub(1)).min(MAX_OV);
        for l in 1..=lim {
            let list = prefix_map.entry(&s[..l]).or_default();
            if list.len() < 16 {
                list.push(ki);
            }
        }
    }

    let mut next_node: Vec<Option<(usize, usize)>> = vec![None; m];
    let mut has_prev: Vec<bool> = vec![false; m];
    let mut chain_head: Vec<usize> = (0..m).collect();
    let mut chain_tail: Vec<usize> = (0..m).collect();

    for ov in (1..=MAX_OV).rev() {
        for ki in 0..m {
            if next_node[ki].is_some() {
                continue;
            }
            let s = get_ascii(kept[ki]);
            if s.len() <= ov {
                continue;
            }
            let suf = &s[s.len() - ov..];
            let Some(cands) = prefix_map.get(suf) else {
                continue;
            };
            let head_of_ki = chain_head[ki];
            for &cj in cands {
                if cj == ki || has_prev[cj] || cj == head_of_ki {
                    continue;
                }
                next_node[ki] = Some((cj, ov));
                has_prev[cj] = true;
                let tail_of_cj = chain_tail[cj];
                chain_tail[head_of_ki] = tail_of_cj;
                chain_head[tail_of_cj] = head_of_ki;
                break;
            }
        }
    }

    // Sort chain roots lexicographically for better Brotli LZ77 prefix locality at zero decode cost.
    let mut chain_starts: Vec<usize> = (0..m).filter(|&i| !has_prev[i]).collect();
    chain_starts.sort_by(|&a, &b| {
        get_ascii(kept[a])
            .cmp(get_ascii(kept[b]))
            .then_with(|| a.cmp(&b))
    });

    let mut kept_off: Vec<usize> = vec![0; m];
    for start in chain_starts {
        let mut cur = start;
        let first_s = get_ascii(kept[cur]);
        kept_off[cur] = data.len();
        data.extend_from_slice(first_s);
        while let Some((nxt, ov)) = next_node[cur] {
            let nxt_s = get_ascii(kept[nxt]);
            kept_off[nxt] = data.len() - ov;
            data.extend_from_slice(&nxt_s[ov..]);
            cur = nxt;
        }
    }

    for (ki, &id) in kept.iter().enumerate() {
        let len = get_ascii(id).len();
        placements[id] = (kept_off[ki], len, false);
    }
    for (child_id, parent_ki, rel_off) in embedded {
        let len = get_ascii(child_id).len();
        placements[child_id] = (kept_off[parent_ki] + rel_off, len, false);
    }
}

pub(crate) fn verify_strings(bytes: &[u8], hdr: &IbcHeader) -> Result<(), VerifyError> {
    if hdr.num_strings == 0 {
        return Ok(());
    }
    let base = hdr.strings_off as usize;
    let shdr = bytes
        .get(base..base.saturating_add(8))
        .ok_or_else(|| VerifyError::new("header.bounds", "strings header exceeds file length"))?;
    let ov_count = rd_u32(shdr, 0) as usize;
    let data_len = rd_u32(shdr, 4) as usize;
    let dir_off = base
        .checked_add(8)
        .ok_or_else(|| VerifyError::new("header.overflow", "strings dir overflow"))?;
    let dir_bytes = (hdr.num_strings as usize)
        .checked_mul(4)
        .ok_or_else(|| VerifyError::new("header.overflow", "strings dir size overflow"))?;
    let ov_off = dir_off
        .checked_add(dir_bytes)
        .ok_or_else(|| VerifyError::new("header.overflow", "strings overflow table overflow"))?;
    let ov_bytes = ov_count
        .checked_mul(8)
        .ok_or_else(|| VerifyError::new("header.overflow", "strings overflow size overflow"))?;
    let data_off = ov_off
        .checked_add(ov_bytes)
        .ok_or_else(|| VerifyError::new("header.overflow", "strings data offset overflow"))?;
    let data_end = data_off
        .checked_add(data_len)
        .ok_or_else(|| VerifyError::new("header.overflow", "strings data end overflow"))?;
    if data_end > bytes.len() {
        return Err(VerifyError::new(
            "header.bounds",
            "strings table exceeds file length",
        ));
    }

    for sid in 0..hdr.num_strings as usize {
        let w = rd_u32(bytes, dir_off + sid * 4);
        let is_two_byte = (w & 1) != 0;
        let len_field = w >> 24;
        let (rel_off, byte_len) = if len_field == SMALL_STR_OVERFLOW_LEN {
            let ov_idx = ((w >> 1) & 0x007f_ffff) as usize;
            if ov_idx >= ov_count {
                return Err(VerifyError::new(
                    "strings.entry",
                    format!("string #{sid} overflow index out of bounds"),
                ));
            }
            let e = ov_off + ov_idx * 8;
            (rd_u32(bytes, e) as usize, rd_u32(bytes, e + 4) as usize)
        } else {
            (((w >> 1) & 0x007f_ffff) as usize, len_field as usize)
        };
        let Some(end) = rel_off.checked_add(byte_len) else {
            return Err(VerifyError::new(
                "strings.entry",
                format!("string #{sid} offset overflow"),
            ));
        };
        if end > data_len {
            return Err(VerifyError::new(
                "strings.entry",
                format!("string #{sid} exceeds string data blob"),
            ));
        }
        if is_two_byte && !byte_len.is_multiple_of(2) {
            return Err(VerifyError::new(
                "strings.utf16_align",
                format!("UTF-16 string #{sid} has odd byte length"),
            ));
        }
    }
    Ok(())
}

pub(crate) fn decode_string_entry<'a>(
    bytes: &'a [u8],
    hdr: &IbcHeader,
    id: u32,
) -> Option<StringEntry<'a>> {
    if id >= hdr.num_strings {
        return None;
    }
    let base = hdr.strings_off as usize;
    let shdr = bytes.get(base..base.checked_add(8)?)?;
    let ov_count = rd_u32(shdr, 0) as usize;
    let data_len = rd_u32(shdr, 4) as usize;
    let dir_off = base.checked_add(8)?;
    let entry_off = dir_off.checked_add((id as usize).checked_mul(4)?)?;
    let w = rd_u32(bytes.get(entry_off..entry_off.checked_add(4)?)?, 0);
    let is_two_byte = (w & 1) != 0;
    let len_field = w >> 24;
    let ov_off = dir_off.checked_add((hdr.num_strings as usize).checked_mul(4)?)?;
    let data_off = ov_off.checked_add(ov_count.checked_mul(8)?)?;
    let (rel_off, byte_len) = if len_field == SMALL_STR_OVERFLOW_LEN {
        let ov_idx = ((w >> 1) & 0x007f_ffff) as usize;
        if ov_idx >= ov_count {
            return None;
        }
        let e = ov_off.checked_add(ov_idx.checked_mul(8)?)?;
        let eb = bytes.get(e..e.checked_add(8)?)?;
        (rd_u32(eb, 0) as usize, rd_u32(eb, 4) as usize)
    } else {
        (((w >> 1) & 0x007f_ffff) as usize, len_field as usize)
    };
    if rel_off.checked_add(byte_len)? > data_len {
        return None;
    }
    let abs_start = data_off.checked_add(rel_off)?;
    let raw = bytes.get(abs_start..abs_start.checked_add(byte_len)?)?;
    Some(StringEntry {
        raw,
        is_two_byte,
        hash: 0,
    })
}

// =============================================================================
// 2. Compact literal templates (deduplicated keysets + compact SLP values)
// =============================================================================

fn encode_lit_slice(vals: &[LiteralConst], out: &mut Vec<u8>) {
    let mut i = 0usize;
    while i < vals.len() {
        if matches!(vals[i], LiteralConst::Undefined) {
            let mut run = 1usize;
            while i + run < vals.len()
                && run < 255
                && matches!(vals[i + run], LiteralConst::Undefined)
            {
                run += 1;
            }
            if run >= 2 {
                out.push(13);
                out.push(run as u8);
                i += run;
                continue;
            }
        }
        match vals[i] {
            LiteralConst::Undefined => out.push(0),
            LiteralConst::Null => out.push(1),
            LiteralConst::Bool(false) => out.push(2),
            LiteralConst::Bool(true) => out.push(3),
            LiteralConst::F64(n) => {
                let bits = n.to_bits();
                if bits == 0.0f64.to_bits() {
                    out.push(4);
                } else if bits == 1.0f64.to_bits() {
                    out.push(5);
                } else if let Some(v) = exact_i8(n) {
                    out.push(6);
                    out.push(v as u8);
                } else if let Some(v) = exact_i16(n) {
                    out.push(7);
                    out.extend_from_slice(&v.to_le_bytes());
                } else if let Some(v) = exact_i32(n) {
                    out.push(8);
                    out.extend_from_slice(&v.to_le_bytes());
                } else {
                    out.push(9);
                    out.extend_from_slice(&bits.to_le_bytes());
                }
            }
            LiteralConst::Str(id) => {
                if id <= u8::MAX as u32 {
                    out.push(10);
                    out.push(id as u8);
                } else if id <= u16::MAX as u32 {
                    out.push(11);
                    out.extend_from_slice(&(id as u16).to_le_bytes());
                } else {
                    out.push(12);
                    out.extend_from_slice(&id.to_le_bytes());
                }
            }
        }
        i += 1;
    }
}

#[inline]
fn exact_i8(n: f64) -> Option<i8> {
    let v = n as i8;
    ((v as f64).to_bits() == n.to_bits()).then_some(v)
}

#[inline]
fn exact_i16(n: f64) -> Option<i16> {
    let v = n as i16;
    ((v as f64).to_bits() == n.to_bits()).then_some(v)
}

#[inline]
fn exact_i32(n: f64) -> Option<i32> {
    let v = n as i32;
    ((v as f64).to_bits() == n.to_bits()).then_some(v)
}

fn decode_lit_slice(bytes: &[u8], pos: &mut usize, count: usize) -> Option<Vec<LiteralConst>> {
    let mut out = Vec::with_capacity(count.min(1024));
    while out.len() < count {
        let tag = *bytes.get(*pos)?;
        *pos += 1;
        match tag {
            0 => out.push(LiteralConst::Undefined),
            1 => out.push(LiteralConst::Null),
            2 => out.push(LiteralConst::Bool(false)),
            3 => out.push(LiteralConst::Bool(true)),
            4 => out.push(LiteralConst::F64(0.0)),
            5 => out.push(LiteralConst::F64(1.0)),
            6 => {
                let v = *bytes.get(*pos)? as i8;
                *pos += 1;
                out.push(LiteralConst::F64(v as f64));
            }
            7 => {
                let b = bytes.get(*pos..pos.checked_add(2)?)?;
                *pos += 2;
                out.push(LiteralConst::F64(i16::from_le_bytes([b[0], b[1]]) as f64));
            }
            8 => {
                let b = bytes.get(*pos..pos.checked_add(4)?)?;
                *pos += 4;
                out.push(LiteralConst::F64(
                    i32::from_le_bytes([b[0], b[1], b[2], b[3]]) as f64,
                ));
            }
            9 => {
                let b = bytes.get(*pos..pos.checked_add(8)?)?;
                *pos += 8;
                let arr: [u8; 8] = b.try_into().ok()?;
                out.push(LiteralConst::F64(f64::from_bits(u64::from_le_bytes(arr))));
            }
            10 => {
                let id = *bytes.get(*pos)? as u32;
                *pos += 1;
                out.push(LiteralConst::Str(id));
            }
            11 => {
                let b = bytes.get(*pos..pos.checked_add(2)?)?;
                *pos += 2;
                out.push(LiteralConst::Str(rd_u16(b, 0) as u32));
            }
            12 => {
                let b = bytes.get(*pos..pos.checked_add(4)?)?;
                *pos += 4;
                out.push(LiteralConst::Str(rd_u32(b, 0)));
            }
            13 => {
                let run = *bytes.get(*pos)? as usize;
                *pos += 1;
                if run == 0 || out.len().checked_add(run)? > count {
                    return None;
                }
                for _ in 0..run {
                    out.push(LiteralConst::Undefined);
                }
            }
            _ => return None,
        }
    }
    Some(out)
}

fn validate_lit_slice(
    bytes: &[u8],
    pos: &mut usize,
    count: usize,
    num_strings: u32,
    err_kind: &'static str,
    str_err_kind: &'static str,
) -> Result<(), &'static str> {
    let mut done = 0usize;
    while done < count {
        let tag = *bytes.get(*pos).ok_or(err_kind)?;
        *pos += 1;
        match tag {
            0..=5 => done += 1,
            6 => {
                bytes.get(*pos).ok_or(err_kind)?;
                *pos += 1;
                done += 1;
            }
            7 => {
                bytes.get(*pos..pos.checked_add(2).ok_or(err_kind)?).ok_or(err_kind)?;
                *pos += 2;
                done += 1;
            }
            8 => {
                bytes.get(*pos..pos.checked_add(4).ok_or(err_kind)?).ok_or(err_kind)?;
                *pos += 4;
                done += 1;
            }
            9 => {
                bytes.get(*pos..pos.checked_add(8).ok_or(err_kind)?).ok_or(err_kind)?;
                *pos += 8;
                done += 1;
            }
            10 => {
                let id = *bytes.get(*pos).ok_or(err_kind)? as u32;
                *pos += 1;
                if id >= num_strings {
                    return Err(str_err_kind);
                }
                done += 1;
            }
            11 => {
                let b = bytes.get(*pos..pos.checked_add(2).ok_or(err_kind)?).ok_or(err_kind)?;
                *pos += 2;
                if (rd_u16(b, 0) as u32) >= num_strings {
                    return Err(str_err_kind);
                }
                done += 1;
            }
            12 => {
                let b = bytes.get(*pos..pos.checked_add(4).ok_or(err_kind)?).ok_or(err_kind)?;
                *pos += 4;
                if rd_u32(b, 0) >= num_strings {
                    return Err(str_err_kind);
                }
                done += 1;
            }
            13 => {
                let run = *bytes.get(*pos).ok_or(err_kind)? as usize;
                *pos += 1;
                if run == 0 || done.checked_add(run).is_none_or(|n| n > count) {
                    return Err(err_kind);
                }
                done += run;
            }
            _ => return Err(err_kind),
        }
    }
    Ok(())
}

pub(crate) fn encode_obj_tmpls(tmpls: &[Vec<(u32, LiteralConst)>], out: &mut Vec<u8>) {
    if tmpls.is_empty() {
        return;
    }
    let mut keyset_map: HashMap<Vec<u32>, u32> = HashMap::new();
    let mut keysets: Vec<Vec<u32>> = Vec::new();
    let mut tmpl_keyset_ids: Vec<u32> = Vec::with_capacity(tmpls.len());

    for t in tmpls {
        let keys: Vec<u32> = t.iter().map(|&(k, _)| k).collect();
        let kid = if let Some(&id) = keyset_map.get(&keys) {
            id
        } else {
            let id = keysets.len() as u32;
            keyset_map.insert(keys.clone(), id);
            keysets.push(keys);
            id
        };
        tmpl_keyset_ids.push(kid);
    }

    let mut ks_offs: Vec<u32> = Vec::with_capacity(keysets.len());
    let mut ks_blob: Vec<u8> = Vec::new();
    for ks in &keysets {
        ks_offs.push(ks_blob.len() as u32);
        encode_uleb(ks.len() as u32, &mut ks_blob);
        for &k in ks {
            encode_uleb(k, &mut ks_blob);
        }
    }

    let mut val_offs: Vec<u32> = Vec::with_capacity(tmpls.len());
    let mut val_blob: Vec<u8> = Vec::new();
    for (i, t) in tmpls.iter().enumerate() {
        val_offs.push(val_blob.len() as u32);
        encode_uleb(tmpl_keyset_ids[i], &mut val_blob);
        let vals: Vec<LiteralConst> = t.iter().map(|&(_, v)| v).collect();
        encode_lit_slice(&vals, &mut val_blob);
    }

    let wide = ks_blob.len() > u16::MAX as usize || val_blob.len() > u16::MAX as usize;
    let ks_hdr = (keysets.len() as u32) | if wide { WIDE_OFFS_BIT } else { 0 };
    out.extend_from_slice(&ks_hdr.to_le_bytes());
    out.extend_from_slice(&(ks_blob.len() as u32).to_le_bytes());
    out.extend_from_slice(&(val_blob.len() as u32).to_le_bytes());
    if wide {
        for o in ks_offs {
            out.extend_from_slice(&o.to_le_bytes());
        }
        for o in val_offs {
            out.extend_from_slice(&o.to_le_bytes());
        }
    } else {
        for o in ks_offs {
            out.extend_from_slice(&(o as u16).to_le_bytes());
        }
        for o in val_offs {
            out.extend_from_slice(&(o as u16).to_le_bytes());
        }
    }
    out.extend_from_slice(&ks_blob);
    out.extend_from_slice(&val_blob);
}

pub(crate) fn validate_obj_tmpl(
    bytes: &[u8],
    hdr: &IbcHeader,
    id: u16,
) -> Result<(), &'static str> {
    if (id as u32) >= hdr.num_obj_tmpls {
        return Err("obj_tmpls.entry");
    }
    let base = hdr.obj_tmpls_off as usize;
    let ohdr = bytes
        .get(base..base.checked_add(12).ok_or("obj_tmpls.entry")?)
        .ok_or("obj_tmpls.entry")?;
    let raw_nk = rd_u32(ohdr, 0);
    let wide = (raw_nk & WIDE_OFFS_BIT) != 0;
    let num_ks = (raw_nk & !WIDE_OFFS_BIT) as usize;
    let ks_len = rd_u32(ohdr, 4) as usize;
    let val_len = rd_u32(ohdr, 8) as usize;
    let stride = if wide { 4 } else { 2 };

    let ks_dir_off = base.checked_add(12).ok_or("obj_tmpls.entry")?;
    let val_dir_off = ks_dir_off
        .checked_add(num_ks.checked_mul(stride).ok_or("obj_tmpls.entry")?)
        .ok_or("obj_tmpls.entry")?;
    let ks_blob_off = val_dir_off
        .checked_add(
            (hdr.num_obj_tmpls as usize)
                .checked_mul(stride)
                .ok_or("obj_tmpls.entry")?,
        )
        .ok_or("obj_tmpls.entry")?;
    let val_blob_off = ks_blob_off.checked_add(ks_len).ok_or("obj_tmpls.entry")?;
    let val_blob_end = val_blob_off.checked_add(val_len).ok_or("obj_tmpls.entry")?;
    if val_blob_end > bytes.len() {
        return Err("obj_tmpls.entry");
    }

    let vd_entry = val_dir_off
        .checked_add((id as usize).checked_mul(stride).ok_or("obj_tmpls.entry")?)
        .ok_or("obj_tmpls.entry")?;
    let val_rel = if wide {
        rd_u32(bytes, vd_entry) as usize
    } else {
        rd_u16(bytes, vd_entry) as usize
    };
    let val_blob = &bytes[val_blob_off..val_blob_end];
    let mut vpos = val_rel;
    let ks_id = decode_uleb(val_blob, &mut vpos).ok_or("obj_tmpls.entry")? as usize;
    if ks_id >= num_ks {
        return Err("obj_tmpls.entry");
    }

    let kd_entry = ks_dir_off
        .checked_add(ks_id.checked_mul(stride).ok_or("obj_tmpls.entry")?)
        .ok_or("obj_tmpls.entry")?;
    let ks_rel = if wide {
        rd_u32(bytes, kd_entry) as usize
    } else {
        rd_u16(bytes, kd_entry) as usize
    };
    let ks_blob = &bytes[ks_blob_off..val_blob_off];
    let mut kpos = ks_rel;
    let count = decode_uleb(ks_blob, &mut kpos).ok_or("obj_tmpls.entry")? as usize;
    for _ in 0..count {
        let k = decode_uleb(ks_blob, &mut kpos).ok_or("obj_tmpls.entry")?;
        if k >= hdr.num_strings {
            return Err("obj_tmpls.key");
        }
    }
    validate_lit_slice(
        val_blob,
        &mut vpos,
        count,
        hdr.num_strings,
        "obj_tmpls.entry",
        "obj_tmpls.str",
    )
}

pub(crate) fn decode_obj_tmpl(
    bytes: &[u8],
    hdr: &IbcHeader,
    id: u16,
) -> Option<Vec<(u32, LiteralConst)>> {
    if (id as u32) >= hdr.num_obj_tmpls {
        return None;
    }
    let base = hdr.obj_tmpls_off as usize;
    let ohdr = bytes.get(base..base.checked_add(12)?)?;
    let raw_nk = rd_u32(ohdr, 0);
    let wide = (raw_nk & WIDE_OFFS_BIT) != 0;
    let num_ks = (raw_nk & !WIDE_OFFS_BIT) as usize;
    let ks_len = rd_u32(ohdr, 4) as usize;
    let val_len = rd_u32(ohdr, 8) as usize;
    let stride = if wide { 4 } else { 2 };

    let ks_dir_off = base.checked_add(12)?;
    let val_dir_off = ks_dir_off.checked_add(num_ks.checked_mul(stride)?)?;
    let ks_blob_off = val_dir_off.checked_add((hdr.num_obj_tmpls as usize).checked_mul(stride)?)?;
    let val_blob_off = ks_blob_off.checked_add(ks_len)?;
    let val_blob_end = val_blob_off.checked_add(val_len)?;
    if val_blob_end > bytes.len() {
        return None;
    }

    let vd_entry = val_dir_off.checked_add((id as usize).checked_mul(stride)?)?;
    let val_rel = if wide {
        rd_u32(bytes, vd_entry) as usize
    } else {
        rd_u16(bytes, vd_entry) as usize
    };
    let val_blob = &bytes[val_blob_off..val_blob_end];
    let mut vpos = val_rel;
    let ks_id = decode_uleb(val_blob, &mut vpos)? as usize;
    if ks_id >= num_ks {
        return None;
    }

    let kd_entry = ks_dir_off.checked_add(ks_id.checked_mul(stride)?)?;
    let ks_rel = if wide {
        rd_u32(bytes, kd_entry) as usize
    } else {
        rd_u16(bytes, kd_entry) as usize
    };
    let ks_blob = &bytes[ks_blob_off..val_blob_off];
    let mut kpos = ks_rel;
    let count = decode_uleb(ks_blob, &mut kpos)? as usize;
    let mut keys = Vec::with_capacity(count.min(1024));
    for _ in 0..count {
        keys.push(decode_uleb(ks_blob, &mut kpos)?);
    }
    let vals = decode_lit_slice(val_blob, &mut vpos, count)?;
    Some(keys.into_iter().zip(vals).collect())
}

pub(crate) fn encode_arr_tmpls(tmpls: &[Vec<LiteralConst>], out: &mut Vec<u8>) {
    if tmpls.is_empty() {
        return;
    }
    let mut offs: Vec<u32> = Vec::with_capacity(tmpls.len());
    let mut blob: Vec<u8> = Vec::new();
    for t in tmpls {
        offs.push(blob.len() as u32);
        encode_uleb(t.len() as u32, &mut blob);
        encode_lit_slice(t, &mut blob);
    }
    let wide = blob.len() > u16::MAX as usize;
    let ahdr = (blob.len() as u32) | if wide { WIDE_OFFS_BIT } else { 0 };
    out.extend_from_slice(&ahdr.to_le_bytes());
    if wide {
        for o in offs {
            out.extend_from_slice(&o.to_le_bytes());
        }
    } else {
        for o in offs {
            out.extend_from_slice(&(o as u16).to_le_bytes());
        }
    }
    out.extend_from_slice(&blob);
}

pub(crate) fn validate_arr_tmpl(
    bytes: &[u8],
    hdr: &IbcHeader,
    id: u16,
) -> Result<(), &'static str> {
    if (id as u32) >= hdr.num_arr_tmpls {
        return Err("arr_tmpls.entry");
    }
    let base = hdr.arr_tmpls_off as usize;
    let ahdr = rd_u32(
        bytes
            .get(base..base.checked_add(4).ok_or("arr_tmpls.entry")?)
            .ok_or("arr_tmpls.entry")?,
        0,
    );
    let wide = (ahdr & WIDE_OFFS_BIT) != 0;
    let blob_len = (ahdr & !WIDE_OFFS_BIT) as usize;
    let stride = if wide { 4 } else { 2 };
    let dir_off = base.checked_add(4).ok_or("arr_tmpls.entry")?;
    let blob_off = dir_off
        .checked_add(
            (hdr.num_arr_tmpls as usize)
                .checked_mul(stride)
                .ok_or("arr_tmpls.entry")?,
        )
        .ok_or("arr_tmpls.entry")?;
    let blob_end = blob_off.checked_add(blob_len).ok_or("arr_tmpls.entry")?;
    if blob_end > bytes.len() {
        return Err("arr_tmpls.entry");
    }
    let entry_off = dir_off
        .checked_add((id as usize).checked_mul(stride).ok_or("arr_tmpls.entry")?)
        .ok_or("arr_tmpls.entry")?;
    let rel = if wide {
        rd_u32(bytes, entry_off) as usize
    } else {
        rd_u16(bytes, entry_off) as usize
    };
    let blob = &bytes[blob_off..blob_end];
    let mut pos = rel;
    let count = decode_uleb(blob, &mut pos).ok_or("arr_tmpls.entry")? as usize;
    validate_lit_slice(
        blob,
        &mut pos,
        count,
        hdr.num_strings,
        "arr_tmpls.entry",
        "arr_tmpls.str",
    )
}

pub(crate) fn decode_arr_tmpl(
    bytes: &[u8],
    hdr: &IbcHeader,
    id: u16,
) -> Option<Vec<LiteralConst>> {
    if (id as u32) >= hdr.num_arr_tmpls {
        return None;
    }
    let base = hdr.arr_tmpls_off as usize;
    let ahdr = rd_u32(bytes.get(base..base.checked_add(4)?)?, 0);
    let wide = (ahdr & WIDE_OFFS_BIT) != 0;
    let blob_len = (ahdr & !WIDE_OFFS_BIT) as usize;
    let stride = if wide { 4 } else { 2 };
    let dir_off = base.checked_add(4)?;
    let blob_off = dir_off.checked_add((hdr.num_arr_tmpls as usize).checked_mul(stride)?)?;
    let blob_end = blob_off.checked_add(blob_len)?;
    if blob_end > bytes.len() {
        return None;
    }
    let entry_off = dir_off.checked_add((id as usize).checked_mul(stride)?)?;
    let rel = if wide {
        rd_u32(bytes, entry_off) as usize
    } else {
        rd_u16(bytes, entry_off) as usize
    };
    let blob = &bytes[blob_off..blob_end];
    let mut pos = rel;
    let count = decode_uleb(blob, &mut pos)? as usize;
    decode_lit_slice(blob, &mut pos, count)
}
