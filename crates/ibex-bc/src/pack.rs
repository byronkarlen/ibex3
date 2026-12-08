//! Compact binary codecs for IBC v2 container sections:
//! - 4-byte packed string directory + overflow + substring/overlap string storage
//! - Deduplicated keyset + compact tagged literal templates (object & array)
//! - 12-byte packed function metadata + overflow + optional package table
//! - Sparse varint-encoded exception handler table
//! - Compact DWARF-style delta-encoded debug line streams

use std::collections::HashMap;

use crate::format::{
    ExceptionHandler, FuncBuild, FunctionMeta, IBC_FLAG_DEBUG_FUNC_FILE, IBC_FLAG_FUNC_PACKAGES,
    IBC_FLAG_HAS_DEBUG, IbcHeader, LineEntry, LiteralConst, ModuleView, PoolString, StringEntry,
    rd_u16, rd_u32,
};
use crate::verify::VerifyError;

pub const SMALL_FUNC_META_SIZE: usize = 12;
pub const OVERFLOW_FUNC_META_SIZE: usize = 28;
const SMALL_STR_MAX_LEN: usize = 254;
const SMALL_STR_OVERFLOW_LEN: u32 = 255;
const SMALL_STR_MAX_OFF: usize = (1 << 23) - 1;
const WIDE_OFFS_BIT: u32 = 1 << 31;

mod varint;
use varint::{decode_sleb, decode_uleb, encode_sleb, encode_uleb};

// =============================================================================
// 1. Compact string table + substring/overlap packing
// =============================================================================

/// Pack strings into `[overflow_count: u32, data_len: u32, SmallEntry[N], Overflow[M], data]`.
pub(crate) fn encode_strings(strings: &[PoolString], out: &mut Vec<u8>) {
    if strings.is_empty() {
        return;
    }
    let n = strings.len();
    let mut placements: Vec<(usize, usize, bool)> = vec![(0, 0, false); n];
    let mut data = Vec::<u8>::new();

    // Collect ASCII strings sorted descending by length for exact substring + overlap packing.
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
        for &id in &ascii_ids {
            let b = get_ascii(id);
            let off = data.len();
            data.extend_from_slice(b);
            placements[id] = (off, b.len(), false);
        }
    }

    // UTF-16LE strings: 2-byte aligned at end of string data blob, with substring reuse.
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

/// Exact substring deduplication + greedy suffix-prefix overlap chaining for ASCII strings.
fn pack_ascii_optimized<'a>(
    ascii_ids: &mut [usize],
    get_ascii: impl Fn(usize) -> &'a [u8],
    placements: &mut [(usize, usize, bool)],
    data: &mut Vec<u8>,
) {
    // 1. Sort descending by length (tie-break deterministically by id).
    ascii_ids.sort_by(|&a, &b| get_ascii(b).len().cmp(&get_ascii(a).len()).then_with(|| a.cmp(&b)));

    // 2. Eliminate strings that are exact substrings of a longer string.
    //    Use a 3-byte trigram index (and 2-byte / 1-byte maps for tiny strings) over kept strings.
    let mut kept: Vec<usize> = Vec::with_capacity(ascii_ids.len());
    let mut embedded: Vec<(usize, usize, usize)> = Vec::new(); // (child_id, kept_idx, rel_off)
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
                        bigrams.entry([s[pos], s[pos + 1]]).or_insert((ki, pos as u32));
                    }
                    if pos + 3 <= s.len() {
                        let list = trigrams.entry([s[pos], s[pos + 1], s[pos + 2]]).or_default();
                        if list.len() < 16 {
                            list.push((ki, pos as u32));
                        }
                    }
                }
            }
        }
    }

    // 3. Greedy suffix-prefix overlap chaining over `kept` strings.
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

    let mut next_node: Vec<Option<(usize, usize)>> = vec![None; m]; // (next_ki, overlap_len)
    let mut has_prev: Vec<bool> = vec![false; m];
    let mut chain_head: Vec<usize> = (0..m).collect();
    let mut chain_tail: Vec<usize> = (0..m).collect();

    // Try longer overlaps first (MAX_OV down to 1) for maximum byte savings.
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
                // Merge chain(ki) -> chain(cj) with overlap `ov`.
                next_node[ki] = Some((cj, ov));
                has_prev[cj] = true;
                let tail_of_cj = chain_tail[cj];
                chain_tail[head_of_ki] = tail_of_cj;
                // Update chain_head along cj's chain? Only head/tail pointers of endpoints matter
                // because we only check `cj == chain_head[ki]` and `ki` is always a tail!
                chain_head[tail_of_cj] = head_of_ki;
                break;
            }
        }
    }

    // 4. Emit chains into `data`, recording each kept string's starting offset.
    let mut kept_off: Vec<usize> = vec![0; m];
    for start in 0..m {
        if has_prev[start] {
            continue;
        }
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

// =============================================================================
// 3. Sparse varint exception handler table
// =============================================================================

/// Layout when `num_exc > 0`:
/// - `num_exc_funcs: u32`, `stream_len: u32`
/// - `(func_id: u32, stream_off: u32)[num_exc_funcs]` sorted strictly ascending by `func_id`
/// - `stream[stream_len]`: at each `stream_off`, `count: uvarint`, followed by `count` entries of
///   `(try_start: uvarint, try_len: uvarint, handler_pc: uvarint, exc_reg: uvarint)`.
pub(crate) fn encode_exc(funcs: &[FuncBuild], out: &mut Vec<u8>) -> u32 {
    let mut dir: Vec<(u32, u32)> = Vec::new();
    let mut stream: Vec<u8> = Vec::new();
    let mut total: u32 = 0;

    for (fid, f) in funcs.iter().enumerate() {
        if f.handlers.is_empty() {
            continue;
        }
        dir.push((fid as u32, stream.len() as u32));
        encode_uleb(f.handlers.len() as u32, &mut stream);
        for h in &f.handlers {
            let try_len = h.try_end.wrapping_sub(h.try_start);
            encode_uleb(h.try_start, &mut stream);
            encode_uleb(try_len, &mut stream);
            encode_uleb(h.handler_pc, &mut stream);
            encode_uleb(h.exc_reg as u32, &mut stream);
            total += 1;
        }
    }
    if total == 0 {
        return 0;
    }
    out.extend_from_slice(&(dir.len() as u32).to_le_bytes());
    out.extend_from_slice(&(stream.len() as u32).to_le_bytes());
    for (fid, off) in dir {
        out.extend_from_slice(&fid.to_le_bytes());
        out.extend_from_slice(&off.to_le_bytes());
    }
    out.extend_from_slice(&stream);
    total
}

pub(crate) fn verify_exc(bytes: &[u8], hdr: &IbcHeader) -> Result<(), VerifyError> {
    if hdr.num_exc == 0 {
        return Ok(());
    }
    let base = hdr.exc_off as usize;
    let ehdr = bytes
        .get(base..base.saturating_add(8))
        .ok_or_else(|| VerifyError::new("header.bounds", "exc header exceeds file length"))?;
    let num_exc_funcs = rd_u32(ehdr, 0) as usize;
    let stream_len = rd_u32(ehdr, 4) as usize;
    let dir_off = base
        .checked_add(8)
        .ok_or_else(|| VerifyError::new("header.overflow", "exc dir overflow"))?;
    let dir_bytes = num_exc_funcs
        .checked_mul(8)
        .ok_or_else(|| VerifyError::new("header.overflow", "exc dir size overflow"))?;
    let stream_off = dir_off
        .checked_add(dir_bytes)
        .ok_or_else(|| VerifyError::new("header.overflow", "exc stream offset overflow"))?;
    let stream_end = stream_off
        .checked_add(stream_len)
        .ok_or_else(|| VerifyError::new("header.overflow", "exc stream end overflow"))?;
    if stream_end > bytes.len() {
        return Err(VerifyError::new(
            "header.bounds",
            "exc table exceeds file length",
        ));
    }
    let stream = &bytes[stream_off..stream_end];
    let mut prev_fid: Option<u32> = None;
    let mut counted: u32 = 0;
    for i in 0..num_exc_funcs {
        let e = dir_off + i * 8;
        let fid = rd_u32(bytes, e);
        let rel = rd_u32(bytes, e + 4) as usize;
        if fid >= hdr.num_functions {
            return Err(VerifyError::new("exc.func_id", "exc func_id out of bounds"));
        }
        if let Some(p) = prev_fid
            && fid <= p
        {
            return Err(VerifyError::new("exc.order", "exc directory not strictly sorted"));
        }
        prev_fid = Some(fid);
        let mut pos = rel;
        let count = decode_uleb(stream, &mut pos)
            .ok_or_else(|| VerifyError::new("exc.decode", "truncated exc count"))?;
        if count > u16::MAX as u32 {
            return Err(VerifyError::new("exc.count", "exc count exceeds u16"));
        }
        for _ in 0..count {
            let _ts = decode_uleb(stream, &mut pos)
                .ok_or_else(|| VerifyError::new("exc.decode", "truncated exc try_start"))?;
            let _tl = decode_uleb(stream, &mut pos)
                .ok_or_else(|| VerifyError::new("exc.decode", "truncated exc try_len"))?;
            let _hp = decode_uleb(stream, &mut pos)
                .ok_or_else(|| VerifyError::new("exc.decode", "truncated exc handler_pc"))?;
            let er = decode_uleb(stream, &mut pos)
                .ok_or_else(|| VerifyError::new("exc.decode", "truncated exc exc_reg"))?;
            if er > u16::MAX as u32 {
                return Err(VerifyError::new("exc.reg", "exc_reg exceeds u16"));
            }
        }
        counted = counted
            .checked_add(count)
            .ok_or_else(|| VerifyError::new("exc.overflow", "exc total overflow"))?;
    }
    if counted != hdr.num_exc {
        return Err(VerifyError::new(
            "exc.total",
            "header.num_exc disagrees with decoded handler count",
        ));
    }
    Ok(())
}

fn find_exc_func_stream_off(bytes: &[u8], hdr: &IbcHeader, func_id: u32) -> Option<(usize, usize)> {
    if hdr.num_exc == 0 {
        return None;
    }
    let base = hdr.exc_off as usize;
    let ehdr = bytes.get(base..base.checked_add(8)?)?;
    let num_exc_funcs = rd_u32(ehdr, 0) as usize;
    let stream_len = rd_u32(ehdr, 4) as usize;
    let dir_off = base.checked_add(8)?;
    let stream_off = dir_off.checked_add(num_exc_funcs.checked_mul(8)?)?;
    let stream_end = stream_off.checked_add(stream_len)?;
    if stream_end > bytes.len() {
        return None;
    }
    let mut lo = 0usize;
    let mut hi = num_exc_funcs;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let mid_fid = rd_u32(bytes, dir_off + mid * 8);
        if mid_fid < func_id {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo >= num_exc_funcs {
        return None;
    }
    let e = dir_off + lo * 8;
    if rd_u32(bytes, e) != func_id {
        return None;
    }
    let rel = rd_u32(bytes, e + 4) as usize;
    Some((stream_off, rel))
}

pub(crate) fn decode_func_handlers(
    bytes: &[u8],
    hdr: &IbcHeader,
    func_id: u32,
) -> Option<Vec<ExceptionHandler>> {
    let Some((stream_off, rel)) = find_exc_func_stream_off(bytes, hdr, func_id) else {
        return Some(Vec::new());
    };
    let stream_len = rd_u32(bytes, hdr.exc_off as usize + 4) as usize;
    let stream = bytes.get(stream_off..stream_off.checked_add(stream_len)?)?;
    let mut pos = rel;
    let count = decode_uleb(stream, &mut pos)? as usize;
    let mut out = Vec::with_capacity(count.min(64));
    for _ in 0..count {
        let try_start = decode_uleb(stream, &mut pos)?;
        let try_len = decode_uleb(stream, &mut pos)?;
        let handler_pc = decode_uleb(stream, &mut pos)?;
        let exc_reg = decode_uleb(stream, &mut pos)? as u16;
        out.push(ExceptionHandler {
            try_start,
            try_end: try_start.wrapping_add(try_len),
            handler_pc,
            exc_reg,
            pad: 0,
        });
    }
    Some(out)
}

fn decode_func_exc_count(bytes: &[u8], hdr: &IbcHeader, func_id: u32) -> u16 {
    let Some((stream_off, rel)) = find_exc_func_stream_off(bytes, hdr, func_id) else {
        return 0;
    };
    let stream_len = rd_u32(bytes, hdr.exc_off as usize + 4) as usize;
    let Some(stream) = bytes.get(stream_off..stream_off.saturating_add(stream_len)) else {
        return 0;
    };
    let mut pos = rel;
    decode_uleb(stream, &mut pos).unwrap_or(0) as u16
}

// =============================================================================
// 4. Compact 12-byte FunctionMeta + overflow table + optional packages
// =============================================================================

/// Bit layout of 12-byte `SmallFuncMeta`:
/// - `w0`: `code_off: 22` | `num_regs_m1: 8` | `has_exc: 1` | `is_overflow: 1`
///   (if `is_overflow == 1`: `w0 = (overflow_idx & 0x7FFF_FFFF) | 0x8000_0000`)
/// - `w1`: `code_len: 14` | `name_str: 16` | `reserved: 2`
/// - `w2`: `num_ics: 8` | `num_params: 6` | `num_upvalues: 6` | `flags_lo: 7` | `spec_len: 5`
pub(crate) fn encode_funcs(
    funcs: &[FuncBuild],
    code_offs: &[u32],
    func_packages: &[u32],
    out: &mut Vec<u8>,
) -> bool {
    let mut overflows: Vec<[u8; OVERFLOW_FUNC_META_SIZE]> = Vec::new();
    for (i, f) in funcs.iter().enumerate() {
        let code_off = code_offs[i];
        let code_len = f.code.len() as u32;
        let has_exc = !f.handlers.is_empty();
        let flags_lo = f.flags & 0x7f;
        let spec_len = f.flags >> 8;
        let flags_bit7 = (f.flags & 0x80) != 0;

        let fits_small = code_off < (1 << 22)
            && f.num_regs >= 1
            && f.num_regs <= 256
            && code_len < (1 << 14)
            && f.name_str < 65535
            && f.num_ics < 256
            && f.num_params < 64
            && f.num_upvalues < 64
            && !flags_bit7
            && spec_len < 32;

        if fits_small {
            let w0 = code_off
                | (((f.num_regs - 1) as u32) << 22)
                | ((has_exc as u32) << 30);
            let w1 = code_len | (f.name_str << 14);
            let w2 = (f.num_ics as u32)
                | ((f.num_params as u32) << 8)
                | ((f.num_upvalues as u32) << 14)
                | ((flags_lo as u32) << 20)
                | ((spec_len as u32) << 27);
            out.extend_from_slice(&w0.to_le_bytes());
            out.extend_from_slice(&w1.to_le_bytes());
            out.extend_from_slice(&w2.to_le_bytes());
        } else {
            let ov_idx = overflows.len() as u32;
            let mut ov = [0u8; OVERFLOW_FUNC_META_SIZE];
            ov[0..4].copy_from_slice(&code_off.to_le_bytes());
            ov[4..8].copy_from_slice(&code_len.to_le_bytes());
            ov[8..12].copy_from_slice(&f.name_str.to_le_bytes());
            ov[12..14].copy_from_slice(&f.num_regs.to_le_bytes());
            ov[14..16].copy_from_slice(&f.num_params.to_le_bytes());
            ov[16..18].copy_from_slice(&f.num_ics.to_le_bytes());
            ov[18..20].copy_from_slice(&f.num_upvalues.to_le_bytes());
            ov[20..22].copy_from_slice(&f.flags.to_le_bytes());
            ov[22..24].copy_from_slice(&(has_exc as u16).to_le_bytes());
            overflows.push(ov);

            let w0 = ov_idx | (1u32 << 31);
            out.extend_from_slice(&w0.to_le_bytes());
            out.extend_from_slice(&0u32.to_le_bytes());
            out.extend_from_slice(&0u32.to_le_bytes());
        }
    }

    out.extend_from_slice(&(overflows.len() as u32).to_le_bytes());
    for ov in overflows {
        out.extend_from_slice(&ov);
    }

    let has_packages = func_packages.iter().any(|&p| p != u32::MAX);
    if has_packages {
        for i in 0..funcs.len() {
            let p = func_packages.get(i).copied().unwrap_or(u32::MAX);
            out.extend_from_slice(&p.to_le_bytes());
        }
    }
    has_packages
}

pub(crate) fn funcs_section_end(bytes: &[u8], hdr: &IbcHeader) -> Option<usize> {
    let small_bytes = (hdr.num_functions as usize).checked_mul(SMALL_FUNC_META_SIZE)?;
    let ov_hdr_off = (hdr.funcs_off as usize).checked_add(small_bytes)?;
    let ov_count = rd_u32(bytes.get(ov_hdr_off..ov_hdr_off.checked_add(4)?)?, 0) as usize;
    let ov_end = ov_hdr_off
        .checked_add(4)?
        .checked_add(ov_count.checked_mul(OVERFLOW_FUNC_META_SIZE)?)?;
    let end = if (hdr.flags & IBC_FLAG_FUNC_PACKAGES) != 0 {
        ov_end.checked_add((hdr.num_functions as usize).checked_mul(4)?)?
    } else {
        ov_end
    };
    (end <= bytes.len()).then_some(end)
}

pub(crate) fn verify_funcs(bytes: &[u8], hdr: &IbcHeader) -> Result<usize, VerifyError> {
    let small_bytes = (hdr.num_functions as usize)
        .checked_mul(SMALL_FUNC_META_SIZE)
        .ok_or_else(|| VerifyError::new("header.overflow", "funcs size overflow"))?;
    let ov_hdr_off = (hdr.funcs_off as usize)
        .checked_add(small_bytes)
        .ok_or_else(|| VerifyError::new("header.overflow", "funcs overflow offset"))?;
    let ov_hdr = bytes
        .get(ov_hdr_off..ov_hdr_off.saturating_add(4))
        .ok_or_else(|| VerifyError::new("header.bounds", "funcs table exceeds file length"))?;
    let ov_count = rd_u32(ov_hdr, 0) as usize;
    let ov_off = ov_hdr_off + 4;
    let ov_end = ov_off
        .checked_add(
            ov_count
                .checked_mul(OVERFLOW_FUNC_META_SIZE)
                .ok_or_else(|| VerifyError::new("header.overflow", "overflow funcs size overflow"))?,
        )
        .ok_or_else(|| VerifyError::new("header.overflow", "overflow funcs end overflow"))?;
    let end = if (hdr.flags & IBC_FLAG_FUNC_PACKAGES) != 0 {
        ov_end
            .checked_add(
                (hdr.num_functions as usize)
                    .checked_mul(4)
                    .ok_or_else(|| VerifyError::new("header.overflow", "func_packages overflow"))?,
            )
            .ok_or_else(|| VerifyError::new("header.overflow", "func_packages end overflow"))?
    } else {
        ov_end
    };
    if end > bytes.len() {
        return Err(VerifyError::new(
            "header.bounds",
            "funcs overflow/packages exceeds file length",
        ));
    }
    for i in 0..hdr.num_functions as usize {
        let w0 = rd_u32(bytes, hdr.funcs_off as usize + i * SMALL_FUNC_META_SIZE);
        if (w0 & (1u32 << 31)) != 0 {
            let ov_idx = (w0 & 0x7fff_ffff) as usize;
            if ov_idx >= ov_count {
                return Err(VerifyError::new(
                    "funcs.overflow_idx",
                    format!("func #{i} overflow index out of bounds"),
                ));
            }
        }
    }
    Ok(end)
}

pub(crate) fn decode_func_meta(bytes: &[u8], hdr: &IbcHeader, id: u32) -> Option<FunctionMeta> {
    if id >= hdr.num_functions {
        return None;
    }
    let small_off = (hdr.funcs_off as usize).checked_add((id as usize).checked_mul(SMALL_FUNC_META_SIZE)?)?;
    let b = bytes.get(small_off..small_off.checked_add(SMALL_FUNC_META_SIZE)?)?;
    let w0 = rd_u32(b, 0);
    let w1 = rd_u32(b, 4);
    let w2 = rd_u32(b, 8);

    let is_ov = (w0 & (1u32 << 31)) != 0;
    let has_pkgs = (hdr.flags & IBC_FLAG_FUNC_PACKAGES) != 0;
    let (ov_hdr_off, ov_count) = if is_ov || has_pkgs {
        let oho = (hdr.funcs_off as usize)
            .checked_add((hdr.num_functions as usize).checked_mul(SMALL_FUNC_META_SIZE)?)?;
        let oc = rd_u32(bytes.get(oho..oho.checked_add(4)?)?, 0) as usize;
        (oho, oc)
    } else {
        (0, 0)
    };

    let package_str = if has_pkgs {
        let pkg_off = ov_hdr_off
            .checked_add(4)?
            .checked_add(ov_count.checked_mul(OVERFLOW_FUNC_META_SIZE)?)?
            .checked_add((id as usize).checked_mul(4)?)?;
        rd_u32(bytes.get(pkg_off..pkg_off.checked_add(4)?)?, 0)
    } else {
        u32::MAX
    };

    let (code_off, code_len, name_str, num_regs, num_params, num_ics, num_upvalues, flags, has_exc) =
        if is_ov {
            let ov_idx = (w0 & 0x7fff_ffff) as usize;
            if ov_idx >= ov_count {
                return None;
            }
            let off = ov_hdr_off
                .checked_add(4)?
                .checked_add(ov_idx.checked_mul(OVERFLOW_FUNC_META_SIZE)?)?;
            let ob = bytes.get(off..off.checked_add(OVERFLOW_FUNC_META_SIZE)?)?;
            (
                rd_u32(ob, 0),
                rd_u32(ob, 4),
                rd_u32(ob, 8),
                rd_u16(ob, 12),
                rd_u16(ob, 14),
                rd_u16(ob, 16),
                rd_u16(ob, 18),
                rd_u16(ob, 20),
                rd_u16(ob, 22) != 0,
            )
        } else {
            let code_off = w0 & 0x003f_ffff;
            let num_regs = (((w0 >> 22) & 0xff) as u16) + 1;
            let has_exc = ((w0 >> 30) & 1) != 0;
            let code_len = w1 & 0x3fff;
            let name_str = (w1 >> 14) & 0xffff;
            let num_ics = (w2 & 0xff) as u16;
            let num_params = ((w2 >> 8) & 0x3f) as u16;
            let num_upvalues = ((w2 >> 14) & 0x3f) as u16;
            let flags_lo = ((w2 >> 20) & 0x7f) as u16;
            let spec_len = ((w2 >> 27) & 0x1f) as u16;
            let flags = flags_lo | (spec_len << 8);
            (
                code_off,
                code_len,
                name_str,
                num_regs,
                num_params,
                num_ics,
                num_upvalues,
                flags,
                has_exc,
            )
        };

    let exc_count = if has_exc {
        decode_func_exc_count(bytes, hdr, id)
    } else {
        0
    };

    Some(FunctionMeta {
        code_off,
        code_len,
        name_str,
        exc_start: 0,
        exc_count,
        num_regs,
        num_params,
        num_ics,
        num_upvalues,
        flags,
        package_str,
    })
}

// =============================================================================
// 5. Compact DWARF-style delta-encoded debug section
// =============================================================================

/// Layout when `IBC_FLAG_HAS_DEBUG` is set (starts immediately at `funcs_section_end`):
/// - `source_file: u32` (`u32::MAX` if none)
/// - `stream_len_and_wide: u32` (bit 31 = 32-bit vs 16-bit offsets, bits 0..31 = `stream_len`)
/// - if `stream_len > 0`: `offs[num_functions + 1]` (`u16` or `u32`, monotonically non-decreasing,
///   last entry == `stream_len`)
/// - if `IBC_FLAG_DEBUG_FUNC_FILE`: `func_source_files[num_functions]` (`u32`, `0` = inherit, `id+1`)
/// - `stream[stream_len]`
pub(crate) fn encode_debug(
    num_functions: usize,
    source_file: Option<u32>,
    func_lines: &[Vec<LineEntry>],
    func_source_files: &[Option<u32>],
    out: &mut Vec<u8>,
) -> (bool, bool) {
    let has_any_lines = func_lines.iter().any(|l| !l.is_empty());
    let has_distinct_func_file = func_source_files
        .iter()
        .any(|f| f.is_some() && *f != source_file);
    let has_debug = source_file.is_some() || has_any_lines || has_distinct_func_file;
    if !has_debug {
        return (false, false);
    }

    let mut offs: Vec<u32> = Vec::with_capacity(num_functions + 1);
    let mut stream: Vec<u8> = Vec::new();
    for i in 0..num_functions {
        offs.push(stream.len() as u32);
        if let Some(lines) = func_lines.get(i) {
            encode_line_stream(lines, &mut stream);
        }
    }
    offs.push(stream.len() as u32);

    let wide = stream.len() > u16::MAX as usize;
    let slen_word = (stream.len() as u32) | if wide { WIDE_OFFS_BIT } else { 0 };
    out.extend_from_slice(&source_file.unwrap_or(u32::MAX).to_le_bytes());
    out.extend_from_slice(&slen_word.to_le_bytes());
    if !stream.is_empty() {
        if wide {
            for o in offs {
                out.extend_from_slice(&o.to_le_bytes());
            }
        } else {
            for o in offs {
                out.extend_from_slice(&(o as u16).to_le_bytes());
            }
        }
    }
    if has_distinct_func_file {
        for i in 0..num_functions {
            let fn_src = func_source_files
                .get(i)
                .copied()
                .flatten()
                .filter(|&id| Some(id) != source_file)
                .map_or(0, |id| id + 1);
            out.extend_from_slice(&fn_src.to_le_bytes());
        }
    }
    out.extend_from_slice(&stream);
    (true, has_distinct_func_file)
}

fn encode_line_stream(entries: &[LineEntry], out: &mut Vec<u8>) {
    let mut prev_pc: u32 = 0;
    let mut prev_line: i64 = 1;
    let mut prev_col: i64 = 1;
    for e in entries {
        let dpc = e.pc.saturating_sub(prev_pc);
        let dline = (e.line as i64) - prev_line;
        let dcol = (e.col as i64) - prev_col;
        if dpc <= 63 && dline == 1 && dcol == 0 {
            out.push(0x80 | (dpc as u8));
        } else if dpc <= 63 && (dline == 0 || dline == 1) && i32::try_from(dcol).is_ok() {
            out.push(((dline as u8) << 6) | (dpc as u8));
            encode_sleb(dcol as i32, out);
        } else if dpc <= 62 && i32::try_from(dline).is_ok() && i32::try_from(dcol).is_ok() {
            out.push(0xc0 | (dpc as u8));
            encode_sleb(dline as i32, out);
            encode_sleb(dcol as i32, out);
        } else {
            out.push(0xff);
            encode_uleb(dpc, out);
            encode_sleb(dline.clamp(i32::MIN as i64, i32::MAX as i64) as i32, out);
            encode_sleb(dcol.clamp(i32::MIN as i64, i32::MAX as i64) as i32, out);
        }
        prev_pc = e.pc;
        prev_line = e.line as i64;
        prev_col = e.col as i64;
    }
}

pub(crate) fn debug_section_layout(
    bytes: &[u8],
    hdr: &IbcHeader,
    debug_off: usize,
) -> Option<(u32, usize, bool, usize, Option<usize>, usize, usize)> {
    // Returns: (source_file, stream_len, wide, offs_off, func_files_off, stream_off, debug_end)
    let dhdr = bytes.get(debug_off..debug_off.checked_add(8)?)?;
    let src_id = rd_u32(dhdr, 0);
    let raw_slen = rd_u32(dhdr, 4);
    let wide = (raw_slen & WIDE_OFFS_BIT) != 0;
    let stream_len = (raw_slen & !WIDE_OFFS_BIT) as usize;
    let offs_off = debug_off.checked_add(8)?;
    let offs_bytes = if stream_len > 0 {
        let stride = if wide { 4 } else { 2 };
        (hdr.num_functions as usize)
            .checked_add(1)?
            .checked_mul(stride)?
    } else {
        0
    };
    let after_offs = offs_off.checked_add(offs_bytes)?;
    let (func_files_off, stream_off) = if (hdr.flags & IBC_FLAG_DEBUG_FUNC_FILE) != 0 {
        let ff_bytes = (hdr.num_functions as usize).checked_mul(4)?;
        (Some(after_offs), after_offs.checked_add(ff_bytes)?)
    } else {
        (None, after_offs)
    };
    let debug_end = stream_off.checked_add(stream_len)?;
    if debug_end > bytes.len() {
        return None;
    }
    Some((
        src_id,
        stream_len,
        wide,
        offs_off,
        func_files_off,
        stream_off,
        debug_end,
    ))
}

pub(crate) fn verify_debug(
    bytes: &[u8],
    hdr: &IbcHeader,
    debug_off: usize,
) -> Result<usize, VerifyError> {
    if bytes.get(debug_off..debug_off.saturating_add(8)).is_none() {
        return Err(VerifyError::new(
            "debug.truncated",
            "debug header exceeds file length",
        ));
    }
    let Some((src_id, stream_len, wide, offs_off, func_files_off, _stream_off, debug_end)) =
        debug_section_layout(bytes, hdr, debug_off)
    else {
        return Err(VerifyError::new(
            "debug.bounds",
            "debug line table exceeds file length",
        ));
    };
    if src_id != u32::MAX && src_id >= hdr.num_strings {
        return Err(VerifyError::new(
            "debug.source_file",
            "debug source file string id out of bounds",
        ));
    }
    if stream_len > 0 {
        let stride = if wide { 4 } else { 2 };
        let mut prev = 0usize;
        for i in 0..=(hdr.num_functions as usize) {
            let p = offs_off + i * stride;
            let o = if wide {
                rd_u32(bytes, p) as usize
            } else {
                rd_u16(bytes, p) as usize
            };
            if o < prev || o > stream_len {
                return Err(VerifyError::new(
                    "debug.bounds",
                    "debug per-function stream offset invalid",
                ));
            }
            prev = o;
        }
    }
    if let Some(ff_off) = func_files_off {
        for i in 0..hdr.num_functions as usize {
            let raw_src = rd_u32(bytes, ff_off + i * 4);
            if raw_src > hdr.num_strings {
                return Err(VerifyError::new(
                    "debug.func_source_file",
                    "debug per-function source file string id out of bounds",
                ));
            }
        }
    }
    Ok(debug_end)
}

pub(crate) fn debug_section_end(view: &ModuleView<'_>) -> Option<usize> {
    let funcs_end = funcs_section_end(view.bytes, &view.header)?;
    if (view.header.flags & IBC_FLAG_HAS_DEBUG) == 0 {
        return Some(funcs_end);
    }
    let (_, _, _, _, _, _, debug_end) = debug_section_layout(view.bytes, &view.header, funcs_end)?;
    Some(debug_end)
}

pub(crate) fn decode_debug_func_source_file(view: &ModuleView<'_>, func_id: u32) -> Option<String> {
    if func_id >= view.header.num_functions {
        return None;
    }
    let debug_off = view.debug_section_off()?;
    let (src_id, _, _, _, func_files_off, _, _) =
        debug_section_layout(view.bytes, &view.header, debug_off)?;
    if let Some(ff_off) = func_files_off {
        let raw_src = rd_u32(view.bytes, ff_off + (func_id as usize) * 4);
        if raw_src != 0 {
            return view.string_to_rust(raw_src - 1);
        }
    }
    if src_id == u32::MAX {
        None
    } else {
        view.string_to_rust(src_id)
    }
}

pub(crate) fn lookup_debug_line(
    view: &ModuleView<'_>,
    func_id: u32,
    target_pc: u32,
) -> Option<(u32, u32)> {
    if func_id >= view.header.num_functions {
        return None;
    }
    let debug_off = view.debug_section_off()?;
    let (_, stream_len, wide, offs_off, _, stream_off, _) =
        debug_section_layout(view.bytes, &view.header, debug_off)?;
    if stream_len == 0 {
        return None;
    }
    let stride = if wide { 4 } else { 2 };
    let p0 = offs_off + (func_id as usize) * stride;
    let p1 = p0 + stride;
    let s0 = if wide {
        rd_u32(view.bytes, p0) as usize
    } else {
        rd_u16(view.bytes, p0) as usize
    };
    let s1 = if wide {
        rd_u32(view.bytes, p1) as usize
    } else {
        rd_u16(view.bytes, p1) as usize
    };
    if s0 >= s1 || s1 > stream_len {
        return None;
    }
    let slice = &view.bytes[stream_off + s0..stream_off + s1];
    let mut pos = 0usize;
    let mut pc: u32 = 0;
    let mut line: i64 = 1;
    let mut col: i64 = 1;
    let mut best: Option<(u32, u32)> = None;

    while pos < slice.len() {
        let tag = slice[pos];
        pos += 1;
        let (dpc, dline, dcol) = if (tag & 0x80) == 0 {
            (((tag & 0x3f) as u32), ((tag >> 6) & 1) as i64, decode_sleb(slice, &mut pos)? as i64)
        } else if (tag & 0xc0) == 0x80 {
            ((tag & 0x3f) as u32, 1i64, 0i64)
        } else if tag != 0xff {
            ((tag & 0x3f) as u32, decode_sleb(slice, &mut pos)? as i64, decode_sleb(slice, &mut pos)? as i64)
        } else {
            (decode_uleb(slice, &mut pos)?, decode_sleb(slice, &mut pos)? as i64, decode_sleb(slice, &mut pos)? as i64)
        };
        pc = pc.saturating_add(dpc);
        line += dline;
        col += dcol;
        if pc <= target_pc {
            best = Some((line.max(0) as u32, col.max(0) as u32));
        } else {
            break;
        }
    }
    best
}
