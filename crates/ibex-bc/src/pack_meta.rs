//! Compact binary codecs for IBC v2 exception handlers, function metadata, and debug line streams.

use crate::format::{
    ExceptionHandler, FuncBuild, FunctionMeta, IBC_FLAG_DEBUG_FUNC_FILE, IBC_FLAG_FUNC_PACKAGES,
    IBC_FLAG_HAS_DEBUG, IbcHeader, LineEntry, ModuleView, rd_u16, rd_u32,
};
use crate::pack::{WIDE_OFFS_BIT, decode_sleb, decode_uleb, encode_sleb, encode_uleb};
use crate::verify::VerifyError;

pub const SMALL_FUNC_META_SIZE: usize = 12;
pub const OVERFLOW_FUNC_META_SIZE: usize = 28;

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
            return Err(VerifyError::new(
                "exc.order",
                "exc directory not strictly sorted",
            ));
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

fn find_exc_func_stream_off(
    bytes: &[u8],
    hdr: &IbcHeader,
    func_id: u32,
) -> Option<(usize, usize)> {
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
            let w0 = code_off | (((f.num_regs - 1) as u32) << 22) | ((has_exc as u32) << 30);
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
    let small_off = (hdr.funcs_off as usize)
        .checked_add((id as usize).checked_mul(SMALL_FUNC_META_SIZE)?)?;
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

pub(crate) type DebugSectionLayout = (u32, usize, bool, usize, Option<usize>, usize, usize);

pub(crate) fn debug_section_layout(
    bytes: &[u8],
    hdr: &IbcHeader,
    debug_off: usize,
) -> Option<DebugSectionLayout> {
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

pub(crate) fn decode_debug_func_source_file(
    view: &ModuleView<'_>,
    func_id: u32,
) -> Option<String> {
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
            (
                ((tag & 0x3f) as u32),
                ((tag >> 6) & 1) as i64,
                decode_sleb(slice, &mut pos)? as i64,
            )
        } else if (tag & 0xc0) == 0x80 {
            ((tag & 0x3f) as u32, 1i64, 0i64)
        } else if tag != 0xff {
            (
                (tag & 0x3f) as u32,
                decode_sleb(slice, &mut pos)? as i64,
                decode_sleb(slice, &mut pos)? as i64,
            )
        } else {
            (
                decode_uleb(slice, &mut pos)?,
                decode_sleb(slice, &mut pos)? as i64,
                decode_sleb(slice, &mut pos)? as i64,
            )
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
