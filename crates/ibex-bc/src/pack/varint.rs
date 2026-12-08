//! Unsigned LEB128 and zigzag-encoded signed integers for IBC sections.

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
