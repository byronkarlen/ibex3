//! Feature-gated `node:zlib` host operations over already-linked `flate2` (`LLP 0019`).

use super::{alloc_u8_array, extract_bytes, throw_io};
use flate2::Compression;
use flate2::read::{DeflateDecoder, GzDecoder, ZlibDecoder};
use flate2::write::{DeflateEncoder, GzEncoder, ZlibEncoder};
use ibex_value::Value;
use ibex_vm::Vm;
use std::io::{Read, Write};

pub const OP_ZLIB_OP: u16 = 50;

/// kind: 0=gzip, 1=gunzip, 2=deflate, 3=inflate, 4=deflateRaw, 5=inflateRaw
pub fn dispatch_zlib(vm: &mut Vm, args: &[Value], op: u16) -> Result<Value, Value> {
    if op != OP_ZLIB_OP {
        return Ok(Value::UNDEFINED);
    }
    let kind = args.first().and_then(|v| v.as_f64()).unwrap_or(-1.0) as i32;
    let input = extract_bytes(vm, args.get(1).copied().unwrap_or(Value::UNDEFINED))?;

    let out = match kind {
        0 => {
            let mut enc = GzEncoder::new(Vec::new(), Compression::default());
            enc.write_all(&input)
                .and_then(|()| enc.finish())
                .map_err(|e| throw_io(vm, &format!("gzip failed: {e}")))?
        }
        1 => {
            let mut dec = GzDecoder::new(&input[..]);
            let mut buf = Vec::new();
            dec.read_to_end(&mut buf)
                .map_err(|e| throw_io(vm, &format!("gunzip failed: {e}")))?;
            buf
        }
        2 => {
            let mut enc = ZlibEncoder::new(Vec::new(), Compression::default());
            enc.write_all(&input)
                .and_then(|()| enc.finish())
                .map_err(|e| throw_io(vm, &format!("deflate failed: {e}")))?
        }
        3 => {
            let mut dec = ZlibDecoder::new(&input[..]);
            let mut buf = Vec::new();
            dec.read_to_end(&mut buf)
                .map_err(|e| throw_io(vm, &format!("inflate failed: {e}")))?;
            buf
        }
        4 => {
            let mut enc = DeflateEncoder::new(Vec::new(), Compression::default());
            enc.write_all(&input)
                .and_then(|()| enc.finish())
                .map_err(|e| throw_io(vm, &format!("deflateRaw failed: {e}")))?
        }
        5 => {
            let mut dec = DeflateDecoder::new(&input[..]);
            let mut buf = Vec::new();
            dec.read_to_end(&mut buf)
                .map_err(|e| throw_io(vm, &format!("inflateRaw failed: {e}")))?;
            buf
        }
        _ => return Err(throw_io(vm, "unknown zlib operation")),
    };

    alloc_u8_array(vm, out)
}
