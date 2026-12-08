//! Runnable JavaScript runtime shim for `@ibex/prelude` (`v0.7.0`).
//!
//! Enables type-stripped `.ibx.ts` modules to execute directly under stock Node / Bun / Deno /
//! Vitest / browsers with semantics matching Option A exact-or-trap Ibex TS C11 and JS codegen.

/// Runnable ESM runtime shim matching `IBEX_TS_PRELUDE_DTS`.
pub const IBEX_TS_PRELUDE_JS: &str = r#"// Ibex TS v0.11.0 runnable JavaScript runtime shim (`@ibex/prelude`)
const _enc = new TextEncoder();
const _convBuf = new ArrayBuffer(8);
const _convU8 = new Uint8Array(_convBuf);
const _convDv = new DataView(_convBuf);

function _trap(msg) {
  throw new RangeError(msg);
}

// --- Checked scalar casts (Option A exact-or-trap) ---
export function i32(x) {
  if (typeof x === "bigint") {
    if (x < -2147483648n || x > 2147483647n) _trap("i32: overflow");
    return Number(x) | 0;
  }
  const v = typeof x === "boolean" ? (x ? 1 : 0) : x;
  if (!Number.isFinite(v)) _trap("i32: non-finite");
  const t = Math.trunc(v);
  if (t < -2147483648 || t > 2147483647) _trap("i32: overflow");
  return t | 0;
}

export function u32(x) {
  if (typeof x === "bigint") {
    if (x < 0n || x > 4294967295n) _trap("u32: overflow");
    return Number(x) >>> 0;
  }
  const v = typeof x === "boolean" ? (x ? 1 : 0) : x;
  if (!Number.isFinite(v)) _trap("u32: non-finite");
  const t = Math.trunc(v);
  if (t < 0 || t > 4294967295) _trap("u32: overflow");
  return t >>> 0;
}

export function i53(x) {
  if (typeof x === "bigint") {
    if (x < -9007199254740991n || x > 9007199254740991n) _trap("i53: overflow");
    return Number(x);
  }
  const v = typeof x === "boolean" ? (x ? 1 : 0) : x;
  if (!Number.isFinite(v)) _trap("i53: non-finite");
  const t = Math.trunc(v);
  if (t < -9007199254740991 || t > 9007199254740991) _trap("i53: overflow");
  return t === 0 ? 0 : t;
}

export function i64(x) {
  if (typeof x === "bigint") {
    if (x < -9223372036854775808n || x > 9223372036854775807n) _trap("i64: overflow");
    return x;
  }
  if (typeof x === "boolean") return x ? 1n : 0n;
  if (!Number.isFinite(x)) _trap("i64: non-finite");
  const t = Math.trunc(x);
  if (t < -9223372036854775808.0 || t >= 9223372036854775808.0) _trap("i64: overflow");
  return BigInt(t);
}

export function u64(x) {
  if (typeof x === "bigint") {
    if (x < 0n || x > 18446744073709551615n) _trap("u64: overflow");
    return x;
  }
  if (typeof x === "boolean") return x ? 1n : 0n;
  if (!Number.isFinite(x)) _trap("u64: non-finite");
  const t = Math.trunc(x);
  if (t < 0.0 || t >= 18446744073709551616.0) _trap("u64: overflow");
  return BigInt(t);
}

export function f64(x) {
  return Number(x);
}

export function i32Wrap(x) {
  return typeof x === "bigint" ? (Number(BigInt.asIntN(32, x)) | 0) : (x | 0);
}

export function u32Wrap(x) {
  return typeof x === "bigint" ? (Number(BigInt.asUintN(32, x)) >>> 0) : (x >>> 0);
}

export function i64Wrap(x) {
  return BigInt.asIntN(64, typeof x === "bigint" ? x : BigInt(Math.trunc(x)));
}

export function u64Wrap(x) {
  return BigInt.asUintN(64, typeof x === "bigint" ? x : BigInt(Math.trunc(x)));
}

export function i64AddWrap(a, b) { return BigInt.asIntN(64, a + b); }
export function i64SubWrap(a, b) { return BigInt.asIntN(64, a - b); }
export function i64MulWrap(a, b) { return BigInt.asIntN(64, a * b); }
export function u64AddWrap(a, b) { return BigInt.asUintN(64, a + b); }
export function u64SubWrap(a, b) { return BigInt.asUintN(64, a - b); }
export function u64MulWrap(a, b) { return BigInt.asUintN(64, a * b); }
export function i64Shl(x, s) { return BigInt.asIntN(64, x << BigInt(s & 63)); }
export function i64Shr(x, s) { return x >> BigInt(s & 63); }
export function u64Shl(x, s) { return BigInt.asUintN(64, x << BigInt(s & 63)); }
export function u64Shr(x, s) { return x >> BigInt(s & 63); }
export function u64Rotl(x, s) {
  const n = BigInt(s & 63);
  return n === 0n ? x : BigInt.asUintN(64, (x << n) | (x >> (64n - n)));
}
export function u64Rotr(x, s) {
  const n = BigInt(s & 63);
  return n === 0n ? x : BigInt.asUintN(64, (x >> n) | (x << (64n - n)));
}
export function u64Not(x) { return x ^ 18446744073709551615n; }
export function clz64(x) {
  const hi = Number((x >> 32n) & 4294967295n) >>> 0;
  if (hi !== 0) return Math.clz32(hi);
  const lo = Number(x & 4294967295n) >>> 0;
  return (32 + Math.clz32(lo)) | 0;
}
export function ctz64(x) {
  if (x === 0n) return 64;
  const lo = Number(x & 4294967295n) >>> 0;
  if (lo !== 0) return (31 - Math.clz32((lo & -lo) >>> 0)) | 0;
  const hi = Number((x >> 32n) & 4294967295n) >>> 0;
  return (63 - Math.clz32((hi & -hi) >>> 0)) | 0;
}
export function popcnt64(x) {
  let lo = Number(x & 4294967295n) >>> 0;
  let hi = Number((x >> 32n) & 4294967295n) >>> 0;
  lo -= (lo >>> 1) & 1431655765;
  lo = (lo & 858993459) + ((lo >>> 2) & 858993459);
  lo = Math.imul((lo + (lo >>> 4)) & 252645135, 16843009) >>> 24;
  hi -= (hi >>> 1) & 1431655765;
  hi = (hi & 858993459) + ((hi >>> 2) & 858993459);
  hi = Math.imul((hi + (hi >>> 4)) & 252645135, 16843009) >>> 24;
  return (lo + hi) | 0;
}

// --- Canonical IEEE-754 float bit-reinterpretation ---
export function f32ToBits(x) {
  if (Number.isNaN(x)) return 2143289344;
  _convDv.setFloat32(0, x, true);
  return _convDv.getUint32(0, true);
}
export function f32FromBits(bits) {
  _convDv.setUint32(0, bits >>> 0, true);
  const v = _convDv.getFloat32(0, true);
  return Number.isNaN(v) ? NaN : v;
}
export function f64ToBits(x) {
  if (Number.isNaN(x)) return 9221120237041090560n;
  _convDv.setFloat64(0, x, true);
  return (BigInt(_convDv.getUint32(4, true)) << 32n) | BigInt(_convDv.getUint32(0, true));
}
export function f64FromBits(bits) {
  _convDv.setUint32(0, Number(bits & 4294967295n) >>> 0, true);
  _convDv.setUint32(4, Number((bits >> 32n) & 4294967295n) >>> 0, true);
  const v = _convDv.getFloat64(0, true);
  return Number.isNaN(v) ? NaN : v;
}
export function f64Hi(x) {
  if (Number.isNaN(x)) return 2146959360;
  _convDv.setFloat64(0, x, true);
  return _convDv.getUint32(4, true);
}
export function f64Lo(x) {
  if (Number.isNaN(x)) return 0;
  _convDv.setFloat64(0, x, true);
  return _convDv.getUint32(0, true);
}
export function f64FromWords(hi, lo) {
  _convDv.setUint32(0, lo >>> 0, true);
  _convDv.setUint32(4, hi >>> 0, true);
  const v = _convDv.getFloat64(0, true);
  return Number.isNaN(v) ? NaN : v;
}

// --- Zero-cost nominal brand constructors/unwrappers & clamp ---
export function brand(x) {
  return x;
}

export function checkedBrand(x, lo, hi) {
  if (typeof lo !== "number" || typeof hi !== "number") {
    _trap("checkedBrand requires explicit (lo, hi) bounds");
  }
  if (!Number.isFinite(x) || x < lo || x > hi) _trap("ranged brand out of bounds");
  return x;
}

export function unbrand(x) {
  return x;
}

export function clamp(x, lo, hi) {
  if (!(lo <= hi)) _trap("clamp: invalid bounds");
  return x < lo ? lo : (x > hi ? hi : x);
}

// --- Checked integer division / modulo & IEEE-754 totalOrder ---
export function idiv(a, b) {
  const ai = i53(a), bi = i53(b);
  if (bi === 0) _trap("idiv: trap");
  if (ai === -2147483648 && bi === -1) _trap("idiv: trap");
  const q = Math.trunc(ai / bi);
  return q === 0 ? 0 : q;
}

export function imod(a, b) {
  const ai = i53(a), bi = i53(b);
  if (bi === 0) _trap("imod: trap");
  if (ai === -2147483648 && bi === -1) _trap("imod: trap");
  const r = ai % bi;
  return r === 0 ? 0 : r;
}

export function idiv53(a, b) {
  const ai = i53(a), bi = i53(b);
  if (bi === 0) _trap("idiv53: div by zero");
  const q = Math.trunc(ai / bi);
  return q === 0 ? 0 : q;
}

export function imod53(a, b) {
  const ai = i53(a), bi = i53(b);
  if (bi === 0) _trap("imod53: mod by zero");
  const r = ai % bi;
  return r === 0 ? 0 : r;
}

export function udiv(a, b) {
  const au = u32(a), bu = u32(b);
  if (bu === 0) _trap("udiv: div by zero");
  return Math.trunc(au / bu) >>> 0;
}

export function umod(a, b) {
  const au = u32(a), bu = u32(b);
  if (bu === 0) _trap("umod: div by zero");
  return (au % bu) >>> 0;
}

export function checkedDiv(a, b) {
  if (b === 0) _trap("checkedDiv: div by zero");
  if (a === -2147483648 && b === -1) _trap("checkedDiv: i32 overflow");
  const q = Math.trunc(a / b);
  return q === 0 ? 0 : q;
}

export function checkedMod(a, b) {
  if (b === 0) _trap("checkedMod: div by zero");
  if (a === -2147483648 && b === -1) _trap("checkedMod: i32 overflow");
  const r = a % b;
  return r === 0 ? 0 : r;
}

export function f64TotalCmp(a, b) {
  const na = Number.isNaN(a), nb = Number.isNaN(b);
  if (na && nb) return 0;
  if (na) return 1;
  if (nb) return -1;
  if (a < b) return -1;
  if (a > b) return 1;
  if (a === 0 && b === 0) {
    const sa = Object.is(a, -0), sb = Object.is(b, -0);
    return sa === sb ? 0 : (sa ? -1 : 1);
  }
  return 0;
}

// --- Specifications, certification & explicit traps ---
export function certify(..._props) {}

export function requires(cond, msg) {
  if (!cond) _trap(msg ?? "requires failed");
}

export function maxOut(buf, minLen) {
  if (!(buf && typeof buf.length === "number") || buf.length < minLen) {
    _trap("maxOut capacity requirement failed");
  }
}

export function ensures(condOrPred, msg) {
  if (typeof condOrPred === "boolean" && !condOrPred) {
    _trap(msg ?? "ensures failed");
  }
}

export function invariant(cond, msg) {
  if (!cond) _trap(msg ?? "invariant failed");
}

export function decreases(_measure) {}

export function assert(cond, msg) {
  if (!cond) _trap(msg ?? "assert failed");
}

export function fail(code, msg) {
  _trap(msg ?? ("ibex fail(" + code + ")"));
}

export function old(x) {
  return x;
}

export function result() {
  throw new Error("result() is only valid inside compiler-checked ensures(...)");
}

export function forall(lo, hi, pred) {
  for (let i = lo; i < hi; i++) {
    if (!pred(i)) return false;
  }
  return true;
}

export function exists(lo, hi, pred) {
  for (let i = lo; i < hi; i++) {
    if (pred(i)) return true;
  }
  return false;
}

// --- Bytes, byte-slice ops & zero-copy subviews ---
function _wrapBytes(u8) {
  Object.defineProperties(u8, {
    eq: { value(other) { return strEq(this, other); }, configurable: true },
    startsWith: { value(prefix) { return strStartsWith(this, prefix); }, configurable: true },
    contains: { value(needle) { return strContains(this, needle); }, configurable: true },
    containsAsciiFold: { value(needle) { return strContainsAsciiFold(this, needle); }, configurable: true },
    compare: { value(other) { return strCompare(this, other); }, configurable: true },
    hash32: { value() { return strHash32(this); }, configurable: true },
    slice: { value(lo, hi) { return strSlice(this, lo, hi); }, configurable: true },
    subarray: { value(lo, hi) { return strSlice(this, lo, hi === undefined ? this.length : hi); }, configurable: true },
  });
  return u8;
}

export function bytes(s) {
  return _wrapBytes(_enc.encode(s));
}

export function asBytes(u8) {
  return _wrapBytes(u8 instanceof Uint8Array ? u8 : new Uint8Array(u8));
}

function _parseArrayIdx(prop, len, label) {
  if (typeof prop !== "string" || prop.length === 0) return null;
  if (prop === "NaN" || prop === "Infinity" || prop === "-Infinity" || /^-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?$/.test(prop)) {
    const idx = Number(prop);
    if (!Number.isInteger(idx) || idx < 0 || idx >= len) _trap(label + " index out of bounds");
    return idx;
  }
  return null;
}

/**
 * Open a zero-copy IBSL v1 TypedSlab buffer for direct execution under stock Node/JS.
 * Matches C11 `ibx_slab_open` and compiled JS `__ibxOpenSlab` byte-for-byte.
 * `fields` is an array of `[name, kind]` or `[name, kind, lo, hi]` tuples matching `Row`.
 */
export function openSlab(buf, fields) {
  const bytes = buf instanceof Uint8Array ? buf : new Uint8Array(buf);
  if (bytes.byteLength < 64) _trap("slab too short");
  const dv = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  if (bytes[0] !== 73 || bytes[1] !== 66 || bytes[2] !== 83 || bytes[3] !== 76) _trap("bad slab magic");
  if (dv.getUint32(4, true) !== 1) _trap("bad slab version");
  const rowCount = dv.getUint32(24, true);
  const stride = dv.getUint32(28, true);
  const flags = dv.getUint32(32, true);
  if ((flags & 2) !== 0 && (flags & 1) === 0) _trap("slab uses UTF-16 string offsets without ASCII_ONLY");
  if ((stride & 7) !== 0) _trap("slab stride alignment");
  const dirOff = dv.getUint32(36, true);
  const rowsOff = dv.getUint32(40, true);
  const poolOff = dv.getUint32(44, true);
  const poolLen = dv.getUint32(48, true);
  if ((dirOff & 7) !== 0 || (rowsOff & 7) !== 0 || (poolOff & 7) !== 0) _trap("slab alignment");
  const totalBytes = dv.getUint32(56, true) + dv.getUint32(60, true) * 4294967296;
  if (bytes.byteLength < totalBytes) _trap("slab truncated");
  const rowsBytes = rowCount * stride;
  if (dirOff < 64 || dirOff + rowCount * 24 > rowsOff || rowsOff + rowsBytes > poolOff || poolOff + poolLen > bytes.byteLength) {
    _trap("slab bounds");
  }
  const pool = bytes.subarray(poolOff, poolOff + poolLen);
  let layout = null;
  if (fields !== undefined) {
    layout = [];
    let off = 0;
    for (const spec of fields) {
      const name = spec[0], kind = spec[1];
      const lo = spec.length >= 4 ? spec[2] : null;
      const hi = spec.length >= 4 ? spec[3] : null;
      const [sz, al] = kind === "f64" ? [8, 8] : kind === "bytes" ? [8, 4] : [4, 4];
      off = (off + al - 1) & ~(al - 1);
      layout.push({ name, kind, off, lo, hi });
      off += sz;
    }
    const expectedStride = Math.max(8, (off + 7) & ~7);
    if (stride !== expectedStride) _trap("slab stride mismatch");
  }
  const readRow = (i) => {
    if (!Number.isInteger(i) || i < 0 || i >= rowCount) _trap("slab row out of bounds");
    if (layout === null) _trap("openSlab: field layout required in @ibex/prelude");
    const base = rowsOff + i * stride;
    const obj = {};
    for (const f of layout) {
      const p = base + f.off;
      Object.defineProperty(obj, f.name, {
        enumerable: true,
        get() {
          let v;
          if (f.kind === "f64") v = dv.getFloat64(p, true);
          else if (f.kind === "i32") v = dv.getInt32(p, true);
          else if (f.kind === "u32") v = dv.getUint32(p, true);
          else if (f.kind === "bool") v = dv.getUint32(p, true) !== 0;
          else {
            const so = dv.getUint32(p, true), sl = dv.getUint32(p + 4, true);
            if (so + sl > pool.length) _trap("slab string out of bounds");
            return _wrapBytes(pool.subarray(so, so + sl));
          }
          if (f.lo !== null && (v < f.lo || v > f.hi)) _trap("ranged slab field out of bounds");
          return v;
        },
      });
    }
    return obj;
  };
  const rowRev = (i) => {
    if (!Number.isInteger(i) || i < 0 || i >= rowCount) _trap("slab row out of bounds");
    return dv.getUint32(dirOff + i * 24 + 8, true);
  };
  const view = { length: rowCount, at: readRow, rowRev };
  Object.defineProperty(view, "_ibxRaw", { value: bytes });
  return new Proxy(view, {
    get(target, prop, recv) {
      const idx = _parseArrayIdx(prop, rowCount, "slab row");
      if (idx !== null) return readRow(idx);
      return Reflect.get(target, prop, recv);
    },
  });
}

export function subview(buf, start, end) {
  const e = end === undefined ? buf.length : end;
  if (start < 0 || e < start || e > buf.length) _trap("subarray out of bounds");
  const sub = buf instanceof Uint8Array
    ? Uint8Array.prototype.subarray.call(buf, start, e)
    : buf.subarray(start, e);
  return buf instanceof Uint8Array ? _wrapBytes(sub) : sub;
}

export function strSlice(s, start, end) {
  if (start < 0 || end < start || end > s.length) _trap("strSlice out of bounds");
  return _wrapBytes(Uint8Array.prototype.subarray.call(s, start, end));
}

export function strEq(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

export function strStartsWith(s, prefix) {
  if (prefix.length > s.length) return false;
  for (let i = 0; i < prefix.length; i++) if (s[i] !== prefix[i]) return false;
  return true;
}

export function strContains(hay, needle) {
  const nl = needle.length;
  if (nl === 0) return true;
  if (nl > hay.length) return false;
  outer: for (let i = 0; i <= hay.length - nl; i++) {
    for (let j = 0; j < nl; j++) if (hay[i + j] !== needle[j]) continue outer;
    return true;
  }
  return false;
}

export function strContainsAsciiFold(hay, needle) {
  const nl = needle.length;
  if (nl === 0) return true;
  if (nl > hay.length) return false;
  const fold = (c) => (c >= 65 && c <= 90 ? c + 32 : c);
  outer: for (let i = 0; i <= hay.length - nl; i++) {
    for (let j = 0; j < nl; j++) if (fold(hay[i + j]) !== fold(needle[j])) continue outer;
    return true;
  }
  return false;
}

export function strCompare(a, b) {
  const n = a.length < b.length ? a.length : b.length;
  for (let i = 0; i < n; i++) {
    if (a[i] !== b[i]) return a[i] < b[i] ? -1 : 1;
  }
  return a.length < b.length ? -1 : (a.length > b.length ? 1 : 0);
}

export function strHash32(s) {
  let h = 2166136261 >>> 0;
  for (let i = 0; i < s.length; i++) {
    h = Math.imul((h ^ s[i]) >>> 0, 16777619) >>> 0;
  }
  return h;
}

// --- Little-Endian & Big-Endian binary codecs (canonical NaN on float write) ---
function _chkBin(b, o, n) {
  if (o < 0 || o + n > b.length) _trap("binary access out of bounds");
}

export function readU16LE(b, o) { _chkBin(b, o, 2); return (b[o] | (b[o + 1] << 8)) | 0; }
export function readI16LE(b, o) { _chkBin(b, o, 2); return ((b[o] | (b[o + 1] << 8)) << 16) >> 16; }
export function readI32LE(b, o) { _chkBin(b, o, 4); return (b[o] | (b[o + 1] << 8) | (b[o + 2] << 16) | (b[o + 3] << 24)) | 0; }
export function readU32LE(b, o) { _chkBin(b, o, 4); return (b[o] | (b[o + 1] << 8) | (b[o + 2] << 16) | (b[o + 3] << 24)) >>> 0; }
export function readF32LE(b, o) {
  _chkBin(b, o, 4);
  for (let i = 0; i < 4; i++) _convU8[i] = b[o + i];
  return _convDv.getFloat32(0, true);
}
export function readF64LE(b, o) {
  _chkBin(b, o, 8);
  for (let i = 0; i < 8; i++) _convU8[i] = b[o + i];
  return _convDv.getFloat64(0, true);
}
export function writeU16LE(b, o, v) { _chkBin(b, o, 2); b[o] = v & 255; b[o + 1] = (v >>> 8) & 255; }
export function writeI16LE(b, o, v) { _chkBin(b, o, 2); b[o] = v & 255; b[o + 1] = (v >>> 8) & 255; }
export function writeI32LE(b, o, v) { _chkBin(b, o, 4); b[o] = v & 255; b[o + 1] = (v >>> 8) & 255; b[o + 2] = (v >>> 16) & 255; b[o + 3] = (v >>> 24) & 255; }
export function writeU32LE(b, o, v) { writeI32LE(b, o, v); }
export function writeF32LE(b, o, v) {
  _chkBin(b, o, 4);
  if (Number.isNaN(v)) { b[o] = 0; b[o + 1] = 0; b[o + 2] = 192; b[o + 3] = 127; return; }
  _convDv.setFloat32(0, v, true);
  for (let i = 0; i < 4; i++) b[o + i] = _convU8[i];
}
export function writeF64LE(b, o, v) {
  _chkBin(b, o, 8);
  if (Number.isNaN(v)) { b[o] = 0; b[o + 1] = 0; b[o + 2] = 0; b[o + 3] = 0; b[o + 4] = 0; b[o + 5] = 0; b[o + 6] = 248; b[o + 7] = 127; return; }
  _convDv.setFloat64(0, v, true);
  for (let i = 0; i < 8; i++) b[o + i] = _convU8[i];
}

export function readU16BE(b, o) { _chkBin(b, o, 2); return ((b[o] << 8) | b[o + 1]) | 0; }
export function readI16BE(b, o) { _chkBin(b, o, 2); return (((b[o] << 8) | b[o + 1]) << 16) >> 16; }
export function readI32BE(b, o) { _chkBin(b, o, 4); return ((b[o] << 24) | (b[o + 1] << 16) | (b[o + 2] << 8) | b[o + 3]) | 0; }
export function readU32BE(b, o) { _chkBin(b, o, 4); return ((b[o] << 24) | (b[o + 1] << 16) | (b[o + 2] << 8) | b[o + 3]) >>> 0; }
export function readF32BE(b, o) {
  _chkBin(b, o, 4);
  for (let i = 0; i < 4; i++) _convU8[i] = b[o + i];
  return _convDv.getFloat32(0, false);
}
export function readF64BE(b, o) {
  _chkBin(b, o, 8);
  for (let i = 0; i < 8; i++) _convU8[i] = b[o + i];
  return _convDv.getFloat64(0, false);
}
export function writeU16BE(b, o, v) { _chkBin(b, o, 2); b[o] = (v >>> 8) & 255; b[o + 1] = v & 255; }
export function writeI16BE(b, o, v) { _chkBin(b, o, 2); b[o] = (v >>> 8) & 255; b[o + 1] = v & 255; }
export function writeI32BE(b, o, v) { _chkBin(b, o, 4); b[o] = (v >>> 24) & 255; b[o + 1] = (v >>> 16) & 255; b[o + 2] = (v >>> 8) & 255; b[o + 3] = v & 255; }
export function writeU32BE(b, o, v) { writeI32BE(b, o, v); }
export function writeF32BE(b, o, v) {
  _chkBin(b, o, 4);
  if (Number.isNaN(v)) { b[o] = 127; b[o + 1] = 192; b[o + 2] = 0; b[o + 3] = 0; return; }
  _convDv.setFloat32(0, v, false);
  for (let i = 0; i < 4; i++) b[o + i] = _convU8[i];
}
export function writeF64BE(b, o, v) {
  _chkBin(b, o, 8);
  if (Number.isNaN(v)) { b[o] = 127; b[o + 1] = 248; b[o + 2] = 0; b[o + 3] = 0; b[o + 4] = 0; b[o + 5] = 0; b[o + 6] = 0; b[o + 7] = 0; return; }
  _convDv.setFloat64(0, v, false);
  for (let i = 0; i < 8; i++) b[o + i] = _convU8[i];
}
export function readU64LE(b, o) {
  _chkBin(b, o, 8);
  const lo = (b[o] | (b[o + 1] << 8) | (b[o + 2] << 16) | (b[o + 3] << 24)) >>> 0;
  const hi = (b[o + 4] | (b[o + 5] << 8) | (b[o + 6] << 16) | (b[o + 7] << 24)) >>> 0;
  return (BigInt(hi) << 32n) | BigInt(lo);
}
export function readI64LE(b, o) { return BigInt.asIntN(64, readU64LE(b, o)); }
export function writeU64LE(b, o, v) {
  _chkBin(b, o, 8);
  const lo = Number(v & 4294967295n) >>> 0, hi = Number((v >> 32n) & 4294967295n) >>> 0;
  b[o] = lo & 255; b[o + 1] = (lo >>> 8) & 255; b[o + 2] = (lo >>> 16) & 255; b[o + 3] = (lo >>> 24) & 255;
  b[o + 4] = hi & 255; b[o + 5] = (hi >>> 8) & 255; b[o + 6] = (hi >>> 16) & 255; b[o + 7] = (hi >>> 24) & 255;
}
export function writeI64LE(b, o, v) { writeU64LE(b, o, v); }
export function readU64BE(b, o) {
  _chkBin(b, o, 8);
  const hi = ((b[o] << 24) | (b[o + 1] << 16) | (b[o + 2] << 8) | b[o + 3]) >>> 0;
  const lo = ((b[o + 4] << 24) | (b[o + 5] << 16) | (b[o + 6] << 8) | b[o + 7]) >>> 0;
  return (BigInt(hi) << 32n) | BigInt(lo);
}
export function readI64BE(b, o) { return BigInt.asIntN(64, readU64BE(b, o)); }
export function writeU64BE(b, o, v) {
  _chkBin(b, o, 8);
  const lo = Number(v & 4294967295n) >>> 0, hi = Number((v >> 32n) & 4294967295n) >>> 0;
  b[o] = (hi >>> 24) & 255; b[o + 1] = (hi >>> 16) & 255; b[o + 2] = (hi >>> 8) & 255; b[o + 3] = hi & 255;
  b[o + 4] = (lo >>> 24) & 255; b[o + 5] = (lo >>> 16) & 255; b[o + 6] = (lo >>> 8) & 255; b[o + 7] = lo & 255;
}
export function writeI64BE(b, o, v) { writeU64BE(b, o, v); }

// --- ROM tables & ValueArray ---
export function f64Table(values) { return new Float64Array(values); }
export function f32Table(values) { return new Float32Array(values); }
export function i32Table(values) { return new Int32Array(values); }
export function u32Table(values) { return new Uint32Array(values); }
export function u8Table(values) { return new Uint8Array(values); }
export function comptimeU8Table(len, fill) { const a = new Uint8Array(len); fill(a); return a; }
export function comptimeI32Table(len, fill) { const a = new Int32Array(len); fill(a); return a; }
export function comptimeU32Table(len, fill) { const a = new Uint32Array(len); fill(a); return a; }
export function comptimeF64Table(len, fill) { const a = new Float64Array(len); fill(a); return a; }
export function assertTableRange(table, lo, hi) {
  for (let i = 0; i < table.length; i++) {
    if (table[i] < lo || table[i] > hi) _trap("assertTableRange failed at index " + i);
  }
  return table;
}

export function fixedArray(len, fill) {
  const a = new Array(len);
  for (let i = 0; i < len; i++) a[i] = fill;
  return a;
}
export function fixedArrayOf(...elems) {
  return elems;
}
export function fixedArrayInit(len, init) {
  const a = new Array(len);
  for (let i = 0; i < len; i++) a[i] = init(i);
  return a;
}
export function fixedArrayWith(arr, index, value) {
  const i = _parseArrayIdx(String(index), arr.length, "fixedArrayWith");
  const out = arr.slice();
  out[i] = value;
  return out;
}

function _clonePod(v) {
  return v !== null && typeof v === "object" ? Object.freeze({ ...v }) : v;
}

export class ValueArray {
  constructor(_initialCap = 0) {
    this._items = [];
    return new Proxy(this, {
      get(target, prop) {
        const idx = _parseArrayIdx(prop, target._items.length, "ValueArray");
        if (idx !== null) return _clonePod(target._items[idx]);
        const val = Reflect.get(target, prop, target);
        return typeof val === "function" ? val.bind(target) : val;
      },
      set(target, prop, value) {
        const idx = _parseArrayIdx(prop, target._items.length, "ValueArray");
        if (idx !== null) {
          target._items[idx] = _clonePod(value);
          return true;
        }
        return Reflect.set(target, prop, value, target);
      },
      has(target, prop) {
        if (typeof prop === "string" && /^\d+$/.test(prop)) {
          const i = Number(prop);
          return i >= 0 && i < target._items.length;
        }
        return Reflect.has(target, prop);
      },
      ownKeys(target) {
        const keys = [];
        for (let i = 0; i < target._items.length; i++) keys.push(String(i));
        keys.push("length");
        return keys;
      },
      getOwnPropertyDescriptor(target, prop) {
        if (typeof prop === "string" && /^\d+$/.test(prop)) {
          const i = Number(prop);
          if (i >= 0 && i < target._items.length) {
            return { value: target._items[i], writable: true, enumerable: true, configurable: true };
          }
        }
        if (prop === "length") {
          return { value: target._items.length, writable: false, enumerable: false, configurable: true };
        }
        return Reflect.getOwnPropertyDescriptor(target, prop);
      },
    });
  }
  get length() { return this._items.length; }
  get(i) {
    if (!Number.isInteger(i) || i < 0 || i >= this._items.length) _trap("ValueArray index out of bounds");
    return _clonePod(this._items[i]);
  }
  set(i, v) {
    if (!Number.isInteger(i) || i < 0 || i >= this._items.length) _trap("ValueArray index out of bounds");
    this._items[i] = _clonePod(v);
  }
  push(v) { return this._items.push(_clonePod(v)); }
  pop() {
    if (this._items.length === 0) _trap("ValueArray pop on empty");
    return this._items.pop();
  }
  clear() { this._items.length = 0; }
}
export function writeBytes(buf, off, src) {
  const n = src.length;
  if (!Number.isInteger(off) || off < 0 || off + n > buf.length) _trap("buffer write out of bounds");
  if (buf.buffer === src.buffer && buf.byteOffset + off > src.byteOffset) {
    for (let i = n - 1; i >= 0; i--) buf[off + i] = src[i];
  } else {
    for (let i = 0; i < n; i++) buf[off + i] = src[i];
  }
  return (off + n) | 0;
}
export function writeI32Dec(buf, off, v) {
  const s = String(v | 0);
  const n = s.length;
  if (!Number.isInteger(off) || off < 0 || off + n > buf.length) _trap("buffer write out of bounds");
  for (let i = 0; i < n; i++) buf[off + i] = s.charCodeAt(i);
  return (off + n) | 0;
}
export function writeU32Dec(buf, off, v) {
  const s = String(v >>> 0);
  const n = s.length;
  if (!Number.isInteger(off) || off < 0 || off + n > buf.length) _trap("buffer write out of bounds");
  for (let i = 0; i < n; i++) buf[off + i] = s.charCodeAt(i);
  return (off + n) | 0;
}
export function writeF64Dec(buf, off, v) {
  const s = String(v);
  const n = s.length;
  if (!Number.isInteger(off) || off < 0 || off + n > buf.length) _trap("buffer write out of bounds");
  for (let i = 0; i < n; i++) buf[off + i] = s.charCodeAt(i);
  return (off + n) | 0;
}
export function writeJsonStr(buf, off, s) {
  const n = s.length;
  let need = 2;
  for (let i = 0; i < n; ) {
    const b0 = s[i];
    if (b0 < 0x80) {
      if (b0 === 0x22 || b0 === 0x5c || b0 === 0x08 || b0 === 0x0c || b0 === 0x0a || b0 === 0x0d || b0 === 0x09) need += 2;
      else if (b0 < 0x20) need += 6;
      else need += 1;
      i += 1;
    } else if (b0 >= 0xc2 && b0 <= 0xdf) {
      if (i + 1 < n && (s[i + 1] & 0xc0) === 0x80) { need += 2; i += 2; } else { need += 3; i += 1; }
    } else if (b0 >= 0xe0 && b0 <= 0xef) {
      const lo = b0 === 0xe0 ? 0xa0 : 0x80, hi = b0 === 0xed ? 0x9f : 0xbf;
      if (i + 2 < n && s[i + 1] >= lo && s[i + 1] <= hi && (s[i + 2] & 0xc0) === 0x80) { need += 3; i += 3; }
      else if (i + 1 < n && s[i + 1] >= lo && s[i + 1] <= hi) { need += 3; i += 2; }
      else { need += 3; i += 1; }
    } else if (b0 >= 0xf0 && b0 <= 0xf4) {
      const lo = b0 === 0xf0 ? 0x90 : 0x80, hi = b0 === 0xf4 ? 0x8f : 0xbf;
      if (i + 3 < n && s[i + 1] >= lo && s[i + 1] <= hi && (s[i + 2] & 0xc0) === 0x80 && (s[i + 3] & 0xc0) === 0x80) { need += 4; i += 4; }
      else if (i + 2 < n && s[i + 1] >= lo && s[i + 1] <= hi && (s[i + 2] & 0xc0) === 0x80) { need += 3; i += 3; }
      else if (i + 1 < n && s[i + 1] >= lo && s[i + 1] <= hi) { need += 3; i += 2; }
      else { need += 3; i += 1; }
    } else { need += 3; i += 1; }
  }
  if (!Number.isInteger(off) || off < 0 || off > buf.length || need > buf.length - off) _trap("buffer write out of bounds");
  let p = off;
  buf[p++] = 0x22;
  for (let i = 0; i < n; ) {
    const b0 = s[i];
    if (b0 < 0x80) {
      if (b0 === 0x22) { buf[p++] = 0x5c; buf[p++] = 0x22; }
      else if (b0 === 0x5c) { buf[p++] = 0x5c; buf[p++] = 0x5c; }
      else if (b0 === 0x08) { buf[p++] = 0x5c; buf[p++] = 98; }
      else if (b0 === 0x0c) { buf[p++] = 0x5c; buf[p++] = 102; }
      else if (b0 === 0x0a) { buf[p++] = 0x5c; buf[p++] = 110; }
      else if (b0 === 0x0d) { buf[p++] = 0x5c; buf[p++] = 114; }
      else if (b0 === 0x09) { buf[p++] = 0x5c; buf[p++] = 116; }
      else if (b0 < 0x20) {
        buf[p++] = 0x5c; buf[p++] = 117; buf[p++] = 48; buf[p++] = 48;
        const hi = (b0 >> 4) & 0xf, lo = b0 & 0xf;
        buf[p++] = hi < 10 ? 48 + hi : 87 + hi;
        buf[p++] = lo < 10 ? 48 + lo : 87 + lo;
      } else { buf[p++] = b0; }
      i += 1;
    } else if (b0 >= 0xc2 && b0 <= 0xdf) {
      if (i + 1 < n && (s[i + 1] & 0xc0) === 0x80) { buf[p++] = b0; buf[p++] = s[i + 1]; i += 2; }
      else { buf[p++] = 0xef; buf[p++] = 0xbf; buf[p++] = 0xbd; i += 1; }
    } else if (b0 >= 0xe0 && b0 <= 0xef) {
      const lo = b0 === 0xe0 ? 0xa0 : 0x80, hi = b0 === 0xed ? 0x9f : 0xbf;
      if (i + 2 < n && s[i + 1] >= lo && s[i + 1] <= hi && (s[i + 2] & 0xc0) === 0x80) { buf[p++] = b0; buf[p++] = s[i + 1]; buf[p++] = s[i + 2]; i += 3; }
      else if (i + 1 < n && s[i + 1] >= lo && s[i + 1] <= hi) { buf[p++] = 0xef; buf[p++] = 0xbf; buf[p++] = 0xbd; i += 2; }
      else { buf[p++] = 0xef; buf[p++] = 0xbf; buf[p++] = 0xbd; i += 1; }
    } else if (b0 >= 0xf0 && b0 <= 0xf4) {
      const lo = b0 === 0xf0 ? 0x90 : 0x80, hi = b0 === 0xf4 ? 0x8f : 0xbf;
      if (i + 3 < n && s[i + 1] >= lo && s[i + 1] <= hi && (s[i + 2] & 0xc0) === 0x80 && (s[i + 3] & 0xc0) === 0x80) { buf[p++] = b0; buf[p++] = s[i + 1]; buf[p++] = s[i + 2]; buf[p++] = s[i + 3]; i += 4; }
      else if (i + 2 < n && s[i + 1] >= lo && s[i + 1] <= hi && (s[i + 2] & 0xc0) === 0x80) { buf[p++] = 0xef; buf[p++] = 0xbf; buf[p++] = 0xbd; i += 3; }
      else if (i + 1 < n && s[i + 1] >= lo && s[i + 1] <= hi) { buf[p++] = 0xef; buf[p++] = 0xbf; buf[p++] = 0xbd; i += 2; }
      else { buf[p++] = 0xef; buf[p++] = 0xbf; buf[p++] = 0xbd; i += 1; }
    } else { buf[p++] = 0xef; buf[p++] = 0xbf; buf[p++] = 0xbd; i += 1; }
  }
  buf[p++] = 0x22;
  return p | 0;
}
export function fmt(buf, off) {
  return (strings, ...vals) => {
    let p = off;
    for (let i = 0; i < strings.length; i++) {
      const lit = bytes(strings[i]);
      if (lit.length > 0) p = writeBytes(buf, p, lit);
      if (i < vals.length) {
        const v = vals[i];
        if (typeof v === "boolean") p = writeBytes(buf, p, bytes(v ? "true" : "false"));
        else if (typeof v === "number") p = writeF64Dec(buf, p, v);
        else if (v instanceof Uint8Array) p = writeBytes(buf, p, v);
        else _trap("fmt unsupported interpolation value");
      }
    }
    return p | 0;
  };
}
export function jsonFmt(buf, off) {
  return (strings, ...vals) => {
    let p = off;
    for (let i = 0; i < strings.length; i++) {
      const lit = bytes(strings[i]);
      if (lit.length > 0) p = writeBytes(buf, p, lit);
      if (i < vals.length) {
        const v = vals[i];
        if (typeof v === "boolean") p = writeBytes(buf, p, bytes(v ? "true" : "false"));
        else if (typeof v === "number") {
          p = Number.isFinite(v) ? writeF64Dec(buf, p, v) : writeBytes(buf, p, bytes("null"));
        } else if (v instanceof Uint8Array) p = writeJsonStr(buf, p, v);
        else _trap("jsonFmt unsupported interpolation value");
      }
    }
    return p | 0;
  };
}
export function matchBytes(src, keys) {
  for (let i = 0; i < keys.length; i++) {
    const k = bytes(keys[i]);
    if (src.length !== k.length) continue;
    let eq = true;
    for (let j = 0; j < k.length; j++) {
      if (src[j] !== k[j]) { eq = false; break; }
    }
    if (eq) return i | 0;
  }
  return -1;
}
export function matchBytesRange(buf, start, end, keys) {
  if (!Number.isInteger(start) || !Number.isInteger(end) || start < 0 || start > end || end > buf.length) return -1;
  return matchBytes(buf.subarray(start, end), keys);
}
export function parseF64(buf, start, end) {
  if (!Number.isInteger(start) || !Number.isInteger(end) || start < 0 || start > end || end > buf.length) {
    _trap("parseF64 slice out of bounds");
  }
  let p = start;
  let neg = false;
  if (p < end && (buf[p] === 43 || buf[p] === 45)) {
    neg = buf[p] === 45;
    p++;
  }
  let hasDigits = false;
  let sig = "";
  let dp = 0;
  let sticky = false;
  while (p < end && buf[p] >= 48 && buf[p] <= 57) {
    const d = buf[p] - 48;
    hasDigits = true;
    p++;
    if (sig.length === 0 && d === 0) continue;
    if (sig.length < 768) {
      sig += String.fromCharCode(48 + d);
    } else if (d !== 0) {
      sticky = true;
    }
    dp += 1;
  }
  if (p < end && buf[p] === 46) {
    p++;
    while (p < end && buf[p] >= 48 && buf[p] <= 57) {
      const d = buf[p] - 48;
      hasDigits = true;
      p++;
      if (sig.length === 0 && d === 0) {
        dp -= 1;
        continue;
      }
      if (sig.length < 768) {
        sig += String.fromCharCode(48 + d);
      } else if (d !== 0) {
        sticky = true;
      }
    }
  }
  if (!hasDigits) {
    return { ok: false, value: 0.0, next: start | 0 };
  }
  let explicitExp = 0;
  if (p < end && (buf[p] === 101 || buf[p] === 69)) {
    const saved = p;
    p++;
    let expNeg = false;
    if (p < end && (buf[p] === 43 || buf[p] === 45)) {
      expNeg = buf[p] === 45;
      p++;
    }
    let hasExpDigits = false;
    let absExp = 0;
    while (p < end && buf[p] >= 48 && buf[p] <= 57) {
      hasExpDigits = true;
      if (absExp < 1000000000000) {
        absExp = absExp * 10 + (buf[p] - 48);
        if (absExp > 1000000000000) absExp = 1000000000000;
      }
      p++;
    }
    if (!hasExpDigits) {
      p = saved;
    } else {
      explicitExp = expNeg ? -absExp : absExp;
    }
  }
  const next = p | 0;
  if (sig.length === 0) {
    return { ok: true, value: neg ? -0.0 : 0.0, next };
  }
  const sciExp = dp + explicitExp;
  if (sciExp > 309) {
    return { ok: true, value: neg ? -Infinity : Infinity, next };
  }
  if (sciExp <= -324) {
    return { ok: true, value: neg ? -0.0 : 0.0, next };
  }
  const norm = (neg ? "-0." : "0.") + sig + (sticky ? "1" : "") + "e" + sciExp;
  return { ok: true, value: Number(norm), next };
}
export function print(...args) {
  const dec = typeof TextDecoder === "function" ? new TextDecoder() : null;
  console.log(...args.map((a) => (a instanceof Uint8Array && dec ? dec.decode(a) : a)));
}
export function f32x4Splat(x) { const r = new Float32Array(4); r[0] = r[1] = r[2] = r[3] = x; return r; }
export function f32x4Make(a, b, c, d) { const r = new Float32Array(4); r[0] = a; r[1] = b; r[2] = c; r[3] = d; return r; }
export function f32x4Load(buf, idx) { if (!Number.isInteger(idx) || idx < 0 || idx + 4 > buf.length) _trap("simd load out of bounds"); const r = new Float32Array(4); for (let k = 0; k < 4; k++) r[k] = buf[idx + k]; return r; }
export function f32x4Store(buf, idx, v) { if (!Number.isInteger(idx) || idx < 0 || idx + 4 > buf.length) _trap("simd store out of bounds"); for (let k = 0; k < 4; k++) buf[idx + k] = Number.isNaN(v[k]) ? NaN : v[k]; }
export function f32x4Lane(v, k) { const x = v[k]; return Number.isNaN(x) ? NaN : x; }
export function f32x4Add(a, b) { const r = new Float32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] + b[k]; return r; }
export function f32x4Sub(a, b) { const r = new Float32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] - b[k]; return r; }
export function f32x4Mul(a, b) { const r = new Float32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] * b[k]; return r; }
export function f32x4Div(a, b) { const r = new Float32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] / b[k]; return r; }
export function f32x4Neg(a) { const r = new Float32Array(4); for (let k = 0; k < 4; k++) r[k] = -a[k]; return r; }
export function f32x4Abs(a) { const r = new Float32Array(4); for (let k = 0; k < 4; k++) r[k] = Math.abs(a[k]); return r; }
export function f32x4Sqrt(a) { const r = new Float32Array(4); for (let k = 0; k < 4; k++) r[k] = Math.sqrt(a[k]); return r; }
export function f32x4Min(a, b) { const r = new Float32Array(4); for (let k = 0; k < 4; k++) r[k] = Math.min(a[k], b[k]); return r; }
export function f32x4Max(a, b) { const r = new Float32Array(4); for (let k = 0; k < 4; k++) r[k] = Math.max(a[k], b[k]); return r; }
export function f32x4Sum(v) { const s = Math.fround(Math.fround(v[0] + v[1]) + Math.fround(v[2] + v[3])); return Number.isNaN(s) ? NaN : s; }
export function i32x4Splat(x) { const r = new Int32Array(4); r[0] = r[1] = r[2] = r[3] = x | 0; return r; }
export function i32x4Make(a, b, c, d) { const r = new Int32Array(4); r[0] = a | 0; r[1] = b | 0; r[2] = c | 0; r[3] = d | 0; return r; }
export function i32x4Load(buf, idx) { if (!Number.isInteger(idx) || idx < 0 || idx + 4 > buf.length) _trap("simd load out of bounds"); const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = buf[idx + k]; return r; }
export function i32x4Store(buf, idx, v) { if (!Number.isInteger(idx) || idx < 0 || idx + 4 > buf.length) _trap("simd store out of bounds"); for (let k = 0; k < 4; k++) buf[idx + k] = v[k]; }
export function i32x4Lane(v, k) { return v[k] | 0; }
export function i32x4AddWrap(a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = (a[k] + b[k]) | 0; return r; }
export function i32x4SubWrap(a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = (a[k] - b[k]) | 0; return r; }
export function i32x4MulWrap(a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = Math.imul(a[k], b[k]); return r; }
export function i32x4NegWrap(a) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = (-a[k]) | 0; return r; }
export function i32x4And(a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] & b[k]; return r; }
export function i32x4Or(a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] | b[k]; return r; }
export function i32x4Xor(a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] ^ b[k]; return r; }
export function i32x4Min(a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] < b[k] ? a[k] : b[k]; return r; }
export function i32x4Max(a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] > b[k] ? a[k] : b[k]; return r; }
export function i32x4Eq(a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] === b[k] ? -1 : 0; return r; }
export function i32x4Lt(a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] < b[k] ? -1 : 0; return r; }
export function i32x4Select(m, a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = (m[k] & a[k]) | (~m[k] & b[k]); return r; }
export function u8x16Splat(x) { const r = new Uint8Array(16); r.fill(x & 255); return r; }
export function u8x16Load(buf, idx) { if (!Number.isInteger(idx) || idx < 0 || idx + 16 > buf.length) _trap("simd load out of bounds"); const r = new Uint8Array(16); for (let k = 0; k < 16; k++) r[k] = buf[idx + k]; return r; }
export function u8x16Store(buf, idx, v) { if (!Number.isInteger(idx) || idx < 0 || idx + 16 > buf.length) _trap("simd store out of bounds"); for (let k = 0; k < 16; k++) buf[idx + k] = v[k]; }
export function u8x16Lane(v, k) { return v[k] | 0; }
export function u8x16AddWrap(a, b) { const r = new Uint8Array(16); for (let k = 0; k < 16; k++) r[k] = (a[k] + b[k]) & 255; return r; }
export function u8x16SubWrap(a, b) { const r = new Uint8Array(16); for (let k = 0; k < 16; k++) r[k] = (a[k] - b[k]) & 255; return r; }
export function u8x16And(a, b) { const r = new Uint8Array(16); for (let k = 0; k < 16; k++) r[k] = a[k] & b[k]; return r; }
export function u8x16Or(a, b) { const r = new Uint8Array(16); for (let k = 0; k < 16; k++) r[k] = a[k] | b[k]; return r; }
export function u8x16Xor(a, b) { const r = new Uint8Array(16); for (let k = 0; k < 16; k++) r[k] = a[k] ^ b[k]; return r; }
export function u8x16Eq(a, b) { const r = new Uint8Array(16); for (let k = 0; k < 16; k++) r[k] = a[k] === b[k] ? 255 : 0; return r; }
export function u8x16Lt(a, b) { const r = new Uint8Array(16); for (let k = 0; k < 16; k++) r[k] = a[k] < b[k] ? 255 : 0; return r; }
export function u8x16Select(m, a, b) { const r = new Uint8Array(16); for (let k = 0; k < 16; k++) r[k] = ((m[k] & a[k]) | ((~m[k]) & b[k])) & 255; return r; }
export function u8x16Bitmask(v) { let m = 0; for (let k = 0; k < 16; k++) m |= ((v[k] >>> 7) & 1) << k; return m >>> 0; }

function _svKindSpec(kind) {
  switch (kind) {
    case "bool": case "i8": case "u8": return [1, 1];
    case "i16": case "u16": return [2, 2];
    case "i32": case "u32": case "f32": return [4, 4];
    case "i64": case "u64": case "f64": return [8, 8];
    default: _trap("openStructView: unsupported field kind " + kind);
  }
}
function _buildStructView(buf, layout, packed) {
  if (!(buf instanceof Uint8Array)) _trap("openStructView: expected Uint8Array");
  if (!Array.isArray(layout) || layout.length === 0) _trap("openStructView: non-empty layout required");
  let off = 0, maxAlign = 1;
  const fields = [];
  const covered = [];
  for (const ent of layout) {
    const [name, kind] = ent;
    const [w, nat] = _svKindSpec(kind);
    const al = packed ? 1 : nat;
    off = (off + al - 1) & ~(al - 1);
    if (al > maxAlign) maxAlign = al;
    covered.push([off, off + w]);
    fields.push({ name, kind, off });
    off += w;
  }
  const stride = packed ? off : ((off + maxAlign - 1) & ~(maxAlign - 1));
  if (stride <= 0 || (buf.byteLength % stride) !== 0) {
    _trap("StructView byteLength must be a multiple of row stride");
  }
  const padOffsets = [];
  for (let b = 0; b < stride; b++) {
    let hit = false;
    for (const [lo, hi] of covered) { if (b >= lo && b < hi) { hit = true; break; } }
    if (!hit) padOffsets.push(b);
  }
  const length = (buf.byteLength / stride) | 0;
  const byName = Object.create(null);
  for (const f of fields) byName[f.name] = f;
  function readF(base, f) {
    const o = base + f.off;
    switch (f.kind) {
      case "bool": return buf[o] !== 0;
      case "i8": return (buf[o] << 24) >> 24;
      case "u8": return buf[o] >>> 0;
      case "i16": return readI16LE(buf, o);
      case "u16": return readU16LE(buf, o) >>> 0;
      case "i32": return readI32LE(buf, o);
      case "u32": return readU32LE(buf, o);
      case "f32": return readF32LE(buf, o);
      case "i64": return readI64LE(buf, o);
      case "u64": return readU64LE(buf, o);
      case "f64": return readF64LE(buf, o);
    }
  }
  function writeF(base, f, v) {
    const o = base + f.off;
    switch (f.kind) {
      case "bool": buf[o] = v ? 1 : 0; return;
      case "i8": case "u8": buf[o] = v & 255; return;
      case "i16": writeI16LE(buf, o, v); return;
      case "u16": writeU16LE(buf, o, v | 0); return;
      case "i32": writeI32LE(buf, o, v); return;
      case "u32": writeU32LE(buf, o, v); return;
      case "f32": writeF32LE(buf, o, v); return;
      case "i64": writeI64LE(buf, o, v); return;
      case "u64": writeU64LE(buf, o, v); return;
      case "f64": writeF64LE(buf, o, v); return;
    }
  }
  function chkRow(i) {
    if (!Number.isInteger(i) || i < 0 || i >= length) _trap("index out of bounds");
    return i * stride;
  }
  const target = {
    length,
    byteLength: buf.byteLength,
    stride,
    get(i) {
      const base = chkRow(i);
      const row = {};
      for (const f of fields) row[f.name] = readF(base, f);
      return row;
    },
    set(i, row) {
      const base = chkRow(i);
      for (const po of padOffsets) buf[base + po] = 0;
      for (const f of fields) writeF(base, f, row[f.name]);
    },
  };
  return new Proxy(target, {
    get(t, prop) {
      if (typeof prop === "string" && prop in t) return t[prop];
      const idx = typeof prop === "string" && /^\d+$/.test(prop) ? Number(prop) : Number(prop);
      if (typeof prop === "string" && /^-?\d+$/.test(prop)) {
        const base = chkRow(idx);
        return new Proxy({}, {
          get(_, fk) { const f = byName[fk]; if (!f) return undefined; return readF(base, f); },
          set(_, fk, val) { const f = byName[fk]; if (!f) _trap("unknown StructView field"); writeF(base, f, val); return true; },
        });
      }
      return t[prop];
    },
  });
}
export function openStructView(buf, layout) { return _buildStructView(buf, layout, false); }
export function openPackedStructView(buf, layout) { return _buildStructView(buf, layout, true); }
function _openTypedArena(buf, Ctor, name) {
  if (!(buf instanceof Ctor)) _trap(name + ": expected " + Ctor.name);
  return { buf, cursor: 0 };
}
export function openU8Arena(buf) { return _openTypedArena(buf, Uint8Array, "openU8Arena"); }
export function openI32Arena(buf) { return _openTypedArena(buf, Int32Array, "openI32Arena"); }
export function openU32Arena(buf) { return _openTypedArena(buf, Uint32Array, "openU32Arena"); }
export function openF64Arena(buf) { return _openTypedArena(buf, Float64Array, "openF64Arena"); }
export function arenaAlloc(arena, count) {
  if (!arena || !arena.buf) _trap("arenaAlloc: invalid arena handle");
  const n = count | 0;
  if (n < 0 || arena.cursor + n > arena.buf.length) _trap("arenaAlloc: scratch buffer capacity exceeded");
  const start = arena.cursor;
  const end = start + n;
  arena.cursor = end;
  const slice = arena.buf.subarray(start, end);
  slice.fill(0);
  return slice;
}
export function likely(cond) { return !!cond; }
export function unlikely(cond) { return !!cond; }
const _shaK = new Uint32Array([
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
]);
const _shaW = new Uint32Array(16);
export function sha256CompressBlock(st, src, off) {
  const o = off | 0;
  if (!st || st.length < 8 || !src || o < 0 || src.length < 64 || o > src.length - 64) _trap("sha256CompressBlock: out of bounds");
  for (let i = 0; i < 16; i++) {
    const p = o + (i << 2);
    _shaW[i] = ((src[p] << 24) | (src[p + 1] << 16) | (src[p + 2] << 8) | src[p + 3]) >>> 0;
  }
  let a = st[0] >>> 0, b = st[1] >>> 0, c = st[2] >>> 0, d = st[3] >>> 0;
  let e = st[4] >>> 0, f = st[5] >>> 0, g = st[6] >>> 0, h = st[7] >>> 0;
  for (let i = 0; i < 64; i++) {
    let wi;
    if (i < 16) wi = _shaW[i];
    else {
      const w15 = _shaW[(i + 1) & 15], w2 = _shaW[(i + 14) & 15];
      const s0 = (((w15 >>> 7) | (w15 << 25)) ^ ((w15 >>> 18) | (w15 << 14)) ^ (w15 >>> 3)) >>> 0;
      const s1 = (((w2 >>> 17) | (w2 << 15)) ^ ((w2 >>> 19) | (w2 << 13)) ^ (w2 >>> 10)) >>> 0;
      wi = (_shaW[i & 15] + s0 + _shaW[(i + 9) & 15] + s1) >>> 0;
      _shaW[i & 15] = wi;
    }
    const S1 = (((e >>> 6) | (e << 26)) ^ ((e >>> 11) | (e << 21)) ^ ((e >>> 25) | (e << 7))) >>> 0;
    const ch = ((e & f) ^ ((~e) & g)) >>> 0;
    const t1 = (h + S1 + ch + _shaK[i] + wi) >>> 0;
    const S0 = (((a >>> 2) | (a << 30)) ^ ((a >>> 13) | (a << 19)) ^ ((a >>> 22) | (a << 10))) >>> 0;
    const maj = ((a & b) ^ (a & c) ^ (b & c)) >>> 0;
    const t2 = (S0 + maj) >>> 0;
    h = g; g = f; f = e; e = (d + t1) >>> 0;
    d = c; c = b; b = a; a = (t1 + t2) >>> 0;
  }
  st[0] = (st[0] + a) >>> 0; st[1] = (st[1] + b) >>> 0;
  st[2] = (st[2] + c) >>> 0; st[3] = (st[3] + d) >>> 0;
  st[4] = (st[4] + e) >>> 0; st[5] = (st[5] + f) >>> 0;
  st[6] = (st[6] + g) >>> 0; st[7] = (st[7] + h) >>> 0;
}
"#;
