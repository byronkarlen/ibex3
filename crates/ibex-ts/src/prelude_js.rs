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
  const v = typeof x === "boolean" ? (x ? 1 : 0) : x;
  if (!Number.isFinite(v)) _trap("i32: non-finite");
  const t = Math.trunc(v);
  if (t < -2147483648 || t > 2147483647) _trap("i32: overflow");
  return t | 0;
}

export function u32(x) {
  const v = typeof x === "boolean" ? (x ? 1 : 0) : x;
  if (!Number.isFinite(v)) _trap("u32: non-finite");
  const t = Math.trunc(v);
  if (t < 0 || t > 4294967295) _trap("u32: overflow");
  return t >>> 0;
}

export function i53(x) {
  const v = typeof x === "boolean" ? (x ? 1 : 0) : x;
  if (!Number.isFinite(v)) _trap("i53: non-finite");
  const t = Math.trunc(v);
  if (t < -9007199254740991 || t > 9007199254740991) _trap("i53: overflow");
  return t === 0 ? 0 : t;
}

export function f64(x) {
  return +x;
}

export function i32Wrap(x) {
  return x | 0;
}

export function u32Wrap(x) {
  return x >>> 0;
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

// --- ROM tables & ValueArray ---
export function f64Table(values) { return new Float64Array(values); }
export function f32Table(values) { return new Float32Array(values); }
export function i32Table(values) { return new Int32Array(values); }
export function u32Table(values) { return new Uint32Array(values); }
export function u8Table(values) { return new Uint8Array(values); }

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
export function writeF64Dec(buf, off, v) {
  const s = String(v);
  const n = s.length;
  if (!Number.isInteger(off) || off < 0 || off + n > buf.length) _trap("buffer write out of bounds");
  for (let i = 0; i < n; i++) buf[off + i] = s.charCodeAt(i);
  return (off + n) | 0;
}
export function print(...args) {
  const dec = typeof TextDecoder === "function" ? new TextDecoder() : null;
  console.log(...args.map((a) => (a instanceof Uint8Array && dec ? dec.decode(a) : a)));
}
"#;
