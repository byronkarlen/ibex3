// Feature-gated Tier 1/opt-in modules: `node:zlib` (over flate2) and `node:crypto` (pure Rust).
// Compiled into stub ONLY when `zlib` or `crypto` feature is enabled (`LLP 0019`).

export function init(host, handle) {
  const { Buffer, modules } = handle._ctx;
  const { Transform } = modules["node:stream"];

  function toBuf(input) {
    return typeof input === "string" ? Buffer.from(input, "utf8") : Buffer.from(input);
  }

  // --- node:zlib (when Rust zlib ops are linked) ---
  if (typeof host.zlibOp === "function") {
    function runZlib(kind, input) {
      const raw = host.zlibOp(kind, toBuf(input));
      return new Buffer(raw.buffer, raw.byteOffset, raw.byteLength);
    }
    function cbWrap(syncFn) {
      return (input, optsOrCb, maybeCb) => {
        const cb = typeof optsOrCb === "function" ? optsOrCb : maybeCb;
        Promise.resolve().then(() => {
          try { cb(null, syncFn(input)); } catch (e) { cb(e); }
        });
      };
    }
    const gzipSync = (buf) => runZlib(0, buf);
    const gunzipSync = (buf) => runZlib(1, buf);
    const deflateSync = (buf) => runZlib(2, buf);
    const inflateSync = (buf) => runZlib(3, buf);
    const deflateRawSync = (buf) => runZlib(4, buf);
    const inflateRawSync = (buf) => runZlib(5, buf);
    function makeZlibStream(kind) {
      const chunks = [];
      const tr = new Transform();
      tr.write = function (chunk, enc, cb) {
        chunks.push(typeof chunk === "string" ? Buffer.from(chunk, typeof enc === "string" ? enc : "utf8") : Buffer.from(chunk));
        const fn = typeof enc === "function" ? enc : cb;
        if (typeof fn === "function") fn();
        return true;
      };
      tr.end = function (chunk, enc, cb) {
        if (chunk !== undefined && typeof chunk !== "function") tr.write(chunk, enc);
        try {
          const out = runZlib(kind, Buffer.concat(chunks));
          if (out.length > 0) tr.emit("data", out);
          tr._ended = true;
          tr.emit("end");
          tr.emit("finish");
          tr.emit("close");
        } catch (e) {
          tr.emit("error", e);
        }
        const fn = typeof chunk === "function" ? chunk : typeof enc === "function" ? enc : cb;
        if (typeof fn === "function") fn();
        return tr;
      };
      return tr;
    }

    const zlibMod = {
      gzipSync, gunzipSync, deflateSync, inflateSync, deflateRawSync, inflateRawSync,
      gzip: cbWrap(gzipSync),
      gunzip: cbWrap(gunzipSync),
      deflate: cbWrap(deflateSync),
      inflate: cbWrap(inflateSync),
      deflateRaw: cbWrap(deflateRawSync),
      inflateRaw: cbWrap(inflateRawSync),
      createGzip: () => makeZlibStream(0),
      createGunzip: () => makeZlibStream(1),
      createDeflate: () => makeZlibStream(2),
      createInflate: () => makeZlibStream(3),
      createDeflateRaw: () => makeZlibStream(4),
      createInflateRaw: () => makeZlibStream(5),
    };
    modules["node:zlib"] = Object.assign({}, zlibMod, { default: zlibMod });
  }

  // --- node:crypto (when Rust crypto ops are linked) ---
  if (typeof host.cryptoRandomBytes === "function") {
    function randomBytes(size, cb) {
      const n = size | 0;
      if (n < 0) throw new RangeError("size must be >= 0");
      const raw = host.cryptoRandomBytes(n);
      const buf = new Buffer(raw.buffer, raw.byteOffset, raw.byteLength);
      if (typeof cb === "function") { Promise.resolve().then(() => cb(null, buf)); return undefined; }
      return buf;
    }

    function randomUUID() { return host.cryptoRandomUUID(); }

    function randomInt(min, max) {
      let lo = 0, hi = min;
      if (max !== undefined) { lo = min; hi = max; }
      if (!Number.isSafeInteger(lo) || !Number.isSafeInteger(hi) || hi <= lo) {
        throw new RangeError("randomInt: invalid range");
      }
      const span = hi - lo;
      const b = randomBytes(6);
      const val = b[0] * 0x10000000000 + b[1] * 0x100000000 + b[2] * 0x1000000 + b[3] * 0x10000 + b[4] * 0x100 + b[5];
      return lo + (val % span);
    }

    function timingSafeEqual(a, b) {
      const ba = Buffer.from(a);
      const bb = Buffer.from(b);
      if (ba.length !== bb.length) throw new RangeError("Input buffers must have the same byte length");
      return host.cryptoTimingSafeEqual(ba, bb);
    }

    class Hash {
      constructor(alg) { this._alg = String(alg).toLowerCase(); this._chunks = []; this._done = false; }
      update(data, enc) {
        if (this._done) throw new Error("Digest already called");
        this._chunks.push(typeof data === "string" ? Buffer.from(data, enc || "utf8") : Buffer.from(data));
        return this;
      }
      digest(enc) {
        if (this._done) throw new Error("Digest already called");
        this._done = true;
        const raw = host.cryptoHash(this._alg, Buffer.concat(this._chunks));
        const buf = new Buffer(raw.buffer, raw.byteOffset, raw.byteLength);
        return enc ? buf.toString(enc) : buf;
      }
    }

    class Hmac {
      constructor(alg, key) {
        this._alg = String(alg).toLowerCase();
        this._key = toBuf(key);
        this._chunks = [];
        this._done = false;
      }
      update(data, enc) {
        if (this._done) throw new Error("Digest already called");
        this._chunks.push(typeof data === "string" ? Buffer.from(data, enc || "utf8") : Buffer.from(data));
        return this;
      }
      digest(enc) {
        if (this._done) throw new Error("Digest already called");
        this._done = true;
        const raw = host.cryptoHmac(this._alg, this._key, Buffer.concat(this._chunks));
        const buf = new Buffer(raw.buffer, raw.byteOffset, raw.byteLength);
        return enc ? buf.toString(enc) : buf;
      }
    }

    function createHash(alg) { return new Hash(alg); }
    function createHmac(alg, key) { return new Hmac(alg, key); }

    function pbkdf2Sync(password, salt, iterations, keylen, digest) {
      const raw = host.cryptoPbkdf2(toBuf(password), toBuf(salt), Number(iterations), Number(keylen), String(digest).toLowerCase());
      return new Buffer(raw.buffer, raw.byteOffset, raw.byteLength);
    }
    function pbkdf2(password, salt, iterations, keylen, digest, cb) {
      Promise.resolve().then(() => {
        try { cb(null, pbkdf2Sync(password, salt, iterations, keylen, digest)); } catch (e) { cb(e); }
      });
    }

    function hkdfSync(digest, ikm, salt, info, keylen) {
      const raw = host.cryptoHkdf(String(digest).toLowerCase(), toBuf(ikm), toBuf(salt), toBuf(info), Number(keylen));
      return raw.buffer.slice(raw.byteOffset, raw.byteOffset + raw.byteLength);
    }

    const cryptoMod = {
      randomBytes, randomUUID, randomInt, timingSafeEqual,
      createHash, createHmac, pbkdf2Sync, pbkdf2, hkdfSync,
      webcrypto: globalThis.crypto,
      getHashes: () => ["sha1", "sha256", "sha384", "sha512"],
    };
    modules["node:crypto"] = Object.assign({}, cryptoMod, { default: cryptoMod });
  }
}
