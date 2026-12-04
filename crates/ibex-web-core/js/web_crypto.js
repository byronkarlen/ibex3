// W3C Web Cryptography API (`Crypto`, `SubtleCrypto`, `CryptoKey`, `globalThis.crypto`).
//
// Key material is stored in GC-managed `Uint8Array` private fields (`#raw`) inside `CryptoKey`,
// making keys automatically `RealmTemplate`-cloneable and `IBS0`-snapshot-safe. All primitives
// delegate to the pluggable Rust `SubtleCryptoBackend` via `bridge`.
//
// @ref LLP 0010#layer-2-spec-closed-modular-opt-in-web-core-cratesibex-web-core — opt-in WebCrypto

export function init(bridge) {
  const INTERNAL = Object.create(null);
  const VALID_USAGES = ["encrypt", "decrypt", "sign", "verify", "deriveKey", "deriveBits", "wrapKey", "unwrapKey"];
  const HMAC_USAGES = ["sign", "verify"];
  const AES_GCM_USAGES = ["encrypt", "decrypt", "wrapKey", "unwrapKey"];
  const KDF_USAGES = ["deriveKey", "deriveBits"];
  const GCM_TAG_LENGTHS = [32, 64, 96, 104, 112, 120, 128];

  const B64U = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
  const B64U_REV = new Int16Array(128).fill(-1);
  for (let i = 0; i < B64U.length; i++) B64U_REV[B64U.charCodeAt(i)] = i;

  const domErr = (name, msg) => new DOMException(msg, name);

  function b64uEncode(u8) {
    let out = "", i = 0;
    const len = u8.byteLength;
    for (; i + 2 < len; i += 3) {
      const n = (u8[i] << 16) | (u8[i + 1] << 8) | u8[i + 2];
      out += B64U[(n >>> 18) & 63] + B64U[(n >>> 12) & 63] + B64U[(n >>> 6) & 63] + B64U[n & 63];
    }
    const rem = len - i;
    if (rem === 1) {
      const n = u8[i] << 16;
      out += B64U[(n >>> 18) & 63] + B64U[(n >>> 12) & 63];
    } else if (rem === 2) {
      const n = (u8[i] << 16) | (u8[i + 1] << 8);
      out += B64U[(n >>> 18) & 63] + B64U[(n >>> 12) & 63] + B64U[(n >>> 6) & 63];
    }
    return out;
  }

  function b64uDecode(str) {
    if (typeof str !== "string" || str.length % 4 === 1) {
      throw domErr("DataError", "Invalid base64url string in JWK");
    }
    const len = str.length;
    const out = new Uint8Array((len >> 2) * 3 + (len % 4 === 2 ? 1 : len % 4 === 3 ? 2 : 0));
    const valAt = (idx) => {
      const cc = str.charCodeAt(idx);
      const v = cc < 128 ? B64U_REV[cc] : -1;
      if (v < 0) throw domErr("DataError", "Invalid base64url character in JWK");
      return v;
    };
    let oi = 0, i = 0;
    for (; i + 3 < len; i += 4) {
      const n = (valAt(i) << 18) | (valAt(i + 1) << 12) | (valAt(i + 2) << 6) | valAt(i + 3);
      out[oi++] = (n >>> 16) & 255;
      out[oi++] = (n >>> 8) & 255;
      out[oi++] = n & 255;
    }
    const rem = len - i;
    if (rem === 2) {
      out[oi++] = (((valAt(i) << 18) | (valAt(i + 1) << 12)) >>> 16) & 255;
    } else if (rem === 3) {
      const n = (valAt(i) << 18) | (valAt(i + 1) << 12) | (valAt(i + 2) << 6);
      out[oi++] = (n >>> 16) & 255;
      out[oi++] = (n >>> 8) & 255;
    }
    return out;
  }

  function toBytes(val, label) {
    if (val instanceof Uint8Array) return val;
    if (val instanceof ArrayBuffer) return new Uint8Array(val);
    if (ArrayBuffer.isView(val)) return new Uint8Array(val.buffer, val.byteOffset, val.byteLength);
    throw new TypeError(label + " must be an ArrayBuffer or ArrayBufferView");
  }

  function normalizeAlg(alg) {
    if (typeof alg === "string") return { name: alg, obj: null };
    if (alg !== null && typeof alg === "object") {
      if (alg.name === undefined) throw new TypeError("Algorithm object is missing 'name'");
      return { name: String(alg.name), obj: alg };
    }
    throw new TypeError("Algorithm must be a string or an object");
  }

  function normalizeHashName(h) {
    const a = normalizeAlg(h);
    const up = a.name.toUpperCase();
    if (up === "SHA-1" || up === "SHA-256" || up === "SHA-384" || up === "SHA-512") return up;
    throw domErr("NotSupportedError", "Unsupported hash algorithm: " + a.name);
  }

  function normalizeAlgName(name) {
    const up = name.toUpperCase();
    if (up === "HMAC" || up === "AES-GCM" || up === "PBKDF2" || up === "HKDF") return up;
    throw domErr("NotSupportedError", "Unsupported algorithm: " + name);
  }

  const hmacBlockBits = (h) => (h === "SHA-1" || h === "SHA-256" ? 512 : 1024);
  const jwkAlgForHmac = (h) => (h === "SHA-1" ? "HS1" : h === "SHA-256" ? "HS256" : h === "SHA-384" ? "HS384" : "HS512");
  const jwkAlgForAesGcm = (b) => (b === 128 ? "A128GCM" : b === 192 ? "A192GCM" : "A256GCM");

  function normalizeUsages(usages, allowed) {
    if (usages === null || usages === undefined || typeof usages[Symbol.iterator] !== "function") {
      throw new TypeError("keyUsages must be an iterable of KeyUsage strings");
    }
    const out = [];
    for (const item of usages) {
      const s = String(item);
      if (!VALID_USAGES.includes(s)) throw new TypeError("Invalid key usage: '" + s + "'");
      if (!allowed.includes(s)) throw domErr("SyntaxError", "Unsupported key usage '" + s + "'");
      if (!out.includes(s)) out.push(s);
    }
    if (out.length === 0) throw domErr("SyntaxError", "Usages cannot be empty");
    return out;
  }

  function parseJwkOct(jwk, expectedAlg, expectedUse, extractable, usages) {
    if (jwk === null || typeof jwk !== "object" || Array.isArray(jwk)) {
      throw new TypeError("JWK keyData must be an object");
    }
    if (jwk.kty !== "oct") throw domErr("DataError", "JWK 'kty' must be 'oct'");
    if (typeof jwk.k !== "string" || jwk.k.length === 0) {
      throw domErr("DataError", "JWK missing symmetric key field 'k'");
    }
    const raw = b64uDecode(jwk.k);
    if (jwk.use !== undefined && jwk.use !== expectedUse) {
      throw domErr("DataError", "JWK 'use' does not match algorithm");
    }
    if (jwk.key_ops !== undefined) {
      if (!Array.isArray(jwk.key_ops)) throw domErr("DataError", "JWK 'key_ops' must be an array");
      for (let i = 0; i < usages.length; i++) {
        if (!jwk.key_ops.includes(usages[i])) {
          throw domErr("DataError", "JWK 'key_ops' does not permit requested usage");
        }
      }
    }
    if (extractable && jwk.ext === false) throw domErr("DataError", "JWK is marked non-extractable");
    if (expectedAlg !== null && jwk.alg !== undefined && jwk.alg !== expectedAlg) {
      throw domErr("DataError", "JWK 'alg' does not match requested algorithm");
    }
    return raw;
  }

  let keyCheckBrand, keyGetRaw;

  class CryptoKey {
    #type; #extractable; #algorithm; #usages; #raw;
    static {
      keyCheckBrand = (k) => {
        if (k === null || k === undefined || typeof k !== "object" || !(#raw in k)) {
          throw new TypeError("Expected a CryptoKey");
        }
      };
      keyGetRaw = (k) => { keyCheckBrand(k); return k.#raw; };
    }
    constructor(token, type, extractable, algorithm, usages, raw) {
      if (token !== INTERNAL) throw new TypeError("Illegal constructor");
      this.#type = type;
      this.#extractable = Boolean(extractable);
      this.#algorithm = algorithm;
      this.#usages = Object.freeze(usages.slice());
      this.#raw = raw;
    }
    get type() { return this.#type; }
    get extractable() { return this.#extractable; }
    get algorithm() { return this.#algorithm; }
    get usages() { return this.#usages; }
    get [Symbol.toStringTag]() { return "CryptoKey"; }
  }

  function checkKey(key, expectedAlg, requiredUsage) {
    keyCheckBrand(key);
    if (key.algorithm.name !== expectedAlg) {
      throw domErr("InvalidAccessError", "Key algorithm does not match operation");
    }
    if (!key.usages.includes(requiredUsage)) {
      throw domErr("InvalidAccessError", "Key does not support '" + requiredUsage + "' usage");
    }
  }

  function importKeySync(format, keyData, algorithm, extractable, keyUsages) {
    const fmt = String(format);
    if (fmt !== "raw" && fmt !== "jwk") {
      throw domErr("NotSupportedError", "Unsupported key format: '" + fmt + "'");
    }
    const algInfo = normalizeAlg(algorithm);
    const algName = normalizeAlgName(algInfo.name);
    const ext = Boolean(extractable);

    if (algName === "PBKDF2" || algName === "HKDF") {
      if (fmt !== "raw") throw domErr("NotSupportedError", algName + " only supports 'raw' format");
      if (ext) throw domErr("SyntaxError", algName + " keys cannot be extractable");
      const usages = normalizeUsages(keyUsages, KDF_USAGES);
      return new CryptoKey(INTERNAL, "secret", false, { name: algName }, usages, toBytes(keyData, "keyData").slice());
    }

    if (algName === "HMAC") {
      const usages = normalizeUsages(keyUsages, HMAC_USAGES);
      if (algInfo.obj === null || algInfo.obj.hash === undefined) {
        throw new TypeError("HMAC importKey requires 'hash'");
      }
      const hash = normalizeHashName(algInfo.obj.hash);
      const raw = fmt === "raw"
        ? toBytes(keyData, "keyData").slice()
        : parseJwkOct(keyData, jwkAlgForHmac(hash), "sig", ext, usages);
      if (raw.byteLength === 0) throw domErr("DataError", "HMAC key data must not be empty");
      let length = raw.byteLength * 8;
      if (algInfo.obj.length !== undefined) {
        const reqLen = Number(algInfo.obj.length);
        if (!Number.isInteger(reqLen) || reqLen <= 0 || reqLen > length || reqLen <= length - 8) {
          throw domErr("DataError", "Invalid HMAC key length");
        }
        length = reqLen;
      }
      return new CryptoKey(INTERNAL, "secret", ext, { name: "HMAC", hash: { name: hash }, length }, usages, raw);
    }

    const usages = normalizeUsages(keyUsages, AES_GCM_USAGES);
    const raw = fmt === "raw"
      ? toBytes(keyData, "keyData").slice()
      : parseJwkOct(keyData, null, "enc", ext, usages);
    const bits = raw.byteLength * 8;
    if (bits !== 128 && bits !== 192 && bits !== 256) {
      throw domErr("DataError", "AES-GCM key must be 128, 192, or 256 bits");
    }
    if (fmt === "jwk" && keyData.alg !== undefined && keyData.alg !== jwkAlgForAesGcm(bits)) {
      throw domErr("DataError", "JWK 'alg' does not match AES-GCM key length");
    }
    return new CryptoKey(INTERNAL, "secret", ext, { name: "AES-GCM", length: bits }, usages, raw);
  }

  function deriveRawBits(algInfo, algName, baseKey, length) {
    if (length === null || length === undefined) {
      throw domErr("OperationError", "Derived bit length must be specified");
    }
    const bitLen = Number(length);
    if (!Number.isInteger(bitLen) || bitLen < 0 || bitLen % 8 !== 0) {
      throw domErr("OperationError", "Derived bit length must be a non-negative multiple of 8");
    }
    const obj = algInfo.obj;
    if (obj === null) throw new TypeError(algName + " parameters must be an object");
    const hash = normalizeHashName(obj.hash);
    const salt = toBytes(obj.salt, "salt");
    if (algName === "PBKDF2") {
      const iterations = Number(obj.iterations);
      if (!Number.isInteger(iterations) || iterations <= 0 || iterations > 0xFFFFFFFF) {
        throw domErr("OperationError", "PBKDF2 iterations must be a positive 32-bit integer");
      }
      return bridge.pbkdf2(hash, keyGetRaw(baseKey), salt, iterations, bitLen);
    }
    return bridge.hkdf(hash, keyGetRaw(baseKey), salt, toBytes(obj.info, "info"), bitLen);
  }

  function runAesGcm(isEncrypt, algorithm, key, data) {
    const algInfo = normalizeAlg(algorithm);
    const algName = normalizeAlgName(algInfo.name);
    if (algName !== "AES-GCM") {
      throw domErr("NotSupportedError", algName + " does not support " + (isEncrypt ? "encrypt" : "decrypt"));
    }
    checkKey(key, "AES-GCM", isEncrypt ? "encrypt" : "decrypt");
    const obj = algInfo.obj;
    if (obj === null) throw new TypeError("AES-GCM parameters must be an object");
    const iv = toBytes(obj.iv, "iv");
    const aad = obj.additionalData === undefined ? undefined : toBytes(obj.additionalData, "additionalData");
    const tagLength = obj.tagLength === undefined ? 128 : Number(obj.tagLength);
    if (!GCM_TAG_LENGTHS.includes(tagLength)) {
      throw domErr("OperationError", "Unsupported AES-GCM tagLength: " + tagLength);
    }
    const bytes = toBytes(data, "data");
    return isEncrypt
      ? bridge.aesGcmEncrypt(keyGetRaw(key), iv, aad, bytes, tagLength)
      : bridge.aesGcmDecrypt(keyGetRaw(key), iv, aad, bytes, tagLength);
  }

  class SubtleCrypto {
    #brand = true;

    constructor(token) {
      if (token !== INTERNAL) throw new TypeError("Illegal constructor");
    }

    async digest(algorithm, data) {
      void this.#brand;
      return bridge.digest(normalizeHashName(algorithm), toBytes(data, "data"));
    }

    async generateKey(algorithm, extractable, keyUsages) {
      void this.#brand;
      const algInfo = normalizeAlg(algorithm);
      const algName = normalizeAlgName(algInfo.name);
      const ext = Boolean(extractable);
      if (algName === "HMAC") {
        const usages = normalizeUsages(keyUsages, HMAC_USAGES);
        if (algInfo.obj === null || algInfo.obj.hash === undefined) {
          throw new TypeError("HMAC generateKey requires 'hash'");
        }
        const hash = normalizeHashName(algInfo.obj.hash);
        const bitLen = algInfo.obj.length === undefined ? hmacBlockBits(hash) : Number(algInfo.obj.length);
        if (!Number.isInteger(bitLen) || bitLen <= 0) {
          throw domErr("OperationError", "Invalid HMAC key length");
        }
        const raw = bridge.randomBytes(Math.ceil(bitLen / 8));
        return new CryptoKey(INTERNAL, "secret", ext, { name: "HMAC", hash: { name: hash }, length: bitLen }, usages, raw);
      }
      if (algName === "AES-GCM") {
        const usages = normalizeUsages(keyUsages, AES_GCM_USAGES);
        const len = algInfo.obj === null ? NaN : Number(algInfo.obj.length);
        if (len !== 128 && len !== 192 && len !== 256) {
          throw domErr("OperationError", "AES-GCM key length must be 128, 192, or 256");
        }
        return new CryptoKey(INTERNAL, "secret", ext, { name: "AES-GCM", length: len }, usages, bridge.randomBytes(len / 8));
      }
      throw domErr("NotSupportedError", algName + " does not support generateKey");
    }

    async importKey(format, keyData, algorithm, extractable, keyUsages) {
      void this.#brand;
      return importKeySync(format, keyData, algorithm, extractable, keyUsages);
    }

    async exportKey(format, key) {
      void this.#brand;
      keyCheckBrand(key);
      if (!key.extractable) throw domErr("InvalidAccessError", "Key is not extractable");
      const fmt = String(format);
      const algName = key.algorithm.name;
      if (algName !== "HMAC" && algName !== "AES-GCM") {
        throw domErr("NotSupportedError", algName + " keys cannot be exported");
      }
      const raw = keyGetRaw(key);
      if (fmt === "raw") return raw.slice().buffer;
      if (fmt === "jwk") {
        const alg = algName === "HMAC"
          ? jwkAlgForHmac(key.algorithm.hash.name)
          : jwkAlgForAesGcm(key.algorithm.length);
        return { kty: "oct", k: b64uEncode(raw), alg, key_ops: key.usages.slice(), ext: true };
      }
      throw domErr("NotSupportedError", "Unsupported export format: '" + fmt + "'");
    }

    async sign(algorithm, key, data) {
      void this.#brand;
      const algName = normalizeAlgName(normalizeAlg(algorithm).name);
      if (algName !== "HMAC") throw domErr("NotSupportedError", algName + " does not support sign");
      checkKey(key, "HMAC", "sign");
      return bridge.hmacSign(key.algorithm.hash.name, keyGetRaw(key), toBytes(data, "data"));
    }

    async verify(algorithm, key, signature, data) {
      void this.#brand;
      const algName = normalizeAlgName(normalizeAlg(algorithm).name);
      if (algName !== "HMAC") throw domErr("NotSupportedError", algName + " does not support verify");
      checkKey(key, "HMAC", "verify");
      return bridge.hmacVerify(key.algorithm.hash.name, keyGetRaw(key), toBytes(signature, "signature"), toBytes(data, "data"));
    }

    async encrypt(algorithm, key, data) { void this.#brand; return runAesGcm(true, algorithm, key, data); }
    async decrypt(algorithm, key, data) { void this.#brand; return runAesGcm(false, algorithm, key, data); }

    async deriveBits(algorithm, baseKey, length) {
      void this.#brand;
      const algInfo = normalizeAlg(algorithm);
      const algName = normalizeAlgName(algInfo.name);
      if (algName !== "PBKDF2" && algName !== "HKDF") {
        throw domErr("NotSupportedError", algName + " does not support deriveBits");
      }
      checkKey(baseKey, algName, "deriveBits");
      return deriveRawBits(algInfo, algName, baseKey, length);
    }

    async deriveKey(algorithm, baseKey, derivedKeyType, extractable, keyUsages) {
      void this.#brand;
      const algInfo = normalizeAlg(algorithm);
      const algName = normalizeAlgName(algInfo.name);
      if (algName !== "PBKDF2" && algName !== "HKDF") {
        throw domErr("NotSupportedError", algName + " does not support deriveKey");
      }
      checkKey(baseKey, algName, "deriveKey");
      const dInfo = normalizeAlg(derivedKeyType);
      const dName = normalizeAlgName(dInfo.name);
      let bitLen;
      if (dName === "AES-GCM") {
        const len = dInfo.obj === null ? NaN : Number(dInfo.obj.length);
        if (len !== 128 && len !== 192 && len !== 256) {
          throw domErr("OperationError", "Derived AES-GCM key length must be 128, 192, or 256");
        }
        bitLen = len;
      } else if (dName === "HMAC") {
        if (dInfo.obj === null || dInfo.obj.hash === undefined) {
          throw new TypeError("Derived HMAC key requires 'hash'");
        }
        const hash = normalizeHashName(dInfo.obj.hash);
        bitLen = dInfo.obj.length === undefined ? hmacBlockBits(hash) : Number(dInfo.obj.length);
        if (!Number.isInteger(bitLen) || bitLen <= 0 || bitLen % 8 !== 0) {
          throw domErr("OperationError", "Invalid derived HMAC key length");
        }
      } else {
        throw domErr("NotSupportedError", "Cannot derive key for algorithm: " + dName);
      }
      const bitsBuf = deriveRawBits(algInfo, algName, baseKey, bitLen);
      return importKeySync("raw", bitsBuf, derivedKeyType, extractable, keyUsages);
    }

    get [Symbol.toStringTag]() { return "SubtleCrypto"; }
  }

  class Crypto {
    #subtle;
    constructor(token) {
      if (token !== INTERNAL) throw new TypeError("Illegal constructor");
      this.#subtle = new SubtleCrypto(INTERNAL);
    }
    get subtle() { return this.#subtle; }
    getRandomValues(typedArray) {
      void this.#subtle;
      if (__ibex_argc() < 1) throw new TypeError("getRandomValues requires 1 argument");
      return bridge.getRandomValues(typedArray);
    }
    randomUUID() { void this.#subtle; return bridge.randomUUID(); }
    get [Symbol.toStringTag]() { return "Crypto"; }
  }

  globalThis.CryptoKey = CryptoKey;
  globalThis.SubtleCrypto = SubtleCrypto;
  globalThis.Crypto = Crypto;
  globalThis.crypto = new Crypto(INTERNAL);

  return { CryptoKey, SubtleCrypto, Crypto };
}
