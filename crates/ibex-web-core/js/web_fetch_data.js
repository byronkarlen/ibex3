// WHATWG Fetch `Headers`, File API `Blob` & `File`, and `FormData` (`LLP 0010` Tier 2).
//
// All pure data lives in the GC-managed JS heap (automatically charged to `max_heap_bytes`,
// swept by GC, copied by `RealmTemplate`, and serialized by `IBS0`). Normative RFC 9110,
// MIME, line-ending, and RFC 7578 multipart/urlencoded codecs are delegated to `ibex-web-data`
// via `bridge`.
//
// @ref LLP 0010#layer-2-spec-closed-modular-opt-in-web-core-cratesibex-web-core — Tier 2 web-fetch data classes

export function init(bridge, streamsInternal) {
  let headersSetGuard;
  let headersIsImmutable;
  let headersGetRawEntries;
  let headersMakeImmutable;
  let headersMakeImmutableTrusted;
  let headersCheckBrand;
  let blobGetBytes;
  let blobIsBlob;
  let blobFromOwnedBytes;
  let fileIsFile;
  let formDataGetEntries;
  let formDataIsFormData;
  let formDataFromEntries;
  const INTERNAL_BLOB_OWNED = Object.create(null);

  function toByteView(part) {
    if (part instanceof ArrayBuffer) {
      return new Uint8Array(part).slice();
    }
    if (ArrayBuffer.isView(part)) {
      return new Uint8Array(part.buffer, part.byteOffset, part.byteLength).slice();
    }
    return null;
  }

  class Headers {
    #entries = [];
    #guard = "none";

    static {
      headersCheckBrand = (h) => {
        if (h === null || h === undefined || typeof h !== "object" || !(#entries in h)) {
          throw new TypeError("Expected a Headers object");
        }
      };
      headersSetGuard = (h, guard) => {
        h.#guard = guard;
      };
      headersIsImmutable = (h) => h.#guard === "immutable";
      headersGetRawEntries = (h) => {
        const out = [];
        for (let i = 0; i < h.#entries.length; i++) {
          out.push([h.#entries[i][0], h.#entries[i][1]]);
        }
        return out;
      };
      headersMakeImmutable = (pairs) => {
        const h = new Headers();
        if (pairs !== undefined && pairs !== null) {
          for (let i = 0; i < pairs.length; i++) {
            const p = pairs[i];
            const k = bridge.validateHeaderName(String(p[0]));
            const v = bridge.normalizeHeaderValue(String(p[1]));
            h.#entries.push([k, v]);
          }
        }
        h.#guard = "immutable";
        return h;
      };
      headersMakeImmutableTrusted = (pairs) => {
        const h = new Headers();
        if (pairs !== undefined && pairs !== null) {
          h.#entries = pairs;
        }
        h.#guard = "immutable";
        return h;
      };
    }

    constructor(init = undefined) {
      if (init === undefined) return;
      if (init === null || (typeof init !== "object" && typeof init !== "function")) {
        throw new TypeError("Failed to construct 'Headers': The provided value is not of type '(sequence<sequence<ByteString>> or record<ByteString, ByteString>)'");
      }
      if (#entries in init) {
        const src = init.#entries;
        for (let i = 0; i < src.length; i++) {
          this.#entries.push([src[i][0], src[i][1]]);
        }
        return;
      }
      if (typeof init[Symbol.iterator] === "function") {
        for (const pair of init) {
          if (pair === null || pair === undefined || (typeof pair !== "object" && typeof pair !== "function")) {
            throw new TypeError("Failed to construct 'Headers': Iterator value is not an entry object");
          }
          const arr = Array.from(pair);
          if (arr.length !== 2) {
            throw new TypeError("Failed to construct 'Headers': Each header pair must have length 2");
          }
          this.append(arr[0], arr[1]);
        }
      } else {
        const keys = Object.keys(init);
        for (let i = 0; i < keys.length; i++) {
          this.append(keys[i], init[keys[i]]);
        }
      }
    }

    #checkMutable() {
      if (this.#guard === "immutable") {
        throw new TypeError("Headers are immutable");
      }
    }

    append(name, value) {
      if (__ibex_argc() < 2) {
        throw new TypeError("Failed to execute 'append' on 'Headers': 2 arguments required.");
      }
      const key = bridge.validateHeaderName(String(name));
      const val = bridge.normalizeHeaderValue(String(value));
      this.#checkMutable();
      this.#entries.push([key, val]);
    }

    delete(name) {
      if (__ibex_argc() < 1) {
        throw new TypeError("Failed to execute 'delete' on 'Headers': 1 argument required.");
      }
      const key = bridge.validateHeaderName(String(name));
      this.#checkMutable();
      const kept = [];
      for (let i = 0; i < this.#entries.length; i++) {
        if (this.#entries[i][0] !== key) kept.push(this.#entries[i]);
      }
      this.#entries = kept;
    }

    get(name) {
      if (__ibex_argc() < 1) {
        throw new TypeError("Failed to execute 'get' on 'Headers': 1 argument required.");
      }
      const key = bridge.validateHeaderName(String(name));
      let out = null;
      for (let i = 0; i < this.#entries.length; i++) {
        if (this.#entries[i][0] === key) {
          out = out === null ? this.#entries[i][1] : out + ", " + this.#entries[i][1];
        }
      }
      return out;
    }

    getSetCookie() {
      const out = [];
      for (let i = 0; i < this.#entries.length; i++) {
        if (this.#entries[i][0] === "set-cookie") {
          out.push(this.#entries[i][1]);
        }
      }
      return out;
    }

    has(name) {
      if (__ibex_argc() < 1) {
        throw new TypeError("Failed to execute 'has' on 'Headers': 1 argument required.");
      }
      const key = bridge.validateHeaderName(String(name));
      for (let i = 0; i < this.#entries.length; i++) {
        if (this.#entries[i][0] === key) return true;
      }
      return false;
    }

    set(name, value) {
      if (__ibex_argc() < 2) {
        throw new TypeError("Failed to execute 'set' on 'Headers': 2 arguments required.");
      }
      const key = bridge.validateHeaderName(String(name));
      const val = bridge.normalizeHeaderValue(String(value));
      this.#checkMutable();
      let replaced = false;
      const next = [];
      for (let i = 0; i < this.#entries.length; i++) {
        if (this.#entries[i][0] === key) {
          if (!replaced) {
            next.push([key, val]);
            replaced = true;
          }
        } else {
          next.push(this.#entries[i]);
        }
      }
      if (!replaced) next.push([key, val]);
      this.#entries = next;
    }

    #sortedPairs() {
      const combined = new Map();
      const cookies = [];
      for (let i = 0; i < this.#entries.length; i++) {
        const k = this.#entries[i][0];
        const v = this.#entries[i][1];
        if (k === "set-cookie") {
          cookies.push(v);
        } else if (combined.has(k)) {
          combined.set(k, combined.get(k) + ", " + v);
        } else {
          combined.set(k, v);
        }
      }
      const names = Array.from(combined.keys());
      if (cookies.length > 0) names.push("set-cookie");
      names.sort();
      const out = [];
      for (let i = 0; i < names.length; i++) {
        const k = names[i];
        if (k === "set-cookie") {
          for (let j = 0; j < cookies.length; j++) {
            out.push(["set-cookie", cookies[j]]);
          }
        } else {
          out.push([k, combined.get(k)]);
        }
      }
      return out;
    }

    *entries() {
      const pairs = this.#sortedPairs();
      for (let i = 0; i < pairs.length; i++) {
        yield pairs[i];
      }
    }

    *keys() {
      const pairs = this.#sortedPairs();
      for (let i = 0; i < pairs.length; i++) {
        yield pairs[i][0];
      }
    }

    *values() {
      const pairs = this.#sortedPairs();
      for (let i = 0; i < pairs.length; i++) {
        yield pairs[i][1];
      }
    }

    forEach(callback, thisArg = undefined) {
      if (__ibex_argc() < 1) {
        throw new TypeError("Failed to execute 'forEach' on 'Headers': 1 argument required.");
      }
      if (typeof callback !== "function") {
        throw new TypeError("Failed to execute 'forEach' on 'Headers': callback is not a function.");
      }
      const pairs = this.#sortedPairs();
      for (let i = 0; i < pairs.length; i++) {
        callback.call(thisArg, pairs[i][1], pairs[i][0], this);
      }
    }

    [Symbol.iterator]() {
      return this.entries();
    }

    get [Symbol.toStringTag]() { return "Headers"; }
  }

  const UTF8_ENC = new TextEncoder();
  const UTF8_DEC = new TextDecoder("utf-8");

  class Blob {
    #bytes;
    #type;

    static {
      blobIsBlob = (v) => v !== null && v !== undefined && typeof v === "object" && (#bytes in v);
      blobGetBytes = (b) => b.#bytes;
      blobFromOwnedBytes = (u8, normalizedType) => {
        const b = new Blob(INTERNAL_BLOB_OWNED);
        b.#bytes = u8;
        b.#type = normalizedType;
        return b;
      };
    }

    constructor(blobParts = undefined, options = undefined) {
      if (blobParts === INTERNAL_BLOB_OWNED) {
        return;
      }
      let endings = "transparent";
      let type = "";
      if (options !== undefined && options !== null) {
        if (typeof options !== "object") {
          throw new TypeError("Failed to construct 'Blob': parameter 2 is not of type 'BlobPropertyBag'.");
        }
        if (options.endings !== undefined) {
          endings = String(options.endings);
          if (endings !== "transparent" && endings !== "native") {
            throw new TypeError("Failed to construct 'Blob': invalid endings '" + endings + "'");
          }
        }
        if (options.type !== undefined) {
          const rawType = String(options.type);
          type = rawType === "" ? "" : bridge.normalizeMimeType(rawType);
        }
      }
      this.#type = type;

      if (blobParts === undefined) {
        this.#bytes = new Uint8Array(0);
        return;
      }
      const chunks = [];
      let total = 0;
      const nativeEndings = endings === "native";
      for (const part of blobParts) {
        let u8;
        if (blobIsBlob(part)) {
          u8 = part.#bytes;
        } else {
          const bv = toByteView(part);
          if (bv !== null) {
            u8 = bv;
          } else {
            let s = String(part);
            if (nativeEndings) {
              s = bridge.normalizeLineEndings(s, true);
            }
            u8 = UTF8_ENC.encode(s);
          }
        }
        chunks.push(u8);
        total += u8.byteLength;
      }
      if (chunks.length === 0) {
        this.#bytes = new Uint8Array(0);
      } else if (chunks.length === 1) {
        this.#bytes = chunks[0];
      } else {
        const merged = new Uint8Array(total);
        let off = 0;
        for (let i = 0; i < chunks.length; i++) {
          merged.set(chunks[i], off);
          off += chunks[i].byteLength;
        }
        this.#bytes = merged;
      }
    }

    get size() { return this.#bytes.byteLength; }
    get type() { return this.#type; }

    slice(start = undefined, end = undefined, contentType = undefined) {
      const size = this.#bytes.byteLength;
      const clampIdx = (v, def) => {
        if (v === undefined) return def;
        const n = Number(v);
        if (Number.isNaN(n) || n === 0) return 0;
        if (n === Infinity) return size;
        if (n === -Infinity) return 0;
        const i = Math.trunc(n);
        return i < 0 ? Math.max(size + i, 0) : Math.min(i, size);
      };
      const relStart = clampIdx(start, 0);
      const relEnd = clampIdx(end, size);
      const span = Math.max(relEnd - relStart, 0);
      const sliced = this.#bytes.slice(relStart, relStart + span);
      const rawCt = contentType === undefined ? "" : String(contentType);
      const ct = rawCt === "" ? "" : bridge.normalizeMimeType(rawCt);
      return blobFromOwnedBytes(sliced, ct);
    }

    async arrayBuffer() {
      return this.#bytes.slice().buffer;
    }

    async bytes() {
      return this.#bytes.slice();
    }

    async text() {
      return UTF8_DEC.decode(this.#bytes);
    }

    stream() {
      return streamsInternal.createReadableStreamFromBytes(this.#bytes.slice());
    }

    get [Symbol.toStringTag]() { return "Blob"; }
  }

  class File extends Blob {
    #name;
    #lastModified;

    static {
      fileIsFile = (v) => v !== null && v !== undefined && typeof v === "object" && (#name in v);
    }

    constructor(fileBits, fileName, options = undefined) {
      if (__ibex_argc() < 2) {
        throw new TypeError("Failed to construct 'File': 2 arguments required.");
      }
      super(fileBits, options);
      this.#name = String(fileName);
      if (options !== undefined && options !== null && options.lastModified !== undefined) {
        const lm = Number(options.lastModified);
        this.#lastModified = Number.isFinite(lm) ? Math.trunc(lm) : 0;
      } else {
        this.#lastModified = Date.now();
      }
    }

    get name() { return this.#name; }
    get lastModified() { return this.#lastModified; }
    get [Symbol.toStringTag]() { return "File"; }
  }

  function coerceFormValue(value, filename, hasFilename) {
    if (blobIsBlob(value)) {
      if (hasFilename) {
        return new File([value], String(filename), { type: value.type });
      }
      if (fileIsFile(value)) {
        return value;
      }
      return new File([value], "blob", { type: value.type });
    }
    if (hasFilename) {
      throw new TypeError("Failed to execute on 'FormData': parameter 2 is not of type 'Blob'.");
    }
    return String(value);
  }

  class FormData {
    #entries = [];

    static {
      formDataIsFormData = (v) => v !== null && v !== undefined && typeof v === "object" && (#entries in v);
      formDataGetEntries = (fd) => {
        const out = [];
        for (let i = 0; i < fd.#entries.length; i++) {
          const e = fd.#entries[i];
          if (fileIsFile(e[1])) {
            out.push([e[0], true, e[1].name, e[1].type, blobGetBytes(e[1])]);
          } else {
            out.push([e[0], false, e[1]]);
          }
        }
        return out;
      };
      formDataFromEntries = (raw) => {
        const fd = new FormData();
        for (let i = 0; i < raw.length; i++) {
          const e = raw[i];
          if (e[1]) {
            fd.#entries.push([e[0], new File([e[4]], e[2], { type: e[3] })]);
          } else {
            fd.#entries.push([e[0], e[2]]);
          }
        }
        return fd;
      };
    }

    constructor() {}

    append(name, value, filename = undefined) {
      const argc = __ibex_argc();
      if (argc < 2) {
        throw new TypeError("Failed to execute 'append' on 'FormData': 2 arguments required.");
      }
      const key = String(name);
      const val = coerceFormValue(value, filename, argc >= 3 && filename !== undefined);
      this.#entries.push([key, val]);
    }

    delete(name) {
      if (__ibex_argc() < 1) {
        throw new TypeError("Failed to execute 'delete' on 'FormData': 1 argument required.");
      }
      const key = String(name);
      const kept = [];
      for (let i = 0; i < this.#entries.length; i++) {
        if (this.#entries[i][0] !== key) kept.push(this.#entries[i]);
      }
      this.#entries = kept;
    }

    get(name) {
      if (__ibex_argc() < 1) {
        throw new TypeError("Failed to execute 'get' on 'FormData': 1 argument required.");
      }
      const key = String(name);
      for (let i = 0; i < this.#entries.length; i++) {
        if (this.#entries[i][0] === key) return this.#entries[i][1];
      }
      return null;
    }

    getAll(name) {
      if (__ibex_argc() < 1) {
        throw new TypeError("Failed to execute 'getAll' on 'FormData': 1 argument required.");
      }
      const key = String(name);
      const out = [];
      for (let i = 0; i < this.#entries.length; i++) {
        if (this.#entries[i][0] === key) out.push(this.#entries[i][1]);
      }
      return out;
    }

    has(name) {
      if (__ibex_argc() < 1) {
        throw new TypeError("Failed to execute 'has' on 'FormData': 1 argument required.");
      }
      const key = String(name);
      for (let i = 0; i < this.#entries.length; i++) {
        if (this.#entries[i][0] === key) return true;
      }
      return false;
    }

    set(name, value, filename = undefined) {
      const argc = __ibex_argc();
      if (argc < 2) {
        throw new TypeError("Failed to execute 'set' on 'FormData': 2 arguments required.");
      }
      const key = String(name);
      const val = coerceFormValue(value, filename, argc >= 3 && filename !== undefined);
      let replaced = false;
      const next = [];
      for (let i = 0; i < this.#entries.length; i++) {
        if (this.#entries[i][0] === key) {
          if (!replaced) {
            next.push([key, val]);
            replaced = true;
          }
        } else {
          next.push(this.#entries[i]);
        }
      }
      if (!replaced) next.push([key, val]);
      this.#entries = next;
    }

    *entries() {
      for (let i = 0; i < this.#entries.length; i++) {
        yield [this.#entries[i][0], this.#entries[i][1]];
      }
    }

    *keys() {
      for (let i = 0; i < this.#entries.length; i++) {
        yield this.#entries[i][0];
      }
    }

    *values() {
      for (let i = 0; i < this.#entries.length; i++) {
        yield this.#entries[i][1];
      }
    }

    forEach(callback, thisArg = undefined) {
      if (__ibex_argc() < 1) {
        throw new TypeError("Failed to execute 'forEach' on 'FormData': 1 argument required.");
      }
      if (typeof callback !== "function") {
        throw new TypeError("Failed to execute 'forEach' on 'FormData': callback is not a function.");
      }
      for (let i = 0; i < this.#entries.length; i++) {
        callback.call(thisArg, this.#entries[i][1], this.#entries[i][0], this);
      }
    }

    [Symbol.iterator]() {
      return this.entries();
    }

    get [Symbol.toStringTag]() { return "FormData"; }
  }

  globalThis.Blob = Blob;
  globalThis.File = File;
  globalThis.FormData = FormData;

  return {
    Headers,
    headersCheckBrand,
    headersSetGuard,
    headersIsImmutable,
    headersGetRawEntries,
    headersMakeImmutable,
    headersMakeImmutableTrusted,
    blobIsBlob,
    blobGetBytes,
    blobFromOwnedBytes,
    fileIsFile,
    formDataIsFormData,
    formDataGetEntries,
    formDataFromEntries,
  };
}
