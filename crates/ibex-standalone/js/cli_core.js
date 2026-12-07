// Core Tier 1 CLI shim: Buffer, EventEmitter, Stream, process (with live incremental stdin +
// real timers + ref/unref), and runtime event dispatcher (`LLP 0019`).

export function init(host) {
  const _te = new TextEncoder();
  const _td = new TextDecoder();

  function toUtf8Bytes(str) { return _te.encode(String(str)); }

  function encodeHex(bytes) {
    let out = "";
    for (let i = 0; i < bytes.length; i++) {
      const b = bytes[i];
      out += (b < 16 ? "0" : "") + b.toString(16);
    }
    return out;
  }

  function decodeHex(str) {
    const clean = String(str);
    const len = clean.length >> 1;
    const out = new Uint8Array(len);
    for (let i = 0; i < len; i++) {
      const v = parseInt(clean.slice(i * 2, i * 2 + 2), 16);
      if (Number.isNaN(v)) return out.subarray(0, i);
      out[i] = v;
    }
    return out;
  }

  const _b64Lut = new Int8Array(128).fill(-1);
  for (let i = 0; i < 26; i++) {
    _b64Lut[65 + i] = i;
    _b64Lut[97 + i] = 26 + i;
  }
  for (let i = 0; i < 10; i++) _b64Lut[48 + i] = 52 + i;
  _b64Lut[43] = 62;
  _b64Lut[45] = 62;
  _b64Lut[47] = 63;
  _b64Lut[95] = 63;

  function encodeBase64(bytes) {
    let bin = "";
    for (let i = 0; i < bytes.length; i++) bin += String.fromCharCode(bytes[i]);
    return btoa(bin);
  }

  function encodeBase64Url(bytes) {
    return encodeBase64(bytes).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
  }

  function decodeBase64(str) {
    const s = String(str);
    const out = new Uint8Array(Math.floor((s.length * 3) / 4));
    let outLen = 0;
    let buf = 0;
    let count = 0;
    for (let i = 0; i < s.length; i++) {
      const c = s.charCodeAt(i);
      if (c === 61) break;
      if (c >= 128) continue;
      const v = _b64Lut[c];
      if (v < 0) continue;
      buf = (buf << 6) | v;
      count++;
      if (count === 4) {
        out[outLen++] = (buf >>> 16) & 0xff;
        out[outLen++] = (buf >>> 8) & 0xff;
        out[outLen++] = buf & 0xff;
        buf = 0;
        count = 0;
      }
    }
    if (count === 2) {
      out[outLen++] = (buf >>> 4) & 0xff;
    } else if (count === 3) {
      out[outLen++] = (buf >>> 10) & 0xff;
      out[outLen++] = (buf >>> 2) & 0xff;
    }
    return outLen === out.length ? out : out.subarray(0, outLen);
  }

  function encodeUtf16le(str) {
    const s = String(str);
    const out = new Uint8Array(s.length * 2);
    for (let i = 0; i < s.length; i++) {
      const c = s.charCodeAt(i);
      out[i * 2] = c & 0xff;
      out[i * 2 + 1] = c >>> 8;
    }
    return out;
  }

  function decodeUtf16le(bytes) {
    let out = "";
    const n = bytes.length & ~1;
    for (let i = 0; i < n; i += 2) out += String.fromCharCode(bytes[i] | (bytes[i + 1] << 8));
    return out;
  }

  function decodeLatin1(bytes) {
    let out = "";
    for (let i = 0; i < bytes.length; i++) out += String.fromCharCode(bytes[i]);
    return out;
  }

  function encodeLatin1(str) {
    const s = String(str);
    const out = new Uint8Array(s.length);
    for (let i = 0; i < s.length; i++) out[i] = s.charCodeAt(i) & 0xff;
    return out;
  }

  function normEnc(enc) {
    if (!enc) return "utf8";
    const e = String(enc).toLowerCase();
    if (e === "utf8" || e === "utf-8") return "utf8";
    if (e === "utf16le" || e === "utf-16le" || e === "ucs2" || e === "ucs-2") return "utf16le";
    if (e === "latin1" || e === "binary") return "latin1";
    if (e === "ascii") return "ascii";
    if (e === "hex") return "hex";
    if (e === "base64") return "base64";
    if (e === "base64url") return "base64url";
    return "utf8";
  }

  class Buffer extends Uint8Array {
    static from(value, encodingOrOffset, length) {
      if (typeof value === "string") {
        const enc = normEnc(encodingOrOffset);
        if (enc === "hex") return new Buffer(decodeHex(value));
        if (enc === "base64" || enc === "base64url") return new Buffer(decodeBase64(value));
        if (enc === "utf16le") return new Buffer(encodeUtf16le(value));
        if (enc === "latin1" || enc === "ascii") return new Buffer(encodeLatin1(value));
        return new Buffer(toUtf8Bytes(value));
      }
      if (value instanceof ArrayBuffer) {
        const off = encodingOrOffset || 0;
        const len = length === undefined ? value.byteLength - off : length;
        return new Buffer(value, off, len);
      }
      if (ArrayBuffer.isView(value)) {
        const view = new Uint8Array(value.buffer, value.byteOffset, value.byteLength);
        const out = new Buffer(view.length);
        out.set(view);
        return out;
      }
      if (Array.isArray(value)) {
        const out = new Buffer(value.length);
        for (let i = 0; i < value.length; i++) out[i] = value[i] & 0xff;
        return out;
      }
      throw new TypeError("Buffer.from: unsupported argument type");
    }

    static alloc(size, fill, encoding) {
      const out = new Buffer(size | 0);
      if (fill !== undefined) {
        if (typeof fill === "number") {
          out.fill(fill & 0xff);
        } else {
          const f = typeof fill === "string" ? Buffer.from(fill, encoding) : Buffer.from(fill);
          if (f.length > 0) {
            for (let i = 0; i < out.length; i++) out[i] = f[i % f.length];
          }
        }
      }
      return out;
    }

    static allocUnsafe(size) { return new Buffer(size | 0); }
    static isBuffer(obj) { return obj instanceof Buffer; }
    static isEncoding(enc) {
      if (typeof enc !== "string") return false;
      const e = enc.toLowerCase();
      return (
        e === "utf8" || e === "utf-8" ||
        e === "utf16le" || e === "utf-16le" || e === "ucs2" || e === "ucs-2" ||
        e === "hex" || e === "base64" || e === "base64url" ||
        e === "latin1" || e === "binary" || e === "ascii"
      );
    }
    static byteLength(value, encoding) {
      if (typeof value === "string") return Buffer.from(value, encoding).byteLength;
      if (ArrayBuffer.isView(value) || value instanceof ArrayBuffer) return value.byteLength;
      return 0;
    }
    static concat(list, totalLength) {
      let len = totalLength;
      if (len === undefined) {
        len = 0;
        for (let i = 0; i < list.length; i++) len += list[i].length;
      }
      const out = new Buffer(len);
      let off = 0;
      for (let i = 0; i < list.length && off < len; i++) {
        const chunk = list[i];
        const n = Math.min(chunk.length, len - off);
        out.set(n === chunk.length ? chunk : chunk.subarray(0, n), off);
        off += n;
      }
      return out;
    }
    static compare(a, b) {
      const n = Math.min(a.length, b.length);
      for (let i = 0; i < n; i++) if (a[i] !== b[i]) return a[i] < b[i] ? -1 : 1;
      return a.length === b.length ? 0 : a.length < b.length ? -1 : 1;
    }

    toString(encoding, start, end) {
      const s = start === undefined ? 0 : start;
      const e = end === undefined ? this.length : end;
      const slice = s === 0 && e === this.length ? this : this.subarray(s, e);
      const enc = normEnc(encoding);
      if (enc === "hex") return encodeHex(slice);
      if (enc === "base64") return encodeBase64(slice);
      if (enc === "base64url") return encodeBase64Url(slice);
      if (enc === "utf16le") return decodeUtf16le(slice);
      if (enc === "latin1" || enc === "ascii") return decodeLatin1(slice);
      return _td.decode(slice);
    }
    equals(other) { return Buffer.compare(this, other) === 0; }
    write(str, offset, length, encoding) {
      if (typeof offset === "string") {
        encoding = offset;
        offset = 0;
        length = undefined;
      } else if (typeof length === "string") {
        encoding = length;
        length = undefined;
      }
      const off = offset === undefined ? 0 : offset;
      const enc = normEnc(encoding);
      const bytes = Buffer.from(str, enc);
      const maxLen = length === undefined ? this.length - off : length;
      let n = Math.min(bytes.length, maxLen, this.length - off);
      if (n <= 0) return 0;
      if (enc === "utf16le") {
        n &= ~1;
      } else if (enc === "utf8" && n < bytes.length) {
        // Walk back past any trailing incomplete multi-byte UTF-8 sequence.
        let i = n - 1;
        while (i > 0 && (bytes[i] & 0xc0) === 0x80) i--;
        const lead = bytes[i];
        const seqLen = lead < 0x80 ? 1 : (lead & 0xe0) === 0xc0 ? 2 : (lead & 0xf0) === 0xe0 ? 3 : (lead & 0xf8) === 0xf0 ? 4 : 1;
        if (i + seqLen > n) n = i;
      }
      if (n > 0) this.set(bytes.subarray(0, n), off);
      return n;
    }
    slice(start, end) {
      const sub = super.subarray(start, end);
      return new Buffer(sub.buffer, sub.byteOffset, sub.byteLength);
    }
    subarray(start, end) {
      const sub = super.subarray(start, end);
      return new Buffer(sub.buffer, sub.byteOffset, sub.byteLength);
    }
    indexOf(val, byteOffset, encoding) {
      if (typeof byteOffset === "string") {
        encoding = byteOffset;
        byteOffset = 0;
      }
      const rawOff = byteOffset === undefined ? 0 : byteOffset;
      const off = rawOff < 0 ? Math.max(0, this.length + rawOff) : rawOff;
      if (typeof val === "number") return super.indexOf(val & 0xff, off);
      const needle = typeof val === "string" ? Buffer.from(val, encoding) : Buffer.from(val);
      if (needle.length === 0) return off <= this.length ? off : this.length;
      const limit = this.length - needle.length;
      outer: for (let i = off; i <= limit; i++) {
        for (let j = 0; j < needle.length; j++) {
          if (this[i + j] !== needle[j]) continue outer;
        }
        return i;
      }
      return -1;
    }
    includes(val, byteOffset, encoding) {
      return this.indexOf(val, byteOffset, encoding) !== -1;
    }
    toJSON() { return { type: "Buffer", data: Array.from(this) }; }
  }

  class EventEmitter {
    constructor() {
      this._events = Object.create(null);
      this._maxListeners = 10;
    }
    setMaxListeners(n) { this._maxListeners = n; return this; }
    getMaxListeners() { return this._maxListeners; }
    on(type, fn) {
      if (typeof fn !== "function") throw new TypeError("listener must be a function");
      (this._events[type] ||= []).push(fn);
      return this;
    }
    addListener(type, fn) { return this.on(type, fn); }
    prependListener(type, fn) {
      if (typeof fn !== "function") throw new TypeError("listener must be a function");
      (this._events[type] ||= []).unshift(fn);
      return this;
    }
    once(type, fn) {
      if (typeof fn !== "function") throw new TypeError("listener must be a function");
      const wrap = (...args) => { this.off(type, wrap); fn.apply(this, args); };
      wrap._orig = fn;
      return this.on(type, wrap);
    }
    prependOnceListener(type, fn) {
      if (typeof fn !== "function") throw new TypeError("listener must be a function");
      const wrap = (...args) => { this.off(type, wrap); fn.apply(this, args); };
      wrap._orig = fn;
      return this.prependListener(type, wrap);
    }
    off(type, fn) {
      const list = this._events[type];
      if (!list) return this;
      const idx = list.findIndex((f) => f === fn || f._orig === fn);
      if (idx !== -1) list.splice(idx, 1);
      if (list.length === 0) delete this._events[type];
      return this;
    }
    removeListener(type, fn) { return this.off(type, fn); }
    removeAllListeners(type) {
      if (type === undefined) this._events = Object.create(null);
      else delete this._events[type];
      return this;
    }
    listeners(type) { return (this._events[type] || []).map((f) => f._orig || f); }
    rawListeners(type) { return (this._events[type] || []).slice(); }
    listenerCount(type) { return (this._events[type] || []).length; }
    eventNames() { return Object.keys(this._events); }
    emit(type, ...args) {
      const list = this._events[type];
      if (!list || list.length === 0) {
        if (type === "error") {
          const err = args[0] instanceof Error ? args[0] : new Error(String(args[0] || "Unhandled error"));
          throw err;
        }
        return false;
      }
      for (const fn of list.slice()) fn.apply(this, args);
      return true;
    }
  }
  EventEmitter.once = function (emitter, name) {
    return new Promise((resolve, reject) => {
      const onEv = (...args) => { emitter.off("error", onErr); resolve(args); };
      const onErr = (err) => { emitter.off(name, onEv); reject(err); };
      emitter.once(name, onEv);
      if (name !== "error") emitter.once("error", onErr);
    });
  };

  class Stream extends EventEmitter {}
  class Readable extends Stream {
    constructor() { super(); this._encoding = null; this._ended = false; this._paused = false; }
    setEncoding(enc) { this._encoding = normEnc(enc); return this; }
    resume() { this._paused = false; return this; }
    pause() { this._paused = true; return this; }
    destroy(err) {
      if (err) this.emit("error", err);
      this.emit("close");
      return this;
    }
    pipe(dest) {
      this.on("data", (chunk) => dest.write(chunk));
      this.on("end", () => { if (typeof dest.end === "function") dest.end(); });
      return dest;
    }
    [Symbol.asyncIterator]() {
      const queue = [];
      let done = this._ended;
      let err = null;
      let waiting = null;
      const wake = () => {
        if (!waiting) return;
        const w = waiting;
        waiting = null;
        if (err) w.reject(err);
        else if (queue.length > 0) w.resolve({ value: queue.shift(), done: false });
        else if (done) w.resolve({ value: undefined, done: true });
      };
      this.on("data", (chunk) => { queue.push(chunk); wake(); });
      this.on("end", () => { done = true; wake(); });
      this.on("close", () => { done = true; wake(); });
      this.on("error", (e) => { err = e; done = true; wake(); });
      return {
        next() {
          if (queue.length > 0) return Promise.resolve({ value: queue.shift(), done: false });
          if (err) return Promise.reject(err);
          if (done) return Promise.resolve({ value: undefined, done: true });
          return new Promise((resolve, reject) => { waiting = { resolve, reject }; });
        },
      };
    }
  }
  Readable.from = function (iterable) {
    const r = new Readable();
    Promise.resolve().then(async () => {
      try {
        for await (const item of iterable) r.emit("data", item);
        r._ended = true;
        r.emit("end");
        r.emit("close");
      } catch (e) {
        r.emit("error", e);
      }
    });
    return r;
  };

  class Writable extends Stream {
    write(chunk, enc, cb) {
      const fn = typeof enc === "function" ? enc : cb;
      if (typeof fn === "function") fn();
      return true;
    }
    end(chunk, enc, cb) {
      if (chunk !== undefined && typeof chunk !== "function") this.write(chunk, enc);
      this.emit("finish");
      const fn = typeof chunk === "function" ? chunk : typeof enc === "function" ? enc : cb;
      if (typeof fn === "function") fn();
      return this;
    }
    destroy(err) { if (err) this.emit("error", err); this.emit("close"); return this; }
  }
  class Duplex extends Readable {}
  class Transform extends Duplex {}
  class PassThrough extends Transform {}

  // --- Real timers backed by Rust EventLoop min-heap ---
  const timerCallbacks = new Map();
  class TimeoutHandle {
    constructor(id, repeat) {
      this._id = id;
      this._repeat = repeat;
      this._refed = true;
    }
    ref() { if (!this._refed) { this._refed = true; host.timerSetRef(this._id, true); } return this; }
    unref() { if (this._refed) { this._refed = false; host.timerSetRef(this._id, false); } return this; }
    hasRef() { return this._refed; }
    [Symbol.toPrimitive]() { return this._id; }
  }

  function _setTimeout(fn, delay = 0, ...args) {
    if (typeof fn !== "function") throw new TypeError("setTimeout callback must be a function");
    const ms = Math.max(0, Number(delay) || 0);
    const id = host.timerSchedule(ms, false);
    timerCallbacks.set(id, { fn, args, repeat: false });
    return new TimeoutHandle(id, false);
  }
  function _setInterval(fn, delay = 0, ...args) {
    if (typeof fn !== "function") throw new TypeError("setInterval callback must be a function");
    const ms = Math.max(1, Number(delay) || 1);
    const id = host.timerSchedule(ms, true);
    timerCallbacks.set(id, { fn, args, repeat: true });
    return new TimeoutHandle(id, true);
  }
  function _clearTimer(handle) {
    if (handle == null) return;
    const id = typeof handle === "object" ? handle._id : Number(handle);
    if (!Number.isFinite(id)) return;
    timerCallbacks.delete(id);
    host.timerCancel(id);
  }
  function _setImmediate(fn, ...args) { return _setTimeout(fn, 0, ...args); }

  const timersPromises = {
    setTimeout(delay = 0, value) {
      return new Promise((resolve) => _setTimeout(() => resolve(value), delay));
    },
    setImmediate(value) {
      return new Promise((resolve) => _setTimeout(() => resolve(value), 0));
    },
  };

  // --- process (with live streaming stdin, real TTY size, refreshed osInfo) ---
  const envObj = {};
  let osInfo = host.osInfo();

  function loadEnv() {
    for (const k of Object.keys(envObj)) delete envObj[k];
    const pairs = host.getEnvPairs();
    for (let i = 0; i < pairs.length; i += 2) envObj[pairs[i]] = pairs[i + 1];
  }
  loadEnv();

  let stdinStarted = false;
  let stdinRefed = false;
  function ensureStdinStarted() {
    if (!stdinStarted) {
      stdinStarted = true;
      stdinRefed = true;
      host.stdinStart();
    }
  }

  const stdinStream = new Readable();
  stdinStream.isTTY = host.isTty(0);
  const origStdinOn = stdinStream.on.bind(stdinStream);
  stdinStream.on = function (type, fn) {
    origStdinOn(type, fn);
    if (type === "data" || type === "end" || type === "readable") ensureStdinStarted();
    return this;
  };
  stdinStream.resume = function () {
    this._paused = false;
    ensureStdinStarted();
    return this;
  };
  stdinStream.pause = function () {
    this._paused = true;
    if (stdinRefed) { stdinRefed = false; host.stdinSetRef(false); }
    return this;
  };
  stdinStream.ref = function () { if (!stdinRefed) { stdinRefed = true; host.stdinSetRef(true); } return this; };
  stdinStream.unref = function () { if (stdinRefed) { stdinRefed = false; host.stdinSetRef(false); } return this; };
  stdinStream.isRaw = false;
  stdinStream.setRawMode = function (mode) {
    this.isRaw = !!host.stdinSetRawMode(!!mode);
    return this;
  };

  const ttySz = host.ttySize();
  const stdoutStream = new Writable();
  stdoutStream.isTTY = host.isTty(1);
  stdoutStream.columns = ttySz.columns;
  stdoutStream.rows = ttySz.rows;
  stdoutStream.write = function (chunk, enc, cb) {
    const bytes = typeof chunk === "string" ? toUtf8Bytes(chunk) : Buffer.from(chunk);
    host.stdoutWrite(bytes);
    const fn = typeof enc === "function" ? enc : cb;
    if (typeof fn === "function") fn();
    return true;
  };

  const stderrStream = new Writable();
  stderrStream.isTTY = host.isTty(2);
  stderrStream.columns = ttySz.columns;
  stderrStream.rows = ttySz.rows;
  stderrStream.write = function (chunk, enc, cb) {
    const bytes = typeof chunk === "string" ? toUtf8Bytes(chunk) : Buffer.from(chunk);
    host.stderrWrite(bytes);
    const fn = typeof enc === "function" ? enc : cb;
    if (typeof fn === "function") fn();
    return true;
  };

  const proc = new EventEmitter();
  const origProcOn = proc.on.bind(proc);
  const origProcOff = proc.off.bind(proc);
  const origProcRemoveAll = proc.removeAllListeners.bind(proc);
  proc.on = function (type, fn) {
    origProcOn(type, fn);
    if (type === "SIGINT" || type === "SIGTERM") host.signalWatch(type, true);
    return this;
  };
  proc.off = function (type, fn) {
    origProcOff(type, fn);
    if ((type === "SIGINT" || type === "SIGTERM") && proc.listenerCount(type) === 0) host.signalWatch(type, false);
    return this;
  };
  proc.removeAllListeners = function (type) {
    origProcRemoveAll(type);
    if (type === undefined || type === "SIGINT") host.signalWatch("SIGINT", false);
    if (type === undefined || type === "SIGTERM") host.signalWatch("SIGTERM", false);
    return this;
  };
  proc.argv = host.getArgv();
  proc.argv0 = proc.argv[0] || "ibex";
  proc.execPath = proc.argv[0] || "ibex";
  proc.execArgv = [];
  proc.env = envObj;
  proc.pid = host.pid();
  proc.platform = osInfo.platform;
  proc.arch = osInfo.arch;
  proc.version = "v22.0.0";
  proc.versions = { node: "22.0.0", ibex: "0.1.0" };
  proc.title = "ibex";
  proc.exitCode = undefined;
  proc.stdin = stdinStream;
  proc.stdout = stdoutStream;
  proc.stderr = stderrStream;
  proc.cwd = () => host.cwd();
  proc.chdir = (dir) => host.chdir(String(dir));
  proc.uptime = () => host.hrTimeNs() / 1e9;
  proc.memoryUsage = () => ({ rss: 0, heapTotal: 0, heapUsed: 0, external: 0, arrayBuffers: 0 });
  proc.exit = (code) => {
    const c = code !== undefined ? (code | 0) : (proc.exitCode !== undefined ? (proc.exitCode | 0) : 0);
    proc.exitCode = c;
    host.exit(c);
  };
  proc.nextTick = (fn, ...args) => { Promise.resolve().then(() => fn(...args)); };
  proc.emitWarning = (msg) => { stderrStream.write("Warning: " + String(msg) + "\n"); };
  proc.hrtime = function hrtime(prev) {
    const ns = BigInt(Math.floor(host.hrTimeNs()));
    const sec = Number(ns / 1000000000n);
    const rem = Number(ns % 1000000000n);
    if (!prev) return [sec, rem];
    let ds = sec - prev[0];
    let dn = rem - prev[1];
    if (dn < 0) { ds -= 1; dn += 1000000000; }
    return [ds, dn];
  };
  proc.hrtime.bigint = () => BigInt(Math.floor(host.hrTimeNs()));

  // Child registry shared with cli_fs_path.js for async spawn events
  const activeChildren = new Map();

  // EventLoop callback dispatch hooks invoked from Rust
  function onTimer(id) {
    const entry = timerCallbacks.get(id);
    if (!entry) return;
    if (!entry.repeat) timerCallbacks.delete(id);
    entry.fn(...entry.args);
  }
  function onStdinChunk(raw) {
    const buf = new Buffer(raw.buffer, raw.byteOffset, raw.byteLength);
    const chunk = stdinStream._encoding ? buf.toString(stdinStream._encoding) : buf;
    stdinStream.emit("data", chunk);
  }
  function onStdinEof() {
    stdinRefed = false;
    stdinStream._ended = true;
    stdinStream.emit("end");
    stdinStream.emit("close");
  }
  function onChildEvent(id, kind, payload) {
    const ch = activeChildren.get(id);
    if (!ch) return;
    if (kind === 1) {
      const buf = new Buffer(payload.buffer, payload.byteOffset, payload.byteLength);
      ch.stdout.emit("data", ch.stdout._encoding ? buf.toString(ch.stdout._encoding) : buf);
    } else if (kind === 2) {
      const buf = new Buffer(payload.buffer, payload.byteOffset, payload.byteLength);
      ch.stderr.emit("data", ch.stderr._encoding ? buf.toString(ch.stderr._encoding) : buf);
    } else if (kind === 3) {
      activeChildren.delete(id);
      ch.exitCode = payload;
      ch.stdout._ended = true; ch.stdout.emit("end"); ch.stdout.emit("close");
      ch.stderr._ended = true; ch.stderr.emit("end"); ch.stderr.emit("close");
      ch.emit("exit", payload, null);
      ch.emit("close", payload, null);
    } else if (kind === 4) {
      activeChildren.delete(id);
      ch.emit("error", new Error(String(payload)));
    }
  }
  function onSignal(sig) { proc.emit(sig, sig); }
  function onBeforeExit(code) { proc.emit("beforeExit", code); }
  function onExit(code) { proc.emit("exit", code); }

  function refreshRuntime() {
    osInfo = host.osInfo();
    proc.argv = host.getArgv();
    proc.argv0 = proc.argv[0] || "ibex";
    proc.execPath = proc.argv[0] || "ibex";
    globalThis.__ibex_main_url = handle._ctx.pathToFileURL && proc.argv[1]
      ? handle._ctx.pathToFileURL(proc.argv[1]).href
      : "file://" + (proc.argv[1] || "");
    proc.pid = host.pid();
    proc.platform = osInfo.platform;
    proc.arch = osInfo.arch;
    loadEnv();
    const sz = host.ttySize();
    stdinStream.isTTY = host.isTty(0);
    stdoutStream.isTTY = host.isTty(1); stdoutStream.columns = sz.columns; stdoutStream.rows = sz.rows;
    stderrStream.isTTY = host.isTty(2); stderrStream.columns = sz.columns; stderrStream.rows = sz.rows;
    stdinStarted = false;
    stdinRefed = false;
    stdinStream._ended = false;
    proc.exitCode = undefined;
  }

  function getExitCode() { return proc.exitCode === undefined ? 0 : (proc.exitCode | 0); }

  const modules = {
    "node:buffer": { Buffer, default: { Buffer } },
    "node:events": Object.assign(EventEmitter, { EventEmitter, default: EventEmitter }),
    "node:process": Object.assign(proc, { default: proc }),
    "node:stream": { Stream, Readable, Writable, Duplex, Transform, PassThrough, default: { Stream, Readable, Writable, Duplex, Transform, PassThrough } },
    "node:timers": { setTimeout: _setTimeout, clearTimeout: _clearTimer, setInterval: _setInterval, clearInterval: _clearTimer, setImmediate: _setImmediate, clearImmediate: _clearTimer, promises: timersPromises, default: { setTimeout: _setTimeout, clearTimeout: _clearTimer, setInterval: _setInterval, clearInterval: _clearTimer, setImmediate: _setImmediate, clearImmediate: _clearTimer, promises: timersPromises } },
    "node:timers/promises": Object.assign({}, timersPromises, { default: timersPromises }),
  };

  if (typeof globalThis.Buffer === "undefined") globalThis.Buffer = Buffer;
  if (typeof globalThis.process === "undefined") globalThis.process = proc;
  globalThis.setTimeout = _setTimeout;
  globalThis.clearTimeout = _clearTimer;
  globalThis.setInterval = _setInterval;
  globalThis.clearInterval = _clearTimer;
  globalThis.setImmediate = _setImmediate;
  globalThis.clearImmediate = _clearTimer;
  if (typeof globalThis.queueMicrotask === "undefined") globalThis.queueMicrotask = (fn) => Promise.resolve().then(fn);
  globalThis.__ibex_main_url = "file://" + (proc.argv[1] || "");
  globalThis.__ibex_node_modules = modules;

  const handle = {
    onTimer, onStdinChunk, onStdinEof, onChildEvent, onSignal, onBeforeExit, onExit,
    refreshRuntime, getExitCode,
    _ctx: { Buffer, EventEmitter, Stream, Readable, Writable, proc, normEnc, getOsInfo: () => osInfo, activeChildren, modules },
  };
  globalThis.__ibex_cli_handle = handle;
  return handle;
}
