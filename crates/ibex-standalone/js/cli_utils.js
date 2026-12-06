// Pure-JS Tier 1 Node utility modules: util, assert, readline, querystring, perf_hooks,
// stream/web, stream/promises, string_decoder, tty, console, module (`LLP 0016`).

export function init(host, handle) {
  const { Buffer, EventEmitter, proc, normEnc, modules, pathDirname, pathResolve, fileURLToPath, readFileSync } = handle._ctx;

  // --- Deep strict equality (replaces JSON.stringify hack) ---
  function isDeepStrictEqual(a, b, seen) {
    if (Object.is(a, b)) return true;
    if (a === null || b === null || typeof a !== "object" || typeof b !== "object") return false;
    if (Object.getPrototypeOf(a) !== Object.getPrototypeOf(b)) return false;
    if (a instanceof Date) return Object.is(a.getTime(), b.getTime());
    if (a instanceof RegExp) return a.source === b.source && a.flags === b.flags;
    if (ArrayBuffer.isView(a) && ArrayBuffer.isView(b)) {
      if (a.byteLength !== b.byteLength) return false;
      const ua = new Uint8Array(a.buffer, a.byteOffset, a.byteLength);
      const ub = new Uint8Array(b.buffer, b.byteOffset, b.byteLength);
      for (let i = 0; i < ua.length; i++) if (ua[i] !== ub[i]) return false;
      return true;
    }
    if (!seen) seen = new Map();
    if (seen.get(a) === b) return true;
    seen.set(a, b);
    if (Array.isArray(a)) {
      if (a.length !== b.length) return false;
      for (let i = 0; i < a.length; i++) if (!isDeepStrictEqual(a[i], b[i], seen)) return false;
      return true;
    }
    if (a instanceof Map) {
      if (a.size !== b.size) return false;
      for (const [k, v] of a) if (!b.has(k) || !isDeepStrictEqual(v, b.get(k), seen)) return false;
      return true;
    }
    if (a instanceof Set) {
      if (a.size !== b.size) return false;
      for (const v of a) if (!b.has(v)) return false;
      return true;
    }
    const ka = Object.keys(a);
    const kb = Object.keys(b);
    if (ka.length !== kb.length) return false;
    for (let i = 0; i < ka.length; i++) {
      const k = ka[i];
      if (!Object.hasOwn(b, k) || !isDeepStrictEqual(a[k], b[k], seen)) return false;
    }
    return true;
  }

  // --- node:util ---
  function stripVTControlCharacters(str) {
    return String(str).replace(/\x1b\[[0-9;]*[a-zA-Z]/g, "");
  }
  function styleText(_fmt, str) { return String(str); }
  function utilFormat(f, ...args) {
    if (typeof f !== "string") return [f, ...args].map((x) => (typeof x === "string" ? x : String(x))).join(" ");
    let i = 0;
    let out = f.replace(/%[sdifjoO%]/g, (m) => {
      if (m === "%%") return "%";
      if (i >= args.length) return m;
      const v = args[i++];
      if (m === "%s") return String(v);
      if (m === "%d" || m === "%i" || m === "%f") return String(Number(v));
      if (m === "%j" || m === "%o" || m === "%O") { try { return JSON.stringify(v); } catch { return String(v); } }
      return String(v);
    });
    while (i < args.length) out += " " + String(args[i++]);
    return out;
  }
  function utilInspect(val) {
    if (typeof val === "string") return val;
    try { return JSON.stringify(val, null, 2); } catch { return String(val); }
  }
  function promisify(fn) {
    return function (...args) {
      return new Promise((resolve, reject) => {
        fn.call(this, ...args, (err, val) => (err ? reject(err) : resolve(val)));
      });
    };
  }
  function parseArgs(config = {}) {
    const args = Array.isArray(config.args) ? config.args.slice() : proc.argv.slice(2);
    const options = config.options || {};
    const strict = config.strict !== undefined ? !!config.strict : true;
    const allowPositionals = config.allowPositionals !== undefined ? !!config.allowPositionals : !strict;
    const allowNegative = !!config.allowNegative;
    const shortMap = Object.create(null);
    const values = Object.create(null);
    const positionals = [];
    for (const key of Object.keys(options)) {
      const def = options[key];
      if (def && def.short) shortMap[def.short] = key;
      if (def && Object.hasOwn(def, "default")) values[key] = def.default;
    }
    function recordVal(name, val) {
      const def = options[name];
      if (def && def.multiple) {
        if (!Array.isArray(values[name])) values[name] = [];
        values[name].push(val);
      } else values[name] = val;
    }
    for (let i = 0; i < args.length; i++) {
      const arg = args[i];
      if (arg === "--") { for (let j = i + 1; j < args.length; j++) positionals.push(args[j]); break; }
      if (arg.startsWith("--") && arg.length > 2) {
        const eq = arg.indexOf("=");
        let rawName = eq === -1 ? arg.slice(2) : arg.slice(2, eq);
        const inlineVal = eq === -1 ? undefined : arg.slice(eq + 1);
        let negated = false;
        if (allowNegative && rawName.startsWith("no-") && !Object.hasOwn(options, rawName) && Object.hasOwn(options, rawName.slice(3))) {
          rawName = rawName.slice(3);
          negated = true;
        }
        const def = options[rawName];
        if (!def) {
          if (strict) { const e = new TypeError(`Unknown option '--${rawName}'`); e.code = "ERR_PARSE_ARGS_UNKNOWN_OPTION"; throw e; }
          recordVal(rawName, inlineVal !== undefined ? inlineVal : true);
          continue;
        }
        if (def.type === "string") {
          const val = inlineVal !== undefined ? inlineVal : args[++i];
          if (val === undefined && strict) { const e = new TypeError(`Option '--${rawName}' argument missing`); e.code = "ERR_PARSE_ARGS_INVALID_OPTION_VALUE"; throw e; }
          recordVal(rawName, val);
        } else recordVal(rawName, !negated);
      } else if (arg.startsWith("-") && arg.length > 1) {
        for (let k = 1; k < arg.length; k++) {
          const ch = arg[k];
          const longName = shortMap[ch];
          if (!longName) {
            if (strict) { const e = new TypeError(`Unknown option '-${ch}'`); e.code = "ERR_PARSE_ARGS_UNKNOWN_OPTION"; throw e; }
            recordVal(ch, true);
            continue;
          }
          const def = options[longName];
          if (def.type === "string") {
            const rest = arg.slice(k + 1);
            const val = rest.length > 0 ? rest : args[++i];
            if (val === undefined && strict) { const e = new TypeError(`Option '-${ch}' argument missing`); e.code = "ERR_PARSE_ARGS_INVALID_OPTION_VALUE"; throw e; }
            recordVal(longName, val);
            break;
          } else recordVal(longName, true);
        }
      } else {
        if (!allowPositionals && strict) { const e = new TypeError(`Unexpected argument '${arg}'`); e.code = "ERR_PARSE_ARGS_UNEXPECTED_POSITIONAL"; throw e; }
        positionals.push(arg);
      }
    }
    return { values, positionals };
  }

  const utilMod = {
    format: utilFormat, inspect: utilInspect, promisify, deprecate: (fn) => fn,
    stripVTControlCharacters, styleText, parseArgs, isDeepStrictEqual,
    inherits(ctor, superCtor) { Object.setPrototypeOf(ctor.prototype, superCtor.prototype); },
    TextEncoder: globalThis.TextEncoder, TextDecoder: globalThis.TextDecoder,
    types: {
      isUint8Array: (x) => x instanceof Uint8Array,
      isDate: (x) => x instanceof Date,
      isRegExp: (x) => x instanceof RegExp,
      isPromise: (x) => x instanceof Promise,
      isArrayBuffer: (x) => x instanceof ArrayBuffer,
    },
  };

  // --- node:assert ---
  function assertFn(cond, msg) { if (!cond) throw new Error(msg || "Assertion failed"); }
  assertFn.ok = assertFn;
  assertFn.strictEqual = (a, b, m) => { if (!Object.is(a, b)) throw new Error(m || `Expected ${a} === ${b}`); };
  assertFn.notStrictEqual = (a, b, m) => { if (Object.is(a, b)) throw new Error(m || `Expected ${a} !== ${b}`); };
  assertFn.deepStrictEqual = (a, b, m) => { if (!isDeepStrictEqual(a, b)) throw new Error(m || "deepStrictEqual failed"); };
  assertFn.notDeepStrictEqual = (a, b, m) => { if (isDeepStrictEqual(a, b)) throw new Error(m || "notDeepStrictEqual failed"); };
  assertFn.throws = (fn, m) => { let threw = false; try { fn(); } catch { threw = true; } if (!threw) throw new Error(m || "Expected function to throw"); };
  assertFn.fail = (m) => { throw new Error(m || "Assertion failed"); };

  // --- node:readline & node:readline/promises (live line-by-line over streaming stdin/Readable) ---
  class Interface extends EventEmitter {
    constructor(opts) {
      super();
      this.input = opts.input || proc.stdin;
      this.output = opts.output || null;
      this._prompt = opts.prompt !== undefined ? String(opts.prompt) : "> ";
      this._buf = "";
      this._closed = false;
      this._questionQueue = [];
      this._onData = (chunk) => {
        if (this._closed) return;
        this._buf += typeof chunk === "string" ? chunk : Buffer.from(chunk).toString("utf8");
        let idx;
        while ((idx = this._buf.indexOf("\n")) !== -1) {
          let line = this._buf.slice(0, idx);
          if (line.endsWith("\r")) line = line.slice(0, -1);
          this._buf = this._buf.slice(idx + 1);
          this._deliverLine(line);
        }
      };
      this._onEnd = () => {
        if (this._closed) return;
        if (this._buf.length > 0) {
          const line = this._buf.endsWith("\r") ? this._buf.slice(0, -1) : this._buf;
          this._buf = "";
          this._deliverLine(line);
        }
        this.close();
      };
      this.input.on("data", this._onData);
      this.input.on("end", this._onEnd);
    }
    _deliverLine(line) {
      if (this._questionQueue.length > 0) {
        const cb = this._questionQueue.shift();
        cb(line);
      } else {
        this.emit("line", line);
      }
    }
    setPrompt(prompt) { this._prompt = String(prompt); }
    getPrompt() { return this._prompt; }
    prompt() {
      if (!this._closed && this.output && this._prompt) this.output.write(this._prompt);
    }
    write(data) {
      if (!this._closed && data) this._onData(String(data));
    }
    question(query, cb) {
      if (this.output && query) this.output.write(String(query));
      this._questionQueue.push(cb);
    }
    close() {
      if (this._closed) return;
      this._closed = true;
      this.input.off("data", this._onData);
      this.input.off("end", this._onEnd);
      if (typeof this.input.pause === "function") this.input.pause();
      this.emit("close");
    }
    [Symbol.asyncIterator]() {
      const lines = [];
      let closed = this._closed;
      let waiting = null;
      const wake = () => {
        if (!waiting) return;
        const w = waiting;
        waiting = null;
        if (lines.length > 0) w({ value: lines.shift(), done: false });
        else if (closed) w({ value: undefined, done: true });
      };
      this.on("line", (l) => { lines.push(l); wake(); });
      this.on("close", () => { closed = true; wake(); });
      return {
        next() {
          if (lines.length > 0) return Promise.resolve({ value: lines.shift(), done: false });
          if (closed) return Promise.resolve({ value: undefined, done: true });
          return new Promise((resolve) => { waiting = resolve; });
        },
      };
    }
  }
  function createInterface(opts) { return new Interface(opts || {}); }
  function createPromiseInterface(opts) {
    const rl = new Interface(opts || {});
    const origQ = rl.question.bind(rl);
    rl.question = (query) => new Promise((resolve) => origQ(query, resolve));
    return rl;
  }

  // --- node:querystring ---
  const qsMod = {
    parse(str, sep = "&", eq = "=") {
      const out = Object.create(null);
      if (!str || typeof str !== "string") return out;
      for (const part of str.split(sep)) {
        if (!part) continue;
        const idx = part.indexOf(eq);
        const k = decodeURIComponent((idx === -1 ? part : part.slice(0, idx)).replace(/\+/g, " "));
        const v = idx === -1 ? "" : decodeURIComponent(part.slice(idx + eq.length).replace(/\+/g, " "));
        if (Object.hasOwn(out, k)) {
          if (Array.isArray(out[k])) out[k].push(v);
          else out[k] = [out[k], v];
        } else out[k] = v;
      }
      return out;
    },
    stringify(obj, sep = "&", eq = "=") {
      if (!obj || typeof obj !== "object") return "";
      const parts = [];
      for (const k of Object.keys(obj)) {
        const v = obj[k];
        if (Array.isArray(v)) {
          for (const item of v) parts.push(encodeURIComponent(k) + eq + encodeURIComponent(String(item)));
        } else if (v !== undefined) {
          parts.push(encodeURIComponent(k) + eq + encodeURIComponent(String(v)));
        }
      }
      return parts.join(sep);
    },
    escape: encodeURIComponent,
    unescape: (s) => decodeURIComponent(String(s).replace(/\+/g, " ")),
  };
  qsMod.decode = qsMod.parse;
  qsMod.encode = qsMod.stringify;

  // --- node:stream/promises & node:stream/web ---
  async function pipeline(...streams) {
    for (let i = 0; i < streams.length - 1; i++) streams[i].pipe(streams[i + 1]);
    const last = streams[streams.length - 1];
    return new Promise((resolve, reject) => {
      for (const s of streams) s.once("error", reject);
      last.once("finish", () => resolve());
      last.once("end", () => resolve());
      last.once("close", () => resolve());
    });
  }
  const streamWeb = {
    ReadableStream: globalThis.ReadableStream,
    WritableStream: globalThis.WritableStream,
    TransformStream: globalThis.TransformStream,
    ByteLengthQueuingStrategy: globalThis.ByteLengthQueuingStrategy,
    CountQueuingStrategy: globalThis.CountQueuingStrategy,
  };

  class StringDecoder {
    constructor(enc = "utf8") { this.encoding = normEnc(enc); }
    write(buf) { return Buffer.from(buf).toString(this.encoding); }
    end(buf) { return buf ? this.write(buf) : ""; }
  }

  const ttyMod = { isatty: (fd) => host.isTty(fd | 0) };
  const perfHooks = { performance: globalThis.performance, Performance: globalThis.Performance };

  modules["node:util"] = Object.assign({}, utilMod, { default: utilMod });
  modules["node:assert"] = Object.assign(assertFn, { default: assertFn, strict: assertFn });
  modules["node:assert/strict"] = Object.assign(assertFn, { default: assertFn });
  function emitKeypressEvents(stream) {
    if (!stream || stream._keypressAttached) return;
    stream._keypressAttached = true;
    stream.on("data", (chunk) => {
      const s = typeof chunk === "string" ? chunk : Buffer.from(chunk).toString("utf8");
      for (let i = 0; i < s.length; i++) {
        const ch = s[i];
        if (ch === "\x1b" && s[i + 1] === "[" && i + 2 < s.length) {
          const code = s[i + 2];
          const names = { A: "up", B: "down", C: "right", D: "left", H: "home", F: "end" };
          stream.emit("keypress", undefined, { sequence: s.slice(i, i + 3), name: names[code] || "escape", ctrl: false, meta: false, shift: false });
          i += 2;
        } else if (ch === "\r" || ch === "\n") {
          stream.emit("keypress", ch, { sequence: ch, name: ch === "\r" ? "return" : "enter", ctrl: false, meta: false, shift: false });
        } else if (ch === "\x7f" || ch === "\b") {
          stream.emit("keypress", ch, { sequence: ch, name: "backspace", ctrl: false, meta: false, shift: false });
        } else if (ch === "\t") {
          stream.emit("keypress", ch, { sequence: ch, name: "tab", ctrl: false, meta: false, shift: false });
        } else if (ch.charCodeAt(0) < 32) {
          const name = String.fromCharCode(ch.charCodeAt(0) + 96);
          stream.emit("keypress", ch, { sequence: ch, name, ctrl: true, meta: false, shift: false });
        } else {
          stream.emit("keypress", ch, { sequence: ch, name: ch.toLowerCase(), ctrl: false, meta: false, shift: ch !== ch.toLowerCase() });
        }
      }
    });
  }

  modules["node:readline"] = { Interface, createInterface, emitKeypressEvents, default: { Interface, createInterface, emitKeypressEvents } };
  modules["node:readline/promises"] = { Interface, createInterface: createPromiseInterface, emitKeypressEvents, default: { Interface, createInterface: createPromiseInterface, emitKeypressEvents } };
  modules["node:querystring"] = Object.assign({}, qsMod, { default: qsMod });
  modules["node:perf_hooks"] = Object.assign({}, perfHooks, { default: perfHooks });
  modules["node:stream/web"] = Object.assign({}, streamWeb, { default: streamWeb });
  modules["node:stream/promises"] = { pipeline, default: { pipeline } };
  modules["node:string_decoder"] = { StringDecoder, default: { StringDecoder } };
  modules["node:tty"] = Object.assign({}, ttyMod, { default: ttyMod });
  modules["node:console"] = Object.assign({}, globalThis.console, { default: globalThis.console });

  function createRequire(baseUrl) {
    const baseDir = baseUrl ? pathDirname(fileURLToPath(baseUrl)) : host.cwd();
    function req(spec) {
      const key = spec.startsWith("node:") ? spec : "node:" + spec;
      if (Object.hasOwn(modules, key)) return modules[key];
      if (spec.endsWith(".json")) {
        return JSON.parse(readFileSync(pathResolve(baseDir, spec), "utf8"));
      }
      throw new Error(`Unsupported dynamic require(${JSON.stringify(spec)}) in ibex-standalone`);
    }
    if (globalThis.__ibex_snapshotting) {
      req.main = null;
      req.module = { id: ".", filename: "" };
    } else {
      const mod = { id: ".", filename: proc.argv[1] || "" };
      req.main = mod;
      req.module = mod;
    }
    return req;
  }
  const moduleMod = {
    createRequire,
    get builtinModules() { return Object.keys(modules).map((k) => k.slice(5)); },
  };
  modules["node:module"] = Object.assign({}, moduleMod, { default: moduleMod });
}
