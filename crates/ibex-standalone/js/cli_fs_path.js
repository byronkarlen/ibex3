// Tier 1 FS, Path, OS, URL, and real async child_process shims (`LLP 0019`).

export function init(host, handle) {
  const { Buffer, EventEmitter, Readable, Writable, normEnc, activeChildren, modules, getOsInfo } = handle._ctx;

  // --- node:path (POSIX) ---
  function normalizeArray(parts, allowAboveRoot) {
    const res = [];
    for (let i = 0; i < parts.length; i++) {
      const p = parts[i];
      if (!p || p === ".") continue;
      if (p === "..") {
        if (res.length > 0 && res[res.length - 1] !== "..") res.pop();
        else if (allowAboveRoot) res.push("..");
      } else res.push(p);
    }
    return res;
  }

  function pathNormalize(p) {
    const s = String(p);
    if (s.length === 0) return ".";
    const isAbs = s.startsWith("/");
    const trailingSlash = s.endsWith("/");
    let out = normalizeArray(s.split("/"), !isAbs).join("/");
    if (!out && !isAbs) out = ".";
    if (out && trailingSlash && out !== "/") out += "/";
    return (isAbs ? "/" : "") + out;
  }

  function pathJoin(...args) {
    const parts = [];
    for (let i = 0; i < args.length; i++) {
      const a = args[i];
      if (typeof a !== "string") throw new TypeError("Path must be a string");
      if (a.length > 0) parts.push(a);
    }
    return parts.length === 0 ? "." : pathNormalize(parts.join("/"));
  }

  function pathResolve(...args) {
    let resolved = "";
    let isAbs = false;
    for (let i = args.length - 1; i >= -1 && !isAbs; i--) {
      const p = i >= 0 ? args[i] : host.cwd();
      if (typeof p !== "string") throw new TypeError("Path must be a string");
      if (!p) continue;
      resolved = p + "/" + resolved;
      isAbs = p.startsWith("/");
    }
    const norm = normalizeArray(resolved.split("/"), !isAbs).join("/");
    return (isAbs ? "/" : "") + norm || (isAbs ? "/" : ".");
  }

  function pathIsAbsolute(p) { return String(p).startsWith("/"); }
  function pathDirname(p) {
    const s = String(p);
    if (s.length === 0) return ".";
    let end = s.length;
    while (end > 1 && s.charCodeAt(end - 1) === 47) end--;
    const idx = s.lastIndexOf("/", end - 1);
    if (idx === -1) return ".";
    if (idx === 0) return "/";
    return s.slice(0, idx);
  }
  function pathBasename(p, ext) {
    const s = String(p);
    let end = s.length;
    while (end > 0 && s.charCodeAt(end - 1) === 47) end--;
    const start = s.lastIndexOf("/", end - 1) + 1;
    let base = s.slice(start, end);
    if (ext && base.endsWith(ext) && base.length >= ext.length) base = base.slice(0, base.length - ext.length);
    return base;
  }
  function pathExtname(p) {
    const base = pathBasename(p);
    const idx = base.lastIndexOf(".");
    return idx <= 0 ? "" : base.slice(idx);
  }
  function pathRelative(from, to) {
    const a = pathResolve(from).split("/").filter(Boolean);
    const b = pathResolve(to).split("/").filter(Boolean);
    let i = 0;
    while (i < a.length && i < b.length && a[i] === b[i]) i++;
    return new Array(a.length - i).fill("..").concat(b.slice(i)).join("/");
  }
  function pathParse(p) {
    const s = String(p);
    const root = s.startsWith("/") ? "/" : "";
    const dir = pathDirname(s);
    const base = pathBasename(s);
    const ext = pathExtname(s);
    const name = ext ? base.slice(0, base.length - ext.length) : base;
    return { root, dir: dir === "." && !s.includes("/") ? "" : dir, base, ext, name };
  }
  function pathFormat(obj) {
    const dir = obj.dir || obj.root || "";
    const base = obj.base || ((obj.name || "") + (obj.ext || ""));
    if (!dir) return base;
    return dir === obj.root ? dir + base : dir + "/" + base;
  }

  const pathMod = {
    sep: "/", delimiter: ":",
    normalize: pathNormalize, join: pathJoin, resolve: pathResolve, isAbsolute: pathIsAbsolute,
    dirname: pathDirname, basename: pathBasename, extname: pathExtname, relative: pathRelative,
    parse: pathParse, format: pathFormat,
  };
  pathMod.posix = pathMod;

  // --- node:os (reads live refreshed osInfo — safe across IBS0 snapshots!) ---
  const osMod = {
    get EOL() { return getOsInfo().eol; },
    platform: () => getOsInfo().platform,
    arch: () => getOsInfo().arch,
    homedir: () => getOsInfo().homedir,
    tmpdir: () => getOsInfo().tmpdir,
    hostname: () => getOsInfo().hostname,
    type: () => {
      const p = getOsInfo().platform;
      return p === "darwin" ? "Darwin" : p === "win32" ? "Windows_NT" : "Linux";
    },
    cpus: () => [{ model: "cpu", speed: 0, times: { user: 0, nice: 0, sys: 0, idle: 0, irq: 0 } }],
  };

  // --- node:url ---
  function encodeFilePathSegment(seg) {
    return encodeURI(seg)
      .replace(/#/g, "%23")
      .replace(/\?/g, "%3F")
      .replace(/~/g, "%7E");
  }
  function fileURLToPath(u) {
    const url = u instanceof URL ? u : new URL(String(u));
    if (url.protocol !== "file:") {
      const e = new TypeError("The URL must be of scheme file");
      e.code = "ERR_INVALID_URL_SCHEME";
      throw e;
    }
    if (url.hostname && url.hostname !== "localhost") {
      const e = new TypeError('File URL host must be "localhost" or empty');
      e.code = "ERR_INVALID_FILE_URL_HOST";
      throw e;
    }
    if (/%2f/i.test(url.pathname)) {
      const e = new TypeError("File URL path must not include encoded / characters");
      e.code = "ERR_INVALID_FILE_URL_PATH";
      throw e;
    }
    return decodeURIComponent(url.pathname);
  }
  function pathToFileURL(p) {
    const raw = String(p);
    let resolved = pathResolve(raw);
    if (raw.endsWith("/") && resolved !== "/") resolved += "/";
    const encoded = resolved.split("/").map(encodeFilePathSegment).join("/");
    return new URL("file://" + encoded);
  }
  const urlMod = { URL: globalThis.URL, URLSearchParams: globalThis.URLSearchParams, fileURLToPath, pathToFileURL };

  // --- node:fs ---
  function parseEncodingOpt(opts) {
    if (typeof opts === "string") return opts;
    if (opts && typeof opts === "object" && opts.encoding) return opts.encoding;
    return null;
  }
  function toPathStr(p) {
    return String(p instanceof URL ? fileURLToPath(p) : p);
  }
  function makeStatObj(raw) {
    return {
      size: raw.size,
      mode: raw.mode,
      mtimeMs: raw.mtimeMs,
      mtime: new Date(raw.mtimeMs),
      isFile: () => !!raw.isFile,
      isDirectory: () => !!raw.isDirectory,
      isSymbolicLink: () => !!raw.isSymlink,
      isBlockDevice: () => false,
      isCharacterDevice: () => false,
      isFIFO: () => false,
      isSocket: () => false,
    };
  }
  function makeDirent(raw) {
    return {
      name: raw.name,
      parentPath: raw.parentPath,
      path: raw.parentPath,
      isFile: () => !!raw.isFile,
      isDirectory: () => !!raw.isDirectory,
      isSymbolicLink: () => !!raw.isSymlink,
      isBlockDevice: () => false,
      isCharacterDevice: () => false,
      isFIFO: () => false,
      isSocket: () => false,
    };
  }

  function readFileSync(pathOrFd, opts) {
    const enc = parseEncodingOpt(opts);
    if (pathOrFd !== 0 && enc && normEnc(enc) === "utf8") {
      return host.fsReadFileUtf8(toPathStr(pathOrFd));
    }
    const raw = pathOrFd === 0 ? host.readStdinAll() : host.fsReadFile(toPathStr(pathOrFd));
    const buf = new Buffer(raw.buffer, raw.byteOffset, raw.byteLength);
    return enc ? buf.toString(enc) : buf;
  }
  function writeFileSync(path, data, opts) {
    const enc = parseEncodingOpt(opts);
    if (typeof data === "string" && (!enc || normEnc(enc) === "utf8")) {
      host.fsWriteFile(toPathStr(path), data);
      return;
    }
    const bytes = typeof data === "string" ? Buffer.from(data, enc || "utf8") : Buffer.from(data);
    host.fsWriteFile(toPathStr(path), bytes);
  }
  function appendFileSync(path, data, opts) {
    const enc = parseEncodingOpt(opts);
    if (typeof data === "string" && (!enc || normEnc(enc) === "utf8")) {
      host.fsAppendFile(toPathStr(path), data);
      return;
    }
    const bytes = typeof data === "string" ? Buffer.from(data, enc || "utf8") : Buffer.from(data);
    host.fsAppendFile(toPathStr(path), bytes);
  }
  function existsSync(path) { return host.fsExists(toPathStr(path)); }
  function statSync(path) { return makeStatObj(host.fsStat(toPathStr(path), false)); }
  function lstatSync(path) { return makeStatObj(host.fsStat(toPathStr(path), true)); }
  function readdirSync(path, opts) {
    const withTypes = !!(opts && typeof opts === "object" && opts.withFileTypes);
    const recursive = !!(opts && typeof opts === "object" && opts.recursive);
    const entries = host.fsReaddir(toPathStr(path), withTypes, recursive);
    return withTypes ? entries.map(makeDirent) : entries;
  }
  function mkdirSync(path, opts) {
    host.fsMkdir(toPathStr(path), !!(opts && typeof opts === "object" && opts.recursive));
  }
  function mkdtempSync(prefix) { return host.fsMkdtemp(String(prefix)); }
  function rmSync(path, opts) {
    host.fsRm(toPathStr(path), !!(opts && opts.recursive), !!(opts && opts.force));
  }
  function unlinkSync(path) { rmSync(path, { recursive: false, force: false }); }
  function realpathSync(path) { return host.fsRealpath(toPathStr(path)); }
  function renameSync(oldPath, newPath) { host.fsRename(toPathStr(oldPath), toPathStr(newPath)); }
  function copyFileSync(src, dest) { host.fsCopyFile(toPathStr(src), toPathStr(dest)); }
  function accessSync(path) { host.fsAccess(toPathStr(path)); }
  function chmodSync(path, mode) { host.fsChmod(toPathStr(path), Number(mode) | 0); }
  function symlinkSync(target, path) { host.fsSymlink(toPathStr(target), toPathStr(path)); }
  function readlinkSync(path) { return host.fsReadlink(toPathStr(path)); }
  function openSync(path, flags = "r") { return host.fsOpen(toPathStr(path), String(flags)); }
  function readSync(fd, buffer, offset = 0, length = buffer.byteLength - offset, position = null) {
    const reqLen = Number(length);
    const raw = host.fsReadFd(fd | 0, reqLen, position == null ? undefined : Number(position));
    const n = Math.min(raw.byteLength, reqLen, buffer.byteLength - offset);
    if (n > 0) buffer.set(raw.subarray(0, n), offset | 0);
    return n;
  }
  function writeSync(fd, data, offsetOrPos, length, position) {
    if (typeof data === "string") {
      const bytes = Buffer.from(data, typeof length === "string" ? length : "utf8");
      const pos = typeof offsetOrPos === "number" ? offsetOrPos : undefined;
      return host.fsWriteFd(fd | 0, bytes, pos);
    }
    const off = typeof offsetOrPos === "number" ? offsetOrPos : 0;
    const len = typeof length === "number" ? length : data.byteLength - off;
    const pos = typeof position === "number" ? position : undefined;
    const view = new Uint8Array(data.buffer, data.byteOffset + off, len);
    return host.fsWriteFd(fd | 0, view, pos);
  }
  function closeSync(fd) { host.fsCloseFd(fd | 0); }
  function fstatSync(fd) { return makeStatObj(host.fsFstat(fd | 0)); }

  function createReadStream(path, opts) {
    const s = new Readable();
    const enc = parseEncodingOpt(opts);
    if (enc) s.setEncoding(enc);
    const chunkSize = (opts && opts.highWaterMark) || 65536;
    Promise.resolve().then(() => {
      try {
        const raw = host.fsReadFile(toPathStr(path));
        const full = new Buffer(raw.buffer, raw.byteOffset, raw.byteLength);
        for (let off = 0; off < full.length; off += chunkSize) {
          const slice = full.slice(off, Math.min(off + chunkSize, full.length));
          s.emit("data", s._encoding ? slice.toString(s._encoding) : slice);
        }
        s._ended = true;
        s.emit("end");
        s.emit("close");
      } catch (e) {
        s.emit("error", e);
      }
    });
    return s;
  }

  function createWriteStream(path, opts) {
    const p = toPathStr(path);
    const chunks = [];
    const w = new Writable();
    w.write = function (chunk, enc, cb) {
      chunks.push(typeof chunk === "string" ? Buffer.from(chunk, typeof enc === "string" ? enc : "utf8") : Buffer.from(chunk));
      const fn = typeof enc === "function" ? enc : cb;
      if (typeof fn === "function") fn();
      return true;
    };
    w.end = function (chunk, enc, cb) {
      if (chunk !== undefined && typeof chunk !== "function") w.write(chunk, enc);
      try {
        const buf = Buffer.concat(chunks);
        if (opts && opts.flags === "a") host.fsAppendFile(p, buf);
        else host.fsWriteFile(p, buf);
        w.emit("finish");
        w.emit("close");
      } catch (e) {
        w.emit("error", e);
      }
      const fn = typeof chunk === "function" ? chunk : typeof enc === "function" ? enc : cb;
      if (typeof fn === "function") fn();
      return w;
    };
    return w;
  }

  function asyncify(fn) {
    return (...args) => new Promise((resolve, reject) => {
      try { resolve(fn(...args)); } catch (e) { reject(e); }
    });
  }

  const fsPromises = {
    readFile: asyncify(readFileSync),
    writeFile: asyncify(writeFileSync),
    appendFile: asyncify(appendFileSync),
    stat: asyncify(statSync),
    lstat: asyncify(lstatSync),
    readdir: asyncify(readdirSync),
    mkdir: asyncify(mkdirSync),
    mkdtemp: asyncify(mkdtempSync),
    rm: asyncify(rmSync),
    unlink: asyncify(unlinkSync),
    realpath: asyncify(realpathSync),
    rename: asyncify(renameSync),
    copyFile: asyncify(copyFileSync),
    access: asyncify(accessSync),
    chmod: asyncify(chmodSync),
    symlink: asyncify(symlinkSync),
    readlink: asyncify(readlinkSync),
  };

  const fsMod = {
    constants: { F_OK: 0, R_OK: 4, W_OK: 2, X_OK: 1 },
    readFileSync, writeFileSync, appendFileSync, existsSync, statSync, lstatSync,
    readdirSync, mkdirSync, mkdtempSync, rmSync, unlinkSync, realpathSync,
    renameSync, copyFileSync, accessSync, chmodSync, symlinkSync, readlinkSync,
    openSync, readSync, writeSync, closeSync, fstatSync,
    createReadStream, createWriteStream,
    promises: fsPromises,
  };

  // --- node:child_process (real async spawn + improved spawnSync) ---
  function packEnvPairs(envObj) {
    if (!envObj || typeof envObj !== "object") return null;
    const out = [];
    for (const k of Object.keys(envObj)) {
      if (envObj[k] !== undefined) { out.push(k); out.push(String(envObj[k])); }
    }
    return out;
  }

  function spawnSync(cmd, args = [], opts = {}) {
    const argv = Array.isArray(args) ? args.map(String) : [];
    const cwd = opts && opts.cwd ? String(opts.cwd) : "";
    const inherit = opts && opts.stdio === "inherit";
    const input = opts && opts.input !== undefined
      ? (typeof opts.input === "string" ? Buffer.from(opts.input, "utf8") : Buffer.from(opts.input))
      : null;
    const envPairs = opts && opts.env ? packEnvPairs(opts.env) : null;
    const res = host.spawnSync(String(cmd), argv, cwd, inherit, input, envPairs);
    const enc = parseEncodingOpt(opts);
    const outBuf = new Buffer(res.stdout.buffer, res.stdout.byteOffset, res.stdout.byteLength);
    const errBuf = new Buffer(res.stderr.buffer, res.stderr.byteOffset, res.stderr.byteLength);
    return {
      pid: res.pid || 0,
      status: res.status,
      signal: null,
      stdout: enc ? outBuf.toString(enc) : outBuf,
      stderr: enc ? errBuf.toString(enc) : errBuf,
      output: [null, enc ? outBuf.toString(enc) : outBuf, enc ? errBuf.toString(enc) : errBuf],
      error: res.error ? new Error(res.error) : undefined,
    };
  }

  function execFileSync(cmd, args = [], opts = {}) {
    const res = spawnSync(cmd, args, opts);
    if (res.error) throw res.error;
    if (res.status !== 0) {
      const e = new Error(`Command failed: ${cmd} (exit ${res.status})`);
      e.status = res.status; e.stdout = res.stdout; e.stderr = res.stderr;
      throw e;
    }
    return res.stdout;
  }

  function spawn(cmd, args = [], opts = {}) {
    const argv = Array.isArray(args) ? args.map(String) : [];
    const cwd = opts && opts.cwd ? String(opts.cwd) : "";
    const inherit = opts && opts.stdio === "inherit";
    const envPairs = opts && opts.env ? packEnvPairs(opts.env) : null;
    const started = host.spawnAsync(String(cmd), argv, cwd, inherit, envPairs);
    const ch = new EventEmitter();
    ch.pid = started.pid;
    ch.exitCode = null;
    ch.stdout = new Readable();
    ch.stderr = new Readable();
    ch.stdin = new Writable();
    ch.stdin.write = function (chunk, enc, cb) {
      const bytes = typeof chunk === "string" ? Buffer.from(chunk, typeof enc === "string" ? enc : "utf8") : Buffer.from(chunk);
      host.childStdinWrite(started.id, bytes);
      const fn = typeof enc === "function" ? enc : cb;
      if (typeof fn === "function") fn();
      return true;
    };
    ch.stdin.end = function (chunk, enc, cb) {
      if (chunk !== undefined && typeof chunk !== "function") ch.stdin.write(chunk, enc);
      host.childStdinEnd(started.id);
      ch.stdin.emit("finish");
      const fn = typeof chunk === "function" ? chunk : typeof enc === "function" ? enc : cb;
      if (typeof fn === "function") fn();
      return ch.stdin;
    };
    ch.kill = (sig) => host.childKill(started.id, sig ? String(sig) : "SIGTERM");
    activeChildren.set(started.id, ch);
    return ch;
  }

  const childProcessMod = { spawnSync, execFileSync, spawn };

  modules["node:path"] = Object.assign({}, pathMod, { default: pathMod });
  modules["node:path/posix"] = Object.assign({}, pathMod, { default: pathMod });
  modules["node:os"] = Object.assign({}, osMod, { default: osMod });
  modules["node:url"] = Object.assign({}, urlMod, { default: urlMod });
  modules["node:fs"] = Object.assign({}, fsMod, { default: fsMod });
  modules["node:fs/promises"] = Object.assign({}, fsPromises, { default: fsPromises });
  modules["node:child_process"] = Object.assign({}, childProcessMod, { default: childProcessMod });

  handle._ctx.pathDirname = pathDirname;
  handle._ctx.pathResolve = pathResolve;
  handle._ctx.fileURLToPath = fileURLToPath;
  handle._ctx.pathToFileURL = pathToFileURL;
  handle._ctx.readFileSync = readFileSync;
  if (handle._ctx.proc.argv[1]) {
    globalThis.__ibex_main_url = pathToFileURL(handle._ctx.proc.argv[1]).href;
  }
}
