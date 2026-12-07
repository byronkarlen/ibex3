// WHATWG Streams Standard (`ReadableStream`, `WritableStream`, `TransformStream`,
// default & BYOB readers, byte streams, queuing strategies).
//
// Compiled ahead of time into `.ibc` by `build.rs` (zero runtime compilation).
// @ref LLP 0010#layer-2-spec-closed-modular-opt-in-web-core-cratesibex-web-core — Tier 2 WHATWG Streams

export function init(bridge) {
  void bridge;
  const INTERNAL = Object.create(null);
  const CLOSE_SENTINEL = Object.create(null);

  // ---- Shared utilities ----
  function deferred() {
    let res, rej;
    const d = { promise: null, settled: false, resolve(v) { if (!d.settled) { d.settled = true; res(v); } }, reject(e) { if (!d.settled) { d.settled = true; rej(e); } } };
    d.promise = new Promise((r, j) => { res = r; rej = j; });
    return d;
  }
  const markHandled = (p) => { p.catch(() => {}); return p; };
  const settledReject = (e) => ({ promise: markHandled(Promise.reject(e)), resolve() {}, reject() {}, settled: true });
  const dictArg = (v, name) => {
    if (v === undefined || v === null) return {};
    if (typeof v !== "object" && typeof v !== "function") throw new TypeError(`${name} must be an object`);
    return v;
  };
  const objectArg = (v, name) => (v === undefined ? {} : (v === null || (typeof v !== "object" && typeof v !== "function")) ? (() => { throw new TypeError(`${name} must be an object`); })() : v);
  const getMethod = (obj, key) => {
    const fn = obj[key];
    if (fn === undefined || fn === null) return undefined;
    if (typeof fn !== "function") throw new TypeError(`'${key}' is not callable`);
    return fn;
  };
  const promiseCall = (fn, thisArg, args) => { try { return Promise.resolve(fn.apply(thisArg, args)); } catch (e) { return Promise.reject(e); } };
  const extractHWM = (strategy, defHWM) => {
    if (strategy.highWaterMark === undefined) return defHWM;
    const hwm = Number(strategy.highWaterMark);
    if (Number.isNaN(hwm) || hwm < 0) throw new RangeError("highWaterMark must be a non-negative number");
    return hwm;
  };
  const extractSizeAlgo = (strategy) => {
    const size = strategy.size;
    if (size === undefined) return () => 1;
    if (typeof size !== "function") throw new TypeError("strategy.size must be a function");
    return (chunk) => size(chunk);
  };
  const qLen = (c) => c.queue.length - c.queueHead;
  const qPeek = (c) => c.queue[c.queueHead];
  const qPop = (c) => {
    const v = c.queue[c.queueHead];
    c.queue[c.queueHead++] = undefined;
    if (c.queueHead === c.queue.length) { c.queue.length = 0; c.queueHead = 0; }
    else if (c.queueHead >= 64 && c.queueHead * 2 >= c.queue.length) { c.queue = c.queue.slice(c.queueHead); c.queueHead = 0; }
    return v;
  };
  const qUnshift = (c, v) => { if (c.queueHead > 0) c.queue[--c.queueHead] = v; else c.queue.unshift(v); };
  const enqueueWithSize = (c, value, size) => {
    const s = Number(size);
    if (!Number.isFinite(s) || s < 0) throw new RangeError("Chunk size must be a finite non-negative number");
    c.queue.push({ value, size: s }); c.queueTotalSize += s;
  };
  const dequeueValue = (c) => { const p = qPop(c); c.queueTotalSize = Math.max(0, c.queueTotalSize - p.size); return p.value; };
  const resetQueue = (c) => { c.queue = []; c.queueHead = 0; c.queueTotalSize = 0; };
  const viewElemSize = (v) => (typeof v.BYTES_PER_ELEMENT === "number" ? v.BYTES_PER_ELEMENT : 1);
  const viewCtor = (v) => (v instanceof DataView ? DataView : v.constructor);
  const makeView = (ctor, buf, off, len, elemSize) => (ctor === DataView ? new DataView(buf, off, len) : new ctor(buf, off, len / elemSize));
  const readStrategyHwm = (init, name) => {
    if (init === null || init === undefined || typeof init !== "object" || init.highWaterMark === undefined) throw new TypeError(`${name} requires an options object with highWaterMark`);
    return Number(init.highWaterMark);
  };

  // ---- Queuing strategies ----
  class ByteLengthQueuingStrategy {
    #hwm;
    constructor(init) { this.#hwm = readStrategyHwm(init, "ByteLengthQueuingStrategy"); }
    get highWaterMark() { return this.#hwm; }
    size(chunk) { return chunk.byteLength; }
    get [Symbol.toStringTag]() { return "ByteLengthQueuingStrategy"; }
  }
  class CountQueuingStrategy {
    #hwm;
    constructor(init) { this.#hwm = readStrategyHwm(init, "CountQueuingStrategy"); }
    get highWaterMark() { return this.#hwm; }
    size() { return 1; }
    get [Symbol.toStringTag]() { return "CountQueuingStrategy"; }
  }

  let getRS, getWS, byobInvalidate, enqueueOwnedByteChunk;

  // ---- ReadableStream core & controllers ----
  const rsHasDefault = (rs) => rs.reader !== null && rs.reader.kind === "default";
  const rsHasByob = (rs) => rs.reader !== null && rs.reader.kind === "byob";
  const rsFulfillRead = (rs, chunk, done) => {
    const req = rs.reader.readRequests.shift();
    if (done) req.closeSteps(); else req.chunkSteps(chunk);
  };
  function rsClose(rs) {
    if (rs.state !== "readable") return;
    rs.state = "closed";
    const r = rs.reader;
    if (r === null) return;
    r.closed.resolve(undefined);
    if (r.kind === "default") {
      const reqs = r.readRequests; r.readRequests = [];
      for (let i = 0; i < reqs.length; i++) reqs[i].closeSteps();
    } else {
      const ctrl = rs.controller, reqs = r.readIntoRequests, descs = ctrl.pendingPullIntos;
      r.readIntoRequests = []; ctrl.pendingPullIntos = []; invalidateByob(ctrl);
      for (let i = 0; i < reqs.length; i++) {
        const d = descs[i];
        reqs[i].closeSteps(d ? makeView(d.viewCtor, d.buffer, d.byteOffset, d.bytesFilled, d.elementSize) : undefined);
      }
    }
  }
  function rsError(rs, e) {
    if (rs.state !== "readable") return;
    rs.state = "errored"; rs.storedError = e;
    const r = rs.reader;
    if (r === null) return;
    r.closed.reject(e); markHandled(r.closed.promise);
    const reqs = r.kind === "default" ? r.readRequests : r.readIntoRequests;
    if (r.kind === "default") r.readRequests = []; else r.readIntoRequests = [];
    for (let i = 0; i < reqs.length; i++) reqs[i].errorSteps(e);
  }
  function rsCancel(rs, reason) {
    rs.disturbed = true;
    if (rs.state === "closed") return Promise.resolve(undefined);
    if (rs.state === "errored") return Promise.reject(rs.storedError);
    rsClose(rs);
    const p = rs.isByteStream ? byteCancelSteps(rs.controller, reason) : defaultCancelSteps(rs.controller, reason);
    return p.then(() => undefined);
  }
  function rsReaderInit(reader, rs) {
    reader.stream = rs; rs.reader = reader; reader.closed = deferred();
    if (rs.state === "closed") reader.closed.resolve(undefined);
    else if (rs.state === "errored") { reader.closed.reject(rs.storedError); markHandled(reader.closed.promise); }
  }
  function rsReaderRelease(r) {
    const rs = r.stream;
    if (rs === null) return;
    const err = new TypeError("Reader lock was released");
    if (rs.state === "readable") { r.closed.reject(err); markHandled(r.closed.promise); }
    else r.closed = settledReject(err);
    const isDef = r.kind === "default", reqs = isDef ? r.readRequests : r.readIntoRequests;
    if (isDef) r.readRequests = [];
    else {
      r.readIntoRequests = [];
      if (rs.isByteStream) { rs.controller.pendingPullIntos = []; invalidateByob(rs.controller); }
    }
    for (let i = 0; i < reqs.length; i++) reqs[i].errorSteps(err);
    rs.reader = null; r.stream = null;
  }
  const ctrlDesiredSize = (c) => {
    const st = c.stream.state;
    return st === "errored" ? null : st === "closed" ? 0 : c.strategyHWM - c.queueTotalSize;
  };
  function ctrlCallPull(c, shouldPull, onErr) {
    if (!shouldPull(c)) return;
    if (c.pulling) { c.pullAgain = true; return; }
    c.pulling = true;
    c.pullAlgorithm().then(() => {
      c.pulling = false;
      if (c.pullAgain) { c.pullAgain = false; ctrlCallPull(c, shouldPull, onErr); }
    }, (e) => onErr(c, e));
  }
  const ctrlClearAlgos = (c) => { c.pullAlgorithm = undefined; c.cancelAlgorithm = undefined; c.strategySizeAlgo = undefined; };

  // Default controller
  const defaultShouldPull = (c) =>
    c.stream.state === "readable" && !c.closeRequested && c.started &&
    ((rsHasDefault(c.stream) && c.stream.reader.readRequests.length > 0) || ctrlDesiredSize(c) > 0);
  const defaultPull = (c) => ctrlCallPull(c, defaultShouldPull, defaultError);
  function defaultClose(c) {
    if (c.closeRequested || c.stream.state !== "readable") throw new TypeError("Cannot close stream");
    c.closeRequested = true;
    if (qLen(c) === 0) { ctrlClearAlgos(c); rsClose(c.stream); }
  }
  function defaultEnqueue(c, chunk) {
    if (c.closeRequested || c.stream.state !== "readable") throw new TypeError("Cannot enqueue into stream");
    const rs = c.stream;
    if (rsHasDefault(rs) && rs.reader.readRequests.length > 0) rsFulfillRead(rs, chunk, false);
    else {
      try { enqueueWithSize(c, chunk, c.strategySizeAlgo(chunk)); }
      catch (e) { defaultError(c, e); throw e; }
    }
    defaultPull(c);
  }
  function defaultError(c, e) {
    if (c.stream.state !== "readable") return;
    resetQueue(c); ctrlClearAlgos(c); rsError(c.stream, e);
  }
  function defaultPullSteps(c, req) {
    if (qLen(c) > 0) {
      const chunk = dequeueValue(c);
      if (c.closeRequested && qLen(c) === 0) { ctrlClearAlgos(c); rsClose(c.stream); } else defaultPull(c);
      req.chunkSteps(chunk);
    } else {
      c.stream.reader.readRequests.push(req);
      defaultPull(c);
    }
  }
  function defaultCancelSteps(c, reason) {
    resetQueue(c);
    const algo = c.cancelAlgorithm; ctrlClearAlgos(c);
    return algo ? algo(reason) : Promise.resolve(undefined);
  }

  // Byte controller & BYOB
  const invalidateByob = (bc) => { if (bc.byobRequest !== null) { byobInvalidate(bc.byobRequest); bc.byobRequest = null; } };
  const byteShouldPull = (bc) => {
    const rs = bc.stream;
    if (rs.state !== "readable" || bc.closeRequested || !bc.started) return false;
    return (rsHasDefault(rs) && rs.reader.readRequests.length > 0) ||
      (rsHasByob(rs) && rs.reader.readIntoRequests.length > 0) || ctrlDesiredSize(bc) > 0;
  };
  const bytePull = (bc) => ctrlCallPull(bc, byteShouldPull, byteError);
  const bytePushQueue = (bc, u8) => {
    bc.queue.push({ buffer: u8.buffer, byteOffset: u8.byteOffset, byteLength: u8.byteLength });
    bc.queueTotalSize += u8.byteLength;
  };
  function byteFillFromQueue(bc, desc) {
    let toCopy = Math.min(bc.queueTotalSize, desc.byteLength - desc.bytesFilled), ready = false;
    const maxAligned = desc.bytesFilled + toCopy - ((desc.bytesFilled + toCopy) % desc.elementSize);
    if (maxAligned >= desc.minimumFill) { toCopy = maxAligned - desc.bytesFilled; ready = true; }
    const dst = new Uint8Array(desc.buffer);
    while (toCopy > 0) {
      const head = qPeek(bc), n = Math.min(toCopy, head.byteLength);
      dst.set(new Uint8Array(head.buffer, head.byteOffset, n), desc.byteOffset + desc.bytesFilled);
      if (head.byteLength === n) qPop(bc); else { head.byteOffset += n; head.byteLength -= n; }
      bc.queueTotalSize -= n; desc.bytesFilled += n; toCopy -= n;
    }
    return ready;
  }
  function byteCommit(rs, desc) {
    const view = makeView(desc.viewCtor, desc.buffer, desc.byteOffset, desc.bytesFilled, desc.elementSize);
    if (desc.readerType === "default") {
      if (rsHasDefault(rs) && rs.reader.readRequests.length > 0) rsFulfillRead(rs, view, false);
    } else if (desc.readerType === "byob" && rsHasByob(rs) && rs.reader.readIntoRequests.length > 0) {
      const req = rs.reader.readIntoRequests.shift();
      if (rs.state === "closed") req.closeSteps(view); else req.chunkSteps(view);
    }
  }
  function byteProcessPullIntos(bc) {
    while (bc.pendingPullIntos.length > 0 && bc.queueTotalSize > 0) {
      const first = bc.pendingPullIntos[0];
      if (byteFillFromQueue(bc, first)) {
        bc.pendingPullIntos.shift(); invalidateByob(bc); byteCommit(bc.stream, first);
      } else { invalidateByob(bc); return; }
    }
  }
  function byteRespondInternal(bc, bytesWritten) {
    const first = bc.pendingPullIntos[0], rs = bc.stream;
    invalidateByob(bc);
    if (rs.state === "closed") {
      if (bytesWritten !== 0) throw new TypeError("bytesWritten must be 0 when stream is closed");
      bc.pendingPullIntos.shift();
      if (first.readerType !== "none") byteCommit(rs, first);
      byteProcessPullIntos(bc);
      return;
    }
    if (bytesWritten === 0) throw new TypeError("bytesWritten must be greater than 0");
    if (first.bytesFilled + bytesWritten > first.byteLength) throw new RangeError("bytesWritten exceeds view byteLength");
    first.bytesFilled += bytesWritten;
    if (first.readerType === "none") {
      bc.pendingPullIntos.shift();
      bytePushQueue(bc, new Uint8Array(first.buffer, first.byteOffset, first.bytesFilled).slice());
      bytePull(bc);
      return;
    }
    if (first.bytesFilled < first.minimumFill) { bytePull(bc); return; }
    bc.pendingPullIntos.shift();
    const rem = first.bytesFilled % first.elementSize;
    if (rem > 0) {
      const remCopy = new Uint8Array(first.buffer, first.byteOffset + first.bytesFilled - rem, rem).slice();
      qUnshift(bc, { buffer: remCopy.buffer, byteOffset: 0, byteLength: rem });
      bc.queueTotalSize += rem; first.bytesFilled -= rem;
    }
    byteCommit(rs, first); byteProcessPullIntos(bc); bytePull(bc);
  }
  function byteEnqueue(bc, chunk, owned = false) {
    if (!ArrayBuffer.isView(chunk)) throw new TypeError("enqueue chunk must be an ArrayBufferView");
    if (chunk.byteLength === 0) throw new TypeError("Cannot enqueue an empty ArrayBufferView");
    const rs = bc.stream;
    if (bc.closeRequested || rs.state !== "readable") throw new TypeError("Cannot enqueue into stream");
    const copy = owned ? chunk : new Uint8Array(chunk.buffer, chunk.byteOffset, chunk.byteLength).slice();
    if (bc.pendingPullIntos.length > 0 && bc.pendingPullIntos[0].readerType !== "byob") {
      bc.pendingPullIntos.shift(); invalidateByob(bc);
    }
    if (rsHasDefault(rs)) {
      if (rs.reader.readRequests.length > 0 && bc.queueTotalSize === 0) rsFulfillRead(rs, copy, false);
      else {
        bytePushQueue(bc, copy);
        while (rs.reader.readRequests.length > 0 && qLen(bc) > 0) {
          const head = qPop(bc); bc.queueTotalSize -= head.byteLength;
          rsFulfillRead(rs, new Uint8Array(head.buffer, head.byteOffset, head.byteLength), false);
        }
      }
    } else {
      bytePushQueue(bc, copy);
      if (rsHasByob(rs)) byteProcessPullIntos(bc);
    }
    bytePull(bc);
  }
  function byteClose(bc) {
    const rs = bc.stream;
    if (bc.closeRequested || rs.state !== "readable") throw new TypeError("Cannot close stream");
    if (bc.queueTotalSize > 0) { bc.closeRequested = true; return; }
    if (bc.pendingPullIntos.length > 0 && bc.pendingPullIntos[0].bytesFilled % bc.pendingPullIntos[0].elementSize !== 0) {
      const err = new TypeError("Insufficient bytes to fill elements in the given buffer");
      byteError(bc, err); throw err;
    }
    ctrlClearAlgos(bc); rsClose(rs);
  }
  function byteError(bc, e) {
    if (bc.stream.state !== "readable") return;
    resetQueue(bc); bc.pendingPullIntos = []; invalidateByob(bc); ctrlClearAlgos(bc); rsError(bc.stream, e);
  }
  function bytePullSteps(bc, req) {
    const rs = bc.stream;
    if (bc.queueTotalSize > 0) {
      const head = qPop(bc); bc.queueTotalSize -= head.byteLength;
      if (bc.queueTotalSize === 0 && bc.closeRequested) { ctrlClearAlgos(bc); rsClose(rs); } else bytePull(bc);
      req.chunkSteps(new Uint8Array(head.buffer, head.byteOffset, head.byteLength));
      return;
    }
    if (bc.autoAllocateChunkSize !== undefined) {
      let buf;
      try { buf = new ArrayBuffer(bc.autoAllocateChunkSize); } catch (e) { req.errorSteps(e); return; }
      bc.pendingPullIntos.push({
        buffer: buf, bufferByteLength: buf.byteLength, byteOffset: 0, byteLength: buf.byteLength,
        bytesFilled: 0, minimumFill: 1, elementSize: 1, viewCtor: Uint8Array, readerType: "default",
      });
    }
    rs.reader.readRequests.push(req); bytePull(bc);
  }
  function bytePullInto(bc, view, min, req) {
    const rs = bc.stream, elemSize = viewElemSize(view), ctor = viewCtor(view);
    const desc = {
      buffer: view.buffer, bufferByteLength: view.buffer.byteLength, byteOffset: view.byteOffset,
      byteLength: view.byteLength, bytesFilled: 0, minimumFill: min * elemSize,
      elementSize: elemSize, viewCtor: ctor, readerType: "byob",
    };
    if (bc.pendingPullIntos.length > 0) { bc.pendingPullIntos.push(desc); rs.reader.readIntoRequests.push(req); return; }
    if (rs.state === "closed") { req.closeSteps(makeView(ctor, view.buffer, view.byteOffset, 0, elemSize)); return; }
    if (bc.queueTotalSize > 0) {
      if (byteFillFromQueue(bc, desc)) {
        const filled = makeView(ctor, desc.buffer, desc.byteOffset, desc.bytesFilled, elemSize);
        if (bc.queueTotalSize === 0 && bc.closeRequested) { ctrlClearAlgos(bc); rsClose(rs); } else bytePull(bc);
        req.chunkSteps(filled); return;
      }
      if (bc.closeRequested) {
        const err = new TypeError("Insufficient bytes to fill elements in the given buffer");
        byteError(bc, err); req.errorSteps(err); return;
      }
    }
    bc.pendingPullIntos.push(desc); rs.reader.readIntoRequests.push(req); bytePull(bc);
  }
  function byteCancelSteps(bc, reason) {
    bc.pendingPullIntos = []; invalidateByob(bc); resetQueue(bc);
    const algo = bc.cancelAlgorithm; ctrlClearAlgos(bc);
    return algo ? algo(reason) : Promise.resolve(undefined);
  }

  // ---- ReadableStream public controllers & readers ----
  class ReadableStreamDefaultController {
    #s;
    constructor(token, state) { if (token !== INTERNAL) throw new TypeError("Illegal constructor"); this.#s = state; }
    get desiredSize() { return ctrlDesiredSize(this.#s); }
    close() { defaultClose(this.#s); }
    enqueue(chunk = undefined) { defaultEnqueue(this.#s, chunk); }
    error(e = undefined) { defaultError(this.#s, e); }
    get [Symbol.toStringTag]() { return "ReadableStreamDefaultController"; }
  }

  class ReadableStreamBYOBRequest {
    #ctrl; #view;
    static { byobInvalidate = (req) => { req.#ctrl = null; req.#view = null; }; }
    constructor(token, bc, view) {
      if (token !== INTERNAL) throw new TypeError("Illegal constructor");
      this.#ctrl = bc; this.#view = view;
    }
    get view() { return this.#view; }
    respond(bytesWritten) {
      if (this.#ctrl === null) throw new TypeError("BYOB request has been invalidated");
      if (__ibex_argc() < 1) throw new TypeError("respond requires 1 argument");
      const n = Number(bytesWritten);
      if (!Number.isFinite(n) || n < 0 || !Number.isInteger(n)) throw new TypeError("Invalid bytesWritten");
      byteRespondInternal(this.#ctrl, n);
    }
    respondWithNewView(view) {
      if (this.#ctrl === null) throw new TypeError("BYOB request has been invalidated");
      if (!ArrayBuffer.isView(view)) throw new TypeError("view must be an ArrayBufferView");
      const bc = this.#ctrl, first = bc.pendingPullIntos[0];
      if (bc.stream.state === "closed") {
        if (view.byteLength !== 0) throw new TypeError("view.byteLength must be 0 when stream is closed");
      } else if (view.byteLength === 0) throw new TypeError("view.byteLength must be greater than 0");
      if (first.bytesFilled > 0) {
        if (view.byteOffset !== first.byteOffset + first.bytesFilled) throw new RangeError("view.byteOffset mismatch");
        if (view.byteLength > first.byteLength - first.bytesFilled) throw new RangeError("view.byteLength too large");
        new Uint8Array(view.buffer, first.byteOffset, first.bytesFilled).set(
          new Uint8Array(first.buffer, first.byteOffset, first.bytesFilled)
        );
      } else {
        if (view.byteLength > first.byteLength) throw new RangeError("view.byteLength too large");
        first.byteOffset = view.byteOffset;
      }
      first.buffer = view.buffer; first.bufferByteLength = view.buffer.byteLength;
      byteRespondInternal(bc, view.byteLength);
    }
    get [Symbol.toStringTag]() { return "ReadableStreamBYOBRequest"; }
  }

  class ReadableByteStreamController {
    #s;
    static {
      enqueueOwnedByteChunk = (ctrl, u8) => byteEnqueue(ctrl.#s, u8, true);
    }
    constructor(token, state) { if (token !== INTERNAL) throw new TypeError("Illegal constructor"); this.#s = state; }
    get byobRequest() {
      const bc = this.#s;
      if (bc.byobRequest === null && bc.pendingPullIntos.length > 0) {
        const f = bc.pendingPullIntos[0];
        bc.byobRequest = new ReadableStreamBYOBRequest(
          INTERNAL, bc, new Uint8Array(f.buffer, f.byteOffset + f.bytesFilled, f.byteLength - f.bytesFilled)
        );
      }
      return bc.byobRequest;
    }
    get desiredSize() { return ctrlDesiredSize(this.#s); }
    close() { byteClose(this.#s); }
    enqueue(chunk) { byteEnqueue(this.#s, chunk); }
    error(e = undefined) { byteError(this.#s, e); }
    get [Symbol.toStringTag]() { return "ReadableByteStreamController"; }
  }

  class ReadableStreamDefaultReader {
    #s;
    constructor(stream) {
      const rs = getRS(stream);
      if (rs === null) throw new TypeError("ReadableStreamDefaultReader requires a ReadableStream");
      if (rs.reader !== null) throw new TypeError("ReadableStream is already locked");
      const r = { kind: "default", stream: null, closed: null, readRequests: [] };
      rsReaderInit(r, rs); this.#s = r;
    }
    get closed() { return this.#s.closed.promise; }
    cancel(reason = undefined) {
      return this.#s.stream === null ? Promise.reject(new TypeError("Reader is not attached")) : rsCancel(this.#s.stream, reason);
    }
    read() {
      const rs = this.#s.stream;
      if (rs === null) return Promise.reject(new TypeError("Reader is not attached"));
      rs.disturbed = true;
      if (rs.state === "closed") return Promise.resolve({ value: undefined, done: true });
      if (rs.state === "errored") return Promise.reject(rs.storedError);
      const d = deferred(), req = {
        chunkSteps: (v) => d.resolve({ value: v, done: false }),
        closeSteps: () => d.resolve({ value: undefined, done: true }),
        errorSteps: (e) => d.reject(e),
      };
      if (rs.isByteStream) bytePullSteps(rs.controller, req); else defaultPullSteps(rs.controller, req);
      return d.promise;
    }
    releaseLock() { rsReaderRelease(this.#s); }
    get [Symbol.toStringTag]() { return "ReadableStreamDefaultReader"; }
  }

  class ReadableStreamBYOBReader {
    #s;
    constructor(stream) {
      const rs = getRS(stream);
      if (rs === null) throw new TypeError("ReadableStreamBYOBReader requires a ReadableStream");
      if (!rs.isByteStream) throw new TypeError("ReadableStreamBYOBReader requires a byte stream");
      if (rs.reader !== null) throw new TypeError("ReadableStream is already locked");
      const r = { kind: "byob", stream: null, closed: null, readIntoRequests: [] };
      rsReaderInit(r, rs); this.#s = r;
    }
    get closed() { return this.#s.closed.promise; }
    cancel(reason = undefined) {
      return this.#s.stream === null ? Promise.reject(new TypeError("Reader is not attached")) : rsCancel(this.#s.stream, reason);
    }
    read(view, options = undefined) {
      if (!ArrayBuffer.isView(view)) return Promise.reject(new TypeError("view must be an ArrayBufferView"));
      if (view.byteLength === 0) return Promise.reject(new TypeError("view.byteLength must be > 0"));
      let min = 1;
      if (options !== undefined && options !== null) {
        if (typeof options !== "object") return Promise.reject(new TypeError("options must be an object"));
        if (options.min !== undefined) {
          min = Number(options.min);
          if (!Number.isInteger(min) || min <= 0) return Promise.reject(new TypeError("options.min must be a positive integer"));
          if (min > view.byteLength / viewElemSize(view)) return Promise.reject(new RangeError("options.min exceeds view length"));
        }
      }
      const rs = this.#s.stream;
      if (rs === null) return Promise.reject(new TypeError("Reader is not attached"));
      rs.disturbed = true;
      if (rs.state === "errored") return Promise.reject(rs.storedError);
      const d = deferred();
      bytePullInto(rs.controller, view, min, {
        chunkSteps: (v) => d.resolve({ value: v, done: false }),
        closeSteps: (v) => d.resolve({ value: v, done: true }),
        errorSteps: (e) => d.reject(e),
      });
      return d.promise;
    }
    releaseLock() { rsReaderRelease(this.#s); }
    get [Symbol.toStringTag]() { return "ReadableStreamBYOBReader"; }
  }

  // ---- tee & pipeTo ----
  function rsTee(stream, rs) {
    const reader = new ReadableStreamDefaultReader(stream), isByte = rs.isByteStream;
    let reading = false, readAgain = false;
    const canceled = [false, false], reasons = [undefined, undefined], ctrls = [null, null], cancelDef = deferred();
    const errorBoth = (e) => { if (ctrls[0]) ctrls[0].error(e); if (ctrls[1]) ctrls[1].error(e); cancelDef.resolve(undefined); };
    function pullAlgo() {
      if (reading) { readAgain = true; return Promise.resolve(undefined); }
      reading = true;
      reader.read().then((res) => {
        reading = false;
        if (res.done) {
          for (let i = 0; i < 2; i++) if (!canceled[i]) { try { ctrls[i].close(); } catch (_) {} }
          cancelDef.resolve(undefined); return;
        }
        const c1 = res.value, c2 = isByte && !canceled[0] && !canceled[1] ? c1.slice() : c1;
        if (!canceled[0]) { try { ctrls[0].enqueue(c1); } catch (_) {} }
        if (!canceled[1]) { try { ctrls[1].enqueue(c2); } catch (_) {} }
        if (readAgain) { readAgain = false; pullAlgo(); }
      }, (e) => { reading = false; errorBoth(e); });
      return Promise.resolve(undefined);
    }
    const mk = (i) => {
      const s = {
        start(c) { ctrls[i] = c; },
        pull: pullAlgo,
        cancel(reason) {
          canceled[i] = true; reasons[i] = reason;
          if (canceled[1 - i]) rsCancel(rs, reasons).then((v) => cancelDef.resolve(v), (e) => cancelDef.reject(e));
          return cancelDef.promise;
        },
      };
      if (isByte) s.type = "bytes";
      return new ReadableStream(s);
    };
    const branches = [mk(0), mk(1)];
    reader.closed.catch(errorBoth);
    return branches;
  }

  function rsPipeTo(source, dest, options) {
    const rs = getRS(source), ws = getWS(dest);
    if (rs === null) return Promise.reject(new TypeError("pipeTo requires a ReadableStream"));
    if (ws === null) return Promise.reject(new TypeError("pipeTo destination must be a WritableStream"));
    let opts;
    try { opts = dictArg(options, "options"); } catch (e) { return Promise.reject(e); }
    const preventClose = Boolean(opts.preventClose), preventAbort = Boolean(opts.preventAbort),
      preventCancel = Boolean(opts.preventCancel), signal = opts.signal;
    if (signal !== undefined && !(signal instanceof AbortSignal)) return Promise.reject(new TypeError("options.signal must be an AbortSignal"));
    if (rs.reader !== null) return Promise.reject(new TypeError("Cannot pipe a locked ReadableStream"));
    if (ws.writer !== null) return Promise.reject(new TypeError("Cannot pipe to a locked WritableStream"));

    const reader = new ReadableStreamDefaultReader(source), writer = new WritableStreamDefaultWriter(dest);
    rs.disturbed = true;
    const pipeDone = deferred();
    let shuttingDown = false, currentWrite = Promise.resolve(), abortHandler = null, reading = false, sourceClosed = false;
    function finalize(isErr, err) {
      if (signal && abortHandler) { signal.removeEventListener("abort", abortHandler); abortHandler = null; }
      writer.releaseLock(); reader.releaseLock();
      if (isErr) pipeDone.reject(err); else pipeDone.resolve(undefined);
    }
    function shutdown(isErr, err, action, propWriteErr) {
      if (shuttingDown) return;
      shuttingDown = true;
      const waitW = (ws.state === "writable" && !wsCloseQueuedOrInFlight(ws)) ? currentWrite : Promise.resolve();
      const run = () => (action ? action() : Promise.resolve());
      (propWriteErr ? waitW.then(run) : waitW.then(run, run)).then(() => finalize(isErr, err), (e) => finalize(true, e));
    }
    function handleAbort() {
      const reason = signal.reason, acts = [];
      if (!preventAbort) acts.push(() => (ws.state === "writable" ? wsAbort(ws, reason) : Promise.resolve()));
      if (!preventCancel) acts.push(() => (rs.state === "readable" ? rsCancel(rs, reason) : Promise.resolve()));
      shutdown(true, reason, () => Promise.all(acts.map((f) => f())), false);
    }
    if (signal) {
      if (signal.aborted) { handleAbort(); return pipeDone.promise; }
      abortHandler = handleAbort; signal.addEventListener("abort", abortHandler, { once: true });
    }
    const onSrcErr = (e) => shutdown(true, e, preventAbort ? null : () => wsAbort(ws, e), false);
    const onDstErr = (e) => shutdown(true, e, preventCancel ? null : () => rsCancel(rs, e), false);
    const onSrcClose = () => shutdown(false, undefined, preventClose ? null : () => wsClose(ws), true);
    const onDstClosed = () => {
      const e = new TypeError("Cannot pipe to a closed or closing WritableStream");
      shutdown(true, e, preventCancel ? null : () => rsCancel(rs, e), false);
    };
    if (rs.state === "errored") { onSrcErr(rs.storedError); return pipeDone.promise; }
    if (ws.state === "errored" || ws.state === "erroring") { onDstErr(ws.storedError); return pipeDone.promise; }
    if (rs.state === "closed") { onSrcClose(); return pipeDone.promise; }
    if (ws.state === "closed" || wsCloseQueuedOrInFlight(ws)) { onDstClosed(); return pipeDone.promise; }
    reader.closed.then(() => { sourceClosed = true; if (!reading && !shuttingDown) onSrcClose(); }, (e) => { if (!shuttingDown) onSrcErr(e); });
    writer.closed.then(() => { if (!shuttingDown) onDstClosed(); }, (e) => { if (!shuttingDown) onDstErr(e); });
    function pump() {
      if (shuttingDown) return;
      writer.ready.then(() => {
        if (shuttingDown) return;
        reading = true;
        reader.read().then((res) => {
          reading = false;
          if (shuttingDown) return;
          if (res.done) { onSrcClose(); return; }
          currentWrite = markHandled(writer.write(res.value));
          if (sourceClosed) { onSrcClose(); return; }
          pump();
        }, (e) => { reading = false; if (!shuttingDown) onSrcErr(e); });
      }, (e) => { if (!shuttingDown) onDstErr(e); });
    }
    pump();
    return pipeDone.promise;
  }

  // ---- ReadableStream ----
  class ReadableStream {
    #s;
    static { getRS = (v) => (v !== null && typeof v === "object" && (#s in v) ? v.#s : null); }
    constructor(underlyingSource = undefined, strategy = undefined) {
      const src = objectArg(underlyingSource, "underlyingSource"), strat = dictArg(strategy, "strategy");
      const type = src.type;
      const rs = { state: "readable", storedError: undefined, disturbed: false, reader: null, controller: null, isByteStream: false };
      this.#s = rs;
      const startFn = getMethod(src, "start"), pullFn = getMethod(src, "pull"), cancelFn = getMethod(src, "cancel");
      if (type === undefined) {
        const ctrl = {
          stream: rs, queue: [], queueHead: 0, queueTotalSize: 0, started: false, closeRequested: false, pullAgain: false, pulling: false,
          strategyHWM: extractHWM(strat, 1), strategySizeAlgo: extractSizeAlgo(strat), pullAlgorithm: null, cancelAlgorithm: null,
        };
        const pub = new ReadableStreamDefaultController(INTERNAL, ctrl);
        ctrl.pullAlgorithm = pullFn ? () => promiseCall(pullFn, src, [pub]) : () => Promise.resolve(undefined);
        ctrl.cancelAlgorithm = cancelFn ? (r) => promiseCall(cancelFn, src, [r]) : () => Promise.resolve(undefined);
        rs.controller = ctrl;
        Promise.resolve(startFn ? startFn.call(src, pub) : undefined).then(
          () => { ctrl.started = true; defaultPull(ctrl); }, (e) => defaultError(ctrl, e)
        );
      } else if (String(type) === "bytes") {
        if (strat.size !== undefined) throw new RangeError("strategy.size cannot be specified for byte streams");
        const hwm = extractHWM(strat, 0);
        let autoAlloc = undefined;
        if (src.autoAllocateChunkSize !== undefined) {
          if (typeof src.autoAllocateChunkSize === "symbol") throw new TypeError("Invalid autoAllocateChunkSize");
          const n = Number(src.autoAllocateChunkSize);
          if (!Number.isFinite(n) || n <= 0 || !Number.isInteger(n)) throw new TypeError("Invalid autoAllocateChunkSize");
          autoAlloc = n;
        }
        rs.isByteStream = true;
        const bc = {
          stream: rs, queue: [], queueHead: 0, queueTotalSize: 0, pendingPullIntos: [], byobRequest: null,
          started: false, closeRequested: false, pullAgain: false, pulling: false,
          autoAllocateChunkSize: autoAlloc, strategyHWM: hwm, pullAlgorithm: null, cancelAlgorithm: null,
        };
        const pub = new ReadableByteStreamController(INTERNAL, bc);
        bc.pullAlgorithm = pullFn ? () => promiseCall(pullFn, src, [pub]) : () => Promise.resolve(undefined);
        bc.cancelAlgorithm = cancelFn ? (r) => promiseCall(cancelFn, src, [r]) : () => Promise.resolve(undefined);
        rs.controller = bc;
        Promise.resolve(startFn ? startFn.call(src, pub) : undefined).then(
          () => { bc.started = true; bytePull(bc); }, (e) => byteError(bc, e)
        );
      } else {
        throw new RangeError(`Invalid ReadableStream type: ${String(type)}`);
      }
    }
    get locked() { return this.#s.reader !== null; }
    cancel(reason = undefined) {
      const rs = getRS(this);
      if (rs === null) return Promise.reject(new TypeError("Invalid ReadableStream"));
      if (rs.reader !== null) return Promise.reject(new TypeError("Cannot cancel a locked ReadableStream"));
      return rsCancel(rs, reason);
    }
    getReader(options = undefined) {
      void this.#s;
      const mode = dictArg(options, "options").mode;
      if (mode === undefined) return new ReadableStreamDefaultReader(this);
      if (String(mode) === "byob") return new ReadableStreamBYOBReader(this);
      throw new TypeError(`Invalid reader mode: ${String(mode)}`);
    }
    pipeThrough(transform, options = undefined) {
      const rs = this.#s;
      if (transform === null || transform === undefined || typeof transform !== "object") throw new TypeError("Invalid transform");
      const { readable, writable } = transform;
      if (getRS(readable) === null) throw new TypeError("transform.readable must be a ReadableStream");
      const ws = getWS(writable);
      if (ws === null) throw new TypeError("transform.writable must be a WritableStream");
      if (rs.reader !== null) throw new TypeError("Cannot pipe a locked ReadableStream");
      if (ws.writer !== null) throw new TypeError("Cannot pipe to a locked WritableStream");
      markHandled(rsPipeTo(this, writable, options));
      return readable;
    }
    pipeTo(destination, options = undefined) { return rsPipeTo(this, destination, options); }
    tee() {
      const rs = this.#s;
      if (rs.reader !== null) throw new TypeError("Cannot tee a locked ReadableStream");
      return rsTee(this, rs);
    }
    values(options = undefined) {
      void this.#s;
      const preventCancel = Boolean(dictArg(options, "options").preventCancel);
      const reader = new ReadableStreamDefaultReader(this);
      let finished = false;
      return {
        async next() {
          if (finished) return { value: undefined, done: true };
          try {
            const res = await reader.read();
            if (res.done) { finished = true; reader.releaseLock(); }
            return res;
          } catch (e) { finished = true; reader.releaseLock(); throw e; }
        },
        async return(value) {
          if (finished) return { value, done: true };
          finished = true;
          if (!preventCancel) { const p = reader.cancel(value); reader.releaseLock(); await p; }
          else reader.releaseLock();
          return { value, done: true };
        },
        [Symbol.asyncIterator]() { return this; },
      };
    }
    static from(asyncIterable) {
      if (asyncIterable === null || asyncIterable === undefined) throw new TypeError("ReadableStream.from requires an iterable");
      let method = asyncIterable[Symbol.asyncIterator];
      if (method === undefined || method === null) method = asyncIterable[Symbol.iterator];
      if (typeof method !== "function") throw new TypeError("ReadableStream.from argument is not iterable");
      const iterator = method.call(asyncIterable);
      if (iterator === null || typeof iterator !== "object") throw new TypeError("Iterator must be an object");
      const nextMethod = iterator.next;
      if (typeof nextMethod !== "function") throw new TypeError("Iterator.next must be a function");
      return new ReadableStream({
        async pull(controller) {
          const res = await nextMethod.call(iterator);
          if (res === null || typeof res !== "object") throw new TypeError("Iterator result must be an object");
          if (res.done) controller.close(); else controller.enqueue(res.value);
        },
        async cancel(reason) {
          const ret = iterator.return;
          if (ret === undefined || ret === null) return;
          if (typeof ret !== "function") throw new TypeError("Iterator.return must be a function");
          const res = await ret.call(iterator, reason);
          if (res === null || typeof res !== "object") throw new TypeError("Iterator.return result must be an object");
        },
      }, { highWaterMark: 0 });
    }
    get [Symbol.toStringTag]() { return "ReadableStream"; }
  }
  ReadableStream.prototype[Symbol.asyncIterator] = ReadableStream.prototype.values;

  // ---- WritableStream ----
  const wsCloseQueuedOrInFlight = (ws) => ws.closeRequest !== null || ws.inFlightCloseRequest !== null;
  const wsHasInFlight = (ws) => ws.inFlightWriteRequest !== null || ws.inFlightCloseRequest !== null;
  const wsDesiredSize = (ws) =>
    (ws.state === "errored" || ws.state === "erroring") ? null : ws.state === "closed" ? 0 : ws.controller.strategyHWM - ws.controller.queueTotalSize;
  const wsClearAlgos = (wc) => { wc.writeAlgorithm = undefined; wc.closeAlgorithm = undefined; wc.abortAlgorithm = undefined; wc.strategySizeAlgo = undefined; };
  function wsUpdateBackpressure(ws, bp) {
    if (ws.backpressure === bp) return;
    ws.backpressure = bp;
    if (ws.writer !== null) { if (bp) ws.writer.ready = deferred(); else ws.writer.ready.resolve(undefined); }
  }
  function wsRejectCloseAndClosed(ws) {
    if (ws.closeRequest !== null) { ws.closeRequest.reject(ws.storedError); ws.closeRequest = null; }
    if (ws.writer !== null) { ws.writer.closed.reject(ws.storedError); markHandled(ws.writer.closed.promise); }
  }
  function wsFinishErroring(ws) {
    ws.state = "errored"; resetQueue(ws.controller);
    const err = ws.storedError, reqs = ws.writeRequests; ws.writeRequests = [];
    for (let i = 0; i < reqs.length; i++) reqs[i].reject(err);
    const abortReq = ws.pendingAbortRequest;
    if (abortReq === null) { wsRejectCloseAndClosed(ws); return; }
    ws.pendingAbortRequest = null;
    if (abortReq.wasAlreadyErroring) { abortReq.reject(err); wsRejectCloseAndClosed(ws); return; }
    const algo = ws.controller.abortAlgorithm; wsClearAlgos(ws.controller);
    (algo ? algo(abortReq.reason) : Promise.resolve(undefined)).then(
      () => { abortReq.resolve(undefined); wsRejectCloseAndClosed(ws); },
      (e) => { abortReq.reject(e); wsRejectCloseAndClosed(ws); }
    );
  }
  function wsStartErroring(ws, reason) {
    ws.state = "erroring"; ws.storedError = reason;
    if (ws.writer !== null) {
      if (ws.writer.ready.settled) ws.writer.ready = settledReject(reason);
      else { ws.writer.ready.reject(reason); markHandled(ws.writer.ready.promise); }
    }
    ws.controller.abortController.abort(reason);
    if (!wsHasInFlight(ws) && ws.controller.started) wsFinishErroring(ws);
  }
  const wsDealWithRejection = (ws, err) => {
    if (ws.state === "writable") wsStartErroring(ws, err); else if (ws.state === "erroring") wsFinishErroring(ws);
  };
  function wsAdvanceQueue(ws) {
    const wc = ws.controller;
    if (!wc.started || ws.inFlightWriteRequest !== null) return;
    if (ws.state === "erroring") { wsFinishErroring(ws); return; }
    if (qLen(wc) === 0) return;
    const val = qPeek(wc).value;
    if (val === CLOSE_SENTINEL) {
      ws.inFlightCloseRequest = ws.closeRequest; ws.closeRequest = null; dequeueValue(wc);
      const algo = wc.closeAlgorithm; wsClearAlgos(wc);
      (algo ? algo() : Promise.resolve(undefined)).then(() => {
        const req = ws.inFlightCloseRequest; ws.inFlightCloseRequest = null;
        if (ws.state === "erroring") {
          ws.storedError = undefined;
          if (ws.pendingAbortRequest) { ws.pendingAbortRequest.resolve(undefined); ws.pendingAbortRequest = null; }
        }
        ws.state = "closed";
        if (ws.writer) ws.writer.closed.resolve(undefined);
        req.resolve(undefined);
      }, (e) => {
        const req = ws.inFlightCloseRequest; ws.inFlightCloseRequest = null;
        if (ws.pendingAbortRequest) { ws.pendingAbortRequest.reject(e); ws.pendingAbortRequest = null; }
        req.reject(e); wsDealWithRejection(ws, e);
      });
    } else {
      ws.inFlightWriteRequest = ws.writeRequests.shift();
      wc.writeAlgorithm(val).then(() => {
        const req = ws.inFlightWriteRequest; ws.inFlightWriteRequest = null; req.resolve(undefined);
        dequeueValue(wc);
        if (!wsCloseQueuedOrInFlight(ws) && ws.state === "writable") wsUpdateBackpressure(ws, wsDesiredSize(ws) <= 0);
        wsAdvanceQueue(ws);
      }, (e) => {
        if (ws.state === "writable") wsClearAlgos(wc);
        const req = ws.inFlightWriteRequest; ws.inFlightWriteRequest = null; req.reject(e); wsDealWithRejection(ws, e);
      });
    }
  }
  function wsAbort(ws, reason) {
    if (ws.state === "closed" || ws.state === "errored") return Promise.resolve(undefined);
    ws.controller.abortController.abort(reason);
    if (ws.state === "closed" || ws.state === "errored") return Promise.resolve(undefined);
    if (ws.pendingAbortRequest !== null) return ws.pendingAbortRequest.promise;
    const wasErr = ws.state === "erroring", req = deferred();
    req.reason = reason; req.wasAlreadyErroring = wasErr; ws.pendingAbortRequest = req;
    if (!wasErr) wsStartErroring(ws, reason);
    return req.promise;
  }
  function wsClose(ws) {
    if (ws.state === "closed" || ws.state === "errored") return Promise.reject(new TypeError("Cannot close WritableStream"));
    if (wsCloseQueuedOrInFlight(ws)) return Promise.reject(new TypeError("WritableStream is already closing"));
    const req = deferred(); ws.closeRequest = req;
    if (ws.writer !== null && ws.backpressure && ws.state === "writable") ws.writer.ready.resolve(undefined);
    enqueueWithSize(ws.controller, CLOSE_SENTINEL, 0); wsAdvanceQueue(ws);
    return req.promise;
  }
  function wsWrite(ws, chunk) {
    if (ws.state === "errored" || ws.state === "erroring") return Promise.reject(ws.storedError);
    if (ws.state === "closed" || wsCloseQueuedOrInFlight(ws)) return Promise.reject(new TypeError("Cannot write to WritableStream"));
    const wc = ws.controller;
    let size;
    try { size = wc.strategySizeAlgo(chunk); } catch (e) { wsDealWithRejection(ws, e); return Promise.reject(e); }
    if (ws.state !== "writable" || wsCloseQueuedOrInFlight(ws)) {
      return Promise.reject(ws.state === "errored" || ws.state === "erroring" ? ws.storedError : new TypeError("Cannot write"));
    }
    try { enqueueWithSize(wc, chunk, size); } catch (e) { wsDealWithRejection(ws, e); return Promise.reject(e); }
    const req = deferred(); ws.writeRequests.push(req);
    if (!wsCloseQueuedOrInFlight(ws) && ws.state === "writable") wsUpdateBackpressure(ws, wsDesiredSize(ws) <= 0);
    wsAdvanceQueue(ws);
    return req.promise;
  }

  class WritableStreamDefaultController {
    #s;
    constructor(token, state) { if (token !== INTERNAL) throw new TypeError("Illegal constructor"); this.#s = state; }
    get signal() { return this.#s.signal; }
    error(e = undefined) { if (this.#s.stream.state === "writable") wsStartErroring(this.#s.stream, e); }
    get [Symbol.toStringTag]() { return "WritableStreamDefaultController"; }
  }

  class WritableStreamDefaultWriter {
    #s;
    constructor(stream) {
      const ws = getWS(stream);
      if (ws === null) throw new TypeError("WritableStreamDefaultWriter requires a WritableStream");
      if (ws.writer !== null) throw new TypeError("WritableStream is already locked");
      const w = { stream: ws, closed: deferred(), ready: deferred() };
      ws.writer = w;
      if (ws.state === "writable") { if (wsCloseQueuedOrInFlight(ws) || !ws.backpressure) w.ready.resolve(undefined); }
      else if (ws.state === "erroring") { w.ready.reject(ws.storedError); markHandled(w.ready.promise); }
      else if (ws.state === "closed") { w.ready.resolve(undefined); w.closed.resolve(undefined); }
      else { w.ready.reject(ws.storedError); markHandled(w.ready.promise); w.closed.reject(ws.storedError); markHandled(w.closed.promise); }
      this.#s = w;
    }
    get closed() { return this.#s.closed.promise; }
    get desiredSize() { if (this.#s.stream === null) throw new TypeError("Writer is not attached"); return wsDesiredSize(this.#s.stream); }
    get ready() { return this.#s.ready.promise; }
    abort(reason = undefined) { return this.#s.stream === null ? Promise.reject(new TypeError("Writer is not attached")) : wsAbort(this.#s.stream, reason); }
    close() {
      const ws = this.#s.stream;
      if (ws === null) return Promise.reject(new TypeError("Writer is not attached"));
      if (wsCloseQueuedOrInFlight(ws)) return Promise.reject(new TypeError("WritableStream is already closing"));
      return wsClose(ws);
    }
    write(chunk = undefined) { return this.#s.stream === null ? Promise.reject(new TypeError("Writer is not attached")) : wsWrite(this.#s.stream, chunk); }
    releaseLock() {
      const w = this.#s, ws = w.stream;
      if (ws === null) return;
      const err = new TypeError("Writer lock was released");
      if (!w.ready.settled) { w.ready.reject(err); markHandled(w.ready.promise); } else w.ready = settledReject(err);
      if (!w.closed.settled) { w.closed.reject(err); markHandled(w.closed.promise); } else w.closed = settledReject(err);
      ws.writer = null; w.stream = null;
    }
    get [Symbol.toStringTag]() { return "WritableStreamDefaultWriter"; }
  }

  class WritableStream {
    #s;
    static { getWS = (v) => (v !== null && typeof v === "object" && (#s in v) ? v.#s : null); }
    constructor(underlyingSink = undefined, strategy = undefined) {
      const sink = objectArg(underlyingSink, "underlyingSink"), strat = dictArg(strategy, "strategy");
      if (sink.type !== undefined) throw new RangeError("Invalid WritableStream type");
      const sizeAlgo = extractSizeAlgo(strat), hwm = extractHWM(strat, 1);
      const startFn = getMethod(sink, "start"), writeFn = getMethod(sink, "write"),
        closeFn = getMethod(sink, "close"), abortFn = getMethod(sink, "abort");
      const ac = new AbortController();
      const ws = {
        state: "writable", storedError: undefined, writer: null, controller: null, inFlightWriteRequest: null,
        closeRequest: null, inFlightCloseRequest: null, pendingAbortRequest: null, writeRequests: [], backpressure: hwm <= 0,
      };
      const wc = {
        stream: ws, queue: [], queueHead: 0, queueTotalSize: 0, started: false, strategyHWM: hwm, strategySizeAlgo: sizeAlgo,
        writeAlgorithm: null, closeAlgorithm: null, abortAlgorithm: null, abortController: ac, signal: ac.signal,
      };
      const pub = new WritableStreamDefaultController(INTERNAL, wc);
      wc.writeAlgorithm = writeFn ? (c) => promiseCall(writeFn, sink, [c, pub]) : () => Promise.resolve(undefined);
      wc.closeAlgorithm = closeFn ? () => promiseCall(closeFn, sink, []) : () => Promise.resolve(undefined);
      wc.abortAlgorithm = abortFn ? (r) => promiseCall(abortFn, sink, [r]) : () => Promise.resolve(undefined);
      ws.controller = wc; this.#s = ws;
      Promise.resolve(startFn ? startFn.call(sink, pub) : undefined).then(
        () => { wc.started = true; wsAdvanceQueue(ws); },
        (e) => { wc.started = true; wsDealWithRejection(ws, e); }
      );
    }
    get locked() { return this.#s.writer !== null; }
    abort(reason = undefined) {
      const ws = getWS(this);
      if (ws === null) return Promise.reject(new TypeError("Invalid WritableStream"));
      if (ws.writer !== null) return Promise.reject(new TypeError("Cannot abort a locked WritableStream"));
      return wsAbort(ws, reason);
    }
    close() {
      const ws = getWS(this);
      if (ws === null) return Promise.reject(new TypeError("Invalid WritableStream"));
      if (ws.writer !== null) return Promise.reject(new TypeError("Cannot close a locked WritableStream"));
      if (wsCloseQueuedOrInFlight(ws)) return Promise.reject(new TypeError("WritableStream is already closing"));
      return wsClose(ws);
    }
    getWriter() { void this.#s; return new WritableStreamDefaultWriter(this); }
    get [Symbol.toStringTag]() { return "WritableStream"; }
  }

  // ---- TransformStream ----
  const tsSetBackpressure = (ts, bp) => { if (ts.bpChange !== null) ts.bpChange.resolve(undefined); ts.bpChange = deferred(); ts.backpressure = bp; };
  const tsClearAlgos = (tc) => { tc.transformAlgo = undefined; tc.flushAlgo = undefined; tc.cancelAlgo = undefined; };
  const tsErrorWritable = (ts, e) => { tsClearAlgos(ts.controller); ts.writableCtrl.error(e); if (ts.backpressure) tsSetBackpressure(ts, false); };
  const tsError = (ts, e) => { ts.readableCtrl.error(e); tsErrorWritable(ts, e); };
  function tsEnqueue(ts, chunk) {
    try { ts.readableCtrl.enqueue(chunk); } catch (e) { tsErrorWritable(ts, e); throw e; }
    const d = ts.readableCtrl.desiredSize;
    if (d !== null && d <= 0 && !ts.backpressure) tsSetBackpressure(ts, true);
  }
  const tsPerformTransform = (ts, chunk) => {
    const algo = ts.controller.transformAlgo;
    return (algo ? algo(chunk) : Promise.resolve(undefined)).catch((e) => { tsError(ts, e); throw e; });
  };

  class TransformStreamDefaultController {
    #s;
    constructor(token, state) { if (token !== INTERNAL) throw new TypeError("Illegal constructor"); this.#s = state; }
    get desiredSize() { return this.#s.stream.readableCtrl.desiredSize; }
    enqueue(chunk = undefined) { tsEnqueue(this.#s.stream, chunk); }
    error(reason = undefined) { tsError(this.#s.stream, reason); }
    terminate() {
      const ts = this.#s.stream;
      try { ts.readableCtrl.close(); } catch (_) {}
      tsErrorWritable(ts, new TypeError("TransformStream has been terminated"));
    }
    get [Symbol.toStringTag]() { return "TransformStreamDefaultController"; }
  }

  class TransformStream {
    #readable; #writable;
    constructor(transformer = undefined, writableStrategy = undefined, readableStrategy = undefined) {
      const tf = objectArg(transformer, "transformer"), wStrat = dictArg(writableStrategy, "writableStrategy"),
        rStrat = dictArg(readableStrategy, "readableStrategy");
      if (tf.readableType !== undefined) throw new RangeError("Invalid TransformStream readableType");
      if (tf.writableType !== undefined) throw new RangeError("Invalid TransformStream writableType");
      const rHWM = extractHWM(rStrat, 0), rSize = extractSizeAlgo(rStrat), wHWM = extractHWM(wStrat, 1), wSize = extractSizeAlgo(wStrat);
      const startFn = getMethod(tf, "start"), transformFn = getMethod(tf, "transform"),
        flushFn = getMethod(tf, "flush"), cancelFn = getMethod(tf, "cancel");
      const startDef = deferred();
      const ts = { readable: null, writable: null, readableCtrl: null, writableCtrl: null, backpressure: undefined, bpChange: null, controller: null };
      const tc = { stream: ts, transformAlgo: null, flushAlgo: null, cancelAlgo: null };
      const pub = new TransformStreamDefaultController(INTERNAL, tc);
      tc.transformAlgo = transformFn
        ? (chunk) => promiseCall(transformFn, tf, [chunk, pub])
        : (chunk) => { try { tsEnqueue(ts, chunk); return Promise.resolve(undefined); } catch (e) { return Promise.reject(e); } };
      tc.flushAlgo = flushFn ? () => promiseCall(flushFn, tf, [pub]) : () => Promise.resolve(undefined);
      tc.cancelAlgo = cancelFn ? (r) => promiseCall(cancelFn, tf, [r]) : () => Promise.resolve(undefined);
      ts.controller = tc; tsSetBackpressure(ts, true);

      ts.writable = new WritableStream({
        start(c) { ts.writableCtrl = c; return startDef.promise; },
        write(chunk) {
          if (!ts.backpressure) return tsPerformTransform(ts, chunk);
          return ts.bpChange.promise.then(() => {
            const ws = getWS(ts.writable);
            if (ws.state === "erroring" || ws.state === "errored") throw ws.storedError;
            return tsPerformTransform(ts, chunk);
          });
        },
        abort(reason) {
          const algo = tc.cancelAlgo; tsClearAlgos(tc);
          return (algo ? algo(reason) : Promise.resolve(undefined)).then(
            () => { ts.readableCtrl.error(reason); }, (e) => { ts.readableCtrl.error(e); throw e; }
          );
        },
        close() {
          const algo = tc.flushAlgo; tsClearAlgos(tc);
          return (algo ? algo() : Promise.resolve(undefined)).then(() => {
            const rs = getRS(ts.readable);
            if (rs.state === "errored") throw rs.storedError;
            try { ts.readableCtrl.close(); } catch (_) {}
            if (ts.bpChange !== null) ts.bpChange.resolve(undefined);
          }, (e) => { tsError(ts, e); throw e; });
        },
      }, { highWaterMark: wHWM, size: wSize });

      ts.readable = new ReadableStream({
        start(c) { ts.readableCtrl = c; return startDef.promise; },
        pull() { tsSetBackpressure(ts, false); return ts.bpChange.promise; },
        cancel(reason) {
          const algo = tc.cancelAlgo; tsClearAlgos(tc);
          return (algo ? algo(reason) : Promise.resolve(undefined)).then(
            () => { tsErrorWritable(ts, reason); }, (e) => { tsErrorWritable(ts, e); throw e; }
          );
        },
      }, { highWaterMark: rHWM, size: rSize });

      this.#readable = ts.readable; this.#writable = ts.writable;
      Promise.resolve(startFn ? startFn.call(tf, pub) : undefined).then(() => startDef.resolve(undefined), (e) => startDef.reject(e));
    }
    get readable() { return this.#readable; }
    get writable() { return this.#writable; }
    get [Symbol.toStringTag]() { return "TransformStream"; }
  }

  // ---- Internal helpers for Blob, Request, Response ----
  function createReadableStreamFromBytes(u8) {
    let bytes = u8 instanceof Uint8Array ? u8 : new Uint8Array(u8), done = false;
    return new ReadableStream({
      type: "bytes",
      pull(controller) {
        if (done || bytes.byteLength === 0) { done = true; controller.close(); return; }
        const byob = controller.byobRequest;
        if (byob && byob.view) {
          const n = Math.min(byob.view.byteLength, bytes.byteLength);
          byob.view.set(bytes.subarray(0, n));
          byob.respond(n);
          if (n < bytes.byteLength) { bytes = bytes.subarray(n); return; }
        } else { controller.enqueue(bytes); }
        done = true; controller.close();
      },
    });
  }

  async function readAllBytesFromStream(rs, allowBorrowSingle = false) {
    const reader = rs.getReader(), chunks = [];
    let total = 0;
    try {
      while (true) {
        const res = await reader.read();
        if (res.done) break;
        const v = res.value;
        if (!ArrayBuffer.isView(v)) throw new TypeError("Stream chunk must be a Uint8Array or ArrayBufferView");
        const u8 = v instanceof Uint8Array ? v : new Uint8Array(v.buffer, v.byteOffset, v.byteLength);
        chunks.push(u8); total += u8.byteLength;
      }
    } finally { reader.releaseLock(); }
    if (chunks.length === 0) return new Uint8Array(0);
    if (chunks.length === 1) return allowBorrowSingle ? chunks[0] : chunks[0].slice();
    const out = new Uint8Array(total);
    let offset = 0;
    for (let i = 0; i < chunks.length; i++) { out.set(chunks[i], offset); offset += chunks[i].byteLength; }
    return out;
  }

  const isReadableStream = (v) => getRS(v) !== null;
  const isReadableStreamDisturbed = (rs) => { const s = getRS(rs); return s !== null && s.disturbed; };
  const isReadableStreamLocked = (rs) => { const s = getRS(rs); return s !== null && s.reader !== null; };

  // ---- Install on globalThis ----
  Object.assign(globalThis, {
    ByteLengthQueuingStrategy, CountQueuingStrategy, ReadableStream, ReadableStreamDefaultReader,
    ReadableStreamDefaultController, ReadableStreamBYOBReader, ReadableByteStreamController,
    ReadableStreamBYOBRequest, WritableStream, WritableStreamDefaultWriter,
    WritableStreamDefaultController, TransformStream, TransformStreamDefaultController,
  });

  return { createReadableStreamFromBytes, readAllBytesFromStream, enqueueOwnedByteChunk, isReadableStream, isReadableStreamDisturbed, isReadableStreamLocked };
}
