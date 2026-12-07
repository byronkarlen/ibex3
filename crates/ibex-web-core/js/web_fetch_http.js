// WHATWG Fetch Standard `Request` and `Response` (`LLP 0010` Tier 2 `web-fetch`).
//
// Always installed alongside real `ReadableStream`, `Headers`, `Blob`, `File`, and `FormData`
// so `Response.body` / `Request.body` are ALWAYS real `ReadableStream`s when present, `clone()`
// uses `tee()`, and `blob()`/`formData()`/`bytes()`/`arrayBuffer()`/`text()`/`json()` all work.
//
// @ref LLP 0010#layer-2-spec-closed-modular-opt-in-web-core-cratesibex-web-core — Tier 2 Request & Response

export function init(bridge, coreInternal, dataInternal, streamsInternal) {
  const UTF8_ENC = new TextEncoder();
  const UTF8_DEC = new TextDecoder("utf-8");
  const INTERNAL_RESP_SKIP = Object.create(null);
  const INTERNAL_OWNED_BODY = Object.create(null);
  const INTERNAL_BORROW_BODY = Object.create(null);

  function extractBody(object, snapshot = true) {
    if (object === null || object === undefined) {
      return { stream: null, bytes: null, contentType: null };
    }
    if (streamsInternal.isReadableStream(object)) {
      return { stream: object, bytes: null, contentType: null };
    }
    if (dataInternal.blobIsBlob(object)) {
      const raw = dataInternal.blobGetBytes(object);
      const bytes = snapshot ? raw.slice() : raw;
      const ct = object.type ? object.type : null;
      return { stream: null, bytes, contentType: ct };
    }
    if (dataInternal.formDataIsFormData(object)) {
      const entries = dataInternal.formDataGetEntries(object);
      const res = bridge.encodeMultipart(entries);
      return { stream: null, bytes: res[1], contentType: res[0] };
    }
    if (object instanceof URLSearchParams) {
      const bytes = UTF8_ENC.encode(object.toString());
      return {
        stream: null,
        bytes,
        contentType: "application/x-www-form-urlencoded;charset=UTF-8",
      };
    }
    if (object instanceof ArrayBuffer) {
      const view = new Uint8Array(object);
      const bytes = snapshot ? view.slice() : view;
      return { stream: null, bytes, contentType: null };
    }
    if (ArrayBuffer.isView(object)) {
      const view = new Uint8Array(object.buffer, object.byteOffset, object.byteLength);
      const bytes = snapshot ? view.slice() : view;
      return { stream: null, bytes, contentType: null };
    }
    const bytes = UTF8_ENC.encode(String(object));
    return {
      stream: null,
      bytes,
      contentType: "text/plain;charset=UTF-8",
    };
  }

  async function consumeBodyBytes(stream, markUsed, isUsed, allowBorrowSingle = false) {
    if (isUsed()) {
      throw new TypeError("Body has already been consumed");
    }
    if (stream !== null && streamsInternal.isReadableStreamLocked(stream)) {
      throw new TypeError("Body stream is locked");
    }
    markUsed();
    if (stream === null) {
      return new Uint8Array(0);
    }
    return await streamsInternal.readAllBytesFromStream(stream, allowBorrowSingle);
  }

  // Incremental UTF-8 text decoder for streamed bodies (handles multibyte codepoints split across chunks).
  async function consumeBodyText(stream, markUsed, isUsed) {
    if (isUsed()) {
      throw new TypeError("Body has already been consumed");
    }
    if (stream !== null && streamsInternal.isReadableStreamLocked(stream)) {
      throw new TypeError("Body stream is locked");
    }
    markUsed();
    if (stream === null) {
      return "";
    }
    const dec = new TextDecoder("utf-8");
    const reader = stream.getReader();
    let out = "";
    try {
      while (true) {
        const res = await reader.read();
        if (res.done) break;
        const v = res.value;
        if (!ArrayBuffer.isView(v)) {
          throw new TypeError("Stream chunk must be a Uint8Array or ArrayBufferView");
        }
        const u8 = v instanceof Uint8Array ? v : new Uint8Array(v.buffer, v.byteOffset, v.byteLength);
        out += dec.decode(u8, { stream: true });
      }
      out += dec.decode();
    } finally {
      reader.releaseLock();
    }
    return out;
  }

  // Active host-backed wire-level streaming HTTP response bodies (`streamId -> state`).
  const activeHttpStreams = new Map();

  function detachStreamEntry(streamId) {
    const entry = activeHttpStreams.get(streamId);
    if (!entry) return null;
    entry.closed = true;
    if (entry.signal !== null && entry.abortHook !== null) {
      coreInternal.signalRemoveInternalHook(entry.signal, entry.abortHook);
      entry.signal = null;
      entry.abortHook = null;
    }
    activeHttpStreams.delete(streamId);
    return entry;
  }

  function createHostByteStream(streamId, signal) {
    return new ReadableStream({
      type: "bytes",
      start(controller) {
        const entry = { controller, closed: false, signal: null, abortHook: null };
        activeHttpStreams.set(streamId, entry);
        if (signal && coreInternal.signalIsAborted(signal)) {
          entry.closed = true;
          activeHttpStreams.delete(streamId);
          bridge.streamCancel(streamId, "aborted");
          controller.error(signal.reason);
          return;
        }
        if (signal) {
          const onAbort = () => {
            if (entry.closed) return;
            detachStreamEntry(streamId);
            bridge.streamCancel(streamId, "aborted");
            try { controller.error(signal.reason); } catch (_) {}
          };
          entry.signal = signal;
          entry.abortHook = onAbort;
          coreInternal.signalAddInternalHook(signal, onAbort);
        }
      },
      pull(controller) {
        const entry = activeHttpStreams.get(streamId);
        if (!entry || entry.closed) return;
        const maxBytes = (controller.byobRequest && controller.byobRequest.view)
          ? Math.min(controller.byobRequest.view.byteLength, 16384)
          : 16384;
        bridge.streamPull(streamId, maxBytes);
      },
      cancel(reason) {
        detachStreamEntry(streamId);
        bridge.streamCancel(streamId, reason === undefined ? "" : String(reason));
      },
    });
  }

  function streamDeliverChunk(streamId, u8) {
    const entry = activeHttpStreams.get(streamId);
    if (!entry || entry.closed) return;
    if (u8.byteLength === 0) return;
    const ctrl = entry.controller;
    const byob = ctrl.byobRequest;
    if (byob && byob.view) {
      const view = byob.view;
      const n = Math.min(view.byteLength, u8.byteLength);
      view.set(u8.subarray(0, n));
      byob.respond(n);
      if (n < u8.byteLength) {
        streamsInternal.enqueueOwnedByteChunk(ctrl, u8.subarray(n));
      }
    } else {
      streamsInternal.enqueueOwnedByteChunk(ctrl, u8);
    }
  }

  function streamDeliverClose(streamId) {
    const entry = detachStreamEntry(streamId);
    if (!entry) return;
    try { entry.controller.close(); } catch (_) {}
  }

  function streamDeliverError(streamId, err) {
    const entry = detachStreamEntry(streamId);
    if (!entry) return;
    try { entry.controller.error(err); } catch (_) {}
  }

  async function parseFormDataBody(bytes, contentType) {
    const ct = contentType ? contentType.toLowerCase() : "";
    if (ct.startsWith("multipart/form-data")) {
      const raw = bridge.decodeMultipart(contentType, bytes);
      return dataInternal.formDataFromEntries(raw);
    }
    if (ct.startsWith("application/x-www-form-urlencoded")) {
      const raw = bridge.decodeUrlencoded(bytes);
      return dataInternal.formDataFromEntries(raw);
    }
    throw new TypeError("Could not parse content as FormData (unsupported Content-Type)");
  }

  let responseMakeInternal;
  let responseMakeStreaming;

  class Response {
    #status = 200;
    #statusText = "";
    #headers;
    #url = "";
    #redirected = false;
    #type = "default";
    #body = null;
    #rawBytes = null;
    #hadBody = false;
    #bodyUsed = false;

    static {
      responseMakeInternal = (status, statusText, url, redirected, headerPairs, bodyBytesOrNull, respType) => {
        const r = new Response(INTERNAL_RESP_SKIP);
        r.#status = status;
        r.#statusText = statusText ?? "";
        r.#url = url ?? "";
        r.#redirected = Boolean(redirected);
        r.#type = respType ?? "default";
        r.#headers = dataInternal.headersMakeImmutableTrusted(headerPairs ?? []);
        if (bodyBytesOrNull !== null && bodyBytesOrNull !== undefined && !bridge.isNullBodyStatus(status)) {
          r.#rawBytes = bodyBytesOrNull instanceof Uint8Array
            ? bodyBytesOrNull
            : new Uint8Array(bodyBytesOrNull);
          r.#hadBody = true;
        } else {
          r.#body = null;
          r.#rawBytes = null;
          r.#hadBody = false;
        }
        return r;
      };
      responseMakeStreaming = (streamId, status, statusText, url, redirected, headerPairs, respType, signal) => {
        const r = new Response(INTERNAL_RESP_SKIP);
        r.#status = status;
        r.#statusText = statusText ?? "";
        r.#url = url ?? "";
        r.#redirected = Boolean(redirected);
        r.#type = respType ?? "default";
        r.#headers = dataInternal.headersMakeImmutableTrusted(headerPairs ?? []);
        if (!bridge.isNullBodyStatus(status)) {
          r.#body = createHostByteStream(streamId, signal ?? null);
          r.#hadBody = true;
        } else {
          r.#body = null;
          bridge.streamCancel(streamId, "null-body");
        }
        return r;
      };
    }

    constructor(body = null, init = undefined, _internal = undefined) {
      if (body === INTERNAL_RESP_SKIP) {
        return;
      }
      let status = 200;
      let statusText = "";
      let initHeaders = undefined;
      if (init !== undefined && init !== null) {
        if (typeof init !== "object") {
          throw new TypeError("Failed to construct 'Response': parameter 2 is not of type 'ResponseInit'.");
        }
        if (init.status !== undefined) {
          status = Number(init.status);
        }
        if (init.statusText !== undefined) {
          statusText = String(init.statusText);
        }
        if (init.headers !== undefined) {
          initHeaders = init.headers;
        }
      }
      if (!Number.isInteger(status) || status < 200 || status > 599) {
        throw new RangeError("Failed to construct 'Response': The status provided (" + status + ") is outside the range [200, 599].");
      }
      bridge.validateStatusText(statusText);
      if (body !== null && body !== undefined && bridge.isNullBodyStatus(status)) {
        throw new TypeError("Failed to construct 'Response': Response with null body status cannot have body");
      }
      this.#status = status;
      this.#statusText = statusText;
      this.#headers = new Headers(initHeaders);
      const extracted = _internal === INTERNAL_OWNED_BODY
        ? { stream: null, bytes: body, contentType: null }
        : extractBody(body, true);
      this.#body = extracted.stream;
      this.#rawBytes = extracted.bytes;
      this.#hadBody = extracted.stream !== null || extracted.bytes !== null;
      if (extracted.contentType !== null && !this.#headers.has("content-type")) {
        this.#headers.append("content-type", extracted.contentType);
      }
    }

    get type() { return this.#type; }
    get url() { return this.#url; }
    get redirected() { return this.#redirected; }
    get status() { return this.#status; }
    get ok() { return this.#status >= 200 && this.#status <= 299; }
    get statusText() { return this.#statusText; }
    get headers() { return this.#headers; }
    get body() {
      if (this.#body === null && this.#hadBody) {
        if (this.#rawBytes !== null) {
          this.#body = streamsInternal.createReadableStreamFromBytes(this.#rawBytes);
          this.#rawBytes = null;
        } else {
          this.#body = new ReadableStream({ start(c) { c.close(); } });
        }
      }
      return this.#body;
    }
    get bodyUsed() {
      return this.#bodyUsed || (this.#body !== null && streamsInternal.isReadableStreamDisturbed(this.#body));
    }

    clone() {
      if (this.bodyUsed || (this.#body !== null && streamsInternal.isReadableStreamLocked(this.#body))) {
        throw new TypeError("Failed to execute 'clone' on 'Response': Response body is already used");
      }
      let bodyClone = null;
      let rawClone = null;
      if (this.#body !== null) {
        const branches = this.#body.tee();
        this.#body = branches[0];
        bodyClone = branches[1];
      } else if (this.#rawBytes !== null) {
        rawClone = this.#rawBytes.slice();
      }
      const cloned = new Response(INTERNAL_RESP_SKIP);
      cloned.#status = this.#status;
      cloned.#statusText = this.#statusText;
      cloned.#url = this.#url;
      cloned.#redirected = this.#redirected;
      cloned.#type = this.#type;
      cloned.#headers = dataInternal.headersIsImmutable(this.#headers)
        ? dataInternal.headersMakeImmutableTrusted(dataInternal.headersGetRawEntries(this.#headers))
        : new Headers(this.#headers);
      cloned.#body = bodyClone;
      cloned.#rawBytes = rawClone;
      cloned.#hadBody = this.#hadBody;
      return cloned;
    }

    async bytes() {
      if (this.#body === null && this.#rawBytes !== null) {
        if (this.bodyUsed) throw new TypeError("Body has already been consumed");
        this.#bodyUsed = true;
        const u8 = this.#rawBytes;
        this.#rawBytes = null;
        return u8;
      }
      return await consumeBodyBytes(this.#body, () => { this.#bodyUsed = true; }, () => this.bodyUsed);
    }

    async arrayBuffer() {
      const u8 = await this.bytes();
      return u8.byteOffset === 0 && u8.byteLength === u8.buffer.byteLength
        ? u8.buffer
        : u8.slice().buffer;
    }

    async text() {
      if (this.#body === null && this.#rawBytes !== null) {
        if (this.bodyUsed) throw new TypeError("Body has already been consumed");
        this.#bodyUsed = true;
        const u8 = this.#rawBytes;
        this.#rawBytes = null;
        return UTF8_DEC.decode(u8);
      }
      return await consumeBodyText(this.#body, () => { this.#bodyUsed = true; }, () => this.bodyUsed);
    }

    async json() {
      if (this.#body === null && this.#rawBytes !== null) {
        if (this.bodyUsed) throw new TypeError("Body has already been consumed");
        this.#bodyUsed = true;
        const u8 = this.#rawBytes;
        this.#rawBytes = null;
        return bridge.parseJsonUtf8(u8);
      }
      const u8 = await consumeBodyBytes(this.#body, () => { this.#bodyUsed = true; }, () => this.bodyUsed, true);
      return bridge.parseJsonUtf8(u8);
    }

    async blob() {
      const u8 = await this.bytes();
      const rawCt = this.#headers.get("content-type");
      const ct = rawCt ? bridge.normalizeMimeType(rawCt) : "";
      return dataInternal.blobFromOwnedBytes(u8, ct);
    }

    async formData() {
      const u8 = await this.bytes();
      return await parseFormDataBody(u8, this.#headers.get("content-type"));
    }

    static error() {
      return responseMakeInternal(0, "", "", false, [], null, "error");
    }

    static redirect(url, status = 302) {
      if (__ibex_argc() < 1) {
        throw new TypeError("Failed to execute 'redirect' on 'Response': 1 argument required.");
      }
      const parsed = new URL(String(url));
      const st = Number(status);
      if (st !== 301 && st !== 302 && st !== 303 && st !== 307 && st !== 308) {
        throw new RangeError("Failed to execute 'redirect' on 'Response': Invalid status code " + st);
      }
      return responseMakeInternal(st, "", "", false, [["location", parsed.href]], null, "default");
    }

    static json(data, init = undefined) {
      const encoded = JSON.stringify(data);
      if (encoded === undefined) {
        throw new TypeError("Failed to execute 'json' on 'Response': Value is not JSON serializable");
      }
      const r = new Response(UTF8_ENC.encode(encoded), init, INTERNAL_OWNED_BODY);
      if (!r.#headers.has("content-type")) {
        r.#headers.set("content-type", "application/json");
      }
      return r;
    }

    get [Symbol.toStringTag]() { return "Response"; }
  }

  let requestIsRequest;
  let requestExtractSync;

  class Request {
    #method = "GET";
    #url = "";
    #headers;
    #signal;
    #redirect = "follow";
    #mode = "cors";
    #credentials = "same-origin";
    #cache = "default";
    #referrer = "about:client";
    #referrerPolicy = "";
    #integrity = "";
    #keepalive = false;
    #body = null;
    #bodyBytes = null;
    #bodyUsed = false;

    static {
      requestIsRequest = (v) => v !== null && v !== undefined && typeof v === "object" && (#method in v);
      requestExtractSync = (input, init) => {
        const req = (init === undefined && requestIsRequest(input))
          ? input
          : new Request(input, init, INTERNAL_BORROW_BODY);
        if (req.bodyUsed) {
          throw new TypeError("Failed to execute 'fetch': Request body has already been used.");
        }
        if (req.#body !== null && req.#bodyBytes === null) {
          throw new TypeError("Failed to execute 'fetch': Streaming Request bodies are not yet supported on sync transport.");
        }
        if (req.#body !== null || req.#bodyBytes !== null) {
          req.#bodyUsed = true;
        }
        return {
          method: req.#method,
          url: req.#url,
          headers: dataInternal.headersGetRawEntries(req.#headers),
          body: req.#bodyBytes,
          redirect: req.#redirect,
          signal: req.#signal,
        };
      };
    }

    constructor(input, init = undefined, _internal = undefined) {
      if (__ibex_argc() < 1) {
        throw new TypeError("Failed to construct 'Request': 1 argument required.");
      }
      let method = "GET";
      let url = "";
      let headers = new Headers();
      let signal = null;
      let redirect = "follow";
      let mode = "cors";
      let credentials = "same-origin";
      let cache = "default";
      let referrer = "about:client";
      let referrerPolicy = "";
      let integrity = "";
      let keepalive = false;
      let bodyStream = null;
      let bodyBytes = null;

      if (requestIsRequest(input)) {
        if (input.bodyUsed) {
          throw new TypeError("Failed to construct 'Request': Cannot construct a Request with a Request object that has already been used.");
        }
        method = input.#method;
        url = input.#url;
        headers = new Headers(input.#headers);
        signal = input.#signal;
        redirect = input.#redirect;
        mode = input.#mode;
        credentials = input.#credentials;
        cache = input.#cache;
        referrer = input.#referrer;
        referrerPolicy = input.#referrerPolicy;
        integrity = input.#integrity;
        keepalive = input.#keepalive;
        if ((input.#body !== null || input.#bodyBytes !== null) && (init === undefined || init === null || init.body === undefined)) {
          if (input.#body !== null && streamsInternal.isReadableStreamLocked(input.#body)) {
            throw new TypeError("Failed to construct 'Request': Request body is locked.");
          }
          bodyStream = input.#body;
          bodyBytes = input.#bodyBytes;
          input.#bodyUsed = true;
        }
      } else {
        const parsed = new URL(String(input));
        if (parsed.username !== "" || parsed.password !== "") {
          throw new TypeError("Failed to construct 'Request': Request cannot be constructed from a URL that includes credentials.");
        }
        url = parsed.href;
      }

      if (init !== undefined && init !== null) {
        if (typeof init !== "object") {
          throw new TypeError("Failed to construct 'Request': parameter 2 is not of type 'RequestInit'.");
        }
        if (init.method !== undefined) {
          method = bridge.parseHttpMethod(String(init.method));
        }
        if (init.headers !== undefined) {
          headers = new Headers(init.headers);
        }
        if (init.redirect !== undefined) {
          const r = String(init.redirect);
          if (r !== "follow" && r !== "error" && r !== "manual") {
            throw new TypeError("Failed to construct 'Request': invalid redirect mode '" + r + "'");
          }
          redirect = r;
        }
        if (init.mode !== undefined) mode = String(init.mode);
        if (init.credentials !== undefined) credentials = String(init.credentials);
        if (init.cache !== undefined) cache = String(init.cache);
        if (init.referrer !== undefined) referrer = String(init.referrer);
        if (init.referrerPolicy !== undefined) referrerPolicy = String(init.referrerPolicy);
        if (init.integrity !== undefined) integrity = String(init.integrity);
        if (init.keepalive !== undefined) keepalive = Boolean(init.keepalive);
        if ("signal" in init) {
          if (init.signal === null || init.signal === undefined) {
            signal = null;
          } else {
            coreInternal.signalCheckBrand(init.signal);
            signal = init.signal;
          }
        }
        if (init.body !== undefined && init.body !== null) {
          if (method === "GET" || method === "HEAD") {
            throw new TypeError("Failed to construct 'Request': Request with GET/HEAD method cannot have body.");
          }
          const extracted = extractBody(init.body, _internal !== INTERNAL_BORROW_BODY);
          bodyStream = extracted.stream;
          bodyBytes = extracted.bytes;
          if (extracted.contentType !== null && !headers.has("content-type")) {
            headers.append("content-type", extracted.contentType);
          }
        }
      }
      if ((method === "GET" || method === "HEAD") && (bodyStream !== null || bodyBytes !== null)) {
        throw new TypeError("Failed to construct 'Request': Request with GET/HEAD method cannot have body.");
      }

      this.#method = method;
      this.#url = url;
      this.#headers = headers;
      this.#signal = signal !== null ? AbortSignal.any([signal]) : coreInternal.createAbortSignal(false, undefined);
      this.#redirect = redirect;
      this.#mode = mode;
      this.#credentials = credentials;
      this.#cache = cache;
      this.#referrer = referrer;
      this.#referrerPolicy = referrerPolicy;
      this.#integrity = integrity;
      this.#keepalive = keepalive;
      this.#body = bodyStream;
      this.#bodyBytes = bodyBytes;
    }

    get method() { return this.#method; }
    get url() { return this.#url; }
    get headers() { return this.#headers; }
    get signal() { return this.#signal; }
    get redirect() { return this.#redirect; }
    get mode() { return this.#mode; }
    get credentials() { return this.#credentials; }
    get cache() { return this.#cache; }
    get referrer() { return this.#referrer; }
    get referrerPolicy() { return this.#referrerPolicy; }
    get integrity() { return this.#integrity; }
    get keepalive() { return this.#keepalive; }
    get body() {
      if (this.#body === null && this.#bodyBytes !== null) {
        this.#body = streamsInternal.createReadableStreamFromBytes(this.#bodyBytes);
      }
      return this.#body;
    }
    get bodyUsed() {
      return this.#bodyUsed || (this.#body !== null && streamsInternal.isReadableStreamDisturbed(this.#body));
    }

    clone() {
      if (this.bodyUsed || (this.#body !== null && streamsInternal.isReadableStreamLocked(this.#body))) {
        throw new TypeError("Failed to execute 'clone' on 'Request': Request body is already used");
      }
      let bodyClone = null;
      if (this.#body !== null) {
        const branches = this.#body.tee();
        this.#body = branches[0];
        bodyClone = branches[1];
      }
      const cloned = new Request(this.#url, {
        method: this.#method,
        headers: this.#headers,
        redirect: this.#redirect,
        mode: this.#mode,
        credentials: this.#credentials,
        cache: this.#cache,
        referrer: this.#referrer,
        referrerPolicy: this.#referrerPolicy,
        integrity: this.#integrity,
        keepalive: this.#keepalive,
        signal: this.#signal,
      });
      cloned.#body = bodyClone;
      cloned.#bodyBytes = this.#bodyBytes ? this.#bodyBytes.slice() : null;
      return cloned;
    }

    async bytes() {
      if (this.#body === null && this.#bodyBytes !== null) {
        if (this.bodyUsed) throw new TypeError("Body has already been consumed");
        this.#bodyUsed = true;
        return this.#bodyBytes.slice();
      }
      return await consumeBodyBytes(this.#body, () => { this.#bodyUsed = true; }, () => this.bodyUsed);
    }

    async arrayBuffer() {
      const u8 = await this.bytes();
      return u8.byteOffset === 0 && u8.byteLength === u8.buffer.byteLength
        ? u8.buffer
        : u8.slice().buffer;
    }

    async text() {
      if (this.#body === null && this.#bodyBytes !== null) {
        if (this.bodyUsed) throw new TypeError("Body has already been consumed");
        this.#bodyUsed = true;
        return UTF8_DEC.decode(this.#bodyBytes);
      }
      return await consumeBodyText(this.#body, () => { this.#bodyUsed = true; }, () => this.bodyUsed);
    }

    async json() {
      if (this.#body === null && this.#bodyBytes !== null) {
        if (this.bodyUsed) throw new TypeError("Body has already been consumed");
        this.#bodyUsed = true;
        return bridge.parseJsonUtf8(this.#bodyBytes);
      }
      const u8 = await consumeBodyBytes(this.#body, () => { this.#bodyUsed = true; }, () => this.bodyUsed, true);
      return bridge.parseJsonUtf8(u8);
    }

    async blob() {
      const u8 = await this.bytes();
      const rawCt = this.#headers.get("content-type");
      const ct = rawCt ? bridge.normalizeMimeType(rawCt) : "";
      return dataInternal.blobFromOwnedBytes(u8, ct);
    }

    async formData() {
      const u8 = await this.bytes();
      return await parseFormDataBody(u8, this.#headers.get("content-type"));
    }

    get [Symbol.toStringTag]() { return "Request"; }
  }

  globalThis.Response = Response;
  globalThis.Request = Request;

  return {
    responseMakeInternal,
    responseMakeStreaming,
    streamDeliverChunk,
    streamDeliverClose,
    streamDeliverError,
    requestExtractSync,
    headersMakeImmutable: dataInternal.headersMakeImmutable,
    headersMakeImmutableTrusted: dataInternal.headersMakeImmutableTrusted,
    headersGetRawEntries: dataInternal.headersGetRawEntries,
    blobIsBlob: dataInternal.blobIsBlob,
    blobGetBytes: dataInternal.blobGetBytes,
  };
}
