// Shared WPT-derived differential spec vectors executed identically on BOTH
// `ibex3` (`ibex-web-core --all-features`) AND Node.js v24+.
// Exports `runAll()` returning a JSON-serializable object of results.

function catchKind(fn) {
  try {
    fn();
    return "OK";
  } catch (e) {
    if (e instanceof DOMException) return "DOM:" + e.name;
    return e && e.name ? e.name : String(e);
  }
}

async function catchKindAsync(fn) {
  try {
    await fn();
    return "OK";
  } catch (e) {
    if (e instanceof DOMException) return "DOM:" + e.name;
    return e && e.name ? e.name : String(e);
  }
}

export async function runAll() {
  const out = {};

  // ---- Tier 1: Event, CustomEvent, EventTarget, AbortController/Signal, Performance ----
  {
    const ev = new Event("ping", { bubbles: true, cancelable: true, composed: true });
    ev.preventDefault();
    const ce = new CustomEvent("custom");
    const ce2 = new CustomEvent("custom2", { detail: { x: 42 } });

    class SubTarget extends EventTarget {
      constructor() { super(); this.tag = "sub"; }
    }
    const target = new SubTarget();
    const log = [];
    const fn = (e) => { log.push("fn:" + e.type + ":" + e.isTrusted); };
    target.addEventListener("a", fn);
    target.addEventListener("a", fn); // duplicate suppressed
    target.addEventListener("a", fn, { capture: true }); // capture distinct
    target.addEventListener("a", (e) => { log.push("once"); }, { once: true });
    target.addEventListener("a", (e) => { e.preventDefault(); log.push("passive:" + e.defaultPrevented); }, { passive: true });
    const objListener = { handleEvent(e) { log.push("obj:" + e.type); } };
    target.addEventListener("a", objListener);
    const acL = new AbortController();
    target.addEventListener("a", () => { log.push("sig"); }, { signal: acL.signal });
    acL.abort();
    const evA = new Event("a", { cancelable: true });
    target.dispatchEvent(evA);
    target.dispatchEvent(new Event("a"));

    // Re-entrant dispatch throws (WHATWG: DOMException InvalidStateError; Node: ERR_EVENT_RECURSION)
    let reentrantThrew = false;
    const t2 = new EventTarget();
    const evRe = new Event("re");
    t2.addEventListener("re", () => {
      reentrantThrew = catchKind(() => t2.dispatchEvent(evRe)) !== "OK";
    });
    t2.dispatchEvent(evRe);

    // stopImmediatePropagation
    const sip = [];
    const t3 = new EventTarget();
    t3.addEventListener("x", (e) => { sip.push(1); e.stopImmediatePropagation(); });
    t3.addEventListener("x", () => { sip.push(2); });
    t3.dispatchEvent(new Event("x"));

    // AbortSignal.any() mark-before-fire reason stability
    const a1 = new AbortController();
    const a2 = new AbortController();
    const anySig = AbortSignal.any([a1.signal, a2.signal]);
    let seenDuringListener = null;
    a1.signal.addEventListener("abort", () => {
      a2.abort("second");
      seenDuringListener = anySig.aborted + ":" + anySig.reason;
    });
    a1.abort("first");

    const preAborted = AbortSignal.abort();

    out.tier1 = {
      evProps: [ev.type, ev.bubbles, ev.cancelable, ev.composed, ev.defaultPrevented, ev.isTrusted],
      ceDetailNull: ce.detail === null,
      ce2Detail: ce2.detail.x,
      callWithoutNew: [
        catchKind(() => Event("x")),
        catchKind(() => CustomEvent("x")),
        catchKind(() => EventTarget()),
        catchKind(() => AbortController()),
      ],
      missingArgs: [
        catchKind(() => new Event()),
        catchKind(() => new CustomEvent()),
      ],
      inheritance: [
        target instanceof EventTarget,
        a1.signal instanceof EventTarget,
        performance instanceof EventTarget,
      ],
      log,
      reentrantThrew,
      sip,
      anyMarkBeforeFire: [seenDuringListener, anySig.reason],
      preAborted: [preAborted.aborted, preAborted.reason instanceof DOMException, preAborted.reason.name],
    };
  }

  // ---- Tier 2A: Headers ----
  {
    const h = new Headers([
      ["X-Test", "  one \t "],
      ["x-test", "two"],
      ["Set-Cookie", "a=1"],
      ["set-cookie", "b=2"],
      ["Accept", "text/plain"],
    ]);
    const hFromObj = new Headers({ "B-Key": "2", "a-key": "1" });
    const hClone = new Headers(h);
    hClone.set("x-test", "replaced");
    hClone.delete("set-cookie");

    class SubHeaders extends Headers {}
    const sh = new SubHeaders([["X-Sub", "ok"]]);

    out.headers = {
      getCombined: h.get("X-TEST"),
      hasCase: [h.has("accept"), h.has("missing")],
      setCookies: h.getSetCookie(),
      entries: Array.from(h.entries()),
      keys: Array.from(h.keys()),
      values: Array.from(h.values()),
      fromObj: Array.from(hFromObj.entries()),
      cloneAfterMut: [hClone.get("x-test"), hClone.getSetCookie(), h.get("x-test")],
      sub: [sh instanceof Headers, sh instanceof SubHeaders, sh.get("x-sub")],
      invalid: [
        catchKind(() => new Headers([["bad name", "v"]])),
        catchKind(() => new Headers([["", "v"]])),
        catchKind(() => new Headers([["X-Bad", "a\r\nb"]])),
        catchKind(() => new Headers([["X-Bad", "a\0b"]])),
        catchKind(() => new Headers([["X-Bad", "\u0100"]])),
        catchKind(() => h.set("bad:name", "1")),
      ],
    };
  }

  // ---- Tier 2B: Blob & File ----
  {
    const src = new Uint8Array([65, 66, 67, 68]); // "ABCD"
    const b = new Blob([src, "ef"], { type: "Text/Plain; charset=utf-8" });
    src[0] = 90; // mutate caller buffer — Blob must retain snapshot!
    const sliced = b.slice(1, -1, "APPLICATION/OCTET-STREAM");
    const bigEndSlice = b.slice(1, 999);
    const emptySlice = b.slice(5, 2);
    const badType = new Blob(["hi"], { type: "text/plain\u007f" });
    const leTrans = new Blob(["a\r\nb\nc"], { endings: "transparent" });
    const leNative = new Blob(["a\r\nb\nc"], { endings: "native" });
    const f = new File(["hello"], "greet.txt", { type: "text/plain", lastModified: 1700000000000 });

    const streamBytes = [];
    for await (const c of b.stream()) {
      for (const byte of c) streamBytes.push(byte);
    }

    out.blob = {
      sizeAndType: [b.size, b.type],
      text: await b.text(),
      bytes: Array.from(await b.bytes()),
      abLen: (await b.arrayBuffer()).byteLength,
      sliced: [sliced.size, sliced.type, await sliced.text(), bigEndSlice.size, await bigEndSlice.text()],
      emptySlice: [emptySlice.size, await emptySlice.text()],
      badType: badType.type,
      endings: [await leTrans.text(), await leNative.text()],
      invalidEndings: catchKind(() => new Blob(["x"], { endings: "bogus" })),
      file: [f instanceof Blob, f instanceof File, f.name, f.size, f.type, f.lastModified, await f.text()],
      streamBytes,
    };
  }

  // ---- Tier 2C: FormData ----
  {
    const fd = new FormData();
    fd.append("a", "1");
    fd.append("b", "2");
    fd.append("a", "3");
    const getAllBefore = fd.getAll("a");
    fd.set("a", "9"); // replaces first "a" in-place, removes second "a"
    const entriesAfterSet = Array.from(fd.entries());
    fd.append("up", new Blob(["xyz"], { type: "text/plain" }));
    fd.append("named", new Blob(["123"], { type: "application/octet-stream" }), "doc.bin");
    const upVal = fd.get("up");
    const namedVal = fd.get("named");
    fd.delete("b");

    out.formData = {
      getAllBefore,
      entriesAfterSet,
      hasAfterDelete: [fd.has("a"), fd.has("b")],
      upFile: [upVal instanceof File, upVal.name, upVal.type, await upVal.text()],
      namedFile: [namedVal instanceof File, namedVal.name, namedVal.type, await namedVal.text()],
      strWithFilenameErr: catchKind(() => fd.append("k", "v", "bad.txt")),
    };
  }

  // ---- Tier 2D: WHATWG Streams ----
  {
    // 1. Default ReadableStream + tee + async iteration + ReadableStream.from
    const rs = new ReadableStream({
      start(c) {
        c.enqueue("a");
        c.enqueue("b");
        c.enqueue("c");
        c.close();
      },
    });
    const [t1, t2] = rs.tee();
    const teeA = [];
    for await (const x of t1) teeA.push(x);
    const r2 = t2.getReader();
    const lockedWhileRead = t2.locked;
    const teeB = [];
    while (true) {
      const { value, done } = await r2.read();
      if (done) break;
      teeB.push(value);
    }
    await r2.closed;
    r2.releaseLock();

    const fromArr = [];
    for await (const x of ReadableStream.from([10, 20, 30])) fromArr.push(x);

    // 2. preventCancel on values()
    let cancelled = false;
    const rsPC = new ReadableStream({
      start(c) { c.enqueue(1); c.enqueue(2); c.close(); },
      cancel() { cancelled = true; },
    });
    const pcVals = [];
    for await (const x of rsPC.values({ preventCancel: true })) {
      pcVals.push(x);
      break;
    }
    const afterBreakCancel = cancelled;
    const restReader = rsPC.getReader();
    const restVal = (await restReader.read()).value;
    restReader.releaseLock();

    // 3. Byte ReadableStream + BYOB reader
    const byteRs = new ReadableStream({
      type: "bytes",
      pull(controller) {
        const payload = new Uint8Array([1, 2, 3, 4, 5]);
        if (controller.byobRequest) {
          const v = controller.byobRequest.view;
          const n = Math.min(v.byteLength, payload.byteLength);
          v.set(payload.subarray(0, n));
          controller.byobRequest.respond(n);
        } else {
          controller.enqueue(payload);
        }
        controller.close();
      },
    });
    const byobReader = byteRs.getReader({ mode: "byob" });
    const byobRes = await byobReader.read(new Uint8Array(3));
    const byobBytes = Array.from(byobRes.value);
    const byobDone = (await byobReader.read(new Uint8Array(3))).done;

    // 4. WritableStream + TransformStream + pipeThrough + pipeTo
    const written = [];
    const ws = new WritableStream({
      write(chunk) { written.push(chunk); },
      close() { written.push("<CLOSED>"); },
    });
    const tf = new TransformStream({
      transform(chunk, controller) {
        controller.enqueue(String(chunk).toUpperCase());
      },
      flush(controller) {
        controller.enqueue("!");
      },
    });
    const srcRs = new ReadableStream({
      start(c) { c.enqueue("hi"); c.enqueue("world"); c.close(); },
    });
    await srcRs.pipeThrough(tf).pipeTo(ws);

    // 5. pipeTo with AbortSignal
    const pipeAc = new AbortController();
    pipeAc.abort("stop-pipe");
    const abortedSrc = new ReadableStream({ start(c) { c.enqueue("x"); } });
    const abortedDst = new WritableStream({});
    let pipeAbortErr = "OK";
    try {
      await abortedSrc.pipeTo(abortedDst, { signal: pipeAc.signal });
    } catch (e) {
      pipeAbortErr = String(e);
    }

    // 6. Queuing strategies
    const blqs = new ByteLengthQueuingStrategy({ highWaterMark: 16 });
    const cqs = new CountQueuingStrategy({ highWaterMark: 4 });

    out.streams = {
      teeA,
      teeB,
      lockedWhileRead,
      unlockedAfterRelease: t2.locked,
      fromArr,
      preventCancel: [pcVals, afterBreakCancel, restVal],
      byob: [byobBytes, byobDone],
      piped: written,
      pipeAbortErr,
      strategies: [blqs.highWaterMark, blqs.size(new Uint8Array(7)), cqs.highWaterMark, cqs.size("any")],
    };
  }

  // ---- Tier 2E: Request & Response ----
  {
    const req = new Request("https://example.com/api", {
      method: "post",
      headers: { "X-Req": "yes" },
      body: "hello world",
    });
    const reqClone = req.clone();
    const reqClone2 = reqClone.clone();
    const reqText1 = await req.text();
    const reqText2 = await reqClone.text();
    const reqAbLen = (await reqClone2.arrayBuffer()).byteLength;

    // FormData multipart roundtrip through Request
    const fdReq = new FormData();
    fdReq.append("field", "value1");
    fdReq.append("file", new Blob(["bin-data"], { type: "text/plain" }), "f.txt");
    const mpReq = new Request("https://example.com/upload", { method: "POST", body: fdReq });
    const mpCTStarts = mpReq.headers.get("content-type").startsWith("multipart/form-data; boundary=");
    const mpParsed = await mpReq.formData();
    const mpField = mpParsed.get("field");
    const mpFile = mpParsed.get("file");

    // URLSearchParams roundtrip through Response
    const usp = new URLSearchParams([["k", "v 1"], ["k", "v2"]]);
    const uspResp = new Response(usp);
    const uspCT = uspResp.headers.get("content-type");
    const uspFd = await uspResp.formData();

    // Response constructors, static helpers, clone, bodyUsed
    const rJson = Response.json({ ok: true, n: 7 }, { status: 201, headers: { "X-Extra": "1" } });
    const rJsonClone = rJson.clone();
    const rJsonBody1 = await rJson.json();
    const rJsonBody2 = await rJsonClone.text();
    const rErr = Response.error();
    const rRedir = Response.redirect("https://example.com/next", 307);

    out.http = {
      reqBasics: [req.method, req.url, req.headers.get("x-req"), req.bodyUsed, reqClone.bodyUsed, req.body instanceof ReadableStream],
      reqTexts: [reqText1, reqText2, reqAbLen, (await new Response("abc").arrayBuffer()).byteLength],
      reqErrors: [
        catchKind(() => new Request("https://example.com/", { method: "GET", body: "nope" })),
        catchKind(() => new Request("https://example.com/", { method: "HEAD", body: "nope" })),
        catchKind(() => new Request("https://example.com/", { method: "CONNECT" })),
        catchKind(() => new Request("https://example.com/", { method: "TRACE" })),
      ],
      multipartRoundtrip: [mpCTStarts, mpField, mpFile instanceof File, mpFile.name, await mpFile.text()],
      urlencodedRoundtrip: [uspCT, uspFd.getAll("k")],
      respJson: [rJson.status, rJson.ok, rJson.headers.get("content-type"), rJsonBody1.ok, rJsonBody1.n, rJsonBody2],
      respError: [rErr.type, rErr.status, rErr.ok, catchKind(() => rErr.headers.set("x", "1"))],
      respRedirect: [rRedir.status, rRedir.headers.get("location"), catchKind(() => rRedir.headers.set("x", "1"))],
      respErrors: [
        catchKind(() => new Response("x", { status: 204 })),
        catchKind(() => new Response("x", { status: 205 })),
        catchKind(() => new Response("x", { status: 304 })),
        catchKind(() => new Response(null, { status: 199 })),
        catchKind(() => new Response(null, { status: 600 })),
        catchKind(() => Response.redirect("https://example.com/", 200)),
      ],
      doubleConsumeErr: await catchKindAsync(() => rJson.text()),
    };
  }

  // ---- Tier 3: MessageEvent, CloseEvent, WebSocket validation ----
  {
    const me = new MessageEvent("message", { data: "hi", origin: "wss://example.com", lastEventId: "7" });
    const ce = new CloseEvent("close", { wasClean: true, code: 1000, reason: "bye" });

    out.websocket = {
      me: [me instanceof Event, me.type, me.data, me.origin, me.lastEventId, me.source === null, me.ports.length],
      ce: [ce instanceof Event, ce.type, ce.wasClean, ce.code, ce.reason],
      validationErrors: [
        catchKind(() => new WebSocket("ws://example.com/chat#frag")),
        catchKind(() => new WebSocket("ftp://example.com/chat")),
        catchKind(() => new WebSocket("ws://example.com/chat", ["dup", "dup"])),
        catchKind(() => new WebSocket("ws://example.com/chat", ["bad proto"])),
      ],
    };
  }

  return out;
}
