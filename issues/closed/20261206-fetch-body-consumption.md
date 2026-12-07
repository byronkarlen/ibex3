# Fetch body readers disagree with the exposed stream about consumption

**Status:** Closed
**Resolution:** Kept null Response/Request bodies unused across reads and synchronized byte-backed Request/Response shortcuts with consumed locked ReadableStream state.
**Systems:** Web core, Fetch, Streams
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06

In the web-enabled VM, after `await r.text()` on either `new Response(null)` or a bodyless GET request, `r.bodyUsed` is true and `await r.arrayBuffer()` throws. Node keeps `bodyUsed` false and returns an empty buffer on the second read.

A byte-backed POST request shows the converse. Given `new Request("https://example.org/", {method:"POST", body:"abc"})`, `await r.text()` returns `"abc"`, then `r.body.getReader().read()` returns all three bytes again. Node rejects the reader because the stream has already been consumed.

Both body helpers mark a null stream as used. The request's byte shortcut marks the flag but retains the bytes from which the getter can create a fresh stream. Preserve the empty-body distinction and make the shortcut and stream represent the same consumption state. Test both orders of access. [Body helpers](../crates/ibex-web-core/js/web_fetch_http.js#L54) · [Request stream getter](../crates/ibex-web-core/js/web_fetch_http.js#L592) · [Request readers](../crates/ibex-web-core/js/web_fetch_http.js#L630)

Reviewed at `9bce902`.
