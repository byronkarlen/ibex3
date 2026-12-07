# Constructing a Request with an explicit null body loses the original POST payload

**Status:** Closed
**Resolution:** Treated init.body === null consistently with undefined as nullable BodyInit? in crates/ibex-web-core/js/web_fetch_http.js so inherited POST bodies transfer and mark the source bodyUsed.
**Systems:** Web Core, Fetch
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** General review
**Verification:** Ran Request construction and body consumption in the built agent and Node without sending a request.

Create a POST Request with body `"payload"`, then construct `new Request(original,{body:null})`. Reading the new request returned an empty string and `original.bodyUsed` stayed false in Ibex. Node returned `"payload"` and marked the original body used.

Lines 527–535 transfer the source body only for an omitted or undefined initializer body. Line 577 also excludes null from the branch that creates a replacement. Treat the null initializer consistently with the Fetch constructor's nullable body semantics and check the new payload and source consumption together. [Request constructor](../../crates/ibex-web-core/js/web_fetch_http.js)
