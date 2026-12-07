# Standalone Buffer emits standard Base64 and rejects valid Base64URL input

**Status:** Closed
**Resolution:** Kept base64 and base64url distinct in crates/ibex-standalone/js/cli_core.js with unpadded URL-safe encoding and lookup-table decoding matching Node.
**Systems:** Standalone CLI, Buffer encoding
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** LLP 1184 review
**LLP 1184 lenses:** Asymmetric pairs · Numeric narrowing, Unicode slicing and escaping
**Verification:** Ran a packaged CLI and compared both conversion directions with Node.

For bytes `fb ff`, `Buffer.toString("base64url")` returned `+/8=`. Node returned the URL-safe, unpadded `-_8`. Giving the latter spelling to the Ibex decoder raised InvalidCharacterError, while Node decoded the original two bytes.

The shim normalizes both encoding names onto the same standard Base64 implementation. Preserve the selected alphabet and padding behavior in both directions. [Standalone Buffer, lines 57–74 and 149–152](../../crates/ibex-standalone/js/cli_core.js)
