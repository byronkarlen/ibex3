# The standalone StringDecoder corrupts UTF-8 characters split between chunks

**Status:** Closed
**Resolution:** Reimplemented StringDecoder in crates/ibex-standalone/js/cli_utils.js with streaming UTF-8 TextDecoder and base64/utf16le carry buffering across write() and end() calls.
**Systems:** Standalone CLI, Stream decoding
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** General review
**Verification:** Built a cli-profile executable and compared its node:string_decoder output with Node.

Pass bytes `e2 82` to a UTF-8 StringDecoder's `write()` and byte `ac` to `end()`. The packaged CLI returned one replacement character from each call. Node returned an empty first string and then `€`. This changes text read from streams at ordinary chunk boundaries.

Lines 320–323 convert each buffer independently. Preserve the unfinished sequence between calls and flush it on `end()`. Include complete characters, split characters and an incomplete final sequence. [Standalone decoder](../../crates/ibex-standalone/js/cli_utils.js)
