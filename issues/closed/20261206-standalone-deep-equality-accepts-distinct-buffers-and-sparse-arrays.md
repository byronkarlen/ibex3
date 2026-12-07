# Standalone deep equality can report distinct buffers and arrays as equal

**Status:** Closed
**Resolution:** Checked own-index presence on sparse arrays and raw byte contents on ArrayBuffer/SharedArrayBuffer in crates/ibex-standalone/js/cli_utils.js for isDeepStrictEqual and assert.deepStrictEqual.
**Systems:** Standalone CLI, Assertions
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** General review
**Verification:** Compared node:util inside a built cli-profile executable with Node.

Comparing `[,]` with `[undefined]` using `isDeepStrictEqual` returned true in the packaged CLI. Comparing one-byte ArrayBuffers holding 1 and 2 also returned true. Node returned false in both cases. The same helper backs the standalone deep assertion, so application checks can silently pass.

Lines 24–27 compare array values without testing slot presence. A bare ArrayBuffer reaches the enumerable-key fallback at lines 39–47 and its bytes are never compared. Cover sparse slots and buffer contents through both public interfaces. [Standalone equality and assertions](../../crates/ibex-standalone/js/cli_utils.js)
