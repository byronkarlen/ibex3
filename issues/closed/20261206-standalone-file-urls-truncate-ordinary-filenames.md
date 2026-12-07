# Standalone file URL conversion drops everything after a hash or question mark in the filename

**Status:** Closed
**Resolution:** Percent-encoded path segments including #, ?, and ~ in pathToFileURL and validated/decoded file URLs in crates/ibex-standalone/js/cli_fs_path.js matching Node.
**Systems:** Standalone CLI, node:url
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** General review
**Verification:** Ran the packaged native CLI and compared the same paths with Node.

Round-tripping `/tmp/Chapter #4.md` through `fileURLToPath(pathToFileURL(path))` returned `/tmp/Chapter `. A filename ending in `why?.md` came back as `why`. Node preserved both original names.

At lines 127–134 the shim uses `encodeURI` on the path, which leaves `#` and `?` available to the URL parser as fragment and query delimiters. Encode the filesystem path as path components and exercise both characters through the exported module. [Standalone URL shim](../../crates/ibex-standalone/js/cli_fs_path.js)
