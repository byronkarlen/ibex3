# Embedded asset directories lose their empty children in standalone executables

**Status:** Closed
**Resolution:** Serialized and restored empty directory entries in the standalone VFS trailer (crates/ibex-standalone/src/vfs.rs, trailer.rs) and included directories in readdirSync/existsSync/statSync.
**Systems:** Standalone packaging, Virtual filesystem
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** General review
**Verification:** Built and ran a native cli-profile executable with a directory passed to --embed.

Package an assets directory containing a file named `marker` and an empty directory named `empty`. In the executable, `fs.existsSync` returned true for the mounted marker and false for its sibling directory. The builder reported a successful embed.

The packer records directory entries during traversal but serializes only files. Decoding reconstructs parent directories from file paths, so an empty subtree disappears. Carry empty directory records across the package boundary and check `existsSync`, `statSync` and directory listing in the final executable. [Virtual filesystem](../../crates/ibex-standalone/src/vfs.rs) · [Executable trailer](../../crates/ibex-standalone/src/trailer.rs)
