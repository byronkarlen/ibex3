# Concurrent AOT builds of the same module delete one another’s compiler input

**Status:** Closed
**Resolution:** Allocate unique create_new temp C sources per AOT invocation with RAII TempFileGuard cleanup.
**Systems:** AOT compiler, Build, Concurrency
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified with two calls to the public `compile_aot_binary` API in one process, using identical bytecode and different executable output paths. Pause the first Clang invocation just before it opens its C input, let the second compilation finish, then release the first. The second returned `Ok(())`. The first returned a Clang `no such file or directory` error for its generated C input. Both builds succeed individually.

`crates/ibex-aot/src/lib.rs:225` chooses the temporary filename using just the process ID and bytecode hash. Line 280 removes that shared path when either build completes. Give each invocation its own temporary file and manage cleanup for its lifetime, including compiler discovery and invocation failures. Exercise overlapping calls with the same bytecode and distinct outputs.

Reviewed on the native AOT branch at `f6fa802`.
