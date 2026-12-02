# The issue checker reports success for an explicitly named file it never opens

**Status:** Closed
**Resolution:** resolve explicitly passed issue paths against the filesystem so untracked files are validated and missing explicit paths fail
**Systems:** Filesystem issues, Tooling
**Severity:** P3
**Author:** Codex
**Date:** 2026-12-02

Verified in a temporary Git repository. Create `issues/20261202-worker.md` with `Status: Broken` and missing metadata. Before staging, `node scripts/issue.mjs check issues/20261202-worker.md --fix` exits zero with `0 issues scanned` and `Issue format passed.` Staging the identical file makes `check` report four problems. `issue new` ordinarily leaves its output untracked.

`trackedIssuePaths` at `scripts/issue.mjs:654` lists only index entries. Even an explicit path at line 671 is intersected with that list. Validate explicitly requested issue files against the filesystem, or report a clear error for a path that was skipped. Exercise the normal `new` followed by a scoped `check` workflow before staging.

Reviewed at `ce00904`.
