# Functions with more than 256 property sites reuse a cache for unrelated names

**Status:** Closed
**Resolution:** Fall back to uncached LoadStr + GetByVal/PutByVal beyond 256 inline cache slots per function
**Systems:** Compiler, VM, Property caches
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified on generated ordinary JS through `ibex3c` and `ibex3`. In one function initialize `let acc=0`, emit `acc+=o.k0||0;` through `acc+=o.k259||0;` as 260 individual statements, then return `acc`. Call it with `{k255:3,k259:7}`. ibex returns `15`. Node returns `10`. Only two properties exist on the receiver.

`crates/ibex-compile/src/lower.rs:258` saturates the site ID at 255. After that point property names share a cache. The hit path at `crates/ibex-vm/src/dispatch.c:680` checks the receiver shape and uses the stored slot without checking the name. Give overflowing sites an uncached path, a separate cache, or a guard covering the property identity. Exercise reads and writes immediately before and beyond the site limit.

Reviewed at `ce00904`.
