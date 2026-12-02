# Inherited property caches return another receiver’s value and preserve stale misses

**Status:** Closed
**Resolution:** Segregated non-default prototypes onto per-prototype root shapes and marked prototype chains with SHAPE_FLAG_IS_PROTO to invalidate proto/absent PICs on structural mutations.
**Systems:** VM, Object model
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified by running two reads through one compiled `function read(o){const v=o.x;return v;}`. Create `a={k:0}` and `b={k:0}`, set their prototypes to `{x:1}` and `{x:2}` respectively, then log `read(a),read(b)`. ibex prints `1 1` and Node prints `1 2`. In a second run, warm a miss on `a`, assign `a`’s existing prototype an `x` of `5`, and read again. ibex still returns `undefined`.

`crates/ibex-vm/src/object.rs:644` caches a holder or an absent result by receiver shape and realm epoch. The dispatch hit at `crates/ibex-vm/src/dispatch.c:696` does not establish that this receiver has that prototype chain. An ordinary property addition on an existing prototype at `object.rs:759` also leaves the epoch unchanged.

Guard inherited hits and misses by the actual prototype chain and invalidate them when its lookup result changes. Exercise same-shaped receivers, an intermediate prototype gaining a property, and deletion.

Reviewed at `ce00904`.
