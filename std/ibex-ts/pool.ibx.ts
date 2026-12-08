// @ibex/std/pool — Headerless per-phase byte pool & generational ABA-safe SlotPool (LLP 0020.018 §3.4).
// @ref LLP 0020.018#34-pure-certified-application-standard-library-ibexstd

import {
    certify,
    decreases,
    invariant,
    requires,
    type In,
    type InOut,
    type Out,
    type StrSlice,
    type Value,
    type i32,
} from "@ibex/prelude";

/** Byte range handle `(off, len)` inside a caller-owned per-phase `Uint8Array` byte pool. */
export type ByteSpan = Value<{
    readonly off: i32;
    readonly len: i32;
}>;

/** Result of a monotonic byte-pool push or checked copy with threaded `next` cursor. */
export type PoolAlloc = Value<{
    readonly ok: boolean;
    readonly off: i32;
    readonly len: i32;
    readonly next: i32;
}>;

/** Validate that `span` lies completely inside `pool[0..pool.length)`. */
export function poolSpanOk(pool: In<Uint8Array>, span: ByteSpan): boolean {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    return (
        span.off >= 0 &&
        span.len >= 0 &&
        span.off <= pool.length &&
        span.len <= pool.length - span.off
    );
}

/** Append `src[start..end)` into `pool` at `cursor`, returning `{ ok: false, next: cursor }` on overflow. */
export function poolPushBytes(
    pool: InOut<Uint8Array>,
    cursor: i32,
    src: In<Uint8Array>,
    start: i32,
    end: i32,
): PoolAlloc {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (start < 0 || start > end || end > src.length) {
        return { ok: false, off: 0, len: 0, next: cursor };
    }
    const n: i32 = end - start;
    if (cursor < 0 || cursor > pool.length || n > pool.length - cursor) {
        return { ok: false, off: 0, len: 0, next: cursor };
    }
    const dstEnd: i32 = (cursor + n) | 0;
    if (dstEnd < cursor || dstEnd > pool.length) {
        return { ok: false, off: 0, len: 0, next: cursor };
    }
    let s: i32 = start;
    let d: i32 = cursor;
    while (s < end && d < dstEnd) {
        invariant(start <= s && s <= end && cursor <= d && d <= dstEnd);
        decreases(end - s);
        pool[d] = src[s];
        s = s + 1;
        d = d + 1;
    }
    return { ok: true, off: cursor, len: n, next: dstEnd };
}

/** Append a `StrSlice` into `pool` at `cursor`, returning `{ ok: false, next: cursor }` on overflow. */
export function poolPushSlice(
    pool: InOut<Uint8Array>,
    cursor: i32,
    src: StrSlice,
): PoolAlloc {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    const n: i32 = src.length;
    if (cursor < 0 || cursor > pool.length || n > pool.length - cursor) {
        return { ok: false, off: 0, len: 0, next: cursor };
    }
    const dstEnd: i32 = (cursor + n) | 0;
    if (dstEnd < cursor || dstEnd > pool.length) {
        return { ok: false, off: 0, len: 0, next: cursor };
    }
    let i: i32 = 0;
    let d: i32 = cursor;
    while (i < n && d < dstEnd) {
        invariant(0 <= i && i <= n && cursor <= d && d <= dstEnd);
        decreases(n - i);
        pool[d] = src[i];
        i = i + 1;
        d = d + 1;
    }
    return { ok: true, off: cursor, len: n, next: dstEnd };
}

/** Compare a stored `ByteSpan` against `other[start..end)`. Returns `false` if either range is out of bounds. */
export function poolSpanEqRange(
    pool: In<Uint8Array>,
    span: ByteSpan,
    other: In<Uint8Array>,
    start: i32,
    end: i32,
): boolean {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (
        span.off < 0 ||
        span.len < 0 ||
        span.off > pool.length ||
        span.len > pool.length - span.off
    ) {
        return false;
    }
    if (start < 0 || start > end || end > other.length) {
        return false;
    }
    const n: i32 = end - start;
    if (span.len !== n) {
        return false;
    }
    const pEnd: i32 = (span.off + span.len) | 0;
    if (pEnd < span.off || pEnd > pool.length) {
        return false;
    }
    let p: i32 = span.off;
    let q: i32 = start;
    while (p < pEnd && q < end) {
        invariant(span.off <= p && p <= pEnd && start <= q && q <= end);
        decreases(pEnd - p);
        if (pool[p] !== other[q]) {
            return false;
        }
        p = p + 1;
        q = q + 1;
    }
    return true;
}

/** Compare a stored `ByteSpan` against a `StrSlice`. */
export function poolSpanEqSlice(
    pool: In<Uint8Array>,
    span: ByteSpan,
    other: StrSlice,
): boolean {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (
        span.off < 0 ||
        span.len < 0 ||
        span.off > pool.length ||
        span.len > pool.length - span.off
    ) {
        return false;
    }
    const n: i32 = other.length;
    if (span.len !== n) {
        return false;
    }
    const pEnd: i32 = (span.off + span.len) | 0;
    if (pEnd < span.off || pEnd > pool.length) {
        return false;
    }
    let p: i32 = span.off;
    let i: i32 = 0;
    while (p < pEnd && i < n) {
        invariant(span.off <= p && p <= pEnd && 0 <= i && i <= n);
        decreases(pEnd - p);
        if (pool[p] !== other[i]) {
            return false;
        }
        p = p + 1;
        i = i + 1;
    }
    return true;
}

/** Compare two `ByteSpan`s stored in the same byte pool without creating conflicting borrows. */
export function poolSpansEq(
    pool: In<Uint8Array>,
    a: ByteSpan,
    b: ByteSpan,
): boolean {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (
        a.off < 0 ||
        a.len < 0 ||
        a.off > pool.length ||
        a.len > pool.length - a.off ||
        b.off < 0 ||
        b.len < 0 ||
        b.off > pool.length ||
        b.len > pool.length - b.off
    ) {
        return false;
    }
    if (a.len !== b.len) {
        return false;
    }
    const aEnd: i32 = (a.off + a.len) | 0;
    const bEnd: i32 = (b.off + b.len) | 0;
    if (aEnd < a.off || aEnd > pool.length || bEnd < b.off || bEnd > pool.length) {
        return false;
    }
    let pa: i32 = a.off;
    let pb: i32 = b.off;
    while (pa < aEnd && pb < bEnd) {
        invariant(a.off <= pa && pa <= aEnd && b.off <= pb && pb <= bEnd);
        decreases(aEnd - pa);
        if (pool[pa] !== pool[pb]) {
            return false;
        }
        pa = pa + 1;
        pb = pb + 1;
    }
    return true;
}

/** Checked non-trapping copy of a `ByteSpan` from `pool` into a disjoint output buffer `out`. */
export function poolCopyOut(
    out: Out<Uint8Array>,
    outPos: i32,
    pool: In<Uint8Array>,
    span: ByteSpan,
): PoolAlloc {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (
        span.off < 0 ||
        span.len < 0 ||
        span.off > pool.length ||
        span.len > pool.length - span.off
    ) {
        return { ok: false, off: 0, len: 0, next: outPos };
    }
    if (outPos < 0 || outPos > out.length || span.len > out.length - outPos) {
        return { ok: false, off: 0, len: 0, next: outPos };
    }
    const pEnd: i32 = (span.off + span.len) | 0;
    const oEnd: i32 = (outPos + span.len) | 0;
    if (pEnd < span.off || pEnd > pool.length || oEnd < outPos || oEnd > out.length) {
        return { ok: false, off: 0, len: 0, next: outPos };
    }
    let p: i32 = span.off;
    let o: i32 = outPos;
    while (p < pEnd && o < oEnd) {
        invariant(span.off <= p && p <= pEnd && outPos <= o && o <= oEnd);
        decreases(pEnd - p);
        out[o] = pool[p];
        p = p + 1;
        o = o + 1;
    }
    return { ok: true, off: outPos, len: span.len, next: oEnd };
}

/** Flat POD generational slot handle (`gen` odd = live, even = free). */
export type SlotHandle = Value<{
    readonly index: i32;
    readonly gen: i32;
}>;

/**
 * Flat POD `slotAlloc` result so Tier-1 SROA and `FnSummary` propagate `-1 <= index < gens.length`
 * directly to callers (`LLP 0020.018 §3.4`).
 */
export type SlotAllocResult = Value<{
    readonly ok: boolean;
    readonly index: i32;
    readonly gen: i32;
    readonly nextFresh: i32;
    readonly freeTop: i32;
    readonly liveCount: i32;
}>;

/** Flat POD `slotFree` result carrying updated pool counters. */
export type SlotFreeResult = Value<{
    readonly ok: boolean;
    readonly nextFresh: i32;
    readonly freeTop: i32;
    readonly liveCount: i32;
}>;

/** Zero generation counters (`0` = free, even) before initial `slotAlloc` calls. */
export function slotPoolInit(gens: Out<Int32Array>): void {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    for (let i: i32 = 0; i < gens.length; i++) {
        gens[i] = 0;
    }
}

/** O(1) bounds-checked, ABA-safe liveness test for `(index, gen)`. */
export function slotIsLive(gens: In<Int32Array>, index: i32, gen: i32): boolean {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (index < 0 || index >= gens.length) {
        return false;
    }
    if ((gen & 1) === 0 || gen <= 0) {
        return false;
    }
    return gens[index] === gen;
}

/** O(1) generational slot allocation reusing freed slots before advancing `nextFresh`. */
export function slotAlloc(
    gens: InOut<Int32Array>,
    freeStack: InOut<Int32Array>,
    nextFresh: i32,
    freeTop: i32,
    liveCount: i32,
): SlotAllocResult {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(gens.length === freeStack.length);
    if (
        nextFresh < 0 ||
        nextFresh > gens.length ||
        freeTop < 0 ||
        freeTop > freeStack.length ||
        liveCount < 0 ||
        liveCount >= gens.length
    ) {
        return {
            ok: false,
            index: -1,
            gen: 0,
            nextFresh: nextFresh,
            freeTop: freeTop,
            liveCount: liveCount,
        };
    }
    if (freeTop > 0) {
        const top: i32 = freeTop - 1;
        const idx: i32 = freeStack[top];
        if (idx < 0 || idx >= gens.length) {
            return {
                ok: false,
                index: -1,
                gen: 0,
                nextFresh: nextFresh,
                freeTop: freeTop,
                liveCount: liveCount,
            };
        }
        const curGen: i32 = gens[idx];
        if ((curGen & 1) !== 0 || curGen < 0 || curGen >= 2147483646) {
            return {
                ok: false,
                index: -1,
                gen: 0,
                nextFresh: nextFresh,
                freeTop: freeTop,
                liveCount: liveCount,
            };
        }
        const newGen: i32 = curGen + 1;
        gens[idx] = newGen;
        return {
            ok: true,
            index: idx,
            gen: newGen,
            nextFresh: nextFresh,
            freeTop: top,
            liveCount: liveCount + 1,
        };
    }
    if (nextFresh < gens.length) {
        const idx: i32 = nextFresh;
        const curGen: i32 = gens[idx];
        if ((curGen & 1) !== 0 || curGen < 0 || curGen >= 2147483646) {
            return {
                ok: false,
                index: -1,
                gen: 0,
                nextFresh: nextFresh,
                freeTop: freeTop,
                liveCount: liveCount,
            };
        }
        const newGen: i32 = curGen + 1;
        gens[idx] = newGen;
        return {
            ok: true,
            index: idx,
            gen: newGen,
            nextFresh: nextFresh + 1,
            freeTop: freeTop,
            liveCount: liveCount + 1,
        };
    }
    return {
        ok: false,
        index: -1,
        gen: 0,
        nextFresh: nextFresh,
        freeTop: freeTop,
        liveCount: liveCount,
    };
}

/** O(1) generational slot free: invalidates stale handles and pushes `index` onto `freeStack`. */
export function slotFree(
    gens: InOut<Int32Array>,
    freeStack: InOut<Int32Array>,
    nextFresh: i32,
    freeTop: i32,
    liveCount: i32,
    index: i32,
    gen: i32,
): SlotFreeResult {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(gens.length === freeStack.length);
    if (
        index < 0 ||
        index >= gens.length ||
        freeTop < 0 ||
        freeTop >= freeStack.length ||
        liveCount <= 0 ||
        (gen & 1) === 0 ||
        gen <= 0
    ) {
        return { ok: false, nextFresh: nextFresh, freeTop: freeTop, liveCount: liveCount };
    }
    const curGen: i32 = gens[index];
    if (curGen !== gen || curGen >= 2147483647) {
        return { ok: false, nextFresh: nextFresh, freeTop: freeTop, liveCount: liveCount };
    }
    gens[index] = curGen + 1;
    freeStack[freeTop] = index;
    return {
        ok: true,
        nextFresh: nextFresh,
        freeTop: freeTop + 1,
        liveCount: liveCount - 1,
    };
}
