// @ibex/std/map — Zero-GC 32-bit HalfSipHash-1-3 & backward-shift open-addressed maps (LLP 0020.018 §3.4).
//
// - Pure `u32` HalfSipHash-1-3 (64-bit caller seed `(k0, k1)` -> `u32` digest): HashDoS-resistant
//   and 100% zero-`BigInt` / zero-GC across all 7 arms (including Compiled JS, `.ibc`, Stock Node).
// - Backward-shift deletion (2 states: `0 = empty`, `1 = occupied`, zero tombstones) eliminates
//   fixed-capacity probe degradation under insert/delete churn while keeping capacity-bounded loops.
//
// @ref LLP 0020.018#34-pure-certified-application-standard-library-ibexstd

import {
    certify,
    decreases,
    ensures,
    i32,
    invariant,
    requires,
    u32,
    umod,
    type In,
    type InOut,
    type StrSlice,
    type Value,
} from "@ibex/prelude";

/** Map a 32-bit hash to `[0, cap)` using a 1-cycle mask for power-of-two capacities (`LLP 0020.025 §4.1`). */
function mapInitialSlot(h: u32, cap: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(cap > 0);
    ensures((r) => 0 <= r && r < cap);
    if ((cap & (cap - 1)) === 0) {
        const masked: i32 = (h & u32(cap - 1)) | 0;
        if (masked >= 0 && masked < cap) {
            return masked;
        }
    }
    const r: i32 = i32(umod(h, u32(cap)));
    if (r >= 0 && r < cap) {
        return r;
    }
    return 0;
}

type HsState = Value<{
    readonly v0: u32;
    readonly v1: u32;
    readonly v2: u32;
    readonly v3: u32;
}>;

function rotl32(x: u32, r: u32): u32 {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    requires(r >= u32(1) && r <= u32(31));
    return (((x << r) | (x >>> ((u32(32) - r) >>> 0))) >>> 0);
}

function hsRound(s: HsState): HsState {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    let v0: u32 = (s.v0 + s.v1) >>> 0;
    let v1: u32 = rotl32(s.v1, u32(5));
    v1 = (v1 ^ v0) >>> 0;
    v0 = rotl32(v0, u32(16));
    let v2: u32 = (s.v2 + s.v3) >>> 0;
    let v3: u32 = rotl32(s.v3, u32(8));
    v3 = (v3 ^ v2) >>> 0;
    v0 = (v0 + v3) >>> 0;
    v3 = rotl32(v3, u32(7));
    v3 = (v3 ^ v0) >>> 0;
    v2 = (v2 + v1) >>> 0;
    v1 = rotl32(v1, u32(13));
    v1 = (v1 ^ v2) >>> 0;
    v2 = rotl32(v2, u32(16));
    return { v0: v0, v1: v1, v2: v2, v3: v3 };
}

function hsInit(k0: u32, k1: u32): HsState {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    return {
        v0: k0,
        v1: k1,
        v2: (k0 ^ u32(0x6c796765)) >>> 0,
        v3: (k1 ^ u32(0x74656462)) >>> 0,
    };
}

function hsAbsorb(s: HsState, m: u32): HsState {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    const r: HsState = hsRound({ v0: s.v0, v1: s.v1, v2: s.v2, v3: (s.v3 ^ m) >>> 0 });
    return { v0: (r.v0 ^ m) >>> 0, v1: r.v1, v2: r.v2, v3: r.v3 };
}

function hsFinish(s: HsState): u32 {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    const r1: HsState = hsRound({ v0: s.v0, v1: s.v1, v2: (s.v2 ^ u32(0xff)) >>> 0, v3: s.v3 });
    const r2: HsState = hsRound(r1);
    const r3: HsState = hsRound(r2);
    return (r3.v1 ^ r3.v3) >>> 0;
}

/** Keyed 32-bit HalfSipHash-1-3 over a single `u32` word (zero `BigInt`, zero GC). */
export function halfSipHash13U32(val: u32, k0: u32, k1: u32): u32 {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    let s: HsState = hsInit(k0, k1);
    s = hsAbsorb(s, val);
    s = hsAbsorb(s, (u32(4) << u32(24)) >>> 0);
    return hsFinish(s);
}

/** Keyed 32-bit HalfSipHash-1-3 over a `(lo, hi)` 64-bit word pair (zero `BigInt`, zero GC). */
export function halfSipHash13Pair(lo: u32, hi: u32, k0: u32, k1: u32): u32 {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    let s: HsState = hsInit(k0, k1);
    s = hsAbsorb(s, lo);
    s = hsAbsorb(s, hi);
    s = hsAbsorb(s, (u32(8) << u32(24)) >>> 0);
    return hsFinish(s);
}

/** Keyed 32-bit HalfSipHash-1-3 over `buf[start..end)` (HashDoS-resistant, zero GC). */
export function halfSipHash13Bytes(
    buf: In<Uint8Array>,
    start: i32,
    end: i32,
    k0: u32,
    k1: u32,
): u32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(0 <= start && start <= end && end <= buf.length);
    const len: i32 = end - start;
    let s: HsState = hsInit(k0, k1);
    const limit: i32 = end - 4;
    let p: i32 = start;
    while (p <= limit) {
        invariant(start <= p && p <= end);
        decreases(end - p);
        const m: u32 =
            (u32(buf[p]) |
                (u32(buf[p + 1]) << u32(8)) |
                (u32(buf[p + 2]) << u32(16)) |
                (u32(buf[p + 3]) << u32(24))) >>>
            0;
        s = hsAbsorb(s, m);
        p = p + 4;
    }
    const rem: i32 = end - p;
    let last: u32 = ((u32(len & 0xff) << u32(24)) >>> 0);
    if (rem >= 3) {
        last = (last | (u32(buf[p + 2]) << u32(16))) >>> 0;
    }
    if (rem >= 2) {
        last = (last | (u32(buf[p + 1]) << u32(8))) >>> 0;
    }
    if (rem >= 1) {
        last = (last | u32(buf[p])) >>> 0;
    }
    s = hsAbsorb(s, last);
    return hsFinish(s);
}

/** Keyed 32-bit HalfSipHash-1-3 over a `StrSlice`. */
export function halfSipHash13Slice(src: StrSlice, k0: u32, k1: u32): u32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    const len: i32 = src.length;
    let s: HsState = hsInit(k0, k1);
    const limit: i32 = len - 4;
    let p: i32 = 0;
    while (p <= limit) {
        invariant(0 <= p && p <= len);
        decreases(len - p);
        const m: u32 =
            (u32(src[p]) |
                (u32(src[p + 1]) << u32(8)) |
                (u32(src[p + 2]) << u32(16)) |
                (u32(src[p + 3]) << u32(24))) >>>
            0;
        s = hsAbsorb(s, m);
        p = p + 4;
    }
    const rem: i32 = len - p;
    let last: u32 = ((u32(len & 0xff) << u32(24)) >>> 0);
    if (rem >= 3) {
        last = (last | (u32(src[p + 2]) << u32(16))) >>> 0;
    }
    if (rem >= 2) {
        last = (last | (u32(src[p + 1]) << u32(8))) >>> 0;
    }
    if (rem >= 1) {
        last = (last | u32(src[p])) >>> 0;
    }
    s = hsAbsorb(s, last);
    return hsFinish(s);
}

/** Find `key` in a caller-seeded backward-shift `i32 -> i32` map. Returns slot index or `-1`. */
export function bsMapI32Find(
    keys: In<Int32Array>,
    states: In<Uint8Array>,
    key: i32,
    k0: u32,
    k1: u32,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(keys.length === states.length && keys.length > 0);
    const cap: i32 = keys.length;
    const h: u32 = halfSipHash13U32(key >>> 0, k0, k1);
    let slot: i32 = mapInitialSlot(h, cap);
    for (let probe: i32 = 0; probe < cap; probe++) {
        invariant(0 <= slot && slot < cap);
        if (states[slot] === 0) {
            return -1;
        }
        if (keys[slot] === key) {
            return slot;
        }
        if (slot >= cap - 1) {
            slot = 0;
        } else {
            slot = slot + 1;
        }
    }
    return -1;
}

/** Insert or update `(key, val)` in a caller-seeded backward-shift `i32 -> i32` map. Returns slot or `-1` if full. */
export function bsMapI32Insert(
    keys: InOut<Int32Array>,
    vals: InOut<Int32Array>,
    states: InOut<Uint8Array>,
    key: i32,
    val: i32,
    k0: u32,
    k1: u32,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(keys.length === vals.length && keys.length === states.length && keys.length > 0);
    const cap: i32 = keys.length;
    const h: u32 = halfSipHash13U32(key >>> 0, k0, k1);
    let slot: i32 = mapInitialSlot(h, cap);
    for (let probe: i32 = 0; probe < cap; probe++) {
        invariant(0 <= slot && slot < cap);
        if (states[slot] === 0) {
            keys[slot] = key;
            vals[slot] = val;
            states[slot] = 1;
            return slot;
        }
        if (keys[slot] === key) {
            vals[slot] = val;
            return slot;
        }
        if (slot >= cap - 1) {
            slot = 0;
        } else {
            slot = slot + 1;
        }
    }
    return -1;
}

/** Delete `key` via backward-shift deletion (zero tombstones, zero churn degradation). Returns `true` if deleted. */
export function bsMapI32Delete(
    keys: InOut<Int32Array>,
    vals: InOut<Int32Array>,
    states: InOut<Uint8Array>,
    key: i32,
    k0: u32,
    k1: u32,
): boolean {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(keys.length === vals.length && keys.length === states.length && keys.length > 0);
    const cap: i32 = keys.length;
    const h: u32 = halfSipHash13U32(key >>> 0, k0, k1);
    let delSlot: i32 = -1;
    let slot: i32 = mapInitialSlot(h, cap);
    for (let probe: i32 = 0; probe < cap; probe++) {
        invariant(0 <= slot && slot < cap);
        if (states[slot] === 0) {
            return false;
        }
        if (keys[slot] === key) {
            delSlot = slot;
            break;
        }
        if (slot >= cap - 1) {
            slot = 0;
        } else {
            slot = slot + 1;
        }
    }
    if (delSlot < 0 || delSlot >= cap) {
        return false;
    }
    states[delSlot] = 0;
    let hole: i32 = delSlot;
    let cur: i32 = delSlot >= cap - 1 ? 0 : delSlot + 1;
    for (let step: i32 = 1; step < cap; step++) {
        invariant(0 <= hole && hole < cap && 0 <= cur && cur < cap);
        if (states[cur] === 0) {
            break;
        }
        const curH: u32 = halfSipHash13U32(keys[cur] >>> 0, k0, k1);
        const home: i32 = mapInitialSlot(curH, cap);
        const dHole: i32 = hole >= home ? hole - home : ((cap - home) + hole) | 0;
        const dCur: i32 = cur >= home ? cur - home : ((cap - home) + cur) | 0;
        if (dHole < dCur) {
            keys[hole] = keys[cur];
            vals[hole] = vals[cur];
            states[hole] = 1;
            states[cur] = 0;
            hole = cur;
        }
        if (cur >= cap - 1) {
            cur = 0;
        } else {
            cur = cur + 1;
        }
    }
    return true;
}

/** Fast non-cryptographic 32-bit key mixer (Murmur3 fmix32) for trusted/internal keys only.
 * WARNING: Not HashDoS-resistant — use `bsMapI32*` (HalfSipHash-1-3) for untrusted keys. */
function fastHashI32(key: i32, seed: u32): u32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    let h: u32 = ((key >>> 0) ^ seed) >>> 0;
    h = (Math.imul(((h ^ (h >>> u32(16))) | 0), -2048144789) >>> 0);
    h = (Math.imul(((h ^ (h >>> u32(13))) | 0), -1028477387) >>> 0);
    return (h ^ (h >>> u32(16))) >>> 0;
}

/** Find `key` in a backward-shift `i32 -> i32` map using fast non-cryptographic hashing.
 * WARNING: Trusted/internal keys only (not HashDoS-resistant; use `bsMapI32Find` for untrusted keys). */
export function bsMapI32FastFind(
    keys: In<Int32Array>,
    states: In<Uint8Array>,
    key: i32,
    seed: u32,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(keys.length === states.length && keys.length > 0);
    const cap: i32 = keys.length;
    const h: u32 = fastHashI32(key, seed);
    let slot: i32 = mapInitialSlot(h, cap);
    for (let probe: i32 = 0; probe < cap; probe++) {
        invariant(0 <= slot && slot < cap);
        if (states[slot] === 0) {
            return -1;
        }
        if (keys[slot] === key) {
            return slot;
        }
        if (slot >= cap - 1) {
            slot = 0;
        } else {
            slot = slot + 1;
        }
    }
    return -1;
}

/** Insert or update `(key, val)` in a backward-shift `i32 -> i32` map using fast non-cryptographic hashing.
 * WARNING: Trusted/internal keys only (not HashDoS-resistant; use `bsMapI32Insert` for untrusted keys). */
export function bsMapI32FastInsert(
    keys: InOut<Int32Array>,
    vals: InOut<Int32Array>,
    states: InOut<Uint8Array>,
    key: i32,
    val: i32,
    seed: u32,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(keys.length === vals.length && keys.length === states.length && keys.length > 0);
    const cap: i32 = keys.length;
    const h: u32 = fastHashI32(key, seed);
    let slot: i32 = mapInitialSlot(h, cap);
    for (let probe: i32 = 0; probe < cap; probe++) {
        invariant(0 <= slot && slot < cap);
        if (states[slot] === 0) {
            keys[slot] = key;
            vals[slot] = val;
            states[slot] = 1;
            return slot;
        }
        if (keys[slot] === key) {
            vals[slot] = val;
            return slot;
        }
        if (slot >= cap - 1) {
            slot = 0;
        } else {
            slot = slot + 1;
        }
    }
    return -1;
}

/** Delete `key` via backward-shift deletion using fast non-cryptographic hashing. Returns `true` if deleted.
 * WARNING: Trusted/internal keys only (not HashDoS-resistant; use `bsMapI32Delete` for untrusted keys). */
export function bsMapI32FastDelete(
    keys: InOut<Int32Array>,
    vals: InOut<Int32Array>,
    states: InOut<Uint8Array>,
    key: i32,
    seed: u32,
): boolean {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(keys.length === vals.length && keys.length === states.length && keys.length > 0);
    const cap: i32 = keys.length;
    const h: u32 = fastHashI32(key, seed);
    let delSlot: i32 = -1;
    let slot: i32 = mapInitialSlot(h, cap);
    for (let probe: i32 = 0; probe < cap; probe++) {
        invariant(0 <= slot && slot < cap);
        if (states[slot] === 0) {
            return false;
        }
        if (keys[slot] === key) {
            delSlot = slot;
            break;
        }
        if (slot >= cap - 1) {
            slot = 0;
        } else {
            slot = slot + 1;
        }
    }
    if (delSlot < 0 || delSlot >= cap) {
        return false;
    }
    states[delSlot] = 0;
    let hole: i32 = delSlot;
    let cur: i32 = delSlot >= cap - 1 ? 0 : delSlot + 1;
    for (let step: i32 = 1; step < cap; step++) {
        invariant(0 <= hole && hole < cap && 0 <= cur && cur < cap);
        if (states[cur] === 0) {
            break;
        }
        const curH: u32 = fastHashI32(keys[cur], seed);
        const home: i32 = mapInitialSlot(curH, cap);
        const dHole: i32 = hole >= home ? hole - home : ((cap - home) + hole) | 0;
        const dCur: i32 = cur >= home ? cur - home : ((cap - home) + cur) | 0;
        if (dHole < dCur) {
            keys[hole] = keys[cur];
            vals[hole] = vals[cur];
            states[hole] = 1;
            states[cur] = 0;
            hole = cur;
        }
        if (cur >= cap - 1) {
            cur = 0;
        } else {
            cur = cur + 1;
        }
    }
    return true;
}

function poolSlotEqRange(
    pool: In<Uint8Array>,
    off: i32,
    len: i32,
    q: In<Uint8Array>,
    start: i32,
    end: i32,
): boolean {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (off < 0 || len < 0 || off > pool.length || len > pool.length - off) {
        return false;
    }
    if (start < 0 || start > end || end > q.length) {
        return false;
    }
    const n: i32 = end - start;
    if (len !== n) {
        return false;
    }
    const pEnd: i32 = (off + len) | 0;
    if (pEnd < off || pEnd > pool.length) {
        return false;
    }
    let p: i32 = off;
    let qi: i32 = start;
    while (p < pEnd && qi < end) {
        invariant(off <= p && p <= pEnd && start <= qi && qi <= end);
        decreases(pEnd - p);
        if (pool[p] !== q[qi]) {
            return false;
        }
        p = p + 1;
        qi = qi + 1;
    }
    return true;
}

function poolSlotEqSlice(
    pool: In<Uint8Array>,
    off: i32,
    len: i32,
    q: StrSlice,
): boolean {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (off < 0 || len < 0 || off > pool.length || len > pool.length - off) {
        return false;
    }
    const n: i32 = q.length;
    if (len !== n) {
        return false;
    }
    const pEnd: i32 = (off + len) | 0;
    if (pEnd < off || pEnd > pool.length) {
        return false;
    }
    let p: i32 = off;
    let i: i32 = 0;
    while (p < pEnd && i < n) {
        invariant(off <= p && p <= pEnd && 0 <= i && i <= n);
        decreases(pEnd - p);
        if (pool[p] !== q[i]) {
            return false;
        }
        p = p + 1;
        i = i + 1;
    }
    return true;
}

function poolSlotsEq(
    pool: In<Uint8Array>,
    offA: i32,
    lenA: i32,
    offB: i32,
    lenB: i32,
): boolean {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (
        offA < 0 ||
        lenA < 0 ||
        offA > pool.length ||
        lenA > pool.length - offA ||
        offB < 0 ||
        lenB < 0 ||
        offB > pool.length ||
        lenB > pool.length - offB
    ) {
        return false;
    }
    if (lenA !== lenB) {
        return false;
    }
    const aEnd: i32 = (offA + lenA) | 0;
    const bEnd: i32 = (offB + lenB) | 0;
    if (aEnd < offA || aEnd > pool.length || bEnd < offB || bEnd > pool.length) {
        return false;
    }
    let pa: i32 = offA;
    let pb: i32 = offB;
    while (pa < aEnd && pb < bEnd) {
        invariant(offA <= pa && pa <= aEnd && offB <= pb && pb <= bEnd);
        decreases(aEnd - pa);
        if (pool[pa] !== pool[pb]) {
            return false;
        }
        pa = pa + 1;
        pb = pb + 1;
    }
    return true;
}

/**
 * Find `query[start..end)` in a per-phase byte-pool open-addressed map.
 * Returns matching slot index or `-1`.
 */
export function poolMapFindRange(
    keyOffs: In<Int32Array>,
    keyLens: In<Int32Array>,
    keyHashes: In<Uint32Array>,
    states: In<Uint8Array>,
    pool: In<Uint8Array>,
    query: In<Uint8Array>,
    start: i32,
    end: i32,
    k0: u32,
    k1: u32,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(
        keyOffs.length === keyLens.length &&
            keyOffs.length === keyHashes.length &&
            keyOffs.length === states.length &&
            keyOffs.length > 0,
    );
    if (start < 0 || start > end || end > query.length) {
        return -1;
    }
    const cap: i32 = keyOffs.length;
    const h: u32 = halfSipHash13Bytes(query, start, end, k0, k1);
    let slot: i32 = mapInitialSlot(h, cap);
    for (let probe: i32 = 0; probe < cap; probe++) {
        invariant(0 <= slot && slot < cap);
        if (states[slot] === 0) {
            return -1;
        }
        if (
            keyHashes[slot] === h &&
            poolSlotEqRange(pool, keyOffs[slot], keyLens[slot], query, start, end)
        ) {
            return slot;
        }
        if (slot >= cap - 1) {
            slot = 0;
        } else {
            slot = slot + 1;
        }
    }
    return -1;
}

/** Find a `StrSlice` key in a per-phase byte-pool open-addressed map. Returns slot index or `-1`. */
export function poolMapFindSlice(
    keyOffs: In<Int32Array>,
    keyLens: In<Int32Array>,
    keyHashes: In<Uint32Array>,
    states: In<Uint8Array>,
    pool: In<Uint8Array>,
    query: StrSlice,
    k0: u32,
    k1: u32,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(
        keyOffs.length === keyLens.length &&
            keyOffs.length === keyHashes.length &&
            keyOffs.length === states.length &&
            keyOffs.length > 0,
    );
    const cap: i32 = keyOffs.length;
    const h: u32 = halfSipHash13Slice(query, k0, k1);
    let slot: i32 = mapInitialSlot(h, cap);
    for (let probe: i32 = 0; probe < cap; probe++) {
        invariant(0 <= slot && slot < cap);
        if (states[slot] === 0) {
            return -1;
        }
        if (
            keyHashes[slot] === h &&
            poolSlotEqSlice(pool, keyOffs[slot], keyLens[slot], query)
        ) {
            return slot;
        }
        if (slot >= cap - 1) {
            slot = 0;
        } else {
            slot = slot + 1;
        }
    }
    return -1;
}

/**
 * Insert or update `(pool[keyOff..keyOff+keyLen), val)` in a per-phase byte-pool map.
 * Returns slot index or `-1` if full or span out of bounds.
 */
export function poolMapInsert(
    keyOffs: InOut<Int32Array>,
    keyLens: InOut<Int32Array>,
    keyHashes: InOut<Uint32Array>,
    vals: InOut<Int32Array>,
    states: InOut<Uint8Array>,
    pool: In<Uint8Array>,
    keyOff: i32,
    keyLen: i32,
    val: i32,
    k0: u32,
    k1: u32,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(
        keyOffs.length === keyLens.length &&
            keyOffs.length === keyHashes.length &&
            keyOffs.length === vals.length &&
            keyOffs.length === states.length &&
            keyOffs.length > 0,
    );
    if (keyOff < 0 || keyLen < 0 || keyOff > pool.length || keyLen > pool.length - keyOff) {
        return -1;
    }
    const keyEnd: i32 = (keyOff + keyLen) | 0;
    if (keyEnd < keyOff || keyEnd > pool.length) {
        return -1;
    }
    const cap: i32 = keyOffs.length;
    const h: u32 = halfSipHash13Bytes(pool, keyOff, keyEnd, k0, k1);
    let slot: i32 = mapInitialSlot(h, cap);
    for (let probe: i32 = 0; probe < cap; probe++) {
        invariant(0 <= slot && slot < cap);
        if (states[slot] === 0) {
            keyOffs[slot] = keyOff;
            keyLens[slot] = keyLen;
            keyHashes[slot] = h;
            vals[slot] = val;
            states[slot] = 1;
            return slot;
        }
        if (
            keyHashes[slot] === h &&
            poolSlotsEq(pool, keyOffs[slot], keyLens[slot], keyOff, keyLen)
        ) {
            vals[slot] = val;
            return slot;
        }
        if (slot >= cap - 1) {
            slot = 0;
        } else {
            slot = slot + 1;
        }
    }
    return -1;
}

/**
 * Delete `query` from a per-phase byte-pool map via backward-shift deletion (zero tombstones).
 * Note: key bytes in the monotonic per-phase `pool` are reclaimed when the phase resets.
 */
export function poolMapDeleteSlice(
    keyOffs: InOut<Int32Array>,
    keyLens: InOut<Int32Array>,
    keyHashes: InOut<Uint32Array>,
    vals: InOut<Int32Array>,
    states: InOut<Uint8Array>,
    pool: In<Uint8Array>,
    query: StrSlice,
    k0: u32,
    k1: u32,
): boolean {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(
        keyOffs.length === keyLens.length &&
            keyOffs.length === keyHashes.length &&
            keyOffs.length === vals.length &&
            keyOffs.length === states.length &&
            keyOffs.length > 0,
    );
    const cap: i32 = keyOffs.length;
    const h: u32 = halfSipHash13Slice(query, k0, k1);
    let delSlot: i32 = -1;
    let slot: i32 = mapInitialSlot(h, cap);
    for (let probe: i32 = 0; probe < cap; probe++) {
        invariant(0 <= slot && slot < cap);
        if (states[slot] === 0) {
            return false;
        }
        if (
            keyHashes[slot] === h &&
            poolSlotEqSlice(pool, keyOffs[slot], keyLens[slot], query)
        ) {
            delSlot = slot;
            break;
        }
        if (slot >= cap - 1) {
            slot = 0;
        } else {
            slot = slot + 1;
        }
    }
    if (delSlot < 0 || delSlot >= cap) {
        return false;
    }
    states[delSlot] = 0;
    let hole: i32 = delSlot;
    let cur: i32 = delSlot >= cap - 1 ? 0 : delSlot + 1;
    for (let step: i32 = 1; step < cap; step++) {
        invariant(0 <= hole && hole < cap && 0 <= cur && cur < cap);
        if (states[cur] === 0) {
            break;
        }
        const home: i32 = mapInitialSlot(keyHashes[cur], cap);
        const dHole: i32 = hole >= home ? hole - home : ((cap - home) + hole) | 0;
        const dCur: i32 = cur >= home ? cur - home : ((cap - home) + cur) | 0;
        if (dHole < dCur) {
            keyOffs[hole] = keyOffs[cur];
            keyLens[hole] = keyLens[cur];
            keyHashes[hole] = keyHashes[cur];
            vals[hole] = vals[cur];
            states[hole] = 1;
            states[cur] = 0;
            hole = cur;
        }
        if (cur >= cap - 1) {
            cur = 0;
        } else {
            cur = cur + 1;
        }
    }
    return true;
}
