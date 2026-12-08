// @ibex/std/algo — Zero-TCB certified search, reduction, map/filter, and sort helpers (LLP 0020.010).

import {
    certify,
    decreases,
    invariant,
    requires,
    type In,
    type InOut,
    type Out,
    type f64,
    type i32,
    type u32,
} from "@ibex/prelude";

export function binarySearchI32(xs: In<Int32Array>, target: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    let lo: i32 = 0;
    let hi: i32 = xs.length;
    while (lo < hi) {
        invariant(0 <= lo && lo <= hi && hi <= xs.length);
        decreases(hi - lo);
        const mid: i32 = (lo + (((hi - lo) | 0) >> 1)) | 0;
        const v: i32 = xs[mid];
        if (v === target) {
            return mid;
        }
        if (v < target) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return -1;
}

export function lowerBoundI32(xs: In<Int32Array>, target: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    let lo: i32 = 0;
    let hi: i32 = xs.length;
    while (lo < hi) {
        invariant(0 <= lo && lo <= hi && hi <= xs.length);
        decreases(hi - lo);
        const mid: i32 = (lo + (((hi - lo) | 0) >> 1)) | 0;
        if (xs[mid] < target) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

export function upperBoundI32(xs: In<Int32Array>, target: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    let lo: i32 = 0;
    let hi: i32 = xs.length;
    while (lo < hi) {
        invariant(0 <= lo && lo <= hi && hi <= xs.length);
        decreases(hi - lo);
        const mid: i32 = (lo + (((hi - lo) | 0) >> 1)) | 0;
        if (xs[mid] <= target) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

export function foldI32Wrap(
    xs: In<Int32Array>,
    init: i32,
    step: (acc: i32, x: i32) => i32,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    let acc: i32 = init;
    for (let i: i32 = 0; i < xs.length; i++) {
        acc = step(acc, xs[i]);
    }
    return acc;
}

export function foldF64(
    xs: In<Float64Array>,
    init: f64,
    step: (acc: f64, x: f64) => f64,
): f64 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    let acc: f64 = init;
    for (let i: i32 = 0; i < xs.length; i++) {
        acc = step(acc, xs[i]);
    }
    return acc;
}

export function countWhereI32(xs: In<Int32Array>, pred: (x: i32) => boolean): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    let cnt: i32 = 0;
    for (let i: i32 = 0; i < xs.length; i++) {
        invariant(0 <= cnt && cnt <= i);
        if (pred(xs[i])) {
            cnt = cnt + 1;
        }
    }
    return cnt;
}

export function findFirstI32(xs: In<Int32Array>, pred: (x: i32) => boolean): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    for (let i: i32 = 0; i < xs.length; i++) {
        if (pred(xs[i])) {
            return i;
        }
    }
    return -1;
}

export function mapIntoI32(
    src: In<Int32Array>,
    dst: Out<Int32Array>,
    f: (x: i32) => i32,
): void {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(src.length <= dst.length);
    for (let i: i32 = 0; i < src.length; i++) {
        dst[i] = f(src[i]);
    }
}

export function filterIntoI32(
    src: In<Int32Array>,
    dst: Out<Int32Array>,
    pred: (x: i32) => boolean,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(src.length <= dst.length);
    let w: i32 = 0;
    for (let i: i32 = 0; i < src.length; i++) {
        invariant(0 <= w && w <= i);
        const x: i32 = src[i];
        if (pred(x)) {
            dst[w] = x;
            w = w + 1;
        }
    }
    return w;
}

export function insertionSortI32(xs: InOut<Int32Array>): void {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    const n: i32 = xs.length;
    for (let i: i32 = 1; i < n; i++) {
        const key: i32 = xs[i];
        let j: i32 = i;
        while (j > 0 && xs[j - 1] > key) {
            invariant(0 <= j && j <= i);
            decreases(j);
            xs[j] = xs[j - 1];
            j = j - 1;
        }
        xs[j] = key;
    }
}

/** Write matching row indices into `outIndices` for `Int32Array` values satisfying `pred` (LLP 0020.018 §3.4). */
export function filterIndicesI32(
    xs: In<Int32Array>,
    outIndices: Out<Int32Array>,
    pred: (v: i32) => boolean,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(xs.length <= outIndices.length);
    let w: i32 = 0;
    for (let i: i32 = 0; i < xs.length; i++) {
        invariant(0 <= w && w <= i);
        if (pred(xs[i])) {
            outIndices[w] = i;
            w = w + 1;
        }
    }
    return w;
}

/** Write matching row indices into `outIndices` for `Uint32Array` values satisfying `pred`. */
export function filterIndicesU32(
    xs: In<Uint32Array>,
    outIndices: Out<Int32Array>,
    pred: (v: u32) => boolean,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(xs.length <= outIndices.length);
    let w: i32 = 0;
    for (let i: i32 = 0; i < xs.length; i++) {
        invariant(0 <= w && w <= i);
        if (pred(xs[i])) {
            outIndices[w] = i;
            w = w + 1;
        }
    }
    return w;
}

/** Write matching row indices into `outIndices` for `Float64Array` values satisfying `pred`. */
export function filterIndicesF64(
    xs: In<Float64Array>,
    outIndices: Out<Int32Array>,
    pred: (v: f64) => boolean,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(xs.length <= outIndices.length);
    let w: i32 = 0;
    for (let i: i32 = 0; i < xs.length; i++) {
        invariant(0 <= w && w <= i);
        if (pred(xs[i])) {
            outIndices[w] = i;
            w = w + 1;
        }
    }
    return w;
}

/** In-place deduplication of sorted `xs[0..n)`. Returns new unique prefix length `0..n`. */
export function dedupSortedI32(xs: InOut<Int32Array>, n: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (n <= 0 || n > xs.length) {
        return 0;
    }
    let w: i32 = 1;
    let prev: i32 = xs[0];
    for (let i: i32 = 1; i < n; i++) {
        invariant(1 <= w && w <= i);
        const cur: i32 = xs[i];
        if (cur !== prev) {
            xs[w] = cur;
            w = w + 1;
            prev = cur;
        }
    }
    return w;
}
