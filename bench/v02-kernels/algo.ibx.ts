// Shared reusable Ibex TS v0.2 algorithms (imported via relative multi-file imports).

export function insertionSortIndices(
    indices: Uint32Array,
    scores: Float64Array,
    len: i32,
    cmp: (scores: Float64Array, a: u32, b: u32) => i32,
): void {
    for (let i: i32 = 1; i < len; i++) {
        const key: u32 = indices[i];
        let j: i32 = (i - 1) | 0;
        while (j >= 0 && cmp(scores, indices[j], key) > 0) {
            indices[(j + 1) | 0] = indices[j];
            j = (j - 1) | 0;
        }
        indices[(j + 1) | 0] = key;
    }
}

export function hashCell2D(cx: i32, cy: i32, mask: i32): i32 {
    const h: i32 = (Math.imul(cx, 73856093) ^ Math.imul(cy, 19349663)) | 0;
    return h & mask;
}
