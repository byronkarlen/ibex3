// Real-world kernel 5: 2D spatial hash broadphase collision detection over 4,096 entities.
// Zero allocations per frame: flat caller-owned Int32Array linked-list grid + Uint16Array pair output.
import { hashCell2D } from "./algo.ibx.ts";

export function detectCollisionPairs(
    posX: Float32Array,
    posY: Float32Array,
    radii: Float32Array,
    cellHead: Int32Array,
    nextEntity: Int32Array,
    outPairs: Uint16Array,
    invCellSize: f64,
): i32 {
    const n: i32 = i32(posX.length);
    const numCells: i32 = i32(cellHead.length);
    const mask: i32 = (numCells - 1) | 0;
    const maxPairs: i32 = i32(outPairs.length) >> 1;

    // 1. Clear spatial grid heads (T0 bounds-eliminated)
    for (let c = 0; c < cellHead.length; c++) {
        cellHead[c] = -1;
    }

    // 2. Insert all entities into hash grid
    for (let i: i32 = 0; i < n; i++) {
        const cx: i32 = i32(Math.floor(posX[i] * invCellSize));
        const cy: i32 = i32(Math.floor(posY[i] * invCellSize));
        const bucket: i32 = hashCell2D(cx, cy, mask);
        nextEntity[i] = cellHead[bucket];
        cellHead[bucket] = i;
    }

    // 3. Query 3x3 neighborhood around each entity and emit unique (i < j) colliding pairs
    let pairs: i32 = 0;
    for (let i: i32 = 0; i < n; i++) {
        const xi: f64 = posX[i];
        const yi: f64 = posY[i];
        const ri: f64 = radii[i];
        const cx: i32 = i32(Math.floor(xi * invCellSize));
        const cy: i32 = i32(Math.floor(yi * invCellSize));
        for (let dy: i32 = -1; dy <= 1; dy++) {
            for (let dx: i32 = -1; dx <= 1; dx++) {
                const bucket: i32 = hashCell2D((cx + dx) | 0, (cy + dy) | 0, mask);
                let j: i32 = cellHead[bucket];
                while (j >= 0) {
                    if (j > i) {
                        const ddx: f64 = posX[j] - xi;
                        const ddy: f64 = posY[j] - yi;
                        const rr: f64 = ri + radii[j];
                        if (ddx * ddx + ddy * ddy <= rr * rr) {
                            if (pairs < maxPairs) {
                                outPairs[pairs << 1] = u32(i);
                                outPairs[(pairs << 1) | 1] = u32(j);
                            }
                            pairs = (pairs + 1) | 0;
                        }
                    }
                    j = nextEntity[j];
                }
            }
        }
    }
    return pairs;
}
