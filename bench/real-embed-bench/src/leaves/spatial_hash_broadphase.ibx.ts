// Real-world kernel 5: 2D spatial hash broadphase collision detection over 4,096 entities.

type BroadphaseViews = ViewBundle<{
  readonly posX: In<Float32Array>;
  readonly posY: In<Float32Array>;
  readonly radii: In<Float32Array>;
  readonly cellHead: InOut<Int32Array>;
  readonly nextEntity: InOut<Int32Array>;
  readonly outPairs: Out<Uint16Array>;
}>;

function hashCell2D(cx: i32, cy: i32, mask: i32): i32 {
  const h: i32 = (Math.imul(cx, 73856093) ^ Math.imul(cy, 19349663)) | 0;
  return h & mask;
}

export function detectCollisionPairs(v: BroadphaseViews, invCellSize: f64): i32 {
  certify("no-alloc", "bit-exact");
  const n: i32 = v.posX.length;
  const numCells: i32 = v.cellHead.length;
  const mask: i32 = (numCells - 1) | 0;
  const maxPairs: i32 = v.outPairs.length >> 1;

  for (let c: i32 = 0; c < v.cellHead.length; c++) {
    v.cellHead[c] = -1;
  }

  for (let i: i32 = 0; i < n; i++) {
    const cx: i32 = i32Wrap(Math.floor(v.posX[i] * invCellSize));
    const cy: i32 = i32Wrap(Math.floor(v.posY[i] * invCellSize));
    const bucket: i32 = hashCell2D(cx, cy, mask);
    v.nextEntity[i] = v.cellHead[bucket];
    v.cellHead[bucket] = i;
  }

  let pairs: i32 = 0;
  for (let i: i32 = 0; i < n; i++) {
    const xi: f64 = v.posX[i];
    const yi: f64 = v.posY[i];
    const ri: f64 = v.radii[i];
    const cx: i32 = i32Wrap(Math.floor(xi * invCellSize));
    const cy: i32 = i32Wrap(Math.floor(yi * invCellSize));
    for (let dy: i32 = -1; dy <= 1; dy++) {
      for (let dx: i32 = -1; dx <= 1; dx++) {
        const bucket: i32 = hashCell2D((cx + dx) | 0, (cy + dy) | 0, mask);
        let j: i32 = v.cellHead[bucket];
        while (j >= 0) {
          if (j > i) {
            const ddx: f64 = v.posX[j] - xi;
            const ddy: f64 = v.posY[j] - yi;
            const rr: f64 = ri + v.radii[j];
            if (ddx * ddx + ddy * ddy <= rr * rr) {
              if (pairs < maxPairs) {
                v.outPairs[pairs << 1] = i;
                v.outPairs[(pairs << 1) | 1] = j;
              }
              pairs = (pairs + 1) | 0;
            }
          }
          j = v.nextEntity[j];
        }
      }
    }
  }
  return pairs;
}
