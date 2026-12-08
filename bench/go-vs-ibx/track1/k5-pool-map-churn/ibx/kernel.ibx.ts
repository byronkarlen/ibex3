import {
  certify,
  requires,
  invariant,
  decreases,
  type In,
  type InOut,
  type i32,
  type u32,
} from "@ibex/prelude";
import { slotAlloc, slotFree } from "@ibex/std/pool";
import { bsMapI32Find, bsMapI32Insert, bsMapI32Delete } from "@ibex/std/map";

export function runChurnBatch(
  ops: In<Int32Array>,
  numOps: i32,
  gens: InOut<Int32Array>,
  freeList: InOut<Int32Array>,
  slotVals: InOut<Int32Array>,
  poolState: InOut<Int32Array>,
  mapStates: InOut<Uint8Array>,
  mapKeys: InOut<Int32Array>,
  mapVals: InOut<Int32Array>,
  initChecksum: i32,
): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires(
    numOps >= 0 &&
    numOps <= 1000000 &&
    ops.length >= numOps * 3 &&
    gens.length === freeList.length &&
    gens.length === slotVals.length &&
    poolState.length >= 3 &&
    mapStates.length > 0 &&
    mapStates.length === mapKeys.length &&
    mapStates.length === mapVals.length &&
    (mapStates.length & (mapStates.length - 1)) === 0
  );

  const k0: u32 = (0x9e3779b9 >>> 0);
  const k1: u32 = (0x85ebca6b >>> 0);

  let nextFresh: i32 = poolState[0];
  let freeTop: i32 = poolState[1];
  let liveCount: i32 = poolState[2];
  let checksum: i32 = initChecksum;

  const totalWords: i32 = numOps * 3;
  if (totalWords > ops.length) {
    return checksum;
  }
  let base: i32 = 0;
  while (base <= totalWords - 3) {
    invariant(0 <= base && base <= totalWords && totalWords <= ops.length);
    decreases(totalWords - base);

    const kind: i32 = ops[base];
    const key: i32 = ops[base + 1];

    if (kind === 0) {
      const val: i32 = ops[base + 2];
      const mapIdx: i32 = bsMapI32Find(mapKeys, mapStates, key, k0, k1);
      if (mapIdx >= 0 && mapIdx < mapVals.length) {
        const slot: i32 = mapVals[mapIdx];
        if (slot >= 0 && slot < slotVals.length) {
          slotVals[slot] = val;
        }
      } else {
        const alloc = slotAlloc(gens, freeList, nextFresh, freeTop, liveCount);
        if (alloc.ok && alloc.index >= 0 && alloc.index < slotVals.length) {
          const slot: i32 = alloc.index;
          nextFresh = alloc.nextFresh;
          freeTop = alloc.freeTop;
          liveCount = alloc.liveCount;
          slotVals[slot] = val;
          const insIdx: i32 = bsMapI32Insert(mapKeys, mapVals, mapStates, key, slot, k0, k1);
          if (insIdx < 0) {
            const rb = slotFree(gens, freeList, nextFresh, freeTop, liveCount, slot, alloc.gen);
            if (rb.ok) {
              nextFresh = rb.nextFresh;
              freeTop = rb.freeTop;
              liveCount = rb.liveCount;
            }
          }
        }
      }
    } else if (kind === 1) {
      const mapIdx: i32 = bsMapI32Find(mapKeys, mapStates, key, k0, k1);
      if (mapIdx >= 0 && mapIdx < mapVals.length) {
        const slot: i32 = mapVals[mapIdx];
        if (slot >= 0 && slot < slotVals.length) {
          checksum = ((Math.imul(checksum, 31) + slotVals[slot]) | 0);
        } else {
          checksum = ((Math.imul(checksum, 31) - 1) | 0);
        }
      } else {
        checksum = ((Math.imul(checksum, 31) - 1) | 0);
      }
    } else if (kind === 2) {
      const mapIdx: i32 = bsMapI32Find(mapKeys, mapStates, key, k0, k1);
      if (mapIdx >= 0 && mapIdx < mapVals.length) {
        const slot: i32 = mapVals[mapIdx];
        const deleted: boolean = bsMapI32Delete(mapKeys, mapVals, mapStates, key, k0, k1);
        if (deleted && slot >= 0 && slot < gens.length) {
          const gen: i32 = gens[slot];
          const freed = slotFree(gens, freeList, nextFresh, freeTop, liveCount, slot, gen);
          if (freed.ok) {
            nextFresh = freed.nextFresh;
            freeTop = freed.freeTop;
            liveCount = freed.liveCount;
          }
        }
      }
    }

    base = base + 3;
  }

  poolState[0] = nextFresh;
  poolState[1] = freeTop;
  poolState[2] = liveCount;

  return checksum;
}
