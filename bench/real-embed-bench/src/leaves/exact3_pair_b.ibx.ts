// Exact3 workload 3: 25,000-row IBSL v1 TypedSlab 2-field filter -> caller-owned Uint32Array.

type FeedRow = Value<{
  readonly score: f64;
  readonly category: u32;
  readonly unread: boolean;
}>;

export function filterFeed(
  slab: SlabView<FeedRow>,
  minScore: f64,
  catMask: u32,
  outIdx: Out<Uint32Array>,
): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  let outCount: i32 = 0;
  const cap: i32 = outIdx.length;
  for (let i: i32 = 0; i < slab.length; i++) {
    invariant(outCount >= 0 && outCount <= cap);
    const cat: i32 = i32Wrap(slab.at(i).category) & 31;
    if (
      slab.at(i).unread &&
      slab.at(i).score >= minScore &&
      (((1 << cat) & i32Wrap(catMask)) !== 0)
    ) {
      if (outCount < cap) {
        outIdx[outCount] = u32Wrap(i);
        outCount = (outCount + 1) | 0;
      }
    }
  }
  return outCount;
}
