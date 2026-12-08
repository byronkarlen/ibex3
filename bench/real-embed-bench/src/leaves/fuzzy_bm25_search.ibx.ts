// Real-world kernel 1: 25,000-row IBSL v1 UTF-8 string slab ASCII-folded search & top-K ranking.

type DocRow = Value<{
  readonly title: StrSlice;
  readonly tag: StrSlice;
  readonly boost: f64;
  readonly category: u32;
}>;

const PREFIX_EXACT: StrSlice = bytes("Exact");

function insertionSortIndices(indices: InOut<Uint32Array>, scores: In<Float64Array>, len: i32): void {
  for (let i: i32 = 1; i < len; i++) {
    const key: u32 = indices[i];
    const keyScore: f64 = scores[i32Wrap(key)];
    let j: i32 = (i - 1) | 0;
    while (j >= 0 && scores[i32Wrap(indices[j])] < keyScore) {
      indices[(j + 1) | 0] = indices[j];
      j = (j - 1) | 0;
    }
    indices[(j + 1) | 0] = key;
  }
}

export function searchAndRank(
  slab: SlabView<DocRow>,
  query: StrSlice,
  tagFilter: StrSlice,
  catMask: u32,
  outIdx: InOut<Uint32Array>,
  outScores: InOut<Float64Array>,
  topK: i32,
): i32 {
  certify("no-alloc", "bit-exact");
  let found: i32 = 0;
  const maxOut: i32 = outIdx.length;
  for (let i: i32 = 0; i < slab.length; i++) {
    const cat: i32 = i32Wrap(slab.at(i).category) & 31;
    if (((1 << cat) & i32Wrap(catMask)) === 0) {
      continue;
    }
    if (strContainsAsciiFold(slab.at(i).title, query)) {
      let s: f64 = slab.at(i).boost * 1.5;
      if (strStartsWith(slab.at(i).title, PREFIX_EXACT)) {
        s += 4.0;
      }
      if (strEq(slab.at(i).tag, tagFilter)) {
        s += 2.5;
      }
      if (found < maxOut) {
        outIdx[found] = u32Wrap(found);
        outScores[found] = s;
        found = (found + 1) | 0;
      }
    }
  }
  const sortLen: i32 = found < topK ? found : topK;
  if (found > topK && topK > 0) {
    insertionSortIndices(outIdx, outScores, topK);
    let minTop: f64 = outScores[i32Wrap(outIdx[(topK - 1) | 0])];
    for (let i: i32 = topK; i < found; i++) {
      const sc: f64 = outScores[i];
      if (sc > minTop) {
        outIdx[(topK - 1) | 0] = u32Wrap(i);
        let j: i32 = (topK - 1) | 0;
        while (j > 0 && outScores[i32Wrap(outIdx[(j - 1) | 0])] < outScores[i32Wrap(outIdx[j])]) {
          const tmp: u32 = outIdx[j];
          outIdx[j] = outIdx[(j - 1) | 0];
          outIdx[(j - 1) | 0] = tmp;
          j = (j - 1) | 0;
        }
        minTop = outScores[i32Wrap(outIdx[(topK - 1) | 0])];
      }
    }
    return topK;
  }
  insertionSortIndices(outIdx, outScores, sortLen);
  return sortLen;
}
