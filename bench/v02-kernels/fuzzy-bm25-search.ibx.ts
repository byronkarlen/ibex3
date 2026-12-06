// Real-world kernel 1: Full-text ASCII case-folded BM25-style search & top-K ranking
// over a 25,000-row IBSL v1 TypedSlab with UTF-8 `title: StrSlice` + `tag: StrSlice`.
import { insertionSortIndices } from "./algo.ibx.ts";

type DocRow = Value<{
    readonly title: StrSlice;
    readonly tag: StrSlice;
    readonly boost: f64;
    readonly category: u32;
}>;

const PREFIX_EXACT: StrSlice = bytes("Exact");

function cmpScoreDesc(scores: Float64Array, a: u32, b: u32): i32 {
    const sa: f64 = scores[a];
    const sb: f64 = scores[b];
    return sa > sb ? -1 : (sa < sb ? 1 : 0);
}

export function searchAndRank(
    slab: SlabView<DocRow>,
    query: StrSlice,
    tagFilter: StrSlice,
    catMask: u32,
    outIdx: Uint32Array,
    outScores: Float64Array,
    topK: i32,
): i32 {
    let found: i32 = 0;
    const maxOut: i32 = i32(outIdx.length);
    for (let i = 0; i < slab.length; i++) {
        const cat: u32 = slab.at(i).category;
        if (((u32(1) << (cat & u32(31))) & catMask) === u32(0)) {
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
                outIdx[found] = u32(found);
                outScores[found] = s;
                found = (found + 1) | 0;
            }
        }
    }
    const sortLen: i32 = found < topK ? found : topK;
    // Keep top-K best matches in the prefix, then sort via monomorphized comparator!
    if (found > topK && topK > 0) {
        insertionSortIndices(outIdx, outScores, topK, cmpScoreDesc);
        let minTop: f64 = outScores[outIdx[(topK - 1) | 0]];
        for (let i: i32 = topK; i < found; i++) {
            const sc: f64 = outScores[i];
            if (sc > minTop) {
                outIdx[(topK - 1) | 0] = u32(i);
                let j: i32 = (topK - 1) | 0;
                while (j > 0 && outScores[outIdx[(j - 1) | 0]] < outScores[outIdx[j]]) {
                    const tmp: u32 = outIdx[j];
                    outIdx[j] = outIdx[(j - 1) | 0];
                    outIdx[(j - 1) | 0] = tmp;
                    j = (j - 1) | 0;
                }
                minTop = outScores[outIdx[(topK - 1) | 0]];
            }
        }
        return topK;
    }
    insertionSortIndices(outIdx, outScores, sortLen, cmpScoreDesc);
    return sortLen;
}
