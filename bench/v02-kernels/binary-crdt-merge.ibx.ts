// Real-world kernel 2: Deterministic binary LWW-Element-Set CRDT log merge (16 bytes/entry).
// Wire format per 16-byte record:
//   +0: key (u32 LE) | +4: lamport (u32 LE) | +8: nodeId (u16 LE) | +10: op (u8) | +11: flags (u8) | +12: value (f32 LE)

const OP_PUT: i32 = 1;
const OP_DEL: i32 = 2;
const OP_ADD: i32 = 3;
const REC_BYTES: i32 = 16;

function copyRecord(src: BytesView, srcOff: i32, dst: Uint8Array, dstOff: i32): void {
    writeU32LE(dst, dstOff, readU32LE(src, srcOff));
    writeU32LE(dst, (dstOff + 4) | 0, readU32LE(src, (srcOff + 4) | 0));
    writeU16LE(dst, (dstOff + 8) | 0, readU16LE(src, (srcOff + 8) | 0));
    dst[(dstOff + 10) | 0] = src[(srcOff + 10) | 0];
    dst[(dstOff + 11) | 0] = src[(srcOff + 11) | 0];
    writeF32LE(dst, (dstOff + 12) | 0, readF32LE(src, (srcOff + 12) | 0));
}

export function mergeCrdtLogs(
    logA: BytesView,
    logB: BytesView,
    outBuf: Uint8Array,
): i32 {
    const lenA: i32 = i32(logA.length);
    const lenB: i32 = i32(logB.length);
    const cap: i32 = i32(outBuf.length);
    let pa: i32 = 0;
    let pb: i32 = 0;
    let po: i32 = 0;

    while ((pa + REC_BYTES) <= lenA && (pb + REC_BYTES) <= lenB && (po + REC_BYTES) <= cap) {
        const ka: u32 = readU32LE(logA, pa);
        const kb: u32 = readU32LE(logB, pb);
        if (ka < kb) {
            copyRecord(logA, pa, outBuf, po);
            pa = (pa + REC_BYTES) | 0;
            po = (po + REC_BYTES) | 0;
        } else if (kb < ka) {
            copyRecord(logB, pb, outBuf, po);
            pb = (pb + REC_BYTES) | 0;
            po = (po + REC_BYTES) | 0;
        } else {
            // Same key: resolve conflict deterministically by (lamport, nodeId) or op semantics!
            const la: u32 = readU32LE(logA, (pa + 4) | 0);
            const lb: u32 = readU32LE(logB, (pb + 4) | 0);
            const na: u32 = readU16LE(logA, (pa + 8) | 0);
            const nb: u32 = readU16LE(logB, (pb + 8) | 0);
            const opa: i32 = i32(logA[(pa + 10) | 0]);
            const opb: i32 = i32(logB[(pb + 10) | 0]);
            if (opa === OP_ADD && opb === OP_ADD) {
                // Commutative counter delta merge: sum both values & take max Lamport clock.
                const maxL: u32 = la >= lb ? la : lb;
                const maxN: u32 = la > lb ? na : (lb > la ? nb : (na >= nb ? na : nb));
                const sumV: f64 = readF32LE(logA, (pa + 12) | 0) + readF32LE(logB, (pb + 12) | 0);
                writeU32LE(outBuf, po, ka);
                writeU32LE(outBuf, (po + 4) | 0, maxL);
                writeU16LE(outBuf, (po + 8) | 0, maxN);
                outBuf[(po + 10) | 0] = u32(OP_ADD);
                outBuf[(po + 11) | 0] = u32(0);
                writeF32LE(outBuf, (po + 12) | 0, sumV);
            } else {
                const aWins: boolean = la > lb || (la === lb && na >= nb);
                const winOp: i32 = aWins ? opa : opb;
                switch (winOp) {
                    case OP_PUT:
                    case OP_ADD:
                        if (aWins) {
                            copyRecord(logA, pa, outBuf, po);
                        } else {
                            copyRecord(logB, pb, outBuf, po);
                        }
                        break;
                    case OP_DEL:
                        // Tombstone zeroes payload deterministically.
                        writeU32LE(outBuf, po, ka);
                        writeU32LE(outBuf, (po + 4) | 0, aWins ? la : lb);
                        writeU16LE(outBuf, (po + 8) | 0, aWins ? na : nb);
                        outBuf[(po + 10) | 0] = u32(OP_DEL);
                        outBuf[(po + 11) | 0] = u32(1);
                        writeF32LE(outBuf, (po + 12) | 0, 0.0);
                        break;
                    default:
                        copyRecord(logA, pa, outBuf, po);
                        break;
                }
            }
            pa = (pa + REC_BYTES) | 0;
            pb = (pb + REC_BYTES) | 0;
            po = (po + REC_BYTES) | 0;
        }
    }
    while ((pa + REC_BYTES) <= lenA && (po + REC_BYTES) <= cap) {
        copyRecord(logA, pa, outBuf, po);
        pa = (pa + REC_BYTES) | 0;
        po = (po + REC_BYTES) | 0;
    }
    while ((pb + REC_BYTES) <= lenB && (po + REC_BYTES) <= cap) {
        copyRecord(logB, pb, outBuf, po);
        pb = (pb + REC_BYTES) | 0;
        po = (po + REC_BYTES) | 0;
    }
    return idiv(po, REC_BYTES);
}
