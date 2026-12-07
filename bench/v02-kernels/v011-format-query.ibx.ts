import {
    i32,
    f64,
    brand,
    unbrand,
    bytes,
    certify,
    requires,
    ensures,
    writeBytes,
    writeI32Dec,
    writeF64Dec,
    type Value,
    type Brand,
    type In,
    type Out,
} from "@ibex/prelude";

const FormatMode = { Compact: 0, Verbose: 1, Csv: 2 } as const;
type FormatMode = (typeof FormatMode)[keyof typeof FormatMode];

type Score = Brand<i32, "Score">;
type Option<T> =
    | Value<{ readonly kind: 0 }>
    | Value<{ readonly kind: 1; readonly value: T }>;

const MAX_RECORD_BYTES: i32 = 96;

function countMatching(
    scores: In<Int32Array>,
    pred: (val: i32) => boolean,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap");
    let count: i32 = 0;
    for (let i = 0; i < scores.length; i++) {
        if (pred(scores[i])) {
            count = (count + 1) | 0;
        }
    }
    return count;
}

function summarizeScores(
    scores: In<Int32Array>,
    threshold: i32,
): Value<{ readonly matched: i32; readonly best: Option<Score>; readonly total: f64 }> {
    certify("no-alloc", "bounds-eliminated", "no-trap");
    const matched: i32 = countMatching(scores, (v: i32): boolean => v >= threshold);
    let hasBest: boolean = false;
    let bestVal: i32 = 0;
    let total: f64 = 0.0;
    for (let i = 0; i < scores.length; i++) {
        const s: i32 = scores[i];
        if (s >= threshold) {
            total += f64(s);
            if (!hasBest || s > bestVal) {
                hasBest = true;
                bestVal = s;
            }
        }
    }
    const best: Option<Score> = hasBest
        ? { kind: 1, value: brand<Score>(bestVal) }
        : { kind: 0 };
    return { matched, best, total };
}

export function formatScoreReport(
    scores: In<Int32Array>,
    threshold: i32,
    mode: FormatMode,
    out: Out<Uint8Array>,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap");
    requires(out.length >= MAX_RECORD_BYTES);
    ensures((r: i32) => r >= 0 && r <= out.length);

    const { matched, best, total } = summarizeScores(scores, threshold);
    let pos: i32 = 0;
    switch (mode) {
        case FormatMode.Compact:
            pos = writeBytes(out, pos, bytes("n="));
            break;
        case FormatMode.Verbose:
            pos = writeBytes(out, pos, bytes("matched="));
            break;
        case FormatMode.Csv:
            pos = writeBytes(out, pos, bytes("csv:"));
            break;
    }
    pos = writeI32Dec(out, pos, matched);
    pos = writeBytes(out, pos, bytes(",sum="));
    pos = writeF64Dec(out, pos, total);
    switch (best.kind) {
        case 0:
            pos = writeBytes(out, pos, bytes(",best=none"));
            break;
        case 1:
            pos = writeBytes(out, pos, bytes(",best="));
            pos = writeI32Dec(out, pos, unbrand(best.value));
            break;
    }
    return pos;
}

function benchMain(): f64 {
    const scores = new Int32Array(6);
    scores[0] = 10;
    scores[1] = 42;
    scores[2] = 7;
    scores[3] = 99;
    scores[4] = 25;
    scores[5] = 100;
    const out = new Uint8Array(128);
    const n0: i32 = formatScoreReport(scores, i32(25), FormatMode.Compact, out);
    const n1: i32 = formatScoreReport(scores, i32(25), FormatMode.Verbose, out);
    const n2: i32 = formatScoreReport(scores, i32(200), FormatMode.Csv, out);
    return f64((n0 + n1 + n2) | 0);
}
