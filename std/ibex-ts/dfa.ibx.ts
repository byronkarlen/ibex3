// @ibex/std/dfa — Certified reusable byte-DFA runner & pure bit-exact builder helpers (LLP 0020.019 §3.4).
//
// When a caller passes a sealed `ConstTable` transition matrix (`i32Table` or `comptimeI32Table`)
// to `dfaRunRange` / `dfaMatch`, Pillar 1A concretely discharges `requires(forall(...))` at the
// call site so imported runners eliminate 100% of runtime bounds checks even under `--contracts erase`.

import {
    certify,
    forall,
    invariant,
    requires,
    type In,
    type Out,
    type StrSlice,
    type i32,
} from "@ibex/prelude";

/** Run a byte DFA (`trans[state * 256 + byte] -> nextState`, `-1` = dead) over `buf[start..end]`.
 * Returns `accept[finalState]` (`0` = reject, `> 0` = accept tag/token ID), or `0` on dead/invalid range. */
export function dfaRunRange(
    trans: In<Int32Array>,
    accept: In<Uint8Array>,
    numStates: i32,
    buf: In<Uint8Array>,
    start: i32,
    end: i32,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(numStates >= 1 && numStates <= 4096);
    requires(trans.length >= numStates * 256);
    requires(accept.length >= numStates);
    requires(forall(0, trans.length, (k) => -1 <= trans[k] && trans[k] < numStates));
    if (start < 0 || start > end || end > buf.length) {
        return 0;
    }
    let st: i32 = 0;
    for (let i: i32 = start; i < end; i++) {
        invariant(st >= 0 && st < numStates);
        const b: i32 = buf[i];
        const next: i32 = trans[st * 256 + b];
        if (next < 0) {
            return 0;
        }
        st = next;
    }
    return accept[st];
}

/** Run a byte DFA over an entire `StrSlice`. Returns `accept[finalState]` or `0` on dead state. */
export function dfaMatch(
    trans: In<Int32Array>,
    accept: In<Uint8Array>,
    numStates: i32,
    src: StrSlice,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(numStates >= 1 && numStates <= 4096);
    requires(trans.length >= numStates * 256);
    requires(accept.length >= numStates);
    requires(forall(0, trans.length, (k) => -1 <= trans[k] && trans[k] < numStates));
    let st: i32 = 0;
    for (let i: i32 = 0; i < src.length; i++) {
        invariant(st >= 0 && st < numStates);
        const b: i32 = src[i];
        const next: i32 = trans[st * 256 + b];
        if (next < 0) {
            return 0;
        }
        st = next;
    }
    return accept[st];
}

/** Initialize a DFA transition buffer to `-1` (dead state) everywhere. Usable inside `comptimeI32Table`. */
export function dfaInitDead(out: Out<Int32Array>): void {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    for (let i: i32 = 0; i < out.length; i++) {
        out[i] = -1;
    }
}

/** Set transition `(state, byteVal) -> nextState` in a `numStates * 256` transition buffer (no-op if OOB). */
export function dfaSetByte(
    out: Out<Int32Array>,
    state: i32,
    byteVal: i32,
    nextState: i32,
): void {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (state < 0 || state >= 4096 || byteVal < 0 || byteVal > 255) {
        return;
    }
    const idx: i32 = state * 256 + byteVal;
    if (idx >= 0 && idx < out.length) {
        out[idx] = nextState;
    }
}

/** Set transitions `(state, b) -> nextState` for every byte `loByte <= b <= hiByte` (`0..=255`). */
export function dfaSetRange(
    out: Out<Int32Array>,
    state: i32,
    loByte: i32,
    hiByte: i32,
    nextState: i32,
): void {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (state < 0 || state >= 4096 || loByte < 0 || hiByte > 255 || loByte > hiByte) {
        return;
    }
    const base: i32 = state * 256;
    for (let b: i32 = 0; b < 256; b++) {
        if (b >= loByte && b <= hiByte) {
            const idx: i32 = base + b;
            if (idx >= 0 && idx < out.length) {
                out[idx] = nextState;
            }
        }
    }
}

/** Set transitions `(state, b) -> nextState` for every byte present in `chars`. */
export function dfaSetBytes(
    out: Out<Int32Array>,
    state: i32,
    chars: StrSlice,
    nextState: i32,
): void {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (state < 0 || state >= 4096) {
        return;
    }
    const base: i32 = state * 256;
    for (let i: i32 = 0; i < chars.length; i++) {
        const b: i32 = chars[i];
        const idx: i32 = base + b;
        if (idx >= 0 && idx < out.length) {
            out[idx] = nextState;
        }
    }
}
