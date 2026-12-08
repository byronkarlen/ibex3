// @ibex/std/bitset — Zero-TCB dense Uint32Array bitset operations & SWAR popcount (LLP 0020.010).

import {
    certify,
    i32,
    requires,
    u32,
    type In,
    type InOut,
} from "@ibex/prelude";

export function bitsetTestWord(words: In<Uint32Array>, wordIdx: i32, bitInWord: i32): boolean {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(0 <= wordIdx && wordIdx < words.length && 0 <= bitInWord && bitInWord < 32);
    const mask: u32 = (u32(1) << u32(bitInWord)) >>> 0;
    return ((words[wordIdx] & mask) >>> 0) !== u32(0);
}

export function bitsetSetWord(words: InOut<Uint32Array>, wordIdx: i32, bitInWord: i32): void {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(0 <= wordIdx && wordIdx < words.length && 0 <= bitInWord && bitInWord < 32);
    const mask: u32 = (u32(1) << u32(bitInWord)) >>> 0;
    words[wordIdx] = (words[wordIdx] | mask) >>> 0;
}

export function bitsetClearWord(words: InOut<Uint32Array>, wordIdx: i32, bitInWord: i32): void {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(0 <= wordIdx && wordIdx < words.length && 0 <= bitInWord && bitInWord < 32);
    const mask: u32 = (~((u32(1) << u32(bitInWord)) >>> 0)) >>> 0;
    words[wordIdx] = (words[wordIdx] & mask) >>> 0;
}

export function bitsetTestBit(words: In<Uint32Array>, bit: i32): boolean {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (bit < 0) {
        return false;
    }
    const w: i32 = bit >> 5;
    if (w < 0 || w >= words.length) {
        return false;
    }
    const b: i32 = bit & 31;
    const mask: u32 = (u32(1) << u32(b)) >>> 0;
    return ((words[w] & mask) >>> 0) !== u32(0);
}

export function bitsetSetBit(words: InOut<Uint32Array>, bit: i32): boolean {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (bit < 0) {
        return false;
    }
    const w: i32 = bit >> 5;
    if (w < 0 || w >= words.length) {
        return false;
    }
    const b: i32 = bit & 31;
    const mask: u32 = (u32(1) << u32(b)) >>> 0;
    words[w] = (words[w] | mask) >>> 0;
    return true;
}

export function bitsetClearBit(words: InOut<Uint32Array>, bit: i32): boolean {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    if (bit < 0) {
        return false;
    }
    const w: i32 = bit >> 5;
    if (w < 0 || w >= words.length) {
        return false;
    }
    const b: i32 = bit & 31;
    const mask: u32 = (~((u32(1) << u32(b)) >>> 0)) >>> 0;
    words[w] = (words[w] & mask) >>> 0;
    return true;
}

export function popcnt32(x: u32): u32 {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    let v: u32 = (x - (((x >>> 1) & u32(0x55555555)) >>> 0)) >>> 0;
    v = (((v & u32(0x33333333)) >>> 0) + (((v >>> 2) & u32(0x33333333)) >>> 0)) >>> 0;
    v = (((v + (v >>> 4)) >>> 0) & u32(0x0f0f0f0f)) >>> 0;
    return ((Math.imul(v | 0, 0x01010101) >>> 0) >>> 24) >>> 0;
}

export function bitsetPopcountWrap(words: In<Uint32Array>): u32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    let acc: u32 = u32(0);
    for (let i: i32 = 0; i < words.length; i++) {
        acc = (acc + popcnt32(words[i])) >>> 0;
    }
    return acc;
}
