// @ibex/std/hash — Zero-TCB 32-bit hashing & flat open-addressed i32 hash map (LLP 0020.010).

import {
    certify,
    i32,
    requires,
    u32,
    umod,
    type In,
    type InOut,
} from "@ibex/prelude";

export function fnv1a32(buf: In<Uint8Array>, start: i32, end: i32): u32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(0 <= start && start <= end && end <= buf.length);
    let h: u32 = u32(0x811c9dc5);
    for (let i: i32 = start; i < end; i++) {
        h = (h ^ u32(buf[i])) >>> 0;
        h = Math.imul(h | 0, 0x01000193) >>> 0;
    }
    return h;
}

export function murmur3Mix32(k: u32): u32 {
    certify("no-alloc", "no-trap", "terminates", "bit-exact");
    let h: u32 = (k ^ (k >>> 16)) >>> 0;
    h = Math.imul(h | 0, 0x85ebca6b | 0) >>> 0;
    h = (h ^ (h >>> 13)) >>> 0;
    h = Math.imul(h | 0, 0xc2b2ae35 | 0) >>> 0;
    h = (h ^ (h >>> 16)) >>> 0;
    return h;
}

export function flatMapI32Find(
    keys: In<Int32Array>,
    states: In<Uint8Array>,
    key: i32,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(keys.length === states.length && keys.length > 0);
    const cap: i32 = keys.length;
    const h: u32 = murmur3Mix32(key >>> 0);
    for (let probe: i32 = 0; probe < cap; probe++) {
        const uSlot: u32 = umod((h + u32(probe)) >>> 0, u32(cap));
        const slot: i32 = i32(uSlot);
        const st: i32 = states[slot];
        if (st === 0) {
            return -1;
        }
        if (st === 1 && keys[slot] === key) {
            return slot;
        }
    }
    return -1;
}

export function flatMapI32Insert(
    keys: InOut<Int32Array>,
    vals: InOut<Int32Array>,
    states: InOut<Uint8Array>,
    key: i32,
    val: i32,
): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
    requires(keys.length === vals.length && keys.length === states.length && keys.length > 0);
    const cap: i32 = keys.length;
    const h: u32 = murmur3Mix32(key >>> 0);
    let tomb: i32 = -1;
    for (let probe: i32 = 0; probe < cap; probe++) {
        const uSlot: u32 = umod((h + u32(probe)) >>> 0, u32(cap));
        const slot: i32 = i32(uSlot);
        const st: i32 = states[slot];
        if (st === 0) {
            const dst: i32 = tomb >= 0 ? tomb : slot;
            if (dst >= 0 && dst < cap) {
                keys[dst] = key;
                vals[dst] = val;
                states[dst] = 1;
                return dst;
            }
            return -1;
        }
        if (st === 1 && keys[slot] === key) {
            vals[slot] = val;
            return slot;
        }
        if (st === 2 && tomb < 0) {
            tomb = slot;
        }
    }
    if (tomb >= 0 && tomb < cap) {
        keys[tomb] = key;
        vals[tomb] = val;
        states[tomb] = 1;
        return tomb;
    }
    return -1;
}
