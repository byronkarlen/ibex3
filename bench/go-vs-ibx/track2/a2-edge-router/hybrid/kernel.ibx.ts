import {
  certify,
  decreases,
  invariant,
  jsonFmt,
  matchBytes,
  matchBytesRange,
  maxOut,
  requires,
  type In,
  type Out,
  type i32,
} from "@ibex/prelude";
import { ctBytesEqRange, hexEncode, hmacSha256 } from "@ibex/std/crypto";
import { JsonTokenKind, jsonNextToken } from "@ibex/std/json";
import { parseI32Dec } from "@ibex/std/text";

export function matchRoute(method: In<Uint8Array>, path: In<Uint8Array>): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  const m: i32 = matchBytes(method, ["GET", "POST"] as const);
  if (m === 0) {
    const p: i32 = matchBytes(path, ["/health"] as const);
    return p === 0 ? 10 : -1;
  }
  if (m === 1) {
    const p: i32 = matchBytes(path, [
      "/webhook/alpha",
      "/webhook/beta",
      "/webhook/gamma",
      "/webhook/delta",
      "/__shutdown",
    ] as const);
    if (p >= 0 && p <= 3) return p;
    if (p === 4) return 11;
    return -1;
  }
  return -1;
}

export function verifySignature(
  secret: In<Uint8Array>,
  body: In<Uint8Array>,
  sigHex: In<Uint8Array>,
): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  if (sigHex.length !== 64) return 0;
  const digest = new Uint8Array(32);
  const expectedHex = new Uint8Array(64);
  const dEnd: i32 = hmacSha256(secret, 0, secret.length, body, 0, body.length, digest, 0);
  if (dEnd !== 32) return 0;
  const hEnd: i32 = hexEncode(digest, 0, 32, expectedHex, 0);
  if (hEnd !== 64) return 0;
  return ctBytesEqRange(expectedHex, 0, sigHex, 0, 64) ? 1 : 0;
}

function hexNibble(b: i32): i32 {
  if (b >= 48 && b <= 57) return b - 48;
  if (b >= 65 && b <= 70) return b - 55;
  if (b >= 97 && b <= 102) return b - 87;
  return -1;
}

function decodeJsonAsciiString(
  src: In<Uint8Array>,
  start: i32,
  end: i32,
  out: Out<Uint8Array>,
  maxLen: i32,
): i32 {
  requires(0 <= start && start <= end && end <= src.length);
  requires(0 <= maxLen && maxLen <= out.length);
  let i: i32 = start;
  let o: i32 = 0;
  while (i < end) {
    invariant(start <= i && i <= end && end <= src.length);
    invariant(0 <= o && o <= maxLen && maxLen <= out.length);
    decreases(end - i);
    const b: i32 = src[i];
    if (b >= 128) return -1;
    if (o >= maxLen) return -1;
    if (b !== 92) {
      out[o] = b;
      o = o + 1;
      i = i + 1;
    } else {
      if (i > end - 2) return -1;
      const esc: i32 = src[i + 1];
      if (esc === 34 || esc === 92 || esc === 47) {
        out[o] = esc;
        o = o + 1;
        i = i + 2;
      } else if (esc === 98) {
        out[o] = 8;
        o = o + 1;
        i = i + 2;
      } else if (esc === 102) {
        out[o] = 12;
        o = o + 1;
        i = i + 2;
      } else if (esc === 110) {
        out[o] = 10;
        o = o + 1;
        i = i + 2;
      } else if (esc === 114) {
        out[o] = 13;
        o = o + 1;
        i = i + 2;
      } else if (esc === 116) {
        out[o] = 9;
        o = o + 1;
        i = i + 2;
      } else if (esc === 117) {
        if (i > end - 6) return -1;
        const h0: i32 = hexNibble(src[i + 2]);
        const h1: i32 = hexNibble(src[i + 3]);
        const h2: i32 = hexNibble(src[i + 4]);
        const h3: i32 = hexNibble(src[i + 5]);
        if (h0 !== 0 || h1 !== 0 || h2 < 0 || h2 > 7 || h3 < 0) return -1;
        out[o] = (h2 << 4) | h3;
        o = o + 1;
        i = i + 6;
      } else {
        return -1;
      }
    }
  }
  return o;
}

function isRefundEvent(src: In<Uint8Array>, start: i32, end: i32): i32 {
  requires(0 <= start && start <= end && end <= src.length);
  const tmp = new Uint8Array(16);
  if (matchBytesRange(src, start, end, ["refund"] as const) === 0) {
    return 1;
  }
  const rawLen: i32 = end - start;
  if (rawLen <= 36) {
    const n: i32 = decodeJsonAsciiString(src, start, end, tmp, 16);
    if (n === 6 && matchBytesRange(tmp, 0, 6, ["refund"] as const) === 0) {
      return 1;
    }
  }
  return 0;
}

function skipJsonValue(buf: In<Uint8Array>, startPos: i32, len: i32): i32 {
  requires(0 <= startPos && startPos <= len && len <= buf.length);
  const stack = new Uint8Array(32);
  let depth: i32 = 0;
  let pos: i32 = startPos;
  let mode: i32 = 0; // 0=val, 1=arr_first, 2=obj_first, 3=obj_key, 4=after_val
  while (pos < len) {
    invariant(0 <= pos && pos <= len && len <= buf.length);
    invariant(0 <= depth && depth <= 32);
    decreases(len - pos);
    const tok = jsonNextToken(buf, pos, len);
    if (tok.next <= pos || tok.next > len) return -1;
    pos = tok.next;
    const k: i32 = tok.kind;
    if (mode === 0 || mode === 1) {
      if (mode === 1 && k === JsonTokenKind.RBracket) {
        if (depth <= 0) return -1;
        depth = depth - 1;
        if (depth === 0) return pos;
        mode = 4;
      } else if (
        k === JsonTokenKind.String ||
        k === JsonTokenKind.Number ||
        k === JsonTokenKind.True ||
        k === JsonTokenKind.False ||
        k === JsonTokenKind.Null
      ) {
        if (depth === 0) return pos;
        mode = 4;
      } else if (k === JsonTokenKind.LBracket) {
        if (depth >= 32) return -1;
        stack[depth] = 1;
        depth = depth + 1;
        mode = 1;
      } else if (k === JsonTokenKind.LBrace) {
        if (depth >= 32) return -1;
        stack[depth] = 2;
        depth = depth + 1;
        mode = 2;
      } else {
        return -1;
      }
    } else if (mode === 2 || mode === 3) {
      if (mode === 2 && k === JsonTokenKind.RBrace) {
        if (depth <= 0) return -1;
        depth = depth - 1;
        if (depth === 0) return pos;
        mode = 4;
      } else if (k === JsonTokenKind.String) {
        const colon = jsonNextToken(buf, pos, len);
        if (colon.kind !== JsonTokenKind.Colon || colon.next <= pos || colon.next > len) {
          return -1;
        }
        pos = colon.next;
        mode = 0;
      } else {
        return -1;
      }
    } else {
      // mode === 4: after value inside container
      if (depth <= 0) return -1;
      const top: i32 = stack[depth - 1];
      if (top === 1) {
        if (k === JsonTokenKind.Comma) {
          mode = 0;
        } else if (k === JsonTokenKind.RBracket) {
          depth = depth - 1;
          if (depth === 0) return pos;
          mode = 4;
        } else {
          return -1;
        }
      } else {
        if (k === JsonTokenKind.Comma) {
          mode = 3;
        } else if (k === JsonTokenKind.RBrace) {
          depth = depth - 1;
          if (depth === 0) return pos;
          mode = 4;
        } else {
          return -1;
        }
      }
    }
  }
  return -1;
}

export function parseWebhookBody(
  body: In<Uint8Array>,
  userOut: Out<Uint8Array>,
  fieldsOut: Out<Int32Array>,
): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires(userOut.length >= 128 && fieldsOut.length >= 3);
  const len: i32 = body.length;
  const openTok = jsonNextToken(body, 0, len);
  if (openTok.kind !== JsonTokenKind.LBrace || openTok.next <= 0 || openTok.next > len) {
    return 0;
  }
  let pos: i32 = openTok.next;
  let seenMask: i32 = 0;
  let eventCode: i32 = 1;
  let amount: i32 = 0;
  let userLen: i32 = 0;
  let expectFirst: boolean = true;
  let closed: boolean = false;

  while (pos < len) {
    invariant(0 <= pos && pos <= len && len === body.length);
    invariant(0 <= userLen && userLen <= 128);
    decreases(len - pos);

    const tok = jsonNextToken(body, pos, len);
    if (tok.next <= pos || tok.next > len) return 0;

    if (tok.kind === JsonTokenKind.RBrace) {
      pos = tok.next;
      closed = true;
      break;
    }

    let keyStart: i32 = 0;
    let keyEnd: i32 = 0;
    if (expectFirst) {
      expectFirst = false;
      if (tok.kind !== JsonTokenKind.String) return 0;
      if (tok.start < 0 || tok.end < tok.start || tok.end > len) return 0;
      keyStart = tok.start;
      keyEnd = tok.end;
      pos = tok.next;
    } else {
      if (tok.kind !== JsonTokenKind.Comma) return 0;
      pos = tok.next;
      const keyTok = jsonNextToken(body, pos, len);
      if (keyTok.kind !== JsonTokenKind.String || keyTok.next <= pos || keyTok.next > len) {
        return 0;
      }
      if (keyTok.start < 0 || keyTok.end < keyTok.start || keyTok.end > len) return 0;
      keyStart = keyTok.start;
      keyEnd = keyTok.end;
      pos = keyTok.next;
    }

    const colon = jsonNextToken(body, pos, len);
    if (colon.kind !== JsonTokenKind.Colon || colon.next <= pos || colon.next > len) {
      return 0;
    }
    pos = colon.next;

    const keyId: i32 = matchBytesRange(body, keyStart, keyEnd, [
      "event",
      "amount",
      "user",
    ] as const);

    if (keyId === 0) {
      const val = jsonNextToken(body, pos, len);
      if (val.kind !== JsonTokenKind.String || val.next <= pos || val.next > len) return 0;
      if (val.start < 0 || val.end < val.start || val.end > len) return 0;
      eventCode = isRefundEvent(body, val.start, val.end) === 1 ? 0 : 1;
      seenMask = seenMask | 1;
      pos = val.next;
    } else if (keyId === 1) {
      const val = jsonNextToken(body, pos, len);
      if (val.kind !== JsonTokenKind.Number || val.next <= pos || val.next > len) return 0;
      if (val.start < 0 || val.end < val.start || val.end > len) return 0;
      const parsed = parseI32Dec(body, val.start, val.end);
      if (!parsed.ok || parsed.next !== val.end) return 0;
      amount = parsed.value;
      seenMask = seenMask | 2;
      pos = val.next;
    } else if (keyId === 2) {
      const val = jsonNextToken(body, pos, len);
      if (val.kind !== JsonTokenKind.String || val.next <= pos || val.next > len) return 0;
      if (val.start < 0 || val.end < val.start || val.end > len) return 0;
      const uLen: i32 = decodeJsonAsciiString(body, val.start, val.end, userOut, 128);
      if (uLen < 0 || uLen > 128) return 0;
      userLen = uLen;
      seenMask = seenMask | 4;
      pos = val.next;
    } else {
      const nextPos: i32 = skipJsonValue(body, pos, len);
      if (nextPos <= pos || nextPos > len) return 0;
      pos = nextPos;
    }
  }

  if (!closed) return 0;
  if ((seenMask & 7) !== 7) return 0;

  const trailing = jsonNextToken(body, pos, len);
  if (trailing.kind !== JsonTokenKind.Eof) return 0;

  fieldsOut[0] = eventCode;
  fieldsOut[1] = amount;
  fieldsOut[2] = userLen;
  return 1;
}

export function formatWebhookResp(
  out: Out<Uint8Array>,
  tenantId: i32,
  allow: boolean,
  fee: i32,
  user: In<Uint8Array>,
): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires(user.length <= 128);
  maxOut(out, 6 * user.length + 74);
  return jsonFmt(
    out,
    0,
  )`{"ok":true,"tenant":${tenantId},"allow":${allow},"fee":${fee},"user":${user}}`;
}
