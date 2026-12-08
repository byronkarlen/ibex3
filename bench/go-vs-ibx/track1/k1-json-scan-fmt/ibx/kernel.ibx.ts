import {
  bytes,
  certify,
  decreases,
  invariant,
  jsonFmt,
  matchBytesRange,
  requires,
  strSlice,
  writeBytes,
  type In,
  type Out,
  type StrSlice,
  type i32,
} from "@ibex/prelude";
import { JsonTokenKind, jsonNextToken } from "@ibex/std/json";
import { parseI32Dec } from "@ibex/std/text";

export function filterJsonLogs(
  input: In<Uint8Array>,
  starts: In<Int32Array>,
  ends: In<Int32Array>,
  numLines: i32,
  minMs: i32,
  out: Out<Uint8Array>,
): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires(numLines >= 0 && numLines <= starts.length && numLines <= ends.length);

  let outPos: i32 = 0;

  for (let i: i32 = 0; i < numLines; i++) {
    invariant(0 <= outPos && outPos <= out.length);

    const lineStart: i32 = starts[i];
    const lineEnd: i32 = ends[i];
    if (lineStart < 0 || lineEnd < lineStart || lineEnd > input.length) {
      continue;
    }

    const openTok = jsonNextToken(input, lineStart, lineEnd);
    if (
      openTok.kind !== JsonTokenKind.LBrace ||
      openTok.next <= lineStart ||
      openTok.next > lineEnd
    ) {
      continue;
    }

    let pos: i32 = openTok.next;
    let hasLvl: boolean = false;
    let hasSvc: boolean = false;
    let hasMs: boolean = false;
    let malformed: boolean = false;
    let lvl: i32 = 0;
    let ms: i32 = 0;
    let svcStart: i32 = 0;
    let svcEnd: i32 = 0;

    while (pos < lineEnd) {
      invariant(
        0 <= lineStart &&
          lineStart <= pos &&
          pos <= lineEnd &&
          lineEnd <= input.length &&
          0 <= svcStart &&
          svcStart <= svcEnd &&
          svcEnd <= input.length,
      );
      decreases(lineEnd - pos);

      const keyTok = jsonNextToken(input, pos, lineEnd);
      if (keyTok.kind === JsonTokenKind.RBrace) {
        break;
      }
      if (
        keyTok.kind !== JsonTokenKind.String ||
        keyTok.next <= pos ||
        keyTok.next > lineEnd ||
        keyTok.start < lineStart ||
        keyTok.end < keyTok.start ||
        keyTok.end > lineEnd
      ) {
        malformed = true;
        break;
      }
      const keyNext: i32 = keyTok.next;

      const colonTok = jsonNextToken(input, keyNext, lineEnd);
      if (
        colonTok.kind !== JsonTokenKind.Colon ||
        colonTok.next <= keyNext ||
        colonTok.next > lineEnd
      ) {
        malformed = true;
        break;
      }
      const colonNext: i32 = colonTok.next;

      const valTok = jsonNextToken(input, colonNext, lineEnd);
      if (
        valTok.kind === JsonTokenKind.Eof ||
        valTok.kind === JsonTokenKind.Error ||
        valTok.next <= colonNext ||
        valTok.next > lineEnd ||
        valTok.start < lineStart ||
        valTok.end < valTok.start ||
        valTok.end > lineEnd
      ) {
        malformed = true;
        break;
      }

      const keyId: i32 = matchBytesRange(
        input,
        keyTok.start,
        keyTok.end,
        ["lvl", "svc", "ms"] as const,
      );
      if (keyId === 0) {
        if (valTok.kind !== JsonTokenKind.Number) {
          malformed = true;
          break;
        }
        const parsed = parseI32Dec(input, valTok.start, valTok.end);
        if (!parsed.ok || parsed.next !== valTok.end) {
          malformed = true;
          break;
        }
        lvl = parsed.value;
        hasLvl = true;
        if (lvl < 2) {
          malformed = true;
          break;
        }
      } else if (keyId === 1) {
        if (valTok.kind !== JsonTokenKind.String) {
          malformed = true;
          break;
        }
        svcStart = valTok.start;
        svcEnd = valTok.end;
        hasSvc = true;
      } else if (keyId === 2) {
        if (valTok.kind !== JsonTokenKind.Number) {
          malformed = true;
          break;
        }
        const parsed = parseI32Dec(input, valTok.start, valTok.end);
        if (!parsed.ok || parsed.next !== valTok.end) {
          malformed = true;
          break;
        }
        ms = parsed.value;
        hasMs = true;
        if (ms < minMs) {
          malformed = true;
          break;
        }
      } else {
        if (
          valTok.kind !== JsonTokenKind.String &&
          valTok.kind !== JsonTokenKind.Number &&
          valTok.kind !== JsonTokenKind.True &&
          valTok.kind !== JsonTokenKind.False &&
          valTok.kind !== JsonTokenKind.Null
        ) {
          malformed = true;
          break;
        }
      }

      const valNext: i32 = valTok.next;
      const sepTok = jsonNextToken(input, valNext, lineEnd);
      if (hasLvl && hasSvc && hasMs) {
        if (
          sepTok.kind !== JsonTokenKind.Comma &&
          sepTok.kind !== JsonTokenKind.RBrace
        ) {
          malformed = true;
        }
        break;
      }
      if (sepTok.kind === JsonTokenKind.Comma) {
        if (sepTok.next <= valNext || sepTok.next > lineEnd) {
          malformed = true;
          break;
        }
        pos = sepTok.next;
      } else if (sepTok.kind === JsonTokenKind.RBrace) {
        break;
      } else {
        malformed = true;
        break;
      }
    }

    if (malformed || !hasLvl || !hasSvc || !hasMs || lvl < 2 || ms < minMs) {
      continue;
    }

    if (svcStart < 0 || svcEnd < svcStart || svcEnd > input.length) {
      continue;
    }
    const svc: StrSlice = strSlice(input, svcStart, svcEnd);
    if (svc.length > 4096) {
      return outPos;
    }
    const need: i32 = 64 + 6 * svc.length;
    if (out.length < need || outPos > out.length - need) {
      return outPos;
    }

    outPos = jsonFmt(out, outPos)`{"svc":${svc},"ms":${ms},"lvl":${lvl}}`;
    outPos = writeBytes(out, outPos, bytes("\n"));
  }

  return outPos;
}
