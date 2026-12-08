//! Built-in compact authoring reference (`ibex3c --ibx --guide [topic] [--json]`)
//! and live auto-extracted `@ibex/std/*` API catalog (zero drift from `std_embed.rs`).

use std::fmt::Write as _;

use crate::diag::push_json_str;
use crate::std_embed::ALL_STD_MODULES;

#[derive(Clone, Debug)]
pub struct StdExportItem {
    pub kind: &'static str, // "function" | "type" | "const"
    pub name: String,
    pub signature: String,
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
    pub doc: String,
}

#[derive(Clone, Debug)]
pub struct StdModuleCatalog {
    pub module: &'static str,
    pub short_name: &'static str,
    pub items: Vec<StdExportItem>,
}

/// Extract exported `function`, `type`, and `const` items + leading `requires(...)` clauses
/// directly from an embedded `@ibex/std/*` source file so the guide can never drift.
pub fn extract_std_module_catalog(module: &'static str, src: &str) -> StdModuleCatalog {
    let short_name = module.strip_prefix("@ibex/std/").unwrap_or(module);
    let lines: Vec<&str> = src.lines().collect();
    let mut items = Vec::new();
    let mut i = 0usize;

    while i < lines.len() {
        let trimmed = lines[i].trim();
        if let Some(rest) = trimmed.strip_prefix("export function ") {
            let doc = extract_preceding_doc(&lines, i);
            let name = ident_prefix(rest);
            let (sig, body_start_line) = collect_fn_signature(&lines, i);
            let (requires, ensures) = collect_leading_contracts(&lines, body_start_line);
            items.push(StdExportItem {
                kind: "function",
                name,
                signature: sig,
                requires,
                ensures,
                doc,
            });
            i = body_start_line.max(i + 1);
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("export type ") {
            let doc = extract_preceding_doc(&lines, i);
            let name = ident_prefix(rest);
            let (sig, end_line) = collect_until_semicolon(&lines, i);
            items.push(StdExportItem {
                kind: "type",
                name,
                signature: sig,
                requires: Vec::new(),
                ensures: Vec::new(),
                doc,
            });
            i = (end_line + 1).max(i + 1);
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("export const ") {
            let doc = extract_preceding_doc(&lines, i);
            let name = ident_prefix(rest);
            let (sig, end_line) = collect_until_semicolon(&lines, i);
            items.push(StdExportItem {
                kind: "const",
                name,
                signature: sig,
                requires: Vec::new(),
                ensures: Vec::new(),
                doc,
            });
            i = (end_line + 1).max(i + 1);
            continue;
        }
        i += 1;
    }

    StdModuleCatalog {
        module,
        short_name,
        items,
    }
}

fn ident_prefix(s: &str) -> String {
    s.chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
        .collect()
}

fn extract_preceding_doc(lines: &[&str], idx: usize) -> String {
    if idx == 0 {
        return String::new();
    }
    let mut j = idx - 1;
    let mut raw = Vec::new();
    while j > 0 && lines[j].trim().is_empty() {
        j -= 1;
    }
    let t = lines[j].trim();
    if t.starts_with("//") {
        let mut cur = j;
        loop {
            let lt = lines[cur].trim();
            if let Some(s) = lt.strip_prefix("///").or_else(|| lt.strip_prefix("//")) {
                let c = s.trim();
                if !c.is_empty() && !c.starts_with("@ibx") {
                    raw.push(c.to_owned());
                }
            } else {
                break;
            }
            if cur == 0 {
                break;
            }
            cur -= 1;
        }
        raw.reverse();
    } else if t.ends_with("*/") {
        let mut cur = j;
        loop {
            let lt = lines[cur].trim();
            let cleaned = lt
                .trim_start_matches("/**")
                .trim_start_matches("/*")
                .trim_end_matches("*/")
                .trim_start_matches('*')
                .trim();
            if !cleaned.is_empty() {
                raw.push(cleaned.to_owned());
            }
            if lt.starts_with("/*") || cur == 0 {
                break;
            }
            cur -= 1;
        }
        raw.reverse();
    }
    let joined = raw.join(" ");
    if joined.chars().count() > 260 {
        let mut end = 0;
        for (i, (byte_idx, _)) in joined.char_indices().enumerate() {
            if i == 257 {
                end = byte_idx;
                break;
            }
        }
        format!("{}...", &joined[..end])
    } else {
        joined
    }
}

fn collapse_ws(parts: &[String]) -> String {
    let mut out = String::new();
    let mut prev_space = true;
    for p in parts {
        for ch in p.chars() {
            if ch.is_whitespace() {
                if !prev_space {
                    out.push(' ');
                    prev_space = true;
                }
            } else {
                out.push(ch);
                prev_space = false;
            }
        }
        if !prev_space {
            out.push(' ');
            prev_space = true;
        }
    }
    let s = out.trim();
    s.replace("( ", "(")
        .replace(" )", ")")
        .replace(",)", ")")
        .replace(", }", " }")
}

fn collect_fn_signature(lines: &[&str], start: usize) -> (String, usize) {
    let mut parts = Vec::new();
    let mut i = start;
    while i < lines.len() && i < start + 24 {
        let t = lines[i].trim();
        if let Some(before) = t.strip_suffix('{') {
            parts.push(before.trim().to_owned());
            return (
                collapse_ws(&parts).trim_start_matches("export ").to_owned(),
                i + 1,
            );
        }
        if let Some(pos) = t.find(") :")
            .or_else(|| t.find("):"))
            && let Some(brace) = t[pos..].find('{')
        {
            parts.push(t[..pos + brace].trim().to_owned());
            return (
                collapse_ws(&parts).trim_start_matches("export ").to_owned(),
                i + 1,
            );
        }
        parts.push(t.to_owned());
        i += 1;
    }
    (collapse_ws(&parts).trim_start_matches("export ").to_owned(), i)
}

fn collect_until_semicolon(lines: &[&str], start: usize) -> (String, usize) {
    let mut parts = Vec::new();
    let mut i = start;
    let mut brace_depth: i32 = 0;
    while i < lines.len() && i < start + 24 {
        let t = lines[i].trim();
        let code_part = match t.find("//") {
            Some(c) if !t[..c].contains('"') => t[..c].trim(),
            _ => t,
        };
        for ch in code_part.chars() {
            match ch {
                '{' => brace_depth += 1,
                '}' => brace_depth = (brace_depth - 1).max(0),
                _ => {}
            }
        }
        parts.push(code_part.to_owned());
        if brace_depth == 0 && code_part.ends_with(';') {
            break;
        }
        i += 1;
    }
    let sig = collapse_ws(&parts)
        .trim_start_matches("export ")
        .trim_end_matches(';')
        .to_owned();
    (sig, i)
}

fn collect_leading_contracts(lines: &[&str], body_start: usize) -> (Vec<String>, Vec<String>) {
    let mut reqs = Vec::new();
    let mut enss = Vec::new();
    let mut i = body_start;
    let limit = (body_start + 40).min(lines.len());
    while i < limit {
        let t = lines[i].trim();
        if t.is_empty() || t.starts_with("//") || t.starts_with("certify(") {
            i += 1;
            continue;
        }
        if t.starts_with("requires(") || t.starts_with("maxOut(") || t.starts_with("ensures(") {
            let is_ens = t.starts_with("ensures(");
            let mut parts = vec![t.to_owned()];
            while !parts.last().unwrap().ends_with(';') && i + 1 < limit {
                i += 1;
                parts.push(lines[i].trim().to_owned());
            }
            let text = collapse_ws(&parts).trim_end_matches(';').to_owned();
            if is_ens {
                enss.push(text);
            } else {
                reqs.push(text);
            }
            i += 1;
            continue;
        }
        break;
    }
    (reqs, enss)
}

/// Extract the full live catalog across all embedded `@ibex/std/*` modules.
pub fn std_catalog() -> Vec<StdModuleCatalog> {
    ALL_STD_MODULES
        .iter()
        .map(|&(m, src)| extract_std_module_catalog(m, src))
        .collect()
}

/// Look up which `@ibex/std/*` module exports `symbol` (for actionable `IBX1009`/`IBX1015` hints).
pub(crate) fn find_std_symbol_module(symbol: &str) -> Option<&'static str> {
    for &(m, src) in ALL_STD_MODULES {
        let cat = extract_std_module_catalog(m, src);
        if cat.items.iter().any(|it| it.name == symbol) {
            return Some(m);
        }
    }
    None
}

const GUIDE_OVERVIEW: &str = r#"# Ibex TS (v0.18) Quick Authoring Guide (`ibex3c --ibx --guide`)

## 1. Workflow & Topics
- Query stdlib signatures + `requires`/`ensures`: `ibex3c --ibx --guide std` or `--guide std/<mod>`
- Compact prelude summary (prefer over 425-line `--ibx-prelude`): `ibex3c --ibx --guide prelude`
- Deeper recipes: `--guide idioms` | Error table: `--guide errors` | Machine JSON: add `--json`
- Auto-fix mechanical errors: `ibex3c --ibx --fix kernel.ibx.ts`
- Verify + repair packets: `ibex3c --ibx --verify --explain kernel.ibx.ts` (and `--facts-at <line>`)

## 2. Imports & Scalar Arithmetic (Exact vs Wrapping)
- Use `verbatimModuleSyntax`: mark pure types with `type`:
  `import { certify, requires, maxOut, idiv, imod, clamp, matchBytes, jsonFmt, type In, type Out, type InOut, type StrSlice, type i32, type u32, type f64 } from "@ibex/prelude";`
- Bare `+`, `-`, `*` on `i32`/`u32`/`i53`/`i64`/`u64` are **exact-or-trap** (overflow traps under `no-trap`).
- Bare `/` and `%` on `i32`/`u32` are forbidden (`IBX1012`). Use explicit helpers:
  | Need | Idiom (zero-trap) |
  |---|---|
  | Wrapping `i32` `+`/`-`/`*` | `((a + b) | 0)`, `((a - b) | 0)`, `Math.imul(a, b)` |
  | Wrapping `u32` `+`/`-`/`*` | `((a + b) >>> 0)`, `((a - b) >>> 0)`, `(Math.imul(a, b) >>> 0)` |
  | Wrapping `i64`/`u64` | `i64AddWrap`/`SubWrap`/`MulWrap`, `u64AddWrap`/`SubWrap`/`MulWrap` |
  | Integer div/mod | `idiv(a, b)`, `imod(a, b)`, `udiv(a, b)`, `umod(a, b)`, `idiv53`/`imod53` |
  | Checked vs wrap cast | `i32(x)`/`u32(x)` (traps out of range) vs `(x) | 0` / `(x) >>> 0` / `i32Wrap` / `u32Wrap` |
  | `Math.abs` on `i32` | Traps on `INT32_MIN` under `no-trap`; use `(x < 0 ? ((0 - x) | 0) : x)` or `Math.abs(f64(x))` |
  | Float widening | `f64(x)` (no implicit `i32`/`u32`/`f64` mixing; `===`/`!==` only) |

## 3. Buffers, Views & Zero-GC Layouts
- Exported functions MUST be transitively `no-alloc`: take caller-owned `In<T>`, `Out<T>`, `InOut<T>`.
- Small local scratch: `FixedArray<T, N>` (immutable by value, <= 4 KB; `fixedArrayWith(a, i, v)`) or outermost non-escaping constant-size `const tmp = new Uint8Array(N)` (<= 8 KB, <= 1024 elems).
- POD structs/unions: `type Row = Value<{ readonly a: i32; readonly b: f64 }>;` (fields strictly `readonly`; update via `{ ...r, a: next }`).
- **Mutable AoS (`StructView<Row>`):** keep export param `In`/`InOut`/`Out<Uint8Array>`, declare `const LAYOUT = [["x", "f32"], ["y", "f32"]] as const`, use `f64` for `"f32"` in the TS `Value<{ readonly x: f64; ... }>` row type, require `requires(imod(buf.length, STRIDE) === 0)`, open `const v = openStructView<Row>(buf, LAYOUT)` (or `openPackedStructView`), access `v[i].x = ...` / `v.get(i)` / `v.length`.
- **Sealed ROM tables (`comptime*Table` / `i32Table` / `u8Table`):** declare non-exported `const T = comptimeI32Table(N, (out) => { ... });` (NEVER `export const` -> `IBX1154`). Sealed tables auto-supply concrete `[min, max]` ranges & discharge `@ibex/std/dfa` `forall` contracts!
- **Buffer bundles & scratch arenas (`v0.16`):** group disjoint buffers with `type State = ViewBundle<{ readonly keys: InOut<Int32Array>; readonly vals: InOut<Int32Array> }>;` (zero-cost SROA, max depth 2); carve disjoint zero-filled scratch with `open{U8,I32,U32,F64}Arena(scratch)` + `arenaAlloc(a, n)`.
- **Zero-alloc state machines (`v0.17`):** `export function* flow(frame: InOut<Uint8Array>, ...)` compiles to `<fn>_init`/`<fn>_next` + flat `Value<T>` `<fn>_Step` + byte-backed frame (use `certify("step-bounded")` for `while (true)` protocols).
- **SEAM ABI v3 (`v0.18`):** native zero-copy `ibex-vm` leaf supports flat `Value<T>` structs, `i64`/`u64`, `ViewBundle`, `function*`, `<fn>_max_out`/`<fn>_utf8`, one-line `install_leaf(&mut vm)`, and multi-file `--emit-leaves <dir>` (`install_all_leaves`).
- **Closed-set enums:** `const Kind = { A: 0, B: 1 } as const; type Kind = (typeof Kind)[keyof typeof Kind];` (no TS `enum`).

## 4. Byte Dispatch, Formatting & Capacity Contracts (`v0.14`–`v0.15`)
- `matchBytes(src, ["a", "b"] as const)` / `matchBytesRange(buf, start, end, KEYS)` -> returns `i32` in `[-1, K-1]` (never traps!).
- `fmt(out, pos)\`...\`` & `jsonFmt(out, pos)\`...\``: statement-level ONLY (`let p = ...`, `pos = ...`, `return ...`).
  - `jsonFmt` validates RFC 8259 JSON at compile time (never quote `${s}` — `jsonFmt` auto-quotes & escapes `StrSlice`/`Uint8Array`!).
  - **Worst-case byte reservations** (used by Tier 1 Farkas regardless of narrower integer bounds):
    `i32` = **11**, `u32` = **10**, `i53` = **17**, `f64` = **25**, `boolean` = **5**, `StrSlice`/`Uint8Array` in `jsonFmt` = **`2 + 6 * s.length`** (in `fmt` = `s.length`).
- `maxOut(out, 6 * src.length + 64);`: entry prefix only, non-negative affine combination of lengths/scalar params; emits FFI `foo_max_out(...)` helpers.

## 5. Verification, Loops & Certification Profiles
- Place `certify(...)` first, then `requires(...)` / `maxOut(...)`, then `ensures(...)`.
- Default contracts mode is `--contracts=boundary` (checks `requires` once at exported entry and unlocks Tier-1 bounds/overflow elision across exports and internal/stdlib callees; pass `--contracts=erase` to disable entry checks and keep conservative defensive checks).
- Profiles: `certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact")`, `certify("realtime-audio")`, `certify("rollback-deterministic")`, `certify("trap-atomic")`, `certify("finite")`.
- Canonical counted loop: `for (let i: i32 = 0; i < n; i++)` (auto-eliminates bounds when `0 <= n <= buf.length`).
- Verified `while` loop (binary search):
  `while (lo < hi) { invariant(0 <= lo && lo <= hi && hi <= n); decreases(hi - lo); const mid: i32 = lo + ((hi - lo) >> 1); ... }`
- Struct-return fields (e.g. `slotAlloc`): DBM does not correlate boolean `res.ok` with `res.index`; guard `if (!res.ok || res.index < 0 || res.index >= arr.length) return -1;`.
- Non-negativity refinement: prefer `if (total <= 0) return 0;` over `if (total === 0)` so DBM refines `total > 0` cleanly.
- Capacity guards: `if (out.length < 32 + 6 * s.length) return -1;` (inline or `const cap = 32 + 6 * s.length; if (out.length < cap)`).

## 6. Embedded Standard Library (`@ibex/std/*`)
Run `ibex3c --ibx --guide std/<module>` for exact signatures, types, and `requires(...)` clauses!
"#;

const GUIDE_PRELUDE: &str = r#"# Ibex TS `@ibex/prelude` Compact Reference (`--guide prelude`)

## Pure Types (MUST use `type` specifier under `verbatimModuleSyntax`)
- Scalars: `i32`, `u32`, `i53`, `i64`, `u64`, `f64`, `IntIndex`, `f32x4`, `i32x4`, `u8x16`
- Buffer modes: `In<T>`, `Out<T>`, `InOut<T>` (wrappers over `TypedArray`s; `In<T>` is read-only, `Out<T>` is write-only, `InOut<T>` is read/write and accepted for `In<T>` or `Out<T>` callee params)
- Views & values: `Value<T>`, `ViewBundle<T>`, `U8Arena`/`I32Arena`/`U32Arena`/`F64Arena`, `StrSlice`, `Bytes`, `BytesView`, `SlabView<Row>`, `StructView<Row>`, `FixedArray<T, N>`, `Brand<T, Tag>`, `Ranged<T, Lo, Hi>` / `Ranged<Lo, Hi>`

## Runtime Values & Intrinsics (import WITHOUT `type`)
- **Casts & wrapping:** `i32(x)`, `u32(x)`, `i53(x)`, `i64(x)`, `u64(x)`, `f64(x)`, `i32Wrap(x)`, `u32Wrap(x)`, `i64Wrap(x)`, `u64Wrap(x)`, `i64AddWrap`/`SubWrap`/`MulWrap`, `u64AddWrap`/`SubWrap`/`MulWrap`, `u64Not`, `u64Rotl`/`Rotr`, `f64ToBits`/`f64FromBits`, `f32ToBits`/`f32FromBits`
- **Integer div/mod & clamp:** `idiv`, `imod`, `udiv`, `umod`, `idiv53`, `imod53`, `clamp(x, lo, hi)`
- **Branch hints & crypto primitive:** `likely(cond)`, `unlikely(cond)` (transparent to DBM; `__builtin_expect` in C11), `sha256CompressBlock(state, src, off)` (hardware ARMv8 SHA-256 / scalar fallback)
- **Brands & refinements:** `brand<B>(x)`, `checkedBrand<B>(x, lo, hi)`, `unbrand(x)`
- **Bytes & strings:** `bytes("lit")`, `asBytes(u8)`, `strSlice(buf, start, end)`, `matchBytes(src, KEYS)`, `matchBytesRange(buf, start, end, KEYS)`, `parseF64(buf, start, end)`
- **Formatting:** `fmt(out, pos)\`...\``, `jsonFmt(out, pos)\`...\``, `writeBytes(out, off, src)`, `writeI32Dec(out, off, v)`, `writeU32Dec(out, off, v)`, `writeF64Dec(out, off, v)`, `writeJsonStr(out, off, src)`
- **Binary LE/BE codecs (`Uint8Array | In<Uint8Array> | Bytes` -> `i32`/`u32`/`i64`/`u64`/`f64`):**
  - Reads: `readU16LE`/`readU16BE`, `readI16LE`/`readI16BE`, `readI32LE`/`readI32BE`, `readU32LE`/`readU32BE`, `readI64LE`/`readI64BE`, `readU64LE`/`readU64BE`, `readF32LE`/`readF32BE`, `readF64LE`/`readF64BE` (note: `readU16*` returns `i32`; `readU32*` returns `u32`)
  - Writes: `writeU16LE`/`writeU16BE`, `writeI16LE`/`writeI16BE`, `writeI32LE`/`writeI32BE`, `writeU32LE`/`writeU32BE`, `writeI64LE`/`writeI64BE`, `writeU64LE`/`writeU64BE`, `writeF32LE`/`writeF32BE`, `writeF64LE`/`writeF64BE`
- **Views, arenas & fixed arrays:** `openStructView<Row>(buf, LAYOUT)`, `openPackedStructView<Row>(buf, LAYOUT)`, `openSlab<Row>(buf, LAYOUT?)`, `openU8Arena`/`openI32Arena`/`openU32Arena`/`openF64Arena`, `arenaAlloc(a, n)`, `fixedArray(...)`, `fixedArrayOf(n, fill)`, `fixedArrayInit(n, fn)`, `fixedArrayWith(a, i, v)`
- **Sealed ROM tables (NEVER `export const`):** `u8Table`, `i32Table`, `u32Table`, `f32Table`, `f64Table`, `comptimeU8Table(len, fill)`, `comptimeI32Table(len, fill)`, `comptimeU32Table(len, fill)`, `comptimeF64Table(len, fill)`, `assertTableRange(t, lo, hi)`
- **Portable SIMD:** `f32x4Load`/`Store`/`Splat`/`Add`/`Sub`/`Mul`/`Div`/`Min`/`Max`/`Sqrt`/`Abs`/`Neg`/`Fma`/`Lane`, `i32x4*`, `u8x16*`
- **Contracts & certification:** `certify(...)`, `requires(cond)`, `ensures(cond | (r) => cond)`, `maxOut(out, expr)`, `invariant(cond)`, `decreases(expr)`, `assert(cond)`, `old(x)`, `forall(lo, hi, (k) => pred)`, `exists(...)`, `fail(code, msg?)`
"#;

const GUIDE_IDIOMS: &str = r#"# Ibex TS Proof, DBM/Farkas & Loop Idioms (`--guide idioms`)

## 1. Verified `while` Loop (Binary Search / Two-Pointer)
```ts
export function findThreshold(vals: In<Int32Array>, len: i32, limit: i32): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires(len >= 0 && len <= vals.length);
  let lo: i32 = 0;
  let hi: i32 = len;
  while (lo < hi) {
    invariant(0 <= lo && lo <= hi && hi <= len);
    decreases(hi - lo);
    const mid: i32 = lo + ((hi - lo) >> 1); // proved overflow-free & lo <= mid < hi
    if (vals[mid] < limit) lo = mid + 1;
    else hi = mid;
  }
  return lo;
}
```
Note: Never put `decreases(...)` on a counted `for` loop — counted `for` loops prove termination automatically.

## 2. Keeping Sliding-Window Loops in 2-Variable DBM
Tier 1 DBM tracks 2-variable relations (`x - y <= c`). When iterating windows of width `w` over `buf[0..n]`, prefer tracking window start `i` and end `end` (`0 <= i <= k < end <= n <= buf.length`) rather than `count = n - w + 1` with `buf[i + j]`:
```ts
let i: i32 = 0;
let end: i32 = w - 1;
while (end < n) {
  invariant(0 <= i && i <= end && end < n && i < n);
  decreases(n - end);
  end = end + 1; // safe because end < n <= INT32_MAX
  for (let k: i32 = i; k < end; k++) { /* buf[k] is 2-var DBM proved! */ }
  i = i + 1;
}
```

## 3. Overflow-Safe Multi-Byte Read/Write Guard (`trap-atomic` + `no-trap`)
```ts
if (pos < 0 || buf.length < 8 || pos > buf.length - 8 || dst.length < 2) {
  return -1; // validates BEFORE any write to `dst` (satisfies `trap-atomic`)
}
const tag: i32 = readU16LE(buf, pos);
const seq: u32 = readU32LE(buf, pos + 4);
```
Always check `buf.length < W || pos > buf.length - W` instead of `pos + W > buf.length` (avoids `i32` overflow on `pos + W`).

## 4. `jsonFmt` + `maxOut` Byte Budget Formula
Sum: (exact UTF-8 bytes of all static template text) + (11 per `i32`) + (10 per `u32`) + (17 per `i53`) + (25 per `f64`) + (5 per `boolean`) + (`2 + 6 * s.length` per `StrSlice`/`Uint8Array`).
Example: ``{"tag":${tag},"count":${count},"active":${active}}``
- Static text `{"tag":,"count":,"active":}` = 27 bytes
- `tag: StrSlice` = `2 + 6 * tag.length`, `count: i32` = 11 (always 11 even if narrowed!), `active: boolean` = 5
- Total = `27 + 2 + 11 + 5 + 6 * tag.length` = `45 + 6 * tag.length`.
For dynamic `src` slices (e.g. from `jsonNextToken`), bound `val.length` to avoid `6 * val.length` overflow:
`if (val.length < 0 || val.length > 350000000 || out.length < 32 + 6 * val.length) return -1;`

## 5. `StructView` Mutable AoS Pattern
```ts
type Sensor = Value<{ readonly temp: f64; readonly bias: f64 }>;
const LAYOUT = [["temp", "f32"], ["bias", "f32"]] as const;
export function calibrate(buf: InOut<Uint8Array>, gain: f64): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires(imod(buf.length, 8) === 0);
  const view = openStructView<Sensor>(buf, LAYOUT);
  for (let i: i32 = 0; i < view.length; i++) {
    view[i].temp = view[i].temp * gain + view[i].bias;
  }
  return view.length;
}
```

## 6. Sealed `comptimeI32Table` + `@ibex/std/dfa`
- `const TRANS = comptimeI32Table(NUM_STATES * 256, (out) => { dfaInitDead(out); ... });` (non-exported!)
- `const ACCEPT = u8Table([0, 1]);` (non-exported!)
- Call `dfaMatch(TRANS, ACCEPT, NUM_STATES, s) !== 0` — sealed ROM ranges discharge `forall` at compile time with zero runtime bounds checks.

## 7. Helper Chains, Accumulators & Preconditions
- If a helper has `requires(cond)`, callers must prove `cond` in DBM before the call (prefer `if (x <= 0)` over `if (x === 0)` when proving `x > 0`).
- Inside counted `for` loops, a conditionally incremented `let c: i32 = 0; c = c + 1` needs either wrapping `((c + 1) | 0)` or `invariant(0 <= c && c <= i)` (or `if (c < n)`) so Tier 1 proves no `i32` overflow.
- Non-linear loop bounds like `acc <= i * C` exceed DBM; use wrapping arithmetic or guard `if (acc <= MAX - c) acc = acc + c;`.
"#;

const GUIDE_ERRORS: &str = r#"# Ibex TS Common Diagnostics Reference (`--guide errors`)

| Code | Cause | Fix |
|---|---|---|
| `IBX1003` | Type mismatch (no implicit numeric coercion) | Use `i32(x)`, `u32(x)`, `f64(x)`, `(x) | 0`, or `(x) >>> 0` |
| `IBX1004` | Unsafe `as T` / `!` assertion | Use `i32(x)` / `u32(x)` / `f64(x)` (run `--fix`) |
| `IBX1005` | Unsupported TS construct (`var`, `==`, bare string, `enum`) | Use `let`/`const`, `===`, `bytes("...")`, `as const` objects |
| `IBX1010` | Wrong argument count | Check signature printed in diagnostic or `--guide std/<mod>` |
| `IBX1012` | Bare `/` or `%` on `i32`/`u32` | Use `idiv`/`imod`/`udiv`/`umod` or `f64(a) / f64(b)` (`--fix`) |
| `IBX1015` | Pure type imported as value / bad prelude import | Add `type` (`type In`, `type StructView`) (`--fix`), or import from `@ibex/std/*` |
| `IBX1031`/`1040` | Write through `In<T>` / readonly view | Change parameter to `InOut<T>` or `Out<T>` |
| `IBX1044` | Read from write-only `Out<T>` | Change parameter to `InOut<T>` |
| `IBX1086`/`1087` | Invalid `StructView` layout or escaping view | Match `as const` layout, access `view[i].field` / `view.get(i)` |
| `IBX1141` | Invalid `matchBytes` keys | Use 1..4096 unique string literals `[...] as const` |
| `IBX1142`/`1143` | Nested `fmt`/`jsonFmt` or invalid JSON skeleton | Keep statement-level; leave `${expr}` unquoted in value positions |
| `IBX1153` | Invalid `maxOut(out, expr)` | Entry prefix only; non-negative affine sum over lengths/params |
| `IBX1154` | Exported `ConstTable` / `comptime*Table` | Remove `export` so ROM table is sealed |
| `IBX1160`/`1161` | Invalid `ViewBundle` field/depth or arena param | Only `In`/`Out`/`InOut<TypedArray>` or nested `ViewBundle` (depth <= 2); arena requires `Out`/`InOut` param |
| `IBX1162`/`1163` | Backing buffer subviewed with arena or `arenaAlloc` in loop | Do not `.subarray()` an arena's backing buffer; keep `arenaAlloc` straight-line (outside loops) |
| `IBX1170`–`1174` | Unsupported `function*` signature, `yield` shape, or bypass loop | Use `frame: InOut<Uint8Array>`, flat POD yield/return, statement-level `yield`, no yield-bypassing loop cycles |
| `IBX2001` | Heap allocation under `no-alloc` | Pass caller buffer or outermost constant scratch `<= 8 KB` |
| `IBX2002` | Residual bounds check under `bounds-eliminated` | Counted `for`, `requires(...)`, `invariant(...)`, or guard |
| `IBX2006` | Transcendental `Math.sin/cos/exp/log/pow` under `bit-exact` | Use IEEE-754 ops or sealed LUT |
| `IBX2007`/`2014` | Unproved `while`, recursion, or `while (true)` under `terminates` | Add `invariant` + `decreases`, use counted `for`, or use `step-bounded` on infinite `function*` |
| `IBX2010` | Aliasing / overlapping writable buffers | Mutate owner param directly or disjoint `.subarray(a, b)` |
| `IBX2011` | Post-write trap under `trap-atomic` | Validate all bounds/inputs BEFORE first write to `Out`/`InOut` |
| `IBX2013` | Undischarged trap under `no-trap` | Check `[category]` in diagnostic: use wrapping `| 0`/`>>> 0`/`Math.imul`, `requires(...)`, or `--explain` |
| `IBX2020`/`2022` | Recursion or `console.log`/`print` in certified kernel | Iterate / remove logging |
"#;

/// Render `ibex3c --ibx --guide [topic]` in human-readable markdown or compact JSON.
pub fn format_ibex_guide(topic: Option<&str>, as_json: bool) -> Result<String, String> {
    let raw = topic.unwrap_or("overview").trim();
    let norm = raw.strip_prefix("@ibex/").unwrap_or(raw);
    let catalog = std_catalog();

    if as_json {
        return format_guide_json(norm, &catalog);
    }

    match norm {
        "" | "overview" => {
            let mut out = String::from(GUIDE_OVERVIEW);
            for m in &catalog {
                let names: Vec<&str> = m.items.iter().map(|it| it.name.as_str()).collect();
                let _ = writeln!(out, "- `{}`: {}", m.module, names.join(", "));
            }
            Ok(out)
        }
        "prelude" => Ok(GUIDE_PRELUDE.to_owned()),
        "idioms" => Ok(GUIDE_IDIOMS.to_owned()),
        "errors" | "diagnostics" => Ok(GUIDE_ERRORS.to_owned()),
        "std" => {
            let mut out = String::from("# Ibex TS Embedded Standard Library (`@ibex/std/*`)\n");
            for m in &catalog {
                write_std_module_human(&mut out, m);
            }
            Ok(out)
        }
        "all" => {
            let mut out = String::from(GUIDE_OVERVIEW);
            out.push('\n');
            out.push_str(GUIDE_PRELUDE);
            out.push('\n');
            out.push_str(GUIDE_IDIOMS);
            out.push('\n');
            out.push_str(GUIDE_ERRORS);
            out.push_str("\n# Embedded Standard Library (`@ibex/std/*`)\n");
            for m in &catalog {
                write_std_module_human(&mut out, m);
            }
            Ok(out)
        }
        other => {
            let mod_key = other.strip_prefix("std/").unwrap_or(other);
            if let Some(m) = catalog
                .iter()
                .find(|c| c.short_name == mod_key || c.module == other)
            {
                let mut out = String::new();
                write_std_module_human(&mut out, m);
                Ok(out)
            } else {
                let mods: Vec<&str> = catalog.iter().map(|c| c.short_name).collect();
                Err(format!(
                    "unknown `--guide` topic `{raw}`. Valid topics: overview, prelude, idioms, errors, std, all, or std/<mod> ({}).",
                    mods.join(", ")
                ))
            }
        }
    }
}

fn write_std_module_human(out: &mut String, m: &StdModuleCatalog) {
    let _ = writeln!(out, "\n## `{}`", m.module);
    for it in &m.items {
        let _ = writeln!(out, "- `{}`", it.signature);
        if !it.requires.is_empty() {
            let _ = writeln!(out, "  preconditions: {}", it.requires.join("; "));
        }
        if !it.ensures.is_empty() {
            let _ = writeln!(out, "  postconditions: {}", it.ensures.join("; "));
        }
        if !it.doc.is_empty() {
            let _ = writeln!(out, "  note: {}", it.doc);
        }
    }
}

fn format_guide_json(topic: &str, catalog: &[StdModuleCatalog]) -> Result<String, String> {
    let filtered: Vec<&StdModuleCatalog> = match topic {
        "" | "overview" | "prelude" | "std" | "all" | "idioms" | "errors" | "diagnostics" => {
            catalog.iter().collect()
        }
        other => {
            let mod_key = other.strip_prefix("std/").unwrap_or(other);
            let found: Vec<&StdModuleCatalog> = catalog
                .iter()
                .filter(|c| c.short_name == mod_key || c.module == other)
                .collect();
            if found.is_empty() {
                let mods: Vec<&str> = catalog.iter().map(|c| c.short_name).collect();
                return Err(format!(
                    "unknown `--guide` topic `{topic}`. Valid topics: overview, prelude, idioms, errors, std, all, or std/<mod> ({}).",
                    mods.join(", ")
                ));
            }
            found
        }
    };

    let mut out = String::from("{\"ok\":true,\"version\":\"v0.18\",\"topic\":");
    push_json_str(&mut out, if topic.is_empty() { "overview" } else { topic });
    if matches!(topic, "" | "overview" | "all") {
        out.push_str(",\"overview\":");
        push_json_str(&mut out, GUIDE_OVERVIEW);
    }
    if matches!(topic, "prelude" | "all") {
        out.push_str(",\"prelude\":");
        push_json_str(&mut out, GUIDE_PRELUDE);
    }
    if matches!(topic, "idioms" | "all") {
        out.push_str(",\"idioms\":");
        push_json_str(&mut out, GUIDE_IDIOMS);
    }
    if matches!(topic, "errors" | "diagnostics" | "all") {
        out.push_str(",\"errors\":");
        push_json_str(&mut out, GUIDE_ERRORS);
    }
    out.push_str(",\"std\":[");
    for (mi, m) in filtered.iter().enumerate() {
        if mi > 0 {
            out.push(',');
        }
        out.push_str("{\"module\":");
        push_json_str(&mut out, m.module);
        out.push_str(",\"items\":[");
        for (ii, it) in m.items.iter().enumerate() {
            if ii > 0 {
                out.push(',');
            }
            out.push_str("{\"kind\":");
            push_json_str(&mut out, it.kind);
            out.push_str(",\"name\":");
            push_json_str(&mut out, &it.name);
            out.push_str(",\"signature\":");
            push_json_str(&mut out, &it.signature);
            out.push_str(",\"requires\":[");
            for (ri, r) in it.requires.iter().enumerate() {
                if ri > 0 {
                    out.push(',');
                }
                push_json_str(&mut out, r);
            }
            out.push_str("],\"ensures\":[");
            for (ei, e) in it.ensures.iter().enumerate() {
                if ei > 0 {
                    out.push(',');
                }
                push_json_str(&mut out, e);
            }
            out.push_str("],\"doc\":");
            push_json_str(&mut out, &it.doc);
            out.push('}');
        }
        out.push_str("]}");
    }
    out.push_str("]}");
    Ok(out)
}
