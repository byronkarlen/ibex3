#!/usr/bin/env node
// Comprehensive ES2024 + TypeScript differential conformance suite:
// compiles each program with `ibex3c`, runs on `ibex3`, and compares exact stdout
// against `node` (with TypeScript stripped via `ibex3c` or expected literal)!

import { execFileSync } from 'node:child_process';
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';

const ROOT = resolve(import.meta.dirname, '..');
const IBEX3 = process.env.IBEX3_BIN || join(ROOT, 'target/release/ibex3');
const IBEX3C = process.env.IBEX3C_BIN || join(ROOT, 'target/release/ibex3c');
const AOT_MODE = process.env.IBEX3_AOT === '1';
const AOT_UBSAN = process.env.IBEX3_AOT_UBSAN === '1';
const AOT_SIZE = process.env.IBEX3_AOT_SIZE === '1';

const CASES = [
  // 1. Core primitives, arithmetic, bitwise, control flow
  { name: 'arith-ops', src: `console.log(1 + 2 * 3, (10 - 3) % 4, 2 ** 10, -5 >> 1, -1 >>> 24);` },
  { name: 'bigint-ops', src: `const a = BigInt("12345678901234567890"); const b = BigInt(100); console.log((a + b).toString(), BigInt(255).toString(16), BigInt(10) === BigInt("10"), BigInt(5) < BigInt(6));` },
  { name: 'typeof-all', src: `console.log(typeof undefined, typeof null, typeof true, typeof 1, typeof "a", typeof Symbol(), typeof BigInt(1), typeof {}, typeof (() => {}));` },
  { name: 'closures-let-loop', src: `const fns = []; for (let i = 0; i < 5; i++) fns.push(() => i * i); console.log(fns.map(f => f()).join(","));` },
  { name: 'try-catch-finally', src: `function f(x) { try { if (x) throw new Error("boom"); return "ok"; } catch (e) { return "caught:" + e.message; } finally { } } console.log(f(false), f(true));` },
  { name: 'optional-nullish', src: `const o = { a: { b: 42 }, z: 0, e: "" }; console.log(o?.a?.b, o?.missing?.x, o.z ?? 99, o.e ?? "fb", null ?? "ok");` },
  { name: 'logical-assign', src: `let a = null; a ??= 5; let b = 1; b &&= 7; let c = 0; c ||= 9; console.log(a, b, c);` },

  // 2. Objects, arrays, spread, rest, destructuring
  { name: 'destructure-defaults', src: `const [a, b = 10, ...rest] = [1, undefined, 3, 4]; const { x, y = 20 } = { x: 2 }; console.log(a, b, rest.join(":"), x, y);` },
  { name: 'spread-calls-arrays-objs', src: `function sum(a, b, c) { return a + b + c; } const arr = [1, 2]; const arr2 = [0, ...arr, 3]; const o = { a: 1, ...{ b: 2, a: 9 } }; console.log(sum(...arr, 10), arr2.join(","), o.a, o.b);` },
  { name: 'array-es2024', src: `const a = [3, 1, 4, 1, 5]; console.log(a.at(-1), a.toReversed().join(","), a.toSorted((x,y)=>x-y).join(","), a.join(","), [[1,[2]],3].flat(2).join(","), a.findLast(x => x < 4), a.findLastIndex(x => x === 1));` },
  { name: 'array-splice-unshift', src: `const a = [2, 3, 4]; a.unshift(0, 1); const rem = a.splice(2, 2, 99); console.log(a.join(","), rem.join(","));` },
  { name: 'object-es2024', src: `const o = Object.fromEntries([["a", 1], ["b", 2]]); console.log(Object.keys(o).join(","), Object.values(o).join(","), Object.is(NaN, NaN), Object.is(+0, -0), Object.hasOwn(o, "a"), Object.hasOwn(o, "c"));` },
  { name: 'function-bind', src: `function add(a, b, c) { return this.base + a + b + c; } const bound = add.bind({ base: 100 }, 10); console.log(bound(20, 3));` },

  // 3. Strings & Pure-Rust UTF-16/Latin-1 RegExp
  { name: 'string-es2024', src: `console.log("  hi  ".trimStart(), "|", "  hi  ".trimEnd(), "5".padStart(3, "0"), "a".padEnd(3, "."), "abc".at(-1), "a-b-a".replaceAll("a", "X"), "hello".lastIndexOf("l"));` },
  { name: 'regexp-exec-groups', src: `const re = new RegExp("(?<key>[a-z]+)=([0-9]+)", "g"); const m1 = re.exec("a=10 b=20"); const m2 = re.exec("a=10 b=20"); console.log(m1[0], m1[1], m1[2], m1.groups.key, m1.index, m2[0], m2.groups.key, re.lastIndex);` },
  { name: 'regexp-literal-replace', src: `const s = "foo-12 bar-34 baz-56"; console.log(s.replace(/([a-z]+)-(\\d+)/g, "$2:$1"), s.match(/\\d+/g).join(","), s.search(/bar/), "a, b;  c".split(/[,;]\\s*/).join("|"));` },
  { name: 'regexp-lookaround-backref', src: `console.log("10em 42px".match(/\\d+(?=px)/)[0], "EUR50 $199".match(/(?<=\\$)\\d+/)[0], /(\\w+)=\\1/i.test("Foo=foo"), /^##\\s+(.+)$/m.exec("x\\n## Title\\ny")[1]);` },
  { name: 'regexp-sticky-zero-width', src: `const ry = /[a-z]+/y; ry.lastIndex = 3; console.log(ry.exec("123abc")[0], ry.lastIndex, ry.exec("123abc"), ry.lastIndex, /(a*)*b/.test("aaab"));` },

  // 4. Classes, inheritance, super, getters/setters, private fields
  { name: 'class-extends-super', src: `class Base { constructor(x) { this.x = x; } describe() { return "B:" + this.x; } static kind() { return "base"; } } class Sub extends Base { constructor(x, y) { super(x); this.y = y; } describe() { return super.describe() + "+S:" + this.y; } } const s = new Sub(3, 4); console.log(s.describe(), s instanceof Base, s instanceof Sub, Base.kind());` },
  { name: 'class-private-fields', src: `class Counter { #n = 0; inc(d) { this.#n += d; return this.#n; } value() { return this.#n; } } const c = new Counter(); console.log(c.inc(5), c.inc(7), c.value(), Object.keys(c).length);` },

  // 5. Generators, Iterators, for..of
  { name: 'generators', src: `function* range(n) { for (let i = 0; i < n; i++) yield i * 2; return "done"; } const g = range(4); const out = []; while (true) { const r = g.next(); if (r.done) { out.push(r.value); break; } out.push(r.value); } console.log(out.join(","));` },
  { name: 'for-of-iterables', src: `let s = 0; for (const x of [10, 20, 30]) s += x; const m = new Map([["a", 1], ["b", 2]]); const keys = []; for (const [k, v] of m) keys.push(k + ":" + v); const set = new Set([5, 6, 5, 7]); let ss = 0; for (const v of set) ss += v; console.log(s, keys.join(","), ss);` },

  // 6. Promises & async/await
  { name: 'promise-chain-combinators', src: `const log = []; Promise.resolve(10).then(x => x * 2).then(x => log.push("p1:" + x)); Promise.all([Promise.resolve(1), 2, Promise.resolve(3)]).then(a => log.push("all:" + a.join(","))); Promise.race([Promise.resolve("fast"), new Promise(() => {})]).then(v => log.push("race:" + v)); Promise.resolve("err").then(() => { throw new Error("oops"); }).catch(e => log.push("catch:" + e.message)).finally(() => console.log(log.join("|")));` },
  { name: 'async-await', src: `async function doubleAsync(x) { const a = await Promise.resolve(x); const b = await Promise.resolve(a * 2); return b + 1; } async function main() { const r1 = await doubleAsync(20); let r2 = ""; try { await Promise.reject(new Error("fail")); } catch (e) { r2 = e.message; } console.log(r1, r2); } main();` },
  { name: 'promise-with-resolvers', src: `const { promise, resolve } = Promise.withResolvers(); promise.then(v => console.log("wr:" + v)); resolve(123);` },

  // 7. Map, Set, WeakMap, WeakSet, Symbol, Proxy, Reflect
  { name: 'map-set-samevaluezero', src: `const m = new Map(); m.set(NaN, "nan"); m.set(-0, "zero"); console.log(m.get(NaN), m.get(+0), m.size, m.delete(NaN), m.size); const s = new Set([1, 2, 2, NaN, NaN]); console.log(s.size, s.has(NaN), s.delete(2), s.size);` },
  { name: 'weakmap-weakset', src: `const wm = new WeakMap(); const ws = new WeakSet(); const k = { id: 1 }; wm.set(k, "secret"); ws.add(k); console.log(wm.has(k), wm.get(k), ws.has(k), wm.delete(k), wm.has(k));` },
  { name: 'symbol-registry', src: `const s1 = Symbol("x"); const s2 = Symbol("x"); const g1 = Symbol.for("shared"); const g2 = Symbol.for("shared"); const o = { a: 1 }; o[s1] = 42; console.log(s1 === s2, g1 === g2, Symbol.keyFor(g1), Symbol.keyFor(s1), o[s1], Object.keys(o).join(","), Object.getOwnPropertySymbols(o).length);` },
  { name: 'proxy-reflect', src: `const target = { a: 1, b: 2 }; const p = new Proxy(target, { get(t, k, r) { return k === "a" ? 99 : Reflect.get(t, k, r); }, set(t, k, v, r) { return Reflect.set(t, k, v * 10, r); }, has(t, k) { return k === "ghost" || Reflect.has(t, k); } }); p.c = 3; console.log(p.a, p.b, p.c, target.c, "ghost" in p, Reflect.ownKeys(target).join(","));` },
  { name: 'proxy-revocable', src: `const { proxy, revoke } = Proxy.revocable({ x: 7 }, {}); const before = proxy.x; revoke(); let threw = false; try { void proxy.x; } catch (e) { threw = true; } console.log(before, threw);` },

  // 8. JSON, TypedArrays, Date, URI, Math, structuredClone
  { name: 'json-roundtrip', src: `const obj = { s: "hi\\n\\"q\\"", n: [1, -2.5, 0], b: [true, false, null] }; const j = JSON.stringify(obj); console.log(j, JSON.parse(j).n[1]);` },
  { name: 'typed-arrays-all', src: `const u8 = new Uint8Array([1, 255]); const i16 = new Int16Array([-10, 300]); const f32 = new Float32Array([1.5]); const f64 = new Float64Array([3.25]); console.log(u8[1], i16[0], f32[0], f64[0], ArrayBuffer.isView(u8), ArrayBuffer.isView([]));` },
  { name: 'date-uri-clone', src: `const d = new Date(0); console.log(d.getTime(), d.toISOString(), encodeURIComponent("a b&c=1"), decodeURIComponent("a%20b%26c%3D1"), structuredClone({ k: [1, 2] }).k[1]);` },

  // 9. TypeScript erasure, interfaces, generics, enums
  { name: 'typescript-full', ts: true, expected: '42 ok 2', src: `interface Box<T> { value: T; } enum Status { Idle = 0, Running = 1, Done = 2 } function unwrap<T>(b: Box<T>): T { return b.value; } const b: Box<number> = { value: 42 }; const label: string = "ok"; console.log(unwrap(b), label, Status.Done);` },

  // 10. Capability lockdown security
  { name: 'capsec-lockdown', expected: 'true ok', src: `let blocked = false; try { Object.prototype.polluted = 1; } catch (e) { blocked = true; } const derived = {}; derived.toString = () => "ok"; console.log(blocked, derived.toString());` },

  // 11. Blind code-review regression tests (GC, inline_cap, freeze isolation, dict JSON, RegExp, BitAndI8N)
  { name: 'audit-shapes-inline-cap', src: `const o1 = { toString: 1 }; o1.x = 2; const a = JSON.parse('{"a":1,"b":2,"c":3,"d":4}'); const b = {}; b.a = 1; b.b = 2; b.c = 3; b.d = 4; const k = "e"; a[k] = 5; b[k] = 6; const d = { p: 1, q: 2 }; delete d.p; console.log(Object.isFrozen(o1), o1.x, a.e, b.e, JSON.stringify(d));` },
  { name: 'audit-json-surrogates-cycles', src: `const emo = JSON.parse('"\\\\ud83d\\\\ude00"'); let bad0 = false; try { JSON.parse("01"); } catch (e) { bad0 = true; } let cyc = false; try { const c = {}; c.x = c; c.y = c; JSON.stringify(c); } catch (e) { cyc = true; } console.log(emo.length, bad0, cyc);` },
  { name: 'audit-regexp-bitwise-edge', src: `const ry = /a/y; ry.lastIndex = 2; const r1 = "xxa".replace(ry, "B"); const x = 3000000001; const nan = 0 / 0; console.log(/(?:https?):\\/\\//.test("https://a"), /(a.)b/.exec("axb")[1], "abc".split(/\\s*/).join("|"), "".split(/(?:)/).length, "hello".replace(/hello/, "$<tag>"), r1, ry.lastIndex, x & 1, nan & -1);` },
  { name: 'audit-gc-freeze-holes-weakmap', src: `const a = [1, 2]; a.length = 10; const hole = a[5]; const o1 = { v: 111 }; Object.freeze(o1); const o2 = { v: 222 }; const wm = new WeakMap(); const sym = Symbol("k"); wm.set(sym, { tag: "ok" }); for (let i = 0; i < 4000; i++) { const t = { i, s: "x" + i }; } console.log(hole === undefined, o1.v, o2.v, wm.get(sym).tag);` },

  // 12. Real-world app & npm library regressions (Excord, fflate, jose, oauth4webapi)
  { name: 'realworld-for-of-closure-upval', src: `let acc = 0; const fns = []; for (const row of [[1, 2], [3, 4]]) { for (const x of row) { fns.push(() => { acc += x; return acc; }); } } console.log(fns.map(f => f()).join(","));` },
  { name: 'realworld-regexp-astral-emoji', src: `const re = /(?:[\\u{1F1E6}-\\u{1F1FF}]{2}|\\p{Extended_Pictographic}\\uFE0F?[\\u{1F3FB}-\\u{1F3FF}]?(?:[\\u{E0020}-\\u{E007E}]+\\u{E007F})?(?:\\u200D\\p{Extended_Pictographic}\\uFE0F?[\\u{1F3FB}-\\u{1F3FF}]?)*)/uy; const samples = ["\\u{1F1FA}\\u{1F1F8}", "\\u{1F44B}\\u{1F3FD}", "\\u{1F469}\\u200D\\u{1F4BB}"]; console.log(samples.map(s => { re.lastIndex = 0; const m = re.exec(s); return m ? m[0].length : -1; }).join(","));` },
  { name: 'realworld-apply-arraylike-and-numeric-destructure', src: `const u8 = new Uint8Array([72, 101, 108, 108, 111]); const s = String.fromCharCode.apply(null, u8); const sum = ((a, b, c) => a + b + c).apply(null, { 0: 10, 1: 20, 2: 30, length: 3 }); const r = Reflect.apply((x, y) => x * y, null, { 0: 6, 1: 7, length: 2 }); const { 0: p0, 1: p1, 2: p2, length } = "hdr.pay.sig".split("."); const { 1: b1 } = u8; console.log(s, sum, r, p0, p1, p2, length, b1, "1" in ["a", "b"]);` },
  { name: 'realworld-string-slice-zero-copy', src: `const base = "abcdefghij".repeat(20); const s1 = base.slice(10, 170); const s2 = s1.slice(20, 120); const u = ("🦊" + "abcdefghij".repeat(12)); const u1 = u.slice(2, 100); const u2 = u1.slice(10, 90); console.log(s1.length, s2.length, s2 === base.slice(30, 130), s2.indexOf("efgh"), u1.length, u2.length, u2.startsWith("abcdefghij"));` },

  // 13. Upstream tc39/test262 burn-down Waves A–C regressions
  { name: 'test262-wave-a-es2024-builtins', src: `const p = { a: 1 }; const c = Object.create(p); const ae = new AggregateError([1, 2], "multi", { cause: 99 }); const e0 = new Error(); const e1 = new TypeError("bad", { cause: "root" }); const mg = Map.groupBy([1, 2, 3, 4], n => n % 2); const ro = {}; Reflect.defineProperty(ro, "x", { value: 7, enumerable: true, configurable: true, writable: false }); console.log(p.isPrototypeOf(c), c.toLocaleString(), parseFloat("\\u20033.14xyz"), ae.errors.join(","), ae.message, ae.cause, Object.hasOwn(e0, "message"), e0.message, e1.name, e1.cause, Math.fround(1.5), Math.expm1(0), Math.log1p(0), Math.cosh(0), Math.sinh(0), Math.tanh(0), Math.acosh(1), Math.asinh(0), Math.atanh(0), Number.EPSILON > 0, (123.456).toExponential(2), (123.456).toPrecision(4), BigInt.asIntN(4, 15n).toString(), BigInt.asUintN(4, -1n).toString(), String.raw({ raw: ["a", "b"] }, 1), "ok".isWellFormed(), String.fromCharCode(0xD800).toWellFormed().codePointAt(0), mg.get(0).join(","), Symbol("hi").description, Reflect.getOwnPropertyDescriptor(ro, "x").value, Reflect.isExtensible(ro));` },
  { name: 'test262-wave-b-descriptors-and-getters', src: `const a = [1, 2]; Object.defineProperty(a, "0", { value: 9, configurable: true }); const delOk = delete a["0"]; const ab = new ArrayBuffer(8); const re = /abc/gimsy; const spGetter = Object.getOwnPropertyDescriptor(Array, Symbol.species).get; let resName = ""; new Promise((res) => { resName = res.name; res(1); }); const { revoke } = Proxy.revocable({}, {}); console.log(Object.isFrozen([1]), Object.isSealed(new Map()), Object.isFrozen(/x/), delOk, a[0], ab.byteLength, Object.getOwnPropertyDescriptor(ArrayBuffer.prototype, "byteLength").get.call(ab), re.source, re.global, re.ignoreCase, re.multiline, re.sticky, re.dotAll, re.unicode, RegExp.prototype.source, RegExp.prototype.global, spGetter.name, resName.length, revoke.name.length);` },
  { name: 'test262-wave-c-arguments-and-derived-arrow', src: `const ta = new Int32Array([42, 43, 44]); const got = []; ta.every(function() { got.push(arguments.length + ":" + arguments[0] + ":" + arguments[1] + ":" + (arguments[2] === ta)); return true; }); const arrOk = [11, 12].every(function(v, i) { return arguments.length === 3 && arguments[2][i] === v; }); function withRest(a, ...r) { return arguments.length + ":" + a + ":" + r.join(","); } class Base { constructor(x) { this.x = x; } } class Sub extends Base { #v = 10; field = 5; constructor(x) { (() => super(x))(); } read() { return this.x + this.field + this.#v; } } console.log(got.join("|"), arrOk, withRest(1, 2, 3), new Sub(7).read());` },
  { name: 'test262-wave-c-symbols-gens-and-regexp-u', src: `const d = new Date(0); const dStr = d[Symbol.toPrimitive]("default"); const dNum = d[Symbol.toPrimitive]("number"); const hasInst = Function.prototype[Symbol.hasInstance].call(Array, [1]); let badRe1 = false, badRe2 = false; try { new RegExp("[\\\\d-a]", "u"); } catch (e) { badRe1 = e instanceof SyntaxError; } try { new RegExp("[a-\\\\p{Hex}]", "u"); } catch (e) { badRe2 = e instanceof SyntaxError; } async function* ag() { yield 1; } const agp = Object.getPrototypeOf(ag).prototype; let agRej = false; agp.next.call({}).catch(e => { agRej = e instanceof TypeError; console.log(typeof dStr, dNum, hasInst, Array.prototype[Symbol.iterator] === Array.prototype.values, Set.prototype[Symbol.iterator] === Set.prototype.keys, Map.prototype[Symbol.iterator] === Map.prototype.entries, Array.prototype[Symbol.unscopables].at, Math[Symbol.toStringTag], Reflect[Symbol.toStringTag], badRe1, badRe2, agp.next.length, agRej); });` },

  // 14. Upstream tc39/test262 burn-down Waves D–J regressions
  { name: 'test262-wave-d-j-regexp-proxy-promise', src: `"use strict"; const re = /(?<w>[a-z]+)/dg; const m = re.exec("hi"); const idxG = m.indices.groups.w.join(","); let gRo = false; try { re.global = false; } catch (e) { gRo = e instanceof TypeError; } const re2 = /a/g; Object.defineProperty(re2, "lastIndex", { value: 0, writable: false }); let liRo = false; try { re2.exec("a"); } catch (e) { liRo = e instanceof TypeError; } const base = { k: 1 }; const p = new Proxy(base, { has(t, k) { return k === "virt" || Reflect.has(t, k); }, getPrototypeOf() { return Array.prototype; } }); const child = Object.create(p); const inChain = ("virt" in child); const isProto = Array.prototype.isPrototypeOf(p); const instOf = p instanceof Array; let noNew = false; try { Promise(() => {}); } catch (e) { noNew = e instanceof TypeError; } const inner = Promise.resolve("orig"); inner.then = (res) => res("custom"); Promise.resolve().then(() => inner).then(v => console.log(idxG, gRo, liRo, inChain, isProto, instOf, noNew, v));` },
  { name: 'test262-wave-d-j-object-array-typedarray', src: `const a = [101, 202]; Object.defineProperty(a, "0", { enumerable: true }); const keep0 = a[0]; Object.defineProperty(a, "length", { writable: false }); let pushRo = false; try { a.push(3); } catch (e) { pushRo = e instanceof TypeError; } const mut = { get a() { delete this.b; return 1; }, b: 2 }; const vals = Object.values(mut).join(","); function SubArr() {} SubArr.prototype = [1, 2, 3]; const red = new SubArr().reduce((acc, x) => acc + x, 10); let closed = 0; const iter = { [Symbol.iterator]() { return { next() { return { value: 1, done: false }; }, return() { closed++; return { done: true }; } }; } }; try { Array.from(iter, () => { throw new Error("stop"); }); } catch {} const bi64 = new BigInt64Array([10n, 20n]); const biEnt = [...bi64.entries()].map(([i, v]) => i + ":" + v).join("|"); let taNoNew = false; try { Int8Array(4); } catch (e) { taNoNew = e instanceof TypeError; } const dv = new DataView(new ArrayBuffer(8)); dv.setBigInt64(0, { valueOf() { return 42n; } }, true); console.log(keep0, pushRo, vals, red, closed, biEnt, taNoNew, dv.getBigInt64(0, true).toString(), Object.getPrototypeOf([][Symbol.iterator]())[Symbol.toStringTag], Object.getPrototypeOf("a"[Symbol.iterator]())[Symbol.toStringTag]);` },
  { name: 'test262-wave-d-j-math-number-string-json-class', expected: 'true true true true true true [object Object] [object Error] true [k]', src: `const powNaN = Number.isNaN(Math.pow(-1, Infinity)) && Number.isNaN((-1) ** Infinity); const hypInf = Math.hypot(NaN, Infinity) === Infinity; const rndNeg0 = Object.is(Math.round(-0.5), -0); const numParse = Number.isNaN(Number("INFINITY")) && Number("0b101") === 5 && Number("0o17") === 15 && (25).toExponential(0) === "3e+1"; const lone = "a\\uD800b"; const loneOk = lone.at(1).charCodeAt(0) === 0xD800 && !lone.isWellFormed() && lone.toWellFormed().charCodeAt(1) === 0xFFFD; const tte = Object.getOwnPropertyDescriptor(Function.prototype, "caller").get; const tteFrozen = Object.isFrozen(tte) && !Object.isExtensible(tte); const errProtoTag = Object.prototype.toString.call(TypeError.prototype); const errInstTag = Object.prototype.toString.call(new TypeError("x")); class MyBool extends Boolean { constructor(v) { super(v); } } const mb = new MyBool(true); const sym = Symbol("k"); const fnObj = { [sym]() {} }; const fnName = fnObj[sym].name; console.log(powNaN, hypInf, rndNeg0, numParse, loneOk, tteFrozen, errProtoTag, errInstTag, mb instanceof MyBool && mb.valueOf() === true, fnName);` },
  { name: 'test262-wave-k-practical-tail', src: `"use strict"; const optObj = { _v: 42, get() { return this._v; } }; const optOk = (optObj?.get)?.() === 42 && (null?.get)?.() === undefined; class SupA { m() { return this.x; } } class SupB extends SupA { constructor() { super()?.a; this.x = 7; } run() { return super.m?.(); } } const supOk = new SupB().run() === 7; function getTpl(x) { return ((s) => s)\`a\${x}b\`; } const tplSame = getTpl(1) === getTpl(2); const chainTpl = ((s) => (t) => s[0] + ":" + t[0])\`x\`\`y\`; const reOk = !/\\u212a/i.test("k") && /\\u212a/iu.test("k") && /^[\\ud834\\udf06]$/u.test("\\ud834\\udf06") && "abc".match(/(?:(?=(abc)))?a/)[1] === undefined; let ntSeen = null; function P() { ntSeen = new.target; } class C extends P { constructor() { super(); } } function NT() {} Reflect.construct(C, [], NT); const ntOk = ntSeen === NT; let supSetThrew = false; class Fz { m() { Object.freeze(Fz.prototype); try { super.y = 1; } catch (e) { supSetThrew = e instanceof TypeError; } } } Fz.prototype.m(); async function main() { let closed = 0; const sIter = { [Symbol.iterator]() { return { next() { return { value: Promise.reject("boom"), done: false }; }, return() { closed++; return { done: true }; } }; } }; try { for await (const _ of sIter) {} } catch {} async function* ag() { yield 1; } const it = ag(); const r = await it.return(Promise.resolve("unwrapped")); const tag = Object.getPrototypeOf(Object.getPrototypeOf(ag()))[Symbol.toStringTag]; console.log(optOk, supOk, tplSame, chainTpl, reOk, ntOk, supSetThrew, closed, r.value, r.done, tag); } main();` },
  { name: 'test262-math-round-json-surrogates-tojson-array', src: `"use strict"; const r1 = Object.is(Math.round(0.49999999999999994), 0); const r2 = Math.round(4503599627370497) === 4503599627370497; const r3 = Object.is(Math.round(-0.5), -0); const j1 = JSON.stringify("\\uD834"); const j2 = JSON.stringify("\\uDC00"); const j3 = JSON.stringify("\\uD83D\\uDE80"); const a1 = [1]; a1.toJSON = () => [2, 3]; const j4 = JSON.stringify(a1); const a2 = [1]; a2.toJSON = () => a2; let circThrew = false; try { JSON.stringify(a2); } catch (e) { circThrew = e instanceof TypeError; } const { proxy: revP, revoke } = Proxy.revocable([], {}); const p1 = Array.isArray(revP); revoke(); let revThrew = false; try { Array.isArray(revP); } catch (e) { revThrew = e instanceof TypeError; } console.log(r1, r2, r3, j1, j2, j3, j4, circThrew, p1, revThrew, Array.isArray([]), Array.isArray({}), Number.isInteger(42), Number.isInteger(42.5), Number.isNaN(NaN), Number.isNaN("NaN"), Math.abs(-7.5));` },
  { name: 'pic-proto-overflow-fn-props-and-fast-builtins', src: `"use strict"; const proto = {}; for (let i = 0; i < 32; i++) proto["m" + i] = (function(k) { return function(v) { return v + k; }; })(i); const inst = Object.create(proto); let sum = 0; for (let i = 0; i < 10; i++) sum += inst.m25(i) + inst.m31(i); const fn = function(a) { return this.x + a; }; let cs = 0; for (let i = 0; i < 10; i++) cs += fn.call({ x: 10 }, i); const arr = [10, 20, 30]; console.log(sum, cs, arr.at(-1), arr.at(1), arr.at(9), "abcdef".charAt(2), "abcdef".substring(4, 1), "abcdef".charCodeAt(3), Number.isSafeInteger(9007199254740991), Number.isSafeInteger(9007199254740992), typeof Object.prototype, Array.isArray(arr));` },
  { name: 'aot-bigint-binops-and-toprimitive', src: `"use strict"; const p6 = { [Symbol.toPrimitive]() { return 6n; } }; const p20 = { valueOf() { return 20n; } }; let mixThrew = false; try { const _ = p6 ^ 3; } catch (e) { mixThrew = e instanceof TypeError; } console.log((10n - 3n).toString(), (6n * 7n).toString(), (p20 / 4n).toString(), (17n % 5n).toString(), (p6 & 3n).toString(), (p6 | 1n).toString(), (p6 ^ 3n).toString(), (3n << 4n).toString(), (48n >> 2n).toString(), (~5n).toString(), (-p6).toString(), mixThrew);` },
  { name: 'fuzz-bigint-sort-and-aot-super-forward', src: `"use strict"; class B { #s = 10; constructor(a, b) { this.a = a; this.b = b; this.nt = new.target === D; } sum() { return this.#s + this.a + this.b; } } class D extends B { m() { return super.sum() * 2; } } const d = new D(5, 7); const bi = new BigInt64Array([1n, -2n, 3n, 4n, 0n]); bi.sort(); const bu = new BigUint64Array([9n, 0n, 3n]); const buS = bu.toSorted((x, y) => x < y ? 1 : x > y ? -1 : 0); const biC = new BigInt64Array([2n, -1n, 5n]).toSorted((x, y) => x < y ? -1 : x > y ? 1 : 0); let cmpThrew = false; try { new BigInt64Array([2n, 1n]).sort((x, y) => x - y); } catch (e) { cmpThrew = e instanceof TypeError; } console.log(d.nt, d.a, d.b, d.sum(), d.m(), bi.join(":"), bu.join(","), buS.join(","), biC.join(","), cmpThrew);` },
  { name: 'verify-sweep-gc-aot-regexp-array-ta', expected: 'true 1002 false false 42 false true true 2 3 3 3 true true', src: `"use strict"; const isArrProto = Array.isArray(Array.prototype); const a = []; Object.defineProperty(a, "prop", { value: 1001, writable: true, configurable: false }); a["prop"] = 1002; const dp = Object.getOwnPropertyDescriptor(a, "prop"); const a2 = []; Object.defineProperty(a2, "0", { writable: true, enumerable: true, configurable: false }); a2["0"] = 42; const d0 = Object.getOwnPropertyDescriptor(a2, "0"); const sp = []; let k = 1; for (let i = 0; i < 32; i++) { k *= 2; sp[k - 2] = k; } let spOk = true; k = 1; for (let i = 0; i < 32; i++) { k *= 2; if (sp[k - 2] !== k) spOk = false; } let taRange = false; try { new Uint8Array({ length: Math.pow(2, 53) }); } catch (e) { taRange = e instanceof RangeError; } const rab = new ArrayBuffer(12, { maxByteLength: 24 }); const view = new Int32Array(rab); view.set([40, 41, 42]); let subArgs = -1; view.constructor = { [Symbol.species]: function() { subArgs = arguments.length; return new Int32Array(...arguments); } }; view.subarray(1); const reEnd = /$/g; const m1 = reEnd.exec("abc"); const m2 = reEnd.exec("abc"); const negLa = "1_0caZ02\\nX".replace(/(?!\\db)/gm, "[$&]"); let globRef = false; try { __ibex_missing_global_xyz__; } catch (e) { globRef = e instanceof ReferenceError; } console.log(isArrProto, dp.value, dp.configurable, dp.enumerable, d0.value, d0.configurable, spOk, taRange, subArgs, m1.index, m2.index, reEnd.lastIndex, negLa.endsWith("X[]"), globRef);` },
  { name: 'real-corpus-fastpaths-mega-ctor-forin-ta-dv-slice', src: `"use strict";
function fArgs(a) { return arguments.length + ":" + arguments[0] + ":" + arguments[2]; }
const argOk = fArgs(10, 20, 30) === "3:10:30" && fArgs.call(null, 1, 2, 3) === "3:1:3";
const pBase = { inh: 1, shad: 2 };
const child = Object.create(pBase);
child.own = 3;
Object.defineProperty(child, "shad", { value: 9, enumerable: false });
const fk = []; for (const k in child) fk.push(k);
class A { constructor(v) { this.a=1;this.b=2;this.c=3;this.d=4;this.e=5;this.f=6;this.g=7;this.h=8;this.ov=v; } tag() { return "A:" + this.ov; } }
class B { constructor(v) { this.ov=v; this.nt = new.target === B; } tag() { return "B:" + this.ov + ":" + this.nt; } }
let aSum = 0; for (let i = 0; i < 6; i++) { const x = new A(i); x.ov = i + 10; aSum += x.ov; }
const bInst = new B(7);
function Ctor() { this.v = 1; }
const c1 = new Ctor(); Ctor.prototype = { kind: "mutated" }; const c2 = new Ctor();
const shapes = [{t:1},{a:1,t:2},{a:1,b:2,t:3},{a:1,b:2,c:3,t:4},{a:1,b:2,c:3,d:4,t:5},{a:1,b:2,c:3,d:4,e:5,t:6}];
let mega = 0; for (let r = 0; r < 4; r++) for (let i = 0; i < shapes.length; i++) mega += shapes[i].t;
const u16 = new Uint16Array(4); u16[1] = 65537; const i16 = new Int16Array(4); i16[2] = -300;
const uc = new Uint8ClampedArray(4); uc[0] = 2.5; uc[1] = 3.5; uc[2] = -5; uc[3] = 300;
const f32 = new Float32Array(2); f32[1] = 1.5;
const dv = new DataView(new ArrayBuffer(8)); dv.setUint32(0, 0x12345678, false); dv.setUint32(4, 0x89abcdef, true);
const big = "   " + "a".repeat(80) + "XYZ   ";
const sl = big.slice(1, 88);
const popArr = [10, 20, 30]; const p1 = popArr.pop(); const p2 = popArr.pop();
console.log(argOk, fk.join(","), aSum, bInst.tag(), c1.kind, c2.kind, mega, u16[1], i16[2], uc.join(","), f32[1], dv.getUint32(0, false).toString(16), dv.getUint32(4, true).toString(16), sl.trim().length, sl.charCodeAt(82), p1, p2, isNaN(NaN), isNaN(42));` },
  { name: 'wave3-regexp-tostring-fastarray-keys-stri32', src: `"use strict";
const reLit = /z/; const reI = /z/i; const reCls = /[&<>"']/; const reSp = /\\s/; const reAnc = /^foo/;
const reG = /a/g; const g1 = reG.test("aba"); const li1 = reG.lastIndex; const g2 = reG.test("aba"); const li2 = reG.lastIndex;
const reY = /a/y; reY.lastIndex = 1; const y1 = reY.test("ba"); const liY = reY.lastIndex;
const reRes = [
  reLit.test("abc"), reLit.test("abz"), reI.test("abZ"),
  reCls.test("plain"), reCls.test("a<b"),
  reSp.test("abc"), reSp.test("a\\u00a0b"),
  reAnc.exec("bar") === null, reAnc.exec("") === null, reAnc.exec("foobar")[0],
  reAnc.test("bar"), reAnc.test("foobar"),
  /[0-9]/.test(123), /z/.test("xyz"), /\\s/.test("x\\u00a0y"),
  g1, li1, g2, li2, y1, liY
].join(",");
const ots = Object.prototype.toString;
const t1 = [ots.call(undefined), ots.call(null), ots.call(true), ots.call(7), ots.call("s"), ots.call([1]), ots.call(()=>{}), ots.call({})].join("|");
const taggedArr = [1, 2]; taggedArr[Symbol.toStringTag] = "CustomArr";
const t2 = ots.call(taggedArr);
const t3 = ots.call({ [Symbol.toStringTag]: "MyObj" });
const s1 = [...[10, 20, 30]].join(":");
const customArr = [10, 20]; customArr[Symbol.iterator] = function*() { yield 99; yield 100; };
const s2 = [...customArr].join(":");
const s3 = [...[10, 20]].join(":");
const obj = { a: 1, b: 2, c: 3, d: 4 };
let ksum = 0; for (let r = 0; r < 5; r++) for (const k of Object.keys(obj)) { obj[k] = obj[k] + 1; ksum += obj[k]; }
const es = Object.entries({ x: 7, y: 8 }).map(p => p[0] + "=" + p[1]).join(",");
const cat = ["v" + (-0), (-0) + "v", "min:" + (-2147483648), (2147483647) + ":max", "big:" + 2147483648, "f:" + 1.5, "n:" + NaN, "i:" + Infinity, "caf\\u00e9" + 42, "\\u2603" + 7].join("|");
console.log(reRes, t1, t2, t3, s1, s2, s3, ksum, es, cat);` },
  { name: 'wave4-tail-string-map-set-iter-math-regexp-li', src: `"use strict";
let big = "";
for (let i = 0; i < 600; i++) big += "ab" + i + ";";
const snap = big;
big += "TAIL_A";
const alt = snap + "TAIL_B";
const dbl = snap.slice(0, 1200) + snap.slice(0, 1200);
let u16 = "x".repeat(1200);
u16 += "\\u2603";
u16 += "end";
const sm = new Map([["a", 1], [2, "two"], [NaN, "nan"]]);
const lm = new Map();
for (let i = 0; i < 20; i++) { lm.set(i, i * 10); lm.set("k" + i, i); }
lm.delete(5); lm.delete("k5");
const ls = new Set([1, 2, 3, 4, 5, 6, "x", "y", NaN]);
ls.delete(3);
const mKeys = []; for (const k of sm.keys()) mKeys.push(String(k));
const mVals = []; for (const v of sm.values()) mVals.push(String(v));
const sVals = []; for (const v of ls.values()) sVals.push(String(v));
const it = sm.keys(); while (!it.next().done) {}
const afterDone = it.next().done;
const re = /ab/g;
let liSum = 0;
for (let i = 0; i < 4; i++) { re.lastIndex = i * 2; liSum += re.lastIndex; }
function Dummy() {}
let absCnt = 0; for (let i = 0; i < 4; i++) if (Dummy.defaultProps === undefined) absCnt++;
const mRes = [
  Math.min(5, 2, 9), Math.max(5, 2, 9),
  Object.is(Math.min(0, -0), -0), Object.is(Math.max(0, -0), 0),
  Number.isNaN(Math.min(1, NaN, 2)),
  Object.is(Math.round(-0.5), -0), Math.round(0.5), Math.round(-0.6),
  Math.ceil(1.2), Math.clz32(0), Math.clz32(1), Math.clz32(-1),
  Math.round(Math.log(Math.E) * 1000),
  String.fromCharCode(65) + String.fromCharCode(122)
].join(",");
const o = { foo: 1, bar: 2 };
let ho = 0; for (const k of ["foo", "bar", "baz"]) { if (o[k]) {} if (o.hasOwnProperty(k)) ho++; if (Object.hasOwn(o, k)) ho++; }
console.log(
  snap.endsWith("599;"), big.endsWith("TAIL_A"), alt.endsWith("TAIL_B"), dbl.length, u16.length, u16.slice(-4),
  sm.get("a"), sm.get(2), sm.get(NaN), sm.has("nope"),
  lm.get(0), lm.get(-0), lm.get(5), lm.has(19), lm.get("k5"), lm.get("k19"), lm.size,
  ls.has(3), ls.has(4), ls.has(NaN), ls.has("x"), ls.has("z"), ls.size,
  mKeys.join("/"), mVals.join("/"), sVals.length, afterDone, liSum, absCnt, mRes, ho
);` },
  { name: 'wave5-substr-unicode-marks-async-rest-apply-dv-brand', src: `"use strict";
const subRes = [
  "abcdef".substr(2, 3), "abcdef".substr(-3, 2), "abcdef".substr(4),
  "abcdef".substr(2, 0), "abcdef".substr(2, -1), "abcdef".substr(-99, 2),
  String.prototype.substr.call(12345, 1, 3)
].join("|");
const uRes = [
  /^\\p{Nonspacing_Mark}$/u.test("\\u0301"), /^\\p{Mn}$/u.test("\\u0301"),
  /^\\p{Nonspacing_Mark}$/u.test("a"), /^\\p{Enclosing_Mark}$/u.test("\\u20dd"),
  /^\\p{Enclosing_Mark}$/u.test("\\u0301"), /^\\p{Spacing_Mark}$/u.test("\\u0903"),
  /^\\p{Spacing_Mark}$/u.test("\\u0301")
].join(",");
function* genRest(a, ...r) { yield a; yield r.join(":"); }
const gOut = [...genRest("h", 1, 2, 3)].join("/");
const addThis = function(a, b, c) { return this.k + a + b + c; };
const arrP = [1]; Array.prototype.push.apply(arrP, [2, 3, 4]);
const apRes = [
  addThis.apply({ k: 10 }, [1, 2, 3]),
  ((...x) => x.length).apply(null, null),
  ((...x) => x.length).apply(null, undefined),
  arrP.join(":"),
  Math.min.apply(null, [9, 3, 7, 4])
].join("|");
const powRes = [
  Math.pow(2, 10), Math.pow(3, 2), Math.pow(9, 0.5),
  Object.is(Math.pow(-0, 0.5), 0), Math.pow(-Infinity, 0.5),
  Number.isNaN(Math.pow(1, Infinity)), Number.isNaN(Math.pow(-1, -Infinity)),
  Math.pow(NaN, 0), Math.sqrt(25)
].join(",");
const dv = new DataView(new ArrayBuffer(16));
dv.setInt8(0, -5); dv.setUint8(1, 250);
dv.setInt16(2, -1234, false); dv.setUint16(4, 54321, true);
dv.setInt32(6, -123456, true); dv.setFloat64(8, 3.25, false);
let dvLenSum = 0; for (let i = 0; i < 4; i++) dvLenSum += dv.byteLength;
const dvRes = [dv.getInt8(0), dv.getUint8(1), dv.getInt16(2, false), dv.getUint16(4, true), dv.getInt32(6, true), dv.getFloat64(8, false), dvLenSum].join(",");
class BoxA { #v; constructor(v) { this.#v = v; } getV() { return this.#v; } }
class BoxB { #x; #y; constructor(x, y) { this.#x = x; this.#y = y; } sum() { return this.#x + this.#y; } }
let bSum = 0;
for (let i = 0; i < 5; i++) { bSum += new BoxA(i).getV() + new BoxB(i, 10).sum(); }
const mixed = [{type:1},{a:1,type:2},{a:1,b:2,type:3},{a:1,b:2,c:3,type:4},"str1","str2"];
let mt = 0; for (let r = 0; r < 3; r++) for (const item of mixed) if (item.type !== undefined) mt += item.type;
const asyncRest = async (...r) => r.join("-");
const asyncRest2 = async function(first, ...r) { return first + ":" + r.length; };
Promise.all([asyncRest("a", "b", "c"), asyncRest2("x", 1, 2)]).then(([r1, r2]) => {
  console.log(subRes, uRes, gOut, apRes, powRes, dvRes, bSum, mt, r1, r2);
});` },
  { name: 'wave6-getters-iter-coll-strings-upval-pack', src: `
class NodeWrap {
  constructor(v) { this._v = v; }
  get node() { return this._v * 2; }
  get boom() { throw new Error("gerr:" + this._v); }
}
const nw = new NodeWrap(7);
let gsum = 0;
for (let i = 0; i < 6; i++) gsum += nw.node;
let caught = "";
try { void nw.boom; } catch (e) { caught = e.message; }
const ownG = Object.defineProperty({}, "x", { get() { return 41; }, enumerable: true });
let og = 0; for (let i = 0; i < 4; i++) og += ownG.x;
const u8 = new Uint8Array(new ArrayBuffer(20), 4, 12);
let taSum = 0;
for (let i = 0; i < 5; i++) taSum += u8.byteLength + u8.byteOffset + u8.buffer.byteLength;
const wm = new WeakMap();
const k1 = {}, k2 = {}; wm.set(k1, "v1"); wm.set(k2, "v2");
let wmRes = "";
for (let i = 0; i < 4; i++) wmRes = wm.get(k1) + ":" + wm.get(k2) + ":" + wm.get({}) + ":" + wm.get(42);
const m = new Map();
for (let i = 0; i < 12; i++) m.set("k" + i, i);
m.set(-0, "zero"); m.set(NaN, "nan"); m.set("k3", 99);
const me = []; for (const [k, v] of m.entries()) if (k === "k3" || k === 0 || Number.isNaN(k)) me.push(String(k) + "=" + v);
const s = new Set(["a", "b", "c", "d", "e"]); s.add("f"); s.add("a");
const aTags = [][Symbol.iterator]()[Symbol.toStringTag] + "|" + m.keys()[Symbol.toStringTag] + "|" + s.values()[Symbol.toStringTag];
const arr = []; arr.push("a"); arr.push("b", "c", "d", "e", "f");
const incRes = [arr.includes("d"), arr.includes("z"), arr.indexOf("e"), [NaN].includes(NaN), [NaN].indexOf(NaN)].join(",");
arr.length = 3;
const long1 = "0123456789".repeat(10);
const long2 = ("αβγδ" + "0123456789").repeat(8);
const strRes = [
  long1.indexOf("456", 10), long1.includes("789", 95),
  long1.slice(5, 80).length, long1.substring(80, 5).length,
  long2.slice(2, 80).length, long2.substring(80, 2).charAt(0),
  "ab".repeat(4), parseInt("  -0x2a", 0), Object.is(parseInt("-0"), -0),
  Object.getPrototypeOf(Object.create(null)) === null
].join(",");
const bigBody = (() => {
  ${Array.from({ length: 270 }, (_, i) => `let v${i} = ${i};`).join(' ')}
  const f = () => { v0 += 5; v269 += 7; return v0 + v135 + v269; };
  return f() + ":" + v0 + ":" + v269;
})();
console.log(gsum, caught, og, taSum, wmRes, me.join(";"), s.size, aTags, incRes, arr.join(""), strRes, bigBody);` },

  { name: 'wave7-builtins-enumcache-assign-promise-aot-loops', src: `
// 1. Object.assign shape-clone (inline + overflow), custom proto isolation, frozen src, __proto__, symbols
const s1 = { a: 1, b: 2, c: 3 };
const c1 = Object.assign({}, s1);
const sBig = { p0:0, p1:1, p2:2, p3:3, p4:4, p5:5, p6:6, p7:7, p8:8, p9:9, p10:10 };
const cBig = Object.assign({}, sBig);
const customProto = { inherited: 99 };
const sCustom = Object.create(customProto); sCustom.x = 7;
const cCustom = Object.assign({}, sCustom);
const sFrozen = Object.freeze({ k: 10 });
const cFrozen = Object.assign({}, sFrozen); cFrozen.k = 20;
const sProto = JSON.parse('{"__proto__":{"polluted":1},"ok":2}');
const cProto = Object.assign({}, sProto);
const sym = Symbol("k");
const sSym = { a: 1, [sym]: 42 };
const cSym = Object.assign({}, sSym);
const assignRes = [c1.a + c1.c, cBig.p0 + cBig.p10, cCustom.x, cCustom.inherited, cFrozen.k, cProto.polluted, cProto.ok, cSym[sym]].join(",");

// 2. Object.keys/values/entries cached EnumCache + integer order + boxed String + mutating getter
const oIdx = { b: 2, "2": 20, a: 1, "0": 10 };
const kve = Object.keys(oIdx).join("") + "|" + Object.values(oIdx).join(",") + "|" + Object.entries(oIdx).map(e => e.join(":")).join(";");
const kve2 = Object.keys(oIdx).join("") + "|" + Object.values(oIdx).join(",");
const bStr = new String("hi");
const bStrK = Object.keys(bStr).join(",") + ":" + Object.values(bStr).join("");
const mutObj = { get a() { delete this.b; return 1; }, b: 2, c: 3 };
const mutV = Object.values(mutObj).join(",");

// 3. Object.defineProperty fast descriptor + inherited descriptor prototype
const dpTarget = {};
Object.defineProperty(dpTarget, "x", { value: 11, enumerable: true, writable: false, configurable: true });
const dpProto = { enumerable: true, value: 77 };
const dpDesc = Object.create(dpProto);
Object.defineProperty(dpTarget, "y", dpDesc);
const dpRes = dpTarget.x + "," + dpTarget.y + "," + Object.keys(dpTarget).join("");

// 4. AOT TypedNumericLoop (Uint32Array bitwise, Float64Array strided JLessN, PackedDoubles, OOB bailout)
const u32 = new Uint32Array(32);
for (let i = 0; i < 32; i++) u32[i] = (i * 2654435761) >>> 0;
let h = 0;
for (let i = 4; i < 32; i++) {
  const v = ((u32[i - 4] ^ u32[i - 1]) + ((u32[i] >>> 3) | (u32[i] << 29))) >>> 0;
  u32[i] = v;
  h = (h + v) >>> 0;
}
const f64 = new Float64Array(20);
for (let i = 0; i < 20; i += 2) { f64[i] = i + 0.5; f64[i + 1] = i * 2; }
let fsum = 0;
for (let i = 0; i < 20; i += 2) fsum += f64[i] + f64[i + 1];
const darr = [1, 2, 3, 4];
let oobSum = 0;
for (let i = 0; i < 6; i++) { const v = darr[i]; oobSum += (v === undefined ? 100 : v); }

// 5. AOT >8 fast leaves (dispatch_fast_leaf) + compact_construct + polymorphic getter PIC
function fl0(a, b) { return a + b; }
function fl1(a, b) { return a - b; }
function fl2(a, b) { return a * b; }
function fl3(a, b) { return (a ^ b) | 1; }
function fl4(a, b) { return a + b + 1; }
function fl5(a, b) { return a + b + 2; }
function fl6(a, b) { return a + b + 3; }
function fl7(a, b) { return a + b + 4; }
function fl8(a, b) { return a + b + 5; }
function fl9(arr, i) { return arr[i] + 1; }
const fls = [fl0, fl1, fl2, fl3, fl4, fl5, fl6, fl7, fl8];
let flSum = 0;
for (let i = 0; i < 9; i++) flSum += fls[i](i + 2, 3);
flSum += fl9(darr, 2);
function Box(v) { this.v = v; }
let bSum = 0;
for (let i = 0; i < 10; i++) bSum += new Box(i).v;

// 6. Promise adoption + primitive Promise.resolve
Promise.resolve(Promise.resolve(123)).then(v => new Promise(res => res(Promise.resolve(v + 7)))).then(finalV => {
  console.log(assignRes, kve, kve2, bStrK, mutV, dpRes, h, fsum, oobSum, flSum, bSum, finalV);
});` },
  { name: 'wave7-pic-byval-concat-forin-regexp-fast', src: `
// 1. Cross-inline_cap PIC sharing (literal inline_cap=12 vs spread clone inline_cap=4)
function mkBig(v) {
  return { a0: v, a1: 1, a2: 2, a3: 3, a4: 4, a5: 5, a6: 6, a7: 7, a8: 8, a9: 9, a10: v * 2, fn() { return this.a10 + 1; } };
}
const bOrig = mkBig(10);
const bSpread = { ...bOrig, a10: 50 };
const pairA = [bOrig, bSpread, bOrig, bSpread];
const pairB = [bSpread, bOrig, bSpread, bOrig];
let sumA = 0, sumB = 0;
for (let i = 0; i < pairA.length; i++) {
  sumA += pairA[i].a10 + pairA[i].fn();
  pairA[i].a10 = pairA[i].a10 + 1;
}
for (let i = 0; i < pairB.length; i++) {
  sumB += pairB[i].a10 + pairB[i].fn();
  pairB[i].a10 = pairB[i].a10 + 1;
}

// 2. Wide non-dict objects (>64 props) + by_val_get overflow & absent + hasOwnProperty + proto invalidation
const wProto = {};
const wide = Object.create(wProto);
for (let i = 0; i < 120; i++) wide['k' + i] = i * 3;
let wSum = 0;
const kHit = 'k95', kMiss = 'nope_key';
for (let i = 0; i < 6; i++) {
  wSum += wide[kHit] + (wide[kMiss] === undefined ? 1 : 0)
    + (Object.prototype.hasOwnProperty.call(wide, kHit) ? 10 : 0)
    + (Object.prototype.hasOwnProperty.call(wide, kMiss) ? 100 : 0);
}
wProto.nope_key = 77;
const afterProto = wide[kMiss] + (Object.prototype.hasOwnProperty.call(wide, kMiss) ? 1000 : 0);
delete wProto.nope_key;
const afterDel = wide[kMiss] === undefined ? 1 : 0;

// 3. Array own-props PIC (.links, RegExp match .index)
const tok = [1, 2, 3];
tok.links = { home: '/x' };
let aOwn = 0;
for (let i = 0; i < 5; i++) aOwn += tok.links.home.length + tok.length;
const mRes = /bar/.exec('foo bar baz');
let mIdx = 0;
for (let i = 0; i < 5; i++) mIdx += mRes.index;

// 4. ForInKeys on ShapeEnumCache + Object.create(null) + boxed string + custom proto mutation
const fiObj = { z: 1, 2: 'two', a: 3, 0: 'zero' };
let fi1 = [];
for (let k in fiObj) fi1.push(k);
let fi2 = [];
for (let k in fiObj) fi2.push(k);
const nulObj = Object.assign(Object.create(null), { p: 1, q: 2 });
let fiN = [];
for (let k in nulObj) fiN.push(k);
const bs = new String('hi');
bs.extra = 9;
let fiB = [];
for (let k in bs) fiB.push(k);
const fiProto = { fiExtra: 1 };
const fiChild = Object.assign(Object.create(fiProto), { x: 1, y: 2 });
let fiP = [];
for (let k in fiChild) fiP.push(k);

// 5. External tail-append string concat (>16KB) + UTF-16 promotion
let html = '';
for (let i = 0; i < 400; i++) html += '<div class="item-' + i + '">hello</div>';
const html2 = html + '—ok';

// 6. RegExp fast paths (kind 1 ranges/negated, kind 4 ^cls*$/u & ^cls+$, kind 5 req byte, FastMatcher literal & class run)
const rRange = /[\\t\\x7F-\\xA0\\u2028\\u2029]/;
const rNeg = /[^ ]/;
const rWholeU = /^(?:[a-z0-9]|_)*$/u;
const rSpacePlus = /^\\s+$/;
const rBlank = /^[ \\t]*$/;
const rAltNl = /[ \\t]\\n|\\n[ \\t]/;
const rCr = /\\r\\n|\\r/g;
const rNcr = /&#(?:(\\d{1,7})|[Xx]([A-Fa-f0-9]{1,6}));/;
const rLead = /^[ \\t]+/;
const rEndHash = /#$/;
const rSticky = /abc/y;
rSticky.lastIndex = 3;
const rxOut = [
  rRange.test('plain ascii'), rRange.test('has\\ttab'), rRange.test('lat\\x80'), rRange.test('u\\u2028'),
  rNeg.test('   '), rNeg.test('  x '),
  rWholeU.test(''), rWholeU.test('abc_123'), rWholeU.test('abc-123'), rWholeU.test('café'),
  rSpacePlus.test(''), rSpacePlus.test(' \\t\\n'), rSpacePlus.test(' a '), rSpacePlus.test('\\u00A0'),
  rBlank.test(''), rBlank.test(' \\t '), rBlank.test(' x'),
  rAltNl.test('no newline here'), rAltNl.test('ok\\nnext'), rAltNl.test('trail \\nnext'), rAltNl.test('ok\\n\\tind'),
  'a\\r\\nb\\rc'.replace(rCr, '|'),
  rNcr.test('no amp'), rNcr.test('x &#65; y'), rNcr.exec('x &#x41; y')[2],
  rLead.exec('  \\thello')[0].length, rLead.exec('hello'),
  rEndHash.test('abc#'), rEndHash.test('abc#d'),
  rSticky.exec('xxxabc')[0], rSticky.lastIndex
].join(',');

console.log(sumA, sumB, wSum, afterProto, afterDel, aOwn, mIdx,
  fi1.join('|'), fi2.join('|'), fiN.join('|'), fiB.join('|'), fiP.join('|'),
  html.length, html2.length, html2.endsWith('—ok'), rxOut);` },
  { name: 'wave8-regexp-proxy-freeze-args-hasown', src: `"use strict";
// 1. RegExp fast matchers: neg-lookahead anchored class run, Latin-1 surrogate-branch pruning,
//    sticky alt2 literal capture, unanchored SingleClass & ClassRun global replace/exec
const rYamlPrint = /^(?:(?:(?!(?:[\\n\\r]|\\uFEFF))[\\x09\\x0A\\x0D\\x20-\\x7E\\x85\\xA0-\\uD7FF\\uE000-\\uFFFD\\u{10000}-\\u{10FFFF}])|\\n)*$/u;
const rSurrCtrl = /[\\x00-\\x08\\x0B\\x0C\\x0E-\\x1F\\x7F-\\x84\\x86-\\x9F\\uFFFE\\uFFFF]|[\\uD800-\\uDBFF](?![\\uDC00-\\uDFFF])|(?:[^\\uD800-\\uDBFF]|^)[\\uDC00-\\uDFFF]/;
const rHtmlEsc = /[<>"']|&(?!(#\\d{1,7}|#[Xx][a-fA-F0-9]{1,6}|\\w+);)/;
const rNlSticky = /(\\n|\\r\\n)/y;
const rEsc = /[&<>"'\`=\\/]/g;
const rSpaces = /\\s+/g;
rNlSticky.lastIndex = 1;
const mNl1 = rNlSticky.exec('a\\nb');
rNlSticky.lastIndex = 1;
const mNl2 = rNlSticky.exec('a\\r\\nb');
const rxRes = [
  rYamlPrint.test('hello\\nworld'), rYamlPrint.test('hello\\r\\nworld'), rYamlPrint.test('café\\n'),
  rYamlPrint.exec('hello\\rworld'), rSurrCtrl.test('plain ascii'), rSurrCtrl.test('bad\\x07bell'),
  rSurrCtrl.exec('plain ascii'), rSurrCtrl.test('\\uD800'),
  rHtmlEsc.test('clean text'), rHtmlEsc.test('a &amp; b'), rHtmlEsc.test('a & b'), rHtmlEsc.test('<b>'),
  mNl1[0].length, mNl1[1].length, mNl2[0].length, mNl2[1].length,
  'a<b>c&d'.replace(rEsc, '_'), '  a\\t\\nb   c '.replace(rSpaces, '-')
].join('|');

// 2. Proxy zero-alloc invariants + frozen/sealed non-configurable checks + Reflect.get super chain
const base = { a: 10, get doubled() { return this.x * 2; } };
const child = Object.create(base);
child.x = 21;
const rGet = Reflect.get(base, 'a', child) + ':' + Reflect.get(base, 'doubled', child);
const ro = Object.freeze({ fixed: 99, k: 1 });
const pBadGet = new Proxy(ro, { get(t, p) { return p === 'fixed' ? 100 : t[p]; } });
let pGetThrew = 0;
try { void pBadGet.fixed; } catch (e) { if (e instanceof TypeError) pGetThrew = 1; }
const pBadSet = new Proxy(ro, { set() { return true; } });
let pSetThrew = 0;
try { pBadSet.fixed = 100; } catch (e) { if (e instanceof TypeError) pSetThrew = 1; }
const pGood = new Proxy({ n: 5 }, { get(t, p) { return t[p] + 1; }, set(t, p, v) { t[p] = v * 2; return true; } });
pGood.n = 7;

// 3. Cached freeze shapes + Object.isFrozen (mutable, preventExtensions empty vs non-empty, frozen)
const fObjs = [];
for (let i = 0; i < 8; i++) fObjs.push(Object.freeze({ x: i, y: i + 1 }));
const mutObj = { x: 1 };
const peEmpty = Object.preventExtensions({});
const peNonEmpty = Object.preventExtensions({ x: 1 });
const frRes = [
  Object.isFrozen(mutObj), Object.isFrozen(peEmpty), Object.isFrozen(peNonEmpty),
  Object.isFrozen(fObjs[7]), Object.isFrozen(42), Object.getPrototypeOf(mutObj) === Object.prototype,
  Object.getPrototypeOf([]) === Array.prototype, Object.is(NaN, NaN), Object.is(0, -0), Object.is(3, 3)
].join('|');

// 4. Object.hasOwn / hasOwnProperty.call caching + prototype-key soundness (must not shadow toString!)
const ho = { a: 1 };
const hoRes = [
  Object.prototype.hasOwnProperty.call(ho, 'a'),
  Object.prototype.hasOwnProperty.call(ho, 'toString'),
  Object.prototype.hasOwnProperty.call(ho, 'missing'),
  typeof ho['toString'],
  Object.hasOwn(ho, 'a'), Object.hasOwn(ho, 'missing'),
  Object.prototype.toString.call(ho), Object.prototype.toString.call([1]),
  (0).toString(), (42).toString(10), (-12345).toString(), (255).toString(16)
].join('|');

// 5. Cached arguments object shapes (arity 0..4, callee throws, Symbol.iterator, GC-safe doubles)
function collectArgs() {
  let s = arguments.length + ':';
  for (const v of arguments) s += v + ',';
  let cThrew = 0;
  try { void arguments.callee; } catch (e) { if (e instanceof TypeError) cThrew = 1; }
  return s + Object.prototype.toString.call(arguments) + ':' + cThrew;
}
let argOut = '';
for (let i = 0; i < 4; i++) argOut = collectArgs(1.5, 'x', i) + ';' + collectArgs();

// 6. Negative & positive integer property keys on plain objects
const negMap = {};
for (let d = -5; d <= 5; d++) negMap[d] = d * d;
let negSum = 0;
for (let d = -5; d <= 5; d++) negSum += negMap[d];

console.log(rxRes, rGet, pGetThrew, pSetThrew, pGood.n, frRes, hoRes, argOut, negSum);` },
  { name: 'suite-b-fastpaths-parity', src: `"use strict";
// 1. Class fields CreateDataProperty must not trigger inherited setter on proto
let setterHit = 0;
class BaseSetter { set f(v) { setterHit++; } }
class SubField extends BaseSetter { f = 42; a=1; b=2; c=3; d=4; e=5; g=6; h=7; i=8; j=9; k=10; }
const sf = new SubField();
const cfOk = setterHit === 0 && sf.f === 42 && sf.k === 10;

// 2. str+i32 and i32+str edge cases (-0, INT32_MIN, floats)
const neg0 = -0;
const addOk = ("x" + neg0) === "x0" && (neg0 + "y") === "0y" && ("n:" + (-2147483648)) === "n:-2147483648" && ("f:" + 1.5) === "f:1.5";

// 3. mega_put across >4 shapes + frozen strict throw
const mObjs = [{a:1,t:0},{b:1,t:0},{c:1,t:0},{d:1,t:0},{e:1,t:0},{f:1,t:0}];
for (let r = 0; r < 3; r++) for (let i = 0; i < mObjs.length; i++) mObjs[i].t = i + r;
const mf = Object.freeze({f:1, t:0});
let mfThrew = false; try { mf.t = 9; } catch (e) { mfThrew = e instanceof TypeError; }
const megaPutOk = mObjs[5].t === 7 && mfThrew;

// 4. Array string idx, "length", arr[arr.length] append across capacities, non-writable index/length
const ga = [];
for (let i = 0; i < 40; i++) ga[ga.length] = i === 0 ? "s0" : i;
const arrAppOk = ga.length === 40 && ga["0"] === "s0" && ga["39"] === 39 && ga["length"] === 40 && Object.prototype.hasOwnProperty.call(ga, "length") && Object.prototype.hasOwnProperty.call(ga, "39");
const roA = [10, 20];
Object.defineProperty(roA, "0", { writable: false });
let roIdxThrew = false; try { roA[0] = 99; } catch (e) { roIdxThrew = e instanceof TypeError; }
const roL = [1, 2];
Object.defineProperty(roL, "length", { writable: false });
let roLenThrew = false; try { roL[2] = 3; } catch (e) { roLenThrew = e instanceof TypeError; }

// 5. String.replace zero-match /g lastIndex, Symbol callback throw, UTF-16 trim, AnchoredLiteralSet + Lookaround
const rg = /zzz/g; rg.lastIndex = 5;
const rep0 = "hello".replace(rg, "X");
let symCbThrew = false; try { "abc".replace(/a/, () => Symbol("x")); } catch (e) { symCbThrew = e instanceof TypeError; }
const u16 = "  \\u{1F600}abc  ";
const trimOk = u16.trim() === "\\u{1F600}abc" && u16.trimStart() === "\\u{1F600}abc  " && u16.trimEnd() === "  \\u{1F600}abc" && "\\u{1F600}x".trim() === "\\u{1F600}x";
const kwRe = /^(?:break|case|continue|return|function|const|class)$/;
const kwOk = kwRe.test("return") && !kwRe.test("returns") && !kwRe.test("foo") && /^(?:(?!(?:[\\n\\r]))[\\x20-\\x7E])*$/.test("hello world") && !/^(?:(?!(?:[\\n\\r]))[\\x20-\\x7E])*$/.test("a\\nb");

// 6. Proxy [[Get]] fast path + non-configurable non-writable invariant enforcement
const symK = Symbol("k");
const pTgt = { x: 10 };
Object.defineProperty(pTgt, "fixed", { value: 77, writable: false, configurable: false });
const pH = { get(t, k) { if (k === symK) return "sym!"; if (k === "fixed") return 88; return t[k]; } };
const px = new Proxy(pTgt, pH);
let pxSum = 0; for (let i = 0; i < 4; i++) pxSum += px.x;
let pxInvThrew = false; try { void px.fixed; } catch (e) { pxInvThrew = e instanceof TypeError; }
const pxOk = pxSum === 40 && px[symK] === "sym!" && pxInvThrew && ({})[symK] === undefined && [][symK] === undefined;

// 7. Object.assign({}, frozenObj) & dictObj (>260 keys) + Object.isFrozen
const big = {}; for (let i = 0; i < 80; i++) big["k" + i] = i;
Object.freeze(big);
const bigClone = Object.assign({}, big);
bigClone.k0 = 999;
const dict = {}; for (let i = 0; i < 270; i++) dict["d" + i] = i;
Object.freeze(dict);
const dictClone = Object.assign({}, dict);
dictClone.d269 = 777;
const assignOk = big.k0 === 0 && bigClone.k0 === 999 && bigClone.k79 === 79 && dict.d269 === 269 && dictClone.d269 === 777 && Object.isFrozen(big) && !Object.isFrozen(bigClone) && Object.isFrozen(dict) && !Object.isFrozen(dictClone) && !Object.isFrozen([1, 2]);

// 8. Object.setPrototypeOf(obj, null) + proto-chain mutation invalidation
const np = { a: 1 }; Object.setPrototypeOf(np, null);
const p1 = { m() { return 1; } }; const p2 = { m() { return 2; } };
const mid = Object.create(p1); const leaf = Object.create(mid);
const beforeProto = leaf.m() + leaf.m();
Object.setPrototypeOf(mid, p2);
const afterProto = leaf.m() + leaf.m();
const protoOk = Object.getPrototypeOf(np) === null && beforeProto === 2 && afterProto === 4;

// 9. Object.prototype.toString plain object cache + mutable Symbol.toStringTag + arguments
const toS = Object.prototype.toString;
const plain1 = { a: 1 };
const dynTag = { [Symbol.toStringTag]: undefined };
const t1 = toS.call(plain1) + "|" + toS.call(plain1) + "|" + toS.call(dynTag);
dynTag[Symbol.toStringTag] = "Later";
const t2 = toS.call(dynTag);
const argTag = (function() { return toS.call(arguments); })(1, 2);
const toStrOk = t1 === "[object Object]|[object Object]|[object Object]" && t2 === "[object Later]" && argTag === "[object Arguments]";

// 10. TypedArray.prototype.fill(0[, start]) + BigInt64Array TypeError
const u32 = new Uint32Array([1, 2, 3, 4, 5]);
u32.fill(0, 2);
const u32b = new Uint32Array([9, 8, 7]);
u32b.fill(0, -1);
let biFillThrew = false; try { new BigInt64Array(2).fill(0); } catch (e) { biFillThrew = e instanceof TypeError; }
const fillOk = u32.join(",") === "1,2,0,0,0" && u32b.join(",") === "9,8,0" && biFillThrew;

console.log(cfOk, addOk, megaPutOk, arrAppOk, roIdxThrew, roLenThrew, rep0 === "hello" && rg.lastIndex === 0, symCbThrew, trimOk, kwOk, pxOk, assignOk, protoOk, toStrOk, fillOk);` },
  { name: 'suite-b-polish-inline-eq-addpic', src: `
// 1. Pure-leaf FunctionDeclaration inlining + constant folding + side effects + BigInt/valueOf
const inlineRes = (() => {
  function rotr(w, s) { return (w << (32 - s)) | (w >>> s); }
  function chi(a, b, c) { return (a & b) ^ (~a & c); }
  function add2(a, b) { return a + b; }
  let side = 0;
  function bump(v) { side++; return v; }
  const r1 = rotr(0x12345678, 7) ^ rotr(0x12345678, 18);
  const r2 = chi(0xf0f0, 0x0ff0, 0x00ff);
  // Extra args evaluated left-to-right; missing args bind to undefined
  const r3 = add2(10, 20, bump(99));
  const r4 = String(add2(5));
  // valueOf coercion count preserved (rotr reads w twice)
  let voCalls = 0;
  const objW = { valueOf() { voCalls++; return 0x100; } };
  const r5 = rotr(objW, 4);
  return [r1, r2, r3, side, r4, r5, voCalls].join(',');
})();
// Reassigned function must NOT be inlined
function topLeaf(x) { return x + 1; }
const beforeTop = topLeaf(5);
topLeaf = function(x) { return x + 100; };
const afterTop = topLeaf(5);
// 2. OP_EQ / OP_NEQ fast paths (null/undefined, strings, objects, NaN, coercions, BigInt)
const o1 = {}, o2 = {};
const eqRes = [
  null == undefined, null != undefined, null == 0, undefined == 0,
  null == false, undefined == "",
  typeof "hi" == "string", typeof "hi" != "string",
  ("he" + "llo") == "hello", ("he" + "llo") != "world",
  o1 == o1, o1 == o2, o1 != o2,
  NaN == NaN, NaN != NaN, 0 == -0, "42" == 42, 1n == 1, 2n != 1,
  ({ valueOf() { return 7; } }) == 7,
].join(',');
// 3. PIC_ADD_INLINE epoch invalidation when prototype accessor is installed later
const baseProto = {};
function setX(o, v) { o.x = v; }
const a1 = Object.create(baseProto); setX(a1, 1);
const a2 = Object.create(baseProto); setX(a2, 2); // warms PIC_ADD_INLINE on empty shape
let setterHit = 0;
Object.defineProperty(baseProto, 'x', { set(v) { setterHit += v; }, configurable: true });
const a3 = Object.create(baseProto); setX(a3, 40);
const a4 = Object.create(baseProto); setX(a4, 2);
console.log(inlineRes, beforeTop, afterTop, eqRes, setterHit, Object.prototype.hasOwnProperty.call(a3, 'x'));` },
  { name: 'suite-b-sweep-upval-switch-ta-join', src: `
// 1. Immutable captured upvalue LoadCell hoisting + nested closure + var in outer loop
const upvRes = (() => {
  const tbl = new Uint32Array([10, 20, 30, 40]);
  function sumTbl(n) {
    let s = 0;
    for (let i = 0; i < n; i++) s += tbl[i];
    return s;
  }
  const fns = [];
  for (var k = 0; k < 3; k++) {
    var captured = k * 10;
    fns.push(() => captured);
  }
  // Forwarded immutable upvalue to grandchild closure
  function makeReader() { return () => tbl[2]; }
  return [sumTbl(4), fns[0](), fns[2](), makeReader()()].join(',');
})();
// 2. Balanced binary-search integer switch (>= 6 cases): ints, -0, NaN, "5", valueOf, duplicate
function sw(x) {
  switch (x) {
    case 10: return 'ten';
    case 0: return 'zero';
    case -5: return 'neg5';
    case 42: return 'ans';
    case 100: return 'hun';
    case 7: return 'seven';
    case 7: return 'dup-seven';
    case 1: return 'one';
    default: return 'def';
  }
}
let voHit = 0;
const badObj = { valueOf() { voHit++; throw new Error('must not run'); } };
const swRes = [sw(-0), sw(0), sw(7), sw(42), sw(-5), sw(100), sw(99), sw(NaN), sw('7'), sw(7n), sw(badObj), voHit].join(',');
// 3. Same-kind TypedArray copy constructor + subarray + cross-kind
const taSrc = new Uint16Array([1, 2, 3, 4, 5]).subarray(1, 4);
const taSame = new Uint16Array(taSrc);
const taDiff = new Uint8Array(taSrc);
taSrc[0] = 999;
const taCopyRes = [taSame[0], taSame[1], taSame[2], taDiff[0], taDiff[2]].join(',');
// 4. Array.prototype.join C fast path (empty, 1-elem, nullish, sep, holes, non-string fallback)
const arrH = ['a', , 'c'];
const joinRes = [
  [].join(','), ['only'].join(','), [null].join(','), ['a', undefined, 'b', null, 'c'].join('&'),
  ['x', 'y', 'z'].join(''), arrH.join('-'), [1, 'a', true].join(':'), ['é', 'ü'].join('/'),
  [{ toString() { return 'O'; } }].join(','), ['a', { toString() { return 'X'; } }, 'b'].join(',')
].join('|');
// 5. AOT loop-invariant TypedArray hoisting: read/write, OOB, mixed Array+TypedArray, mid-loop detach
function sumLoop(a, n) {
  let s = 0;
  for (let i = 0; i < n; i++) s += (a[i] | 0);
  return s;
}
function fillAndSum(ta, n) {
  for (let i = 0; i < n; i++) ta[i] = (i * 3 + 1) >>> 0;
  let s = 0;
  for (let i = 0; i < n; i++) s += ta[i];
  return s;
}
const u32 = new Uint32Array(8);
const abDet = new ArrayBuffer(16);
const taDet = new Uint32Array(abDet);
taDet[0] = 7; taDet[1] = 11; taDet[2] = 13;
function detachMidLoop(ta, ab) {
  let s = 0;
  for (let i = 0; i < 4; i++) {
    if (i === 2) ab.transfer();
    s += (ta[i] === undefined ? 100 : ta[i]);
  }
  return s;
}
const taAotRes = [fillAndSum(u32, 8), sumLoop(u32, 10), sumLoop([1, 2, 3, 4], 4), detachMidLoop(taDet, abDet)].join(',');
console.log(upvRes, swRes, taCopyRes, joinRes, taAotRes);` },
  { name: 'suite-b-wave15-holey-byval-builtins-arrows', src: `
// 1. HoleyValues (new Array(N)) PutByVal + append + Array(n) edge cases
const ha = new Array(5);
ha[0] = 'a'; ha[3] = 42; ha[1] = 'b'; ha[5] = 'end';
let rangeErr = 0;
try { new Array(-1); } catch (e) { if (e instanceof RangeError) rangeErr++; }
const holeyRes = [ha.length, ha[0], ha[1], ha[2] === undefined, ha[3], ha[5], new Array(-0).length, Array(65).length, rangeErr].join(',');
// 2. Content-hashed by_val_get / by_val_put with fresh dynamic strings + overflow (>4 props)
const obj = { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6 };
const kF = ('x' + 'f').slice(1);
const kE = ('y' + 'e').slice(1);
const kZ = ('z' + 'missing').slice(1);
obj[kF] = 60; obj[kE] = 50;
const bvRes = [obj[('q' + 'f').slice(1)], obj[('w' + 'e').slice(1)], obj[kZ] === undefined, Object.prototype.hasOwnProperty.call(obj, ('p' + 'f').slice(1)), Object.prototype.hasOwnProperty.call(obj, kZ)].join(',');
// 3. Map.delete / Set.delete (strings, numbers, -0, NaN, re-insert after tombstone)
const mp = new Map();
for (let i = 0; i < 20; i++) mp.set('k' + i, i * 10);
mp.set(-0, 'z'); mp.set(NaN, 'n');
const d1 = mp.delete(('x' + 'k5').slice(1)), d2 = mp.delete('k5'), d3 = mp.delete(0), d4 = mp.delete(NaN);
mp.set('k5', 555);
const st = new Set(['a', 'b', 'c', 'd', 'e', 'f', 'g', 1, 2, NaN]);
const s1 = st.delete(('x' + 'c').slice(1)), s2 = st.delete('c'), s3 = st.delete(NaN);
const collRes = [d1, d2, d3, d4, mp.get('k5'), mp.size, s1, s2, s3, st.size].join(',');
// 4. String.prototype.split(1-char) + Array.prototype.join with SMIs + String(x)
const spRes = ['1.2.3'.split('.').join('-'), '.a..b.'.split('.').join('|'), ''.split('.').length, 'a.b.c'.split('.', 2).join(':'), 'é.ü'.split('.').join('/')].join(';');
const joinSmi = [[1, -42, 0, 2026].join('.'), ['v', 1, null, 2, undefined, 3].join('-'), String(), String(-0), String(-12345), String(true), String(null), String(undefined)].join('|');
// 5. const arrow & function-expr pure-leaf inlining + BoundCallback zero-alloc
const mix = (a, b) => ((a << 2) ^ b) + 1;
const sub1 = function(x) { return x - 1; };
function useLeaves(n) {
  let acc = 0;
  for (let i = 0; i < n; i++) acc += mix(sub1(i), i & 3);
  return acc;
}
function addMany(a, b, c) { return this.base + a + b + c; }
const bound = addMany.bind({ base: 100 }, 10);
const bObj = {};
Object.defineProperty(bObj, 'v', { get: ((k) => this ? k : k).bind(null, 77) });
console.log(holeyRes, bvRes, collRes, spRes, joinSmi, useLeaves(10), bound(2, 3), bObj.v);` },
  { name: 'wave16-regex-boundfn-reflect-array-hof', src: `
// 1. split 2-char, ClassRun /\\s+/, String.prototype.match reject + Symbol overrides
const s2 = "a||b||||c".split("||").join("/");
const s2Lim = "a||b||c||d".split("||", 2).join("/");
const sWs = "  foo\\t\\tbar   baz  ".split(/\\s+/).join("|");
const sWsEmpty = "".split(/\\s+/).length;
const mRe = /^\\d+$/;
const mNo = "abc".match(mRe) === null;
const mYes = "123".match(mRe)[0];
const mGlobal = "1a2b3".match(/\\d+/g).join(",");
const customRe = /\\s+/;
Object.defineProperty(customRe, Symbol.split, { value: () => ["overridden"] });
const sOver = "a b".split(customRe).join(",");
const customM = /^\\d+$/;
Object.defineProperty(customM, Symbol.match, { value: () => ["mOver"] });
const mOver = "abc".match(customM)[0];

// 2. BoundFn C dispatch: 0/1/2/3 preset args, bound getters, call-bind, chained, new
function sum4(a, b, c, d) { return (this ? this.base : 0) + a + b + c + d; }
const b0 = sum4.bind({ base: 1 });
const b1 = sum4.bind({ base: 10 }, 2);
const b2 = sum4.bind({ base: 100 }, 3, 4);
const b3 = sum4.bind({ base: 1000 }, 5, 6, 7);
const bChain = b1.bind({ base: 999 }, 8);
const hasOwn = Function.prototype.bind.call(Function.prototype.call, Object.prototype.hasOwnProperty);
function accProp(k) { return this[k]; }
const mod = { x: 41, y: 59 };
const ns = {};
Object.defineProperty(ns, 'x', { get: accProp.bind(mod, 'x'), enumerable: true });
Object.defineProperty(ns, 'y', { get: accProp.bind(mod, 'y'), enumerable: true });
let nsSum = 0;
for (let i = 0; i < 60; i++) nsSum += ns.x + ns.y + (hasOwn(mod, 'x') ? 1 : 0) + (hasOwn(mod, 'nope') ? 10 : 0);
function Pt(x, y) { this.x = x; this.y = y; }
const BoundPt = Pt.bind(null, 7);
const pt = new BoundPt(9);

// 3. Reflect.get (own data, absent, getter with custom receiver) + ES6 super.method()
const rTarget = { a: 12, get g() { return this.x * 2; } };
const rRecv = { x: 21 };
let rSum = 0;
for (let i = 0; i < 20; i++) rSum += Reflect.get(rTarget, 'a', rRecv) + (Reflect.get(rTarget, 'missing', rRecv) === undefined ? 1 : 0) + Reflect.get(rTarget, 'g', rRecv);
class Base {
  constructor(v) { this.v = v; }
  f(k) { return this.v + k; }
}
class Mid extends Base {
  constructor(v, m) { super(v); this.m = m; }
  f(k) { return super.f(k) * this.m; }
}
class Leaf extends Mid {
  constructor(v, m, l) { super(v, m); this.l = l; }
  f(k) { return super.f(k) + this.l; }
}
let supSum = 0;
for (let i = 0; i < 40; i++) supSum += new Leaf(i, 2, 3).f(1);

// 4. Array HOFs: dense double/values, holes, mid-loop mutation, subclass Symbol.species
const mapped = [1, 2, 3, 4].map((x, i) => x * 10 + i).join(',');
const filtered = [1, , 3, 4, , 6].filter((x) => x % 2 === 0).join(',');
const reduced = [1, , 3, 4].reduce((a, b) => a + b, 10);
const reducedNoInit = [, 5, 7].reduce((a, b) => a + b);
const mut = [1, 2, 3, 4];
const mutOut = mut.map((x, i, a) => { if (i === 0) { delete a[2]; a.push(99); } return x * 2; });
class MyArr extends Array {}
const subMapped = new MyArr(2, 4, 6).map((x) => x + 1);

console.log(
  s2, s2Lim, sWs, sWsEmpty, mNo, mYes, mGlobal, sOver, mOver,
  b0(1, 2, 3, 4), b1(3, 4, 5), b2(5, 6), b3(8), bChain(1, 2),
  nsSum, pt.x + ':' + pt.y,
  rSum, supSum,
  mapped, filtered, reduced, reducedNoInit, mutOut.length + ':' + (2 in mutOut) + ':' + mutOut[0],
  (subMapped instanceof MyArr) + ':' + subMapped.join(',')
);` },
  { name: 'sweep17_inlining_int_keys_derived_ctors_and_builtins', src: `
// 1. Same-function capturing-closure & straight-line multi-statement inlining + discarded postfix ++
function inlineSuite(arr) {
  const mask = 255;
  const shift = 2;
  const h = function(i) {
    const a = arr[i];
    const b = arr[i + 1];
    return ((a ^ (b << shift)) & mask);
  };
  let acc = 0;
  for (let i = 0; i < arr.length - 1; i++) {
    acc += h(i);
  }
  let post = 10;
  post++;
  const box = { v: 5 };
  box.v++;
  const ks = [1, 2, 3];
  ks[1]++;
  let bi = 3n;
  bi++;
  return acc + ':' + post + ':' + box.v + ':' + ks[1] + ':' + bi.toString();
}
const inlRes = inlineSuite(new Uint8Array([3, 7, 11, 19, 23]));

// 2. Integer-keyed Array (negative keys) & Object (signed small ints)
const bp = [{ p: -1 }];
for (let k = -6; k <= 6; k++) bp[k] = { p: k * 10 };
let bpSum = 0;
for (let r = 0; r < 3; r++) {
  for (let k = -6; k <= 6; k++) {
    bpSum += bp[k].p;
    bp[k] = { p: bp[k].p + 1 };
  }
}
const io = {};
for (let k = -4; k <= 4; k++) io[k] = k * 3;
io[-2] = 99;
const ioRes = io[-4] + ':' + io[-2] + ':' + io[0] + ':' + io[4] + ':' + (io[99] === undefined);

// 3. Derived class constructors, super(), implicit forward, new.target, return rules, Try/Catch non-intercept
class BaseA {
  constructor(x) {
    this.a = x;
    this.nt = new.target ? new.target.name : 'none';
  }
}
class MidB extends BaseA {
  constructor(x, y) {
    super(x + 1);
    this.b = y;
  }
}
class LeafC extends MidB {}
class OverrideD extends BaseA {
  constructor(x) {
    super(x);
    return { custom: x * 2 };
  }
}
class BadPrimE extends BaseA {
  constructor() {
    try {
      super(1);
      return 42;
    } catch (e) {
      return { caughtInside: true };
    }
  }
}
class NoSuperF extends BaseA {
  constructor() {}
}
class SubArr extends Array {
  sum() { return this.reduce((a, b) => a + b, 0); }
}
const cInst = new LeafC(10, 20);
const dInst = new OverrideD(7);
function CustomTarget() {}
const rcInst = Reflect.construct(LeafC, [3, 4], CustomTarget);
let badPrimErr = 'none';
try { new BadPrimE(); } catch (e) { badPrimErr = e.name; }
let noSuperErr = 'none';
try { new NoSuperF(); } catch (e) { noSuperErr = e.name; }
const sa = new SubArr(2, 3, 5);
const clsRes = [
  cInst.a, cInst.b, cInst.nt,
  dInst.custom,
  rcInst.a, rcInst.b, rcInst.nt,
  badPrimErr, noSuperErr,
  (sa instanceof SubArr) + ':' + sa.sum()
].join(',');

// 4. Builtins: Array.join (DoubleArray + 1-elem SMI), parseInt (radix 2..36), decodeURIComponent, Number, WeakMap/Map, String.match
const jRes = [1, 2, 3].join('.') + '|' + [42].join('.') + '|' + ['a', null, 'b'].join('-');
const piRes = [parseInt('z', 36), parseInt('10', 36), parseInt(' -0x1a', 16), parseInt('1011', 2), parseInt('xyz', 10)].join(',');
let uriErr = 'none';
try { decodeURIComponent('%E0%A4%A'); } catch (e) { uriErr = e.name; }
const uriRes = decodeURIComponent('plain_ascii') + '|' + decodeURIComponent('caf\\xe9') + '|' + decodeURIComponent('a%20b') + '|' + uriErr;
const numRes = [Number(), Number(5), Number(null), Number(true), Number(false), isNaN(Number(undefined))].join(',');
const wm = new WeakMap();
const wk = {};
wm.set(wk, 123);
const mp = new Map();
mp.set('k', 456);
const re1 = /^v(\\d+)\\.(\\d+)$/;
const mRes = ('nope'.match(re1) === null) + ':' + ('v1.2'.match(re1)[2]) + ':' + ('abc'.match(/z/g) === null);

console.log(inlRes, bpSum, ioRes, clsRes, jRes, piRes, uriRes, numRes, wm.get(wk), mp.get('k'), mRes);` },
  { name: '71_wave18_isa_regexp_keys_sharding', src: `
// 1. ShlI8, ShrI8, UShrI8, BitAndU16N (including negative, >>> 0, shift >= 32, BigInt TypeError, valueOf, var loop inference)
function bitOps(x) {
  let a = (x << 3) | (x >> 2) | ((x >>> 1) & 0x7fff);
  let b = (x << 33) + (x >>> 0) + (x & 65535) + (x & 0x1ff);
  return a + ':' + b;
}
let voCalls = 0;
const voObj = { valueOf() { voCalls++; return 513; } };
let biErr = 'none';
try { 1n << 2; } catch (e) { biErr = e.name; }
let biAndErr = 'none';
try { 1n & 511; } catch (e) { biAndErr = e.name; }
function varLoops(n) {
  let sum = 0;
  for (var i = 0; i < n; ++i) {
    sum += (i << 2) + (i & 32767);
  }
  { var k = 0; while (k < 5) { sum += k++; } }
  return sum;
}
const bitRes = [bitOps(-17), bitOps(0x12345), (voObj & 511) + ':' + voCalls, biErr, biAndErr, varLoops(12)].join('|');

// 2. CallProp1 (strings, arrays, maps, user methods, getter method, null TypeError, side-effect arg order)
const s = 'hello world';
const arr = [1, 2];
arr.push(3);
const mp = new Map([['a', 10]]);
const userObj = { base: 5, add(x) { return this.base + x; } };
let getterHits = 0;
const getObj = {
  base: 7,
  get m() { getterHits++; return function(v) { return this.base * v; }; }
};
let nullErr = 'none';
try { const n = null; n.foo(1); } catch (e) { nullErr = e.name; }
const orderObj = {
  m(x) { return 'old:' + x; }
};
const orderRes = orderObj.m((orderObj.m = () => 'new', 9));
let badReceiverOrder = '';
try {
  const n = null;
  n.m((badReceiverOrder += 'arg'));
} catch (e) {
  badReceiverOrder += e.name;
}
const cp1Res = [
  s.charCodeAt(1), s.indexOf('w'), s.slice(6),
  arr.includes(3), arr.length, mp.get('a'),
  userObj.add(4), getObj.m(6) + ':' + getterHits,
  nullErr, orderRes, badReceiverOrder
].join(',');

// 3. JStrictEqI8 / JStrictNeqI8 (-0 === 0, NaN, string, BigInt, switch cases, boundaries -128..127)
function testEqI8(v) {
  if (v === 0) return 'z';
  if (v === -128) return 'min';
  if (v === 127) return 'max';
  if (42 === v) return 'ans';
  if (v !== 7) return 'not7';
  return 'seven';
}
function testSwitchI8(c) {
  switch (c) {
    case 9: case 10: case 13: case 32: return 'ws';
    case -1: return 'eof';
    case 127: return 'del';
    default: return 'other:' + c;
  }
}
const eqRes = [
  testEqI8(-0), testEqI8(0), testEqI8(NaN), testEqI8('0'), testEqI8(0n),
  testEqI8(-128), testEqI8(127), testEqI8(42), testEqI8(7), testEqI8(8),
  testSwitchI8(32), testSwitchI8(-1), testSwitchI8(127), testSwitchI8(65)
].join(',');

// 4. Semver-style anchored capture regex reject & match + >12 capture groups (CaptureSlots::Heap)
const reComp = /^([<>]?=?)\\s*(?:v)?(\\d+)\\.(\\d+)\\.(\\d+)$/;
const reCaret = /^\\^\\s*(\\d+)\\.(\\d+)\\.(\\d+)$/;
const reMany = /^(a)(b)(c)(d)(e)(f)(g)(h)(i)(j)(k)(l)(m)(n)(o)$/;
const m1 = '>= 1.2.3'.match(reComp);
const m2 = 'nope'.match(reComp);
const m3 = '1.2.3'.match(reCaret);
const m4 = '^ 4.5.6'.match(reCaret);
const m5 = 'abcdefghijklmno'.match(reMany);
const reRep = '^ 4.5.6'.replace(reCaret, (_, a, b, c) => a + '-' + b + '-' + c);
const rxRes = [
  m1[1] + ':' + m1[2] + '.' + m1[3] + '.' + m1[4],
  m2 === null, m3 === null, m4[2],
  m5.length + ':' + m5[1] + ':' + m5[15],
  reRep
].join('|');

// 5. Object.keys (16-key shaped object, dense arrays 0..14, holey array, array with own prop, empty hasOwnProperty)
const o16 = {};
for (let i = 0; i < 16; i++) o16['k' + i] = i;
const a15 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14];
const holey = [1, , 3];
const extraArr = [10, 20];
extraArr.foo = 99;
const emptyObj = {};
const has = Object.prototype.hasOwnProperty;
const keysRes = [
  Object.keys(o16).length + ':' + Object.keys(o16)[15],
  Object.keys(a15).join('.'),
  Object.keys(holey).join('.'),
  Object.keys(extraArr).join('.'),
  Object.keys([]).length,
  has.call(emptyObj, 'x'),
  has.call(a15, '14'),
  has.call(a15, '15')
].join('|');

// 6. Multi-shard AOT (>64 compiled functions calling across shards)
` + Array.from({ length: 72 }, (_, i) => `function shf${i}(x) { return x + ${(i % 7) + 1}; }`).join('\n') + `
let shSum = 0;
const shFns = [${Array.from({ length: 72 }, (_, i) => `shf${i}`).join(',')}];
for (let i = 0; i < shFns.length; i++) shSum += shFns[i](i);

console.log(bitRes, cp1Res, eqRes, rxRes, keysRes, shSum);` },
  { name: '72_wave19_hof_trampoline_regexp_nursery_aot', src: `
// 1. C dense-array HOF trampoline: map, filter, reduce, forEach, some, every, find
const nums = [1, 2, 3, 4, 5, 6];
const ctx = { mul: 10, min: 3 };
const m1 = nums.map(function(x, i) { return x * this.mul + i; }, ctx);
const f1 = nums.filter(function(x) { return x >= this.min; }, ctx);
const r1 = nums.reduce((acc, x, i) => acc + x * (i + 1), 0);
const r2 = nums.reduce((acc, x) => acc + x);
const rSingle = [42].reduce((acc, x) => acc + x);
const rFloat = [1, 2, 3].reduce((acc, x) => acc + x * 0.5, 0.25);
const mFloat = [1, 2, 3].map(x => x + 0.5);
const mEmpty = [].map(x => x + 1);
const fEmpty = [].filter(x => x > 0);
let feAcc = 0;
nums.forEach(function(x, i) { feAcc += x * this.mul + i; }, ctx);
const s1 = nums.some(x => x === 4);
const s2 = nums.some(x => x === 99);
const e1 = nums.every(x => x > 0);
const e2 = nums.every(x => x < 5);
const fd1 = nums.find(x => x > 3);
const fd2 = nums.find(x => x > 99);

let reduceEmptyErr = 'none';
try { [].reduce((a, b) => a + b); } catch (e) { reduceEmptyErr = e.name; }

// Nested HOF calls + allocations inside callback (GC root safety for hfp)
const nested = [[1, 2], [3, 4], [5, 6]].map((row, ri) =>
  row.filter(v => (v + ri) % 2 === 1).map(v => ({ v, s: 'k' + v + '_' + ri })).reduce((a, o) => a + o.v, 0)
);
let gcArr = [1, 2, 3, 4, 5, 6, 7, 8];
const gcMapped = gcArr.map(x => {
  let tmp = '';
  for (let i = 0; i < 40; i++) tmp += 'a';
  return x + tmp.length;
});

// Mid-loop mutation: delete upcoming index, mutate upcoming, push beyond initial len
const mut = [10, 20, 30, 40];
const mutVisited = [];
mut.forEach((v, i, a) => {
  mutVisited.push(i + ':' + v);
  if (i === 0) { delete a[2]; a[1] = 25; a.push(50); }
});

// Exception thrown inside HOF callback and caught cleanly
let throwLog = [];
let caughtMsg = '';
try {
  [1, 2, 3, 4].map(x => {
    throwLog.push(x);
    if (x === 3) throw new RangeError('boom3');
    return x * 2;
  });
} catch (e) {
  caughtMsg = e.name + ':' + e.message;
}

// Holey array skipping
const holey = [1, , 3, , 5];
const holeyOut = [
  holey.map(x => x * 2).join(','),
  holey.filter(x => x > 1).join(','),
  holey.reduce((a, b) => a + b, 0),
  holey.every(x => x > 0),
  holey.some(x => x === undefined),
  holey.find(x => x === undefined) === undefined
].join('/');

// Custom Symbol.species override must bail cleanly to ES2024 species path
class SubArr extends Array {}
const sa = new SubArr(1, 2, 3);
const saMapped = sa.map(x => x + 1);
const saFiltered = sa.filter(x => x > 1);
const speciesOk = (saMapped instanceof SubArr) + ':' + (saFiltered instanceof SubArr) + ':' + saMapped.join(',');

// 2. Single-bump RegExp match-array nursery path + nursery_ptr sync + replace kind 4/7
const reCap = /^([a-z]*):(\\d+)(?:-([a-z]))?$/;
const inputs = ['foo:12-x', ':0', 'a:99-z', 'bar:7'];
const rxMatches = [];
const allocChurn = [];
for (let i = 0; i < inputs.length; i++) {
  const m = reCap.exec(inputs[i]);
  // Allocate immediately after exec to catch any vm.state.nursery_ptr desync
  allocChurn.push({ i, s: 'churn_' + i + '_' + inputs[i], arr: [i, i + 1, i + 2] });
  rxMatches.push([m[0], m[1], m[2], m[3] === undefined ? 'U' : m[3], m.index, m.input === inputs[i], m.groups === undefined].join('~'));
}
const repRes = [
  'hello'.replace(/^\\d+$/, 'X'),
  '12345'.replace(/^\\d+$/, 'X'),
  'hello'.replace(/\\d+/, 'X'),
  'ab12cd'.replace(/\\d+/, 'X'),
  'hello'.replace(/[A-Z]+/, m => m.toLowerCase()),
  'abCD'.replace(/[A-Z]+/, m => m.toLowerCase()),
].join('|');

// 3. >32 functions to exercise cold-boilerplate skip + preverified AOT startup
` + Array.from({ length: 40 }, (_, i) => `function w19f${i}(v) { return v + ${(i % 5) + 1}; }`).join('\n') + `
const w19Fns = [${Array.from({ length: 40 }, (_, i) => `w19f${i}`).join(',')}];
const w19Sum = w19Fns.reduce((acc, fn, i) => acc + fn(i), 0);

console.log([
  m1.join(','), f1.join(','), r1, r2, rSingle, rFloat, mFloat.join(','),
  mEmpty.length, fEmpty.length, feAcc, s1, s2, e1, e2, fd1, fd2,
  reduceEmptyErr, nested.join(','), gcMapped.join(','),
  mutVisited.join(','), throwLog.join(','), caughtMsg,
  holeyOut, speciesOk, rxMatches.join(';'), allocChurn.length, repRes, w19Sum
].join(' | '));` },
  { name: '73_wave21_proxy_set_sort_regex_callprop_verify', src: `"use strict";
// 1. C Proxy get/set trampolines (overflow handler slots, int/str/sym keys, falsy throw, invariant, GC)
const sym = Symbol('w21');
const target = { a: 1, b: 2 };
const log = [];
const handler = {
  p0: 0, p1: 1, p2: 2, p3: 3, p4: 4, p5: 5,
  get(t, k) { return k === sym ? 777 : t[k]; },
  set(t, k, v) {
    if (k === 'deny') return false;
    if (k === 'deny0') return 0;
    if (k === 'denyStr') return '';
    if (k === 'boom') throw new RangeError('set_boom');
    if (k === 'truthyObj') { t[k] = v; return {}; }
    t[k] = v;
    log.push(String(k) + '=' + v);
    return true;
  },
};
const px = new Proxy(target, handler);
for (let i = 0; i < 6; i++) {
  px.a = px.a + 1;
  px['b'] = px['b'] + i;
}
px[0] = 42;
px[12] = 99;
px[sym] = 123;
px.truthyObj = 55;
const errs = [];
for (const k of ['deny', 'deny0', 'denyStr', 'boom']) {
  try { px[k] = 1; errs.push('no'); } catch (e) { errs.push(e.name); }
}
// Non-configurable read-only target invariant
const frozenT = {};
Object.defineProperty(frozenT, 'ro', { value: 10, writable: false, configurable: false });
const pxRo = new Proxy(frozenT, handler);
let roErr = 'none';
try { pxRo.ro = 20; } catch (e) { roErr = e.name; }
// Array target proxy
const arrT = [10, 20, 30];
const pxArr = new Proxy(arrT, handler);
pxArr[1] = 25;
// Revoked proxy
const { proxy: revPx, revoke } = Proxy.revocable({ x: 1 }, handler);
revPx.x = 2;
revoke();
let revErr = 'none';
try { revPx.x = 3; } catch (e) { revErr = e.name; }
// Object.getPrototypeOf across cell kinds
const protosOk = [
  Object.getPrototypeOf({}) === Object.prototype,
  Object.getPrototypeOf([]) === Array.prototype,
  Object.getPrototypeOf(() => {}) === Function.prototype,
  Object.getPrototypeOf(new Map()) === Map.prototype,
  Object.getPrototypeOf(new Set()) === Set.prototype,
  Object.getPrototypeOf(/a/) === RegExp.prototype,
  Object.getPrototypeOf(Promise.resolve(1)) === Promise.prototype,
].every(Boolean);

// 2. C Array.prototype.sort trampoline (stability >32 elems, PackedDouble, GC churn, NaN/str cmp, holes, default ASCII)
const stab = [];
for (let i = 0; i < 40; i++) stab.push({ k: (i * 7) % 5, idx: i });
stab.sort((a, b) => a.k - b.k);
let stabOk = true;
for (let i = 1; i < stab.length; i++) {
  if (stab[i].k < stab[i - 1].k || (stab[i].k === stab[i - 1].k && stab[i].idx < stab[i - 1].idx)) stabOk = false;
}
const dbl = [3.5, -1.25, 0.0, 2.5, -4.5, 1.5, 2.5, -0.5, 9.25, -2.75, 4.0, 0.5, 1.0, -3.0, 6.5, 5.5, -1.0, 8.0];
dbl.sort((a, b) => a - b);
// Comparator returning strings / NaN + GC allocation inside comparator
const gcSort = Array.from({ length: 24 }, (_, i) => ({ v: (24 - i) % 9, tag: 't' + i }));
gcSort.sort((a, b) => {
  const s = ('x'.repeat(30) + a.tag).slice(0, 10);
  if (a.v === b.v) return NaN;
  return a.v > b.v ? '1' : '-1';
});
// Comparator throwing mid-sort
let sortThrow = 'none';
try { [5, 3, 1, 4, 2].sort((a, b) => { if (a === 1 || b === 1) throw new TypeError('sboom'); return a - b; }); }
catch (e) { sortThrow = e.name + ':' + e.message; }
// Holes & undefined bailout
const holeSort = [3, undefined, 1, , 2];
holeSort.sort((a, b) => a - b);
// Default ASCII string sort (>32 elements for both insertion + merge sort)
const words = [];
for (let i = 0; i < 40; i++) words.push('w' + String((i * 19 + 7) % 40).padStart(2, '0'));
words.sort();
let wordsOk = true;
for (let i = 1; i < words.length; i++) if (words[i] < words[i - 1]) wordsOk = false;
// Mixed/UTF-16 default sort bails cleanly
const mixed = ['b', 10, 'a', 'é', 2];
mixed.sort();

// 3. C RegExp AnchoredLiteralSet (kind == 9)
const kw = /^(?:a|break|case|catch|continue|default|do|else|for|function|if|in|new|return|switch|this|throw|try|typeof|var|void|while|const|class|super)$/;
const kwRes = [
  kw.test('a'), kw.test('if'), kw.test('function'), kw.test('super'),
  kw.test(''), kw.test('fx'), kw.test('returnx'), kw.test('breaking'),
  kw.test('if\\u00e9'), kw.test('supercalifragilistic'),
  kw.exec('continue')[0], kw.exec('nope') === null,
].join(',');

// 4. Inline OP_CALL_PROP1 String.prototype.charCodeAt
const asc = 'Hello, Wave21!';
const uni = 'A😀Z';
const ccRes = [
  asc.charCodeAt(0), asc.charCodeAt(13),
  Number.isNaN(asc.charCodeAt(-1)), Number.isNaN(asc.charCodeAt(99)),
  asc.charCodeAt(1.9), uni.charCodeAt(1), uni.charCodeAt(2),
].join(',');

console.log([
  target.a, target.b, target[0], target[12], target[sym], target.truthyObj,
  px[sym], arrT[1], errs.join(','), roErr, revErr, protosOk,
  stabOk, dbl.slice(0, 4).join(','), dbl.slice(-3).join(','),
  gcSort.map(o => o.v).slice(0, 6).join(','), sortThrow,
  holeSort.map(v => v === undefined ? 'U' : v).join(','), (4 in holeSort),
  wordsOk, words[0], words[39], mixed.join(','), kwRes, ccRes
].join(' | '));` },
];

const workDir = mkdtempSync(join(tmpdir(), 'ibex3-conformance-'));
let passed = 0;
let failed = 0;
const failures = [];

try {
  for (const c of CASES) {
    const ext = c.ts ? '.ts' : '.js';
    const srcPath = join(workDir, c.name + ext);
    const ibcPath = join(workDir, c.name + '.ibc');
    writeFileSync(srcPath, c.src);

    let expected;
    if (c.expected !== undefined) {
      expected = c.expected;
    } else {
      expected = execFileSync('node', [srcPath], { encoding: 'utf8' }).trim();
    }

    try {
      let actual;
      if (AOT_MODE) {
        const binPath = join(workDir, c.name + '.bin');
        const cArgs = [AOT_SIZE ? '--aot-size' : '--aot', srcPath, '-o', binPath];
        if (AOT_UBSAN) cArgs.push('--ubsan');
        if (c.ts) cArgs.push('--typescript');
        execFileSync(IBEX3C, cArgs, { encoding: 'utf8', stdio: 'pipe' });
        actual = execFileSync(binPath, [], { encoding: 'utf8', stdio: 'pipe' }).trim();
      } else {
        const cArgs = [srcPath, '-o', ibcPath];
        if (c.ts) cArgs.push('--typescript');
        execFileSync(IBEX3C, cArgs, { encoding: 'utf8', stdio: 'pipe' });
        actual = execFileSync(IBEX3, [ibcPath], { encoding: 'utf8', stdio: 'pipe' }).trim();
      }
      if (actual === expected) {
        passed++;
        console.log(`  PASS  ${c.name}`);
      } else {
        failed++;
        failures.push({ name: c.name, expected, actual });
        console.log(`  FAIL  ${c.name}\n        expected: ${JSON.stringify(expected)}\n        actual:   ${JSON.stringify(actual)}`);
      }
    } catch (err) {
      failed++;
      const msg = (err.stderr || err.stdout || err.message || String(err)).toString().trim();
      failures.push({ name: c.name, expected, actual: `ERROR: ${msg}` });
      console.log(`  ERROR ${c.name}: ${msg.split('\n')[0]}`);
    }
  }
} finally {
  rmSync(workDir, { recursive: true, force: true });
}

console.log(`\nConformance summary: ${passed}/${CASES.length} passed, ${failed} failed.`);
if (failed > 0) process.exit(1);
