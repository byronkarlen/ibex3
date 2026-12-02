#!/usr/bin/env node
// Broad Test262-style ECMAScript + TypeScript differential conformance suite.
// Compiles each case with `ibex3c`, runs on `ibex3` (or native binary with `IBEX3_AOT=1`),
// and diffs exact stdout against `node` (or `expected` for TS / Error.stack formatting).

import { execFileSync } from 'node:child_process';
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';

const ROOT = resolve(import.meta.dirname, '..');
const IBEX3 = process.env.IBEX3_BIN || join(ROOT, 'target/release/ibex3');
const IBEX3C = process.env.IBEX3C_BIN || join(ROOT, 'target/release/ibex3c');
const AOT_MODE = process.env.IBEX3_AOT === '1';
const INCLUDE_PENDING = process.env.IBEX3_INCLUDE_PENDING === '1';

const CASES = [
  // =========================================================================
  // 1. Lexical scoping, hoisting, closures, arrow `this`, default/rest, destructuring
  // =========================================================================
  {
    name: 'scope-block-shadowing',
    src: `let x = 1; { let x = 2; { const x = 3; console.log(x); } console.log(x); } console.log(x);`,
  },
  {
    name: 'scope-var-hoisting',
    src: `function f() { const before = a; var a = 10; if (false) { var b = 20; } return [before, a, b].join(","); } console.log(f());`,
  },
  {
    name: 'scope-func-decl-hoisting',
    src: `console.log(add(2, 3), wrap()); function add(a, b) { return a + b; } function wrap() { return inner(); function inner() { return "ok"; } }`,
  },
  {
    name: 'closure-nested-mutation',
    src: `function makeCounter(start) { let n = start; return { inc(d = 1) { n += d; return n; }, get() { return n; } }; } const c = makeCounter(10); console.log(c.inc(), c.inc(5), c.get());`,
  },
  {
    name: 'closure-for-let-per-iter',
    src: `const out = []; for (let i = 0; i < 4; i++) { const sq = i * i; out.push(() => i + ":" + sq); } console.log(out.map(f => f()).join("|"));`,
  },
  {
    name: 'arrow-lexical-this',
    src: `const obj = { factor: 7, make() { return (x) => this.factor * x; }, nested() { const fn = () => () => this.factor; return fn()(); } }; console.log(obj.make()(6), obj.nested());`,
  },
  {
    name: 'params-default-eval-order',
    src: `const log = []; function mk(tag, v) { log.push(tag); return v; } function f(a = mk("a", 1), b = mk("b", a + 2)) { return a * 10 + b; } console.log(f(), f(5), f(undefined, 9), log.join(","));`,
  },
  {
    name: 'params-rest-known-arity',
    src: `function collect(head, ...tail) { return head + ":" + tail.join("-"); } console.log(collect("x", 1, 2, 3));`,
  },
  {
    name: 'destructure-nested-object-array',
    src: `const data = { user: { name: "Ada", scores: [10, 20, 30] }, active: true }; const { user: { name, scores: [first, , third = 99] }, missing = "none" } = data; console.log(name, first, third, missing);`,
  },
  {
    name: 'destructure-object-rest',
    src: `const { a, b, ...rest } = { a: 1, b: 2, c: 3, d: 4 }; console.log(a, b, Object.keys(rest).join(","), rest.c, rest.d);`,
  },
  {
    name: 'destructure-swap-and-computed',
    src: `let a = 1, b = 2; [a, b] = [b, a]; const k = "val"; const { [k]: v = 5 } = { val: 42 }; console.log(a, b, v);`,
  },
  {
    name: 'closure-recursive-named-fn-expr',
    src: `const fact = function f(n) { return n <= 1 ? 1 : n * f(n - 1); }; console.log(fact(6));`,
  },

  // =========================================================================
  // 2. Property descriptors, getters/setters, Object.*, prototype chains, __proto__
  // =========================================================================
  {
    name: 'obj-define-property-data',
    src: `const o = {}; Object.defineProperty(o, "x", { value: 10, writable: false, enumerable: true, configurable: false }); const d = Object.getOwnPropertyDescriptor(o, "x"); console.log(o.x, d.value, d.writable, d.enumerable, d.configurable);`,
  },
  {
    name: 'obj-getter-setter-literal',
    src: `const box = { _v: 2, get doubled() { return this._v * 2; }, set doubled(n) { this._v = n / 2; } }; const a = box.doubled; box.doubled = 30; console.log(a, box._v, box.doubled);`,
  },
  {
    name: 'obj-define-accessor-inherited',
    src: `const proto = {}; Object.defineProperty(proto, "tag", { get() { return "T:" + this.id; }, set(v) { this.id = v; }, enumerable: true, configurable: true }); const inst = Object.create(proto); inst.tag = 99; console.log(inst.id, inst.tag);`,
  },
  {
    name: 'obj-freeze-seal-extensible',
    src: `const f = Object.freeze({ a: 1 }); const s = Object.seal({ b: 2 }); s.b = 20; let threw = false; try { Object.defineProperty(f, "a", { value: 9 }); } catch (e) { threw = e instanceof TypeError; } console.log(Object.isFrozen(f), Object.isSealed(f), Object.isSealed(s), Object.isFrozen(s), s.b, threw);`,
  },
  {
    name: 'obj-create-null-proto',
    src: `const d = Object.create(null); d.a = 1; d.toString = "safe"; console.log(Object.getPrototypeOf(d), d.a, d.toString, "valueOf" in d);`,
  },
  {
    name: 'obj-assign-entries-fromEntries',
    src: `const t = Object.assign({ a: 1 }, { b: 2, a: 3 }, { c: 4 }); const ents = Object.entries(t); const rt = Object.fromEntries(ents.map(([k, v]) => [k, v * 10])); console.log(rt.a, rt.b, rt.c, ents.length);`,
  },
  {
    name: 'obj-groupBy',
    src: `const g = Object.groupBy([1, 2, 3, 4, 5], n => n % 2 === 0 ? "even" : "odd"); console.log(g.even.join(","), g.odd.join(","));`,
    pending: 'Object.groupBy builtin not yet implemented',
  },
  {
    name: 'obj-proto-chain-and-setPrototypeOf',
    src: `const gp = { a: 1, b: 2 }; const p = Object.create(gp); p.b = 20; const c = Object.create(p); c.c = 300; console.log(c.a, c.b, c.c, Object.getPrototypeOf(c) === p); const x = { k: 1 }; Object.setPrototypeOf(x, gp); console.log(x.a, x.b);`,
  },
  {
    name: 'obj-proto-cycle-rejected',
    src: `const a = {}; const b = Object.create(a); let threw = false; try { Object.setPrototypeOf(a, b); } catch (e) { threw = e instanceof TypeError; } console.log(threw);`,
  },
  {
    name: 'obj-own-proto-data-prop',
    src: `const o = JSON.parse('{"__proto__":{"polluted":1},"a":2}'); console.log(Object.getPrototypeOf(o) === Object.prototype, o.a, Object.hasOwn(o, "__proto__"), o.polluted);`,
  },
  {
    name: 'obj-own-keys-integer-order',
    src: `const o = { b: 1, 2: "two", a: 2, 0: "zero", 10: "ten" }; console.log(Object.keys(o).join(","));`,
  },
  {
    name: 'obj-keys-values-hasOwn-is',
    src: `const p = { inh: 1 }; const o = Object.create(p); o.own = 2; console.log(Object.keys(o).join(","), Object.values(o).join(","), Object.hasOwn(o, "own"), Object.hasOwn(o, "inh"), Object.is(-0, +0), Object.is(NaN, NaN));`,
  },

  // =========================================================================
  // 3. Arrays (holes, slice, splice, copyWithin, flat/flatMap, ES2023 non-mutating, reduce)
  // =========================================================================
  {
    name: 'array-holes-in-and-map',
    src: `const a = [1, , 3]; console.log(a.length, 0 in a, 1 in a, 2 in a, a[1]); const b = a.map(x => x * 10); console.log(0 in b, 1 in b, b[0], b[2]);`,
  },
  {
    name: 'array-slice-negative-bounds',
    src: `const a = [10, 20, 30, 40, 50]; console.log(a.slice(1, 4).join(","), a.slice(-2).join(","), a.slice(1, -1).join(","), a.slice(-10, 2).join(","));`,
  },
  {
    name: 'array-splice-insert-delete-replace',
    src: `const a = [1, 2, 3, 4, 5]; const r1 = a.splice(1, 2, 20, 30, 35); const r2 = a.splice(-2, 1); console.log(a.join(","), "|", r1.join(","), "|", r2.join(","));`,
  },
  {
    name: 'array-copyWithin-overlaps',
    src: `const a = [1, 2, 3, 4, 5]; a.copyWithin(1, 0, 3); const b = [1, 2, 3, 4, 5]; b.copyWithin(0, 2, 5); const c = [1, , 3, 4]; c.copyWithin(2, 0, 2); console.log(a.join(","), b.join(","), 3 in c);`,
  },
  {
    name: 'array-flat-and-flatMap',
    src: `console.log([1, [2, [3, [4]]]].flat().join(","), "|", [1, [2, [3, [4]]]].flat(2).join(","), "|", [1, 2, 3].flatMap(x => [x, x * 10]).join(","));`,
  },
  {
    name: 'array-toSorted-toReversed',
    src: `const a = [4, 1, 3, 2]; const s = a.toSorted((x, y) => x - y); const r = a.toReversed(); console.log(a.join(","), s.join(","), r.join(","));`,
  },
  {
    name: 'array-toSpliced-and-with',
    src: `const a = [1, 2, 3, 4]; const b = a.toSpliced(1, 2, 99); const c = a.with(-1, 42); console.log(a.join(","), b.join(","), c.join(","));`,
    pending: 'Array.prototype.toSpliced and Array.prototype.with not yet implemented',
  },
  {
    name: 'array-reduce-and-reduceRight',
    src: `const a = ["a", "b", "c"]; console.log(a.reduce((acc, x) => acc + x, ""), a.reduceRight((acc, x) => acc + x, ""), [1, 2, 3, 4].reduce((s, x) => s + x));`,
  },
  {
    name: 'array-find-findLast-indices',
    src: `const a = [5, 12, 8, 130, 44, 12]; console.log(a.find(x => x > 10), a.findIndex(x => x > 10), a.findLast(x => x > 10), a.findLastIndex(x => x === 12));`,
  },
  {
    name: 'array-every-some-includes-indexOf',
    src: `const a = [1, NaN, 3, -0]; console.log(a.includes(NaN), a.includes(+0), a.indexOf(NaN), [2, 4, 6].every(x => x % 2 === 0), [1, 3, 4].some(x => x % 2 === 0));`,
  },
  {
    name: 'array-from-of-isArray-fill',
    src: `const a = Array.from([1, 2, 3]); const b = new Array(4).fill(7); console.log(a.join(","), b.join(","), Array.isArray(a), Array.isArray({ length: 1 }), Array.of(3).length);`,
  },
  {
    name: 'array-from-mapFn-and-fill-bounds',
    src: `const a = Array.from([1, 2, 3], x => x * 2); const b = new Array(4).fill(7, 1, 3); console.log(a.join(","), b.join(","));`,
    pending: 'Array.from mapFn and Array.prototype.fill start/end bounds not yet implemented',
  },
  {
    name: 'array-sort-default-and-custom',
    src: `const a = [10, 2, 1, 20]; console.log(a.slice().sort().join(","), a.slice().sort((x, y) => x - y).join(","));`,
  },

  // =========================================================================
  // 4. Strings, template literals, Unicode surrogate pairs, RegExp
  // =========================================================================
  {
    name: 'string-methods-core',
    src: `const s = "Hello, World!"; console.log(s.slice(7, 12), s.substring(0, 5), s.indexOf("o"), s.lastIndexOf("o"), s.includes("World"), s.startsWith("Hel"), s.endsWith("!"));`,
  },
  {
    name: 'string-pad-trim-repeat-at',
    src: `console.log("  ab  ".trim(), "  ab  ".trimStart(), "  ab  ".trimEnd(), "7".padStart(4, "0"), "x".padEnd(4, "_"), "ha".repeat(3), "abcd".at(-2));`,
  },
  {
    name: 'string-template-literals',
    src: `const name = "Ibex"; const n = 3; console.log(\`Engine: \${name}\${n} (\${1 + 2})\`);`,
  },
  {
    name: 'string-unicode-surrogate-pairs',
    src: `const s = "A\\u{1F600}B"; const chars = []; for (const ch of s) chars.push(ch.codePointAt(0)); console.log(s.length, chars.join(","), String.fromCodePoint(0x1F600) === "\\uD83D\\uDE00");`,
  },
  {
    name: 'string-replace-replaceAll-split',
    src: `console.log("a-b-a-b".replace("a", "X"), "a-b-a-b".replaceAll("a", "X"), "one,two,three".split(",").join("|"));`,
  },
  {
    name: 'string-split-limit',
    src: `console.log("one,two,three".split(",", 2).join("|"));`,
    pending: 'String.prototype.split limit parameter not yet implemented',
  },
  {
    name: 'regexp-flags-g-i-m-s',
    src: `console.log("AbC abc".match(/abc/gi).join(","), /^line2$/m.test("line1\\nline2\\nline3"), /a.b/s.test("a\\nb"), /a.b/.test("a\\nb"));`,
  },
  {
    name: 'regexp-unicode-flag-u',
    src: `const s = "a\\u{1F600}b"; console.log(/^a.b$/u.test(s), /^a.b$/.test(s), s.match(/./gu).length);`,
  },
  {
    name: 'regexp-sticky-y-and-lastIndex',
    src: `const re = /\\d+/y; re.lastIndex = 2; const m1 = re.exec("xx123yy456"); const li1 = re.lastIndex; const m2 = re.exec("xx123yy456"); console.log(m1[0], li1, m2, re.lastIndex);`,
  },
  {
    name: 'regexp-named-groups-and-replace',
    src: `const m = /(?<year>\\d{4})-(?<month>\\d{2})-(?<day>\\d{2})/.exec("2026-12-02"); const fmt = "2026-12-02".replace(/(?<y>\\d{4})-(?<m>\\d{2})/, "$<m>/$<y>"); console.log(m.groups.year, m.groups.month, m.groups.day, fmt);`,
  },
  {
    name: 'regexp-lookahead-and-lookbehind',
    src: `console.log("10px 20em 30px".match(/\\d+(?=px)/g).join(","), "a1 b2 c3".match(/(?<=b)\\d/)[0], "foo bar".match(/(?<!foo )bar/), "baz bar".match(/(?<!foo )bar/)[0]);`,
  },
  {
    name: 'regexp-matchAll-iterator',
    src: `const out = []; for (const m of "k1=10 k2=20".matchAll(/(?<k>\\w+)=(?<v>\\d+)/g)) out.push(m.groups.k + ":" + m.groups.v + "@" + m.index); console.log(out.join("|"));`,
  },
  {
    name: 'regexp-backref-and-non-greedy',
    src: `console.log(/<(\\w+)>.*?<\\/\\1>/.exec("<b>hi</b><b>yo</b>")[0], /([a-z])\\1+/i.exec("xxAAyy")[0]);`,
  },

  // =========================================================================
  // 5. Classes (extends, super, static fields/blocks, private #fields, accessors)
  // =========================================================================
  {
    name: 'class-basic-and-methods',
    src: `class Point { constructor(x, y) { this.x = x; this.y = y; } sum() { return this.x + this.y; } static origin() { return new Point(0, 0); } } const p = new Point(3, 4); console.log(p.sum(), Point.origin().sum(), p instanceof Point);`,
  },
  {
    name: 'class-extends-super-method-and-ctor',
    src: `class Animal { constructor(name) { this.name = name; } speak() { return this.name + "!"; } } class Dog extends Animal { constructor(name, breed) { super(name); this.breed = breed; } speak() { return super.speak() + "(" + this.breed + ")"; } } const d = new Dog("Rex", "Lab"); console.log(d.speak(), d instanceof Animal, d instanceof Dog);`,
  },
  {
    name: 'class-instance-fields-and-order',
    src: `class Foo { a = 1; b = this.a + 2; constructor(c) { this.c = this.b + c; } } const f = new Foo(10); console.log(f.a, f.b, f.c);`,
  },
  {
    name: 'class-static-fields-and-inheritance',
    src: `class Base { static tag = "B"; static label() { return this.tag; } } class Child extends Base { static tag = "C"; } console.log(Base.label(), Child.label(), Child.tag);`,
  },
  {
    name: 'class-static-block',
    src: `class Config { static value = 1; static { this.value = this.value * 10 + 5; } } console.log(Config.value);`,
  },
  {
    name: 'class-private-fields-and-methods',
    src: `class Vault { #secret; constructor(s) { this.#secret = s; } reveal(k) { return k === 1 ? this.#secret : "no"; } update(s) { this.#secret = s; } } const v = new Vault("gold"); v.update("platinum"); console.log(v.reveal(0), v.reveal(1), Object.keys(v).length);`,
  },
  {
    name: 'class-getters-and-setters',
    src: `class Temp { constructor(c) { this._c = c; } get f() { return this._c * 9 / 5 + 32; } set f(v) { this._c = (v - 32) * 5 / 9; } } const t = new Temp(0); const f0 = t.f; t.f = 212; console.log(f0, t._c);`,
  },
  {
    name: 'class-derived-this-before-super-throws',
    src: `class A {} class B extends A { constructor() { const x = this; super(); } } let ok = false; try { new B(); } catch (e) { ok = e instanceof ReferenceError; } console.log(ok);`,
  },
  {
    name: 'class-computed-method-name',
    src: `const sym = Symbol("run"); class Runner { [sym]() { return "ran"; } ["m" + 1]() { return 42; } } const r = new Runner(); console.log(r[sym](), r.m1());`,
  },
  {
    name: 'class-expression-named',
    src: `const C = class Inner { id() { return Inner.tag; } }; C.tag = "ok"; console.log(new C().id());`,
  },

  // =========================================================================
  // 6. Generators, for..of, custom [Symbol.iterator], iterator closing
  // =========================================================================
  {
    name: 'gen-basic-yield-and-return',
    src: `function* gen() { yield 1; yield 2; return 3; } const g = gen(); const r1 = g.next(); const r2 = g.next(); const r3 = g.next(); const r4 = g.next(); console.log(r1.value, r1.done, r2.value, r3.value, r3.done, r4.value, r4.done);`,
  },
  {
    name: 'gen-send-values-into-yield',
    src: `function* acc() { const a = yield 10; const b = yield (a + 5); return a * b; } const g = acc(); const y1 = g.next().value; const y2 = g.next(3).value; const fin = g.next(4).value; console.log(y1, y2, fin);`,
  },
  {
    name: 'gen-throw-and-catch-inside',
    src: `function* g() { try { yield 1; } catch (e) { yield "caught:" + e; } return "end"; } const it = g(); console.log(it.next().value, it.throw("err").value, it.next().value);`,
  },
  {
    name: 'gen-return-triggers-finally',
    src: `const log = []; function* g() { try { yield 1; yield 2; } finally { log.push("fin"); } } const it = g(); const a = it.next(); const b = it.return(99); console.log(a.value, b.value, b.done, log.join(","));`,
  },
  {
    name: 'for-of-custom-iterable',
    src: `const range = { from: 2, to: 5, [Symbol.iterator]() { let cur = this.from; const end = this.to; return { next() { return cur <= end ? { value: cur++, done: false } : { value: undefined, done: true }; } }; } }; const out = []; for (const x of range) out.push(x); console.log(out.join(","));`,
  },
  {
    name: 'for-of-iterator-close-on-break',
    src: `let closed = 0; const iter = { [Symbol.iterator]() { let i = 0; return { next() { return { value: ++i, done: false }; }, return() { closed++; return { done: true }; } }; } }; const seen = []; for (const x of iter) { seen.push(x); if (x === 3) break; } console.log(seen.join(","), closed);`,
  },
  {
    name: 'for-of-iterator-close-on-return',
    src: `let closed = 0; const iter = { [Symbol.iterator]() { let i = 0; return { next() { return { value: ++i, done: false }; }, return() { closed++; return { done: true }; } }; } }; function f() { for (const x of iter) { if (x === 2) return x * 10; } } console.log(f(), closed);`,
  },
  {
    name: 'for-of-iterator-close-on-throw',
    src: `let closed = 0; const iter = { [Symbol.iterator]() { let i = 0; return { next() { return { value: ++i, done: false }; }, return() { closed++; return { done: true }; } }; } }; let msg = ""; try { for (const x of iter) { if (x === 2) throw new Error("stop"); } } catch (e) { msg = e.message; } console.log(msg, closed);`,
  },
  {
    name: 'for-of-array-map-set-string',
    src: `const res = []; for (const x of [1, 2]) res.push(x); for (const [k, v] of new Map([["a", 3]])) res.push(k + v); for (const v of new Set([4, 4, 5])) res.push(v); for (const ch of "xy") res.push(ch); console.log(res.join(","));`,
  },

  // =========================================================================
  // 7. Promises & async/await
  // =========================================================================
  {
    name: 'promise-resolve-reject-chain',
    src: `Promise.resolve(2).then(x => x + 3).then(x => { throw new Error("e" + x); }).catch(e => e.message + "!").then(v => console.log(v));`,
  },
  {
    name: 'promise-finally-preserves-value',
    src: `const log = []; Promise.resolve("ok").finally(() => { log.push("f1"); return "ignored"; }).then(v => { log.push(v); return Promise.reject("bad"); }).finally(() => { log.push("f2"); }).catch(e => { log.push("c:" + e); console.log(log.join("|")); });`,
  },
  {
    name: 'promise-all-and-allSettled',
    src: `Promise.all([Promise.resolve(1), 2, Promise.resolve(3)]).then(a => Promise.allSettled([Promise.resolve("a"), Promise.reject("b")]).then(s => console.log(a.join(","), s.map(x => x.status + ":" + (x.value ?? x.reason)).join("|"))));`,
  },
  {
    name: 'promise-race-and-any',
    src: `Promise.race([new Promise(() => {}), Promise.resolve("win")]).then(r => Promise.any([Promise.reject("e1"), Promise.resolve("ok"), Promise.reject("e2")]).then(a => console.log(r, a)));`,
  },
  {
    name: 'promise-withResolvers-and-microtask-order',
    src: `const log = []; const { promise, resolve } = Promise.withResolvers(); log.push("sync1"); promise.then(v => log.push("then:" + v)); queueMicrotask(() => log.push("qm")); resolve(42); log.push("sync2"); queueMicrotask(() => console.log(log.join(",")));`,
  },
  {
    name: 'promise-executor-throw-and-oneshot',
    src: `const p1 = new Promise(() => { throw new Error("boom"); }); const p2 = new Promise((res, rej) => { res("first"); rej("second"); throw new Error("third"); }); Promise.allSettled([p1, p2]).then(r => console.log(r[0].status, r[0].reason.message, r[1].status, r[1].value));`,
  },
  {
    name: 'promise-thenable-assimilation',
    src: `const thenable = { then(resolve) { resolve(99); } }; Promise.resolve(thenable).then(v => console.log(v));`,
  },
  {
    name: 'async-await-sequential-and-loop',
    src: `async function sumAsync(arr) { let s = 0; for (const x of arr) { s += await Promise.resolve(x * 2); } return s; } sumAsync([1, 2, 3, 4]).then(v => console.log(v));`,
  },
  {
    name: 'async-await-try-catch-finally',
    src: `const log = []; async function run() { try { await Promise.reject(new Error("nope")); } catch (e) { log.push("caught:" + e.message); return "recovered"; } finally { log.push("finally"); } } run().then(v => console.log(v, log.join("|")));`,
  },
  {
    name: 'async-arrow-and-nested-calls',
    src: `const inc = async (x) => (await Promise.resolve(x)) + 1; async function main() { const a = await inc(10); const b = await inc(a); console.log(a, b); } main();`,
  },

  // =========================================================================
  // 8. Map, Set, WeakMap, WeakSet, TypedArrays, DataView/ArrayBuffer
  // =========================================================================
  {
    name: 'map-crud-iteration-order',
    src: `const m = new Map([["a", 1], ["b", 2]]); m.set("c", 3); m.delete("b"); m.set("a", 10); const out = []; m.forEach((v, k) => out.push(k + "=" + v)); console.log(m.size, m.has("b"), out.join(","));`,
  },
  {
    name: 'map-key-equality-samevaluezero',
    src: `const m = new Map(); const o1 = {}; const o2 = {}; m.set(NaN, 1); m.set(-0, 2); m.set(o1, 3); console.log(m.get(NaN), m.get(+0), m.get(o1), m.get(o2), m.size);`,
  },
  {
    name: 'set-crud-and-iterators',
    src: `const s = new Set([3, 1, 2, 1, NaN, NaN, -0, +0]); s.delete(1); s.add(4); console.log(s.size, s.has(NaN), [...s].join(","));`,
  },
  {
    name: 'weakmap-weakset-objects-and-symbols',
    src: `const wm = new WeakMap(); const ws = new WeakSet(); const k1 = { a: 1 }; const k2 = { a: 2 }; wm.set(k1, "v1"); ws.add(k1); console.log(wm.has(k1), wm.get(k1), wm.has(k2), ws.has(k1), wm.delete(k1), wm.has(k1));`,
  },
  {
    name: 'typedarray-shared-buffer-views',
    src: `const buf = new ArrayBuffer(16); const u8 = new Uint8Array(buf, 4, 8); const i32 = new Int32Array(buf, 4, 2); i32[0] = 0x04030201; console.log(u8.byteOffset, u8.byteLength, u8[0], u8[1], u8[2], u8[3]);`,
  },
  {
    name: 'typedarray-subarray-and-set',
    src: `const a = new Uint8Array([1, 2, 3, 4, 5, 6]); const sub = a.subarray(2, 5); sub.set([30, 40], 1); console.log(a[2], a[3], a[4], sub.byteOffset, sub.length);`,
  },
  {
    name: 'typedarray-clamped-and-signed',
    src: `const c = new Uint8ClampedArray([-5, 0, 128, 300]); const i8 = new Int8Array([-129, 127, 128]); const u16 = new Uint16Array([-1, 65535]); const u32 = new Uint32Array([-1, 42]); console.log(c[0], c[3], i8[0], i8[2], u16[0], u32[0]);`,
  },
  {
    name: 'typedarray-float32-float64',
    src: `const f32 = new Float32Array([1.5, -2.25]); const f64 = new Float64Array(2); f64.set(f32); console.log(f32[0], f32[1], f64[0], f64[1], ArrayBuffer.isView(f64));`,
  },
  {
    name: 'typedarray-overlap-set',
    src: `const a = new Int32Array([1, 2, 3, 4, 5]); a.set(a.subarray(0, 3), 2); console.log(a[0], a[1], a[2], a[3], a[4]);`,
  },
  {
    name: 'dataview-read-write',
    src: `const buf = new ArrayBuffer(8); const dv = new DataView(buf); dv.setInt32(0, 0x01020304, false); dv.setUint16(4, 0x1234, true); console.log(dv.getUint8(0), dv.getUint8(3), dv.getUint16(4, true));`,
    pending: 'DataView global constructor not yet implemented',
  },

  // =========================================================================
  // 9. Proxy/Reflect, Symbol, JSON, Error.prototype.stack
  // =========================================================================
  {
    name: 'proxy-get-set-has-delete-ownKeys',
    src: `const log = []; const target = { a: 1, b: 2 }; const p = new Proxy(target, { get(t, k, r) { log.push("g:" + String(k)); return Reflect.get(t, k, r); }, set(t, k, v, r) { log.push("s:" + String(k)); return Reflect.set(t, k, v, r); }, has(t, k) { log.push("h:" + String(k)); return Reflect.has(t, k); }, deleteProperty(t, k) { log.push("d:" + String(k)); return Reflect.deleteProperty(t, k); } }); p.c = 3; const v = p.a; const h = "b" in p; delete p.b; console.log(v, h, target.c, "b" in target, log.join(","));`,
  },
  {
    name: 'proxy-apply-trap',
    src: `const fn = (a, b) => a + b; const p = new Proxy(fn, { apply(target, thisArg, args) { return Reflect.apply(target, thisArg, args) * 10; } }); console.log(p(3, 4));`,
  },
  {
    name: 'proxy-revocable-throws',
    src: `const { proxy, revoke } = Proxy.revocable({ k: 7 }, {}); const ok = proxy.k; revoke(); let err = false; try { void proxy.k; } catch (e) { err = e instanceof TypeError; } console.log(ok, err);`,
  },
  {
    name: 'reflect-all-core-ops',
    src: `const o = { x: 1 }; Reflect.set(o, "y", 2); const keys = Reflect.ownKeys(o); const protoOk = Reflect.getPrototypeOf(o) === Object.prototype; Reflect.deleteProperty(o, "x"); console.log(Reflect.has(o, "x"), Reflect.get(o, "y"), keys.join(","), protoOk);`,
  },
  {
    name: 'symbol-unique-and-global-registry',
    src: `const s1 = Symbol("a"); const s2 = Symbol("a"); const g1 = Symbol.for("k"); const g2 = Symbol.for("k"); const o = { [s1]: 10, pub: 20 }; console.log(s1 === s2, g1 === g2, Symbol.keyFor(g1), Symbol.keyFor(s1), o[s1], Object.getOwnPropertySymbols(o).length, Object.keys(o).join(","));`,
  },
  {
    name: 'json-parse-stringify-escapes-unicode',
    src: `const o = { s: "a\\nb\\t\\"c\\"\\\\d", u: "\\u00e9", arr: [1, true, false, null, -3.5] }; const j = JSON.stringify(o); const p = JSON.parse(j); console.log(j, p.u, p.arr[4]);`,
  },
  {
    name: 'json-stringify-toJSON-replacer-space',
    src: `const o = { a: 1, b: 2, c: { toJSON() { return "custom"; } } }; console.log(JSON.stringify(o, ["a", "c"], 2));`,
    pending: 'JSON.stringify replacer/space/toJSON options not yet implemented',
  },
  {
    name: 'json-parse-reviver',
    src: `const o = JSON.parse('{"a":1,"b":2}', (k, v) => typeof v === "number" ? v * 10 : v); console.log(o.a, o.b);`,
    pending: 'JSON.parse reviver parameter not yet implemented',
  },
  {
    name: 'error-stack-format-and-capture',
    expected: 'true true true true Error: boom',
    src: `function inner() { throw new Error("boom"); } function outer() { inner(); } let stack = ""; let str = ""; try { outer(); } catch (e) { stack = e.stack; str = e.toString(); } const o = { name: "MyErr", message: "x" }; Error.captureStackTrace(o); console.log(typeof stack === "string", stack.includes("at inner"), stack.includes("at outer"), o.stack.includes("MyErr: x"), str);`,
  },
  {
    name: 'error-runtime-stack-present',
    expected: 'TypeError true RangeError true SyntaxError true',
    src: `function badCall(x) { return x(); } function rec() { return rec() + 1; } let t1 = "", s1 = false, t2 = "", s2 = false, t3 = "", s3 = false; try { badCall(1); } catch (e) { t1 = e.name; s1 = typeof e.stack === "string" && e.stack.includes("badCall"); } try { rec(); } catch (e) { t2 = e.name; s2 = typeof e.stack === "string" && e.stack.includes("rec"); } try { JSON.parse("{"); } catch (e) { t3 = e.name; s3 = typeof e.stack === "string" && e.stack.length > 10; } console.log(t1, s1, t2, s2, t3, s3);`,
  },

  // =========================================================================
  // 10. TypeScript syntax erasure (types, interfaces, enums, generics, params, as/!/satisfies)
  // =========================================================================
  {
    name: 'ts-interfaces-and-type-aliases',
    ts: true,
    expected: 'Alice 30',
    src: `type ID = string | number; interface User { readonly id: ID; name: string; age?: number; } const u: User = { id: 1, name: "Alice", age: 30 }; console.log(u.name, u.age);`,
  },
  {
    name: 'ts-generics-and-constraints',
    ts: true,
    expected: '42 3',
    src: `function identity<T>(x: T): T { return x; } function len<T extends { length: number }>(x: T): number { return x.length; } console.log(identity<number>(42), len("abc"));`,
  },
  {
    name: 'ts-numeric-and-string-enums',
    ts: true,
    expected: '0 2 GET',
    src: `enum Color { Red, Green, Blue } enum Method { Get = "GET", Post = "POST" } console.log(Color.Red, Color.Blue, Method.Get);`,
  },
  {
    name: 'ts-class-parameter-properties',
    ts: true,
    expected: 'ibex 3',
    src: `class Engine { constructor(public readonly name: string, private ver: number) {} info(): string { return this.name + " " + this.ver; } } console.log(new Engine("ibex", 3).info());`,
  },
  {
    name: 'ts-as-nonnull-satisfies',
    ts: true,
    expected: 'hello 5 200',
    src: `const raw: unknown = "hello"; const s = raw as string; const maybe: string | null = "world"; const n = maybe!.length; const cfg = { code: 200, ok: true } satisfies Record<string, number | boolean>; console.log(s, n, cfg.code);`,
  },
  {
    name: 'ts-abstract-and-implements',
    ts: true,
    expected: '25',
    src: `interface Measurable { area(): number; } abstract class Shape implements Measurable { abstract area(): number; } class Square extends Shape { constructor(private side: number) { super(); } area(): number { return this.side * this.side; } } console.log(new Square(5).area());`,
  },
  {
    name: 'ts-namespace',
    ts: true,
    expected: '15',
    src: `namespace MathUtil { export function add(a: number, b: number): number { return a + b; } } console.log(MathUtil.add(7, 8));`,
  },
  {
    name: 'ts-function-overloads',
    ts: true,
    expected: '6 ab',
    src: `function combine(a: number, b: number): number; function combine(a: string, b: string): string; function combine(a: any, b: any): any { return a + b; } console.log(combine(2, 4), combine("a", "b"));`,
  },
];

const workDir = mkdtempSync(join(tmpdir(), 'ibex3-test262-core-'));
let passed = 0;
let failed = 0;
let pending = 0;
const failures = [];
const pendingList = [];

try {
  for (const c of CASES) {
    if (c.pending && !INCLUDE_PENDING) {
      pending++;
      pendingList.push({ name: c.name, reason: c.pending });
      continue;
    }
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
        const cArgs = ['--aot', srcPath, '-o', binPath];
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

const mode = AOT_MODE ? 'AOT' : 'interpreter';
console.log(`\nTest262-core (${mode}): ${passed}/${passed + failed} active passed, ${failed} failed, ${pending} pending (total ${CASES.length} cases).`);
if (pendingList.length > 0) {
  console.log('Pending cases:');
  for (const p of pendingList) console.log(`  PENDING ${p.name}: ${p.reason}`);
}
if (failed > 0) process.exit(1);
