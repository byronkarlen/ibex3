//! Unit and end-to-end tests for `Error.prototype.stack`, `Error.captureStackTrace`,
//! runtime errors (TypeError, ReferenceError, RangeError / stack overflow, SyntaxError),
//! and AOT-compiled native binary stack traces.

use ibex_aot::{CompileAotOptions, EmitOptions, compile_aot_binary, compile_aot_binary_with_emit};
use ibex_compile::{CompileOptions, compile_file, compile_source};
use ibex_vm::{Vm, VmConfig};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex, OnceLock};

fn compile_named(filename: &str, src: &str) -> Vec<u8> {
    compile_source(
        src,
        &CompileOptions {
            is_typescript: false,
            filename: filename.to_owned(),
            ..Default::default()
        },
    )
    .expect("JS compilation failed")
}

fn run_capture(ibc: &[u8]) -> String {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let buf = Arc::new(Mutex::new(String::new()));
    let buf2 = buf.clone();
    vm.print_sink = Some(Box::new(move |s| {
        let mut g = buf2.lock().unwrap();
        g.push_str(s);
        g.push('\n');
    }));
    vm.run_module(ibc.to_vec()).expect("VM run failed");
    buf.lock().unwrap().trim_end().to_owned()
}

fn ensure_aot_rt_lib() -> PathBuf {
    static RT_LIB: OnceLock<PathBuf> = OnceLock::new();
    RT_LIB
        .get_or_init(|| {
            if let Ok(p) = std::env::var("IBEX_AOT_RT_LIB") {
                let pb = PathBuf::from(p);
                if pb.is_file() {
                    return pb;
                }
            }
            let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
            let root = manifest_dir.parent().unwrap().parent().unwrap();
            let status = Command::new("cargo")
                .args(["build", "-p", "ibex-aot-rt"])
                .current_dir(root)
                .status()
                .expect("failed to build ibex-aot-rt");
            assert!(status.success(), "cargo build -p ibex-aot-rt failed");
            let dbg = root.join("target/debug/libibex_aot_rt.a");
            assert!(dbg.is_file(), "missing {}", dbg.display());
            dbg
        })
        .clone()
}

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let id = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "ibex-err-stack-{}-{tag}-{id}",
            std::process::id()
        ));
        std::fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn nested_error_stack_has_exact_names_and_file_line_col() {
    let src = "\
// line 1
function inner() {
  // line 3
  throw new Error(\"boom\");
}
function outer() {
  inner();
}
try {
  outer();
} catch (e) {
  console.log(e.stack);
}
";
    let ibc = compile_named("test.js", src);
    let stack = run_capture(&ibc);
    let expected = [
        "Error: boom",
        "    at inner (test.js:4:9)",
        "    at outer (test.js:7:3)",
        "    at <module> (test.js:10:3)",
    ]
    .join("\n");
    assert_eq!(stack, expected);
}

#[test]
fn runtime_type_reference_range_syntax_errors_have_accurate_stacks() {
    // 1. Runtime TypeError (calling a non-function)
    let src_type = "\
function boomType(x) {
  return x();
}
function runType() {
  return boomType(42);
}
try {
  runType();
} catch (e) {
  console.log(e.name + \"|\" + e.stack);
}
";
    let out_type = run_capture(&compile_named("type.js", src_type));
    assert!(out_type.starts_with("TypeError|TypeError:"), "got:\n{out_type}");
    assert!(out_type.contains("    at boomType (type.js:2:10)"), "got:\n{out_type}");
    assert!(out_type.contains("    at runType (type.js:5:10)"), "got:\n{out_type}");
    assert!(out_type.contains("    at <module> (type.js:8:3)"), "got:\n{out_type}");

    // 2. Runtime ReferenceError (uninitialized derived class `this`)
    let src_ref = "\
class Base {}
class Sub extends Base {
  constructor() {
    const x = this;
    super();
  }
}
function makeSub() {
  return new Sub();
}
try {
  makeSub();
} catch (e) {
  console.log(e.name + \"|\" + e.stack);
}
";
    let out_ref = run_capture(&compile_named("ref.js", src_ref));
    assert!(
        out_ref.starts_with("ReferenceError|ReferenceError:"),
        "got:\n{out_ref}"
    );
    assert!(out_ref.contains("at makeSub (ref.js:"), "got:\n{out_ref}");
    assert!(out_ref.contains("at <module> (ref.js:"), "got:\n{out_ref}");

    // 3. Runtime RangeError via interpreter stack overflow
    let src_range = "\
function recurse(n) {
  return recurse(n + 1) + 1;
}
function startOverflow() {
  return recurse(0);
}
try {
  startOverflow();
} catch (e) {
  console.log(e.name + \"|\" + e.message + \"|\" + e.stack);
}
";
    let out_range = run_capture(&compile_named("overflow.js", src_range));
    assert!(
        out_range.starts_with("RangeError|Maximum call stack size exceeded|RangeError:"),
        "got:\n{out_range}"
    );
    assert!(
        out_range.contains("    at recurse (overflow.js:2:10)"),
        "got:\n{out_range}"
    );

    // 4. Runtime SyntaxError via JSON.parse
    let src_syn = "\
function parseBad() {
  return JSON.parse(\"{bad\");
}
try {
  parseBad();
} catch (e) {
  console.log(e.name + \"|\" + e.stack);
}
";
    let out_syn = run_capture(&compile_named("syn.js", src_syn));
    assert!(
        out_syn.starts_with("SyntaxError|SyntaxError:"),
        "got:\n{out_syn}"
    );
    assert!(
        out_syn.contains("    at parseBad (syn.js:2:10)"),
        "got:\n{out_syn}"
    );
    assert!(
        out_syn.contains("    at <module> (syn.js:5:3)"),
        "got:\n{out_syn}"
    );
}

#[test]
fn error_capture_stack_trace_reentrant_calls_and_prototype() {
    let src = "\
function helper(obj) {
  Error.captureStackTrace(obj, helper);
}
function caller() {
  const o = { name: \"CustomErr\", message: \"bad input\" };
  helper(o);
  return o.stack;
}
function viaArrayMap() {
  return [1].map(function mapped() {
    return new Error(\"from-map\").stack;
  })[0];
}
console.log(typeof Error.prototype.stack);
console.log(new Error(\"hi\").toString());
console.log(new Error().toString());
console.log(\"---CAP---\");
console.log(caller());
console.log(\"---MAP---\");
console.log(viaArrayMap());
";
    let out = run_capture(&compile_named("cap.js", src));
    assert!(out.starts_with("string\nError: hi\nError\n---CAP---\n"), "got:\n{out}");
    let cap_section = out.split("---CAP---\n").nth(1).unwrap().split("\n---MAP---").next().unwrap();
    assert!(cap_section.starts_with("CustomErr: bad input\n"), "got:\n{cap_section}");
    assert!(!cap_section.contains("at helper "), "helper should be omitted: {cap_section}");
    assert!(cap_section.contains("    at caller (cap.js:6:3)"), "got:\n{cap_section}");
    assert!(cap_section.contains("    at <module> (cap.js:18:13)"), "got:\n{cap_section}");

    let map_section = out.split("---MAP---\n").nth(1).unwrap();
    assert!(map_section.contains("    at mapped (cap.js:11:12)"), "got:\n{map_section}");
    assert!(map_section.contains("    at viaArrayMap (cap.js:10:10)"), "got:\n{map_section}");
    assert!(map_section.contains("    at <module> (cap.js:20:13)"), "got:\n{map_section}");
}

#[test]
fn aot_binaries_produce_exact_error_stacks_including_overflow() {
    let rt = ensure_aot_rt_lib();
    let dir = TempDir::new("aot");

    let src = "\
function inner() {
  throw new Error(\"aot-boom\");
}
function outer() {
  inner();
}
function rec(n) {
  return rec(n + 1) + 1;
}
function boomType(v) {
  return v();
}
try {
  outer();
} catch (e) {
  console.log(e.stack);
}
console.log(\"===TYPE===\");
try {
  boomType(42);
} catch (e) {
  console.log(e.stack);
}
console.log(\"===OVERFLOW===\");
try {
  rec(0);
} catch (e) {
  console.log(e.name + \"|\" + e.stack.split(\"\\n\").slice(0, 3).join(\"|\"));
}
";
    let ibc = compile_named("aot_test.js", src);
    let interp_out = run_capture(&ibc);

    let view = ibex_bc::verify_module_header(&ibc).unwrap();
    let nf = view.header.num_functions as usize;

    // Test both full AOT and mixed AOT/interpreted binaries!
    for (idx, mask) in [
        None,
        Some((0..nf).map(|i| i % 2 == 0).collect::<Vec<_>>()),
    ]
    .into_iter()
    .enumerate()
    {
        let bin = dir.path().join(format!("stack_aot_{idx}"));
        if mask.is_none() {
            compile_aot_binary(
                &ibc,
                &bin,
                &CompileAotOptions {
                    rt_lib_path: Some(rt.clone()),
                    ..Default::default()
                },
            )
            .unwrap();
        } else {
            compile_aot_binary_with_emit(
                &ibc,
                &bin,
                &CompileAotOptions {
                    rt_lib_path: Some(rt.clone()),
                    ..Default::default()
                },
                &EmitOptions {
                    compile_mask: mask,
                    ..Default::default()
                },
            )
            .unwrap();
        }
        let out = Command::new(&bin).output().unwrap();
        assert!(
            out.status.success(),
            "AOT binary {idx} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let aot_out = String::from_utf8_lossy(&out.stdout).trim_end().to_owned();
        assert_eq!(
            aot_out, interp_out,
            "AOT stack trace mismatch for mode {idx}\nAOT:\n{aot_out}\nINTERP:\n{interp_out}"
        );
        assert!(aot_out.contains("    at inner (aot_test.js:2:9)"));
        assert!(aot_out.contains("    at outer (aot_test.js:5:3)"));
        assert!(aot_out.contains("    at <module> (aot_test.js:14:3)"));
        assert!(aot_out.contains("    at boomType (aot_test.js:11:10)"));
        assert!(aot_out.contains("RangeError|RangeError: Maximum call stack size exceeded|    at rec (aot_test.js:8:10)"));
    }
}

fn compile_ts_named(filename: &str, src: &str) -> Vec<u8> {
    compile_source(
        src,
        &CompileOptions {
            is_typescript: true,
            filename: filename.to_owned(),
            ..Default::default()
        },
    )
    .expect("TS compilation failed")
}

#[test]
fn typescript_exact_original_file_line_col() {
    // Multi-line TS declarations, interfaces, generics, enums, `as`, `!`, `satisfies`,
    // and parameter properties — zero Codegen re-printing means original line:col are exact!
    let src = "\
interface Config {
  label: string;
  limit: number;
}

type Id = string | number;

enum Level {
  Low = 1,
  High = 2,
}

class Worker<T extends Config> {
  constructor(
    public readonly cfg: T,
    private tag: Id,
  ) {}

  check(level: Level): number {
    const label = (this.cfg.label as string)! satisfies string;
    if (level === Level.High && label.length > 0) {
      throw new Error(\"ts-boom:\" + this.tag);
    }
    return 0;
  }
}

function runWorker(): void {
  const w = new Worker<Config>({ label: \"ok\", limit: 3 }, \"w1\");
  w.check(Level.High);
}

try {
  runWorker();
} catch (e) {
  console.log((e as Error).stack);
}
";
    let ibc = compile_ts_named("app.ts", src);
    let stack = run_capture(&ibc);
    let expected = [
        "Error: ts-boom:w1",
        "    at check (app.ts:22:13)",
        "    at runWorker (app.ts:30:3)",
        "    at <module> (app.ts:34:3)",
    ]
    .join("\n");
    assert_eq!(stack, expected);
}

#[test]
fn async_await_generators_for_of_classes_private_exact_stacks() {
    // 1. async/await (before and after await)
    let src_async = "\
async function stepBefore() {
  throw new Error(\"async-before\");
}
async function stepAfter(v) {
  const x = await Promise.resolve(v);
  if (x > 0) {
    throw new Error(\"async-after:\" + x);
  }
}
stepBefore().catch((e) => console.log(\"BEFORE\\n\" + e.stack));
stepAfter(7).catch((e) => console.log(\"AFTER\\n\" + e.stack));
";
    let out_async = run_capture(&compile_named("async.js", src_async));
    assert!(
        out_async.contains("Error: async-before\n    at stepBefore (async.js:2:9)"),
        "got:\n{out_async}"
    );
    assert!(
        out_async.contains("Error: async-after:7\n    at stepAfter (async.js:7:11)"),
        "got:\n{out_async}"
    );

    // 2. Generators (before and after yield)
    let src_gen = "\
function* genFlow() {
  yield 1;
  throw new Error(\"gen-after-yield\");
}
function driveGen() {
  const g = genFlow();
  g.next();
  g.next();
}
try {
  driveGen();
} catch (e) {
  console.log(e.stack);
}
";
    let out_gen = run_capture(&compile_named("gen.js", src_gen));
    let expected_gen = [
        "Error: gen-after-yield",
        "    at genFlow (gen.js:3:9)",
        "    at driveGen (gen.js:8:3)",
        "    at <module> (gen.js:11:3)",
    ]
    .join("\n");
    assert_eq!(out_gen, expected_gen);

    // 3. Classes, derived constructors, #private fields/methods, and brand checks
    let src_class = "\
class Base {
  #secret = 10;
  #boom() {
    throw new Error(\"priv:\" + this.#secret);
  }
  trigger() {
    return this.#boom();
  }
  static probe(obj) {
    return obj.#secret;
  }
}
class Child extends Base {
  run() {
    return super.trigger();
  }
}
try {
  new Child().run();
} catch (e) {
  console.log(e.stack);
}
console.log(\"---BRAND---\");
try {
  Base.probe({});
} catch (e) {
  console.log(e.name + \"\\n\" + e.stack);
}
";
    let out_class = run_capture(&compile_named("cls.js", src_class));
    let priv_part = out_class.split("\n---BRAND---\n").next().unwrap();
    let expected_priv = [
        "Error: priv:10",
        "    at #boom (cls.js:4:11)",
        "    at trigger (cls.js:7:12)",
        "    at run (cls.js:15:12)",
        "    at <module> (cls.js:19:3)",
    ]
    .join("\n");
    assert_eq!(priv_part, expected_priv);
    let brand_part = out_class.split("\n---BRAND---\n").nth(1).unwrap();
    assert!(brand_part.starts_with("TypeError\nTypeError:"), "got:\n{brand_part}");
    assert!(
        brand_part.contains("    at probe (cls.js:10:12)"),
        "got:\n{brand_part}"
    );
    assert!(
        brand_part.contains("    at <module> (cls.js:25:3)"),
        "got:\n{brand_part}"
    );

    // 4. for..of loop body throw
    let src_for_of = "\
function scan(items) {
  for (const x of items) {
    if (x === 3) {
      throw new Error(\"bad-item:\" + x);
    }
  }
}
try {
  scan([1, 2, 3]);
} catch (e) {
  console.log(e.stack);
}
";
    let out_for_of = run_capture(&compile_named("iter.js", src_for_of));
    let expected_for_of = [
        "Error: bad-item:3",
        "    at scan (iter.js:4:13)",
        "    at <module> (iter.js:9:3)",
    ]
    .join("\n");
    assert_eq!(out_for_of, expected_for_of);
}

#[test]
fn multi_file_typescript_es_modules_exact_per_file_stacks() {
    let dir = TempDir::new("ts-modules");
    let types_path = dir.path().join("types.ts");
    let format_path = dir.path().join("format.ts");
    let store_path = dir.path().join("store.ts");
    let main_path = dir.path().join("main.ts");

    std::fs::write(
        &types_path,
        "\
export interface RecordItem {
  id: number;
  title: string;
}

export enum Severity {
  Warn = 1,
  Fatal = 2,
}
",
    )
    .unwrap();

    std::fs::write(
        &format_path,
        "\
import { Severity, type RecordItem } from './types.ts';

export function formatFailure(item: RecordItem, sev: Severity): string {
  if (sev === Severity.Fatal) {
    throw new Error('fatal:' + item.title);
  }
  return item.title;
}
",
    )
    .unwrap();

    std::fs::write(
        &store_path,
        "\
import { Severity, type RecordItem } from './types.ts';
import { formatFailure } from './format.ts';

export class Store<T extends RecordItem> {
  #items: T[] = [];

  add(item: T): void {
    this.#items.push(item);
  }

  inspectAll(): string {
    for (const item of this.#items) {
      formatFailure(item, Severity.Fatal);
    }
    return 'ok';
  }
}
",
    )
    .unwrap();

    std::fs::write(
        &main_path,
        "\
import { Store } from './store.ts';
import { type RecordItem } from './types.ts';

function runApp(): void {
  const s = new Store<RecordItem>();
  s.add({ id: 1, title: 'disk-full' });
  s.inspectAll();
}

try {
  runApp();
} catch (e) {
  console.log((e as Error).stack);
}
",
    )
    .unwrap();

    let main_file = main_path.canonicalize().unwrap();
    let ibc = compile_file(&main_file, &CompileOptions::default())
        .expect("multi-file TS compilation failed");
    let stack = run_capture(&ibc);

    let format_file = format_path.canonicalize().unwrap();
    let store_file = store_path.canonicalize().unwrap();

    let expected = [
        "Error: fatal:disk-full".to_string(),
        format!("    at formatFailure ({}:5:11)", format_file.display()),
        format!("    at inspectAll ({}:13:7)", store_file.display()),
        format!("    at runApp ({}:7:3)", main_file.display()),
        format!("    at <module> ({}:11:3)", main_file.display()),
    ]
    .join("\n");
    assert_eq!(stack, expected);
}

#[test]
fn private_fields_and_methods_are_non_reflectable() {
    let src = "\
class Base {
  #x = 1;
  #y = 2;
  static #s = 99;
  pub = 10;
  #inc() {
    this.#x += 1;
    return this.#x;
  }
  get #sum() {
    return this.#x + this.#y;
  }
  read() {
    return this.#inc() + this.#sum + Base.#staticRead();
  }
  static #staticRead() {
    return Base.#s;
  }
}
class Sub extends Base {
  #z = 3;
  subPub = 20;
  readSub() {
    return this.read() + this.#z;
  }
}
const b = new Base();
const s = new Sub();
console.log('val=' + s.readSub());
console.log('b.keys=' + JSON.stringify(Object.keys(b)));
console.log('b.names=' + JSON.stringify(Object.getOwnPropertyNames(b)));
console.log('b.syms=' + Object.getOwnPropertySymbols(b).length);
console.log('b.reflect=' + JSON.stringify(Reflect.ownKeys(b)));
console.log('s.keys=' + JSON.stringify(Object.keys(s)));
console.log('s.names=' + JSON.stringify(Object.getOwnPropertyNames(s)));
console.log('s.syms=' + Object.getOwnPropertySymbols(s).length);
console.log('s.reflect=' + JSON.stringify(Reflect.ownKeys(s)));
const baseCtorKeys = Reflect.ownKeys(Base).filter(
  (k) => typeof k === 'symbol' || String(k).indexOf('priv') !== -1 || String(k).indexOf('#') !== -1
);
console.log('Base.ctorLeak=' + baseCtorKeys.length);
const subCtorKeys = Reflect.ownKeys(Sub).filter(
  (k) => typeof k === 'symbol' || String(k).indexOf('priv') !== -1 || String(k).indexOf('#') !== -1
);
console.log('Sub.ctorLeak=' + subCtorKeys.length);
const protoKeys = Reflect.ownKeys(Base.prototype).filter(
  (k) => typeof k === 'symbol' || String(k).indexOf('priv') !== -1 || String(k).indexOf('#') !== -1
);
console.log('Base.protoLeak=' + protoKeys.length);
";
    let out = run_capture(&compile_named("priv.js", src));
    let expected = [
        "val=108",
        "b.keys=[\"pub\"]",
        "b.names=[\"pub\"]",
        "b.syms=0",
        "b.reflect=[\"pub\"]",
        "s.keys=[\"pub\",\"subPub\"]",
        "s.names=[\"pub\",\"subPub\"]",
        "s.syms=0",
        "s.reflect=[\"pub\",\"subPub\"]",
        "Base.ctorLeak=0",
        "Sub.ctorLeak=0",
        "Base.protoLeak=0",
    ]
    .join("\n");
    assert_eq!(out, expected);
}
