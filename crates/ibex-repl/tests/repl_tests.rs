//! Comprehensive unit & integration tests for `ibex-repl`.

use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use ibex_repl::{EvalOutcome, History, Repl, ReplConfig, SyntaxMode, complete, is_incomplete};

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn make_temp_dir(label: &str) -> PathBuf {
    let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "ibex3-repl-test-{label}-{}-{id}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn new_repl(cwd: PathBuf, mode: SyntaxMode) -> Repl {
    Repl::new(ReplConfig {
        mode,
        cwd,
        color: false,
        ..ReplConfig::default()
    })
    .unwrap()
}

fn eval_str(repl: &mut Repl, src: &str) -> String {
    match repl.eval(src) {
        EvalOutcome::Value { formatted, .. } => formatted,
        other => panic!("expected Value for {src:?}, got {other:?}"),
    }
}

#[test]
fn basic_js_ts_and_object_literal_completion() {
    let dir = make_temp_dir("basic");
    let mut repl = new_repl(dir.clone(), SyntaxMode::TypeScript);

    assert_eq!(eval_str(&mut repl, "1 + 2 * 3"), "7");
    assert_eq!(eval_str(&mut repl, "_ * 10"), "70");
    assert_eq!(eval_str(&mut repl, "{ a: 1, b: 'hi' }"), "{ a: 1, b: 'hi' }");
    assert_eq!(eval_str(&mut repl, "{ a: 42 }"), "{ a: 42 }");
    assert_eq!(eval_str(&mut repl, "{ let t = 5; t + 1 }"), "6");
    assert_eq!(eval_str(&mut repl, "if (true) { 99 } else { 0 }"), "99");

    // TypeScript syntax: annotations, interfaces, type aliases, `as`, enums
    assert_eq!(
        eval_str(
            &mut repl,
            "interface Point { x: number; y: number }\nconst p: Point = { x: 3, y: 4 };\np.x + p.y"
        ),
        "7"
    );
    assert_eq!(eval_str(&mut repl, "p.x"), "3");
    assert_eq!(
        eval_str(
            &mut repl,
            "enum Color { Red = 1, Green = 2, Blue = 3 }\nColor.Green"
        ),
        "2"
    );
    assert_eq!(eval_str(&mut repl, "Color.Blue"), "3");

    // JavaScript mode rejects TypeScript annotations
    repl.config.mode = SyntaxMode::JavaScript;
    match repl.eval("const typed: number = 1") {
        EvalOutcome::Error(msg) => assert!(msg.contains("SyntaxError"), "got: {msg}"),
        other => panic!("expected SyntaxError in JS mode, got {other:?}"),
    }
    assert_eq!(eval_str(&mut repl, "const plain = 123; plain"), "123");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn persistent_bindings_closures_and_eval() {
    let dir = make_temp_dir("persist");
    let mut repl = new_repl(dir.clone(), SyntaxMode::TypeScript);

    assert_eq!(eval_str(&mut repl, "let count = 1"), "undefined");
    assert_eq!(eval_str(&mut repl, "const getCount = () => count"), "undefined");
    assert_eq!(eval_str(&mut repl, "getCount()"), "1");
    assert_eq!(eval_str(&mut repl, "count = 42"), "42");
    assert_eq!(eval_str(&mut repl, "getCount()"), "42");

    // Redeclaration works cleanly across turns
    assert_eq!(eval_str(&mut repl, "let count = 100"), "undefined");
    assert_eq!(eval_str(&mut repl, "getCount()"), "100");

    // Destructuring persistence
    assert_eq!(
        eval_str(
            &mut repl,
            "const { a, b: [c, ...rest] } = { a: 1, b: [2, 3, 4] }"
        ),
        "undefined"
    );
    assert_eq!(eval_str(&mut repl, "[a, c, rest.length]"), "[ 1, 2, 2 ]");

    // Function & class persistence
    assert_eq!(
        eval_str(&mut repl, "function add(x: number, y: number): number { return x + y; }"),
        "undefined"
    );
    assert_eq!(eval_str(&mut repl, "add(20, 22)"), "42");
    assert_eq!(
        eval_str(&mut repl, "class Box { value: number; constructor(v: number) { this.value = v; } }"),
        "undefined"
    );
    assert_eq!(eval_str(&mut repl, "new Box(9)"), "Box { value: 9 }");

    // `eval()` inside REPL returns completion value
    assert_eq!(eval_str(&mut repl, "eval('10 + 32')"), "42");

    // Internal REPL helpers stay non-enumerable
    assert_eq!(
        eval_str(&mut repl, "Object.keys(globalThis).some(k => k.startsWith('__ibex_repl_'))"),
        "false"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn top_level_await_promises_and_timers() {
    let dir = make_temp_dir("tla");
    let mut repl = new_repl(dir.clone(), SyntaxMode::TypeScript);

    // Sync Promise expression is NOT auto-awaited
    assert_eq!(eval_str(&mut repl, "Promise.resolve(42)"), "Promise { 42 }");

    // Top-level await unwraps fulfilled value
    assert_eq!(eval_str(&mut repl, "await Promise.resolve(42)"), "42");
    assert_eq!(eval_str(&mut repl, "_"), "42");

    // Top-level await with persistent binding & destructuring
    assert_eq!(
        eval_str(
            &mut repl,
            "const [x, y] = await Promise.all([Promise.resolve(10), Promise.resolve(32)])"
        ),
        "undefined"
    );
    assert_eq!(eval_str(&mut repl, "x + y"), "42");

    // Top-level await with setTimeout timer loop
    assert_eq!(
        eval_str(
            &mut repl,
            "await new Promise(resolve => setTimeout(() => resolve('tick'), 15))"
        ),
        "'tick'"
    );

    // Top-level `for await`
    assert_eq!(
        eval_str(
            &mut repl,
            "async function* nums() { yield 1; yield 2; yield 3; }\nlet total = 0;\nfor await (const n of nums()) { total += n; }\ntotal"
        ),
        "6"
    );

    // Rejected top-level await reports error and sets `_error`
    match repl.eval("await Promise.reject(new Error('tla-boom'))") {
        EvalOutcome::Error(msg) => assert!(msg.contains("tla-boom"), "got: {msg}"),
        other => panic!("expected rejection Error, got {other:?}"),
    }
    assert_eq!(eval_str(&mut repl, "_error.message"), "'tla-boom'");

    // Unresolvable promise does not hang when no timers exist
    match repl.eval("await new Promise(() => {})") {
        EvalOutcome::PendingPromise => {}
        other => panic!("expected PendingPromise, got {other:?}"),
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn imports_live_bindings_caching_ts_json_cjs_node_modules_and_dynamic() {
    let dir = make_temp_dir("imports");

    // Transitive TS module (`math.ts` imports `ops.js` -> remapped to `ops.ts`)
    fs::write(
        dir.join("ops.ts"),
        "export function double(n: number): number { return n * 2; }\n",
    )
    .unwrap();
    fs::write(
        dir.join("math.ts"),
        "import { double } from './ops.js';\n\
         export function add(a: number, b: number): number { return a + b; }\n\
         export function addDouble(a: number, b: number): number { return double(add(a, b)); }\n\
         export default 3.14;\n",
    )
    .unwrap();

    // Live-binding stateful counter module
    fs::write(
        dir.join("counter.ts"),
        "export let count = 0;\nexport function inc() { count += 1; return count; }\n",
    )
    .unwrap();

    // Async TLA module
    fs::write(
        dir.join("async_mod.ts"),
        "export const resolved = await Promise.resolve(123);\n",
    )
    .unwrap();

    // JSON & CJS modules
    fs::write(dir.join("cfg.json"), r#"{"name":"ibex3","port":8080}"#).unwrap();
    fs::write(
        dir.join("legacy.cjs"),
        "module.exports = { answer: 42, greet(who) { return 'hi ' + who; } };\n",
    )
    .unwrap();

    // node_modules package with package.json exports
    let pkg_dir = dir.join("node_modules").join("demo-pkg");
    fs::create_dir_all(pkg_dir.join("dist")).unwrap();
    fs::write(
        pkg_dir.join("package.json"),
        r#"{"name":"demo-pkg","type":"module","exports":{".":{"import":"./dist/index.js"}}}"#,
    )
    .unwrap();
    fs::write(
        pkg_dir.join("dist").join("index.js"),
        "export const pkgVersion = '1.2.3';\n",
    )
    .unwrap();

    let mut repl = new_repl(dir.clone(), SyntaxMode::TypeScript);

    // Type-only import is a clean no-op
    assert_eq!(
        eval_str(&mut repl, "import type { Missing } from './nonexistent.ts'"),
        "undefined"
    );

    // Static default + named + aliased import from TS with transitive `.js` -> `.ts`
    assert_eq!(
        eval_str(&mut repl, "import pi, { add, addDouble as ad } from './math.ts'"),
        "undefined"
    );
    assert_eq!(eval_str(&mut repl, "pi"), "3.14");
    assert_eq!(eval_str(&mut repl, "add(2, 3)"), "5");
    assert_eq!(eval_str(&mut repl, "ad(2, 3)"), "10");

    // Namespace import
    assert_eq!(eval_str(&mut repl, "import * as mathNs from './math.ts'"), "undefined");
    assert_eq!(eval_str(&mut repl, "mathNs.add(4, 5)"), "9");

    // Live binding + singleton cache across turns
    assert_eq!(eval_str(&mut repl, "import { count, inc } from './counter.ts'"), "undefined");
    assert_eq!(eval_str(&mut repl, "count"), "0");
    assert_eq!(eval_str(&mut repl, "inc()"), "1");
    assert_eq!(eval_str(&mut repl, "count"), "1");
    assert_eq!(eval_str(&mut repl, "import { count as c2 } from './counter.ts'"), "undefined");
    assert_eq!(eval_str(&mut repl, "c2"), "1");

    // Overwriting an imported getter binding with a local `let` works cleanly
    assert_eq!(eval_str(&mut repl, "let c2 = 999; c2"), "999");

    // Top-level await inside imported module
    assert_eq!(eval_str(&mut repl, "import { resolved } from './async_mod.ts'"), "undefined");
    assert_eq!(eval_str(&mut repl, "resolved"), "123");

    // JSON & CJS imports
    assert_eq!(eval_str(&mut repl, "import cfg from './cfg.json'; cfg.port"), "8080");
    assert_eq!(
        eval_str(&mut repl, "import legacy from './legacy.cjs'; legacy.greet('repl')"),
        "'hi repl'"
    );

    // node_modules package import
    assert_eq!(
        eval_str(&mut repl, "import { pkgVersion } from 'demo-pkg'; pkgVersion"),
        "'1.2.3'"
    );

    // Dynamic import (literal and runtime variable!)
    assert_eq!(eval_str(&mut repl, "(await import('./math.ts')).add(7, 8)"), "15");
    assert_eq!(
        eval_str(&mut repl, "const p = './math.ts'; (await import(p)).addDouble(3, 4)"),
        "14"
    );

    // Cache reload picks up edits on disk
    fs::write(
        dir.join("counter.ts"),
        "export let count = 500;\nexport function inc() { count += 1; return count; }\n",
    )
    .unwrap();
    assert_eq!(repl.clear_module_cache(Some("./counter.ts")).unwrap(), 1);
    assert_eq!(eval_str(&mut repl, "import { count } from './counter.ts'; count"), "500");

    // Missing named export produces SyntaxError
    match repl.eval("import { doesNotExist } from './math.ts'") {
        EvalOutcome::Error(msg) => assert!(msg.contains("doesNotExist"), "got: {msg}"),
        other => panic!("expected missing export error, got {other:?}"),
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn multiline_incompleteness_detection() {
    let ts = SyntaxMode::TypeScript;
    // Incomplete snippets
    assert!(is_incomplete("function foo(x: number) {", ts));
    assert!(is_incomplete("const a = [1, 2,", ts));
    assert!(is_incomplete("const s = `hello", ts));
    assert!(is_incomplete("const s = `hello ${1 +", ts));
    assert!(is_incomplete("/* open comment", ts));
    assert!(is_incomplete("const x =", ts));
    assert!(is_incomplete("if (true) {", ts));
    assert!(is_incomplete("(1 + 2", ts));

    // Complete snippets
    assert!(!is_incomplete("", ts));
    assert!(!is_incomplete("1 + 2", ts));
    assert!(!is_incomplete("{ a: 1, b: 2 }", ts));
    assert!(!is_incomplete("function foo(x: number) { return x; }", ts));
    assert!(!is_incomplete("const s = `hello ${1 + 2}`", ts));
    assert!(!is_incomplete("const a = [1, 2];", ts));
    // Real mid-line syntax error should NOT hang waiting for more lines
    assert!(!is_incomplete("const = 1;", ts));
}

#[test]
fn tab_completion_globals_properties_paths_and_commands() {
    let dir = make_temp_dir("complete");
    fs::write(dir.join("alpha.ts"), "export const a = 1;\n").unwrap();
    fs::write(dir.join("almanac.js"), "export const b = 2;\n").unwrap();
    fs::create_dir_all(dir.join("sub")).unwrap();

    let mut repl = new_repl(dir.clone(), SyntaxMode::TypeScript);
    assert_eq!(
        eval_str(
            &mut repl,
            "let getterRan = false;\n\
             const myObj = { nested: { value: 1, variant: 2 }, get trap() { getterRan = true; return 0; } };\n\
             const greeting = 'hello';"
        ),
        "undefined"
    );

    // Dot command completion
    let c = complete(&repl, ".he", 3);
    assert_eq!(c.candidates, vec![".help"]);
    let c = complete(&repl, ".mode t", 7);
    assert_eq!(c.candidates, vec!["ts", "tsx"]);

    // Global & user binding completion
    let c = complete(&repl, "myO", 3);
    assert!(c.candidates.contains(&"myObj".to_string()));
    let c = complete(&repl, "Mat", 3);
    assert!(c.candidates.contains(&"Math".to_string()));

    // Nested property completion + prototype methods
    let c = complete(&repl, "myObj.nested.va", 15);
    assert_eq!(c.candidates, vec!["value", "valueOf", "variant"]);
    assert_eq!(c.common_prefix(), "va");

    let c = complete(&repl, "Math.sq", 7);
    assert!(c.candidates.contains(&"sqrt".to_string()));

    // Primitive prototype completion
    let c = complete(&repl, "greeting.toUpper", 16);
    assert_eq!(c.candidates, vec!["toUpperCase"]);

    // Tab completion MUST NOT invoke getters!
    let _ = complete(&repl, "myObj.trap.", 11);
    assert_eq!(eval_str(&mut repl, "getterRan"), "false");

    // Import path completion
    let line = "import { a } from \"./al";
    let c = complete(&repl, line, line.len());
    assert_eq!(c.candidates, vec!["./almanac.js", "./alpha.ts"]);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn history_persistence_multiline_and_search() {
    let dir = make_temp_dir("history");
    let hist_path = dir.join("hist.txt");

    {
        let mut h = History::load(Some(hist_path.clone()));
        h.push("const a = 1");
        h.push("const a = 1"); // consecutive duplicate ignored
        h.push("function f() {\n  return 42;\n}");
        h.push("f()");
        assert_eq!(h.entries().len(), 3);
    }

    let reloaded = History::load(Some(hist_path));
    assert_eq!(reloaded.entries().len(), 3);
    assert_eq!(reloaded.entries()[1], "function f() {\n  return 42;\n}");
    let found = reloaded.search_backward("return", None);
    assert_eq!(found, Some((1, "function f() {\n  return 42;\n}")));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn formatter_handles_cycles_collections_and_special_types() {
    let dir = make_temp_dir("format");
    let mut repl = new_repl(dir.clone(), SyntaxMode::TypeScript);

    assert_eq!(eval_str(&mut repl, "const cyc: any = { a: 1 }; cyc.self = cyc; cyc"), "{ a: 1, self: [Circular] }");
    assert_eq!(eval_str(&mut repl, "const arr: any[] = [1]; arr.push(arr); arr"), "[ 1, [Circular] ]");
    assert_eq!(eval_str(&mut repl, "new Map([['k', 1]])"), "Map(1) { 'k' => 1 }");
    assert_eq!(eval_str(&mut repl, "new Set([1, 2])"), "Set(2) { 1, 2 }");
    assert_eq!(eval_str(&mut repl, "/abc/gi"), "/abc/gi");
    assert_eq!(eval_str(&mut repl, "new Uint8Array([1, 2, 3])"), "Uint8Array(3) [ 1, 2, 3 ]");
    assert_eq!(eval_str(&mut repl, "42n"), "42n");
    assert_eq!(eval_str(&mut repl, "-0"), "-0");
    assert_eq!(eval_str(&mut repl, "({ get x() { return 1; } })"), "{ x: [Getter] }");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_binary_piped_session_and_eval_flag() {
    let dir = make_temp_dir("cli");
    fs::write(
        dir.join("helper.ts"),
        "export const triple = (x: number): number => x * 3;\n",
    )
    .unwrap();

    let bin = env!("CARGO_BIN_EXE_ibex3-repl");

    // 1. `-e` one-shot with TypeScript & top-level await
    let out = Command::new(bin)
        .current_dir(&dir)
        .args(["--no-color", "--no-history", "-e", "const n: number = await Promise.resolve(14); n * 3"])
        .output()
        .unwrap();
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "42");

    // 2. Piped multi-line interactive session with import, TLA, dot-commands
    let mut child = Command::new(bin)
        .current_dir(&dir)
        .args(["--no-color", "--no-history"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();

    {
        let stdin = child.stdin.as_mut().unwrap();
        writeln!(stdin, "import {{ triple }} from './helper.ts'").unwrap();
        writeln!(stdin, "function compute(x: number): number {{").unwrap();
        writeln!(stdin, "  return triple(x) + 1;").unwrap();
        writeln!(stdin, "}}").unwrap();
        writeln!(stdin, "await Promise.resolve(compute(10))").unwrap();
        writeln!(stdin, ".imports").unwrap();
        writeln!(stdin, ".exit").unwrap();
    }

    let out = child.wait_with_output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "stderr: {stderr}\nstdout: {stdout}");
    assert!(stdout.contains("31"), "expected 31 in stdout:\n{stdout}");
    assert!(stdout.contains("helper.ts"), "expected helper.ts in .imports:\n{stdout}");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn pass4_security_history_permissions_json_depth_and_uncatchable_eval_fuel() {
    let dir = make_temp_dir("pass4_sec");

    // 1. Persistent history file created with 0o600 permissions on Unix.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let hist_path = dir.join("secret_history");
        let mut hist = ibex_repl::line_editor::History::load(Some(hist_path.clone()));
        hist.push("const apiKey = 'sk-secret';");
        let mode = fs::metadata(&hist_path).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600, "history file must be 0o600, got {mode:o}");
    }

    // 2. Deeply nested malicious package.json must fail cleanly without stack overflow.
    let bad_pkg = dir.join("node_modules").join("evil-pkg");
    fs::create_dir_all(&bad_pkg).unwrap();
    let deep_json = format!("{}{}", "[".repeat(400), "]".repeat(400));
    fs::write(bad_pkg.join("package.json"), deep_json).unwrap();
    let resolver = ibex_repl::module_loader::FsModuleResolver::new(dir.clone());
    assert!(
        resolver
            .resolve_path("evil-pkg", None, ibex_compile::ImportKind::Esm)
            .is_err()
    );
    // Path traversal inside bare node_modules package name is rejected cleanly.
    assert!(
        resolver
            .resolve_path("@scope/../../etc", None, ibex_compile::ImportKind::Esm)
            .is_err()
    );

    // 3. `eval("while(true){}")` exhausting fuel inside `try/catch` MUST NOT be caught!
    let mut repl = Repl::new(ReplConfig {
        cwd: dir.clone(),
        fuel_budget: 10_000,
        color: false,
        ..ReplConfig::default()
    })
    .unwrap();
    match repl.eval("let caught = false; try { eval('while(true){}'); } catch (e) { caught = true; } caught") {
        EvalOutcome::Error(msg) => {
            assert!(
                msg.contains("fuel") || msg.contains("budget") || msg.contains("Budget"),
                "expected fuel/budget error, got: {msg}"
            );
        }
        other => panic!("expected uncatchable budget error from eval(), got {other:?}"),
    }

    let _ = fs::remove_dir_all(&dir);
}
