//! Unit and end-to-end tests for `Error.prototype.stack`, `Error.captureStackTrace`,
//! runtime errors (TypeError, ReferenceError, RangeError / stack overflow, SyntaxError),
//! and AOT-compiled native binary stack traces.

use ibex_aot::{CompileAotOptions, EmitOptions, compile_aot_binary, compile_aot_binary_with_emit};
use ibex_compile::{CompileOptions, compile_source};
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
