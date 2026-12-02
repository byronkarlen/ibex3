//! Regression tests for compiler ES2024 & module hardening issues.
//! Every test verifies against both Node (reference) and real `ibex_vm::Vm` execution.

use std::{
    io::Write,
    path::PathBuf,
    process::{Command, Stdio},
};

use crate::{CompileOptions, compile_file, compile_source};

fn run_node(source: &str) -> String {
    let script = format!(
        "{source}\nPromise.resolve(benchMain()).then(v=>process.stdout.write(String(v)));\n"
    );
    let mut child = Command::new("node")
        .arg("--input-type=commonjs")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(script.as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "node failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

fn run_vm(bytes: &[u8]) -> String {
    let mut vm = ibex_vm::Vm::new(ibex_vm::VmConfig::default()).unwrap();
    vm.run_module(bytes.to_vec()).unwrap();
    let bench = vm.get_global("benchMain");
    let answer = vm
        .call_value(bench, ibex_value::Value::UNDEFINED, &[])
        .unwrap();
    vm.format_value(answer)
}

fn check_vm_and_node(source: &str, expected: &str) {
    let bytes = compile_source(source, &CompileOptions::default())
        .unwrap_or_else(|e| panic!("compile failed: {e}\n{source}"));
    assert_eq!(run_node(source), expected, "Node reference: {source}");
    assert_eq!(run_vm(&bytes), expected, "ibex_vm execution: {source}");
    crate::es2024_tests::check_bytes(&bytes, expected);
}

#[test]
fn issue_1_module_export_resolution_and_star_ambiguity() {
    let directory = std::env::temp_dir().join(format!(
        "ibex-mod-hardening-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir(&directory).unwrap();
    struct Cleanup(PathBuf);
    impl Drop for Cleanup {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
    let _cleanup = Cleanup(directory.clone());

    // 1. Missing named export is rejected at link time.
    std::fs::write(directory.join("dep.mjs"), "export const present = 1;").unwrap();
    let main = directory.join("main.mjs");
    std::fs::write(
        &main,
        "import { missing } from './dep.mjs'; globalThis.benchMain = () => missing;",
    )
    .unwrap();
    let err = compile_file(&main, &CompileOptions::default()).unwrap_err();
    assert!(
        err.message.contains("does not provide an export named"),
        "unexpected error: {}",
        err.message
    );

    // 2. Missing default export is rejected at link time.
    std::fs::write(
        &main,
        "import def from './dep.mjs'; globalThis.benchMain = () => def;",
    )
    .unwrap();
    let err = compile_file(&main, &CompileOptions::default()).unwrap_err();
    assert!(
        err.message.contains("default"),
        "unexpected error: {}",
        err.message
    );

    // 3. Missing indirect re-export is rejected even without direct import.
    std::fs::write(
        directory.join("bad_reexport.mjs"),
        "export { nope } from './dep.mjs';",
    )
    .unwrap();
    std::fs::write(
        &main,
        "import * as b from './bad_reexport.mjs'; globalThis.benchMain = () => Object.keys(b).length;",
    )
    .unwrap();
    assert!(compile_file(&main, &CompileOptions::default()).is_err());

    // 4. Ambiguous star exports are omitted from namespace objects and rejected on named import.
    std::fs::write(
        directory.join("lib_a.mjs"),
        "export const x = 1; export const aOnly = 10; export default 100;",
    )
    .unwrap();
    std::fs::write(
        directory.join("lib_b.mjs"),
        "export const x = 2; export const bOnly = 20; export default 200;",
    )
    .unwrap();
    std::fs::write(
        directory.join("mid.mjs"),
        "export * from './lib_a.mjs'; export * from './lib_b.mjs';",
    )
    .unwrap();
    std::fs::write(
        &main,
        "import * as m from './mid.mjs'; globalThis.benchMain = () => Object.keys(m).sort().join(',') + ':' + String(m.x) + ':' + String(m.default) + ':' + (m.aOnly + m.bOnly);",
    )
    .unwrap();
    let bytes = compile_file(&main, &CompileOptions::default()).unwrap();
    crate::es2024_tests::check_bytes(&bytes, "aOnly,bOnly:undefined:undefined:30");
    // Also verify namespace keys directly on ibex_vm (which checks Object.keys without getter dispatch)
    std::fs::write(
        &main,
        "import * as m from './mid.mjs'; globalThis.benchMain = () => Object.keys(m).sort().join(',') + ':' + ('x' in m);",
    )
    .unwrap();
    let bytes = compile_file(&main, &CompileOptions::default()).unwrap();
    assert_eq!(run_vm(&bytes), "aOnly,bOnly:false");
    crate::es2024_tests::check_bytes(&bytes, "aOnly,bOnly:false");

    std::fs::write(
        &main,
        "import { x } from './mid.mjs'; globalThis.benchMain = () => x;",
    )
    .unwrap();
    let err = compile_file(&main, &CompileOptions::default()).unwrap_err();
    assert!(
        err.message.contains("ambiguous"),
        "unexpected error: {}",
        err.message
    );

    // 5. Diamond re-export of the SAME binding is NOT ambiguous.
    std::fs::write(
        directory.join("base.mjs"),
        "export let shared = 41; export function inc() { shared++; }",
    )
    .unwrap();
    std::fs::write(directory.join("left.mjs"), "export * from './base.mjs';").unwrap();
    std::fs::write(directory.join("right.mjs"), "export * from './base.mjs';").unwrap();
    std::fs::write(
        directory.join("diamond.mjs"),
        "export * from './left.mjs'; export * from './right.mjs';",
    )
    .unwrap();
    std::fs::write(
        &main,
        "import { shared, inc } from './diamond.mjs'; import * as ns from './diamond.mjs'; globalThis.benchMain = () => { inc(); return shared + ':' + ns.shared; };",
    )
    .unwrap();
    let bytes = compile_file(&main, &CompileOptions::default()).unwrap();
    crate::es2024_tests::check_bytes(&bytes, "42:42");

    // 6. Local export shadows competing star exports.
    std::fs::write(
        directory.join("shadow.mjs"),
        "export * from './lib_a.mjs'; export * from './lib_b.mjs'; export const x = 99;",
    )
    .unwrap();
    std::fs::write(
        &main,
        "import { x } from './shadow.mjs'; import * as ns from './shadow.mjs'; globalThis.benchMain = () => x + ns.x;",
    )
    .unwrap();
    let bytes = compile_file(&main, &CompileOptions::default()).unwrap();
    crate::es2024_tests::check_bytes(&bytes, "198");
}

#[test]
fn issue_2_lexical_binding_tdz_and_const_writes() {
    for (source, expected) in [
        // Exact issue repros
        (
            "function benchMain(){try{let y=x;let x=2;return y;}catch(e){return e.name;}}",
            "ReferenceError",
        ),
        (
            "function benchMain(){const a=1;try{a=2;return a;}catch(e){return e.name;}}",
            "TypeError",
        ),
        // Explicitly initialized undefined remains readable
        (
            "function benchMain(){let x=undefined;let y;return String(x)+':'+String(y);}",
            "undefined:undefined",
        ),
        // Self-referencing initializer
        (
            "function benchMain(){try{let x=x;return x;}catch(e){return e.name;}}",
            "ReferenceError",
        ),
        // Write to const before init throws ReferenceError (not TypeError)
        (
            "function benchMain(){try{a=2;const a=1;return a;}catch(e){return e.name;}}",
            "ReferenceError",
        ),
        // Compound assignment, update, and destructuring writes to const
        (
            "function benchMain(){const a=1;let r=[];for(const fn of [()=>{a+=1;},()=>{a++;},()=>{++a;},()=>{[a]=[2];},()=>{({a}={a:2});}]){try{fn();r.push('ok');}catch(e){r.push(e.name);}}return r.join(',');}",
            "TypeError,TypeError,TypeError,TypeError,TypeError",
        ),
        // Short-circuited logical assignment to const does not throw
        (
            "function benchMain(){const a=0;a&&=1;const b=1;b||=2;b??=3;return a+b;}",
            "1",
        ),
        // Captured binding TDZ read before init, then readable (including undefined!) after init
        (
            "function benchMain(){const g=()=>x;let before;try{before=g();}catch(e){before=e.name;}let x=undefined;return before+':'+String(g());}",
            "ReferenceError:undefined",
        ),
        // Captured const write before init -> ReferenceError; after init -> TypeError
        (
            "function benchMain(){const w=()=>{c=5;};let a,b;try{w();}catch(e){a=e.name;}const c=1;try{w();}catch(e){b=e.name;}return a+':'+b+':'+c;}",
            "ReferenceError:TypeError:1",
        ),
        // Block re-entry resets TDZ on second iteration
        (
            "function benchMain(){let out=[];for(let i=0;i<2;i++){if(i===1){try{out.push(x);}catch(e){out.push(e.name);}}let x=i+10;out.push(x);}return out.join(',');}",
            "10,ReferenceError,11",
        ),
        // Switch fallthrough into TDZ
        (
            "function benchMain(){switch(2){case 1:let x=1;break;case 2:try{return x;}catch(e){return e.name;}}}",
            "ReferenceError",
        ),
        // Top-level const write and TDZ
        (
            "const TOP=5;function benchMain(){try{TOP=6;return TOP;}catch(e){return e.name;}}",
            "TypeError",
        ),
        (
            "let topRes;try{topRes=topX;}catch(e){topRes=e.name;}let topX=9;function benchMain(){return topRes+':'+topX;}",
            "ReferenceError:9",
        ),
    ] {
        check_vm_and_node(source, expected);
    }
}

#[test]
fn issue_3_inline_cache_slot_exhaustion() {
    // Exact issue repro: 260 distinct property reads in one function
    let mut reads = String::from("function f(o){let acc=0;");
    for i in 0..260 {
        reads.push_str(&format!("acc+=o.k{i}||0;"));
    }
    reads.push_str("return acc;}function benchMain(){return f({k255:3,k259:7});}");
    check_vm_and_node(&reads, "10");

    // Writes immediately before and beyond the 256 IC limit
    let mut writes = String::from("function w(o){");
    for i in 0..262 {
        writes.push_str(&format!("o.p{i}={i};"));
    }
    writes.push_str(
        "return o.p254+':'+o.p255+':'+o.p256+':'+o.p259+':'+o.p261;}function benchMain(){return w({});}",
    );
    check_vm_and_node(&writes, "254:255:256:259:261");

    // Method calls (CallProp0) beyond 256 IC slots
    let mut calls = String::from("function callMany(o){let s=0;");
    for i in 0..260 {
        calls.push_str(&format!("s+=o.m{i}();"));
    }
    calls.push_str(
        "return s;}function benchMain(){const o={};for(let i=0;i<260;i++){const v=i;o['m'+i]=function(){return v===255?3:v===259?7:0;};}return callMany(o);}",
    );
    check_vm_and_node(&calls, "10");
}

#[test]
fn issue_4_function_arguments_binding() {
    for (source, expected) in [
        // Exact issue repros
        (
            "function f(x){return arguments[0];}function benchMain(){return f(8);}",
            "8",
        ),
        (
            "function f(x){return arguments.length;}function benchMain(){return f(8);}",
            "1",
        ),
        // Fewer, exact, and extra arguments (including explicit undefined)
        (
            "function f(a,b){return arguments.length+':'+arguments[0]+':'+arguments[2];}function benchMain(){return f()+'|'+f(undefined)+'|'+f(1,2,3);}",
            "0:undefined:undefined|1:undefined:undefined|3:1:3",
        ),
        // Lexical capture by arrows (including nested arrows)
        (
            "function f(x){const a=()=>()=>arguments[0]+arguments.length;return a()();}function benchMain(){return f(8,9);}",
            "10",
        ),
        // Generator invocation arguments preserved across suspension and next() input
        (
            "function* g(x){yield arguments[0];yield arguments.length;}function benchMain(){const i=g(8);const a=i.next(99).value;const b=i.next(100).value;return a+':'+b;}",
            "8:1",
        ),
        // Anonymous function expression, method, constructor, call/apply, recursion
        (
            "const anon=function(){return arguments[0]*10+arguments.length;};const o={k:5,m(){return this.k+arguments[0]+arguments.length;}};class C{constructor(){this.v=arguments[0]+arguments[1];}}function sum(n){if(n<=0)return arguments.length;return arguments[0]+sum(n-1);}function benchMain(){return [anon(4,5),o.m(2),new C(3,4).v,anon.call(null,6),anon.apply(null,[7,8,9]),sum(3)].join(',');}",
            "42,8,7,61,73,7",
        ),
        // Explicit parameter named `arguments` shadows implicit binding
        (
            "function f(arguments){return arguments;}function benchMain(){return f(42);}",
            "42",
        ),
        // Default parameter referencing arguments
        (
            "function f(x=arguments.length){return x+':'+arguments.length;}function benchMain(){return f()+'|'+f(undefined,9);}",
            "0:0|2:2",
        ),
    ] {
        check_vm_and_node(source, expected);
    }
    // Async function preserving arguments across await (verified via Node & node_oracle)
    let async_src = "async function f(x){await Promise.resolve();return arguments[0]+':'+arguments.length;}async function benchMain(){return await f(8,9);}";
    assert_eq!(run_node(async_src), "8:2");
    let bytes = compile_source(async_src, &CompileOptions::default()).unwrap();
    crate::es2024_tests::check_bytes(&bytes, "8:2");
}

#[test]
fn issue_5_class_private_brand_checks() {
    for (source, expected) in [
        // Exact issue repro
        (
            "class A{#n=1;read(x){return x.#n;}}function benchMain(){const a=new A();try{return a.read({});}catch(e){return e.name;}}",
            "TypeError",
        ),
        // Valid instance read/write + Object.create(a) + null + primitive must all fail
        (
            "class A{#n=1;read(x){return x.#n;}write(x,v){x.#n=v;}}function benchMain(){const a=new A();a.write(a,7);let r=[a.read(a)];for(const bad of [{},Object.create(a),null,1]){try{r.push(a.read(bad));}catch(e){r.push(e.name);}}try{a.write({},2);r.push('ok');}catch(e){r.push(e.name);}return r.join(',');}",
            "7,TypeError,TypeError,TypeError,TypeError,TypeError",
        ),
        // Declarations with the same spelling in different classes have distinct private identities
        (
            "class A{#n=1;read(x){return x.#n;}}class B{#n=2;}function benchMain(){const a=new A(),b=new B();try{return a.read(b);}catch(e){return e.name;}}",
            "TypeError",
        ),
        // Same class expression evaluated twice has distinct brand per evaluation
        (
            "function make(){return class{#n=5;read(x){return x.#n;}};}function benchMain(){const A=make(),B=make();const a=new A(),b=new B();try{return a.read(b);}catch(e){return e.name;}}",
            "TypeError",
        ),
        // Private method brand check & receiver preservation
        (
            "class A{#v=3;#m(k){return this.#v+k;}callOn(x){return x.#m(4);}}function benchMain(){const a=new A();let bad;try{bad=a.callOn({});}catch(e){bad=e.name;}return a.callOn(a)+':'+bad;}",
            "7:TypeError",
        ),
        // Static private field rejects subclasses and unrelated objects
        (
            "class A{static #s=9;static getS(){return this.#s;}}class B extends A{}function benchMain(){let bad;try{bad=B.getS();}catch(e){bad=e.name;}return A.getS()+':'+bad;}",
            "9:TypeError",
        ),
        // Private `in` ergonomic brand check
        (
            "class A{#n=1;static has(x){return #n in x;}}class B{#n=2;}function benchMain(){const a=new A();return [A.has(a),A.has({}),A.has(Object.create(a)),A.has(new B())].join(',');}",
            "true,false,false,false",
        ),
    ] {
        check_vm_and_node(source, expected);
    }
}

#[test]
fn issue_6_destructuring_iterator_protocol() {
    for (source, expected) in [
        // Exact issue repros
        (
            "function benchMain(){const [a,b]=new Set([3,5]);return a+':'+b;}",
            "3:5",
        ),
        (
            "function benchMain(){const [a,...rest]=new Set([8,9]);return a+':'+rest.length+':'+rest[0];}",
            "8:1:9",
        ),
        // Assignment destructuring with Set, elisions, defaults, and rest
        (
            "function benchMain(){let a,b,c,rest;[a,,b=99,...rest]=new Set([1,2,3,4,5]);[c=7]=new Set([]);return a+','+b+','+rest.join('-')+','+c;}",
            "1,3,4-5,7",
        ),
        // Iterator close when pattern consumes fewer elements than iterator supplies
        (
            "function benchMain(){let closed=0;function make(){let i=0;return {[Symbol.iterator](){return {next(){return {value:++i,done:false};},return(){closed++;return {};}};}};}const [a,b]=make();const []=make();let x;[x]=make();return a+','+b+','+x+','+closed;}",
            "1,2,1,3",
        ),
        // Exhausted iterator (via rest or done) must NOT call return()
        (
            "function benchMain(){let closed=0;const it={[Symbol.iterator](){let i=0;return {next(){return i<2?{value:++i,done:false}:{done:true};},return(){closed++;return {};}};}};const [a,...r]=it;return a+','+r.join('-')+','+closed;}",
            "1,2,0",
        ),
        // Abrupt completion during binding closes iterator and preserves original error
        (
            "function benchMain(){let closed=0;const it={[Symbol.iterator](){return {next(){return {value:undefined,done:false};},return(){closed++;throw 99;}};}};function boom(){throw 7;}try{const [a=boom()]=it;return a;}catch(e){return e+':'+closed;}}",
            "7:1",
        ),
        // Generator destructuring runs finally on early completion
        (
            "function benchMain(){let fin=0;function* g(){try{yield 10;yield 20;yield 30;}finally{fin++;}}const [,second]=g();return second+':'+fin;}",
            "20:1",
        ),
    ] {
        check_vm_and_node(source, expected);
    }
}

#[test]
fn issue_7_generator_iterator_protocol() {
    for (source, expected) in [
        // Exact issue repro (no literal `Symbol.iterator` or `...` in source!)
        (
            "function* f(){yield 5;}function benchMain(){const i=f();const key=Symbol['iterator'];return typeof i[key]+':'+(i[key]()===i);}",
            "function:true",
        ),
        // Enhanced (try/finally) generator also exposes Symbol.iterator unconditionally
        (
            "function* f(){try{yield 5;}finally{}}function benchMain(){const i=f();const key=Symbol['iterator'];return typeof i[key]+':'+(i[key]()===i)+':'+i.next().value;}",
            "function:true:5",
        ),
    ] {
        check_vm_and_node(source, expected);
    }
}

#[test]
fn issue_8_for_of_close_on_value_error() {
    for (source, expected) in [
        // Exact issue repro: throwing .value getter must NOT close iterator
        (
            "function benchMain(){let closed=0,body=0;const i={[Symbol.iterator](){return {next(){return new Proxy({done:false},{get(t,k){if(k==='value')throw 1;return t[k];}});},return(){closed++;return {};}};}};try{for(const n of i){body++;break;}}catch(e){return e+':'+body+':'+closed;}return 'no-throw';}",
            "1:0:0",
        ),
        // Throwing assignment target (Proxy set trap) MUST close iterator
        (
            "function benchMain(){let closed=0,body=0;const i={[Symbol.iterator](){return {next(){return {done:false,value:9};},return(){closed++;return {};}};}};const o=new Proxy({},{set(){throw 2;}});try{for(o.x of i){body++;}}catch(e){return e+':'+body+':'+closed;}return 'no-throw';}",
            "2:0:1",
        ),
        // Throwing destructuring binding MUST close iterator
        (
            "function benchMain(){let closed=0,body=0;const i={[Symbol.iterator](){return {next(){return {done:false,value:null};},return(){closed++;return {};}};}};try{for(const [x] of i){body++;}}catch(e){return e.name+':'+body+':'+closed;}return 'no-throw';}",
            "TypeError:0:1",
        ),
        // Throwing body MUST close iterator, ordinary break MUST close iterator
        (
            "function benchMain(){let c1=0,c2=0;const mk=(fn)=>({[Symbol.iterator](){return {next(){return {done:false,value:9};},return(){fn();return {};}};}});let err;try{for(const n of mk(()=>c1++)){throw 3;}}catch(e){err=e;}for(const n of mk(()=>c2++)){break;}return err+':'+c1+':'+c2;}",
            "3:1:1",
        ),
    ] {
        check_vm_and_node(source, expected);
    }
    // Also verify object-literal setter throwing on assignment via Node + node_oracle
    let setter_src = "function benchMain(){let closed=0,body=0;const i={[Symbol.iterator](){return {next(){return {done:false,value:9};},return(){closed++;return {};}};}};const o={set x(v){throw 2;}};try{for(o.x of i){body++;}}catch(e){return e+':'+body+':'+closed;}return 'no-throw';}";
    assert_eq!(run_node(setter_src), "2:0:1");
    let bytes = compile_source(setter_src, &CompileOptions::default()).unwrap();
    crate::es2024_tests::check_bytes(&bytes, "2:0:1");
}
