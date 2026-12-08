use ibex_bc::{Opcode, verify_function, verify_module_header};

use crate::{CompileOptions, compile_source};

pub(super) fn assert_number(body: &str, expected: f64) {
    let bytes = compile(&format!("function benchMain(){{{body}}}"));
    let actual = crate::oracle::evaluate(&bytes, "benchMain");
    assert_eq!(
        actual,
        expected,
        "{body}\n{}",
        ibex_bc::disassemble_module(&verify_module_header(&bytes).unwrap())
    );
}

pub(super) fn compile(source: &str) -> Vec<u8> {
    let bytes = compile_source(source, &CompileOptions::default()).unwrap();
    let module = verify_module_header(&bytes).unwrap();
    for id in 0..module.header.num_functions {
        verify_function(&module, id).unwrap();
    }
    bytes
}

pub(super) fn opcodes(bytes: &[u8]) -> Vec<Opcode> {
    let module = verify_module_header(bytes).unwrap();
    let mut ops = Vec::new();
    for id in 0..module.header.num_functions {
        let meta = module.function_meta(id).unwrap();
        let code = module.function_code(&meta).unwrap();
        let mut pc = 0;
        while pc < code.len() {
            let op = Opcode::from_u8(code[pc]).unwrap();
            ops.push(op);
            pc += op.byte_len();
        }
    }
    ops
}

#[test]
fn arithmetic_and_fused_loop() {
    let bytes = compile("function f(n) { let s=0; for(let i=0;i<n;i++) s+=i&1; return s; }");
    let ops = opcodes(&bytes);
    assert!(ops.contains(&Opcode::IncAndJLessN) || ops.contains(&Opcode::IncAndJLessN8));
    assert!(ops.contains(&Opcode::AddN));
    assert!(ops.contains(&Opcode::BitAndI8N));
}

#[test]
fn literals_closures_calls_and_exceptions_verify() {
    for source in [
        "function f(){let x=0;return ()=>++x;}",
        "function f(x){return {a:1,b:x,c:3};}",
        "function f(x){return [1,x,3];} const a=[1,2,3];",
        "function f(o,k){return o.m(1)+o[k](2);}",
        "function f(){try{throw 1;}catch(e){return e;}finally{globalThis.done=true;}}",
        "class C { constructor(x){this.x=x;} m(){return this.x;} } const c=new C(1);",
        "function* f(n){let a=0;for(let i=0;i<n;i++){const x=yield i;a+=x;}return a;} const g=f(2);",
    ] {
        compile(source);
    }
}

#[test]
fn typescript_annotations_are_erased() {
    let options = CompileOptions {
        is_typescript: true,
        filename: "input.ts".into(),
        ..Default::default()
    };
    let bytes = compile_source("interface X{x:number}; type N=number; function add(a: number, b: number): number { return a + b; }", &options).unwrap();
    let module = verify_module_header(&bytes).unwrap();
    for id in 0..module.header.num_functions {
        verify_function(&module, id).unwrap();
    }
}

#[test]
fn numeric_and_generic_paths_execute() {
    for (body, expected) in [
        ("let x=2;return x*3+8/2-1;", 9.0),
        (
            "function f(n){let s=0;for(let i=0;i<n;i++)s+=i;return s;}return f(4)+f('4');",
            12.0,
        ),
        ("let x=0;if(true)x='a';return +(x+1==='a1');", 1.0),
        ("let a=1;return a+(a=2);", 3.0),
        ("let a=1;a+=(a=3);return a;", 4.0),
        ("let x='2';const a=x++;return a*10+x;", 23.0),
        (
            "let x=10;x-=1;x*=2;x/=3;x%=4;x<<=2;x>>=1;x>>>=1;x|=8;x^=1;x&=15;return x;",
            11.0,
        ),
        ("return +(1/-0===-Infinity);", 1.0),
        ("let x=-0;return +(1/(x+-0)===-Infinity);", 1.0),
        ("if(false){var x=2;}return +(x+1!==x+1);", 1.0),
        (
            "let x=null;let y=0;return (x??3)+(y||4)+(y&&99)+(true?2:100);",
            9.0,
        ),
        (
            "let x=0;false&&(x=10);true||(x=20);1??(x=30);return x;",
            0.0,
        ),
        ("return +(`a${1+2}b`==='a3b');", 1.0),
        ("let a=null;a??=2;a&&=3;a||=4;return a;", 3.0),
    ] {
        assert_number(body, expected);
    }
}

#[test]
fn captures_shadowing_and_hoisting_execute() {
    assert_number(
        "const a=[];for(let [i]=[0];i<3;i++)a.push(()=>i);return a[0]()+a[1]()+a[2]();",
        3.0,
    );
    assert_number("let f;try{throw 7;}catch(e){f=()=>e;}return f();", 7.0);
    for (body, expected) in [
        (
            "function make(){let x=0;return ()=>++x;}const f=make();return f()*10+f();",
            12.0,
        ),
        (
            "let x=1;const a=()=>()=>++x;const b=a();return b()+b();",
            5.0,
        ),
        ("let x=1;{let x=2;x++;}return x;", 1.0),
        (
            "const a=[];for(let i=0;i<3;i++)a.push(()=>i);return a[0]()*100+a[1]()*10+a[2]();",
            12.0,
        ),
        (
            "const a=[];for(var i=0;i<3;i++)a.push(()=>i);return a[0]()+a[1]()+a[2]();",
            9.0,
        ),
        (
            "const a=[];for(let i=0;i<3;i++){let x=i;a.push(()=>++x);}return a[0]()+a[1]()+a[0]();",
            5.0,
        ),
        ("return inner();function inner(){return 7;}", 7.0),
        (
            "const f=function fact(n){return n<2?1:n*fact(n-1);};return f(5);",
            120.0,
        ),
        (
            "function make(){return ()=>this.x;}const o={x:7,make};return o.make()();",
            7.0,
        ),
        (
            "function make(){return ()=>()=>this.x;}const o={x:8,make};return o.make()()();",
            8.0,
        ),
    ] {
        assert_number(body, expected);
    }
}

#[test]
fn objects_arrays_methods_constructors_and_patterns_execute() {
    for (body, expected) in [
        ("let x=4;const o={a:1,b:x,c:3};return o.a+o.b+o.c;", 8.0),
        (
            "const a=[1,2,3],b=[a[0],4];b.push(5);return a.length+b[1]+b[2];",
            12.0,
        ),
        (
            "let calls=0;function get(){calls++;return {x:4,m(n){return this.x+n;}};}return get().m(3)+calls;",
            8.0,
        ),
        (
            "const o={x:4,m(n){return this.x+n;}};return o['m'](2);",
            6.0,
        ),
        (
            "class C{constructor(x){this.x=x;}m(){return this.x+1;}static n(){return 2;}}return new C(4).m()+C.n();",
            7.0,
        ),
        ("const C=class D{m(){return 4;}};return new C().m();", 4.0),
        (
            "let a=1,b=2;({a,b}={a:3,b:4});[a,b]=[b,a];return a*10+b;",
            43.0,
        ),
        (
            "const {a:x=2,b:y}={b:3};const [a,,b]=[4,5,6];return x+y+a+b;",
            15.0,
        ),
        ("function f(a=2,{b=3}={}){return a+b;}return f();", 5.0),
        (
            "function f(a,...rest){return a+rest.length+rest[1];}return f(1,2,3);",
            6.0,
        ),
        ("const [a,...rest]=[1,2,3];return a+rest[1];", 4.0),
        (
            "const o={a:1,b:2};delete o.a;o.b++;return o.b+ +(o.a===undefined);",
            4.0,
        ),
        ("let x=0;const o={v:2};return o.v++*10+ ++o.v;", 24.0),
        ("return [0,...[1,2],3].length;", 4.0),
        ("globalThis.answer=3;return answer;", 3.0),
    ] {
        assert_number(body, expected);
    }
}

#[test]
fn control_flow_and_finally_completions_execute() {
    for (body, expected) in [
        (
            "let i=0,s=0;while(i<4){i++;if(i===2)continue;s+=i;}do{s++;}while(s<10);return s;",
            10.0,
        ),
        (
            "let s=0;outer:for(let i=0;i<3;i++){for(let j=0;j<3;j++){if(j===1)continue outer;s++;}}return s;",
            3.0,
        ),
        (
            "let s=0;outer:{for(let i=0;i<3;i++){s++;break outer;}}return s;",
            1.0,
        ),
        (
            "let s=0;switch(2){case 1:s=1;break;case 2:s=2;default:s+=3;}return s;",
            5.0,
        ),
        (
            "let s=0;try{throw 4;}catch(e){s=e;}finally{s+=2;}return s;",
            6.0,
        ),
        (
            "function f(){try{return 1;}finally{return 2;}}return f();",
            2.0,
        ),
        (
            "let s=0;function f(){try{return 1;}finally{s=2;}}return f()+s;",
            3.0,
        ),
        (
            "let s=0;for(let i=0;i<3;i++){try{if(i===1)continue;if(i===2)break;s++;}finally{s+=10;}}return s;",
            31.0,
        ),
        (
            "try{try{throw 3;}finally{throw 4;}}catch(e){return e;}",
            4.0,
        ),
        (
            "let s=0;try{try{throw 1;}catch(e){throw e+1;}finally{s=3;}}catch(e){return e+s;}",
            5.0,
        ),
        (
            "let s=0;try{for(let i=0;i<3;i++){break;}s=2;}finally{s+=3;}return s;",
            5.0,
        ),
        ("let s=0;for(const k in {a:1,b:2})s++;return s;", 2.0),
        (
            "let s=0;const p={a:1,b:2};const o={__proto__:p,b:3,c:4};for(const k in o)s+=o[k];return s;",
            8.0,
        ),
        ("let s=0;for(const k in {a:undefined})s++;return s;", 1.0),
        (
            "let s=0;const o={a:1,b:2};for(const k in o){s++;delete o.b;}return s;",
            1.0,
        ),
    ] {
        assert_number(body, expected);
    }
}

#[test]
fn generator_state_machines_resume_with_sent_values() {
    assert_number(
        "function* f(n){let a=0;for(let i=0;i<n;i++){const x=yield i;a+=x;}return a;}const g=f(2);const a=g.next();const b=g.next(3);const c=g.next(4);return a.value+b.value+c.value+ +c.done;",
        9.0,
    );
    assert_number(
        "function* f(){yield 1;yield 2;return 3;}const g=f();g.next();return g.return(4).value+ +g.next().done;",
        5.0,
    );
    assert_number(
        "function* f(){yield this.x;return 2;}const o={x:4,f};return o.f().next().value;",
        4.0,
    );
}

#[test]
fn literal_templates_only_patch_dynamic_slots() {
    let constant = opcodes(&compile("const o={a:1,b:'x',c:true};const a=[1,2,3];"));
    assert!(
        constant.contains(&Opcode::NewObjectWithBuffer)
            || constant.contains(&Opcode::NewObjectWithBuffer8)
    );
    assert!(
        constant.contains(&Opcode::NewArrayWithBuffer)
            || constant.contains(&Opcode::NewArrayWithBuffer8)
    );
    assert!(!constant.contains(&Opcode::PutOwnBySlot));
    let dynamic = opcodes(&compile("function f(v){return {a:1,b:v,c:3};}"));
    assert_eq!(
        dynamic
            .iter()
            .filter(|&&op| op == Opcode::PutOwnBySlot)
            .count(),
        1
    );
}

#[test]
fn registers_are_recycled_and_inline_caches_saturate() {
    let bytes = compile(&format!(
        "function f(o){{let s=0;{}{}return s;}}",
        "s+=1;".repeat(1500),
        "o.x;".repeat(400)
    ));
    let module = verify_module_header(&bytes).unwrap();
    let meta = module.function_meta(1).unwrap();
    assert!(meta.num_regs < 16, "register count {}", meta.num_regs);
    assert_eq!(meta.num_ics, 256);
}

#[test]
fn large_string_tables_preserve_small_property_atoms() {
    let strings = (0..66000)
        .map(|i| format!("'payload_{i}'"))
        .collect::<Vec<_>>()
        .join(",");
    let bytes = compile(&format!(
        "const table=[{strings}];function f(o){{return o.property;}}"
    ));
    let module = verify_module_header(&bytes).unwrap();
    assert!(module.header.num_strings > 65536);
    let meta = module.function_meta(1).unwrap();
    let code = module.function_code(&meta).unwrap();
    let mut pc = 0;
    let mut saw_get = false;
    while pc < code.len() {
        let op = Opcode::from_u8(code[pc]).unwrap();
        if op == Opcode::GetById {
            let atom = u16::from_le_bytes([code[pc + 3], code[pc + 4]]);
            assert_eq!(module.string_entry(atom as u32).unwrap().raw, b"property");
            saw_get = true;
        } else if op == Opcode::GetById8 {
            let atom = code[pc + 3] as u32;
            assert_eq!(module.string_entry(atom).unwrap().raw, b"property");
            saw_get = true;
        }
        pc += op.byte_len();
    }
    assert!(saw_get, "expected GetById or GetById8 for o.property");
}

#[test]
fn long_jumps_and_conditional_trampolines_verify_and_execute() {
    // Keep the body above 32 KiB even when compound stores coalesce into AddI8N.
    let bytes = compile(&format!(
        "function benchMain(){{let x=0;for(let i=0;i<2;i++){{{}}}return x;}}",
        "x+=1;".repeat(10000)
    ));
    assert!(opcodes(&bytes).contains(&Opcode::Jmp32));
    assert_eq!(crate::oracle::evaluate(&bytes, "benchMain"), 20000.0);
}

#[test]
fn typescript_enums_and_tsx_parse_and_verify() {
    for (filename, source) in [
        (
            "input.ts",
            "enum E{A,B=4,C};const enum F{X=2,Y};function benchMain():number{return E.C+F.Y;}",
        ),
        (
            "input.tsx",
            "interface Props {x:number};const f=(p:Props):number=>p.x;const node=<div>{f({x:1})}</div>;",
        ),
    ] {
        let bytes = compile_source(
            source,
            &CompileOptions {
                is_typescript: false,
                filename: filename.into(),
                ..Default::default()
            },
        )
        .unwrap();
        let module = verify_module_header(&bytes).unwrap();
        for id in 0..module.header.num_functions {
            verify_function(&module, id).unwrap();
        }
        if filename.ends_with(".ts") {
            assert_eq!(crate::oracle::evaluate(&bytes, "benchMain"), 8.0);
        }
    }
}

#[test]
fn syntax_and_unsupported_constructs_return_errors() {
    let source = "function (";
    assert!(
        compile_source(source, &CompileOptions::default()).is_err(),
        "{source}"
    );
    assert!(compile_source("function* g(){ yield* [1]; }", &CompileOptions::default()).is_ok());
    assert!(compile_source("async function* f(){yield 1; yield* [2];}", &CompileOptions::default()).is_ok());
}

#[test]
fn general_rest_parameters_work_across_arities_and_escapes() {
    let bytes = compile_source(
        "function sum(first, ...rest) { let t = first || 0; for (let i = 0; i < rest.length; i++) t += rest[i]; return t; }\n\
         const escaped = (...xs) => xs.length;\n\
         function invoke(fn) { return fn(10, 20, 30, 40) + fn(5) + fn(); }\n\
         function benchMain() { return sum(1) + sum(1, 2, 3, 4, 5) + invoke(escaped); }",
        &CompileOptions::default(),
    )
    .unwrap();
    let module = verify_module_header(&bytes).unwrap();
    for id in 0..module.header.num_functions {
        verify_function(&module, id).unwrap();
    }
    assert_eq!(crate::oracle::evaluate(&bytes, "benchMain"), 21.0);
}

#[test]
fn module_function_declarations_are_hoisted() {
    let bytes = compile_source("const result=f();export function f(){return 7;}export default function benchMain(){return result;}",
        &CompileOptions { is_typescript: false, filename: "input.mjs".into(), ..Default::default() }).unwrap();
    let module = verify_module_header(&bytes).unwrap();
    for id in 0..module.header.num_functions {
        verify_function(&module, id).unwrap();
    }
    assert_eq!(crate::oracle::evaluate(&bytes, "benchMain"), 7.0);
}

#[test]
fn every_canonical_benchmark_verifies() {
    let output = std::process::Command::new("node").args(["--input-type=module", "-e",
        "import {allWorkloads} from './bench/workloads.mjs';for(const w of allWorkloads()){process.stdout.write(w.id+' '+w.expected+' '+Buffer.byteLength(w.src)+'\\n');process.stdout.write(w.src);}"])
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../..")).output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let mut remaining = output.stdout.as_slice();
    let mut failures = Vec::new();
    let mut count = 0;
    while !remaining.is_empty() {
        let newline = remaining.iter().position(|&b| b == b'\n').unwrap();
        let header = std::str::from_utf8(&remaining[..newline]).unwrap();
        let (id, rest) = header.split_once(' ').unwrap();
        let (expected, length) = rest.split_once(' ').unwrap();
        let length = length.parse::<usize>().unwrap();
        let source = std::str::from_utf8(&remaining[newline + 1..newline + 1 + length]).unwrap();
        match compile_source(
            source,
            &CompileOptions {
                filename: format!("{id}.js"),
                is_typescript: false,
                ..Default::default()
            },
        ) {
            Ok(bytes) => {
                let module = verify_module_header(&bytes).unwrap();
                for function in 0..module.header.num_functions {
                    if let Err(error) = verify_function(&module, function) {
                        failures.push(format!("{id} fn#{function}: {error}"));
                    }
                }
                if matches!(
                    id,
                    "m-loop" | "j1-4shape" | "m-alloc-obj4" | "m-alloc-closure"
                ) {
                    let mut instructions = 0;
                    let mut fused = 0;
                    let mut max_regs = 0;
                    for function in 0..module.header.num_functions {
                        let meta = module.function_meta(function).unwrap();
                        max_regs = max_regs.max(meta.num_regs);
                        let code = module.function_code(&meta).unwrap();
                        let mut pc = 0;
                        while pc < code.len() {
                            let op = Opcode::from_u8(code[pc]).unwrap();
                            instructions += 1;
                            fused += usize::from(matches!(
                                op,
                                Opcode::IncAndJLessN | Opcode::IncAndJLessN8
                            ));
                            pc += op.byte_len();
                        }
                    }
                    println!(
                        "{id}: artifact={} bytes, code={} bytes, functions={}, instructions={instructions}, fused_backedges={fused}, max_regs={max_regs}",
                        bytes.len(),
                        module.header.code_len,
                        module.header.num_functions
                    );
                }
                let mut vm = ibex_vm::Vm::new(ibex_vm::VmConfig::default()).unwrap();
                vm.run_module(bytes.clone()).unwrap();
                let bench = vm.get_global("benchMain");
                let answer = vm
                    .call_value(bench, ibex_value::Value::UNDEFINED, &[])
                    .unwrap();
                assert_eq!(
                    vm.format_value(answer),
                    expected,
                    "{id}: full canonical answer"
                );
                crate::optimization_tests::assert_workload_shape(id, &bytes);
                if !matches!(id, "j3-json-1m" | "j6-marked" | "j7-u8-16m") {
                    let reduced = source
                        .replace("i < 1000000", "i < 32")
                        .replace("i < 10000", "i < 32")
                        .replace("makeList(8192)", "makeList(32)")
                        .replace("new Array(10000)", "new Array(32)")
                        .replace("pipeline(10000)", "pipeline(32)");
                    let bytes = compile(&reduced);
                    let mut node = std::process::Command::new("node")
                        .arg("--input-type=commonjs")
                        .stdin(std::process::Stdio::piped())
                        .stdout(std::process::Stdio::piped())
                        .stderr(std::process::Stdio::piped())
                        .spawn()
                        .unwrap();
                    {
                        use std::io::Write;
                        let mut input = node.stdin.take().unwrap();
                        input.write_all(reduced.as_bytes()).unwrap();
                        input
                            .write_all(b"\nprocess.stdout.write(String(benchMain()));")
                            .unwrap();
                    }
                    let reference = node.wait_with_output().unwrap();
                    assert!(
                        reference.status.success(),
                        "{id}: {}",
                        String::from_utf8_lossy(&reference.stderr)
                    );
                    let expected = String::from_utf8(reference.stdout)
                        .unwrap()
                        .parse::<f64>()
                        .unwrap();
                    assert_eq!(
                        crate::oracle::evaluate(&bytes, "benchMain"),
                        expected,
                        "{id}"
                    );
                }
            }
            Err(error) => failures.push(format!("{id}: {error}")),
        }
        count += 1;
        remaining = &remaining[newline + 1 + length..];
    }
    assert_eq!(count, 21, "canonical benchmark coverage changed");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
