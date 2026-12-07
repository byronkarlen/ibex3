use ibex_bc::{Opcode, verify_module_header};

use crate::tests::{assert_number, compile, opcodes};

fn code(bytes: &[u8], name: &str) -> Vec<u8> {
    let module = verify_module_header(bytes).unwrap();
    for id in 0..module.header.num_functions {
        let meta = module.function_meta(id).unwrap();
        if module.string_entry(meta.name_str).unwrap().raw == name.as_bytes() {
            return module.function_code(&meta).unwrap().to_vec();
        }
    }
    panic!("missing function {name}")
}

fn instructions(code: &[u8]) -> Vec<(usize, Opcode)> {
    let mut result = Vec::new();
    let mut pc = 0;
    while pc < code.len() {
        let op = Opcode::from_u8(code[pc]).unwrap();
        result.push((pc, op));
        pc += op.byte_len();
    }
    result
}

fn count(code: &[u8], opcode: Opcode) -> usize {
    instructions(code)
        .iter()
        .filter(|(_, op)| canonical_op(*op) == opcode)
        .count()
}

fn canonical_op(op: Opcode) -> Opcode {
    match op {
        Opcode::LoadOne => Opcode::LoadI8,
        Opcode::LoadI16 => Opcode::LoadI32,
        Opcode::LoadStr8 | Opcode::LoadStr16 => Opcode::LoadStr,
        Opcode::Jmp8 => Opcode::Jmp,
        Opcode::JTrue8 => Opcode::JTrue,
        Opcode::JFalse8 => Opcode::JFalse,
        Opcode::JLess8 => Opcode::JLess,
        Opcode::JLessN8 => Opcode::JLessN,
        Opcode::JLeN8 => Opcode::JLeN,
        Opcode::JStrictEq8 => Opcode::JStrictEq,
        Opcode::JStrictNeq8 => Opcode::JStrictNeq,
        Opcode::IncAndJLessN8 => Opcode::IncAndJLessN,
        Opcode::JStrictEqI8_8 => Opcode::JStrictEqI8,
        Opcode::JStrictNeqI8_8 => Opcode::JStrictNeqI8,
        Opcode::GetById8 => Opcode::GetById,
        Opcode::PutById8 => Opcode::PutById,
        Opcode::GetGlobalById8 => Opcode::GetGlobalById,
        Opcode::PutGlobalById8 => Opcode::PutGlobalById,
        Opcode::CallProp0_8 => Opcode::CallProp0,
        Opcode::CallProp1_8 => Opcode::CallProp1,
        Opcode::CallProp2_8 => Opcode::CallProp2,
        Opcode::NewObjectWithBuffer8 => Opcode::NewObjectWithBuffer,
        Opcode::NewArrayWithBuffer8 => Opcode::NewArrayWithBuffer,
        Opcode::NewArray8 => Opcode::NewArray,
        Opcode::NewClosure0 | Opcode::NewClosure0_8 | Opcode::NewClosure8 => Opcode::NewClosure,
        Opcode::NewClosure1_8 => Opcode::NewClosure1,
        Opcode::JTypeOf8 => Opcode::JTypeOf,
        Opcode::ThrowError8 => Opcode::ThrowError,
        Opcode::IterNext8 => Opcode::IterNext,
        Opcode::JNullish8 => Opcode::JNullish,
        Opcode::JNotNullish8 => Opcode::JNotNullish,
        other => other,
    }
}

fn call_count(code: &[u8]) -> usize {
    instructions(code)
        .iter()
        .filter(|(_, op)| {
            matches!(
                canonical_op(*op),
                Opcode::Call
                    | Opcode::Call0
                    | Opcode::Call1
                    | Opcode::Call2
                    | Opcode::Call3
                    | Opcode::CallProp0
                    | Opcode::CallProp1
                    | Opcode::CallProp2
                    | Opcode::CallThis0
                    | Opcode::CallThis1
                    | Opcode::CallThis2
            )
        })
        .count()
}

pub(super) fn assert_workload_shape(id: &str, bytes: &[u8]) {
    // Phase 1 ceilings; j5 is tightened after folding continuation dispatch.
    let budget = match id {
        "boot-empty" => 6,
        "boot-512str" | "boot-1400str" => 20,
        "j1-1shape" | "j1-2shape" | "j1-4shape" => 196,
        "j3-json-1m" => 71,
        "j4-schema" => 213,
        "j5-gen" => 169,
        "j6-marked" => 129,
        "j7-u8-16m" => 24,
        "m-loop" => 47,
        "m-call0" | "m-call1" => 41,
        "m-call3" => 43,
        "m-call-method" => 87,
        "m-alloc-obj0" => 38,
        "m-alloc-obj4" => 44,
        "m-alloc-arr4" => 47,
        "m-alloc-closure" => 43,
        "m-alloc-concat" => 46,
        _ => panic!("missing Phase 1 instruction budget for {id}"),
    };
    assert!(
        opcodes(bytes).len() <= budget,
        "{id}: instruction count exceeds {budget}"
    );
    let bench = code(bytes, "benchMain");
    if id.starts_with("j1-") {
        assert_eq!(count(&bench, Opcode::GetById), 3, "{id}: inlined dot CSE");
        assert_eq!(call_count(&bench), 0, "{id}: direct dot inlines");
        assert_eq!(
            count(&bench, Opcode::IncAndJLessN),
            2,
            "{id}: nested fused loops"
        );
        assert_eq!(
            count(&bench, Opcode::LoadCell) + count(&bench, Opcode::GetGlobalById),
            1,
            "{id}: hoisted ITEMS"
        );
        let (pc, op) = instructions(&bench)
            .into_iter()
            .find(|(_, op)| matches!(*op, Opcode::IncAndJLessN | Opcode::IncAndJLessN8))
            .unwrap();
        let rel = if op == Opcode::IncAndJLessN8 {
            (bench[pc + 3] as i8) as isize
        } else {
            i16::from_le_bytes([bench[pc + 3], bench[pc + 4]]) as isize
        };
        let top = (pc as isize + rel) as usize;
        assert_eq!(count(&bench[top..pc], Opcode::GetLength), 0);
        assert_eq!(count(&bench[top..pc], Opcode::GetGlobalById), 0);
        assert_eq!(count(&bench[top..pc], Opcode::LoadCell), 0);
    }
    if id == "m-alloc-closure" {
        assert_eq!(count(&bench, Opcode::NewCell), 0);
        assert_eq!(count(&bench, Opcode::LoadThis), 0);
        assert_eq!(count(&bench, Opcode::NewClosure1), 1);
        assert_eq!(count(&bench, Opcode::SetClosureUpval), 0);
        assert_eq!(count(&bench, Opcode::IncAndJLessN), 1);
        let arrow = code(bytes, "c");
        assert_eq!(count(&arrow, Opcode::GetUpval), 1);
        assert_eq!(count(&arrow, Opcode::LoadCell), 0);
    }
    if matches!(id, "j4-schema" | "j7-u8-16m") {
        assert!(
            count(&bench, Opcode::IncAndJLessN) > 0,
            "{id}: array length fusion"
        );
    }
    if matches!(
        id,
        "m-call0"
            | "m-call1"
            | "m-call3"
            | "m-call-method"
            | "m-alloc-closure"
            | "m-alloc-obj4"
            | "m-alloc-arr4"
    ) {
        assert!(count(&bench, Opcode::AddN) > 0, "{id}: numeric sum");
        if id.starts_with("m-call") {
            assert_eq!(call_count(&bench), 1, "{id}: preserve opaque call");
        }
    }
}

#[test]
fn dot_inlines_and_cses_to_three_property_reads() {
    let bytes = compile(
        "function dot(o){return o.x*o.y+o.y*o.z+o.z*o.x;}function benchMain(){return dot({x:2,y:3,z:4});}",
    );
    // Standalone `dot(o)` receives an arbitrary object (may have getters / Proxy / valueOf) so all 6 reads remain.
    assert_eq!(count(&code(&bytes, "dot"), Opcode::GetById), 6);
    // Inlined non-escaping object literal `dot({x:2,y:3,z:4})` scalar-replaces to 0 GetById reads.
    assert_eq!(count(&code(&bytes, "benchMain"), Opcode::GetById), 0);
    assert_eq!(call_count(&code(&bytes, "benchMain")), 0);
    assert_eq!(crate::oracle::evaluate(&bytes, "benchMain"), 26.0);
    assert_eq!(
        bytes,
        compile(
            "function dot(o){return o.x*o.y+o.y*o.z+o.z*o.x;}function benchMain(){return dot({x:2,y:3,z:4});}"
        )
    );
}

#[test]
fn property_cse_respects_observable_getters_and_valueof_mutations() {
    // Unproven parameter with Object.create descriptor method `get()` must keep both GetById reads.
    let bytes = compile(
        "let count=0;const obj=Object.create(null,{x:{get(){return ++count;}}});function sum(o){return o.x+o.x;}function benchMain(){return sum(obj);}",
    );
    assert_eq!(count(&code(&bytes, "sum"), Opcode::GetById), 2);
    // Plain data property whose valueOf() mutates the property between reads must keep both reads.
    let bytes2 = compile(
        "function f(){const o={x:{valueOf(){o.x=10;return 1;}}};return (o.x+1)+o.x;}",
    );
    assert_eq!(count(&code(&bytes2, "f"), Opcode::GetById), 2);
    // Separate object valueOf() mutating a plain data property between reads must keep both reads.
    let bytes3 = compile(
        "function f(){const o={x:1};const t={valueOf(){o.x=10;return 1;}};return (o.x+t)+o.x;}",
    );
    assert_eq!(count(&code(&bytes3, "f"), Opcode::GetById), 2);
    // Proven unescaped local plain data object with numeric values scalar-replaces to 0 reads.
    let bytes4 = compile(
        "function f(){const o={x:2,y:3,z:4};return o.x*o.y+o.y*o.z+o.z*o.x;}",
    );
    assert_eq!(count(&code(&bytes4, "f"), Opcode::GetById), 0);
    // Multi-block unescaped plain data object cannot be scalar-replaced intrablock, so CSE reduces 6 reads to 3.
    let bytes5 = compile(
        "function f(c){const o={x:2,y:3,z:4};if(c){return o.x*o.y+o.y*o.z+o.z*o.x;}return 0;}",
    );
    assert_eq!(count(&code(&bytes5, "f"), Opcode::GetById), 3);
}

#[test]
fn property_cse_respects_effects_aliases_and_register_overwrites() {
    for (body, expected) in [
        ("const o={x:1};return o.x+(o.x=4)+o.x;", 9.0),
        (
            "const o={x:1};function change(){o.x=4;return 0;}return o.x+change()+o.x;",
            5.0,
        ),
        ("const o={x:1};let s=o.x;const p=o;p.x=3;return s+o.x;", 4.0),
        ("let o={x:1};let s=o.x;o={x:4};return s+o.x;", 5.0),
        (
            "const o={x:1};let s=o.x;delete o.x;return s+ +(o.x===undefined);",
            2.0,
        ),
        ("const o={x:1};let s=o.x;if(s)o.x=3;return s+o.x;", 4.0),
        (
            "let o={x:1};const read=()=>o;let s=o.x;o={x:4};return s+read().x;",
            5.0,
        ),
        (
            "const o={x:2,y:3,z:4};try{return o.x*o.y+o.y*o.z+o.z*o.x;}finally{}",
            26.0,
        ),
    ] {
        assert_number(body, expected);
    }
}

#[test]
fn fused_conditions_preserve_nan_and_short_circuit_order() {
    let bytes =
        compile("function f(a,b){if(a!==b)return 1;if(a===b)return 2;while(a<b)a++;return a;}");
    let f = code(&bytes, "f");
    assert_eq!(
        count(&f, Opcode::StrictEq) + count(&f, Opcode::StrictNeq) + count(&f, Opcode::Lt),
        0
    );
    assert_eq!(count(&f, Opcode::JStrictEq), 1);
    assert_eq!(count(&f, Opcode::JStrictNeq), 1);
    assert_eq!(count(&f, Opcode::JLess), 1);
    for (body, expected) in [
        ("let a=0,b=2;while(a<b)a++;if(a<=b)a++;return a;", 3.0),
        (
            "let a=0/0,b=2;if(a<b)return 10;if(a<=b)return 20;if(a>b)return 30;if(a>=b)return 40;return 1;",
            1.0,
        ),
        (
            "let x=0;if(1===1||(x=8))x++;if(1!==1&&(x=10))x++;return x;",
            1.0,
        ),
        ("let x=1;return (x<(x=2))?x:8;", 2.0),
        ("let x=0;do{x++;}while(x<3);return x;", 3.0),
    ] {
        assert_number(body, expected);
    }
}

#[test]
fn length_hoisting_requires_a_stable_unescaped_array() {
    let read = compile(
        "function f(){const a=[1,2,3];let s=0;for(let i=0;i<a.length;i++)s+=a[i];return s;}",
    );
    assert_eq!(count(&code(&read, "f"), Opcode::IncAndJLessN), 1);
    for (body, expected) in [
        (
            "const a=[1,2,3];let s=0;for(let i=0;i<a.length;i++){s++;a.length=1;}return s;",
            1.0,
        ),
        (
            "const a=[1,2,3],b=a;let s=0;for(let i=0;i<a.length;i++){s++;b.length=1;}return s;",
            1.0,
        ),
        (
            "const a=[1,2,3];function change(){a.length=1;}let s=0;for(let i=0;i<a.length;i++){s++;change();}return s;",
            1.0,
        ),
        (
            "const a=[1,2,3];function change(b){b.length=1;}let s=0;for(let i=0;i<a.length;i++){s++;change(a);}return s;",
            1.0,
        ),
        (
            "let a=[1,2,3];let s=0;for(let i=0;i<a.length;i++){s++;a=[1];}return s;",
            1.0,
        ),
        (
            "const a={length:'3'};let s=0;for(let i=0;i<a.length;i++)s++;return s;",
            3.0,
        ),
        (
            "let saved;const a=[1,2,3];a[0]=function(){saved=this;};a[0]();let s=0;for(let i=0;i<a.length;i++){s++;saved.length=1;}return s;",
            1.0,
        ),
    ] {
        let bytes = compile(&format!("function benchMain(){{{body}}}"));
        assert_eq!(
            count(&code(&bytes, "benchMain"), Opcode::IncAndJLessN),
            0,
            "{body}"
        );
        assert_eq!(
            crate::oracle::evaluate(&bytes, "benchMain"),
            expected,
            "{body}"
        );
    }
    let bytes = compile(
        "const A=[1,2,3];function make(){return A;}const B=make();function shrink(){A.length=1;}function benchMain(){let s=0;for(let i=0;i<B.length;i++){s++;shrink();}return s;}",
    );
    assert_eq!(count(&code(&bytes, "benchMain"), Opcode::IncAndJLessN), 0);
    assert_eq!(crate::oracle::evaluate(&bytes, "benchMain"), 1.0);
}

#[test]
fn by_value_iteration_captures_keep_es_per_iteration_bindings() {
    let bytes = compile(
        "function benchMain(){const a=[];for(let i=0;i<3;i++)a.push(()=>()=>i);return a[0]()()*100+a[1]()()*10+a[2]()();}",
    );
    assert!(!opcodes(&bytes).contains(&Opcode::NewCell));
    assert!(!opcodes(&bytes).contains(&Opcode::LoadThis));
    assert_eq!(crate::oracle::evaluate(&bytes, "benchMain"), 12.0);
    for (body, expected) in [
        (
            "const a=[];for(let i=0;i<4;i++){a.push(()=>i);i++;}return a[0]()*10+a[1]();",
            13.0,
        ),
        (
            "const a=[];for(let i=0;i<3;i++)a.push(()=>++i);return a[0]()*10+a[1]();",
            12.0,
        ),
        (
            "const a=[];for(let i=0;i<3;a.push(()=>i),i++){}return a[0]()+a[1]()+a[2]();",
            6.0,
        ),
        (
            "const a=[];for(let i=0;(a.push(()=>i),i<3);i++){}return a[0]()+a[1]()+a[2]()+a[3]();",
            6.0,
        ),
        (
            "const a=[];for(var i=0;i<3;i++)a.push(()=>i);return a[0]()+a[1]()+a[2]();",
            9.0,
        ),
        (
            "const a=[];for(let i=0,j=0;i<3;i++){a.push(()=>j);j++;}return a[0]()+a[1]()+a[2]();",
            6.0,
        ),
    ] {
        let bytes = compile(&format!("function benchMain(){{{body}}}"));
        assert!(opcodes(&bytes).contains(&Opcode::NewCell), "{body}");
        assert_eq!(
            crate::oracle::evaluate(&bytes, "benchMain"),
            expected,
            "{body}"
        );
    }
    assert_number(
        "function make(){return ()=>function(){return this.x;};}const f=make()();const o={x:7,f};return o.f();",
        7.0,
    );
}

#[test]
fn inlining_keeps_argument_order_and_rejects_replaced_bindings() {
    for (source, expected) in [
        (
            "function f(a,b){return a*10+b;}function benchMain(){let x=1;return f(x,x=2,x=3)+x;}",
            15.0,
        ),
        (
            "function f(a){return a;}function benchMain(){return +(f()===undefined);}",
            1.0,
        ),
        (
            "function f(){return 1;}f=function(){return 2;};function benchMain(){return f();}",
            2.0,
        ),
        (
            "function f(){return this.x;}function benchMain(){return ({x:3,f}).f();}",
            3.0,
        ),
        (
            "function f(){return 's';}function benchMain(){let s=0;s+=f();return +(s==='0s');}var f=function(){return 's';};",
            1.0,
        ),
    ] {
        let bytes = compile(source);
        assert_eq!(
            crate::oracle::evaluate(&bytes, "benchMain"),
            expected,
            "{source}"
        );
    }
    let bytes =
        compile("function f(){return 1;}f=function(){return 2;};function benchMain(){return f();}");
    assert_eq!(call_count(&code(&bytes, "benchMain")), 1);
}

#[test]
fn dead_initialization_and_moves_fold_into_the_destination() {
    let bytes = compile("function f(){let x=0;return x;}");
    let f = code(&bytes, "f");
    assert_eq!(count(&f, Opcode::LoadZero), 1);
    assert_eq!(count(&f, Opcode::LoadUndef), 0);
    assert_eq!(count(&f, Opcode::Mov), 0);
    assert_number("let x=0;const f=()=>x++;return f()*10+f();", 1.0);
    assert_number("let s=0;for(let i=0;i<3;i++)s+=(i&1)*2-1;return s;", -1.0);
    assert_number(
        "let x=0;const a={length:'x'};return +(x+a.length==='0x');",
        1.0,
    );
}

#[test]
fn immutable_captures_and_specialized_calls_preserve_semantics() {
    let bytes = compile(
        "function make(a,b){const c=a+b;return ()=>a+b+c;}function benchMain(){const f=make(2,3);return f();}",
    );
    assert!(!opcodes(&bytes).contains(&Opcode::NewCell));
    assert!(!opcodes(&bytes).contains(&Opcode::LoadCell));
    assert_eq!(crate::oracle::evaluate(&bytes, "benchMain"), 10.0);

    let loop_const = compile(
        "function benchMain(){const a=[];for(let i=0;i<3;i++){const x=i*10;a.push(()=>x);}return a[0]()+a[1]()+a[2]();}",
    );
    assert!(!opcodes(&loop_const).contains(&Opcode::NewCell));
    assert_eq!(crate::oracle::evaluate(&loop_const, "benchMain"), 30.0);

    for (body, expected) in [
        (
            "const a=[];for(var i=0;i<3;i++){var x=i*10;a.push(()=>x);}return a[0]()+a[1]()+a[2]();",
            60.0,
        ),
        (
            "function f(a,b){if(a)b=9;return ()=>b;}return f(true,1)()+f(false,2)();",
            11.0,
        ),
        (
            "function f(a=()=>b,b=5){return a();}return f();",
            5.0,
        ),
        (
            "const fact=function self(n){return n<=1?1:n*self(n-1);};return fact(5);",
            120.0,
        ),
        (
            "function outer(){function g(){return x;}const x=7;return g();}return outer();",
            7.0,
        ),
        (
            "let o={x:1,m(){return this.x;}};return o.m();",
            1.0,
        ),
    ] {
        assert_number(body, expected);
    }
}

#[test]
fn async_await_state_machine_stays_compact() {
    // Mirrors j5-gen's loop-with-suspension structure for async/await so regressions in the
    // unified AST-direct resumable lowerer are caught immediately.
    let src = "\
async function asyncSum(n) {
  let acc = 0;
  for (let i = 0; i < n; i++) {
    acc += await Promise.resolve(i);
  }
  return acc;
}
function benchMain() {
  return asyncSum(10);
}
";
    let bytes = compile(src);
    let total = opcodes(&bytes).len();
    assert!(
        total <= 180,
        "asyncSum instruction count regressed to {total} (ceiling 180)"
    );
    crate::es2024_tests::check_bytes(&bytes, "45");
}

#[test]
fn constant_condition_loops_and_general_imm8_lowering() {
    let bytes = compile(
        "function f(o){let s=0;while(true){if(o.done)break;s+=o.idx&1;s+=(1&o.idx);s+=o.x-3;o.done=true;}return s;}",
    );
    let f = code(&bytes, "f");
    assert_eq!(count(&f, Opcode::JTrue), 0, "while(true) must not emit JTrue");
    assert_eq!(count(&f, Opcode::BitAnd), 0, "x & 1 and 1 & x must lower to BitAndI8N");
    assert_eq!(count(&f, Opcode::BitAndI8N), 2);
    assert_eq!(count(&f, Opcode::Sub), 0, "x - 3 must lower to AddI8N");
    assert_eq!(count(&f, Opcode::AddI8N), 1);

    // Non-numeric discarded `obj & 1` and `obj - 1` must NOT be DCE'd because valueOf has side effects.
    let side_effect = compile(
        "function benchMain(){let hit=0;const o={valueOf(){hit++;return 3;}};o&1;o-1;return hit;}",
    );
    assert_eq!(count(&code(&side_effect, "benchMain"), Opcode::BitAndI8N), 1);
    assert_eq!(count(&code(&side_effect, "benchMain"), Opcode::AddI8N), 1);

    for (body, expected) in [
        ("let i=0;while(true){i++;if(i===5)break;}return i;", 5.0),
        ("let i=0;while(1){i++;if(i===3)break;}return i;", 3.0),
        ("let i=0;while('x'){i++;if(i===2)break;}return i;", 2.0),
        ("let i=0;while(false){i=99;}return i;", 0.0),
        ("let i=0;do{i++;}while(false);return i;", 1.0),
        ("let i=0;for(;true;){i++;if(i===4)break;}return i;", 4.0),
        ("let i=0;while(true){i++;if(i<3)continue;break;}return i;", 3.0),
        ("const o={idx:5,x:10};return (o.idx&1)+(1&o.idx)+(o.x-3);", 9.0),
    ] {
        assert_number(body, expected);
    }
}

#[test]
fn generator_dispatch_and_cell_peephole_preserve_semantics() {
    let src = "\
function* pipeline(n) {
  let acc = 0;
  for (let i = 0; i < n; i++) {
    const step = yield { delta: (i & 7) + 1, idx: i };
    acc += step;
  }
  return acc;
}
";
    let bytes = compile(src);
    let module = verify_module_header(&bytes).unwrap();
    // Find driver function (params == 2, name == "pipeline")
    let driver_meta = (0..module.header.num_functions)
        .map(|id| module.function_meta(id).unwrap())
        .find(|m| {
            m.num_params == 2
                && module.string_entry(m.name_str).unwrap().raw == b"pipeline"
        })
        .expect("generator driver");
    let driver = module.function_code(&driver_meta).unwrap();
    // Merged state cell + by-value immutable param `n` => 5 upvals (n, acc, i, step, state), not 6.
    assert_eq!(driver_meta.num_upvalues, 5);
    assert!(driver_meta.num_regs <= 14, "tight driver regs: {}", driver_meta.num_regs);
    // Resume block fast-skips mode === 1 / mode === 2 via JFalse.
    assert!(count(driver, Opcode::JFalse) >= 1);
    // Cell forwarding + LoadCell CSE eliminate redundant loads of `step` and `i`.
    assert!(
        count(driver, Opcode::LoadCell) <= 6,
        "expected <= 6 LoadCell ops in pipeline driver, got {}",
        count(driver, Opcode::LoadCell)
    );
}

#[test]
fn counted_le_loop_fusion_and_readonly_captured_array_hoist() {
    // 1. Safe-integer `<=` counted loop fuses to `IncAndJLessN` (and enables 4x unrolling).
    let bytes = compile("function benchMain() { let s = 0; for (let i = 1; i <= 10; i++) s += i; return s; }");
    assert!(count(&code(&bytes, "benchMain"), Opcode::IncAndJLessN) >= 1);
    assert_number("let s = 0; for (let i = 1; i <= 10; i++) s += i; return s;", 55.0);
    assert_number("let s = 0; for (let i = 5; i <= 5; i++) s += i; return s;", 5.0);
    assert_number("let s = 0; for (let i = 10; i <= 5; i++) s += i; return s;", 0.0);
    assert_number("let s = 0; for (let i = -3; i <= 3; i++) s += i; return s;", 0.0);
    // Fractional init or bound must NOT fuse to `< n + 1` (would miss/extra iterate).
    assert_number("let s = 0; for (let i = 1.5; i <= 5; i++) s += i; return s;", 12.0);
    assert_number("let s = 0; for (let i = 0; i <= 3.5; i++) s += i; return s;", 6.0);

    // 2. Read-only captured `const` array hoisted outside `for (let i = 0; i < ARR.length; i++)`.
    let hoisted = compile(
        "const ARR = [1, 2, 3, 4]; function benchMain() { let s = 0; for (let i = 0; i < ARR.length; i++) s += ARR[i]; return s; }",
    );
    let bench = code(&hoisted, "benchMain");
    assert!(count(&bench, Opcode::IncAndJLessN) >= 1);
    assert_eq!(count(&bench, Opcode::LoadCell), 1, "ARR LoadCell must be hoisted out of loop");
}

#[test]
fn bottom_up_leaf_inlining_and_dead_literal_scalar_replacement() {
    let chain = compile(
        "function h(x){return (x&7)+1;} function g(x){return h(x)+h(x+1);} function f(x){return g(x)+(x&1);} function benchMain(){let s=0;for(let i=0;i<100;i++)s+=f(i);return s;}",
    );
    let bench = code(&chain, "benchMain");
    assert_eq!(call_count(&bench), 0, "f->g->h should inline completely");
    assert_number(
        "function h(x){return (x&7)+1;} function g(x){return h(x)+h(x+1);} function f(x){return g(x)+(x&1);} let s=0;for(let i=0;i<16;i++)s+=f(i);return s;",
        152.0,
    );

    let vec3 = compile(
        "function dot(a,b){return a.x*b.x+a.y*b.y+a.z*b.z;} function benchMain(){let s=0;for(let i=0;i<100;i++){const a={x:i&7,y:1,z:2};const b={x:0,y:2,z:0};s+=dot(a,b);}return s;}",
    );
    let vbench = code(&vec3, "benchMain");
    assert_eq!(count(&vbench, Opcode::NewObjectWithBuffer), 0);
    assert_eq!(count(&vbench, Opcode::PutOwnBySlot), 0);
    assert_eq!(count(&vbench, Opcode::GetById), 0);
    assert_eq!(call_count(&vbench), 0);
    assert_number(
        "function dot(a,b){return a.x*b.x+a.y*b.y+a.z*b.z;} let s=0;for(let i=0;i<100;i++){const a={x:i&7,y:1,z:2};const b={x:1,y:2,z:3};s+=dot(a,b);}return s;",
        1142.0,
    );

    let esc = compile(
        "function benchMain(){let last=null,s=0;for(let i=0;i<10;i++){const o={a:i&1,b:1};if(o!==last)s+=o.a;last=o;}return s;}",
    );
    assert_eq!(count(&code(&esc, "benchMain"), Opcode::NewObjectWithBuffer), 1);
}
