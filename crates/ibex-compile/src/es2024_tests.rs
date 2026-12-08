use std::{
    io::Write,
    process::{Command, Stdio},
};

use ibex_bc::Opcode;

use crate::{CompileOptions, compile_source};

fn node(script: &str) -> String {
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
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

fn check(source: &str, expected: &str) {
    check_options(source, expected, &CompileOptions::default());
    let script = format!(
        "{source}\nPromise.resolve(benchMain()).then(v=>process.stdout.write(String(v)));\n"
    );
    assert_eq!(node(&script), expected, "Node reference: {source}");
}

fn check_options(source: &str, expected: &str, options: &CompileOptions) {
    let bytes = compile_source(source, options).unwrap_or_else(|e| panic!("{e}\n{source}"));
    check_bytes(&bytes, expected);
}

pub(super) fn check_bytes(bytes: &[u8], expected: &str) {
    let hex = bytes.iter().map(|b| format!("{b:02x}")).collect::<String>();
    let widths = (0..=255)
        .map(|b| Opcode::from_u8(b).map_or(0, |o| o.byte_len()).to_string())
        .collect::<Vec<_>>()
        .join(",");
    let script = format!(
        "{}\nPromise.resolve(executeIbc(Buffer.from(\"{hex}\",'hex'),[{widths}])).then(v=>process.stdout.write(String(v)));",
        include_str!("node_oracle.js"),
    );
    assert_eq!(node(&script), expected, "compiled bytecode");
}

#[test]
fn async_values_arrows_and_rejected_awaits() {
    for (body, expected) in [
        (
            "async function f(){return 7;}async function benchMain(){return await f();}",
            "7",
        ),
        (
            "const f=async(x)=>1+await Promise.resolve(x);async function benchMain(){return await f(4);}",
            "5",
        ),
        (
            "async function benchMain(){try{return await Promise.reject(3);}catch(e){return e+4;}}",
            "7",
        ),
        (
            "let x=0;async function f(){try{return await Promise.resolve(4);}finally{x=3;}}async function benchMain(){return (await f())+x;}",
            "7",
        ),
        (
            "async function benchMain(){let x=0;for(let i=0;i<3;i++){x+=await Promise.resolve(i);}return x;}",
            "3",
        ),
        (
            "async function benchMain(){let x=1;return x+(x=await Promise.resolve(4));}",
            "5",
        ),
    ] {
        check(body, expected);
    }
}

#[test]
fn for_of_protocol_close_and_iteration_bindings() {
    for (source, expected) in [
        (
            "function benchMain(){let n=0;for(const x of [1,2,3]){n+=x;if(x===2)break;}return n;}",
            "3",
        ),
        (
            "function benchMain(){let n=0;for(const x of 'a😀b')n++;return n;}",
            "3",
        ),
        (
            "function benchMain(){let n=0;for(const x of new Set([1,2,2]))n+=x;for(const x of new Map([[3,4]]))n+=x[1];return n;}",
            "7",
        ),
        (
            "function benchMain(){let closed=0;const o={[Symbol.iterator](){return {next(){return {value:2,done:false};},return(){closed++;return {};}};}};for(const x of o)break;return closed;}",
            "1",
        ),
        (
            "function benchMain(){const a=[];for(let x of [1,2,3])a.push(()=>x);return a[0]()+a[1]()+a[2]();}",
            "6",
        ),
        (
            "function* f(){yield 2;yield 3;}function benchMain(){let n=0;for(const x of f())n+=x;return n;}",
            "5",
        ),
        (
            "function benchMain(){let n=0;for(const x of new Uint8Array([2,3]))n+=x;return n;}",
            "5",
        ),
        (
            "async function benchMain(){let s=0;const it={[Symbol.asyncIterator](){let i=0;return{next(){i++;return Promise.resolve(i<=3?{value:i*10,done:false}:{value:undefined,done:true});}};}};for await(const x of it)s+=x;return s;}",
            "60",
        ),
        (
            "async function benchMain(){let s=0;for await(const x of [Promise.resolve(2),3,Promise.resolve(5)])s+=x;return s;}",
            "10",
        ),
        (
            "async function benchMain(){let closed=0,s=0;const it={[Symbol.asyncIterator](){let i=0;return{next(){i++;return Promise.resolve({value:i,done:false});},return(){closed++;return Promise.resolve({done:true});}};}};for await(const x of it){s+=x;if(x===2)break;}return s*10+closed;}",
            "31",
        ),
    ] {
        check(source, expected);
    }
}

#[test]
fn classes_inherit_initialize_and_keep_receivers() {
    for (source, expected) in [
        (
            "class A{constructor(x){this.x=x;}m(){return this.x;}}class B extends A{constructor(x){super(x+1);}m(){return super.m()+2;}static s(){return 3;}}function benchMain(){return new B(4).m()+B.s();}",
            "10",
        ),
        (
            "class A{#x=1;get x(){return this.#x;}set x(v){this.#x=v;}static y=3;}function benchMain(){const a=new A();a.x=4;return a.x+A.y;}",
            "7",
        ),
        (
            "let n=0;class A{[++n]=4;static [++n]=5;}function benchMain(){const a=new A(),b=new A();return a[1]+b[1]+A[2]+n;}",
            "15",
        ),
        (
            "class A{constructor(x){return {x};}}class B extends A{y=2;constructor(){super(3);this.z=4;}}function benchMain(){const b=new B();return b.x+b.y+b.z;}",
            "9",
        ),
        (
            "class A{constructor(x){this.x=x;}}class B extends A{}function benchMain(){return new B(6).x;}",
            "6",
        ),
    ] {
        check(source, expected);
    }
}

#[test]
fn optional_chains_preserve_the_boundary_and_receiver() {
    for (source, expected) in [
        (
            "function benchMain(){let n=0;const a=null;return +(a?.b.c(n++)===undefined)+n;}",
            "1",
        ),
        (
            "function benchMain(){let n=0;const a=null;return +(a?.[n++]?.(n++)===undefined)+n;}",
            "1",
        ),
        (
            "function benchMain(){const a={x:3,m(){return this.x;}};return a.m?.()+a?.m();}",
            "6",
        ),
    ] {
        check(source, expected);
    }
}

#[test]
fn regexp_bigint_and_exponentiation() {
    for (source, expected) in [
        (
            "function benchMain(){const r=/a+/gi;return r.test('AA')+r.lastIndex;}",
            "3",
        ),
        (
            "function benchMain(){return String(123n+0xffn+1_000n);}",
            "1378",
        ),
        ("function benchMain(){let x=2;x**=3;return x+3**2;}", "17"),
    ] {
        check(source, expected);
    }
}

#[test]
fn logical_assignment_evaluates_references_once() {
    check(
        "function benchMain(){let n=0;const o={x:null};function key(){n++;return 'x';}o[key()]??=3;o[key()]&&=4;o[key()]||=9;return o.x+n;}",
        "7",
    );
    check(
        "let value=null;function benchMain(){value??=2;value&&=3;value||=4;return value;}",
        "3",
    );
}

#[test]
fn spread_calls_arrays_and_objects() {
    for (source, expected) in [
        (
            "function add(a,b,c){return a+b+c;}function benchMain(){return add(...[1,2],3);}",
            "6",
        ),
        (
            "function benchMain(){const o={x:4,m(a,b){return this.x+a+b;}};return o.m(...new Set([2,3]));}",
            "9",
        ),
        (
            "function benchMain(){const a=[,...new Set([2,3]),4,...'ab'];return a.length+ +(0 in a)+a[2];}",
            "9",
        ),
        (
            "function benchMain(){const o={...{a:1,b:2},a:4,...{c:3}};return o.a+o.b+o.c;}",
            "9",
        ),
    ] {
        check(source, expected);
    }
}

#[test]
fn destructuring_defaults_and_rest() {
    for (source, expected) in [
        (
            "function benchMain(){const {a=1,...r}={b:3,c:4};return a+r.b+r.c;}",
            "8",
        ),
        (
            "function benchMain(){const [a=1,...r]=[undefined,2,3];return a+r[1];}",
            "4",
        ),
        (
            "function benchMain(){let a,r;({a=1,...r}={b:4});return a+r.b;}",
            "5",
        ),
    ] {
        check(source, expected);
    }
}

#[test]
fn export_stripping_and_typescript_extensions() {
    let options = CompileOptions {
        is_typescript: true,
        filename: "input.ts".into(),
        ..Default::default()
    };
    check_options(
        "export interface Box<T>{value:T};export enum E{A=2,B};export const get=<T>(x:Box<T>):T=>x.value;export default function benchMain():number{return (get<number>({value:E.B}) as number)+(<number>2);}",
        "5",
        &options,
    );
    check_options(
        "export default class C{#x=3;get x(){return this.#x;}}function benchMain(){return new C().x;}",
        "3",
        &options,
    );
    check_options(
        "export class A{y=2;}export default class C extends A{x=3;}function benchMain(){return new C().x+new C().y;}",
        "5",
        &options,
    );
}

#[test]
fn async_nested_completions_and_evaluation_order() {
    for (source, expected) in [
        (
            "async function benchMain(){try{return await Promise.reject(2);}catch(e){return e+await Promise.resolve(3);}finally{await Promise.resolve(1);}}",
            "5",
        ),
        (
            "async function benchMain(){try{return await Promise.resolve(2);}finally{return await Promise.resolve(4);}}",
            "4",
        ),
        (
            "async function benchMain(){try{try{return await Promise.reject(2);}finally{await Promise.resolve(1);}}catch(e){return e+4;}}",
            "6",
        ),
        (
            "async function benchMain(){return await (await Promise.resolve(3));}",
            "3",
        ),
        (
            "async function benchMain(){let x=1;for(const y of [2,3]){x+=await Promise.resolve(y);if(x>2)break;}return x;}",
            "3",
        ),
        (
            "async function benchMain(){let n=0;const o={x:4,m(v){return this.x+v;}};return o.m(await Promise.resolve(++n))+n;}",
            "6",
        ),
        (
            "async function benchMain(){let n=0;return (false&&(await Promise.resolve(++n)))+n;}",
            "0",
        ),
    ] {
        check(source, expected);
    }
}

#[test]
fn iterator_close_handles_returns_throws_and_custom_array_iterators() {
    for (source, expected) in [
        (
            "function benchMain(){let n=0;const a=[1,2];a[Symbol.iterator]=function(){return {next(){return {value:4,done:false};},return(){n++;return {};}};};for(const x of a){n+=x;break;}return n;}",
            "5",
        ),
        (
            "function benchMain(){let n=0;const a={[Symbol.iterator](){return {next(){return {value:4,done:false};},return(){n++;throw 7;}};}};try{for(const x of a)throw 3;}catch(e){return e+n;}}",
            "4",
        ),
        (
            "function benchMain(){let n=0;const a={[Symbol.iterator](){return {next(){throw 3;},return(){n++;return {};}};}};try{for(const x of a)n++;}catch(e){return e+n;}}",
            "3",
        ),
        (
            "function benchMain(){let n=0;function* f(){try{yield 2;yield 3;}finally{n=4;}}function g(){for(const x of f())return x;}return g()+n;}",
            "6",
        ),
        (
            "function benchMain(){let n=0;outer:for(const x of [1,2]){for(const y of [3,4]){n++;continue outer;}}return n;}",
            "2",
        ),
    ] {
        check(source, expected);
    }
}

#[test]
fn accessors_are_effectful_and_private_names_are_lexical() {
    for (source, expected) in [
        (
            "class A{#n=0;get x(){return ++this.#n;}}function benchMain(){const a=new A();return a.x+a.x;}",
            "3",
        ),
        (
            "function benchMain(){let n=0;const o={get x(){return ++n;},set x(v){n=v;}};o.x=3;return o.x+o.x;}",
            "9",
        ),
        (
            "class A{static #x=3;static f(){return this.#x;}}class B extends A{static f(){return super.f.call(A)+2;}}function benchMain(){return B.f();}",
            "5",
        ),
        (
            "class A{#x=3;make(){return class{get(o){return o.#x;}};}}function benchMain(){const a=new A();const B=a.make();return new B().get(a);}",
            "3",
        ),
        (
            "class A{static x=1;static{this.x+=3;}y=2;}function benchMain(){return A.x+new A().y;}",
            "6",
        ),
    ] {
        check(source, expected);
    }
}

#[test]
fn bigint_power_errors_and_compound_member_assignment() {
    for (source, expected) in [
        (
            "function benchMain(){let x=3n;x**=5n;return String(x+2n**0n);}",
            "244",
        ),
        (
            "function benchMain(){try{return 2n**(-1n);}catch(e){return +(e instanceof RangeError);}}",
            "1",
        ),
        (
            "function benchMain(){try{return 2n**2;}catch(e){return +(e instanceof TypeError);}}",
            "1",
        ),
        (
            "function benchMain(){let n=0;const a={x:2};function key(){n++;return 'x';}a[key()]**=3;return a.x+n;}",
            "9",
        ),
    ] {
        check(source, expected);
    }
}

#[test]
fn awaits_preserve_argument_key_and_spread_side_effects() {
    for (source, expected) in [
        (
            "async function benchMain(){let n=0;const o={x:null};function key(){n++;return 'x';}o[key()]??=await Promise.resolve(3);o[key()]||=await Promise.resolve(9);o[key()]&&=await Promise.resolve(4);return o.x+n;}",
            "7",
        ),
        (
            "async function benchMain(){const a=2;const o={a,b:await Promise.resolve(3)};return o.a+o.b;}",
            "5",
        ),
        (
            "let n=0;const a={*[Symbol.iterator](){n=3;yield 2;}};function f(a,b){return a+b;}async function benchMain(){return f(...a,await Promise.resolve(n));}",
            "5",
        ),
        (
            "let n=0;const a={*[Symbol.iterator](){n=3;yield 2;}};async function benchMain(){const b=[...a,await Promise.resolve(n)];return b[0]+b[1];}",
            "5",
        ),
        (
            "let n=0;const a={get x(){n=3;return 2;}};async function benchMain(){const b={...a,y:await Promise.resolve(n)};return b.x+b.y;}",
            "5",
        ),
        (
            "let n=0;const a={toString(){n=3;return 'a';}};async function benchMain(){return `${a}${await Promise.resolve(n)}`;}",
            "a3",
        ),
        (
            "function fail(){throw 4;}async function f(a=fail()){return a;}function benchMain(){return f().then(x=>x,e=>e);}",
            "4",
        ),
        (
            "const o={x:3,async f(n){return this.x+await Promise.resolve(n);}};async function benchMain(){return await o.f(4);}",
            "7",
        ),
        (
            "class A{*[Symbol.iterator](){yield 2;yield 3;}}function benchMain(){return [...new A()].length;}",
            "2",
        ),
    ] {
        check(source, expected);
    }
}

#[test]
fn spread_rejects_noniterables_and_checks_iterator_results() {
    for (source, expected) in [
        (
            "function benchMain(){try{return [...{0:2,length:1}].length;}catch(e){return +(e instanceof TypeError);}}",
            "1",
        ),
        (
            "function benchMain(){const a={[Symbol.iterator](){return {next(){return 1;}};}};try{return [...a].length;}catch(e){return +(e instanceof TypeError);}}",
            "1",
        ),
        (
            "function benchMain(){let n=0;const a={get [Symbol.iterator](){n++;return function(){let i=0;return {next(){return {done:i++>0,value:2};}};};}};return [...a].length+n;}",
            "2",
        ),
        (
            "function f(a,b){this.x=a+b;}function benchMain(){return new f(...[2,3]).x;}",
            "5",
        ),
    ] {
        check(source, expected);
    }
}

#[test]
fn derived_constructor_initialization_and_return_rules() {
    for (source, expected) in [
        (
            "class A{}class B extends A{constructor(){const x=this;super();}}function benchMain(){try{return new B();}catch(e){return +(e instanceof ReferenceError);}}",
            "1",
        ),
        (
            "class A{}class B extends A{constructor(){super();super();}}function benchMain(){try{return new B();}catch(e){return +(e instanceof ReferenceError);}}",
            "1",
        ),
        (
            "class A{}class B extends A{constructor(){super();return 1;}}function benchMain(){try{return new B();}catch(e){return +(e instanceof TypeError);}}",
            "1",
        ),
        (
            "class A{}class B extends A{constructor(){return {x:4};}}function benchMain(){return new B().x;}",
            "4",
        ),
        (
            "class A{}class B extends A{constructor(){super();const f=()=>{return 3;};this.x=f();}}function benchMain(){return new B().x;}",
            "3",
        ),
        (
            "class A{get x(){return this.y;}}class B extends A{y=4;m(){return super.x;}}function benchMain(){return new B().m();}",
            "4",
        ),
    ] {
        check(source, expected);
    }
}

#[test]
fn generator_abrupt_resumes_preserve_pending_completion() {
    check(
        "function* f(){try{yield 1;}finally{yield 2;}}function benchMain(){const g=f();g.next();const a=g.return(5);const b=g.next(9);return a.value+b.value;}",
        "7",
    );
    check(
        "function* f(){try{yield 1;}catch(e){return 7;}}function benchMain(){const g=f();try{g.throw(3);}catch(e){return e+ +g.next().done;}return 0;}",
        "4",
    );
}

#[test]
fn composed_es2024_lowering_matches_node() {
    for (source, expected) in [
        // 1. async class methods using super + #private fields/methods/accessors
        (
            "class Base{#n=10;async #bump(d){const x=await Promise.resolve(d);this.#n+=x;return this.#n;}async step(d){return await this.#bump(d);}}class Sub extends Base{#mul=2;async step(d){const v=await super.step(d);return v*this.#mul;}}async function benchMain(){const s=new Sub();return await s.step(5)+await s.step(2);}",
            "64",
        ),
        // 2. for (const x of xs) await f(x) including break + IteratorClose
        (
            "async function benchMain(){let closed=0;const xs={[Symbol.iterator](){let i=0;return {next(){return i<5?{done:false,value:++i}:{done:true,value:undefined};},return(){closed++;return {done:true,value:undefined};}};}};let sum=0;for(const x of xs){const v=await Promise.resolve(x*10);sum+=v;if(x===3)break;}return sum*10+closed;}",
            "601",
        ),
        // 3. for (const x of xs) await f(x) where throwing inside body closes iterator, while throwing .value does not
        (
            "async function benchMain(){let c1=0;const a={[Symbol.iterator](){let i=0;return {next(){return i++<3?{done:false,value:i}:{done:true};},return(){c1++;return {done:true};}};}};try{for(const x of a){await Promise.resolve(x);if(x===2)throw 7;}}catch(e){}let c2=0;const b={[Symbol.iterator](){return {next(){return {done:false,get value(){throw 9;}};},return(){c2++;return {done:true};}};}};try{for(const x of b){await Promise.resolve(x);}}catch(e){}return c1*10+c2;}",
            "10",
        ),
        // 4. generators with arguments + default parameters + for..of + await
        (
            "function* gen(a=10,b=a+5){yield arguments.length;yield a+b;for(let i=0;i<arguments.length;i++)yield arguments[i];}async function benchMain(){let s=0;for(const v of gen(3)){s+=await Promise.resolve(v);}for(const v of gen(2,4,6)){s+=await Promise.resolve(v);}return s;}",
            "36",
        ),
        // 5. #private fields/methods/static privates are completely non-reflectable
        (
            "class C{#a=1;static #s=2;p=3;#m(){return this.#a+C.#s;}read(){return this.#m()+this.p;}}function benchMain(){const c=new C();return c.read()*1000+Object.getOwnPropertyNames(c).length*100+Object.getOwnPropertySymbols(c).length*10+Reflect.ownKeys(c).length;}",
            "6101",
        ),
    ] {
        check(source, expected);
    }
}

#[test]
fn review_blocker_and_major_regressions_match_node() {
    for (source, expected) in [
        // B1: static block with local variables, `this`, and `super`
        (
            "class A{static {let t=10;this.v=t+5;}}class B extends A{static {let d=7;this.w=super.v+d;}}function benchMain(){return A.v*100+B.w;}",
            "1522",
        ),
        // B3: super.m() / super.x in arrows, async methods, and generator methods WITHOUT `this`
        (
            "class A{m(){return this.val*2;}get g(){return this.val+1;}}class B extends A{val=5;async n(){await Promise.resolve();return super.m()+super.g;}*gen(){yield super.m();return super.g;}k(){return [1].map(()=>super.m())[0];}}async function benchMain(){const b=new B();const a=await b.n();const it=b.gen();const g1=it.next().value;const g2=it.next().value;return a*1000+g1*10+g2+b.k();}",
            "16116",
        ),
        // B4.1: super.m(await x) and super[yield k](yield x)
        (
            "class A{add(a,b){return this.base+a+b;}}class B extends A{base=100;async f(){return super.add(await Promise.resolve(4),await Promise.resolve(5));}*g(){return yield super[yield 'k'](yield 2,yield 3);}}async function benchMain(){const b=new B();const r1=await b.f();const it=b.g();it.next();it.next('add');it.next(10);it.next(20);const r2=it.next(99).value;return r1*1000+r2;}",
            "109099",
        ),
        // B4.2: Optional chains suspending across live temporaries (`o?.[await k]`, `o?.a[await k]`,
        // `delete o?.[await k]`, `o?.m(await x)`, `f?.(await x)`) + `(o?.m)()` receiver preservation
        (
            "async function benchMain(){const o={a:{x:3},y:4,k:5,m(v){return this.y+v;}};const f=v=>v*2;const r1=o?.[await Promise.resolve('y')];const r2=o?.a[await Promise.resolve('x')];const r3=o?.m(await Promise.resolve(6));const r4=f?.(await Promise.resolve(7));const d=delete o?.[await Promise.resolve('k')];const r5=(o?.m)(2);let bad=0;try{(null?.m)();}catch(e){bad=+(e instanceof TypeError);}return r1+r2+r3+r4+r5+ +d+('k' in o?100:0)+bad;}",
            "39",
        ),
        // B4.3: `delete obj[yield k]` and `delete obj[await k]`
        (
            "async function fa(o){return delete o[await Promise.resolve('a')];}function* fg(o){return delete o[yield 1];}async function benchMain(){const o={a:1,b:2};const d1=await fa(o);const g=fg(o);g.next();const d2=g.next('b').value;return +d1*100+ +d2*10+Object.keys(o).length;}",
            "110",
        ),
        // B4.4: `++`/`--` on computed/static/private targets when operand suspends
        (
            "class C{#f=10;async run(){const o={p:1,k:5};const getO=async()=>o;const getK=async()=>'k';const getSelf=async()=>this;const a=o[await getK()]++;const b=++(await getO())[await getK()];const c=(await getO()).p++;const d=(await getSelf()).#f++;return a*1000+b*100+c*10+d+this.#f;}}async function benchMain(){return await new C().run();}",
            "5731",
        ),
        // B4.5: Destructuring defaults containing `await`/`yield` (array, object, for..of, assignment)
        (
            "function* fg(xs){const [a=yield 10,b=yield 20]=xs;return a+b;}async function benchMain(){const g=fg([undefined,3]);g.next();const r1=g.next(7).value;const {x=await Promise.resolve(4),y=await Promise.resolve(5)}={x:undefined,y:2};let sum=0;for(const [p=await Promise.resolve(9),q] of [[undefined,1],[2,3]]){sum+=p+q;}let u=0;([u=await Promise.resolve(8)]=[undefined]);return r1*1000+(x+y)*100+sum*10+u;}",
            "10758",
        ),
        // M1: Loop/factory-evaluated classes keep distinct `super` bases and `#private` brands
        (
            "class B1{tag(){return 10;}}class B2{tag(){return 20;}}function makeLoop(){const out=[];for(const B of [B1,B2]){out.push(class extends B{#v=0;constructor(v){super();this.#v=v;}read(){return this.#v+super.tag();}static peek(o){return o.#v;}});}return out;}function benchMain(){const [C1,C2]=makeLoop();const i1=new C1(1),i2=new C2(2);let cross=0;try{C1.peek(i2);}catch(e){cross=+(e instanceof TypeError);}return i1.read()*100+i2.read()+cross*10000;}",
            "11122",
        ),
        // M3: Per-iteration `let` bindings captured by closures inside async & generator loops
        (
            "async function fa(){const fs=[];for(let i=0;i<3;i++){fs.push(()=>i);await Promise.resolve();}return fs[0]()*100+fs[1]()*10+fs[2]();}function* fg(){const fs=[];for(const x of [4,5,6]){fs.push(()=>x);yield x;}return fs[0]()*100+fs[1]()*10+fs[2]();}async function benchMain(){const a=await fa();const g=fg();g.next();g.next();g.next();const b=g.next().value;return a*1000+b;}",
            "12456",
        ),
        // M9: Field-initializer arrow using `super.m()` + base-class `super.toString()` without `extends`
        (
            "class A{m(){return this.v+1;}}class B extends A{v=9;fn=()=>super.m();}class Plain{m(){return typeof super.toString;}static s(){return typeof super.call;}}function benchMain(){const b=new B();return b.fn()*100+(new Plain().m()==='function'?10:0)+(Plain.s()==='function'?1:0);}",
            "1011",
        ),
        // Minor: `#toString` / `#__proto__` on null-prototype private record + re-entrant iterator_close
        (
            "class C{#toString=7;#__proto__=8;sum(){return this.#toString+this.#__proto__;}}function benchMain(){let closes=0;const it={[Symbol.iterator](){return {next(){return {done:false,value:1};},return(){closes++;return {done:true};}};}};for(const x of it){break;}return new C().sum()*10+closes;}",
            "151",
        ),
    ] {
        check(source, expected);
    }
}

#[test]
fn typescript_enums_namespaces_and_jsx_regressions() {
    let ts_opts = CompileOptions {
        is_typescript: true,
        filename: "test.ts".into(),
        ..Default::default()
    };
    let tsx_opts = CompileOptions {
        is_typescript: true,
        filename: "test.tsx".into(),
        ..Default::default()
    };

    // M5: TS enums — sibling references (`AB = A | B`), auto-increment after constant expr,
    // runtime reverse mapping for computed numeric members, and declaration merging
    check_options(
        "enum F{A=1,B=2,AB=A|B,Next}enum F{Extra=10}function getN(){return 42;}function getS(){return 'hi';}enum D{N=getN(),S=getS()}function benchMain(){return F.AB*1000+F.Next*100+F.Extra+(F[3]==='AB'?1:0)+(D[42]==='N'?2:0)+(D['hi']===undefined?4:0);}",
        "3417",
        &ts_opts,
    );

    // M6: TS namespaces — declaration merging (namespace+namespace, function+namespace,
    // nested `namespace A.B` merging)
    check_options(
        "namespace NS{export const a=1;}namespace NS{export const b=2;}function Fn(){return 5;}namespace Fn{export const k=7;}namespace A.B{export const x=10;}namespace A.B{export const y=20;}function benchMain(){return NS.a+NS.b+Fn()+Fn.k+A.B.x+A.B.y;}",
        "45",
        &ts_opts,
    );

    // M4 + B4.6: JSX lexical `React`, inline whitespace preservation, multi-line whitespace
    // collapsing, HTML entity decoding, spread children, and async suspending props/children
    check_options(
        "async function benchMain(){const React={Fragment:'FRAG',createElement(tag,props){const kids=[];for(let i=2;i<arguments.length;i++)kids.push(arguments[i]);return JSON.stringify([tag,props,kids]);}};const items=['x','y'];const a=<div>Hello {await Promise.resolve('world')} &amp; &#65;</div>;const b=<span a={await Promise.resolve(1)} b={await Promise.resolve(2)}>{...items}</span>;const c=<>\n  foo\n  bar\n</>;return a+'|'+b+'|'+c;}",
        "[\"div\",null,[\"Hello \",\"world\",\" & A\"]]|[\"span\",{\"a\":1,\"b\":2},[\"x\",\"y\"]]|[\"FRAG\",null,[\"foo bar\"]]",
        &tsx_opts,
    );
}

#[test]
fn object_literal_proto_spread_and_tagged_template_regressions() {
    // 1. Object-literal method named __proto__ creates an own property instead of mutating [[Prototype]].
    check(
        r#"
        async function benchMain() {
            const p = { fromP: 7 };
            const m = { __proto__() { return 12; } };
            const am = { async __proto__() { return 34; } };
            const gm = { *__proto__() { yield 56; } };
            const __proto__ = p;
            const sh = { __proto__ };
            const comp = { ["__proto__"]: p };
            const colon = { __proto__: p };
            const colonStr = { "__proto__": p };
            const both = { __proto__: p, __proto__() { return 99; } };
            const resM = { a: await 1, __proto__() { return 12; } };
            const resC = { a: await 1, __proto__: await Promise.resolve(p) };
            return JSON.stringify([
                Object.hasOwn(m, "__proto__"),
                Object.getPrototypeOf(m) === Object.prototype,
                m.__proto__(),
                Object.hasOwn(am, "__proto__"),
                Object.getPrototypeOf(am) === Object.prototype,
                await am.__proto__(),
                Object.hasOwn(gm, "__proto__"),
                gm.__proto__().next().value,
                Object.hasOwn(sh, "__proto__"),
                Object.getPrototypeOf(sh) === Object.prototype,
                Object.hasOwn(comp, "__proto__"),
                Object.getPrototypeOf(comp) === Object.prototype,
                Object.hasOwn(colon, "__proto__"),
                Object.getPrototypeOf(colon) === p,
                Object.hasOwn(colonStr, "__proto__"),
                Object.getPrototypeOf(colonStr) === p,
                Object.hasOwn(both, "__proto__"),
                Object.getPrototypeOf(both) === p,
                both.__proto__(),
                Object.hasOwn(resM, "__proto__"),
                Object.getPrototypeOf(resM) === Object.prototype,
                resM.__proto__(),
                Object.hasOwn(resC, "__proto__"),
                Object.getPrototypeOf(resC) === p,
            ]);
        }
        "#,
        "[true,true,12,true,true,34,true,56,true,true,true,true,false,true,false,true,true,true,99,true,true,12,false,true]",
    );

    // 2. Object spread performs CopyDataProperties (never invokes an existing setter).
    check(
        r#"
        async function benchMain() {
            let n = 0;
            const o = { set total(v) { n++; }, ...{ total: 12 } };
            const d = Object.getOwnPropertyDescriptor(o, "total");
            let n2 = 0;
            const o2 = { set total(v) { n2++; }, ...(await Promise.resolve({ total: 24 })) };
            const d2 = Object.getOwnPropertyDescriptor(o2, "total");
            function* gen() {
                let n3 = 0;
                const o3 = { set total(v) { n3++; }, ...(yield 1) };
                return [n3, o3.total, Object.getOwnPropertyDescriptor(o3, "total").writable];
            }
            const it = gen();
            it.next();
            const g3 = it.next({ total: 36 }).value;
            return JSON.stringify([n, o.total, d.writable, n2, o2.total, d2.writable, ...g3]);
        }
        "#,
        "[0,12,true,0,24,true,0,36,true]",
    );

    // 3 & 4. Tagged template receiver through parentheses + suspending substitutions in async/generator.
    check(
        r#"
        async function benchMain() {
            const tag = (s, v) => v + 1;
            const o = {
                base: 10,
                tag(s, ...vals) {
                    return [this === o, s.join("|"), vals.reduce((a, b) => a + b, this.base)];
                },
            };
            const syncRes = [
                o.tag`x`[0],
                (o.tag)`x`[0],
                ((o.tag))`x`[0],
                (o["tag"])`x`[0],
                (o?.tag)`x`[0],
                (0, o.tag)`x`[0],
            ];
            const a1 = tag`v=${await 4}`;
            const a2 = (o.tag)`a${await 4}b${await 5}c`;
            const a3 = (o[await Promise.resolve("tag")])`p${await 2}q${await 3}r`;
            const a4 = ((await Promise.resolve(o)).tag)`m${await 7}`;
            const outer = (s, a, b) => `${s[0]}[${a}]${s[1]}[${b}]${s[2]}`;
            const a5 = outer`L${tag`${await 4}`}M${await 9}R`;
            function* gen() {
                const r1 = tag`g=${yield 1}`;
                const r2 = (o.tag)`x${yield 2}y${yield 3}z`;
                return [r1, r2];
            }
            const it = gen();
            it.next();
            it.next(4);
            it.next(6);
            const g = it.next(7).value;
            return JSON.stringify({ syncRes, a1, a2, a3, a4, a5, g });
        }
        "#,
        r#"{"syncRes":[true,true,true,true,true,false],"a1":5,"a2":[true,"a|b|c",19],"a3":[true,"p|q|r",15],"a4":[true,"m|",17],"a5":"L[5]M[9]R","g":[5,[true,"x|y|z",23]]}"#,
    );

    // 4b. TypeScript wrapper around parenthesized member tag preserves receiver.
    let ts_opts = CompileOptions {
        is_typescript: true,
        filename: "test.ts".into(),
        ..Default::default()
    };
    check_options(
        r#"
        async function benchMain() {
            const o = { tag(s: TemplateStringsArray, v: number) { return (this === o ? 100 : 0) + v; } };
            return (o.tag as any)`${1}` + ((o["tag"]!))`${await 2}`;
        }
        "#,
        "203",
        &ts_opts,
    );
}

#[test]
fn async_arrow_inside_async_method_captures_lexical_this() {
    check(
        r#"
        class Boxed {
            constructor(v) {
                this.v = v;
            }
            async doubleAsync(x) {
                return (await Promise.resolve(x)) + this.v;
            }
            async runNested(items) {
                const runOne = async (item) => {
                    const inner = async () => await this.doubleAsync(item);
                    return await inner();
                };
                return await Promise.all(items.map(runOne));
            }
        }
        async function benchMain() {
            const b = new Boxed(10);
            const res = await b.runNested([1, 2, 3]);
            return res.join(",");
        }
        "#,
        "11,12,13",
    );
}
