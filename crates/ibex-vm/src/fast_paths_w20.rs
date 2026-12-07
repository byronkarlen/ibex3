//! Wave 20 (`LLP 0007.022`) regression & GC-stress tests:
//! 1. Pure-C `PromiseResolve` (`BoundCallback(160)`) & plain-object `AwaitPromiseThen(572)`
//! 2. Extensible-dict `PIC_ABSENT` in `by_val_get` with O(1) bucket invalidation
//! 3. Pure-C `ObjectRest(407)` shape-transition cache & guarded `Array.prototype.reduce(cb, init)` inlining
//! 4. Fast bool/null/undefined `ToNumber` in `NUM_BINOP` / `OP_ADD` & inline 2/3-arg `Math.min` / `Math.max`
//!
//! @ref LLP 0007.022#3-verification-plan — Wave 20 regression & GC-stress verification

#[cfg(test)]
mod tests {
    use crate::{Vm, VmConfig};
    use ibex_compile::{CompileOptions, compile_source};
    use ibex_value::Value;

    fn run_vm(src: &str, gc_stress: bool) -> (Vm, Value) {
        let ibc = compile_source(src, &CompileOptions::default()).expect("compile");
        let cfg = VmConfig {
            lockdown: false,
            ..VmConfig::default()
        };
        let mut vm = Vm::new(cfg).expect("vm");
        vm.heap.gc_stress = gc_stress;
        vm.state.gc_stress = u32::from(gc_stress);
        vm.run_module(ibc).expect("run");
        let a = vm.roots.atoms.intern("__out");
        let g = Value::from_object(vm.roots.intrinsics.global_obj);
        let res = crate::object::get_prop_by_atom(&mut vm, g, a);
        (vm, res)
    }

    #[test]
    fn wave20_promise_resolve_dict_absent_object_rest_reduce_and_numbinop() {
        let src = r#"
            // 1. Extensible-dict PIC_ABSENT + O(1) bucket invalidation (PUT_BY_VAL, PUT_BY_ID, defineProperty)
            const dnull = Object.create(null);
            for (let i = 0; i < 12; i++) dnull["k" + i] = i;
            delete dnull.k2;
            let missNull = 0;
            for (let i = 0; i < 10; i++) {
                if (dnull["absentA"] === undefined) missNull++;
                if (dnull["absentB"] === undefined) missNull++;
                if (dnull["absentC"] === undefined) missNull++;
            }
            dnull["absentA"] = 101;
            dnull.absentB = 202;
            Object.defineProperty(dnull, "absentC", { value: 303, enumerable: true, configurable: true });
            const dictAfterAdd = [dnull["absentA"], dnull["absentB"], dnull["absentC"]];

            const dplain = {};
            for (let i = 0; i < 12; i++) dplain["p" + i] = i;
            delete dplain.p1;
            let missPlain = 0;
            for (let i = 0; i < 8; i++) {
                if (dplain["protoMiss"] === undefined) missPlain++;
            }
            Object.prototype.protoMiss = 888;
            const dictProtoAfter = dplain["protoMiss"];
            delete Object.prototype.protoMiss;

            // 2. Pure-C ObjectRest(407) shape-transition cache + edge cases
            let restSum = 0;
            for (let i = 0; i < 30; i++) {
                const props = { className: "c", children: "ch", key: "k", a: i, b: i * 2, c: 3 };
                const { className, children, key, ...rest } = props;
                restSum += rest.a + rest.b + rest.c + (className.length === 1 ? 0 : 100);
            }
            const { a: _a, ...emptyRest } = { a: 1 };
            const emptyRestKeys = Object.keys(emptyRest).length;
            let getterHits = 0;
            const withGetter = { a: 1, get b() { getterHits++; return 7; } };
            const { a: _ga, ...getterRest } = withGetter;
            let nullDestrThrew = false;
            try { const { ..._nr } = null; } catch (e) { nullDestrThrew = e instanceof TypeError; }

            // 3. Guarded Array.prototype.reduce(cb, init) inlining + bailouts
            const nums = [2, 5, 1, 9, 4];
            const rSum = nums.reduce((acc, x) => acc + x, 0);
            const rMax = nums.reduce((m, v) => (v > m ? v : m), -1);
            const rIdx = nums.reduce((acc, x, i) => acc + x * i, 10);
            const rEmpty = [].reduce((acc, x) => acc + x, 77);
            const rObj = ["x", "y"].reduce((o, k) => ({ ...o, [k]: 1 }), {});
            // Holey array bailout: must skip hole
            const holey = [3, , 7];
            let holeReduceSteps = 0;
            const rHoley = holey.reduce((acc, x) => (holeReduceSteps++, acc + x), 0);
            // Array.prototype.reduce override bailout
            const origReduce = Array.prototype.reduce;
            let customReduceCalls = 0;
            Array.prototype.reduce = function(fn, init) {
                customReduceCalls++;
                return origReduce.call(this, fn, init);
            };
            const rCustom = [1, 2].reduce((a, b) => a + b, 5);
            Array.prototype.reduce = origReduce;
            // null.reduce(cb, sideEffect()) must throw TypeError BEFORE evaluating init
            let sideEff = 0;
            let nullReduceThrew = false;
            try {
                const z = null;
                z.reduce((a, b) => a + b, (sideEff++, 0));
            } catch (e) {
                nullReduceThrew = e instanceof TypeError;
            }

            // 4. Fast bool/null/undefined ToNumber in NUM_BINOP / OP_ADD & inline 2/3-arg Math.min/max
            let boolSum = 0;
            for (let i = 0; i < 20; i++) {
                const diff = (i & 1) !== 0;
                boolSum += +diff + (diff - 0) + (true + 1) + (false + 2) + (null - 1);
            }
            const unops = [+true, +false, +null, Number.isNaN(+undefined), -true, ~false, "s" + true];
            const mm = [
                Math.min(5, 2, 8),
                Math.max(5, 2, 8),
                Math.min(3, 1),
                Math.max(3, 1),
                Object.is(Math.min(0, -0), -0),
                Object.is(Math.max(-0, 0), 0),
                Object.is(Math.min(1, -0, 0), -0),
                Number.isNaN(Math.min(1, NaN, 2)),
                Number.isNaN(Math.max(1, 2, NaN)),
            ];

            // 5. Pure-C PromiseResolve (BoundCallback 160) & plain-object AwaitPromiseThen (572)
            globalThis.__w20_async = null;
            let evilThenReads = 0;
            const evilThenable = { get then() { evilThenReads++; return (res) => res(999); } };
            async function* genObjects(n) {
                for (let i = 0; i < n; i++) {
                    await Promise.resolve();
                    yield { tag: "ev", seq: i };
                }
            }
            async function runAsync() {
                // One-shot guard: second resolve(evilThenable) and reject(evilThenable) must NOT touch .then
                const p1 = new Promise((resolve, reject) => {
                    resolve({ ok: 1 });
                    resolve(evilThenable);
                    reject(evilThenable);
                });
                const v1 = await p1;
                // Real thenable must still bail to Rust and invoke .then
                let goodThenCalled = 0;
                const p2 = new Promise((resolve) => {
                    resolve({ then(r) { goodThenCalled++; r(42); } });
                });
                const v2 = await p2;
                // Self-resolution cycle must reject with TypeError
                let selfRes;
                const pSelf = new Promise((r) => { selfRes = r; });
                selfRes(pSelf);
                let selfTypeErr = false;
                try { await pSelf; } catch (e) { selfTypeErr = e instanceof TypeError; }
                // Child promise chain (.then) must still settle child properly
                const pChain = new Promise((r) => r(10)).then((x) => x + 5);
                const vChain = await pChain;
                // Async generator yielding plain non-thenable objects
                let genSum = 0;
                for await (const item of genObjects(25)) {
                    genSum += item.seq;
                }
                globalThis.__w20_async = JSON.stringify({
                    v1Ok: v1.ok,
                    evilThenReads,
                    goodThenCalled,
                    v2,
                    selfTypeErr,
                    vChain,
                    genSum,
                });
            }
            runAsync();

            globalThis.__out = JSON.stringify({
                missNull,
                dictAfterAdd,
                missPlain,
                dictProtoAfter,
                restSum,
                emptyRestKeys,
                getterHits,
                getterB: getterRest.b,
                nullDestrThrew,
                rSum,
                rMax,
                rIdx,
                rEmpty,
                rObjX: rObj.x,
                rObjY: rObj.y,
                holeReduceSteps,
                rHoley,
                customReduceCalls,
                rCustom,
                sideEff,
                nullReduceThrew,
                boolSum,
                unops,
                mm,
            });
        "#;
        let expected = r#"{"missNull":30,"dictAfterAdd":[101,202,303],"missPlain":8,"dictProtoAfter":888,"restSum":1395,"emptyRestKeys":0,"getterHits":1,"getterB":7,"nullDestrThrew":true,"rSum":21,"rMax":9,"rIdx":60,"rEmpty":77,"rObjX":1,"rObjY":1,"holeReduceSteps":2,"rHoley":10,"customReduceCalls":1,"rCustom":8,"sideEff":0,"nullReduceThrew":true,"boolSum":80,"unops":[1,0,0,true,-1,-1,"strue"],"mm":[2,8,1,3,true,true,true,true,true]}"#;
        let expected_async = r#"{"v1Ok":1,"evilThenReads":0,"goodThenCalled":1,"v2":42,"selfTypeErr":true,"vChain":15,"genSum":300}"#;
        for gc_stress in [false, true] {
            let (mut vm, val) = run_vm(src, gc_stress);
            assert_eq!(vm.format_value(val), expected, "sync gc_stress={gc_stress}");
            let a = vm.roots.atoms.intern("__w20_async");
            let g = Value::from_object(vm.roots.intrinsics.global_obj);
            let async_res = crate::object::get_prop_by_atom(&mut vm, g, a);
            assert_eq!(
                vm.format_value(async_res),
                expected_async,
                "async gc_stress={gc_stress}"
            );
        }
    }

    #[test]
    fn wave22_dataview_flag_map_subclass_sym_and_gen_proto_fast_paths() {
        let src = r#"
            // 1. FLAG_DATAVIEW exactness across normal, mutated-shape, null-proto, plain objs
            const ab = new ArrayBuffer(16);
            const dv1 = new DataView(ab);
            const dv2 = new DataView(ab, 4, 8);
            dv2.extraProp = 123;
            Object.setPrototypeOf(dv2, null);
            const u8 = new Uint8Array(ab);
            const plain1 = { a: 1, b: 2 };
            const plain2 = Object.create(null);
            plain2.x = 9;
            let ivHits = 0;
            for (let i = 0; i < 40; i++) {
                if (ArrayBuffer.isView(dv1) && ArrayBuffer.isView(dv2) && ArrayBuffer.isView(u8)
                    && !ArrayBuffer.isView(plain1) && !ArrayBuffer.isView(plain2)
                    && !ArrayBuffer.isView(ab) && !ArrayBuffer.isView({}) && !ArrayBuffer.isView(null)) {
                    ivHits++;
                }
            }

            // 2. Map/Set subclass [Symbol.iterator] mega_get + prototype override invalidation
            class AccMap extends Map {
                add(k, v) { this.set(k, (this.get(k) || 0) + v); }
            }
            class AccSet extends Set {}
            const am = new AccMap();
            am.add("a", 3); am.add("b", 7);
            const as = new AccSet([10, 20]);
            let mapSum = 0, setSum = 0;
            for (let i = 0; i < 20; i++) {
                for (const [, v] of am) mapSum += v;
                for (const v of as) setSum += v;
            }
            AccMap.prototype[Symbol.iterator] = function* () { yield ["z", 100]; };
            let mapAfter = 0;
            for (const [, v] of am) mapAfter += v;

            // 3. Pure-C SetGeneratorProto(503) cache + mutated .prototype & non-object fallback
            function* gen(x) { yield x; yield x + 1; }
            let genSum = 0;
            let protoOk = 0;
            for (let i = 0; i < 30; i++) {
                const it = gen(i);
                if (Object.getPrototypeOf(it) === gen.prototype) protoOk++;
                for (const v of it) genSum += v;
            }
            const customProto = Object.create(Object.getPrototypeOf(gen.prototype));
            customProto.tag = 77;
            gen.prototype = customProto;
            const itCustom = gen(5);
            const customTag = itCustom.tag;
            let customSum = 0;
            for (const v of itCustom) customSum += v;
            gen.prototype = 42; // non-object fallback -> %GeneratorPrototype%
            const itFallback = gen(9);
            let fallbackSum = 0;
            for (const v of itFallback) fallbackSum += v;

            // 4. i16 PutByVal cache across 4K buckets
            const idxObj = {};
            for (let i = 0; i < 40; i++) idxObj[i] = i * 2;
            let idxSum = 0;
            for (let i = 0; i < 40; i++) idxSum += idxObj[i];

            globalThis.__out = JSON.stringify({
                ivHits, mapSum, setSum, mapAfter, genSum, protoOk, customTag, customSum, fallbackSum, idxSum
            });
        "#;
        let expected = r#"{"ivHits":40,"mapSum":200,"setSum":600,"mapAfter":100,"genSum":900,"protoOk":30,"customTag":77,"customSum":11,"fallbackSum":19,"idxSum":1560}"#;
        for gc_stress in [false, true] {
            let (mut vm, val) = run_vm(src, gc_stress);
            assert_eq!(vm.format_value(val), expected, "w22 gc_stress={gc_stress}");
        }
    }

    #[test]
    fn wave23_minor_gc_tenured_cache_and_pic_survival() {
        let src = r#"
            const dict = Object.create(null);
            dict.alpha = 11;
            dict.beta = 22;
            class MyMap extends Map {}
            const mm = new MyMap([["x", 3], ["y", 7]]);
            const objMap = new Map();
            const objSet = new Set();
            const objKeys = [];
            for (let i = 0; i < 12; i++) {
                const k = { id: i };
                objKeys.push(k);
                objMap.set(k, i * 10);
                objSet.add(k);
            }
            function* g(n) { yield n; yield n + 1; }
            const freshProto = { tag: 5 };
            const child = Object.create(freshProto);
            child.own = 2;

            function churnNursery(n) {
                let s = 0;
                let last = null;
                for (let i = 0; i < n; i++) {
                    const tmp = [i, i + 1, i + 2, i + 3];
                    last = tmp;
                    s += last[0];
                }
                return s;
            }

            // Phase 1: warm caches and promote prototypes + object keys via initial minor GC.
            let total = 0;
            for (let i = 0; i < 40; i++) {
                total += (dict["alpha"] || 0) + (dict["missing_key"] || 0) + child.tag + child.own;
                const dynKey = "dyn_" + (i & 3);
                dict[dynKey] = i;
                total += dict[dynKey];
                total += objMap.get(objKeys[i % objKeys.length]) || 0;
                total += objSet.has(objKeys[i % objKeys.length]) ? 1 : 0;
                for (const [, v] of mm) total += v;
                for (const v of g(i & 3)) total += v;
                const { a, ...rest } = { a: 1, b: 2, c: 3 };
                total += a + rest.b + rest.c;
            }
            churnNursery(10000);

            // Phase 2: re-warm tenured entries and force multiple minor GCs while verifying
            // tenured caches + object-key collections stay valid and nursery entries never dangle.
            for (let r = 0; r < 6; r++) {
                churnNursery(10000);
                for (let i = 0; i < 30; i++) {
                    total += (dict["alpha"] || 0) + (dict["beta"] || 0) + (dict["missing_key"] || 0);
                    total += child.tag + child.own;
                    const dynKey = "dyn_" + (i & 3);
                    total += dict[dynKey];
                    total += objMap.get(objKeys[i % objKeys.length]) || 0;
                    total += objSet.has(objKeys[i % objKeys.length]) ? 1 : 0;
                    for (const [, v] of mm) total += v;
                    for (const v of g(2)) total += v;
                    const { a, ...rest } = { a: 1, b: 4, c: 5 };
                    total += a + rest.b + rest.c;
                }
            }
            // Mutate prototype after minor GCs to confirm epoch invalidation still works.
            freshProto.tag = 99;
            total += child.tag;
            globalThis.__out = String(total);
        "#;
        let run_small_nursery = |gc_stress: bool| {
            let ibc = compile_source(src, &CompileOptions::default()).expect("compile");
            let cfg = VmConfig {
                lockdown: false,
                max_heap_bytes: 2 * 1024 * 1024, // 256 KiB nursery -> deterministic minor GCs
                ..VmConfig::default()
            };
            let mut vm = Vm::new(cfg).expect("vm");
            vm.heap.gc_stress = gc_stress;
            vm.state.gc_stress = u32::from(gc_stress);
            vm.run_module(ibc).expect("run");
            let a = vm.roots.atoms.intern("__out");
            let g = Value::from_object(vm.roots.intrinsics.global_obj);
            let val = crate::object::get_prop_by_atom(&mut vm, g, a);
            (vm, val)
        };
        let (mut vm0, val0) = run_small_nursery(false);
        let out0 = vm0.format_value(val0);
        assert!(vm0.heap.minor_gcs >= 3, "expected >= 3 minor GCs, got {}", vm0.heap.minor_gcs);
        // Verify that tenured-only minor GCs do NOT bump proto_epoch:
        // record proto_epoch after promotion, then churn nursery again.
        let epoch_before = vm0.shapes.proto_epoch;
        let minors_before = vm0.heap.minor_gcs;
        let majors_before = vm0.heap.major_gcs;
        let churn = compile_source(
            "let s = 0; let last = null; for (let i = 0; i < 12000; i++) { const o = [i, i + 1]; last = o; s += last[0]; } globalThis.__c = s;",
            &CompileOptions::default(),
        )
        .expect("compile churn");
        vm0.run_module(churn).expect("run churn");
        assert!(vm0.heap.minor_gcs > minors_before, "churn must trigger >= 1 minor GC");
        if vm0.heap.major_gcs == majors_before {
            assert_eq!(
                vm0.shapes.proto_epoch, epoch_before,
                "tenured-only minor GC must not bump proto_epoch"
            );
        }
        let (mut vm1, val1) = run_small_nursery(true);
        let out1 = vm1.format_value(val1);
        assert_eq!(out0, out1, "gc_stress=true must match gc_stress=false");
    }

    #[test]
    fn wave24_copy_data_props_assign_overflow_synth_pics_and_fp_index() {
        let src = r#"
            // 1. CopyDataProperties(574) + Object.assign overflow caching & non-writable guard
            const eight = { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8 };
            const srcOv = {};
            for (const k of ["p1", "p2", "p3", "p4", "p5", "p6"]) srcOv[k] = k.length;
            let assignSum = 0;
            for (let i = 0; i < 30; i++) {
                const c1 = Object.assign({}, eight, { h: i });
                const c2 = { ...eight, ...(i % 2 === 0 && { extra: 9 }), ...false, ...42, ...null, ...undefined };
                const c3 = { ...srcOv, z: 1 };
                assignSum += c1.a + c1.h + c2.e + (c2.extra || 0) + c3.p6 + c3.z;
            }
            const strSpread = { ..."hi" };
            // Non-writable own property: CopyDataProperties overwrites configurable non-writable,
            // but MUST NOT poison assign_cache so Object.assign still throws TypeError!
            const roSrc = { x: 10 };
            let roThrew = 0;
            for (let i = 0; i < 4; i++) {
                const roDst = {};
                Object.defineProperty(roDst, "x", { value: 1, writable: false, enumerable: true, configurable: true });
                const roCopy = { ...roDst, ...roSrc };
                assignSum += roCopy.x;
                const roDst2 = {};
                Object.defineProperty(roDst2, "x", { value: 1, writable: false, enumerable: true, configurable: true });
                try { Object.assign(roDst2, roSrc); } catch (_) { roThrew++; }
            }

            // 2. Boolean / Symbol / polymorphic Closure PIC + mega_get + prototype invalidation
            const symA = Symbol.for("w24.a");
            const symB = Symbol("w24.desc");
            const fns = [
                function f0() {}, function f1() {}, function f2() {},
                function f3() {}, function f4() {}, function f5() {},
            ];
            fns[0].p0 = 1; fns[1].p1 = 2; fns[2].p2 = 3; fns[3].p3 = 4; fns[4].p4 = 5; fns[5].p5 = 6;
            fns[5].defaultProps = 77;
            let picSum = 0;
            for (let i = 0; i < 20; i++) {
                const bv = (i & 1) === 0;
                if (bv.then === undefined) picSum += 1;
                if (symA.defaultProps === undefined) picSum += 1;
                if (symB.description === "w24.desc") picSum += 1;
                const fn = fns[i % fns.length];
                picSum += fn.defaultProps || 0;
            }
            Boolean.prototype.__w24 = 33;
            Symbol.prototype.__w24 = 44;
            const protoMut = (true).__w24 + symA.__w24;
            delete Boolean.prototype.__w24;
            delete Symbol.prototype.__w24;

            // 3. Hardware FP-to-u32 index decode edge cases (+0, -0, 0.5, -1, NaN, Infinity, 2^31-1)
            const arr = [10, 20, 30];
            const ta = new Float64Array([1.5, 2.5, 3.5]);
            const str = "xyz";
            const negZero = -0.0;
            arr[negZero] = 11;
            ta[negZero] = 1.25;
            const idxChecks = [
                arr[0], arr[negZero], arr[0.5], arr[-1], arr[NaN], arr[Infinity], arr[2147483647],
                ta[0], ta[negZero], ta[0.5], ta[-1], ta[NaN],
                str[0], str[negZero], str[0.5], str[-1], str[NaN],
            ].map((v) => String(v)).join(",");

            // 4. Zero-Mov for..of Map.entries() + destructuring + pure numeric CallProp1/2
            const mp = new Map([["k1", 10], ["k2", 20], ["k3", 30]]);
            let iterSum = 0;
            for (let r = 0; r < 10; r++) {
                for (const [k, v] of mp.entries()) {
                    iterSum += k.length + Math.abs(v - r) + Math.min(r + 1, v - 1);
                }
            }

            globalThis.__out = JSON.stringify({
                assignSum, strSpread, roThrew, picSum, protoMut, idxChecks, iterSum,
            });
        "#;
        let expected = r#"{"assignSum":880,"strSpread":{"0":"h","1":"i"},"roThrew":4,"picSum":291,"protoMut":77,"idxChecks":"11,11,undefined,undefined,undefined,undefined,undefined,1.25,1.25,undefined,undefined,undefined,x,x,undefined,undefined,undefined","iterSum":689}"#;
        for gc_stress in [false, true] {
            let (mut vm, val) = run_vm(src, gc_stress);
            assert_eq!(vm.format_value(val), expected, "w24 gc_stress={gc_stress}");
        }
    }
}
