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
}
