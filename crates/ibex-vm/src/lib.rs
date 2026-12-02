//! Ibex 3 JavaScript / TypeScript virtual machine runtime (`ibex-vm`).
//!
//! Zero parser/compiler (`oxc`) dependencies in the default runtime build so the stripped
//! `ibex3` binary stays tiny (< 1 MiB) and boots faster than Hermes.
//!
//! @ref LLP 0001#3-core-vm-architecture — ibex3 VM runtime

pub mod abi;
pub mod builtins;
pub mod intrinsics;
pub mod json;
pub mod object;
pub mod shape;
pub mod slow;
pub mod string;
pub mod vm;

pub use builtins::make_host_cap_fn;
pub use vm::{Vm, VmConfig, VmError};

#[cfg(test)]
mod tests {
    use super::*;
    use ibex_bc::{Emitter, ExceptionHandler, FuncBuild, LiteralConst, ModuleBuilder, Opcode};
    use ibex_value::{HostCap, Value};
    use std::sync::{Arc, Mutex};

    #[test]
    fn tight_numeric_loop_and_inc_and_jless() {
        // Compute sum_{i=0}^{9999} i = 49995000 using IncAndJLessN
        let mut mb = ModuleBuilder::new();
        let name = mb.intern_string("main");
        let mut e = Emitter::new();
        e.emit_u8(Opcode::LoadZero, 0); // r0 = sum = 0
        e.emit_u8(Opcode::LoadZero, 1); // r1 = i = 0
        e.emit_u8_i32(Opcode::LoadI32, 2, 10_000); // r2 = 10000
        let loop_top = e.pos();
        e.emit_u8_u8_u8(Opcode::AddN, 0, 0, 1); // sum += i
        let (inc_start, inc_patch) = e.emit_jcond2(Opcode::IncAndJLessN, 1, 2);
        e.patch_i16(inc_start, inc_patch, loop_top);
        e.emit_u8(Opcode::Ret, 0);

        let fid = mb.add_function(FuncBuild {
            name_str: name,
            num_regs: 4,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: e.finish(),
            handlers: vec![],
        });
        mb.set_entry(fid as u32);
        let bytes = mb.finish();

        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let res = vm.run_module(bytes).unwrap();
        assert_eq!(res.as_f64(), Some(49_995_000.0));
    }

    #[test]
    fn four_shape_pic_dot_product_and_object_templates() {
        // Allocate 4 different object shapes via NewObjectWithBuffer + PutOwnBySlot,
        // then sum o.x * o.y + o.z across a loop exercising a 4-entry polymorphic IC!
        let mut mb = ModuleBuilder::new();
        let s_main = mb.intern_string("main");
        let s_x = mb.intern_string("x");
        let s_y = mb.intern_string("y");
        let s_z = mb.intern_string("z");
        let s_a = mb.intern_string("a");
        let s_b = mb.intern_string("b");

        let t0 = mb.add_obj_template(vec![
            (s_x, LiteralConst::F64(2.0)),
            (s_y, LiteralConst::F64(3.0)),
            (s_z, LiteralConst::F64(4.0)),
        ]);
        let t1 = mb.add_obj_template(vec![
            (s_a, LiteralConst::F64(0.0)),
            (s_x, LiteralConst::F64(5.0)),
            (s_y, LiteralConst::F64(6.0)),
            (s_z, LiteralConst::F64(7.0)),
        ]);
        let t2 = mb.add_obj_template(vec![
            (s_b, LiteralConst::F64(0.0)),
            (s_a, LiteralConst::F64(0.0)),
            (s_x, LiteralConst::F64(8.0)),
            (s_y, LiteralConst::F64(9.0)),
            (s_z, LiteralConst::F64(10.0)),
        ]);
        let t3 = mb.add_obj_template(vec![
            (s_z, LiteralConst::F64(1.0)),
            (s_y, LiteralConst::F64(2.0)),
            (s_x, LiteralConst::F64(3.0)),
        ]);

        let mut e = Emitter::new();
        e.emit_u8_u16(Opcode::NewArray, 0, 4); // r0 = arr
        for (i, t) in [t0, t1, t2, t3].into_iter().enumerate() {
            e.emit_u8_u16(Opcode::NewObjectWithBuffer, 1, t);
            e.emit_u8_i8(Opcode::LoadI8, 2, i as i8);
            e.emit_u8_u8_u8(Opcode::PutByVal, 0, 2, 1);
        }
        e.emit_u8(Opcode::LoadZero, 3); // r3 = acc
        e.emit_u8(Opcode::LoadZero, 4); // r4 = i
        e.emit_u8_i32(Opcode::LoadI32, 5, 400); // r5 = 400 iterations
        let top = e.pos();
        e.emit_u8_u8_i8(Opcode::BitAndI8N, 6, 4, 3); // r6 = i & 3
        e.emit_u8_u8_u8(Opcode::GetByVal, 7, 0, 6); // r7 = arr[i & 3]
        e.emit_u8_u8_u16_u8(Opcode::GetById, 8, 7, s_x as u16, 0);
        e.emit_u8_u8_u16_u8(Opcode::GetById, 9, 7, s_y as u16, 1);
        e.emit_u8_u8_u16_u8(Opcode::GetById, 10, 7, s_z as u16, 2);
        e.emit_u8_u8_u8(Opcode::MulN, 8, 8, 9);
        e.emit_u8_u8_u8(Opcode::AddN, 8, 8, 10);
        e.emit_u8_u8_u8(Opcode::AddN, 3, 3, 8);
        let (js, jp) = e.emit_jcond2(Opcode::IncAndJLessN, 4, 5);
        e.patch_i16(js, jp, top);
        e.emit_u8(Opcode::Ret, 3);

        let fid = mb.add_function(FuncBuild {
            name_str: s_main,
            num_regs: 12,
            num_params: 0,
            num_ics: 3,
            num_upvalues: 0,
            flags: 0,
            code: e.finish(),
            handlers: vec![],
        });
        mb.set_entry(fid as u32);
        let bytes = mb.finish();

        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let res = vm.run_module(bytes).unwrap();
        // Each 4-item cycle: (2*3+4) + (5*6+7) + (8*9+10) + (3*2+1) = 10 + 37 + 82 + 7 = 136; * 100 = 13600
        assert_eq!(res.as_f64(), Some(13_600.0));
    }

    #[test]
    fn closure_upvalues_calls_and_try_catch() {
        // inner(x): loads upval cell c0, adds x, stores back, returns new val
        // main(): c = cell(10); fn = closure(inner, [c]); fn(5); try { throw fn(7); } catch (e) { return e; }
        let mut mb = ModuleBuilder::new();
        let s_inner = mb.intern_string("inner");
        let s_main = mb.intern_string("main");

        let mut ei = Emitter::new();
        ei.emit_u8_u8(Opcode::GetUpval, 1, 0); // r1 = cell
        ei.emit_u8_u8(Opcode::LoadCell, 2, 1); // r2 = *cell
        ei.emit_u8_u8_u8(Opcode::Add, 2, 2, 0); // r2 += arg0
        ei.emit_u8_u8(Opcode::StoreCell, 1, 2); // *cell = r2
        ei.emit_u8(Opcode::Ret, 2);
        let inner_id = mb.add_function(FuncBuild {
            name_str: s_inner,
            num_regs: 4,
            num_params: 1,
            num_ics: 0,
            num_upvalues: 1,
            flags: 0,
            code: ei.finish(),
            handlers: vec![],
        });

        let mut em = Emitter::new();
        em.emit_u8_i8(Opcode::LoadI8, 0, 10);
        em.emit_u8_u8(Opcode::NewCell, 1, 0); // r1 = cell(10)
        em.emit_u8_u16_u8(Opcode::NewClosure, 2, inner_id, 1);
        em.emit_u8_u8_u8(Opcode::SetClosureUpval, 2, 0, 1);
        // Call fn(5): base=3 -> r3=callee, r4=this, r5=5
        em.emit_u8_u8(Opcode::Mov, 3, 2);
        em.emit_u8(Opcode::LoadUndef, 4);
        em.emit_u8_i8(Opcode::LoadI8, 5, 5);
        em.emit_u8_u8_u8(Opcode::Call, 6, 3, 1);
        // try { Call fn(7); throw result } catch (r7) { return r7 }
        let try_start = em.pos() as u32;
        em.emit_u8_i8(Opcode::LoadI8, 5, 7);
        em.emit_u8_u8_u8(Opcode::Call, 6, 3, 1);
        em.emit_u8(Opcode::Throw, 6);
        let try_end = em.pos() as u32;
        let handler_pc = em.pos() as u32;
        em.emit_u8(Opcode::Ret, 7);

        let main_id = mb.add_function(FuncBuild {
            name_str: s_main,
            num_regs: 8,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: em.finish(),
            handlers: vec![ExceptionHandler {
                try_start,
                try_end,
                handler_pc,
                exc_reg: 7,
                pad: 0,
            }],
        });
        mb.set_entry(main_id as u32);
        let bytes = mb.finish();

        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let res = vm.run_module(bytes).unwrap();
        assert_eq!(res.as_f64(), Some(22.0));
    }

    #[test]
    fn capability_security_immutable_proto_override_safe_and_host_cap() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        assert!(vm.locked_down);

        // 1. Direct mutation of Object.prototype MUST fail (TypeError)!
        let obj_proto = Value::from_object(vm.roots.intrinsics.object_proto);
        let atom_pollute = vm.roots.atoms.intern("polluted");
        assert!(
            object::put_prop_with_ic(&mut vm, obj_proto, atom_pollute, Value::TRUE, None).is_err()
        );

        // 2. Override-safe `[[Set]]` on a derived user object inheriting from Object.prototype
        //    MUST SUCCEED (e.g., `o.toString = custom` shadows without mutating Object.prototype)!
        let obj_proto_ptr = vm.roots.intrinsics.object_proto;
        let derived = object::alloc_object_with_proto(&mut vm, obj_proto_ptr, 4).unwrap();
        let atom_to_str = vm.wk.to_string;
        assert!(
            object::put_prop_with_ic(
                &mut vm,
                Value::from_object(derived),
                atom_to_str,
                Value::from_f64(99.0),
                None,
            )
            .is_ok()
        );
        assert_eq!(
            object::get_prop_by_atom(&mut vm, Value::from_object(derived), atom_to_str).as_f64(),
            Some(99.0)
        );
        // Object.prototype.toString remains intact!
        let obj_proto_live = Value::from_object(vm.roots.intrinsics.object_proto);
        assert!(object::get_prop_by_atom(&mut vm, obj_proto_live, atom_to_str).is_object());

        // 3. Unforgeable HostCap invocation
        let called = Arc::new(Mutex::new(Vec::<(u32, f64)>::new()));
        let called_clone = called.clone();
        vm.host_cap_handler = Some(Box::new(move |_vm, cap, args| {
            let n = args.first().and_then(|v| v.as_f64()).unwrap_or(0.0);
            called_clone.lock().unwrap().push((cap.0, n));
            Ok(Value::from_f64(n * 2.0))
        }));
        let cap_fn = make_host_cap_fn(&mut vm, "hostDouble", HostCap(42)).unwrap();
        let r = vm.call_value(cap_fn, Value::UNDEFINED, &[Value::from_f64(21.0)]).unwrap();
        assert_eq!(r.as_f64(), Some(42.0));
        assert_eq!(*called.lock().unwrap(), vec![(42, 21.0)]);
    }

    #[test]
    fn json_parse_and_stringify_roundtrip() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let src = r#"{"a":1,"b":[2,3.5,"hi",true,null],"c":{"nested":42}}"#;
        let parsed = json::json_parse(&mut vm, src).unwrap();
        let out = json::json_stringify(&mut vm, parsed).unwrap();
        assert_eq!(vm.format_value(out), src);
    }
}
