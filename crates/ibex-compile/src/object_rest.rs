//! CopyDataProperties for object binding/assignment rest, including symbol keys.

use ibex_bc::Opcode;

use crate::{
    Result,
    class::BUILTIN_OBJECT_REST,
    lower::{Key, Lower},
};

impl Lower<'_, '_, '_> {
    pub(super) fn object_rest(&mut self, source: u8, excluded: &[Key]) -> Result<u8> {
        let dst = self.alloc()?;
        if excluded.len() <= 32 {
            let mark = self.mark();
            let mut args = Vec::with_capacity(1 + excluded.len());
            args.push(source);
            for ex in excluded {
                match ex {
                    Key::Register(reg) => args.push(*reg),
                    Key::Id(atom) => {
                        let tmp = self.alloc()?;
                        let [a, b] = atom.to_le_bytes();
                        self.emit(Opcode::LoadStr, &[tmp, a, b, 0, 0]);
                        args.push(tmp);
                    }
                }
            }
            self.call_builtin(dst, BUILTIN_OBJECT_REST, &args)?;
            self.release(mark);
            return Ok(dst);
        }
        self.emit(Opcode::NewObject, &[dst, 4]);
        let mark = self.mark();
        let reflect = self.alloc()?;
        self.get_global(reflect, "Reflect")?;
        let own_keys = self.alloc()?;
        self.get_id(own_keys, reflect, "ownKeys")?;
        let keys = self.alloc()?;
        self.call_registers(keys, own_keys, Some(reflect), &[source])?;
        let object = self.alloc()?;
        self.get_global(object, "Object")?;
        let descriptor = self.alloc()?;
        self.get_id(descriptor, object, "getOwnPropertyDescriptor")?;
        let define = self.alloc()?;
        self.get_id(define, object, "defineProperty")?;
        let length = self.alloc()?;
        self.emit(Opcode::GetLength, &[length, keys]);
        let index = self.alloc()?;
        self.number(index, 0.0)?;
        let body = self.ir.label();
        let step = self.ir.label();
        let end = self.ir.label();
        self.ir.branch(Opcode::JLessN, &[index, length], body);
        self.ir.jump(end);
        self.ir.bind(body);
        let key = self.alloc()?;
        self.emit(Opcode::GetByVal, &[key, keys, index]);
        let temp = self.alloc()?;
        for excluded in excluded {
            match excluded {
                Key::Register(reg) => self.ir.branch(Opcode::JStrictEq, &[key, *reg], step),
                Key::Id(atom) => {
                    let [a, b] = atom.to_le_bytes();
                    self.emit(Opcode::LoadStr, &[temp, a, b, 0, 0]);
                    self.ir.branch(Opcode::JStrictEq, &[key, temp], step);
                }
            }
        }
        self.call_registers(temp, descriptor, Some(object), &[source, key])?;
        self.branch_nullish(temp, step)?;
        self.get_id(temp, temp, "enumerable")?;
        self.ir.branch(Opcode::JFalse, &[temp], step);
        let value = self.alloc()?;
        self.emit(Opcode::GetByVal, &[value, source, key]);
        let desc = self.alloc()?;
        self.emit(Opcode::NewObject, &[desc, 4]);
        self.put_id(desc, "value", value)?;
        self.emit(Opcode::LoadTrue, &[temp]);
        for name in ["writable", "enumerable", "configurable"] {
            self.put_id(desc, name, temp)?;
        }
        self.call_registers(temp, define, Some(object), &[dst, key, desc])?;
        self.ir.bind(step);
        self.ir.branch(Opcode::IncAndJLessN, &[index, length], body);
        self.ir.bind(end);
        self.release(mark);
        Ok(dst)
    }
}
