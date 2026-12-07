//! Number exponentiation and logarithmic BigInt exponentiation with existing opcodes.

use ibex_bc::Opcode;

use crate::{Result, lower::Lower};

impl Lower<'_, '_, '_> {
    pub(super) fn power(&mut self, dst: u8, a: u8, b: u8) -> Result<()> {
        // ES2024 ApplyStringOrNumericBinaryOperator(**): ToNumeric(a) then ToNumeric(b) via double Neg.
        let a_num = self.alloc()?;
        self.emit(Opcode::Neg, &[a_num, a]);
        self.emit(Opcode::Neg, &[a_num, a_num]);
        let b_num = self.alloc()?;
        self.emit(Opcode::Neg, &[b_num, b]);
        self.emit(Opcode::Neg, &[b_num, b_num]);
        let a = a_num;
        let b = b_num;
        let tag = self.alloc()?;
        let bigint = self.alloc()?;
        self.emit(Opcode::TypeOf, &[tag, a]);
        self.string(bigint, "bigint");
        let number = self.ir.label();
        let end = self.ir.label();
        self.ir.branch(Opcode::JStrictNeq, &[tag, bigint], number);
        self.emit(Opcode::TypeOf, &[tag, b]);
        let valid = self.ir.label();
        self.ir.branch(Opcode::JStrictEq, &[tag, bigint], valid);
        self.throw_internal_type_error("Cannot mix BigInt and other types")?;
        self.ir.bind(valid);
        let zero = self.alloc()?;
        let one = self.alloc()?;
        let two = self.alloc()?;
        for (reg, text) in [(zero, "0"), (one, "1"), (two, "2")] {
            let input = self.alloc()?;
            self.string(input, text);
            self.call_builtin(reg, 180, &[input])?;
        }
        let valid = self.ir.label();
        self.ir.branch(Opcode::JLess, &[b, zero], valid);
        let exponent = self.alloc()?;
        let factor = self.alloc()?;
        let result = self.alloc()?;
        self.mov(exponent, b);
        self.mov(factor, a);
        self.mov(result, one);
        let top = self.ir.label();
        let done = self.ir.label();
        let even = self.ir.label();
        self.ir.bind(top);
        self.ir.branch(Opcode::JStrictEq, &[exponent, zero], done);
        let odd = self.alloc()?;
        self.emit(Opcode::Mod, &[odd, exponent, two]);
        self.ir.branch(Opcode::JStrictEq, &[odd, zero], even);
        self.emit(Opcode::Mul, &[result, result, factor]);
        self.ir.bind(even);
        self.emit(Opcode::Div, &[exponent, exponent, two]);
        self.ir.branch(Opcode::JStrictEq, &[exponent, zero], done);
        self.emit(Opcode::Mul, &[factor, factor, factor]);
        self.ir.jump(top);
        self.ir.bind(done);
        self.mov(dst, result);
        self.ir.jump(end);
        self.ir.bind(valid);
        self.throw_error("RangeError", "BigInt exponent must be nonnegative")?;
        self.ir.bind(number);
        self.call_builtin(dst, 98, &[a, b])?;
        self.ir.bind(end);
        Ok(())
    }

    pub(super) fn throw_error(&mut self, name: &str, message: &str) -> Result<()> {
        if let Some(kind) = ibex_bc::spec::error_kind(name)
            && let Ok(sid) = u16::try_from(self.module.intern_string(message))
        {
            let [a, b] = sid.to_le_bytes();
            self.emit(Opcode::ThrowError, &[kind, a, b]);
            return Ok(());
        }
        let mark = self.mark();
        let base = self.alloc_n(3)?;
        let error = self.alloc()?;
        self.get_global(base, name)?;
        self.emit(Opcode::LoadUndef, &[base + 1]);
        self.string(base + 2, message);
        self.emit(Opcode::Construct, &[error, base, 1]);
        self.emit(Opcode::Throw, &[error]);
        self.release(mark);
        Ok(())
    }
}
