//! Test-only execution oracle, independent of the production VM lane.

use std::{cell::RefCell, collections::HashMap, rc::Rc};

use ibex_bc::{DecodedOp, LiteralConst, ModuleView, decode_inst, verify_module_header};

#[derive(Clone, Debug)]
enum Value {
    Undefined,
    Null,
    Bool(bool),
    Number(f64),
    String(String),
    Object(Rc<RefCell<Object>>),
    Array(Rc<RefCell<Vec<Value>>>),
    Closure(Rc<RefCell<Closure>>),
    Cell(Rc<RefCell<Value>>),
    Native(Native),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Native {
    Array,
    ArrayIterator,
    IteratorNext,
    Push,
    Slice,
    ObjectKeys,
    ObjectAssign,
    ObjectHasOwn,
    GetPrototype,
    SetPrototype,
    OwnNames,
    Descriptor,
    Number,
    String,
    Pow,
    Error,
}

#[derive(Debug, Default)]
struct Object {
    properties: Vec<(String, Value)>,
    prototype: Option<Value>,
}

#[derive(Debug)]
struct Closure {
    function: u32,
    upvalues: Vec<Value>,
    properties: HashMap<String, Value>,
}

impl Value {
    fn number(&self) -> f64 {
        match self {
            Self::Number(n) => *n,
            Self::Undefined => f64::NAN,
            Self::Null => 0.0,
            Self::Bool(b) => u8::from(*b) as f64,
            Self::String(s) => {
                if s.trim().is_empty() {
                    0.0
                } else {
                    s.parse().unwrap_or(f64::NAN)
                }
            }
            _ => f64::NAN,
        }
    }
    fn truthy(&self) -> bool {
        match self {
            Self::Undefined | Self::Null => false,
            Self::Bool(b) => *b,
            Self::Number(n) => *n != 0.0 && !n.is_nan(),
            Self::String(s) => !s.is_empty(),
            _ => true,
        }
    }
    fn text(&self) -> String {
        match self {
            Self::Undefined => "undefined".into(),
            Self::Null => "null".into(),
            Self::Bool(b) => b.to_string(),
            Self::Number(n) => n.to_string(),
            Self::String(s) => s.clone(),
            _ => "[object Object]".into(),
        }
    }
    fn same(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Undefined, Self::Undefined) | (Self::Null, Self::Null) => true,
            (Self::Number(a), Self::Number(b)) => a == b,
            (Self::Bool(a), Self::Bool(b)) => a == b,
            (Self::String(a), Self::String(b)) => a == b,
            (Self::Object(a), Self::Object(b)) => Rc::ptr_eq(a, b),
            (Self::Array(a), Self::Array(b)) => Rc::ptr_eq(a, b),
            (Self::Closure(a), Self::Closure(b)) => Rc::ptr_eq(a, b),
            (Self::Cell(a), Self::Cell(b)) => Rc::ptr_eq(a, b),
            (Self::Native(a), Self::Native(b)) => a == b,
            _ => false,
        }
    }
}

pub(super) fn evaluate(bytes: &[u8], expression_name: &str) -> f64 {
    let module = verify_module_header(bytes).unwrap();
    let mut vm = Oracle::new(module);
    vm.frame(module.header.entry_func, &[], Value::Undefined, &[])
        .unwrap();
    let function = Oracle::get(&vm.globals, expression_name);
    vm.call(function, Value::Undefined, &[]).unwrap().number()
}

struct Oracle<'a> {
    module: ModuleView<'a>,
    globals: Value,
    fuel: usize,
}

impl<'a> Oracle<'a> {
    fn new(module: ModuleView<'a>) -> Self {
        let mut globals = HashMap::new();
        globals.insert("Infinity".into(), Value::Number(f64::INFINITY));
        globals.insert("NaN".into(), Value::Number(f64::NAN));
        globals.insert("Array".into(), Value::Native(Native::Array));
        globals.insert("Number".into(), Value::Native(Native::Number));
        globals.insert("String".into(), Value::Native(Native::String));
        globals.insert("Error".into(), Value::Native(Native::Error));
        globals.insert("TypeError".into(), Value::Native(Native::Error));
        let object = Value::Object(Rc::default());
        for (name, native) in [
            ("keys", Native::ObjectKeys),
            ("assign", Native::ObjectAssign),
            ("hasOwn", Native::ObjectHasOwn),
            ("getPrototypeOf", Native::GetPrototype),
            ("setPrototypeOf", Native::SetPrototype),
            ("getOwnPropertyNames", Native::OwnNames),
            ("getOwnPropertyDescriptor", Native::Descriptor),
        ] {
            Self::put(&object, name, Value::Native(native));
        }
        globals.insert("Object".into(), object);
        let symbol = Value::Object(Rc::default());
        Self::put(&symbol, "iterator", Value::String("@@iterator".into()));
        globals.insert("Symbol".into(), symbol);
        let math = Value::Object(Rc::default());
        Self::put(&math, "pow", Value::Native(Native::Pow));
        globals.insert("Math".into(), math);
        let globals = Value::Object(Rc::new(RefCell::new(Object {
            properties: globals.into_iter().collect(),
            prototype: None,
        })));
        Self {
            module,
            globals,
            fuel: 2_000_000,
        }
    }

    fn string(&self, id: u32) -> String {
        let entry = self.module.string_entry(id).unwrap();
        if entry.is_two_byte {
            String::from_utf16_lossy(
                &entry
                    .raw
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .map(|p| u16::from_le_bytes(*p))
                    .collect::<Vec<_>>(),
            )
        } else {
            String::from_utf8_lossy(entry.raw).into_owned()
        }
    }

    fn literal(&self, literal: LiteralConst) -> Value {
        match literal {
            LiteralConst::Undefined => Value::Undefined,
            LiteralConst::Null => Value::Null,
            LiteralConst::Bool(b) => Value::Bool(b),
            LiteralConst::F64(n) => Value::Number(n),
            LiteralConst::Str(s) => Value::String(self.string(s)),
        }
    }

    fn get(object: &Value, key: &str) -> Value {
        match object {
            Value::Object(object) => {
                let object = object.borrow();
                object
                    .properties
                    .iter()
                    .find(|(k, _)| k == key)
                    .map(|(_, v)| v.clone())
                    .or_else(|| object.prototype.as_ref().map(|p| Self::get(p, key)))
                    .unwrap_or(Value::Undefined)
            }
            Value::Closure(closure) => closure
                .borrow()
                .properties
                .get(key)
                .cloned()
                .unwrap_or(Value::Undefined),
            Value::Array(array) => match key {
                "length" => Value::Number(array.borrow().len() as f64),
                "push" => Value::Native(Native::Push),
                "slice" => Value::Native(Native::Slice),
                "@@iterator" => Value::Native(Native::ArrayIterator),
                _ => key
                    .parse::<usize>()
                    .ok()
                    .and_then(|i| array.borrow().get(i).cloned())
                    .unwrap_or(Value::Undefined),
            },
            Value::String(s) if key == "length" => Value::Number(s.encode_utf16().count() as f64),
            _ => Value::Undefined,
        }
    }

    fn put(object: &Value, key: &str, value: Value) {
        match object {
            Value::Object(object) => {
                let mut object = object.borrow_mut();
                if let Some((_, entry)) = object.properties.iter_mut().find(|(k, _)| k == key) {
                    *entry = value;
                } else {
                    object.properties.push((key.to_string(), value));
                }
            }
            Value::Closure(closure) => {
                closure
                    .borrow_mut()
                    .properties
                    .insert(key.to_string(), value);
            }
            Value::Array(array) => {
                if key == "length" {
                    array
                        .borrow_mut()
                        .resize(value.number() as usize, Value::Undefined);
                } else if let Ok(index) = key.parse::<usize>() {
                    let mut array = array.borrow_mut();
                    if array.len() <= index {
                        array.resize(index + 1, Value::Undefined);
                    }
                    array[index] = value;
                } else {
                    panic!("unsupported array property {key}");
                }
            }
            _ => panic!("put on non-object"),
        }
    }

    fn delete(object: &Value, key: &str) {
        if let Value::Object(object) = object {
            object.borrow_mut().properties.retain(|(k, _)| k != key);
        }
    }

    fn has(object: &Value, key: &str) -> bool {
        match object {
            Value::Object(object) => {
                let object = object.borrow();
                object.properties.iter().any(|(k, _)| k == key)
                    || object.prototype.as_ref().is_some_and(|p| Self::has(p, key))
            }
            Value::Array(array) => {
                key == "length" || key.parse::<usize>().is_ok_and(|i| i < array.borrow().len())
            }
            Value::Closure(closure) => closure.borrow().properties.contains_key(key),
            _ => false,
        }
    }

    fn call(&mut self, callee: Value, this: Value, args: &[Value]) -> Result<Value, Value> {
        match callee {
            Value::Closure(closure) => {
                let closure = closure.borrow();
                self.frame(closure.function, args, this, &closure.upvalues)
            }
            Value::Native(native) => {
                let argument = args.first().cloned().unwrap_or(Value::Undefined);
                Ok(match native {
                    Native::ArrayIterator => {
                        let iterator = Value::Object(Rc::default());
                        Self::put(&iterator, "source", this);
                        Self::put(&iterator, "index", Value::Number(0.0));
                        Self::put(&iterator, "next", Value::Native(Native::IteratorNext));
                        iterator
                    }
                    Native::IteratorNext => {
                        let source = Self::get(&this, "source");
                        let index = Self::get(&this, "index").number();
                        let length = Self::get(&source, "length").number();
                        let result = Value::Object(Rc::default());
                        Self::put(&result, "done", Value::Bool(index >= length));
                        Self::put(&result, "value", Self::get(&source, &index.to_string()));
                        Self::put(&this, "index", Value::Number(index + 1.0));
                        result
                    }
                    Native::Array => {
                        if args.len() == 1 && matches!(argument, Value::Number(_)) {
                            Value::Array(Rc::new(RefCell::new(vec![
                                Value::Undefined;
                                argument.number() as usize
                            ])))
                        } else {
                            Value::Array(Rc::new(RefCell::new(args.to_vec())))
                        }
                    }
                    Native::Push => {
                        let Value::Array(array) = this else {
                            return Err(Value::String("bad push receiver".into()));
                        };
                        array.borrow_mut().extend_from_slice(args);
                        Value::Number(array.borrow().len() as f64)
                    }
                    Native::Slice => {
                        let Value::Array(array) = this else {
                            return Err(Value::String("bad slice receiver".into()));
                        };
                        Value::Array(Rc::new(RefCell::new(
                            array.borrow()[argument.number() as usize..].to_vec(),
                        )))
                    }
                    Native::Number => Value::Number(argument.number()),
                    Native::String => Value::String(argument.text()),
                    Native::Pow => Value::Number(argument.number().powf(args[1].number())),
                    Native::Error => Value::String(argument.text()),
                    Native::ObjectKeys | Native::OwnNames => {
                        let keys = match argument {
                            Value::Object(object) => object
                                .borrow()
                                .properties
                                .iter()
                                .map(|(key, _)| Value::String(key.clone()))
                                .collect(),
                            Value::Array(array) => (0..array.borrow().len())
                                .map(|i| Value::String(i.to_string()))
                                .collect(),
                            _ => Vec::new(),
                        };
                        Value::Array(Rc::new(RefCell::new(keys)))
                    }
                    Native::ObjectAssign => {
                        for source in &args[1..] {
                            if let Value::Object(object) = source {
                                for (key, value) in object.borrow().properties.clone() {
                                    Self::put(&argument, &key, value);
                                }
                            }
                        }
                        argument
                    }
                    Native::ObjectHasOwn => {
                        let key = args.get(1).map_or_else(String::new, Value::text);
                        let has = match &argument {
                            Value::Object(object) => {
                                object.borrow().properties.iter().any(|(k, _)| k == &key)
                            }
                            Value::Array(array) => {
                                key == "length"
                                    || key.parse::<usize>().is_ok_and(|i| i < array.borrow().len())
                            }
                            _ => false,
                        };
                        Value::Bool(has)
                    }
                    Native::GetPrototype => match argument {
                        Value::Object(object) => {
                            object.borrow().prototype.clone().unwrap_or(Value::Null)
                        }
                        _ => Value::Null,
                    },
                    Native::SetPrototype => {
                        if let Value::Object(object) = &argument {
                            object.borrow_mut().prototype = Some(args[1].clone());
                        }
                        argument
                    }
                    Native::Descriptor => {
                        let desc = Value::Object(Rc::default());
                        if Self::has(&argument, &args[1].text()) {
                            Self::put(&desc, "enumerable", Value::Bool(true));
                            desc
                        } else {
                            Value::Undefined
                        }
                    }
                })
            }
            _ => Err(Value::String("not callable".into())),
        }
    }

    fn frame(
        &mut self,
        function: u32,
        args: &[Value],
        this: Value,
        upvalues: &[Value],
    ) -> Result<Value, Value> {
        let meta = self.module.function_meta(function).unwrap();
        let code = self.module.function_code(&meta).unwrap();
        let mut regs = vec![Value::Undefined; meta.num_regs as usize];
        for (dst, src) in regs.iter_mut().zip(args) {
            *dst = src.clone();
        }
        let mut pc = 0;
        loop {
            assert!(
                self.fuel > 0,
                "oracle exhausted fuel in function {function}"
            );
            self.fuel -= 1;
            let inst = decode_inst(code, pc).unwrap();
            let mut next = pc + inst.len;
            use DecodedOp::*;
            let operation: Result<Option<Value>, Value> = (|| {
                let r = |reg: u8| regs[reg as usize].clone();
                let assign: Option<(u8, Value)> = match inst.op {
                    Ret(reg) => return Ok(Some(r(reg))),
                    RetUndef => return Ok(Some(Value::Undefined)),
                    Throw(reg) => return Err(r(reg)),
                    Mov { dst, src } => Some((dst, r(src))),
                    LoadUndef(dst) => Some((dst, Value::Undefined)),
                    LoadNull(dst) => Some((dst, Value::Null)),
                    LoadTrue(dst) => Some((dst, Value::Bool(true))),
                    LoadFalse(dst) => Some((dst, Value::Bool(false))),
                    LoadZero(dst) => Some((dst, Value::Number(0.0))),
                    LoadI8 { dst, imm } => Some((dst, Value::Number(imm as f64))),
                    LoadI32 { dst, imm } => Some((dst, Value::Number(imm as f64))),
                    LoadConstF64 { dst, idx } => {
                        Some((dst, Value::Number(self.module.const_f64(idx).unwrap())))
                    }
                    LoadStr { dst, sid } => Some((dst, Value::String(self.string(sid)))),
                    LoadThis(dst) => Some((dst, this.clone())),
                    LoadGlobal(dst) => Some((dst, self.globals.clone())),
                    GetGlobalById { dst, atom, .. } => {
                        Some((dst, Self::get(&self.globals, &self.string(atom as u32))))
                    }
                    PutGlobalById { val, atom, .. } => {
                        Self::put(&self.globals, &self.string(atom as u32), r(val));
                        None
                    }
                    Neg { dst, src } => Some((dst, Value::Number(-r(src).number()))),
                    BitNot { dst, src } => {
                        Some((dst, Value::Number((!(r(src).number() as i32)) as f64)))
                    }
                    Not { dst, src } => Some((dst, Value::Bool(!r(src).truthy()))),
                    TypeOf { dst, src } => Some((
                        dst,
                        Value::String(
                            match r(src) {
                                Value::Undefined => "undefined",
                                Value::Number(_) => "number",
                                Value::Bool(_) => "boolean",
                                Value::String(_) => "string",
                                Value::Closure(_) | Value::Native(_) => "function",
                                _ => "object",
                            }
                            .into(),
                        ),
                    )),
                    AddI8N { dst, src, imm } => {
                        let v = r(src);
                        Some((dst, Value::Number(v.number() + imm as f64)))
                    }
                    BitAndI8N { dst, src, imm } => {
                        let v = r(src);
                        Some((
                            dst,
                            Value::Number(((v.number() as i32) & imm as i32) as f64),
                        ))
                    }
                    BitAndU16N { dst, src, imm } => {
                        let v = r(src);
                        Some((
                            dst,
                            Value::Number(((v.number() as i32) & imm as i32) as f64),
                        ))
                    }
                    ShlI8 { dst, src, imm } => {
                        let v = r(src);
                        Some((
                            dst,
                            Value::Number(
                                ((v.number() as i32).wrapping_shl((imm & 31) as u32)) as f64,
                            ),
                        ))
                    }
                    ShrI8 { dst, src, imm } => {
                        let v = r(src);
                        Some((
                            dst,
                            Value::Number(
                                ((v.number() as i32).wrapping_shr((imm & 31) as u32)) as f64,
                            ),
                        ))
                    }
                    UShrI8 { dst, src, imm } => {
                        let v = r(src);
                        Some((
                            dst,
                            Value::Number(
                                (((v.number() as i32) as u32).wrapping_shr((imm & 31) as u32))
                                    as f64,
                            ),
                        ))
                    }
                    Add { dst, a, b }
                    | AddN { dst, a, b }
                    | Sub { dst, a, b }
                    | SubN { dst, a, b }
                    | Mul { dst, a, b }
                    | MulN { dst, a, b }
                    | Div { dst, a, b }
                    | DivN { dst, a, b }
                    | Mod { dst, a, b }
                    | BitAnd { dst, a, b }
                    | BitOr { dst, a, b }
                    | BitXor { dst, a, b }
                    | Shl { dst, a, b }
                    | Shr { dst, a, b }
                    | UShr { dst, a, b }
                    | Eq { dst, a, b }
                    | Neq { dst, a, b }
                    | StrictEq { dst, a, b }
                    | StrictNeq { dst, a, b }
                    | Lt { dst, a, b }
                    | Le { dst, a, b }
                    | Gt { dst, a, b }
                    | Ge { dst, a, b }
                    | In {
                        dst,
                        key: a,
                        obj: b,
                    }
                    | InstanceOf {
                        dst,
                        lhs: a,
                        rhs: b,
                    } => {
                        let (a, b) = (r(a), r(b));
                        let (na, nb) = (a.number(), b.number());
                        if matches!(
                            inst.op,
                            AddN { .. } | SubN { .. } | MulN { .. } | DivN { .. }
                        ) {
                            assert!(
                                matches!((&a, &b), (Value::Number(_), Value::Number(_))),
                                "invalid {:?}: {a:?}, {b:?}",
                                inst.opcode
                            );
                        }
                        let val = match inst.op {
                            Add { .. }
                                if matches!(a, Value::String(_))
                                    || matches!(b, Value::String(_)) =>
                            {
                                Value::String(a.text() + &b.text())
                            }
                            Add { .. } | AddN { .. } => Value::Number(na + nb),
                            Sub { .. } | SubN { .. } => Value::Number(na - nb),
                            Mul { .. } | MulN { .. } => Value::Number(na * nb),
                            Div { .. } | DivN { .. } => Value::Number(na / nb),
                            Mod { .. } => Value::Number(na % nb),
                            BitAnd { .. } => Value::Number(((na as i32) & (nb as i32)) as f64),
                            BitOr { .. } => Value::Number(((na as i32) | (nb as i32)) as f64),
                            BitXor { .. } => Value::Number(((na as i32) ^ (nb as i32)) as f64),
                            Shl { .. } => {
                                Value::Number((na as i32).wrapping_shl(nb as u32 & 31) as f64)
                            }
                            Shr { .. } => Value::Number(((na as i32) >> (nb as u32 & 31)) as f64),
                            UShr { .. } => Value::Number(((na as u32) >> (nb as u32 & 31)) as f64),
                            StrictEq { .. } => Value::Bool(a.same(&b)),
                            StrictNeq { .. } => Value::Bool(!a.same(&b)),
                            Eq { .. } | Neq { .. } => {
                                let eq = a.same(&b)
                                    || matches!(
                                        (&a, &b),
                                        (Value::Null, Value::Undefined)
                                            | (Value::Undefined, Value::Null)
                                    )
                                    || na == nb;
                                Value::Bool(if matches!(inst.op, Eq { .. }) {
                                    eq
                                } else {
                                    !eq
                                })
                            }
                            Lt { .. } => Value::Bool(na < nb),
                            Le { .. } => Value::Bool(na <= nb),
                            Gt { .. } => Value::Bool(na > nb),
                            Ge { .. } => Value::Bool(na >= nb),
                            In { .. } => Value::Bool(Self::has(&b, &a.text())),
                            InstanceOf { .. } => {
                                let prototype = Self::get(&b, "prototype");
                                let mut current = a;
                                let mut found = false;
                                while let Value::Object(object) = current {
                                    let parent = object.borrow().prototype.clone();
                                    if let Some(parent) = parent {
                                        if parent.same(&prototype) {
                                            found = true;
                                            break;
                                        }
                                        current = parent;
                                    } else {
                                        break;
                                    }
                                }
                                Value::Bool(found)
                            }
                            _ => unreachable!(),
                        };
                        Some((dst, val))
                    }
                    Jmp { target } | Jmp32 { target } => {
                        next = target;
                        None
                    }
                    JTrue { cond, target } => {
                        if r(cond).truthy() {
                            next = target;
                        }
                        None
                    }
                    JFalse { cond, target } => {
                        if !r(cond).truthy() {
                            next = target;
                        }
                        None
                    }
                    JLess { a, b, target }
                    | JLessN { a, b, target }
                    | JLeN { a, b, target }
                    | JStrictEq { a, b, target }
                    | JStrictNeq { a, b, target }
                    | IncAndJLessN {
                        ra: a,
                        rb: b,
                        target,
                    } => {
                        let mut va = r(a);
                        let vb = r(b);
                        if matches!(inst.op, IncAndJLessN { .. }) {
                            va = Value::Number(va.number() + 1.0);
                            regs[a as usize] = va.clone();
                        }
                        if matches!(inst.op, JLessN { .. } | JLeN { .. } | IncAndJLessN { .. }) {
                            assert!(matches!((&va, &vb), (Value::Number(_), Value::Number(_))));
                        }
                        let take = match inst.op {
                            JStrictEq { .. } => va.same(&vb),
                            JStrictNeq { .. } => !va.same(&vb),
                            JLeN { .. } => va.number() <= vb.number(),
                            _ => va.number() < vb.number(),
                        };
                        if take {
                            next = target;
                        }
                        None
                    }
                    JStrictEqI8 { a, imm, target } | JStrictNeqI8 { a, imm, target } => {
                        let eq = r(a).same(&Value::Number(imm as f64));
                        if matches!(inst.op, JStrictEqI8 { .. }) == eq {
                            next = target;
                        }
                        None
                    }
                    NewObject { dst, .. } => Some((dst, Value::Object(Rc::default()))),
                    NewObjectWithProto { dst, proto, .. } => Some((
                        dst,
                        Value::Object(Rc::new(RefCell::new(Object {
                            properties: Vec::new(),
                            prototype: Some(r(proto)),
                        }))),
                    )),
                    NewObjectWithBuffer { dst, tid } => {
                        let properties = self
                            .module
                            .obj_template(tid)
                            .unwrap()
                            .into_iter()
                            .map(|(k, v)| (self.string(k), self.literal(v)))
                            .collect();
                        Some((
                            dst,
                            Value::Object(Rc::new(RefCell::new(Object {
                                properties,
                                prototype: None,
                            }))),
                        ))
                    }
                    PutOwnBySlot { obj, slot, val } => {
                        let Value::Object(object) = r(obj) else {
                            panic!("not an object")
                        };
                        object.borrow_mut().properties[slot as usize].1 = r(val);
                        None
                    }
                    GetById { dst, obj, atom, .. } => {
                        Some((dst, Self::get(&r(obj), &self.string(atom as u32))))
                    }
                    GetByVal { dst, obj, key } => Some((dst, Self::get(&r(obj), &r(key).text()))),
                    GetLength { dst, obj } => Some((dst, Self::get(&r(obj), "length"))),
                    PutById { obj, val, atom, .. } => {
                        Self::put(&r(obj), &self.string(atom as u32), r(val));
                        None
                    }
                    PutByVal { obj, key, val } => {
                        Self::put(&r(obj), &r(key).text(), r(val));
                        None
                    }
                    DeleteById { dst, obj, atom } => {
                        let key = self.string(atom as u32);
                        Self::delete(&r(obj), &key);
                        Some((dst, Value::Bool(true)))
                    }
                    DeleteByVal { dst, obj, key } => {
                        let k = r(key).text();
                        Self::delete(&r(obj), &k);
                        Some((dst, Value::Bool(true)))
                    }
                    NewArray { dst, .. } => Some((dst, Value::Array(Rc::default()))),
                    NewArrayWithBuffer { dst, tid } => Some((
                        dst,
                        Value::Array(Rc::new(RefCell::new(
                            self.module
                                .arr_template(tid)
                                .unwrap()
                                .into_iter()
                                .map(|v| self.literal(v))
                                .collect(),
                        ))),
                    )),
                    ArrayPush { arr, val } => {
                        let Value::Array(array) = r(arr) else {
                            panic!("not an array")
                        };
                        array.borrow_mut().push(r(val));
                        None
                    }
                    NewClosure { dst, fn_id, nuv } => Some((
                        dst,
                        Value::Closure(Rc::new(RefCell::new(Closure {
                            function: fn_id as u32,
                            upvalues: vec![Value::Undefined; nuv as usize],
                            properties: HashMap::new(),
                        }))),
                    )),
                    NewClosure1 { dst, fn_id, uv } => Some((
                        dst,
                        Value::Closure(Rc::new(RefCell::new(Closure {
                            function: fn_id as u32,
                            upvalues: vec![r(uv)],
                            properties: HashMap::new(),
                        }))),
                    )),
                    SetClosureUpval { cl, idx, val } => {
                        let Value::Closure(closure) = r(cl) else {
                            panic!("not a closure")
                        };
                        closure.borrow_mut().upvalues[idx as usize] = r(val);
                        None
                    }
                    GetUpval { dst, idx } => Some((dst, upvalues[idx as usize].clone())),
                    GetUpvals { dst, start, count } => {
                        for i in 0..count as usize {
                            regs[dst as usize + i] = upvalues[start as usize + i].clone();
                        }
                        None
                    }
                    JTypeOf { src, tag, target } => {
                        let v = r(src);
                        let idx: u8 = match &v {
                            Value::Undefined => 0,
                            Value::Null => 9,
                            Value::Bool(_) => 2,
                            Value::Number(_) => 3,
                            Value::String(_) => 4,
                            Value::Closure(_) | Value::Native(_) => 7,
                            Value::Object(_) | Value::Array(_) | Value::Cell(_) => 1,
                        };
                        let t = tag & 0x7f;
                        let hit = match t {
                            8 => idx == 1 || idx == 7,
                            1 => idx == 1 || idx == 9,
                            _ => idx == t,
                        };
                        if hit ^ ((tag & 0x80) != 0) {
                            next = target;
                        }
                        None
                    }
                    ThrowError { msg, .. } => {
                        return Err(Value::String(self.string(u32::from(msg))));
                    }
                    RequireObject { src } => {
                        if matches!(r(src), Value::Undefined | Value::Null) {
                            return Err(Value::String(
                                "Cannot convert undefined or null to object".into(),
                            ));
                        }
                        None
                    }
                    JNullish { cond, target } => {
                        if matches!(r(cond), Value::Undefined | Value::Null) {
                            next = target;
                        }
                        None
                    }
                    JNotNullish { cond, target } => {
                        if !matches!(r(cond), Value::Undefined | Value::Null) {
                            next = target;
                        }
                        None
                    }
                    GetByIdx { dst, obj, idx } => {
                        let v = match r(obj) {
                            Value::Array(arr) => arr
                                .borrow()
                                .get(idx as usize)
                                .cloned()
                                .unwrap_or(Value::Undefined),
                            other => Self::get(&other, &idx.to_string()),
                        };
                        Some((dst, v))
                    }
                    PutByIdx { obj, val, idx } => {
                        let v = r(val);
                        match r(obj) {
                            Value::Array(arr) => {
                                let mut arr = arr.borrow_mut();
                                let i = idx as usize;
                                if i >= arr.len() {
                                    arr.resize(i + 1, Value::Undefined);
                                }
                                arr[i] = v;
                            }
                            other => Self::put(&other, &idx.to_string(), v),
                        }
                        None
                    }
                    IterOpen { dst, src } => {
                        let target = r(src);
                        let sym = Self::get(&self.globals, "Symbol");
                        let key = Self::get(&sym, "iterator").text();
                        let method = Self::get(&target, &key);
                        let iter = self.call(method, target, &[])?;
                        Some((dst, iter))
                    }
                    IterNext {
                        dst,
                        iter,
                        next: next_fn,
                        target,
                    } => {
                        let res = self.call(r(next_fn), r(iter), &[])?;
                        if Self::get(&res, "done").truthy() {
                            next = target;
                            None
                        } else {
                            Some((dst, Self::get(&res, "value")))
                        }
                    }
                    IterClose { iter, flags } => {
                        let it = r(iter);
                        let ret_fn = Self::get(&it, "return");
                        if !matches!(ret_fn, Value::Undefined | Value::Null) {
                            let res = self.call(ret_fn, it, &[]);
                            if flags == 0 {
                                res?;
                            }
                        }
                        None
                    }
                    CallThis0 {
                        dst,
                        callee,
                        this_r,
                    } => Some((dst, self.call(r(callee), r(this_r), &[])?)),
                    CallThis1 {
                        dst,
                        callee,
                        this_r,
                        a0,
                    } => Some((dst, self.call(r(callee), r(this_r), &[r(a0)])?)),
                    CallThis2 {
                        dst,
                        callee,
                        this_r,
                        a0,
                        a1,
                    } => Some((dst, self.call(r(callee), r(this_r), &[r(a0), r(a1)])?)),
                    DefineOwn {
                        obj,
                        key,
                        val,
                        ..
                    } => {
                        let k = r(key).text();
                        Self::put(&r(obj), &k, r(val));
                        None
                    }
                    NewCell { dst, src } => Some((dst, Value::Cell(Rc::new(RefCell::new(r(src)))))),
                    LoadCell { dst, cell } => {
                        let Value::Cell(cell) = r(cell) else {
                            panic!("not a cell")
                        };
                        Some((dst, cell.borrow().clone()))
                    }
                    StoreCell { cell, val } => {
                        let Value::Cell(cell) = r(cell) else {
                            panic!("not a cell")
                        };
                        *cell.borrow_mut() = r(val);
                        None
                    }
                    Call0 { dst, callee } => {
                        Some((dst, self.call(r(callee), Value::Undefined, &[])?))
                    }
                    Call1 { dst, callee, a0 } => {
                        Some((dst, self.call(r(callee), Value::Undefined, &[r(a0)])?))
                    }
                    Call2 {
                        dst,
                        callee,
                        a0,
                        a1,
                    } => Some((
                        dst,
                        self.call(r(callee), Value::Undefined, &[r(a0), r(a1)])?,
                    )),
                    Call3 {
                        dst,
                        callee,
                        a0,
                        a1,
                        a2,
                    } => Some((
                        dst,
                        self.call(r(callee), Value::Undefined, &[r(a0), r(a1), r(a2)])?,
                    )),
                    CallProp0 { dst, obj, atom, .. } => {
                        let obj = r(obj);
                        let callee = Self::get(&obj, &self.string(atom as u32));
                        Some((dst, self.call(callee, obj, &[])?))
                    }
                    CallProp1 {
                        dst, obj, a0, atom, ..
                    } => {
                        let obj = r(obj);
                        let arg0 = r(a0);
                        let callee = Self::get(&obj, &self.string(atom as u32));
                        Some((dst, self.call(callee, obj, &[arg0])?))
                    }
                    CallProp2 {
                        dst,
                        obj,
                        a0,
                        a1,
                        atom,
                        ..
                    } => {
                        let obj = r(obj);
                        let arg0 = r(a0);
                        let arg1 = r(a1);
                        let callee = Self::get(&obj, &self.string(atom as u32));
                        Some((dst, self.call(callee, obj, &[arg0, arg1])?))
                    }
                    NewRestArray { dst, start } => {
                        let start = start as usize;
                        let tail = if start < args.len() {
                            args[start..].to_vec()
                        } else {
                            Vec::new()
                        };
                        Some((dst, Value::Array(Rc::new(RefCell::new(tail)))))
                    }
                    Call { dst, base, argc } | Construct { dst, base, argc } => {
                        let base = base as usize;
                        let callee = regs[base].clone();
                        let args = regs[base + 2..base + 2 + argc as usize].to_vec();
                        let res = if matches!(inst.op, Construct { .. })
                            && matches!(callee, Value::Closure(_))
                        {
                            let prototype = Self::get(&callee, "prototype");
                            let receiver = Value::Object(Rc::new(RefCell::new(Object {
                                properties: Vec::new(),
                                prototype: Some(prototype),
                            })));
                            let value = self.call(callee, receiver.clone(), &args)?;
                            if matches!(
                                value,
                                Value::Object(_) | Value::Array(_) | Value::Closure(_)
                            ) {
                                value
                            } else {
                                receiver
                            }
                        } else {
                            self.call(callee, regs[base + 1].clone(), &args)?
                        };
                        Some((dst, res))
                    }
                    CallBuiltin { dst, bid: 408, .. } => Some((dst, Value::Bool(false))),
                    CallBuiltin {
                        dst,
                        bid: 411,
                        base,
                        ..
                    } => {
                        let target = regs[base as usize].clone();
                        let src = regs[base as usize + 1].clone();
                        if let (Value::Array(da), Value::Array(sa)) = (&target, &src) {
                            da.borrow_mut().extend(sa.borrow().iter().cloned());
                        } else {
                            let sym = Self::get(&self.globals, "Symbol");
                            let key = Self::get(&sym, "iterator").text();
                            let method = Self::get(&src, &key);
                            let iter = self.call(method, src, &[])?;
                            let next = Self::get(&iter, "next");
                            loop {
                                let res = self.call(next.clone(), iter.clone(), &[])?;
                                if Self::get(&res, "done").truthy() {
                                    break;
                                }
                                let v = Self::get(&res, "value");
                                if let Value::Array(da) = &target {
                                    da.borrow_mut().push(v);
                                }
                            }
                        }
                        Some((dst, Value::Undefined))
                    }
                    CallBuiltin {
                        dst,
                        bid: 262,
                        base,
                        ..
                    } => {
                        let target = regs[base as usize].clone();
                        let key = match &regs[base as usize + 1] {
                            Value::String(s) => s.clone(),
                            _ => String::new(),
                        };
                        let desc = regs[base as usize + 2].clone();
                        let val = Self::get(&desc, "value");
                        Self::put(&target, &key, val);
                        Some((dst, target))
                    }
                    CallBuiltin {
                        dst,
                        bid: 261,
                        base,
                        ..
                    } => {
                        let target = regs[base as usize].clone();
                        let proto = regs[base as usize + 1].clone();
                        if let Value::Object(obj) = &target {
                            obj.borrow_mut().prototype = match proto {
                                Value::Null => None,
                                other => Some(other),
                            };
                        }
                        Some((dst, target))
                    }
                    CallBuiltin {
                        dst,
                        bid: 565,
                        base,
                        argc,
                    } => {
                        let v = if argc >= 2 {
                            regs[base as usize + 1].clone()
                        } else {
                            Value::Undefined
                        };
                        Some((dst, v))
                    }
                    CallBuiltin {
                        dst,
                        bid: 502 | 503 | 549 | 563,
                        base,
                        ..
                    } => Some((dst, regs[base as usize].clone())),
                    CallBuiltin {
                        dst, bid: 98, base, ..
                    } => {
                        let a = regs[base as usize].number();
                        let b = regs[base as usize + 1].number();
                        let r = if b.is_nan() {
                            f64::NAN
                        } else if b == 0.0 {
                            1.0
                        } else if a.abs() == 1.0 && b.is_infinite() {
                            f64::NAN
                        } else {
                            a.powf(b)
                        };
                        Some((dst, Value::Number(r)))
                    }
                    CallBuiltin {
                        dst,
                        bid: 550,
                        base,
                        ..
                    } => {
                        let a = regs[base as usize].number();
                        let d = regs[base as usize + 1].number();
                        Some((dst, Value::Number(a + d)))
                    }
                    CallBuiltin {
                        dst,
                        bid: 568,
                        base,
                        ..
                    } => {
                        let mut keys = Vec::new();
                        let mut seen = std::collections::HashSet::new();
                        let mut cur = Some(regs[base as usize].clone());
                        while let Some(Value::Object(obj)) = cur {
                            let borrowed = obj.borrow();
                            for (k, _) in &borrowed.properties {
                                if seen.insert(k.clone()) {
                                    keys.push(Value::String(k.clone()));
                                }
                            }
                            cur = borrowed.prototype.clone();
                        }
                        Some((dst, Value::Array(Rc::new(RefCell::new(keys)))))
                    }
                    CallBuiltin {
                        dst,
                        bid: 571,
                        base,
                        ..
                    } => {
                        let target = regs[base as usize].clone();
                        let key = match &regs[base as usize + 1] {
                            Value::String(s) => s.clone(),
                            Value::Number(n) => format!("{n}"),
                            _ => String::new(),
                        };
                        let val = regs[base as usize + 2].clone();
                        Self::put(&target, &key, val);
                        Some((dst, target))
                    }
                    CallBuiltin {
                        dst,
                        bid: 574,
                        base,
                        ..
                    } => {
                        let target = regs[base as usize].clone();
                        match &regs[base as usize + 1] {
                            Value::Object(obj) => {
                                for (k, v) in obj.borrow().properties.clone() {
                                    Self::put(&target, &k, v);
                                }
                            }
                            Value::Array(arr) => {
                                for (i, v) in arr.borrow().clone().into_iter().enumerate() {
                                    Self::put(&target, &i.to_string(), v);
                                }
                            }
                            Value::String(s) => {
                                for (i, ch) in s.chars().enumerate() {
                                    Self::put(
                                        &target,
                                        &i.to_string(),
                                        Value::String(ch.to_string()),
                                    );
                                }
                            }
                            _ => {}
                        }
                        Some((dst, target))
                    }
                    CallBuiltin {
                        dst,
                        bid: 575,
                        base,
                        ..
                    } => {
                        let iter = regs[base as usize].clone();
                        let next_fn = regs[base as usize + 1].clone();
                        let mut out = Vec::new();
                        loop {
                            let res = self.call(next_fn.clone(), iter.clone(), &[])?;
                            if Self::get(&res, "done").truthy() {
                                break;
                            }
                            out.push(Self::get(&res, "value"));
                        }
                        Some((dst, Value::Array(Rc::new(RefCell::new(out)))))
                    }
                    CallBuiltin { .. } => panic!("oracle has no implicit runtime builtins"),
                };
                if let Some((dst, value)) = assign {
                    regs[dst as usize] = value;
                }
                Ok(None)
            })();
            match operation {
                Ok(Some(returned)) => return Ok(returned),
                Ok(None) => pc = next,
                Err(exception) => {
                    let handler = self
                        .module
                        .function_handlers(function)
                        .unwrap_or_default()
                        .into_iter()
                        .find(|h| (h.try_start as usize..h.try_end as usize).contains(&pc));
                    if let Some(handler) = handler {
                        regs[handler.exc_reg as usize] = exception;
                        pc = handler.handler_pc as usize;
                    } else {
                        return Err(exception);
                    }
                }
            }
        }
    }
}
