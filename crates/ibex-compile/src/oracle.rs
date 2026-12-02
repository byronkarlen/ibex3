//! Test-only execution oracle, independent of the production VM lane.

use std::{cell::RefCell, collections::HashMap, rc::Rc};

use ibex_bc::{LiteralConst, ModuleView, Opcode, verify_module_header};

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
            let op = Opcode::from_u8(code[pc]).unwrap();
            let ins = &code[pc..pc + op.byte_len()];
            let u16_at = |at| u16::from_le_bytes([ins[at], ins[at + 1]]);
            let u32_at = |at| u32::from_le_bytes([ins[at], ins[at + 1], ins[at + 2], ins[at + 3]]);
            let mut next = pc + op.byte_len();
            use Opcode::*;
            let operation: Result<Option<Value>, Value> = (|| {
                let r = |index: usize| regs[ins[index] as usize].clone();
                let assign = match op {
                    Ret => return Ok(Some(r(1))),
                    RetUndef => return Ok(Some(Value::Undefined)),
                    Throw => return Err(r(1)),
                    Mov => Some(r(2)),
                    LoadUndef => Some(Value::Undefined),
                    LoadNull => Some(Value::Null),
                    LoadTrue => Some(Value::Bool(true)),
                    LoadFalse => Some(Value::Bool(false)),
                    LoadZero => Some(Value::Number(0.0)),
                    LoadI8 => Some(Value::Number(ins[2] as i8 as f64)),
                    LoadI32 => Some(Value::Number(u32_at(2) as i32 as f64)),
                    LoadConstF64 => Some(Value::Number(self.module.const_f64(u16_at(2)).unwrap())),
                    LoadStr => Some(Value::String(self.string(u32_at(2)))),
                    LoadThis => Some(this.clone()),
                    LoadGlobal => Some(self.globals.clone()),
                    GetGlobalById => Some(Self::get(&self.globals, &self.string(u16_at(2) as u32))),
                    PutGlobalById => {
                        Self::put(&self.globals, &self.string(u16_at(2) as u32), r(1));
                        None
                    }
                    Neg => Some(Value::Number(-r(2).number())),
                    BitNot => Some(Value::Number((!(r(2).number() as i32)) as f64)),
                    Not => Some(Value::Bool(!r(2).truthy())),
                    TypeOf => Some(Value::String(
                        match r(2) {
                            Value::Undefined => "undefined",
                            Value::Number(_) => "number",
                            Value::Bool(_) => "boolean",
                            Value::String(_) => "string",
                            Value::Closure(_) | Value::Native(_) => "function",
                            _ => "object",
                        }
                        .into(),
                    )),
                    AddI8N | BitAndI8N => {
                        assert!(
                            matches!(r(2), Value::Number(_)),
                            "invalid numeric specialization {op:?}"
                        );
                        Some(Value::Number(if op == AddI8N {
                            r(2).number() + ins[3] as i8 as f64
                        } else {
                            ((r(2).number() as i32) & ins[3] as i8 as i32) as f64
                        }))
                    }
                    Add | AddN | Sub | SubN | Mul | MulN | Div | DivN | Mod | BitAnd | BitOr
                    | BitXor | Shl | Shr | UShr | Eq | Neq | StrictEq | StrictNeq | Lt | Le
                    | Gt | Ge | In | InstanceOf => {
                        let (a, b) = (r(2), r(3));
                        let (na, nb) = (a.number(), b.number());
                        if matches!(op, AddN | SubN | MulN | DivN) {
                            assert!(
                                matches!((&a, &b), (Value::Number(_), Value::Number(_))),
                                "invalid {op:?}: {a:?}, {b:?}"
                            );
                        }
                        Some(match op {
                            Add if matches!(a, Value::String(_))
                                || matches!(b, Value::String(_)) =>
                            {
                                Value::String(a.text() + &b.text())
                            }
                            Add | AddN => Value::Number(na + nb),
                            Sub | SubN => Value::Number(na - nb),
                            Mul | MulN => Value::Number(na * nb),
                            Div | DivN => Value::Number(na / nb),
                            Mod => Value::Number(na % nb),
                            BitAnd => Value::Number(((na as i32) & (nb as i32)) as f64),
                            BitOr => Value::Number(((na as i32) | (nb as i32)) as f64),
                            BitXor => Value::Number(((na as i32) ^ (nb as i32)) as f64),
                            Shl => Value::Number((na as i32).wrapping_shl(nb as u32 & 31) as f64),
                            Shr => Value::Number(((na as i32) >> (nb as u32 & 31)) as f64),
                            UShr => Value::Number(((na as u32) >> (nb as u32 & 31)) as f64),
                            StrictEq => Value::Bool(a.same(&b)),
                            StrictNeq => Value::Bool(!a.same(&b)),
                            Eq | Neq => {
                                let eq = a.same(&b)
                                    || matches!(
                                        (&a, &b),
                                        (Value::Null, Value::Undefined)
                                            | (Value::Undefined, Value::Null)
                                    )
                                    || na == nb;
                                Value::Bool(if op == Eq { eq } else { !eq })
                            }
                            Lt => Value::Bool(na < nb),
                            Le => Value::Bool(na <= nb),
                            Gt => Value::Bool(na > nb),
                            Ge => Value::Bool(na >= nb),
                            In => Value::Bool(Self::has(&b, &a.text())),
                            InstanceOf => {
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
                        })
                    }
                    Jmp => {
                        next = (pc as isize + u16_at(1) as i16 as isize) as usize;
                        None
                    }
                    Jmp32 => {
                        next = (pc as isize + u32_at(1) as i32 as isize) as usize;
                        None
                    }
                    JTrue | JFalse => {
                        if r(1).truthy() == (op == JTrue) {
                            next = (pc as isize + u16_at(2) as i16 as isize) as usize;
                        }
                        None
                    }
                    JLess | JLessN | JLeN | JStrictEq | JStrictNeq | IncAndJLessN => {
                        let mut a = r(1);
                        let b = r(2);
                        if op == IncAndJLessN {
                            a = Value::Number(a.number() + 1.0);
                            regs[ins[1] as usize] = a.clone();
                        }
                        if matches!(op, JLessN | JLeN | IncAndJLessN) {
                            assert!(matches!((&a, &b), (Value::Number(_), Value::Number(_))));
                        }
                        let take = match op {
                            JStrictEq => a.same(&b),
                            JStrictNeq => !a.same(&b),
                            JLeN => a.number() <= b.number(),
                            _ => a.number() < b.number(),
                        };
                        if take {
                            next = (pc as isize + u16_at(3) as i16 as isize) as usize;
                        }
                        None
                    }
                    NewObject => Some(Value::Object(Rc::default())),
                    NewObjectWithProto => Some(Value::Object(Rc::new(RefCell::new(Object {
                        properties: Vec::new(),
                        prototype: Some(r(2)),
                    })))),
                    NewObjectWithBuffer => {
                        let properties = self
                            .module
                            .obj_template(u16_at(2))
                            .unwrap()
                            .into_iter()
                            .map(|(k, v)| (self.string(k), self.literal(v)))
                            .collect();
                        Some(Value::Object(Rc::new(RefCell::new(Object {
                            properties,
                            prototype: None,
                        }))))
                    }
                    PutOwnBySlot => {
                        let Value::Object(object) = r(1) else {
                            panic!("not an object")
                        };
                        object.borrow_mut().properties[ins[2] as usize].1 = r(3);
                        None
                    }
                    GetById => Some(Self::get(&r(2), &self.string(u16_at(3) as u32))),
                    GetByVal => Some(Self::get(&r(2), &r(3).text())),
                    GetLength => Some(Self::get(&r(2), "length")),
                    PutById => {
                        Self::put(&r(1), &self.string(u16_at(3) as u32), r(2));
                        None
                    }
                    PutByVal => {
                        Self::put(&r(1), &r(2).text(), r(3));
                        None
                    }
                    DeleteById | DeleteByVal => {
                        let key = if op == DeleteById {
                            self.string(u16_at(3) as u32)
                        } else {
                            r(3).text()
                        };
                        Self::delete(&r(2), &key);
                        Some(Value::Bool(true))
                    }
                    NewArray => Some(Value::Array(Rc::default())),
                    NewArrayWithBuffer => Some(Value::Array(Rc::new(RefCell::new(
                        self.module
                            .arr_template(u16_at(2))
                            .unwrap()
                            .into_iter()
                            .map(|v| self.literal(v))
                            .collect(),
                    )))),
                    ArrayPush => {
                        let Value::Array(array) = r(1) else {
                            panic!("not an array")
                        };
                        array.borrow_mut().push(r(2));
                        None
                    }
                    NewClosure => Some(Value::Closure(Rc::new(RefCell::new(Closure {
                        function: u16_at(2) as u32,
                        upvalues: vec![Value::Undefined; ins[4] as usize],
                        properties: HashMap::new(),
                    })))),
                    NewClosure1 => Some(Value::Closure(Rc::new(RefCell::new(Closure {
                        function: u16_at(2) as u32,
                        upvalues: vec![r(4)],
                        properties: HashMap::new(),
                    })))),
                    SetClosureUpval => {
                        let Value::Closure(closure) = r(1) else {
                            panic!("not a closure")
                        };
                        closure.borrow_mut().upvalues[ins[2] as usize] = r(3);
                        None
                    }
                    GetUpval => Some(upvalues[ins[2] as usize].clone()),
                    NewCell => Some(Value::Cell(Rc::new(RefCell::new(r(2))))),
                    LoadCell => {
                        let Value::Cell(cell) = r(2) else {
                            panic!("not a cell")
                        };
                        Some(cell.borrow().clone())
                    }
                    StoreCell => {
                        let Value::Cell(cell) = r(1) else {
                            panic!("not a cell")
                        };
                        *cell.borrow_mut() = r(2);
                        None
                    }
                    Call0 => Some(self.call(r(2), Value::Undefined, &[])?),
                    Call1 => Some(self.call(r(2), Value::Undefined, &[r(3)])?),
                    Call2 => Some(self.call(r(2), Value::Undefined, &[r(3), r(4)])?),
                    Call3 => Some(self.call(r(2), Value::Undefined, &[r(3), r(4), r(5)])?),
                    CallProp0 => {
                        let obj = r(2);
                        let callee = Self::get(&obj, &self.string(u16_at(3) as u32));
                        Some(self.call(callee, obj, &[])?)
                    }
                    Call | Construct => {
                        let base = ins[2] as usize;
                        let callee = regs[base].clone();
                        let args = regs[base + 2..base + 2 + ins[3] as usize].to_vec();
                        if op == Construct && matches!(callee, Value::Closure(_)) {
                            let prototype = Self::get(&callee, "prototype");
                            let receiver = Value::Object(Rc::new(RefCell::new(Object {
                                properties: Vec::new(),
                                prototype: Some(prototype),
                            })));
                            let value = self.call(callee, receiver.clone(), &args)?;
                            Some(
                                if matches!(
                                    value,
                                    Value::Object(_) | Value::Array(_) | Value::Closure(_)
                                ) {
                                    value
                                } else {
                                    receiver
                                },
                            )
                        } else {
                            Some(self.call(callee, regs[base + 1].clone(), &args)?)
                        }
                    }
                    CallBuiltin => panic!("oracle has no implicit runtime builtins"),
                };
                if let Some(value) = assign {
                    regs[ins[1] as usize] = value;
                }
                Ok(None)
            })();
            match operation {
                Ok(Some(returned)) => return Ok(returned),
                Ok(None) => pc = next,
                Err(exception) => {
                    let handler = (0..meta.exc_count)
                        .filter_map(|i| self.module.exception_handler(meta.exc_start + i as u32))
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
