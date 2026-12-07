//! Opt-in `serde` direct-to-JS bridge (`features = ["serde"]`) avoiding intermediate JSON text.
//!
//! Strictly cycle-safe, side-effect-free on `from_js` (never invokes JS getters), depth-capped
//! (`MAX_DEPTH = 64`), and fully GC-rooted via `RootScope` on `to_js`.
//!
//! @ref LLP 0014.002#21-opt-in-serde-feature-on-cratesibex-seam-cratesibex-seamsrcserde_bridgers — ibex-seam serde bridge

use crate::direct::{
    alloc_uint8_array_from_bytes, new_plain_array, new_plain_object, push_plain_array,
    set_plain_prop,
};
use ibex_heap::{
    ArrayBufferCell, ArrayCell, CellHeader, CellKind, DoubleArrayCell, ElementsKind, ObjectCell,
    TypedArrayCell,
};
use ibex_value::{HeapPtr32, Value};
use ibex_vm::Vm;
use ibex_vm::array::{array_get, array_len};
use ibex_vm::object::read_own_slot;
use ibex_vm::shape::{PROP_ACCESSOR, PROP_ENUMERABLE};
use ibex_vm::string::{heap_string_to_rust, string_parts};
use serde::de::{self, DeserializeSeed, MapAccess, SeqAccess, Visitor};
use serde::ser::{
    self, SerializeMap, SerializeSeq, SerializeStruct, SerializeStructVariant, SerializeTuple,
    SerializeTupleStruct, SerializeTupleVariant,
};
use std::fmt;

pub const MAX_SERDE_DEPTH: usize = 64;
pub const MAX_SERDE_NODES: usize = 65_536;
pub const MAX_SERDE_BYTES: usize = 4 * 1024 * 1024;

/// Fixed-capacity stack of active ancestor object pointers (bounded by `MAX_SERDE_DEPTH`).
/// Zero heap allocations and faster than `HashSet` at typical object nesting depths (1–8).
struct ActiveStack {
    ptrs: [u32; MAX_SERDE_DEPTH + 2],
    len: usize,
}

impl ActiveStack {
    #[inline]
    fn new() -> Self {
        Self {
            ptrs: [0; MAX_SERDE_DEPTH + 2],
            len: 0,
        }
    }
    #[inline]
    fn push(&mut self, raw: u32) -> bool {
        if self.ptrs[..self.len].contains(&raw) {
            return false;
        }
        if self.len < self.ptrs.len() {
            self.ptrs[self.len] = raw;
            self.len += 1;
        }
        true
    }
    #[inline]
    fn pop(&mut self) {
        self.len = self.len.saturating_sub(1);
    }
}

struct DeserBudget {
    remaining_nodes: usize,
    remaining_bytes: usize,
}

impl DeserBudget {
    fn new() -> Self {
        Self {
            remaining_nodes: MAX_SERDE_NODES,
            remaining_bytes: MAX_SERDE_BYTES,
        }
    }

    fn charge_node(&mut self) -> Result<(), SerdeSeamError> {
        if self.remaining_nodes == 0 {
            return Err(SerdeSeamError(format!(
                "deserialization node count exceeded max limit ({MAX_SERDE_NODES})"
            )));
        }
        self.remaining_nodes -= 1;
        Ok(())
    }

    fn charge_bytes(&mut self, n: usize) -> Result<(), SerdeSeamError> {
        if n > self.remaining_bytes {
            return Err(SerdeSeamError(format!(
                "deserialization payload size exceeded max limit ({MAX_SERDE_BYTES} bytes)"
            )));
        }
        self.remaining_bytes -= n;
        Ok(())
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SerdeSeamError(pub String);

impl fmt::Display for SerdeSeamError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for SerdeSeamError {}

impl ser::Error for SerdeSeamError {
    fn custom<T: fmt::Display>(msg: T) -> Self {
        Self(msg.to_string())
    }
}

impl de::Error for SerdeSeamError {
    fn custom<T: fmt::Display>(msg: T) -> Self {
        Self(msg.to_string())
    }
}

/// Serialize any `serde::Serialize` Rust value directly into a GC-managed JS [`Value`].
pub fn to_js<T: serde::Serialize + ?Sized>(
    vm: &mut Vm,
    value: &T,
) -> Result<Value, SerdeSeamError> {
    value.serialize(JsSerializer { vm, depth: 0 })
}

/// Deserialize a JS [`Value`] directly into any `serde::Deserialize` Rust type without JSON
/// text, without invoking JS getters, and rejecting cycles or nesting deeper than `MAX_SERDE_DEPTH`.
pub fn from_js<'de, T: serde::Deserialize<'de>>(
    vm: &Vm,
    val: Value,
) -> Result<T, SerdeSeamError> {
    if vm.heap.is_corrupt() {
        return Err(SerdeSeamError("cannot deserialize from corrupt heap".into()));
    }
    let mut seen = ActiveStack::new();
    let mut budget = DeserBudget::new();
    T::deserialize(JsDeserializer {
        vm,
        val,
        depth: 0,
        seen: &mut seen,
        budget: &mut budget,
    })
}

// ---- Serializer ----

struct JsSerializer<'a> {
    vm: &'a mut Vm,
    depth: usize,
}

impl<'a> JsSerializer<'a> {
    fn check_depth(&self) -> Result<usize, SerdeSeamError> {
        let next = self.depth + 1;
        if next > MAX_SERDE_DEPTH {
            return Err(SerdeSeamError(format!(
                "serialization depth exceeded max limit ({MAX_SERDE_DEPTH})"
            )));
        }
        Ok(next)
    }
}

impl<'a> ser::Serializer for JsSerializer<'a> {
    type Ok = Value;
    type Error = SerdeSeamError;
    type SerializeSeq = JsSeqSer<'a>;
    type SerializeTuple = JsSeqSer<'a>;
    type SerializeTupleStruct = JsSeqSer<'a>;
    type SerializeTupleVariant = JsTupleVariantSer<'a>;
    type SerializeMap = JsMapSer<'a>;
    type SerializeStruct = JsStructSer<'a>;
    type SerializeStructVariant = JsStructVariantSer<'a>;

    fn serialize_bool(self, v: bool) -> Result<Value, Self::Error> {
        Ok(Value::from_bool(v))
    }
    fn serialize_i8(self, v: i8) -> Result<Value, Self::Error> {
        Ok(Value::from_f64(v as f64))
    }
    fn serialize_i16(self, v: i16) -> Result<Value, Self::Error> {
        Ok(Value::from_f64(v as f64))
    }
    fn serialize_i32(self, v: i32) -> Result<Value, Self::Error> {
        Ok(Value::from_f64(v as f64))
    }
    fn serialize_i64(self, v: i64) -> Result<Value, Self::Error> {
        Ok(Value::from_f64(v as f64))
    }
    fn serialize_u8(self, v: u8) -> Result<Value, Self::Error> {
        Ok(Value::from_f64(v as f64))
    }
    fn serialize_u16(self, v: u16) -> Result<Value, Self::Error> {
        Ok(Value::from_f64(v as f64))
    }
    fn serialize_u32(self, v: u32) -> Result<Value, Self::Error> {
        Ok(Value::from_f64(v as f64))
    }
    fn serialize_u64(self, v: u64) -> Result<Value, Self::Error> {
        Ok(Value::from_f64(v as f64))
    }
    fn serialize_f32(self, v: f32) -> Result<Value, Self::Error> {
        Ok(Value::from_f64(v as f64))
    }
    fn serialize_f64(self, v: f64) -> Result<Value, Self::Error> {
        Ok(Value::from_f64(v))
    }
    fn serialize_char(self, v: char) -> Result<Value, Self::Error> {
        let mut buf = [0u8; 4];
        let s = v.encode_utf8(&mut buf);
        self.serialize_str(s)
    }
    fn serialize_str(self, v: &str) -> Result<Value, Self::Error> {
        let ptr = if v.is_empty() {
            self.vm.get_empty_str()
        } else if v.is_ascii() {
            self.vm.alloc_ascii(v.as_bytes())
        } else {
            self.vm.alloc_str(v)
        }
        .map_err(|_| SerdeSeamError("out of memory".into()))?;
        Ok(Value::from_string(ptr))
    }
    fn serialize_bytes(self, v: &[u8]) -> Result<Value, Self::Error> {
        alloc_uint8_array_from_bytes(self.vm, v)
            .map(|(view, _buf)| view)
            .map_err(|e| SerdeSeamError(e.to_string()))
    }
    fn serialize_none(self) -> Result<Value, Self::Error> {
        Ok(Value::NULL)
    }
    fn serialize_some<T: serde::Serialize + ?Sized>(self, value: &T) -> Result<Value, Self::Error> {
        let next = self.check_depth()?;
        value.serialize(JsSerializer {
            vm: self.vm,
            depth: next,
        })
    }
    fn serialize_unit(self) -> Result<Value, Self::Error> {
        Ok(Value::NULL)
    }
    fn serialize_unit_struct(self, _name: &'static str) -> Result<Value, Self::Error> {
        Ok(Value::NULL)
    }
    fn serialize_unit_variant(
        self,
        _name: &'static str,
        _variant_index: u32,
        variant: &'static str,
    ) -> Result<Value, Self::Error> {
        self.serialize_str(variant)
    }
    fn serialize_newtype_struct<T: serde::Serialize + ?Sized>(
        self,
        _name: &'static str,
        value: &T,
    ) -> Result<Value, Self::Error> {
        let next = self.check_depth()?;
        value.serialize(JsSerializer {
            vm: self.vm,
            depth: next,
        })
    }
    fn serialize_newtype_variant<T: serde::Serialize + ?Sized>(
        self,
        _name: &'static str,
        _variant_index: u32,
        variant: &'static str,
        value: &T,
    ) -> Result<Value, Self::Error> {
        let next = self.check_depth()?;
        let obj = new_plain_object(self.vm, 1).map_err(|e| SerdeSeamError(e.to_string()))?;
        let r_obj = self.vm.push_root(obj);
        let val = value.serialize(JsSerializer {
            vm: self.vm,
            depth: next,
        });
        let val = match val {
            Ok(v) => v,
            Err(e) => {
                self.vm.pop_roots(r_obj);
                return Err(e);
            }
        };
        let obj_live = self.vm.root_at(r_obj);
        let res = set_plain_prop(self.vm, obj_live, variant, val)
            .map_err(|e| SerdeSeamError(e.to_string()));
        let final_obj = self.vm.root_at(r_obj);
        self.vm.pop_roots(r_obj);
        res?;
        Ok(final_obj)
    }
    fn serialize_seq(self, len: Option<usize>) -> Result<Self::SerializeSeq, Self::Error> {
        let next = self.check_depth()?;
        let arr = new_plain_array(self.vm, len.unwrap_or(0).min(MAX_SERDE_NODES))
            .map_err(|e| SerdeSeamError(e.to_string()))?;
        let root_idx = self.vm.push_root(arr);
        Ok(JsSeqSer {
            vm: self.vm,
            root_idx,
            depth: next,
        })
    }
    fn serialize_tuple(self, len: usize) -> Result<Self::SerializeTuple, Self::Error> {
        self.serialize_seq(Some(len))
    }
    fn serialize_tuple_struct(
        self,
        _name: &'static str,
        len: usize,
    ) -> Result<Self::SerializeTupleStruct, Self::Error> {
        self.serialize_seq(Some(len))
    }
    fn serialize_tuple_variant(
        self,
        _name: &'static str,
        _variant_index: u32,
        variant: &'static str,
        len: usize,
    ) -> Result<Self::SerializeTupleVariant, Self::Error> {
        let next = self.check_depth()?;
        let arr =
            new_plain_array(self.vm, len.min(1024)).map_err(|e| SerdeSeamError(e.to_string()))?;
        let root_idx = self.vm.push_root(arr);
        Ok(JsTupleVariantSer {
            vm: self.vm,
            variant,
            root_idx,
            depth: next,
        })
    }
    fn serialize_map(self, len: Option<usize>) -> Result<Self::SerializeMap, Self::Error> {
        let next = self.check_depth()?;
        let obj = new_plain_object(self.vm, len.unwrap_or(4).min(64) as u16)
            .map_err(|e| SerdeSeamError(e.to_string()))?;
        let root_idx = self.vm.push_root(obj);
        Ok(JsMapSer {
            vm: self.vm,
            root_idx,
            pending_key: None,
            depth: next,
        })
    }
    fn serialize_struct(
        self,
        _name: &'static str,
        len: usize,
    ) -> Result<Self::SerializeStruct, Self::Error> {
        let next = self.check_depth()?;
        let obj = new_plain_object(self.vm, len.min(64) as u16)
            .map_err(|e| SerdeSeamError(e.to_string()))?;
        let root_idx = self.vm.push_root(obj);
        Ok(JsStructSer {
            vm: self.vm,
            root_idx,
            depth: next,
        })
    }
    fn serialize_struct_variant(
        self,
        _name: &'static str,
        _variant_index: u32,
        variant: &'static str,
        len: usize,
    ) -> Result<Self::SerializeStructVariant, Self::Error> {
        let next = self.check_depth()?;
        let obj = new_plain_object(self.vm, len.min(64) as u16)
            .map_err(|e| SerdeSeamError(e.to_string()))?;
        let root_idx = self.vm.push_root(obj);
        Ok(JsStructVariantSer {
            vm: self.vm,
            variant,
            root_idx,
            depth: next,
        })
    }
}

struct JsSeqSer<'a> {
    vm: &'a mut Vm,
    root_idx: usize,
    depth: usize,
}

impl Drop for JsSeqSer<'_> {
    fn drop(&mut self) {
        self.vm.pop_roots(self.root_idx);
    }
}

impl SerializeSeq for JsSeqSer<'_> {
    type Ok = Value;
    type Error = SerdeSeamError;

    fn serialize_element<T: serde::Serialize + ?Sized>(&mut self, value: &T) -> Result<(), Self::Error> {
        let v = value.serialize(JsSerializer {
            vm: self.vm,
            depth: self.depth,
        })?;
        let arr = self.vm.root_at(self.root_idx);
        push_plain_array(self.vm, arr, v).map_err(|e| SerdeSeamError(e.to_string()))
    }
    fn end(self) -> Result<Value, Self::Error> {
        Ok(self.vm.root_at(self.root_idx))
    }
}

impl SerializeTuple for JsSeqSer<'_> {
    type Ok = Value;
    type Error = SerdeSeamError;
    fn serialize_element<T: serde::Serialize + ?Sized>(&mut self, value: &T) -> Result<(), Self::Error> {
        SerializeSeq::serialize_element(self, value)
    }
    fn end(self) -> Result<Value, Self::Error> {
        SerializeSeq::end(self)
    }
}

impl SerializeTupleStruct for JsSeqSer<'_> {
    type Ok = Value;
    type Error = SerdeSeamError;
    fn serialize_field<T: serde::Serialize + ?Sized>(&mut self, value: &T) -> Result<(), Self::Error> {
        SerializeSeq::serialize_element(self, value)
    }
    fn end(self) -> Result<Value, Self::Error> {
        SerializeSeq::end(self)
    }
}

struct JsTupleVariantSer<'a> {
    vm: &'a mut Vm,
    variant: &'static str,
    root_idx: usize,
    depth: usize,
}

impl Drop for JsTupleVariantSer<'_> {
    fn drop(&mut self) {
        self.vm.pop_roots(self.root_idx);
    }
}

impl SerializeTupleVariant for JsTupleVariantSer<'_> {
    type Ok = Value;
    type Error = SerdeSeamError;

    fn serialize_field<T: serde::Serialize + ?Sized>(&mut self, value: &T) -> Result<(), Self::Error> {
        let v = value.serialize(JsSerializer {
            vm: self.vm,
            depth: self.depth,
        })?;
        let arr = self.vm.root_at(self.root_idx);
        push_plain_array(self.vm, arr, v).map_err(|e| SerdeSeamError(e.to_string()))
    }

    fn end(self) -> Result<Value, Self::Error> {
        let outer = new_plain_object(self.vm, 1).map_err(|e| SerdeSeamError(e.to_string()))?;
        let r_outer = self.vm.push_root(outer);
        let arr = self.vm.root_at(self.root_idx);
        let outer_live = self.vm.root_at(r_outer);
        set_plain_prop(self.vm, outer_live, self.variant, arr)
            .map_err(|e| SerdeSeamError(e.to_string()))?;
        Ok(self.vm.root_at(r_outer))
    }
}

struct JsMapSer<'a> {
    vm: &'a mut Vm,
    root_idx: usize,
    pending_key: Option<String>,
    depth: usize,
}

impl Drop for JsMapSer<'_> {
    fn drop(&mut self) {
        self.vm.pop_roots(self.root_idx);
    }
}

impl SerializeMap for JsMapSer<'_> {
    type Ok = Value;
    type Error = SerdeSeamError;

    fn serialize_key<T: serde::Serialize + ?Sized>(&mut self, key: &T) -> Result<(), Self::Error> {
        let k = key.serialize(JsSerializer {
            vm: self.vm,
            depth: self.depth,
        })?;
        let s = if k.is_string() {
            unsafe { heap_string_to_rust(&self.vm.heap, k.as_ptr().unwrap()) }
        } else {
            self.vm.format_value_inert(k)
        };
        self.pending_key = Some(s);
        Ok(())
    }

    fn serialize_value<T: serde::Serialize + ?Sized>(&mut self, value: &T) -> Result<(), Self::Error> {
        let key = self
            .pending_key
            .take()
            .ok_or_else(|| SerdeSeamError("serialize_value called before serialize_key".into()))?;
        let v = value.serialize(JsSerializer {
            vm: self.vm,
            depth: self.depth,
        })?;
        let obj = self.vm.root_at(self.root_idx);
        set_plain_prop(self.vm, obj, &key, v).map_err(|e| SerdeSeamError(e.to_string()))
    }

    fn end(self) -> Result<Value, Self::Error> {
        Ok(self.vm.root_at(self.root_idx))
    }
}

struct JsStructSer<'a> {
    vm: &'a mut Vm,
    root_idx: usize,
    depth: usize,
}

impl Drop for JsStructSer<'_> {
    fn drop(&mut self) {
        self.vm.pop_roots(self.root_idx);
    }
}

impl SerializeStruct for JsStructSer<'_> {
    type Ok = Value;
    type Error = SerdeSeamError;

    fn serialize_field<T: serde::Serialize + ?Sized>(
        &mut self,
        key: &'static str,
        value: &T,
    ) -> Result<(), Self::Error> {
        let v = value.serialize(JsSerializer {
            vm: self.vm,
            depth: self.depth,
        })?;
        let obj = self.vm.root_at(self.root_idx);
        set_plain_prop(self.vm, obj, key, v).map_err(|e| SerdeSeamError(e.to_string()))
    }

    fn end(self) -> Result<Value, Self::Error> {
        Ok(self.vm.root_at(self.root_idx))
    }
}

struct JsStructVariantSer<'a> {
    vm: &'a mut Vm,
    variant: &'static str,
    root_idx: usize,
    depth: usize,
}

impl Drop for JsStructVariantSer<'_> {
    fn drop(&mut self) {
        self.vm.pop_roots(self.root_idx);
    }
}

impl SerializeStructVariant for JsStructVariantSer<'_> {
    type Ok = Value;
    type Error = SerdeSeamError;

    fn serialize_field<T: serde::Serialize + ?Sized>(
        &mut self,
        key: &'static str,
        value: &T,
    ) -> Result<(), Self::Error> {
        let v = value.serialize(JsSerializer {
            vm: self.vm,
            depth: self.depth,
        })?;
        let inner = self.vm.root_at(self.root_idx);
        set_plain_prop(self.vm, inner, key, v).map_err(|e| SerdeSeamError(e.to_string()))
    }

    fn end(self) -> Result<Value, Self::Error> {
        let outer = new_plain_object(self.vm, 1).map_err(|e| SerdeSeamError(e.to_string()))?;
        let r_outer = self.vm.push_root(outer);
        let inner = self.vm.root_at(self.root_idx);
        let outer_live = self.vm.root_at(r_outer);
        set_plain_prop(self.vm, outer_live, self.variant, inner)
            .map_err(|e| SerdeSeamError(e.to_string()))?;
        Ok(self.vm.root_at(r_outer))
    }
}

// ---- Deserializer ----

struct JsDeserializer<'a> {
    vm: &'a Vm,
    val: Value,
    depth: usize,
    seen: &'a mut ActiveStack,
    budget: &'a mut DeserBudget,
}

impl<'a> JsDeserializer<'a> {
    fn borrow_bytes(
        &mut self,
        ptr: HeapPtr32,
        kind: CellKind,
    ) -> Result<Option<&'a [u8]>, SerdeSeamError> {
        match kind {
            CellKind::TypedArray => {
                let ta = unsafe { &*(self.vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
                if ibex_vm::typed_array::is_typed_array_detached(self.vm, ta) {
                    return Ok(Some(&[]));
                }
                let byte_len = ibex_vm::typed_array::typed_array_effective_byte_len(self.vm, ta);
                self.budget.charge_bytes(byte_len)?;
                if byte_len == 0 {
                    return Ok(Some(&[]));
                }
                let slice = unsafe {
                    self.vm.heap.ept.resolve_subslice(
                        ta.ept_handle,
                        ibex_heap::EPT_KIND_BUFFER,
                        ta.byte_offset as usize,
                        byte_len,
                    )
                }
                .unwrap_or(&[]);
                Ok(Some(slice))
            }
            CellKind::ArrayBuffer => {
                let ab = unsafe { &*(self.vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
                let len = ab.header.extra as usize;
                if !self.vm.heap.ept.is_live(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER) || len == 0
                {
                    return Ok(Some(&[]));
                }
                self.budget.charge_bytes(len)?;
                let slice = unsafe {
                    self.vm.heap.ept.resolve_subslice(
                        ab.ept_handle,
                        ibex_heap::EPT_KIND_BUFFER,
                        0,
                        len,
                    )
                }
                .unwrap_or(&[]);
                Ok(Some(slice))
            }
            _ => Ok(None),
        }
    }

    fn collect_object_entries(
        &mut self,
        ptr: HeapPtr32,
    ) -> Result<Vec<(&'a str, Value)>, SerdeSeamError> {
        let sh = unsafe { (*(self.vm.heap.ptr_to_raw(ptr) as *const ObjectCell)).header.extra };
        let own = self.vm.shapes.own_keys_in_order(sh);
        let mut entries = Vec::with_capacity(own.len());
        for (atom, desc) in own {
            if (desc.attrs & PROP_ENUMERABLE) == 0 || (desc.attrs & PROP_ACCESSOR) != 0 {
                continue;
            }
            if (atom as usize) >= self.vm.roots.atoms.cells.len() {
                continue;
            }
            let name = self.vm.roots.atoms.get_str(atom);
            if ibex_vm::collections::is_hidden_prop_key(name) {
                continue;
            }
            self.budget.charge_bytes(name.len())?;
            entries.push((name, read_own_slot(self.vm, ptr, desc.slot)));
        }
        Ok(entries)
    }
}

impl<'de, 'a> de::Deserializer<'de> for JsDeserializer<'a> {
    type Error = SerdeSeamError;

    fn deserialize_any<V: Visitor<'de>>(mut self, visitor: V) -> Result<V::Value, Self::Error> {
        if self.depth > MAX_SERDE_DEPTH {
            return Err(SerdeSeamError(format!(
                "deserialization depth exceeded max limit ({MAX_SERDE_DEPTH})"
            )));
        }
        self.budget.charge_node()?;
        if self.val.is_undefined() || self.val.is_null() {
            return visitor.visit_unit();
        }
        if let Some(b) = self.val.as_bool() {
            return visitor.visit_bool(b);
        }
        if let Some(n) = self.val.as_f64() {
            // Strict upper bound `< 2^63` (exact in IEEE-754 f64) prevents `i64::MAX as f64` rounding
            // to `2^63` from saturating to `i64::MAX`, and keeps `-0.0` as `f64`.
            if n.fract() == 0.0
                && !(n == 0.0 && n.is_sign_negative())
                && n >= (i64::MIN as f64)
                && n < 9_223_372_036_854_775_808.0
            {
                let i = n as i64;
                if (i as f64) == n {
                    return visitor.visit_i64(i);
                }
            }
            return visitor.visit_f64(n);
        }
        if self.val.is_string() {
            let ptr = self.val.as_ptr().unwrap();
            let (raw, is_tb, _, _) = unsafe { string_parts(&self.vm.heap, ptr) };
            if !is_tb && raw.is_ascii() {
                self.budget.charge_bytes(raw.len())?;
                let s = unsafe { core::str::from_utf8_unchecked(raw) };
                return visitor.visit_str(s);
            }
            let s = unsafe { heap_string_to_rust(&self.vm.heap, ptr) };
            self.budget.charge_bytes(s.len())?;
            return visitor.visit_string(s);
        }
        let Some(ptr) = self.val.as_ptr().filter(|_| self.val.is_object()) else {
            return Err(SerdeSeamError("unsupported JS value kind for serde".into()));
        };
        let hdr = unsafe { *(self.vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        match hdr.kind() {
            Some(kind @ (CellKind::TypedArray | CellKind::ArrayBuffer)) => {
                let bytes = self.borrow_bytes(ptr, kind)?.unwrap_or(&[]);
                visitor.visit_bytes(bytes)
            }
            Some(CellKind::Array) => {
                if !self.seen.push(ptr.raw()) {
                    return Err(SerdeSeamError("circular reference in JS Array".into()));
                }
                let len = array_len(self.vm, ptr);
                if len > self.budget.remaining_nodes {
                    self.seen.pop();
                    return Err(SerdeSeamError(format!(
                        "JS Array length {len} exceeds deserialization node budget ({MAX_SERDE_NODES})"
                    )));
                }
                let packed_f64 = unsafe {
                    let ac = &*(self.vm.heap.ptr_to_raw(ptr) as *const ArrayCell);
                    if ac.header.aux() == (ElementsKind::PackedDouble as u16)
                        && ac.props.is_null()
                        && !ac.storage.is_null()
                    {
                        let st = self.vm.heap.ptr_to_raw(ac.storage);
                        let da = &*(st as *const DoubleArrayCell);
                        if (da.len as usize) >= len {
                            Some(core::slice::from_raw_parts(
                                st.add(core::mem::size_of::<DoubleArrayCell>()) as *const f64,
                                len,
                            ))
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                };
                let out = visitor.visit_seq(JsSeqDe {
                    vm: self.vm,
                    ptr,
                    packed_f64,
                    idx: 0,
                    len,
                    depth: self.depth + 1,
                    seen: self.seen,
                    budget: self.budget,
                });
                self.seen.pop();
                out
            }
            Some(CellKind::Object) => {
                if !self.seen.push(ptr.raw()) {
                    return Err(SerdeSeamError("circular reference in JS Object".into()));
                }
                let entries = match self.collect_object_entries(ptr) {
                    Ok(e) => e,
                    Err(err) => {
                        self.seen.pop();
                        return Err(err);
                    }
                };
                if entries.len() > self.budget.remaining_nodes {
                    self.seen.pop();
                    return Err(SerdeSeamError(format!(
                        "JS Object property count {} exceeds deserialization node budget ({MAX_SERDE_NODES})",
                        entries.len()
                    )));
                }
                let out = visitor.visit_map(JsMapDe {
                    vm: self.vm,
                    entries: entries.into_iter(),
                    pending_val: None,
                    depth: self.depth + 1,
                    seen: self.seen,
                    budget: self.budget,
                });
                self.seen.pop();
                out
            }
            _ => Err(SerdeSeamError(
                "non-plain JS object cannot be deserialized via serde".into(),
            )),
        }
    }

    fn deserialize_option<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        if self.depth > MAX_SERDE_DEPTH {
            return Err(SerdeSeamError(format!(
                "deserialization depth exceeded max limit ({MAX_SERDE_DEPTH})"
            )));
        }
        if self.val.is_null() || self.val.is_undefined() {
            visitor.visit_none()
        } else {
            visitor.visit_some(JsDeserializer {
                vm: self.vm,
                val: self.val,
                depth: self.depth + 1,
                seen: self.seen,
                budget: self.budget,
            })
        }
    }

    fn deserialize_newtype_struct<V: Visitor<'de>>(
        self,
        _name: &'static str,
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        if self.depth > MAX_SERDE_DEPTH {
            return Err(SerdeSeamError(format!(
                "deserialization depth exceeded max limit ({MAX_SERDE_DEPTH})"
            )));
        }
        visitor.visit_newtype_struct(JsDeserializer {
            vm: self.vm,
            val: self.val,
            depth: self.depth + 1,
            seen: self.seen,
            budget: self.budget,
        })
    }

    fn deserialize_enum<V: Visitor<'de>>(
        mut self,
        _name: &'static str,
        _variants: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        if self.depth > MAX_SERDE_DEPTH {
            return Err(SerdeSeamError(format!(
                "deserialization depth exceeded max limit ({MAX_SERDE_DEPTH})"
            )));
        }
        self.budget.charge_node()?;
        if self.val.is_string() {
            let ptr = self.val.as_ptr().unwrap();
            let (raw, is_tb, _, _) = unsafe { string_parts(&self.vm.heap, ptr) };
            if !is_tb && raw.is_ascii() {
                self.budget.charge_bytes(raw.len())?;
                let s = unsafe { core::str::from_utf8_unchecked(raw) };
                return visitor.visit_enum(de::value::StrDeserializer::<SerdeSeamError>::new(s));
            }
            let s = unsafe { heap_string_to_rust(&self.vm.heap, ptr) };
            self.budget.charge_bytes(s.len())?;
            return visitor.visit_enum(de::value::StringDeserializer::<SerdeSeamError>::new(s));
        }
        let Some(ptr) = self.val.as_ptr().filter(|_| self.val.is_object()) else {
            return Err(SerdeSeamError(
                "expected string or object for enum variant".into(),
            ));
        };
        let hdr = unsafe { *(self.vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        if hdr.kind() != Some(CellKind::Object) {
            return Err(SerdeSeamError("expected plain object for enum variant".into()));
        }
        if !self.seen.push(ptr.raw()) {
            return Err(SerdeSeamError("circular reference in JS enum Object".into()));
        }
        let entries = match self.collect_object_entries(ptr) {
            Ok(e) => e,
            Err(err) => {
                self.seen.pop();
                return Err(err);
            }
        };
        if entries.len() != 1 {
            self.seen.pop();
            return Err(SerdeSeamError(
                "enum object must have exactly one variant property".into(),
            ));
        }
        let (variant, payload) = entries.into_iter().next().unwrap();
        let out = visitor.visit_enum(JsEnumDe {
            vm: self.vm,
            variant,
            payload,
            depth: self.depth + 1,
            seen: self.seen,
            budget: self.budget,
        });
        self.seen.pop();
        out
    }

    serde::forward_to_deserialize_any! {
        bool i8 i16 i32 i64 u8 u16 u32 u64 f32 f64 char str string
        bytes byte_buf unit unit_struct seq tuple tuple_struct map struct
        identifier ignored_any
    }
}

struct JsSeqDe<'a> {
    vm: &'a Vm,
    ptr: HeapPtr32,
    packed_f64: Option<&'a [f64]>,
    idx: usize,
    len: usize,
    depth: usize,
    seen: &'a mut ActiveStack,
    budget: &'a mut DeserBudget,
}

impl<'de> SeqAccess<'de> for JsSeqDe<'_> {
    type Error = SerdeSeamError;

    #[inline]
    fn size_hint(&self) -> Option<usize> {
        Some(self.len.saturating_sub(self.idx))
    }

    fn next_element_seed<T: DeserializeSeed<'de>>(
        &mut self,
        seed: T,
    ) -> Result<Option<T::Value>, Self::Error> {
        if self.idx >= self.len {
            return Ok(None);
        }
        let val = if let Some(f64s) = self.packed_f64 {
            Value::from_f64(f64s[self.idx])
        } else {
            array_get(self.vm, self.ptr, self.idx)
        };
        self.idx += 1;
        seed.deserialize(JsDeserializer {
            vm: self.vm,
            val,
            depth: self.depth,
            seen: self.seen,
            budget: self.budget,
        })
        .map(Some)
    }
}

struct JsMapDe<'a> {
    vm: &'a Vm,
    entries: std::vec::IntoIter<(&'a str, Value)>,
    pending_val: Option<Value>,
    depth: usize,
    seen: &'a mut ActiveStack,
    budget: &'a mut DeserBudget,
}

impl<'de> MapAccess<'de> for JsMapDe<'_> {
    type Error = SerdeSeamError;

    #[inline]
    fn size_hint(&self) -> Option<usize> {
        Some(self.entries.len())
    }

    fn next_key_seed<K: DeserializeSeed<'de>>(
        &mut self,
        seed: K,
    ) -> Result<Option<K::Value>, Self::Error> {
        let Some((k, v)) = self.entries.next() else {
            return Ok(None);
        };
        self.pending_val = Some(v);
        seed.deserialize(de::value::StrDeserializer::<SerdeSeamError>::new(k))
            .map(Some)
    }

    fn next_value_seed<V: DeserializeSeed<'de>>(
        &mut self,
        seed: V,
    ) -> Result<V::Value, Self::Error> {
        let val = self
            .pending_val
            .take()
            .ok_or_else(|| SerdeSeamError("next_value called before next_key".into()))?;
        seed.deserialize(JsDeserializer {
            vm: self.vm,
            val,
            depth: self.depth,
            seen: self.seen,
            budget: self.budget,
        })
    }
}

struct JsEnumDe<'a> {
    vm: &'a Vm,
    variant: &'a str,
    payload: Value,
    depth: usize,
    seen: &'a mut ActiveStack,
    budget: &'a mut DeserBudget,
}

impl<'de, 'a> de::EnumAccess<'de> for JsEnumDe<'a> {
    type Error = SerdeSeamError;
    type Variant = JsVariantDe<'a>;

    fn variant_seed<V: DeserializeSeed<'de>>(
        self,
        seed: V,
    ) -> Result<(V::Value, Self::Variant), Self::Error> {
        let v = seed.deserialize(de::value::StrDeserializer::<SerdeSeamError>::new(
            self.variant,
        ))?;
        Ok((
            v,
            JsVariantDe {
                vm: self.vm,
                payload: self.payload,
                depth: self.depth,
                seen: self.seen,
                budget: self.budget,
            },
        ))
    }
}

struct JsVariantDe<'a> {
    vm: &'a Vm,
    payload: Value,
    depth: usize,
    seen: &'a mut ActiveStack,
    budget: &'a mut DeserBudget,
}

impl<'de> de::VariantAccess<'de> for JsVariantDe<'_> {
    type Error = SerdeSeamError;

    fn unit_variant(self) -> Result<(), Self::Error> {
        if !self.payload.is_null() && !self.payload.is_undefined() {
            return Err(SerdeSeamError(
                "unit enum variant cannot carry a non-null payload".into(),
            ));
        }
        Ok(())
    }
    fn newtype_variant_seed<T: DeserializeSeed<'de>>(self, seed: T) -> Result<T::Value, Self::Error> {
        seed.deserialize(JsDeserializer {
            vm: self.vm,
            val: self.payload,
            depth: self.depth,
            seen: self.seen,
            budget: self.budget,
        })
    }
    fn tuple_variant<V: Visitor<'de>>(
        self,
        _len: usize,
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        de::Deserializer::deserialize_any(
            JsDeserializer {
                vm: self.vm,
                val: self.payload,
                depth: self.depth,
                seen: self.seen,
                budget: self.budget,
            },
            visitor,
        )
    }
    fn struct_variant<V: Visitor<'de>>(
        self,
        _fields: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        de::Deserializer::deserialize_any(
            JsDeserializer {
                vm: self.vm,
                val: self.payload,
                depth: self.depth,
                seen: self.seen,
                budget: self.budget,
            },
            visitor,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ibex_compile::{CompileOptions, compile_source};
    use ibex_vm::VmConfig;
    use std::collections::BTreeMap;

    #[test]
    fn roundtrip_nested_maps_vecs_and_cycle_rejection() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let mut map: BTreeMap<String, Vec<i64>> = BTreeMap::new();
        map.insert("primes".into(), vec![2, 3, 5, 7]);
        map.insert("empty".into(), vec![]);
        let js_val = to_js(&mut vm, &map).unwrap();
        let back: BTreeMap<String, Vec<i64>> = from_js(&vm, js_val).unwrap();
        assert_eq!(back, map);

        // Circular JS object rejected cleanly without recursing!
        let ibc = compile_source(
            "globalThis.cyc = { a: 1 }; globalThis.cyc.self = globalThis.cyc;",
            &CompileOptions::default(),
        )
        .unwrap();
        vm.run_module(ibc).unwrap();
        let cyc = vm.get_global("cyc");
        let err = from_js::<BTreeMap<String, i64>>(&vm, cyc).unwrap_err();
        assert!(err.0.contains("circular"), "got: {err}");

        // Sparse array & exponential DAG rejected cleanly without host OOM!
        let ibc2 = compile_source(
            r#"
            globalThis.sparse = new Array(4294967295);
            let a = [1, 1];
            for (let i = 0; i < 20; i++) a = [a, a];
            globalThis.dag = a;
            globalThis.negZero = -0;
            "#,
            &CompileOptions::default(),
        )
        .unwrap();
        vm.run_module(ibc2).unwrap();
        let sparse_val = vm.get_global("sparse");
        assert!(from_js::<Vec<Option<i64>>>(&vm, sparse_val).is_err());

        struct AnyTree;
        impl<'de> de::Deserialize<'de> for AnyTree {
            fn deserialize<D: de::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                struct V;
                impl<'de> Visitor<'de> for V {
                    type Value = AnyTree;
                    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                        f.write_str("any tree")
                    }
                    fn visit_i64<E>(self, _: i64) -> Result<Self::Value, E> {
                        Ok(AnyTree)
                    }
                    fn visit_f64<E>(self, _: f64) -> Result<Self::Value, E> {
                        Ok(AnyTree)
                    }
                    fn visit_seq<A: SeqAccess<'de>>(
                        self,
                        mut seq: A,
                    ) -> Result<Self::Value, A::Error> {
                        while seq.next_element::<AnyTree>()?.is_some() {}
                        Ok(AnyTree)
                    }
                }
                deserializer.deserialize_any(V)
            }
        }
        let dag_val = vm.get_global("dag");
        assert!(from_js::<AnyTree>(&vm, dag_val).is_err());
        let nz_val = vm.get_global("negZero");
        let nz: f64 = from_js(&vm, nz_val).unwrap();
        assert!(nz == 0.0 && nz.is_sign_negative(), "expected -0.0");
    }

    #[test]
    fn wave4_zero_copy_bytes_borrowed_keys_packed_double_and_enums() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let ibc = compile_source(
            r#"
            const backing = new Uint8Array([10, 20, 30, 40, 50, 60]);
            globalThis.sub = backing.subarray(2, 5);
            globalThis.ab = backing.buffer;
            const det = new Uint8Array([1, 2, 3]);
            det.buffer.transfer();
            globalThis.detached = det;
            globalThis.pd = [1.5, -2.25, 0, 42.5];
            globalThis.rec = { id: 7, tag: "ascii", uni: "café🚀" };
            globalThis.unitEnum = "Beta";
            globalThis.objEnum = { Payload: 99 };
            "#,
            &CompileOptions::default(),
        )
        .unwrap();
        vm.run_module(ibc).unwrap();

        // 1. Zero-copy visit_bytes on Uint8Array subarray & ArrayBuffer + detached rejection
        struct BorrowedBytes(Vec<u8>);
        impl<'de> de::Deserialize<'de> for BorrowedBytes {
            fn deserialize<D: de::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
                struct V;
                impl<'de> Visitor<'de> for V {
                    type Value = BorrowedBytes;
                    fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
                        f.write_str("bytes")
                    }
                    fn visit_bytes<E: de::Error>(self, v: &[u8]) -> Result<BorrowedBytes, E> {
                        Ok(BorrowedBytes(v.to_vec()))
                    }
                }
                d.deserialize_bytes(V)
            }
        }
        let sub_val = vm.get_global("sub");
        assert_eq!(from_js::<BorrowedBytes>(&vm, sub_val).unwrap().0, vec![30, 40, 50]);
        let ab_val = vm.get_global("ab");
        assert_eq!(
            from_js::<BorrowedBytes>(&vm, ab_val).unwrap().0,
            vec![10, 20, 30, 40, 50, 60]
        );
        let det_val = vm.get_global("detached");
        assert!(from_js::<BorrowedBytes>(&vm, det_val).unwrap().0.is_empty());

        // 2. PackedDouble direct slice fast path + size_hint
        let pd_val = vm.get_global("pd");
        let pd: Vec<f64> = from_js(&vm, pd_val).unwrap();
        assert_eq!(pd, vec![1.5, -2.25, 0.0, 42.5]);

        // 3. Borrowed identifier keys & ASCII/UTF-16 string deserialization
        let rec_val = vm.get_global("rec");
        let rec: BTreeMap<String, String> = {
            struct Rec(i64, String, String);
            impl<'de> de::Deserialize<'de> for Rec {
                fn deserialize<D: de::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
                    struct V;
                    impl<'de> Visitor<'de> for V {
                        type Value = Rec;
                        fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
                            f.write_str("rec")
                        }
                        fn visit_map<A: MapAccess<'de>>(self, mut m: A) -> Result<Rec, A::Error> {
                            assert_eq!(m.size_hint(), Some(3));
                            let (mut id, mut tag, mut uni) = (0, String::new(), String::new());
                            while let Some(k) = m.next_key::<String>()? {
                                match k.as_str() {
                                    "id" => id = m.next_value()?,
                                    "tag" => tag = m.next_value()?,
                                    "uni" => uni = m.next_value()?,
                                    _ => {
                                        let _: de::IgnoredAny = m.next_value()?;
                                    }
                                }
                            }
                            Ok(Rec(id, tag, uni))
                        }
                    }
                    d.deserialize_map(V)
                }
            }
            let r: Rec = from_js(&vm, rec_val).unwrap();
            assert_eq!(r.0, 7);
            assert_eq!(r.1, "ascii");
            assert_eq!(r.2, "café🚀");
            let mut m = BTreeMap::new();
            m.insert("tag".into(), r.1);
            m.insert("uni".into(), r.2);
            m
        };
        let js_back = to_js(&mut vm, &rec).unwrap();
        let back: BTreeMap<String, String> = from_js(&vm, js_back).unwrap();
        assert_eq!(back, rec);

        // 4. Unit & externally-tagged enum deserialization with StrDeserializer
        #[derive(Debug, PartialEq)]
        enum Kind {
            Alpha,
            Beta,
            Payload(i64),
        }
        impl<'de> de::Deserialize<'de> for Kind {
            fn deserialize<D: de::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
                struct EV;
                impl<'de> Visitor<'de> for EV {
                    type Value = Kind;
                    fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
                        f.write_str("Kind")
                    }
                    fn visit_enum<A: de::EnumAccess<'de>>(self, data: A) -> Result<Kind, A::Error> {
                        let (tag, variant): (String, _) = data.variant()?;
                        match tag.as_str() {
                            "Alpha" => {
                                de::VariantAccess::unit_variant(variant)?;
                                Ok(Kind::Alpha)
                            }
                            "Beta" => {
                                de::VariantAccess::unit_variant(variant)?;
                                Ok(Kind::Beta)
                            }
                            "Payload" => Ok(Kind::Payload(
                                de::VariantAccess::newtype_variant(variant)?,
                            )),
                            _ => Err(de::Error::custom("unknown")),
                        }
                    }
                }
                d.deserialize_enum("Kind", &["Alpha", "Beta", "Payload"], EV)
            }
        }
        let unit_val = vm.get_global("unitEnum");
        let obj_val = vm.get_global("objEnum");
        assert_eq!(from_js::<Kind>(&vm, unit_val).unwrap(), Kind::Beta);
        assert_eq!(from_js::<Kind>(&vm, obj_val).unwrap(), Kind::Payload(99));
    }
}
