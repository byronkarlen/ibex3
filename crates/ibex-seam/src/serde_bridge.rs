//! Opt-in `serde` direct-to-JS bridge (`features = ["serde"]`) avoiding intermediate JSON text.
//!
//! Strictly cycle-safe, side-effect-free on `from_js` (never invokes JS getters), depth-capped
//! (`MAX_SERDE_DEPTH = 64`), and fully GC-rooted on `to_js`. Uses per-call shape caches so
//! cached `ShapeId`s never escape a single conversion across resets or VMs.
//!
//! @ref LLP 0014.002#21-opt-in-serde-feature-on-cratesibex-seam-cratesibex-seamsrcserde_bridgers — ibex-seam serde bridge
//! @ref LLP 0007.002#1-fast-shape-cached-serde_bridgers-zero-boilerplate-zero-external-shapeid — shape-cached serde fast path

use crate::direct::{
    alloc_uint8_array_from_bytes, new_plain_array, new_plain_object, set_plain_prop,
};
use crate::serde_fast::{
    ArrayStorageSlice, DeserBudget, DeserShapeCache, SeenSet, SerdeToJsCache,
    alloc_empty_root_object, alloc_str_nursery_fast, as_ascii_str_trusted, push_plain_array_fast,
    stamp_object_shape, static_key_eq, transition_prefix_in_place, try_match_inline_struct_plan,
    unpack_sv_fast, write_inline_slot_rooted,
};
pub use crate::serde_fast::{
    MAX_SERDE_BYTES, MAX_SERDE_DEPTH, MAX_SERDE_NODES, SerdeLimits, SerdeSeamError,
};
use ibex_heap::{ArrayBufferCell, CellHeader, CellKind, ObjectCell, TypedArrayCell};
use ibex_value::{HeapPtr32, Value};
use ibex_vm::Vm;
use ibex_vm::array::array_len;
use ibex_vm::object::read_own_slot;
use ibex_vm::string::heap_string_to_rust;
use serde::de::{self, DeserializeSeed, MapAccess, SeqAccess, Visitor};
use serde::ser::{
    self, SerializeMap, SerializeSeq, SerializeStruct, SerializeStructVariant, SerializeTuple,
    SerializeTupleStruct, SerializeTupleVariant,
};

/// Serialize any `serde::Serialize` Rust value directly into a GC-managed JS [`Value`].
pub fn to_js<T: serde::Serialize + ?Sized>(
    vm: &mut Vm,
    value: &T,
) -> Result<Value, SerdeSeamError> {
    let mut cache = SerdeToJsCache::default();
    value.serialize(JsSerializer {
        vm,
        depth: 0,
        cache: &mut cache,
    })
}

/// Deserialize a JS [`Value`] directly into any `serde::Deserialize` Rust type without JSON
/// text, without invoking JS getters, and rejecting cycles or nesting deeper than
/// `MAX_SERDE_DEPTH`. Supports zero-copy `&'de str` / `&'de [u8]` borrowing tied to `&'de Vm`.
pub fn from_js<'de, T: serde::Deserialize<'de>>(
    vm: &'de Vm,
    val: Value,
) -> Result<T, SerdeSeamError> {
    from_js_with_limits(vm, val, SerdeLimits::default())
}

/// Deserialize a JS [`Value`] with explicit [`SerdeLimits`] (e.g. raised node/byte budgets for
/// trusted bulk record transfers).
pub fn from_js_with_limits<'de, T: serde::Deserialize<'de>>(
    vm: &'de Vm,
    val: Value,
    limits: SerdeLimits,
) -> Result<T, SerdeSeamError> {
    if vm.heap.is_corrupt() {
        return Err(SerdeSeamError("cannot deserialize from corrupt heap".into()));
    }
    let mut seen = SeenSet::default();
    let mut budget = DeserBudget::new(limits);
    let mut cache = DeserShapeCache::default();
    T::deserialize(JsDeserializer {
        vm,
        val,
        depth: 0,
        depth_ok: false,
        seen: &mut seen,
        budget: &mut budget,
        cache: &mut cache,
    })
}

// ---- Serializer ----

struct JsSerializer<'a> {
    vm: &'a mut Vm,
    depth: usize,
    cache: &'a mut SerdeToJsCache,
}

impl<'a> JsSerializer<'a> {
    #[inline(always)]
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
    #[inline(always)]
    fn serialize_str(self, v: &str) -> Result<Value, Self::Error> {
        alloc_str_nursery_fast(self.vm, v)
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
            cache: self.cache,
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
            cache: self.cache,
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
            cache: self.cache,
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
        let arr = new_plain_array(self.vm, len.unwrap_or(0).min(65_536))
            .map_err(|e| SerdeSeamError(e.to_string()))?;
        let root_idx = self.vm.push_root(arr);
        Ok(JsSeqSer {
            vm: self.vm,
            root_idx,
            depth: next,
            cache: self.cache,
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
        let arr = new_plain_array(self.vm, len.min(65_536))
            .map_err(|e| SerdeSeamError(e.to_string()))?;
        let root_idx = self.vm.push_root(arr);
        Ok(JsTupleVariantSer {
            vm: self.vm,
            variant,
            root_idx,
            depth: next,
            cache: self.cache,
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
            cache: self.cache,
        })
    }
    fn serialize_struct(
        self,
        name: &'static str,
        len: usize,
    ) -> Result<Self::SerializeStruct, Self::Error> {
        let next = self.check_depth()?;
        if let Some(cache_idx) = self.cache.find(name, len) {
            let inline_cap = self.cache.entries[cache_idx].inline_cap;
            let obj_ptr = alloc_empty_root_object(self.vm, inline_cap)
                .map_err(|e| SerdeSeamError(e.to_string()))?;
            let root_idx = self.vm.push_root(Value::from_object(obj_ptr));
            return Ok(JsStructSer {
                vm: self.vm,
                root_idx,
                depth: next,
                cache: self.cache,
                mode: StructSerMode::Fast {
                    cache_idx,
                    field_idx: 0,
                },
            });
        }
        let obj = new_plain_object(self.vm, len.min(64) as u16)
            .map_err(|e| SerdeSeamError(e.to_string()))?;
        let root_idx = self.vm.push_root(obj);
        // @ref LLP 0007.006#3-zero-alloc-single-struct-serde--inline-jsstructseqde-cratesibex-seam — skip futile root shape learning
        let eligible = self.depth > 0 && len > 0 && len <= 64;
        Ok(JsStructSer {
            vm: self.vm,
            root_idx,
            depth: next,
            cache: self.cache,
            mode: if eligible {
                StructSerMode::Learning {
                    name,
                    expected_len: len,
                    keys: Vec::with_capacity(len),
                    eligible: true,
                }
            } else {
                StructSerMode::Slow
            },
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
            cache: self.cache,
        })
    }
}

struct JsSeqSer<'a> {
    vm: &'a mut Vm,
    root_idx: usize,
    depth: usize,
    cache: &'a mut SerdeToJsCache,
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
            cache: self.cache,
        })?;
        let arr = self.vm.root_at(self.root_idx);
        push_plain_array_fast(self.vm, arr, v)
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
    cache: &'a mut SerdeToJsCache,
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
            cache: self.cache,
        })?;
        let arr = self.vm.root_at(self.root_idx);
        push_plain_array_fast(self.vm, arr, v)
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
    cache: &'a mut SerdeToJsCache,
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
            cache: self.cache,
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
            cache: self.cache,
        })?;
        let obj = self.vm.root_at(self.root_idx);
        set_plain_prop(self.vm, obj, &key, v).map_err(|e| SerdeSeamError(e.to_string()))
    }

    fn end(self) -> Result<Value, Self::Error> {
        Ok(self.vm.root_at(self.root_idx))
    }
}

enum StructSerMode {
    Fast {
        cache_idx: usize,
        field_idx: usize,
    },
    Learning {
        name: &'static str,
        expected_len: usize,
        keys: Vec<&'static str>,
        eligible: bool,
    },
    Slow,
}

struct JsStructSer<'a> {
    vm: &'a mut Vm,
    root_idx: usize,
    depth: usize,
    cache: &'a mut SerdeToJsCache,
    mode: StructSerMode,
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
            cache: self.cache,
        })?;
        match &mut self.mode {
            StructSerMode::Fast {
                cache_idx,
                field_idx,
            } => {
                let ci = *cache_idx;
                let fi = *field_idx;
                let matches = {
                    let keys = &self.cache.entries[ci].keys;
                    fi < keys.len() && static_key_eq(key, keys[fi])
                };
                if matches {
                    write_inline_slot_rooted(self.vm, self.root_idx, fi, v)
                        .map_err(|e| SerdeSeamError(e.to_string()))?;
                    *field_idx = fi + 1;
                    return Ok(());
                }
                // Key mismatch (unqualified struct-name collision or skipped field): materialize
                // the intermediate shape for slots `0..fi` in place and finish via set_plain_prop.
                transition_prefix_in_place(
                    self.vm,
                    self.root_idx,
                    &self.cache.entries[ci].key_atoms[..fi],
                );
                self.mode = StructSerMode::Slow;
                let obj = self.vm.root_at(self.root_idx);
                set_plain_prop(self.vm, obj, key, v).map_err(|e| SerdeSeamError(e.to_string()))
            }
            StructSerMode::Learning { keys, eligible, .. } => {
                let obj = self.vm.root_at(self.root_idx);
                set_plain_prop(self.vm, obj, key, v).map_err(|e| SerdeSeamError(e.to_string()))?;
                if *eligible {
                    if keys.len() < 64 {
                        keys.push(key);
                    } else {
                        *eligible = false;
                    }
                }
                Ok(())
            }
            StructSerMode::Slow => {
                let obj = self.vm.root_at(self.root_idx);
                set_plain_prop(self.vm, obj, key, v).map_err(|e| SerdeSeamError(e.to_string()))
            }
        }
    }

    fn end(mut self) -> Result<Value, Self::Error> {
        let mode = core::mem::replace(&mut self.mode, StructSerMode::Slow);
        match mode {
            StructSerMode::Fast {
                cache_idx,
                field_idx,
            } => {
                let entry = &self.cache.entries[cache_idx];
                if field_idx == entry.keys.len() {
                    stamp_object_shape(self.vm, self.root_idx, entry.shape_id);
                } else {
                    transition_prefix_in_place(
                        self.vm,
                        self.root_idx,
                        &entry.key_atoms[..field_idx],
                    );
                }
            }
            StructSerMode::Learning {
                name,
                expected_len,
                keys,
                eligible,
            } => {
                if eligible && let Some(obj_ptr) = self.vm.root_at(self.root_idx).as_ptr() {
                    self.cache
                        .try_learn(self.vm, obj_ptr, name, expected_len, keys);
                }
            }
            StructSerMode::Slow => {}
        }
        Ok(self.vm.root_at(self.root_idx))
    }
}

struct JsStructVariantSer<'a> {
    vm: &'a mut Vm,
    variant: &'static str,
    root_idx: usize,
    depth: usize,
    cache: &'a mut SerdeToJsCache,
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
            cache: self.cache,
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

struct JsDeserializer<'de, 'a> {
    vm: &'de Vm,
    val: Value,
    depth: usize,
    depth_ok: bool,
    seen: &'a mut SeenSet,
    budget: &'a mut DeserBudget,
    cache: &'a mut DeserShapeCache,
}

impl<'de, 'a> JsDeserializer<'de, 'a> {
    #[inline(always)]
    fn charge_leaf(&mut self) -> Result<(), SerdeSeamError> {
        if !self.depth_ok {
            self.budget.check_depth(self.depth)?;
        }
        self.budget.charge_node()
    }
    fn read_bytes_borrowed(
        &mut self,
        ptr: HeapPtr32,
        kind: CellKind,
    ) -> Result<Option<&'de [u8]>, SerdeSeamError> {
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
                if !self.vm.heap.ept.is_live(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER) || len == 0 {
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

    fn visit_plain_object_as_map<V: Visitor<'de>>(
        self,
        ptr: HeapPtr32,
        shape_idx: usize,
        visitor: V,
    ) -> Result<V::Value, SerdeSeamError> {
        let (entry_count, total_key_bytes) = {
            let s = &self.cache.shapes[shape_idx];
            (s.entries.len(), s.total_key_bytes)
        };
        self.budget.charge_bytes(total_key_bytes)?;
        if entry_count > self.budget.remaining_nodes {
            return Err(SerdeSeamError(format!(
                "JS Object property count {entry_count} exceeds deserialization node budget ({})",
                self.budget.max_nodes
            )));
        }
        self.seen.push(ptr.raw());
        let out = visitor.visit_map(JsShapeMapDe {
            vm: self.vm,
            ptr,
            shape_idx,
            idx: 0,
            len: entry_count,
            pending_slot: None,
            depth: self.depth + 1,
            seen: self.seen,
            budget: self.budget,
            cache: self.cache,
        });
        self.seen.pop();
        out
    }

    #[inline]
    fn read_non_ascii_string(&mut self, ptr: HeapPtr32) -> Result<String, SerdeSeamError> {
        let (raw, two_byte, unit_len, _) =
            unsafe { ibex_vm::string::string_parts(&self.vm.heap, ptr) };
        let min_utf8 = if two_byte { unit_len as usize } else { raw.len() };
        self.budget.charge_bytes(min_utf8)?;
        let s = unsafe { heap_string_to_rust(&self.vm.heap, ptr) };
        if s.len() > min_utf8 {
            self.budget.charge_bytes(s.len() - min_utf8)?;
        }
        Ok(s)
    }
}

macro_rules! impl_deser_small_int {
    ($($method:ident => $ty:ty, $visit:ident);+ $(;)?) => {
        $(
            #[inline(always)]
            fn $method<V: Visitor<'de>>(mut self, visitor: V) -> Result<V::Value, Self::Error> {
                if let Some(n) = self.val.as_f64() {
                    let v = n as $ty;
                    if (v as f64) == n && self.val.raw() != 0x8000_0000_0000_0000 {
                        self.charge_leaf()?;
                        return visitor.$visit(v);
                    }
                }
                self.deserialize_any(visitor)
            }
        )+
    };
}

impl<'de, 'a> de::Deserializer<'de> for JsDeserializer<'de, 'a> {
    type Error = SerdeSeamError;

    fn deserialize_any<V: Visitor<'de>>(mut self, visitor: V) -> Result<V::Value, Self::Error> {
        self.budget.check_depth(self.depth)?;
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
            if let Some(s) = crate::views::as_ascii_str(self.vm, self.val) {
                self.budget.charge_bytes(s.len())?;
                return visitor.visit_borrowed_str(s);
            }
            let ptr = self.val.as_ptr().unwrap();
            let s = self.read_non_ascii_string(ptr)?;
            return visitor.visit_string(s);
        }
        let Some(ptr) = self.val.as_ptr().filter(|_| self.val.is_object()) else {
            return Err(SerdeSeamError("unsupported JS value kind for serde".into()));
        };
        let hdr = unsafe { *(self.vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        match hdr.kind() {
            Some(kind @ (CellKind::TypedArray | CellKind::ArrayBuffer)) => {
                let bytes = self.read_bytes_borrowed(ptr, kind)?.unwrap_or(&[]);
                visitor.visit_borrowed_bytes(bytes)
            }
            Some(CellKind::Array) => {
                if self.seen.contains(&ptr.raw()) {
                    return Err(SerdeSeamError("circular reference in JS Array".into()));
                }
                let len = array_len(self.vm, ptr);
                if len > self.budget.remaining_nodes {
                    return Err(SerdeSeamError(format!(
                        "JS Array length {len} exceeds deserialization node budget ({})",
                        self.budget.max_nodes
                    )));
                }
                self.seen.push(ptr.raw());
                let storage = ArrayStorageSlice::borrow(self.vm, ptr, len);
                let out = visitor.visit_seq(JsSeqDe {
                    vm: self.vm,
                    ptr,
                    storage,
                    idx: 0,
                    len,
                    depth: self.depth + 1,
                    seen: self.seen,
                    budget: self.budget,
                    cache: self.cache,
                });
                self.seen.pop();
                out
            }
            Some(CellKind::Object) => {
                if self.seen.contains(&ptr.raw()) {
                    return Err(SerdeSeamError("circular reference in JS Object".into()));
                }
                let sh = unsafe { (*(self.vm.heap.ptr_to_raw(ptr) as *const ObjectCell)).header.extra };
                let shape_idx = self.cache.get_or_build_shape(self.vm, sh);
                self.visit_plain_object_as_map(ptr, shape_idx, visitor)
            }
            _ => Err(SerdeSeamError(
                "non-plain JS object cannot be deserialized via serde".into(),
            )),
        }
    }

    fn deserialize_struct<V: Visitor<'de>>(
        self,
        _name: &'static str,
        fields: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        let Some(ptr) = self.val.as_ptr().filter(|_| self.val.is_object()) else {
            return self.deserialize_any(visitor);
        };
        let hdr = unsafe { *(self.vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        if hdr.kind() != Some(CellKind::Object) {
            return self.deserialize_any(visitor);
        }
        self.budget.check_depth(self.depth)?;
        self.budget.charge_node()?;
        if self.seen.contains(&ptr.raw()) {
            return Err(SerdeSeamError("circular reference in JS Object".into()));
        }
        let sh = hdr.extra;
        // @ref LLP 0007.006#3-zero-alloc-single-struct-serde--inline-jsstructseqde-cratesibex-seam — zero-alloc single-struct path & inline slot plan
        let (slot_plan, plan_idx, total_key_bytes, shape_idx) = if self.depth == 0
            && let Some((arr, key_bytes)) = try_match_inline_struct_plan(self.vm, sh, fields)
        {
            (Some(arr), None, key_bytes, usize::MAX)
        } else {
            let pidx = self.cache.get_or_build_struct_plan(self.vm, sh, fields);
            let plan = &self.cache.struct_plans[pidx];
            let has_slots = plan.slots.is_some();
            (
                plan.inline_slots,
                if has_slots { Some(pidx) } else { None },
                plan.total_key_bytes,
                plan.shape_idx,
            )
        };
        if slot_plan.is_some() || plan_idx.is_some() {
            // @ref LLP 0007.007#3-final-runtime-polish — hoist per-struct field depth check once
            if !fields.is_empty() {
                self.budget.check_depth(self.depth + 1)?;
            }
            self.budget.charge_bytes(total_key_bytes)?;
            if fields.len() > self.budget.remaining_nodes {
                return Err(SerdeSeamError(format!(
                    "JS Object property count {} exceeds deserialization node budget ({})",
                    fields.len(),
                    self.budget.max_nodes
                )));
            }
            self.seen.push(ptr.raw());
            let inline_slots: &'de [ibex_value::SmallValue] = unsafe {
                core::slice::from_raw_parts(
                    self.vm
                        .heap
                        .ptr_to_raw(ptr)
                        .add(core::mem::size_of::<ibex_heap::ObjectCell>())
                        as *const ibex_value::SmallValue,
                    hdr.aux() as usize,
                )
            };
            let out = visitor.visit_seq(JsStructSeqDe {
                vm: self.vm,
                ptr,
                inline_slots,
                slot_plan: slot_plan.unwrap_or([0; 16]),
                use_inline_plan: slot_plan.is_some(),
                plan_idx: plan_idx.unwrap_or(0),
                idx: 0,
                len: fields.len(),
                depth: self.depth + 1,
                seen: self.seen,
                budget: self.budget,
                cache: self.cache,
            });
            self.seen.pop();
            return out;
        }
        self.visit_plain_object_as_map(ptr, shape_idx, visitor)
    }

    fn deserialize_option<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.budget.check_depth(self.depth)?;
        if self.val.is_null() || self.val.is_undefined() {
            visitor.visit_none()
        } else {
            visitor.visit_some(JsDeserializer {
                vm: self.vm,
                val: self.val,
                depth: self.depth + 1,
                depth_ok: false,
                seen: self.seen,
                budget: self.budget,
                cache: self.cache,
            })
        }
    }

    fn deserialize_newtype_struct<V: Visitor<'de>>(
        self,
        _name: &'static str,
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        self.budget.check_depth(self.depth)?;
        visitor.visit_newtype_struct(JsDeserializer {
            vm: self.vm,
            val: self.val,
            depth: self.depth + 1,
            depth_ok: false,
            seen: self.seen,
            budget: self.budget,
            cache: self.cache,
        })
    }

    fn deserialize_enum<V: Visitor<'de>>(
        mut self,
        _name: &'static str,
        _variants: &'static [&'static str],
        visitor: V,
    ) -> Result<V::Value, Self::Error> {
        self.budget.check_depth(self.depth)?;
        self.budget.charge_node()?;
        if self.val.is_string() {
            if let Some(s) = crate::views::as_ascii_str(self.vm, self.val) {
                self.budget.charge_bytes(s.len())?;
                return visitor
                    .visit_enum(de::value::BorrowedStrDeserializer::<SerdeSeamError>::new(s));
            }
            let s = self.read_non_ascii_string(self.val.as_ptr().unwrap())?;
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
        if self.seen.contains(&ptr.raw()) {
            return Err(SerdeSeamError("circular reference in JS enum Object".into()));
        }
        let shape_idx = self.cache.get_or_build_shape(self.vm, hdr.extra);
        let (entry_count, total_key_bytes, first_pair) = {
            let s = &self.cache.shapes[shape_idx];
            (s.entries.len(), s.total_key_bytes, s.entries.first().copied())
        };
        self.budget.charge_bytes(total_key_bytes)?;
        if entry_count != 1 {
            return Err(SerdeSeamError(
                "enum object must have exactly one variant property".into(),
            ));
        }
        let (atom, slot) = first_pair.unwrap();
        let variant = self.vm.roots.atoms.get_str(atom);
        let payload = read_own_slot(self.vm, ptr, slot);
        self.seen.push(ptr.raw());
        let out = visitor.visit_enum(JsEnumDe {
            vm: self.vm,
            variant,
            payload,
            depth: self.depth + 1,
            seen: self.seen,
            budget: self.budget,
            cache: self.cache,
        });
        self.seen.pop();
        out
    }

    // @ref LLP 0007.005#3-direct-typed-jsdeserializer--inline-short-ascii-check-cratesibex-seam — direct typed scalar/string deserialization
    #[inline(always)]
    fn deserialize_bool<V: Visitor<'de>>(mut self, visitor: V) -> Result<V::Value, Self::Error> {
        if let Some(b) = self.val.as_bool() {
            self.charge_leaf()?;
            return visitor.visit_bool(b);
        }
        self.deserialize_any(visitor)
    }

    impl_deser_small_int! {
        deserialize_i8 => i8, visit_i8;
        deserialize_i16 => i16, visit_i16;
        deserialize_i32 => i32, visit_i32;
        deserialize_u8 => u8, visit_u8;
        deserialize_u16 => u16, visit_u16;
        deserialize_u32 => u32, visit_u32;
    }

    #[inline(always)]
    fn deserialize_i64<V: Visitor<'de>>(mut self, visitor: V) -> Result<V::Value, Self::Error> {
        if let Some(n) = self.val.as_f64()
            && self.val.raw() != 0x8000_0000_0000_0000
            && n >= (i64::MIN as f64)
            && n < 9_223_372_036_854_775_808.0
        {
            let v = n as i64;
            if (v as f64) == n {
                self.charge_leaf()?;
                return visitor.visit_i64(v);
            }
        }
        self.deserialize_any(visitor)
    }

    #[inline(always)]
    fn deserialize_u64<V: Visitor<'de>>(mut self, visitor: V) -> Result<V::Value, Self::Error> {
        if let Some(n) = self.val.as_f64()
            && self.val.raw() != 0x8000_0000_0000_0000
            && (0.0..9_223_372_036_854_775_808.0).contains(&n)
        {
            let v = n as u64;
            if (v as f64) == n {
                self.charge_leaf()?;
                return visitor.visit_u64(v);
            }
        }
        self.deserialize_any(visitor)
    }

    #[inline(always)]
    fn deserialize_f32<V: Visitor<'de>>(mut self, visitor: V) -> Result<V::Value, Self::Error> {
        if let Some(n) = self.val.as_f64() {
            self.charge_leaf()?;
            return visitor.visit_f32(n as f32);
        }
        self.deserialize_any(visitor)
    }

    #[inline(always)]
    fn deserialize_f64<V: Visitor<'de>>(mut self, visitor: V) -> Result<V::Value, Self::Error> {
        if let Some(n) = self.val.as_f64() {
            self.charge_leaf()?;
            return visitor.visit_f64(n);
        }
        self.deserialize_any(visitor)
    }

    #[inline(always)]
    fn deserialize_str<V: Visitor<'de>>(mut self, visitor: V) -> Result<V::Value, Self::Error> {
        if self.val.is_string() {
            self.charge_leaf()?;
            if let Some(s) = as_ascii_str_trusted(self.vm, self.val) {
                self.budget.charge_bytes(s.len())?;
                return visitor.visit_borrowed_str(s);
            }
            let ptr = self.val.as_ptr().unwrap();
            let s = self.read_non_ascii_string(ptr)?;
            return visitor.visit_string(s);
        }
        self.deserialize_any(visitor)
    }

    #[inline(always)]
    fn deserialize_string<V: Visitor<'de>>(self, visitor: V) -> Result<V::Value, Self::Error> {
        self.deserialize_str(visitor)
    }

    serde::forward_to_deserialize_any! {
        char bytes byte_buf unit unit_struct seq tuple tuple_struct map
        identifier ignored_any
    }
}

struct JsSeqDe<'de, 'a> {
    vm: &'de Vm,
    ptr: HeapPtr32,
    storage: ArrayStorageSlice<'de>,
    idx: usize,
    len: usize,
    depth: usize,
    seen: &'a mut SeenSet,
    budget: &'a mut DeserBudget,
    cache: &'a mut DeserShapeCache,
}

impl<'de> SeqAccess<'de> for JsSeqDe<'de, '_> {
    type Error = SerdeSeamError;

    #[inline(always)]
    fn next_element_seed<T: DeserializeSeed<'de>>(
        &mut self,
        seed: T,
    ) -> Result<Option<T::Value>, Self::Error> {
        if self.idx >= self.len {
            return Ok(None);
        }
        let val = self.storage.get(self.vm, self.ptr, self.idx);
        self.idx += 1;
        seed.deserialize(JsDeserializer {
            vm: self.vm,
            val,
            depth: self.depth,
            depth_ok: false,
            seen: self.seen,
            budget: self.budget,
            cache: self.cache,
        })
        .map(Some)
    }

    fn size_hint(&self) -> Option<usize> {
        Some(self.len - self.idx)
    }
}

struct JsStructSeqDe<'de, 'a> {
    vm: &'de Vm,
    ptr: HeapPtr32,
    inline_slots: &'de [ibex_value::SmallValue],
    slot_plan: [u8; 16],
    use_inline_plan: bool,
    plan_idx: usize,
    idx: usize,
    len: usize,
    depth: usize,
    seen: &'a mut SeenSet,
    budget: &'a mut DeserBudget,
    cache: &'a mut DeserShapeCache,
}

impl<'de> SeqAccess<'de> for JsStructSeqDe<'de, '_> {
    type Error = SerdeSeamError;

    #[inline(always)]
    fn next_element_seed<T: DeserializeSeed<'de>>(
        &mut self,
        seed: T,
    ) -> Result<Option<T::Value>, Self::Error> {
        if self.idx >= self.len {
            return Ok(None);
        }
        let slot = if self.use_inline_plan {
            self.slot_plan[self.idx] as u32
        } else {
            self.cache.struct_plans[self.plan_idx]
                .slots
                .as_ref()
                .unwrap()[self.idx]
        };
        self.idx += 1;
        // @ref LLP 0007.004#3-serde-seam-hot-path-optimizations-vmrs-viewsrs-serde_bridgers — direct inline slot read
        let val = if let Some(&sv) = self.inline_slots.get(slot as usize) {
            if sv == ibex_value::SmallValue::EMPTY {
                Value::UNDEFINED
            } else {
                unpack_sv_fast(self.vm.state.cage_base, sv)
            }
        } else {
            read_own_slot(self.vm, self.ptr, slot)
        };
        seed.deserialize(JsDeserializer {
            vm: self.vm,
            val,
            depth: self.depth,
            depth_ok: true,
            seen: self.seen,
            budget: self.budget,
            cache: self.cache,
        })
        .map(Some)
    }

    fn size_hint(&self) -> Option<usize> {
        Some(self.len - self.idx)
    }
}

struct JsShapeMapDe<'de, 'a> {
    vm: &'de Vm,
    ptr: HeapPtr32,
    shape_idx: usize,
    idx: usize,
    len: usize,
    pending_slot: Option<u32>,
    depth: usize,
    seen: &'a mut SeenSet,
    budget: &'a mut DeserBudget,
    cache: &'a mut DeserShapeCache,
}

impl<'de> MapAccess<'de> for JsShapeMapDe<'de, '_> {
    type Error = SerdeSeamError;

    fn next_key_seed<K: DeserializeSeed<'de>>(
        &mut self,
        seed: K,
    ) -> Result<Option<K::Value>, Self::Error> {
        if self.idx >= self.len {
            return Ok(None);
        }
        let (atom, slot) = self.cache.shapes[self.shape_idx].entries[self.idx];
        self.idx += 1;
        self.pending_slot = Some(slot);
        let key = self.vm.roots.atoms.get_str(atom);
        seed.deserialize(de::value::BorrowedStrDeserializer::<SerdeSeamError>::new(key))
            .map(Some)
    }

    fn next_value_seed<V: DeserializeSeed<'de>>(
        &mut self,
        seed: V,
    ) -> Result<V::Value, Self::Error> {
        let slot = self
            .pending_slot
            .take()
            .ok_or_else(|| SerdeSeamError("next_value called before next_key".into()))?;
        let val = read_own_slot(self.vm, self.ptr, slot);
        seed.deserialize(JsDeserializer {
            vm: self.vm,
            val,
            depth: self.depth,
            depth_ok: false,
            seen: self.seen,
            budget: self.budget,
            cache: self.cache,
        })
    }

    fn size_hint(&self) -> Option<usize> {
        Some(self.len - self.idx)
    }
}

struct JsEnumDe<'de, 'a> {
    vm: &'de Vm,
    variant: &'de str,
    payload: Value,
    depth: usize,
    seen: &'a mut SeenSet,
    budget: &'a mut DeserBudget,
    cache: &'a mut DeserShapeCache,
}

impl<'de, 'a> de::EnumAccess<'de> for JsEnumDe<'de, 'a> {
    type Error = SerdeSeamError;
    type Variant = JsVariantDe<'de, 'a>;

    fn variant_seed<V: DeserializeSeed<'de>>(
        self,
        seed: V,
    ) -> Result<(V::Value, Self::Variant), Self::Error> {
        let v = seed.deserialize(de::value::BorrowedStrDeserializer::<SerdeSeamError>::new(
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
                cache: self.cache,
            },
        ))
    }
}

struct JsVariantDe<'de, 'a> {
    vm: &'de Vm,
    payload: Value,
    depth: usize,
    seen: &'a mut SeenSet,
    budget: &'a mut DeserBudget,
    cache: &'a mut DeserShapeCache,
}

impl<'de> de::VariantAccess<'de> for JsVariantDe<'de, '_> {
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
            depth_ok: false,
            seen: self.seen,
            budget: self.budget,
            cache: self.cache,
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
                depth_ok: false,
                seen: self.seen,
                budget: self.budget,
                cache: self.cache,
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
                depth_ok: false,
                seen: self.seen,
                budget: self.budget,
                cache: self.cache,
            },
            visitor,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt;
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
}
