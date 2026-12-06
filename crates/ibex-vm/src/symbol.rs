//! Realm `Symbol` registry (`SymbolTable`), well-known symbol constants, and `Symbol` builtins.
//!
//! Tracks `SymbolTable` host allocations against `Heap::max_heap_bytes` via `Heap::charge_aux`
//! while keeping `Symbol.for()` open for standard library compatibility.
//!
//! @ref LLP 0013#5-concrete-ibex3-gaps-closed-under-this-rfc — SymbolTable Heap::charge_aux accounting

use crate::vm::Vm;
use ibex_heap::{Heap, OutOfMemory};
use ibex_value::{SymbolId, Value};
use std::collections::{HashMap, HashSet};

// Well-known Symbol IDs (fixed across all realms & snapshots!)
pub const SYM_ITERATOR: SymbolId = SymbolId(1);
pub const SYM_ASYNC_ITERATOR: SymbolId = SymbolId(2);
pub const SYM_TO_STRING_TAG: SymbolId = SymbolId(3);
pub const SYM_TO_PRIMITIVE: SymbolId = SymbolId(4);
pub const SYM_HAS_INSTANCE: SymbolId = SymbolId(5);
pub const SYM_SPECIES: SymbolId = SymbolId(6);
pub const SYM_IS_CONCAT_SPREADABLE: SymbolId = SymbolId(7);
pub const SYM_MATCH: SymbolId = SymbolId(8);
pub const SYM_REPLACE: SymbolId = SymbolId(9);
pub const SYM_SEARCH: SymbolId = SymbolId(10);
pub const SYM_SPLIT: SymbolId = SymbolId(11);
pub const SYM_MATCH_ALL: SymbolId = SymbolId(12);
pub const SYM_UNSCOPABLES: SymbolId = SymbolId(13);
pub const SYM_DISPOSE: SymbolId = SymbolId(14);

/// Internal atom key prefix for Symbol-keyed properties (filtered out of string property listings).
pub const SYMBOL_KEY_PREFIX: &str = "\0@sym:";
/// Internal atom key prefix for private `#field` slots (filtered out of ALL reflection APIs).
pub const PRIVATE_KEY_PREFIX: &str = "\0#priv_";

#[inline]
pub fn is_hidden_prop_key(name: &str) -> bool {
    name.starts_with('\0')
}

#[inline]
pub fn symbol_to_prop_key(sym: SymbolId) -> String {
    format!("{SYMBOL_KEY_PREFIX}{}", sym.0)
}

#[inline]
pub fn parse_symbol_prop_key(name: &str) -> Option<SymbolId> {
    name.strip_prefix(SYMBOL_KEY_PREFIX)
        .and_then(|s| s.parse::<u32>().ok())
        .map(SymbolId)
}

/// Realm symbol registry (unique symbols, `Symbol.for` global map, and well-known symbols).
///
/// @ref LLP 0013#5-concrete-ibex3-gaps-closed-under-this-rfc — SymbolTable Heap::charge_aux accounting
#[derive(Clone, Debug)]
pub struct SymbolTable {
    pub descriptions: Vec<Option<String>>, // index 0 unused; SymbolId(i) -> descriptions[i]
    pub global_for: HashMap<String, SymbolId>,
    pub registered: HashSet<u32>,
    pub tracked_bytes: usize,
    pub charged_bytes: usize,
}

impl Default for SymbolTable {
    fn default() -> Self {
        let mut st = Self {
            descriptions: vec![None],
            global_for: HashMap::new(),
            registered: HashSet::new(),
            tracked_bytes: 0,
            charged_bytes: 0,
        };
        for desc in [
            "Symbol.iterator",
            "Symbol.asyncIterator",
            "Symbol.toStringTag",
            "Symbol.toPrimitive",
            "Symbol.hasInstance",
            "Symbol.species",
            "Symbol.isConcatSpreadable",
            "Symbol.match",
            "Symbol.replace",
            "Symbol.search",
            "Symbol.split",
            "Symbol.matchAll",
            "Symbol.unscopables",
            "Symbol.dispose",
        ] {
            st.descriptions.push(Some(desc.to_string()));
        }
        st
    }
}

impl SymbolTable {
    pub fn from_parts(
        descriptions: Vec<Option<String>>,
        global_for: HashMap<String, SymbolId>,
        registered: HashSet<u32>,
    ) -> Self {
        Self {
            descriptions,
            global_for,
            registered,
            tracked_bytes: 0,
            charged_bytes: 0,
        }
    }

    #[inline]
    fn entry_bytes(desc: Option<&str>, is_global_for: bool) -> usize {
        let base = core::mem::size_of::<Option<String>>() + desc.map_or(0, |s| s.len() + 24);
        if is_global_for {
            base + desc.map_or(0, str::len) + 64
        } else {
            base
        }
    }

    pub fn sync_to_heap(&mut self, heap: &mut Heap) -> Result<(), OutOfMemory> {
        let delta = self.tracked_bytes.saturating_sub(self.charged_bytes);
        if delta > 0 {
            heap.charge_aux(delta)?;
            self.charged_bytes += delta;
        }
        Ok(())
    }

    pub fn create(&mut self, desc: Option<String>) -> SymbolId {
        self.tracked_bytes = self
            .tracked_bytes
            .saturating_add(Self::entry_bytes(desc.as_deref(), false));
        let id = self.descriptions.len() as u32;
        self.descriptions.push(desc);
        SymbolId(id)
    }

    pub fn try_create(&mut self, heap: &mut Heap, desc: Option<String>) -> Result<SymbolId, OutOfMemory> {
        let delta = Self::entry_bytes(desc.as_deref(), false);
        let uncharged = self.tracked_bytes.saturating_sub(self.charged_bytes);
        let charge = uncharged.saturating_add(delta);
        heap.charge_aux(charge)?;
        self.tracked_bytes = self.tracked_bytes.saturating_add(delta);
        self.charged_bytes = self.charged_bytes.saturating_add(charge);
        let id = self.descriptions.len() as u32;
        self.descriptions.push(desc);
        Ok(SymbolId(id))
    }

    pub fn symbol_for(&mut self, key: &str) -> SymbolId {
        if let Some(&id) = self.global_for.get(key) {
            return id;
        }
        let id = self.create(Some(key.to_string()));
        self.tracked_bytes = self.tracked_bytes.saturating_add(key.len() + 64);
        self.global_for.insert(key.to_string(), id);
        self.registered.insert(id.0);
        id
    }

    pub fn try_symbol_for(&mut self, heap: &mut Heap, key: &str) -> Result<SymbolId, OutOfMemory> {
        if let Some(&id) = self.global_for.get(key) {
            return Ok(id);
        }
        let delta = Self::entry_bytes(Some(key), true);
        let uncharged = self.tracked_bytes.saturating_sub(self.charged_bytes);
        let charge = uncharged.saturating_add(delta);
        heap.charge_aux(charge)?;
        self.tracked_bytes = self.tracked_bytes.saturating_add(delta);
        self.charged_bytes = self.charged_bytes.saturating_add(charge);
        let id = SymbolId(self.descriptions.len() as u32);
        self.descriptions.push(Some(key.to_string()));
        self.global_for.insert(key.to_string(), id);
        self.registered.insert(id.0);
        Ok(id)
    }

    pub fn key_for(&self, sym: SymbolId) -> Option<&str> {
        if !self.registered.contains(&sym.0) {
            return None;
        }
        self.descriptions.get(sym.0 as usize)?.as_deref()
    }

    pub fn is_registered(&self, sym: SymbolId) -> bool {
        self.registered.contains(&sym.0)
    }

    pub fn description(&self, sym: SymbolId) -> Option<&str> {
        self.descriptions.get(sym.0 as usize)?.as_deref()
    }

    pub fn format_symbol(&self, sym: SymbolId) -> String {
        match self.description(sym) {
            Some(d) => format!("Symbol({d})"),
            None => "Symbol()".to_string(),
        }
    }
}

pub fn builtin_symbol_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let desc = match args.first().copied() {
        None => None,
        Some(v) if v.is_undefined() => None,
        Some(v) => Some(crate::coerce::to_string_val(vm, v)?),
    };
    vm.sync_heap_from_state();
    let Ok(id) = vm.symbols.try_create(&mut vm.heap, desc) else {
        vm.state.status = crate::abi::DISPATCH_OOM;
        return Err(Value::UNDEFINED);
    };
    vm.sync_state_from_heap();
    Ok(Value::from_symbol(id))
}

pub fn builtin_symbol_for(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let key = crate::coerce::to_string_val(vm, args.first().copied().unwrap_or(Value::UNDEFINED))?;
    vm.sync_heap_from_state();
    let Ok(id) = vm.symbols.try_symbol_for(&mut vm.heap, &key) else {
        vm.state.status = crate::abi::DISPATCH_OOM;
        return Err(Value::UNDEFINED);
    };
    vm.sync_state_from_heap();
    Ok(Value::from_symbol(id))
}

pub fn builtin_symbol_key_for(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let v = args.first().copied().unwrap_or(Value::UNDEFINED);
    let Some(sym) = v.as_symbol() else {
        return Err(vm.make_type_error("Symbol.keyFor requires a symbol"));
    };
    match vm.symbols.key_for(sym).map(|s| s.to_string()) {
        Some(k) => {
            let p = vm
                .alloc_str(&k)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(p))
        }
        None => Ok(Value::UNDEFINED),
    }
}
