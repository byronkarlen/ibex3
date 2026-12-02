//! Immutable hidden-class (`Shape`) transition tree with lazy property maps,
//! map stealing, dictionary fallback (>64 properties), and capability-security
//! `immutable_prototype` / `frozen` flags.
//!
//! @ref LLP 0001#33-object-model-hidden-classes-and-inline-caches — shape transition tree
//! @ref LLP 0001#5-capability-security-invariants-phase-1 — immutable_prototype & frozen shapes

use std::collections::HashMap;

pub const SHAPE_FLAG_IMMUTABLE_PROTO: u16 = 1 << 0;
pub const SHAPE_FLAG_FROZEN: u16 = 1 << 1;
pub const SHAPE_FLAG_SEALED: u16 = 1 << 2;
pub const SHAPE_FLAG_DICT: u16 = 1 << 3;
pub const SHAPE_FLAG_HAS_ACCESSOR: u16 = 1 << 4;

pub const DICT_PROPERTY_THRESHOLD: u16 = 64;

/// Property attributes (writable / enumerable / configurable).
pub const PROP_WRITABLE: u8 = 1 << 0;
pub const PROP_ENUMERABLE: u8 = 1 << 1;
pub const PROP_CONFIGURABLE: u8 = 1 << 2;
pub const PROP_DEFAULT: u8 = PROP_WRITABLE | PROP_ENUMERABLE | PROP_CONFIGURABLE;
pub const PROP_NON_ENUM: u8 = PROP_WRITABLE | PROP_CONFIGURABLE;
pub const PROP_READONLY: u8 = PROP_ENUMERABLE;
pub const PROP_FROZEN_HIDDEN: u8 = 0;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct PropDesc {
    pub slot: u16,
    pub attrs: u8,
}

#[derive(Clone, Debug)]
pub struct Shape {
    pub id: u32,
    pub parent: u32,
    /// Property atom added by this shape (`u32::MAX` for root empty shape).
    pub key: u32,
    pub slot: u16,
    pub prop_count: u16,
    pub attrs: u8,
    pub flags: u16,
    /// Outgoing transitions: `(key, attrs) -> child_shape_id`.
    pub transitions: Vec<(u32, u8, u32)>,
    /// Lazy materialized `key -> PropDesc` map for O(1) lookup on wider shapes (stolen along linear chains).
    pub prop_map: Option<Box<HashMap<u32, PropDesc>>>,
}

/// Realm-wide immutable shape table. Shape ID 0 is reserved as invalid/empty PIC sentinel.
/// Shape ID 1 is the root empty object shape.
pub struct ShapeTable {
    pub(crate) shapes: Vec<Shape>,
    /// Monotonic epoch bumped whenever any prototype object is mutated.
    pub proto_epoch: u32,
    /// Cached frozen empty shape ID (created lazily on first empty intrinsic freeze).
    pub(crate) frozen_empty_shape: u32,
}

impl ShapeTable {
    pub fn new() -> Self {
        let mut shapes = Vec::with_capacity(512);
        // Index 0: dummy invalid sentinel
        shapes.push(Shape {
            id: 0,
            parent: 0,
            key: u32::MAX,
            slot: 0,
            prop_count: 0,
            attrs: 0,
            flags: 0,
            transitions: Vec::new(),
            prop_map: None,
        });
        // Index 1: root empty object shape
        shapes.push(Shape {
            id: 1,
            parent: 0,
            key: u32::MAX,
            slot: 0,
            prop_count: 0,
            attrs: 0,
            flags: 0,
            transitions: Vec::new(),
            prop_map: None,
        });
        Self {
            shapes,
            proto_epoch: 1,
            frozen_empty_shape: 0,
        }
    }

    #[inline(always)]
    pub fn root_shape_id(&self) -> u32 {
        1
    }

    #[inline(always)]
    pub fn get(&self, id: u32) -> &Shape {
        &self.shapes[id as usize]
    }

    #[inline(always)]
    pub fn get_mut(&mut self, id: u32) -> &mut Shape {
        &mut self.shapes[id as usize]
    }

    #[inline(always)]
    pub fn is_immutable_proto(&self, id: u32) -> bool {
        (self.shapes[id as usize].flags & SHAPE_FLAG_IMMUTABLE_PROTO) != 0
    }

    #[inline(always)]
    pub fn is_frozen(&self, id: u32) -> bool {
        (self.shapes[id as usize].flags & SHAPE_FLAG_FROZEN) != 0
    }

    #[inline(always)]
    pub fn is_dict(&self, id: u32) -> bool {
        (self.shapes[id as usize].flags & SHAPE_FLAG_DICT) != 0
    }

    #[inline]
    pub fn bump_proto_epoch(&mut self) -> u32 {
        self.proto_epoch = self.proto_epoch.wrapping_add(1).max(1);
        self.proto_epoch
    }

    /// Look up property `key` in shape `id`. Uses materialized `prop_map` if present,
    /// otherwise walks the short parent chain (very fast for <= 8 properties!).
    #[inline]
    pub fn lookup(&self, id: u32, key: u32) -> Option<PropDesc> {
        let s = &self.shapes[id as usize];
        if let Some(ref map) = s.prop_map {
            return map.get(&key).copied();
        }
        let mut cur = id;
        while cur > 1 {
            let sh = &self.shapes[cur as usize];
            if sh.key == key {
                return Some(PropDesc {
                    slot: sh.slot,
                    attrs: sh.attrs,
                });
            }
            if let Some(ref map) = sh.prop_map {
                return map.get(&key).copied();
            }
            cur = sh.parent;
        }
        None
    }

    /// Collect all own property `(key, PropDesc)` in insertion order.
    pub fn own_keys_in_order(&self, id: u32) -> Vec<(u32, PropDesc)> {
        let s = &self.shapes[id as usize];
        if (s.flags & SHAPE_FLAG_DICT) != 0 {
            if let Some(ref map) = s.prop_map {
                let mut out: Vec<(u32, PropDesc)> = map.iter().map(|(&k, &d)| (k, d)).collect();
                out.sort_by_key(|&(_, d)| d.slot);
                return out;
            }
            return Vec::new();
        }
        let mut out = Vec::with_capacity(s.prop_count as usize);
        let mut cur = id;
        while cur > 1 {
            let sh = &self.shapes[cur as usize];
            if sh.key != u32::MAX {
                out.push((
                    sh.key,
                    PropDesc {
                        slot: sh.slot,
                        attrs: sh.attrs,
                    },
                ));
            }
            cur = sh.parent;
        }
        out.reverse();
        out
    }

    /// Transition from `parent_id` by adding property `key` with `attrs`.
    /// Returns `(new_shape_id, assigned_slot)` or `None` if exceeding dictionary threshold.
    pub fn transition_add(&mut self, parent_id: u32, key: u32, attrs: u8) -> Option<(u32, u16)> {
        // Check existing transition edge first.
        for &(k, a, child) in &self.shapes[parent_id as usize].transitions {
            if k == key && a == attrs {
                let slot = self.shapes[child as usize].slot;
                return Some((child, slot));
            }
        }
        let parent_count = self.shapes[parent_id as usize].prop_count;
        if parent_count >= DICT_PROPERTY_THRESHOLD {
            return None;
        }
        let parent_flags = self.shapes[parent_id as usize].flags;
        let new_id = self.shapes.len() as u32;
        let slot = parent_count;

        // Map stealing: if parent has a prop_map and this is its first child, steal it!
        let prop_map = if self.shapes[parent_id as usize].transitions.is_empty() {
            if let Some(mut map) = self.shapes[parent_id as usize].prop_map.take() {
                map.insert(key, PropDesc { slot, attrs });
                Some(map)
            } else if parent_count >= 8 {
                let mut map = HashMap::with_capacity((parent_count as usize) + 4);
                for (k, d) in self.own_keys_in_order(parent_id) {
                    map.insert(k, d);
                }
                map.insert(key, PropDesc { slot, attrs });
                Some(Box::new(map))
            } else {
                None
            }
        } else {
            None
        };

        self.shapes.push(Shape {
            id: new_id,
            parent: parent_id,
            key,
            slot,
            prop_count: parent_count + 1,
            attrs,
            flags: parent_flags,
            transitions: Vec::new(),
            prop_map,
        });
        self.shapes[parent_id as usize]
            .transitions
            .push((key, attrs, new_id));
        Some((new_id, slot))
    }

    /// Fast boot-time freeze for intrinsic shapes during `lockdown_intrinsics` (before any user objects exist).
    /// Mutates unshared linear chains in-place to avoid duplicating ~240 shapes & 55 HashMaps on every cold boot!
    pub fn freeze_intrinsic_shape(&mut self, base_id: u32) -> u32 {
        let extra_flags = SHAPE_FLAG_IMMUTABLE_PROTO | SHAPE_FLAG_FROZEN;
        if base_id == 1 {
            if self.frozen_empty_shape == 0 {
                let id = self.shapes.len() as u32;
                self.shapes.push(Shape {
                    id,
                    parent: 0,
                    key: u32::MAX,
                    slot: 0,
                    prop_count: 0,
                    attrs: 0,
                    flags: extra_flags,
                    transitions: Vec::new(),
                    prop_map: None,
                });
                self.frozen_empty_shape = id;
            }
            return self.frozen_empty_shape;
        }
        if (self.shapes[base_id as usize].flags & extra_flags) == extra_flags {
            return base_id;
        }
        // Verify no other shape branches from this chain so in-place freeze is 100% isolated.
        let mut unique = self.shapes[base_id as usize].transitions.is_empty();
        let mut first_child = base_id;
        let mut cur = self.shapes[base_id as usize].parent;
        while unique && cur > 1 {
            if self.shapes[cur as usize].transitions.len() > 1 {
                unique = false;
                break;
            }
            first_child = cur;
            cur = self.shapes[cur as usize].parent;
        }
        if !unique {
            return self.derive_with_flags(base_id, extra_flags, true);
        }
        // Detach the root transition edge so user objects never follow `shapes[1].transitions`
        // into a frozen/read-only intrinsic chain!
        self.shapes[1]
            .transitions
            .retain(|&(_, _, child)| child != first_child);
        self.shapes[base_id as usize].flags |= extra_flags;
        let mut c = base_id;
        while c > 1 {
            let sh = &mut self.shapes[c as usize];
            sh.attrs &= !(PROP_WRITABLE | PROP_CONFIGURABLE);
            if let Some(ref mut map) = sh.prop_map {
                for desc in map.values_mut() {
                    desc.attrs &= !(PROP_WRITABLE | PROP_CONFIGURABLE);
                }
            }
            c = sh.parent;
        }
        base_id
    }

    /// Create a fresh shape inheriting all properties of `base_id` with additional `extra_flags`
    /// (used for `Object.freeze`, `lockdown_intrinsics`, or `immutable_prototype`).
    pub fn derive_with_flags(&mut self, base_id: u32, extra_flags: u16, make_readonly: bool) -> u32 {
        let keys = self.own_keys_in_order(base_id);
        let new_flags = self.shapes[base_id as usize].flags | extra_flags;
        let mut map = HashMap::with_capacity(keys.len());
        let mut cur = self.shapes.len() as u32;
        if keys.is_empty() {
            self.shapes.push(Shape {
                id: cur,
                parent: 0,
                key: u32::MAX,
                slot: 0,
                prop_count: 0,
                attrs: 0,
                flags: new_flags,
                transitions: Vec::new(),
                prop_map: None,
            });
            return cur;
        }
        let mut parent = 0u32;
        for (idx, (k, mut desc)) in keys.into_iter().enumerate() {
            if make_readonly {
                desc.attrs &= !(PROP_WRITABLE | PROP_CONFIGURABLE);
            }
            map.insert(k, desc);
            cur = self.shapes.len() as u32;
            self.shapes.push(Shape {
                id: cur,
                parent,
                key: k,
                slot: desc.slot,
                prop_count: (idx + 1) as u16,
                attrs: desc.attrs,
                flags: new_flags,
                transitions: Vec::new(),
                prop_map: None,
            });
            parent = cur;
        }
        self.shapes[cur as usize].prop_map = Some(Box::new(map));
        cur
    }

    /// Create an unshared dictionary-mode shape for objects exceeding 64 properties or deleting keys.
    pub fn new_dict_shape(&mut self, flags: u16) -> u32 {
        let id = self.shapes.len() as u32;
        self.shapes.push(Shape {
            id,
            parent: 0,
            key: u32::MAX,
            slot: 0,
            prop_count: 0,
            attrs: 0,
            flags: flags | SHAPE_FLAG_DICT,
            transitions: Vec::new(),
            prop_map: Some(Box::new(HashMap::new())),
        });
        id
    }
}

impl Default for ShapeTable {
    fn default() -> Self {
        Self::new()
    }
}
