//! Immutable hidden-class (`Shape`) transition tree with lazy property maps,
//! map stealing, dictionary fallback (>64 properties), and capability-security
//! `immutable_prototype` / `frozen` flags.
//!
//! @ref LLP 0001#33-object-model-hidden-classes-and-inline-caches — shape transition tree
//! @ref LLP 0001#5-capability-security-invariants-phase-1 — immutable_prototype & frozen shapes

use core::hash::{BuildHasher, Hasher};
use std::collections::HashMap;

/// Fast non-cryptographic FxHash for integer/pre-hashed internal tables (`ShapeTable`, `RegExpCache`).
#[derive(Copy, Clone, Default, Debug)]
pub struct FxBuildHasher;

pub struct FxHasher(u64);

impl BuildHasher for FxBuildHasher {
    type Hasher = FxHasher;
    #[inline(always)]
    fn build_hasher(&self) -> FxHasher {
        FxHasher(0)
    }
}

impl Hasher for FxHasher {
    #[inline(always)]
    fn finish(&self) -> u64 {
        self.0
    }
    #[inline(always)]
    fn write(&mut self, bytes: &[u8]) {
        let mut h = self.0;
        for &b in bytes {
            h = (h.rotate_left(5) ^ (b as u64)).wrapping_mul(0x517c_c1b7_2722_0a95);
        }
        self.0 = h;
    }
    #[inline(always)]
    fn write_u32(&mut self, i: u32) {
        self.0 = (self.0.rotate_left(5) ^ (i as u64)).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    #[inline(always)]
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0.rotate_left(5) ^ i).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}

pub type FxHashMap<K, V> = HashMap<K, V, FxBuildHasher>;

pub const SHAPE_FLAG_IMMUTABLE_PROTO: u16 = 1 << 0;
pub const SHAPE_FLAG_FROZEN: u16 = 1 << 1;
pub const SHAPE_FLAG_SEALED: u16 = 1 << 2;
pub const SHAPE_FLAG_DICT: u16 = 1 << 3;
pub const SHAPE_FLAG_HAS_ACCESSOR: u16 = 1 << 4;
pub const SHAPE_FLAG_NON_EXTENSIBLE: u16 = 1 << 5;
pub const SHAPE_FLAG_IS_PROTO: u16 = 1 << 6;
pub const SHAPE_FLAG_ITERATOR: u16 = 1 << 7;
pub const SHAPE_FLAG_HAS_NON_CONFIG: u16 = 1 << 8;
/// Dormant slot reclaimed from a dead dictionary shape during major GC and awaiting reuse.
pub const SHAPE_FLAG_RECLAIMED: u16 = 1 << 9;

pub const DICT_PROPERTY_THRESHOLD: u32 = 256;

/// Property attributes (writable / enumerable / configurable / accessor).
pub const PROP_WRITABLE: u8 = 1 << 0;
pub const PROP_ENUMERABLE: u8 = 1 << 1;
pub const PROP_CONFIGURABLE: u8 = 1 << 2;
pub const PROP_ACCESSOR: u8 = 1 << 3;
pub const PROP_DEFAULT: u8 = PROP_WRITABLE | PROP_ENUMERABLE | PROP_CONFIGURABLE;
pub const PROP_NON_ENUM: u8 = PROP_WRITABLE | PROP_CONFIGURABLE;
pub const PROP_READONLY: u8 = PROP_ENUMERABLE;
pub const PROP_FROZEN_HIDDEN: u8 = 0;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct PropDesc {
    pub slot: u32,
    pub attrs: u8,
}

/// Cached ordered own enumerable keys + assignability metadata for an immutable non-dict `Shape`.
#[derive(Clone, Debug)]
pub struct ShapeEnumCache {
    /// Own enumerable non-internal string `(atom, slot)` pairs in ES2024 `OrdinaryOwnPropertyKeys` order.
    pub str_keys: Box<[(u32, u32)]>,
    /// Own enumerable non-internal symbol `(atom, slot)` pairs in insertion order.
    pub sym_keys: Box<[(u32, u32)]>,
    /// True iff rooted at default `Object.prototype` shape (1), `flags == 0`, contiguous slots
    /// `0..prop_count`, all `PROP_DEFAULT`, no internal atoms, no accessors.
    pub all_default_assignable: bool,
    /// True iff this shape has the internal `\0@prim` property (boxed primitive).
    pub has_boxed_prim: bool,
}

/// Compact outgoing transition storage on a [`Shape`].
///
/// Most non-root shapes have 0 or 1 child (linear property chains); storing up to one
/// transition inline avoids heap allocation/deallocation on every shape created and rewound
/// during request turns while shrinking `Shape` from 64 to 56 bytes.
///
/// @ref LLP 0007.014#21-compact-shapetransitions-shallow-derive_with_attrs_cleared--pre-marked-web-prototypes-shapers-ibex-web-core — inline single-child transitions
#[derive(Clone, Debug, Default)]
pub enum ShapeTransitions {
    #[default]
    Empty,
    One([(u32, u8, u32); 1]),
    Many(Box<Vec<(u32, u8, u32)>>),
}

impl ShapeTransitions {
    #[inline]
    pub fn is_empty(&self) -> bool {
        match self {
            Self::Empty => true,
            Self::One(_) => false,
            Self::Many(v) => v.is_empty(),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        match self {
            Self::Empty => 0,
            Self::One(_) => 1,
            Self::Many(v) => v.len(),
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[(u32, u8, u32)] {
        match self {
            Self::Empty => &[],
            Self::One(arr) => arr.as_slice(),
            Self::Many(v) => v.as_slice(),
        }
    }

    #[inline]
    pub fn push(&mut self, entry: (u32, u8, u32)) {
        match self {
            Self::Empty => *self = Self::One([entry]),
            Self::One(arr) => {
                let first = arr[0];
                let mut v = Vec::with_capacity(4);
                v.push(first);
                v.push(entry);
                *self = Self::Many(Box::new(v));
            }
            Self::Many(v) => v.push(entry),
        }
    }

    #[inline]
    pub fn truncate(&mut self, len: usize) {
        match self {
            Self::Empty => {}
            Self::One(_) => {
                if len == 0 {
                    *self = Self::Empty;
                }
            }
            Self::Many(v) => {
                v.truncate(len);
                if v.is_empty() {
                    *self = Self::Empty;
                } else if v.len() == 1 {
                    *self = Self::One([v[0]]);
                }
            }
        }
    }

    #[inline]
    pub fn retain<F: FnMut(&(u32, u8, u32)) -> bool>(&mut self, mut f: F) {
        match self {
            Self::Empty => {}
            Self::One(arr) => {
                if !f(&arr[0]) {
                    *self = Self::Empty;
                }
            }
            Self::Many(v) => {
                v.retain(f);
                if v.is_empty() {
                    *self = Self::Empty;
                } else if v.len() == 1 {
                    *self = Self::One([v[0]]);
                }
            }
        }
    }
}

#[derive(Clone, Debug)]
pub struct Shape {
    pub id: u32,
    pub parent: u32,
    /// Property atom added by this shape (`u32::MAX` for root empty shape).
    pub key: u32,
    pub slot: u32,
    pub prop_count: u32,
    pub attrs: u8,
    pub flags: u16,
    /// Outgoing transitions: `(key, attrs) -> child_shape_id`.
    pub transitions: ShapeTransitions,
    /// Lazy materialized `key -> PropDesc` map for O(1) lookup on wider shapes (stolen along linear chains).
    pub prop_map: Option<Box<FxHashMap<u32, PropDesc>>>,
    /// Lazy enumeration & `Object.assign` metadata cache for immutable non-dict shapes.
    pub enum_cache: Option<Box<ShapeEnumCache>>,
}

/// Realm-wide immutable shape table. Shape ID 0 is reserved as invalid/empty PIC sentinel.
/// Shape ID 1 is the root empty object shape.
#[derive(Clone)]
pub struct ShapeTable {
    pub(crate) shapes: Vec<Shape>,
    /// Monotonic epoch bumped whenever any prototype object is mutated.
    pub proto_epoch: u32,
    /// Cached frozen empty shape ID (created lazily on first empty intrinsic freeze).
    pub(crate) frozen_empty_shape: u32,
    /// Memoized `(base_shape, extra_flags, clear_attr_mask) -> derived_shape` transitions
    /// (prevents shape explosion when `Object.freeze`/`Object.seal` runs on many objects).
    pub(crate) integrity_transitions: FxHashMap<(u32, u16, u8), u32>,
    /// Cached unmapped `arguments` object shapes for arities `0..=8` (lazily populated).
    pub(crate) args_shapes: [u32; 9],
    /// Monotonic epoch bumped on any shape creation or mutation (for O(1) RealmTemplate reset check).
    pub(crate) mutation_epoch: u64,
    /// Approximate heap bytes owned by Rust-side `ShapeTable` storage (`shapes` + `prop_map`s).
    pub(crate) approx_bytes: usize,
    /// Bytes already charged to `Heap::charge_aux`.
    pub(crate) charged_bytes: usize,
    /// Template-reset watermark for O(Δ) `rewind_to` (`LLP 0007.003` §2.2).
    pub(crate) rewind_base_len: u32,
    /// Set if any in-place mutation modifies a template shape `< rewind_base_len`.
    pub(crate) rewind_tainted: bool,
    /// Undo log of `(parent_id, prev_transitions_len)` for transitions appended to template shapes.
    pub(crate) rewind_trans_log: Vec<(u32, u32)>,
    /// Undo log of template shape IDs `< rewind_base_len` whose lazy `enum_cache` was populated.
    pub(crate) rewind_enum_log: Vec<u32>,
    /// Cached `(proto_epoch, clean)` for unmodified `RegExp.prototype` fast paths.
    pub(crate) regexp_proto_clean: (u32, bool),
    /// Cached `(proto_epoch, proto_ok, pc_props_shape, resolve_slot, species_slot)` for Promise fast paths.
    pub(crate) promise_comb_clean: (u32, bool, u32, u32, u32, u32),
    /// Reusable reclaimed dictionary shape IDs (`>= rewind_base_len`) swept by major GC.
    pub(crate) free_dict_shapes: Vec<u32>,
    /// Count of active (`SHAPE_FLAG_DICT`) shapes currently in `shapes`.
    pub(crate) live_dict_shapes: usize,
}

impl ShapeTable {
    #[inline]
    pub(crate) fn dict_map_approx_bytes(map: &FxHashMap<u32, PropDesc>) -> usize {
        core::mem::size_of::<FxHashMap<u32, PropDesc>>()
            .saturating_add(map.capacity().saturating_mul(16))
            .saturating_add(64)
    }

    pub(crate) fn empty_for_init() -> Self {
        Self::from_parts(Vec::new(), 1, 0)
    }

    pub(crate) fn from_parts(
        shapes: Vec<Shape>,
        proto_epoch: u32,
        frozen_empty_shape: u32,
    ) -> Self {
        let mut live_dict_shapes = 0usize;
        let mut approx_bytes = 0usize;
        let mut free_dict_shapes = Vec::new();
        for sh in &shapes {
            if (sh.flags & SHAPE_FLAG_DICT) != 0 {
                live_dict_shapes += 1;
                if let Some(ref map) = sh.prop_map {
                    approx_bytes = approx_bytes.saturating_add(Self::dict_map_approx_bytes(map));
                }
            } else if (sh.flags & SHAPE_FLAG_RECLAIMED) != 0 && sh.id >= 2 {
                free_dict_shapes.push(sh.id);
            }
        }
        Self {
            shapes,
            proto_epoch,
            frozen_empty_shape,
            integrity_transitions: FxHashMap::default(),
            args_shapes: [0; 9],
            mutation_epoch: 0,
            approx_bytes,
            charged_bytes: 0,
            rewind_base_len: 0,
            rewind_tainted: false,
            rewind_trans_log: Vec::new(),
            rewind_enum_log: Vec::new(),
            regexp_proto_clean: (u32::MAX, false),
            promise_comb_clean: (u32::MAX, false, 0, 0, 0, 0),
            free_dict_shapes,
            live_dict_shapes,
        }
    }

    /// Record the current `shapes.len()` as the immutable `RealmTemplate` rewind watermark.
    ///
    /// @ref LLP 0007.003#22-oδ-shapetablerewind_to-with-sound-pic-invalidation — O(Δ) template shape rewind
    #[inline]
    pub(crate) fn mark_rewind_base(&mut self) {
        self.rewind_base_len = self.shapes.len() as u32;
        self.rewind_tainted = false;
        self.rewind_trans_log.clear();
        self.rewind_enum_log.clear();
        // Never recycle pre-template reclaimed slots during a turn, keeping O(Δ) rewind sound.
        self.free_dict_shapes.clear();
    }

    /// Strip rewind logs before storing a `ShapeTable` snapshot inside a `RealmTemplate`.
    #[inline]
    pub(crate) fn clear_rewind_tracking(&mut self) {
        self.rewind_base_len = 0;
        self.rewind_tainted = false;
        self.rewind_trans_log.clear();
        self.rewind_enum_log.clear();
        self.free_dict_shapes.clear();
    }

    /// Returns `true` iff `self` can be rewound to `tmpl` in O(Δ) without cloning `tmpl.shapes`.
    #[inline]
    pub(crate) fn can_rewind_to(&self, tmpl: &ShapeTable) -> bool {
        !self.rewind_tainted
            && self.rewind_base_len as usize == tmpl.shapes.len()
            && self.shapes.len() >= tmpl.shapes.len()
            && self.proto_epoch == tmpl.proto_epoch
            && self.frozen_empty_shape == tmpl.frozen_empty_shape
    }

    /// Rewind `self` in O(Δ) to the exact state of `tmpl` (undoing transitions/enum caches on
    /// template shapes and truncating appended shapes). Caller MUST invalidate recycled-shape PICs.
    ///
    /// @ref LLP 0007.003#22-oδ-shapetablerewind_to-with-sound-pic-invalidation — O(Δ) rewind_to
    pub(crate) fn rewind_to(&mut self, tmpl: &ShapeTable) {
        debug_assert!(self.can_rewind_to(tmpl));
        for (parent_id, prev_len) in self.rewind_trans_log.drain(..).rev() {
            self.shapes[parent_id as usize]
                .transitions
                .truncate(prev_len as usize);
        }
        for id in self.rewind_enum_log.drain(..) {
            self.shapes[id as usize].enum_cache = None;
        }
        let base_len = tmpl.shapes.len();
        self.shapes.truncate(base_len);
        self.integrity_transitions
            .retain(|&(base, _, _), &mut dst| (base as usize) < base_len && (dst as usize) < base_len);
        for s in &mut self.args_shapes {
            if (*s as usize) >= base_len {
                *s = 0;
            }
        }
        self.mutation_epoch = tmpl.mutation_epoch;
        self.approx_bytes = tmpl.approx_bytes;
        self.charged_bytes = 0;
        self.rewind_base_len = tmpl.shapes.len() as u32;
        self.rewind_tainted = false;
        self.regexp_proto_clean = (u32::MAX, false);
        self.promise_comb_clean = (u32::MAX, false, 0, 0, 0, 0);
        self.free_dict_shapes.clear();
        self.live_dict_shapes = tmpl.live_dict_shapes;
    }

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
            transitions: ShapeTransitions::Empty,
            prop_map: None,
            enum_cache: None,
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
            transitions: ShapeTransitions::Empty,
            prop_map: None,
            enum_cache: None,
        });
        Self {
            shapes,
            proto_epoch: 1,
            frozen_empty_shape: 0,
            integrity_transitions: FxHashMap::default(),
            args_shapes: [0; 9],
            mutation_epoch: 0,
            approx_bytes: 0,
            charged_bytes: 0,
            rewind_base_len: 0,
            rewind_tainted: false,
            rewind_trans_log: Vec::new(),
            rewind_enum_log: Vec::new(),
            regexp_proto_clean: (u32::MAX, false),
            promise_comb_clean: (u32::MAX, false, 0, 0, 0, 0),
            free_dict_shapes: Vec::new(),
            live_dict_shapes: 0,
        }
    }

    /// Charge any uncharged `ShapeTable` growth to `Heap::charge_aux` (or release on shrink).
    #[inline]
    pub fn sync_to_heap(
        &mut self,
        heap: &mut ibex_heap::Heap,
    ) -> Result<(), ibex_heap::OutOfMemory> {
        let cur = self.shapes.len() * core::mem::size_of::<Shape>() + self.approx_bytes;
        if cur > self.charged_bytes {
            let delta = cur - self.charged_bytes;
            heap.charge_aux(delta)?;
            self.charged_bytes = cur;
        } else if cur < self.charged_bytes {
            heap.release_aux(self.charged_bytes - cur);
            self.charged_bytes = cur;
        }
        Ok(())
    }

    /// Returns `true` iff every own property on shape `id` has `PROP_WRITABLE` set
    /// (and is not an accessor). Used by `Object.assign` fast path when `Object.prototype`
    /// is not locked down (`--no-lockdown`).
    pub fn all_own_props_writable(&self, id: u32) -> bool {
        let sh = &self.shapes[id as usize];
        if (sh.flags & SHAPE_FLAG_HAS_ACCESSOR) != 0 {
            return false;
        }
        if let Some(ref map) = sh.prop_map {
            return map
                .values()
                .all(|d| (d.attrs & PROP_ACCESSOR) == 0 && (d.attrs & PROP_WRITABLE) != 0);
        }
        let mut cur = id;
        while cur != 0 {
            let s = &self.shapes[cur as usize];
            if s.key != u32::MAX && ((s.attrs & PROP_ACCESSOR) != 0 || (s.attrs & PROP_WRITABLE) == 0)
            {
                return false;
            }
            cur = s.parent;
        }
        true
    }

    #[inline(always)]
    pub fn root_shape_id(&self) -> u32 {
        1
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.shapes.len()
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.shapes.is_empty()
    }

    #[inline(always)]
    pub fn get(&self, id: u32) -> &Shape {
        &self.shapes[id as usize]
    }

    #[inline(always)]
    pub fn get_mut(&mut self, id: u32) -> &mut Shape {
        if id < self.rewind_base_len {
            self.rewind_tainted = true;
        }
        self.mutation_epoch = self.mutation_epoch.wrapping_add(1);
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
    pub fn is_sealed(&self, id: u32) -> bool {
        (self.shapes[id as usize].flags & (SHAPE_FLAG_SEALED | SHAPE_FLAG_FROZEN)) != 0
    }

    #[inline(always)]
    pub fn is_non_extensible(&self, id: u32) -> bool {
        (self.shapes[id as usize].flags
            & (SHAPE_FLAG_NON_EXTENSIBLE
                | SHAPE_FLAG_SEALED
                | SHAPE_FLAG_FROZEN
                | SHAPE_FLAG_IMMUTABLE_PROTO))
            != 0
    }

    #[inline(always)]
    pub fn is_proto(&self, id: u32) -> bool {
        (self.shapes[id as usize].flags & SHAPE_FLAG_IS_PROTO) != 0
    }

    #[inline(always)]
    pub fn is_valid_id(&self, id: u32) -> bool {
        (id as usize) < self.shapes.len()
    }

    #[inline(always)]
    pub fn is_dict(&self, id: u32) -> bool {
        (self.shapes[id as usize].flags & SHAPE_FLAG_DICT) != 0
    }

    #[inline(always)]
    pub fn is_iterator(&self, id: u32) -> bool {
        (self.shapes[id as usize].flags & SHAPE_FLAG_ITERATOR) != 0
    }

    #[inline(always)]
    pub fn has_accessor(&self, id: u32) -> bool {
        (self.shapes[id as usize].flags & SHAPE_FLAG_HAS_ACCESSOR) != 0
    }

    #[inline(always)]
    pub fn has_non_config(&self, id: u32) -> bool {
        (self.shapes[id as usize].flags
            & (SHAPE_FLAG_HAS_NON_CONFIG | SHAPE_FLAG_DICT | SHAPE_FLAG_SEALED | SHAPE_FLAG_FROZEN))
            != 0
    }

    /// Allocate a fresh root shape with `reserved` hidden inline slots and `flags`.
    pub fn new_root_shape_with_reserved(&mut self, reserved: u16, flags: u16) -> u32 {
        self.mutation_epoch = self.mutation_epoch.wrapping_add(1);
        let id = self.shapes.len() as u32;
        self.shapes.push(Shape {
            id,
            parent: 0,
            key: u32::MAX,
            slot: 0,
            prop_count: reserved as u32,
            attrs: 0,
            flags,
            transitions: ShapeTransitions::Empty,
            prop_map: None,
            enum_cache: None,
        });
        id
    }

    /// Allocate a fresh empty root shape (used to segregate non-default prototypes).
    pub fn new_root_shape(&mut self) -> u32 {
        self.mutation_epoch = self.mutation_epoch.wrapping_add(1);
        let id = self.shapes.len() as u32;
        self.shapes.push(Shape {
            id,
            parent: 0,
            key: u32::MAX,
            slot: 0,
            prop_count: 0,
            attrs: 0,
            flags: 0,
            transitions: ShapeTransitions::Empty,
            prop_map: None,
            enum_cache: None,
        });
        id
    }

    #[inline]
    pub fn bump_proto_epoch(&mut self) -> u32 {
        self.mutation_epoch = self.mutation_epoch.wrapping_add(1);
        let next = self.proto_epoch.wrapping_add(1);
        // Never allow low 24 bits to be 0 (or full u32 to be 0) so cleared PIC entries never match.
        self.proto_epoch = if (next & 0x00ff_ffff) == 0 {
            next.wrapping_add(1)
        } else {
            next
        };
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
    pub fn transition_add(&mut self, parent_id: u32, key: u32, attrs: u8) -> Option<(u32, u32)> {
        // Check existing transition edge first.
        for &(k, a, child) in self.shapes[parent_id as usize].transitions.as_slice() {
            if k == key && a == attrs {
                let slot = self.shapes[child as usize].slot;
                return Some((child, slot));
            }
        }
        let parent_count = self.shapes[parent_id as usize].prop_count;
        if parent_count >= DICT_PROPERTY_THRESHOLD {
            return None;
        }
        let mut parent_flags = self.shapes[parent_id as usize].flags;
        if (attrs & PROP_ACCESSOR) != 0 {
            parent_flags |= SHAPE_FLAG_HAS_ACCESSOR;
        }
        if (attrs & PROP_CONFIGURABLE) == 0 {
            parent_flags |= SHAPE_FLAG_HAS_NON_CONFIG;
        }
        let new_id = self.shapes.len() as u32;
        let slot = parent_count;

        // Map stealing: if parent has a prop_map and this is its first child, steal it — EXCEPT
        // when parent belongs to an active RealmTemplate base (so O(Δ) rewind leaves it intact).
        // When not stealing, only materialize a new prop_map once >= 8 hops separate us from the
        // nearest ancestor prop_map (lookup already short-circuits at ancestor prop_maps!).
        //
        // @ref LLP 0007.004#21-shallow-child-prop_map-avoidance-cratesibex-vmsrcshapers — avoid 60-entry HashMap clone on shallow template children
        let can_steal = parent_id >= self.rewind_base_len && (parent_count & 31) != 0;
        let prop_map = if self.shapes[parent_id as usize].transitions.is_empty() {
            if can_steal && self.shapes[parent_id as usize].prop_map.is_some() {
                let mut map = self.shapes[parent_id as usize].prop_map.take().unwrap();
                map.insert(key, PropDesc { slot, attrs });
                Some(map)
            } else if parent_count >= 8 {
                let mut hops = 0u32;
                let mut cur = parent_id;
                let mut near_map = false;
                while cur > 1 && hops < 8 {
                    if self.shapes[cur as usize].prop_map.is_some() {
                        near_map = true;
                        break;
                    }
                    cur = self.shapes[cur as usize].parent;
                    hops += 1;
                }
                if near_map {
                    None
                } else {
                    let mut map = FxHashMap::with_capacity_and_hasher(
                        (parent_count as usize) + 4,
                        FxBuildHasher,
                    );
                    for (k, d) in self.own_keys_in_order(parent_id) {
                        map.insert(k, d);
                    }
                    map.insert(key, PropDesc { slot, attrs });
                    Some(Box::new(map))
                }
            } else {
                None
            }
        } else {
            None
        };

        self.mutation_epoch = self.mutation_epoch.wrapping_add(1);
        self.shapes.push(Shape {
            id: new_id,
            parent: parent_id,
            key,
            slot,
            prop_count: parent_count + 1,
            attrs,
            flags: parent_flags,
            transitions: ShapeTransitions::Empty,
            prop_map,
            enum_cache: None,
        });
        if parent_id < self.rewind_base_len {
            let prev_len = self.shapes[parent_id as usize].transitions.len() as u32;
            self.rewind_trans_log.push((parent_id, prev_len));
        }
        self.shapes[parent_id as usize]
            .transitions
            .push((key, attrs, new_id));
        Some((new_id, slot))
    }

    /// Lazily build and return the `ShapeEnumCache` for a non-dictionary shape.
    pub fn get_or_build_enum_cache(
        &mut self,
        id: u32,
        atoms: &crate::string::AtomTable,
    ) -> &ShapeEnumCache {
        debug_assert!(!self.is_dict(id));
        if self.shapes[id as usize].enum_cache.is_none() {
            let mut raw = Vec::with_capacity(self.shapes[id as usize].prop_count as usize);
            let mut cur = id;
            let mut root = id;
            while cur != 0 {
                root = cur;
                let sh = &self.shapes[cur as usize];
                if sh.key != u32::MAX {
                    raw.push((
                        sh.key,
                        PropDesc {
                            slot: sh.slot,
                            attrs: sh.attrs,
                        },
                    ));
                }
                cur = sh.parent;
            }
            raw.reverse();
            let sh = &self.shapes[id as usize];
            let mut all_default = root == 1 && sh.flags == 0 && raw.len() == sh.prop_count as usize;
            let mut has_boxed_prim = false;
            let mut indices: Vec<(u32, u32, u32)> = Vec::new();
            let mut str_non_idx: Vec<(u32, u32)> = Vec::with_capacity(raw.len());
            let mut sym_keys: Vec<(u32, u32)> = Vec::new();
            for (idx, &(atom, desc)) in raw.iter().enumerate() {
                if atoms.is_internal_atom(atom) {
                    all_default = false;
                    has_boxed_prim = true;
                    continue;
                }
                if desc.attrs != PROP_DEFAULT || desc.slot as usize != idx {
                    all_default = false;
                }
                if (desc.attrs & PROP_ENUMERABLE) == 0 {
                    continue;
                }
                if atoms.symbol_for_atom(atom).is_some() {
                    sym_keys.push((atom, desc.slot));
                } else {
                    let s = atoms.get_str(atom);
                    if s == "__proto__" {
                        all_default = false;
                    }
                    if !s.is_empty()
                        && s.as_bytes()[0].is_ascii_digit()
                        && let Some(arr_idx) = crate::descriptor::parse_array_index_str(s)
                    {
                        indices.push((arr_idx, atom, desc.slot));
                    } else {
                        str_non_idx.push((atom, desc.slot));
                    }
                }
            }
            let str_keys: Vec<(u32, u32)> = if indices.is_empty() {
                str_non_idx
            } else {
                indices.sort_unstable_by_key(|&(i, _, _)| i);
                let mut out = Vec::with_capacity(indices.len() + str_non_idx.len());
                for (_, a, sl) in indices {
                    out.push((a, sl));
                }
                out.extend(str_non_idx);
                out
            };
            let str_boxed = str_keys.into_boxed_slice();
            let sym_boxed = sym_keys.into_boxed_slice();
            let cache_bytes = core::mem::size_of::<ShapeEnumCache>()
                .saturating_add(str_boxed.len().saturating_mul(8))
                .saturating_add(sym_boxed.len().saturating_mul(8));
            self.approx_bytes = self.approx_bytes.saturating_add(cache_bytes);
            if id < self.rewind_base_len {
                self.rewind_enum_log.push(id);
            }
            self.shapes[id as usize].enum_cache = Some(Box::new(ShapeEnumCache {
                str_keys: str_boxed,
                sym_keys: sym_boxed,
                all_default_assignable: all_default,
                has_boxed_prim,
            }));
        }
        self.shapes[id as usize].enum_cache.as_ref().unwrap()
    }

    /// Fast boot-time freeze for intrinsic shapes during `lockdown_intrinsics` (before any user objects exist).
    /// Mutates unshared linear chains in-place to avoid duplicating ~240 shapes & 55 HashMaps on every cold boot!
    pub fn freeze_intrinsic_shape(&mut self, base_id: u32) -> u32 {
        let extra_flags = SHAPE_FLAG_IMMUTABLE_PROTO | SHAPE_FLAG_FROZEN;
        if base_id < self.rewind_base_len {
            self.rewind_tainted = true;
        }
        if base_id == 1 {
            if self.frozen_empty_shape == 0 {
                self.mutation_epoch = self.mutation_epoch.wrapping_add(1);
                let id = self.shapes.len() as u32;
                self.shapes.push(Shape {
                    id,
                    parent: 0,
                    key: u32::MAX,
                    slot: 0,
                    prop_count: 0,
                    attrs: 0,
                    flags: extra_flags,
                    transitions: ShapeTransitions::Empty,
                    prop_map: None,
                    enum_cache: None,
                });
                self.frozen_empty_shape = id;
            }
            return self.frozen_empty_shape;
        }
        if (self.shapes[base_id as usize].flags & extra_flags) == extra_flags {
            return base_id;
        }
        // Never mutate a shared empty root shape (key == u32::MAX) in place!
        if self.shapes[base_id as usize].key == u32::MAX {
            return self.derive_with_flags(base_id, extra_flags, true);
        }
        // Verify no other shape branches from this chain up to its root shape (key == u32::MAX or 0)
        // so in-place freeze is 100% isolated from future user instances sharing that root!
        let mut unique = self.shapes[base_id as usize].transitions.is_empty();
        let mut first_child = base_id;
        let mut cur = self.shapes[base_id as usize].parent;
        while unique && cur != 0 && self.shapes[cur as usize].key != u32::MAX {
            let ts = self.shapes[cur as usize].transitions.as_slice();
            if ts.len() > 1 || (ts.len() == 1 && ts[0].2 != first_child) {
                unique = false;
                break;
            }
            first_child = cur;
            cur = self.shapes[cur as usize].parent;
        }
        if !unique {
            return self.derive_with_flags(base_id, extra_flags, true);
        }
        // Detach `first_child` from its actual root shape (`cur`, e.g. shapes[1] or Error.prototype root)
        // so user objects never transition into a frozen/read-only intrinsic chain!
        if cur != 0 {
            self.shapes[cur as usize]
                .transitions
                .retain(|&(_, _, child)| child != first_child);
        }
        self.mutation_epoch = self.mutation_epoch.wrapping_add(1);
        self.shapes[base_id as usize].flags |= extra_flags;
        let mut c = base_id;
        while c != 0 && self.shapes[c as usize].key != u32::MAX {
            let sh = &mut self.shapes[c as usize];
            sh.attrs &= !(PROP_WRITABLE | PROP_CONFIGURABLE);
            if let Some(old_cache) = sh.enum_cache.take() {
                let freed = core::mem::size_of::<ShapeEnumCache>()
                    .saturating_add(old_cache.str_keys.len().saturating_mul(8))
                    .saturating_add(old_cache.sym_keys.len().saturating_mul(8));
                self.approx_bytes = self.approx_bytes.saturating_sub(freed);
            }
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
    /// (used for `Object.freeze`, `Object.seal`, `lockdown_intrinsics`, `IS_PROTO`, etc.).
    /// `clear_attr_mask` clears specified property attribute bits on every copied property.
    pub fn derive_with_attrs_cleared(
        &mut self,
        base_id: u32,
        extra_flags: u16,
        clear_attr_mask: u8,
    ) -> u32 {
        let old_flags = self.shapes[base_id as usize].flags;
        let new_flags = old_flags | extra_flags;
        if (old_flags & SHAPE_FLAG_DICT) != 0 {
            if base_id < self.rewind_base_len {
                self.rewind_tainted = true;
            }
            // @ref LLP 0007.016#25-2-way-dict-aware--proto-aware-by_val_getby_val_put--reflectget-c-fast-path-dispatch_fast_inlineh-dispatch_objincc-dispatch_nativec-dispatch_collc-dispatch_fast_extrac-emit_icrs-pic_cachers-slowrs-proxyrs-shapers-descriptorrs-objectrs — invalidate dict by_val caches on attr change
            // @ref LLP 0007.017#21-flag_cell_is_proto--zero-spurious-proto_epoch-bumps-cellrs-objectrs-shapers — skip proto_epoch bump for pure IS_PROTO tagging
            if clear_attr_mask != 0
                || (extra_flags
                    & (SHAPE_FLAG_FROZEN
                        | SHAPE_FLAG_SEALED
                        | SHAPE_FLAG_NON_EXTENSIBLE
                        | SHAPE_FLAG_IMMUTABLE_PROTO
                        | SHAPE_FLAG_HAS_ACCESSOR))
                    != 0
                || ((old_flags & SHAPE_FLAG_IS_PROTO) == 0 && (extra_flags & SHAPE_FLAG_IS_PROTO) != 0)
            {
                self.bump_proto_epoch();
            } else {
                self.mutation_epoch = self.mutation_epoch.wrapping_add(1);
            }
            let sh = &mut self.shapes[base_id as usize];
            sh.flags = new_flags;
            if clear_attr_mask != 0
                && let Some(map) = sh.prop_map.as_mut()
            {
                for desc in map.values_mut() {
                    desc.attrs &= !clear_attr_mask;
                }
            }
            return base_id;
        }
        if new_flags == old_flags && clear_attr_mask == 0 {
            return base_id;
        }
        if let Some(&cached) = self
            .integrity_transitions
            .get(&(base_id, extra_flags, clear_attr_mask))
        {
            return cached;
        }
        let keys = self.own_keys_in_order(base_id);
        self.mutation_epoch = self.mutation_epoch.wrapping_add(1);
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
                transitions: ShapeTransitions::Empty,
                prop_map: None,
                enum_cache: None,
            });
            self.integrity_transitions
                .insert((base_id, extra_flags, clear_attr_mask), cur);
            return cur;
        }
        // Only materialize a prop_map once >= 8 properties (matching transition_add) so
        // shallow freeze/seal/proto shapes incur zero HashMap allocation.
        //
        // @ref LLP 0007.014#21-compact-shapetransitions-shallow-derive_with_attrs_cleared--pre-marked-web-prototypes-shapers-ibex-web-core — skip prop_map on shallow derived shapes
        let mut map = if keys.len() >= 8 {
            Some(FxHashMap::with_capacity_and_hasher(keys.len(), FxBuildHasher))
        } else {
            None
        };
        let mut parent = 0u32;
        for (idx, (k, mut desc)) in keys.into_iter().enumerate() {
            desc.attrs &= !clear_attr_mask;
            if let Some(ref mut m) = map {
                m.insert(k, desc);
            }
            cur = self.shapes.len() as u32;
            self.shapes.push(Shape {
                id: cur,
                parent,
                key: k,
                slot: desc.slot,
                prop_count: (idx + 1) as u32,
                attrs: desc.attrs,
                flags: new_flags,
                transitions: ShapeTransitions::Empty,
                prop_map: None,
                enum_cache: None,
            });
            parent = cur;
        }
        if let Some(map) = map {
            self.approx_bytes = self.approx_bytes.saturating_add(
                map.capacity() * 16 + core::mem::size_of::<FxHashMap<u32, PropDesc>>(),
            );
            self.shapes[cur as usize].prop_map = Some(Box::new(map));
        }
        self.integrity_transitions
            .insert((base_id, extra_flags, clear_attr_mask), cur);
        if (old_flags
            & (SHAPE_FLAG_FROZEN
                | SHAPE_FLAG_SEALED
                | SHAPE_FLAG_NON_EXTENSIBLE
                | SHAPE_FLAG_IMMUTABLE_PROTO
                | SHAPE_FLAG_DICT
                | SHAPE_FLAG_HAS_ACCESSOR
                | SHAPE_FLAG_IS_PROTO))
            == 0
            && (clear_attr_mask & !(PROP_WRITABLE | PROP_CONFIGURABLE)) == 0
        {
            self.integrity_transitions.entry((cur, 0, 0xff)).or_insert(base_id);
        }
        cur
    }

    /// If `shape_id` was derived from a mutable ordinary shape via `freeze`/`seal`/`preventExtensions`,
    /// return that original mutable shape ID (used by `Object.assign({}, frozenObj)`).
    #[inline]
    pub fn unfrozen_origin(&self, shape_id: u32) -> Option<u32> {
        self.integrity_transitions.get(&(shape_id, 0, 0xff)).copied()
    }

    pub fn derive_with_flags(
        &mut self,
        base_id: u32,
        extra_flags: u16,
        make_readonly: bool,
    ) -> u32 {
        let clear = if make_readonly {
            PROP_WRITABLE | PROP_CONFIGURABLE
        } else {
            0
        };
        self.derive_with_attrs_cleared(base_id, extra_flags, clear)
    }

    /// Update `key`'s attributes to `new_attrs`; mutates unshared dict shapes in-place
    /// to avoid O(N^2) `FxHashMap` cloning on repeated `Object.defineProperty` calls.
    pub fn derive_with_updated_attr(
        &mut self,
        base_id: u32,
        key: u32,
        new_attrs: u8,
        extra_flags: u16,
    ) -> u32 {
        let old_flags = self.shapes[base_id as usize].flags;
        if (old_flags & SHAPE_FLAG_DICT) != 0 {
            if base_id < self.rewind_base_len {
                self.rewind_tainted = true;
            }
            self.bump_proto_epoch();
            let sh = &mut self.shapes[base_id as usize];
            sh.flags |= extra_flags;
            if let Some(map) = sh.prop_map.as_mut()
                && let Some(d) = map.get_mut(&key)
            {
                d.attrs = new_attrs;
            }
            return base_id;
        }
        let keys = self.own_keys_in_order(base_id);
        let dict_id = self.new_dict_shape(old_flags | extra_flags);
        let mut max_slot = 0u32;
        let (old_b, new_b) = {
            let sh = &mut self.shapes[dict_id as usize];
            let map = sh.prop_map.as_mut().unwrap();
            let old_b = Self::dict_map_approx_bytes(map);
            map.reserve(keys.len());
            for (k, mut d) in keys {
                if k == key {
                    d.attrs = new_attrs;
                }
                if d.slot >= max_slot {
                    max_slot = d.slot + 1;
                }
                map.insert(k, d);
            }
            sh.prop_count = max_slot;
            (old_b, Self::dict_map_approx_bytes(map))
        };
        if new_b > old_b {
            self.approx_bytes = self.approx_bytes.saturating_add(new_b - old_b);
        }
        dict_id
    }

    /// Re-root `base_id` onto `new_root` (preserving exact property slots, attrs, and flags).
    pub fn reroot_shape(&mut self, base_id: u32, new_root: u32) -> u32 {
        let keys = self.own_keys_in_order(base_id);
        let flags = self.shapes[base_id as usize].flags;
        if keys.is_empty() && flags == 0 {
            return new_root;
        }
        let contiguous = (flags & SHAPE_FLAG_DICT) == 0
            && (flags & !(SHAPE_FLAG_HAS_ACCESSOR)) == 0
            && keys
                .iter()
                .enumerate()
                .all(|(i, (_, d))| d.slot as usize == i);
        if contiguous {
            let mut cur = new_root;
            for (k, d) in &keys {
                if let Some((next, slot)) = self.transition_add(cur, *k, d.attrs) {
                    debug_assert_eq!(slot, d.slot);
                    cur = next;
                } else {
                    break;
                }
            }
            if self.shapes[cur as usize].prop_count as usize == keys.len() {
                return cur;
            }
        }
        let dict_id = self.new_dict_shape(flags);
        self.populate_dict_shape(dict_id, keys, None);
        dict_id
    }

    /// Allocate or reuse a reclaimed slot for an unshared dictionary shape.
    fn alloc_dict_shape_with_map(
        &mut self,
        flags: u16,
        prop_count: u32,
        map: Box<FxHashMap<u32, PropDesc>>,
    ) -> u32 {
        self.mutation_epoch = self.mutation_epoch.wrapping_add(1);
        self.approx_bytes = self
            .approx_bytes
            .saturating_add(Self::dict_map_approx_bytes(&map));
        self.live_dict_shapes += 1;
        let shape_flags = (flags & !SHAPE_FLAG_RECLAIMED) | SHAPE_FLAG_DICT;
        if let Some(id) = self.free_dict_shapes.pop() {
            if id < self.rewind_base_len {
                self.rewind_tainted = true;
            }
            self.shapes[id as usize] = Shape {
                id,
                parent: 0,
                key: u32::MAX,
                slot: 0,
                prop_count,
                attrs: 0,
                flags: shape_flags,
                transitions: ShapeTransitions::Empty,
                prop_map: Some(map),
                enum_cache: None,
            };
            id
        } else {
            let id = self.shapes.len() as u32;
            self.shapes.push(Shape {
                id,
                parent: 0,
                key: u32::MAX,
                slot: 0,
                prop_count,
                attrs: 0,
                flags: shape_flags,
                transitions: ShapeTransitions::Empty,
                prop_map: Some(map),
                enum_cache: None,
            });
            id
        }
    }

    /// Populate a freshly created dictionary shape with `keys` (optionally excluding `skip_key`),
    /// updating `prop_count` and `approx_bytes` to reflect map capacity growth.
    pub(crate) fn populate_dict_shape(
        &mut self,
        dict_id: u32,
        keys: Vec<(u32, PropDesc)>,
        skip_key: Option<u32>,
    ) -> u32 {
        let mut max_slot = 0u32;
        let (old_b, new_b) = {
            let sh = &mut self.shapes[dict_id as usize];
            let map = sh.prop_map.as_mut().unwrap();
            let old_b = Self::dict_map_approx_bytes(map);
            let reserve_n = keys.len().saturating_sub(usize::from(skip_key.is_some()));
            map.reserve(reserve_n);
            for (k, d) in keys {
                if Some(k) == skip_key {
                    continue;
                }
                if d.slot >= max_slot {
                    max_slot = d.slot + 1;
                }
                map.insert(k, d);
            }
            sh.prop_count = max_slot;
            (old_b, Self::dict_map_approx_bytes(map))
        };
        if new_b > old_b {
            self.approx_bytes = self.approx_bytes.saturating_add(new_b - old_b);
        }
        max_slot
    }

    /// Insert or update `(key, desc)` in an existing unshared dictionary shape in place,
    /// updating `prop_count`, `flags`, and `approx_bytes` on map growth.
    #[inline]
    pub(crate) fn dict_insert_prop(
        &mut self,
        dict_id: u32,
        key: u32,
        desc: PropDesc,
        next_count: u32,
        extra_flags: u16,
    ) {
        if dict_id < self.rewind_base_len {
            self.rewind_tainted = true;
        }
        self.mutation_epoch = self.mutation_epoch.wrapping_add(1);
        let (old_b, new_b) = {
            let sh = &mut self.shapes[dict_id as usize];
            sh.prop_count = next_count;
            sh.flags |= extra_flags;
            if let Some(ref mut map) = sh.prop_map {
                let old_b = Self::dict_map_approx_bytes(map);
                map.insert(key, desc);
                (old_b, Self::dict_map_approx_bytes(map))
            } else {
                (0, 0)
            }
        };
        if new_b > old_b {
            self.approx_bytes = self.approx_bytes.saturating_add(new_b - old_b);
        }
    }

    /// Delete `key` in place from an existing unshared dictionary shape without allocating a new
    /// `Shape`, reclaiming trailing `prop_count` slots when the highest slot is removed.
    #[inline]
    pub(crate) fn dict_remove_prop(&mut self, dict_id: u32, key: u32) -> Option<PropDesc> {
        if dict_id < self.rewind_base_len {
            self.rewind_tainted = true;
        }
        self.mutation_epoch = self.mutation_epoch.wrapping_add(1);
        let sh = &mut self.shapes[dict_id as usize];
        let map = sh.prop_map.as_mut()?;
        let removed = map.remove(&key)?;
        if removed.slot.saturating_add(1) == sh.prop_count {
            sh.prop_count = map
                .values()
                .map(|d| d.slot.saturating_add(1))
                .max()
                .unwrap_or(0);
        }
        Some(removed)
    }

    /// Reclaim unreachable dictionary shapes (`id >= rewind_base_len`) after a compacting major GC,
    /// freeing their `prop_map` allocations and recycling or popping their shape IDs.
    pub(crate) fn sweep_dead_dict_shapes(&mut self, live_bits: &[u64]) -> usize {
        if self.live_dict_shapes == 0 {
            return 0;
        }
        let start = (self.rewind_base_len as usize).max(2);
        let mut reclaimed = 0usize;
        for id in start..self.shapes.len() {
            let sh = &mut self.shapes[id];
            if (sh.flags & SHAPE_FLAG_DICT) == 0 {
                continue;
            }
            let word = id >> 6;
            let is_live = live_bits
                .get(word)
                .is_some_and(|&w| (w & (1u64 << (id & 63))) != 0);
            if !is_live {
                if let Some(old_map) = sh.prop_map.take() {
                    self.approx_bytes = self
                        .approx_bytes
                        .saturating_sub(Self::dict_map_approx_bytes(&old_map));
                }
                if let Some(old_cache) = sh.enum_cache.take() {
                    let freed = core::mem::size_of::<ShapeEnumCache>()
                        .saturating_add(old_cache.str_keys.len().saturating_mul(8))
                        .saturating_add(old_cache.sym_keys.len().saturating_mul(8));
                    self.approx_bytes = self.approx_bytes.saturating_sub(freed);
                }
                sh.parent = 0;
                sh.key = u32::MAX;
                sh.slot = 0;
                sh.prop_count = 0;
                sh.attrs = 0;
                sh.flags = SHAPE_FLAG_RECLAIMED;
                sh.transitions = ShapeTransitions::Empty;
                self.live_dict_shapes = self.live_dict_shapes.saturating_sub(1);
                reclaimed += 1;
            }
        }
        if reclaimed == 0 {
            return 0;
        }
        self.mutation_epoch = self.mutation_epoch.wrapping_add(1);
        while self.shapes.len() > start
            && (self.shapes.last().unwrap().flags & SHAPE_FLAG_RECLAIMED) != 0
        {
            self.shapes.pop();
        }
        self.free_dict_shapes.clear();
        for id in start..self.shapes.len() {
            if (self.shapes[id].flags & SHAPE_FLAG_RECLAIMED) != 0 {
                self.free_dict_shapes.push(id as u32);
            }
        }
        if self.shapes.capacity() > 4096 && self.shapes.len().saturating_mul(4) < self.shapes.capacity() {
            let target = self.shapes.len().max(512);
            self.shapes.shrink_to(target);
        }
        reclaimed
    }

    /// Create an unshared dictionary-mode shape for objects exceeding 64 properties or deleting keys.
    pub fn new_dict_shape(&mut self, flags: u16) -> u32 {
        self.alloc_dict_shape_with_map(flags, 0, Box::new(FxHashMap::with_hasher(FxBuildHasher)))
    }

    /// Check whether `src_id` is eligible for [`clone_dict_for_assign`] and return its `prop_count`
    /// without mutating the `ShapeTable` (lets callers allocate overflow storage before creating
    /// the cloned dictionary shape so a GC during allocation cannot sweep the unattached shape).
    pub fn can_clone_dict_for_assign(&self, src_id: u32) -> Option<usize> {
        let src = self.shapes.get(src_id as usize)?;
        if (src.flags & SHAPE_FLAG_DICT) == 0 || src.prop_count == 0 {
            return None;
        }
        let src_map = src.prop_map.as_ref()?;
        for desc in src_map.values() {
            if (desc.attrs & (PROP_ENUMERABLE | PROP_ACCESSOR)) != PROP_ENUMERABLE {
                return None;
            }
        }
        Some(src.prop_count as usize)
    }

    /// Clone a dictionary shape whose entries are all enumerable data properties into a fresh
    /// mutable dictionary shape with `PROP_DEFAULT` attributes (for fast `Object.assign({}, dict)`).
    pub fn clone_dict_for_assign(&mut self, src_id: u32) -> Option<(u32, usize)> {
        let prop_count = self.can_clone_dict_for_assign(src_id)? as u32;
        let mut cloned = self.shapes[src_id as usize].prop_map.as_ref()?.clone();
        for desc in cloned.values_mut() {
            desc.attrs = PROP_DEFAULT;
        }
        let id = self.alloc_dict_shape_with_map(SHAPE_FLAG_DICT, prop_count, cloned);
        Some((id, prop_count as usize))
    }
}

impl Default for ShapeTable {
    fn default() -> Self {
        Self::new()
    }
}
