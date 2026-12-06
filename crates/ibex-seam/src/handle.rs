//! Generational, partition-epoch-fenced `OpaqueHandle`s and unforgeable frozen JS handle wrappers
//! for zero-byte-in-JS native pipeline composition (HTTP/WS -> zlib -> decode -> store.apply,
//! GPU textures, crypto keys, CRDT documents).
//!
//! @ref LLP 0007#24-opaquehandle--generational-capability-gated-native-resource-handle — OpaqueHandle & partition fencing

use crate::slab::SlabError;
use ibex_heap::{CellHeader, CellKind, FLAG_FROZEN, FLAG_IMMUTABLE_PROTO, ObjectCell, object_size};
use ibex_value::{HeapPtr32, SmallValue, Value};
use ibex_vm::object::object_inline_slots_mut;
use ibex_vm::shape::{SHAPE_FLAG_FROZEN, SHAPE_FLAG_IMMUTABLE_PROTO};
use ibex_vm::Vm;

/// Generational, partition-fenced host resource identifier (112 bits packed losslessly into 4
/// private 28-bit `Smi` slots on a frozen null-prototype JS wrapper).
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct OpaqueHandleId {
    pub id: u32,
    pub generation: u32,
    pub tag: u16,
    pub account_partition_epoch: u32,
}

/// Errors returned when validating or dereferencing an [`OpaqueHandleId`].
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum HandleError {
    /// Handle slot was closed or overwritten by a newer generation.
    StaleGeneration,
    /// Account partition signed out (`account_partition_epoch` bumped).
    PartitionFenced,
    /// Handle tag did not match the expected native resource kind.
    WrongTag { expected: u16, actual: u16 },
    /// JS value is not an authentic host-minted opaque handle (e.g. forged plain object / Proxy).
    InvalidHandle,
}

impl core::fmt::Display for HandleError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::StaleGeneration => write!(f, "handle: closed or stale generation"),
            Self::PartitionFenced => write!(f, "handle: fenced by account partition sign-out"),
            Self::WrongTag { expected, actual } => {
                write!(f, "handle: wrong tag (expected {expected}, got {actual})")
            }
            Self::InvalidHandle => write!(f, "handle: not an authentic opaque handle"),
        }
    }
}

impl std::error::Error for HandleError {}

/// Serializable exact-topology snapshot of one slot (live OR vacant) in a [`HandleTable`].
/// Preserving vacant-slot generations prevents stale handles from ever being revived on restore.
///
/// @ref LLP 0017.000#22-exact-topology-handletable-snapshotrestore-binary-ibxc-v2-envelope--per-blob-host-authority-ibex-seam-sessioncheckpointrs — exact-topology slot snapshot
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HandleSlotSnapshot<T> {
    pub slot_idx: u32,
    pub generation: u32,
    pub tag: u16,
    pub partition_epoch: u32,
    pub value: Option<T>,
}

/// Exact-topology snapshot of a [`HandleTable`] (partition epoch + all live and vacant slots).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HandleTableSnapshot<T> {
    pub partition_epoch: u32,
    pub entries: Vec<HandleSlotSnapshot<T>>,
    /// Exact LIFO free-list order of vacant slot indices (optional; when `Some`, validated to
    /// contain every vacant slot exactly once).
    pub free_list: Option<Vec<u32>>,
}

#[derive(Clone)]
struct SlotEntry<T> {
    generation: u32,
    tag: u16,
    partition_epoch: u32,
    value: Option<T>,
}

/// Host-owned generational resource table fenced by `account_partition_epoch`.
/// Calling [`HandleTable::bump_partition_epoch`] instantaneously invalidates every handle from the
/// prior partition epoch and drops their underlying native resources.
#[derive(Clone)]
pub struct HandleTable<T> {
    entries: Vec<SlotEntry<T>>,
    free_list: Vec<u32>,
    partition_epoch: u32,
    live_count: usize,
}

impl<T> Default for HandleTable<T> {
    fn default() -> Self {
        Self::new(1)
    }
}

impl<T> HandleTable<T> {
    pub fn new(initial_partition_epoch: u32) -> Self {
        Self {
            entries: Vec::new(),
            free_list: Vec::new(),
            partition_epoch: initial_partition_epoch.max(1),
            live_count: 0,
        }
    }

    #[inline]
    pub fn partition_epoch(&self) -> u32 {
        self.partition_epoch
    }

    #[inline]
    pub fn live_count(&self) -> usize {
        self.live_count
    }

    /// Capture an exact-topology snapshot preserving both live entries and vacant-slot generations.
    ///
    /// @ref LLP 0017.000#22-exact-topology-handletable-snapshotrestore-binary-ibxc-v2-envelope--per-blob-host-authority-ibex-seam-sessioncheckpointrs — HandleTable::snapshot
    pub fn snapshot(&self) -> HandleTableSnapshot<T>
    where
        T: Clone,
    {
        let entries = self
            .entries
            .iter()
            .enumerate()
            .map(|(idx, e)| HandleSlotSnapshot {
                slot_idx: idx as u32,
                generation: e.generation,
                tag: e.tag,
                partition_epoch: e.partition_epoch,
                value: e.value.clone(),
            })
            .collect();
        HandleTableSnapshot {
            partition_epoch: self.partition_epoch,
            entries,
            free_list: Some(self.free_list.clone()),
        }
    }

    /// Reconstruct a [`HandleTable`] with identical slot indices, generations, vacant-slot
    /// fences, and `partition_epoch`, failing closed on malformed or out-of-order snapshots.
    ///
    /// @ref LLP 0017.000#22-exact-topology-handletable-snapshotrestore-binary-ibxc-v2-envelope--per-blob-host-authority-ibex-seam-sessioncheckpointrs — HandleTable::from_snapshot
    pub fn from_snapshot(snap: HandleTableSnapshot<T>) -> Result<Self, String> {
        if snap.partition_epoch == 0 {
            return Err("HandleTableSnapshot partition_epoch must be >= 1".into());
        }
        let mut entries = Vec::with_capacity(snap.entries.len());
        let mut vacant_slots = Vec::new();
        let mut live_count = 0usize;
        for (expected_idx, slot) in snap.entries.into_iter().enumerate() {
            if slot.slot_idx as usize != expected_idx {
                return Err(format!(
                    "HandleTableSnapshot slot_idx mismatch: expected {expected_idx}, got {}",
                    slot.slot_idx
                ));
            }
            if slot.generation == 0 {
                return Err(format!(
                    "HandleTableSnapshot slot {} has invalid generation 0",
                    slot.slot_idx
                ));
            }
            if slot.value.is_some() {
                if slot.partition_epoch != snap.partition_epoch {
                    return Err(format!(
                        "HandleTableSnapshot live slot {} epoch {} != table epoch {}",
                        slot.slot_idx, slot.partition_epoch, snap.partition_epoch
                    ));
                }
                live_count += 1;
            } else {
                vacant_slots.push(slot.slot_idx);
            }
            entries.push(SlotEntry {
                generation: slot.generation,
                tag: slot.tag,
                partition_epoch: slot.partition_epoch,
                value: slot.value,
            });
        }
        let free_list = if let Some(fl) = snap.free_list {
            if fl.len() != vacant_slots.len() {
                return Err(format!(
                    "HandleTableSnapshot free_list length {} != vacant slot count {}",
                    fl.len(),
                    vacant_slots.len()
                ));
            }
            let mut seen = vec![false; entries.len()];
            for &idx in &fl {
                let i = idx as usize;
                if i >= entries.len() || entries[i].value.is_some() || seen[i] {
                    return Err(format!(
                        "HandleTableSnapshot free_list contains invalid or duplicate slot {idx}"
                    ));
                }
                seen[i] = true;
            }
            fl
        } else {
            vacant_slots
        };
        Ok(Self {
            entries,
            free_list,
            partition_epoch: snap.partition_epoch,
            live_count,
        })
    }

    /// Insert a host resource under `tag` in the current partition epoch.
    pub fn insert(&mut self, tag: u16, value: T) -> OpaqueHandleId {
        let ep = self.partition_epoch;
        if let Some(id) = self.free_list.pop() {
            let entry = &mut self.entries[id as usize];
            debug_assert!(entry.value.is_none());
            entry.tag = tag;
            entry.partition_epoch = ep;
            entry.value = Some(value);
            self.live_count += 1;
            OpaqueHandleId {
                id,
                generation: entry.generation,
                tag,
                account_partition_epoch: ep,
            }
        } else {
            let id = self.entries.len() as u32;
            let generation = 1u32;
            self.entries.push(SlotEntry {
                generation,
                tag,
                partition_epoch: ep,
                value: Some(value),
            });
            self.live_count += 1;
            OpaqueHandleId {
                id,
                generation,
                tag,
                account_partition_epoch: ep,
            }
        }
    }

    /// Iterate over all live `(OpaqueHandleId, &T)` entries in the current partition epoch.
    pub fn iter_live(
        &self,
        expected_tag: Option<u16>,
    ) -> impl Iterator<Item = (OpaqueHandleId, &T)> {
        let ep = self.partition_epoch;
        self.entries.iter().enumerate().filter_map(move |(idx, e)| {
            let val = e.value.as_ref()?;
            if e.partition_epoch != ep {
                return None;
            }
            if let Some(want) = expected_tag
                && e.tag != want
            {
                return None;
            }
            Some((
                OpaqueHandleId {
                    id: idx as u32,
                    generation: e.generation,
                    tag: e.tag,
                    account_partition_epoch: ep,
                },
                val,
            ))
        })
    }

    fn validate_slot(
        &self,
        handle: OpaqueHandleId,
        expected_tag: Option<u16>,
    ) -> Result<usize, HandleError> {
        if handle.account_partition_epoch != self.partition_epoch {
            return Err(HandleError::PartitionFenced);
        }
        if let Some(want) = expected_tag
            && handle.tag != want
        {
            return Err(HandleError::WrongTag {
                expected: want,
                actual: handle.tag,
            });
        }
        let idx = handle.id as usize;
        let entry = self.entries.get(idx).ok_or(HandleError::StaleGeneration)?;
        if entry.value.is_none() || entry.generation != handle.generation {
            return Err(HandleError::StaleGeneration);
        }
        if entry.partition_epoch != self.partition_epoch {
            return Err(HandleError::PartitionFenced);
        }
        if entry.tag != handle.tag {
            return Err(HandleError::WrongTag {
                expected: entry.tag,
                actual: handle.tag,
            });
        }
        Ok(idx)
    }

    #[inline]
    pub fn get(&self, handle: OpaqueHandleId, expected_tag: Option<u16>) -> Result<&T, HandleError> {
        let idx = self.validate_slot(handle, expected_tag)?;
        Ok(self.entries[idx].value.as_ref().unwrap())
    }

    #[inline]
    pub fn get_mut(
        &mut self,
        handle: OpaqueHandleId,
        expected_tag: Option<u16>,
    ) -> Result<&mut T, HandleError> {
        let idx = self.validate_slot(handle, expected_tag)?;
        Ok(self.entries[idx].value.as_mut().unwrap())
    }

    /// Deterministically close a handle and take its underlying resource. Double-close returns
    /// `Err(HandleError::StaleGeneration)`.
    pub fn close(
        &mut self,
        handle: OpaqueHandleId,
        expected_tag: Option<u16>,
    ) -> Result<T, HandleError> {
        let idx = self.validate_slot(handle, expected_tag)?;
        let entry = &mut self.entries[idx];
        let val = entry.value.take().ok_or(HandleError::StaleGeneration)?;
        entry.generation = entry.generation.wrapping_add(1).max(1);
        self.live_count = self.live_count.saturating_sub(1);
        self.free_list.push(handle.id);
        Ok(val)
    }

    /// Fence the current account partition (e.g. sign-out): bumps `account_partition_epoch`,
    /// drops every live resource from the prior partition, and recycles their slots with bumped
    /// generations so no stale handle can ever resolve.
    pub fn bump_partition_epoch(&mut self) -> u32 {
        self.partition_epoch = self.partition_epoch.wrapping_add(1).max(1);
        for (idx, entry) in self.entries.iter_mut().enumerate() {
            if entry.value.take().is_some() {
                entry.generation = entry.generation.wrapping_add(1).max(1);
                self.free_list.push(idx as u32);
            }
        }
        self.live_count = 0;
        self.partition_epoch
    }
}

/// Per-VM private hidden-slot `ShapeId` branding authentic host-minted JS opaque handles.
/// Guest JS cannot forge this `ShapeId` via object literals, `Object.create`, or `Proxy`, and
/// `Object.keys` / `Reflect.ownKeys` observe zero properties.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct OpaqueHandleBrand {
    shape_id: u32,
}

impl OpaqueHandleBrand {
    /// Register a unique private frozen 4-reserved-slot root shape on `vm`.
    pub fn register_in_vm(vm: &mut Vm) -> Self {
        let shape_id = vm
            .shapes
            .new_root_shape_with_reserved(4, SHAPE_FLAG_FROZEN | SHAPE_FLAG_IMMUTABLE_PROTO);
        Self { shape_id }
    }

    /// Recover an authentic [`OpaqueHandleBrand`] from a private host-rooted frozen sentinel
    /// minted by [`mint_opaque_handle_js`] (e.g., after `RealmTemplate` or `IBS0` snapshot
    /// restore), verifying every unforgeable opaque-handle shape invariant so no guest-created
    /// object can ever be promoted to a brand.
    ///
    /// @ref LLP 0016.004#21-unforgeable-artifactref--brand-sentinel-recovery-cratesibex-seamsrchandlers-cratesibex-agentsrcartifactsrs — sentinel brand recovery
    pub fn recover_from_sentinel(vm: &Vm, sentinel: Value) -> Result<Self, HandleError> {
        let Some(ptr) = sentinel.as_ptr().filter(|_| sentinel.is_object()) else {
            return Err(HandleError::InvalidHandle);
        };
        if ptr.is_null() {
            return Err(HandleError::InvalidHandle);
        }
        let raw = vm.heap.ptr_to_raw(ptr);
        let obj = unsafe { &*(raw as *const ObjectCell) };
        let req_obj_flags = FLAG_FROZEN | FLAG_IMMUTABLE_PROTO;
        if obj.header.kind() != Some(CellKind::Object)
            || (obj.header.flags() & req_obj_flags) != req_obj_flags
            || obj.header.aux() != 4
            || !obj.proto.is_null()
            || !obj.overflow.is_null()
        {
            return Err(HandleError::InvalidHandle);
        }
        let shape_id = obj.header.extra;
        if shape_id == 0 || (shape_id as usize) >= vm.shapes.len() {
            return Err(HandleError::InvalidHandle);
        }
        let shape = vm.shapes.get(shape_id);
        let req_shape_flags = SHAPE_FLAG_FROZEN | SHAPE_FLAG_IMMUTABLE_PROTO;
        if shape.parent != 0
            || shape.key != u32::MAX
            || shape.prop_count != 4
            || (shape.flags & req_shape_flags) != req_shape_flags
        {
            return Err(HandleError::InvalidHandle);
        }
        Ok(Self { shape_id })
    }

    #[inline]
    pub fn shape_id(self) -> u32 {
        self.shape_id
    }
}

const MASK_28: u32 = 0x0FFF_FFFF;

/// Mint an unforgeable, frozen, null-prototype JS opaque handle carrying `handle_id` in 4 hidden
/// reserved inline `SmallValue` slots (zero JS-visible properties, zero `BoxedDoubleCell`s).
pub fn mint_opaque_handle_js(
    vm: &mut Vm,
    brand: OpaqueHandleBrand,
    handle_id: OpaqueHandleId,
) -> Result<Value, SlabError> {
    if vm.heap.is_poisoned() {
        return Err(SlabError::OutOfMemory);
    }
    let ptr = vm.alloc_gc(object_size(4))?;
    let s0 = (handle_id.id & MASK_28) as i32;
    let s1 = (handle_id.generation & MASK_28) as i32;
    let s2 = (handle_id.account_partition_epoch & MASK_28) as i32;
    let s3 = ((handle_id.tag as u32)
        | ((handle_id.id >> 28) << 16)
        | ((handle_id.generation >> 28) << 20)
        | ((handle_id.account_partition_epoch >> 28) << 24)) as i32;
    unsafe {
        let obj = vm.heap.ptr_to_raw(ptr) as *mut ObjectCell;
        (*obj).header = CellHeader::new(
            CellKind::Object,
            FLAG_FROZEN | FLAG_IMMUTABLE_PROTO,
            4,
            brand.shape_id,
        );
        (*obj).overflow = HeapPtr32::NULL;
        (*obj).proto = HeapPtr32::NULL;
        let slots = object_inline_slots_mut(vm.heap.cage_base(), ptr);
        slots[0] = SmallValue::from_smi(s0).expect("28-bit smi");
        slots[1] = SmallValue::from_smi(s1).expect("28-bit smi");
        slots[2] = SmallValue::from_smi(s2).expect("28-bit smi");
        slots[3] = SmallValue::from_smi(s3).expect("28-bit smi");
    }
    Ok(Value::from_object(ptr))
}

/// Authenticate and extract an [`OpaqueHandleId`] from a JS `Value`. Rejects plain objects,
/// `Proxy` wrappers, primitives, and mismatched tags.
pub fn read_opaque_handle_js(
    vm: &Vm,
    brand: OpaqueHandleBrand,
    val: Value,
    expected_tag: Option<u16>,
) -> Result<OpaqueHandleId, HandleError> {
    if vm.heap.is_poisoned() || !val.is_object() {
        return Err(HandleError::InvalidHandle);
    }
    let Some(ptr) = val.as_ptr().filter(|p| !p.is_null()) else {
        return Err(HandleError::InvalidHandle);
    };
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object)
        || hdr.extra != brand.shape_id
        || hdr.aux() < 4
        || (hdr.flags() & FLAG_FROZEN) == 0
    {
        return Err(HandleError::InvalidHandle);
    }
    let slots = unsafe {
        core::slice::from_raw_parts(
            raw.add(core::mem::size_of::<ObjectCell>()) as *const SmallValue,
            4,
        )
    };
    let s0 = slots[0].as_smi().ok_or(HandleError::InvalidHandle)? as u32;
    let s1 = slots[1].as_smi().ok_or(HandleError::InvalidHandle)? as u32;
    let s2 = slots[2].as_smi().ok_or(HandleError::InvalidHandle)? as u32;
    let s3 = slots[3].as_smi().ok_or(HandleError::InvalidHandle)? as u32;

    let tag = (s3 & 0xFFFF) as u16;
    let id = (s0 & MASK_28) | (((s3 >> 16) & 0xF) << 28);
    let generation = (s1 & MASK_28) | (((s3 >> 20) & 0xF) << 28);
    let epoch = (s2 & MASK_28) | (((s3 >> 24) & 0xF) << 28);

    if let Some(want) = expected_tag
        && tag != want
    {
        return Err(HandleError::WrongTag {
            expected: want,
            actual: tag,
        });
    }
    Ok(OpaqueHandleId {
        id,
        generation,
        tag,
        account_partition_epoch: epoch,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn handle_table_snapshot_preserves_live_and_vacant_generation_fences() {
        let mut tbl: HandleTable<String> = HandleTable::new(3);
        let h0 = tbl.insert(7, "alpha".into());
        let h1 = tbl.insert(7, "beta".into());
        assert!(tbl.close(h0, None).is_ok());

        let snap = tbl.snapshot();
        assert_eq!(snap.partition_epoch, 3);
        assert_eq!(snap.entries.len(), 2);
        assert!(snap.entries[0].value.is_none());
        assert_eq!(snap.entries[0].generation, h0.generation + 1);

        let mut restored = HandleTable::from_snapshot(snap).unwrap();
        assert_eq!(restored.partition_epoch(), 3);
        assert_eq!(restored.live_count(), 1);
        assert_eq!(restored.get(h1, Some(7)).map(String::as_str), Ok("beta"));
        assert_eq!(restored.get(h0, Some(7)), Err(HandleError::StaleGeneration));

        // Re-inserting reuses slot 0 with bumped generation — old `h0` MUST remain stale!
        let h2 = restored.insert(7, "gamma".into());
        assert_eq!(h2.id, 0);
        assert_ne!(h2.generation, h0.generation);
        assert_eq!(restored.get(h0, Some(7)), Err(HandleError::StaleGeneration));
        assert_eq!(restored.get(h2, Some(7)).map(String::as_str), Ok("gamma"));
    }
}
