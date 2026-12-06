//! Stateful JS -> `TypedSlab` publisher (`SlabPublishCache`) with GC-safe `row_rev` identity skip
//! and full ordinary ECMAScript `[[Get]]` fallback (getters, `Proxy` traps, safe-integer bounds).
//!
//! @ref LLP 0007#22-typedslab--immutable-8-byte-aligned-record-table--utf-8-string-pool--row-revisions — O(changed) row_rev skip & ordinary [[Get]] fallback

use crate::slab::{
    JS_MAX_SAFE_INT, JS_MIN_SAFE_INT, PublishOutcome, RegisteredSlabShape, RowIdentityMode,
    SlabError, SlabFieldKind, StringOffsetMode, TypedSlab, TypedSlabBuilder, fnv1a_64,
};
use crate::views::as_str_cow;
use ibex_heap::{CellHeader, CellKind, FLAG_FROZEN};
use ibex_value::{HeapPtr32, Value};
use ibex_vm::object::{array_get, array_len, get_prop_result, read_own_slot};
use ibex_vm::{HostRoot, Vm};
use std::collections::HashMap;

/// Stateful per-list publisher that turns a JS row array into a [`TypedSlab`] while automatically
/// skipping unchanged rows by GC-safe object identity (`row_rev` preserved, zero JS field reads).
pub struct SlabPublishCache {
    prev_slab: Option<TypedSlab>,
    prev_roots: Vec<HostRoot>,
    turn_id: u32,
    next_slab_id: u64,
    next_rev: u64,
}

impl SlabPublishCache {
    pub fn new(turn_id: u32) -> Self {
        Self {
            prev_slab: None,
            prev_roots: Vec::new(),
            turn_id,
            next_slab_id: 1,
            next_rev: 1,
        }
    }

    /// Release all pinned `HostRoot`s on `vm`. Call when retiring the publisher/session.
    pub fn clear(&mut self, vm: &mut Vm) {
        for root in self.prev_roots.drain(..) {
            let _ = vm.unpin_host_root(root);
        }
        self.prev_slab = None;
    }

    #[inline]
    pub fn prev_slab(&self) -> Option<&TypedSlab> {
        self.prev_slab.as_ref()
    }

    #[inline]
    fn rebuild_ptr_map(&self, vm: &Vm) -> HashMap<u32, usize> {
        let mut map = HashMap::with_capacity(self.prev_roots.len());
        for (idx, root) in self.prev_roots.iter().enumerate() {
            if let Some(val) = vm.read_host_root(root)
                && let Some(ptr) = val.as_ptr()
                && !ptr.is_null()
            {
                map.entry(ptr.raw()).or_insert(idx);
            }
        }
        map
    }

    /// Encode a JS array (or array-like / `Proxy`) of row objects into a [`TypedSlab`].
    ///
    /// - Fast path 1: unchanged JS row objects (matching `identity_mode`) are copied directly from
    ///   `prev_slab` with their `row_rev` preserved and zero JS property accesses.
    /// - Fast path 2: changed plain objects matching `reg.record.shape_id` read inline slots directly.
    /// - Fallback path (`exact3` LLP 1208): any non-matching object (`Proxy`, getter, prototype
    ///   property, different key order) uses ordinary ECMAScript `[[Get]]` (`get_prop_result`),
    ///   propagating JS exceptions and checking JS safe-integer bounds.
    #[allow(clippy::too_many_arguments)]
    pub fn publish_js_array(
        &mut self,
        vm: &mut Vm,
        reg: &RegisteredSlabShape,
        arr_val: Value,
        key_field_idx: Option<usize>,
        mode: StringOffsetMode,
        identity_mode: RowIdentityMode,
        max_bytes: usize,
    ) -> Result<PublishOutcome, SlabError> {
        if vm.heap.is_poisoned() {
            return Err(SlabError::OutOfMemory);
        }
        if !arr_val.is_object() {
            return Err(SlabError::TypeMismatch {
                path: "rows".into(),
                expected: "array or array-like object",
            });
        }
        let r_arr = vm.push_root(arr_val);
        let result = self.publish_js_array_rooted(
            vm,
            reg,
            r_arr,
            key_field_idx,
            mode,
            identity_mode,
            max_bytes,
        );
        vm.pop_roots(r_arr);
        result
    }

    #[allow(clippy::too_many_arguments)]
    fn publish_js_array_rooted(
        &mut self,
        vm: &mut Vm,
        reg: &RegisteredSlabShape,
        r_arr: usize,
        key_field_idx: Option<usize>,
        mode: StringOffsetMode,
        identity_mode: RowIdentityMode,
        max_bytes: usize,
    ) -> Result<PublishOutcome, SlabError> {
        let arr_val = vm.root_at(r_arr);
        let is_fast_array = is_plain_array(vm, arr_val);
        let len = if is_fast_array {
            array_len(vm, arr_val.as_ptr().unwrap())
        } else {
            let len_v = get_prop_result(vm, arr_val, vm.wk.length, None)
                .map_err(|exc| SlabError::JsException(format_js_exc(vm, exc)))?;
            let Some(n) = len_v.as_f64() else {
                return Err(SlabError::TypeMismatch {
                    path: "rows.length".into(),
                    expected: "non-negative safe integer",
                });
            };
            if !n.is_finite() || n < 0.0 || n.fract() != 0.0 || n > (JS_MAX_SAFE_INT as f64) {
                return Err(SlabError::SafeIntegerRange {
                    path: "rows.length".into(),
                });
            }
            n as usize
        };

        let can_reuse_prev = self.prev_slab.as_ref().is_some_and(|p| {
            p.schema_id() == reg.schema.schema_id
                && p.row_stride() == reg.schema.row_stride as usize
                && p.string_offset_mode() == mode
        });
        // Lazily build pointer map only if a reusable row doesn't match the same index `i`.
        let mut ptr_map: Option<HashMap<u32, usize>> = None;
        let mut gc_epoch = vm.heap.minor_gcs + vm.heap.major_gcs;
        let mut kept_old = vec![false; self.prev_roots.len()];

        // Enforce `max_bytes` BEFORE any capacity preallocation so a sparse `new Array(0xffffffff)`
        // or huge `{ length: 1e9 }` cannot trigger host OOM abort or `usize` overflow.
        let per_row_bytes =
            crate::SLAB_DIR_ENTRY_BYTES.saturating_add(reg.schema.row_stride as usize);
        let min_bytes = len
            .checked_mul(per_row_bytes)
            .and_then(|n| n.checked_add(crate::SLAB_HEADER_BYTES))
            .unwrap_or(usize::MAX);
        if min_bytes > max_bytes {
            return Err(SlabError::BudgetExceeded {
                bytes: min_bytes,
                limit: max_bytes,
            });
        }

        let slab_id = self.next_slab_id;
        self.next_slab_id = self.next_slab_id.wrapping_add(1);
        let pool_cap = self
            .prev_slab
            .as_ref()
            .map_or_else(
                || len.saturating_mul(32),
                |p| p.string_pool_bytes().len().saturating_add(256),
            )
            .min(max_bytes.saturating_sub(min_bytes));
        let mut builder =
            TypedSlabBuilder::with_pool_cap(&reg.schema, slab_id, len, pool_cap, mode, max_bytes);
        let mut unchanged_rows = 0usize;
        let mut changed_rows = 0usize;
        let mut changed_indices = Vec::new();
        // Either reuse an old root index (`Err(old_idx)`) or hold a newly pinned root (`Ok(root)`).
        enum RootSlot {
            Reused(usize),
            New(HostRoot),
        }
        let mut new_row_roots: Vec<RootSlot> = Vec::with_capacity(len);

        let res: Result<(), SlabError> = (|| {
            for i in 0..len {
                let arr_live = vm.root_at(r_arr);
                let row_val = if is_fast_array {
                    array_get(vm, arr_live.as_ptr().unwrap(), i)
                } else {
                    let key_atom = vm.try_intern_atom(&i.to_string())?;
                    get_prop_result(vm, arr_live, key_atom, None)
                        .map_err(|exc| SlabError::JsException(format_js_exc(vm, exc)))?
                };
                if !row_val.is_object() {
                    return Err(SlabError::TypeMismatch {
                        path: format!("rows[{i}]"),
                        expected: "object",
                    });
                }

                // Refresh cached pointer map if a fallback [[Get]] triggered GC.
                let cur_epoch = vm.heap.minor_gcs + vm.heap.major_gcs;
                if can_reuse_prev && cur_epoch != gc_epoch {
                    ptr_map = None;
                    gc_epoch = cur_epoch;
                }

                let row_ptr = row_val.as_ptr().unwrap_or(HeapPtr32::NULL);
                let reusable = can_reuse_prev
                    && !row_ptr.is_null()
                    && is_identity_reusable(vm, row_ptr, identity_mode);
                if reusable && let Some(prev_slab) = self.prev_slab.as_ref() {
                    // O(1) same-index fast check (avoids HashMap build + HostRoot churn on edits/appends).
                    let same_idx_hit = self
                        .prev_roots
                        .get(i)
                        .and_then(|r| vm.read_host_root(r))
                        .and_then(|v| v.as_ptr())
                        .is_some_and(|p| p == row_ptr);
                    let prev_idx_opt = if same_idx_hit {
                        Some(i)
                    } else {
                        let map = ptr_map.get_or_insert_with(|| self.rebuild_ptr_map(vm));
                        map.get(&row_ptr.raw()).copied()
                    };
                    if let Some(prev_idx) = prev_idx_opt {
                        builder.push_unchanged_from(prev_slab, prev_idx)?;
                        unchanged_rows += 1;
                        if !kept_old[prev_idx] {
                            kept_old[prev_idx] = true;
                            new_row_roots.push(RootSlot::Reused(prev_idx));
                        } else {
                            new_row_roots.push(RootSlot::New(vm.pin_host_root(row_val, self.turn_id)));
                        }
                        continue;
                    }
                }

                let rev = self.next_rev;
                self.next_rev = self.next_rev.wrapping_add(1);
                let r_row = vm.push_root(row_val);
                let row_res = encode_single_js_row(
                    vm,
                    reg,
                    r_row,
                    i,
                    key_field_idx,
                    rev,
                    &mut builder,
                );
                let row_live = vm.root_at(r_row);
                vm.pop_roots(r_row);
                row_res?;

                changed_rows += 1;
                changed_indices.push(i as u32);
                new_row_roots.push(RootSlot::New(vm.pin_host_root(row_live, self.turn_id)));
            }
            Ok(())
        })();

        if let Err(e) = res {
            for slot in new_row_roots {
                if let RootSlot::New(r) = slot {
                    let _ = vm.unpin_host_root(r);
                }
            }
            return Err(e);
        }

        let slab = match builder.finish() {
            Ok(s) => s,
            Err(e) => {
                for slot in new_row_roots {
                    if let RootSlot::New(r) = slot {
                        let _ = vm.unpin_host_root(r);
                    }
                }
                return Err(e);
            }
        };

        let mut old_slots: Vec<Option<HostRoot>> =
            self.prev_roots.drain(..).map(Some).collect();
        let mut final_roots = Vec::with_capacity(new_row_roots.len());
        for slot in new_row_roots {
            match slot {
                RootSlot::Reused(idx) => {
                    final_roots.push(old_slots[idx].take().expect("reused root once"));
                }
                RootSlot::New(r) => final_roots.push(r),
            }
        }
        for leftover in old_slots.into_iter().flatten() {
            let _ = vm.unpin_host_root(leftover);
        }
        self.prev_roots = final_roots;
        self.prev_slab = Some(slab.clone());

        Ok(PublishOutcome {
            slab,
            unchanged_rows,
            changed_rows,
            changed_indices,
        })
    }
}

#[inline]
fn is_plain_array(vm: &Vm, val: Value) -> bool {
    let Some(ptr) = val.as_ptr() else {
        return false;
    };
    if ptr.is_null() {
        return false;
    }
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    hdr.kind() == Some(CellKind::Array)
}

#[inline]
fn is_identity_reusable(vm: &Vm, ptr: HeapPtr32, mode: RowIdentityMode) -> bool {
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) {
        return false;
    }
    match mode {
        RowIdentityMode::FrozenOnly => (hdr.flags() & FLAG_FROZEN) != 0,
        RowIdentityMode::ImmutableByContract => true,
    }
}

#[inline]
fn is_fast_shape_match(vm: &Vm, row_val: Value, shape_id: u32) -> Option<HeapPtr32> {
    let ptr = row_val.as_ptr()?;
    if ptr.is_null() {
        return None;
    }
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() == Some(CellKind::Object)
        && hdr.extra == shape_id
        && !vm.shapes.has_accessor(hdr.extra)
    {
        Some(ptr)
    } else {
        None
    }
}

pub(crate) fn format_js_exc(vm: &Vm, exc: Value) -> String {
    if let Some(s) = as_str_cow(vm, exc) {
        return s.into_owned();
    }
    if let Some(n) = exc.as_f64() {
        return n.to_string();
    }
    if let Some(b) = exc.as_bool() {
        return b.to_string();
    }
    "exception".to_owned()
}

fn encode_single_js_row(
    vm: &mut Vm,
    reg: &RegisteredSlabShape,
    r_row: usize,
    row_index: usize,
    key_field_idx: Option<usize>,
    row_rev: u64,
    builder: &mut TypedSlabBuilder<'_>,
) -> Result<(), SlabError> {
    let row_val = vm.root_at(r_row);
    let fast_ptr = is_fast_shape_match(vm, row_val, reg.record.shape_id);
    let mut key_hash = row_index as u64;

    builder.begin_row(0, row_rev, 0)?;

    for (i, ((atom, slot, _, _), field)) in reg
        .record
        .fields
        .iter()
        .zip(reg.schema.fields.iter())
        .enumerate()
    {
        let fv = if let Some(ptr) = fast_ptr {
            // Fast path: plain ObjectCell with registered data-only shape -> direct inline/overflow slot read.
            read_own_slot(vm, ptr, *slot)
        } else {
            // Ordinary ECMAScript [[Get]] fallback (invokes getters, Proxy traps, prototype lookup).
            let live_row = vm.root_at(r_row);
            get_prop_result(vm, live_row, *atom, None)
                .map_err(|exc| SlabError::JsException(format_js_exc(vm, exc)))?
        };

        if fv.is_null() || fv.is_undefined() || fv.is_empty() {
            if field.nullable {
                builder.set_null(i)?;
                continue;
            }
            return Err(SlabError::TypeMismatch {
                path: format!("rows[{row_index}].{}", field.name),
                expected: "non-null field",
            });
        }

        match field.kind {
            SlabFieldKind::F64 => {
                let Some(n) = fv.as_f64() else {
                    return Err(SlabError::TypeMismatch {
                        path: format!("rows[{row_index}].{}", field.name),
                        expected: "number",
                    });
                };
                if !n.is_finite() {
                    return Err(SlabError::TypeMismatch {
                        path: format!("rows[{row_index}].{}", field.name),
                        expected: "finite number",
                    });
                }
                if key_field_idx == Some(i) {
                    key_hash = n.to_bits();
                }
                builder.set_f64(i, n)?;
            }
            SlabFieldKind::I64 => {
                let Some(n) = fv.as_f64() else {
                    return Err(SlabError::TypeMismatch {
                        path: format!("rows[{row_index}].{}", field.name),
                        expected: "safe integer",
                    });
                };
                if !n.is_finite()
                    || n.fract() != 0.0
                    || n < (JS_MIN_SAFE_INT as f64)
                    || n > (JS_MAX_SAFE_INT as f64)
                {
                    return Err(SlabError::SafeIntegerRange {
                        path: format!("rows[{row_index}].{}", field.name),
                    });
                }
                let iv = n as i64;
                if key_field_idx == Some(i) {
                    key_hash = iv as u64;
                }
                builder.set_i64(i, iv)?;
            }
            SlabFieldKind::U32 => {
                let Some(n) = fv.as_f64() else {
                    return Err(SlabError::TypeMismatch {
                        path: format!("rows[{row_index}].{}", field.name),
                        expected: "u32",
                    });
                };
                if !n.is_finite() || n.fract() != 0.0 || n < 0.0 || n > (u32::MAX as f64) {
                    return Err(SlabError::SafeIntegerRange {
                        path: format!("rows[{row_index}].{}", field.name),
                    });
                }
                let uv = n as u32;
                if key_field_idx == Some(i) {
                    key_hash = uv as u64;
                }
                builder.set_u32(i, uv)?;
            }
            SlabFieldKind::Bool => {
                let Some(b) = fv.as_bool() else {
                    return Err(SlabError::TypeMismatch {
                        path: format!("rows[{row_index}].{}", field.name),
                        expected: "boolean",
                    });
                };
                if key_field_idx == Some(i) {
                    key_hash = if b { 1 } else { 0 };
                }
                builder.set_bool(i, b)?;
            }
            SlabFieldKind::Str => {
                let Some(s) = as_str_cow(vm, fv) else {
                    return Err(SlabError::TypeMismatch {
                        path: format!("rows[{row_index}].{}", field.name),
                        expected: "string",
                    });
                };
                if key_field_idx == Some(i) {
                    key_hash = fnv1a_64(s.as_bytes());
                }
                builder.set_str(i, s.as_ref())?;
            }
        }
    }

    builder.set_active_key_hash(key_hash);
    builder.finish_row()?;
    Ok(())
}
