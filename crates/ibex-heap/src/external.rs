//! External >16 KiB backing storage (`Owned` mutable `Box<[u8]>` vs `Shared` read-only `Arc<[u8]>`).
//!
//! @ref LLP 0007.001#12-design-fail-closed-ept_kind_buffer_ro--strict-read-only-buffers — shared read-only external buffers

use crate::ept::{EPT_INDEX_MASK, EPT_KIND_BUFFER_RO};
use crate::gc::{Heap, OutOfMemory, RootVisitor};
use core::ops::Deref;
use std::sync::Arc;

/// Backing storage for an external heap payload.
///
/// `Owned` payloads are mutable (`EPT_KIND_BUFFER` / `STRING` / `BIGINT`).
/// `Shared` payloads wrap a host-shared `Arc<[u8]>` registered strictly under `EPT_KIND_BUFFER_RO`
/// so mutation through any EPT write path is structurally impossible.
#[derive(Clone, Debug)]
pub enum ExternalBacking {
    Owned(Box<[u8]>),
    Shared(Arc<[u8]>),
}

impl Deref for ExternalBacking {
    type Target = [u8];

    #[inline(always)]
    fn deref(&self) -> &[u8] {
        match self {
            Self::Owned(b) => b,
            Self::Shared(a) => a,
        }
    }
}

impl From<Box<[u8]>> for ExternalBacking {
    #[inline(always)]
    fn from(b: Box<[u8]>) -> Self {
        Self::Owned(b)
    }
}

impl From<Arc<[u8]>> for ExternalBacking {
    #[inline(always)]
    fn from(a: Arc<[u8]>) -> Self {
        Self::Shared(a)
    }
}

impl ExternalBacking {
    #[inline(always)]
    pub fn empty() -> Self {
        Self::Owned(Box::new([]))
    }

    #[inline(always)]
    pub fn is_shared(&self) -> bool {
        matches!(self, Self::Shared(_))
    }

    #[inline(always)]
    pub fn as_shared_arc(&self) -> Option<&Arc<[u8]>> {
        match self {
            Self::Shared(a) => Some(a),
            Self::Owned(_) => None,
        }
    }

    /// Raw pointer for `EptEntry.ptr`. Callers MUST pair `Shared` exclusively with `EPT_KIND_BUFFER_RO`.
    #[inline(always)]
    pub(crate) fn as_ept_ptr(&mut self) -> *mut u8 {
        match self {
            Self::Owned(b) => b.as_mut_ptr(),
            Self::Shared(a) => a.as_ptr() as *mut u8,
        }
    }

    #[inline(always)]
    pub fn as_mut_ptr_checked(&mut self) -> Option<*mut u8> {
        match self {
            Self::Owned(b) => Some(b.as_mut_ptr()),
            Self::Shared(_) => None,
        }
    }

    #[inline(always)]
    pub fn into_owned_box(self) -> Option<Box<[u8]>> {
        match self {
            Self::Owned(b) => Some(b),
            Self::Shared(_) => None,
        }
    }
}

/// External >16 KiB allocation (strings, ArrayBuffers, large tables, or zero-copy shared bytes).
pub struct ExternalPayload {
    pub data: ExternalBacking,
    pub used_len: usize,
    pub marked: bool,
    pub live: bool,
}

impl ExternalPayload {
    #[inline]
    pub fn owned(data: Box<[u8]>) -> Self {
        let used_len = data.len();
        Self {
            data: ExternalBacking::Owned(data),
            used_len,
            marked: false,
            live: true,
        }
    }

    #[inline]
    pub fn shared(data: Arc<[u8]>) -> Self {
        let used_len = data.len();
        Self {
            data: ExternalBacking::Shared(data),
            used_len,
            marked: false,
            live: true,
        }
    }

    #[inline]
    pub fn empty() -> Self {
        Self {
            data: ExternalBacking::empty(),
            used_len: 0,
            marked: false,
            live: false,
        }
    }
}

impl Heap {
    /// Allocate an owned external >16 KiB payload tracked against the realm cap,
    /// triggering a major GC to sweep dead external buffers before failing with OOM
    /// or letting dead large buffers inflate RSS past 24 MiB.
    pub fn alloc_external_gc(
        &mut self,
        data: Box<[u8]>,
        kind: u32,
        roots: &mut dyn RootVisitor,
    ) -> Result<(u32, u32), OutOfMemory> {
        if self.is_poisoned() {
            return Err(OutOfMemory);
        }
        let high_water = self.external_gc_bytes.min(self.max_heap_bytes / 2);
        if self.charged_bytes().saturating_add(data.len()) > self.max_heap_bytes
            || (self.external_bytes > 0
                && self.external_bytes.saturating_add(data.len()) > high_water)
            || (self.external_free.is_empty() && self.externals.len() >= self.external_gc_threshold)
        {
            self.collect_major(roots)?;
        }
        match self.alloc_external(data, kind) {
            Ok(v) => Ok(v),
            Err(OutOfMemory) => {
                self.latch_oom();
                Err(OutOfMemory)
            }
        }
    }

    /// Allocate an owned external payload tracked against the realm cap and register its EPT slot.
    pub fn alloc_external(
        &mut self,
        mut data: Box<[u8]>,
        kind: u32,
    ) -> Result<(u32, u32), OutOfMemory> {
        if self.is_poisoned() || self.charged_bytes().saturating_add(data.len()) > self.max_heap_bytes
        {
            return Err(OutOfMemory);
        }
        let len = data.len();
        let ptr = data.as_mut_ptr();
        self.external_bytes += len;
        let payload = ExternalPayload::owned(data);
        let id = if let Some(id) = self.external_free.pop() {
            self.externals[id as usize] = payload;
            id
        } else {
            let id = self.externals.len() as u32;
            if id > EPT_INDEX_MASK {
                self.external_bytes = self.external_bytes.saturating_sub(len);
                return Err(OutOfMemory);
            }
            self.externals.push(payload);
            id
        };
        let handle = self.ept.set_gc_entry(id, ptr, len, kind);
        Ok((id, handle))
    }

    /// Attach a host-shared read-only `Arc<[u8]>` in O(1) zero-copy under `EPT_KIND_BUFFER_RO`.
    ///
    /// Charged to `shared_external_bytes` (bounded by `max_heap_bytes` for `T2` without tripping
    /// the 4 MiB owned `external_gc_bytes` major-GC threshold).
    ///
    /// @ref LLP 0007.001#12-design-fail-closed-ept_kind_buffer_ro--strict-read-only-buffers — O(1) shared attachment
    pub fn alloc_external_shared_gc(
        &mut self,
        data: Arc<[u8]>,
        roots: &mut dyn RootVisitor,
    ) -> Result<(u32, u32), OutOfMemory> {
        if self.is_poisoned() {
            return Err(OutOfMemory);
        }
        if self.charged_bytes().saturating_add(data.len()) > self.max_heap_bytes
            || (self.external_free.is_empty() && self.externals.len() >= self.external_gc_threshold)
        {
            self.collect_major(roots)?;
        }
        match self.alloc_external_shared(data) {
            Ok(v) => Ok(v),
            Err(OutOfMemory) => {
                self.latch_oom();
                Err(OutOfMemory)
            }
        }
    }

    /// Attach a host-shared read-only `Arc<[u8]>` without triggering GC.
    pub fn alloc_external_shared(&mut self, data: Arc<[u8]>) -> Result<(u32, u32), OutOfMemory> {
        if self.is_poisoned() || self.charged_bytes().saturating_add(data.len()) > self.max_heap_bytes
        {
            return Err(OutOfMemory);
        }
        let len = data.len();
        let ptr = data.as_ptr() as *mut u8;
        self.shared_external_bytes += len;
        let payload = ExternalPayload::shared(data);
        let id = if let Some(id) = self.external_free.pop() {
            self.externals[id as usize] = payload;
            id
        } else {
            let id = self.externals.len() as u32;
            if id > EPT_INDEX_MASK {
                self.shared_external_bytes = self.shared_external_bytes.saturating_sub(len);
                return Err(OutOfMemory);
            }
            self.externals.push(payload);
            id
        };
        let handle = self.ept.set_gc_entry(id, ptr, len, EPT_KIND_BUFFER_RO);
        Ok((id, handle))
    }

    #[inline]
    pub fn set_external_used(&mut self, id: u32, used_len: usize) {
        if let Some(ext) = self.externals.get_mut(id as usize)
            && ext.live
            && used_len <= ext.data.len()
        {
            ext.used_len = used_len;
        }
    }

    #[inline]
    pub fn try_append_external_tail(
        &mut self,
        id: u32,
        expected_used: usize,
        add_bytes: usize,
    ) -> Option<*mut u8> {
        self.try_append_external_tail_parts(id, expected_used, add_bytes)
            .map(|(_, tail)| tail)
    }

    /// Return `(base_ptr, tail_dst)` derived from a single mutable borrow of `externals[id]`
    /// so self-concatenation (`s + s`, `s + s.slice(...)`) can copy using one raw-pointer provenance.
    #[inline]
    pub fn try_append_external_tail_parts(
        &mut self,
        id: u32,
        expected_used: usize,
        add_bytes: usize,
    ) -> Option<(*mut u8, *mut u8)> {
        let ext = self.externals.get_mut(id as usize)?;
        let new_used = expected_used.checked_add(add_bytes)?;
        if ext.live && ext.used_len == expected_used && new_used <= ext.data.len() {
            let base = ext.data.as_mut_ptr_checked()?;
            ext.used_len = new_used;
            return Some((base, unsafe { base.add(expected_used) }));
        }
        None
    }

    pub fn external_slice(&self, id: u32) -> Option<&[u8]> {
        self.externals
            .get(id as usize)
            .filter(|e| e.live)
            .map(|e| &*e.data)
    }

    /// Return the underlying `Arc<[u8]>` if slot `id` is a live `Shared` read-only payload.
    #[inline]
    pub fn external_shared_arc(&self, id: u32) -> Option<&Arc<[u8]>> {
        self.externals
            .get(id as usize)
            .filter(|e| e.live)
            .and_then(|e| e.data.as_shared_arc())
    }

    /// Deterministically release an owned or shared external payload (e.g. on `ArrayBuffer` detach).
    ///
    /// Safe to invoke even when `oom_latched` is set so scoped host buffers (`DetachedBufferScope`)
    /// unconditionally drop `Arc<[u8]>` references and invalidate their EPT slots on OOM.
    pub fn release_external(&mut self, id: u32) {
        let Some(ext) = self.externals.get_mut(id as usize).filter(|e| e.live) else {
            return;
        };
        let len = ext.data.len();
        if ext.data.is_shared() {
            self.shared_external_bytes = self.shared_external_bytes.saturating_sub(len);
        } else {
            self.external_bytes = self.external_bytes.saturating_sub(len);
        }
        ext.live = false;
        ext.marked = false;
        ext.used_len = 0;
        ext.data = ExternalBacking::empty();
        self.ept.clear_gc_entry(id);
        self.external_free.push(id);
    }

    /// Deterministically take ownership of an `Owned` external payload without copying
    /// (e.g. `FrameBuffer::publish`, `SharedBytes::take_from_js_bytes`).
    ///
    /// Returns `None` without releasing if slot `id` is not live or is `Shared`.
    pub fn take_external(&mut self, id: u32) -> Option<Box<[u8]>> {
        let ext = self.externals.get_mut(id as usize).filter(|e| e.live)?;
        if ext.data.is_shared() {
            return None;
        }
        self.external_bytes = self.external_bytes.saturating_sub(ext.data.len());
        ext.live = false;
        ext.marked = false;
        ext.used_len = 0;
        self.ept.clear_gc_entry(id);
        self.external_free.push(id);
        core::mem::replace(&mut ext.data, ExternalBacking::empty()).into_owned_box()
    }
}
