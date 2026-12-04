//! Zero-alloc 60/120 Hz ping-pong numeric & command arenas (`FrameBufferPool`, `FrameWriter`,
//! `PublishedFrame`) and bounded SPSC streaming ring buffer (`RingSlab`).
//!
//! Ownership rule:
//! 1. Producer acquires a writable JS `TypedArray` backed by a recycled `Box<[u8]>` (`FLAG_EXTERNAL`).
//! 2. JS writes flat numeric/command data directly into the `TypedArray` (hitting `ibex3`'s inline C
//!    `GET_BY_VAL`/`PUT_BY_VAL` fast paths with zero allocations).
//! 3. Producer calls `publish(vm, writer, used_elems)`: `ibex-vm` deterministically detaches the JS
//!    `ArrayBuffer` (`byteLength === 0`, matching Web `postMessage` transfer) and hands the exact
//!    `Box<[u8]>` with zero copies to an immutable, `Send + Sync` [`PublishedFrame`].
//! 4. When all clones of [`PublishedFrame`] drop, its backing `Box<[u8]>` returns automatically to
//!    [`FrameBufferPool`] for reuse on the next frame (zero `malloc`/`mmap` churn at 120 Hz).
//!
//! @ref LLP 0007#23-framebuffer--ringslab--single-writer-ping-pong-numeric--command-arena — ping-pong FrameBuffer & RingSlab

use crate::slab::SlabError;
use ibex_heap::TypedArrayKind;
use ibex_value::Value;
use ibex_vm::typed_array::{
    alloc_array_buffer_from_box, alloc_typed_array_view, typed_array_elem_size,
};
use ibex_vm::{HostRoot, Vm};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

struct PoolInner {
    free: Mutex<Vec<Box<[u8]>>>,
    max_pooled: usize,
    allocations: AtomicU64,
    recycles: AtomicU64,
}

impl PoolInner {
    fn acquire_box(&self, byte_len: usize) -> Box<[u8]> {
        // Reserve at least 16 bytes so system allocators return 8/16-byte aligned memory.
        let alloc_len = byte_len.max(16);
        if let Ok(mut guard) = self.free.lock()
            && let Some(pos) = guard.iter().position(|b| b.len() == alloc_len)
        {
            self.recycles.fetch_add(1, Ordering::Relaxed);
            return guard.swap_remove(pos);
        }
        self.allocations.fetch_add(1, Ordering::Relaxed);
        vec![0u8; alloc_len].into_boxed_slice()
    }

    fn return_box(&self, buf: Box<[u8]>) {
        if buf.is_empty() {
            return;
        }
        if let Ok(mut guard) = self.free.lock()
            && guard.len() < self.max_pooled
        {
            guard.push(buf);
        }
    }
}

/// Reusable native backing-store pool for zero-allocation 60/120 Hz JS -> Rust/GPU/Swift/Kotlin frames.
#[derive(Clone)]
pub struct FrameBufferPool {
    inner: Arc<PoolInner>,
    turn_id: u32,
}

impl FrameBufferPool {
    pub fn new(turn_id: u32, max_pooled: usize) -> Self {
        Self {
            inner: Arc::new(PoolInner {
                free: Mutex::new(Vec::with_capacity(max_pooled)),
                max_pooled: max_pooled.max(1),
                allocations: AtomicU64::new(0),
                recycles: AtomicU64::new(0),
            }),
            turn_id,
        }
    }

    /// Total number of OS allocations performed by this pool (steady-state 120 Hz should stay flat).
    #[inline]
    pub fn allocation_count(&self) -> u64 {
        self.inner.allocations.load(Ordering::Relaxed)
    }

    /// Total number of buffer acquisitions satisfied from the recycled pool without allocating.
    #[inline]
    pub fn recycle_count(&self) -> u64 {
        self.inner.recycles.load(Ordering::Relaxed)
    }

    /// Number of buffers currently sitting idle in the pool.
    pub fn idle_count(&self) -> usize {
        self.inner.free.lock().map_or(0, |g| g.len())
    }

    /// Acquire a writable `TypedArray` view backed by a recycled `Box<[u8]>`, optionally zero-filling it.
    pub fn acquire_writer(
        &self,
        vm: &mut Vm,
        kind: TypedArrayKind,
        elem_capacity: usize,
        zero_fill: bool,
    ) -> Result<FrameWriter, SlabError> {
        let elem_size = typed_array_elem_size(kind);
        let byte_len = elem_capacity
            .checked_mul(elem_size)
            .ok_or(SlabError::InvalidSlab("frame buffer byte length overflow"))?;
        let mut backing = self.inner.acquire_box(byte_len);
        if zero_fill {
            backing[..byte_len].fill(0);
        }
        let ab_ptr = match alloc_array_buffer_from_box(vm, backing) {
            Ok(p) => p,
            Err(_) => return Err(SlabError::OutOfMemory),
        };
        let ab_root = vm.pin_host_root(Value::from_object(ab_ptr), self.turn_id);
        let ta_ptr = match alloc_typed_array_view(vm, kind, ab_ptr, 0, elem_capacity) {
            Ok(p) => p,
            Err(_) => {
                if let Some(ab_v) = vm.read_host_root(&ab_root)
                    && let Ok(buf) = vm.take_detached_array_buffer(ab_v)
                {
                    self.inner.return_box(buf);
                }
                let _ = vm.unpin_host_root(ab_root);
                return Err(SlabError::OutOfMemory);
            }
        };
        let ta_root = vm.pin_host_root(Value::from_object(ta_ptr), self.turn_id);
        Ok(FrameWriter {
            pool: self.inner.clone(),
            ab_root,
            ta_root,
            kind,
            elem_capacity,
        })
    }

    /// Deterministically detach `writer`'s JS `ArrayBuffer` (`byteLength === 0`) and publish its
    /// first `used_elems` elements as an immutable, `Send + Sync`, zero-copy [`PublishedFrame`].
    pub fn publish(
        &self,
        vm: &mut Vm,
        writer: FrameWriter,
        used_elems: usize,
    ) -> Result<PublishedFrame, SlabError> {
        if used_elems > writer.elem_capacity {
            writer.abort(vm);
            return Err(SlabError::InvalidSlab("used_elems exceeds elem_capacity"));
        }
        let ab_val = vm
            .read_host_root(&writer.ab_root)
            .ok_or(SlabError::InvalidSlab("frame writer ArrayBuffer root missing"))?;
        let ta_val = vm.read_host_root(&writer.ta_root);
        let taken = vm
            .take_detached_array_buffer_with_hint(ab_val, ta_val)
            .map_err(|_| SlabError::OutOfMemory)?;
        let _ = vm.unpin_host_root(writer.ab_root);
        let _ = vm.unpin_host_root(writer.ta_root);

        let used_bytes = used_elems * typed_array_elem_size(writer.kind);
        if used_bytes > taken.len() {
            self.inner.return_box(taken);
            return Err(SlabError::InvalidSlab(
                "backing buffer was already detached or smaller than used_bytes",
            ));
        }

        Ok(PublishedFrame {
            inner: Arc::new(FrameInner {
                pool: writer.pool,
                buf: Some(taken),
                kind: writer.kind,
                used_elems,
                used_bytes,
            }),
        })
    }
}

/// Active single-writer handle holding a live JS `TypedArray` view until [`FrameBufferPool::publish`]
/// or [`FrameWriter::abort`].
pub struct FrameWriter {
    pool: Arc<PoolInner>,
    ab_root: HostRoot,
    ta_root: HostRoot,
    kind: TypedArrayKind,
    elem_capacity: usize,
}

impl FrameWriter {
    /// Read the live GC-rooted JS `TypedArray` value to pass into a JS frame callback.
    #[inline]
    pub fn js_typed_array(&self, vm: &Vm) -> Option<Value> {
        vm.read_host_root(&self.ta_root)
    }

    /// Read the live GC-rooted backing JS `ArrayBuffer` value.
    #[inline]
    pub fn js_array_buffer(&self, vm: &Vm) -> Option<Value> {
        vm.read_host_root(&self.ab_root)
    }

    #[inline]
    pub fn kind(&self) -> TypedArrayKind {
        self.kind
    }

    #[inline]
    pub fn elem_capacity(&self) -> usize {
        self.elem_capacity
    }

    /// Cancel writing: deterministically detaches the JS buffer, unpins roots, and recycles storage.
    pub fn abort(self, vm: &mut Vm) {
        if let Some(ab_v) = vm.read_host_root(&self.ab_root)
            && let Ok(buf) = vm.take_detached_array_buffer(ab_v)
        {
            self.pool.return_box(buf);
        }
        let _ = vm.unpin_host_root(self.ab_root);
        let _ = vm.unpin_host_root(self.ta_root);
    }
}

struct FrameInner {
    pool: Arc<PoolInner>,
    buf: Option<Box<[u8]>>,
    kind: TypedArrayKind,
    used_elems: usize,
    used_bytes: usize,
}

impl Drop for FrameInner {
    fn drop(&mut self) {
        if let Some(buf) = self.buf.take() {
            self.pool.return_box(buf);
        }
    }
}

/// Immutable, `Send + Sync`, refcounted published frame slice. Automatically recycles its native
/// backing buffer back to [`FrameBufferPool`] when the final clone drops.
#[derive(Clone)]
pub struct PublishedFrame {
    inner: Arc<FrameInner>,
}

impl PublishedFrame {
    #[inline]
    pub fn kind(&self) -> TypedArrayKind {
        self.inner.kind
    }

    #[inline]
    pub fn used_elems(&self) -> usize {
        self.inner.used_elems
    }

    #[inline]
    pub fn byte_len(&self) -> usize {
        self.inner.used_bytes
    }

    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        let full = self.inner.buf.as_deref().unwrap_or(&[]);
        &full[..self.inner.used_bytes]
    }

    #[inline]
    pub fn as_ptr(&self) -> *const u8 {
        self.as_bytes().as_ptr()
    }

    #[inline]
    pub fn strong_count(&self) -> usize {
        Arc::strong_count(&self.inner)
    }

    /// Zero-copy `&[f32]` borrow when the frame kind is `Float32` and backing memory is 4-byte aligned.
    #[inline]
    pub fn as_f32_slice(&self) -> Option<&[f32]> {
        if self.inner.kind != TypedArrayKind::Float32 {
            return None;
        }
        let bytes = self.as_bytes();
        if bytes.as_ptr().align_offset(core::mem::align_of::<f32>()) != 0 {
            return None;
        }
        Some(unsafe {
            core::slice::from_raw_parts(bytes.as_ptr() as *const f32, self.inner.used_elems)
        })
    }

    /// Zero-copy `&[u32]` borrow when the frame kind is `Uint32` and backing memory is 4-byte aligned.
    #[inline]
    pub fn as_u32_slice(&self) -> Option<&[u32]> {
        if self.inner.kind != TypedArrayKind::Uint32 {
            return None;
        }
        let bytes = self.as_bytes();
        if bytes.as_ptr().align_offset(core::mem::align_of::<u32>()) != 0 {
            return None;
        }
        Some(unsafe {
            core::slice::from_raw_parts(bytes.as_ptr() as *const u32, self.inner.used_elems)
        })
    }

    /// Zero-copy `&[i32]` borrow when the frame kind is `Int32` and backing memory is 4-byte aligned.
    #[inline]
    pub fn as_i32_slice(&self) -> Option<&[i32]> {
        if self.inner.kind != TypedArrayKind::Int32 {
            return None;
        }
        let bytes = self.as_bytes();
        if bytes.as_ptr().align_offset(core::mem::align_of::<i32>()) != 0 {
            return None;
        }
        Some(unsafe {
            core::slice::from_raw_parts(bytes.as_ptr() as *const i32, self.inner.used_elems)
        })
    }

    /// Zero-copy `&[f64]` borrow when the frame kind is `Float64` and backing memory is 8-byte aligned.
    #[inline]
    pub fn as_f64_slice(&self) -> Option<&[f64]> {
        if self.inner.kind != TypedArrayKind::Float64 {
            return None;
        }
        let bytes = self.as_bytes();
        if bytes.as_ptr().align_offset(core::mem::align_of::<f64>()) != 0 {
            return None;
        }
        Some(unsafe {
            core::slice::from_raw_parts(bytes.as_ptr() as *const f64, self.inner.used_elems)
        })
    }

    /// Zero-copy `&[i16]` borrow when the frame kind is `Int16` and backing memory is 2-byte aligned.
    #[inline]
    pub fn as_i16_slice(&self) -> Option<&[i16]> {
        if self.inner.kind != TypedArrayKind::Int16 {
            return None;
        }
        let bytes = self.as_bytes();
        if bytes.as_ptr().align_offset(core::mem::align_of::<i16>()) != 0 {
            return None;
        }
        Some(unsafe {
            core::slice::from_raw_parts(bytes.as_ptr() as *const i16, self.inner.used_elems)
        })
    }

    /// Alignment-independent little-endian `f32` element read.
    #[inline]
    pub fn read_f32(&self, index: usize) -> Option<f32> {
        if self.inner.kind != TypedArrayKind::Float32 || index >= self.inner.used_elems {
            return None;
        }
        let off = index * 4;
        Some(f32::from_le_bytes(
            self.as_bytes()[off..off + 4].try_into().unwrap(),
        ))
    }

    /// Alignment-independent little-endian `u32` element read.
    #[inline]
    pub fn read_u32(&self, index: usize) -> Option<u32> {
        if self.inner.kind != TypedArrayKind::Uint32 || index >= self.inner.used_elems {
            return None;
        }
        let off = index * 4;
        Some(u32::from_le_bytes(
            self.as_bytes()[off..off + 4].try_into().unwrap(),
        ))
    }

    /// Alignment-independent little-endian `f64` element read.
    #[inline]
    pub fn read_f64(&self, index: usize) -> Option<f64> {
        if self.inner.kind != TypedArrayKind::Float64 || index >= self.inner.used_elems {
            return None;
        }
        let off = index * 8;
        Some(f64::from_le_bytes(
            self.as_bytes()[off..off + 8].try_into().unwrap(),
        ))
    }
}

/// Bounded fixed-capacity ring buffer for streaming audio PCM, sensor telemetry, or gesture packets
/// with zero post-init allocations and explicit backpressure.
pub struct RingSlab {
    buf: Box<[u8]>,
    head: usize,
    tail: usize,
    len: usize,
}

impl RingSlab {
    pub fn new(capacity: usize) -> Self {
        Self {
            buf: vec![0u8; capacity.max(1)].into_boxed_slice(),
            head: 0,
            tail: 0,
            len: 0,
        }
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.buf.len()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn available(&self) -> usize {
        self.buf.len() - self.len
    }

    /// Push all `data` bytes atomically, or return `false` (backpressure) without partial writes.
    pub fn try_push(&mut self, data: &[u8]) -> bool {
        if data.len() > self.available() {
            return false;
        }
        let cap = self.buf.len();
        let first = (cap - self.tail).min(data.len());
        self.buf[self.tail..self.tail + first].copy_from_slice(&data[..first]);
        let rem = data.len() - first;
        if rem > 0 {
            self.buf[..rem].copy_from_slice(&data[first..]);
        }
        self.tail = (self.tail + data.len()) % cap;
        self.len += data.len();
        true
    }

    /// Pop up to `out.len()` bytes into `out`, returning the exact byte count read.
    pub fn pop_into(&mut self, out: &mut [u8]) -> usize {
        let take = out.len().min(self.len);
        if take == 0 {
            return 0;
        }
        let cap = self.buf.len();
        let first = (cap - self.head).min(take);
        out[..first].copy_from_slice(&self.buf[self.head..self.head + first]);
        let rem = take - first;
        if rem > 0 {
            out[first..take].copy_from_slice(&self.buf[..rem]);
        }
        self.head = (self.head + take) % cap;
        self.len -= take;
        take
    }

    /// Zero-copy contiguous slice pairs currently readable (`(front, wrapped_back)`).
    #[inline]
    pub fn readable_slices(&self) -> (&[u8], &[u8]) {
        if self.len == 0 {
            return (&[], &[]);
        }
        let cap = self.buf.len();
        let first = (cap - self.head).min(self.len);
        let rem = self.len - first;
        (&self.buf[self.head..self.head + first], &self.buf[..rem])
    }

    #[inline]
    pub fn clear(&mut self) {
        self.head = 0;
        self.tail = 0;
        self.len = 0;
    }
}
