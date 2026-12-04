//! Contiguous iOS-safe virtual address cage (`cage_base + offset32`) backed by `mmap`.
//!
//! Reserving a page-aligned contiguous VA range sized to `max_heap_bytes` (e.g., 64 MiB)
//! commits physical pages lazily on first write, avoiding iOS's 4 GiB VA entitlement limits
//! while preserving 1-instruction `cage_base + offset32` decompression.
//!
//! @ref LLP 0001#32-ios-safe-heap-cage-and-stop-the-world-generational-gc — iOS-safe sized cage

use std::ptr::NonNull;

pub struct Cage {
    base: NonNull<u8>,
    len: usize,
}

impl Cage {
    pub fn reserve(byte_size: usize) -> Result<Self, &'static str> {
        let len = byte_size.max(4 * 1024 * 1024);
        let len = (len + 4095) & !4095;
        if len > (u32::MAX as usize) {
            return Err("cage exceeds 32-bit offset space");
        }
        #[cfg(unix)]
        {
            // SAFETY: Anonymous private mapping; OS lazily commits physical pages on touch.
            let ptr = unsafe {
                libc::mmap(
                    core::ptr::null_mut(),
                    len,
                    libc::PROT_READ | libc::PROT_WRITE,
                    libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                    -1,
                    0,
                )
            };
            if ptr == libc::MAP_FAILED || ptr.is_null() {
                return Err("mmap cage reservation failed");
            }
            Ok(Self {
                base: NonNull::new(ptr as *mut u8).unwrap(),
                len,
            })
        }
        #[cfg(not(unix))]
        {
            let mut v = vec![0u8; len].into_boxed_slice();
            let ptr = v.as_mut_ptr();
            core::mem::forget(v);
            Ok(Self {
                base: NonNull::new(ptr).unwrap(),
                len,
            })
        }
    }

    #[inline(always)]
    pub fn base_ptr(&self) -> *mut u8 {
        self.base.as_ptr()
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Release unused physical pages back to the OS after compaction.
    /// On Darwin (iOS/macOS), `MADV_DONTNEED` does not reduce `ri_phys_footprint`;
    /// `MADV_FREE_REUSABLE` returns pages cleanly to Jetsam/ledger accounting.
    #[cfg(unix)]
    pub fn advise_dontneed(&self, start_off: usize, len: usize) {
        let page_start = (start_off + 4095) & !4095;
        let page_end = (start_off.saturating_add(len)) & !4095;
        if page_end > page_start && page_end <= self.len {
            #[cfg(target_vendor = "apple")]
            let advice = libc::MADV_FREE_REUSABLE;
            #[cfg(not(target_vendor = "apple"))]
            let advice = libc::MADV_DONTNEED;
            // SAFETY: Range is page-aligned and inside our owned anonymous mapping.
            unsafe {
                libc::madvise(
                    self.base.as_ptr().add(page_start) as *mut libc::c_void,
                    page_end - page_start,
                    advice,
                );
            }
        }
    }

    #[cfg(not(unix))]
    pub fn advise_dontneed(&self, _start_off: usize, _len: usize) {}
}

impl Drop for Cage {
    fn drop(&mut self) {
        #[cfg(unix)]
        unsafe {
            libc::munmap(self.base.as_ptr() as *mut libc::c_void, self.len);
        }
        #[cfg(not(unix))]
        unsafe {
            let slice = core::slice::from_raw_parts_mut(self.base.as_ptr(), self.len);
            drop(Box::from_raw(slice));
        }
    }
}
