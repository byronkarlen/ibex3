//! Immutable reference-counted byte slices with O(1) zero-copy subslicing.
//!
//! @ref LLP 0010#layer-1-shared-pure-rust-web-data-core-cratesibex-web-data — SharedBytes O(1) Arc<[u8]> + (offset, len) zero-copy slicing

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::Deref;
use std::sync::{Arc, OnceLock};

fn empty_arc() -> Arc<[u8]> {
    static EMPTY: OnceLock<Arc<[u8]>> = OnceLock::new();
    Arc::clone(EMPTY.get_or_init(|| Arc::from([] as [u8; 0])))
}

/// Immutable, cheaply cloneable byte buffer supporting O(1) zero-copy slicing.
#[derive(Clone)]
pub struct SharedBytes {
    data: Arc<[u8]>,
    offset: usize,
    len: usize,
}

impl SharedBytes {
    /// Creates an empty [`SharedBytes`] without allocating a new backing buffer.
    #[inline]
    pub fn empty() -> Self {
        Self {
            data: empty_arc(),
            offset: 0,
            len: 0,
        }
    }

    /// Wraps an owned `Vec<u8>` into a [`SharedBytes`].
    #[inline]
    pub fn from_vec(v: Vec<u8>) -> Self {
        if v.is_empty() {
            return Self::empty();
        }
        let len = v.len();
        Self {
            data: Arc::from(v),
            offset: 0,
            len,
        }
    }

    /// Wraps an existing `Arc<[u8]>` with zero copying.
    #[inline]
    pub fn from_arc(data: Arc<[u8]>) -> Self {
        let len = data.len();
        if len == 0 {
            return Self::empty();
        }
        Self {
            data,
            offset: 0,
            len,
        }
    }

    /// Creates a [`SharedBytes`] from a static byte slice.
    #[inline]
    pub fn from_static(s: &'static [u8]) -> Self {
        Self::from_slice(s)
    }

    /// Copies a borrowed byte slice into a new [`SharedBytes`].
    #[inline]
    pub fn from_slice(s: &[u8]) -> Self {
        if s.is_empty() {
            return Self::empty();
        }
        Self {
            data: Arc::from(s),
            offset: 0,
            len: s.len(),
        }
    }

    /// Returns the underlying byte slice.
    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        &self.data[self.offset..self.offset + self.len]
    }

    /// Returns the number of bytes in this view.
    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if this view contains zero bytes.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns an O(1) zero-copy subslice covering `[start..end]`, clamped to `self.len()`.
    ///
    /// If `start >= end` (after clamping), returns [`SharedBytes::empty()`].
    #[inline]
    pub fn slice(&self, start: usize, end: usize) -> SharedBytes {
        let s = start.min(self.len);
        let e = end.min(self.len);
        if s >= e {
            return Self::empty();
        }
        SharedBytes {
            data: Arc::clone(&self.data),
            offset: self.offset + s,
            len: e - s,
        }
    }

    /// Copies the bytes of this view into a newly allocated `Vec<u8>`.
    #[inline]
    pub fn to_vec(&self) -> Vec<u8> {
        self.as_slice().to_vec()
    }
}

impl Default for SharedBytes {
    #[inline]
    fn default() -> Self {
        Self::empty()
    }
}

impl Deref for SharedBytes {
    type Target = [u8];

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

impl AsRef<[u8]> for SharedBytes {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl PartialEq for SharedBytes {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for SharedBytes {}

impl PartialOrd for SharedBytes {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SharedBytes {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_slice().cmp(other.as_slice())
    }
}

impl Hash for SharedBytes {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}

impl fmt::Debug for SharedBytes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SharedBytes")
            .field("len", &self.len)
            .field("bytes", &self.as_slice())
            .finish()
    }
}

impl From<Vec<u8>> for SharedBytes {
    #[inline]
    fn from(v: Vec<u8>) -> Self {
        Self::from_vec(v)
    }
}

impl From<&[u8]> for SharedBytes {
    #[inline]
    fn from(s: &[u8]) -> Self {
        Self::from_slice(s)
    }
}

impl From<String> for SharedBytes {
    #[inline]
    fn from(s: String) -> Self {
        Self::from_vec(s.into_bytes())
    }
}

impl From<&str> for SharedBytes {
    #[inline]
    fn from(s: &str) -> Self {
        Self::from_slice(s.as_bytes())
    }
}

impl From<Arc<[u8]>> for SharedBytes {
    #[inline]
    fn from(data: Arc<[u8]>) -> Self {
        Self::from_arc(data)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    #[test]
    fn empty_and_basic_constructors() {
        let e = SharedBytes::empty();
        assert!(e.is_empty());
        assert_eq!(e.len(), 0);
        assert_eq!(e.as_slice(), b"");
        assert_eq!(e, SharedBytes::default());
        assert_eq!(e, SharedBytes::from_vec(Vec::new()));
        assert_eq!(e, SharedBytes::from_slice(b""));
        assert_eq!(e, SharedBytes::from_static(b""));

        let v = SharedBytes::from_vec(b"hello".to_vec());
        assert_eq!(v.len(), 5);
        assert!(!v.is_empty());
        assert_eq!(v.as_slice(), b"hello");
        assert_eq!(&*v, b"hello");
        assert_eq!(v.as_ref(), b"hello");
        assert_eq!(v.to_vec(), b"hello".to_vec());

        let s = SharedBytes::from_static(b"hello");
        assert_eq!(v, s);

        let from_str = SharedBytes::from(String::from("hello"));
        assert_eq!(v, from_str);

        let arc: Arc<[u8]> = Arc::from(&b"hello"[..]);
        let from_arc = SharedBytes::from_arc(Arc::clone(&arc));
        assert_eq!(from_arc.as_slice().as_ptr(), arc.as_ptr());
    }

    #[test]
    fn zero_copy_slicing_and_nested_slices() {
        let base = SharedBytes::from_static(b"0123456789");
        let mid = base.slice(2, 8);
        assert_eq!(mid.as_slice(), b"234567");
        assert_eq!(mid.as_slice().as_ptr(), unsafe {
            base.as_slice().as_ptr().add(2)
        });

        let inner = mid.slice(1, 5);
        assert_eq!(inner.as_slice(), b"3456");
        assert_eq!(inner.as_slice().as_ptr(), unsafe {
            base.as_slice().as_ptr().add(3)
        });

        // Clamping and empty slice cases
        assert_eq!(mid.slice(4, 100).as_slice(), b"67");
        assert!(mid.slice(5, 5).is_empty());
        assert!(mid.slice(6, 2).is_empty());
        assert!(mid.slice(100, 200).is_empty());
    }

    #[test]
    fn equality_ordering_and_hashing_are_by_content() {
        let full = SharedBytes::from_static(b"xxhelloyy");
        let sliced = full.slice(2, 7);
        let fresh = SharedBytes::from_slice(b"hello");
        assert_eq!(sliced, fresh);

        let mut set = HashSet::new();
        set.insert(sliced);
        assert!(set.contains(&fresh));

        let a = SharedBytes::from_static(b"abc");
        let b = SharedBytes::from_static(b"abd");
        assert!(a < b);
    }
}
