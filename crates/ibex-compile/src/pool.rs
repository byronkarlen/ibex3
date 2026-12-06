//! Check module-wide u16 pool limits before ModuleBuilder's narrowing conversions,
//! and provide zero-dependency `FxHashMap`/`FxHashSet` for internal compiler tables.

use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasher, Hasher};

use ibex_bc::ModuleBuilder;

use crate::{CompileError, Result};

/// Fast non-cryptographic hasher for internal compiler tables keyed by symbol/register/span IDs.
///
/// @ref LLP 0007.014#23-zero-dep-fxhashmap--block-fast-skips-in-ibex-compile-poolrs-optrs-peepholers-factsrs-scopers-lowerrs — zero-dep FxHashMap for ibex-compile
#[derive(Clone, Copy, Default)]
pub(crate) struct FxBuildHasher;

pub(crate) struct FxHasher(u64);

const FX_K: u64 = 0x517c_c1b7_2722_0a95;

impl BuildHasher for FxBuildHasher {
    type Hasher = FxHasher;
    #[inline]
    fn build_hasher(&self) -> FxHasher {
        FxHasher(0)
    }
}

impl Hasher for FxHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
    #[inline]
    fn write(&mut self, mut bytes: &[u8]) {
        while bytes.len() >= 8 {
            let w = u64::from_ne_bytes(bytes[..8].try_into().unwrap());
            self.0 = (self.0.rotate_left(5) ^ w).wrapping_mul(FX_K);
            bytes = &bytes[8..];
        }
        if bytes.len() >= 4 {
            let w = u32::from_ne_bytes(bytes[..4].try_into().unwrap()) as u64;
            self.0 = (self.0.rotate_left(5) ^ w).wrapping_mul(FX_K);
            bytes = &bytes[4..];
        }
        for &b in bytes {
            self.0 = (self.0.rotate_left(5) ^ (b as u64)).wrapping_mul(FX_K);
        }
    }
    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.0 = (self.0.rotate_left(5) ^ (i as u64)).wrapping_mul(FX_K);
    }
    #[inline]
    fn write_u16(&mut self, i: u16) {
        self.0 = (self.0.rotate_left(5) ^ (i as u64)).wrapping_mul(FX_K);
    }
    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.0 = (self.0.rotate_left(5) ^ (i as u64)).wrapping_mul(FX_K);
    }
    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0.rotate_left(5) ^ i).wrapping_mul(FX_K);
    }
    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.0 = (self.0.rotate_left(5) ^ (i as u64)).wrapping_mul(FX_K);
    }
}

pub(crate) type FxHashMap<K, V> = HashMap<K, V, FxBuildHasher>;
pub(crate) type FxHashSet<T> = HashSet<T, FxBuildHasher>;

#[derive(Default)]
pub(crate) struct Pools {
    constants: FxHashMap<u64, u16>,
    objects: usize,
    arrays: usize,
}

impl Pools {
    pub fn constant(&mut self, module: &mut ModuleBuilder, number: f64) -> Result<u16> {
        if let Some(&id) = self.constants.get(&number.to_bits()) {
            return Ok(id);
        }
        if self.constants.len() > u16::MAX as usize {
            return Err(CompileError::new("more than 65536 numeric constants"));
        }
        let id = module.add_const_f64(number);
        self.constants.insert(number.to_bits(), id);
        Ok(id)
    }

    pub fn object(&mut self) -> Result<()> {
        Self::increment(&mut self.objects, "object templates")
    }
    pub fn array(&mut self) -> Result<()> {
        Self::increment(&mut self.arrays, "array templates")
    }

    fn increment(count: &mut usize, label: &str) -> Result<()> {
        if *count > u16::MAX as usize {
            return Err(CompileError::new(format!("more than 65536 {label}")));
        }
        *count += 1;
        Ok(())
    }
}
