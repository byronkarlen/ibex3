//! Check module-wide u16 pool limits before ModuleBuilder's narrowing conversions.

use std::collections::HashMap;

use ibex_bc::ModuleBuilder;

use crate::{CompileError, Result};

#[derive(Default)]
pub(crate) struct Pools {
    constants: HashMap<u64, u16>,
    objects: usize,
    arrays: usize,
    pub length_atom: Option<u16>,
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
