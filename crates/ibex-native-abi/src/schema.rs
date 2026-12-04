//! Schema-first IR and deterministic 64-bit `schema_hash` for direct Swift 6 / Kotlin
//! native modules (`LLP 0011`).
//!
//! @ref LLP 0011#layer-a--ibex3cratesibex-native-abi-opt-in-mechanism-0-bytes-in-bare-ibex-vm — schema IR & hash

/// Frozen C-ABI version checked at module registration time.
pub const IBEX_NATIVE_ABI_VERSION: u32 = 1;

/// Execution affinity declared per operation.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub enum ExecutionAffinity {
    /// Platform UI / main thread (async only — sync main calls are refused!).
    Main,
    /// Bounded off-main executor pool (async).
    Pool,
    /// Pure/fast non-blocking synchronous execution on the JS/session thread.
    Sync,
}

/// Bounded event ring-buffer overflow policy.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub enum OverflowPolicy {
    /// Keep only the newest event payload (ideal for 120 Hz frames/sensors).
    CoalesceLatest,
    /// Drop oldest unread event when capacity is reached.
    DropOldest,
    /// Reject new emissions when full (returns 0 from `ibex_emit_event`).
    Reject,
}

/// Call origin passed in read-only host-minted `IbexCallContextC`.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Hash)]
#[repr(u32)]
pub enum CallOrigin {
    #[default]
    App = 0,
    UserGesture = 1,
    SystemWake = 2,
    Internal = 3,
}

/// Schema type reference encoded positionally in `IBW1`.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum NativeType {
    Unit,
    Bool,
    I32,
    I64,
    F64,
    String,
    /// Zero-copy `ibex_seam::SharedBytes` (`Uint8Array` in JS, `Data`/`IbexBytes` in Swift/Kotlin).
    Bytes,
    /// Zero-copy `ibex_seam::TypedSlab`.
    Slab,
    /// Zero-copy `ibex_seam::PublishedFrame`.
    Frame,
    /// Unforgeable generational native class handle (`OpaqueHandleId`).
    Handle(String),
    Enum(String),
    Record(String),
    Option(Box<NativeType>),
    Array(Box<NativeType>),
    /// Explicit `unknown` dynamic escape hatch (self-describing TLV sub-encoding).
    Dynamic,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct FieldDecl {
    pub name: String,
    pub ty: NativeType,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct RecordDecl {
    pub name: String,
    pub fields: Vec<FieldDecl>,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct EnumDecl {
    pub name: String,
    pub variants: Vec<String>,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct ClassDecl {
    pub class_id: u16,
    pub name: String,
    /// Declared approximate native memory footprint per live handle (feeds GC pressure).
    pub external_bytes: usize,
    /// Hard quota on simultaneously live handles of this class in one session.
    pub max_live_handles: u32,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct OpDecl {
    pub op_id: u16,
    pub name: String,
    /// `None` for module-level functions; `Some(class_id)` for methods (or constructors when `is_constructor`).
    pub class_id: Option<u16>,
    pub is_constructor: bool,
    pub is_async: bool,
    pub affinity: ExecutionAffinity,
    pub params: Vec<FieldDecl>,
    pub ret: NativeType,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct EventDecl {
    pub event_id: u16,
    pub name: String,
    pub payload: NativeType,
    pub overflow: OverflowPolicy,
    pub capacity: u32,
}

/// Complete static schema for one native module (`exact:mod/<module_name>`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeModuleSchema {
    pub package_id: String,
    pub module_name: String,
    pub enums: Vec<EnumDecl>,
    pub records: Vec<RecordDecl>,
    pub classes: Vec<ClassDecl>,
    pub ops: Vec<OpDecl>,
    pub events: Vec<EventDecl>,
}

impl NativeModuleSchema {
    pub fn validate(&self) -> Result<(), String> {
        if self.module_name.is_empty() {
            return Err("module_name must not be empty".into());
        }
        for op in &self.ops {
            if !op.is_async && op.affinity == ExecutionAffinity::Main {
                return Err(format!(
                    "operation '{}' cannot be both synchronous and Main-thread affinity (SyncMainCallRefused)",
                    op.name
                ));
            }
            if let Some(cid) = op.class_id
                && !self.classes.iter().any(|c| c.class_id == cid)
            {
                return Err(format!("operation '{}' references unknown class_id {cid}", op.name));
            }
            for p in &op.params {
                self.validate_type(&p.ty)?;
            }
            self.validate_type(&op.ret)?;
        }
        for rec in &self.records {
            for f in &rec.fields {
                self.validate_type(&f.ty)?;
            }
        }
        for ev in &self.events {
            if ev.capacity == 0 {
                return Err(format!("event '{}' capacity must be > 0", ev.name));
            }
            self.validate_type(&ev.payload)?;
        }
        Ok(())
    }

    fn validate_type(&self, ty: &NativeType) -> Result<(), String> {
        match ty {
            NativeType::Handle(c) => {
                if !self.classes.iter().any(|d| d.name == *c) {
                    return Err(format!("unknown native class handle '{c}'"));
                }
            }
            NativeType::Enum(e) => {
                if !self.enums.iter().any(|d| d.name == *e) {
                    return Err(format!("unknown enum '{e}'"));
                }
            }
            NativeType::Record(r) => {
                if !self.records.iter().any(|d| d.name == *r) {
                    return Err(format!("unknown record '{r}'"));
                }
            }
            NativeType::Option(inner) | NativeType::Array(inner) => self.validate_type(inner)?,
            _ => {}
        }
        Ok(())
    }

    pub fn find_record(&self, name: &str) -> Option<&RecordDecl> {
        self.records.iter().find(|r| r.name == name)
    }

    pub fn find_enum(&self, name: &str) -> Option<&EnumDecl> {
        self.enums.iter().find(|e| e.name == name)
    }

    pub fn find_class(&self, name: &str) -> Option<&ClassDecl> {
        self.classes.iter().find(|c| c.name == name)
    }

    pub fn find_class_by_id(&self, class_id: u16) -> Option<&ClassDecl> {
        self.classes.iter().find(|c| c.class_id == class_id)
    }

    pub fn find_op(&self, op_id: u16) -> Option<&OpDecl> {
        self.ops.iter().find(|o| o.op_id == op_id)
    }

    pub fn find_event(&self, event_id: u16) -> Option<&EventDecl> {
        self.events.iter().find(|e| e.event_id == event_id)
    }

    /// Deterministic 64-bit FNV-1a canonical schema digest verified across JS, Rust, Swift, and Kotlin.
    pub fn schema_hash(&self) -> u64 {
        let mut h = Fnv64::new();
        h.u32(IBEX_NATIVE_ABI_VERSION);
        h.str(&self.package_id);
        h.str(&self.module_name);
        h.u32(self.enums.len() as u32);
        for e in &self.enums {
            h.str(&e.name);
            h.u32(e.variants.len() as u32);
            for v in &e.variants {
                h.str(v);
            }
        }
        h.u32(self.records.len() as u32);
        for r in &self.records {
            h.str(&r.name);
            h.u32(r.fields.len() as u32);
            for f in &r.fields {
                h.str(&f.name);
                hash_type(&mut h, &f.ty);
            }
        }
        h.u32(self.classes.len() as u32);
        for c in &self.classes {
            h.u16(c.class_id);
            h.str(&c.name);
        }
        h.u32(self.ops.len() as u32);
        for op in &self.ops {
            h.u16(op.op_id);
            h.str(&op.name);
            h.u8(op.class_id.is_some() as u8);
            if let Some(cid) = op.class_id {
                h.u16(cid);
            }
            h.u8(op.is_constructor as u8);
            h.u8(op.is_async as u8);
            h.u8(op.affinity as u8);
            h.u32(op.params.len() as u32);
            for p in &op.params {
                h.str(&p.name);
                hash_type(&mut h, &p.ty);
            }
            hash_type(&mut h, &op.ret);
        }
        h.u32(self.events.len() as u32);
        for ev in &self.events {
            h.u16(ev.event_id);
            h.str(&ev.name);
            hash_type(&mut h, &ev.payload);
            h.u8(ev.overflow as u8);
        }
        h.finish()
    }
}

struct Fnv64(u64);
impl Fnv64 {
    fn new() -> Self {
        Self(0xcbf2_9ce4_8422_2325)
    }
    fn bytes(&mut self, data: &[u8]) {
        for &b in data {
            self.0 ^= u64::from(b);
            self.0 = self.0.wrapping_mul(0x0100_0000_01b3);
        }
    }
    fn u8(&mut self, v: u8) {
        self.bytes(&[v]);
    }
    fn u16(&mut self, v: u16) {
        self.bytes(&v.to_le_bytes());
    }
    fn u32(&mut self, v: u32) {
        self.bytes(&v.to_le_bytes());
    }
    fn str(&mut self, s: &str) {
        self.u32(s.len() as u32);
        self.bytes(s.as_bytes());
    }
    fn finish(self) -> u64 {
        self.0
    }
}

fn hash_type(h: &mut Fnv64, ty: &NativeType) {
    match ty {
        NativeType::Unit => h.u8(0),
        NativeType::Bool => h.u8(1),
        NativeType::I32 => h.u8(2),
        NativeType::I64 => h.u8(3),
        NativeType::F64 => h.u8(4),
        NativeType::String => h.u8(5),
        NativeType::Bytes => h.u8(6),
        NativeType::Slab => h.u8(7),
        NativeType::Frame => h.u8(8),
        NativeType::Handle(c) => {
            h.u8(9);
            h.str(c);
        }
        NativeType::Enum(e) => {
            h.u8(10);
            h.str(e);
        }
        NativeType::Record(r) => {
            h.u8(11);
            h.str(r);
        }
        NativeType::Option(inner) => {
            h.u8(12);
            hash_type(h, inner);
        }
        NativeType::Array(inner) => {
            h.u8(13);
            hash_type(h, inner);
        }
        NativeType::Dynamic => h.u8(14),
    }
}
