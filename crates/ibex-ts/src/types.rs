//! Strictly nominal, sound, acyclic POD type arena and layout solver (`#[repr(C)]` + `IBSL` v1).
//!
//! @ref LLP 0020#11-type-system-strictly-nominal-sound-acyclic-pod — POD types and IBSL layout

use rustc_hash::FxHashMap as HashMap;

/// Interned identifier index (avoids `String` allocations and hash lookups in hot passes).
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct SymId(pub u32);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct StructId(pub u32);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct UnionId(pub u32);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct FnId(pub u32);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct FnSigId(pub u32);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct FixedArrayId(pub u32);

/// Fast flat string interner.
#[derive(Default, Clone, Debug)]
pub struct Interner {
    strings: Vec<String>,
    map: HashMap<String, SymId>,
}

impl Interner {
    pub fn new() -> Self {
        Self {
            strings: Vec::with_capacity(64),
            map: HashMap::default(),
        }
    }

    pub fn intern(&mut self, s: &str) -> SymId {
        if let Some(&id) = self.map.get(s) {
            return id;
        }
        let id = SymId(self.strings.len() as u32);
        let owned = s.to_owned();
        self.strings.push(owned.clone());
        self.map.insert(owned, id);
        id
    }

    #[inline]
    pub fn get(&self, s: &str) -> Option<SymId> {
        self.map.get(s).copied()
    }

    #[inline]
    pub fn resolve(&self, id: SymId) -> &str {
        &self.strings[id.0 as usize]
    }
}

/// TypedArray element types admitted in Ibex TS v0.2.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub enum TaKind {
    F64,
    F32,
    I32,
    U32,
    I64,
    U64,
    I16,
    U16,
    I8,
    U8,
}

impl TaKind {
    pub const fn js_name(self) -> &'static str {
        match self {
            Self::F64 => "Float64Array",
            Self::F32 => "Float32Array",
            Self::I32 => "Int32Array",
            Self::U32 => "Uint32Array",
            Self::I64 => "BigInt64Array",
            Self::U64 => "BigUint64Array",
            Self::I16 => "Int16Array",
            Self::U16 => "Uint16Array",
            Self::I8 => "Int8Array",
            Self::U8 => "Uint8Array",
        }
    }

    pub const fn c_elem(self) -> &'static str {
        match self {
            Self::F64 => "double",
            Self::F32 => "float",
            Self::I32 => "int32_t",
            Self::U32 => "uint32_t",
            Self::I64 => "int64_t",
            Self::U64 => "uint64_t",
            Self::I16 => "int16_t",
            Self::U16 => "uint16_t",
            Self::I8 => "int8_t",
            Self::U8 => "uint8_t",
        }
    }

    pub const fn rust_elem(self) -> &'static str {
        match self {
            Self::F64 => "f64",
            Self::F32 => "f32",
            Self::I32 => "i32",
            Self::U32 => "u32",
            Self::I64 => "i64",
            Self::U64 => "u64",
            Self::I16 => "i16",
            Self::U16 => "u16",
            Self::I8 => "i8",
            Self::U8 => "u8",
        }
    }

    pub const fn c_arr_type(self) -> &'static str {
        match self {
            Self::F64 => "IbxF64Arr",
            Self::F32 => "IbxF32Arr",
            Self::I32 => "IbxI32Arr",
            Self::U32 => "IbxU32Arr",
            Self::I64 => "IbxI64Arr",
            Self::U64 => "IbxU64Arr",
            Self::I16 => "IbxI16Arr",
            Self::U16 => "IbxU16Arr",
            Self::I8 => "IbxI8Arr",
            Self::U8 => "IbxU8Arr",
        }
    }

    pub const fn elem_size(self) -> u32 {
        match self {
            Self::F64 | Self::I64 | Self::U64 => 8,
            Self::F32 | Self::I32 | Self::U32 => 4,
            Self::I16 | Self::U16 => 2,
            Self::I8 | Self::U8 => 1,
        }
    }

    pub const fn elem_ty(self) -> Ty {
        match self {
            Self::F64 | Self::F32 => Ty::F64,
            Self::I32 | Self::I16 | Self::I8 | Self::U16 | Self::U8 => Ty::I32,
            Self::U32 => Ty::U32,
            Self::I64 => Ty::I64,
            Self::U64 => Ty::U64,
        }
    }

    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "Float64Array" => Some(Self::F64),
            "Float32Array" => Some(Self::F32),
            "Int32Array" => Some(Self::I32),
            "Uint32Array" => Some(Self::U32),
            "BigInt64Array" => Some(Self::I64),
            "BigUint64Array" => Some(Self::U64),
            "Int16Array" => Some(Self::I16),
            "Uint16Array" => Some(Self::U16),
            "Int8Array" => Some(Self::I8),
            "Uint8Array" => Some(Self::U8),
            _ => None,
        }
    }
}

/// Element type of a contiguous `ValueArray<T>`: either a flat `Value<T>` struct or a discriminated union.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum ValueElem {
    Struct(StructId),
    Union(UnionId),
}

impl ValueElem {
    #[inline]
    pub const fn ty(self) -> Ty {
        match self {
            Self::Struct(s) => Ty::Struct(s),
            Self::Union(u) => Ty::Union(u),
        }
    }

    pub fn display(self, arena: &TypeArena) -> &str {
        match self {
            Self::Struct(s) => &arena.struct_def(s).name,
            Self::Union(u) => &arena.union_def(u).name,
        }
    }
}

/// Parameter ownership/aliasing mode (`LLP 0020.005` §4.1 FDAVS).
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Hash)]
pub enum ParamMode {
    /// Read-only input (`Readonly<T>`, `In<T>`, scalars, `SlabView`, `BytesView`, `StrSlice`).
    #[default]
    In,
    /// Write-before-read output buffer (`Out<T>`).
    Out,
    /// Read-modify-write buffer (`InOut<T>` or unqualified writable `TypedArray`).
    InOut,
}

/// Portable 128-bit fixed-width SIMD value types (`LLP 0020.013`).
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum SimdKind {
    F32x4,
    I32x4,
    U8x16,
}

impl SimdKind {
    pub const fn lanes(self) -> u32 {
        match self {
            Self::F32x4 | Self::I32x4 => 4,
            Self::U8x16 => 16,
        }
    }

    pub const fn buf_kind(self) -> TaKind {
        match self {
            Self::F32x4 => TaKind::F32,
            Self::I32x4 => TaKind::I32,
            Self::U8x16 => TaKind::U8,
        }
    }

    pub const fn ts_name(self) -> &'static str {
        match self {
            Self::F32x4 => "f32x4",
            Self::I32x4 => "i32x4",
            Self::U8x16 => "u8x16",
        }
    }

    pub const fn c_type(self) -> &'static str {
        match self {
            Self::F32x4 => "ibx_f32x4",
            Self::I32x4 => "ibx_i32x4",
            Self::U8x16 => "ibx_u8x16",
        }
    }
}

/// Core Ibex TS type representation (compact copyable value, zero Rc/Box).
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub enum Ty {
    Void,
    Bool,
    I32,
    U32,
    /// Exact signed 53-bit integer `[-(2^53-1), 2^53-1]`: exact JS `number`, C11 `int64_t`, SMT `QF_LIA`.
    I53,
    /// Explicit signed 64-bit integer `[-2^63, 2^63 - 1]` (`BigInt` in JS/TS, `int64_t` in C11, `LLP 0020.016`).
    I64,
    /// Explicit unsigned 64-bit integer `[0, 2^64 - 1]` (`BigInt` in JS/TS, `uint64_t` in C11, `LLP 0020.016`).
    U64,
    F64,
    /// Portable 128-bit fixed-width SIMD value (`f32x4`, `i32x4`, `u8x16` — internal-only ABI, `LLP 0020.013`).
    Simd(SimdKind),
    /// Flat acyclic POD `Value<T>` struct.
    Struct(StructId),
    /// Flat acyclic tagged discriminated union of POD `Value<T>` arms.
    Union(UnionId),
    /// Strictly immutable fixed-length inline value array (`FixedArray<T, N>`, `LLP 0020.014`).
    FixedArray(FixedArrayId, u16),
    /// Mutable contiguous `TypedArray`.
    TypedArray(TaKind),
    /// Contiguous AoS array of flat POD `Value<T>` structs or discriminated unions (`ValueArray<T>`).
    ValueArray(ValueElem),
    /// Read-only zero-copy borrow over an 8-byte-aligned `IBSL` v1 `TypedSlab`.
    SlabView(StructId),
    /// Read-only zero-copy borrow over `SharedBytes` / `Uint8Array`.
    BytesView,
    /// Read-only zero-copy UTF-8 byte slice (valid in exports, `SlabView` rows, and `str*` intrinsics).
    StrSlice,
    /// Compile-time-only non-capturing function parameter type (monomorphized before certification).
    Fn(FnSigId),
    /// Sentinel type used after reporting an error so checking continues without cascades.
    Error,
}

impl Ty {
    #[inline]
    pub const fn is_numeric(self) -> bool {
        matches!(
            self,
            Self::I32 | Self::U32 | Self::I53 | Self::I64 | Self::U64 | Self::F64
        )
    }

    #[inline]
    pub const fn is_int(self) -> bool {
        matches!(self, Self::I32 | Self::U32 | Self::I53 | Self::I64 | Self::U64)
    }

    #[inline]
    pub const fn is_int64(self) -> bool {
        matches!(self, Self::I64 | Self::U64)
    }

    #[inline]
    pub const fn is_index_int(self) -> bool {
        matches!(self, Self::I32 | Self::U32 | Self::I53)
    }

    #[inline]
    pub const fn is_scalar(self) -> bool {
        matches!(
            self,
            Self::Bool | Self::I32 | Self::U32 | Self::I53 | Self::I64 | Self::U64 | Self::F64
        )
    }

    #[inline]
    pub const fn is_pod(self) -> bool {
        matches!(
            self,
            Self::Bool
                | Self::I32
                | Self::U32
                | Self::I53
                | Self::I64
                | Self::U64
                | Self::F64
                | Self::Simd(_)
                | Self::Struct(_)
                | Self::Union(_)
                | Self::FixedArray(_, _)
        )
    }

    #[inline]
    pub const fn is_buffer(self) -> bool {
        matches!(
            self,
            Self::TypedArray(_)
                | Self::ValueArray(_)
                | Self::SlabView(_)
                | Self::BytesView
                | Self::StrSlice
        )
    }

    #[inline]
    pub const fn is_byte_source(self) -> bool {
        matches!(
            self,
            Self::TypedArray(TaKind::U8) | Self::BytesView | Self::StrSlice
        )
    }

    #[inline]
    pub const fn is_writable_buffer(self) -> bool {
        matches!(self, Self::TypedArray(_) | Self::ValueArray(_))
    }

    /// Pure-2A exported kernel parameter types (LLP 0020.001 §2.1):
    /// strictly scalars + flat caller-owned buffer views (identical zero-GC ABI in C11 and JS).
    #[inline]
    pub const fn is_export_param(self) -> bool {
        matches!(
            self,
            Self::Bool
                | Self::I32
                | Self::U32
                | Self::I53
                | Self::I64
                | Self::U64
                | Self::F64
                | Self::TypedArray(_)
                | Self::BytesView
                | Self::StrSlice
                | Self::SlabView(_)
                | Self::Error
        )
    }

    /// Pure-2A exported kernel return types (LLP 0020.001 §2.1):
    /// scalars or `void` (flat scalar-only POD `Value<T>` structs are also allowed via `is_flat_pod_struct`).
    #[inline]
    pub const fn is_export_return(self) -> bool {
        matches!(
            self,
            Self::Void
                | Self::Bool
                | Self::I32
                | Self::U32
                | Self::I53
                | Self::I64
                | Self::U64
                | Self::F64
                | Self::Error
        )
    }

    /// True if `self` is a flat scalar-only POD `Value<T>` struct eligible for by-value C11/Rust/JS export return.
    pub fn is_flat_pod_struct(self, arena: &TypeArena) -> bool {
        let Self::Struct(sid) = self else {
            return false;
        };
        let s = arena.struct_def(sid);
        !s.is_internal_only
            && !s.is_skolem
            && !s.fields.is_empty()
            && s.fields.iter().all(|f| f.ty.is_scalar())
    }

    pub fn display(self, arena: &TypeArena) -> String {
        match self {
            Self::Void => "void".into(),
            Self::Bool => "boolean".into(),
            Self::I32 => "i32".into(),
            Self::U32 => "u32".into(),
            Self::I53 => "i53".into(),
            Self::I64 => "i64".into(),
            Self::U64 => "u64".into(),
            Self::F64 => "f64".into(),
            Self::Simd(k) => k.ts_name().into(),
            Self::Struct(id) => arena.struct_def(id).name.clone(),
            Self::Union(id) => arena.union_def(id).name.clone(),
            Self::FixedArray(id, n) => {
                format!("FixedArray<{}, {n}>", arena.fixed_array_def(id).elem.display(arena))
            }
            Self::TypedArray(k) => k.js_name().into(),
            Self::ValueArray(elem) => format!("ValueArray<{}>", elem.display(arena)),
            Self::SlabView(id) => format!("SlabView<{}>", arena.struct_def(id).name),
            Self::BytesView => "BytesView".into(),
            Self::StrSlice => "StrSlice".into(),
            Self::Fn(id) => {
                let sig = arena.fn_sig(id);
                let ps: Vec<String> = sig.params.iter().map(|t| t.nom.ty.display(arena)).collect();
                format!("({}) => {}", ps.join(", "), sig.ret.nom.ty.display(arena))
            }
            Self::Error => "<error>".into(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct FieldDef {
    pub name: String,
    pub sym: SymId,
    pub ty: Ty,
    /// Optional nominal brand tag (`Brand<T, "Tag">`, erased in codegen).
    pub brand: Option<SymId>,
    /// Optional compile-time integer refinement bounds (`Ranged<Lo, Hi>`).
    pub range: Option<(i128, i128)>,
    /// `#[repr(C)]` byte offset inside the C struct.
    pub c_offset: u32,
    /// `IBSL` v1 byte offset inside a `TypedSlab` row (if slab-eligible).
    pub slab_offset: u32,
}

#[derive(Clone, Debug)]
pub struct StructDef {
    pub id: StructId,
    pub name: String,
    pub sym: SymId,
    pub fields: Vec<FieldDef>,
    /// Literal integer tag value if this struct is an arm of a discriminated union (`kind: N`).
    pub kind_tag: Option<i32>,
    /// Literal string tag value if this struct is an arm of a string-tagged union (`kind: "credit"`).
    pub kind_str_tag: Option<String>,
    /// `#[repr(C)]` size and alignment in bytes.
    pub c_size: u32,
    pub c_align: u32,
    /// `IBSL` v1 row stride (multiple of 8) if every field is a flat scalar (`f64`, `i32`, `u32`, `boolean`).
    pub slab_stride: Option<u32>,
    /// `true` for generic POD instantiations and inline anonymous `Value<{...}>` structs (non-exportable).
    pub is_internal_only: bool,
    /// `true` for temporary opaque Skolem placeholder structs during M2 generic body validation.
    pub is_skolem: bool,
    pub span_start: u32,
}

impl StructDef {
    pub fn find_field(&self, sym: SymId) -> Option<(usize, &FieldDef)> {
        self.fields.iter().enumerate().find(|(_, f)| f.sym == sym)
    }
}

#[derive(Clone, Debug)]
pub struct UnionArm {
    pub tag: i32,
    pub tag_str: Option<String>,
    pub struct_id: StructId,
}

#[derive(Clone, Debug)]
pub struct UnionDef {
    pub id: UnionId,
    pub name: String,
    pub sym: SymId,
    /// Discriminant field name (`"kind"` with literal `i32` or string-literal tag).
    pub tag_field: SymId,
    pub arms: Vec<UnionArm>,
    pub c_size: u32,
    pub c_align: u32,
    /// `true` for generic tagged union instantiations (non-exportable).
    pub is_internal_only: bool,
    pub span_start: u32,
}

impl UnionDef {
    pub fn find_arm(&self, tag: i32) -> Option<&UnionArm> {
        self.arms.iter().find(|a| a.tag == tag)
    }

    pub fn find_arm_by_str(&self, s: &str) -> Option<&UnionArm> {
        self.arms.iter().find(|a| a.tag_str.as_deref() == Some(s))
    }

    pub fn arm_tag_str(&self, tag: i32) -> Option<&str> {
        self.find_arm(tag).and_then(|a| a.tag_str.as_deref())
    }
}

/// Nominal type identity separating erased machine `Ty` + nominal `Brand` from `Ranged` refinement (`LLP 0020.009`).
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct NomTy {
    pub ty: Ty,
    pub brand: Option<SymId>,
}

impl NomTy {
    #[inline]
    pub const fn plain(ty: Ty) -> Self {
        Self { ty, brand: None }
    }

    #[inline]
    pub const fn new(ty: Ty, brand: Option<SymId>) -> Self {
        Self { ty, brand }
    }
}

/// Qualified checker type combining nominal identity (`NomTy`) with optional integer refinement bounds (`LLP 0020.009`).
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct QualTy {
    pub nom: NomTy,
    pub range: Option<(i128, i128)>,
}

impl QualTy {
    #[inline]
    pub const fn plain(ty: Ty) -> Self {
        Self {
            nom: NomTy::plain(ty),
            range: None,
        }
    }

    #[inline]
    pub const fn new(ty: Ty, brand: Option<SymId>, range: Option<(i128, i128)>) -> Self {
        Self {
            nom: NomTy::new(ty, brand),
            range,
        }
    }

    #[inline]
    pub const fn ty(self) -> Ty {
        self.nom.ty
    }

    #[inline]
    pub const fn brand(self) -> Option<SymId> {
        self.nom.brand
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct FnSigDef {
    pub params: Vec<QualTy>,
    pub ret: QualTy,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BrandDef {
    /// Interned nominal string tag (e.g. `"Score"`).
    pub tag: SymId,
    /// Declaring TypeScript alias name (e.g. `"SafeScore"`), or PascalCase tag if inline.
    pub alias_name: String,
    /// `true` when explicitly declared via `type Alias = Brand<...>;` (vs. inline anonymous `Brand<T, "Tag">`).
    pub has_declared_alias: bool,
    /// Underlying numeric scalar base type (`i32`, `u32`, `i53`, or `f64`).
    pub ty: Ty,
    /// Optional inclusive refinement range (`Brand<Ranged<Lo, Hi>, Tag>`).
    pub range: Option<(i128, i128)>,
    pub span: u32,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FixedArrayDef {
    pub id: FixedArrayId,
    pub elem: Ty,
    pub len: u16,
    pub c_size: u32,
    pub c_align: u32,
}

#[derive(Default, Clone, Debug)]
pub struct TypeArena {
    pub structs: Vec<StructDef>,
    pub unions: Vec<UnionDef>,
    pub fixed_arrays: Vec<FixedArrayDef>,
    pub fn_sigs: Vec<FnSigDef>,
    pub brand_defs: Vec<BrandDef>,
    struct_by_sym: HashMap<SymId, StructId>,
    union_by_sym: HashMap<SymId, UnionId>,
}

impl TypeArena {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn brand_def(&self, tag: SymId) -> Option<&BrandDef> {
        self.brand_defs.iter().find(|b| b.tag == tag)
    }

    pub fn intern_fn_sig(&mut self, params: Vec<Ty>, ret: Ty) -> FnSigId {
        self.intern_fn_sig_qual(
            params.into_iter().map(QualTy::plain).collect(),
            QualTy::plain(ret),
        )
    }

    pub fn intern_fn_sig_qual(&mut self, params: Vec<QualTy>, ret: QualTy) -> FnSigId {
        let def = FnSigDef { params, ret };
        if let Some(pos) = self.fn_sigs.iter().position(|s| s == &def) {
            return FnSigId(pos as u32);
        }
        let id = FnSigId(self.fn_sigs.len() as u32);
        self.fn_sigs.push(def);
        id
    }

    #[inline]
    pub fn fn_sig(&self, id: FnSigId) -> &FnSigDef {
        &self.fn_sigs[id.0 as usize]
    }

    pub fn add_struct(&mut self, mut def: StructDef) -> StructId {
        let id = StructId(self.structs.len() as u32);
        def.id = id;
        self.struct_by_sym.insert(def.sym, id);
        self.structs.push(def);
        id
    }

    pub fn add_union(&mut self, mut def: UnionDef) -> UnionId {
        let id = UnionId(self.unions.len() as u32);
        def.id = id;
        self.union_by_sym.insert(def.sym, id);
        self.unions.push(def);
        id
    }

    pub fn intern_fixed_array(&mut self, elem: Ty, len: u16) -> FixedArrayId {
        if let Some(pos) = self
            .fixed_arrays
            .iter()
            .position(|fa| fa.elem == elem && fa.len == len)
        {
            return FixedArrayId(pos as u32);
        }
        let id = FixedArrayId(self.fixed_arrays.len() as u32);
        let (esz, eal) = self.c_size_align(elem);
        let stride = align_up(esz.max(1), eal);
        self.fixed_arrays.push(FixedArrayDef {
            id,
            elem,
            len,
            c_size: stride.saturating_mul(len as u32),
            c_align: eal,
        });
        id
    }

    #[inline]
    pub fn fixed_array_def(&self, id: FixedArrayId) -> &FixedArrayDef {
        &self.fixed_arrays[id.0 as usize]
    }

    pub fn contains_fixed_array(&self, ty: Ty) -> bool {
        match ty {
            Ty::FixedArray(_, _) => true,
            Ty::Struct(sid) => self
                .struct_def(sid)
                .fields
                .iter()
                .any(|f| self.contains_fixed_array(f.ty)),
            Ty::Union(uid) => self
                .union_def(uid)
                .arms
                .iter()
                .any(|a| self.contains_fixed_array(Ty::Struct(a.struct_id))),
            _ => false,
        }
    }

    pub fn contains_simd(&self, ty: Ty) -> bool {
        match ty {
            Ty::Simd(_) => true,
            Ty::Struct(sid) => self
                .struct_def(sid)
                .fields
                .iter()
                .any(|f| self.contains_simd(f.ty)),
            Ty::Union(uid) => self
                .union_def(uid)
                .arms
                .iter()
                .any(|a| self.contains_simd(Ty::Struct(a.struct_id))),
            Ty::FixedArray(fid, _) => self.contains_simd(self.fixed_array_def(fid).elem),
            _ => false,
        }
    }

    pub fn fixed_array_bytes(&self, ty: Ty) -> u32 {
        if self.contains_fixed_array(ty) {
            self.c_size_align(ty).0
        } else {
            0
        }
    }

    /// Snapshot current `TypeArena` lengths for reversible Skolemized checking (`LLP 0020.009 M2.1`).
    pub fn snapshot(&self) -> (usize, usize, usize, usize, usize) {
        (
            self.structs.len(),
            self.unions.len(),
            self.fixed_arrays.len(),
            self.fn_sigs.len(),
            self.brand_defs.len(),
        )
    }

    /// Restore `TypeArena` to a previous `snapshot()` cleanly without leaving dangling Skolem entries.
    pub fn restore_snapshot(&mut self, snap: (usize, usize, usize, usize, usize)) {
        let (ns, nu, nfa, nf, nb) = snap;
        for s in self.structs.drain(ns..) {
            self.struct_by_sym.remove(&s.sym);
        }
        for u in self.unions.drain(nu..) {
            self.union_by_sym.remove(&u.sym);
        }
        self.fixed_arrays.truncate(nfa);
        self.fn_sigs.truncate(nf);
        self.brand_defs.truncate(nb);
    }

    #[inline]
    pub fn lookup_struct(&self, sym: SymId) -> Option<StructId> {
        self.struct_by_sym.get(&sym).copied()
    }

    #[inline]
    pub fn lookup_union(&self, sym: SymId) -> Option<UnionId> {
        self.union_by_sym.get(&sym).copied()
    }

    #[inline]
    pub fn struct_def(&self, id: StructId) -> &StructDef {
        &self.structs[id.0 as usize]
    }

    #[inline]
    pub fn struct_def_mut(&mut self, id: StructId) -> &mut StructDef {
        &mut self.structs[id.0 as usize]
    }

    #[inline]
    pub fn union_def(&self, id: UnionId) -> &UnionDef {
        &self.unions[id.0 as usize]
    }

    pub fn c_size_align(&self, ty: Ty) -> (u32, u32) {
        match ty {
            Ty::Void | Ty::Error => (0, 1),
            Ty::Bool => (1, 1),
            Ty::I32 | Ty::U32 => (4, 4),
            Ty::I53 | Ty::I64 | Ty::U64 | Ty::F64 => (8, 8),
            Ty::Simd(_) => (16, 16),
            Ty::Struct(id) => {
                let s = self.struct_def(id);
                (s.c_size, s.c_align)
            }
            Ty::Union(id) => {
                let u = self.union_def(id);
                (u.c_size, u.c_align)
            }
            Ty::FixedArray(id, _) => {
                let fa = self.fixed_array_def(id);
                (fa.c_size, fa.c_align)
            }
            Ty::TypedArray(_) | Ty::ValueArray(_) | Ty::BytesView | Ty::StrSlice => (16, 8),
            Ty::SlabView(_) => (40, 8),
            Ty::Fn(_) => (8, 8),
        }
    }

    /// Compute deterministic `#[repr(C)]` and `IBSL` v1 layouts for all structs and unions.
    /// Returns any cyclic struct/union ids that violate the acyclic POD invariant.
    pub fn solve_layouts(&mut self) -> Vec<(String, u32)> {
        let n_structs = self.structs.len();
        let n_unions = self.unions.len();
        // 0 = unvisited, 1 = visiting, 2 = done
        let mut s_state = vec![0u8; n_structs];
        let mut u_state = vec![0u8; n_unions];
        let mut cycles = Vec::new();

        for i in 0..n_structs {
            if s_state[i] == 0 {
                self.visit_struct(StructId(i as u32), &mut s_state, &mut u_state, &mut cycles);
            }
        }
        for i in 0..n_unions {
            if u_state[i] == 0 {
                self.visit_union(UnionId(i as u32), &mut s_state, &mut u_state, &mut cycles);
            }
        }
        for i in 0..self.fixed_arrays.len() {
            self.update_fixed_array_layout(FixedArrayId(i as u32));
        }
        cycles
    }

    fn update_fixed_array_layout(&mut self, id: FixedArrayId) {
        let (elem, len) = {
            let fa = &self.fixed_arrays[id.0 as usize];
            (fa.elem, fa.len)
        };
        if let Ty::FixedArray(inner, _) = elem {
            self.update_fixed_array_layout(inner);
        }
        let (esz, eal) = self.c_size_align(elem);
        let stride = align_up(esz.max(1), eal);
        let fa = &mut self.fixed_arrays[id.0 as usize];
        fa.c_size = stride.saturating_mul(len as u32);
        fa.c_align = eal;
    }

    fn visit_ty_deps(
        &mut self,
        owner_name: &str,
        owner_span: u32,
        ty: Ty,
        s_state: &mut [u8],
        u_state: &mut [u8],
        cycles: &mut Vec<(String, u32)>,
    ) {
        match ty {
            Ty::Struct(dep) => match s_state[dep.0 as usize] {
                0 => self.visit_struct(dep, s_state, u_state, cycles),
                1 => cycles.push((owner_name.to_owned(), owner_span)),
                _ => {}
            },
            Ty::Union(dep) => match u_state[dep.0 as usize] {
                0 => self.visit_union(dep, s_state, u_state, cycles),
                1 => cycles.push((owner_name.to_owned(), owner_span)),
                _ => {}
            },
            Ty::FixedArray(fid, _) => {
                let elem = self.fixed_arrays[fid.0 as usize].elem;
                self.visit_ty_deps(owner_name, owner_span, elem, s_state, u_state, cycles);
                self.update_fixed_array_layout(fid);
            }
            _ => {}
        }
    }

    fn visit_struct(
        &mut self,
        id: StructId,
        s_state: &mut [u8],
        u_state: &mut [u8],
        cycles: &mut Vec<(String, u32)>,
    ) {
        s_state[id.0 as usize] = 1;
        let field_tys: Vec<Ty> = self.structs[id.0 as usize]
            .fields
            .iter()
            .map(|f| f.ty)
            .collect();
        let owner_name = self.structs[id.0 as usize].name.clone();
        let owner_span = self.structs[id.0 as usize].span_start;
        for ty in field_tys {
            self.visit_ty_deps(&owner_name, owner_span, ty, s_state, u_state, cycles);
        }

        // Compute #[repr(C)] offsets and IBSL v1 slab offsets (matching crates/ibex-seam/src/slab.rs).
        let mut c_cur = 0u32;
        let mut c_align = 1u32;
        let mut slab_cur = 0u32;
        let mut slab_ok = true;
        let field_count = self.structs[id.0 as usize].fields.len();
        let mut offsets = Vec::with_capacity(field_count);

        for i in 0..field_count {
            let fty = self.structs[id.0 as usize].fields[i].ty;
            let (sz, al) = self.c_size_align(fty);
            c_align = c_align.max(al);
            c_cur = align_up(c_cur, al);
            let c_off = c_cur;
            c_cur += sz;

            let (slab_sz, slab_al) = match fty {
                Ty::F64 => (8u32, 8u32),
                Ty::I32 | Ty::U32 | Ty::Bool => (4u32, 4u32),
                // IBSL v1 SlabFieldKind::Str: (u32 offset, u32 len), align 4, size 8.
                Ty::StrSlice | Ty::BytesView => (8u32, 4u32),
                _ => {
                    slab_ok = false;
                    (0, 1)
                }
            };
            let slab_off = if slab_ok {
                slab_cur = align_up(slab_cur, slab_al);
                let o = slab_cur;
                slab_cur += slab_sz;
                o
            } else {
                0
            };
            offsets.push((c_off, slab_off));
        }

        let s = &mut self.structs[id.0 as usize];
        for (i, (c_off, slab_off)) in offsets.into_iter().enumerate() {
            s.fields[i].c_offset = c_off;
            s.fields[i].slab_offset = slab_off;
        }
        s.c_align = c_align;
        s.c_size = align_up(c_cur.max(1), c_align);
        s.slab_stride = if slab_ok && field_count <= 64 {
            Some(align_up(slab_cur, 8).max(8))
        } else {
            None
        };
        s_state[id.0 as usize] = 2;
    }

    fn visit_union(
        &mut self,
        id: UnionId,
        s_state: &mut [u8],
        u_state: &mut [u8],
        cycles: &mut Vec<(String, u32)>,
    ) {
        u_state[id.0 as usize] = 1;
        let arm_ids: Vec<StructId> = self.unions[id.0 as usize]
            .arms
            .iter()
            .map(|a| a.struct_id)
            .collect();
        let mut max_arm_size = 0u32;
        let mut max_arm_align = 4u32;
        for sid in arm_ids {
            match s_state[sid.0 as usize] {
                0 => self.visit_struct(sid, s_state, u_state, cycles),
                1 => {
                    let u = &self.unions[id.0 as usize];
                    cycles.push((u.name.clone(), u.span_start));
                }
                _ => {}
            }
            let s = &self.structs[sid.0 as usize];
            max_arm_size = max_arm_size.max(s.c_size);
            max_arm_align = max_arm_align.max(s.c_align);
        }
        let payload_off = align_up(4, max_arm_align);
        let u = &mut self.unions[id.0 as usize];
        u.c_align = max_arm_align;
        u.c_size = align_up(payload_off + max_arm_size, max_arm_align);
        u_state[id.0 as usize] = 2;
    }
}

#[inline]
const fn align_up(n: u32, align: u32) -> u32 {
    if align <= 1 {
        n
    } else {
        (n + (align - 1)) & !(align - 1)
    }
}

/// Minimal ambient `ibex-ts.d.ts` prelude for IDE navigation and `tsc` editor affordance.
/// Note: `ibex3c --ibx` is the sole semantic & soundness oracle (LLP 0020 §1).
pub const IBEX_TS_PRELUDE_DTS: &str = r#"// Ibex TS (*.ibx.ts) ambient editor prelude (LLP 0020)
// Note: ibex3c --ibx is the sole soundness & certification oracle.

declare const __ibx_num: unique symbol;
declare const __ibx_out: unique symbol;

type i32 = number & { readonly [__ibx_num]?: "i32" };
type u32 = number & { readonly [__ibx_num]?: "u32" };
type i53 = number & { readonly [__ibx_num]?: "i53" };
type i64 = bigint & { readonly [__ibx_num]?: "i64" };
type u64 = bigint & { readonly [__ibx_num]?: "u64" };
type f64 = number & { readonly [__ibx_num]?: "f64" };
type IntIndex = i32 | u32 | i53;

/** Zero-cost nominal brand type (`IBX1045` rejects cross-brand, unbranded, or arithmetic mixups). */
type Brand<T extends number, Tag extends string> = T & {
  readonly __ibx_brand__: { readonly tag: Tag; readonly base: T };
};

/** Compile-time integer refinement range verified by Tier 1 DBM and enforced at FFI boundaries. */
type Ranged<TOrLo extends number, LoOrHi extends number, Hi extends number = never> =
  ([Hi] extends [never] ? i32 : TOrLo) & {
    readonly __ibx_range__?: [Hi] extends [never]
      ? readonly [TOrLo, LoOrHi]
      : readonly [LoOrHi, Hi];
  };

/** Write-only output buffer view (`IBX1044` rejects reads and non-`Out<T>` forwarding). */
interface OutBuffer<Elem> {
  readonly length: i32;
  readonly [__ibx_out]: Elem;
  [index: number]: Elem;
  subarray(start?: IntIndex, end?: IntIndex): OutBuffer<Elem>;
}

type In<T> = Readonly<T>;
type Out<T> = T extends Float64Array | Float32Array
  ? OutBuffer<f64>
  : T extends BigInt64Array
    ? OutBuffer<i64>
    : T extends BigUint64Array
      ? OutBuffer<u64>
      : T extends Uint32Array
        ? OutBuffer<u32>
        : T extends Int32Array | Int16Array | Uint16Array | Int8Array | Uint8Array
          ? OutBuffer<i32>
          : T;
type InOut<T> = T;

type Unbranded<T> = T extends Brand<number, string> ? never : T;
type ClampReturn<T> = [T] extends [i32]
  ? [T] extends [f64]
    ? number
    : i32
  : [T] extends [u32]
    ? u32
    : [T] extends [i53]
      ? i53
      : [T] extends [f64]
        ? f64
        : number;
declare function brand<B extends Brand<number, string>>(
  x: B["__ibx_brand__"]["base"] & { readonly __ibx_brand__?: B["__ibx_brand__"] },
): B;
declare function checkedBrand<B extends Brand<number, string>>(
  x: B["__ibx_brand__"]["base"] & { readonly __ibx_brand__?: B["__ibx_brand__"] },
  lo: number,
  hi: number,
): B;
declare function unbrand<B extends Brand<number, string>>(x: B): B["__ibx_brand__"]["base"];
declare function clamp<
  X extends number,
  L extends ClampReturn<X>,
  H extends ClampReturn<X> & ClampReturn<L>,
>(
  x: Unbranded<X>,
  lo: Unbranded<L>,
  hi: Unbranded<H>,
): ClampReturn<X> & ClampReturn<L> & ClampReturn<H>;
declare function asBytes(u8: Uint8Array | Bytes): Bytes;

/** Flat, acyclic, deeply readonly POD value record (#[repr(C)]-compatible). */
type Value<T extends Record<string, unknown>> = Readonly<T>;

/** Strictly immutable fixed-length inline value array (`1 <= N <= 256`, `LLP 0020.014`). */
type FixedArray<T, N extends number> = readonly T[] & { readonly length: N };
declare function fixedArray<T, N extends number>(len: N, fill: T): FixedArray<T, N>;
declare function fixedArrayOf<T, const A extends readonly [T, ...T[]]>(...elems: A): FixedArray<T, A["length"]>;
declare function fixedArrayInit<T, N extends number>(len: N, init: (i: i32) => T): FixedArray<T, N>;
declare function fixedArrayWith<T, N extends number>(arr: FixedArray<T, N>, index: IntIndex, value: T): FixedArray<T, N>;

/** Contiguous array of flat POD Value<T> structs (AoS in native, dense array in JS). */
interface ValueArray<T> {
  readonly length: i32;
  [index: number]: T;
  get(index: IntIndex): T;
  set(index: IntIndex, value: T): void;
  push(value: T): i32;
  pop(): T;
  clear(): void;
}
declare const ValueArray: {
  new <T>(initialCapacity?: i32): ValueArray<T>;
};

/** Read-only zero-copy borrow over an 8-byte-aligned IBSL v1 TypedSlab (LLP 0007). */
interface SlabView<Row> {
  readonly length: i32;
  readonly [index: number]: Row;
  at(index: IntIndex): Row;
  rowRev(index: IntIndex): u32;
}

/** Read-only zero-copy borrow over SharedBytes / Uint8Array (LLP 0007). */
interface Bytes {
  readonly length: i32;
  readonly [index: number]: i32;
  slice(start: IntIndex, end: IntIndex): Bytes;
  subarray(start: IntIndex, end?: IntIndex): Bytes;
  eq(other: Bytes | Uint8Array): boolean;
  startsWith(prefix: Bytes | Uint8Array): boolean;
  contains(needle: Bytes | Uint8Array): boolean;
  containsAsciiFold(needle: Bytes | Uint8Array): boolean;
  compare(other: Bytes | Uint8Array): i32;
  hash32(): u32;
}
type BytesView = Bytes;
type StrSlice = Bytes;

/** Checked scalar conversions & trapping-unless-proven integer division/modulo. */
declare function i32(x: number | bigint | boolean): i32;
declare function u32(x: number | bigint | boolean): u32;
declare function i53(x: number | bigint | boolean): i53;
declare function i64(x: number | bigint | boolean): i64;
declare function u64(x: number | bigint | boolean): u64;
declare function f64(x: number | bigint | boolean): f64;
declare function i32Wrap(x: number | bigint): i32;
declare function u32Wrap(x: number | bigint): u32;
declare function i64Wrap(x: number | bigint): i64;
declare function u64Wrap(x: number | bigint): u64;
declare function i64AddWrap(a: i64, b: i64): i64;
declare function i64SubWrap(a: i64, b: i64): i64;
declare function i64MulWrap(a: i64, b: i64): i64;
declare function u64AddWrap(a: u64, b: u64): u64;
declare function u64SubWrap(a: u64, b: u64): u64;
declare function u64MulWrap(a: u64, b: u64): u64;
declare function i64Shl(x: i64, shift: i32 | u32): i64;
declare function i64Shr(x: i64, shift: i32 | u32): i64;
declare function u64Shl(x: u64, shift: i32 | u32): u64;
declare function u64Shr(x: u64, shift: i32 | u32): u64;
declare function u64Rotl(x: u64, shift: i32 | u32): u64;
declare function u64Rotr(x: u64, shift: i32 | u32): u64;
declare function u64Not(x: u64): u64;
declare function clz64(x: u64): i32;
declare function ctz64(x: u64): i32;
declare function popcnt64(x: u64): i32;
declare function f32ToBits(x: f64): u32;
declare function f32FromBits(bits: u32): f64;
declare function f64ToBits(x: f64): u64;
declare function f64FromBits(bits: u64): f64;
declare function f64Hi(x: f64): u32;
declare function f64Lo(x: f64): u32;
declare function f64FromWords(hi: u32, lo: u32): f64;
declare function idiv(a: i32, b: i32): i32;
declare function idiv(a: i53, b: i53): i53;
declare function idiv53(a: i53, b: i53): i53;
declare function udiv(a: u32, b: u32): u32;
declare function imod(a: i32, b: i32): i32;
declare function imod(a: i53, b: i53): i53;
declare function imod53(a: i53, b: i53): i53;
declare function umod(a: u32, b: u32): u32;
declare function checkedDiv(a: i32, b: i32): i32;
declare function checkedDiv(a: i53, b: i53): i53;
declare function checkedMod(a: i32, b: i32): i32;
declare function checkedMod(a: i53, b: i53): i53;
declare function f64TotalCmp(a: f64, b: f64): i32;
type SlabFieldSpec =
  | readonly [string, "f64" | "i32" | "u32" | "bool" | "bytes"]
  | readonly [string, "i32" | "u32", number, number];
declare function openSlab<Row>(
  buf: Uint8Array | Bytes,
  layout?: readonly SlabFieldSpec[],
): SlabView<Row>;
type StructViewFieldKind =
  | "bool"
  | "i8"
  | "u8"
  | "i16"
  | "u16"
  | "i32"
  | "u32"
  | "f32"
  | "i64"
  | "u64"
  | "f64";
type StructViewLayoutEntry = readonly [string, StructViewFieldKind];
type MutableRow<T> = { -readonly [K in keyof T]: T[K] };
interface StructView<Row> {
  readonly length: i32;
  readonly byteLength: i32;
  readonly stride: i32;
  readonly [index: number]: MutableRow<Row>;
  get(index: IntIndex): Row;
  set(index: IntIndex, value: Row): void;
}
declare function openStructView<Row>(
  buf: Uint8Array | In<Uint8Array> | InOut<Uint8Array> | Out<Uint8Array> | Bytes,
  layout: readonly StructViewLayoutEntry[],
): StructView<Row>;
declare function openPackedStructView<Row>(
  buf: Uint8Array | In<Uint8Array> | InOut<Uint8Array> | Out<Uint8Array> | Bytes,
  layout: readonly StructViewLayoutEntry[],
): StructView<Row>;

/** Compile-time SROA-flattened disjoint buffer bundle (`LLP 0020.021 §2`). */
type ViewBundle<T extends Record<string, unknown>> = Readonly<T>;

/** Typed single-element zero-TBAA bump arenas (`LLP 0020.021 §3`). */
interface U8Arena { readonly __ibx_arena?: "u8"; }
interface I32Arena { readonly __ibx_arena?: "i32"; }
interface U32Arena { readonly __ibx_arena?: "u32"; }
interface F64Arena { readonly __ibx_arena?: "f64"; }
declare function openU8Arena(buf: Out<Uint8Array> | InOut<Uint8Array>): U8Arena;
declare function openI32Arena(buf: Out<Int32Array> | InOut<Int32Array>): I32Arena;
declare function openU32Arena(buf: Out<Uint32Array> | InOut<Uint32Array>): U32Arena;
declare function openF64Arena(buf: Out<Float64Array> | InOut<Float64Array>): F64Arena;
declare function arenaAlloc(arena: U8Arena, count: IntIndex): InOut<Uint8Array>;
declare function arenaAlloc(arena: I32Arena, count: IntIndex): InOut<Int32Array>;
declare function arenaAlloc(arena: U32Arena, count: IntIndex): InOut<Uint32Array>;
declare function arenaAlloc(arena: F64Arena, count: IntIndex): InOut<Float64Array>;

declare function subview<T extends Float64Array | Float32Array | BigInt64Array | BigUint64Array | Int32Array | Uint32Array | Int16Array | Uint16Array | Int8Array | Uint8Array | Bytes | OutBuffer<number | bigint>>(buf: T, start: IntIndex, end: IntIndex): T;

type CertProperty =
  | "no-alloc"
  | "bounds-eliminated"
  | "no-indirect-call"
  | "disjoint-buffers"
  | "no-vm-boundary"
  | "no-mutable-global"
  | "terminates"
  | "total"
  | "no-trap"
  | "pure"
  | "bit-exact"
  | "trap-atomic"
  | "finite"
  | "no-io"
  | "recursion-free"
  | "max-stack"
  | `max-stack(${number})`
  | "realtime-audio"
  | "rollback-deterministic"
  | "step-bounded";

/** Executable valid-TS specification & certification intrinsics (checked in --contracts=check, erased in release). */
declare function certify(...properties: CertProperty[]): void;
declare function requires(cond: boolean, label?: string): void;
declare function maxOut(buf: Out<Uint8Array> | InOut<Uint8Array>, minBytes: number): void;
declare function ensures(cond: boolean, label?: string): void;
declare function ensures<T>(pred: (result: T) => boolean, label?: string): void;
declare function invariant(cond: boolean, label?: string): void;
declare function decreases(measure: i32 | u32 | i53): void;
declare function assert(cond: boolean, label?: string): void;
declare function print(...args: readonly (i32 | u32 | i53 | i64 | u64 | f64 | boolean | Bytes)[]): void;
declare function fail(code: i32, message?: string): never;
declare function old<T>(expr: T): T;
declare function result<T = i32>(): T;
declare function forall(lo: i32, hi: i32, pred: (i: i32) => boolean): boolean;
declare function exists(lo: i32, hi: i32, pred: (i: i32) => boolean): boolean;

/** Compile-time UTF-8 byte literals & zero-allocation UTF-8 byte-slice intrinsics. */
declare function bytes(literal: string): Bytes;
declare function strSlice(s: Bytes | Uint8Array, start: IntIndex, end: IntIndex): Bytes;
declare function strEq(a: Bytes | Uint8Array, b: Bytes | Uint8Array): boolean;
declare function strStartsWith(s: Bytes | Uint8Array, prefix: Bytes | Uint8Array): boolean;
declare function strContains(haystack: Bytes | Uint8Array, needle: Bytes | Uint8Array): boolean;
declare function strContainsAsciiFold(haystack: Bytes | Uint8Array, needle: Bytes | Uint8Array): boolean;
declare function strCompare(a: Bytes | Uint8Array, b: Bytes | Uint8Array): i32;
declare function strHash32(s: Bytes | Uint8Array): u32;

/** Bounds-checked little- and big-endian binary codec intrinsics (zero UB in C11 & JS). */
declare function readU16BE(buf: Uint8Array | Bytes, offset: IntIndex): i32;
declare function readI16BE(buf: Uint8Array | Bytes, offset: IntIndex): i32;
declare function readI32BE(buf: Uint8Array | Bytes, offset: IntIndex): i32;
declare function readU32BE(buf: Uint8Array | Bytes, offset: IntIndex): u32;
declare function readF32BE(buf: Uint8Array | Bytes, offset: IntIndex): f64;
declare function readF64BE(buf: Uint8Array | Bytes, offset: IntIndex): f64;
declare function writeU16BE(buf: Uint8Array | Out<Uint8Array>, offset: IntIndex, value: i32): void;
declare function writeI16BE(buf: Uint8Array | Out<Uint8Array>, offset: IntIndex, value: i32): void;
declare function writeI32BE(buf: Uint8Array | Out<Uint8Array>, offset: IntIndex, value: i32): void;
declare function writeU32BE(buf: Uint8Array | Out<Uint8Array>, offset: IntIndex, value: u32): void;
declare function writeF32BE(buf: Uint8Array | Out<Uint8Array>, offset: IntIndex, value: f64): void;
declare function writeF64BE(buf: Uint8Array | Out<Uint8Array>, offset: IntIndex, value: f64): void;
declare function readI64BE(buf: Uint8Array | Bytes, offset: IntIndex): i64;
declare function readU64BE(buf: Uint8Array | Bytes, offset: IntIndex): u64;
declare function writeI64BE(buf: Uint8Array | Out<Uint8Array>, offset: IntIndex, value: i64): void;
declare function writeU64BE(buf: Uint8Array | Out<Uint8Array>, offset: IntIndex, value: u64): void;
declare function readU16LE(buf: Uint8Array | BytesView | StrSlice, offset: IntIndex): i32;
declare function readI16LE(buf: Uint8Array | BytesView | StrSlice, offset: IntIndex): i32;
declare function readI32LE(buf: Uint8Array | BytesView | StrSlice, offset: IntIndex): i32;
declare function readU32LE(buf: Uint8Array | BytesView | StrSlice, offset: IntIndex): u32;
declare function readF32LE(buf: Uint8Array | BytesView | StrSlice, offset: IntIndex): f64;
declare function readF64LE(buf: Uint8Array | BytesView | StrSlice, offset: IntIndex): f64;
declare function writeU16LE(buf: Uint8Array | Out<Uint8Array>, offset: IntIndex, value: i32): void;
declare function writeI16LE(buf: Uint8Array | Out<Uint8Array>, offset: IntIndex, value: i32): void;
declare function writeI32LE(buf: Uint8Array | Out<Uint8Array>, offset: IntIndex, value: i32): void;
declare function writeU32LE(buf: Uint8Array | Out<Uint8Array>, offset: IntIndex, value: u32): void;
declare function writeF32LE(buf: Uint8Array | Out<Uint8Array>, offset: IntIndex, value: f64): void;
declare function writeF64LE(buf: Uint8Array | Out<Uint8Array>, offset: IntIndex, value: f64): void;
declare function readI64LE(buf: Uint8Array | BytesView | StrSlice, offset: IntIndex): i64;
declare function readU64LE(buf: Uint8Array | BytesView | StrSlice, offset: IntIndex): u64;
declare function writeI64LE(buf: Uint8Array | Out<Uint8Array>, offset: IntIndex, value: i64): void;
declare function writeU64LE(buf: Uint8Array | Out<Uint8Array>, offset: IntIndex, value: u64): void;

/** Stateless atomic buffer-formatting intrinsics returning updated byte cursor `i32` (LLP 0020.009 M1.5). */
declare function writeBytes(
  buf: Uint8Array | Out<Uint8Array> | InOut<Uint8Array>,
  offset: IntIndex,
  src: StrSlice | BytesView | Uint8Array,
): i32;
declare function writeI32Dec(
  buf: Uint8Array | Out<Uint8Array> | InOut<Uint8Array>,
  offset: IntIndex,
  value: i32,
): i32;
declare function writeU32Dec(
  buf: Uint8Array | Out<Uint8Array> | InOut<Uint8Array>,
  offset: IntIndex,
  value: u32,
): i32;
declare function writeF64Dec(
  buf: Uint8Array | Out<Uint8Array> | InOut<Uint8Array>,
  offset: IntIndex,
  value: f64,
): i32;
declare function writeJsonStr(
  buf: Uint8Array | Out<Uint8Array> | InOut<Uint8Array>,
  offset: IntIndex,
  src: StrSlice | BytesView | Uint8Array,
): i32;

/** Curried tagged-template UTF-8 & RFC 8259 JSON formatters (LLP 0020.018 §3.2). */
type FmtArg = i32 | u32 | i53 | f64 | boolean | StrSlice | BytesView | Uint8Array;
declare function fmt(
  buf: Uint8Array | Out<Uint8Array> | InOut<Uint8Array>,
  offset: IntIndex,
): (strings: TemplateStringsArray, ...values: readonly FmtArg[]) => i32;
declare function jsonFmt(
  buf: Uint8Array | Out<Uint8Array> | InOut<Uint8Array>,
  offset: IntIndex,
): (strings: TemplateStringsArray, ...values: readonly FmtArg[]) => i32;

/** Compile-time closed-set UTF-8 byte-string dispatch (LLP 0020.018 §3.3). */
declare function matchBytes(
  src: StrSlice | BytesView | Uint8Array | In<Uint8Array> | InOut<Uint8Array>,
  keys: readonly string[],
): i32;
declare function matchBytesRange(
  buf: StrSlice | BytesView | Uint8Array | In<Uint8Array> | InOut<Uint8Array>,
  start: IntIndex,
  end: IntIndex,
  keys: readonly string[],
): i32;

/** Zero-libc shortest-round-trip ASCII decimal float parser (LLP 0020.011). */
type ParseF64Result = Value<{
  readonly ok: boolean;
  readonly value: f64;
  readonly next: i32;
}>;
declare function parseF64(
  buf: BytesView | StrSlice | Uint8Array | In<Uint8Array> | InOut<Uint8Array>,
  start: IntIndex,
  end: IntIndex,
): ParseF64Result;

/** Compile-time read-only constant lookup tables (zero runtime allocation). */
declare function f64Table(values: readonly number[]): Float64Array;
declare function f32Table(values: readonly number[]): Float32Array;
declare function i32Table(values: readonly number[]): Int32Array;
declare function u32Table(values: readonly number[]): Uint32Array;
declare function u8Table(values: readonly number[]): Uint8Array;
/** Compile-time frozen ROM tables evaluated over a fenced bit-exact pure builder (LLP 0020.019). */
declare function comptimeU8Table(len: i32, fill: (out: Out<Uint8Array>) => void): Uint8Array;
declare function comptimeI32Table(len: i32, fill: (out: Out<Int32Array>) => void): Int32Array;
declare function comptimeU32Table(len: i32, fill: (out: Out<Uint32Array>) => void): Uint32Array;
declare function comptimeF64Table(len: i32, fill: (out: Out<Float64Array>) => void): Float64Array;
declare function assertTableRange<T extends Int32Array | Uint32Array | Uint8Array>(
  table: T,
  lo: i32,
  hi: i32,
): T;

/** Portable fixed-width 128-bit SIMD types and intrinsics (internal-only ABI — LLP 0020.013). */
declare const __ibxSimdBrand: unique symbol;
type f32x4 = { readonly [__ibxSimdBrand]: "f32x4" };
type i32x4 = { readonly [__ibxSimdBrand]: "i32x4" };
type u8x16 = { readonly [__ibxSimdBrand]: "u8x16" };
declare function f32x4Splat(x: f64): f32x4;
declare function f32x4Make(a: f64, b: f64, c: f64, d: f64): f32x4;
declare function f32x4Load(buf: Float32Array | In<Float32Array> | InOut<Float32Array>, idx: IntIndex): f32x4;
declare function f32x4Store(buf: Float32Array | Out<Float32Array> | InOut<Float32Array>, idx: IntIndex, v: f32x4): void;
declare function f32x4Lane(v: f32x4, lane: 0 | 1 | 2 | 3): f64;
declare function f32x4Add(a: f32x4, b: f32x4): f32x4;
declare function f32x4Sub(a: f32x4, b: f32x4): f32x4;
declare function f32x4Mul(a: f32x4, b: f32x4): f32x4;
declare function f32x4Div(a: f32x4, b: f32x4): f32x4;
declare function f32x4Neg(a: f32x4): f32x4;
declare function f32x4Abs(a: f32x4): f32x4;
declare function f32x4Sqrt(a: f32x4): f32x4;
declare function f32x4Min(a: f32x4, b: f32x4): f32x4;
declare function f32x4Max(a: f32x4, b: f32x4): f32x4;
declare function f32x4Sum(v: f32x4): f64;
declare function i32x4Splat(x: i32): i32x4;
declare function i32x4Make(a: i32, b: i32, c: i32, d: i32): i32x4;
declare function i32x4Load(buf: Int32Array | In<Int32Array> | InOut<Int32Array>, idx: IntIndex): i32x4;
declare function i32x4Store(buf: Int32Array | Out<Int32Array> | InOut<Int32Array>, idx: IntIndex, v: i32x4): void;
declare function i32x4Lane(v: i32x4, lane: 0 | 1 | 2 | 3): i32;
declare function i32x4AddWrap(a: i32x4, b: i32x4): i32x4;
declare function i32x4SubWrap(a: i32x4, b: i32x4): i32x4;
declare function i32x4MulWrap(a: i32x4, b: i32x4): i32x4;
declare function i32x4NegWrap(a: i32x4): i32x4;
declare function i32x4And(a: i32x4, b: i32x4): i32x4;
declare function i32x4Or(a: i32x4, b: i32x4): i32x4;
declare function i32x4Xor(a: i32x4, b: i32x4): i32x4;
declare function i32x4Min(a: i32x4, b: i32x4): i32x4;
declare function i32x4Max(a: i32x4, b: i32x4): i32x4;
declare function i32x4Eq(a: i32x4, b: i32x4): i32x4;
declare function i32x4Lt(a: i32x4, b: i32x4): i32x4;
declare function i32x4Select(mask: i32x4, a: i32x4, b: i32x4): i32x4;
declare function u8x16Splat(x: i32 | u32): u8x16;
declare function u8x16Load(buf: Uint8Array | In<Uint8Array> | InOut<Uint8Array> | BytesView | StrSlice, idx: IntIndex): u8x16;
declare function u8x16Store(buf: Uint8Array | Out<Uint8Array> | InOut<Uint8Array>, idx: IntIndex, v: u8x16): void;
declare function u8x16Lane(v: u8x16, lane: IntIndex): i32;
declare function u8x16AddWrap(a: u8x16, b: u8x16): u8x16;
declare function u8x16SubWrap(a: u8x16, b: u8x16): u8x16;
declare function u8x16And(a: u8x16, b: u8x16): u8x16;
declare function u8x16Or(a: u8x16, b: u8x16): u8x16;
declare function u8x16Xor(a: u8x16, b: u8x16): u8x16;
declare function u8x16Eq(a: u8x16, b: u8x16): u8x16;
declare function u8x16Lt(a: u8x16, b: u8x16): u8x16;
declare function u8x16Select(mask: u8x16, a: u8x16, b: u8x16): u8x16;
declare function u8x16Bitmask(v: u8x16): u32;
/** Branch-prediction hints (identity in JS/Wasm; `__builtin_expect` in C11; transparent to DBM). */
declare function likely(cond: boolean): boolean;
declare function unlikely(cond: boolean): boolean;
/** Compress one 64-byte big-endian block `src[offset..offset+64)` into FIPS 180-4 SHA-256 `state[0..8)`. */
declare function sha256CompressBlock(state: Uint32Array | InOut<Uint32Array>, src: Uint8Array | In<Uint8Array> | InOut<Uint8Array> | BytesView | StrSlice, offset: IntIndex): void;
"#;
