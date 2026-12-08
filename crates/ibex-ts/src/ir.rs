//! Compact, flat, strongly-typed intermediate representation (`TypedIR`) for Ibex TS.
//!
//! Preserves counted loops and explicit buffer/slab indexing so `certify.rs` can prove
//! `bounds-eliminated` and `disjoint-buffers` and `emit_c.rs` can directly emit hoisted
//! raw-pointer `restrict` loops without guessing from flattened CFGs.
//!
//! @ref LLP 0020#4-architecture--implementation-plan-cratesibex-ts — TypedIR design

use crate::types::{FixedArrayId, FnId, Interner, ParamMode, StructId, SymId, TaKind, Ty, TypeArena, UnionId, ValueElem};

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct LocalId(pub u32);

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct GlobalId(pub u32);

/// Bitmask of inline `// @ibx:require(...)` certification assertions on a function or loop.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub struct CertReq {
    pub no_alloc: bool,
    pub bounds_eliminated: bool,
    pub no_indirect_call: bool,
    pub disjoint_buffers: bool,
    pub no_vm_boundary: bool,
    pub no_mutable_global: bool,
    pub total: bool,
    pub no_trap: bool,
    pub pure: bool,
    pub bit_exact: bool,
    pub trap_atomic: bool,
    pub finite: bool,
    pub recursion_free: bool,
    /// Optional transitive call-DAG compiled stack cap in bytes (`max-stack` / `max-stack(N)`,
    /// verified post-codegen via `clang -fstack-usage` on C11 and `.wasm`, `LLP 0020.015`).
    pub max_stack_bytes: Option<u32>,
    /// Forbid transitive ambient I/O (`console.log` / `print`, `IBX2022`, `LLP 0020.015`).
    pub no_io: bool,
    /// Per-step boundedness for `function*` state machines (`LLP 0020.022 §3.2`).
    pub step_bounded: bool,
}

impl CertReq {
    pub const fn any(self) -> bool {
        self.no_alloc
            || self.bounds_eliminated
            || self.no_indirect_call
            || self.disjoint_buffers
            || self.no_vm_boundary
            || self.no_mutable_global
            || self.total
            || self.no_trap
            || self.pure
            || self.bit_exact
            || self.trap_atomic
            || self.finite
            || self.recursion_free
            || self.max_stack_bytes.is_some()
            || self.no_io
            || self.step_bounded
    }

    pub fn merge_from(&mut self, other: Self) {
        self.no_alloc |= other.no_alloc;
        self.bounds_eliminated |= other.bounds_eliminated;
        self.no_indirect_call |= other.no_indirect_call;
        self.disjoint_buffers |= other.disjoint_buffers;
        self.no_vm_boundary |= other.no_vm_boundary;
        self.no_mutable_global |= other.no_mutable_global;
        self.total |= other.total;
        self.no_trap |= other.no_trap;
        self.pure |= other.pure;
        self.bit_exact |= other.bit_exact;
        self.trap_atomic |= other.trap_atomic;
        self.finite |= other.finite;
        self.recursion_free |= other.recursion_free;
        self.max_stack_bytes = match (self.max_stack_bytes, other.max_stack_bytes) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        };
        self.no_io |= other.no_io;
        self.step_bounded |= other.step_bounded;
    }
}

/// How executable specification intrinsics (`requires`/`ensures`/`invariant`/`decreases`/`assert`) lower.
/// @ref LLP 0020.025#5-pillar-4--bounded---falsify-step-cap--boundary-default-fork-c — Boundary default contract mode
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub enum ContractMode {
    /// Erase all contracts in release codegen (conservatively retains defensive checks on `requires`-dependent ops).
    Erase,
    /// Retain `requires(...)` as entry traps on exported FFI boundaries; erase internal contracts and unlock full Tier-1 elision.
    #[default]
    Boundary,
    /// Lower all contracts (including `old()` snapshots and bounded `forall`/`exists`) as live runtime checks.
    Check,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum ContractKind {
    Requires,
    Ensures,
    Invariant,
    Decreases,
    Assert,
}

#[derive(Clone, Debug)]
pub struct LocalDecl {
    pub id: LocalId,
    pub name: String,
    pub sym: SymId,
    pub ty: Ty,
    pub is_const: bool,
    pub is_param: bool,
    pub is_readonly: bool,
    pub param_mode: ParamMode,
    /// Optional inclusive integer refinement bounds from `Ranged<Lo, Hi>` / `Ranged<T, Lo, Hi>`.
    pub range: Option<(i128, i128)>,
    /// Optional nominal brand tag (`Brand<T, "Tag">`).
    pub brand: Option<SymId>,
    /// `true` when this parameter was lambda-lifted from an outer lexical scope (`LLP 0020.009 M1.3`).
    pub is_capture: bool,
    /// If carved from a typed `BumpArena`, records `(parent_buf_local, straight_line_site_id)`
    /// for parent-rooted pairwise disjointness in `certify_alias` (`LLP 0020.021 §3.3`).
    pub arena_origin: Option<(LocalId, u32)>,
}

#[derive(Clone, Debug)]
pub struct GlobalDecl {
    pub id: GlobalId,
    pub name: String,
    pub sym: SymId,
    pub ty: Ty,
    pub is_const: bool,
    pub exported: bool,
    pub is_readonly: bool,
    pub range: Option<(i128, i128)>,
    pub brand: Option<SymId>,
    pub init: Expr,
    pub span: u32,
}

/// One affine term inside an executable `maxOut(out, expr)` capacity bound (`LLP 0020.019 §3.3`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MaxOutTerm {
    /// Length of a parameter buffer (`param.length`).
    ParamLen {
        param_idx: usize,
        param_name: String,
        coeff: u64,
    },
    /// Non-negative integer scalar parameter (`param`).
    ParamScalar {
        param_idx: usize,
        param_name: String,
        param_ty: Ty,
        coeff: u64,
    },
}

/// Flattened buffer field belonging to an exported `ViewBundle<T>` parameter (`LLP 0020.021 §2`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BundleFieldMeta {
    pub path: Vec<String>,
    pub flat_param_idx: usize,
    pub ty: Ty,
    pub mode: ParamMode,
}

/// Exported `ViewBundle<T>` parameter metadata for C11/Rust/JS/Wasm/Seam/spec-lock (`LLP 0020.021 §2.3`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BundleParamMeta {
    pub name: String,
    pub type_name: String,
    pub logical_param_idx: usize,
    pub flat_start: usize,
    pub flat_len: usize,
    pub fields: Vec<BundleFieldMeta>,
}

/// Compiled `function*` state-machine wrapper metadata (`LLP 0020.022 §2.1`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenSmMeta {
    pub name: String,
    pub exported: bool,
    pub frame_bytes: u32,
    pub start_fn: String,
    pub next_fn: String,
    pub step_struct: StructId,
    pub yield_ty: Ty,
    pub ret_ty: Ty,
    pub next_ty: Ty,
    pub env_param_names: Vec<String>,
    pub scalar_param_names: Vec<String>,
    pub orig_param_order: Vec<(String, bool)>,
}

/// Canonical affine capacity bound declared by `maxOut(out, expr)` (`LLP 0020.019 §3.3`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MaxOutSpec {
    pub out_param_idx: usize,
    pub out_param_name: String,
    pub constant: u64,
    pub terms: Vec<MaxOutTerm>,
    pub span: u32,
}

#[derive(Clone, Debug)]
pub struct Function {
    pub id: FnId,
    pub name: String,
    pub sym: SymId,
    pub exported: bool,
    pub params: Vec<LocalId>,
    pub ret_ty: Ty,
    /// Optional inclusive integer refinement bounds on the return value (`Ranged<Lo, Hi>`).
    pub ret_range: Option<(i128, i128)>,
    /// Optional nominal brand tag on the return value (`Brand<T, "Tag">`).
    pub ret_brand: Option<SymId>,
    /// Byte offset inside the function body immediately after `{` (or leading `certify`/`requires`) for `RepairPacket` anchors.
    pub body_open_brace_end: u32,
    pub locals: Vec<LocalDecl>,
    pub body: Vec<Stmt>,
    pub req: CertReq,
    /// Entry-time `&mut` buffer exclusivity pairs `(mut_param, other_buf_param)` populated by `certify.rs`
    /// and enforced identically at function entry in C11 and JS (LLP 0020.001 §2.2).
    pub entry_exclusivity_pairs: Vec<(LocalId, LocalId)>,
    /// Pairs of buffer params proven disjoint at entry (either via `entry_exclusivity_pairs` on exports
    /// or propagated from all callers on internal helpers — LLP 0020.005 G6).
    pub guaranteed_disjoint_pairs: Vec<(LocalId, LocalId)>,
    /// Per-parameter transitive write flags populated by `certify.rs` (for `&mut [T]` vs `&[T]` Rust FFI).
    pub written_params: Vec<bool>,
    /// `true` when Tier 1 assumed unverified `requires(...)` preconditions on this function.
    /// Under `ContractMode::Erase`, emitters MUST NOT trust `unchecked` flags when this is set!
    pub unchecked_depends_on_requires: bool,
    /// `true` when this non-exported function's `requires(...)` preconditions were statically
    /// discharged at every reachable call site under `ContractMode::Boundary` (all exported entry
    /// points enforce `requires(...)` at runtime). Never consulted under `ContractMode::Erase`.
    /// @ref LLP 0020.025#2-pillar-1--sound-transitive-boundary-verified-callee-elision — transitive boundary callee elision
    pub unchecked_ok_under_boundary: bool,
    /// `true` for monomorphized HOF / generic function specializations (`LLP 0020.009 M1.3/M2.1`).
    pub is_monomorph_clone: bool,
    /// `true` for synthetic arrow callback functions lowered from inline arrows (`LLP 0020.009 M1.3`).
    pub is_synthetic_cb: bool,
    /// `true` for non-exported functions reachable ONLY from `comptime*Table` builders (stripped
    /// by `dead_prune` even under `PruneRoots::EntryAll`, `LLP 0020.019 §3.1C`).
    pub is_comptime_only: bool,
    /// Certified affine output-buffer capacity contracts declared via `maxOut(out, expr)` (`LLP 0020.019 §3.3`).
    pub max_out_specs: Vec<MaxOutSpec>,
    /// Exported `ViewBundle<T>` parameter metadata (`LLP 0020.021 §2.3`).
    pub bundle_params: Vec<BundleParamMeta>,
    /// Source template symbol for monomorphized clones (used by `--spec-lock` and `RepairPacket`).
    pub source_template_sym: Option<SymId>,
    pub span: u32,
}

/// Canonical pre-monomorph theorem surface of a higher-order or generic function template
/// (`LLP 0020.009 M1.3/M2.1`), locked by `--spec-lock` with worst-tier aggregation across live clones.
#[derive(Clone, Debug)]
pub struct TemplateSpecSurface {
    pub name: String,
    pub sym: SymId,
    pub exported: bool,
    pub signature: String,
    pub facets: Vec<String>,
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
    pub hints: Vec<String>,
    pub file: String,
    pub line: u32,
    pub col: u32,
}

#[derive(Clone, Debug)]
pub struct Module {
    pub filename: String,
    pub interner: Interner,
    pub types: TypeArena,
    pub globals: Vec<GlobalDecl>,
    pub functions: Vec<Function>,
    /// Canonical pre-monomorph theorem surfaces for HOF and generic function templates.
    pub template_specs: Vec<TemplateSpecSurface>,
    /// Compiled `function*` state machines for JS/SEAM generator shim emission (`LLP 0020.022`).
    pub gen_sms: Vec<GenSmMeta>,
}

impl Module {
    #[inline]
    pub fn func(&self, id: FnId) -> &Function {
        &self.functions[id.0 as usize]
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    UShr,
    Eq,
    Neq,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum UnOp {
    Neg,
    Not,
    BitNot,
    Likely,
    Unlikely,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum IntDivOp {
    CheckedIdiv,
    CheckedUdiv,
    CheckedImod,
    CheckedUmod,
    CheckedI53Div,
    CheckedI53Mod,
    CheckedI64Div,
    CheckedI64Mod,
    CheckedU64Div,
    CheckedU64Mod,
}

/// Explicit 64-bit wrapping arithmetic and shift/rotate binary ops (`LLP 0020.016`).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum Wrap64Op {
    Add,
    Sub,
    Mul,
    Shl,
    Shr,
    Rotl,
    Rotr,
}

/// Explicit 64-bit unary bit operations (`LLP 0020.016`): `u64Not`, `clz64`, `ctz64`, `popcnt64`.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum Bit64UnOp {
    Not,
    Clz,
    Ctz,
    Popcnt,
}

/// Canonical IEEE-754 float bit-reinterpretation intrinsics (`LLP 0020.016 §4`).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum FloatBitsOp {
    F32ToBits,
    F32FromBits,
    F64ToBits,
    F64FromBits,
    F64Hi,
    F64Lo,
    F64FromWords,
}

impl FloatBitsOp {
    pub const fn arity(self) -> usize {
        match self {
            Self::F64FromWords => 2,
            _ => 1,
        }
    }

    pub const fn ret_ty(self) -> Ty {
        match self {
            Self::F32ToBits | Self::F64Hi | Self::F64Lo => Ty::U32,
            Self::F64ToBits => Ty::U64,
            Self::F32FromBits | Self::F64FromBits | Self::F64FromWords => Ty::F64,
        }
    }
}

/// Scalar conversion policy: `Checked` traps on out-of-range/NaN (discharged by Tier 1 when proven),
/// `Wrap` performs explicit JS-style modular conversion (`| 0`, `>>> 0`, or lossless widening).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum CastMode {
    Wrap,
    Checked { unchecked: bool },
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum BinaryKind {
    U16,
    I16,
    I32,
    U32,
    I64,
    U64,
    F32,
    F64,
    U16BE,
    I16BE,
    I32BE,
    U32BE,
    I64BE,
    U64BE,
    F32BE,
    F64BE,
}

impl BinaryKind {
    pub const fn is_le(self) -> bool {
        matches!(
            self,
            Self::U16
                | Self::I16
                | Self::I32
                | Self::U32
                | Self::I64
                | Self::U64
                | Self::F32
                | Self::F64
        )
    }

    pub const fn byte_width(self) -> u32 {
        match self {
            Self::U16 | Self::I16 | Self::U16BE | Self::I16BE => 2,
            Self::I32 | Self::U32 | Self::F32 | Self::I32BE | Self::U32BE | Self::F32BE => 4,
            Self::I64 | Self::U64 | Self::F64 | Self::I64BE | Self::U64BE | Self::F64BE => 8,
        }
    }

    pub const fn val_ty(self) -> Ty {
        match self {
            Self::U32 | Self::U32BE => Ty::U32,
            Self::I64 | Self::I64BE => Ty::I64,
            Self::U64 | Self::U64BE => Ty::U64,
            Self::U16 | Self::I16 | Self::I32 | Self::U16BE | Self::I16BE | Self::I32BE => Ty::I32,
            Self::F32 | Self::F64 | Self::F32BE | Self::F64BE => Ty::F64,
        }
    }

    pub const fn c_read_helper(self) -> &'static str {
        match self {
            Self::U16 => "ibx_read_u16_le",
            Self::I16 => "ibx_read_i16_le",
            Self::I32 => "ibx_read_i32_le",
            Self::U32 => "ibx_read_u32_le",
            Self::I64 => "ibx_read_i64_le",
            Self::U64 => "ibx_read_u64_le",
            Self::F32 => "ibx_read_f32_le",
            Self::F64 => "ibx_read_f64_le",
            Self::U16BE => "ibx_read_u16_be",
            Self::I16BE => "ibx_read_i16_be",
            Self::I32BE => "ibx_read_i32_be",
            Self::U32BE => "ibx_read_u32_be",
            Self::I64BE => "ibx_read_i64_be",
            Self::U64BE => "ibx_read_u64_be",
            Self::F32BE => "ibx_read_f32_be",
            Self::F64BE => "ibx_read_f64_be",
        }
    }

    pub const fn c_write_helper(self) -> &'static str {
        match self {
            Self::U16 => "ibx_write_u16_le",
            Self::I16 => "ibx_write_i16_le",
            Self::I32 => "ibx_write_i32_le",
            Self::U32 => "ibx_write_u32_le",
            Self::I64 => "ibx_write_i64_le",
            Self::U64 => "ibx_write_u64_le",
            Self::F32 => "ibx_write_f32_le",
            Self::F64 => "ibx_write_f64_le",
            Self::U16BE => "ibx_write_u16_be",
            Self::I16BE => "ibx_write_i16_be",
            Self::I32BE => "ibx_write_i32_be",
            Self::U32BE => "ibx_write_u32_be",
            Self::I64BE => "ibx_write_i64_be",
            Self::U64BE => "ibx_write_u64_be",
            Self::F32BE => "ibx_write_f32_be",
            Self::F64BE => "ibx_write_f64_be",
        }
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum StrOp {
    Eq,
    StartsWith,
    Contains,
    ContainsAsciiFold,
    Compare,
    Hash32,
}

impl StrOp {
    pub const fn arity(self) -> usize {
        match self {
            Self::Hash32 => 1,
            _ => 2,
        }
    }

    pub const fn ret_ty(self) -> Ty {
        match self {
            Self::Eq | Self::StartsWith | Self::Contains | Self::ContainsAsciiFold => Ty::Bool,
            Self::Compare => Ty::I32,
            Self::Hash32 => Ty::U32,
        }
    }
}

#[derive(Clone, Debug)]
pub enum ConstTableData {
    F64(Vec<f64>),
    F32(Vec<f32>),
    I32(Vec<i32>),
    U32(Vec<u32>),
    U8(Vec<u8>),
}

impl ConstTableData {
    pub const fn ta_kind(&self) -> TaKind {
        match self {
            Self::F64(_) => TaKind::F64,
            Self::F32(_) => TaKind::F32,
            Self::I32(_) => TaKind::I32,
            Self::U32(_) => TaKind::U32,
            Self::U8(_) => TaKind::U8,
        }
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum MathOp {
    Sqrt,
    Abs,
    Floor,
    Ceil,
    Trunc,
    Min,
    Max,
    Imul,
    Clz32,
    Fround,
    F64TotalCmp,
    // 1-ULP approximate transcendentals (excluded from bit-exact differential gate):
    Sin,
    Cos,
    Tan,
    Exp,
    Log,
    Pow,
}

impl MathOp {
    pub const fn is_bit_exact(self) -> bool {
        !matches!(
            self,
            Self::Sin | Self::Cos | Self::Tan | Self::Exp | Self::Log | Self::Pow
        )
    }

    pub const fn arity(self) -> usize {
        match self {
            Self::Min | Self::Max | Self::Imul | Self::Pow | Self::F64TotalCmp => 2,
            _ => 1,
        }
    }
}

/// Stateless buffer-formatting builtin kind (`LLP 0020.009 M1.5`, `LLP 0020.018 §3.1`).
/// @ref LLP 0020.018#31-verifier--bufformatwrite-core-extensions — U32Dec & JsonStr atomic writers
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum BufFormatKind {
    Bytes,
    I32Dec,
    U32Dec,
    F64Dec,
    JsonStr,
}

impl BufFormatKind {
    pub const fn max_bytes(self) -> Option<u32> {
        match self {
            Self::Bytes | Self::JsonStr => None,
            Self::I32Dec => Some(11),
            Self::U32Dec => Some(10),
            Self::F64Dec => Some(25),
        }
    }
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub ty: Ty,
    pub span: u32,
    /// First-class nominal brand tag (`Brand<T, "Tag">`), tracked directly on the expression node (LLP 0020.007 §2.1).
    pub brand: Option<SymId>,
    pub kind: ExprKind,
}

impl Expr {
    #[inline]
    pub fn unbranded(ty: Ty, span: u32, kind: ExprKind) -> Self {
        Self {
            ty,
            span,
            brand: None,
            kind,
        }
    }

    #[inline]
    pub fn branded(ty: Ty, span: u32, kind: ExprKind, brand: Option<SymId>) -> Self {
        Self {
            ty,
            span,
            brand,
            kind,
        }
    }
}

/// Portable fixed-width SIMD expression operations (`LLP 0020.013`).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum SimdOp {
    F32x4Splat,
    F32x4Make,
    F32x4Add,
    F32x4Sub,
    F32x4Mul,
    F32x4Div,
    F32x4Neg,
    F32x4Abs,
    F32x4Sqrt,
    F32x4Min,
    F32x4Max,
    F32x4Sum,
    F32x4Lane(u8),
    I32x4Splat,
    I32x4Make,
    I32x4AddWrap,
    I32x4SubWrap,
    I32x4MulWrap,
    I32x4NegWrap,
    I32x4And,
    I32x4Or,
    I32x4Xor,
    I32x4Min,
    I32x4Max,
    I32x4Eq,
    I32x4Lt,
    I32x4Select,
    I32x4Lane(u8),
    U8x16Splat,
    U8x16AddWrap,
    U8x16SubWrap,
    U8x16And,
    U8x16Or,
    U8x16Xor,
    U8x16Eq,
    U8x16Lt,
    U8x16Select,
    U8x16Lane(u8),
    U8x16Bitmask,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    LitF64(f64),
    LitI32(i32),
    LitU32(u32),
    LitI53(i64),
    LitI64(i64),
    LitU64(u64),
    LitBool(bool),
    Local(LocalId),
    Global(GlobalId),
    Bin {
        op: BinOp,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    /// Exact-or-trap integer arithmetic (`+`, `-`, `*`) for `i32`, `u32`, `i53`.
    /// Traps on overflow unless `unchecked` is proved by Tier 1/Farkas; `spec_exact` marks
    /// mathematical integer arithmetic inside contracts (`requires`/`ensures`/`invariant`).
    I53Bin {
        op: BinOp,
        left: Box<Expr>,
        right: Box<Expr>,
        unchecked: bool,
        spec_exact: bool,
    },
    Un {
        op: UnOp,
        arg: Box<Expr>,
    },
    Cast {
        to: Ty,
        arg: Box<Expr>,
        mode: CastMode,
    },
    IntDiv {
        op: IntDivOp,
        left: Box<Expr>,
        right: Box<Expr>,
        unchecked: bool,
    },
    Math {
        op: MathOp,
        args: Vec<Expr>,
    },
    /// Explicit 64-bit wrapping arithmetic / shift / rotate (`LLP 0020.016`).
    Wrap64Bin {
        op: Wrap64Op,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    /// Explicit 64-bit unary bit operations (`u64Not`, `clz64`, `ctz64`, `popcnt64`, `LLP 0020.016`).
    Bit64Un {
        op: Bit64UnOp,
        arg: Box<Expr>,
    },
    /// Canonical IEEE-754 float bit-reinterpretation (`LLP 0020.016 §4`).
    FloatBits {
        op: FloatBitsOp,
        args: Vec<Expr>,
    },
    Ternary {
        cond: Box<Expr>,
        then_expr: Box<Expr>,
        else_expr: Box<Expr>,
    },
    Call {
        callee: FnId,
        args: Vec<Expr>,
    },
    StructLit {
        struct_id: StructId,
        /// Field values in struct declaration order.
        fields: Vec<Expr>,
        /// Optional source evaluation order of field indices when source order differs from layout order (`LLP 0020.009 M1.2`).
        eval_order: Vec<usize>,
    },
    UnionLit {
        union_id: UnionId,
        arm_tag: i32,
        struct_id: StructId,
        /// Payload fields in arm struct declaration order.
        fields: Vec<Expr>,
        /// Optional source evaluation order of field indices when source order differs from layout order (`LLP 0020.009 M1.2`).
        eval_order: Vec<usize>,
    },
    FieldGet {
        base: Box<Expr>,
        struct_id: StructId,
        field_idx: usize,
    },
    UnionTag {
        base: Box<Expr>,
        union_id: UnionId,
    },
    UnionFieldGet {
        base: Box<Expr>,
        union_id: UnionId,
        arm_tag: i32,
        struct_id: StructId,
        field_idx: usize,
    },
    IndexGet {
        buf: Box<Expr>,
        index: Box<Expr>,
        /// Set to `true` by `certify.rs` when enclosed in a `bounds-eliminated` loop on `buf`.
        unchecked: bool,
    },
    LengthGet {
        buf: Box<Expr>,
    },
    /// Zero-copy `slab.at(index).field` (direct offset load on Native & JS).
    /// When `range` is `Some((lo, hi))`, both C11 and JS enforce an O(1) trap on out-of-range external slab bytes.
    SlabAtField {
        slab: Box<Expr>,
        struct_id: StructId,
        index: Box<Expr>,
        field_idx: usize,
        unchecked: bool,
        range: Option<(i128, i128)>,
    },
    /// Zero-copy `slab.rowRev(index)` (u32 low bits of row_rev).
    SlabRowRev {
        slab: Box<Expr>,
        index: Box<Expr>,
        unchecked: bool,
    },
    /// Open an `IBSL` v1 `TypedSlab` from a `Uint8Array` / `BytesView` with O(1) header check.
    OpenSlab {
        struct_id: StructId,
        bytes: Box<Expr>,
    },
    NewTypedArray {
        kind: TaKind,
        len: Box<Expr>,
        /// Set to `true` by `stack_promote.rs` when eligible for zero-alloc stack promotion (`LLP 0020.014`).
        stack_promoted: bool,
    },
    /// Immutable inline `FixedArray<T, N>` from `fixedArrayOf(e0, e1, ...)` (`LLP 0020.014`).
    FixedArrayLit {
        fa_id: FixedArrayId,
        elems: Vec<Expr>,
    },
    /// Immutable inline `FixedArray<T, N>` from `fixedArray<T, N>(N, fill)` (`LLP 0020.014`).
    FixedArrayRepeat {
        fa_id: FixedArrayId,
        fill: Box<Expr>,
    },
    /// Immutable inline `FixedArray<T, N>` from `fixedArrayInit<T, N>(N, (i) => expr)` (`LLP 0020.014`).
    FixedArrayInit {
        fa_id: FixedArrayId,
        iv: LocalId,
        body: Box<Expr>,
    },
    /// Functional single-slot update `fixedArrayWith(arr, index, value)` returning a modified copy
    /// (`LLP 0020.019 §3.2`). Traps `IBX_TRAP_BOUNDS` unless `unchecked` is discharged by Tier-1 DBM.
    FixedArrayWith {
        fa_id: FixedArrayId,
        base: Box<Expr>,
        index: Box<Expr>,
        value: Box<Expr>,
        unchecked: bool,
    },
    NewValueArray {
        elem: ValueElem,
        initial_cap: Box<Expr>,
    },
    ValueArrayPush {
        arr: Box<Expr>,
        value: Box<Expr>,
    },
    /// Pop and return the last POD element from a `ValueArray<T>` (traps `IBX_TRAP_BOUNDS` when empty).
    ValueArrayPop {
        arr: Box<Expr>,
    },
    /// Reset a `ValueArray<T>` length to 0 without deallocating capacity (`no-trap`).
    ValueArrayClear {
        arr: Box<Expr>,
    },
    /// Pure numeric `clamp(val, lo, hi)` across `i32`/`u32`/`i53`/`f64` (LLP 0020.007 §2.3).
    /// Traps `IBX_TRAP_CONTRACT` if `!(lo <= hi)` unless `unchecked` is discharged by Tier 1 DBM.
    Clamp {
        val: Box<Expr>,
        lo: Box<Expr>,
        hi: Box<Expr>,
        unchecked: bool,
    },
    /// Compile-time UTF-8 byte literal (`bytes("...")`).
    BytesLit(Vec<u8>),
    /// Zero-copy bounds-checked byte subslice `strSlice(base, start, end)`.
    /// @ref LLP 0020.018#31-verifier--bufformatwrite-core-extensions — DBM-discharged unchecked flag
    StrSlice {
        base: Box<Expr>,
        start: Box<Expr>,
        end: Box<Expr>,
        unchecked: bool,
    },
    /// Zero-copy bounds-checked TypedArray subview `buf.subarray(start, end)` / `subview(buf, start, end)`.
    Subarray {
        base: Box<Expr>,
        start: Box<Expr>,
        end: Box<Expr>,
        unchecked: bool,
    },
    /// Zero-allocation byte-string intrinsic (`strEq`, `strContains`, `strContainsAsciiFold`, etc.).
    StrOp {
        op: StrOp,
        args: Vec<Expr>,
    },
    /// Bounds-checked little-endian binary read (`readU32LE(buf, off)` etc.).
    BinaryRead {
        kind: BinaryKind,
        buf: Box<Expr>,
        offset: Box<Expr>,
        unchecked: bool,
    },
    /// Stateless atomic buffer formatting builtin returning new byte cursor `(offset + written) as i32`
    /// (`writeBytes`, `writeI32Dec`, `writeF64Dec` — `LLP 0020.009 M1.5`).
    BufFormatWrite {
        kind: BufFormatKind,
        buf: Box<Expr>,
        offset: Box<Expr>,
        value: Box<Expr>,
        unchecked: bool,
    },
    /// Zero-libc Eisel-Lemire + exact decimal `f64` parser (`parseF64(buf, start, end)` — `LLP 0020.011`).
    /// Returns `ParseF64Result` (`{ ok: boolean, value: f64, next: i32 }`).
    ParseF64 {
        buf: Box<Expr>,
        start: Box<Expr>,
        end: Box<Expr>,
        unchecked: bool,
    },
    /// Portable fixed-width SIMD vector load (`f32x4Load`, `i32x4Load`, `u8x16Load` — `LLP 0020.013`).
    SimdLoad {
        kind: crate::types::SimdKind,
        buf: Box<Expr>,
        index: Box<Expr>,
        unchecked: bool,
    },
    /// Portable fixed-width SIMD value operation (`LLP 0020.013`).
    SimdOp {
        op: SimdOp,
        args: Vec<Expr>,
    },
    /// Compile-time constant lookup table (`f64Table([...])` etc., zero runtime allocation).
    ConstTable(ConstTableData),
    /// Pre-folding compile-time table evaluated post-monomorphization into `ConstTable` (`LLP 0020.019 §3.1C`).
    ComptimeTable {
        kind: TaKind,
        len: u32,
        fill_fn: FnId,
        assert_range: Option<(i128, i128)>,
    },
    /// Compile-time function reference passed to a monomorphized helper parameter (eliminated before certify).
    FnRef(FnId),
    /// Pre-monomorph read-only capturing callback passed directly to a `Ty::Fn` parameter
    /// (guaranteed erased by `monomorphize_module` before `certify_module` — `LLP 0020.009 M1.3`).
    Closure {
        fn_id: FnId,
        captures: Vec<Expr>,
    },
    /// Call to a compile-time function parameter `cmp(a, b)` (monomorphized into `Call` before certify).
    CallParam {
        param: LocalId,
        args: Vec<Expr>,
    },
    /// Entry-state value snapshot inside `ensures(...)` / `invariant(...)` (`old(expr)`).
    Old(Box<Expr>),
    /// Return-value reference inside `ensures(...)` (`result()`).
    ResultVal,
    /// Bounded decidable quantifier `forall(lo, hi, (i) => pred)` / `exists(lo, hi, (i) => pred)`.
    Quantifier {
        is_forall: bool,
        var: LocalId,
        lo: Box<Expr>,
        hi: Box<Expr>,
        body: Box<Expr>,
    },
    /// Refinement `Ranged<Lo, Hi>` check emitted by `brand<Target>(expr)` (static-only, `runtime_checked: false`)
    /// or `checkedBrand<Target>(expr)` (runtime-checked unless statically discharged by the no-requires pass).
    RangedCheck {
        expr: Box<Expr>,
        lo: i128,
        hi: i128,
        runtime_checked: bool,
        unchecked: bool,
    },
}

/// Identifies a local or global buffer variable for bounds-elimination & aliasing proofs.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum BufRef {
    Local(LocalId),
    Global(GlobalId),
}

/// Certified optimization metadata attached to a counted `for` loop by `certify.rs`.
#[derive(Clone, Debug, Default)]
pub struct LoopCert {
    pub bounds_eliminated: bool,
    pub no_alloc: bool,
    pub no_indirect_call: bool,
    pub disjoint_buffers: bool,
    pub no_vm_boundary: bool,
    /// Buffers whose indexing `buf[iv + c]` is statically proven within `0..buf.length`
    /// (guarded once before the loop if `limit` is not literally `buf.length` or `max_off > 0`).
    pub hoisted_bufs: Vec<BufRef>,
    /// Maximum constant non-negative stencil offset `c` in `buf[iv + c]` for each buffer in `hoisted_bufs`.
    pub hoisted_max_off: Vec<u32>,
    /// Parallel to `hoisted_bufs`: `true` when Tier 1 DBM proved the pre-loop guard is redundant (`0 <= lim/init + extra <= buf.len`).
    pub hoisted_guard_proved: Vec<bool>,
    /// Pairs of `(written_buf, other_buf)` that need a pre-loop runtime overlap check
    /// to unlock the `restrict`-qualified vectorizable fast loop.
    pub alias_guard_pairs: Vec<(BufRef, BufRef)>,
    /// Writable buffers eligible for `restrict` qualification inside the fast loop.
    pub restrict_bufs: Vec<BufRef>,
}

/// Canonical counted `for (let iv = 0; iv < limit; iv += step)` loop.
#[derive(Clone, Debug)]
pub struct CountedFor {
    pub iv: LocalId,
    pub iv_ty: Ty,
    pub init: Expr,
    pub limit: Expr,
    /// If `limit` is literally `buf.length`, records `Some(buf_ref)`.
    pub limit_buf: Option<BufRef>,
    pub inclusive: bool,
    pub step: i32,
    pub body: Vec<Stmt>,
    pub req: CertReq,
    pub cert: LoopCert,
    /// Byte offset immediately after `{` of the loop body when braced (`None` for brace-less single-stmt loops).
    pub body_open_brace_end: Option<u32>,
    pub span: u32,
}

#[derive(Clone, Debug)]
pub struct UnionSwitchArm {
    pub tag: i32,
    pub struct_id: StructId,
    pub body: Vec<Stmt>,
}

#[derive(Clone, Debug)]
pub enum Stmt {
    Let {
        local: LocalId,
        init: Expr,
        span: u32,
    },
    Assign {
        local: LocalId,
        value: Expr,
        span: u32,
    },
    IndexAssign {
        buf: Expr,
        index: Expr,
        value: Expr,
        unchecked: bool,
        span: u32,
    },
    BinaryWrite {
        kind: BinaryKind,
        buf: Expr,
        offset: Expr,
        value: Expr,
        unchecked: bool,
        span: u32,
    },
    /// Portable fixed-width SIMD store (`f32x4Store`, `i32x4Store`, `u8x16Store` — `LLP 0020.013`).
    SimdStore {
        kind: crate::types::SimdKind,
        buf: Expr,
        index: Expr,
        value: Expr,
        unchecked: bool,
        span: u32,
    },
    /// Hardware-accelerated FIPS 180-4 SHA-256 64-byte block compression (`sha256CompressBlock`).
    Sha256CompressBlock {
        state: Expr,
        src: Expr,
        offset: Expr,
        unchecked: bool,
        span: u32,
    },
    If {
        cond: Expr,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
        then_braced: bool,
        else_braced: bool,
        span: u32,
    },
    While {
        cond: Expr,
        body: Vec<Stmt>,
        req: CertReq,
        body_open_brace_end: Option<u32>,
        span: u32,
    },
    ForCounted(CountedFor),
    SwitchUnion {
        scrutinee: LocalId,
        union_id: UnionId,
        arms: Vec<UnionSwitchArm>,
        default_body: Vec<Stmt>,
        has_default: bool,
        span: u32,
    },
    SwitchInt {
        scrutinee: Expr,
        arms: Vec<(i32, Vec<Stmt>)>,
        default_body: Vec<Stmt>,
        /// Set by Tier 1 DBM when `default_body` is empty and all values in the scrutinee's
        /// bounded interval `[lo, hi]` are covered by explicit `case` arms (`LLP 0020.009 M1.4`).
        exhaustive_proved: bool,
        span: u32,
    },
    Return {
        value: Option<Expr>,
        span: u32,
    },
    Break {
        span: u32,
    },
    Continue {
        span: u32,
    },
    ExprStmt {
        expr: Expr,
        span: u32,
    },
    Print {
        args: Vec<Expr>,
        span: u32,
    },
    /// Executable specification statement (`requires`, `ensures`, `invariant`, `decreases`, `assert`).
    Contract {
        kind: ContractKind,
        cond: Expr,
        label: Option<String>,
        span: u32,
    },
    /// Deliberate user domain failure (`fail(code, msg?)`), routing through `IBX_TRAP_USER` / `RangeError`.
    Fail {
        code: Expr,
        msg: Option<String>,
        span: u32,
    },
}
