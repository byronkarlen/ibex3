//! `#[repr(C)]` ABI shared verbatim between Rust (`ibex-vm`) and C (`src/dispatch.c`).
//!
//! Every struct size and field offset here is verified by compile-time assertions in both
//! Rust (`const _: ()`) and C (`_Static_assert`).
//!
//! @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — Rust/C interpreter ABI and PIC layout

use ibex_value::{HeapPtr32, SmallValue, Value};

pub const PIC_EMPTY: u32 = 0;
pub const PIC_OWN_INLINE: u32 = 1;
pub const PIC_OWN_OVERFLOW: u32 = 2;
pub const PIC_PROTO_INLINE: u32 = 3;
pub const PIC_ABSENT: u32 = 4;
pub const PIC_ADD_INLINE: u32 = 5;
pub const PIC_PROTO_OVERFLOW: u32 = 6;
pub const PIC_REGEXP_LAST_INDEX: u32 = 7;
pub const PIC_COLL_SIZE: u32 = 8;
pub const PIC_DATAVIEW_BYTE_LEN: u32 = 9;
pub const PIC_OWN_GETTER: u32 = 10;
pub const PIC_PROTO_GETTER: u32 = 11;
pub const PIC_TA_BYTE_LEN: u32 = 12;
pub const PIC_TA_BYTE_OFFSET: u32 = 13;
pub const PIC_TA_BUFFER: u32 = 14;
pub const PIC_AB_BYTE_LEN: u32 = 15;
pub const PIC_ARRAY_LEN_PUT: u32 = 16;
pub const PIC_ADD_OVERFLOW: u32 = 17;
pub const PIC_OWN_SETTER: u32 = 18;
pub const PIC_PROTO_SETTER: u32 = 19;

/// Synthetic PIC shape IDs for non-`ObjectCell` prototype method caches (must match `dispatch_abi.h`).
pub const SYNTH_SHAPE_STRING: u32 = 0xFFFF_FF01;
pub const SYNTH_SHAPE_ARRAY: u32 = 0xFFFF_FF02;
pub const SYNTH_SHAPE_MAP: u32 = 0xFFFF_FF03;
pub const SYNTH_SHAPE_SET: u32 = 0xFFFF_FF04;
pub const SYNTH_SHAPE_REGEXP: u32 = 0xFFFF_FF05;
pub const SYNTH_SHAPE_FUNCTION: u32 = 0xFFFF_FF06;
pub const SYNTH_SHAPE_PROMISE: u32 = 0xFFFF_FF07;
pub const SYNTH_SHAPE_TYPED_ARRAY: u32 = 0xFFFF_FF08;
pub const SYNTH_SHAPE_ARRAY_BUFFER: u32 = 0xFFFF_FF09;
pub const SYNTH_SHAPE_WEAKMAP: u32 = 0xFFFF_FF0A;
pub const SYNTH_SHAPE_NUMBER: u32 = 0xFFFF_FF0B;
pub const SYNTH_SHAPE_BOOLEAN: u32 = 0xFFFF_FF0C;
pub const SYNTH_SHAPE_SYMBOL: u32 = 0xFFFF_FF0D;

/// Single polymorphic inline cache entry (16 bytes).
#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct PicEntry {
    /// Expected receiver `shape_id` (`0` = empty slot).
    pub shape_id: u32,
    /// For `PIC_ADD_INLINE`: target `shape_id`. For `PIC_PROTO_INLINE`: holder `HeapPtr32`.
    pub aux_u32: u32,
    /// Slot index (inline or overflow).
    pub slot: u32,
    /// Low 8 bits = `PIC_*` kind; upper 24 bits = `proto_epoch` (for proto/absent checks).
    pub kind_epoch: u32,
}

impl PicEntry {
    #[inline(always)]
    pub const fn pack_kind_epoch(kind: u32, epoch: u32) -> u32 {
        (kind & 0xff) | (epoch << 8)
    }
}

/// 4-entry inline cache (64 bytes = 1 cache line).
#[repr(C, align(64))]
#[derive(Copy, Clone, Debug, Default)]
pub struct Pic4 {
    pub entries: [PicEntry; 4],
}

/// Direct-mapped dynamic `obj[str_key]` cache entry (16 bytes).
#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct ByValEntry {
    pub shape_id: u32,
    pub key_str: u32,
    /// Low 24 bits = inline slot index; upper 8 bits = `PIC_OWN_INLINE` (1) or `PIC_ADD_INLINE` (5).
    pub slot_kind: u32,
    /// For `PIC_ADD_INLINE`: target `shape_id`.
    pub new_shape_id: u32,
}

/// 24-byte megamorphic `GetById` cache entry (cleared on GC / proto_epoch bump).
#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct MegaGetEntry {
    pub shape_id: u32,
    pub mod_key: u32,
    pub aux_u32: u32,
    pub slot: u32,
    pub kind_epoch: u32,
    pub pad: u32,
}

/// Fast leaf `CapTable` entry kinds (`LLP 0007.001` §2.2 & `LLP 0007.002` §2.2, lockstep with `dispatch_abi.h`).
pub const CAP_FAST_NONE: u32 = 0;
pub const CAP_FAST_F64_1: u32 = 1;
pub const CAP_FAST_F64_2: u32 = 2;
pub const CAP_FAST_F64_3: u32 = 3;
pub const CAP_FAST_F64_4: u32 = 4;
/// Direct register-ABI pure-`f64` leaves returning a raw NaN-boxed `u64` (`()`, `bool`, `Option<f64>`, `i32`, `u32`).
///
/// @ref LLP 0007.005#1-inline-getglobalbyid-cap_fast_f64_val_14-and-top-level-math-unary-fast-path — direct register multi-return CapFast
pub const CAP_FAST_F64_VAL_1: u32 = 5;
pub const CAP_FAST_F64_VAL_2: u32 = 6;
pub const CAP_FAST_F64_VAL_3: u32 = 7;
pub const CAP_FAST_F64_VAL_4: u32 = 8;
/// Direct register-ABI `(&str, ...)` leaves returning a raw NaN-boxed `u64` (UTF-8 guaranteed).
///
/// @ref LLP 0007.008#1-register-abi-str--capfast-leaves-abirs-dispatch_abih-dispatch_fast_inlineh-dispatch_nativec-fast_host_descrs — direct register string-arg CapFast
pub const CAP_FAST_STR_VAL_1: u32 = 9;
pub const CAP_FAST_STR_F64_VAL: u32 = 10;
pub const CAP_FAST_STR_F64_2_VAL: u32 = 11;
/// Direct register-ABI `(&str) -> &str | Option<&str> | String | Option<String>` leaf (`LLP 0007.009` §2).
pub const CAP_FAST_STR_RET_1: u32 = 12;
/// Flag bit marking a packed generic descriptor in `CapFastEntry::kind_arity` (`LLP 0007.002` §2.2).
pub const CAP_FAST_FLAG_DESC: u32 = 1 << 16;
/// Flag bit marking a string-returning descriptor leaf (`LLP 0007.003` §3.1; trampoline receives `VmState *`).
pub const CAP_FAST_FLAG_RET_STR: u32 = 1 << 12;
pub const CAP_ARG_F64: u32 = 0;
pub const CAP_ARG_STR: u32 = 1;
pub const CAP_ARG_BYTES: u32 = 2;
pub const CAP_FAST_MAX_STR_BYTES: u32 = 65_536;

/// Pack arity (`0..=4`) and 2-bit per-argument kinds into a `CapFastEntry::kind_arity` descriptor.
#[inline(always)]
pub const fn pack_cap_fast_desc(arity: u32, arg_kinds: [u32; 4]) -> u32 {
    CAP_FAST_FLAG_DESC
        | (arity & 7)
        | ((arg_kinds[0] & 3) << 4)
        | ((arg_kinds[1] & 3) << 6)
        | ((arg_kinds[2] & 3) << 8)
        | ((arg_kinds[3] & 3) << 10)
}

/// Pack a string-returning `CapFastEntry::kind_arity` descriptor (`CAP_FAST_FLAG_RET_STR`).
#[inline(always)]
pub const fn pack_cap_fast_desc_str(arity: u32, arg_kinds: [u32; 4]) -> u32 {
    pack_cap_fast_desc(arity, arg_kinds) | CAP_FAST_FLAG_RET_STR
}

/// 16-byte C-ABI argument slot passed to generic descriptor fast leaves (`LLP 0007.002` §2.2).
#[repr(C)]
#[derive(Copy, Clone)]
pub union CapFastArgPayload {
    pub f: f64,
    pub ptr: *const u8,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub struct CapFastArg {
    pub u: CapFastArgPayload,
    pub len: u32,
    pub flags: u32,
}

/// 24-byte kernel-owned C-ABI fast leaf entry mirrored in lockstep with `CapTable::callbacks`.
///
/// Cleared synchronously (`fn_ptr = null`, `gen_tag = 0`) on `CapTable::{revoke, revoke_all, sweep_unmarked, clear}`.
///
/// @ref LLP 0007.001#22-design-unified-capfastentry-inside-captable-no-new-builtinid — kernel CapFastEntry ABI
#[repr(C)]
#[derive(Copy, Clone, Debug)]
pub struct CapFastEntry {
    pub fn_ptr: *const core::ffi::c_void,
    pub ctx: *mut core::ffi::c_void,
    pub kind_arity: u32,
    pub gen_tag: u32,
}

impl CapFastEntry {
    pub const EMPTY: Self = Self {
        fn_ptr: core::ptr::null(),
        ctx: core::ptr::null_mut(),
        kind_arity: CAP_FAST_NONE,
        gen_tag: 0,
    };
}

/// 32-byte (64-bit) C-visible RegExp fast-path metadata entry (`kind`: 0=none, 1=single ASCII class,
/// 2=anchored first-ASCII reject, 3=single ASCII literal byte, ..., 9=anchored ASCII literal set).
#[repr(C)]
#[derive(Copy, Clone, Debug)]
pub struct RegExpFastEntry {
    pub mask_lo: u64,
    pub mask_hi: u64,
    pub kind: u32,
    pub aux: u32,
    pub lit_ptr: *const u8,
}

impl Default for RegExpFastEntry {
    fn default() -> Self {
        Self { mask_lo: 0, mask_hi: 0, kind: 0, aux: 0, lit_ptr: core::ptr::null() }
    }
}

// SAFETY: `lit_ptr` either is null or points to immutable `Arc<[u8]>` bytes owned by `RegExpCache`.
unsafe impl Send for RegExpFastEntry {}
unsafe impl Sync for RegExpFastEntry {}

/// 24-byte direct-mapped cache entry for C fast-path `RegExp(patStr, flagsStr)` literal allocation.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct RegExpCtorEntry {
    pub pat_str: u32,
    pub flags_str: u32,
    pub src_str: u32,
    pub compiled_id: u32,
    pub flags: u32,
    pub pad: u32,
}

/// 72-byte direct-mapped C cache entry for `ForInKeys` / `Object.keys` on clean non-dict shapes (<= 16 keys).
#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct ForInCacheEntry {
    pub shape_id: u32,
    pub count: u32,
    pub keys: [u32; 16],
}

/// 24-byte direct-mapped C cache entry for `Object.assign(dst, src)` (`LLP 0007.016` §2.3).
///
/// @ref LLP 0007.016#23-c-fast-path-for-objectassign-abirs-dispatch_abih-dispatch_fast_extrac-object_fastrs-vmrs-realm_templaters — ObjectAssignEntry layout
#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct ObjectAssignEntry {
    pub dst_shape: u32,
    pub src_shape: u32,
    pub out_shape: u32,
    /// `(proto_epoch << 8) | (count & 0xff)`.
    pub epoch_count: u32,
    pub dst_slots: [u8; 8],
}

/// 16-entry shape-keyed zero-FFI `instanceof` cache (`LLP 0023`).
pub const INSTANCEOF_CACHE_LEN: usize = 16;

#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct InstanceOfEntry {
    pub rhs_props_shape: u32,
    pub proto_epoch: u32,
    pub proto_slot: u16,
    pub flags: u16,
    pub pad: u32,
}

/// Native AOT function signature compiled by `ibex-aot` and invoked via `FuncExecMeta::aot_fn`.
///
/// @ref LLP 0004#settled-decisions-post-blind-panel — IbexAotFn calling convention
pub type IbexAotFn = unsafe extern "C" fn(*mut VmState, *mut CallFrame, *mut u64) -> i32;

/// Current AOT ABI version verified at module registration time.
pub const IBEX_AOT_ABI_VERSION: u32 = 3;

/// Maximum native C-stack recursion depth for AOT functions (protects 512 KiB iOS stacks).
pub const AOT_MAX_DEPTH: u32 = 256;

/// Compact runtime descriptor for one compiled `.ibc` function (48 bytes on 64-bit).
#[repr(C)]
#[derive(Copy, Clone, Debug)]
pub struct FuncExecMeta {
    /// Pointer to verified bytecode stream (`null` until lazy `verify_function` succeeds).
    pub code: *const u8,
    /// Pointer to this function's mutable `Pic4` side table.
    pub ics: *mut Pic4,
    /// Pointer to this function's f64 constant pool (module-wide).
    pub consts: *const f64,
    /// Optional ahead-of-time compiled native entry point (`None` = interpreted `.ibc`).
    pub aot_fn: Option<IbexAotFn>,
    pub num_regs: u16,
    pub num_params: u16,
    pub num_upvalues: u16,
    pub num_ics: u16,
    pub flags: u16,
    pub pad0: u16,
    pub pad1: u32,
}

impl Default for FuncExecMeta {
    fn default() -> Self {
        Self {
            code: core::ptr::null(),
            ics: core::ptr::null_mut(),
            consts: core::ptr::null(),
            aot_fn: None,
            num_regs: 0,
            num_params: 0,
            num_upvalues: 0,
            num_ics: 0,
            flags: 0,
            pad0: 0,
            pad1: 0,
        }
    }
}

/// Pre-materialized object literal template for inline `NewObjectWithBuffer` (24 bytes).
#[repr(C)]
#[derive(Copy, Clone, Debug)]
pub struct ObjTmplEntry {
    /// Pointer to pre-packed `SmallValue` array (`slot_count` entries).
    pub slots: *const SmallValue,
    pub shape_id: u32,
    pub inline_cap: u16,
    pub slot_count: u16,
    pub alloc_bytes: u32,
    pub ready: u32,
}

impl Default for ObjTmplEntry {
    fn default() -> Self {
        Self {
            slots: core::ptr::null(),
            shape_id: 0,
            inline_cap: 0,
            slot_count: 0,
            alloc_bytes: 0,
            ready: 0,
        }
    }
}

/// Pre-materialized all-numeric array literal template for inline `NewArrayWithBuffer` (24 bytes).
#[repr(C)]
#[derive(Copy, Clone, Debug)]
pub struct ArrTmplEntry {
    /// Pointer to pre-materialized `f64` elements (`elem_count` entries).
    pub doubles: *const f64,
    pub elem_count: u32,
    pub cap: u32,
    pub da_bytes: u32,
    /// `1` = inline PackedDouble template ready; `2` = fallback to slow path (mixed/large).
    pub ready: u32,
}

impl Default for ArrTmplEntry {
    fn default() -> Self {
        Self {
            doubles: core::ptr::null(),
            elem_count: 0,
            cap: 0,
            da_bytes: 0,
            ready: 0,
        }
    }
}

/// Uniform call frame header (64 bytes) — preserved cleanly for a future JIT seam.
///
/// @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — uniform CallFrame seam
/// @ref LLP 0010#layer-0-vm--compiler-prerequisites-ibex-heap-ibex-bc-ibex-vm-ibex-compile-ibex-aot — true CallFrame::argc
#[repr(C)]
#[derive(Copy, Clone, Debug)]
pub struct CallFrame {
    pub saved_ip: *const u8,
    pub saved_regs: *mut u64,
    pub saved_ics: *mut Pic4,
    pub regs: *mut u64,
    pub closure: Value,
    pub this_val: Value,
    pub fn_id: u32,
    pub num_regs: u16,
    pub dst_reg: u8,
    pub call_len: u8,
    pub argc: u32,
    /// Defining `LoadedModule` index in bits `0..31` plus `CALL_FRAME_CONSTRUCT_FLAG` in bit 31
    /// (`0` bytes added; enables OOM-safe stack capture without heap derefs AND fast construct returns).
    ///
    /// @ref LLP 0014.000#21-zero-byte-callframemod_id--oom-safe-stack-capture — CallFrame.mod_id
    pub mod_id: u32,
}

/// Bit 31 of `CallFrame::mod_id` marks fast-path `new Ctor(...)` frames so `Ret`/`RetUndef`
/// and `new.target` avoid an extra CallFrame field while preserving `module_id()` in bits `0..30`.
/// Bit 30 marks fast-path `super(...)` frames so `GetNewTarget` walks to the enclosing `new` frame.
pub const CALL_FRAME_CONSTRUCT_FLAG: u32 = 0x8000_0000;
pub const CALL_FRAME_SUPER_FLAG: u32 = 0x4000_0000;
pub const CALL_FRAME_MOD_ID_MASK: u32 = 0x3fff_ffff;

impl CallFrame {
    #[inline(always)]
    pub const fn module_id(&self) -> u32 {
        self.mod_id & CALL_FRAME_MOD_ID_MASK
    }

    #[inline(always)]
    pub const fn is_construct(&self) -> bool {
        (self.mod_id & CALL_FRAME_CONSTRUCT_FLAG) != 0
    }

    #[inline(always)]
    pub const fn is_super_call(&self) -> bool {
        (self.mod_id & CALL_FRAME_SUPER_FLAG) != 0
    }
    /// All-zero inactive frame so `vec![CallFrame::zeroed(); N]` uses OS demand-zeroed pages!
    #[inline(always)]
    pub const fn zeroed() -> Self {
        Self {
            saved_ip: core::ptr::null(),
            saved_regs: core::ptr::null_mut(),
            saved_ics: core::ptr::null_mut(),
            regs: core::ptr::null_mut(),
            closure: Value(0),
            this_val: Value(0),
            fn_id: 0,
            num_regs: 0,
            dst_reg: 0,
            call_len: 0,
            argc: 0,
            mod_id: 0,
        }
    }
}

impl Default for CallFrame {
    fn default() -> Self {
        Self {
            saved_ip: core::ptr::null(),
            saved_regs: core::ptr::null_mut(),
            saved_ics: core::ptr::null_mut(),
            regs: core::ptr::null_mut(),
            closure: Value::UNDEFINED,
            this_val: Value::UNDEFINED,
            fn_id: 0,
            num_regs: 0,
            dst_reg: 0,
            call_len: 0,
            argc: 0,
            mod_id: 0,
        }
    }
}

/// Flat C-side `ObjectRest(407)` shape-transition cache entry (32 bytes, cleared on GC / proto_epoch).
///
/// @ref LLP 0007.022#23-c-objectrest407-shape-transition-cache--guarded-arrayprototypereduce-inlining-abirs-dispatch_abih-vmrs-realm_templaters-iter_opsrs-dispatch_callincc-dispatch_fast_w18c-array_hof_inliners — ObjectRestEntry ABI
#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct ObjectRestEntry {
    pub src_shape: u32,
    pub out_shape: u32,
    pub excl: [u32; 3],
    pub out_icap: u16,
    pub excl_cnt: u8,
    pub copy_cnt: u8,
    pub src_slots: [u8; 8],
}

/// Flat C-side `SetGeneratorProto(503)` cache entry (24 bytes, cleared on GC / proto_epoch).
///
/// @ref LLP 0007.023#23-pure-c-setgeneratorproto503-64-entry-cache-abirs-dispatch_abih-vmrs-realm_templaters-es2024_opsrs-fast_paths_w18rs-dispatch_callincc-dispatch_fast_w18c — GenProtoEntry ABI
#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct GenProtoEntry {
    pub props_shape: u32,
    pub old_iter_shape: u32,
    pub proto_slot: u32,
    pub target_proto: u32,
    pub new_iter_shape: u32,
    pub proto_epoch: u32,
}

/// Flat C-side microtask staging entry for fulfilled/primitive `AwaitPromiseThen(572)` (16 bytes).
///
/// @ref LLP 0007.021#25-pure-c-microtask-staging-queue-for-fulfilled-awaitpromisethen572-abirs-dispatch_abih-vmrs-promisers-dispatch_fast_w18c-dispatch_callincc — CMicrotaskJob ABI
#[repr(C)]
#[derive(Copy, Clone, Debug)]
pub struct CMicrotaskJob {
    pub callback: Value,
    pub arg: Value,
}

impl Default for CMicrotaskJob {
    fn default() -> Self {
        Self {
            callback: Value::UNDEFINED,
            arg: Value::UNDEFINED,
        }
    }
}

/// Result status returned from `ibex_dispatch_enter`.
pub const DISPATCH_OK: i32 = 0;
pub const DISPATCH_THROW: i32 = 1;
pub const DISPATCH_OOM: i32 = 2;
pub const DISPATCH_BUDGET: i32 = 3;
pub const DISPATCH_VERIFY_ERR: i32 = 4;

/// Hot VM execution state passed by pointer into `dispatch.c`.
/// 16-byte direct-mapped cache entry for `PrivateBrandGet(brand, target)` -> inline slot.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct PrivBrandEntry {
    pub brand_shape: u32,
    pub target_shape: u32,
    pub slot: u32,
    pub pad: u32,
}

/// 40-byte flat mirror of `BoundCallback::BoundFn` (0..=2 preset args) for C dispatch.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct BoundFnFast {
    pub target: u64,
    pub this_arg: u64,
    pub arg0: u64,
    pub arg1: u64,
    /// `0` = inactive; `1..=3` encodes `n_preset + 1` (0, 1, or 2 preset args).
    pub tag: u32,
    pub pad: u32,
}

#[repr(C)]
pub struct VmState {
    /// Opaque pointer back to Rust `Vm`.
    pub vm_ptr: *mut core::ffi::c_void,
    /// Base pointer of the contiguous 32-bit heap cage.
    pub cage_base: *mut u8,
    /// Nursery bump pointer (byte offset from `cage_base`).
    pub nursery_ptr: u32,
    pub nursery_start: u32,
    pub nursery_end: u32,
    pub nursery_size: u32,
    /// Current active frame pointer inside `frames`.
    pub fp: *mut CallFrame,
    /// Base of `frames` array.
    pub frames_base: *mut CallFrame,
    /// Exclusive end of `frames` array.
    pub frames_end: *mut CallFrame,
    /// Frame floor for the current `ibex_dispatch_enter` invocation (supports re-entrant calls).
    pub entry_fp: *mut CallFrame,
    /// Base and exclusive end of contiguous 64-bit register stack.
    pub reg_stack_base: *mut u64,
    pub reg_stack_end: *mut u64,
    /// Current module function execution metadata table.
    pub funcs: *mut FuncExecMeta,
    pub num_funcs: u32,
    /// Monotonic prototype mutation epoch (invalidates prototype/absent PICs in O(1)).
    pub proto_epoch: u32,
    /// Pre-materialized object literal templates for current module.
    pub obj_tmpls: *mut ObjTmplEntry,
    pub num_obj_tmpls: u32,
    /// Root empty object shape id (`shape_id = 1`).
    pub empty_shape_id: u32,
    /// Cached intrinsics for inline allocation & global loads.
    pub global_obj: HeapPtr32,
    pub object_proto: HeapPtr32,
    pub array_proto: HeapPtr32,
    pub function_proto: HeapPtr32,
    /// Pending exception value when `status == DISPATCH_THROW`.
    pub exception: Value,
    /// Return value when `status == DISPATCH_OK`.
    pub return_val: Value,
    /// Status code (`DISPATCH_*`).
    pub status: i32,
    /// Cooperative fuel remaining across budget refills.
    pub fuel_remaining: u32,
    /// Set to 1 if `IBEX_GC_STRESS=1` so `dispatch.c` always routes allocs through Rust GC.
    pub gc_stress: u32,
    pub pad0: u32,
    /// Current IP saved before slow-path calls (for exception handler lookup).
    pub cur_ip: *const u8,
    /// Module string table / f64 consts pointers.
    pub consts: *const f64,
    /// Pre-interned `typeof` result string pointers (zero-alloc inline `TypeOf`!).
    /// Order: 0=undefined, 1=object, 2=boolean, 3=number, 4=string, 5=symbol, 6=bigint, 7=function.
    pub typeof_strs: [HeapPtr32; 8],
    /// Deterministic fuel accounting & resumable pause state.
    pub fuel_remaining_u64: u64,
    pub fuel_spent: u64,
    pub fuel_slice_granted: u32,
    pub fuel_budget_left: u32,
    pub paused_regs: *mut u64,
    pub paused_ics: *mut Pic4,
    /// Cached materialized module string pointers (`HeapPtr32::NULL` if not yet allocated).
    pub mod_strings: *const HeapPtr32,
    pub num_mod_strings: u32,
    pub pad1: u32,
    /// 64-entry direct-mapped dynamic `obj[str_key]` caches (cleared on GC / proto_epoch bump).
    pub by_val_get: *mut ByValEntry,
    pub by_val_put: *mut ByValEntry,
    /// Pre-materialized numeric array literal templates for inline `NewArrayWithBuffer`.
    pub arr_tmpls: *mut ArrTmplEntry,
    pub num_arr_tmpls: u32,
    /// Current native AOT recursion depth (guarded at `AOT_MAX_DEPTH = 256` -> `RangeError`).
    pub aot_depth: u32,
    /// Active loaded module index (`ClosureCell::module_id`) bound into `funcs`/`consts`/`mod_strings`.
    pub cur_module_id: u32,
    /// Pointer to 128-entry single-char ASCII string singleton table (`HeapPtr32::NULL` if unpopulated).
    pub ascii_chars: *const HeapPtr32,
    pub map_proto: HeapPtr32,
    pub set_proto: HeapPtr32,
    pub regexp_proto: HeapPtr32,
    pub dataview_shape_id: u32,
    /// 256-entry direct-mapped megamorphic `GetById` cache (cleared on GC / proto_epoch bump).
    pub mega_get: *mut MegaGetEntry,
    /// 4-entry cache mapping closure `props` object `shape_id` -> inline `.prototype` slot for fast C `OP_CONSTRUCT`.
    pub ctor_proto_shapes: [u32; 4],
    pub ctor_proto_slots: [u32; 4],
    /// C-visible RegExp fast-path table indexed by `RegExpCell::header.extra` (`compiled_id`).
    pub regexp_fast: *const RegExpFastEntry,
    pub num_regexp_fast: u32,
    /// Cached `proto_epoch` where `Array.prototype[Symbol.iterator]` was verified unmodified.
    pub fast_array_valid_epoch: u32,
    /// Cached `proto_epoch` where core built-in prototypes have no `Symbol.toStringTag`.
    pub to_string_tag_clean_epoch: u32,
    pub iter_obj_shape: u32,
    /// Cached `[object ...]` result strings (0=Undefined,1=Null,2=Boolean,3=Number,4=String,5=Array,6=Function,7=Object).
    pub obj_to_str: [HeapPtr32; 8],
    pub iter_result_shape: u32,
    pub promise_proto: HeapPtr32,
    pub priv_brand_cache: *mut PrivBrandEntry,
    pub iter_protos: [HeapPtr32; 3],
    pub array_buffer_proto: HeapPtr32,
    pub weakmap_proto: HeapPtr32,
    pub empty_str: HeapPtr32,
    pub null_proto_shape_id: u32,
    /// Cached `proto_epoch` where `Array.prototype` & `Object.prototype` have no accessors for fast `push`.
    pub array_push_clean_epoch: u32,
    pub obj_len_shapes: [u32; 4],
    pub obj_len_slots: [u32; 4],
    /// Kernel-owned External Pointer Table (`LLP 0015` `T1b`) outside the guest VA cage.
    pub ept_entries: *const ibex_heap::EptEntry,
    pub arena_ept_entries: *const ibex_heap::EptEntry,
    pub ept_len: u32,
    pub arena_ept_len: u32,
    /// Kernel-owned `CapTable` fast leaf entry mirror (`LLP 0007.001` §2.2).
    pub cap_fast_entries: *const CapFastEntry,
    pub num_cap_fast: u32,
    /// Trusted kernel-owned byte length of the 32-bit heap cage (`LLP 0007.002` §2.3, T1b).
    pub cage_size: u32,
    /// 1024-entry direct-mapped megamorphic `PutById` cache (cleared on GC / proto_epoch bump).
    pub mega_put: *mut MegaGetEntry,
    /// 64-entry direct-mapped C `RegExp(pat, flags)` literal allocation cache (cleared on GC).
    pub regexp_ctor_cache: *mut RegExpCtorEntry,
    /// Cached `proto_epoch` where `RegExp.prototype` (`Symbol.replace`/`exec`/`global`/`unicode`) is unmodified.
    pub regexp_replace_valid_epoch: u32,
    /// Cached `proto_epoch` where `Promise.prototype.constructor === %Promise%` & `then` is clean.
    pub promise_clean_epoch: u32,
    /// 4-entry cache mapping Proxy handler `shape_id` -> inline `"get"` trap slot for C-frame Proxy `[[Get]]`.
    pub proxy_get_shapes: [u32; 4],
    pub proxy_get_slots: [u32; 4],
    /// 64-entry direct-mapped C cache for `ForInKeys` / `Object.keys` (cleared on GC / proto_epoch).
    pub for_in_cache: *mut ForInCacheEntry,
    /// Cached `proto_epoch` where `Object.prototype` has no own enumerable properties.
    pub for_in_clean_epoch: u32,
    /// Cached `proto_epoch` where `args_shapes`/`args_iter_sv`/`args_callee_sv` are valid.
    pub args_cache_epoch: u32,
    pub args_iter_sv: u32,
    pub args_callee_sv: u32,
    pub args_shapes: [u32; 9],
    /// Cached `Set.prototype` shape ID + inline slot for live `Set.prototype.add` check in C `new Set(arr)`.
    pub set_proto_shape: u32,
    /// Active mutable external-string tail-append tip cache (`LLP 0007.015` §2.3).
    pub str_append_base: *mut u8,
    pub str_append_ext_id: u32,
    pub str_append_ept_handle: u32,
    pub str_append_used: u32,
    pub str_append_cap: u32,
    /// 64-entry direct-mapped `Object.assign(dst, src)` C cache (`LLP 0007.016` §2.3).
    pub assign_cache: *mut ObjectAssignEntry,
    /// Intrinsic `Array` constructor & its inline slot on `Array.prototype` for `Array.slice` (`LLP 0007.016` §2.4).
    pub array_ctor: HeapPtr32,
    pub array_ctor_slot: u32,
    /// Flat mirror of `BoundCallback::BoundFn` entries synced after every registration / GC.
    pub bound_fn_fast: *const BoundFnFast,
    pub num_bound_fn_fast: u32,
    pub set_add_slot: u32,
    /// Non-zero while inside `Array.prototype.join` / `toLocaleString` cycle tracking.
    pub join_active: u32,
    /// Non-zero if a C fast path inserted a nursery object key into a `proto_epoch`-stamped collection hash table.
    pub nursery_epoch_refs: u32,
    /// Pure-C microtask staging queue for fulfilled/primitive `AwaitPromiseThen(572)` (`LLP 0007.021` §2.5).
    pub c_microtasks: *mut CMicrotaskJob,
    pub c_microtasks_len: u32,
    pub c_microtasks_cap: u32,
    /// 4-entry cache mapping Proxy handler `shape_id` -> `"set"` trap slot (inline or overflow).
    pub proxy_set_shapes: [u32; 4],
    pub proxy_set_slots: [u32; 4],
    /// 64-entry direct-mapped C shape-transition cache for `ObjectRest(407)` (`LLP 0007.022` §2.3).
    pub rest_cache: *mut ObjectRestEntry,
    /// 64-entry direct-mapped C cache for `SetGeneratorProto(503)` (`LLP 0007.023` §2.3).
    pub gen_proto_cache: *mut GenProtoEntry,
    /// 16-entry shape-keyed zero-FFI C `instanceof` cache (`LLP 0023`).
    pub instanceof_cache: *const InstanceOfEntry,
    /// Cached `Map.prototype` shape ID + inline slot for live `Map.prototype.set` check (`LLP 0007.027`).
    pub map_proto_shape: u32,
    pub map_set_slot: u32,
}

/// Raw-pointer owning wrapper around heap-allocated [`VmState`] (`LLP 0015` §4.2).
///
/// Unlike `Box<VmState>`, `StateBox` carries no `noalias` LLVM/Miri Stacked-Borrows or
/// Tree-Borrows assertion on the parent `Vm` struct when `dispatch.c` re-enters Rust
/// via `state->vm_ptr` (`*mut Vm`) while holding `state: *mut VmState`.
///
/// @ref LLP 0015#42-honest-crust-kernel-tcb--sound-short-borrow-locala-api-piloted-first — Miri-clean StateBox
pub struct StateBox(core::ptr::NonNull<VmState>);

impl StateBox {
    pub fn new(state: VmState) -> Self {
        let ptr = Box::into_raw(Box::new(state));
        Self(unsafe { core::ptr::NonNull::new_unchecked(ptr) })
    }

    #[inline(always)]
    pub fn as_ptr(&self) -> *mut VmState {
        self.0.as_ptr()
    }
}

impl core::ops::Deref for StateBox {
    type Target = VmState;
    #[inline(always)]
    fn deref(&self) -> &VmState {
        unsafe { self.0.as_ref() }
    }
}

impl core::ops::DerefMut for StateBox {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut VmState {
        unsafe { self.0.as_mut() }
    }
}

impl Drop for StateBox {
    fn drop(&mut self) {
        unsafe {
            drop(Box::from_raw(self.0.as_ptr()));
        }
    }
}

/// Contiguous all-zero-initializable VM lookup cache slab (`~263.5 KiB >= 256 KiB`),
/// allocated via a single `Box::new_zeroed()` so OS allocators (including macOS libmalloc's
/// 128 KiB large-allocation threshold) return demand-zeroed VM pages with zero cold-boot RSS.
///
/// @ref LLP 0021.005#3-settled-design-option-4a — demand-zeroed VmCaches slab
#[repr(C)]
pub struct VmCaches {
    pub by_val_get: [ByValEntry; 4096],
    pub by_val_put: [ByValEntry; 4096],
    pub mega_get: [MegaGetEntry; 4096],
    pub mega_put: [MegaGetEntry; 1024],
    pub regexp_ctor_cache: [RegExpCtorEntry; 256],
    pub for_in_cache: [ForInCacheEntry; 64],
    pub assign_cache: [ObjectAssignEntry; 64],
    pub rest_cache: [ObjectRestEntry; 64],
    pub gen_proto_cache: [GenProtoEntry; 64],
    pub priv_brand_cache: [PrivBrandEntry; 64],
    pub instanceof_cache: [InstanceOfEntry; INSTANCEOF_CACHE_LEN],
}

impl VmCaches {
    #[inline]
    pub fn new_zeroed() -> Box<Self> {
        // SAFETY: Every field of `VmCaches` is a `#[repr(C)]` POD array of integer structs
        // whose valid empty/unused sentinel (`shape_id == 0` / `pat_str == 0`) is all-zeroes.
        unsafe { Box::<Self>::new_zeroed().assume_init() }
    }
}

const _: () = {
    assert!(core::mem::size_of::<VmCaches>() >= 256 * 1024);
    assert!(core::mem::size_of::<PicEntry>() == 16);
    assert!(core::mem::size_of::<Pic4>() == 64);
    assert!(core::mem::size_of::<ByValEntry>() == 16);
    assert!(core::mem::size_of::<MegaGetEntry>() == 24);
    #[cfg(target_pointer_width = "64")]
    assert!(core::mem::size_of::<RegExpFastEntry>() == 32);
    assert!(core::mem::size_of::<PrivBrandEntry>() == 16);
    assert!(core::mem::size_of::<ObjectAssignEntry>() == 24);
    assert!(core::mem::size_of::<ObjectRestEntry>() == 32);
    assert!(core::mem::size_of::<GenProtoEntry>() == 24);
    assert!(core::mem::size_of::<InstanceOfEntry>() == 16);
    assert!(core::mem::size_of::<CMicrotaskJob>() == 16);
    #[cfg(target_pointer_width = "64")]
    {
        assert!(core::mem::size_of::<CapFastEntry>() == 24);
        assert!(core::mem::size_of::<CapFastArg>() == 16);
        assert!(core::mem::size_of::<BoundFnFast>() == 40);
        assert!(core::mem::offset_of!(ibex_heap::NativeFnCell, bound_cap) == 12);
        assert!(core::mem::offset_of!(ibex_heap::TypedArrayCell, ept_handle) == 24);
        assert!(core::mem::offset_of!(ibex_heap::ArrayBufferCell, ept_handle) == 16);
        assert!(core::mem::size_of::<FuncExecMeta>() == 48);
        assert!(core::mem::offset_of!(FuncExecMeta, aot_fn) == 24);
        assert!(core::mem::size_of::<ObjTmplEntry>() == 24);
        assert!(core::mem::size_of::<ArrTmplEntry>() == 24);
        assert!(core::mem::size_of::<CallFrame>() == 64);
        assert!(core::mem::offset_of!(VmState, aot_depth) == 292);
        assert!(core::mem::offset_of!(VmState, cur_module_id) == 296);
    }
};
