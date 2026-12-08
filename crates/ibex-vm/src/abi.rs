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
pub const PIC_DICT_INLINE: u32 = 18;
pub const PIC_DICT_OVERFLOW: u32 = 19;
pub const PIC_FN_NAME: u32 = 20;
/// Own/proto absent property on a dictionary shape (stamped with `dict_absent_epoch`; `LLP 0022`).
pub const PIC_DICT_ABSENT: u32 = 21;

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
/// Bit 31 set on a `fn.props` shape ID (`< 0x7FFF_FF00`) to cache `Function.prototype` hits/absences
/// without colliding with ordinary `Object.create(null)` shapes (`LLP 0021.000`).
pub const FN_PROPS_SHAPE_BIT: u32 = 0x8000_0000;
/// Sentinel `FuncExecMeta::name_str_id` meaning normalized empty `""` function name (`LLP 0021.000`).
pub const FN_NAME_EMPTY: u32 = u32::MAX - 1;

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

/// 2-way set-associative content-hashed dynamic `obj[str_key]` cache entry (24 bytes).
///
/// @ref LLP 0020.000#2-settled-design-post-5-seat-panel — content-hashed 2-way ByValEntry
#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct ByValEntry {
    pub shape_id: u32,
    /// Non-zero local content hash (`fnv1a | 1`); `0` = empty slot.
    pub key_hash: u32,
    /// Cached `HeapPtr32` of string key (cleared on every minor/major GC).
    pub key_str: u32,
    /// For `PIC_ADD_*`: target `shape_id`. For `PIC_OWN_OVERFLOW`: `inline_cap`.
    pub aux_u32: u32,
    /// Inline slot, overflow index (`PIC_OWN_OVERFLOW`), or `(inline_cap << 16) | ov_idx` (`PIC_ADD_OVERFLOW`).
    pub slot: u32,
    /// Low 8 bits = `PIC_*` kind; upper 24 bits = `proto_epoch`.
    pub kind_epoch: u32,
}

/// 16-byte direct-mapped `ObjectCell.length` cache entry (256 entries, evicting).
///
/// @ref LLP 0020.000#2-settled-design-post-5-seat-panel — 256-entry evicting ObjLenEntry
#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct ObjLenEntry {
    pub shape_id: u32,
    /// For `PIC_OWN_OVERFLOW`: `inline_cap`; `0` otherwise.
    pub aux_u32: u32,
    pub slot: u32,
    /// Low 8 bits = `PIC_OWN_INLINE` / `PIC_OWN_OVERFLOW` / `PIC_ABSENT`; upper 24 bits = `proto_epoch`.
    pub kind_epoch: u32,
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

/// 24-byte C-visible RegExp fast-path metadata entry (`kind`: 0=none, 1=single ASCII class,
/// 2=anchored first-ASCII reject, 3=single ASCII literal byte).
#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct RegExpFastEntry {
    pub mask_lo: u64,
    pub mask_hi: u64,
    pub kind: u32,
    pub aux: u32,
}

/// Native AOT function signature compiled by `ibex-aot` and invoked via `FuncExecMeta::aot_fn`.
///
/// @ref LLP 0004#settled-decisions-post-blind-panel — IbexAotFn calling convention
pub type IbexAotFn = unsafe extern "C" fn(*mut VmState, *mut CallFrame, *mut u64) -> i32;

/// 24-byte 2-way Symbol / integer-keyed `ByVal` cache entry (`LLP 0021.000`).
/// Keyed by `(shape_id, key_id)` where `key_id < 0x8000_0000` is a `SymbolId` and
/// `key_id >= 0x8000_0000` is `0x8000_0000 | u31_index`. Pure integers — survives minor GC!
#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct SymValEntry {
    pub shape_id: u32,
    pub key_id: u32,
    pub aux_u32: u32,
    pub slot: u32,
    pub kind_epoch: u32,
    pub pad: u32,
}

/// 72-byte direct-mapped GC-immune `Object.keys` atom-ID cache entry (`LLP 0021.001`).
#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct ShapeKeysEntry {
    pub shape_id: u32,
    pub count: u16,
    pub pad: u16,
    pub atoms: [u32; 16],
}

/// 8-byte direct-mapped lockdown-safe `Object.assign` metadata entry (`LLP 0021.001`).
#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct ShapeAssignEntry {
    pub shape_id: u32,
    pub slot_count: u16,
    pub flags: u16,
}

/// 40-byte direct-mapped 2-shape transition entry for non-empty `Object.assign` (`LLP 0022`).
#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct AssignTransEntry {
    pub tgt_sh: u32,
    pub src_sh: u32,
    pub dst_sh: u32,
    pub count: u16,
    pub max_tgt_slot: u8,
    pub max_src_slot: u8,
    pub src_slots: [u8; 12],
    pub tgt_slots: [u8; 12],
}

/// 16-byte direct-mapped shape-keyed `instanceof` metadata entry (`LLP 0022`).
#[repr(C)]
#[derive(Copy, Clone, Debug, Default)]
pub struct InstanceOfEntry {
    pub rhs_props_shape: u32,
    pub proto_epoch: u32,
    pub proto_slot: u16,
    pub flags: u16,
    pub pad: u32,
}

/// Current AOT ABI version verified at module registration time.
pub const IBEX_AOT_ABI_VERSION: u32 = 6;

/// `VmState::vm_fast_flags` bit 0: `Math` is frozen, immutable-proto, and all 15 inlined `Math.*`
/// properties were verified as own non-accessor native functions with exact `BuiltinId`s.
///
/// @ref LLP 0018.003#21-verified-pristine-lockdown-math-devirtualization-vmstatevm_fast_flags--gc-rooted-vmstatemath_obj — pristine Math lockdown flag
pub const VM_FLAG_MATH_PRISTINE_LOCKED: u32 = 1 << 0;

/// `VmState::vm_fast_flags` bit 1: unlimited fuel, no deadline, no `InterruptHandle`, and no
/// attached `ProfilerSink` — safe for zero-frame pure numeric direct recursion.
///
/// @ref LLP 0018.000#21-4-way-safe-gate-vm_flag_fast_direct_ok-in-vmstatevm_fast_flags — 4-way zero-frame gate
pub const VM_FLAG_FAST_DIRECT_OK: u32 = 1 << 1;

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
    /// Pre-normalized function `.name` module string ID (`u32::MAX` = unpopulated, `u32::MAX - 1` = `""`).
    pub name_str_id: u32,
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
            name_str_id: u32::MAX,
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
/// and `new.target` avoid an extra CallFrame field while preserving `module_id()` in bits `0..31`.
pub const CALL_FRAME_CONSTRUCT_FLAG: u32 = 0x8000_0000;
pub const CALL_FRAME_MOD_ID_MASK: u32 = 0x7fff_ffff;

impl CallFrame {
    #[inline(always)]
    pub const fn module_id(&self) -> u32 {
        self.mod_id & CALL_FRAME_MOD_ID_MASK
    }

    #[inline(always)]
    pub const fn is_construct(&self) -> bool {
        (self.mod_id & CALL_FRAME_CONSTRUCT_FLAG) != 0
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
    /// Packed runtime fast-path capability flags (`VM_FLAG_*`).
    pub vm_fast_flags: u32,
    /// 256-entry direct-mapped `ObjectCell.length` cache (`LLP 0020.000`).
    pub obj_len_cache: *mut ObjLenEntry,
    /// 2-way 2048-entry megamorphic `PutById` cache (`LLP 0020.000`).
    pub mega_put: *mut MegaGetEntry,
    /// Single-source external payload used byte watermarks (`LLP 0020.003`).
    pub ept_used_lens: *mut u32,
    pub ept_used_len_count: u32,
    /// Cached `proto_epoch` where `Array.prototype` & `Object.prototype` have no indexed keys or accessors.
    pub array_proto_clean_epoch: u32,
    /// Kernel-owned External Pointer Table (`LLP 0015` `T1b`) outside the guest VA cage.
    pub ept_entries: *const ibex_heap::EptEntry,
    pub arena_ept_entries: *const ibex_heap::EptEntry,
    pub ept_len: u32,
    pub arena_ept_len: u32,
    /// GC-relocated `Math` intrinsic object pointer for locked pristine `Math.*` AOT inlining.
    pub math_obj: HeapPtr32,
    /// Monotonic dictionary-shape mutation epoch (`LLP 0021.000`).
    pub dict_epoch: u32,
    /// 2-way 1,024-entry Symbol/i32 `GetByVal` cache (`LLP 0021.000`).
    pub sym_val_get: *mut SymValEntry,
    /// 2-way 512-entry Symbol/i32 `PutByVal` cache (`LLP 0021.000`).
    pub sym_val_put: *mut SymValEntry,
    /// 256-entry GC-immune `Object.keys` atom-ID cache (`LLP 0021.001`).
    pub shape_keys_cache: *const ShapeKeysEntry,
    /// 256-entry lockdown-safe `Object.assign` metadata cache (`LLP 0021.001`).
    pub shape_assign_cache: *const ShapeAssignEntry,
    /// Pointer into GC-traced `vm.roots.atoms.cells` (`LLP 0021.001`).
    pub atom_cells: *const HeapPtr32,
    pub atom_cells_len: u32,
    /// Well-known `Symbol.iterator` numeric ID (`LLP 0021.000`).
    pub sym_iterator_id: u32,
    /// GC-rooted `Array.prototype.values` native function (`LLP 0021.000`).
    pub array_values_fn: HeapPtr32,
    /// Cached `proto_epoch` where `Object.prototype` has null proto and no accessors (`LLP 0021.001`).
    pub obj_proto_assign_clean_epoch: u32,
    /// Cached `proto_epoch` where `Array.prototype.constructor === Array` and `Array[Symbol.species]` is unmodified.
    pub array_species_clean_epoch: u32,
    /// Monotonic epoch bumped on any dictionary key addition or `proto_epoch` bump (`LLP 0022`).
    pub dict_absent_epoch: u32,
    /// 64-entry 2-shape transition cache for non-empty `Object.assign` (`LLP 0022`).
    pub assign_trans_cache: *const AssignTransEntry,
    /// Cached `proto_epoch` where `Object.prototype` has no enumerable own properties (`ForInKeys`).
    pub obj_proto_enum_clean_epoch: u32,
    pub pad5: u32,
    /// 16-entry shape-keyed `instanceof` metadata cache (`LLP 0022`).
    pub instanceof_cache: *const InstanceOfEntry,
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

const _: () = {
    assert!(core::mem::size_of::<PicEntry>() == 16);
    assert!(core::mem::size_of::<Pic4>() == 64);
    assert!(core::mem::size_of::<ByValEntry>() == 24);
    assert!(core::mem::size_of::<ObjLenEntry>() == 16);
    assert!(core::mem::size_of::<MegaGetEntry>() == 24);
    assert!(core::mem::size_of::<RegExpFastEntry>() == 24);
    assert!(core::mem::size_of::<PrivBrandEntry>() == 16);
    assert!(core::mem::size_of::<SymValEntry>() == 24);
    assert!(core::mem::size_of::<ShapeKeysEntry>() == 72);
    assert!(core::mem::size_of::<ShapeAssignEntry>() == 8);
    assert!(core::mem::size_of::<AssignTransEntry>() == 40);
    assert!(core::mem::size_of::<InstanceOfEntry>() == 16);
    #[cfg(target_pointer_width = "64")]
    {
        assert!(core::mem::size_of::<FuncExecMeta>() == 48);
        assert!(core::mem::offset_of!(FuncExecMeta, aot_fn) == 24);
        assert!(core::mem::size_of::<ObjTmplEntry>() == 24);
        assert!(core::mem::size_of::<ArrTmplEntry>() == 24);
        assert!(core::mem::size_of::<CallFrame>() == 64);
        assert!(core::mem::offset_of!(VmState, aot_depth) == 292);
        assert!(core::mem::offset_of!(VmState, cur_module_id) == 296);
        assert!(core::mem::offset_of!(VmState, vm_fast_flags) == 468);
        assert!(core::mem::offset_of!(VmState, math_obj) == 528);
        assert!(core::mem::offset_of!(VmState, sym_val_get) == 536);
        assert!(core::mem::size_of::<VmState>() == 624);
    }
};
