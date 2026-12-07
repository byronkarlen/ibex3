// IBS0 snapshot pre-install structural & security validator
// (included from `snapshot.rs` to keep every file well under the 1,500-line cap).

#[derive(Copy, Clone)]
struct ValidCell {
    kind: CellKind,
    flags: u32,
    aux: u16,
    extra: u32,
    in_old: bool,
    slice_off: usize,
}

/// Zero-hash two-region direct-indexed cell table for IBS0 snapshot validation (`LLP 0007.010` §1).
///
/// Maps any 8-byte-aligned address in `tpl[0..tpl_len]` or `old[old_start..old_start+old_len]`
/// to its `ValidCell` entry in O(1) via a single bounds check and `u32` load (0 = absent/mid-cell).
///
/// @ref LLP 0007.010#1-zero-hash-direct-indexed-ibs0-snapshot-validation-snapshot_validaters-snapshot_restorers — O(1) direct-indexed SnapshotCells
struct SnapshotCells {
    entries: Vec<(u32, ValidCell)>,
    tpl_idx: Vec<u32>,
    old_idx: Vec<u32>,
    old_start: u32,
}

impl SnapshotCells {
    fn new(tpl_len: usize, old_start: u32, old_len: usize) -> Self {
        Self {
            entries: Vec::with_capacity((tpl_len + old_len) / 32 + 16),
            tpl_idx: vec![0u32; tpl_len >> 3],
            old_idx: vec![0u32; old_len >> 3],
            old_start,
        }
    }

    #[inline(always)]
    fn insert(&mut self, addr: u32, cell: ValidCell) {
        let idx_plus_1 = (self.entries.len() + 1) as u32;
        self.entries.push((addr, cell));
        if !cell.in_old {
            self.tpl_idx[(addr as usize) >> 3] = idx_plus_1;
        } else {
            self.old_idx[((addr - self.old_start) as usize) >> 3] = idx_plus_1;
        }
    }

    #[inline(always)]
    fn get_idx(&self, addr: u32) -> Option<usize> {
        if (addr & 7) != 0 {
            return None;
        }
        let slot = if addr < self.old_start {
            *self.tpl_idx.get((addr as usize) >> 3)?
        } else {
            *self.old_idx.get(((addr - self.old_start) as usize) >> 3)?
        };
        if slot == 0 {
            None
        } else {
            Some((slot - 1) as usize)
        }
    }

    #[inline(always)]
    fn get(&self, addr: &u32) -> Option<&ValidCell> {
        let idx = self.get_idx(*addr)?;
        Some(&self.entries[idx].1)
    }

    #[inline(always)]
    fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline(always)]
    fn values(&self) -> impl Iterator<Item = &ValidCell> {
        self.entries.iter().map(|(_, c)| c)
    }
}

impl core::ops::Index<&u32> for SnapshotCells {
    type Output = ValidCell;
    #[inline(always)]
    fn index(&self, addr: &u32) -> &ValidCell {
        self.get(addr).expect("SnapshotCells address must exist")
    }
}

#[inline]
fn rd_u32_le(buf: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([buf[off], buf[off + 1], buf[off + 2], buf[off + 3]])
}

#[inline]
fn rd_i64_le(buf: &[u8], off: usize) -> i64 {
    i64::from_le_bytes([
        buf[off],
        buf[off + 1],
        buf[off + 2],
        buf[off + 3],
        buf[off + 4],
        buf[off + 5],
        buf[off + 6],
        buf[off + 7],
    ])
}

#[inline]
fn is_object_family(kind: CellKind) -> bool {
    matches!(
        kind,
        CellKind::Object
            | CellKind::Array
            | CellKind::Closure
            | CellKind::NativeFn
            | CellKind::ArrayBuffer
            | CellKind::TypedArray
            | CellKind::Promise
            | CellKind::Map
            | CellKind::Set
            | CellKind::WeakMap
            | CellKind::WeakSet
            | CellKind::RegExp
            | CellKind::Proxy
            | CellKind::WeakRef
    )
}

#[inline]
fn is_string_kind(kind: CellKind) -> bool {
    matches!(
        kind,
        CellKind::StringInline | CellKind::StringExternal | CellKind::StringSlice
    )
}

#[inline]
fn is_compiler_internal_builtin_id(id: u32) -> bool {
    matches!(
        id,
        400..=408 | 410..=415 | 462 | 502 | 503 | 549 | 550 | 563 | 565 | 568 | 570 | 571 | 572 | 574 | 575
    )
}

fn typed_array_elem_size(kind: u16) -> Result<u32, VmError> {
    match kind {
        0..=2 => Ok(1),
        3 | 4 => Ok(2),
        5..=7 => Ok(4),
        8..=10 => Ok(8),
        _ => Err(VmError::Verify(format!(
            "invalid IBS0 TypedArrayKind {kind}"
        ))),
    }
}

fn validate_ptr_kind(
    cells: &SnapshotCells,
    ptr: HeapPtr32,
    allow_null: bool,
    pred: impl FnOnce(CellKind) -> bool,
    ctx: &'static str,
) -> Result<(), VmError> {
    if ptr.is_null() {
        return if allow_null {
            Ok(())
        } else {
            Err(VmError::Verify(format!("null IBS0 pointer in {ctx}")))
        };
    }
    if !ptr.is_aligned() {
        return Err(VmError::Verify(format!("unaligned IBS0 pointer in {ctx}")));
    }
    let Some(info) = cells.get(&ptr.raw()) else {
        return Err(VmError::Verify(format!("dangling IBS0 pointer in {ctx}")));
    };
    if !pred(info.kind) {
        return Err(VmError::Verify(format!("wrong IBS0 cell kind in {ctx}")));
    }
    Ok(())
}

#[derive(Copy, Clone, Eq, PartialEq)]
enum SvCellPolicy {
    ForbidCell,
    UpvalOnly,
}

fn validate_small_value_with(
    cells: &SnapshotCells,
    symbols: &SymbolTable,
    host_slots: HeapPtr32,
    sv: SmallValue,
    policy: SvCellPolicy,
) -> Result<(), VmError> {
    if sv_is_host_cap(sv) {
        return Err(verr("IBS0 snapshot contains forbidden HostCap SmallValue"));
    }
    let ptr = HeapPtr32::new(sv.0 & !7);
    match sv.tag() {
        STAG_SMI => Ok(()),
        STAG_SYM_OR_CAP => {
            let sid = sv.0 >> 4;
            if sid == 0
                || sid > ibex_value::MAX_SMALL_ID
                || (sid as usize) >= symbols.descriptions.len()
            {
                return Err(verr("IBS0 SmallValue SymbolId out of bounds"));
            }
            Ok(())
        }
        STAG_IMMEDIATE if (sv.0 >> 3) <= 4 => Ok(()),
        STAG_IMMEDIATE => Err(verr("invalid IBS0 immediate SmallValue")),
        STAG_OBJECT => {
            if !host_slots.is_null() && ptr == host_slots {
                return Err(verr("IBS0 SmallValue aliases private host_slots WeakMap"));
            }
            validate_ptr_kind(cells, ptr, false, is_object_family, "SV::Object")
        }
        STAG_STRING => validate_ptr_kind(cells, ptr, false, is_string_kind, "SV::String"),
        STAG_BIGINT => {
            validate_ptr_kind(cells, ptr, false, |k| k == CellKind::BigInt, "SV::BigInt")
        }
        STAG_BOXED_DOUBLE => validate_ptr_kind(
            cells,
            ptr,
            false,
            |k| k == CellKind::BoxedDouble,
            "SV::BoxedDouble",
        ),
        STAG_CELL => match policy {
            SvCellPolicy::ForbidCell => {
                Err(verr("IBS0 snapshot contains STAG_CELL in non-cell slot"))
            }
            SvCellPolicy::UpvalOnly => validate_ptr_kind(
                cells,
                ptr,
                false,
                |k| k == CellKind::UpvalCell,
                "SV::UpvalCell",
            ),
        },
        _ => Err(verr("invalid IBS0 SmallValue tag")),
    }
}

fn validate_value(
    cells: &SnapshotCells,
    symbols: &SymbolTable,
    host_slots: HeapPtr32,
    v: Value,
) -> Result<(), VmError> {
    let raw = v.raw();
    if raw < FIRST_TAG_BITS {
        return Ok(());
    }
    if (raw & ETAG_MASK) == ETAG_HOST_CAP {
        return Err(VmError::Verify(
            "IBS0 snapshot contains forbidden HostCap Value".into(),
        ));
    }
    if raw == ETAG_EMPTY
        || raw == ETAG_UNDEFINED
        || raw == ETAG_NULL
        || raw == ETAG_BOOL
        || raw == (ETAG_BOOL | 1)
    {
        return Ok(());
    }
    if (raw & ETAG_MASK) == ETAG_SYMBOL {
        if (raw & 0x0000_7fff_0000_0000) != 0 {
            return Err(VmError::Verify("malformed IBS0 Symbol Value".into()));
        }
        let sid = raw as u32;
        if sid == 0
            || sid > ibex_value::MAX_SMALL_ID
            || (sid as usize) >= symbols.descriptions.len()
        {
            return Err(VmError::Verify("IBS0 Symbol Value out of bounds".into()));
        }
        return Ok(());
    }
    if (raw & 0x0000_ffff_0000_0000) != 0 {
        return Err(VmError::Verify("malformed IBS0 pointer Value".into()));
    }
    let off = raw as u32;
    if (off & 7) != 0 {
        return Err(VmError::Verify("unaligned IBS0 pointer Value".into()));
    }
    let ptr = HeapPtr32::new(off);
    match raw & PTAG_MASK {
        PTAG_OBJECT => {
            if !host_slots.is_null() && ptr == host_slots {
                return Err(verr("IBS0 Value aliases private host_slots WeakMap"));
            }
            validate_ptr_kind(cells, ptr, false, is_object_family, "Value::Object")
        }
        PTAG_STRING => validate_ptr_kind(cells, ptr, false, is_string_kind, "Value::String"),
        PTAG_BIGINT => validate_ptr_kind(
            cells,
            ptr,
            false,
            |k| k == CellKind::BigInt,
            "Value::BigInt",
        ),
        PTAG_CELL => Err(verr("IBS0 snapshot contains forbidden PTAG_CELL Value")),
        _ => Err(VmError::Verify("unknown IBS0 Value tag".into())),
    }
}

fn validate_accessor_pair_sv(
    cells: &SnapshotCells,
    tpl: &[u8],
    old_bytes: &[u8],
    symbols: &SymbolTable,
    host_slots: HeapPtr32,
    sv: SmallValue,
) -> Result<(), VmError> {
    if sv == SmallValue::EMPTY {
        return Ok(());
    }
    if sv.tag() != STAG_CELL {
        return Err(verr("IBS0 PROP_ACCESSOR slot is not EMPTY or STAG_CELL"));
    }
    let ptr = HeapPtr32::new(sv.0 & !7);
    validate_ptr_kind(
        cells,
        ptr,
        false,
        |k| k == CellKind::SmallValueArray,
        "Object.accessor_pair",
    )?;
    let pair = &cells[&ptr.raw()];
    if (pair.flags & FLAG_WEAK_ENTRIES) != 0 {
        return Err(verr("IBS0 accessor pair aliases FLAG_WEAK_ENTRIES array"));
    }
    let pbuf = if pair.in_old { old_bytes } else { tpl };
    let len = rd_u32_le(pbuf, pair.slice_off + 8);
    if len < 2 || pair.extra < 2 {
        return Err(verr("IBS0 accessor pair SmallValueArray length < 2"));
    }
    for i in 0..2 {
        let fn_sv = SmallValue(rd_u32_le(pbuf, pair.slice_off + 16 + i * 4));
        validate_small_value_with(cells, symbols, host_slots, fn_sv, SvCellPolicy::ForbidCell)?;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn validate_snapshot_image(
    tpl: &[u8],
    saved_old_start: u32,
    old_bytes: &[u8],
    externals: &[ExternalPayload],
    intrinsics: &Intrinsics,
    host_slots: HeapPtr32,
    atoms: &AtomTable,
    symbols: &SymbolTable,
    shapes: &ShapeTable,
    regexp_ptrs: &[HeapPtr32],
    saved_modules: &[(&[u8], Vec<HeapPtr32>)],
    active_module: u32,
    promise_settled: &[bool],
    combinator_remaining: &[u32],
    bound_callbacks: &[BoundCallback],
    web_slots: &[Value; 4],
    abort_signal_atom: u32,
    prelude_caps: &[CapSlot],
    template_cache: &HashMap<(u32, String), Value>,
) -> Result<(), VmError> {
    if tpl.len() < 8 || tpl.len() > TEMPLATE_END as usize || (tpl.len() & 7) != 0 {
        return Err(VmError::Verify("invalid IBS0 template region size".into()));
    }
    if tpl[0..8] != [0u8; 8] {
        return Err(VmError::Verify(
            "non-zero IBS0 template null sentinel".into(),
        ));
    }
    if (saved_old_start & 7) != 0
        || saved_old_start < TEMPLATE_END
        || (old_bytes.len() & 7) != 0
        || saved_old_start
            .checked_add(old_bytes.len() as u32)
            .is_none()
    {
        return Err(VmError::Verify("invalid IBS0 old-space geometry".into()));
    }

    let shape_summaries = validate_shape_table(shapes, atoms)?;

    if !saved_modules.is_empty() && (active_module as usize) >= saved_modules.len() {
        return Err(verr("IBS0 snapshot active_module out of bounds"));
    }
    let mut mod_views = Vec::with_capacity(saved_modules.len());
    for (mod_bytes, mod_strings) in saved_modules {
        let view = verify_module_header(mod_bytes).map_err(|e| VmError::Verify(e.to_string()))?;
        if mod_strings.len() != view.header.num_strings as usize {
            return Err(verr("IBS0 snapshot mod_strings length mismatch"));
        }
        mod_views.push(view);
    }

    // Pass A: walk every cell in tpl[8..] and old_bytes[0..] on bounded slices before heap install.
    let mut cells = SnapshotCells::new(tpl.len(), saved_old_start, old_bytes.len());
    let mut claimed_exts = vec![false; externals.len()];
    let mut weak_sva_addrs: Vec<u32> = Vec::new();
    let mut regexp_count = 0usize;
    let regions: [(&[u8], usize, u32, bool); 2] = [
        (tpl, 8usize, 0u32, false),
        (old_bytes, 0usize, saved_old_start, true),
    ];

    for (buf, start_off, base_addr, in_old) in regions {
        let mut off = start_off;
        while off < buf.len() {
            if off.checked_add(8).is_none_or(|e| e > buf.len()) {
                return Err(VmError::Verify("truncated IBS0 cell header".into()));
            }
            let meta = rd_u32_le(buf, off);
            let extra = rd_u32_le(buf, off + 4);
            let hdr = CellHeader { meta, extra };
            let kind = hdr
                .kind()
                .ok_or_else(|| VmError::Verify("unknown IBS0 CellKind".into()))?;
            let flags = hdr.flags();
            // Bit 12 is FLAG_DATAVIEW on ObjectCell and FLAG_HOST_ARENA on StringExternal/ArrayBuffer.
            if (flags & (FLAG_FORWARDED | FLAG_REMEMBERED)) != 0
                || ((flags & FLAG_HOST_ARENA) != 0 && kind != CellKind::Object)
            {
                return Err(VmError::Verify("illegal IBS0 cell flags".into()));
            }
            // Bit 15 is FLAG_WEAK_ENTRIES on SmallValueArray and FLAG_PROMISE_UNHANDLED on Promise.
            if (flags & FLAG_WEAK_ENTRIES) != 0
                && !matches!(kind, CellKind::SmallValueArray | CellKind::Promise)
            {
                return Err(VmError::Verify(
                    "illegal IBS0 bit-15 flag on cell kind".into(),
                ));
            }
            let aux = hdr.aux();
            let raw_sz: usize = match kind {
                CellKind::BoxedDouble => {
                    let sz = core::mem::size_of::<BoxedDoubleCell>();
                    if off + sz > buf.len() {
                        return Err(VmError::Verify("truncated IBS0 BoxedDouble".into()));
                    }
                    let bits = rd_i64_le(buf, off + 8) as u64;
                    if bits >= FIRST_TAG_BITS {
                        return Err(VmError::Verify(
                            "IBS0 BoxedDouble carries non-canonical NaN tag bits".into(),
                        ));
                    }
                    sz
                }
                CellKind::Object => core::mem::size_of::<ObjectCell>() + (aux as usize) * 4,
                CellKind::SmallValueArray | CellKind::DictStorage => {
                    if off + 16 > buf.len() {
                        return Err(VmError::Verify(
                            "truncated IBS0 SmallValueArray header".into(),
                        ));
                    }
                    let len = rd_u32_le(buf, off + 8);
                    if len > extra {
                        return Err(VmError::Verify("IBS0 SmallValueArray len > cap".into()));
                    }
                    if kind == CellKind::SmallValueArray && (flags & FLAG_WEAK_ENTRIES) != 0 {
                        weak_sva_addrs.push(base_addr + off as u32);
                    }
                    (extra as usize)
                        .checked_mul(4)
                        .and_then(|n| n.checked_add(core::mem::size_of::<SmallValueArrayCell>()))
                        .ok_or_else(|| {
                            VmError::Verify("IBS0 SmallValueArray size overflow".into())
                        })?
                }
                CellKind::DoubleArray => {
                    if off + 16 > buf.len() {
                        return Err(VmError::Verify("truncated IBS0 DoubleArray header".into()));
                    }
                    let len = rd_u32_le(buf, off + 8);
                    if len > extra {
                        return Err(VmError::Verify("IBS0 DoubleArray len > cap".into()));
                    }
                    (extra as usize)
                        .checked_mul(8)
                        .and_then(|n| n.checked_add(core::mem::size_of::<DoubleArrayCell>()))
                        .ok_or_else(|| VmError::Verify("IBS0 DoubleArray size overflow".into()))?
                }
                CellKind::Array => {
                    if aux > 3 {
                        return Err(VmError::Verify("invalid IBS0 ElementsKind".into()));
                    }
                    core::mem::size_of::<ArrayCell>()
                }
                CellKind::StringInline => {
                    if off + 16 > buf.len() {
                        return Err(VmError::Verify("truncated IBS0 StringInline header".into()));
                    }
                    let byte_len = rd_u32_le(buf, off + 12);
                    if (flags & FLAG_TWO_BYTE) != 0 {
                        if (byte_len & 1) != 0 || byte_len / 2 != extra {
                            return Err(VmError::Verify(
                                "inconsistent IBS0 UTF-16 StringInline len".into(),
                            ));
                        }
                    } else if byte_len != extra {
                        return Err(VmError::Verify(
                            "inconsistent IBS0 ASCII StringInline len".into(),
                        ));
                    }
                    (byte_len as usize)
                        .checked_add(core::mem::size_of::<StringInlineCell>())
                        .ok_or_else(|| VmError::Verify("IBS0 StringInline size overflow".into()))?
                }
                CellKind::StringExternal => {
                    if off + 32 > buf.len() {
                        return Err(VmError::Verify("truncated IBS0 StringExternal".into()));
                    }
                    if (flags & FLAG_EXTERNAL) == 0 {
                        return Err(VmError::Verify(
                            "IBS0 StringExternal missing FLAG_EXTERNAL".into(),
                        ));
                    }
                    let ext_id = rd_u32_le(buf, off + 12);
                    let byte_len = rd_u32_le(buf, off + 24);
                    let ext = externals
                        .get(ext_id as usize)
                        .filter(|e| e.live)
                        .ok_or_else(|| {
                            VmError::Verify("IBS0 StringExternal invalid ext_id".into())
                        })?;
                    if claimed_exts[ext_id as usize] {
                        return Err(VmError::Verify(
                            "IBS0 duplicate external payload ownership".into(),
                        ));
                    }
                    claimed_exts[ext_id as usize] = true;
                    if (byte_len as usize) > ext.data.byte_len() {
                        return Err(VmError::Verify(
                            "IBS0 StringExternal byte_len exceeds external payload".into(),
                        ));
                    }
                    if (flags & FLAG_TWO_BYTE) != 0 {
                        if (byte_len & 1) != 0 || byte_len / 2 != extra {
                            return Err(VmError::Verify(
                                "inconsistent IBS0 UTF-16 StringExternal len".into(),
                            ));
                        }
                    } else if byte_len != extra {
                        return Err(VmError::Verify(
                            "inconsistent IBS0 ASCII StringExternal len".into(),
                        ));
                    }
                    core::mem::size_of::<StringExternalCell>()
                }
                CellKind::StringSlice => {
                    if off + 24 > buf.len() {
                        return Err(VmError::Verify("truncated IBS0 StringSlice".into()));
                    }
                    let bl = rd_u32_le(buf, off + 16);
                    if if (flags & FLAG_TWO_BYTE) != 0 {
                        (bl & 1) != 0 || bl / 2 != extra
                    } else {
                        bl != extra
                    } {
                        return Err(VmError::Verify("inconsistent IBS0 StringSlice len".into()));
                    }
                    core::mem::size_of::<StringSliceCell>()
                }
                CellKind::Closure => core::mem::size_of::<ClosureCell>() + (aux as usize) * 4,
                CellKind::UpvalCell => core::mem::size_of::<UpvalCell>(),
                CellKind::NativeFn => {
                    if off + 24 > buf.len() {
                        return Err(VmError::Verify("truncated IBS0 NativeFn".into()));
                    }
                    if is_compiler_internal_builtin_id(extra) {
                        return Err(VmError::Verify(format!(
                            "IBS0 snapshot contains forbidden compiler-internal NativeFn builtin {extra}"
                        )));
                    }
                    if extra == BuiltinId::InvokeHostCap as u32 {
                        let bound_cap = rd_u32_le(buf, off + 12);
                        let frozen_ok = (flags & (FLAG_FROZEN | FLAG_IMMUTABLE_PROTO))
                            == (FLAG_FROZEN | FLAG_IMMUTABLE_PROTO);
                        let allowed = frozen_ok
                            && aux != 0
                            && prelude_caps.iter().any(|cap| {
                                bound_cap == cap.slot && aux == CapTable::gen_tag(cap.generation)
                            });
                        if !allowed {
                            return Err(VmError::Verify(
                                "IBS0 snapshot contains unauthorized or unfrozen HostCap NativeFn"
                                    .into(),
                            ));
                        }
                    } else if aux != 0 {
                        return Err(VmError::Verify(
                            "IBS0 non-HostCap NativeFn has non-zero aux".into(),
                        ));
                    }
                    if extra == BuiltinId::BoundCallback as u32 {
                        let cb_id = rd_u32_le(buf, off + 12) as usize;
                        if cb_id >= bound_callbacks.len() {
                            return Err(VmError::Verify(
                                "IBS0 NativeFn BoundCallback id out of bounds".into(),
                            ));
                        }
                    }
                    core::mem::size_of::<NativeFnCell>()
                }
                CellKind::ArrayBuffer => {
                    let sz = core::mem::size_of::<ArrayBufferCell>();
                    if off + sz > buf.len() {
                        return Err(VmError::Verify("truncated IBS0 ArrayBuffer".into()));
                    }
                    if (flags & FLAG_AB_SHARED) != 0 {
                        return Err(VmError::Verify(
                            "IBS0 snapshot may not contain SharedArrayBuffer".into(),
                        ));
                    }
                    let pad_max_len = rd_u32_le(buf, off + 28);
                    if (flags & FLAG_EXTERNAL) == 0 {
                        if extra != 0
                            || rd_i64_le(buf, off + 16) != 0
                            || (flags & FLAG_AB_RESIZABLE) != 0
                            || pad_max_len != 0
                        {
                            return Err(VmError::Verify(
                                "IBS0 detached ArrayBuffer has invalid external/resizable fields"
                                    .into(),
                            ));
                        }
                    } else {
                        let ext_id = rd_u32_le(buf, off + 8);
                        let ext = externals
                            .get(ext_id as usize)
                            .filter(|e| e.live)
                            .ok_or_else(|| {
                                VmError::Verify("IBS0 ArrayBuffer invalid ext_id".into())
                            })?;
                        if claimed_exts[ext_id as usize] {
                            return Err(VmError::Verify(
                                "IBS0 duplicate external payload ownership".into(),
                            ));
                        }
                        claimed_exts[ext_id as usize] = true;
                        if (extra as usize) > ext.data.byte_len() {
                            return Err(VmError::Verify(
                                "IBS0 ArrayBuffer byte_len exceeds external payload".into(),
                            ));
                        }
                        if (flags & FLAG_AB_RESIZABLE) != 0 {
                            if extra > pad_max_len || (pad_max_len as usize) > ext.data.byte_len() {
                                return Err(VmError::Verify(
                                    "IBS0 resizable ArrayBuffer max_byte_len invalid".into(),
                                ));
                            }
                        } else if pad_max_len != 0 {
                            return Err(VmError::Verify(
                                "IBS0 fixed ArrayBuffer has non-zero pad".into(),
                            ));
                        }
                    }
                    sz
                }
                CellKind::TypedArray => {
                    let _ = typed_array_elem_size(aux)?;
                    core::mem::size_of::<TypedArrayCell>()
                }
                CellKind::BigInt => {
                    if off + 24 > buf.len() {
                        return Err(VmError::Verify("truncated IBS0 BigInt".into()));
                    }
                    match aux {
                        0 => {
                            if (flags & FLAG_EXTERNAL) != 0 || rd_i64_le(buf, off + 16) != 0 {
                                return Err(VmError::Verify(
                                    "IBS0 inline BigInt has invalid external/data_ptr fields"
                                        .into(),
                                ));
                            }
                        }
                        1 => {
                            if (flags & FLAG_EXTERNAL) == 0 {
                                return Err(VmError::Verify(
                                    "IBS0 external BigInt missing FLAG_EXTERNAL".into(),
                                ));
                            }
                            let raw_id = rd_i64_le(buf, off + 8);
                            if raw_id < 0 || raw_id > u32::MAX as i64 {
                                return Err(VmError::Verify(
                                    "IBS0 BigInt ext_id out of range".into(),
                                ));
                            }
                            let ext_id = raw_id as u32;
                            let ext = externals
                                .get(ext_id as usize)
                                .filter(|e| e.live)
                                .ok_or_else(|| {
                                    VmError::Verify("IBS0 BigInt invalid ext_id".into())
                                })?;
                            if claimed_exts[ext_id as usize] {
                                return Err(VmError::Verify(
                                    "IBS0 duplicate external payload ownership".into(),
                                ));
                            }
                            claimed_exts[ext_id as usize] = true;
                            let limbs = (extra & 0x7fff_ffff) as usize;
                            let need = limbs.checked_mul(4).ok_or_else(|| {
                                VmError::Verify("IBS0 BigInt limb overflow".into())
                            })?;
                            if need > ext.data.byte_len() {
                                return Err(VmError::Verify(
                                    "IBS0 BigInt limbs exceed external payload".into(),
                                ));
                            }
                        }
                        _ => return Err(VmError::Verify("invalid IBS0 BigInt aux".into())),
                    }
                    core::mem::size_of::<BigIntCell>()
                }
                CellKind::Promise => {
                    if aux > 2 {
                        return Err(VmError::Verify("invalid IBS0 Promise state".into()));
                    }
                    core::mem::size_of::<PromiseCell>()
                }
                CellKind::Map | CellKind::Set | CellKind::WeakMap | CellKind::WeakSet => {
                    core::mem::size_of::<CollectionCell>()
                }
                CellKind::RegExp => {
                    regexp_count += 1;
                    core::mem::size_of::<RegExpCell>()
                }
                CellKind::Proxy => core::mem::size_of::<ProxyCell>(),
                CellKind::WeakRef => core::mem::size_of::<WeakRefCell>(),
            };
            let sz = align8(raw_sz);
            if off.checked_add(sz).is_none_or(|e| e > buf.len()) {
                return Err(VmError::Verify(
                    "IBS0 cell extends past region boundary".into(),
                ));
            }
            let cage_off = base_addr + off as u32;
            cells.insert(
                cage_off,
                ValidCell {
                    kind,
                    flags,
                    aux,
                    extra,
                    in_old,
                    slice_off: off,
                },
            );
            off += sz;
        }
    }

    // Pass B: validate every in-cell pointer, SmallValue, shape ID, overflow capacity,
    // accessor pair, collection hash table, weak-entry ownership, and TypedArray view range.
    let rd_ptr = |buf: &[u8], off: usize| -> Result<HeapPtr32, VmError> {
        let v = rd_u32_le(buf, off);
        if (v & 7) != 0 {
            return Err(VmError::Verify("unaligned IBS0 in-cell HeapPtr32".into()));
        }
        Ok(HeapPtr32::new(v))
    };
    let check_not_host_slots = |ptr: HeapPtr32| -> Result<(), VmError> {
        if !host_slots.is_null() && ptr == host_slots {
            return Err(verr("IBS0 cell pointer aliases private host_slots WeakMap"));
        }
        Ok(())
    };

    // Track overflow accessor slots so SVA pass knows which slots may hold STAG_CELL accessor pairs,
    // and track WeakMap/WeakSet entries so FLAG_WEAK_ENTRIES arrays are strictly exclusively owned.
    let mut overflow_accessor_slots: crate::shape::FxHashMap<u32, HashSet<usize>> =
        crate::shape::FxHashMap::default();
    let mut weak_entries_owners = vec![false; cells.len()];
    let mut non_weak_sva_refs = vec![false; cells.len()];
    let mut mark_non_weak = |raw: u32| {
        if let Some(ci) = cells.get_idx(raw) {
            non_weak_sva_refs[ci] = true;
        }
    };

    // First sub-pass of Pass B: validate ObjectCells & Collections to populate overflow_accessor_slots
    // and weak_entries_owners before validating SmallValueArray contents.
    for cell in cells.values() {
        let buf = if cell.in_old { old_bytes } else { tpl };
        let off = cell.slice_off;
        match cell.kind {
            CellKind::Object => {
                if cell.extra == 0 || (cell.extra as usize) >= shapes.shapes.len() {
                    return Err(verr("IBS0 Object shape_id invalid or out of bounds"));
                }
                let overflow = rd_ptr(buf, off + 8)?;
                let proto = rd_ptr(buf, off + 12)?;
                check_not_host_slots(proto)?;
                validate_ptr_kind(
                    &cells,
                    overflow,
                    true,
                    |k| matches!(k, CellKind::SmallValueArray | CellKind::DictStorage),
                    "Object.overflow",
                )?;
                validate_ptr_kind(&cells, proto, true, is_object_family, "Object.proto")?;

                let inline_cap = cell.aux as usize;
                let (ov_len, ov_buf, ov_off) = if !overflow.is_null() {
                    mark_non_weak(overflow.raw());
                    let oc = &cells[&overflow.raw()];
                    let ob = if oc.in_old { old_bytes } else { tpl };
                    (
                        rd_u32_le(ob, oc.slice_off + 8) as usize,
                        Some(ob),
                        oc.slice_off,
                    )
                } else {
                    (0usize, None, 0usize)
                };
                let summary = &shape_summaries[cell.extra as usize];
                if inline_cap.saturating_add(ov_len) < summary.min_slots {
                    return Err(verr("IBS0 Object inline+overflow slots smaller than shape"));
                }
                let mut inline_acc = HashSet::new();
                for &slot in &summary.accessor_slots {
                    let sv = if slot < inline_cap {
                        inline_acc.insert(slot);
                        SmallValue(rd_u32_le(buf, off + 16 + slot * 4))
                    } else {
                        let ov_idx = slot - inline_cap;
                        overflow_accessor_slots
                            .entry(overflow.raw())
                            .or_default()
                            .insert(ov_idx);
                        let ob = ov_buf.ok_or_else(|| {
                            verr("IBS0 Object accessor slot missing overflow storage")
                        })?;
                        SmallValue(rd_u32_le(ob, ov_off + 16 + ov_idx * 4))
                    };
                    validate_accessor_pair_sv(&cells, tpl, old_bytes, symbols, host_slots, sv)?;
                }
                for i in 0..inline_cap {
                    if inline_acc.contains(&i) {
                        continue;
                    }
                    validate_small_value_with(
                        &cells,
                        symbols,
                        host_slots,
                        SmallValue(rd_u32_le(buf, off + 16 + i * 4)),
                        SvCellPolicy::ForbidCell,
                    )?;
                }
            }
            CellKind::Map | CellKind::Set | CellKind::WeakMap | CellKind::WeakSet => {
                let proto = rd_ptr(buf, off + 8)?;
                let entries = rd_ptr(buf, off + 12)?;
                let props = rd_ptr(buf, off + 16)?;
                let hash_table = rd_ptr(buf, off + 24)?;
                check_not_host_slots(proto)?;
                check_not_host_slots(props)?;
                validate_ptr_kind(&cells, proto, true, is_object_family, "Collection.proto")?;
                validate_ptr_kind(
                    &cells,
                    entries,
                    true,
                    |k| k == CellKind::SmallValueArray,
                    "Collection.entries",
                )?;
                validate_ptr_kind(
                    &cells,
                    props,
                    true,
                    |k| k == CellKind::Object,
                    "Collection.props",
                )?;
                validate_ptr_kind(
                    &cells,
                    hash_table,
                    true,
                    |k| k == CellKind::SmallValueArray,
                    "Collection.hash_table",
                )?;

                let is_weak = matches!(cell.kind, CellKind::WeakMap | CellKind::WeakSet);
                let stride: usize = if matches!(cell.kind, CellKind::Map | CellKind::WeakMap) {
                    2
                } else {
                    1
                };
                let ent_len = if !entries.is_null() {
                    let ec = &cells[&entries.raw()];
                    if is_weak {
                        if (ec.flags & FLAG_WEAK_ENTRIES) == 0 {
                            return Err(verr(
                                "IBS0 WeakMap/WeakSet entries missing FLAG_WEAK_ENTRIES",
                            ));
                        }
                        if let Some(ci) = cells.get_idx(entries.raw()) {
                            if weak_entries_owners[ci] {
                                return Err(verr("IBS0 WeakMap/WeakSet entries aliased"));
                            }
                            weak_entries_owners[ci] = true;
                        }
                    } else {
                        mark_non_weak(entries.raw());
                    }
                    let ebuf = if ec.in_old { old_bytes } else { tpl };
                    let elen = rd_u32_le(ebuf, ec.slice_off + 8) as usize;
                    if stride == 2 && (elen & 1) != 0 {
                        return Err(verr("IBS0 Map/WeakMap entries length not even"));
                    }
                    elen
                } else {
                    0usize
                };

                if !hash_table.is_null() {
                    if is_weak {
                        return Err(verr("IBS0 WeakMap/WeakSet cannot carry hash_table"));
                    }
                    mark_non_weak(hash_table.raw());
                    let hc = &cells[&hash_table.raw()];
                    let hbuf = if hc.in_old { old_bytes } else { tpl };
                    let hlen = rd_u32_le(hbuf, hc.slice_off + 8) as usize;
                    let occupied = rd_u32_le(hbuf, hc.slice_off + 12) as usize;
                    if hlen == 0 || !hlen.is_power_of_two() || occupied > hlen {
                        return Err(verr("IBS0 Collection hash_table invalid geometry"));
                    }
                    for b in 0..hlen {
                        let bsv = SmallValue(rd_u32_le(hbuf, hc.slice_off + 16 + b * 4));
                        if bsv == SmallValue::EMPTY {
                            continue;
                        }
                        if bsv.tag() != STAG_SMI {
                            return Err(verr("IBS0 Collection hash_table bucket not SMI/EMPTY"));
                        }
                        let idx = (bsv.0 as i32) >> 3;
                        if idx == -1 {
                            continue;
                        }
                        if idx < 0
                            || (stride == 2 && (idx & 1) != 0)
                            || (idx as usize).saturating_add(stride) > ent_len
                        {
                            return Err(verr(
                                "IBS0 Collection hash_table bucket index out of entries bounds",
                            ));
                        }
                    }
                }
            }
            _ => {}
        }
    }

    // Second sub-pass of Pass B: validate remaining cell kinds and SmallValueArray/DictStorage slots.
    for &(addr, ref cell) in &cells.entries {
        let buf = if cell.in_old { old_bytes } else { tpl };
        let off = cell.slice_off;
        match cell.kind {
            CellKind::BoxedDouble
            | CellKind::DoubleArray
            | CellKind::StringInline
            | CellKind::StringExternal
            | CellKind::BigInt
            | CellKind::Object
            | CellKind::Map
            | CellKind::Set
            | CellKind::WeakMap
            | CellKind::WeakSet => {}
            CellKind::StringSlice => {
                let (bo, bl, parent) = (
                    rd_u32_le(buf, off + 12),
                    rd_u32_le(buf, off + 16),
                    rd_ptr(buf, off + 20)?,
                );
                validate_ptr_kind(
                    &cells,
                    parent,
                    false,
                    |k| matches!(k, CellKind::StringInline | CellKind::StringExternal),
                    "StringSlice.parent",
                )?;
                let pcell = &cells[&parent.raw()];
                let pbuf = if pcell.in_old { old_bytes } else { tpl };
                let (pf, cf) = (
                    rd_u32_le(pbuf, pcell.slice_off) & FLAG_TWO_BYTE,
                    rd_u32_le(buf, off) & FLAG_TWO_BYTE,
                );
                let pb = if pf != 0 {
                    pcell.extra.saturating_mul(2)
                } else {
                    pcell.extra
                };
                if pf != cf || bo.checked_add(bl).is_none_or(|e| e > pb) {
                    return Err(verr("IBS0 StringSlice out of parent bounds"));
                }
            }
            CellKind::SmallValueArray | CellKind::DictStorage => {
                let len = rd_u32_le(buf, off + 8) as usize;
                let cap = cell.extra as usize;
                let acc_slots = overflow_accessor_slots.get(&addr);
                for i in 0..len {
                    if acc_slots.is_some_and(|s| s.contains(&i)) {
                        continue;
                    }
                    validate_small_value_with(
                        &cells,
                        symbols,
                        host_slots,
                        SmallValue(rd_u32_le(buf, off + 16 + i * 4)),
                        SvCellPolicy::ForbidCell,
                    )?;
                }
                for i in len..cap {
                    if SmallValue(rd_u32_le(buf, off + 16 + i * 4)) != SmallValue::EMPTY {
                        return Err(verr(
                            "IBS0 SmallValueArray/DictStorage has non-EMPTY slack slot",
                        ));
                    }
                }
            }
            CellKind::Array => {
                let (proto, storage, props) = (
                    rd_ptr(buf, off + 8)?,
                    rd_ptr(buf, off + 12)?,
                    rd_ptr(buf, off + 16)?,
                );
                let shape_id = rd_u32_le(buf, off + 20);
                check_not_host_slots(proto)?;
                check_not_host_slots(props)?;
                validate_ptr_kind(&cells, proto, true, is_object_family, "Array.proto")?;
                let ok_st = |k: CellKind| {
                    if cell.aux == 0 {
                        k == CellKind::DoubleArray
                    } else {
                        matches!(k, CellKind::SmallValueArray | CellKind::DictStorage)
                    }
                };
                validate_ptr_kind(&cells, storage, false, ok_st, "Array.storage")?;
                mark_non_weak(storage.raw());
                validate_ptr_kind(
                    &cells,
                    props,
                    true,
                    |k| k == CellKind::Object,
                    "Array.props",
                )?;
                if shape_id != 0 && (shape_id as usize) >= shapes.shapes.len() {
                    return Err(verr("IBS0 Array shape_id out of bounds"));
                }
            }
            CellKind::Closure => {
                let proto = rd_ptr(buf, off + 8)?;
                let inst_shape = rd_u32_le(buf, off + 12);
                let props = rd_ptr(buf, off + 16)?;
                let mod_id = rd_u32_le(buf, off + 20) as usize;
                check_not_host_slots(proto)?;
                check_not_host_slots(props)?;
                validate_ptr_kind(&cells, proto, true, is_object_family, "Closure.proto")?;
                validate_ptr_kind(
                    &cells,
                    props,
                    true,
                    |k| k == CellKind::Object,
                    "Closure.props",
                )?;
                if inst_shape != 0 && (inst_shape as usize) >= shapes.shapes.len() {
                    return Err(verr("IBS0 Closure instance_shape out of bounds"));
                }
                let view = mod_views
                    .get(mod_id)
                    .ok_or_else(|| verr("IBS0 Closure module_id out of bounds"))?;
                let meta = view
                    .function_meta(cell.extra)
                    .ok_or_else(|| verr("IBS0 Closure fn_id out of bounds"))?;
                if cell.aux < meta.num_upvalues {
                    return Err(verr("IBS0 Closure has fewer upvalues than fn metadata"));
                }
                for i in 0..(cell.aux as usize) {
                    validate_small_value_with(
                        &cells,
                        symbols,
                        host_slots,
                        SmallValue(rd_u32_le(buf, off + 24 + i * 4)),
                        SvCellPolicy::UpvalOnly,
                    )?;
                }
            }
            CellKind::UpvalCell => {
                validate_small_value_with(
                    &cells,
                    symbols,
                    host_slots,
                    SmallValue(rd_u32_le(buf, off + 8)),
                    SvCellPolicy::ForbidCell,
                )?;
            }
            CellKind::NativeFn => {
                let proto = rd_ptr(buf, off + 8)?;
                let props = rd_ptr(buf, off + 16)?;
                check_not_host_slots(proto)?;
                check_not_host_slots(props)?;
                validate_ptr_kind(&cells, proto, true, is_object_family, "NativeFn.proto")?;
                validate_ptr_kind(
                    &cells,
                    props,
                    true,
                    |k| k == CellKind::Object,
                    "NativeFn.props",
                )?;
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 20)?,
                    true,
                    is_string_kind,
                    "NativeFn.name_str",
                )?;
            }
            CellKind::ArrayBuffer => {
                let proto = rd_ptr(buf, off + 12)?;
                let props = rd_ptr(buf, off + 24)?;
                check_not_host_slots(proto)?;
                check_not_host_slots(props)?;
                validate_ptr_kind(&cells, proto, true, is_object_family, "ArrayBuffer.proto")?;
                validate_ptr_kind(
                    &cells,
                    props,
                    true,
                    |k| k == CellKind::Object,
                    "ArrayBuffer.props",
                )?;
            }
            CellKind::TypedArray => {
                let (elem_sz, elem_len) = (typed_array_elem_size(cell.aux)?, cell.extra);
                let (buffer, byte_offset, byte_len) = (
                    rd_ptr(buf, off + 8)?,
                    rd_u32_le(buf, off + 12),
                    rd_u32_le(buf, off + 16),
                );
                let proto = rd_ptr(buf, off + 20)?;
                let props = rd_ptr(buf, off + 32)?;
                check_not_host_slots(proto)?;
                check_not_host_slots(props)?;
                validate_ptr_kind(&cells, proto, true, is_object_family, "TypedArray.proto")?;
                validate_ptr_kind(
                    &cells,
                    props,
                    true,
                    |k| k == CellKind::Object,
                    "TypedArray.props",
                )?;
                let expected_bl = elem_len
                    .checked_mul(elem_sz)
                    .ok_or_else(|| verr("IBS0 TypedArray byte_len overflow"))?;
                if byte_len != expected_bl || !byte_offset.is_multiple_of(elem_sz) {
                    return Err(verr("IBS0 TypedArray view alignment/length invalid"));
                }
                if buffer.is_null() {
                    if elem_len != 0
                        || byte_offset != 0
                        || byte_len != 0
                        || rd_i64_le(buf, off + 24) != 0
                    {
                        return Err(verr(
                            "IBS0 non-empty or non-null-ptr TypedArray with null buffer",
                        ));
                    }
                } else {
                    validate_ptr_kind(
                        &cells,
                        buffer,
                        false,
                        |k| k == CellKind::ArrayBuffer,
                        "TypedArray.buffer",
                    )?;
                    let ab = cells[&buffer.raw()];
                    if byte_offset
                        .checked_add(byte_len)
                        .is_none_or(|e| e > ab.extra)
                    {
                        return Err(verr("IBS0 TypedArray view exceeds ArrayBuffer bounds"));
                    }
                }
            }
            CellKind::Promise => {
                let proto = rd_ptr(buf, off + 8)?;
                let reactions = rd_ptr(buf, off + 16)?;
                let props = rd_ptr(buf, off + 20)?;
                check_not_host_slots(proto)?;
                check_not_host_slots(props)?;
                validate_ptr_kind(&cells, proto, true, is_object_family, "Promise.proto")?;
                validate_small_value_with(
                    &cells,
                    symbols,
                    host_slots,
                    SmallValue(rd_u32_le(buf, off + 12)),
                    SvCellPolicy::ForbidCell,
                )?;
                validate_ptr_kind(
                    &cells,
                    reactions,
                    true,
                    |k| k == CellKind::SmallValueArray,
                    "Promise.reactions",
                )?;
                if !reactions.is_null() {
                    mark_non_weak(reactions.raw());
                    let rc = &cells[&reactions.raw()];
                    let rbuf = if rc.in_old { old_bytes } else { tpl };
                    let rlen = rd_u32_le(rbuf, rc.slice_off + 8) as usize;
                    if !rlen.is_multiple_of(3) {
                        return Err(verr("IBS0 Promise.reactions length not a multiple of 3"));
                    }
                    let mut i = 0;
                    while i < rlen {
                        let child_sv = SmallValue(rd_u32_le(rbuf, rc.slice_off + 16 + (i + 2) * 4));
                        if child_sv != SmallValue::UNDEFINED {
                            if child_sv.tag() != STAG_OBJECT {
                                return Err(verr(
                                    "IBS0 Promise reaction child not Promise/undefined",
                                ));
                            }
                            validate_ptr_kind(
                                &cells,
                                HeapPtr32::new(child_sv.0 & !7),
                                false,
                                |k| k == CellKind::Promise,
                                "Promise.reactions.child",
                            )?;
                        }
                        i += 3;
                    }
                }
                validate_ptr_kind(
                    &cells,
                    props,
                    true,
                    |k| k == CellKind::Object,
                    "Promise.props",
                )?;
            }
            CellKind::RegExp => {
                let proto = rd_ptr(buf, off + 8)?;
                let props = rd_ptr(buf, off + 24)?;
                check_not_host_slots(proto)?;
                check_not_host_slots(props)?;
                validate_ptr_kind(&cells, proto, true, is_object_family, "RegExp.proto")?;
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 12)?,
                    false,
                    is_string_kind,
                    "RegExp.source",
                )?;
                validate_small_value_with(
                    &cells,
                    symbols,
                    host_slots,
                    SmallValue(rd_u32_le(buf, off + 20)),
                    SvCellPolicy::ForbidCell,
                )?;
                validate_ptr_kind(
                    &cells,
                    props,
                    true,
                    |k| k == CellKind::Object,
                    "RegExp.props",
                )?;
            }
            CellKind::Proxy => {
                let target = rd_ptr(buf, off + 8)?;
                let handler = rd_ptr(buf, off + 12)?;
                check_not_host_slots(target)?;
                check_not_host_slots(handler)?;
                validate_ptr_kind(&cells, target, true, is_object_family, "Proxy.target")?;
                validate_ptr_kind(&cells, handler, true, is_object_family, "Proxy.handler")?;
            }
            CellKind::WeakRef => {
                let proto = rd_ptr(buf, off + 8)?;
                let props = rd_ptr(buf, off + 16)?;
                check_not_host_slots(proto)?;
                check_not_host_slots(props)?;
                validate_ptr_kind(&cells, proto, true, is_object_family, "WeakRef.proto")?;
                let tv = SmallValue(rd_u32_le(buf, off + 12));
                if tv != SmallValue::UNDEFINED {
                    if tv.tag() == STAG_SYM_OR_CAP {
                        validate_small_value_with(
                            &cells,
                            symbols,
                            host_slots,
                            tv,
                            SvCellPolicy::ForbidCell,
                        )?;
                    } else if tv.tag() == STAG_OBJECT {
                        let tp = HeapPtr32::new(tv.0 & !7);
                        check_not_host_slots(tp)?;
                        validate_ptr_kind(&cells, tp, false, is_object_family, "WeakRef.target")?;
                    } else {
                        return Err(verr("invalid IBS0 WeakRef.target kind"));
                    }
                }
                validate_ptr_kind(
                    &cells,
                    props,
                    true,
                    |k| k == CellKind::Object,
                    "WeakRef.props",
                )?;
            }
        }
    }

    // Ensure FLAG_WEAK_ENTRIES SmallValueArrays are strictly exclusively owned by WeakMap/WeakSet.
    for &addr in &weak_sva_addrs {
        let Some(ci) = cells.get_idx(addr) else {
            return Err(verr("IBS0 FLAG_WEAK_ENTRIES SmallValueArray missing"));
        };
        if !weak_entries_owners[ci] || non_weak_sva_refs[ci] {
            return Err(verr(
                "IBS0 FLAG_WEAK_ENTRIES SmallValueArray unowned or aliased",
            ));
        }
    }

    // Pass C: validate all root offsets (intrinsics, host_slots, atoms, regexps, mod_strings, bound_callbacks).
    validate_snapshot_roots(
        &cells,
        tpl,
        old_bytes,
        intrinsics,
        host_slots,
        atoms,
        symbols,
        regexp_ptrs,
        regexp_count,
        saved_modules,
        bound_callbacks,
        promise_settled,
        combinator_remaining,
        web_slots,
        abort_signal_atom,
        template_cache,
    )
}
