//! Tier 3 host execution contract: persistent GC-traced `HostRoot`, host-settled `HostPromise`,
//! resumable idle microtask draining, turn-scoped cancellation, and deterministic `ArrayBuffer`
//! detachment.
//!
//! @ref LLP 0005.001#tier-3--persistent-hostroot-hostpromise-bounded-overdraw-fuel-and-idle-drain-cratesibex-vmsrchostrs — Exact3 host execution contract

use crate::builtins::ExternalNativeFn;
use crate::fuel::{
    TURN_IDLE, TURN_PAUSED_DRAIN_FRAME, TURN_PAUSED_DRAIN_QUEUE, TURN_PAUSED_MODULE,
};
use crate::object::alloc_native_fn;
use crate::promise::{PROMISE_REJECTED, alloc_promise, resolve_promise, settle_promise};
use crate::vm::{RunOutcome, Vm, VmError};
use ibex_heap::OutOfMemory;
use ibex_heap::{ArrayBufferCell, CellHeader, CellKind, FLAG_EXTERNAL, FLAG_HOST_ARENA};
use ibex_value::HeapPtr32;
use ibex_value::Value;
use std::sync::Arc;

/// Deterministic or wall-clock time source for `Date.now()`, `new Date()`, and `Intl`.
///
/// @ref LLP 0005.005#2-deterministic-hostenv-complete-date-unicode-p-and-opt-in-icu4x-intl — deterministic HostEnv clock
#[derive(Clone, Default)]
pub enum HostClock {
    /// Real wall clock (`SystemTime::now()`).
    #[default]
    System,
    /// Fixed deterministic UTC epoch milliseconds (for replay and unit tests).
    Fixed(i64),
    /// Custom deterministic callback returning UTC epoch milliseconds.
    Callback(Arc<dyn Fn() -> i64 + Send + Sync>),
}

impl core::fmt::Debug for HostClock {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::System => f.write_str("HostClock::System"),
            Self::Fixed(ms) => f.debug_tuple("HostClock::Fixed").field(ms).finish(),
            Self::Callback(_) => f.write_str("HostClock::Callback(..)"),
        }
    }
}

impl HostClock {
    /// Read current UTC epoch milliseconds according to this clock source.
    pub fn now_ms(&self) -> i64 {
        match self {
            Self::System => std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_millis() as i64)
                .unwrap_or(0),
            Self::Fixed(ms) => *ms,
            Self::Callback(cb) => cb(),
        }
    }
}

/// Structured console log level delivered to [`HostConsole`] callbacks.
///
/// @ref LLP 0006.001#2-phase-0-prerequisites-in-ibex3-explicit-exists-vs-to-build — structured console sink
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum ConsoleLevel {
    Log,
    Info,
    Warn,
    Error,
    Debug,
}

impl ConsoleLevel {
    #[inline]
    pub const fn from_bound_cap(tag: u32) -> Self {
        match tag {
            1 => Self::Info,
            2 => Self::Warn,
            3 => Self::Error,
            4 => Self::Debug,
            _ => Self::Log,
        }
    }

    #[inline]
    pub const fn prefix(self) -> &'static str {
        match self {
            Self::Log => "[log]",
            Self::Info => "[info]",
            Self::Warn => "[warn]",
            Self::Error => "[error]",
            Self::Debug => "[debug]",
        }
    }
}

/// Pluggable host entropy source outside the GC heap (snapshot-safe).
///
/// Backed into both JS `Math.random()` and `Vm::host_random_bytes(...)` so Exact3's
/// `SessionCrypto` and JS randomness share one deterministic, draw-counted entropy source.
///
/// @ref LLP 0006.001#2-phase-0-prerequisites-in-ibex3-explicit-exists-vs-to-build — unified HostEnv RNG
pub trait HostRngSource: Send + Sync {
    fn next_u64(&self) -> Result<u64, String>;
    fn fill_bytes(&self, dest: &mut [u8]) -> Result<(), String> {
        let mut i = 0;
        while i < dest.len() {
            let word = self.next_u64()?.to_le_bytes();
            let take = (dest.len() - i).min(8);
            dest[i..i + take].copy_from_slice(&word[..take]);
            i += take;
        }
        Ok(())
    }
}

struct FnRngSource<F, G> {
    next_u64_fn: F,
    fill_bytes_fn: Option<G>,
}

impl<F, G> HostRngSource for FnRngSource<F, G>
where
    F: Fn() -> Result<u64, String> + Send + Sync,
    G: Fn(&mut [u8]) -> Result<(), String> + Send + Sync,
{
    fn next_u64(&self) -> Result<u64, String> {
        (self.next_u64_fn)()
    }
    fn fill_bytes(&self, dest: &mut [u8]) -> Result<(), String> {
        if let Some(ref f) = self.fill_bytes_fn {
            f(dest)
        } else {
            let mut i = 0;
            while i < dest.len() {
                let word = (self.next_u64_fn)()?.to_le_bytes();
                let take = (dest.len() - i).min(8);
                dest[i..i + take].copy_from_slice(&word[..take]);
                i += take;
            }
            Ok(())
        }
    }
}

/// Cloneable, snapshot-safe host RNG handle attached to [`HostEnv`].
#[derive(Clone)]
pub struct HostRng(pub Arc<dyn HostRngSource>);

impl core::fmt::Debug for HostRng {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("HostRng(..)")
    }
}

impl HostRng {
    pub fn from_next_u64<F: Fn() -> u64 + Send + Sync + 'static>(f: F) -> Self {
        Self(Arc::new(FnRngSource::<
            _,
            fn(&mut [u8]) -> Result<(), String>,
        > {
            next_u64_fn: move || Ok(f()),
            fill_bytes_fn: None,
        }))
    }

    pub fn from_callbacks<F, G>(next_u64_fn: F, fill_bytes_fn: G) -> Self
    where
        F: Fn() -> Result<u64, String> + Send + Sync + 'static,
        G: Fn(&mut [u8]) -> Result<(), String> + Send + Sync + 'static,
    {
        Self(Arc::new(FnRngSource {
            next_u64_fn,
            fill_bytes_fn: Some(fill_bytes_fn),
        }))
    }

    #[inline]
    pub fn rng_next_u64(&self) -> Result<u64, String> {
        self.0.next_u64()
    }

    #[inline]
    pub fn rng_fill_bytes(&self, dest: &mut [u8]) -> Result<(), String> {
        self.0.fill_bytes(dest)
    }
}

/// Callback type for structured `console.*` output.
pub type HostConsoleCallback = Arc<dyn Fn(ConsoleLevel, &str) + Send + Sync>;

/// Cloneable, snapshot-safe structured `console.*` sink attached to [`HostEnv`].
#[derive(Clone)]
pub struct HostConsole(pub HostConsoleCallback);

impl core::fmt::Debug for HostConsole {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("HostConsole(..)")
    }
}

impl HostConsole {
    pub fn new<F: Fn(ConsoleLevel, &str) + Send + Sync + 'static>(f: F) -> Self {
        Self(Arc::new(f))
    }

    /// Silent sink dropping all `console.*` / `print` output (zero ambient stdout authority).
    pub fn silent() -> Self {
        Self(Arc::new(|_, _| {}))
    }

    #[inline]
    pub fn emit(&self, level: ConsoleLevel, msg: &str) {
        (self.0)(level, msg);
    }
}

/// Cryptographic RNG source backing Web Crypto (`crypto.getRandomValues`, `crypto.randomUUID`,
/// `subtle.generateKey`, and multipart boundaries). Strictly isolated from `Math.random()` /
/// `Vm::rng_state` so non-crypto PRNGs and `RealmTemplate` resets can NEVER replay or correlate
/// cryptographic secrets.
#[derive(Clone, Debug, Default)]
pub enum HostCryptoRng {
    /// OS CSPRNG (`arc4random_buf` on Apple/BSD, `/dev/urandom` on other Unix; fails closed elsewhere).
    #[default]
    OsCsprng,
    /// Host-supplied CSPRNG (e.g., Exact3 `SessionCrypto` or an explicit replay harness).
    Custom(HostRng),
    /// Explicitly disabled: every cryptographic entropy draw fails closed with an error.
    Disabled,
}

fn os_csprng_fill(dest: &mut [u8]) -> Result<(), String> {
    if dest.is_empty() {
        return Ok(());
    }
    #[cfg(any(
        target_os = "macos",
        target_os = "ios",
        target_os = "tvos",
        target_os = "watchos",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd"
    ))]
    {
        unsafe extern "C" {
            fn arc4random_buf(buf: *mut core::ffi::c_void, nbytes: usize);
        }
        unsafe { arc4random_buf(dest.as_mut_ptr() as *mut core::ffi::c_void, dest.len()) };
        Ok(())
    }
    #[cfg(all(
        unix,
        not(any(
            target_os = "macos",
            target_os = "ios",
            target_os = "tvos",
            target_os = "watchos",
            target_os = "freebsd",
            target_os = "openbsd",
            target_os = "netbsd"
        ))
    ))]
    {
        use std::io::Read;
        let mut f = std::fs::File::open("/dev/urandom")
            .map_err(|e| format!("failed to open OS CSPRNG (/dev/urandom): {e}"))?;
        f.read_exact(dest)
            .map_err(|e| format!("failed to read OS CSPRNG (/dev/urandom): {e}"))?;
        Ok(())
    }
    #[cfg(not(unix))]
    {
        let _ = dest;
        Err("OS CSPRNG unavailable on this platform; configure HostEnv::crypto_rng".to_owned())
    }
}

/// Deterministic realm host environment inputs (clock, RNG, structured console sink, default
/// BCP 47 locale, and time zone offset) living strictly outside the GC heap (snapshot-safe).
///
/// @ref LLP 0005.005#2-deterministic-hostenv-complete-date-unicode-p-and-opt-in-icu4x-intl — realm HostEnv contract
/// @ref LLP 0006.001#2-phase-0-prerequisites-in-ibex3-explicit-exists-vs-to-build — unified HostEnv outside the heap
#[derive(Clone, Debug)]
pub struct HostEnv {
    pub clock: HostClock,
    /// Optional explicit performance time origin in UTC epoch milliseconds (LLP 0010).
    /// When `Some`, `performance.timeOrigin` returns this value and advancing `clock` does not reset it.
    pub time_origin_ms: Option<f64>,
    pub default_locale: String,
    /// Local time zone offset in minutes east of UTC (e.g. `0` for UTC, `-480` for UTC-8,
    /// `+540` for UTC+9). JS `Date.prototype.getTimezoneOffset()` returns `-tz_offset_minutes`.
    pub tz_offset_minutes: i32,
    /// Optional pluggable RNG backing `Math.random()` and `Vm::host_random_bytes`.
    pub rng: Option<HostRng>,
    /// Dedicated cryptographic RNG backing Web Crypto (`Vm::host_crypto_random_bytes`).
    /// Never shares state with `Math.random()` or `Vm::rng_state`, and never falls back to xorshift64.
    pub crypto_rng: HostCryptoRng,
    /// Optional structured console callback capturing `console.{log,info,warn,error,debug}`.
    pub console: Option<HostConsole>,
    /// Optional timer coarsening bucket in microseconds (`0` = full resolution, default).
    /// Set to e.g. `100` (100 µs) or `1000` (1 ms) in multi-tenant sandboxes to reduce high-res
    /// timing side-channel resolution on `performance.now()` (and `Date.now()` when `>= 1000` µs).
    pub timer_resolution_us: u64,
}

impl HostEnv {
    /// Deterministic sandboxed environment with zero ambient wall clock, zero ambient CSPRNG,
    /// and zero ambient stdout/stderr (`HostConsole::silent()`).
    ///
    /// @ref LLP 0015#6-phased-execution-plan — zero-ambient HostEnv console routing
    pub fn sandboxed(fixed_epoch_ms: i64) -> Self {
        Self {
            clock: HostClock::Fixed(fixed_epoch_ms),
            time_origin_ms: Some(fixed_epoch_ms as f64),
            default_locale: "en-US".to_string(),
            tz_offset_minutes: 0,
            rng: None,
            crypto_rng: HostCryptoRng::Disabled,
            console: Some(HostConsole::silent()),
            timer_resolution_us: 0,
        }
    }

    /// Read current UTC epoch milliseconds from `self.clock`.
    #[inline]
    pub fn now_epoch_ms(&self) -> i64 {
        self.clock.now_ms()
    }
}

impl Default for HostEnv {
    fn default() -> Self {
        Self {
            clock: HostClock::System,
            time_origin_ms: None,
            default_locale: "en-US".to_string(),
            tz_offset_minutes: 0,
            rng: None,
            crypto_rng: HostCryptoRng::OsCsprng,
            console: None,
            timer_resolution_us: 0,
        }
    }
}

/// Concrete per-`Vm` host abort-cancellation hook registry (zero heap allocation when unused).
/// Cleared unconditionally on `Vm::drop` and `Vm::reset_from_template_with_root`, and rejected by
/// `capture_realm_template` / `save_snapshot` if non-empty.
///
/// @ref LLP 0010#layer-0-vm--compiler-prerequisites-ibex-heap-ibex-bc-ibex-vm-ibex-compile-ibex-aot — per-VM abort hook registry
pub type AbortHookCallback = Box<dyn FnOnce() + Send + 'static>;

#[derive(Default)]
pub struct AbortHookTable {
    inner: std::sync::Mutex<std::collections::BTreeMap<u64, Vec<(u64, AbortHookCallback)>>>,
    next_hook_id: std::sync::atomic::AtomicU64,
    /// Optional per-VM opaque host extension slots (0: WebSocket, 1: HTTP stream, 2: Compression,
    /// 3: SubtleCrypto), dropped automatically on `Vm::drop` and cleared on template reset.
    host_ext: std::sync::Mutex<[Option<Arc<dyn std::any::Any + Send + Sync>>; 4]>,
    /// Count of live external host resources (e.g. open WebSockets / HTTP streams) that prevent snapshotting.
    live_resources: std::sync::atomic::AtomicUsize,
}

impl AbortHookTable {
    /// Returns `true` iff no abort hooks or live host resources were ever registered on this table.
    ///
    /// @ref LLP 0007.004#23-pristine-aborthooktable-reuse-cratesibex-vmsrchostrs-realm_templaters — avoid Arc alloc on reset
    #[inline]
    pub fn is_pristine(&self) -> bool {
        self.next_hook_id.load(std::sync::atomic::Ordering::Relaxed) == 0
            && self.live_resources.load(std::sync::atomic::Ordering::Relaxed) == 0
    }

    pub fn register(&self, signal_id: u64, cb: AbortHookCallback) -> u64 {
        let hook_id = self
            .next_hook_id
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed)
            + 1;
        self.inner
            .lock()
            .unwrap()
            .entry(signal_id)
            .or_default()
            .push((hook_id, cb));
        hook_id
    }

    pub fn unregister(&self, signal_id: u64, hook_id: u64) -> bool {
        let mut map = self.inner.lock().unwrap();
        let Some(list) = map.get_mut(&signal_id) else {
            return false;
        };
        let prev = list.len();
        list.retain(|(hid, _)| *hid != hook_id);
        let removed = list.len() != prev;
        if list.is_empty() {
            map.remove(&signal_id);
        }
        removed
    }

    pub fn fire(&self, signal_id: u64) {
        let hooks = self.inner.lock().unwrap().remove(&signal_id);
        if let Some(list) = hooks {
            for (_, cb) in list {
                cb();
            }
        }
    }

    pub fn set_host_ext(&self, ext: Option<Arc<dyn std::any::Any + Send + Sync>>) {
        self.set_host_ext_slot(0, ext);
    }

    pub fn host_ext(&self) -> Option<Arc<dyn std::any::Any + Send + Sync>> {
        self.host_ext_slot(0)
    }

    pub fn set_host_ext_slot(
        &self,
        slot: usize,
        ext: Option<Arc<dyn std::any::Any + Send + Sync>>,
    ) {
        self.host_ext.lock().unwrap()[slot] = ext;
    }

    pub fn host_ext_slot(&self, slot: usize) -> Option<Arc<dyn std::any::Any + Send + Sync>> {
        self.host_ext.lock().unwrap()[slot].clone()
    }

    pub fn inc_live_resources(&self) {
        self.live_resources
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }

    pub fn dec_live_resources(&self) {
        let _ = self.live_resources.try_update(
            std::sync::atomic::Ordering::Relaxed,
            std::sync::atomic::Ordering::Relaxed,
            |n| Some(n.saturating_sub(1)),
        );
    }

    pub fn live_resource_count(&self) -> usize {
        self.live_resources
            .load(std::sync::atomic::Ordering::Relaxed)
    }

    pub fn is_empty(&self) -> bool {
        self.inner.lock().unwrap().is_empty() && self.live_resource_count() == 0
    }

    /// Clone persistent VM `host_ext` slots (such as `ibex-web-core` `SubtleCryptoBackend` /
    /// `CodecTable`) so a `RealmTemplate` reset can install a fresh `AbortHookTable` `Arc`
    /// (isolating stale per-turn resource guards) while keeping persistent host extensions.
    ///
    /// @ref LLP 0014.001#23-realmtemplate-reset-hygiene-fixes-caught-by-panel — preserve persistent host_ext on reset
    pub fn clone_host_ext(&self) -> [Option<Arc<dyn std::any::Any + Send + Sync>>; 4] {
        self.host_ext.lock().unwrap().clone()
    }

    pub fn with_host_ext(ext: [Option<Arc<dyn std::any::Any + Send + Sync>>; 4]) -> Self {
        Self {
            inner: std::sync::Mutex::new(std::collections::BTreeMap::new()),
            next_hook_id: std::sync::atomic::AtomicU64::new(0),
            host_ext: std::sync::Mutex::new(ext),
            live_resources: std::sync::atomic::AtomicUsize::new(0),
        }
    }

    pub fn clear_turn_hooks(&self) {
        self.inner.lock().unwrap().clear();
        self.live_resources
            .store(0, std::sync::atomic::Ordering::Relaxed);
    }

    pub fn clear(&self) {
        self.clear_turn_hooks();
        *self.host_ext.lock().unwrap() = Default::default();
    }
}

#[derive(Copy, Clone)]
pub(crate) struct ExternalNativeEntry {
    pub(crate) name: Option<&'static str>,
    pub(crate) func: ExternalNativeFn,
}

/// Register a stateless external native dispatcher function on `vm` and return its `u16` module ID.
/// Idempotent: registering the same function pointer again returns its existing ID.
pub fn register_external_native(vm: &mut Vm, f: ExternalNativeFn) -> u16 {
    if let Some(pos) = vm
        .external_natives
        .iter()
        .position(|e| e.func as usize == f as usize)
    {
        return pos as u16;
    }
    let id = vm.external_natives.len();
    assert!(
        id < u16::MAX as usize,
        "too many external native dispatchers registered"
    );
    vm.external_natives.push(ExternalNativeEntry {
        name: None,
        func: f,
    });
    id as u16
}

/// Register a named external native dispatcher on `vm` for portable `IBS0` snapshot rebinding.
///
/// @ref LLP 0010#layer-0-vm--compiler-prerequisites-ibex-heap-ibex-bc-ibex-vm-ibex-compile-ibex-aot — stable named ExternalNative in IBS0
pub fn register_named_external_native(vm: &mut Vm, name: &'static str, f: ExternalNativeFn) -> u16 {
    if let Some(pos) = vm
        .external_natives
        .iter()
        .position(|e| e.name == Some(name) || e.func as usize == f as usize)
    {
        vm.external_natives[pos].name = Some(name);
        return pos as u16;
    }
    let id = vm.external_natives.len();
    assert!(
        id < u16::MAX as usize,
        "too many external native dispatchers registered"
    );
    vm.external_natives.push(ExternalNativeEntry {
        name: Some(name),
        func: f,
    });
    id as u16
}

pub(crate) fn lookup_external_native(vm: &Vm, mod_id: usize) -> Option<ExternalNativeFn> {
    vm.external_natives.get(mod_id).map(|e| e.func)
}

pub(crate) fn external_native_name(vm: &Vm, mod_id: u16) -> Option<&'static str> {
    vm.external_natives
        .get(mod_id as usize)
        .and_then(|e| e.name)
}

pub(crate) fn lookup_external_native_by_name(vm: &Vm, name: &str) -> Option<u16> {
    vm.external_natives
        .iter()
        .position(|e| e.name == Some(name))
        .map(|i| i as u16)
}

/// Scan the compacted heap for `InvokeExternalNative` cells and build a portable `(mod_id, name)`
/// table for `IBS0` snapshots; fails closed if any external native dispatcher is unnamed.
pub(crate) fn collect_snapshot_ext_natives(vm: &Vm) -> Result<Vec<(u16, &'static str)>, VmError> {
    let mut seen = std::collections::BTreeMap::<u16, &'static str>::new();
    let mut err: Option<VmError> = None;
    vm.heap.for_each_live_cell(|_ptr, hdr, p| {
        if err.is_some() || hdr.kind() != Some(ibex_heap::CellKind::NativeFn) {
            return;
        }
        let nf = unsafe { &*(p as *const ibex_heap::NativeFnCell) };
        if nf.header.extra == crate::builtin_ids::BuiltinId::InvokeExternalNative as u32 {
            let mod_id = (nf.bound_cap >> 16) as u16;
            if let std::collections::btree_map::Entry::Vacant(e) = seen.entry(mod_id) {
                match external_native_name(vm, mod_id) {
                    Some(name) => {
                        e.insert(name);
                    }
                    None => {
                        err = Some(VmError::Verify(format!(
                            "cannot save IBS0 snapshot with unnamed ExternalNative dispatcher {mod_id}"
                        )));
                    }
                }
            }
        }
    });
    if let Some(e) = err {
        return Err(e);
    }
    Ok(seen.into_iter().collect())
}

/// Rebind all `InvokeExternalNative` `NativeFnCell` module IDs in a restored `IBS0` VM using the
/// serialized `(old_mod_id, name)` table; fails closed if any dispatcher is unregistered.
pub(crate) fn rebind_snapshot_ext_natives(
    vm: &mut Vm,
    table: &[(u16, String)],
) -> Result<(), VmError> {
    let mut remap = std::collections::HashMap::<u16, u16>::with_capacity(table.len());
    for (old_id, name) in table {
        let new_id = lookup_external_native_by_name(vm, name).ok_or_else(|| {
            VmError::Verify(format!(
                "IBS0 snapshot requires unregistered ExternalNative dispatcher '{name}'"
            ))
        })?;
        if remap.insert(*old_id, new_id).is_some() {
            return Err(VmError::Verify(format!(
                "duplicate IBS0 ExternalNative old_id {old_id}"
            )));
        }
    }
    let mut err: Option<VmError> = None;
    vm.heap.for_each_live_cell(|_ptr, hdr, p| {
        if err.is_some() || hdr.kind() != Some(ibex_heap::CellKind::NativeFn) {
            return;
        }
        let nf = unsafe { &mut *(p as *mut ibex_heap::NativeFnCell) };
        if nf.header.extra == crate::builtin_ids::BuiltinId::InvokeExternalNative as u32 {
            let old_id = (nf.bound_cap >> 16) as u16;
            if let Some(&new_id) = remap.get(&old_id) {
                nf.bound_cap = ((new_id as u32) << 16) | (nf.bound_cap & 0xFFFF);
            } else {
                err = Some(VmError::Verify(format!(
                    "IBS0 snapshot InvokeExternalNative mod_id {old_id} missing from dispatcher table"
                )));
            }
        }
    });
    if let Some(e) = err {
        return Err(e);
    }
    Ok(())
}

/// Allocate a `NativeFnCell` backed by a registered [`ExternalNativeFn`] dispatcher and `op_id`.
pub fn alloc_external_native_fn(
    vm: &mut Vm,
    name: &str,
    mod_id: u16,
    op_id: u16,
) -> Result<HeapPtr32, OutOfMemory> {
    let packed = ((mod_id as u32) << 16) | ((op_id & 0x7FFF) as u32);
    alloc_native_fn(
        vm,
        crate::builtin_ids::BuiltinId::InvokeExternalNative as u32,
        name,
        packed,
    )
}

/// Allocate a non-constructor `NativeFnCell` backed by a registered [`ExternalNativeFn`]
/// dispatcher (`isConstructor(fn) === false`, throws `TypeError` on `new` / `Reflect.construct`).
pub fn alloc_external_native_method(
    vm: &mut Vm,
    name: &str,
    mod_id: u16,
    op_id: u16,
) -> Result<HeapPtr32, OutOfMemory> {
    let packed = ((mod_id as u32) << 16) | 0x8000 | ((op_id & 0x7FFF) as u32);
    alloc_native_fn(
        vm,
        crate::builtin_ids::BuiltinId::InvokeExternalNative as u32,
        name,
        packed,
    )
}

impl Vm {
    /// Consume `new.target` when invoked via `new` or `Reflect.construct` on an external native
    /// constructor (`None` when invoked as an ordinary function call).
    pub fn take_external_new_target(&mut self) -> Option<Value> {
        if let Some(&(0, root_idx)) = self.construct_targets.last() {
            self.construct_targets.pop();
            Some(self.root_at(root_idx))
        } else {
            None
        }
    }
}

/// Backing slot inside `VmRoots::host_roots`, traced on every minor and major GC.
#[derive(Copy, Clone, Debug)]
pub struct HostRootSlot {
    pub value: Value,
    pub generation: u32,
    pub turn_id: u32,
    pub live: bool,
    pub is_promise: bool,
}

/// Persistent, GC-traced, non-`Copy` handle to a JS value owned by the Rust host across turns.
///
/// Unpin explicitly via [`Vm::unpin_host_root`] or bulk-clear via [`Vm::unpin_turn_roots`] /
/// [`Vm::cancel_turn`]. Stale handles (e.g. after turn cancellation or unpinning) are detected
/// deterministically by generation counter checks.
///
/// @ref LLP 0005.001#tier-3--persistent-hostroot-hostpromise-bounded-overdraw-fuel-and-idle-drain-cratesibex-vmsrchostrs — persistent HostRoot
#[derive(Debug, Eq, PartialEq)]
pub struct HostRoot {
    pub index: u32,
    pub generation: u32,
    pub turn_id: u32,
}

impl HostRoot {
    #[inline]
    pub fn turn_id(&self) -> u32 {
        self.turn_id
    }
}

/// Host-owned handle to a pending JS `Promise` created via [`Vm::create_host_promise`].
///
/// Consumed (one-shot) by [`Vm::resolve_host_promise`] or [`Vm::reject_host_promise`],
/// delegating directly to `promise::resolve_promise` / `promise::settle_promise` so thenable
/// adoption, cycle checks, and microtask enqueuing match JS promises identically.
///
/// @ref LLP 0005.001#tier-3--persistent-hostroot-hostpromise-bounded-overdraw-fuel-and-idle-drain-cratesibex-vmsrchostrs — HostPromise
#[derive(Debug, Eq, PartialEq)]
pub struct HostPromise {
    root: HostRoot,
}

impl HostPromise {
    #[inline]
    pub fn turn_id(&self) -> u32 {
        self.root.turn_id
    }

    /// Borrow the underlying [`HostRoot`] (e.g., to inspect the pinned Promise value).
    #[inline]
    pub fn host_root(&self) -> &HostRoot {
        &self.root
    }

    /// Consume this handle and return its underlying [`HostRoot`] (e.g. for `unpin_host_root`).
    #[inline]
    pub fn into_host_root(self) -> HostRoot {
        self.root
    }
}

impl Vm {
    /// Replace the realm's clock source (preserving explicit `host_env.time_origin_ms`).
    #[inline]
    pub fn set_host_clock(&mut self, clock: HostClock) {
        self.host_env.clock = clock;
    }

    /// Read the realm's `performance.timeOrigin` in UTC epoch milliseconds (lazily latched on
    /// first read for `HostClock::System`, or explicit `HostEnv::time_origin_ms` when provided).
    ///
    /// @ref LLP 0010#layer-0-vm--compiler-prerequisites-ibex-heap-ibex-bc-ibex-vm-ibex-compile-ibex-aot — explicit HostEnv.time_origin_ms & monotonic perf_now_ms
    pub fn time_origin_ms(&mut self) -> f64 {
        if let Some(origin) = self.host_env.time_origin_ms {
            return origin;
        }
        if let Some(origin) = self.system_origin_ms {
            return origin;
        }
        let origin = self.host_env.clock.now_ms() as f64;
        self.system_origin_ms = Some(origin);
        origin
    }

    /// Read monotonically non-decreasing `performance.now()` milliseconds since `timeOrigin`.
    /// When `host_env.timer_resolution_us > 0`, quantizes readings down to multiples of that
    /// bucket (in microseconds) to mitigate high-resolution timing side channels.
    pub fn perf_now_ms(&mut self) -> f64 {
        let raw = match self.host_env.clock {
            HostClock::System => {
                let _ = self.time_origin_ms();
                self.start_instant.elapsed().as_secs_f64() * 1000.0
            }
            _ => {
                let origin = self.time_origin_ms();
                (self.host_env.clock.now_ms() as f64 - origin).max(0.0)
            }
        };
        let quantized = if self.host_env.timer_resolution_us > 0 {
            let step_ms = (self.host_env.timer_resolution_us as f64) / 1000.0;
            (raw / step_ms).floor() * step_ms
        } else {
            raw
        };
        if quantized > self.last_perf_now_ms {
            self.last_perf_now_ms = quantized;
        }
        self.last_perf_now_ms
    }

    #[inline]
    pub fn web_slot(&self, idx: usize) -> Value {
        self.roots.web_slots[idx]
    }

    #[inline]
    pub fn set_web_slot(&mut self, idx: usize, val: Value) {
        self.roots.web_slots[idx] = val;
    }

    /// If `val` is a rejected `Promise`, return its rejection reason `Value`.
    pub fn promise_rejection(&self, val: Value) -> Option<Value> {
        let ptr = val.as_ptr().filter(|_| val.is_object())?;
        let pr = unsafe { &*(self.heap.ptr_to_raw(ptr) as *const ibex_heap::PromiseCell) };
        if pr.header.kind() == Some(ibex_heap::CellKind::Promise)
            && pr.header.aux() == crate::promise::PROMISE_REJECTED
        {
            Some(self.unpack_small_value(pr.result))
        } else {
            None
        }
    }
    fn pin_host_root_inner(&mut self, val: Value, turn_id: u32, is_promise: bool) -> HostRoot {
        if let Some(idx) = self.roots.host_root_free.pop() {
            let slot = &mut self.roots.host_roots[idx as usize];
            debug_assert!(!slot.live);
            slot.value = val;
            slot.turn_id = turn_id;
            slot.live = true;
            slot.is_promise = is_promise;
            self.roots.live_host_roots += 1;
            HostRoot {
                index: idx,
                generation: slot.generation,
                turn_id,
            }
        } else {
            let idx = self.roots.host_roots.len() as u32;
            self.roots.host_roots.push(HostRootSlot {
                value: val,
                generation: 1,
                turn_id,
                live: true,
                is_promise,
            });
            self.roots.live_host_roots += 1;
            HostRoot {
                index: idx,
                generation: 1,
                turn_id,
            }
        }
    }

    pub(crate) fn unpin_host_root_slot(&mut self, idx: usize) -> bool {
        let Some(slot) = self.roots.host_roots.get_mut(idx) else {
            return false;
        };
        if !slot.live {
            return false;
        }
        slot.live = false;
        slot.is_promise = false;
        slot.value = Value::UNDEFINED;
        slot.generation = slot.generation.wrapping_add(1);
        self.roots.host_root_free.push(idx as u32);
        self.roots.live_host_roots -= 1;
        true
    }

    /// Number of currently live persistent `HostRoot` entries (including pending `HostPromise`s).
    #[inline]
    pub fn live_host_root_count(&self) -> usize {
        self.roots.live_host_roots
    }

    /// Pin a JS `Value` as a persistent GC-traced [`HostRoot`] associated with `turn_id`.
    #[must_use]
    pub fn pin_host_root(&mut self, val: Value, turn_id: u32) -> HostRoot {
        self.pin_host_root_inner(val, turn_id, false)
    }

    /// Read the current (possibly GC-relocated) `Value` of a live [`HostRoot`].
    /// Returns `None` if the root was already unpinned or invalidated by turn cancellation.
    #[inline]
    pub fn read_host_root(&self, root: &HostRoot) -> Option<Value> {
        let slot = self.roots.host_roots.get(root.index as usize)?;
        if slot.live && slot.generation == root.generation {
            Some(slot.value)
        } else {
            None
        }
    }

    /// Explicitly unpin a [`HostRoot`], returning `true` if it was live and `false` if already
    /// invalidated (e.g., by [`Vm::unpin_turn_roots`] or [`Vm::cancel_turn`]).
    pub fn unpin_host_root(&mut self, root: HostRoot) -> bool {
        let idx = root.index as usize;
        let matches = self
            .roots
            .host_roots
            .get(idx)
            .is_some_and(|s| s.live && s.generation == root.generation);
        if matches {
            self.unpin_host_root_slot(idx)
        } else {
            false
        }
    }

    /// Bulk-unpin all live [`HostRoot`] entries tagged with `turn_id`.
    /// Returns the number of unpinned roots.
    pub fn unpin_turn_roots(&mut self, turn_id: u32) -> usize {
        let mut count = 0usize;
        let len = self.roots.host_roots.len();
        for idx in 0..len {
            if self.roots.host_roots[idx].live && self.roots.host_roots[idx].turn_id == turn_id {
                self.unpin_host_root_slot(idx);
                count += 1;
            }
        }
        count
    }

    /// Allocate a real JS `Promise` cell and pin it with a host-owned [`HostPromise`] handle.
    #[must_use = "HostPromise must be resolved, rejected, or cancelled"]
    pub fn create_host_promise(&mut self, turn_id: u32) -> Result<(Value, HostPromise), VmError> {
        let ptr = alloc_promise(self).map_err(|_| VmError::OutOfMemory)?;
        let val = Value::from_object(ptr);
        let root = self.pin_host_root_inner(val, turn_id, true);
        Ok((val, HostPromise { root }))
    }

    /// Returns `true` if a JS module or frame is currently active or fuel-paused.
    #[inline]
    pub(crate) fn is_module_paused_or_active(&self) -> bool {
        self.state.pad0 == TURN_PAUSED_MODULE
            || !self.state.paused_regs.is_null()
            || self.roots.active_frames > 0
    }

    /// Fulfill/adopt `val` into a host-owned [`HostPromise`], unpinning its root only on success.
    ///
    /// Refuses settlement if a JS frame is active or fuel-paused without unpinning so the caller
    /// may retry after resuming. Returns `Err` if `hp` was already settled or cancelled.
    /// Delegates directly to `promise::resolve_promise` to preserve thenable adoption, one-shot
    /// semantics, and self-resolution cycle checks.
    pub fn resolve_host_promise(&mut self, hp: &HostPromise, val: Value) -> Result<(), VmError> {
        if self.is_module_paused_or_active() {
            return Err(VmError::Internal(
                "cannot settle HostPromise while JS module frame is active or fuel-paused".into(),
            ));
        }
        let Some(p_val) = self.read_host_root(&hp.root) else {
            return Err(VmError::Internal(
                "host promise already settled or cancelled".into(),
            ));
        };
        let mut scope = self.root_scope();
        let h_p = scope.root(p_val);
        let h_val = scope.root(val);
        let p_ptr = scope.get_ptr(h_p);
        let val_live = scope.get(h_val);
        resolve_promise(scope.vm(), p_ptr, val_live).map_err(|_| VmError::OutOfMemory)?;
        scope.vm().unpin_host_root_slot(hp.root.index as usize);
        Ok(())
    }

    /// Reject a host-owned [`HostPromise`] with `err`, unpinning its root only on success.
    ///
    /// Refuses settlement if a JS frame is active or fuel-paused without unpinning so the caller
    /// may retry after resuming. Returns `Err` if `hp` was already settled or cancelled.
    pub fn reject_host_promise(&mut self, hp: &HostPromise, err: Value) -> Result<(), VmError> {
        if self.is_module_paused_or_active() {
            return Err(VmError::Internal(
                "cannot settle HostPromise while JS module frame is active or fuel-paused".into(),
            ));
        }
        let Some(p_val) = self.read_host_root(&hp.root) else {
            return Err(VmError::Internal(
                "host promise already settled or cancelled".into(),
            ));
        };
        let mut scope = self.root_scope();
        let h_p = scope.root(p_val);
        let h_err = scope.root(err);
        let p_ptr = scope.get_ptr(h_p);
        let err_live = scope.get(h_err);
        settle_promise(scope.vm(), p_ptr, PROMISE_REJECTED, err_live)
            .map_err(|_| VmError::OutOfMemory)?;
        scope.vm().unpin_host_root_slot(hp.root.index as usize);
        Ok(())
    }

    /// Drain queued microtasks on an idle (or drain-paused) VM with resumable deterministic fuel.
    ///
    /// Reuses `fuel.rs`'s `begin_drain_phase` / `continue_drain_phase` state machine so host-settled
    /// `HostPromise` reactions step cleanly across `RunOutcome::OutOfFuel` boundaries. If the VM
    /// started with an unlimited (`u64::MAX`) fuel budget, unlimited budget is restored once the
    /// stepped drain completes (or aborts).
    pub fn drain_microtasks_stepped_with_fuel(&mut self, fuel: u64) -> Result<RunOutcome, VmError> {
        match self.state.pad0 {
            TURN_PAUSED_DRAIN_QUEUE | TURN_PAUSED_DRAIN_FRAME => self.resume_with_fuel(fuel),
            TURN_IDLE if !self.is_module_paused_or_active() => {
                self.clear_overdraw_state();
                if fuel == u64::MAX {
                    self.set_fuel_budget(u64::MAX);
                } else if self.state.fuel_remaining_u64 == u64::MAX {
                    self.set_fuel_budget(fuel);
                    self.restore_unlimited_after_drain = true;
                } else {
                    let next = self.state.fuel_remaining_u64.saturating_add(fuel);
                    self.set_fuel_budget(next);
                }
                self.begin_drain_phase(Value::UNDEFINED)
            }
            TURN_PAUSED_MODULE | TURN_IDLE => Err(VmError::Internal(
                "cannot drain microtasks while JS module frame is active or fuel-paused".into(),
            )),
            _ => Err(VmError::Internal("invalid VM turn phase".into())),
        }
    }

    /// Cancel all host-owned state for `turn_id`: rejects every pending [`HostPromise`] tagged
    /// with `turn_id` using `reason`, and unpins all remaining [`HostRoot`]s for `turn_id`.
    /// Returns the total number of host roots cleaned up.
    pub fn cancel_turn(&mut self, turn_id: u32, reason: Value) -> Result<usize, VmError> {
        let mut scope = self.root_scope();
        let h_reason = scope.root(reason);
        let mut count = 0usize;
        let len = scope.vm_ref().roots.host_roots.len();
        for idx in 0..len {
            let (matches, is_promise, val) = {
                let s = &scope.vm_ref().roots.host_roots[idx];
                (s.live && s.turn_id == turn_id, s.is_promise, s.value)
            };
            if !matches {
                continue;
            }
            scope.vm().unpin_host_root_slot(idx);
            count += 1;
            if is_promise
                && val.is_object()
                && let Some(p_ptr) = val.as_ptr()
            {
                let r = scope.get(h_reason);
                settle_promise(scope.vm(), p_ptr, PROMISE_REJECTED, r)
                    .map_err(|_| VmError::OutOfMemory)?;
            }
        }
        Ok(count)
    }

    /// Purge all queued Promise microtask jobs without executing guest JS.
    ///
    /// Used on abnormal stops (`Abort`, `OutOfFuel`, `DeadlineExceeded`, `Oom`) so orphaned
    /// reactions cannot execute post-stop or leak into subsequent turns.
    ///
    /// @ref LLP 0016.000#21-vm-diagnostic--microtask-cleanup-cratesibex-vmsrcdiagnosticsrs-hostrs — clear_pending_microtasks
    pub fn clear_pending_microtasks(&mut self) {
        self.roots.microtasks.clear();
    }

    /// Deterministically detach an `ArrayBuffer` (zeroing its `byteLength`, clearing `data_ptr`,
    /// and releasing any owned or shared external payload so subsequent JS/TypedArray/seam reads
    /// safely observe a 0-length detached buffer).
    pub fn detach_array_buffer(&mut self, ab_val: Value) -> Result<(), VmError> {
        let _ = self.take_detached_array_buffer_with_hint(ab_val, None)?;
        Ok(())
    }

    /// O(1) single-view detach variant of [`Self::detach_array_buffer`] avoiding a full heap scan
    /// when `sole_view_hint` points to the sole attached `TypedArray` view.
    ///
    /// Safe even when `heap.is_oom_latched()` is set so scoped host buffers unconditionally release
    /// their `Arc<[u8]>` backing on OOM.
    ///
    /// @ref LLP 0007.001#12-design-fail-closed-ept_kind_buffer_ro--strict-read-only-buffers — O(1) OOM-safe buffer detach
    pub fn detach_array_buffer_with_hint(
        &mut self,
        ab_val: Value,
        sole_view_hint: Option<Value>,
    ) -> Result<(), VmError> {
        let _ = self.take_detached_array_buffer_with_hint(ab_val, sole_view_hint)?;
        Ok(())
    }

    /// Deterministically detach an `ArrayBuffer` and return ownership of its external backing
    /// `Box<[u8]>` with zero copies (`Box::new([])` if already detached, shared, or empty).
    ///
    /// @ref LLP 0007#23-framebuffer--ringslab--single-writer-ping-pong-numeric--command-arena — zero-copy detach on publish
    pub fn take_detached_array_buffer(&mut self, ab_val: Value) -> Result<Box<[u8]>, VmError> {
        self.take_detached_array_buffer_with_hint(ab_val, None)
    }

    /// O(1) single-view fast path for `FrameBuffer::publish`: when `ab_val` has `<= 1` attached
    /// `TypedArray` views (`header.aux() <= 1`) and `sole_view_hint` points to that view, detaches
    /// the view in O(1) without scanning old-gen; falls back to full heap scan if JS created any
    /// derived `.subarray` or alias view (`header.aux() > 1`).
    pub fn take_detached_array_buffer_with_hint(
        &mut self,
        ab_val: Value,
        sole_view_hint: Option<Value>,
    ) -> Result<Box<[u8]>, VmError> {
        if self.heap.is_corrupt() {
            return Err(VmError::OutOfMemory);
        }
        let Some(ptr) = ab_val.as_ptr().filter(|_| ab_val.is_object()) else {
            return Err(VmError::Internal(
                "detach_array_buffer requires an ArrayBuffer object".into(),
            ));
        };
        let (is_ab, is_ext, is_host_arena, is_shared_ab, view_count, ext_id, ept_handle) = unsafe {
            let ab = &*(self.heap.ptr_to_raw(ptr) as *const ArrayBufferCell);
            (
                ab.header.kind() == Some(CellKind::ArrayBuffer),
                (ab.header.flags() & FLAG_EXTERNAL) != 0,
                (ab.header.flags() & FLAG_HOST_ARENA) != 0,
                (ab.header.flags() & ibex_heap::FLAG_AB_SHARED) != 0,
                ab.header.aux(),
                ab.ext_id,
                ab.ept_handle,
            )
        };
        if !is_ab {
            return Err(VmError::Internal(
                "detach_array_buffer requires an ArrayBuffer object".into(),
            ));
        }
        if is_shared_ab {
            return Err(VmError::Internal(
                "cannot detach a SharedArrayBuffer".into(),
            ));
        }
        if is_host_arena {
            return Err(VmError::Internal(
                "cannot detach a host-arena ArrayBuffer".into(),
            ));
        }
        unsafe {
            let ab = self.heap.ptr_to_raw(ptr) as *mut ArrayBufferCell;
            (*ab).header = CellHeader::new(CellKind::ArrayBuffer, 0, 0, 0);
            (*ab).ext_id = 0;
            (*ab).ept_handle = 0;
        }
        let mut fast_detached = view_count == 0;
        if !fast_detached
            && view_count == 1
            && let Some(ta_val) = sole_view_hint
            && ta_val.is_object()
            && let Some(ta_ptr) = ta_val.as_ptr()
            && !ta_ptr.is_null()
        {
            unsafe {
                let raw = self.heap.ptr_to_raw(ta_ptr);
                let hdr = *(raw as *const CellHeader);
                if hdr.kind() == Some(CellKind::TypedArray) {
                    let ta = &mut *(raw as *mut ibex_heap::TypedArrayCell);
                    if ta.buffer == ptr {
                        ta.header = CellHeader::new(CellKind::TypedArray, 0, hdr.aux(), 0);
                        ta.byte_offset = 0;
                        ta.byte_len = 0;
                        ta.ept_handle = 0;
                        fast_detached = true;
                    }
                }
            }
        }
        if !fast_detached {
            self.sync_heap_from_state();
            self.heap.detach_typed_arrays_for_buffer(ptr);
        }
        let valid_ext = is_ext
            && (ept_handle & ibex_heap::EPT_ARENA_BIT) == 0
            && self.heap.ept.is_live(ept_handle, ibex_heap::EPT_KIND_BUFFER)
            && (ept_handle & ibex_heap::EPT_INDEX_MASK) == ext_id;
        let taken = if valid_ext {
            if let Some(owned) = self.heap.take_external(ext_id) {
                owned
            } else {
                self.heap.release_external(ext_id);
                Box::new([])
            }
        } else {
            Box::new([])
        };
        Ok(taken)
    }

    /// Convenience method forwarding to [`crate::snapshot::save_snapshot`].
    pub fn save_snapshot(&mut self) -> Result<Vec<u8>, VmError> {
        crate::snapshot::save_snapshot(self)
    }

    /// Total entropy draws performed across both JS `Math.random()` and `Vm::host_random_bytes`.
    ///
    /// @ref LLP 0006.001#2-phase-0-prerequisites-in-ibex3-explicit-exists-vs-to-build — entropy_draws accounting
    #[inline]
    pub fn entropy_draws(&self) -> u64 {
        self.entropy_draws
    }

    /// Reset the per-turn `entropy_draws` counter (e.g. between turns).
    #[inline]
    pub fn reset_entropy_draws(&mut self) {
        self.entropy_draws = 0;
    }

    #[inline]
    fn xorshift_next_u64(&mut self) -> u64 {
        let mut x = self.rng_state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.rng_state = x;
        x
    }

    /// Draw one `u64` from `HostEnv::rng` (or default deterministic xorshift64) and increment `entropy_draws`.
    pub fn host_random_u64(&mut self) -> Result<u64, String> {
        self.entropy_draws = self.entropy_draws.saturating_add(1);
        if let Some(ref rng) = self.host_env.rng {
            rng.rng_next_u64()
        } else {
            Ok(self.xorshift_next_u64())
        }
    }

    /// Draw one uniform `[0, 1)` `f64` for `Math.random()`, incrementing `entropy_draws`.
    pub fn host_random_f64(&mut self) -> Result<f64, String> {
        let x = self.host_random_u64()?;
        Ok(((x >> 11) as f64) * (1.0 / ((1u64 << 53) as f64)))
    }

    /// Fill `dest` with random bytes from `HostEnv::rng` (or default deterministic xorshift64),
    /// incrementing `entropy_draws` by 1.
    pub fn host_random_bytes(&mut self, dest: &mut [u8]) -> Result<(), String> {
        self.entropy_draws = self.entropy_draws.saturating_add(1);
        if let Some(ref rng) = self.host_env.rng {
            return rng.rng_fill_bytes(dest);
        }
        let mut i = 0;
        while i < dest.len() {
            let word = self.xorshift_next_u64().to_le_bytes();
            let take = (dest.len() - i).min(8);
            dest[i..i + take].copy_from_slice(&word[..take]);
            i += take;
        }
        Ok(())
    }

    /// Fill `dest` with cryptographically strong random bytes from `HostEnv::crypto_rng`.
    /// Strictly separated from `Math.random()` / `Vm::rng_state` and never replayed across
    /// `RealmTemplate` resets. Fails closed when OS entropy is unavailable or disabled.
    pub fn host_crypto_random_bytes(&mut self, dest: &mut [u8]) -> Result<(), String> {
        self.entropy_draws = self.entropy_draws.saturating_add(1);
        if dest.is_empty() {
            return Ok(());
        }
        match &self.host_env.crypto_rng {
            HostCryptoRng::OsCsprng => os_csprng_fill(dest),
            HostCryptoRng::Custom(rng) => rng.rng_fill_bytes(dest),
            HostCryptoRng::Disabled => Err("cryptographic RNG is disabled in HostEnv".to_owned()),
        }
    }

    /// Unified native builtin dispatch routing `Math.random`, `console.*` / `print`, and
    /// `CapTable`-backed `HostCap`s while enforcing wall-clock deadlines and `AtomTable` caps.
    pub(crate) fn dispatch_native(
        &mut self,
        bid: crate::builtins::BuiltinId,
        cell_aux: u16,
        name_str: ibex_value::HeapPtr32,
        this_val: Value,
        args: &[Value],
        bound_cap: u32,
    ) -> Result<Value, Value> {
        if self.check_deadline() || self.check_interrupt_abort() {
            self.mark_budget_exceeded();
            return Err(Value::UNDEFINED);
        }
        let res = match bid {
            crate::builtins::BuiltinId::MathRandom => {
                self.host_random_f64().map(Value::from_f64).map_err(|e| {
                    self.make_error_with_proto(
                        self.roots.intrinsics.error_proto,
                        "Error",
                        &format!("session entropy unavailable: {e}"),
                    )
                })
            }
            crate::builtins::BuiltinId::Print => {
                crate::console::dispatch_print_or_console(self, args, bound_cap)
            }
            crate::builtins::BuiltinId::InvokeHostCap if cell_aux != 0 => {
                if self.profiler.is_none() {
                    self.invoke_host_cap(bound_cap, cell_aux, this_val, args)
                } else {
                    let callee = crate::inspect_hooks::NativeCallee {
                        builtin_id: bid,
                        bound_cap,
                        name_str,
                    };
                    if let Some(mut sink) = self.profiler.take() {
                        let now = std::time::Instant::now();
                        let fuel = self.live_fuel_spent();
                        sink.on_native_enter(self, callee, now, fuel);
                        self.profiler = Some(sink);
                    }
                    let out = self.invoke_host_cap(bound_cap, cell_aux, this_val, args);
                    if let Some(mut sink) = self.profiler.take() {
                        let now = std::time::Instant::now();
                        let fuel = self.live_fuel_spent();
                        sink.on_native_exit(self, callee, now, fuel);
                        self.profiler = Some(sink);
                    }
                    out
                }
            }
            _ => crate::inspect_hooks::call_native_profiled(
                self, bid, name_str, this_val, args, bound_cap,
            ),
        };
        if self.heap.is_poisoned()
            || self.roots.atoms.is_oom()
            || self.sync_atom_aux_bytes().is_err()
        {
            self.state.status = crate::abi::DISPATCH_OOM;
            return Err(Value::UNDEFINED);
        }
        if self.check_deadline() || self.check_interrupt_abort() {
            self.mark_budget_exceeded();
            return Err(Value::UNDEFINED);
        }
        res
    }

    /// Delete an own property from `globalThis` (returns `true` if deleted or absent).
    pub fn delete_global(&mut self, name: &str) -> bool {
        let atom = self.roots.atoms.intern(name);
        let g = Value::from_object(self.roots.intrinsics.global_obj);
        crate::object::delete_prop_by_atom(self, g, atom)
    }
}
