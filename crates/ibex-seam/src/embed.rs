//! High-level ergonomic Rust <-> JS/TS embedding facade over `ibex-vm` and `ibex-seam`.
//!
//! Pairs zero-JSON pre-shaped [`IbexRecord`] structs ([`ibex_record!`]), O(1) zero-copy
//! `Arc<[u8]>` `Uint8Array` sharing (`EPT_KIND_BUFFER_RO` + [`DetachedBufferScope`]),
//! `~25 µs` [`RealmTemplate`] resets, and optional `compile` / `serde` conveniences so
//! embedding TypeScript/JavaScript inside a Rust program takes ~5 lines of idiomatic Rust.
//!
//! @ref LLP 0001#4-contract-and-rust-data-sharing-seam — ergonomic Rust-TS embedding facade

use crate::direct::{BufferOwnership, DetachedBufferScope};
use crate::views::{ArrayView, RecordView, as_str_cow};
use crate::{
    ContractShape, RegisteredRecordShape, RowWriter, SeamError, push_record_with,
    push_rows_array_with, try_register_record_shape,
};
use ibex_value::Value;
use ibex_vm::abi::{DISPATCH_BUDGET, DISPATCH_OOM};
use ibex_vm::object::get_prop_result;
use ibex_vm::{RealmTemplate, Vm, VmConfig, VmError};
use std::any::TypeId;
use std::collections::HashMap;
use std::fmt;
use std::sync::Arc;

/// Unified error returned by [`IbexHost`] operations.
#[derive(Debug)]
pub enum EmbedError {
    Vm(VmError),
    Seam(SeamError),
    JsThrown(String),
    MissingFunction(String),
    #[cfg(feature = "compile")]
    Compile(String),
    #[cfg(feature = "serde")]
    Serde(crate::serde_bridge::SerdeSeamError),
}

impl fmt::Display for EmbedError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Vm(e) => write!(f, "vm error: {e}"),
            Self::Seam(e) => write!(f, "{e}"),
            Self::JsThrown(msg) => write!(f, "js exception: {msg}"),
            Self::MissingFunction(name) => {
                write!(f, "global function `{name}` not found or not callable")
            }
            #[cfg(feature = "compile")]
            Self::Compile(msg) => write!(f, "compile error: {msg}"),
            #[cfg(feature = "serde")]
            Self::Serde(e) => write!(f, "serde seam error: {e}"),
        }
    }
}

impl std::error::Error for EmbedError {}

impl From<VmError> for EmbedError {
    fn from(e: VmError) -> Self {
        Self::Vm(e)
    }
}

impl From<SeamError> for EmbedError {
    fn from(e: SeamError) -> Self {
        Self::Seam(e)
    }
}

#[cfg(feature = "serde")]
impl From<crate::serde_bridge::SerdeSeamError> for EmbedError {
    fn from(e: crate::serde_bridge::SerdeSeamError) -> Self {
        Self::Serde(e)
    }
}

/// Scalar/optional field type supported directly inside [`ibex_record!`] structs.
pub trait IbexField: Sized {
    fn field_shape() -> ContractShape;
    fn write_slot(&self, writer: &mut RowWriter<'_>, slot: usize) -> Result<(), SeamError>;
    fn read_slot(view: &RecordView<'_>, slot: usize, field_name: &'static str) -> Result<Self, SeamError>;
}

impl IbexField for f64 {
    #[inline]
    fn field_shape() -> ContractShape {
        ContractShape::Number
    }
    #[inline]
    fn write_slot(&self, writer: &mut RowWriter<'_>, slot: usize) -> Result<(), SeamError> {
        writer.set_f64(slot, *self)
    }
    #[inline]
    fn read_slot(view: &RecordView<'_>, slot: usize, field_name: &'static str) -> Result<Self, SeamError> {
        view.get_f64(slot).ok_or_else(|| SeamError::TypeMismatch {
            path: field_name.to_owned(),
            expected: "number",
        })
    }
}

impl IbexField for i32 {
    #[inline]
    fn field_shape() -> ContractShape {
        ContractShape::Number
    }
    #[inline]
    fn write_slot(&self, writer: &mut RowWriter<'_>, slot: usize) -> Result<(), SeamError> {
        writer.set_f64(slot, f64::from(*self))
    }
    #[inline]
    fn read_slot(view: &RecordView<'_>, slot: usize, field_name: &'static str) -> Result<Self, SeamError> {
        view.get_f64(slot)
            .and_then(|n| {
                if n.is_finite()
                    && n.fract() == 0.0
                    && n >= f64::from(i32::MIN)
                    && n <= f64::from(i32::MAX)
                {
                    Some(n as i32)
                } else {
                    None
                }
            })
            .ok_or_else(|| SeamError::TypeMismatch {
                path: field_name.to_owned(),
                expected: "i32",
            })
    }
}

impl IbexField for u32 {
    #[inline]
    fn field_shape() -> ContractShape {
        ContractShape::Number
    }
    #[inline]
    fn write_slot(&self, writer: &mut RowWriter<'_>, slot: usize) -> Result<(), SeamError> {
        writer.set_f64(slot, f64::from(*self))
    }
    #[inline]
    fn read_slot(view: &RecordView<'_>, slot: usize, field_name: &'static str) -> Result<Self, SeamError> {
        view.get_f64(slot)
            .and_then(|n| {
                if n.is_finite() && n.fract() == 0.0 && n >= 0.0 && n <= f64::from(u32::MAX) {
                    Some(n as u32)
                } else {
                    None
                }
            })
            .ok_or_else(|| SeamError::TypeMismatch {
                path: field_name.to_owned(),
                expected: "u32",
            })
    }
}

impl IbexField for bool {
    #[inline]
    fn field_shape() -> ContractShape {
        ContractShape::Bool
    }
    #[inline]
    fn write_slot(&self, writer: &mut RowWriter<'_>, slot: usize) -> Result<(), SeamError> {
        writer.set_bool(slot, *self);
        Ok(())
    }
    #[inline]
    fn read_slot(view: &RecordView<'_>, slot: usize, field_name: &'static str) -> Result<Self, SeamError> {
        view.get_bool(slot).ok_or_else(|| SeamError::TypeMismatch {
            path: field_name.to_owned(),
            expected: "boolean",
        })
    }
}

impl IbexField for String {
    #[inline]
    fn field_shape() -> ContractShape {
        ContractShape::String
    }
    #[inline]
    fn write_slot(&self, writer: &mut RowWriter<'_>, slot: usize) -> Result<(), SeamError> {
        writer.set_str_copied(slot, self.as_str())
    }
    #[inline]
    fn read_slot(view: &RecordView<'_>, slot: usize, field_name: &'static str) -> Result<Self, SeamError> {
        view.get_str_cow(slot)
            .map(|c| c.into_owned())
            .ok_or_else(|| SeamError::TypeMismatch {
                path: field_name.to_owned(),
                expected: "string",
            })
    }
}

impl<T: IbexField> IbexField for Option<T> {
    #[inline]
    fn field_shape() -> ContractShape {
        ContractShape::Option(Box::new(T::field_shape()))
    }
    #[inline]
    fn write_slot(&self, writer: &mut RowWriter<'_>, slot: usize) -> Result<(), SeamError> {
        match self {
            Some(v) => v.write_slot(writer, slot),
            None => {
                writer.set_null(slot);
                Ok(())
            }
        }
    }
    #[inline]
    fn read_slot(view: &RecordView<'_>, slot: usize, field_name: &'static str) -> Result<Self, SeamError> {
        let raw = view.get_value(slot);
        if raw.is_null() || raw.is_undefined() {
            Ok(None)
        } else {
            T::read_slot(view, slot, field_name).map(Some)
        }
    }
}

/// Typed Rust record struct that crosses the Rust <-> JS/TS seam via pre-shaped inline slots
/// (zero JSON serialization, zero intermediate `ContractValue` heap boxing).
pub trait IbexRecord: Sized + 'static {
    fn contract_shape() -> ContractShape;
    fn write_fields(&self, writer: &mut RowWriter<'_>) -> Result<(), SeamError>;
    fn read_view(view: &RecordView<'_>) -> Result<Self, SeamError>;
}

/// Declare a Rust struct and automatically implement [`IbexRecord`] for direct zero-JSON
/// pre-shaped marshaling into and out of [`IbexHost`].
///
/// ```ignore
/// ibex_seam::ibex_record! {
///     #[derive(Clone, Debug, PartialEq)]
///     pub struct OrderRow {
///         pub id: i32,
///         pub price: f64,
///         pub active: bool,
///         pub region: String,
///     }
/// }
/// ```
#[macro_export]
macro_rules! ibex_record {
    (
        $(#[$meta:meta])*
        $vis:vis struct $name:ident {
            $( $fvis:vis $field:ident : $fty:ty ),* $(,)?
        }
    ) => {
        $(#[$meta])*
        $vis struct $name {
            $( $fvis $field : $fty ),*
        }

        impl $crate::embed::IbexRecord for $name {
            fn contract_shape() -> $crate::ContractShape {
                $crate::ContractShape::Record(::std::vec![
                    $( (::std::string::String::from(::core::stringify!($field)), <$fty as $crate::embed::IbexField>::field_shape()) ),*
                ])
            }

            #[inline]
            fn write_fields(&self, writer: &mut $crate::RowWriter<'_>) -> ::core::result::Result<(), $crate::SeamError> {
                let mut _slot: usize = 0;
                $(
                    <$fty as $crate::embed::IbexField>::write_slot(&self.$field, writer, _slot)?;
                    _slot += 1;
                )*
                let _ = _slot;
                ::core::result::Result::Ok(())
            }

            #[inline]
            fn read_view(view: &$crate::RecordView<'_>) -> ::core::result::Result<Self, $crate::SeamError> {
                let mut _slot: usize = 0;
                $(
                    let $field = <$fty as $crate::embed::IbexField>::read_slot(view, _slot, ::core::stringify!($field))?;
                    _slot += 1;
                )*
                let _ = _slot;
                ::core::result::Result::Ok(Self { $( $field ),* })
            }
        }
    };
}

/// Ergonomic in-process Rust host for running JS/TS bytecode with zero-JSON typed records,
/// O(1) zero-copy byte buffers, and ~25 µs [`RealmTemplate`] resets.
pub struct IbexHost {
    vm: Vm,
    shapes: HashMap<TypeId, RegisteredRecordShape>,
}

impl IbexHost {
    /// Boot a fresh VM from compiled `.ibc` bytecode and execute its top-level module body.
    pub fn from_ibc(ibc: Vec<u8>, cfg: VmConfig) -> Result<Self, EmbedError> {
        let mut vm = Vm::new(cfg)?;
        vm.run_module(ibc)?;
        Ok(Self {
            vm,
            shapes: HashMap::new(),
        })
    }

    /// Boot a fresh VM from a captured [`RealmTemplate`] (~25 µs).
    pub fn from_template(tmpl: &RealmTemplate, cfg: VmConfig) -> Result<Self, EmbedError> {
        let vm = Vm::from_template(tmpl, cfg)?;
        Ok(Self {
            vm,
            shapes: HashMap::new(),
        })
    }

    /// Compile and load a TypeScript source string directly (requires `features = ["compile"]`).
    #[cfg(feature = "compile")]
    pub fn from_ts(source: &str, cfg: VmConfig) -> Result<Self, EmbedError> {
        let ibc = ibex_compile::compile_source(
            source,
            &ibex_compile::CompileOptions {
                filename: "<embed>.ts".to_owned(),
                is_typescript: true,
                ..Default::default()
            },
        )
        .map_err(|e| EmbedError::Compile(e.to_string()))?;
        Self::from_ibc(ibc, cfg)
    }

    /// Compile and load a JavaScript source string directly (requires `features = ["compile"]`).
    #[cfg(feature = "compile")]
    pub fn from_js(source: &str, cfg: VmConfig) -> Result<Self, EmbedError> {
        let ibc = ibex_compile::compile_source(
            source,
            &ibex_compile::CompileOptions {
                filename: "<embed>.js".to_owned(),
                is_typescript: false,
                ..Default::default()
            },
        )
        .map_err(|e| EmbedError::Compile(e.to_string()))?;
        Self::from_ibc(ibc, cfg)
    }

    #[inline]
    pub fn vm(&self) -> &Vm {
        &self.vm
    }

    #[inline]
    pub fn vm_mut(&mut self) -> &mut Vm {
        &mut self.vm
    }

    /// Capture the current initialized realm as a reusable [`RealmTemplate`] for ~25 µs resets.
    pub fn snapshot_template(&mut self) -> Result<RealmTemplate, EmbedError> {
        Ok(self.vm.capture_realm_template()?)
    }

    /// Reset this host back to `tmpl` in ~25 µs, invalidating any cached realm-local shapes.
    pub fn reset(&mut self, tmpl: &RealmTemplate) -> Result<(), EmbedError> {
        self.shapes.clear();
        self.vm.reset_from_template(tmpl)?;
        Ok(())
    }

    /// Pre-register and cache the `RegisteredRecordShape` for `T` in the current realm.
    pub fn ensure_shape<T: IbexRecord>(&mut self) -> Result<RegisteredRecordShape, EmbedError> {
        let tid = TypeId::of::<T>();
        if let Some(reg) = self.shapes.get(&tid) {
            return Ok(reg.clone());
        }
        let fields = match T::contract_shape() {
            ContractShape::Record(f) => f,
            _ => {
                return Err(EmbedError::Seam(SeamError::TypeMismatch {
                    path: "record".to_owned(),
                    expected: "ContractShape::Record",
                }));
            }
        };
        let reg = try_register_record_shape(&mut self.vm, &fields, "record")?;
        self.shapes.insert(tid, reg.clone());
        Ok(reg)
    }

    fn lookup_fn(&mut self, name: &str) -> Result<Value, EmbedError> {
        lookup_fn_in(&mut self.vm, name)
    }

    fn call_checked(&mut self, func: Value, args: &[Value]) -> Result<Value, EmbedError> {
        self.vm
            .call_value(func, Value::UNDEFINED, args)
            .map_err(|exc| map_call_err(&mut self.vm, exc))
    }

    /// Call a global JS/TS function taking numeric `f64` arguments and returning an `f64`.
    pub fn call_f64(&mut self, name: &str, args: &[f64]) -> Result<f64, EmbedError> {
        let func = self.lookup_fn(name)?;
        let vals: Vec<Value> = args.iter().map(|&n| Value::from_f64(n)).collect();
        let ret = self.call_checked(func, &vals)?;
        ret.as_f64().ok_or_else(|| {
            EmbedError::Seam(SeamError::TypeMismatch {
                path: format!("{name}()"),
                expected: "number",
            })
        })
    }

    /// Call a global JS/TS function taking a string and returning a string.
    pub fn call_str(&mut self, name: &str, arg: &str) -> Result<String, EmbedError> {
        let ptr = if arg.is_ascii() {
            self.vm
                .alloc_ascii_fast(arg.as_bytes())
                .map_err(SeamError::from)?
        } else {
            self.vm.alloc_str(arg).map_err(SeamError::from)?
        };
        let s = Value::from_string(ptr);
        let saved = self.vm.push_root(s);
        let res = (|| {
            let func = self.lookup_fn(name)?;
            let s_live = self.vm.root_at(saved);
            self.call_checked(func, &[s_live])
        })();
        self.vm.pop_roots(saved);
        let ret = res?;
        as_str_cow(&self.vm, ret)
            .map(|c| c.into_owned())
            .ok_or_else(|| {
                EmbedError::Seam(SeamError::TypeMismatch {
                    path: format!("{name}()"),
                    expected: "string",
                })
            })
    }

    /// Call a global JS/TS function passing a single [`IbexRecord`] and returning an [`IbexRecord`].
    pub fn call_record<In: IbexRecord, Out: IbexRecord>(
        &mut self,
        name: &str,
        row: &In,
    ) -> Result<Out, EmbedError> {
        let in_reg = self.ensure_shape::<In>()?;
        let out_reg = self.ensure_shape::<Out>()?;
        let js_row = push_record_with(&mut self.vm, &in_reg, |w| row.write_fields(w))?;
        let saved = self.vm.push_root(js_row);
        let res = (|| {
            let func = self.lookup_fn(name)?;
            let arg = self.vm.root_at(saved);
            self.call_checked(func, &[arg])
        })();
        self.vm.pop_roots(saved);
        let ret = res?;
        let view = RecordView::new(&self.vm, ret, &out_reg).ok_or_else(|| {
            EmbedError::Seam(SeamError::TypeMismatch {
                path: format!("{name}()"),
                expected: "object",
            })
        })?;
        Ok(Out::read_view(&view)?)
    }

    /// Stream a slice of [`IbexRecord`]s directly into a pre-shaped JS `Array` (zero JSON),
    /// invoke `name(rows)`, and read the returned array back as `Vec<Out>` via [`RecordView`].
    pub fn call_records<In: IbexRecord, Out: IbexRecord>(
        &mut self,
        name: &str,
        rows: &[In],
    ) -> Result<Vec<Out>, EmbedError> {
        let in_reg = self.ensure_shape::<In>()?;
        let out_reg = self.ensure_shape::<Out>()?;
        let js_arr = push_rows_array_with(&mut self.vm, &in_reg, rows.len(), |i, w| {
            rows[i].write_fields(w)
        })?;
        let saved = self.vm.push_root(js_arr);
        let res = (|| {
            let func = self.lookup_fn(name)?;
            let arg = self.vm.root_at(saved);
            self.call_checked(func, &[arg])
        })();
        self.vm.pop_roots(saved);
        let ret = res?;
        const MAX_DECODE_ROWS: usize = 262_144;
        let arr_view = ArrayView::new(&self.vm, ret).ok_or_else(|| {
            EmbedError::Seam(SeamError::TypeMismatch {
                path: format!("{name}()"),
                expected: "Array",
            })
        })?;
        if arr_view.len() > arr_view.backing_len() {
            return Err(EmbedError::Seam(SeamError::TypeMismatch {
                path: format!("{name}()[]"),
                expected: "dense Array of objects",
            }));
        }
        if arr_view.len() > MAX_DECODE_ROWS {
            return Err(EmbedError::Seam(SeamError::OutOfMemory));
        }
        let mut out = Vec::with_capacity(arr_view.len().min(1024));
        for rec in arr_view.iter_records(&out_reg) {
            let view = rec.ok_or_else(|| {
                EmbedError::Seam(SeamError::TypeMismatch {
                    path: format!("{name}()[]"),
                    expected: "object",
                })
            })?;
            out.push(Out::read_view(&view)?);
        }
        Ok(out)
    }

    /// Pass `&[u8]` as a cap-checked `Uint8Array` that is deterministically detached on return.
    pub fn call_with_bytes(&mut self, name: &str, bytes: &[u8]) -> Result<Value, EmbedError> {
        enum InnerErr {
            Thrown(Value),
            Other(EmbedError),
        }
        let raw_res = {
            let mut scope = DetachedBufferScope::new(&mut self.vm);
            let ta = scope.alloc_uint8_array(bytes, BufferOwnership::DetachedOnReturn)?;
            let saved = scope.vm().push_root(ta);
            let res = match lookup_fn_in(scope.vm(), name) {
                Ok(func) => {
                    let ta_live = scope.vm().root_at(saved);
                    scope
                        .vm()
                        .call_value(func, Value::UNDEFINED, &[ta_live])
                        .map_err(InnerErr::Thrown)
                }
                Err(e) => Err(InnerErr::Other(e)),
            };
            scope.vm().pop_roots(saved);
            res
        };
        match raw_res {
            Ok(v) => Ok(v),
            Err(InnerErr::Thrown(exc)) => Err(map_call_err(&mut self.vm, exc)),
            Err(InnerErr::Other(e)) => Err(e),
        }
    }

    /// Expose a Rust `Arc<[u8]>` as an **O(1) zero-copy** read-only `Uint8Array`
    /// (`EPT_KIND_BUFFER_RO`) and deterministically detach it when the JS turn finishes.
    pub fn call_with_shared_bytes(
        &mut self,
        name: &str,
        bytes: Arc<[u8]>,
    ) -> Result<Value, EmbedError> {
        enum InnerErr {
            Thrown(Value),
            Other(EmbedError),
        }
        let raw_res = {
            let mut scope = DetachedBufferScope::new(&mut self.vm);
            let ta = scope.alloc_shared_uint8_array(bytes, BufferOwnership::DetachedOnReturn)?;
            let saved = scope.vm().push_root(ta);
            let res = match lookup_fn_in(scope.vm(), name) {
                Ok(func) => {
                    let ta_live = scope.vm().root_at(saved);
                    scope
                        .vm()
                        .call_value(func, Value::UNDEFINED, &[ta_live])
                        .map_err(InnerErr::Thrown)
                }
                Err(e) => Err(InnerErr::Other(e)),
            };
            scope.vm().pop_roots(saved);
            res
        };
        match raw_res {
            Ok(v) => Ok(v),
            Err(InnerErr::Thrown(exc)) => Err(map_call_err(&mut self.vm, exc)),
            Err(InnerErr::Other(e)) => Err(e),
        }
    }

    /// Call a global JS/TS function using direct zero-JSON `serde` bridging (`features = ["serde"]`).
    #[cfg(feature = "serde")]
    pub fn call_serde<In, Out>(&mut self, name: &str, input: &In) -> Result<Out, EmbedError>
    where
        In: serde::Serialize + ?Sized,
        Out: serde::de::DeserializeOwned,
    {
        let js_in = crate::serde_bridge::to_js(&mut self.vm, input)?;
        let saved = self.vm.push_root(js_in);
        let res = (|| {
            let func = self.lookup_fn(name)?;
            let arg = self.vm.root_at(saved);
            self.call_checked(func, &[arg])
        })();
        self.vm.pop_roots(saved);
        let ret = res?;
        Ok(crate::serde_bridge::from_js(&self.vm, ret)?)
    }
}

fn map_call_err(vm: &mut Vm, exc: Value) -> EmbedError {
    if vm.heap.is_poisoned() || vm.state.status == DISPATCH_OOM {
        return EmbedError::Vm(VmError::OutOfMemory);
    }
    if vm.state.status == DISPATCH_BUDGET {
        return EmbedError::Vm(VmError::BudgetExceeded);
    }
    EmbedError::JsThrown(vm.format_value_inert(exc))
}

fn lookup_fn_in(vm: &mut Vm, name: &str) -> Result<Value, EmbedError> {
    let Some(atom) = vm.roots.atoms.lookup(name) else {
        return Err(EmbedError::MissingFunction(name.to_owned()));
    };
    let global = Value::from_object(vm.roots.intrinsics.global_obj);
    let f = get_prop_result(vm, global, atom, None).map_err(|exc| map_call_err(vm, exc))?;
    if f.is_undefined() || f.is_null() {
        return Err(EmbedError::MissingFunction(name.to_owned()));
    }
    Ok(f)
}

#[cfg(test)]
mod tests {
    use super::*;

    ibex_record! {
        #[derive(Clone, Debug, PartialEq)]
        struct TestRow {
            id: i32,
            score: f64,
            active: bool,
            tag: String,
            note: Option<String>,
        }
    }

    #[test]
    fn ergonomic_embed_records_shared_bytes_and_template_reset() {
        let ts = r#"
            let counter = 0;
            function filterRows(rows: any[]) {
                const out = [];
                for (let i = 0; i < rows.length; i++) {
                    const r = rows[i];
                    if (r.active) {
                        out.push({
                            id: r.id,
                            score: r.score * 2 + 1,
                            active: r.active,
                            tag: r.tag + "_ok",
                            note: r.note,
                        });
                    }
                }
                return out;
            }
            function sumBytes(buf: Uint8Array): number {
                let s = 0;
                for (let i = 0; i < buf.length; i++) s += buf[i];
                return s;
            }
            function bump(n: number): number {
                counter += n;
                return counter;
            }
        "#;
        let ibc = ibex_compile::compile_source(
            ts,
            &ibex_compile::CompileOptions {
                filename: "embed_test.ts".to_owned(),
                is_typescript: true,
                ..Default::default()
            },
        )
        .unwrap();

        let mut host = IbexHost::from_ibc(ibc, VmConfig::default()).unwrap();
        let tmpl = host.snapshot_template().unwrap();

        // 1. Typed zero-JSON records roundtrip
        let rows = vec![
            TestRow { id: 1, score: 10.5, active: true, tag: "a".into(), note: Some("hi".into()) },
            TestRow { id: 2, score: 5.0, active: false, tag: "b".into(), note: None },
            TestRow { id: 3, score: 20.0, active: true, tag: "c".into(), note: None },
        ];
        let out: Vec<TestRow> = host.call_records("filterRows", &rows).unwrap();
        assert_eq!(
            out,
            vec![
                TestRow { id: 1, score: 22.0, active: true, tag: "a_ok".into(), note: Some("hi".into()) },
                TestRow { id: 3, score: 41.0, active: true, tag: "c_ok".into(), note: None },
            ]
        );

        // 2. O(1) zero-copy Arc<[u8]> handoff with deterministic detach
        let buf: Arc<[u8]> = Arc::from(vec![3u8; 4096]);
        let sum = host.call_with_shared_bytes("sumBytes", Arc::clone(&buf)).unwrap();
        assert_eq!(sum.as_f64(), Some(4096.0 * 3.0));

        // 3. RealmTemplate reset isolates state across turns
        assert_eq!(host.call_f64("bump", &[5.0]).unwrap(), 5.0);
        assert_eq!(host.call_f64("bump", &[3.0]).unwrap(), 8.0);
        host.reset(&tmpl).unwrap();
        assert_eq!(host.call_f64("bump", &[5.0]).unwrap(), 5.0);
    }
}
