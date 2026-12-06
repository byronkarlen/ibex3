//! Opt-in synchronous SQLite host operations (`node:sqlite` `DatabaseSync`, `LLP 0019`).
//!
//! Compiled ONLY when the `sqlite` Cargo feature is enabled (`0 bytes` in `ibex-stub-cli`,
//! `ibex-stub-crypto`, `ibex-stub-net`, `ibex-vm`, and `ibex-cli`).

use super::{alloc_str_val, alloc_u8_array, extract_bytes, set_prop, throw_io};
use ibex_heap::{CellHeader, CellKind, ElementsKind};
use ibex_value::Value;
use ibex_vm::Vm;
use ibex_vm::array::{alloc_array, array_get, array_len, array_push};
use ibex_vm::coerce::to_string_val;
use ibex_vm::object::alloc_object_with_proto;
use rusqlite::{Connection, OpenFlags, types::Value as SqlValue, types::ValueRef};
use std::cell::{Cell, RefCell};
use std::collections::HashMap;

pub const OP_SQLITE_OPEN: u16 = 70;
pub const OP_SQLITE_CLOSE: u16 = 71;
pub const OP_SQLITE_EXEC: u16 = 72;
pub const OP_SQLITE_RUN: u16 = 73;
pub const OP_SQLITE_GET: u16 = 74;
pub const OP_SQLITE_ALL: u16 = 75;

thread_local! {
    static SQLITE_CONNS: RefCell<HashMap<u32, Connection>> = RefCell::new(HashMap::new());
    static NEXT_CONN_ID: Cell<u32> = const { Cell::new(1) };
}

/// Clear all open SQLite handles when resetting the CLI host.
pub fn reset_sqlite_conns() {
    SQLITE_CONNS.with(|c| c.borrow_mut().clear());
    NEXT_CONN_ID.with(|n| n.set(1));
}

pub fn dispatch_sqlite(vm: &mut Vm, args: &[Value], op: u16) -> Result<Value, Value> {
    match op {
        OP_SQLITE_OPEN => op_open(vm, args),
        OP_SQLITE_CLOSE => op_close(vm, args),
        OP_SQLITE_EXEC => op_exec(vm, args),
        OP_SQLITE_RUN => op_run(vm, args),
        OP_SQLITE_GET => op_query(vm, args, true),
        OP_SQLITE_ALL => op_query(vm, args, false),
        _ => Ok(Value::UNDEFINED),
    }
}

fn conn_id_arg(vm: &mut Vm, args: &[Value]) -> Result<u32, Value> {
    let raw = args.first().copied().unwrap_or(Value::UNDEFINED);
    let n = raw.as_f64().map(|f| f as i64).unwrap_or(-1);
    if n <= 0 || n > u32::MAX as i64 {
        return Err(throw_io(vm, "ERR_SQLITE_ERROR: invalid database handle"));
    }
    Ok(n as u32)
}

fn js_to_sql_value(vm: &mut Vm, val: Value) -> Result<SqlValue, Value> {
    if val.is_null() || val.is_undefined() {
        return Ok(SqlValue::Null);
    }
    if let Some(b) = val.as_bool() {
        return Ok(SqlValue::Integer(if b { 1 } else { 0 }));
    }
    if let Some(f) = val.as_f64() {
        if f.is_finite()
            && f.fract() == 0.0
            && f >= (i64::MIN as f64)
            && f <= (i64::MAX as f64)
        {
            return Ok(SqlValue::Integer(f as i64));
        }
        return Ok(SqlValue::Real(f));
    }
    if val.is_string() {
        return Ok(SqlValue::Text(to_string_val(vm, val)?));
    }
    if val.is_object()
        && let Some(ptr) = val.as_ptr()
    {
        let kind = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const CellHeader)).kind() };
        if matches!(kind, Some(CellKind::TypedArray | CellKind::ArrayBuffer)) {
            let bytes = extract_bytes(vm, val)?;
            return Ok(SqlValue::Blob(bytes));
        }
    }
    Ok(SqlValue::Text(to_string_val(vm, val)?))
}

fn sql_to_js_value(vm: &mut Vm, val: SqlValue) -> Result<Value, Value> {
    match val {
        SqlValue::Null => Ok(Value::NULL),
        SqlValue::Integer(i) => {
            if let Ok(i32_v) = i32::try_from(i) {
                Ok(Value::from_i32(i32_v))
            } else {
                Ok(Value::from_f64(i as f64))
            }
        }
        SqlValue::Real(f) => Ok(Value::from_f64(f)),
        SqlValue::Text(s) => alloc_str_val(vm, &s),
        SqlValue::Blob(b) => alloc_u8_array(vm, b),
    }
}

enum BoundParams {
    Positional(Vec<SqlValue>),
    Named(Vec<(String, SqlValue)>),
}

fn extract_params(vm: &mut Vm, args: &[Value]) -> Result<BoundParams, Value> {
    const MAX_SQLITE_PARAMS: usize = 32_766;
    let is_named = args.get(2).copied().unwrap_or(Value::FALSE) == Value::TRUE;
    let keys_val = args.get(3).copied().unwrap_or(Value::UNDEFINED);
    let vals_val = args.get(4).copied().unwrap_or(Value::UNDEFINED);

    let vals_ptr = match vals_val.as_ptr().filter(|_| vals_val.is_object()) {
        Some(p) => p,
        None => return Ok(BoundParams::Positional(Vec::new())),
    };
    let vals_kind = unsafe { (*(vm.heap.ptr_to_raw(vals_ptr) as *const CellHeader)).kind() };
    if vals_kind != Some(CellKind::Array) {
        return Err(throw_io(vm, "ERR_SQLITE_ERROR: parameters must be an Array"));
    }
    let len = array_len(vm, vals_ptr);
    if len > MAX_SQLITE_PARAMS {
        return Err(throw_io(
            vm,
            "ERR_SQLITE_ERROR: parameter count exceeds SQLite limit (32766)",
        ));
    }
    let r_vals = vm.push_root(vals_val);
    let r_keys = vm.push_root(keys_val);

    let result = (|| -> Result<BoundParams, Value> {
        if is_named {
            let mut pairs = Vec::with_capacity(len);
            for i in 0..len {
                let k_val = vm.root_at(r_keys);
                let k_ptr = k_val
                    .as_ptr()
                    .filter(|_| k_val.is_object())
                    .ok_or_else(|| throw_io(vm, "ERR_SQLITE_ERROR: missing named parameter keys"))?;
                let v_ptr = vm.root_at(r_vals).as_ptr().unwrap();
                let kv = array_get(vm, k_ptr, i);
                let vv = array_get(vm, v_ptr, i);
                let r_vv = vm.push_root(vv);
                let k = to_string_val(vm, kv);
                let vv_live = vm.root_at(r_vv);
                vm.pop_roots(r_vv);
                let k = k?;
                let sv = js_to_sql_value(vm, vv_live)?;
                pairs.push((k, sv));
            }
            Ok(BoundParams::Named(pairs))
        } else {
            let mut items = Vec::with_capacity(len);
            for i in 0..len {
                let v_ptr = vm.root_at(r_vals).as_ptr().unwrap();
                let vv = array_get(vm, v_ptr, i);
                items.push(js_to_sql_value(vm, vv)?);
            }
            Ok(BoundParams::Positional(items))
        }
    })();

    vm.pop_roots(r_vals);
    result
}

fn bind_params(stmt: &mut rusqlite::Statement<'_>, params: &BoundParams) -> Result<(), String> {
    match params {
        BoundParams::Positional(vals) => {
            for (idx, v) in vals.iter().enumerate() {
                stmt.raw_bind_parameter(idx + 1, v)
                    .map_err(|e| e.to_string())?;
            }
        }
        BoundParams::Named(pairs) => {
            for (name, v) in pairs {
                let param_idx = if name.starts_with(':') || name.starts_with('@') || name.starts_with('$') {
                    stmt.parameter_index(name).map_err(|e| e.to_string())?
                } else {
                    let mut found = None;
                    for prefix in [':', '@', '$'] {
                        let candidate = format!("{prefix}{name}");
                        if let Some(i) = stmt.parameter_index(&candidate).map_err(|e| e.to_string())? {
                            found = Some(i);
                            break;
                        }
                    }
                    found
                };
                if let Some(i) = param_idx {
                    stmt.raw_bind_parameter(i, v).map_err(|e| e.to_string())?;
                }
            }
        }
    }
    Ok(())
}

fn op_open(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let path = to_string_val(vm, args.first().copied().unwrap_or(Value::UNDEFINED))?;
    let read_only = args.get(1).copied().unwrap_or(Value::FALSE) == Value::TRUE;

    let conn = if path == ":memory:" {
        Connection::open_in_memory()
    } else {
        let flags = if read_only {
            OpenFlags::SQLITE_OPEN_READ_ONLY | OpenFlags::SQLITE_OPEN_NO_MUTEX
        } else {
            OpenFlags::SQLITE_OPEN_READ_WRITE
                | OpenFlags::SQLITE_OPEN_CREATE
                | OpenFlags::SQLITE_OPEN_NO_MUTEX
        };
        Connection::open_with_flags(&path, flags)
    }
    .map_err(|e| throw_io(vm, &format!("ERR_SQLITE_ERROR: {e}")))?;

    let id = NEXT_CONN_ID.with(|n| {
        let cur = n.get();
        n.set(cur.wrapping_add(1).max(1));
        cur
    });
    SQLITE_CONNS.with(|c| c.borrow_mut().insert(id, conn));
    Ok(Value::from_i32(id as i32))
}

fn op_close(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let id = conn_id_arg(vm, args)?;
    SQLITE_CONNS.with(|c| {
        c.borrow_mut().remove(&id);
    });
    Ok(Value::UNDEFINED)
}

fn op_exec(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let id = conn_id_arg(vm, args)?;
    let sql = to_string_val(vm, args.get(1).copied().unwrap_or(Value::UNDEFINED))?;
    let res = SQLITE_CONNS.with(|c| {
        let map = c.borrow();
        let Some(conn) = map.get(&id) else {
            return Err("database is not open".to_string());
        };
        conn.execute_batch(&sql).map_err(|e| e.to_string())
    });
    match res {
        Ok(()) => Ok(Value::UNDEFINED),
        Err(e) => Err(throw_io(vm, &format!("ERR_SQLITE_ERROR: {e}"))),
    }
}

fn op_run(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let id = conn_id_arg(vm, args)?;
    let sql = to_string_val(vm, args.get(1).copied().unwrap_or(Value::UNDEFINED))?;
    let params = extract_params(vm, args)?;

    let res = SQLITE_CONNS.with(|c| -> Result<(usize, i64), String> {
        let map = c.borrow();
        let Some(conn) = map.get(&id) else {
            return Err("database is not open".to_string());
        };
        let mut stmt = conn.prepare(&sql).map_err(|e| e.to_string())?;
        bind_params(&mut stmt, &params)?;
        let changes = stmt.raw_execute().map_err(|e| e.to_string())?;
        let last_id = conn.last_insert_rowid();
        Ok((changes, last_id))
    });

    let (changes, last_id) = match res {
        Ok(v) => v,
        Err(e) => return Err(throw_io(vm, &format!("ERR_SQLITE_ERROR: {e}"))),
    };

    let obj = alloc_object_with_proto(vm, vm.roots.intrinsics.object_proto, 2)
        .map_err(|_| throw_io(vm, "Out of memory allocating SQLite run result"))?;
    let r_obj = vm.push_root(Value::from_object(obj));
    set_prop(vm, r_obj, "changes", Value::from_f64(changes as f64))
        .inspect_err(|_| vm.pop_roots(r_obj))?;
    set_prop(vm, r_obj, "lastInsertRowid", Value::from_f64(last_id as f64))
        .inspect_err(|_| vm.pop_roots(r_obj))?;
    let out = vm.root_at(r_obj);
    vm.pop_roots(r_obj);
    Ok(out)
}

fn read_row_values(row: &rusqlite::Row<'_>, col_count: usize) -> Result<Vec<SqlValue>, String> {
    let mut out = Vec::with_capacity(col_count);
    for i in 0..col_count {
        let v = match row.get_ref(i).map_err(|e| e.to_string())? {
            ValueRef::Null => SqlValue::Null,
            ValueRef::Integer(n) => SqlValue::Integer(n),
            ValueRef::Real(f) => SqlValue::Real(f),
            ValueRef::Text(bytes) => SqlValue::Text(String::from_utf8_lossy(bytes).into_owned()),
            ValueRef::Blob(bytes) => SqlValue::Blob(bytes.to_vec()),
        };
        out.push(v);
    }
    Ok(out)
}

fn alloc_row_object(vm: &mut Vm, cols: &[String], vals: Vec<SqlValue>) -> Result<Value, Value> {
    let cap = (cols.len().max(2)).min(u16::MAX as usize) as u16;
    let obj = alloc_object_with_proto(vm, vm.roots.intrinsics.object_proto, cap)
        .map_err(|_| throw_io(vm, "Out of memory allocating SQLite row"))?;
    let r_obj = vm.push_root(Value::from_object(obj));
    for (col, val) in cols.iter().zip(vals) {
        let js_val = sql_to_js_value(vm, val).inspect_err(|_| vm.pop_roots(r_obj))?;
        set_prop(vm, r_obj, col, js_val).inspect_err(|_| vm.pop_roots(r_obj))?;
    }
    let out = vm.root_at(r_obj);
    vm.pop_roots(r_obj);
    Ok(out)
}

fn op_query(vm: &mut Vm, args: &[Value], single: bool) -> Result<Value, Value> {
    let id = conn_id_arg(vm, args)?;
    let sql = to_string_val(vm, args.get(1).copied().unwrap_or(Value::UNDEFINED))?;
    let params = extract_params(vm, args)?;

    let res = SQLITE_CONNS.with(|c| -> Result<(Vec<String>, Vec<Vec<SqlValue>>), String> {
        let map = c.borrow();
        let Some(conn) = map.get(&id) else {
            return Err("database is not open".to_string());
        };
        let mut stmt = conn.prepare(&sql).map_err(|e| e.to_string())?;
        let col_names: Vec<String> = stmt.column_names().map(str::to_owned).collect();
        let col_count = col_names.len();
        bind_params(&mut stmt, &params)?;
        let mut rows = stmt.raw_query();
        let mut out_rows = Vec::new();
        while let Some(row) = rows.next().map_err(|e| e.to_string())? {
            out_rows.push(read_row_values(row, col_count)?);
            if single {
                break;
            }
        }
        Ok((col_names, out_rows))
    });

    let (cols, rows) = match res {
        Ok(v) => v,
        Err(e) => return Err(throw_io(vm, &format!("ERR_SQLITE_ERROR: {e}"))),
    };

    if single {
        return match rows.into_iter().next() {
            Some(row) => alloc_row_object(vm, &cols, row),
            None => Ok(Value::UNDEFINED),
        };
    }

    let arr = alloc_array(vm, rows.len(), ElementsKind::PackedValues)
        .map_err(|_| throw_io(vm, "Out of memory allocating SQLite rows array"))?;
    let r_arr = vm.push_root(Value::from_object(arr));
    for row in rows {
        let obj = alloc_row_object(vm, &cols, row).inspect_err(|_| vm.pop_roots(r_arr))?;
        let arr_ptr = vm.root_at(r_arr).as_ptr().unwrap();
        array_push(vm, arr_ptr, obj).map_err(|_| {
            vm.pop_roots(r_arr);
            throw_io(vm, "Out of memory pushing SQLite row")
        })?;
    }
    let out = vm.root_at(r_arr);
    vm.pop_roots(r_arr);
    Ok(out)
}
