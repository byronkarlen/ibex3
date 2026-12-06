#![no_main]

use ibex_native_abi::{
    HandleCodec, NativeModuleSchema, NativeType, WireAttachments, WireReader, decode_wire_to_js,
};
use ibex_seam::{OpaqueHandleId, SharedBytes};
use ibex_value::Value;
use ibex_vm::{Vm, VmConfig};
use libfuzzer_sys::fuzz_target;

struct DenyHandleCodec;

impl HandleCodec for DenyHandleCodec {
    fn unwrap_handle(
        &mut self,
        vm: &mut Vm,
        _val: Value,
        class_name: &str,
    ) -> Result<OpaqueHandleId, Value> {
        Err(vm.make_type_error(&format!("unexpected handle unwrap for {class_name}")))
    }

    fn wrap_handle(
        &mut self,
        vm: &mut Vm,
        _handle: OpaqueHandleId,
        class_name: &str,
    ) -> Result<Value, Value> {
        Err(vm.make_type_error(&format!("unexpected handle wrap for {class_name}")))
    }
}

fuzz_target!(|data: &[u8]| {
    if data.is_empty() || data.len() > 64 * 1024 {
        return;
    }
    let Ok(mut vm) = Vm::new(VmConfig {
        max_heap_bytes: 4 * 1024 * 1024,
        fuel_budget: 25_000,
        lockdown: true,
        ..VmConfig::default()
    }) else {
        return;
    };

    let schema = NativeModuleSchema {
        package_id: "fuzz".to_string(),
        module_name: "fuzz_mod".to_string(),
        enums: Vec::new(),
        records: Vec::new(),
        classes: Vec::new(),
        ops: Vec::new(),
        events: Vec::new(),
    };
    let mut attachments = WireAttachments::default();
    attachments
        .bytes
        .push(SharedBytes::from_slice(&data[..data.len().min(256)]));
    let mut codec = DenyHandleCodec;

    let types = [
        NativeType::Dynamic,
        NativeType::String,
        NativeType::Bytes,
        NativeType::Array(Box::new(NativeType::Dynamic)),
        NativeType::Option(Box::new(NativeType::String)),
        NativeType::F64,
        NativeType::I32,
        NativeType::Bool,
    ];
    for ty in &types {
        let mut reader = WireReader::from_parts(data, &attachments);
        let _ = decode_wire_to_js(&mut vm, &schema, ty, &mut reader, &mut codec, 0);
    }
});
