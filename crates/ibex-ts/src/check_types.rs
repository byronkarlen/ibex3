//! Type resolution for structs, tagged unions, and TypeScript annotations (split from `check.rs`).

use rustc_hash::FxHashSet as HashSet;

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::check::Checker;
use crate::check_refine::{extract_int_literal_type, extract_str_literal_type, unwrap_value_struct_literal};
use crate::diag::TextEdit;
use crate::types::*;

impl Checker {
    pub(crate) fn resolve_struct_members(
        &mut self,
        members: &[TSSignature<'_>],
    ) -> (Vec<FieldDef>, Option<i32>, Option<String>) {
        let mut fields = Vec::with_capacity(members.len());
        let mut seen = HashSet::default();
        let mut kind_tag = None;
        let mut kind_str_tag = None;

        for sig in members {
            let TSSignature::TSPropertySignature(prop) = sig else {
                self.diags.error(
                    "IBX1005",
                    sig.span().start,
                    "Methods, call signatures, and index signatures are forbidden inside `Value<T>` structs",
                    "`Value<T>` is a pure flat POD data layout (`#[repr(C)]`).",
                    "Write standalone typed functions taking the `Value<T>` struct as a parameter.",
                );
                continue;
            };
            if prop.computed {
                self.diags.error(
                    "IBX1005",
                    prop.span.start,
                    "Computed property names are forbidden in `Value<T>` structs",
                    "Field offsets must be statically known at compile time.",
                    "Use a fixed identifier field name.",
                );
                continue;
            }
            if prop.optional {
                self.diags.error(
                    "IBX1005",
                    prop.span.start,
                    "Optional fields (`?`) are not supported in flat POD `Value<T>` structs in v0.1",
                    "Flat POD fields have fixed presence and zero-overhead offsets.",
                    "Use an explicit `boolean` flag field or a flat discriminated union (`kind: 0 | 1`).",
                );
                continue;
            }
            let fname = match &prop.key {
                PropertyKey::StaticIdentifier(id) => id.name.to_string(),
                _ => {
                    self.diags.error(
                        "IBX1005",
                        prop.span.start,
                        "Struct field keys must be plain identifiers",
                        "C11 field identifiers require static ASCII names.",
                        "Rename the field to a plain identifier.",
                    );
                    continue;
                }
            };
            let fsym = self.interner.intern(&fname);
            if !seen.insert(fsym) {
                self.diags.error(
                    "IBX1006",
                    prop.span.start,
                    format!("Duplicate field `{fname}` in struct"),
                    "Struct fields must be unique.",
                    "Remove the duplicate field.",
                );
                continue;
            }
            let Some(ann) = &prop.type_annotation else {
                self.diags.error(
                    "IBX1002",
                    prop.span.start,
                    format!("Field `{fname}` is missing an explicit type annotation"),
                    "Every `Value<T>` field requires a concrete POD type.",
                    format!("Annotate `{fname}: f64` (or `i32`, `u32`, `boolean`, or another `Value<T>`)."),
                );
                continue;
            };
            // Check for literal integer `kind: N` or string-literal `kind: "tag"` field on union arms.
            if fsym == self.kind_sym {
                if let Some(tag) = extract_int_literal_type(&ann.type_annotation) {
                    kind_tag = Some(tag);
                    fields.push(FieldDef {
                        name: fname,
                        sym: fsym,
                        ty: Ty::I32,
                        brand: None,
                        range: None,
                        c_offset: 0,
                        slab_offset: 0,
                    });
                    continue;
                }
                if let Some(stag) = extract_str_literal_type(&ann.type_annotation) {
                    kind_str_tag = Some(stag);
                    fields.push(FieldDef {
                        name: fname,
                        sym: fsym,
                        ty: Ty::I32,
                        brand: None,
                        range: None,
                        c_offset: 0,
                        slab_offset: 0,
                    });
                    continue;
                }
            }
            let fty = self.resolve_type(&ann.type_annotation);
            let fbrand = self.extract_type_brand(&ann.type_annotation);
            let frange = self.extract_type_range(&ann.type_annotation);
            if fty != Ty::Error
                && !fty.is_pod()
                && !matches!(fty, Ty::StrSlice | Ty::BytesView)
            {
                let tname = fty.display(&self.types);
                self.diags.error(
                    "IBX1006",
                    prop.span.start,
                    format!("Field `{fname}` has non-POD type `{tname}` inside `Value<T>`"),
                    "`Value<T>` must contain only flat scalars, `StrSlice`, nested `Value<U>` structs, or flat tagged unions (no mutable heap/buffer references).",
                    "Keep mutable buffers (`TypedArray`/`ValueArray`/`SlabView`) as function parameters or top-level buffers and store `i32` indices inside `Value<T>`.",
                );
            }
            fields.push(FieldDef {
                name: fname,
                sym: fsym,
                ty: fty,
                brand: fbrand,
                range: frange,
                c_offset: 0,
                slab_offset: 0,
            });
        }
        (fields, kind_tag, kind_str_tag)
    }

    pub(crate) fn resolve_union_arms(&mut self, uid: UnionId, variants: &[TSType<'_>]) -> Vec<UnionArm> {
        let uname = self.types.union_def(uid).name.clone();
        let mut arms = Vec::with_capacity(variants.len());
        let mut seen_tags = HashSet::default();
        let mut seen_str_tags: HashSet<String> = HashSet::default();
        let mut next_str_tag: i32 = 0;

        for (idx, vty) in variants.iter().enumerate() {
            let sid = if let Some(members) = unwrap_value_struct_literal(vty) {
                let arm_name = format!("{uname}__Arm{idx}");
                let sym = self.interner.intern(&arm_name);
                let (fields, kind_tag, kind_str_tag) = self.resolve_struct_members(members);
                self.types.add_struct(StructDef {
                    id: StructId(0),
                    name: arm_name,
                    sym,
                    fields,
                    kind_tag,
                    kind_str_tag,
                    c_size: 0,
                    c_align: 1,
                    slab_stride: None,
                    is_internal_only: false,
                    is_skolem: false,
                    span_start: vty.span().start,
                })
            } else {
                match self.resolve_type(vty) {
                    Ty::Struct(sid) => sid,
                    _ => {
                        self.diags.error(
                            "IBX1006",
                            vty.span().start,
                            format!("Union `{uname}` arm must be a `Value<T>` struct with a literal `kind` tag"),
                            "Ibex TS only admits flat tagged discriminated unions of POD `Value<T>` arms.",
                            "Define each arm as `Value<{ readonly kind: \"a\"; ... }>` or `Value<{ readonly kind: 0; ... }>`.",
                        );
                        continue;
                    }
                }
            };

            let (tag, tag_str) = if let Some(t) = self.types.struct_def(sid).kind_tag {
                if !seen_str_tags.is_empty() {
                    self.diags.error(
                        "IBX1006",
                        vty.span().start,
                        format!("Union `{uname}` cannot mix integer and string-literal `kind` tags"),
                        "All arms of one union must use either string-literal tags or integer tags consistently.",
                        "Use all string-literal tags (`\"a\" | \"b\"`) or all integer tags (`0 | 1`).",
                    );
                    continue;
                }
                if !seen_tags.insert(t) {
                    self.diags.error(
                        "IBX1006",
                        vty.span().start,
                        format!("Duplicate discriminant tag `kind: {t}` in union `{uname}`"),
                        "Every arm of a discriminated union must have a distinct `kind`.",
                        "Assign a unique tag to each arm's `kind` field.",
                    );
                    continue;
                }
                (t, None)
            } else if let Some(s) = self.types.struct_def(sid).kind_str_tag.clone() {
                if !seen_tags.is_empty() && seen_str_tags.is_empty() {
                    self.diags.error(
                        "IBX1006",
                        vty.span().start,
                        format!("Union `{uname}` cannot mix integer and string-literal `kind` tags"),
                        "All arms of one union must use either string-literal tags or integer tags consistently.",
                        "Use all string-literal tags (`\"a\" | \"b\"`) or all integer tags (`0 | 1`).",
                    );
                    continue;
                }
                if !seen_str_tags.insert(s.clone()) {
                    self.diags.error(
                        "IBX1006",
                        vty.span().start,
                        format!("Duplicate discriminant tag `kind: \"{s}\"` in union `{uname}`"),
                        "Every arm of a discriminated union must have a distinct `kind`.",
                        "Assign a unique string literal to each arm's `kind` field.",
                    );
                    continue;
                }
                let t = next_str_tag;
                next_str_tag += 1;
                seen_tags.insert(t);
                (t, Some(s))
            } else {
                self.diags.error(
                    "IBX1006",
                    vty.span().start,
                    format!("Union `{uname}` arm `{}` is missing a literal `readonly kind` tag", self.types.struct_def(sid).name),
                    "Discriminated unions compile to C tagged unions + dense `switch` tables.",
                    "Add `readonly kind: \"arm\"` or `readonly kind: 0` as a field.",
                );
                continue;
            };
            arms.push(UnionArm { tag, tag_str, struct_id: sid });
        }
        arms
    }

    pub fn resolve_type(&mut self, ty: &TSType<'_>) -> Ty {
        match ty {
            TSType::TSParenthesizedType(p) => self.resolve_type(&p.type_annotation),
            TSType::TSNumberKeyword(_) => Ty::F64,
            TSType::TSBooleanKeyword(_) => Ty::Bool,
            TSType::TSVoidKeyword(_) => Ty::Void,
            TSType::TSAnyKeyword(k) => {
                self.diags.error(
                    "IBX1001",
                    k.span.start,
                    "`any` is forbidden in Ibex TS",
                    "Dynamic `any` values require runtime tag checks and defeat static AOT specialization.",
                    "Replace `any` with a concrete scalar (`i32`, `u32`, `f64`, `boolean`), `Value<T>`, or typed buffer.",
                );
                Ty::Error
            }
            TSType::TSUnknownKeyword(k) => {
                self.diags.error(
                    "IBX1001",
                    k.span.start,
                    "`unknown` is forbidden inside `.ibx.ts` kernels",
                    "Validate untrusted data once at the outer `.ts` / `TypedSlab` boundary before calling `.ibx.ts`.",
                    "Pass a concrete `SlabView<Row>`, `TypedArray`, or `Value<T>` instead of `unknown`.",
                );
                Ty::Error
            }
            TSType::TSObjectKeyword(k) => {
                self.diags.error(
                    "IBX1001",
                    k.span.start,
                    "Open `object` type is forbidden in Ibex TS",
                    "Open objects have unknown layout and require dynamic property caches.",
                    "Declare a closed `type MyRec = Value<{ readonly ... }>` struct.",
                );
                Ty::Error
            }
            TSType::TSStringKeyword(k) => {
                self.diags.error_with_edit(
                    "IBX1005",
                    k.span.start,
                    "`string` is outside the zero-runtime Ibex TS kernel core",
                    "Ibex TS kernels avoid linking a UTF-16 string runtime/GC; UTF-8 text crosses via `StrSlice` / `BytesView`.",
                    "Replace `string` with `StrSlice` (UTF-8 byte slice).",
                    TextEdit {
                        start: k.span.start,
                        end: k.span.end,
                        replacement: "StrSlice".into(),
                    },
                );
                Ty::Error
            }
            TSType::TSTypeReference(r) => {
                let TSTypeName::IdentifierReference(id) = &r.type_name else {
                    self.diags.error(
                        "IBX1009",
                        r.span.start,
                        "Qualified type names are not supported in v0.1",
                        "Use flat top-level type identifiers.",
                        "Use a direct type name such as `i32`, `f64`, `Float64Array`, or a declared `Value<T>` type.",
                    );
                    return Ty::Error;
                };
                let name = id.name.as_str();
                match name {
                    "i32" => Ty::I32,
                    "u32" => Ty::U32,
                    "i53" => Ty::I53,
                    "i64" => Ty::I64,
                    "u64" => Ty::U64,
                    "f64" => Ty::F64,
                    "f32x4" => Ty::Simd(SimdKind::F32x4),
                    "i32x4" => Ty::Simd(SimdKind::I32x4),
                    "u8x16" => Ty::Simd(SimdKind::U8x16),
                    "Bytes" | "BytesView" => Ty::BytesView,
                    "StrSlice" => Ty::StrSlice,
                    "Function" => {
                        self.diags.error(
                            "IBX1001",
                            r.span.start,
                            "`Function` type is forbidden in Ibex TS",
                            "Indirect untyped function values prevent static call resolution and inlining.",
                            "Call named top-level functions directly.",
                        );
                        Ty::Error
                    }
                    "Value" => {
                        if let Some(arg) = r.type_arguments.as_ref().and_then(|a| a.params.first()) {
                            if let TSType::TSTypeLiteral(lit) = arg {
                                self.resolve_inline_anon_struct(&lit.members, r.span.start)
                            } else {
                                self.resolve_type(arg)
                            }
                        } else {
                            Ty::Error
                        }
                    }
                    "Readonly" | "In" | "Out" | "InOut" => {
                        if let Some(arg) = r.type_arguments.as_ref().and_then(|a| a.params.first()) {
                            self.resolve_type(arg)
                        } else {
                            Ty::Error
                        }
                    }
                    "Ranged" => self.resolve_ranged_type(r),
                    "Brand" => self.resolve_brand_type(r),
                    "FixedArray" => self.resolve_fixed_array_type(r),
                    "StructView" => {
                        self.diags.error(
                            "IBX1087",
                            r.span.start,
                            "`StructView<Row>` cannot be used as a parameter, field, or return type",
                            "Keeping function and export boundaries as `In<Uint8Array>` / `InOut<Uint8Array>` / `Out<Uint8Array>` guarantees identical calling conventions across all 7 arms and FFI targets (`LLP 0020.015 §2.1`).",
                            "Pass `InOut<Uint8Array>` (or `In`/`Out`) and open `const view = openStructView<Row>(buf, LAYOUT)` inside the function.",
                        );
                        Ty::Error
                    }
                    "ViewBundle" => {
                        self.diags.error(
                            "IBX1160",
                            r.span.start,
                            "`ViewBundle<T>` cannot be used as a return type, struct field, or standalone value type",
                            "`ViewBundle<T>` is a non-escaping compile-time buffer group allowed only in `type` aliases, function parameters, and `const` bindings (`LLP 0020.021 §2.2`).",
                            "Declare `type MyBundle = ViewBundle<{ ... }>` and pass it as a function parameter.",
                        );
                        Ty::Error
                    }
                    "U8Arena" | "I32Arena" | "U32Arena" | "F64Arena" => {
                        self.diags.error(
                            "IBX1162",
                            r.span.start,
                            format!("`{name}` arena handle cannot escape into parameters, fields, or return types"),
                            "Typed `BumpArena` handles are non-escaping local cursor bindings (`LLP 0020.021 §3.3`).",
                            "Pass the underlying scratch `TypedArray` (or `ViewBundle`) and call `open*Arena(...)` inside the function.",
                        );
                        Ty::Error
                    }
                    "ParseF64Result" => Ty::Struct(self.ensure_parse_f64_result_struct()),
                    "ValueArray" | "SlabView" => {
                        let Some(arg) = r.type_arguments.as_ref().and_then(|a| a.params.first()) else {
                            self.diags.error(
                                "IBX1010",
                                r.span.start,
                                format!("`{name}<T>` requires exactly one `Value<T>` struct type argument"),
                                "Contiguous struct arrays and slab views require a statically known row layout.",
                                format!("Write `{name}<MyRow>` where `MyRow` is a `Value<{{ ... }}>` type."),
                            );
                            return Ty::Error;
                        };
                        match self.resolve_type(arg) {
                            Ty::Struct(sid) if self.types.struct_def(sid).is_skolem => {
                                self.diags.error(
                                    "IBX1005",
                                    r.span.start,
                                    format!("`{name}<T>` cannot be parameterized over an opaque generic type parameter"),
                                    "Contiguous `ValueArray<T>` and `SlabView<Row>` require a concrete flat POD struct/union layout.",
                                    format!("Use a concrete `Value<T>` type argument for `{name}` or pass a callback/buffer parameter instead."),
                                );
                                Ty::Error
                            }
                            Ty::Struct(sid) => {
                                if name == "ValueArray" {
                                    Ty::ValueArray(ValueElem::Struct(sid))
                                } else {
                                    Ty::SlabView(sid)
                                }
                            }
                            Ty::Union(uid) if name == "ValueArray" => {
                                Ty::ValueArray(ValueElem::Union(uid))
                            }
                            Ty::Error => Ty::Error,
                            other => {
                                self.diags.error(
                                    "IBX1006",
                                    r.span.start,
                                    format!("`{name}<T>` element type must be a flat `Value<T>` struct{}, got `{}`", if name == "ValueArray" { " or discriminated union" } else { "" }, other.display(&self.types)),
                                    "For scalar arrays use `Float64Array`/`Int32Array`/`Uint32Array`/`Uint8Array`.",
                                    if name == "ValueArray" {
                                        "Use a `TypedArray` for scalars, or a `Value<{ ... }>` struct or discriminated union for records."
                                    } else {
                                        "Use a flat `Value<{ ... }>` struct type with scalar columns for `SlabView<Row>`."
                                    },
                                );
                                Ty::Error
                            }
                        }
                    }
                    _ => {
                        if let Some(ta) = TaKind::from_name(name) {
                            return Ty::TypedArray(ta);
                        }
                        if let Some(sym) = self.interner.get(name) {
                            if let Some((_, nom)) = self.active_type_params.iter().rev().find(|(s, _)| *s == sym) {
                                return nom.ty;
                            }
                            if self.generic_type_defs.contains_key(&sym) {
                                return self.instantiate_generic_type_ast(
                                    sym,
                                    r.type_arguments.as_deref(),
                                    r.span.start,
                                );
                            }
                            if let Some(sid) = self.types.lookup_struct(sym) {
                                return Ty::Struct(sid);
                            }
                            if let Some(uid) = self.types.lookup_union(sym) {
                                return Ty::Union(uid);
                            }
                            if let Some(&aliased) = self.type_aliases.get(&sym) {
                                return aliased;
                            }
                            if self.view_bundles.contains_key(&sym) {
                                self.diags.error(
                                    "IBX1160",
                                    r.span.start,
                                    format!("`ViewBundle` `{name}` cannot be used as a return type, struct field, global, or element type"),
                                    "`ViewBundle<T>` values are non-escaping compile-time buffer groups (`LLP 0020.021 §2.2`).",
                                    format!("Use `{name}` only as a function parameter or `const` local bundle binding."),
                                );
                                return Ty::Error;
                            }
                        }
                        self.diags.error(
                            "IBX1009",
                            r.span.start,
                            format!("Unknown type `{name}`"),
                            "Every type used in `.ibx.ts` must be a primitive (`i32`, `u32`, `f64`, `boolean`), `TypedArray`, `ValueArray<T>`, `SlabView<T>`, `BytesView`, or declared `Value<T>` / tagged union.",
                            format!("Declare `type {name} = Value<{{ ... }}>` or replace with a supported Ibex TS type."),
                        );
                        Ty::Error
                    }
                }
            }
            TSType::TSArrayType(arr) => {
                let elem = self.resolve_type(&arr.element_type);
                match elem {
                    Ty::Struct(sid) => Ty::ValueArray(ValueElem::Struct(sid)),
                    Ty::Union(uid) => Ty::ValueArray(ValueElem::Union(uid)),
                    Ty::F64 => {
                        self.diags.error_with_edit(
                            "IBX1005",
                            arr.span.start,
                            "Use `Float64Array` instead of `number[]` for scalar arrays",
                            "TypedArrays have exact packed memory layout, zero holes, and direct Rust FFI sharing.",
                            "Replace `number[]` / `f64[]` with `Float64Array`.",
                            TextEdit {
                                start: arr.span.start,
                                end: arr.span.end,
                                replacement: "Float64Array".into(),
                            },
                        );
                        Ty::Error
                    }
                    Ty::I32 => {
                        self.diags.error_with_edit(
                            "IBX1005",
                            arr.span.start,
                            "Use `Int32Array` instead of `i32[]` for packed integer arrays",
                            "TypedArrays guarantee contiguous 32-bit storage and zero holes on Native and Web.",
                            "Replace `i32[]` with `Int32Array`.",
                            TextEdit {
                                start: arr.span.start,
                                end: arr.span.end,
                                replacement: "Int32Array".into(),
                            },
                        );
                        Ty::Error
                    }
                    Ty::U32 => {
                        self.diags.error_with_edit(
                            "IBX1005",
                            arr.span.start,
                            "Use `Uint32Array` instead of `u32[]` for packed unsigned arrays",
                            "TypedArrays guarantee contiguous 32-bit storage and zero holes on Native and Web.",
                            "Replace `u32[]` with `Uint32Array`.",
                            TextEdit {
                                start: arr.span.start,
                                end: arr.span.end,
                                replacement: "Uint32Array".into(),
                            },
                        );
                        Ty::Error
                    }
                    Ty::Error => Ty::Error,
                    other => {
                        self.diags.error(
                            "IBX1005",
                            arr.span.start,
                            format!("Array of `{}` is not supported in v0.1", other.display(&self.types)),
                            "Use `TypedArray`s for scalars or `ValueArray<T>` for `Value<T>` structs.",
                            "Change to `Float64Array`, `Int32Array`, `Uint8Array`, or `ValueArray<MyStruct>`.",
                        );
                        Ty::Error
                    }
                }
            }
            TSType::TSFunctionType(ft) => {
                if ft.params.rest.is_some() {
                    self.diags.error(
                        "IBX1005",
                        ft.span.start,
                        "Rest parameters in function parameter types are forbidden",
                        "Compile-time monomorphized callbacks require fixed arity.",
                        "Declare explicit fixed parameter types.",
                    );
                }
                let mut params = Vec::with_capacity(ft.params.items.len());
                for p in &ft.params.items {
                    let pq = match &p.type_annotation {
                        Some(ann) => self.resolve_qual_type(&ann.type_annotation),
                        None => {
                            self.diags.error(
                                "IBX1002",
                                p.span.start,
                                "Callback parameter type is missing an explicit annotation",
                                "Function types must declare concrete parameter types.",
                                "Annotate each callback parameter, e.g. `(a: i32, b: i32) => i32`.",
                            );
                            QualTy::plain(Ty::Error)
                        }
                    };
                    params.push(pq);
                }
                let ret = self.resolve_qual_type(&ft.return_type.type_annotation);
                Ty::Fn(self.types.intern_fn_sig_qual(params, ret))
            }
            TSType::TSIndexedAccessType(_) if self.match_const_ns_indexed_access(ty).is_some() => {
                Ty::I32
            }
            other => {
                self.diags.error(
                    "IBX1005",
                    other.span().start,
                    "Unsupported TypeScript type construct in `.ibx.ts`",
                    "Ibex TS v0.1 admits only concrete nominal POD types, flat tagged unions, and typed buffers.",
                    "Replace with a concrete named `Value<T>` type, scalar, or `TypedArray`.",
                );
                Ty::Error
            }
        }
    }

}
