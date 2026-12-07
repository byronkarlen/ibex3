use super::*;

#[test]
fn regexp_literals_classes_groups_and_named_captures() {
    let re = compile_regexp(r"^(?<key>[a-z_]+)\s*=\s*(\d+)$", 0).unwrap();
    let m = re.exec_at(RegExpInput::Latin1(b"timeout_ms = 250"), 0).unwrap().unwrap();
    assert_eq!((m.start, m.end), (0, 16));
    assert_eq!(m.captures[1], Some((0, 10)));
    assert_eq!(m.captures[2], Some((13, 16)));
    assert_eq!(re.named_groups, vec![("key".to_string(), 1)]);
}

#[test]
fn regexp_lookahead_lookbehind_backref_and_zero_width_guard() {
    let re_la = compile_regexp(r"\d+(?=px)", 0).unwrap();
    let m = re_la.exec_at(RegExpInput::Latin1(b"10em 42px"), 0).unwrap().unwrap();
    assert_eq!((m.start, m.end), (5, 7));

    let re_lb = compile_regexp(r"(?<=\$)\d+", 0).unwrap();
    let m2 = re_lb.exec_at(RegExpInput::Latin1(b"EUR50 $199"), 0).unwrap().unwrap();
    assert_eq!((m2.start, m2.end), (7, 10));

    let re_br = compile_regexp(r"(\w+)=\1", FLAG_I).unwrap();
    let m3 = re_br.exec_at(RegExpInput::Latin1(b"Foo=foo"), 0).unwrap().unwrap();
    assert_eq!((m3.start, m3.end), (0, 7));

    // Zero-width repetition must terminate cleanly!
    let re_zw = compile_regexp(r"(a*)*b", 0).unwrap();
    let m4 = re_zw.exec_at(RegExpInput::Latin1(b"aaab"), 0).unwrap().unwrap();
    assert_eq!((m4.start, m4.end), (0, 4));
}

#[test]
fn regexp_multiline_sticky_and_utf16() {
    let re_m = compile_regexp(r"^#+\s+(.+)$", FLAG_M).unwrap();
    let m = re_m.exec_at(RegExpInput::Latin1(b"intro\n## Heading\nbody"), 0).unwrap().unwrap();
    assert_eq!(m.captures[1], Some((9, 16)));

    let re_y = compile_regexp(r"[a-z]+", FLAG_Y).unwrap();
    assert!(re_y.exec_at(RegExpInput::Latin1(b"123abc"), 0).unwrap().is_none());
    let my = re_y.exec_at(RegExpInput::Latin1(b"123abc"), 3).unwrap().unwrap();
    assert_eq!((my.start, my.end), (3, 6));

    // UTF-16 code-unit matching (no UTF-8 conversion!)
    let utf16: Vec<u8> = "héllo 世界"
        .encode_utf16()
        .flat_map(|u| u.to_le_bytes())
        .collect();
    let re_u = compile_regexp("世界", 0).unwrap();
    let mu = re_u.exec_at(RegExpInput::Utf16(&utf16), 0).unwrap().unwrap();
    assert_eq!((mu.start, mu.end), (6, 8));
}

#[test]
fn regexp_unicode_code_point_width_and_quantifiers() {
    let to_u16 = |s: &str| -> Vec<u8> {
        s.encode_utf16().flat_map(|u| u.to_le_bytes()).collect()
    };
    let emoji = to_u16("😀");
    let two_emoji = to_u16("😀😀");
    let mixed = to_u16("😀a😀");
    let emoji_x = to_u16("😀x");

    // Unicode Dot consumes one supplementary code point (2 UTF-16 units); non-Unicode consumes 1.
    let re_u_dot = compile_regexp("^.$", FLAG_U).unwrap();
    let m = re_u_dot.exec_at(RegExpInput::Utf16(&emoji), 0).unwrap().unwrap();
    assert_eq!((m.start, m.end), (0, 2));

    let re_dot_u = compile_regexp(".", FLAG_U).unwrap();
    let m2 = re_dot_u.exec_at(RegExpInput::Utf16(&emoji), 0).unwrap().unwrap();
    assert_eq!((m2.start, m2.end), (0, 2));

    let re_bmp_dot = compile_regexp("^.$", 0).unwrap();
    assert!(re_bmp_dot.exec_at(RegExpInput::Utf16(&emoji), 0).unwrap().is_none());
    let re_bmp_any = compile_regexp(".", 0).unwrap();
    let mb = re_bmp_any.exec_at(RegExpInput::Utf16(&emoji), 0).unwrap().unwrap();
    assert_eq!((mb.start, mb.end), (0, 1));

    // Captures + Greedy backtracking MUST NOT split a surrogate pair in Unicode mode!
    let re_cap_bt = compile_regexp("^(.+)(.)$", FLAG_U).unwrap();
    let mc = re_cap_bt.exec_at(RegExpInput::Utf16(&two_emoji), 0).unwrap().unwrap();
    assert_eq!(mc.captures[1], Some((0, 2)));
    assert_eq!(mc.captures[2], Some((2, 4)));
    let mm = re_cap_bt.exec_at(RegExpInput::Utf16(&mixed), 0).unwrap().unwrap();
    assert_eq!(mm.captures[1], Some((0, 3)));
    assert_eq!(mm.captures[2], Some((3, 5)));

    // Quantified bounds count code points in Unicode mode.
    let re_two = compile_regexp("^.{2}$", FLAG_U).unwrap();
    assert!(re_two.exec_at(RegExpInput::Utf16(&emoji), 0).unwrap().is_none());
    assert!(re_two.exec_at(RegExpInput::Utf16(&two_emoji), 0).unwrap().is_some());

    let re_two_plus = compile_regexp("^.{2,}$", FLAG_U).unwrap();
    assert!(re_two_plus.exec_at(RegExpInput::Utf16(&emoji), 0).unwrap().is_none());
    assert!(re_two_plus.exec_at(RegExpInput::Utf16(&two_emoji), 0).unwrap().is_some());

    // Character classes, negated classes, shorthands (\D, \W, \S), and lookbehind.
    let re_cls = compile_regexp("^[^a]$", FLAG_U).unwrap();
    assert_eq!(
        re_cls.exec_at(RegExpInput::Utf16(&emoji), 0).unwrap().map(|x| (x.start, x.end)),
        Some((0, 2))
    );
    let re_cls_bt = compile_regexp("^([^a]+)([^a])$", FLAG_U).unwrap();
    let mcb = re_cls_bt.exec_at(RegExpInput::Utf16(&two_emoji), 0).unwrap().unwrap();
    assert_eq!(mcb.captures[1], Some((0, 2)));
    assert_eq!(mcb.captures[2], Some((2, 4)));

    for pat in [r"^\D$", r"^\W$", r"^\S$"] {
        let r = compile_regexp(pat, FLAG_U).unwrap();
        let hit = r.exec_at(RegExpInput::Utf16(&emoji), 0).unwrap().unwrap();
        assert_eq!((hit.start, hit.end), (0, 2), "pattern {pat}");
    }
    let re_lb = compile_regexp("(?<=^.)x", FLAG_U).unwrap();
    let mlb = re_lb.exec_at(RegExpInput::Utf16(&emoji_x), 0).unwrap().unwrap();
    assert_eq!((mlb.start, mlb.end), (2, 3));

    // Non-Unicode quantified class still counts UTF-16 code units.
    let re_bmp_two = compile_regexp("^[^a]{2}$", 0).unwrap();
    assert!(re_bmp_two.exec_at(RegExpInput::Utf16(&emoji), 0).unwrap().is_some());
}

#[test]
fn regexp_charges_vm_fuel_and_exhausts_small_grant() {
    use crate::regexp_js;
    use crate::vm::{Vm, VmConfig, VmError};
    use ibex_bc::{Emitter, FuncBuild, ModuleBuilder, Opcode};
    use ibex_value::Value;

    // Build bytecode for: re.test("abca") using globals `re` and `s`.
    let mut mb = ModuleBuilder::new();
    let s_main = mb.intern_string("main");
    let s_re = mb.intern_string("re") as u16;
    let s_s = mb.intern_string("s") as u16;
    let s_test = mb.intern_string("test") as u16;
    let mut e = Emitter::new();
    // base=0: r0=callee(re.test), r1=this(re), r2=arg0(s)
    e.emit_u8_u16_u8(Opcode::GetGlobalById, 1, s_re, 0);
    e.emit_u8_u8_u16_u8(Opcode::GetById, 0, 1, s_test, 1);
    e.emit_u8_u16_u8(Opcode::GetGlobalById, 2, s_s, 2);
    e.emit_u8_u8_u8(Opcode::Call, 3, 0, 1);
    e.emit_u8(Opcode::Ret, 3);
    let fid = mb.add_function(FuncBuild {
        name_str: s_main,
        num_regs: 4,
        num_params: 0,
        num_ics: 3,
        num_upvalues: 0,
        flags: 0,
        code: e.finish(),
        handlers: vec![],
    });
    mb.set_entry(fid as u32);
    let bytes = mb.finish();

    // 1. Deliberately small grant (--fuel 1) exhausts cleanly and accounts fuel_spent == 1.
    let mut vm1 = Vm::new(VmConfig {
        fuel_budget: 1,
        ..VmConfig::default()
    })
    .unwrap();
    let re = regexp_js::alloc_regexp(&mut vm1, "^[abc]+$", "").unwrap();
    vm1.set_global("re", re).unwrap();
    let s = Value::from_string(vm1.alloc_str("abca").unwrap());
    vm1.set_global("s", s).unwrap();
    let err = vm1.run_module(bytes.clone()).unwrap_err();
    assert!(matches!(err, VmError::BudgetExceeded));
    assert_eq!(vm1.fuel_spent(), 1);
    assert_eq!(vm1.fuel_remaining(), 0);

    // 2. Generous grant succeeds and records exact deterministic fuel_spent > 0.
    let mut vm2 = Vm::new(VmConfig {
        fuel_budget: 200,
        ..VmConfig::default()
    })
    .unwrap();
    let re = regexp_js::alloc_regexp(&mut vm2, "^[abc]+$", "").unwrap();
    vm2.set_global("re", re).unwrap();
    let s = Value::from_string(vm2.alloc_str("abca").unwrap());
    vm2.set_global("s", s).unwrap();
    let res = vm2.run_module(bytes.clone()).unwrap();
    assert_eq!(res, Value::TRUE);
    let spent = vm2.fuel_spent();
    assert!(spent > 0);
    assert_eq!(vm2.fuel_remaining(), 200 - spent);

    // 3. Bulk string operations (`match`, `replace`, `split`) also charge host fuel and
    // preserve accounting when stopped early on a small grant!
    let mut vm3 = Vm::new(VmConfig {
        fuel_budget: 15,
        ..VmConfig::default()
    })
    .unwrap();
    let re_g = regexp_js::alloc_regexp(&mut vm3, "[a-z]+", "g").unwrap();
    let r_re = vm3.push_root(re_g);
    let long_s = Value::from_string(vm3.alloc_str("aa bb cc dd ee ff gg hh ii jj").unwrap());
    let r_s = vm3.push_root(long_s);
    let s_live = vm3.root_at(r_s);
    let re_live = vm3.root_at(r_re);
    assert!(regexp_js::string_match_regexp(&mut vm3, s_live, re_live).is_err());
    assert_eq!(vm3.fuel_spent(), 15);
    assert_eq!(vm3.fuel_remaining(), 0);
    vm3.pop_roots(r_re);
}

#[test]
fn string_match_all_lazy_iterator_and_unicode_empty() {
    use crate::collections::SYM_ITERATOR;
    use crate::object::get_prop_by_atom;
    use crate::regexp_js;
    use crate::vm::{Vm, VmConfig};
    use ibex_heap::{CellHeader, CellKind};
    use ibex_value::Value;

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let re = regexp_js::alloc_regexp(&mut vm, ".", "g").unwrap();
    let r_re = vm.push_root(re);
    let s = Value::from_string(vm.alloc_str("ab").unwrap());
    let r_s = vm.push_root(s);

    let (sv, rev) = (vm.root_at(r_s), vm.root_at(r_re));
    let it = regexp_js::string_match_all_regexp(&mut vm, sv, rev).unwrap();
    let r_it = vm.push_root(it);
    // Constructing the iterator must NOT scan eagerly (only O(1) setup property reads).
    assert!(vm.fuel_spent() <= 8, "unexpected eager scan fuel: {}", vm.fuel_spent());
    // Must NOT be an Array; must have `.next` function and `[Symbol.iterator]() === it`.
    let hdr = unsafe { *(vm.heap.ptr_to_raw(it.as_ptr().unwrap()) as *const CellHeader) };
    assert_eq!(hdr.kind(), Some(CellKind::Object));
    let a_next = vm.roots.atoms.intern("next");
    let a_val = vm.roots.atoms.intern("value");
    let a_done = vm.roots.atoms.intern("done");
    let a_iter = vm.roots.atoms.intern_symbol(SYM_ITERATOR);
    let it_v = vm.root_at(r_it);
    let next_fn = get_prop_by_atom(&mut vm, it_v, a_next);
    let r_next = vm.push_root(next_fn);
    let it_v = vm.root_at(r_it);
    let sym_fn = get_prop_by_atom(&mut vm, it_v, a_iter);
    let it_v = vm.root_at(r_it);
    let self_it = vm.call_value(sym_fn, it_v, &[]).unwrap();
    assert_eq!(self_it.raw(), vm.root_at(r_it).raw());
    let fuel_before_step1 = vm.fuel_spent();

    // Step 1 -> "a"
    let (nf, it_v) = (vm.root_at(r_next), vm.root_at(r_it));
    let step1 = vm.call_value(nf, it_v, &[]).unwrap();
    let r_st = vm.push_root(step1);
    let st_v = vm.root_at(r_st);
    assert_eq!(get_prop_by_atom(&mut vm, st_v, a_done), Value::FALSE);
    let st_v = vm.root_at(r_st);
    let m1 = get_prop_by_atom(&mut vm, st_v, a_val);
    let m1_0 = crate::object::array_get(&vm, m1.as_ptr().unwrap(), 0);
    assert_eq!(vm.format_value(m1_0), "a");
    let fuel_after_1 = vm.fuel_spent();
    assert!(fuel_after_1 > fuel_before_step1);
    vm.pop_roots(r_st);

    // Step 2 -> "b"
    let (nf, it_v) = (vm.root_at(r_next), vm.root_at(r_it));
    let step2 = vm.call_value(nf, it_v, &[]).unwrap();
    let r_st2 = vm.push_root(step2);
    let st_v = vm.root_at(r_st2);
    assert_eq!(get_prop_by_atom(&mut vm, st_v, a_done), Value::FALSE);
    let st_v = vm.root_at(r_st2);
    let m2 = get_prop_by_atom(&mut vm, st_v, a_val);
    let m2_0 = crate::object::array_get(&vm, m2.as_ptr().unwrap(), 0);
    assert_eq!(vm.format_value(m2_0), "b");
    vm.pop_roots(r_st2);

    // Step 3 -> done = true, value = undefined; Step 4 stays terminal without extra fuel!
    let (nf, it_v) = (vm.root_at(r_next), vm.root_at(r_it));
    let step3 = vm.call_value(nf, it_v, &[]).unwrap();
    assert_eq!(get_prop_by_atom(&mut vm, step3, a_done), Value::TRUE);
    let fuel_at_done = vm.fuel_spent();
    let (nf, it_v) = (vm.root_at(r_next), vm.root_at(r_it));
    let step4 = vm.call_value(nf, it_v, &[]).unwrap();
    assert_eq!(get_prop_by_atom(&mut vm, step4, a_done), Value::TRUE);
    assert_eq!(vm.fuel_spent(), fuel_at_done);
    vm.pop_roots(r_re);

    // Empty Unicode matches on "😀" advance by full surrogate pair -> indices [0, 2].
    let re_u = regexp_js::alloc_regexp(&mut vm, "(?:)", "gu").unwrap();
    let r_reu = vm.push_root(re_u);
    let s_u = Value::from_string(vm.alloc_str("😀").unwrap());
    let r_su = vm.push_root(s_u);
    let (suv, reuv) = (vm.root_at(r_su), vm.root_at(r_reu));
    let it_u = regexp_js::string_match_all_regexp(&mut vm, suv, reuv).unwrap();
    let r_itu = vm.push_root(it_u);
    let itu_v = vm.root_at(r_itu);
    let next_u = get_prop_by_atom(&mut vm, itu_v, a_next);
    let r_nu = vm.push_root(next_u);
    let a_idx = vm.roots.atoms.intern("index");
    let mut indices = Vec::new();
    loop {
        let (nuf, itu_v) = (vm.root_at(r_nu), vm.root_at(r_itu));
        let st = vm.call_value(nuf, itu_v, &[]).unwrap();
        let r_s = vm.push_root(st);
        let sv = vm.root_at(r_s);
        if get_prop_by_atom(&mut vm, sv, a_done) == Value::TRUE {
            vm.pop_roots(r_s);
            break;
        }
        let sv = vm.root_at(r_s);
        let mv = get_prop_by_atom(&mut vm, sv, a_val);
        indices.push(get_prop_by_atom(&mut vm, mv, a_idx).as_f64().unwrap() as usize);
        vm.pop_roots(r_s);
    }
    assert_eq!(indices, vec![0, 2]);
    vm.pop_roots(r_reu);
}

#[test]
fn regexp_astral_unicode_ranges_and_anchored_alt() {
    let emoji_src = r"(?:[0-9#*]\uFE0F?\u20E3|[\u{1F1E6}-\u{1F1FF}]{2}|\p{Extended_Pictographic}\uFE0F?[\u{1F3FB}-\u{1F3FF}]?(?:[\u{E0020}-\u{E007E}]+\u{E007F})?(?:\u200D\p{Extended_Pictographic}\uFE0F?[\u{1F3FB}-\u{1F3FF}]?)*)";
    let re = compile_regexp(emoji_src, FLAG_U | FLAG_Y).expect("emoji regex must compile");
    for sample in ["🇺🇸", "👋🏽", "👩‍💻", "🏴\u{E0067}\u{E0062}\u{E0073}\u{E0063}\u{E0074}\u{E007F}"] {
        let units: Vec<u16> = sample.encode_utf16().collect();
        let raw: Vec<u8> = units.iter().flat_map(|u| u.to_le_bytes()).collect();
        let m = re.exec_at(RegExpInput::Utf16(&raw), 0).unwrap().expect("must match emoji");
        assert_eq!((m.start, m.end), (0, units.len()), "full match for {sample}");
    }
    // Anchored alternation (`^a|^b`) must set `anchored_start` so failed match does not rescan.
    let anchored = compile_regexp(r"^\b_foo|^\*bar", 0).unwrap();
    assert!(anchored.anchored_start, "all-anchored alternation must set anchored_start");
    let unanchored = compile_regexp(r"^foo|bar", 0).unwrap();
    assert!(!unanchored.anchored_start);
}

#[test]
fn regexp_bounded_quantifier_loops_and_optional_prefix_mask() {
    // Large bounded quantifiers (> 1024) compile compactly without unrolling blowup.
    let re_big = compile_regexp(r"a{1500,1800}", 0).expect("large bounded quantifier");
    assert!(re_big.ops.len() < 32, "must use counter loop, not unrolling: {}", re_big.ops.len());
    let big_s = "a".repeat(2000);
    let m = re_big.exec_at(RegExpInput::Latin1(big_s.as_bytes()), 0).unwrap().unwrap();
    assert_eq!((m.start, m.end), (0, 1800));

    let re_lazy = compile_regexp(r"a{1500,1800}?", 0).unwrap();
    let m = re_lazy.exec_at(RegExpInput::Latin1(big_s.as_bytes()), 0).unwrap().unwrap();
    assert_eq!((m.start, m.end), (0, 1500));

    // Capture clearing & backtracking across bounded counter loops.
    let re_cap = compile_regexp(r"(?:(a)|(b)){2}", 0).unwrap();
    let m = re_cap.exec_at(RegExpInput::Latin1(b"ab"), 0).unwrap().unwrap();
    assert_eq!((m.start, m.end), (0, 2));
    assert_eq!(m.captures[1], None);
    assert_eq!(m.captures[2], Some((1, 2)));

    let re_nested = compile_regexp(r"(?:a{1,3}){2,4}c", 0).unwrap();
    let m = re_nested.exec_at(RegExpInput::Latin1(b"aaaaac"), 0).unwrap().unwrap();
    assert_eq!((m.start, m.end), (0, 6));

    // Marked-style `!?\[...]{0,999}` optional prefix must populate `first_ascii_mask`.
    let re_opt = compile_regexp(r"!?\[([a-z]{0,999})\]", 0).unwrap();
    assert!(re_opt.has_first_ascii_mask);
    assert!(re_opt.ops.len() < 48);
    let m = re_opt.exec_at(RegExpInput::Latin1(b"hello ![world] tail"), 0).unwrap().unwrap();
    assert_eq!((m.start, m.end), (6, 14));
    assert_eq!(m.captures[1], Some((8, 13)));
}
