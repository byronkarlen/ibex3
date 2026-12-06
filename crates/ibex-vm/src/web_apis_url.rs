fn normalize_path(path: &str) -> String {
    let mut segs: Vec<&str> = Vec::new();
    let leading_slash = path.starts_with('/');
    let trailing_slash = path.ends_with('/') || path.ends_with("/.") || path.ends_with("/..");
    for seg in path.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                segs.pop();
            }
            s => segs.push(s),
        }
    }
    let mut out = String::new();
    if leading_slash {
        out.push('/');
    }
    out.push_str(&segs.join("/"));
    if trailing_slash && !out.ends_with('/') {
        out.push('/');
    }
    if out.is_empty() && leading_slash {
        out.push('/');
    }
    out
}

fn parse_url_str(input_raw: &str, base_raw: Option<&str>) -> Result<ParsedUrl, &'static str> {
    let input = input_raw.trim();
    if input.is_empty() && base_raw.is_none() {
        return Err("Invalid URL");
    }

    // Check if input begins with a valid scheme: ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ) ":"
    let scheme_end = input.find(':').filter(|&idx| {
        idx > 0
            && input.as_bytes()[0].is_ascii_alphabetic()
            && input.as_bytes()[1..idx]
                .iter()
                .all(|&b| b.is_ascii_alphanumeric() || matches!(b, b'+' | b'-' | b'.'))
    });

    if let Some(colon) = scheme_end {
        let scheme = input[..colon].to_ascii_lowercase();
        let rest = &input[colon + 1..];
        let (before_hash, hash) = match rest.find('#') {
            Some(i) => (&rest[..i], rest[i..].to_owned()),
            None => (rest, String::new()),
        };
        let (before_query, search) = match before_hash.find('?') {
            Some(i) => {
                let q = &before_hash[i..];
                (
                    &before_hash[..i],
                    if q == "?" {
                        String::new()
                    } else {
                        q.to_owned()
                    },
                )
            }
            None => (before_hash, String::new()),
        };

        if let Some(after_slashes) = before_query.strip_prefix("//") {
            let (authority, path_raw) = match after_slashes.find('/') {
                Some(i) => (&after_slashes[..i], &after_slashes[i..]),
                None => (after_slashes, "/"),
            };
            let (userinfo, hostport) = match authority.rfind('@') {
                Some(i) => (Some(&authority[..i]), &authority[i + 1..]),
                None => (None, authority),
            };
            let (username, password) = match userinfo {
                Some(ui) => match ui.find(':') {
                    Some(i) => (ui[..i].to_owned(), ui[i + 1..].to_owned()),
                    None => (ui.to_owned(), String::new()),
                },
                None => (String::new(), String::new()),
            };
            let (hostname_raw, port_raw) = if hostport.starts_with('[') {
                let close = hostport.find(']').ok_or("Invalid URL")?;
                let h = &hostport[..=close];
                let rem = &hostport[close + 1..];
                if rem.is_empty() {
                    (h, "")
                } else if let Some(p) = rem.strip_prefix(':') {
                    (h, p)
                } else {
                    return Err("Invalid URL");
                }
            } else if let Some(i) = hostport.rfind(':') {
                (&hostport[..i], &hostport[i + 1..])
            } else {
                (hostport, "")
            };
            if ParsedUrl::is_special_scheme(&scheme) && scheme != "file" && hostname_raw.is_empty()
            {
                return Err("Invalid URL");
            }
            if hostname_raw
                .bytes()
                .any(|b| b <= 0x20 || matches!(b, b'?' | b'#' | b'\\' | b'/' | b'@'))
            {
                return Err("Invalid URL");
            }
            let port = if port_raw.is_empty() {
                String::new()
            } else {
                let pnum: u16 = port_raw.parse().map_err(|_| "Invalid URL")?;
                let pstr = pnum.to_string();
                if ParsedUrl::default_port(&scheme) == Some(pstr.as_str()) {
                    String::new()
                } else {
                    pstr
                }
            };
            let pathname = if ParsedUrl::is_special_scheme(&scheme) {
                normalize_path(path_raw)
            } else {
                path_raw.to_owned()
            };
            return Ok(ParsedUrl {
                protocol: format!("{scheme}:"),
                username,
                password,
                hostname: hostname_raw.to_ascii_lowercase(),
                port,
                pathname,
                search,
                hash,
            });
        } else if ParsedUrl::is_special_scheme(&scheme) && scheme != "file" {
            return Err("Invalid URL");
        } else {
            return Ok(ParsedUrl {
                protocol: format!("{scheme}:"),
                username: String::new(),
                password: String::new(),
                hostname: String::new(),
                port: String::new(),
                pathname: before_query.to_owned(),
                search,
                hash,
            });
        }
    }

    // Relative URL: resolve against base
    let base = parse_url_str(base_raw.ok_or("Invalid URL")?, None)?;
    if input.is_empty() {
        return Ok(base);
    }
    if let Some(after_slashes) = input.strip_prefix("//") {
        return parse_url_str(&format!("{}//{after_slashes}", base.protocol), None);
    }
    if input.starts_with('#') {
        return Ok(ParsedUrl {
            hash: input.to_owned(),
            ..base
        });
    }
    if input.starts_with('?') {
        let (q, h) = match input.find('#') {
            Some(i) => (&input[..i], input[i..].to_owned()),
            None => (input, String::new()),
        };
        return Ok(ParsedUrl {
            search: if q == "?" {
                String::new()
            } else {
                q.to_owned()
            },
            hash: h,
            ..base
        });
    }
    let (before_hash, hash) = match input.find('#') {
        Some(i) => (&input[..i], input[i..].to_owned()),
        None => (input, String::new()),
    };
    let (path_part, search) = match before_hash.find('?') {
        Some(i) => {
            let q = &before_hash[i..];
            (
                &before_hash[..i],
                if q == "?" {
                    String::new()
                } else {
                    q.to_owned()
                },
            )
        }
        None => (before_hash, String::new()),
    };
    let merged_path = if path_part.starts_with('/') {
        normalize_path(path_part)
    } else {
        let dir = match base.pathname.rfind('/') {
            Some(i) => &base.pathname[..=i],
            None => "/",
        };
        normalize_path(&format!("{dir}{path_part}"))
    };
    Ok(ParsedUrl {
        pathname: merged_path,
        search,
        hash,
        ..base
    })
}

fn url_ctor(vm: &mut Vm, argc: usize, r_a0: usize, r_a1: usize) -> Result<Value, Value> {
    if argc == 0 {
        return Err(vm.make_type_error("Invalid URL"));
    }
    let input = to_string_val(vm, vm.root_at(r_a0))?;
    let a1 = vm.root_at(r_a1);
    let base = if a1.is_undefined() {
        None
    } else {
        Some(to_string_val(vm, a1)?)
    };
    let total_len = input
        .len()
        .saturating_add(base.as_deref().map_or(0, str::len));
    charge_bytes_fuel(vm, total_len)?;
    if total_len > vm.heap.max_heap_bytes / 4 {
        return Err(heap_full(vm));
    }
    let parsed = parse_url_str(&input, base.as_deref())
        .map_err(|_| vm.make_type_error(&format!("Invalid URL: {input}")))?;

    let proto = installed_proto(vm, PROTO_URL)?;
    let obj = alloc_object_with_proto(vm, proto, 14).map_err(|_| oom(vm))?;
    let r_obj = vm.push_root(Value::from_object(obj));

    let href = parsed.href();
    let origin = parsed.origin();
    let host = parsed.host();

    for (name, val) in [
        ("href", href.as_str()),
        ("origin", origin.as_str()),
        ("protocol", parsed.protocol.as_str()),
        ("username", parsed.username.as_str()),
        ("password", parsed.password.as_str()),
        ("host", host.as_str()),
        ("hostname", parsed.hostname.as_str()),
        ("port", parsed.port.as_str()),
        ("pathname", parsed.pathname.as_str()),
        ("search", parsed.search.as_str()),
        ("hash", parsed.hash.as_str()),
    ] {
        let s = vm.alloc_str(val).map_err(|_| {
            vm.pop_roots(r_obj);
            oom(vm)
        })?;
        let atom = vm.roots.atoms.intern(name);
        put_own_prop_unchecked(
            vm,
            vm.root_at(r_obj).as_ptr().unwrap(),
            atom,
            Value::from_string(s),
        )
        .map_err(|_| {
            vm.pop_roots(r_obj);
            oom(vm)
        })?;
    }
    let sp_val = alloc_usp_from_query(vm, &parsed.search).inspect_err(|_| vm.pop_roots(r_obj))?;
    let a_sp = vm.roots.atoms.intern("searchParams");
    put_own_prop_unchecked(vm, vm.root_at(r_obj).as_ptr().unwrap(), a_sp, sp_val).map_err(
        |_| {
            vm.pop_roots(r_obj);
            oom(vm)
        },
    )?;

    let out = vm.root_at(r_obj);
    vm.pop_roots(r_obj);
    Ok(out)
}

fn url_to_string(vm: &mut Vm, r_this: usize) -> Result<Value, Value> {
    if !vm.root_at(r_this).is_object() {
        return Err(vm.make_type_error("Illegal invocation"));
    }
    let a_sp = vm.roots.atoms.intern("searchParams");
    let sp_val = get_prop_result(vm, vm.root_at(r_this), a_sp, None)?;
    let qs = if sp_val.is_object() {
        let r_sp = vm.push_root(sp_val);
        let q = if host_record(vm, sp_val, USP_RECORD).is_some() {
            let pairs = read_pairs(vm, r_sp, USP_RECORD).inspect_err(|_| vm.pop_roots(r_sp))?;
            let s = serialize_query_pairs_checked(vm, &pairs).inspect_err(|_| vm.pop_roots(r_sp))?;
            if s.is_empty() {
                String::new()
            } else {
                format!("?{s}")
            }
        } else {
            String::new()
        };
        vm.pop_roots(r_sp);
        q
    } else {
        String::new()
    };
    let a_href = vm.roots.atoms.intern("href");
    let href_val = get_prop_result(vm, vm.root_at(r_this), a_href, None)?;
    let mut href = to_string_val(vm, href_val)?;
    if !qs.is_empty() {
        let a_search = vm.roots.atoms.intern("search");
        let cur_search_v = get_prop_result(vm, vm.root_at(r_this), a_search, None)?;
        let cur_search = to_string_val(vm, cur_search_v)?;
        if cur_search != qs {
            let a_hash = vm.roots.atoms.intern("hash");
            let hash_v = get_prop_result(vm, vm.root_at(r_this), a_hash, None)?;
            let hash = to_string_val(vm, hash_v)?;
            let base = href.split(&['?', '#'][..]).next().unwrap_or(&href);
            href = format!("{base}{qs}{hash}");
        }
    }
    let s = vm.alloc_str(&href).map_err(|_| oom(vm))?;
    Ok(Value::from_string(s))
}

fn url_can_parse(vm: &mut Vm, argc: usize, r_a0: usize, r_a1: usize) -> Result<Value, Value> {
    if argc == 0 {
        return Ok(Value::FALSE);
    }
    let input = to_string_val(vm, vm.root_at(r_a0))?;
    let a1 = vm.root_at(r_a1);
    let base = if a1.is_undefined() {
        None
    } else {
        Some(to_string_val(vm, a1)?)
    };
    let total_len = input
        .len()
        .saturating_add(base.as_deref().map_or(0, str::len));
    charge_bytes_fuel(vm, total_len)?;
    if total_len > vm.heap.max_heap_bytes / 4 {
        return Err(heap_full(vm));
    }
    Ok(Value::from_bool(
        parse_url_str(&input, base.as_deref()).is_ok(),
    ))
}

// ============================================================================
// Headers
// ============================================================================

fn headers_ctor(vm: &mut Vm, r_init: usize) -> Result<Value, Value> {
    let init = vm.root_at(r_init);
    if init.is_object() && host_record(vm, init, HDR_RECORD).is_none() {
        return alloc_paired(vm, PROTO_HEADERS, |vm, r_obj| {
            init_record(vm, r_obj, r_init, HDR_RECORD, "Headers", |k, v| {
                (k.to_ascii_lowercase(), v.trim().to_owned())
            })
        });
    }
    let pairs = if init.is_object() {
        read_pairs(vm, r_init, HDR_RECORD)?
    } else {
        Vec::new()
    };
    alloc_paired(vm, PROTO_HEADERS, |vm, r_obj| {
        write_pairs(vm, r_obj, HDR_RECORD, &pairs)
    })
}

fn headers_append(vm: &mut Vm, r_this: usize, r_a0: usize, r_a1: usize) -> Result<Value, Value> {
    let k = to_string_val(vm, vm.root_at(r_a0))?.to_ascii_lowercase();
    let v = to_string_val(vm, vm.root_at(r_a1))?.trim().to_owned();
    let mut pairs = read_pairs(vm, r_this, HDR_RECORD)?;
    pairs.push((k, v));
    write_pairs(vm, r_this, HDR_RECORD, &pairs)?;
    Ok(Value::UNDEFINED)
}

fn headers_set(vm: &mut Vm, r_this: usize, r_a0: usize, r_a1: usize) -> Result<Value, Value> {
    let k = to_string_val(vm, vm.root_at(r_a0))?.to_ascii_lowercase();
    let v = to_string_val(vm, vm.root_at(r_a1))?.trim().to_owned();
    let mut pairs = read_pairs(vm, r_this, HDR_RECORD)?;
    pairs.retain(|(ek, _)| ek != &k);
    pairs.push((k, v));
    write_pairs(vm, r_this, HDR_RECORD, &pairs)?;
    Ok(Value::UNDEFINED)
}

fn headers_delete(vm: &mut Vm, r_this: usize, r_a0: usize) -> Result<Value, Value> {
    let k = to_string_val(vm, vm.root_at(r_a0))?.to_ascii_lowercase();
    let mut pairs = read_pairs(vm, r_this, HDR_RECORD)?;
    pairs.retain(|(ek, _)| ek != &k);
    write_pairs(vm, r_this, HDR_RECORD, &pairs)?;
    Ok(Value::UNDEFINED)
}

fn headers_get(vm: &mut Vm, r_this: usize, r_a0: usize) -> Result<Value, Value> {
    let k = to_string_val(vm, vm.root_at(r_a0))?.to_ascii_lowercase();
    let pairs = read_pairs(vm, r_this, HDR_RECORD)?;
    let vals: Vec<&str> = pairs
        .iter()
        .filter(|(ek, _)| ek == &k)
        .map(|(_, ev)| ev.as_str())
        .collect();
    if vals.is_empty() {
        return Ok(Value::NULL);
    }
    let joined = vals.join(", ");
    let s = vm.alloc_str(&joined).map_err(|_| oom(vm))?;
    Ok(Value::from_string(s))
}

fn headers_has(vm: &mut Vm, r_this: usize, r_a0: usize) -> Result<Value, Value> {
    let k = to_string_val(vm, vm.root_at(r_a0))?.to_ascii_lowercase();
    let pairs = read_pairs(vm, r_this, HDR_RECORD)?;
    Ok(Value::from_bool(pairs.iter().any(|(ek, _)| ek == &k)))
}

fn headers_get_set_cookie(vm: &mut Vm, r_this: usize) -> Result<Value, Value> {
    let pairs = read_pairs(vm, r_this, HDR_RECORD)?;
    let arr = alloc_array(vm, 2, ElementsKind::PackedValues).map_err(|_| oom(vm))?;
    let r_arr = vm.push_root(Value::from_object(arr));
    for (ek, ev) in pairs {
        if ek == "set-cookie" {
            let s = vm.alloc_str(&ev).map_err(|_| {
                vm.pop_roots(r_arr);
                oom(vm)
            })?;
            array_push(
                vm,
                vm.root_at(r_arr).as_ptr().unwrap(),
                Value::from_string(s),
            )
            .map_err(|_| {
                vm.pop_roots(r_arr);
                oom(vm)
            })?;
        }
    }
    let out = vm.root_at(r_arr);
    vm.pop_roots(r_arr);
    Ok(out)
}
