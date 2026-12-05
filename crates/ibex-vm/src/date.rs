//! Complete ES2024 `Date` constructor, UTC/local getters & setters, ISO/UTC/local formatters,
//! `HostEnv`-deterministic clock & time zone offset, and zero-cost ES-262 locale fallbacks.
//!
//! @ref LLP 0005.005#2-deterministic-hostenv-complete-date-unicode-p-and-opt-in-icu4x-intl — complete Date.prototype & HostEnv determinism

use crate::array::array_get;
use crate::builtins::BuiltinId;
use crate::object::{
    alloc_object_with_proto, get_prop_by_atom, put_own_prop_unchecked, value_to_number,
};
use crate::vm::Vm;
use ibex_heap::{CellHeader, CellKind};
use ibex_value::Value;

const MS_PER_SECOND: i64 = 1_000;
const MS_PER_MINUTE: i64 = 60_000;
const MS_PER_HOUR: i64 = 3_600_000;
const MS_PER_DAY: i64 = 86_400_000;
const MAX_TIME_MS: f64 = 8.64e15;

const WEEKDAYS: [&str; 7] = ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"];
const MONTHS: [&str; 12] = [
    "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
];

#[inline]
pub(crate) fn time_clip(t: f64) -> f64 {
    if !t.is_finite() || t.abs() > MAX_TIME_MS {
        f64::NAN
    } else {
        let tr = t.trunc();
        if tr == 0.0 { 0.0 } else { tr }
    }
}

/// Howard Hinnant's exact civil-from-days algorithm (epoch 1970-01-01 = day 0).
#[inline]
pub(crate) fn civil_from_days(days: i64) -> (i32, u8, u8) {
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = (z - era * 146_097) as u64;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let y = (yoe as i64) + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = (doy - (153 * mp + 2) / 5 + 1) as u8;
    let m = (if mp < 10 { mp + 3 } else { mp - 9 }) as u8;
    let year = (y + if m <= 2 { 1 } else { 0 }) as i32;
    (year, m, d)
}

/// Howard Hinnant's exact days-from-civil algorithm (`month` is 1..=12, `day` is 1..=31).
#[inline]
pub(crate) fn days_from_civil(year: i64, month: i64, day: i64) -> i64 {
    let y = year - if month <= 2 { 1 } else { 0 };
    let era = y.div_euclid(400);
    let yoe = (y - era * 400) as u64;
    let mp = (if month > 2 { month - 3 } else { month + 9 }) as u64;
    let doy = (153 * mp + 2) / 5 + (day as u64) - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146_097 + (doe as i64) - 719_468
}

/// ES262 MakeDay(year, month0, date) handling arbitrary overflow/underflow of month & date.
pub(crate) fn make_day(year: f64, month0: f64, date: f64) -> f64 {
    if !year.is_finite() || !month0.is_finite() || !date.is_finite() {
        return f64::NAN;
    }
    let y = year.trunc();
    let m = month0.trunc();
    let dt = date.trunc();
    let ym = y + (m / 12.0).floor();
    if !ym.is_finite() || ym.abs() > 1e8 {
        return f64::NAN;
    }
    let mn = m.rem_euclid(12.0) as i64; // 0..11
    let d0 = days_from_civil(ym as i64, mn + 1, 1);
    (d0 as f64) + (dt - 1.0)
}

/// ES262 MakeTime(hour, min, sec, ms).
pub(crate) fn make_time(hour: f64, min: f64, sec: f64, ms: f64) -> f64 {
    if !hour.is_finite() || !min.is_finite() || !sec.is_finite() || !ms.is_finite() {
        return f64::NAN;
    }
    hour.trunc() * (MS_PER_HOUR as f64)
        + min.trunc() * (MS_PER_MINUTE as f64)
        + sec.trunc() * (MS_PER_SECOND as f64)
        + ms.trunc()
}

/// ES262 MakeDate(day, time).
#[inline]
pub(crate) fn make_date(day: f64, time: f64) -> f64 {
    if !day.is_finite() || !time.is_finite() {
        return f64::NAN;
    }
    day * (MS_PER_DAY as f64) + time
}

#[derive(Copy, Clone, Debug)]
pub(crate) struct DateParts {
    pub year: i32,
    pub month0: u8, // 0..=11
    pub day: u8,    // 1..=31
    pub weekday: u8, // 0=Sun..=6=Sat
    pub hour: u8,
    pub minute: u8,
    pub second: u8,
    pub ms: u16,
}

pub(crate) fn split_ms(ms_i64: i64) -> DateParts {
    let days = ms_i64.div_euclid(MS_PER_DAY);
    let rem = ms_i64.rem_euclid(MS_PER_DAY);
    let (year, month1, day) = civil_from_days(days);
    let weekday = (days + 4).rem_euclid(7) as u8; // 1970-01-01 was Thursday (4)
    let hour = (rem / MS_PER_HOUR) as u8;
    let minute = ((rem % MS_PER_HOUR) / MS_PER_MINUTE) as u8;
    let second = ((rem % MS_PER_MINUTE) / MS_PER_SECOND) as u8;
    let ms = (rem % MS_PER_SECOND) as u16;
    DateParts {
        year,
        month0: month1 - 1,
        day,
        weekday,
        hour,
        minute,
        second,
        ms,
    }
}

#[inline]
fn tz_offset_ms(vm: &Vm) -> f64 {
    (vm.host_env.tz_offset_minutes as i64 * MS_PER_MINUTE) as f64
}

fn read_date_ms(vm: &mut Vm, this: Value) -> Result<f64, Value> {
    if !this.is_object() {
        return Err(vm.make_type_error("this is not a Date object"));
    }
    let a_ms = vm.roots.atoms.intern("\0@date_ms");
    let v = get_prop_by_atom(vm, this, a_ms);
    if !v.is_number() {
        return Err(vm.make_type_error("this is not a Date object"));
    }
    Ok(v.as_f64().unwrap_or(f64::NAN))
}

fn write_date_ms(vm: &mut Vm, this: Value, ms: f64) -> Result<Value, Value> {
    let clipped = time_clip(ms);
    let r = vm.push_root(this);
    let a_ms = vm.roots.atoms.intern("\0@date_ms");
    let ptr = vm.root_at(r).as_ptr().unwrap();
    put_own_prop_unchecked(vm, ptr, a_ms, Value::from_f64(clipped))
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    vm.pop_roots(r);
    Ok(Value::from_f64(clipped))
}

fn format_year_iso(year: i32) -> String {
    if (0..=9999).contains(&year) {
        format!("{year:04}")
    } else if year < 0 {
        format!("-{:06}", -(year as i64))
    } else {
        format!("+{year:06}")
    }
}

pub(crate) fn format_iso_string(ms_f64: f64) -> Option<String> {
    if !ms_f64.is_finite() {
        return None;
    }
    let p = split_ms(ms_f64 as i64);
    Some(format!(
        "{}-{:02}-{:02}T{:02}:{:02}:{:02}.{:03}Z",
        format_year_iso(p.year),
        p.month0 + 1,
        p.day,
        p.hour,
        p.minute,
        p.second,
        p.ms
    ))
}

fn format_utc_string(ms_f64: f64) -> String {
    if !ms_f64.is_finite() {
        return "Invalid Date".to_string();
    }
    let p = split_ms(ms_f64 as i64);
    let y = if p.year < 0 {
        format!("-{:04}", -(p.year as i64))
    } else {
        format!("{:04}", p.year)
    };
    format!(
        "{}, {:02} {} {} {:02}:{:02}:{:02} GMT",
        WEEKDAYS[p.weekday as usize],
        p.day,
        MONTHS[p.month0 as usize],
        y,
        p.hour,
        p.minute,
        p.second
    )
}

fn format_date_string(ms_f64: f64, tz_min: i32) -> String {
    if !ms_f64.is_finite() {
        return "Invalid Date".to_string();
    }
    let local = (ms_f64 as i64) + (tz_min as i64) * MS_PER_MINUTE;
    let p = split_ms(local);
    let y = if p.year < 0 {
        format!("-{:04}", -(p.year as i64))
    } else {
        format!("{:04}", p.year)
    };
    format!(
        "{} {} {:02} {}",
        WEEKDAYS[p.weekday as usize],
        MONTHS[p.month0 as usize],
        p.day,
        y
    )
}

fn format_time_string(ms_f64: f64, tz_min: i32) -> String {
    if !ms_f64.is_finite() {
        return "Invalid Date".to_string();
    }
    let local = (ms_f64 as i64) + (tz_min as i64) * MS_PER_MINUTE;
    let p = split_ms(local);
    let sign = if tz_min >= 0 { '+' } else { '-' };
    let abs_min = tz_min.unsigned_abs();
    let tz_h = abs_min / 60;
    let tz_m = abs_min % 60;
    let tz_label = if tz_min == 0 {
        "Coordinated Universal Time".to_string()
    } else {
        format!("GMT{sign}{tz_h:02}:{tz_m:02}")
    };
    format!(
        "{:02}:{:02}:{:02} GMT{sign}{tz_h:02}{tz_m:02} ({tz_label})",
        p.hour, p.minute, p.second
    )
}

fn format_to_string(ms_f64: f64, tz_min: i32) -> String {
    if !ms_f64.is_finite() {
        return "Invalid Date".to_string();
    }
    format!(
        "{} {}",
        format_date_string(ms_f64, tz_min),
        format_time_string(ms_f64, tz_min)
    )
}

/// Parse ISO 8601 date-time strings (`YYYY`, `YYYY-MM`, `YYYY-MM-DD`, `YYYY-MM-DDTHH:mm:ss.sssZ`,
/// `±HH:mm`, extended `±YYYYYY`) and RFC 2822 / `toUTCString` strings into UTC epoch ms.
pub(crate) fn parse_date_string(raw: &str, tz_min: i32) -> f64 {
    let s = raw.trim();
    if s.is_empty() {
        return f64::NAN;
    }
    if let Some(ms) = parse_iso8601(s, tz_min) {
        return time_clip(ms);
    }
    if let Some(ms) = parse_rfc2822_or_to_string(s, tz_min) {
        return time_clip(ms);
    }
    f64::NAN
}

#[inline]
fn is_valid_civil_date(year: i64, month: i64, day: i64) -> bool {
    if !(-1_000_000..=1_000_000).contains(&year)
        || !(1..=12).contains(&month)
        || !(1..=31).contains(&day)
    {
        return false;
    }
    let d = days_from_civil(year, month, day);
    let (ry, rm, rd) = civil_from_days(d);
    (ry as i64) == year && (rm as i64) == month && (rd as i64) == day
}

fn parse_digits(bytes: &[u8], pos: &mut usize, count: usize) -> Option<i64> {
    if *pos + count > bytes.len() {
        return None;
    }
    let mut v = 0i64;
    for &b in &bytes[*pos..*pos + count] {
        if !b.is_ascii_digit() {
            return None;
        }
        v = v * 10 + (b - b'0') as i64;
    }
    *pos += count;
    Some(v)
}

fn parse_iso8601(s: &str, tz_min: i32) -> Option<f64> {
    let b = s.as_bytes();
    let mut pos = 0usize;
    let year: i64 = if matches!(b.first(), Some(b'+' | b'-')) {
        let neg = b[0] == b'-';
        pos += 1;
        let y = parse_digits(b, &mut pos, 6)?;
        if neg && y == 0 {
            return None; // ES262 forbids -000000
        }
        if neg { -y } else { y }
    } else {
        parse_digits(b, &mut pos, 4)?
    };

    let mut month = 1i64;
    let mut day = 1i64;
    if pos < b.len() && b[pos] == b'-' {
        pos += 1;
        month = parse_digits(b, &mut pos, 2)?;
        if !(1..=12).contains(&month) {
            return None;
        }
        if pos < b.len() && b[pos] == b'-' {
            pos += 1;
            day = parse_digits(b, &mut pos, 2)?;
            if !(1..=31).contains(&day) {
                return None;
            }
        }
    }

    if !is_valid_civil_date(year, month, day) {
        return None;
    }

    if pos == b.len() {
        // Date-only ISO form is ALWAYS UTC per ES262!
        let d = days_from_civil(year, month, day);
        return Some((d as f64) * (MS_PER_DAY as f64));
    }

    if !matches!(b[pos], b'T' | b't' | b' ') {
        return None;
    }
    pos += 1;
    let hour = parse_digits(b, &mut pos, 2)?;
    if pos >= b.len() || b[pos] != b':' {
        return None;
    }
    pos += 1;
    let minute = parse_digits(b, &mut pos, 2)?;
    let mut second = 0i64;
    let mut ms = 0i64;
    if pos < b.len() && b[pos] == b':' {
        pos += 1;
        second = parse_digits(b, &mut pos, 2)?;
        if pos < b.len() && b[pos] == b'.' {
            pos += 1;
            let start = pos;
            while pos < b.len() && b[pos].is_ascii_digit() {
                pos += 1;
            }
            if pos == start {
                return None;
            }
            let frac = &b[start..pos];
            let mut m = 0i64;
            for i in 0..3 {
                let d = if i < frac.len() {
                    (frac[i] - b'0') as i64
                } else {
                    0
                };
                m = m * 10 + d;
            }
            ms = m;
        }
    }
    if !(0..=24).contains(&hour)
        || !(0..=59).contains(&minute)
        || !(0..=59).contains(&second)
        || (hour == 24 && (minute != 0 || second != 0 || ms != 0))
    {
        return None;
    }

    let offset_ms: i64 = if pos == b.len() {
        // Date-time without zone uses local time zone per ES262!
        (tz_min as i64) * MS_PER_MINUTE
    } else if matches!(b[pos], b'Z' | b'z') {
        pos += 1;
        if pos != b.len() {
            return None;
        }
        0
    } else if matches!(b[pos], b'+' | b'-') {
        let sign = if b[pos] == b'+' { 1i64 } else { -1i64 };
        pos += 1;
        let oh = parse_digits(b, &mut pos, 2)?;
        if pos < b.len() && b[pos] == b':' {
            pos += 1;
        }
        let om = parse_digits(b, &mut pos, 2)?;
        if pos != b.len() || oh > 23 || om > 59 {
            return None;
        }
        sign * (oh * 60 + om) * MS_PER_MINUTE
    } else {
        return None;
    };

    let d = days_from_civil(year, month, day);
    let utc = make_date(
        d as f64,
        make_time(hour as f64, minute as f64, second as f64, ms as f64),
    ) - (offset_ms as f64);
    Some(utc)
}

fn month_name_to_num(s: &str) -> Option<i64> {
    let prefix = s.as_bytes().get(..3)?;
    for (idx, &m) in MONTHS.iter().enumerate() {
        if prefix.eq_ignore_ascii_case(m.as_bytes()) {
            return Some((idx + 1) as i64);
        }
    }
    None
}

fn parse_rfc2822_or_to_string(s: &str, tz_min: i32) -> Option<f64> {
    // Supports "Thu, 01 Jan 1970 00:00:00 GMT", "Thu Jan 01 1970 00:00:00 GMT+0000 (...)",
    // and 3-token forms like "Jan 1 2000" / "Dec 25, 1995".
    let cleaned = s.split('(').next()?.trim();
    let tokens: Vec<&str> = cleaned
        .split(|c: char| c.is_ascii_whitespace() || c == ',')
        .filter(|t| !t.is_empty())
        .collect();
    if tokens.len() < 3 {
        return None;
    }
    let mut i = 0;
    if let Some(prefix) = tokens[0].as_bytes().get(..3)
        && WEEKDAYS.iter().any(|w| prefix.eq_ignore_ascii_case(w.as_bytes()))
    {
        i = 1;
    }
    if i + 3 > tokens.len() {
        return None;
    }
    let (day, month, year) = if let Some(m) = month_name_to_num(tokens[i]) {
        // "Jan 01 1970"
        let d: i64 = tokens[i + 1].parse().ok()?;
        let y: i64 = tokens[i + 2].parse().ok()?;
        (d, m, y)
    } else {
        // "01 Jan 1970"
        let m = month_name_to_num(tokens[i + 1])?;
        let d: i64 = tokens[i].parse().ok()?;
        let y: i64 = tokens[i + 2].parse().ok()?;
        (d, m, y)
    };
    if !is_valid_civil_date(year, month, day) {
        return None;
    }
    i += 3;
    let (mut hour, mut min, mut sec) = (0i64, 0i64, 0i64);
    if i < tokens.len() && tokens[i].contains(':') {
        let mut parts = tokens[i].split(':');
        hour = parts.next()?.parse().ok()?;
        min = parts.next()?.parse().ok()?;
        if let Some(sp) = parts.next() {
            sec = sp.parse().ok()?;
        }
        if parts.next().is_some()
            || !(0..=24).contains(&hour)
            || !(0..=59).contains(&min)
            || !(0..=59).contains(&sec)
            || (hour == 24 && (min != 0 || sec != 0))
        {
            return None;
        }
        i += 1;
    }
    let mut offset_ms = (tz_min as i64) * MS_PER_MINUTE;
    if i < tokens.len() {
        let tz = tokens[i];
        if tz.eq_ignore_ascii_case("GMT") || tz.eq_ignore_ascii_case("UTC") || tz == "Z" {
            offset_ms = 0;
        } else if let Some(rest) = tz
            .strip_prefix("GMT")
            .or_else(|| tz.strip_prefix("UTC"))
            .or(Some(tz))
            && (rest.starts_with('+') || rest.starts_with('-'))
        {
            let sign = if rest.starts_with('+') { 1i64 } else { -1i64 };
            let digits: String = rest[1..].chars().filter(|c| c.is_ascii_digit()).collect();
            if digits.len() == 4 {
                let oh: i64 = digits[0..2].parse().ok()?;
                let om: i64 = digits[2..4].parse().ok()?;
                if oh > 23 || om > 59 {
                    return None;
                }
                offset_ms = sign * (oh * 60 + om) * MS_PER_MINUTE;
            } else {
                return None;
            }
        } else {
            return None;
        }
    }
    let d = days_from_civil(year, month, day);
    let utc = make_date(
        d as f64,
        make_time(hour as f64, min as f64, sec as f64, 0.0),
    ) - (offset_ms as f64);
    Some(utc)
}

fn adjust_2digit_year(y: f64) -> f64 {
    if y.is_finite() {
        let yi = y.trunc();
        if (0.0..=99.0).contains(&yi) {
            return 1900.0 + yi;
        }
    }
    y
}

fn eval_date_args(vm: &mut Vm, args: &[Value], utc: bool) -> Result<f64, Value> {
    let mut scope = vm.root_scope();
    let h_args = scope.root_slice(args);
    let len = scope.slice_len(h_args);
    let mut nums = [0.0f64; 7];
    nums[2] = 1.0; // default date = 1
    for (i, slot) in nums.iter_mut().enumerate().take(len.min(7)) {
        let a = scope.slice_get(h_args, i);
        *slot = crate::coerce::to_number(scope.vm(), a)?;
    }
    let y = adjust_2digit_year(nums[0]);
    let raw = make_date(
        make_day(y, nums[1], nums[2]),
        make_time(nums[3], nums[4], nums[5], nums[6]),
    );
    let adjusted = if utc { raw } else { raw - tz_offset_ms(scope.vm_ref()) };
    Ok(time_clip(adjusted))
}

pub(crate) fn construct_date_obj(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let ms = if args.is_empty() {
        vm.host_env.clock.now_ms() as f64
    } else if args.len() == 1 {
        let a0 = args[0];
        let mut scope = vm.root_scope();
        let h_a0 = scope.root(a0);
        if a0.is_object() {
            let a_ms = scope.vm().roots.atoms.intern("\0@date_ms");
            let existing = get_prop_by_atom(scope.vm(), a0, a_ms);
            if existing.is_number() {
                time_clip(existing.as_f64().unwrap_or(f64::NAN))
            } else {
                let v = scope.get(h_a0);
                let prim = crate::coerce::to_primitive(scope.vm(), v, crate::coerce::PrimHint::Default)?;
                if prim.is_string() {
                    let s = crate::coerce::to_string_val(scope.vm(), prim)?;
                    parse_date_string(&s, scope.vm_ref().host_env.tz_offset_minutes)
                } else {
                    time_clip(crate::coerce::to_number(scope.vm(), prim)?)
                }
            }
        } else if a0.is_string() {
            let s = crate::coerce::to_string_val(scope.vm(), a0)?;
            parse_date_string(&s, scope.vm_ref().host_env.tz_offset_minutes)
        } else {
            time_clip(crate::coerce::to_number(scope.vm(), a0)?)
        }
    } else {
        eval_date_args(vm, args, false)?
    };
    let dp = vm.roots.intrinsics.date_proto;
    let obj = alloc_object_with_proto(vm, dp, 2)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let r = vm.push_root(Value::from_object(obj));
    let a_ms = vm.roots.atoms.intern("\0@date_ms");
    put_own_prop_unchecked(vm, vm.root_at(r).as_ptr().unwrap(), a_ms, Value::from_f64(ms))
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let out = vm.root_at(r);
    vm.pop_roots(r);
    Ok(out)
}

fn alloc_string_val(vm: &mut Vm, s: &str) -> Result<Value, Value> {
    let p = vm
        .alloc_str(s)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    Ok(Value::from_string(p))
}

/// Dispatch all `Date.*`, `Date.prototype.*`, and ES-262 locale fallback builtins.
pub(crate) fn dispatch_date_and_locale(
    vm: &mut Vm,
    id: BuiltinId,
    this: Value,
    args: &[Value],
) -> Result<Value, Value> {
    match id {
        BuiltinId::DateCtor => {
            // Calling Date(...) without `new` returns current time string per ES2024 §21.4.2.1.
            let now = vm.host_env.clock.now_ms() as f64;
            let s = format_to_string(now, vm.host_env.tz_offset_minutes);
            alloc_string_val(vm, &s)
        }
        BuiltinId::DateUtc => {
            if args.is_empty() {
                return Ok(Value::NAN);
            }
            Ok(Value::from_f64(eval_date_args(vm, args, true)?))
        }
        BuiltinId::DateParse => {
            let s = crate::coerce::to_string_val(
                vm,
                args.first().copied().unwrap_or(Value::UNDEFINED),
            )?;
            Ok(Value::from_f64(parse_date_string(
                &s,
                vm.host_env.tz_offset_minutes,
            )))
        }
        BuiltinId::DateGetTime => Ok(Value::from_f64(read_date_ms(vm, this)?)),
        BuiltinId::DateGetUtcFullYear
        | BuiltinId::DateGetUtcMonth
        | BuiltinId::DateGetUtcDate
        | BuiltinId::DateGetUtcDay
        | BuiltinId::DateGetUtcHours
        | BuiltinId::DateGetUtcMinutes
        | BuiltinId::DateGetUtcSeconds
        | BuiltinId::DateGetUtcMilliseconds => {
            let ms = read_date_ms(vm, this)?;
            if !ms.is_finite() {
                return Ok(Value::NAN);
            }
            let p = split_ms(ms as i64);
            let n = match id {
                BuiltinId::DateGetUtcFullYear => p.year as f64,
                BuiltinId::DateGetUtcMonth => p.month0 as f64,
                BuiltinId::DateGetUtcDate => p.day as f64,
                BuiltinId::DateGetUtcDay => p.weekday as f64,
                BuiltinId::DateGetUtcHours => p.hour as f64,
                BuiltinId::DateGetUtcMinutes => p.minute as f64,
                BuiltinId::DateGetUtcSeconds => p.second as f64,
                BuiltinId::DateGetUtcMilliseconds => p.ms as f64,
                _ => unreachable!(),
            };
            Ok(Value::from_f64(n))
        }
        BuiltinId::DateGetFullYear
        | BuiltinId::DateGetMonth
        | BuiltinId::DateGetDate
        | BuiltinId::DateGetDay
        | BuiltinId::DateGetHours
        | BuiltinId::DateGetMinutes
        | BuiltinId::DateGetSeconds
        | BuiltinId::DateGetMilliseconds => {
            let ms = read_date_ms(vm, this)?;
            if !ms.is_finite() {
                return Ok(Value::NAN);
            }
            let local = (ms as i64) + (vm.host_env.tz_offset_minutes as i64) * MS_PER_MINUTE;
            let p = split_ms(local);
            let n = match id {
                BuiltinId::DateGetFullYear => p.year as f64,
                BuiltinId::DateGetMonth => p.month0 as f64,
                BuiltinId::DateGetDate => p.day as f64,
                BuiltinId::DateGetDay => p.weekday as f64,
                BuiltinId::DateGetHours => p.hour as f64,
                BuiltinId::DateGetMinutes => p.minute as f64,
                BuiltinId::DateGetSeconds => p.second as f64,
                BuiltinId::DateGetMilliseconds => p.ms as f64,
                _ => unreachable!(),
            };
            Ok(Value::from_f64(n))
        }
        BuiltinId::DateGetTimezoneOffset => {
            let ms = read_date_ms(vm, this)?;
            if !ms.is_finite() {
                return Ok(Value::NAN);
            }
            let off = -(vm.host_env.tz_offset_minutes as f64);
            Ok(Value::from_f64(if off == 0.0 { 0.0 } else { off }))
        }
        BuiltinId::DateSetTime => {
            let _ = read_date_ms(vm, this)?;
            let mut scope = vm.root_scope();
            let h_this = scope.root(this);
            let a0 = args.first().copied().unwrap_or(Value::UNDEFINED);
            let v = crate::coerce::to_number(scope.vm(), a0)?;
            let tv = scope.get(h_this);
            write_date_ms(scope.vm(), tv, v)
        }
        BuiltinId::DateSetUtcMilliseconds
        | BuiltinId::DateSetUtcSeconds
        | BuiltinId::DateSetUtcMinutes
        | BuiltinId::DateSetUtcHours
        | BuiltinId::DateSetUtcDate
        | BuiltinId::DateSetUtcMonth
        | BuiltinId::DateSetUtcFullYear
        | BuiltinId::DateSetMilliseconds
        | BuiltinId::DateSetSeconds
        | BuiltinId::DateSetMinutes
        | BuiltinId::DateSetHours
        | BuiltinId::DateSetDate
        | BuiltinId::DateSetMonth
        | BuiltinId::DateSetFullYear => {
            let is_utc = matches!(
                id,
                BuiltinId::DateSetUtcMilliseconds
                    | BuiltinId::DateSetUtcSeconds
                    | BuiltinId::DateSetUtcMinutes
                    | BuiltinId::DateSetUtcHours
                    | BuiltinId::DateSetUtcDate
                    | BuiltinId::DateSetUtcMonth
                    | BuiltinId::DateSetUtcFullYear
            );
            let is_set_year = matches!(
                id,
                BuiltinId::DateSetUtcFullYear | BuiltinId::DateSetFullYear
            );
            let cur = read_date_ms(vm, this)?;
            if args.is_empty() {
                return write_date_ms(vm, this, f64::NAN);
            }
            // Per ES2024 21.4.4.20–33, coerce arguments via ToNumber BEFORE testing whether `this` is NaN.
            let max_args = match id {
                BuiltinId::DateSetUtcMilliseconds
                | BuiltinId::DateSetMilliseconds
                | BuiltinId::DateSetUtcDate
                | BuiltinId::DateSetDate => 1,
                BuiltinId::DateSetUtcSeconds
                | BuiltinId::DateSetSeconds
                | BuiltinId::DateSetUtcMonth
                | BuiltinId::DateSetMonth => 2,
                BuiltinId::DateSetUtcMinutes
                | BuiltinId::DateSetMinutes
                | BuiltinId::DateSetUtcFullYear
                | BuiltinId::DateSetFullYear => 3,
                BuiltinId::DateSetUtcHours | BuiltinId::DateSetHours => 4,
                _ => 1,
            };
            let take_n = args.len().min(max_args);
            let saved = vm.push_root(this);
            let arg_base = vm.roots.handles.len();
            for &a in &args[..take_n] {
                vm.push_root(a);
            }
            let mut coerced = [f64::NAN; 4];
            for (i, slot) in coerced.iter_mut().enumerate().take(take_n) {
                let n = crate::coerce::to_number(vm, vm.root_at(arg_base + i))
                    .inspect_err(|_| vm.pop_roots(saved))?;
                *slot = n;
            }
            let this_live = vm.root_at(saved);
            vm.pop_roots(saved);
            let base = if cur.is_finite() {
                if is_utc { cur } else { cur + tz_offset_ms(vm) }
            } else if is_set_year {
                0.0
            } else {
                return Ok(Value::NAN);
            };
            let p = split_ms(base as i64);
            let (mut yr, mut mo, mut dt) = (p.year as f64, p.month0 as f64, p.day as f64);
            let (mut hr, mut mi, mut se, mut ms) =
                (p.hour as f64, p.minute as f64, p.second as f64, p.ms as f64);

            match id {
                BuiltinId::DateSetUtcMilliseconds | BuiltinId::DateSetMilliseconds => {
                    ms = coerced[0];
                }
                BuiltinId::DateSetUtcSeconds | BuiltinId::DateSetSeconds => {
                    se = coerced[0];
                    if take_n >= 2 {
                        ms = coerced[1];
                    }
                }
                BuiltinId::DateSetUtcMinutes | BuiltinId::DateSetMinutes => {
                    mi = coerced[0];
                    if take_n >= 2 {
                        se = coerced[1];
                    }
                    if take_n >= 3 {
                        ms = coerced[2];
                    }
                }
                BuiltinId::DateSetUtcHours | BuiltinId::DateSetHours => {
                    hr = coerced[0];
                    if take_n >= 2 {
                        mi = coerced[1];
                    }
                    if take_n >= 3 {
                        se = coerced[2];
                    }
                    if take_n >= 4 {
                        ms = coerced[3];
                    }
                }
                BuiltinId::DateSetUtcDate | BuiltinId::DateSetDate => {
                    dt = coerced[0];
                }
                BuiltinId::DateSetUtcMonth | BuiltinId::DateSetMonth => {
                    mo = coerced[0];
                    if take_n >= 2 {
                        dt = coerced[1];
                    }
                }
                BuiltinId::DateSetUtcFullYear | BuiltinId::DateSetFullYear => {
                    yr = coerced[0];
                    if take_n >= 2 {
                        mo = coerced[1];
                    }
                    if take_n >= 3 {
                        dt = coerced[2];
                    }
                }
                _ => unreachable!(),
            }
            let updated = make_date(make_day(yr, mo, dt), make_time(hr, mi, se, ms));
            let utc_ms = if is_utc {
                updated
            } else {
                updated - tz_offset_ms(vm)
            };
            write_date_ms(vm, this_live, utc_ms)
        }
        BuiltinId::DateToISOString => {
            let ms = read_date_ms(vm, this)?;
            let Some(iso) = format_iso_string(ms) else {
                return Err(vm.make_range_error("Invalid time value"));
            };
            alloc_string_val(vm, &iso)
        }
        BuiltinId::DateToUtcString => {
            let ms = read_date_ms(vm, this)?;
            alloc_string_val(vm, &format_utc_string(ms))
        }
        BuiltinId::DateToDateString => {
            let ms = read_date_ms(vm, this)?;
            alloc_string_val(vm, &format_date_string(ms, vm.host_env.tz_offset_minutes))
        }
        BuiltinId::DateToTimeString => {
            let ms = read_date_ms(vm, this)?;
            alloc_string_val(vm, &format_time_string(ms, vm.host_env.tz_offset_minutes))
        }
        BuiltinId::DateToString => {
            let ms = read_date_ms(vm, this)?;
            alloc_string_val(vm, &format_to_string(ms, vm.host_env.tz_offset_minutes))
        }
        BuiltinId::DateToJson => crate::es2024_wave2::builtin_date_to_json(vm, this),
        BuiltinId::DateToLocaleString
        | BuiltinId::DateToLocaleDateString
        | BuiltinId::DateToLocaleTimeString => {
            let ms = read_date_ms(vm, this)?;
            if !ms.is_finite() {
                return alloc_string_val(vm, "Invalid Date");
            }
            #[cfg(feature = "intl")]
            {
                let mode = match id {
                    BuiltinId::DateToLocaleDateString => crate::intl_bridge::LocaleDateMode::DateOnly,
                    BuiltinId::DateToLocaleTimeString => crate::intl_bridge::LocaleDateMode::TimeOnly,
                    _ => crate::intl_bridge::LocaleDateMode::DateTime,
                };
                crate::intl_bridge::format_date_locale(vm, ms, args, mode)
            }
            #[cfg(not(feature = "intl"))]
            {
                let s = match id {
                    BuiltinId::DateToLocaleDateString => {
                        format_date_string(ms, vm.host_env.tz_offset_minutes)
                    }
                    BuiltinId::DateToLocaleTimeString => {
                        format_time_string(ms, vm.host_env.tz_offset_minutes)
                    }
                    _ => format_to_string(ms, vm.host_env.tz_offset_minutes),
                };
                alloc_string_val(vm, &s)
            }
        }
        BuiltinId::StringLocaleCompare => {
            if this.is_null() || this.is_undefined() {
                return Err(vm.make_type_error("String.prototype.localeCompare called on null or undefined"));
            }
            let a = vm.format_value(this);
            let b = vm.format_value(args.first().copied().unwrap_or(Value::UNDEFINED));
            let cmp = match a.encode_utf16().cmp(b.encode_utf16()) {
                core::cmp::Ordering::Less => -1.0,
                core::cmp::Ordering::Equal => 0.0,
                core::cmp::Ordering::Greater => 1.0,
            };
            Ok(Value::from_f64(cmp))
        }
        BuiltinId::NumberToLocaleString => {
            let n = if this.is_number() {
                this.as_f64().unwrap()
            } else {
                return Err(vm.make_type_error("Number.prototype.toLocaleString requires a Number"));
            };
            #[cfg(feature = "intl")]
            {
                crate::intl_bridge::format_number_locale(vm, n, args)
            }
            #[cfg(not(feature = "intl"))]
            {
                let _ = args;
                let s = vm.format_value(Value::from_f64(n));
                alloc_string_val(vm, &s)
            }
        }
        BuiltinId::ArrayToLocaleString => {
            if this.is_null() || this.is_undefined() {
                return Err(vm.make_type_error("Array.prototype.toLocaleString called on null or undefined"));
            }
            let mut scope = vm.root_scope();
            let h_this = scope.root(this);
            let len_v = {
                let a_len = scope.vm().wk.length;
                let tv = scope.get(h_this);
                get_prop_by_atom(scope.vm(), tv, a_len)
            };
            let len = (value_to_number(scope.vm(), len_v).max(0.0) as usize).min(1_000_000);
            let a_to_loc = scope.vm().roots.atoms.intern("toLocaleString");
            let mut parts = Vec::with_capacity(len.min(64));
            for i in 0..len {
                let tv = scope.get(h_this);
                let elem = read_index(scope.vm(), tv, i);
                if elem.is_null() || elem.is_undefined() {
                    parts.push(String::new());
                    continue;
                }
                let h_el = scope.root(elem);
                let method = get_prop_by_atom(scope.vm(), elem, a_to_loc);
                let s = if method.is_object() {
                    let el_now = scope.get(h_el);
                    let res = scope.vm().call_value(method, el_now, &[])?;
                    scope.vm().format_value(res)
                } else {
                    let el_now = scope.get(h_el);
                    scope.vm().format_value(el_now)
                };
                parts.push(s);
            }
            let joined = parts.join(",");
            alloc_string_val(scope.vm(), &joined)
        }
        _ => Err(vm.make_type_error("unsupported date/locale builtin")),
    }
}

pub(crate) fn read_index(vm: &mut Vm, receiver: Value, idx: usize) -> Value {
    if let Some(ptr) = receiver.as_ptr().filter(|_| receiver.is_object()) {
        let kind = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const CellHeader)).kind() };
        if kind == Some(CellKind::Array) {
            return array_get(vm, ptr, idx);
        }
    }
    let key = idx.to_string();
    let atom = vm.roots.atoms.intern(&key);
    get_prop_by_atom(vm, receiver, atom)
}
