//! Opt-in pure-Rust `icu4x` internationalization engine for `ibex3` (`--features intl`).
//!
//! Zero OS-backend divergence: compiled CLDR data ensures bit-identical deterministic output
//! across Linux, macOS, Windows, iOS, and Android. Uses `FixedCalendarDateTimeFormatter<Gregorian>`
//! and static fieldsets to keep stripped binary footprint lean.
//!
//! @ref LLP 0005.005#2-deterministic-hostenv-complete-date-unicode-p-and-opt-in-icu4x-intl — opt-in pure-Rust icu4x Intl

use fixed_decimal::{Decimal, SignedRoundingMode, UnsignedRoundingMode};
use icu_calendar::{Date, Gregorian};
use icu_datetime::{
    DateTimeFormatterPreferences, FixedCalendarDateTimeFormatter, NoCalendarFormatter, fieldsets,
    options::{Length, TimePrecision, YearStyle},
};
use icu_decimal::{
    DecimalFormatter, DecimalFormatterPreferences,
    options::{DecimalFormatterOptions, GroupingStrategy},
};
use icu_locale::{Locale, LocaleCanonicalizer};
use icu_time::{DateTime, Time};
use std::fmt;
use writeable::Writeable;

thread_local! {
    static LOCALE_CANON: LocaleCanonicalizer = const { LocaleCanonicalizer::new_common() };
}

fn canonicalize_one_tag(raw: &str) -> Result<String, String> {
    if raw.is_empty() || raw.contains('_') {
        return Err(format!("Invalid language tag: {raw}"));
    }
    let mut loc: Locale = raw
        .parse()
        .map_err(|_| format!("Invalid language tag: {raw}"))?;
    LOCALE_CANON.with(|c| c.canonicalize(&mut loc));
    Ok(loc.write_to_string().into_owned())
}

struct IntlStackFmt {
    buf: [u8; 40],
    len: usize,
}

impl core::fmt::Write for IntlStackFmt {
    #[inline]
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        let bytes = s.as_bytes();
        let n = bytes.len().min(self.buf.len() - self.len);
        self.buf[self.len..self.len + n].copy_from_slice(&bytes[..n]);
        self.len += n;
        Ok(())
    }
}

/// Error kind raised by ECMA-402 option resolution (`RangeError` vs `TypeError`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IntlError {
    Range(String),
    Type(String),
}

impl fmt::Display for IntlError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Range(s) | Self::Type(s) => f.write_str(s),
        }
    }
}

/// Canonicalize and deduplicate BCP 47 locale tags per ECMA-402 `Intl.getCanonicalLocales`.
pub fn get_canonical_locales(tags: &[String]) -> Result<Vec<String>, String> {
    let mut out = Vec::with_capacity(tags.len());
    for raw in tags {
        let s = canonicalize_one_tag(raw)?;
        if !out.contains(&s) {
            out.push(s);
        }
    }
    Ok(out)
}

/// Resolve the first valid locale from `requested` or fall back to `default_locale` (then `"en-US"`).
pub fn resolve_locale(requested: &[String], default_locale: &str) -> Result<(Locale, String), String> {
    let mut chosen: Option<String> = None;
    for raw in requested {
        let s = canonicalize_one_tag(raw)?;
        if chosen.is_none() {
            chosen = Some(s);
        }
    }
    let chosen_str = match chosen {
        Some(first) => first,
        None => canonicalize_one_tag(default_locale).unwrap_or_else(|_| "en-US".to_string()),
    };
    let loc: Locale = chosen_str
        .parse()
        .unwrap_or_else(|_| "en-US".parse().expect("valid en-US"));
    Ok((loc, chosen_str))
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Default)]
pub enum NumberStyle {
    #[default]
    Decimal,
    Currency,
    Percent,
}

impl NumberStyle {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Decimal => "decimal",
            Self::Currency => "currency",
            Self::Percent => "percent",
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct NumberFormatOptions {
    pub style: NumberStyle,
    pub currency: Option<String>,
    pub use_grouping: Option<bool>,
    pub minimum_fraction_digits: Option<u8>,
    pub maximum_fraction_digits: Option<u8>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResolvedNumberFormatOptions {
    pub locale: String,
    pub style: NumberStyle,
    pub currency: Option<String>,
    pub use_grouping: bool,
    pub minimum_fraction_digits: u8,
    pub maximum_fraction_digits: u8,
}

pub struct NumberFormatter {
    locale: Locale,
    resolved: ResolvedNumberFormatOptions,
    inner: DecimalFormatter,
}

fn currency_default_digits(code: &str) -> u8 {
    match code {
        "JPY" | "KRW" | "VND" | "CLP" | "ISK" => 0,
        "BHD" | "JOD" | "KWD" | "OMR" | "TND" => 3,
        _ => 2,
    }
}

fn currency_symbol(code: &str) -> Option<&'static str> {
    match code {
        "USD" => Some("$"),
        "EUR" => Some("€"),
        "GBP" => Some("£"),
        "JPY" | "CNY" => Some("¥"),
        "KRW" => Some("₩"),
        "INR" => Some("₹"),
        "CAD" => Some("CA$"),
        "AUD" => Some("A$"),
        _ => None,
    }
}

impl NumberFormatter {
    pub fn try_new(
        requested_locales: &[String],
        default_locale: &str,
        opts: NumberFormatOptions,
    ) -> Result<Self, IntlError> {
        let (locale, locale_str) =
            resolve_locale(requested_locales, default_locale).map_err(IntlError::Range)?;
        let currency = match opts.style {
            NumberStyle::Currency => {
                let raw = opts.currency.as_deref().ok_or_else(|| {
                    IntlError::Type("Currency code is required with currency style.".to_string())
                })?;
                if raw.len() != 3 || !raw.bytes().all(|b| b.is_ascii_alphabetic()) {
                    return Err(IntlError::Range(format!("Invalid currency code: {raw}")));
                }
                Some(raw.to_ascii_uppercase())
            }
            _ => None,
        };

        let (def_min, def_max) = match opts.style {
            NumberStyle::Decimal => (0u8, 3u8),
            NumberStyle::Percent => (0u8, 0u8),
            NumberStyle::Currency => {
                let d = currency_default_digits(currency.as_deref().unwrap_or("USD"));
                (d, d)
            }
        };

        // Clamp default minimumFractionDigits to explicit maximumFractionDigits per ECMA-402
        // SetNumberFormatDigitOptions (e.g. `{ style: "currency", currency: "USD", maximumFractionDigits: 0 }`).
        let (min_frac, max_frac) = match (opts.minimum_fraction_digits, opts.maximum_fraction_digits)
        {
            (Some(min_f), Some(max_f)) => (min_f, max_f),
            (Some(min_f), None) => (min_f, def_max.max(min_f)),
            (None, Some(max_f)) => (def_min.min(max_f), max_f),
            (None, None) => (def_min, def_max),
        };
        if min_frac > 20 || max_frac > 20 || min_frac > max_frac {
            return Err(IntlError::Range(format!(
                "fraction digits out of range: min={min_frac}, max={max_frac}"
            )));
        }

        let use_grouping = opts.use_grouping.unwrap_or(true);
        let mut dec_opts = DecimalFormatterOptions::default();
        dec_opts.grouping_strategy = Some(if use_grouping {
            GroupingStrategy::Auto
        } else {
            GroupingStrategy::Never
        });
        let prefs = DecimalFormatterPreferences::from(&locale);
        let inner = DecimalFormatter::try_new(prefs, dec_opts)
            .or_else(|_| DecimalFormatter::try_new(Default::default(), dec_opts))
            .map_err(|e| IntlError::Range(format!("DecimalFormatter init failed: {e}")))?;

        Ok(Self {
            locale,
            resolved: ResolvedNumberFormatOptions {
                locale: locale_str,
                style: opts.style,
                currency,
                use_grouping,
                minimum_fraction_digits: min_frac,
                maximum_fraction_digits: max_frac,
            },
            inner,
        })
    }

    /// Canonical serialization key for bounded caching & snapshot reconstruction.
    pub fn to_cache_key(&self) -> String {
        let r = &self.resolved;
        format!(
            "{}|{}|{}|{}|{}|{}",
            r.locale,
            r.style.as_str(),
            r.currency.as_deref().unwrap_or(""),
            u8::from(r.use_grouping),
            r.minimum_fraction_digits,
            r.maximum_fraction_digits
        )
    }

    /// Reconstruct a `NumberFormatter` from a canonical cache key.
    pub fn from_cache_key(key: &str) -> Result<Self, IntlError> {
        let mut parts = key.split('|');
        let locale = parts
            .next()
            .ok_or_else(|| IntlError::Range("invalid NumberFormat key".into()))?;
        let style = match parts.next() {
            Some("decimal") => NumberStyle::Decimal,
            Some("currency") => NumberStyle::Currency,
            Some("percent") => NumberStyle::Percent,
            _ => return Err(IntlError::Range("invalid NumberFormat style key".into())),
        };
        let cur = parts
            .next()
            .ok_or_else(|| IntlError::Range("invalid NumberFormat currency key".into()))?;
        let use_grouping = match parts.next() {
            Some("1") => true,
            Some("0") => false,
            _ => return Err(IntlError::Range("invalid NumberFormat grouping key".into())),
        };
        let min_f: u8 = parts
            .next()
            .and_then(|s| s.parse().ok())
            .ok_or_else(|| IntlError::Range("invalid NumberFormat min key".into()))?;
        let max_f: u8 = parts
            .next()
            .and_then(|s| s.parse().ok())
            .ok_or_else(|| IntlError::Range("invalid NumberFormat max key".into()))?;
        Self::try_new(
            &[locale.to_string()],
            locale,
            NumberFormatOptions {
                style,
                currency: if cur.is_empty() {
                    None
                } else {
                    Some(cur.to_string())
                },
                use_grouping: Some(use_grouping),
                minimum_fraction_digits: Some(min_f),
                maximum_fraction_digits: Some(max_f),
            },
        )
    }

    pub fn resolved_options(&self) -> &ResolvedNumberFormatOptions {
        &self.resolved
    }

    pub fn format(&self, value: f64) -> String {
        if value.is_nan() {
            return "NaN".to_string();
        }
        let scaled = match self.resolved.style {
            NumberStyle::Percent => value * 100.0,
            _ => value,
        };
        if !scaled.is_finite() {
            let neg = scaled.is_sign_negative();
            return match self.resolved.style {
                NumberStyle::Percent => {
                    if neg { "-∞%".to_string() } else { "∞%".to_string() }
                }
                _ => {
                    if neg { "-∞".to_string() } else { "∞".to_string() }
                }
            };
        }

        let neg = scaled.is_sign_negative() && scaled != 0.0;
        let abs_val = scaled.abs();
        let max_f = self.resolved.maximum_fraction_digits as i16;
        let min_f = self.resolved.minimum_fraction_digits as i16;

        // Round half-away-from-zero (`halfExpand`) per ECMA-402 §15.5.4 using shortest round-trip
        // decimal digits (avoids Rust `{:.N}` half-to-even divergence).
        let mut dec = if abs_val < 9_007_199_254_740_992.0 && abs_val.fract() == 0.0 {
            Decimal::from(abs_val as u64)
        } else {
            let mut sf = IntlStackFmt { buf: [0u8; 40], len: 0 };
            let _ = core::fmt::write(&mut sf, format_args!("{abs_val:e}"));
            let s = unsafe { core::str::from_utf8_unchecked(&sf.buf[..sf.len]) };
            let mut d = Decimal::try_from_str(s).unwrap_or_else(|_| Decimal::from(0));
            d.round_with_mode(
                -max_f,
                SignedRoundingMode::Unsigned(UnsignedRoundingMode::HalfExpand),
            );
            d.trim_end();
            d
        };
        if min_f > 0 {
            dec.pad_end(-min_f);
        }

        let mut out = String::with_capacity(24);
        if neg {
            out.push('-');
        }
        match self.resolved.style {
            NumberStyle::Decimal => {
                let _ = self.inner.format(&dec).write_to(&mut out);
            }
            NumberStyle::Percent => {
                let _ = self.inner.format(&dec).write_to(&mut out);
                let lang = self.locale.id.language.as_str();
                if matches!(lang, "fr" | "de" | "es" | "ru" | "sv" | "fi") {
                    out.push_str("\u{00A0}%");
                } else {
                    out.push('%');
                }
            }
            NumberStyle::Currency => {
                let code = self.resolved.currency.as_deref().unwrap_or("USD");
                let sym = currency_symbol(code);
                let lang = self.locale.id.language.as_str();
                if matches!(lang, "de" | "fr" | "es" | "it" | "ru" | "sv" | "fi") {
                    let _ = self.inner.format(&dec).write_to(&mut out);
                    out.push('\u{00A0}');
                    out.push_str(sym.unwrap_or(code));
                } else if let Some(s) = sym {
                    out.push_str(s);
                    let _ = self.inner.format(&dec).write_to(&mut out);
                } else {
                    out.push_str(code);
                    out.push('\u{00A0}');
                    let _ = self.inner.format(&dec).write_to(&mut out);
                }
            }
        }
        out
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum StyleLength {
    Full,
    Long,
    Medium,
    Short,
}

impl StyleLength {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Full => "full",
            Self::Long => "long",
            Self::Medium => "medium",
            Self::Short => "short",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "full" => Ok(Self::Full),
            "long" => Ok(Self::Long),
            "medium" => Ok(Self::Medium),
            "short" => Ok(Self::Short),
            _ => Err(format!("Value {s:?} out of range for dateStyle/timeStyle")),
        }
    }

    fn to_icu_length(self) -> Length {
        match self {
            Self::Full | Self::Long => Length::Long,
            Self::Medium => Length::Medium,
            Self::Short => Length::Short,
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct DateTimeFormatOptions {
    pub date_style: Option<StyleLength>,
    pub time_style: Option<StyleLength>,
    pub year: Option<String>,
    pub month: Option<String>,
    pub day: Option<String>,
    pub hour: Option<String>,
    pub minute: Option<String>,
    pub second: Option<String>,
    pub time_zone: Option<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResolvedDateTimeFormatOptions {
    pub locale: String,
    pub calendar: String,
    pub time_zone: String,
    pub tz_offset_minutes: i32,
    pub date_style: Option<StyleLength>,
    pub time_style: Option<StyleLength>,
    pub year: Option<String>,
    pub month: Option<String>,
    pub day: Option<String>,
    pub hour: Option<String>,
    pub minute: Option<String>,
    pub second: Option<String>,
}

/// Resolve a `timeZone` option string or realm-pinned `default_tz_offset_minutes` into
/// `(canonical_tz_name, offset_minutes)`.
pub fn resolve_time_zone(
    time_zone: Option<&str>,
    default_tz_offset_minutes: i32,
) -> Result<(String, i32), String> {
    match time_zone {
        None => {
            if default_tz_offset_minutes == 0 {
                Ok(("UTC".to_string(), 0))
            } else {
                Ok((format_tz_offset(default_tz_offset_minutes), default_tz_offset_minutes))
            }
        }
        Some(raw) => {
            let s = raw.trim();
            if s.eq_ignore_ascii_case("UTC")
                || s.eq_ignore_ascii_case("Etc/UTC")
                || s.eq_ignore_ascii_case("GMT")
                || s.eq_ignore_ascii_case("Etc/GMT")
                || s == "Z"
            {
                return Ok(("UTC".to_string(), 0));
            }
            if let Some(mins) = parse_fixed_tz_offset(s) {
                return Ok((format_tz_offset(mins), mins));
            }
            Err(format!("Invalid or unsupported timeZone: {raw:?}"))
        }
    }
}

fn format_tz_offset(mins: i32) -> String {
    let sign = if mins >= 0 { '+' } else { '-' };
    let abs = mins.unsigned_abs();
    format!("{sign}{:02}:{:02}", abs / 60, abs % 60)
}

fn parse_fixed_tz_offset(s: &str) -> Option<i32> {
    let rest = s
        .strip_prefix("UTC")
        .or_else(|| s.strip_prefix("GMT"))
        .unwrap_or(s);
    let sign = if rest.starts_with('+') {
        1i32
    } else if rest.starts_with('-') {
        -1i32
    } else {
        return None;
    };
    let digits = &rest[1..];
    if !digits.is_ascii() {
        return None;
    }
    let (h, m): (i32, i32) = if let Some((hs, ms)) = digits.split_once(':') {
        if hs.len() != 2
            || ms.len() != 2
            || !hs.bytes().all(|b| b.is_ascii_digit())
            || !ms.bytes().all(|b| b.is_ascii_digit())
        {
            return None;
        }
        (hs.parse().ok()?, ms.parse().ok()?)
    } else if digits.len() == 4 && digits.bytes().all(|b| b.is_ascii_digit()) {
        (digits[0..2].parse().ok()?, digits[2..4].parse().ok()?)
    } else if digits.len() == 2 && digits.bytes().all(|b| b.is_ascii_digit()) {
        (digits.parse().ok()?, 0)
    } else {
        return None;
    };
    if h > 23 || m > 59 {
        return None;
    }
    Some(sign * (h * 60 + m))
}

#[derive(Copy, Clone, Debug)]
enum DtfMode {
    Date {
        len: Length,
        year_style: YearStyle,
        with_weekday: bool,
    },
    Time(TimePrecision),
    DateTime {
        len: Length,
        year_style: YearStyle,
        with_weekday: bool,
        tp: TimePrecision,
    },
    YearMonth {
        len: Length,
        year_style: YearStyle,
    },
    MonthDay(Length),
    YearOnly {
        two_digit: bool,
    },
    MonthOnly(Length),
    DayOnly,
}

fn validate_num_or_2digit(name: &str, v: Option<&str>) -> Result<(), IntlError> {
    if let Some(s) = v
        && !matches!(s, "numeric" | "2-digit")
    {
        return Err(IntlError::Range(format!(
            "Value {s:?} out of range for Intl.DateTimeFormat options property {name}"
        )));
    }
    Ok(())
}

fn validate_month_opt(v: Option<&str>) -> Result<(), IntlError> {
    if let Some(s) = v
        && !matches!(s, "numeric" | "2-digit" | "long" | "short" | "narrow")
    {
        return Err(IntlError::Range(format!(
            "Value {s:?} out of range for Intl.DateTimeFormat options property month"
        )));
    }
    Ok(())
}

enum CompiledDtf {
    Ymde(Box<FixedCalendarDateTimeFormatter<Gregorian, fieldsets::YMDE>>),
    Ymd(Box<FixedCalendarDateTimeFormatter<Gregorian, fieldsets::YMD>>),
    Time(Box<NoCalendarFormatter<fieldsets::T>>),
    Ymdet(Box<FixedCalendarDateTimeFormatter<Gregorian, fieldsets::YMDET>>),
    Ymdt(Box<FixedCalendarDateTimeFormatter<Gregorian, fieldsets::YMDT>>),
    Ym(Box<FixedCalendarDateTimeFormatter<Gregorian, fieldsets::YM>>),
    Md(Box<FixedCalendarDateTimeFormatter<Gregorian, fieldsets::MD>>),
    YearTwoDigit,
    Year(Box<FixedCalendarDateTimeFormatter<Gregorian, fieldsets::Y>>),
    Month(Box<FixedCalendarDateTimeFormatter<Gregorian, fieldsets::M>>),
    Day(Box<FixedCalendarDateTimeFormatter<Gregorian, fieldsets::D>>),
}

impl CompiledDtf {
    fn build(locale: &Locale, mode: DtfMode) -> Result<Self, IntlError> {
        let prefs = DateTimeFormatterPreferences::from(locale);
        macro_rules! mk_cal {
            ($fs:expr, $var:ident) => {{
                let fs = $fs;
                let f = FixedCalendarDateTimeFormatter::<Gregorian, _>::try_new(prefs, fs)
                    .or_else(|_| {
                        FixedCalendarDateTimeFormatter::<Gregorian, _>::try_new(
                            Default::default(),
                            fs,
                        )
                    })
                    .map_err(|e| IntlError::Range(format!("DateTimeFormatter init failed: {e}")))?;
                Ok(Self::$var(Box::new(f)))
            }};
        }
        match mode {
            DtfMode::Date {
                len,
                year_style,
                with_weekday,
            } => {
                if with_weekday {
                    mk_cal!(fieldsets::YMDE::long().with_year_style(YearStyle::Full), Ymde)
                } else {
                    mk_cal!(fieldsets::YMD::for_length(len).with_year_style(year_style), Ymd)
                }
            }
            DtfMode::Time(tp) => {
                let fs = fieldsets::T::for_length(Length::Short).with_time_precision(tp);
                let f = NoCalendarFormatter::try_new(prefs, fs)
                    .or_else(|_| NoCalendarFormatter::try_new(Default::default(), fs))
                    .map_err(|e| IntlError::Range(format!("TimeFormatter init failed: {e}")))?;
                Ok(Self::Time(Box::new(f)))
            }
            DtfMode::DateTime {
                len,
                year_style,
                with_weekday,
                tp,
            } => {
                if with_weekday {
                    mk_cal!(
                        fieldsets::YMDE::long().with_year_style(YearStyle::Full).with_time(tp),
                        Ymdet
                    )
                } else {
                    mk_cal!(
                        fieldsets::YMD::for_length(len).with_year_style(year_style).with_time(tp),
                        Ymdt
                    )
                }
            }
            DtfMode::YearMonth { len, year_style } => {
                mk_cal!(fieldsets::YM::for_length(len).with_year_style(year_style), Ym)
            }
            DtfMode::MonthDay(len) => mk_cal!(fieldsets::MD::for_length(len), Md),
            DtfMode::YearOnly { two_digit: true } => Ok(Self::YearTwoDigit),
            DtfMode::YearOnly { two_digit: false } => {
                mk_cal!(fieldsets::Y::short().with_year_style(YearStyle::Full), Year)
            }
            DtfMode::MonthOnly(len) => mk_cal!(fieldsets::M::for_length(len), Month),
            DtfMode::DayOnly => mk_cal!(fieldsets::D::short(), Day),
        }
    }
}

pub struct DateTimeFormatter {
    inner: CompiledDtf,
    resolved: ResolvedDateTimeFormatOptions,
}

impl DateTimeFormatter {
    pub fn try_new(
        requested_locales: &[String],
        default_locale: &str,
        default_tz_offset_minutes: i32,
        opts: DateTimeFormatOptions,
    ) -> Result<Self, IntlError> {
        let (locale, locale_str) =
            resolve_locale(requested_locales, default_locale).map_err(IntlError::Range)?;
        let (tz_name, tz_offset_minutes) =
            resolve_time_zone(opts.time_zone.as_deref(), default_tz_offset_minutes)
                .map_err(IntlError::Range)?;

        validate_num_or_2digit("year", opts.year.as_deref())?;
        validate_month_opt(opts.month.as_deref())?;
        validate_num_or_2digit("day", opts.day.as_deref())?;
        validate_num_or_2digit("hour", opts.hour.as_deref())?;
        validate_num_or_2digit("minute", opts.minute.as_deref())?;
        validate_num_or_2digit("second", opts.second.as_deref())?;

        let has_styles = opts.date_style.is_some() || opts.time_style.is_some();
        let has_components = opts.year.is_some()
            || opts.month.is_some()
            || opts.day.is_some()
            || opts.hour.is_some()
            || opts.minute.is_some()
            || opts.second.is_some();
        if has_styles && has_components {
            return Err(IntlError::Type(
                "Invalid option: dateStyle/timeStyle cannot be combined with component options"
                    .to_string(),
            ));
        }

        let (mode, year, month, day, hour, minute, second) = if has_styles {
            let m = match (opts.date_style, opts.time_style) {
                (Some(ds), None) => DtfMode::Date {
                    len: ds.to_icu_length(),
                    year_style: if ds == StyleLength::Short {
                        YearStyle::Auto
                    } else {
                        YearStyle::Full
                    },
                    with_weekday: ds == StyleLength::Full,
                },
                (None, Some(ts)) => {
                    let tp = match ts {
                        StyleLength::Short => TimePrecision::Minute,
                        StyleLength::Medium | StyleLength::Long | StyleLength::Full => {
                            TimePrecision::Second
                        }
                    };
                    DtfMode::Time(tp)
                }
                (Some(ds), Some(ts)) => {
                    let tp = match ts {
                        StyleLength::Short => TimePrecision::Minute,
                        StyleLength::Medium | StyleLength::Long | StyleLength::Full => {
                            TimePrecision::Second
                        }
                    };
                    DtfMode::DateTime {
                        len: ds.to_icu_length(),
                        year_style: if ds == StyleLength::Short {
                            YearStyle::Auto
                        } else {
                            YearStyle::Full
                        },
                        with_weekday: ds == StyleLength::Full,
                        tp,
                    }
                }
                (None, None) => unreachable!(),
            };
            (m, None, None, None, None, None, None)
        } else if has_components {
            let has_date = opts.year.is_some() || opts.month.is_some() || opts.day.is_some();
            let has_time = opts.hour.is_some() || opts.minute.is_some() || opts.second.is_some();
            let date_len = match opts.month.as_deref() {
                Some("long") => Length::Long,
                Some("short") => Length::Medium,
                _ => Length::Short,
            };
            let year_style = if opts.year.as_deref() == Some("2-digit") {
                YearStyle::Auto
            } else {
                YearStyle::Full
            };
            let tp = if opts.second.is_some() {
                TimePrecision::Second
            } else if opts.minute.is_some() {
                TimePrecision::Minute
            } else {
                TimePrecision::Hour
            };
            let m = match (has_date, has_time) {
                (true, true) => DtfMode::DateTime {
                    len: date_len,
                    year_style,
                    with_weekday: false,
                    tp,
                },
                (false, true) => DtfMode::Time(tp),
                (true, false) => match (opts.year.is_some(), opts.month.is_some(), opts.day.is_some()) {
                    (true, true, true) => DtfMode::Date {
                        len: date_len,
                        year_style,
                        with_weekday: false,
                    },
                    (true, true, false) => DtfMode::YearMonth {
                        len: date_len,
                        year_style,
                    },
                    (false, true, true) => DtfMode::MonthDay(date_len),
                    (true, false, false) => DtfMode::YearOnly {
                        two_digit: opts.year.as_deref() == Some("2-digit"),
                    },
                    (false, true, false) => DtfMode::MonthOnly(date_len),
                    (false, false, true) => DtfMode::DayOnly,
                    _ => DtfMode::Date {
                        len: date_len,
                        year_style,
                        with_weekday: false,
                    },
                },
                (false, false) => unreachable!(),
            };
            (
                m,
                opts.year,
                opts.month,
                opts.day,
                opts.hour,
                opts.minute,
                opts.second,
            )
        } else {
            // Default ECMA-402 DateTimeFormat: numeric 4-digit year, month, day (e.g. "1/15/2025")
            (
                DtfMode::Date {
                    len: Length::Short,
                    year_style: YearStyle::Full,
                    with_weekday: false,
                },
                Some("numeric".to_string()),
                Some("numeric".to_string()),
                Some("numeric".to_string()),
                None,
                None,
                None,
            )
        };

        let inner = CompiledDtf::build(&locale, mode)?;
        Ok(Self {
            inner,
            resolved: ResolvedDateTimeFormatOptions {
                locale: locale_str,
                calendar: "gregory".to_string(),
                time_zone: tz_name,
                tz_offset_minutes,
                date_style: opts.date_style,
                time_style: opts.time_style,
                year,
                month,
                day,
                hour,
                minute,
                second,
            },
        })
    }

    /// Canonical serialization key for bounded caching & snapshot reconstruction.
    pub fn to_cache_key(&self) -> String {
        let r = &self.resolved;
        format!(
            "{}|{}|{}|{}|{}|{}|{}|{}|{}|{}",
            r.locale,
            r.time_zone,
            r.date_style.map(StyleLength::as_str).unwrap_or(""),
            r.time_style.map(StyleLength::as_str).unwrap_or(""),
            r.year.as_deref().unwrap_or(""),
            r.month.as_deref().unwrap_or(""),
            r.day.as_deref().unwrap_or(""),
            r.hour.as_deref().unwrap_or(""),
            r.minute.as_deref().unwrap_or(""),
            r.second.as_deref().unwrap_or(""),
        )
    }

    /// Reconstruct a `DateTimeFormatter` from a canonical cache key.
    pub fn from_cache_key(key: &str) -> Result<Self, IntlError> {
        let parts: Vec<&str> = key.split('|').collect();
        if parts.len() != 10 {
            return Err(IntlError::Range("invalid DateTimeFormat key".into()));
        }
        let opt_s = |s: &str| if s.is_empty() { None } else { Some(s.to_string()) };
        let date_style = if parts[2].is_empty() {
            None
        } else {
            Some(StyleLength::parse(parts[2]).map_err(IntlError::Range)?)
        };
        let time_style = if parts[3].is_empty() {
            None
        } else {
            Some(StyleLength::parse(parts[3]).map_err(IntlError::Range)?)
        };
        Self::try_new(
            &[parts[0].to_string()],
            parts[0],
            0,
            DateTimeFormatOptions {
                date_style,
                time_style,
                year: opt_s(parts[4]),
                month: opt_s(parts[5]),
                day: opt_s(parts[6]),
                hour: opt_s(parts[7]),
                minute: opt_s(parts[8]),
                second: opt_s(parts[9]),
                time_zone: opt_s(parts[1]),
            },
        )
    }

    pub fn resolved_options(&self) -> &ResolvedDateTimeFormatOptions {
        &self.resolved
    }

    /// Format a UTC epoch millisecond timestamp deterministically using the configured
    /// locale and pinned `tz_offset_minutes`.
    pub fn format(&self, utc_ms: f64) -> Result<String, String> {
        if !utc_ms.is_finite() || utc_ms.abs() > 8.64e15 {
            return Err("Invalid time value".to_string());
        }
        let local_ms = (utc_ms.trunc() as i64) + (self.resolved.tz_offset_minutes as i64) * 60_000;
        let (year, month, day, hour, minute, second, ns) = split_epoch_ms(local_ms);
        if matches!(self.inner, CompiledDtf::YearTwoDigit) {
            return Ok(format!("{:02}", year.rem_euclid(100)));
        }
        let mut out = String::with_capacity(32);
        match &self.inner {
            CompiledDtf::Ymde(f) => {
                let date = Date::try_new_gregorian(year, month, day)
                    .map_err(|e| format!("Invalid Gregorian date: {e}"))?;
                let _ = f.format(&date).write_to(&mut out);
            }
            CompiledDtf::Ymd(f) => {
                let date = Date::try_new_gregorian(year, month, day)
                    .map_err(|e| format!("Invalid Gregorian date: {e}"))?;
                let _ = f.format(&date).write_to(&mut out);
            }
            CompiledDtf::Time(f) => {
                let time = Time::try_new(hour, minute, second, ns)
                    .map_err(|e| format!("Invalid time: {e}"))?;
                let _ = f.format(&time).write_to(&mut out);
            }
            CompiledDtf::Ymdet(f) => {
                let date = Date::try_new_gregorian(year, month, day)
                    .map_err(|e| format!("Invalid Gregorian date: {e}"))?;
                let time = Time::try_new(hour, minute, second, ns)
                    .map_err(|e| format!("Invalid time: {e}"))?;
                let _ = f.format(&DateTime { date, time }).write_to(&mut out);
            }
            CompiledDtf::Ymdt(f) => {
                let date = Date::try_new_gregorian(year, month, day)
                    .map_err(|e| format!("Invalid Gregorian date: {e}"))?;
                let time = Time::try_new(hour, minute, second, ns)
                    .map_err(|e| format!("Invalid time: {e}"))?;
                let _ = f.format(&DateTime { date, time }).write_to(&mut out);
            }
            CompiledDtf::Ym(f) => {
                let date = Date::try_new_gregorian(year, month, day)
                    .map_err(|e| format!("Invalid Gregorian date: {e}"))?;
                let _ = f.format(&date).write_to(&mut out);
            }
            CompiledDtf::Md(f) => {
                let date = Date::try_new_gregorian(year, month, day)
                    .map_err(|e| format!("Invalid Gregorian date: {e}"))?;
                let _ = f.format(&date).write_to(&mut out);
            }
            CompiledDtf::Year(f) => {
                let date = Date::try_new_gregorian(year, month, day)
                    .map_err(|e| format!("Invalid Gregorian date: {e}"))?;
                let _ = f.format(&date).write_to(&mut out);
            }
            CompiledDtf::Month(f) => {
                let date = Date::try_new_gregorian(year, month, day)
                    .map_err(|e| format!("Invalid Gregorian date: {e}"))?;
                let _ = f.format(&date).write_to(&mut out);
            }
            CompiledDtf::Day(f) => {
                let date = Date::try_new_gregorian(year, month, day)
                    .map_err(|e| format!("Invalid Gregorian date: {e}"))?;
                let _ = f.format(&date).write_to(&mut out);
            }
            CompiledDtf::YearTwoDigit => unreachable!(),
        }
        Ok(out)
    }
}

fn split_epoch_ms(ms: i64) -> (i32, u8, u8, u8, u8, u8, u32) {
    let days = ms.div_euclid(86_400_000);
    let rem = ms.rem_euclid(86_400_000);
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = (z - era * 146_097) as u64;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let y = (yoe as i64) + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = (doy - (153 * mp + 2) / 5 + 1) as u8;
    let month = (if mp < 10 { mp + 3 } else { mp - 9 }) as u8;
    let year = (y + if month <= 2 { 1 } else { 0 }) as i32;
    let hour = (rem / 3_600_000) as u8;
    let minute = ((rem % 3_600_000) / 60_000) as u8;
    let second = ((rem % 60_000) / 1_000) as u8;
    let ns = ((rem % 1_000) * 1_000_000) as u32;
    (year, month, day, hour, minute, second, ns)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_locales_and_error_handling() {
        let res = get_canonical_locales(&[
            "EN-us".into(),
            "zh-hans-cn".into(),
            "en-US".into(),
            "de-de".into(),
        ])
        .unwrap();
        assert_eq!(res, vec!["en-US", "zh-Hans-CN", "de-DE"]);
        assert!(get_canonical_locales(&["en_US".into()]).is_err());
        assert!(get_canonical_locales(&["".into()]).is_err());
    }

    #[test]
    fn number_format_pinned_cldr_goldens() {
        // Decimal with grouping
        let nf_us = NumberFormatter::try_new(&["en-US".into()], "en-US", NumberFormatOptions::default()).unwrap();
        assert_eq!(nf_us.format(1_234_567.89), "1,234,567.89");
        assert_eq!(nf_us.format(-0.5), "-0.5");

        let nf_de = NumberFormatter::try_new(&["de-DE".into()], "en-US", NumberFormatOptions::default()).unwrap();
        assert_eq!(nf_de.format(1_234_567.89), "1.234.567,89");

        // useGrouping: false + fixed fraction digits
        let nf_plain = NumberFormatter::try_new(
            &["en-US".into()],
            "en-US",
            NumberFormatOptions {
                use_grouping: Some(false),
                minimum_fraction_digits: Some(2),
                maximum_fraction_digits: Some(2),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(nf_plain.format(1234.5), "1234.50");

        // Currency
        let nf_usd = NumberFormatter::try_new(
            &["en-US".into()],
            "en-US",
            NumberFormatOptions {
                style: NumberStyle::Currency,
                currency: Some("usd".into()),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(nf_usd.format(19.9), "$19.90");
        assert_eq!(nf_usd.resolved_options().currency.as_deref(), Some("USD"));

        let nf_jpy = NumberFormatter::try_new(
            &["ja-JP".into()],
            "en-US",
            NumberFormatOptions {
                style: NumberStyle::Currency,
                currency: Some("JPY".into()),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(nf_jpy.format(1200.0), "¥1,200");

        // Percent
        let nf_pct = NumberFormatter::try_new(
            &["en-US".into()],
            "en-US",
            NumberFormatOptions {
                style: NumberStyle::Percent,
                minimum_fraction_digits: Some(1),
                maximum_fraction_digits: Some(1),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(nf_pct.format(0.256), "25.6%");
    }

    #[test]
    fn datetime_format_pinned_cldr_goldens_and_deterministic_tz() {
        // 2025-01-15T16:09:35.000Z
        let epoch_ms = 1_736_957_375_000.0;

        let dtf_utc = DateTimeFormatter::try_new(
            &["en-US".into()],
            "en-US",
            0,
            DateTimeFormatOptions {
                date_style: Some(StyleLength::Medium),
                time_style: Some(StyleLength::Medium),
                ..Default::default()
            },
        )
        .unwrap();
        let out_utc = dtf_utc.format(epoch_ms).unwrap();
        assert_eq!(dtf_utc.resolved_options().time_zone, "UTC");
        // Cross-call bit-identity
        assert_eq!(out_utc, dtf_utc.format(epoch_ms).unwrap());
        assert!(out_utc.contains("Jan 15, 2025"), "got: {out_utc}");
        assert!(out_utc.contains("4:09:35"), "got: {out_utc}");

        // Realm-pinned UTC+09:00 (+540 minutes) shifts 16:09:35Z -> next day 01:09:35!
        let dtf_jst = DateTimeFormatter::try_new(
            &["ja-JP".into()],
            "en-US",
            540,
            DateTimeFormatOptions {
                date_style: Some(StyleLength::Short),
                time_style: Some(StyleLength::Short),
                ..Default::default()
            },
        )
        .unwrap();
        let out_jst = dtf_jst.format(epoch_ms).unwrap();
        assert_eq!(dtf_jst.resolved_options().time_zone, "+09:00");
        assert!(out_jst.contains("2025/01/16") || out_jst.contains("2025/1/16"), "got: {out_jst}");
        assert!(out_jst.contains("1:09") || out_jst.contains("01:09"), "got: {out_jst}");

        // Explicit timeZone overrides realm default
        let dtf_override = DateTimeFormatter::try_new(
            &["en-US".into()],
            "en-US",
            540,
            DateTimeFormatOptions {
                date_style: Some(StyleLength::Short),
                time_zone: Some("UTC".into()),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(dtf_override.resolved_options().time_zone, "UTC");
        assert_eq!(dtf_override.format(epoch_ms).unwrap(), "1/15/25");
    }

    #[test]
    fn ecma402_half_expand_clamping_years_full_style_and_utf8_tz() {
        // Non-ASCII timeZone must return RangeError, never panic on UTF-8 boundary
        assert!(matches!(
            DateTimeFormatter::try_new(
                &["en".into()],
                "en-US",
                0,
                DateTimeFormatOptions {
                    time_zone: Some("+1é1".into()),
                    ..Default::default()
                },
            ),
            Err(IntlError::Range(_))
        ));

        // halfExpand rounding (half-away-from-zero)
        let nf0 = NumberFormatter::try_new(
            &["en".into()],
            "en-US",
            NumberFormatOptions {
                maximum_fraction_digits: Some(0),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(nf0.format(2.5), "3");
        assert_eq!(nf0.format(-2.5), "-3");
        let nf2 = NumberFormatter::try_new(
            &["en".into()],
            "en-US",
            NumberFormatOptions {
                maximum_fraction_digits: Some(2),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(nf2.format(1.225), "1.23");
        let usd = NumberFormatter::try_new(
            &["en-US".into()],
            "en-US",
            NumberFormatOptions {
                style: NumberStyle::Currency,
                currency: Some("USD".into()),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(usd.format(0.125), "$0.13");

        // Clamping default minimumFractionDigits when explicit maximumFractionDigits < def_min
        let usd0 = NumberFormatter::try_new(
            &["en-US".into()],
            "en-US",
            NumberFormatOptions {
                style: NumberStyle::Currency,
                currency: Some("USD".into()),
                maximum_fraction_digits: Some(0),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(usd0.resolved_options().minimum_fraction_digits, 0);
        assert_eq!(usd0.resolved_options().maximum_fraction_digits, 0);
        assert_eq!(usd0.format(12.6), "$13");

        // Cache key roundtrip for NumberFormatter
        let usd0_rt = NumberFormatter::from_cache_key(&usd0.to_cache_key()).unwrap();
        assert_eq!(usd0_rt.format(12.6), "$13");

        // DateTimeFormat default & component years & full vs long style & TypeError on mix
        let epoch_ms = 1_736_957_375_000.0; // 2025-01-15T16:09:35Z (Wednesday)
        let dtf_def = DateTimeFormatter::try_new(
            &["en-US".into()],
            "en-US",
            0,
            DateTimeFormatOptions::default(),
        )
        .unwrap();
        assert_eq!(dtf_def.format(epoch_ms).unwrap(), "1/15/2025");

        let dtf_2d = DateTimeFormatter::try_new(
            &["en-US".into()],
            "en-US",
            0,
            DateTimeFormatOptions {
                year: Some("2-digit".into()),
                month: Some("numeric".into()),
                day: Some("numeric".into()),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(dtf_2d.format(epoch_ms).unwrap(), "1/15/25");

        let dtf_y2 = DateTimeFormatter::try_new(
            &["en-US".into()],
            "en-US",
            0,
            DateTimeFormatOptions {
                year: Some("2-digit".into()),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(dtf_y2.format(epoch_ms).unwrap(), "25");

        let dtf_y4 = DateTimeFormatter::try_new(
            &["en-US".into()],
            "en-US",
            0,
            DateTimeFormatOptions {
                year: Some("numeric".into()),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(dtf_y4.format(epoch_ms).unwrap(), "2025");

        let dtf_full = DateTimeFormatter::try_new(
            &["en-US".into()],
            "en-US",
            0,
            DateTimeFormatOptions {
                date_style: Some(StyleLength::Full),
                ..Default::default()
            },
        )
        .unwrap();
        let full_s = dtf_full.format(epoch_ms).unwrap();
        assert_eq!(full_s, "Wednesday, January 15, 2025");

        let dtf_long = DateTimeFormatter::try_new(
            &["en-US".into()],
            "en-US",
            0,
            DateTimeFormatOptions {
                date_style: Some(StyleLength::Long),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(dtf_long.format(epoch_ms).unwrap(), "January 15, 2025");

        // Cache key roundtrip for DateTimeFormatter
        let dtf_full_rt = DateTimeFormatter::from_cache_key(&dtf_full.to_cache_key()).unwrap();
        assert_eq!(dtf_full_rt.format(epoch_ms).unwrap(), full_s);

        // Mixing dateStyle + component options must raise TypeError
        assert!(matches!(
            DateTimeFormatter::try_new(
                &["en-US".into()],
                "en-US",
                0,
                DateTimeFormatOptions {
                    date_style: Some(StyleLength::Short),
                    year: Some("numeric".into()),
                    ..Default::default()
                },
            ),
            Err(IntlError::Type(_))
        ));
    }

    #[test]
    fn wave5_integer_fast_path_and_precompiled_dtf_consistency() {
        let nf = NumberFormatter::try_new(
            &["en-US".into()],
            "en-US",
            NumberFormatOptions {
                minimum_fraction_digits: Some(2),
                maximum_fraction_digits: Some(2),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(nf.format(0.0), "0.00");
        assert_eq!(nf.format(-0.0), "0.00");
        assert_eq!(nf.format(1234567.0), "1,234,567.00");
        assert_eq!(nf.format(-42.0), "-42.00");
        assert_eq!(nf.format(1.005), "1.01");

        let dtf = DateTimeFormatter::try_new(
            &["en-US".into()],
            "en-US",
            0,
            DateTimeFormatOptions {
                date_style: Some(StyleLength::Medium),
                time_style: Some(StyleLength::Short),
                ..Default::default()
            },
        )
        .unwrap();
        let a = dtf.format(1_700_000_000_000.0).unwrap();
        let b = dtf.format(1_700_000_000_000.0).unwrap();
        assert_eq!(a, b);
        assert!(!a.is_empty());
    }
}
