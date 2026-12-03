//! Opt-in pure-Rust `icu4x` internationalization engine for `ibex3` (`--features intl`).
//!
//! Zero OS-backend divergence: compiled CLDR data ensures bit-identical deterministic output
//! across Linux, macOS, Windows, iOS, and Android. Uses `FixedCalendarDateTimeFormatter<Gregorian>`
//! and static fieldsets to keep stripped binary footprint lean.
//!
//! @ref LLP 0005.005#2-deterministic-hostenv-complete-date-unicode-p-and-opt-in-icu4x-intl — opt-in pure-Rust icu4x Intl

use fixed_decimal::Decimal;
use icu_calendar::{Date, Gregorian};
use icu_datetime::{
    DateTimeFormatterPreferences, FixedCalendarDateTimeFormatter, NoCalendarFormatter, fieldsets,
    options::{Length, TimePrecision},
};
use icu_decimal::{
    DecimalFormatter, DecimalFormatterPreferences,
    options::{DecimalFormatterOptions, GroupingStrategy},
};
use icu_locale::{Locale, LocaleCanonicalizer};
use icu_time::{DateTime, Time};
use writeable::Writeable;

/// Canonicalize and deduplicate BCP 47 locale tags per ECMA-402 `Intl.getCanonicalLocales`.
pub fn get_canonical_locales(tags: &[String]) -> Result<Vec<String>, String> {
    let canon = LocaleCanonicalizer::new_common();
    let mut out = Vec::with_capacity(tags.len());
    for raw in tags {
        if raw.is_empty() || raw.contains('_') {
            return Err(format!("Invalid language tag: {raw}"));
        }
        let mut loc: Locale = raw
            .parse()
            .map_err(|_| format!("Invalid language tag: {raw}"))?;
        canon.canonicalize(&mut loc);
        let s = loc.write_to_string().into_owned();
        if !out.contains(&s) {
            out.push(s);
        }
    }
    Ok(out)
}

/// Resolve the first valid locale from `requested` or fall back to `default_locale` (then `"en-US"`).
pub fn resolve_locale(requested: &[String], default_locale: &str) -> Result<(Locale, String), String> {
    let canonical = get_canonical_locales(requested)?;
    let chosen_str = if let Some(first) = canonical.into_iter().next() {
        first
    } else {
        get_canonical_locales(&[default_locale.to_string()])
            .ok()
            .and_then(|v| v.into_iter().next())
            .unwrap_or_else(|| "en-US".to_string())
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
    ) -> Result<Self, String> {
        let (locale, locale_str) = resolve_locale(requested_locales, default_locale)?;
        let currency = match opts.style {
            NumberStyle::Currency => {
                let raw = opts
                    .currency
                    .as_deref()
                    .ok_or_else(|| "Currency code is required with currency style.".to_string())?;
                if raw.len() != 3 || !raw.bytes().all(|b| b.is_ascii_alphabetic()) {
                    return Err(format!("Invalid currency code: {raw}"));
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

        let min_frac = opts.minimum_fraction_digits.unwrap_or(def_min);
        let max_frac = opts
            .maximum_fraction_digits
            .unwrap_or_else(|| def_max.max(min_frac));
        if min_frac > 20 || max_frac > 20 || min_frac > max_frac {
            return Err(format!(
                "fraction digits out of range: min={min_frac}, max={max_frac}"
            ));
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
            .map_err(|e| format!("DecimalFormatter init failed: {e}"))?;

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
        let max_f = self.resolved.maximum_fraction_digits as usize;
        let min_f = self.resolved.minimum_fraction_digits as usize;

        // Round half-away-from-zero at `max_f` decimal digits, then trim trailing zeros down to `min_f`.
        let mut formatted = format!("{abs_val:.prec$}", prec = max_f);
        if max_f > min_f
            && let Some(dot) = formatted.find('.')
        {
            while formatted.len() > dot + 1 + min_f && formatted.ends_with('0') {
                formatted.pop();
            }
            if formatted.ends_with('.') {
                formatted.pop();
            }
        }
        let dec: Decimal = formatted
            .parse()
            .unwrap_or_else(|_| Decimal::from(0));
        let num_str = self.inner.format(&dec).write_to_string().into_owned();
        let sign = if neg { "-" } else { "" };

        match self.resolved.style {
            NumberStyle::Decimal => format!("{sign}{num_str}"),
            NumberStyle::Percent => {
                let lang = self.locale.id.language.as_str();
                if matches!(lang, "fr" | "de" | "es" | "ru" | "sv" | "fi") {
                    format!("{sign}{num_str}\u{00A0}%")
                } else {
                    format!("{sign}{num_str}%")
                }
            }
            NumberStyle::Currency => {
                let code = self.resolved.currency.as_deref().unwrap_or("USD");
                let sym = currency_symbol(code);
                let lang = self.locale.id.language.as_str();
                if matches!(lang, "de" | "fr" | "es" | "it" | "ru" | "sv" | "fi") {
                    match sym {
                        Some(s) => format!("{sign}{num_str}\u{00A0}{s}"),
                        None => format!("{sign}{num_str}\u{00A0}{code}"),
                    }
                } else {
                    match sym {
                        Some(s) => format!("{sign}{s}{num_str}"),
                        None => format!("{sign}{code}\u{00A0}{num_str}"),
                    }
                }
            }
        }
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
    let (h, m): (i32, i32) = if let Some((hs, ms)) = digits.split_once(':') {
        if hs.len() != 2 || ms.len() != 2 {
            return None;
        }
        (hs.parse().ok()?, ms.parse().ok()?)
    } else if digits.len() == 4 {
        (digits[0..2].parse().ok()?, digits[2..4].parse().ok()?)
    } else if digits.len() == 2 {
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
    Date(Length),
    Time(TimePrecision),
    DateTime(Length, TimePrecision),
    YearMonth(Length),
    MonthDay(Length),
    YearOnly,
    MonthOnly(Length),
    DayOnly,
}

pub struct DateTimeFormatter {
    locale: Locale,
    mode: DtfMode,
    resolved: ResolvedDateTimeFormatOptions,
}

impl DateTimeFormatter {
    pub fn try_new(
        requested_locales: &[String],
        default_locale: &str,
        default_tz_offset_minutes: i32,
        opts: DateTimeFormatOptions,
    ) -> Result<Self, String> {
        let (locale, locale_str) = resolve_locale(requested_locales, default_locale)?;
        let (tz_name, tz_offset_minutes) =
            resolve_time_zone(opts.time_zone.as_deref(), default_tz_offset_minutes)?;

        let has_styles = opts.date_style.is_some() || opts.time_style.is_some();
        let has_components = opts.year.is_some()
            || opts.month.is_some()
            || opts.day.is_some()
            || opts.hour.is_some()
            || opts.minute.is_some()
            || opts.second.is_some();
        if has_styles && has_components {
            return Err(
                "Invalid option: dateStyle/timeStyle cannot be combined with component options"
                    .to_string(),
            );
        }

        let (mode, mut year, mut month, mut day, hour, minute, second) = if has_styles {
            let m = match (opts.date_style, opts.time_style) {
                (Some(ds), None) => DtfMode::Date(ds.to_icu_length()),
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
                    DtfMode::DateTime(ds.to_icu_length(), tp)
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
            let tp = if opts.second.is_some() {
                TimePrecision::Second
            } else if opts.minute.is_some() {
                TimePrecision::Minute
            } else {
                TimePrecision::Hour
            };
            let m = match (has_date, has_time) {
                (true, true) => DtfMode::DateTime(date_len, tp),
                (false, true) => DtfMode::Time(tp),
                (true, false) => match (opts.year.is_some(), opts.month.is_some(), opts.day.is_some()) {
                    (true, true, true) => DtfMode::Date(date_len),
                    (true, true, false) => DtfMode::YearMonth(date_len),
                    (false, true, true) => DtfMode::MonthDay(date_len),
                    (true, false, false) => DtfMode::YearOnly,
                    (false, true, false) => DtfMode::MonthOnly(date_len),
                    (false, false, true) => DtfMode::DayOnly,
                    _ => DtfMode::Date(date_len),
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
            // Default ECMA-402 DateTimeFormat: short numeric year/month/day
            (
                DtfMode::Date(Length::Short),
                Some("numeric".to_string()),
                Some("numeric".to_string()),
                Some("numeric".to_string()),
                None,
                None,
                None,
            )
        };

        if !has_styles && !has_components {
            year = Some("numeric".to_string());
            month = Some("numeric".to_string());
            day = Some("numeric".to_string());
        }

        Ok(Self {
            locale,
            mode,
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
        let date = Date::try_new_gregorian(year, month, day)
            .map_err(|e| format!("Invalid Gregorian date: {e}"))?;
        let time = Time::try_new(hour, minute, second, ns)
            .map_err(|e| format!("Invalid time: {e}"))?;
        let dt = DateTime { date, time };
        let prefs = DateTimeFormatterPreferences::from(&self.locale);

        let formatted = match self.mode {
            DtfMode::Date(len) => {
                let fs = fieldsets::YMD::for_length(len);
                let f = FixedCalendarDateTimeFormatter::<Gregorian, _>::try_new(prefs, fs)
                    .or_else(|_| {
                        FixedCalendarDateTimeFormatter::<Gregorian, _>::try_new(
                            Default::default(),
                            fs,
                        )
                    })
                    .map_err(|e| format!("DateTimeFormatter init failed: {e}"))?;
                f.format(&date).write_to_string().into_owned()
            }
            DtfMode::Time(tp) => {
                let fs = fieldsets::T::for_length(Length::Short).with_time_precision(tp);
                let f = NoCalendarFormatter::try_new(prefs, fs)
                    .or_else(|_| NoCalendarFormatter::try_new(Default::default(), fs))
                    .map_err(|e| format!("TimeFormatter init failed: {e}"))?;
                f.format(&time).write_to_string().into_owned()
            }
            DtfMode::DateTime(len, tp) => {
                let fs = fieldsets::YMD::for_length(len).with_time(tp);
                let f = FixedCalendarDateTimeFormatter::<Gregorian, _>::try_new(prefs, fs)
                    .or_else(|_| {
                        FixedCalendarDateTimeFormatter::<Gregorian, _>::try_new(
                            Default::default(),
                            fs,
                        )
                    })
                    .map_err(|e| format!("DateTimeFormatter init failed: {e}"))?;
                f.format(&dt).write_to_string().into_owned()
            }
            DtfMode::YearMonth(len) => {
                let fs = fieldsets::YM::for_length(len);
                let f = FixedCalendarDateTimeFormatter::<Gregorian, _>::try_new(prefs, fs)
                    .or_else(|_| {
                        FixedCalendarDateTimeFormatter::<Gregorian, _>::try_new(
                            Default::default(),
                            fs,
                        )
                    })
                    .map_err(|e| format!("DateTimeFormatter init failed: {e}"))?;
                f.format(&date).write_to_string().into_owned()
            }
            DtfMode::MonthDay(len) => {
                let fs = fieldsets::MD::for_length(len);
                let f = FixedCalendarDateTimeFormatter::<Gregorian, _>::try_new(prefs, fs)
                    .or_else(|_| {
                        FixedCalendarDateTimeFormatter::<Gregorian, _>::try_new(
                            Default::default(),
                            fs,
                        )
                    })
                    .map_err(|e| format!("DateTimeFormatter init failed: {e}"))?;
                f.format(&date).write_to_string().into_owned()
            }
            DtfMode::YearOnly => {
                let fs = fieldsets::Y::short();
                let f = FixedCalendarDateTimeFormatter::<Gregorian, _>::try_new(prefs, fs)
                    .or_else(|_| {
                        FixedCalendarDateTimeFormatter::<Gregorian, _>::try_new(
                            Default::default(),
                            fs,
                        )
                    })
                    .map_err(|e| format!("DateTimeFormatter init failed: {e}"))?;
                f.format(&date).write_to_string().into_owned()
            }
            DtfMode::MonthOnly(len) => {
                let fs = fieldsets::M::for_length(len);
                let f = FixedCalendarDateTimeFormatter::<Gregorian, _>::try_new(prefs, fs)
                    .or_else(|_| {
                        FixedCalendarDateTimeFormatter::<Gregorian, _>::try_new(
                            Default::default(),
                            fs,
                        )
                    })
                    .map_err(|e| format!("DateTimeFormatter init failed: {e}"))?;
                f.format(&date).write_to_string().into_owned()
            }
            DtfMode::DayOnly => {
                let fs = fieldsets::D::short();
                let f = FixedCalendarDateTimeFormatter::<Gregorian, _>::try_new(prefs, fs)
                    .or_else(|_| {
                        FixedCalendarDateTimeFormatter::<Gregorian, _>::try_new(
                            Default::default(),
                            fs,
                        )
                    })
                    .map_err(|e| format!("DateTimeFormatter init failed: {e}"))?;
                f.format(&date).write_to_string().into_owned()
            }
        };
        Ok(formatted)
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
}
