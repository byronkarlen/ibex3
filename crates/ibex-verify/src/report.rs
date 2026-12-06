//! Unified `Finding`, `Severity`, `SourceSpan`, and `VerifyReport` JSON + execution receipts
//! shared across all `LLP 0018` verification checkers and drivers.
//!
//! @ref LLP 0018.000#24-finding-verifyreport-json-ddmin-shrinker--ibex3-verify-cli — Finding & VerifyReport JSON receipts

use crate::scenario::WitnessArtifact;
use crate::verify_rt::JsonValue;
use ibex_vm::inspect_hooks::ResolvedFrame;
use std::collections::BTreeMap;

/// Severity of one verification finding.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Severity {
    Info,
    Warning,
    Error,
}

impl Severity {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Info => "info",
            Self::Warning => "warning",
            Self::Error => "error",
        }
    }
}

/// Source location `file:line:col` attached to a finding.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceSpan {
    pub file: String,
    pub line: u32,
    pub col: u32,
}

impl SourceSpan {
    pub fn from_frame(f: &ResolvedFrame) -> Option<Self> {
        if f.source_file.is_empty() && f.line == 0 {
            return None;
        }
        Some(Self {
            file: f.source_file.clone(),
            line: f.line,
            col: f.col,
        })
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object([
            ("file", JsonValue::String(self.file.clone())),
            ("line", JsonValue::Number(self.line as f64)),
            ("col", JsonValue::Number(self.col as f64)),
        ])
    }
}

/// Single structured finding emitted by any `ibex-verify` checker or driver.
#[derive(Clone, Debug)]
pub struct Finding {
    pub checker: String,
    pub severity: Severity,
    pub code: String,
    pub message: String,
    pub span: Option<SourceSpan>,
    pub stack: Vec<ResolvedFrame>,
    pub witness: Option<WitnessArtifact>,
    pub details: JsonValue,
}

impl Finding {
    pub fn error(
        checker: impl Into<String>,
        code: impl Into<String>,
        message: impl Into<String>,
    ) -> Self {
        Self {
            checker: checker.into(),
            severity: Severity::Error,
            code: code.into(),
            message: message.into(),
            span: None,
            stack: Vec::new(),
            witness: None,
            details: JsonValue::Object(BTreeMap::new()),
        }
    }

    pub fn warning(
        checker: impl Into<String>,
        code: impl Into<String>,
        message: impl Into<String>,
    ) -> Self {
        Self {
            checker: checker.into(),
            severity: Severity::Warning,
            code: code.into(),
            message: message.into(),
            span: None,
            stack: Vec::new(),
            witness: None,
            details: JsonValue::Object(BTreeMap::new()),
        }
    }

    pub fn info(
        checker: impl Into<String>,
        code: impl Into<String>,
        message: impl Into<String>,
    ) -> Self {
        Self {
            checker: checker.into(),
            severity: Severity::Info,
            code: code.into(),
            message: message.into(),
            span: None,
            stack: Vec::new(),
            witness: None,
            details: JsonValue::Object(BTreeMap::new()),
        }
    }

    pub fn with_span(mut self, span: Option<SourceSpan>) -> Self {
        self.span = span;
        self
    }

    pub fn with_stack(mut self, stack: Vec<ResolvedFrame>) -> Self {
        if self.span.is_none() {
            self.span = stack.last().and_then(SourceSpan::from_frame);
        }
        self.stack = stack;
        self
    }

    pub fn with_witness(mut self, witness: Option<WitnessArtifact>) -> Self {
        self.witness = witness;
        self
    }

    pub fn with_details(mut self, details: JsonValue) -> Self {
        self.details = details;
        self
    }

    pub fn to_json(&self) -> JsonValue {
        let mut map = BTreeMap::new();
        map.insert("checker".into(), JsonValue::String(self.checker.clone()));
        map.insert(
            "severity".into(),
            JsonValue::String(self.severity.as_str().into()),
        );
        map.insert("code".into(), JsonValue::String(self.code.clone()));
        map.insert("message".into(), JsonValue::String(self.message.clone()));
        if let Some(ref sp) = self.span {
            map.insert("span".into(), sp.to_json());
        }
        if !self.stack.is_empty() {
            let frames = self
                .stack
                .iter()
                .map(|f| {
                    JsonValue::object([
                        ("fn", JsonValue::String(f.fn_name.clone())),
                        ("file", JsonValue::String(f.source_file.clone())),
                        ("line", JsonValue::Number(f.line as f64)),
                        ("col", JsonValue::Number(f.col as f64)),
                    ])
                })
                .collect();
            map.insert("stack".into(), JsonValue::Array(frames));
        }
        if let Some(ref w) = self.witness {
            map.insert("witness".into(), w.to_json());
        }
        map.insert("details".into(), self.details.clone());
        JsonValue::Object(map)
    }
}

/// Top-level verification report with automatic proof-of-execution receipt (`LLP 0018` C10).
#[derive(Clone, Debug)]
pub struct VerifyReport {
    pub ibex_version: String,
    pub source_sha256: String,
    pub ibc_sha256: String,
    pub seed: u64,
    pub trials_run: u64,
    pub fuel_spent: u64,
    pub journal_digest: String,
    pub passed: bool,
    pub findings: Vec<Finding>,
}

impl VerifyReport {
    pub fn from_findings(
        source_sha256: String,
        ibc_sha256: String,
        seed: u64,
        trials_run: u64,
        fuel_spent: u64,
        journal_digest: String,
        findings: Vec<Finding>,
    ) -> Self {
        let passed = !findings.iter().any(|f| f.severity == Severity::Error);
        Self {
            ibex_version: env!("CARGO_PKG_VERSION").to_owned(),
            source_sha256,
            ibc_sha256,
            seed,
            trials_run,
            fuel_spent,
            journal_digest,
            passed,
            findings,
        }
    }

    pub fn has_errors(&self) -> bool {
        !self.passed
    }

    pub fn to_json(&self) -> JsonValue {
        let mut map = BTreeMap::new();
        map.insert(
            "ibexVersion".into(),
            JsonValue::String(self.ibex_version.clone()),
        );
        map.insert(
            "sourceSha256".into(),
            JsonValue::String(self.source_sha256.clone()),
        );
        map.insert(
            "ibcSha256".into(),
            JsonValue::String(self.ibc_sha256.clone()),
        );
        map.insert("seed".into(), JsonValue::String(self.seed.to_string()));
        map.insert(
            "trialsRun".into(),
            JsonValue::Number(self.trials_run as f64),
        );
        map.insert(
            "fuelSpent".into(),
            JsonValue::Number(self.fuel_spent as f64),
        );
        map.insert(
            "journalDigest".into(),
            JsonValue::String(self.journal_digest.clone()),
        );
        map.insert("passed".into(), JsonValue::Bool(self.passed));
        map.insert(
            "findings".into(),
            JsonValue::Array(self.findings.iter().map(Finding::to_json).collect()),
        );
        JsonValue::Object(map)
    }

    pub fn to_json_string(&self) -> String {
        self.to_json().to_json_string()
    }
}
