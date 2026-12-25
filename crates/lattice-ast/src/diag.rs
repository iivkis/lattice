//! Diagnostics: the four-digit error taxonomy of SPEC §15.1, CEGSS rendering,
//! deterministic precedence ordering (§15.1.1) and JSON serialisation (§13).

use crate::span::{SourceMap, Span};
use std::fmt;

/// The complete normative error catalog (§15.1).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum ErrorCode {
    // E1xxx
    Lex,
    Parse,
    Macro,
    Name,
    Cfg,
    Package,
    // E2xxx
    Type,
    NotCopy,
    NotPodCabi,
    Exhaustive,
    NotSend,
    NotSync,
    MutBorrow,
    Derive,
    // E3xxx
    DoubleConsume,
    Borrow,
    Leak,
    SecretLeak,
    Capability,
    LockOrder,
    Concurrency,
    Cleanup,
    // E4xxx
    Contract,
    Proof,
    Assert,
    Bounds,
    Termination,
    Separation,
    Cost,
    CostUnderivable,
    // E5xxx
    RawEscape,
    FfiBoundary,
    HeaderMismatch,
    Shim,
    Backend,
    /// Internal Core → LIR erasure could not preserve a required value.
    Erasure,
    // E6xxx
    ChorLocality,
    ChorKoc,
    ChorShape,
    DiffTarget,
    // E7xxx (POLICY, §8)
    DeadDecl,
    UselessValue,
    Hollow,
    VacuousWrapper,
    ExternInApp,
    Clone,
    SchemaCoupling,
    LossyError,
    PrimitiveObsession,
    UnreachableArm,
    Disconnected,
    TrapSite,
    // E8xxx
    Bundle,
    RuntimeCap,
    LatrTooOld,
    Lock,
    Vendor,
    Fetch,
}

impl ErrorCode {
    /// The complete §15.1 taxonomy in numeric order (58 codes in 3.0.6).
    pub const ALL: &'static [ErrorCode] = &[
        ErrorCode::Lex,
        ErrorCode::Parse,
        ErrorCode::Macro,
        ErrorCode::Name,
        ErrorCode::Cfg,
        ErrorCode::Package,
        ErrorCode::Type,
        ErrorCode::NotCopy,
        ErrorCode::NotPodCabi,
        ErrorCode::Exhaustive,
        ErrorCode::NotSend,
        ErrorCode::NotSync,
        ErrorCode::MutBorrow,
        ErrorCode::Derive,
        ErrorCode::DoubleConsume,
        ErrorCode::Borrow,
        ErrorCode::Leak,
        ErrorCode::SecretLeak,
        ErrorCode::Capability,
        ErrorCode::LockOrder,
        ErrorCode::Concurrency,
        ErrorCode::Cleanup,
        ErrorCode::Contract,
        ErrorCode::Proof,
        ErrorCode::Assert,
        ErrorCode::Bounds,
        ErrorCode::Termination,
        ErrorCode::Separation,
        ErrorCode::Cost,
        ErrorCode::CostUnderivable,
        ErrorCode::RawEscape,
        ErrorCode::FfiBoundary,
        ErrorCode::HeaderMismatch,
        ErrorCode::Shim,
        ErrorCode::Backend,
        ErrorCode::Erasure,
        ErrorCode::ChorLocality,
        ErrorCode::ChorKoc,
        ErrorCode::ChorShape,
        ErrorCode::DiffTarget,
        ErrorCode::DeadDecl,
        ErrorCode::UselessValue,
        ErrorCode::Hollow,
        ErrorCode::VacuousWrapper,
        ErrorCode::ExternInApp,
        ErrorCode::Clone,
        ErrorCode::SchemaCoupling,
        ErrorCode::LossyError,
        ErrorCode::PrimitiveObsession,
        ErrorCode::UnreachableArm,
        ErrorCode::Disconnected,
        ErrorCode::TrapSite,
        ErrorCode::Bundle,
        ErrorCode::RuntimeCap,
        ErrorCode::LatrTooOld,
        ErrorCode::Lock,
        ErrorCode::Vendor,
        ErrorCode::Fetch,
    ];

    pub fn code(self) -> &'static str {
        use ErrorCode::*;
        match self {
            Lex => "E1001",
            Parse => "E1002",
            Macro => "E1003",
            Name => "E1004",
            Cfg => "E1005",
            Package => "E1006",
            Type => "E2001",
            NotCopy => "E2002",
            NotPodCabi => "E2003",
            Exhaustive => "E2004",
            NotSend => "E2005",
            NotSync => "E2006",
            MutBorrow => "E2007",
            Derive => "E2008",
            DoubleConsume => "E3001",
            Borrow => "E3002",
            Leak => "E3003",
            SecretLeak => "E3004",
            Capability => "E3005",
            LockOrder => "E3006",
            Concurrency => "E3007",
            Cleanup => "E3009",
            Contract => "E4001",
            Proof => "E4002",
            Assert => "E4003",
            Bounds => "E4004",
            Termination => "E4005",
            Separation => "E4006",
            Cost => "E4007",
            CostUnderivable => "E4008",
            RawEscape => "E5001",
            FfiBoundary => "E5002",
            HeaderMismatch => "E5003",
            Shim => "E5004",
            Backend => "E5005",
            Erasure => "E5006",
            ChorLocality => "E6001",
            ChorKoc => "E6002",
            ChorShape => "E6003",
            DiffTarget => "E6004",
            DeadDecl => "E7001",
            UselessValue => "E7002",
            Hollow => "E7003",
            VacuousWrapper => "E7004",
            ExternInApp => "E7005",
            Clone => "E7006",
            SchemaCoupling => "E7007",
            LossyError => "E7008",
            PrimitiveObsession => "E7009",
            UnreachableArm => "E7010",
            Disconnected => "E7012",
            TrapSite => "E7013",
            Bundle => "E8001",
            RuntimeCap => "E8002",
            LatrTooOld => "E8003",
            Lock => "E8004",
            Vendor => "E8005",
            Fetch => "E8006",
        }
    }

    pub fn name(self) -> &'static str {
        use ErrorCode::*;
        match self {
            Lex => "LEX",
            Parse => "PARSE",
            Macro => "MACRO",
            Name => "NAME",
            Cfg => "CFG",
            Package => "PACKAGE",
            Type => "TYPE",
            NotCopy => "NOT_COPY",
            NotPodCabi => "NOT_POD_CABI",
            Exhaustive => "EXHAUSTIVE",
            NotSend => "NOT_SEND",
            NotSync => "NOT_SYNC",
            MutBorrow => "MUT_BORROW",
            Derive => "DERIVE",
            DoubleConsume => "DOUBLE_CONSUME",
            Borrow => "BORROW",
            Leak => "LEAK",
            SecretLeak => "SECRET_LEAK",
            Capability => "CAPABILITY",
            LockOrder => "LOCK_ORDER",
            Concurrency => "CONCURRENCY",
            Cleanup => "CLEANUP",
            Contract => "CONTRACT",
            Proof => "PROOF",
            Assert => "ASSERT",
            Bounds => "BOUNDS",
            Termination => "TERMINATION",
            Separation => "SEPARATION",
            Cost => "COST",
            CostUnderivable => "COST_UNDERIVABLE",
            RawEscape => "RAW_ESCAPE",
            FfiBoundary => "FFI_BOUNDARY",
            HeaderMismatch => "HEADER_MISMATCH",
            Shim => "SHIM",
            Backend => "BACKEND",
            Erasure => "ERASURE",
            ChorLocality => "CHOR_LOCALITY",
            ChorKoc => "CHOR_KOC",
            ChorShape => "CHOR_SHAPE",
            DiffTarget => "DIFF_TARGET",
            DeadDecl => "DEAD_DECL",
            UselessValue => "USELESS_VALUE",
            Hollow => "HOLLOW",
            VacuousWrapper => "VACUOUS_WRAPPER",
            ExternInApp => "EXTERN_IN_APP",
            Clone => "CLONE",
            SchemaCoupling => "SCHEMA_COUPLING",
            LossyError => "LOSSY_ERROR",
            PrimitiveObsession => "PRIMITIVE_OBSESSION",
            UnreachableArm => "UNREACHABLE_ARM",
            Disconnected => "DISCONNECTED",
            TrapSite => "TRAP_SITE",
            Bundle => "BUNDLE",
            RuntimeCap => "RUNTIME_CAP",
            LatrTooOld => "LATR_TOO_OLD",
            Lock => "LOCK",
            Vendor => "VENDOR",
            Fetch => "FETCH",
        }
    }

    /// `true` for §8 POLICY codes (profile-scoped, never soundness gates).
    pub fn is_policy(self) -> bool {
        matches!(
            self,
            ErrorCode::DeadDecl
                | ErrorCode::UselessValue
                | ErrorCode::Hollow
                | ErrorCode::VacuousWrapper
                | ErrorCode::ExternInApp
                | ErrorCode::Clone
                | ErrorCode::SchemaCoupling
                | ErrorCode::LossyError
                | ErrorCode::PrimitiveObsession
                | ErrorCode::UnreachableArm
                | ErrorCode::Disconnected
                | ErrorCode::TrapSite
        )
    }

    fn numeric(self) -> u16 {
        self.code()[1..].parse::<u16>().unwrap_or(9999)
    }

    /// Precedence class per §15.1.1:
    /// `E1 → E5(bind preflight) → E2 → E3 → E4 → E6 → E7 → E5(backend) → E8`.
    ///
    /// `E5001` (raw escape) is a soundness error and is ordered with the E4
    /// class, immediately after it; this placement is documented in
    /// `DEVIATIONS.md` since §15.1.1 only names "bind preflight" and "backend".
    pub fn precedence(self) -> (u8, u16) {
        use ErrorCode::*;
        let class = match self {
            Lex | Parse | Macro | Name | Cfg | Package => 1,
            FfiBoundary | HeaderMismatch | Shim => 2,
            Type | NotCopy | NotPodCabi | Exhaustive | NotSend | NotSync | MutBorrow | Derive => 3,
            DoubleConsume | Borrow | Leak | SecretLeak | Capability | LockOrder | Concurrency
            | Cleanup => 4,
            Contract | Proof | Assert | Bounds | Termination | Separation | Cost
            | CostUnderivable | RawEscape => 5,
            ChorLocality | ChorKoc | ChorShape | DiffTarget => 6,
            DeadDecl | UselessValue | Hollow | VacuousWrapper | ExternInApp | Clone
            | SchemaCoupling | LossyError | PrimitiveObsession | UnreachableArm | Disconnected
            | TrapSite => 7,
            Backend | Erasure => 8,
            Bundle | RuntimeCap | LatrTooOld | Lock | Vendor | Fetch => 9,
        };
        (class, self.numeric())
    }
}

impl fmt::Display for ErrorCode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.code())
    }
}

/// A structured `REJECT` diagnostic. Every field except the basics is optional so
/// that the JSON contract of §13 is representable without invented values.
#[derive(Clone, Debug)]
pub struct Diagnostic {
    pub code: ErrorCode,
    pub subcode: Option<&'static str>,
    pub file: usize,
    pub span: Span,
    pub message: String,
    /// The obligation / proof goal that failed.
    pub goal: Option<String>,
    /// Concrete counterexample (CEGSS `CE:`).
    pub counterexample: Option<String>,
    /// Residual sub-goal no tactic could close (CEGSS `CE:` fallback).
    pub residual: Option<String>,
    /// Certificate reference if one was produced.
    pub cert_ref: Option<String>,
}

impl Diagnostic {
    pub fn new(code: ErrorCode, span: Span, message: impl Into<String>) -> Diagnostic {
        Diagnostic {
            code,
            subcode: None,
            file: 0,
            span,
            message: message.into(),
            goal: None,
            counterexample: None,
            residual: None,
            cert_ref: None,
        }
    }

    pub fn with_subcode(mut self, sub: &'static str) -> Diagnostic {
        self.subcode = Some(sub);
        self
    }

    pub fn with_goal(mut self, goal: impl Into<String>) -> Diagnostic {
        self.goal = Some(goal.into());
        self
    }

    pub fn with_counterexample(mut self, ce: impl Into<String>) -> Diagnostic {
        self.counterexample = Some(ce.into());
        self
    }

    pub fn with_residual(mut self, r: impl Into<String>) -> Diagnostic {
        self.residual = Some(r.into());
        self
    }

    pub fn with_cert(mut self, c: impl Into<String>) -> Diagnostic {
        self.cert_ref = Some(c.into());
        self
    }

    pub fn at_file(mut self, file: usize) -> Diagnostic {
        self.file = file;
        self
    }

    /// `E3001/DOUBLE_CONSUME`
    pub fn code_with_sub(&self) -> String {
        match self.subcode {
            Some(s) => format!("{}/{}", self.code.code(), s),
            None => self.code.code().to_string(),
        }
    }

    /// Full form: `E3001/DOUBLE_CONSUME` or `E3001` with the symbolic name.
    pub fn label(&self) -> String {
        match self.subcode {
            Some(s) => format!("{}/{}", self.code.code(), s),
            None => format!("{}/{}", self.code.code(), self.code.name()),
        }
    }

    /// The CEGSS line for this diagnostic (§15.1).
    pub fn cegss(&self, sm: &SourceMap) -> String {
        let goal = self.goal.clone().unwrap_or_else(|| self.message.clone());
        let ce = self
            .counterexample
            .clone()
            .or_else(|| self.residual.clone())
            .unwrap_or_else(|| "none".to_string());
        format!(
            "\u{25c4} \u{26a0} REJECT {} [{}]: {} | CE: {}",
            sm.render_line(self.file, self.span),
            self.label(),
            goal,
            ce
        )
    }

    /// Machine-readable object of §13.
    pub fn to_json(&self, sm: &SourceMap) -> String {
        let (line, col) = match sm.file(self.file) {
            Some(f) => {
                let l = f.loc(self.span.start);
                (l.line, l.col)
            }
            None => (0, 0),
        };
        let (end_line, end_col) = match sm.file(self.file) {
            Some(f) => {
                let l = f.loc(self.span.end);
                (l.line, l.col)
            }
            None => (0, 0),
        };
        let path = sm
            .file(self.file)
            .map(|f| f.name.clone())
            .unwrap_or_else(|| "<unknown>".to_string());
        format!(
            "{{\"code\":{},\"subcode\":{},\"span\":{{\"file\":{},\"line\":{},\"col\":{},\"end_line\":{},\"end_col\":{}}},\"message\":{},\"goal\":{},\"counterexample\":{},\"residual\":{},\"cert_ref\":{}}}",
            json_str(self.code.code()),
            opt_json_str(self.subcode),
            json_str(&path),
            line,
            col,
            end_line,
            end_col,
            json_str(&self.message),
            opt_json_str(self.goal.as_deref()),
            opt_json_str(self.counterexample.as_deref()),
            opt_json_str(self.residual.as_deref()),
            opt_json_str(self.cert_ref.as_deref()),
        )
    }
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.label(), self.message)
    }
}

fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub fn opt_json_str(s: Option<&str>) -> String {
    match s {
        Some(s) => json_str(s),
        None => "null".to_string(),
    }
}

pub fn json_escape(s: &str) -> String {
    json_str(s)
}

/// A collected diagnostic set; `finish` applies the deterministic precedence sort
/// of §15.1.1 and drops nothing.
#[derive(Clone, Debug, Default)]
pub struct Diagnostics {
    items: Vec<Diagnostic>,
}

impl Diagnostics {
    pub fn new() -> Diagnostics {
        Diagnostics::default()
    }

    pub fn push(&mut self, d: Diagnostic) {
        self.items.push(d);
    }

    pub fn extend<I: IntoIterator<Item = Diagnostic>>(&mut self, it: I) {
        self.items.extend(it);
    }

    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    pub fn len(&self) -> usize {
        self.items.len()
    }

    pub fn iter(&self) -> impl Iterator<Item = &Diagnostic> {
        self.items.iter()
    }

    pub fn into_vec(mut self) -> Vec<Diagnostic> {
        self.sort();
        self.items
    }

    pub fn sort(&mut self) {
        self.items.sort_by(|a, b| {
            a.code
                .precedence()
                .cmp(&b.code.precedence())
                .then(a.file.cmp(&b.file))
                .then(a.span.start.cmp(&b.span.start))
        });
    }

    pub fn render(&self, sm: &SourceMap) -> String {
        let mut v = self.items.clone();
        v.sort_by_key(|d| d.code.precedence());
        v.iter().map(|d| d.cegss(sm)).collect::<Vec<_>>().join("\n")
    }

    pub fn render_with_source(&self, sm: &SourceMap) -> String {
        let mut out = String::new();
        let mut v = self.items.clone();
        v.sort_by_key(|d| d.code.precedence());
        for d in &v {
            out.push_str(&d.cegss(sm));
            out.push('\n');
            if let Some(f) = sm.file(d.file) {
                let loc = f.loc(d.span.start);
                let text = f.line_text(loc.line);
                if !text.is_empty() {
                    out.push_str(&format!("   {} | {}\n", loc.line, text));
                }
            }
        }
        out
    }

    pub fn to_json(&self, sm: &SourceMap) -> String {
        let mut v = self.items.clone();
        v.sort_by_key(|d| d.code.precedence());
        let body = v
            .iter()
            .map(|d| d.to_json(sm))
            .collect::<Vec<_>>()
            .join(",");
        format!("[{}]", body)
    }
}
